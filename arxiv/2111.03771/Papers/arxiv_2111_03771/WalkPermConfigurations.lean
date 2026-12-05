module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Walk-Permutation Configurations and First-Repetition Substrings

This module defines the first-repetition substring of finite tuples, reversed characteristic
polynomial coefficients, cycle/orbit list helpers, walk weights, and the finite configuration space
of walk-permutation triples `(i, λ, S, σ)` used in Section 4 of Mario DeFranco's paper
*On the Jacobian Conjecture and ideal membership for degree $d$-linear maps* (`arXiv:2111.03771`).

## Main declarations

* `Papers.arxiv_2111_03771.IsFirstRepPair`, `isFirstRepPair_unique`,
  `exists_isFirstRepPair_of_not_injective`, `firstRepIndices`, `repSubstring`:
  the first-repetition index pair `(l₁, l₂)` and substring `C(λ) = (λ_{l₁+1}, ..., λ_{l₂})` of
  a finite tuple `λ : Fin (k + 1) → Fin n`.
* `Papers.arxiv_2111_03771.charpolyRevCoeff`,
  `charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum`, `det_one_sub_X_smul_eq_charpolyRev`:
  coefficients of `det (1 - X • A)` and their principal-minor expansion.
* `Papers.arxiv_2111_03771.WalkPermTriple`, `tripleEquivSigma`, `tripleSign`, `tripleWeight`,
  `sdiff_union_rotate`, `union_sdiff_rotate`:
  configuration space of `(i, λ, S, σ)` triples, its finite equivalence, sign, weight, and cycle
  support rotation identities.

## Source correspondence

* `main.tex` (`arXiv:2111.03771`, Section 4 ``):
  - Definition 8 -> `IsFirstRepPair`, `firstRepIndices`, `repSubstring`
  - Proof of Theorem 2 (``) -> `charpolyRevCoeff`, `WalkPermTriple`,
    `tripleSign`, `tripleWeight`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03771

/-! ### First-repetition substring -/

section FirstRepetition

/-- A pair `(l₁, l₂)` of indices in `Fin (k + 1)` is the first-repetition pair of
`lam : Fin (k + 1) → Fin n` if `l₁ < l₂`, `lam l₁ = lam l₂`, and all entries strictly after `l₁`
are pairwise distinct. -/
def IsFirstRepPair {k n : ℕ} (lam : Fin (k + 1) → Fin n) (l₁ l₂ : Fin (k + 1)) : Prop :=
  l₁ < l₂ ∧ lam l₁ = lam l₂ ∧ ∀ i j : Fin (k + 1), l₁ < i → i < j → lam i ≠ lam j

/-- Uniqueness of the first-repetition pair `(l₁, l₂)` of `lam`. -/
theorem isFirstRepPair_unique {k n : ℕ} {lam : Fin (k + 1) → Fin n}
    {l₁ l₂ l₁' l₂' : Fin (k + 1)}
    (h : IsFirstRepPair lam l₁ l₂) (h' : IsFirstRepPair lam l₁' l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  rcases h with ⟨hlt, heq, hdist⟩; rcases h' with ⟨hlt', heq', hdist'⟩
  have hl₁ : l₁ = l₁' := by
    rcases lt_trichotomy l₁ l₁' with h1 | rfl | h1
    · exact absurd heq' (hdist l₁' l₂' h1 hlt')
    · rfl
    · exact absurd heq (hdist' l₁ l₂ h1 hlt)
  subst hl₁; refine ⟨rfl, ?_⟩
  rcases lt_trichotomy l₂ l₂' with h2 | rfl | h2
  · exact absurd (heq.symm.trans heq') (hdist l₂ l₂' hlt h2)
  · rfl
  · exact absurd (heq'.symm.trans heq) (hdist' l₂' l₂ hlt' h2)

/-- Every non-injective map `lam : Fin (k + 1) → Fin n` admits a first-repetition pair. -/
theorem exists_isFirstRepPair_of_not_injective {k n : ℕ} {lam : Fin (k + 1) → Fin n}
    (hinj : ¬ Function.Injective lam) :
    ∃ l₁ l₂ : Fin (k + 1), IsFirstRepPair lam l₁ l₂ := by
  rw [Function.Injective] at hinj; push Not at hinj; rcases hinj with ⟨a, b, hab, hne⟩
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun l₁ => ∃ l₂ : Fin (k + 1), l₁ < l₂ ∧ lam l₁ = lam l₂
  have hS : S.Nonempty := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hlt, hab⟩⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hlt, hab.symm⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with ⟨l₂, hl₁₂, heq⟩
  exact ⟨S.max' hS, l₂, hl₁₂, heq, fun i j hli hij hij_eq =>
    absurd (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij, hij_eq⟩))
      hli.not_ge⟩

/-- The first-repetition index pair `(l₁, l₂)` of `lam : Fin (k + 1) → Fin n`, returning `some`
when `lam` has a repeated value and `none` when `lam` is injective. -/
noncomputable def firstRepIndices {k n : ℕ} (lam : Fin (k + 1) → Fin n) :
    Option (Fin (k + 1) × Fin (k + 1)) := by
  classical
  exact if h : ∃ p : Fin (k + 1) × Fin (k + 1), IsFirstRepPair lam p.1 p.2 then
    some (Classical.choose h) else none

/-- Characterization of `firstRepIndices lam = some (l₁, l₂)`. -/
theorem firstRepIndices_eq_some_iff {k n : ℕ} {lam : Fin (k + 1) → Fin n}
    {l₁ l₂ : Fin (k + 1)} :
    firstRepIndices lam = some (l₁, l₂) ↔ IsFirstRepPair lam l₁ l₂ := by
  classical
  change (if h : ∃ p : Fin (k + 1) × Fin (k + 1), IsFirstRepPair lam p.1 p.2 then
    some (Classical.choose h) else none) = some (l₁, l₂) ↔ _
  refine ⟨fun h => ?_, fun hrep => ?_⟩
  · split_ifs at h with hex
    have hspec := Classical.choose_spec hex; rwa [Option.some.inj h] at hspec
  · split_ifs with hex
    · have hu := isFirstRepPair_unique (Classical.choose_spec hex) hrep
      exact congrArg some (Prod.ext hu.1 hu.2)
    · exact absurd ⟨(l₁, l₂), hrep⟩ hex

/-- Characterization of `firstRepIndices lam = none`. -/
theorem firstRepIndices_eq_none_iff {k n : ℕ} {lam : Fin (k + 1) → Fin n} :
    firstRepIndices lam = none ↔ Function.Injective lam := by
  refine ⟨fun h => by_contra fun hinj => ?_, fun hinj => ?_⟩
  · rcases exists_isFirstRepPair_of_not_injective hinj with ⟨l₁, l₂, hrep⟩
    have hsome := firstRepIndices_eq_some_iff.mpr hrep; rw [h] at hsome; cases hsome
  · cases h : firstRepIndices lam with
    | none => rfl
    | some p =>
      rcases firstRepIndices_eq_some_iff.mp h with ⟨hlt, heq, _⟩
      exact absurd (hinj heq) hlt.ne

/-- The first-repetition substring `C(lam) = (lam_{l₁+1}, ..., lam_{l₂})` of `lam`, or `[]` when
`lam` is injective. -/
noncomputable def repSubstring {k n : ℕ} (lam : Fin (k + 1) → Fin n) : List (Fin n) :=
  match firstRepIndices lam with
  | none => []
  | some (l₁, l₂) => List.ofFn fun t : Fin (l₂.1 - l₁.1) =>
      lam ⟨min (l₁.1 + 1 + t.1) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Length of `repSubstring lam` when `firstRepIndices lam = some (l₁, l₂)`. -/
lemma repSubstring_length {k n : ℕ} {lam : Fin (k + 1) → Fin n}
    {l₁ l₂ : Fin (k + 1)} (h : firstRepIndices lam = some (l₁, l₂)) :
    (repSubstring lam).length = l₂.1 - l₁.1 := by simp [repSubstring, h]

/-- Element formula for `repSubstring lam` when `firstRepIndices lam = some (l₁, l₂)`. -/
lemma repSubstring_getElem {k n : ℕ} {lam : Fin (k + 1) → Fin n}
    {l₁ l₂ : Fin (k + 1)} (h : firstRepIndices lam = some (l₁, l₂))
    (t : ℕ) (ht : t < (repSubstring lam).length) :
    (repSubstring lam)[t] =
      lam ⟨l₁.1 + 1 + t, by
        have := (firstRepIndices_eq_some_iff.mp h).1; rw [repSubstring_length h] at ht; omega⟩ := by
  have ht' : t < l₂.1 - l₁.1 := by rwa [repSubstring_length h] at ht
  simp only [repSubstring, h, List.getElem_ofFn]
  exact congrArg lam (Fin.ext (Nat.min_eq_left (by omega)))

/-- Elements of `repSubstring lam` are pairwise distinct. -/
lemma repSubstring_nodup {k n : ℕ} (lam : Fin (k + 1) → Fin n) :
    (repSubstring lam).Nodup := by
  cases h : firstRepIndices lam with
  | none => simp [repSubstring, h]
  | some p =>
    rcases p with ⟨l₁, l₂⟩; rcases firstRepIndices_eq_some_iff.mp h with ⟨hlt, _, hdist⟩
    simp only [repSubstring, h, List.nodup_ofFn]; intro a b hab; ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact hdist ⟨min (l₁.1 + 1 + a.1) k, _⟩ ⟨min (l₁.1 + 1 + b.1) k, _⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hab
    · exact hdist ⟨min (l₁.1 + 1 + b.1) k, _⟩ ⟨min (l₁.1 + 1 + a.1) k, _⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hab.symm

end FirstRepetition

/-! ### Reversed characteristic polynomial coefficients -/

section CharpolyRev

/-- The `i`-th coefficient of the reversed characteristic polynomial `det (1 - X • A)`. -/
noncomputable def charpolyRevCoeff {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i : ℕ) : K := (Matrix.charpolyRev A).coeff i

/-- Definitional characterization of `charpolyRevCoeff`. -/
theorem charpolyRevCoeff_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i : ℕ) :
    charpolyRevCoeff A i = (Matrix.charpolyRev A).coeff i := rfl

/-- Expression of `charpolyRevCoeff A i` via the order-`i` principal minor sum of `A`. -/
theorem charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i : ℕ) :
    charpolyRevCoeff A i = (-1 : K) ^ i * A.principalMinorSum i :=
  Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum A i

/-- Constant term `charpolyRevCoeff A 0` equals `1`. -/
@[simp, grind =]
theorem charpolyRevCoeff_zero {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    charpolyRevCoeff A 0 = 1 := by
  rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, pow_zero, one_mul,
    Matrix.principalMinorSum_zero]

/-- Identification of `det (1 - X • A.map C)` with `Matrix.charpolyRev A`. -/
theorem det_one_sub_X_smul_eq_charpolyRev {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • A.map Polynomial.C) = Matrix.charpolyRev A := rfl

end CharpolyRev

/-! ### Cycle and permutation helpers -/

section CycleHelpers

lemma toFinset_rotate {α : Type*} [DecidableEq α] (c : List α) (k : ℕ) :
    (c.rotate k).toFinset = c.toFinset := by ext z; simp

lemma sdiff_union_rotate {n : ℕ} (S : Finset (Fin n)) (c : List (Fin n))
    (hc : c.toFinset ⊆ S) (k : ℕ) : (S \ c.toFinset) ∪ (c.rotate k).toFinset = S := by
  rw [toFinset_rotate, Finset.sdiff_union_of_subset hc]

lemma union_sdiff_rotate {n : ℕ} (S : Finset (Fin n)) (c : List (Fin n))
    (hd : Disjoint S c.toFinset) (k : ℕ) : (S ∪ c.toFinset) \ (c.rotate k).toFinset = S := by
  rw [toFinset_rotate]; exact Finset.union_sdiff_cancel_right hd

lemma sign_formPerm_of_nodup {α : Type*} [DecidableEq α] [Fintype α]
    (c : List α) (hc : c.Nodup) :
    Equiv.Perm.sign c.formPerm = (-1 : ℤˣ) ^ (c.length - 1) := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    rcases xs with - | ⟨y, ys⟩
    · simp
    · have hxy : x ≠ y := fun h => (List.nodup_cons.mp hc).1 (h ▸ List.mem_cons_self)
      rw [List.formPerm_cons_cons, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih hc.of_cons]
      simp [pow_succ']

lemma exists_pos_pow_apply_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    ∃ m : ℕ, 0 < m ∧ (τ ^ m) v = v := by
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => (τ ^ k.1) v) (by simp)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨b.1 - a.1, Nat.sub_pos_of_lt hlt, (τ ^ a.1).injective
      (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq])⟩
  · exact ⟨a.1 - b.1, Nat.sub_pos_of_lt hlt, (τ ^ b.1).injective
      (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq])⟩

/-- Minimal positive period `m` of `v` under `τ`, satisfying `(τ ^ m) v = v`. -/
noncomputable def orbitPeriod {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_apply_eq τ v)

lemma orbitPeriod_pos {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    0 < orbitPeriod τ v := by
  classical
  exact (Nat.find_spec (exists_pos_pow_apply_eq τ v)).1

lemma pow_orbitPeriod_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    (τ ^ orbitPeriod τ v) v = v := by
  classical
  exact (Nat.find_spec (exists_pos_pow_apply_eq τ v)).2

/-- Ordered cycle list `[v, τ v, ..., (τ ^ (orbitPeriod τ v - 1)) v]` of `v` under `τ`. -/
noncomputable def orbitList {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  List.ofFn fun t : Fin (orbitPeriod τ v) => (τ ^ t.1) v

lemma orbitList_length {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    (orbitList τ v).length = orbitPeriod τ v := by simp [orbitList]

lemma orbitList_ne_nil {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    orbitList τ v ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, orbitList_length]; exact orbitPeriod_pos τ v

lemma orbitList_getElem {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n)
    (t : ℕ) (ht : t < (orbitList τ v).length) : (orbitList τ v)[t] = (τ ^ t) v := by
  simp [orbitList]

lemma orbitList_getElem_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    (orbitList τ v)[0]'(by rw [orbitList_length]; exact orbitPeriod_pos τ v) = v := by
  simp [orbitList]

lemma orbitList_nodup {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    (orbitList τ v).Nodup := by
  classical
  rw [orbitList, List.nodup_ofFn]; intro a b hab; dsimp only at hab; ext; by_contra hne
  have ha_lt : a.1 < Nat.find (exists_pos_pow_apply_eq τ v) := a.2
  have hb_lt : b.1 < Nat.find (exists_pos_pow_apply_eq τ v) := b.2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Nat.find_min (exists_pos_pow_apply_eq τ v) (by omega) ⟨Nat.sub_pos_of_lt hlt,
      (τ ^ a.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab])⟩
  · exact Nat.find_min (exists_pos_pow_apply_eq τ v) (by omega) ⟨Nat.sub_pos_of_lt hlt,
      (τ ^ b.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab])⟩

lemma orbitList_formPerm_apply_of_mem {n : ℕ} (τ : Equiv.Perm (Fin n)) (v x : Fin n)
    (hx : x ∈ orbitList τ v) : (orbitList τ v).formPerm x = τ x := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx; rw [orbitList_length] at ht
  have ht_len : t < (orbitList τ v).length := by rwa [orbitList_length]
  rw [orbitList_getElem, ← orbitList_getElem τ v t ht_len,
    List.formPerm_apply_getElem _ (orbitList_nodup τ v) t ht_len]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | heq
  · have hlt' : t + 1 < (orbitList τ v).length := by rw [orbitList_length]; exact hlt
    simp only [Nat.mod_eq_of_lt hlt', orbitList_getElem]
    rw [pow_succ', Equiv.Perm.mul_apply]
  · have heq' : t + 1 = orbitPeriod τ v := heq
    have hmod : (t + 1) % (orbitList τ v).length = 0 := by
      rw [orbitList_length, heq', Nat.mod_self]
    simp only [hmod, orbitList_getElem]
    rw [pow_zero, Equiv.Perm.one_apply]
    have hper : (τ ^ (t + 1)) v = v := by rw [heq', pow_orbitPeriod_apply]
    rw [pow_succ', Equiv.Perm.mul_apply] at hper; exact hper.symm

lemma orbitList_subset_of_invariant {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (hv : v ∈ S) (hS : ∀ y ∈ S, τ y ∈ S) :
    ∀ x ∈ orbitList τ v, x ∈ S := by
  intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [orbitList_getElem]; clear hx ht
  induction t with
  | zero => simpa using hv
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ ih

lemma orbitList_formPerm_mul {n : ℕ} (c : List (Fin n)) (hc : c.Nodup)
    (sigma0 : Equiv.Perm (Fin n)) (hsigma0 : ∀ y ∈ c, sigma0 y = y)
    (k : ℕ) (hk : k < c.length) :
    orbitList (c.formPerm * sigma0) c[k] = c.rotate k := by
  set τ := c.formPerm * sigma0; have hm : 0 < c.length := Nat.zero_lt_of_lt hk
  have hpow : ∀ t : ℕ, (τ ^ t) c[k] = c[(k + t) % c.length]'(Nat.mod_lt _ hm) := by
    intro t; induction t with
    | zero => simp [Nat.mod_eq_of_lt hk]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change c.formPerm (sigma0 (c[(k + t) % c.length]'(Nat.mod_lt _ hm))) = _
      rw [hsigma0 _ (List.getElem_mem _), List.formPerm_apply_getElem _ hc]
      congr 1; simp [Nat.add_assoc]
  have hper_le : orbitPeriod τ c[k] ≤ c.length := by
    classical
    refine Nat.find_le (p := fun m : ℕ => 0 < m ∧ (τ ^ m) c[k] = c[k]) ⟨hm, ?_⟩
    simp only [hpow c.length, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hper_ge : c.length ≤ orbitPeriod τ c[k] := by
    by_contra hlt; push Not at hlt; have hpos := orbitPeriod_pos τ c[k]
    have heq := pow_orbitPeriod_apply τ c[k]
    rw [hpow (orbitPeriod τ c[k]), hc.getElem_inj_iff] at heq
    rcases lt_or_ge (k + orbitPeriod τ c[k]) c.length with hsum | hsum
    · rw [Nat.mod_eq_of_lt hsum] at heq; omega
    · rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)] at heq; omega
  refine List.ext_getElem (by rw [orbitList_length, le_antisymm hper_le hper_ge,
    List.length_rotate]) fun t ht1 ht2 => ?_
  rw [orbitList_getElem _ _ _ ht1, hpow t, List.getElem_rotate]; congr 1; rw [Nat.add_comm]

lemma mem_iff_of_fix_compl {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ a, a ∉ S → τ a = a) (a : Fin n) : τ a ∈ S ↔ a ∈ S :=
  ⟨fun hτa => by_contra fun ha => ha (hτ a ha ▸ hτa),
   fun ha => by_contra fun hτa => hτa (by
     have h1 : τ a = a := τ.injective (hτ (τ a) hτa)
     rw [h1]; exact ha)⟩

/-- Restriction of a permutation `τ : Equiv.Perm (Fin n)` fixing `(S : Set (Fin n))ᶜ` to `S`. -/
def restrictPerm {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ a, a ∉ S → τ a = a) : Equiv.Perm S :=
  τ.subtypePerm (mem_iff_of_fix_compl S τ hτ)

lemma ofSubtype_restrictPerm {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ a, a ∉ S → τ a = a) : Equiv.Perm.ofSubtype (restrictPerm S τ hτ) = τ := by
  ext a; by_cases ha : a ∈ S
  · simp [restrictPerm, Equiv.Perm.ofSubtype_apply_of_mem, ha]
  · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, ha, hτ a ha]

lemma sign_restrictPerm {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ a, a ∉ S → τ a = a) : Equiv.Perm.sign (restrictPerm S τ hτ) = Equiv.Perm.sign τ := by
  rw [← Equiv.Perm.sign_ofSubtype, ofSubtype_restrictPerm]

lemma ofSubtype_injective {n : ℕ} {S : Finset (Fin n)} :
    Function.Injective (Equiv.Perm.ofSubtype : Equiv.Perm S → Equiv.Perm (Fin n)) := by
  intro σ₁ σ₂ h; refine Equiv.Perm.ext fun ⟨a, ha⟩ => Subtype.ext ?_
  simpa [Equiv.Perm.ofSubtype_apply_of_mem, ha] using DFunLike.congr_fun h a

end CycleHelpers

/-! ### Walk weights and configuration space -/

section WalkWeights

/-- Product of matrix entries `A a b` along consecutive vertex pairs `(a, b)` of `lam`. -/
def walkWeight {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (lam : List (Fin n)) : K :=
  (lam.zipWith (fun a b => A a b) lam.tail).prod

@[simp] lemma walkWeight_nil {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : walkWeight A [] = 1 := rfl

@[simp] lemma walkWeight_singleton {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n) : walkWeight A [v] = 1 := rfl

lemma walkWeight_cons_cons {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (a b : Fin n) (xs : List (Fin n)) :
    walkWeight A (a :: b :: xs) = A a b * walkWeight A (b :: xs) := rfl

lemma walkWeight_append {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    walkWeight A (l₁ ++ l₂) =
      walkWeight A l₁ * A (l₁.getLast h₁) (l₂.head h₂) * walkWeight A l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a xs ih =>
    rcases xs with - | ⟨b, ys⟩
    · rcases l₂ with - | ⟨c, zs⟩
      · exact absurd rfl h₂
      · simp [walkWeight_cons_cons]
    · have hxs : b :: ys ≠ [] := List.cons_ne_nil b ys
      rw [List.cons_append, List.cons_append, walkWeight_cons_cons, ← List.cons_append, ih hxs,
        walkWeight_cons_cons]
      simp only [List.getLast_cons hxs]; ring

lemma walkWeight_eq_prod_getD {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : List (Fin n)) (d : Fin n) :
    walkWeight A c =
      ∏ t : Fin (c.length - 1), A (c.getD t.1 d) (c.getD (t.1 + 1) d) := by
  induction c with
  | nil => simp
  | cons a xs ih =>
    rcases xs with - | ⟨b, ys⟩
    · simp
    · rw [walkWeight_cons_cons, ih]
      change A a b *
          (∏ t : Fin ys.length, A ((b :: ys).getD t.1 d) ((b :: ys).getD (t.1 + 1) d)) =
        ∏ t : Fin (ys.length + 1),
          A ((a :: b :: ys).getD t.1 d) ((a :: b :: ys).getD (t.1 + 1) d)
      rw [Fin.prod_univ_succ]; simp

lemma prod_formPerm_eq_cycleWeight {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : List (Fin n)) (hc : c.Nodup) (hne : c ≠ []) :
    (∏ x ∈ c.toFinset, A x (c.formPerm x)) =
      walkWeight A c * A (c.getLast hne) (c.head hne) := by
  rw [List.prod_toFinset _ hc]; have hlen : 0 < c.length := List.length_pos_iff_ne_nil.mpr hne
  let m := c.length - 1; have hm : c.length = m + 1 := (Nat.sub_add_cancel hlen).symm
  set d := c.head hne
  have hmap : (c.map fun x => A x (c.formPerm x)).prod =
      ∏ t : Fin c.length, A (c.getD t.1 d) (c.formPerm (c.getD t.1 d)) := by
    rw [← List.prod_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun t ht1 ht2 => by simp [List.getD_eq_getElem?_getD]
  rw [hmap]
  have hprod : (∏ t : Fin c.length, A (c.getD t.1 d) (c.formPerm (c.getD t.1 d))) =
      ∏ t : Fin (m + 1), A (c.getD t.1 d) (c.getD ((t.1 + 1) % (m + 1)) d) := by
    refine Fintype.prod_equiv (Fin.castOrderIso hm).toEquiv _ _ fun t => ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
    have ht : t.1 < c.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    rw [List.formPerm_apply_getElem _ hc t.1 ht, ← hm]
    simp only [List.getElem?_eq_getElem (Nat.mod_lt _ hlen), Option.getD_some]
  rw [hprod, Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.mod_self]
  have hwalk : (∏ i : Fin m, A (c.getD i.1 d) (c.getD ((i.1 + 1) % (m + 1)) d)) =
      walkWeight A c := by
    rw [walkWeight_eq_prod_getD A c d]
    refine Fintype.prod_equiv (Fin.castOrderIso (rfl : m = c.length - 1)).toEquiv
      _ _ fun i => ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
      Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1)]
  rw [hwalk]; congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < c.length),
    List.getElem?_eq_getElem (by omega : 0 < c.length), Option.getD_some]
  dsimp only [d]; rw [List.getLast_eq_getElem, List.head_eq_getElem]

end WalkWeights

section Configurations

/-- Configuration triples `(i, lam, S, sigma)` indexing terms of the Cayley–Hamilton sum:
`S` is an `i`-element subset of `Fin n`, `sigma` is a permutation of `S`, and `lam` is either
empty (when `i = n` and `r = u`) or a walk of `n - i` edges from `r` to `u`. -/
structure WalkPermTriple (n : ℕ) (r u : Fin n) where
  /-- Cardinality `i` of the selected index subset `S`. -/
  i : ℕ
  /-- Selected index subset `S ⊆ Fin n`. -/
  S : Finset (Fin n)
  /-- Proof that `S` has cardinality `i`. -/
  card_eq : S.card = i
  /-- Permutation of the selected subset `S`. -/
  sigma : Equiv.Perm S
  /-- Vertex walk list (empty when `i = n` and `r = u`, or length `n - i + 1` from `r` to `u`). -/
  lam : List (Fin n)
  /-- Well-formedness specification of the walk `lam`. -/
  lam_spec : (i = n ∧ r = u ∧ lam = []) ∨
    (i < n ∧ lam.length = n - i + 1 ∧ lam.head? = some r ∧ lam.getLast? = some u)

lemma WalkPermTriple.ext' {n : ℕ} {r u : Fin n} {x y : WalkPermTriple n r u}
    (hS : x.S = y.S) (hlam : x.lam = y.lam)
    (hsigma : Equiv.Perm.ofSubtype x.sigma = Equiv.Perm.ofSubtype y.sigma) : x = y := by
  rcases x with ⟨xi, xS, xcard, xsigma, xlam, xspec⟩
  rcases y with ⟨yi, yS, ycard, ysigma, ylam, yspec⟩
  dsimp at hS hlam hsigma; subst hS hlam
  have hi : xi = yi := xcard.symm.trans ycard; subst hi; congr 1; exact ofSubtype_injective hsigma

/-- Equivalence between `WalkPermTriple n r u` and an explicit finite sigma-sum type. -/
noncomputable def tripleEquivSigma (n : ℕ) (r u : Fin n) :
    WalkPermTriple n r u ≃
      Σ S : Finset (Fin n),
        Equiv.Perm S ×
          ({ _u : Unit // S.card = n ∧ r = u } ⊕
            { f : Fin (n - S.card + 1) → Fin n //
              S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u }) where
  toFun x :=
    ⟨x.S, x.sigma,
      if hcard : x.S.card = n then
        Sum.inl ⟨(), hcard, by
          rcases x.lam_spec with ⟨_, hru, _⟩ | ⟨hlt, _⟩
          · exact hru
          · exact absurd (x.card_eq.symm.trans hcard) hlt.ne⟩
      else
        have hcard_eq : x.S.card = x.i := x.card_eq
        have hlt : x.S.card < n := lt_of_le_of_ne (by simpa using x.S.card_le_univ) hcard
        have hlen : x.lam.length = n - x.S.card + 1 := by
          rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, hl, _⟩
          · exact absurd (hcard_eq.trans heq) hcard
          · rw [← hcard_eq] at hl; exact hl
        have hne : x.lam ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
        Sum.inr ⟨fun t => x.lam[t.1]'(by omega), ⟨hlt,
          by rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, _, hh, _⟩
             · exact absurd (hcard_eq.trans heq) hcard
             · rw [List.head?_eq_some_head hne, Option.some.injEq,
                 List.head_eq_getElem] at hh
               exact hh,
          by rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, _, _, hl⟩
             · exact absurd (hcard_eq.trans heq) hcard
             · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq,
                 List.getLast_eq_getElem] at hl
               simpa [show x.lam.length - 1 = n - x.S.card by omega] using hl⟩⟩⟩
  invFun
    | ⟨S, sigma, Sum.inl ⟨_, hcard, hru⟩⟩ => ⟨S.card, S, rfl, sigma, [], Or.inl ⟨hcard, hru, rfl⟩⟩
    | ⟨S, sigma, Sum.inr ⟨f, hlt, hf0, hfk⟩⟩ =>
      ⟨S.card, S, rfl, sigma, List.ofFn f, by
        have hne : List.ofFn f ≠ [] := by simp
        refine Or.inr ⟨hlt, List.length_ofFn, ?_, ?_⟩
        · rw [List.head?_eq_some_head hne, List.head_ofFn, Option.some.injEq]; exact hf0
        · rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn, Option.some.injEq]; exact hfk⟩
  left_inv x := by
    rcases x with ⟨i, S, hcard, sigma, lam, hspec⟩; subst hcard; dsimp only; split_ifs with h
    · rcases hspec with ⟨_, _, rfl⟩ | ⟨hlt, _⟩
      · rfl
      · exact absurd h hlt.ne
    · refine WalkPermTriple.ext' rfl
        (List.ext_getElem ?_ fun t ht1 ht2 => by simp only [List.getElem_ofFn]) rfl
      rcases hspec with ⟨heq, _⟩ | ⟨_, hl, _⟩
      · exact absurd heq h
      · simp [hl]
  right_inv
    | ⟨S, sigma, Sum.inl ⟨_, hcard, hru⟩⟩ => by simp [hcard]
    | ⟨S, sigma, Sum.inr ⟨f, hlt, hf0, hfk⟩⟩ => by
      dsimp only; split_ifs with h
      · exact absurd h hlt.ne
      · exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
          (congrArg Sum.inr (Subtype.ext (funext fun t => by simp only [List.getElem_ofFn])))))

lemma tripleEquivSigma_apply_inl {n : ℕ} {r u : Fin n} (S : Finset (Fin n))
    (hcard : S.card = n) (sigma : Equiv.Perm S) (hru : r = u) :
    tripleEquivSigma n r u ⟨S.card, S, rfl, sigma, [], Or.inl ⟨hcard, hru, rfl⟩⟩ =
      ⟨S, sigma, Sum.inl ⟨(), hcard, hru⟩⟩ := by
  simp [tripleEquivSigma, hcard]

lemma tripleEquivSigma_apply_inr {n : ℕ} {r u : Fin n} (S : Finset (Fin n))
    (hlt : S.card < n) (sigma : Equiv.Perm S) (lam : List (Fin n))
    (hlen : lam.length = n - S.card + 1) (hh : lam.head? = some r) (hl : lam.getLast? = some u) :
    tripleEquivSigma n r u ⟨S.card, S, rfl, sigma, lam, Or.inr ⟨hlt, hlen, hh, hl⟩⟩ =
      ⟨S, sigma, Sum.inr ⟨fun t => lam[t.1]'(by omega), hlt,
        by have hne : lam ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
           rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hh
           exact hh,
        by have hne : lam ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
           rw [List.getLast?_eq_some_getLast hne, Option.some.injEq,
             List.getLast_eq_getElem] at hl
           simpa [show lam.length - 1 = n - S.card by omega] using hl⟩⟩ := by
  simp [tripleEquivSigma, hlt.ne]

/-- Finite enumeration instance for `WalkPermTriple n r u` via `tripleEquivSigma`. -/
noncomputable instance instFintypeWalkPermTriple (n : ℕ) (r u : Fin n) :
    Fintype (WalkPermTriple n r u) := by
  classical
  exact Fintype.ofEquiv _ (tripleEquivSigma n r u).symm

/-- Sign `(-1)^i * sign(sigma)` of a configuration triple `(i, lam, S, sigma)`. -/
def tripleSign {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) : ℤˣ :=
  (-1 : ℤˣ) ^ x.i * Equiv.Perm.sign x.sigma

/-- Definitional characterization of `tripleSign`. -/
theorem tripleSign_def {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) :
    tripleSign x = (-1 : ℤˣ) ^ x.i * Equiv.Perm.sign x.sigma := rfl

/-- Weight `(∏ s ∈ S, A s (sigma s)) * walkWeight A lam` of a configuration triple. -/
def tripleWeight {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n} (x : WalkPermTriple n r u) : K :=
  (∏ s : x.S, A s.1 (x.sigma s).1) * walkWeight A x.lam

/-- Definitional characterization of `tripleWeight`. -/
theorem tripleWeight_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n} (x : WalkPermTriple n r u) :
    tripleWeight A x = (∏ s : x.S, A s.1 (x.sigma s).1) * walkWeight A x.lam := rfl

end Configurations

end Papers.arxiv_2111_03771

end
