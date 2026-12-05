/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2105_04353.Reachability

import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

/-!
# Linear and Semilinear Reaction-Sum Closures

Lean 4 formalization under standard Lean axioms of the linear and semilinear closure theory
at the end of Section 3 (`RNs and reachability`, ``, lines 444–490) of Linard
Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`), including a self-contained elementary proof of
the cited Hopcroft–Pansiot non-semilinearity witness (`[22, Lemma 2.8]`).

All linear and semilinear predicates reuse Mathlib's canonical `IsLinearSet` and `IsSemilinearSet`
directly on `Fin n → ℕ`, `Fin n → ℤ`, `(Fin n → ℕ) × (Fin n → ℕ)`, `(Fin n → ℤ) × (Fin n → ℤ)`,
and `ℕ × ℕ`.

## Main declarations

* **Bridge between `ℤ^d` and `ℕ₀^d` formulations**:
  `ReactionNetwork.isLinearSet_iff_exists_fin_sum`, `ReactionNetwork.toIntVecHom`,
  `ReactionNetwork.toIntPairHom`, `ReactionNetwork.isLinearSet_image_toIntVecHom_iff`,
  `ReactionNetwork.isSemilinearSet_image_toIntVecHom_iff`,
  `ReactionNetwork.isLinearSet_image_toIntPairHom_iff`,
  `ReactionNetwork.isSemilinearSet_image_toIntPairHom_iff`.
* **Linear closure examples**: `ReactionNetwork.birthDeathRN`,
  `ReactionNetwork.birthDeathRN_no_zero_equiv`, `ReactionNetwork.rcl_birthDeathRN`,
  `ReactionNetwork.isLinearSet_rcl_birthDeathRN`,
  `ReactionNetwork.isSemilinearSet_rcl_birthDeathRN`, `ReactionNetwork.twoSpeciesSwapRN`,
  `ReactionNetwork.twoSpeciesSwapRN_no_zero_equiv`, `ReactionNetwork.rcl_twoSpeciesSwapRN`,
  `ReactionNetwork.isLinearSet_rcl_twoSpeciesSwapRN`,
  `ReactionNetwork.isSemilinearSet_rcl_twoSpeciesSwapRN`,
  `ReactionNetwork.not_rcl_twoSpeciesSwapRN_subset_closure`.
* **Reactant-slice preservation**: `ReactionNetwork.fstSlice`,
  `ReactionNetwork.isSemilinearSet_fstSlice`,
  `ReactionNetwork.fstSlice_eq_empty_or_isSemilinearSet`,
  `ReactionNetwork.isSemilinearSet_snd_image_fstSlice`.
* **Hopcroft–Pansiot exponential witness & non-semilinear closure**:
  `ReactionNetwork.not_isSemilinearSet_of_sub_exp`, `ReactionNetwork.expSubgraph`,
  `ReactionNetwork.not_isSemilinearSet_expSubgraph`,
  `ReactionNetwork.not_isSemilinearSet_union_of_finite`, `ReactionNetwork.hpVec`,
  `ReactionNetwork.hopcroftPansiotRN`, `ReactionNetwork.isReactionNetwork_hopcroftPansiotRN`,
  `ReactionNetwork.hopcroftPansiotExtRN`, `ReactionNetwork.hopcroftPansiotExtRN_eq_union`,
  `ReactionNetwork.hopcroftPansiotExtRN_no_zero_equiv`,
  `ReactionNetwork.isReactionNetwork_hopcroftPansiotExtRN`,
  `ReactionNetwork.mem_rcl_hopcroftPansiotExtRN_two_pow`,
  `ReactionNetwork.le_two_pow_of_mem_rcl_hopcroftPansiotExtRN`,
  `ReactionNetwork.snd_image_fstSlice_rcl_hopcroftPansiotExtRN`,
  `ReactionNetwork.reachableStates_hopcroftPansiotExtRN_hpVec5`,
  `ReactionNetwork.not_isSemilinearSet_reachableStates_hopcroftPansiotRN`,
  `ReactionNetwork.not_isSemilinearSet_reachableStates_hopcroftPansiotExtRN`,
  `ReactionNetwork.not_isSemilinearSet_rcl_hopcroftPansiotExtRN`,
  `ReactionNetwork.exists_isReactionNetwork_not_isSemilinearSet_rcl`.

## Source correspondence

`sum_arxiv.tex`, Section 3 (``, lines 444–490):
* Lines 444–447 (Parikh linear/semilinear sets in `ℤ^n` vs `ℕ₀^n`):
  `isLinearSet_iff_exists_fin_sum`, `toIntVecHom`, `toIntPairHom`,
  `isLinearSet_image_toIntVecHom_iff`, `isSemilinearSet_image_toIntVecHom_iff`,
  `isLinearSet_image_toIntPairHom_iff`, `isSemilinearSet_image_toIntPairHom_iff`.
* Lines 451–452 (inline birth-death and two-species swap closure examples):
  `birthDeathRN`, `rcl_birthDeathRN`, `isLinearSet_rcl_birthDeathRN`, `twoSpeciesSwapRN`,
  `rcl_twoSpeciesSwapRN`, `isLinearSet_rcl_twoSpeciesSwapRN`,
  `not_rcl_twoSpeciesSwapRN_subset_closure`.
* `` (lines 456–474, Lemma 3.7): `fstSlice`, `isSemilinearSet_fstSlice`,
  `fstSlice_eq_empty_or_isSemilinearSet`, `isSemilinearSet_snd_image_fstSlice`.
* Lines 478–489 (Corollary 3.8 via Hopcroft–Pansiot `[22, Lemma 2.8]`; on line 487,
  `reachableStates hopcroftPansiotExtRN (hpVec 5)` equals `{S₅} ∪ R(S₀ + S₂)` via the 0-step empty
  sequence, whereas `Prod.snd '' fstSlice (rcl hopcroftPansiotExtRN) (hpVec 5)` equals `R(S₀ + S₂)`
  directly since `(0, 0).1 ≠ S₅` and no reaction produces `S₅`):
  `not_isSemilinearSet_of_sub_exp`, `expSubgraph`, `not_isSemilinearSet_expSubgraph`,
  `not_isSemilinearSet_union_of_finite`, `hopcroftPansiotRN`,
  `isReactionNetwork_hopcroftPansiotRN`, `hopcroftPansiotExtRN`, `hopcroftPansiotExtRN_eq_union`,
  `isReactionNetwork_hopcroftPansiotExtRN`, `snd_image_fstSlice_rcl_hopcroftPansiotExtRN`,
  `reachableStates_hopcroftPansiotExtRN_hpVec5`,
  `not_isSemilinearSet_reachableStates_hopcroftPansiotRN`,
  `not_isSemilinearSet_reachableStates_hopcroftPansiotExtRN`,
  `not_isSemilinearSet_rcl_hopcroftPansiotExtRN`,
  `exists_isReactionNetwork_not_isSemilinearSet_rcl`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Tuple-generator characterization and `ℕ₀^d`–`ℤ^d` semilinearity bridge -/

section IntBridge

/-- Tuple-generator characterization of `IsLinearSet`: a subset `s` of an additive commutative
monoid is linear if and only if `s = {x | ∃ lam : Fin k → ℕ, x = b + ∑ i, lam i • p i}` for some
`k : ℕ`, base element `b : M`, and period tuple `p : Fin k → M`. -/
theorem isLinearSet_iff_exists_fin_sum {M : Type*} [AddCommMonoid M] {s : Set M} :
    IsLinearSet s ↔
      ∃ (k : ℕ) (b : M) (p : Fin k → M),
        s = {x | ∃ lam : Fin k → ℕ, x = b + ∑ i : Fin k, lam i • p i} := by
  rw [isLinearSet_iff_exists_fin_addMonoidHom]
  constructor
  · rintro ⟨b, k, f, rfl⟩
    have hfeq (lam : Fin k → ℕ) : f lam = ∑ i : Fin k, lam i • f (Pi.single i 1) := by
      have hlam : lam = ∑ i : Fin k, lam i • Pi.single i (1 : ℕ) := by
        ext j; simp [Pi.single_apply]
      calc
        f lam = f (∑ i : Fin k, lam i • Pi.single i (1 : ℕ)) := congrArg f hlam
        _ = ∑ i : Fin k, lam i • f (Pi.single i 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_nsmul f (lam i) (Pi.single i 1)
    refine ⟨k, b, fun i ↦ f (Pi.single i 1), ?_⟩
    ext x
    simp only [Set.mem_vadd_set, Set.mem_range, vadd_eq_add, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨lam, rfl⟩, h⟩ ↦ ⟨lam, h.symm.trans (congrArg (b + ·) (hfeq lam))⟩,
      fun ⟨lam, h⟩ ↦ ⟨f lam, ⟨lam, rfl⟩, (congrArg (b + ·) (hfeq lam)).trans h.symm⟩⟩
  · rintro ⟨k, b, p, rfl⟩
    let f : (Fin k → ℕ) →+ M :=
      { toFun := fun lam ↦ ∑ i : Fin k, lam i • p i
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib] }
    refine ⟨b, k, f, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, Set.mem_range, vadd_eq_add, f,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact ⟨fun ⟨lam, h⟩ ↦ ⟨_, ⟨lam, rfl⟩, h.symm⟩, fun ⟨_, ⟨lam, rfl⟩, h⟩ ↦ ⟨lam, h.symm⟩⟩

private def natToIntHom (ι : Type*) : (ι → ℕ) →+ (ι → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Nat.cast_add]

private lemma natToIntHom_injective (ι : Type*) : Function.Injective (natToIntHom ι) :=
  fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congr_fun h i)

private lemma mem_range_natToIntHom_iff {ι : Type*} {z : ι → ℤ} :
    z ∈ Set.range (natToIntHom ι) ↔ ∀ i, 0 ≤ z i :=
  ⟨by rintro ⟨x, rfl⟩ i; exact Int.natCast_nonneg (x i),
   fun hz ↦ ⟨fun i ↦ (z i).toNat, funext fun i ↦ Int.toNat_of_nonneg (hz i)⟩⟩

private lemma exists_isLinearSet_eq_image_natToIntHom {ι : Type*} {L : Set (ι → ℤ)}
    (hL : IsLinearSet L) (hrange : L ⊆ Set.range (natToIntHom ι)) :
    ∃ L₀ : Set (ι → ℕ), IsLinearSet L₀ ∧ L = natToIntHom ι '' L₀ := by
  classical
  obtain ⟨b, P, rfl⟩ := isLinearSet_iff.1 hL
  have hb_nonneg : ∀ i, 0 ≤ b i :=
    mem_range_natToIntHom_iff.1 (hrange ⟨0, zero_mem _, add_zero b⟩)
  have hP_nonneg : ∀ p ∈ P, ∀ i, 0 ≤ p i := by
    intro p hp i
    by_contra hlt
    push Not at hlt
    let m : ℕ := (b i).toNat + 1
    have hm_mem : b + m • p ∈ b +ᵥ (AddSubmonoid.closure (P : Set (ι → ℤ)) : Set (ι → ℤ)) :=
      ⟨m • p, nsmul_mem (AddSubmonoid.subset_closure hp) m, rfl⟩
    have hnonneg_m : 0 ≤ (b + m • p) i := (mem_range_natToIntHom_iff.1 (hrange hm_mem)) i
    change 0 ≤ b i + ↑((b i).toNat + 1) * p i at hnonneg_m
    have hbi := hb_nonneg i
    have hmul : (((b i).toNat + 1 : ℕ) : ℤ) * p i ≤ (((b i).toNat + 1 : ℕ) : ℤ) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  let toNatFn : (ι → ℤ) → (ι → ℕ) := fun z i ↦ (z i).toNat
  let P₀ : Finset (ι → ℕ) := P.image toNatFn
  have hb₀ : natToIntHom ι (toNatFn b) = b :=
    funext fun i ↦ Int.toNat_of_nonneg (hb_nonneg i)
  have hP₀ : natToIntHom ι '' (P₀ : Set (ι → ℕ)) = (P : Set (ι → ℤ)) := by
    ext p
    simp only [P₀, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hp ↦ ⟨toNatFn p, ⟨p, hp, rfl⟩,
      funext fun i ↦ Int.toNat_of_nonneg (hP_nonneg p hp i)⟩⟩
    rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have heq : natToIntHom ι (toNatFn r) = r :=
      funext fun i ↦ Int.toNat_of_nonneg (hP_nonneg r hr i)
    rwa [heq]
  refine ⟨toNatFn b +ᵥ (AddSubmonoid.closure (P₀ : Set (ι → ℕ)) : Set (ι → ℕ)),
    isLinearSet_iff.2 ⟨toNatFn b, P₀, rfl⟩, ?_⟩
  rw [Set.image_vadd_distrib, hb₀, ← AddSubmonoid.coe_map, AddMonoidHom.map_mclosure, hP₀]

private lemma isLinearSet_image_natToIntHom_iff {ι : Type*} {S : Set (ι → ℕ)} :
    IsLinearSet (natToIntHom ι '' S) ↔ IsLinearSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image (natToIntHom ι)⟩
  obtain ⟨L₀, hL₀, heq⟩ :=
    exists_isLinearSet_eq_image_natToIntHom h (Set.image_subset_range _ _)
  rwa [(Set.image_eq_image (natToIntHom_injective ι)).1 heq]

private lemma isSemilinearSet_image_natToIntHom_iff {ι : Type*} {S : Set (ι → ℕ)} :
    IsSemilinearSet (natToIntHom ι '' S) ↔ IsSemilinearSet S := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.image (natToIntHom ι)⟩
  obtain ⟨𝒮, hlin, heq⟩ := isSemilinearSet_iff.1 h
  have hsub : ∀ L ∈ 𝒮, L ⊆ Set.range (natToIntHom ι) := fun L hL _ hx ↦
    Set.image_subset_range _ _ (heq ▸ Set.mem_sUnion.2 ⟨L, hL, hx⟩)
  choose! L₀ hL₀ hL₀_eq using fun L (hL : L ∈ 𝒮) ↦
    exists_isLinearSet_eq_image_natToIntHom (hlin L hL) (hsub L hL)
  have himg : natToIntHom ι '' S = natToIntHom ι '' (⋃ L ∈ 𝒮, L₀ L) := by
    rw [heq, Set.sUnion_eq_biUnion, Set.image_iUnion₂]
    exact Set.iUnion₂_congr fun L hL ↦ hL₀_eq L hL
  rw [(Set.image_eq_image (natToIntHom_injective ι)).1 himg]
  exact IsSemilinearSet.biUnion_finset fun L hL ↦ (hL₀ L hL).isSemilinearSet

private lemma isLinearSet_image_addEquiv_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) {s : Set M} : IsLinearSet (e '' s) ↔ IsLinearSet s :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image e.symm, fun h ↦ h.image e⟩

private def prodFinAddEquiv (n : ℕ) (α : Type*) [AddCommMonoid α] :
    ((Fin n → α) × (Fin n → α)) ≃+ (Fin n ⊕ Fin n → α) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv p := by ext i <;> rfl
  right_inv f := by ext (i | i) <;> rfl
  map_add' p q := by ext (i | i) <;> rfl

/-- Canonical additive monoid homomorphism casting stoichiometric vectors in `Fin n → ℕ`
coordinatewise into `Fin n → ℤ`. -/
def toIntVecHom (n : ℕ) : (Fin n → ℕ) →+ (Fin n → ℤ) where
  toFun := toIntVec
  map_zero' := toIntVec_zero
  map_add' := toIntVec_add

lemma toIntVecHom_def (n : ℕ) (x : Fin n → ℕ) : toIntVecHom n x = toIntVec x := rfl

@[simp, grind =]
lemma toIntVecHom_apply {n : ℕ} (x : Fin n → ℕ) : toIntVecHom n x = toIntVec x := rfl

/-- `toIntVecHom n` is injective. -/
theorem toIntVecHom_injective (n : ℕ) : Function.Injective (toIntVecHom n) :=
  toIntVec_injective n

/-- The range of `toIntVecHom n` consists of the coordinatewise non-negative vectors in
`Fin n → ℤ`. -/
theorem range_toIntVecHom (n : ℕ) : Set.range (toIntVecHom n) = {z : Fin n → ℤ | 0 ≤ z} := by
  ext z
  simp only [Set.mem_range, toIntVecHom_apply, Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply]
  exact ⟨fun ⟨x, hx⟩ i ↦ hx ▸ toIntVec_nonneg x i,
    fun hz ↦ ⟨fun i ↦ (z i).toNat, funext fun i ↦ Int.toNat_of_nonneg (hz i)⟩⟩

/-- Canonical additive monoid homomorphism casting reaction pairs in `(Fin n → ℕ) × (Fin n → ℕ)`
coordinatewise into `(Fin n → ℤ) × (Fin n → ℤ)`. -/
def toIntPairHom (n : ℕ) : (Fin n → ℕ) × (Fin n → ℕ) →+ (Fin n → ℤ) × (Fin n → ℤ) where
  toFun r := (toIntVec r.1, toIntVec r.2)
  map_zero' := Prod.ext toIntVec_zero toIntVec_zero
  map_add' r₁ r₂ := Prod.ext (toIntVec_add r₁.1 r₂.1) (toIntVec_add r₁.2 r₂.2)

lemma toIntPairHom_def (n : ℕ) (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    toIntPairHom n r = (toIntVec r.1, toIntVec r.2) := rfl

@[simp, grind =]
lemma toIntPairHom_apply {n : ℕ} (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    toIntPairHom n r = (toIntVec r.1, toIntVec r.2) := rfl

/-- `toIntPairHom n` is injective. -/
theorem toIntPairHom_injective (n : ℕ) : Function.Injective (toIntPairHom n) :=
  fun _ _ h ↦ Prod.ext
    (toIntVec_injective n (congrArg Prod.fst h))
    (toIntVec_injective n (congrArg Prod.snd h))

/-- The range of `toIntPairHom n` consists of the coordinatewise non-negative pairs in
`(Fin n → ℤ) × (Fin n → ℤ)`. -/
theorem range_toIntPairHom (n : ℕ) :
    Set.range (toIntPairHom n) = {z : (Fin n → ℤ) × (Fin n → ℤ) | 0 ≤ z} := by
  ext ⟨z₁, z₂⟩
  simp only [Set.mem_range, toIntPairHom_apply, Prod.mk.injEq, Set.mem_ofPred_eq, Prod.le_def,
    Prod.fst_zero, Prod.snd_zero, Pi.le_def, Pi.zero_apply]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨(fun i ↦ (z₁ i).toNat, fun i ↦ (z₂ i).toNat),
    funext fun i ↦ Int.toNat_of_nonneg (h₁ i), funext fun i ↦ Int.toNat_of_nonneg (h₂ i)⟩⟩
  rintro ⟨r, rfl, rfl⟩
  exact ⟨fun i ↦ toIntVec_nonneg r.1 i, fun i ↦ toIntVec_nonneg r.2 i⟩

/-- A subset `S ⊆ Fin n → ℕ` has linear image in `Fin n → ℤ` if and only if `S` is linear in
`Fin n → ℕ`. -/
@[simp]
theorem isLinearSet_image_toIntVecHom_iff {n : ℕ} {S : Set (Fin n → ℕ)} :
    IsLinearSet (toIntVecHom n '' S) ↔ IsLinearSet S := by
  have heq : (toIntVecHom n : (Fin n → ℕ) → (Fin n → ℤ)) = natToIntHom (Fin n) := rfl
  rw [heq]
  exact isLinearSet_image_natToIntHom_iff

/-- A subset `S ⊆ Fin n → ℕ` has semilinear image in `Fin n → ℤ` if and only if `S` is semilinear
in `Fin n → ℕ`. -/
@[simp]
theorem isSemilinearSet_image_toIntVecHom_iff {n : ℕ} {S : Set (Fin n → ℕ)} :
    IsSemilinearSet (toIntVecHom n '' S) ↔ IsSemilinearSet S := by
  have heq : (toIntVecHom n : (Fin n → ℕ) → (Fin n → ℤ)) = natToIntHom (Fin n) := rfl
  rw [heq]
  exact isSemilinearSet_image_natToIntHom_iff

private lemma image_prodFinAddEquiv_toIntPairHom (n : ℕ) (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    prodFinAddEquiv n ℤ '' (toIntPairHom n '' A) =
      natToIntHom (Fin n ⊕ Fin n) '' (prodFinAddEquiv n ℕ '' A) := by
  ext f
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hcomm : prodFinAddEquiv n ℤ (toIntPairHom n r) =
      natToIntHom (Fin n ⊕ Fin n) (prodFinAddEquiv n ℕ r) := by ext (i | i) <;> rfl
  rw [hcomm]

/-- A subset `A ⊆ (Fin n → ℕ) × (Fin n → ℕ)` has linear image in `(Fin n → ℤ) × (Fin n → ℤ)` if
and only if `A` is linear in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
@[simp]
theorem isLinearSet_image_toIntPairHom_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsLinearSet (toIntPairHom n '' A) ↔ IsLinearSet A := by
  rw [← isLinearSet_image_addEquiv_iff (prodFinAddEquiv n ℤ),
    image_prodFinAddEquiv_toIntPairHom, isLinearSet_image_natToIntHom_iff,
    isLinearSet_image_addEquiv_iff]

/-- A subset `A ⊆ (Fin n → ℕ) × (Fin n → ℕ)` has semilinear image in `(Fin n → ℤ) × (Fin n → ℤ)`
if and only if `A` is semilinear in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
@[simp]
theorem isSemilinearSet_image_toIntPairHom_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsSemilinearSet (toIntPairHom n '' A) ↔ IsSemilinearSet A := by
  rw [← isSemilinearSet_image_iff (prodFinAddEquiv n ℤ),
    image_prodFinAddEquiv_toIntPairHom, isSemilinearSet_image_natToIntHom_iff,
    isSemilinearSet_image_iff]

end IntBridge

/-! ### Inline linear and semilinear closure examples -/

section Examples

/-- The `n`-species reversible birth-death reaction network
`⋃ i : Fin n, {(0, S_i), (S_i, 0)}`. -/
def birthDeathRN (n : ℕ) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  ⋃ i : Fin n, {(0, Pi.single i 1), (Pi.single i 1, 0)}

lemma birthDeathRN_def (n : ℕ) :
    birthDeathRN n = ⋃ i : Fin n, {(0, Pi.single i 1), (Pi.single i 1, 0)} := rfl

@[simp, grind =]
lemma mem_birthDeathRN_iff {n : ℕ} {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ birthDeathRN n ↔ ∃ i : Fin n, r = (0, Pi.single i 1) ∨ r = (Pi.single i 1, 0) := by
  simp [birthDeathRN]

/-- Every generator in `birthDeathRN n` is a genuine reaction not equivalent to `(0, 0)`. -/
theorem birthDeathRN_no_zero_equiv (n : ℕ) : ∀ r ∈ birthDeathRN n, ¬ (r ≈ᵣ (0, 0)) := by
  intro r hr heq
  rw [reactionEquiv_zero_iff] at heq
  obtain ⟨i, rfl | rfl⟩ := mem_birthDeathRN_iff.1 hr <;>
    { have hi := congr_fun heq i; simp at hi }

/-- The reaction-sum closure of `birthDeathRN n` is the full space `Set.univ`. -/
theorem rcl_birthDeathRN (n : ℕ) : rcl (birthDeathRN n) = Set.univ := by
  ext ⟨y, y'⟩
  simp only [Set.mem_univ, iff_true]
  let S_degrade : AddSubmonoid (Fin n → ℕ) :=
    { carrier := {u | (u, 0) ∈ rcl (birthDeathRN n)}
      zero_mem' := zero_mem_rcl (birthDeathRN n)
      add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
        change (u₁ + u₂, 0) ∈ rcl (birthDeathRN n)
        rw [← rsum_of_snd_eq_zero (r₁ := (u₁, 0)) (r₂ := (u₂, 0)) rfl rfl]
        exact rsum_mem_rcl hu₁ hu₂ }
  let S_produce : AddSubmonoid (Fin n → ℕ) :=
    { carrier := {v | (0, v) ∈ rcl (birthDeathRN n)}
      zero_mem' := zero_mem_rcl (birthDeathRN n)
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
        change (0, v₁ + v₂) ∈ rcl (birthDeathRN n)
        rw [← rsum_of_fst_eq_zero (r₁ := (0, v₁)) (r₂ := (0, v₂)) rfl rfl]
        exact rsum_mem_rcl hv₁ hv₂ }
  have hy_decomp (w : Fin n → ℕ) : w = ∑ i : Fin n, w i • Pi.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hy : (y, (0 : Fin n → ℕ)) ∈ rcl (birthDeathRN n) := by
    change y ∈ S_degrade
    rw [hy_decomp y]
    exact sum_mem fun i _ ↦
      nsmul_mem (mem_rcl_of_mem (mem_birthDeathRN_iff.2 ⟨i, Or.inr rfl⟩)) (y i)
  have hy' : ((0 : Fin n → ℕ), y') ∈ rcl (birthDeathRN n) := by
    change y' ∈ S_produce
    rw [hy_decomp y']
    exact sum_mem fun i _ ↦
      nsmul_mem (mem_rcl_of_mem (mem_birthDeathRN_iff.2 ⟨i, Or.inl rfl⟩)) (y' i)
  have hpair : (y, (0 : Fin n → ℕ)) ⊕ᵣ (0, y') = (y, y') := by ext i <;> simp
  exact hpair ▸ rsum_mem_rcl hy hy'

/-- The reaction-sum closure of `birthDeathRN n` is a linear set. -/
theorem isLinearSet_rcl_birthDeathRN (n : ℕ) : IsLinearSet (rcl (birthDeathRN n)) := by
  rw [rcl_birthDeathRN]
  let gens : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
    (Set.range fun i : Fin n ↦ (Pi.single i 1, (0 : Fin n → ℕ))) ∪
      Set.range fun i : Fin n ↦ ((0 : Fin n → ℕ), Pi.single i 1)
  refine ⟨0, gens, (Set.finite_range _).union (Set.finite_range _),
    Set.Subset.antisymm (fun ⟨y, y'⟩ _ ↦ ?_) (Set.subset_univ _)⟩
  simp only [zero_vadd, SetLike.mem_coe]
  have heq : (y, y') =
      (∑ i : Fin n, y i • (Pi.single i 1, (0 : Fin n → ℕ))) +
        ∑ i : Fin n, y' i • ((0 : Fin n → ℕ), Pi.single i 1) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [heq]
  exact add_mem
    (sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)) (y i))
    (sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨i, rfl⟩)) (y' i))

/-- The reaction-sum closure of `birthDeathRN n` is a semilinear set. -/
theorem isSemilinearSet_rcl_birthDeathRN (n : ℕ) : IsSemilinearSet (rcl (birthDeathRN n)) :=
  (isLinearSet_rcl_birthDeathRN n).isSemilinearSet

/-- The two-species reversible isomerization network `{S₁ ↔ S₂}` on `Fin 2`. -/
def twoSpeciesSwapRN : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  {(Pi.single 0 1, Pi.single 1 1), (Pi.single 1 1, Pi.single 0 1)}

lemma twoSpeciesSwapRN_def :
    twoSpeciesSwapRN = {(Pi.single 0 1, Pi.single 1 1), (Pi.single 1 1, Pi.single 0 1)} := rfl

@[simp, grind =]
lemma mem_twoSpeciesSwapRN_iff {r : (Fin 2 → ℕ) × (Fin 2 → ℕ)} :
    r ∈ twoSpeciesSwapRN ↔
      r = (Pi.single 0 1, Pi.single 1 1) ∨ r = (Pi.single 1 1, Pi.single 0 1) := by
  simp [twoSpeciesSwapRN]

/-- Both reactions in `twoSpeciesSwapRN` are genuine reactions not equivalent to `(0, 0)`. -/
theorem twoSpeciesSwapRN_no_zero_equiv : ∀ r ∈ twoSpeciesSwapRN, ¬ (r ≈ᵣ (0, 0)) := by
  rintro r (rfl | rfl) <;> rw [reactionEquiv_zero_iff] <;> intro h <;>
    have h0 := congr_fun h (0 : Fin 2) <;> simp at h0

private lemma ext_fin2 {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  funext ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega

private lemma nsmul_fwd_mem_rcl_twoSpeciesSwapRN (k : ℕ) :
    (k • Pi.single (0 : Fin 2) 1, k • Pi.single (1 : Fin 2) 1) ∈ rcl twoSpeciesSwapRN := by
  induction k with
  | zero => simpa using zero_mem_rcl twoSpeciesSwapRN
  | succ k ih =>
    have h1 := mem_rcl_of_mem (A := twoSpeciesSwapRN) (Or.inl rfl)
    have hsum : (k • Pi.single (0 : Fin 2) 1, k • Pi.single (1 : Fin 2) 1) ⊕ᵣ
        (Pi.single 0 1, Pi.single 1 1) = ((k + 1) • Pi.single 0 1, (k + 1) • Pi.single 1 1) :=
      Prod.ext (ext_fin2 (by simp) (by simp)) (ext_fin2 (by simp) (by simp [Nat.add_comm]))
    exact hsum ▸ rsum_mem_rcl ih h1

private lemma nsmul_bwd_mem_rcl_twoSpeciesSwapRN (k : ℕ) :
    (k • Pi.single (1 : Fin 2) 1, k • Pi.single (0 : Fin 2) 1) ∈ rcl twoSpeciesSwapRN := by
  induction k with
  | zero => simpa using zero_mem_rcl twoSpeciesSwapRN
  | succ k ih =>
    have h1 := mem_rcl_of_mem (A := twoSpeciesSwapRN) (Or.inr rfl)
    have hsum : (k • Pi.single (1 : Fin 2) 1, k • Pi.single (0 : Fin 2) 1) ⊕ᵣ
        (Pi.single 1 1, Pi.single 0 1) = ((k + 1) • Pi.single 1 1, (k + 1) • Pi.single 0 1) :=
      Prod.ext (ext_fin2 (by simp) (by simp)) (ext_fin2 (by simp [Nat.add_comm]) (by simp))
    exact hsum ▸ rsum_mem_rcl ih h1

/-- Explicit 4-generator linear-set description of `rcl twoSpeciesSwapRN`:
`cl({S₁ ↔ S₂}) = {λ₁(1,0,0,1) + λ₂(0,1,1,0) + λ₃(1,0,1,0) + λ₄(0,1,0,1) | λᵢ ∈ ℕ}`. -/
theorem rcl_twoSpeciesSwapRN :
    rcl twoSpeciesSwapRN =
      {r | ∃ l₁ l₂ l₃ l₄ : ℕ,
        r = l₁ • (Pi.single 0 1, Pi.single 1 1) +
          l₂ • (Pi.single 1 1, Pi.single 0 1) +
          l₃ • (Pi.single 0 1, Pi.single 0 1) +
          l₄ • (Pi.single 1 1, Pi.single 1 1)} := by
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hr
    have hcons : r.1 0 + r.1 1 = r.2 0 + r.2 1 := by
      obtain ⟨rs, hrs, rfl⟩ := mem_rcl_iff.1 hr
      clear hr
      induction rs with
      | nil => simp
      | cons s tail ih =>
        have hs_cons : s.1 0 + s.1 1 = s.2 0 + s.2 1 := by
          rcases mem_twoSpeciesSwapRN_iff.1 (hrs s List.mem_cons_self) with rfl | rfl <;> simp
        have htail_cons := ih fun t ht ↦ hrs t (List.mem_cons_of_mem s ht)
        simp only [rsumList_cons, rsum_fst_apply, rsum_snd_apply]
        omega
    by_cases hle : r.2 0 ≤ r.1 0
    · refine ⟨r.1 0 - r.2 0, 0, r.2 0, r.1 1, Prod.ext (ext_fin2 ?_ (by simp))
        (ext_fin2 (by simp) ?_)⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        omega
    · refine ⟨0, r.2 0 - r.1 0, r.1 0, r.2 1, Prod.ext (ext_fin2 (by simp) ?_)
        (ext_fin2 ?_ (by simp))⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        omega
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
  · rintro ⟨l₁, l₂, l₃, l₄, rfl⟩
    let r₀ : (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
      l₁ • (Pi.single 0 1, Pi.single 1 1) +
        l₂ • (Pi.single 1 1, Pi.single 0 1) +
        l₃ • (Pi.single 0 1, Pi.single 0 1) +
        l₄ • (Pi.single 1 1, Pi.single 1 1)
    change r₀ ∈ rcl twoSpeciesSwapRN
    have hcons : r₀.1 0 + r₀.1 1 = r₀.2 0 + r₀.2 1 := by
      simp only [r₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
    have hu₁ := nsmul_fwd_mem_rcl_twoSpeciesSwapRN (r₀.1 0)
    have hu₂ := nsmul_bwd_mem_rcl_twoSpeciesSwapRN (r₀.1 0 + r₀.1 1)
    have hu₃ := nsmul_fwd_mem_rcl_twoSpeciesSwapRN (r₀.2 1)
    have hprod :
        (((r₀.1 0 • Pi.single (0 : Fin 2) 1, r₀.1 0 • Pi.single (1 : Fin 2) 1) ⊕ᵣ
          ((r₀.1 0 + r₀.1 1) • Pi.single 1 1, (r₀.1 0 + r₀.1 1) • Pi.single 0 1)) ⊕ᵣ
          (r₀.2 1 • Pi.single 0 1, r₀.2 1 • Pi.single 1 1)) = r₀ := by
      refine Prod.ext (ext_fin2 ?_ (by simp)) (ext_fin2 ?_ (by simp))
      · simp only [rsum_fst_apply, rsum_snd_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      · simp only [rsum_snd_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
    exact hprod ▸ rsum_mem_rcl (rsum_mem_rcl hu₁ hu₂) hu₃

/-- The reaction-sum closure `rcl twoSpeciesSwapRN` is a linear set. -/
theorem isLinearSet_rcl_twoSpeciesSwapRN : IsLinearSet (rcl twoSpeciesSwapRN) := by
  rw [rcl_twoSpeciesSwapRN, isLinearSet_iff_exists_fin_sum]
  let p : Fin 4 → (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
    fun i ↦ match i with
      | 0 => (Pi.single 0 1, Pi.single 1 1)
      | 1 => (Pi.single 1 1, Pi.single 0 1)
      | 2 => (Pi.single 0 1, Pi.single 0 1)
      | 3 => (Pi.single 1 1, Pi.single 1 1)
  refine ⟨4, 0, p, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨l₁, l₂, l₃, l₄, rfl⟩
    refine ⟨fun i ↦ match i with | 0 => l₁ | 1 => l₂ | 2 => l₃ | 3 => l₄, ?_⟩
    exact Prod.ext (by simp [Fin.sum_univ_four, p, add_assoc])
      (by simp [Fin.sum_univ_four, p, add_assoc])
  · rintro ⟨lam, rfl⟩
    refine ⟨lam 0, lam 1, lam 2, lam 3, ?_⟩
    exact Prod.ext (by simp [Fin.sum_univ_four, p, add_assoc])
      (by simp [Fin.sum_univ_four, p, add_assoc])

/-- The reaction-sum closure `rcl twoSpeciesSwapRN` is a semilinear set. -/
theorem isSemilinearSet_rcl_twoSpeciesSwapRN : IsSemilinearSet (rcl twoSpeciesSwapRN) :=
  isLinearSet_rcl_twoSpeciesSwapRN.isSemilinearSet

/-- `rcl twoSpeciesSwapRN` is not contained in the componentwise additive submonoid closure of
`twoSpeciesSwapRN` (witnessed by `(S₁, S₁) = (S₁ → S₂) ⊕ᵣ (S₂ → S₁)`). -/
theorem not_rcl_twoSpeciesSwapRN_subset_closure :
    ¬ rcl twoSpeciesSwapRN ⊆
      (AddSubmonoid.closure twoSpeciesSwapRN : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ))) := by
  intro hsub
  have hdiag_mem : (Pi.single (0 : Fin 2) 1, Pi.single (0 : Fin 2) 1) ∈ rcl twoSpeciesSwapRN := by
    have hf := mem_rcl_of_mem (A := twoSpeciesSwapRN) (Or.inl rfl)
    have hb := mem_rcl_of_mem (A := twoSpeciesSwapRN) (Or.inr rfl)
    have hsum :
        (Pi.single (0 : Fin 2) 1, Pi.single (1 : Fin 2) 1) ⊕ᵣ
          (Pi.single 1 1, Pi.single 0 1) = (Pi.single 0 1, Pi.single 0 1) :=
      Prod.ext (ext_fin2 (by simp) (by simp)) (ext_fin2 (by simp) (by simp))
    exact hsum ▸ rsum_mem_rcl hf hb
  have hcl_inv : ∀ r ∈ AddSubmonoid.closure twoSpeciesSwapRN, r.1 0 = r.2 1 := by
    intro r hr
    induction hr using AddSubmonoid.closure_induction with
    | mem s hs => rcases mem_twoSpeciesSwapRN_iff.1 hs with rfl | rfl <;> simp
    | zero => simp
    | add u v _ _ ihu ihv => simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ihu, ihv]
  have hbad := hcl_inv _ (hsub hdiag_mem)
  simp at hbad

end Examples

/-! ### Reactant-slice preservation of semilinearity -/

section FstSlice

/-- Reactant slice `A_x = {r ∈ A | r.1 = x}` of a set `A` of reaction pairs at `x : Fin n → ℕ`. -/
def fstSlice {n : ℕ} (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {r ∈ A | r.1 = x}

lemma fstSlice_def {n : ℕ} (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    fstSlice A x = {r ∈ A | r.1 = x} := rfl

@[simp, grind =]
lemma mem_fstSlice_iff {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x : Fin n → ℕ}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ fstSlice A x ↔ r ∈ A ∧ r.1 = x := Iff.rfl

/-- `fstSlice A x` is the intersection of `A` with the coordinate fiber `{r | r.1 = x}`. -/
lemma fstSlice_eq_inter {n : ℕ} (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    fstSlice A x = A ∩ {r | r.1 = x} := rfl

/-- Projecting `fstSlice A x` onto the product coordinate yields `{b | (x, b) ∈ A}`. -/
@[simp]
lemma snd_image_fstSlice {n : ℕ} (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    Prod.snd '' fstSlice A x = {b | (x, b) ∈ A} := by
  ext b
  simp only [Set.mem_image, mem_fstSlice_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨a, b'⟩, ⟨ha, ha_eq⟩, hb_eq⟩ ↦ ha_eq ▸ hb_eq ▸ ha, fun h ↦ ⟨(x, b), ⟨h, rfl⟩, rfl⟩⟩

private lemma isLinearSet_setOf_fst_eq {n : ℕ} (x : Fin n → ℕ) :
    IsLinearSet {r : (Fin n → ℕ) × (Fin n → ℕ) | r.1 = x} := by
  let P : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
    Set.range fun i : Fin n ↦ ((0 : Fin n → ℕ), Pi.single i 1)
  have hcl_fst : ∀ u ∈ AddSubmonoid.closure P, u.1 = 0 := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem _ hp => rcases hp with ⟨_, rfl⟩; rfl
    | zero => rfl
    | add _ _ _ _ ihp ihq => simp [ihp, ihq]
  refine ⟨(x, 0), P, Set.finite_range _, ?_⟩
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro rfl
    refine ⟨(0, b), ?_, by simp⟩
    have hb : ((0 : Fin n → ℕ), b) = ∑ i : Fin n, b i • ((0 : Fin n → ℕ), Pi.single i 1) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [hb]
    exact sum_mem fun i _ ↦
      nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range.2 ⟨i, rfl⟩)) (b i)
  · rintro ⟨u, hu, heq⟩
    have hfst := congrArg Prod.fst heq
    simpa [hcl_fst u hu] using hfst.symm

/-- If `A ⊆ (Fin n → ℕ) × (Fin n → ℕ)` is semilinear, then its reactant slice
`fstSlice A x = {r ∈ A | r.1 = x}` is semilinear for every `x : Fin n → ℕ`. -/
theorem isSemilinearSet_fstSlice {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hA : IsSemilinearSet A) (x : Fin n → ℕ) :
    IsSemilinearSet (fstSlice A x) := by
  rw [fstSlice_eq_inter]
  exact hA.inter (isLinearSet_setOf_fst_eq x).isSemilinearSet

/-- Disjunctive reactant-slice theorem: for semilinear `A ⊆ (Fin n → ℕ) × (Fin n → ℕ)` and any
`x : Fin n → ℕ`, the slice `fstSlice A x` is either empty or nonempty and semilinear. -/
theorem fstSlice_eq_empty_or_isSemilinearSet {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hA : IsSemilinearSet A) (x : Fin n → ℕ) :
    fstSlice A x = ∅ ∨ (fstSlice A x).Nonempty ∧ IsSemilinearSet (fstSlice A x) := by
  rcases (fstSlice A x).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, isSemilinearSet_fstSlice hA x⟩

/-- If `A ⊆ (Fin n → ℕ) × (Fin n → ℕ)` is semilinear, then `{b | (x, b) ∈ A}` (the second-factor
projection of `fstSlice A x`) is semilinear in `Fin n → ℕ`. -/
theorem isSemilinearSet_snd_image_fstSlice {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hA : IsSemilinearSet A) (x : Fin n → ℕ) :
    IsSemilinearSet (Prod.snd '' fstSlice A x) :=
  (isSemilinearSet_fstSlice hA x).image (AddMonoidHom.snd (Fin n → ℕ) (Fin n → ℕ))

end FstSlice

/-! ### Hopcroft–Pansiot exponential witness and non-semilinearity of reaction-sum closures -/

section HopcroftPansiot

private lemma sq_succ_lt_two_pow {n : ℕ} (hn : 6 ≤ n) : (n + 1) * (n + 1) < 2 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => decide
  | succ d ih =>
    let k : ℕ := 6 + d + 1
    have hmul : 3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hpow : 2 ^ (6 + (d + 1)) = 2 * 2 ^ (6 + d) := by rw [← Nat.add_assoc, Nat.pow_succ']
    change (k + 1) * (k + 1) < 2 ^ (6 + (d + 1))
    rw [hpow]; change k * k < 2 ^ (6 + d) at ih; omega

private lemma exists_gt_linear_two_pow (B M : ℕ) : ∃ c : ℕ, B + M * c < 2 ^ c := by
  let c : ℕ := max 6 (B + M + 1)
  have hcBM : B + M + 1 ≤ c := le_max_right 6 (B + M + 1)
  have hMc : M * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
  have hsq : (c + 1) * (c + 1) < 2 ^ c := sq_succ_lt_two_pow (le_max_left 6 (B + M + 1))
  have hexp : (c + 1) * (c + 1) = c * c + c + c + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc]
  exact ⟨c, by omega⟩

private lemma exists_linear_upper_bound_of_isLinearSet_of_sub_exp {L : Set (ℕ × ℕ)}
    (hL : IsLinearSet L) (hub : ∀ p ∈ L, p.1 ≤ 2 ^ p.2) :
    ∃ B M : ℕ, ∀ x ∈ L, x.1 ≤ B + M * x.2 := by
  obtain ⟨a, P, rfl⟩ := isLinearSet_iff.1 hL
  let M : ℕ := P.sup Prod.fst
  refine ⟨a.1, M, ?_⟩
  have hP_bound : ∀ p ∈ P, p.1 ≤ M * p.2 := by
    intro p hp
    by_cases hp2 : p.2 = 0
    · have hp1 : p.1 = 0 := by
        by_contra hne
        let m : ℕ := 2 ^ a.2 + 1
        have hm_mem : a + m • p ∈ a +ᵥ (AddSubmonoid.closure (P : Set (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
          ⟨m • p, nsmul_mem (AddSubmonoid.subset_closure hp) m, rfl⟩
        have hle : (a + m • p).1 ≤ 2 ^ (a + m • p).2 := hub _ hm_mem
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          hp2, Nat.mul_zero, Nat.add_zero] at hle
        have hm_le : m ≤ m * p.1 := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hne)
        omega
      simp [hp1, hp2]
    · exact (Finset.le_sup (f := Prod.fst) hp).trans
        (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero hp2))
  have hcl_bound : ∀ u ∈ AddSubmonoid.closure (P : Set (ℕ × ℕ)), u.1 ≤ M * u.2 := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem p hp => exact hP_bound p hp
    | zero => simp
    | add u v _ _ ihu ihv => simp only [Prod.fst_add, Prod.snd_add, Nat.mul_add]; omega
  rintro x ⟨u, hu, rfl⟩
  have hu_le := hcl_bound u hu
  have hmul_le := Nat.mul_le_mul_left M (Nat.le_add_left u.2 a.2)
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add]
  omega

/-- No subset `T ⊆ ℕ × ℕ` bounded above by `p.1 ≤ 2 ^ p.2` and containing `(2 ^ c, c)` for every
`c : ℕ` can be a semilinear set. -/
theorem not_isSemilinearSet_of_sub_exp {T : Set (ℕ × ℕ)}
    (hub : ∀ p ∈ T, p.1 ≤ 2 ^ p.2) (hlb : ∀ c : ℕ, (2 ^ c, c) ∈ T) :
    ¬ IsSemilinearSet T := by
  classical
  intro hT
  obtain ⟨S, hlin, hTeq⟩ := isSemilinearSet_iff.1 hT
  have hsub : ∀ t ∈ S, ∀ p ∈ t, p.1 ≤ 2 ^ p.2 := fun t ht p hp ↦
    hub p (hTeq ▸ Set.mem_sUnion.2 ⟨t, ht, hp⟩)
  choose! B_fn M_fn hBM using fun t (ht : t ∈ S) ↦
    exists_linear_upper_bound_of_isLinearSet_of_sub_exp (hlin t ht) (hsub t ht)
  obtain ⟨c, hc_gt⟩ := exists_gt_linear_two_pow (S.sup B_fn) (S.sup M_fn)
  obtain ⟨t, htS, hct⟩ := Set.mem_sUnion.1 (hTeq ▸ hlb c)
  have hbound : 2 ^ c ≤ B_fn t + M_fn t * c := hBM t htS (2 ^ c, c) hct
  have hB : B_fn t ≤ S.sup B_fn := Finset.le_sup htS
  have hMc : M_fn t * c ≤ S.sup M_fn * c := Nat.mul_le_mul_right c (Finset.le_sup htS)
  omega

/-- The exponential subgraph `{(k, c) ∈ ℕ × ℕ | 1 ≤ k ∧ k ≤ 2 ^ c}` arising in the
Hopcroft–Pansiot vector addition system. -/
def expSubgraph : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ 2 ^ p.2}

lemma expSubgraph_def : expSubgraph = {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ 2 ^ p.2} := rfl

@[simp, grind =]
lemma mem_expSubgraph_iff {p : ℕ × ℕ} : p ∈ expSubgraph ↔ 1 ≤ p.1 ∧ p.1 ≤ 2 ^ p.2 := Iff.rfl

/-- The exponential subgraph `{(k, c) ∈ ℕ × ℕ | 1 ≤ k ∧ k ≤ 2 ^ c}` is not semilinear. -/
theorem not_isSemilinearSet_expSubgraph : ¬ IsSemilinearSet expSubgraph :=
  not_isSemilinearSet_of_sub_exp (fun _ hp ↦ hp.2) (fun _ ↦ ⟨Nat.one_le_two_pow, le_rfl⟩)

/-- The union of a finite set `F` with a non-semilinear set `S` in `Fin n → ℕ` is
non-semilinear. -/
theorem not_isSemilinearSet_union_of_finite {n : ℕ} {F S : Set (Fin n → ℕ)}
    (hF : F.Finite) (hS : ¬ IsSemilinearSet S) : ¬ IsSemilinearSet (F ∪ S) := by
  intro hFS
  apply hS
  have hSF : (S ∩ F).Finite := hF.subset Set.inter_subset_right
  have heq : S = ((F ∪ S) \ F) ∪ (S ∩ F) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    by_cases hx : x ∈ F
    · exact ⟨fun hs ↦ Or.inr ⟨hs, hx⟩, fun h ↦ h.elim (fun h₁ ↦ absurd hx h₁.2) And.left⟩
    · exact ⟨fun hs ↦ Or.inl ⟨Or.inr hs, hx⟩,
        fun h ↦ h.elim (fun h₁ ↦ h₁.1.resolve_left hx) (fun h₂ ↦ absurd h₂.2 hx)⟩
  rw [heq]
  exact (hFS.sdiff (IsSemilinearSet.of_finite hF)).union (IsSemilinearSet.of_finite hSF)

/-- Unit stoichiometric basis vector `Pi.single i 1` in the 6-species state space `Fin 6 → ℕ`. -/
def hpVec (i : Fin 6) : Fin 6 → ℕ := Pi.single i 1

lemma hpVec_def (i : Fin 6) : hpVec i = Pi.single i 1 := rfl

@[simp, grind =]
lemma hpVec_apply (i j : Fin 6) : hpVec i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℕ) j

/-- The 6-species 4-reaction Hopcroft–Pansiot reaction network `R` consisting of
`S₀ + S₂ → S₀ + S₁`, `S₀ → S₃`, `S₃ + S₁ → S₃ + 2 S₂`, and `S₃ → S₀ + S₄`. -/
def hopcroftPansiotRN : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(hpVec 0 + hpVec 2, hpVec 0 + hpVec 1),
   (hpVec 0, hpVec 3),
   (hpVec 3 + hpVec 1, hpVec 3 + 2 • hpVec 2),
   (hpVec 3, hpVec 0 + hpVec 4)}

lemma hopcroftPansiotRN_def :
    hopcroftPansiotRN =
      {(hpVec 0 + hpVec 2, hpVec 0 + hpVec 1),
       (hpVec 0, hpVec 3),
       (hpVec 3 + hpVec 1, hpVec 3 + 2 • hpVec 2),
       (hpVec 3, hpVec 0 + hpVec 4)} := rfl

/-- `hopcroftPansiotRN` is a reaction network (`IsReactionNetwork`). -/
theorem isReactionNetwork_hopcroftPansiotRN : IsReactionNetwork hopcroftPansiotRN := by
  rintro r (rfl | rfl | rfl | rfl) <;> rw [reactionEquiv_zero_iff] <;> intro h
  · have h2 := congr_fun h 2; simp at h2
  · have h0 := congr_fun h 0; simp at h0
  · have h1 := congr_fun h 1; simp at h1
  · have h3 := congr_fun h 3; simp at h3

/-- The 6-species extended Hopcroft–Pansiot reaction network `R̃` consisting of
`S₀ + S₂ → S₀ + S₁`, `S₀ → S₃`, `S₃ + S₁ → S₃ + 2 S₂`, `S₃ → S₀ + S₄`, and `S₅ → S₀ + S₂`. -/
def hopcroftPansiotExtRN : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(hpVec 0 + hpVec 2, hpVec 0 + hpVec 1),
   (hpVec 0, hpVec 3),
   (hpVec 3 + hpVec 1, hpVec 3 + 2 • hpVec 2),
   (hpVec 3, hpVec 0 + hpVec 4),
   (hpVec 5, hpVec 0 + hpVec 2)}

lemma hopcroftPansiotExtRN_def :
    hopcroftPansiotExtRN =
      {(hpVec 0 + hpVec 2, hpVec 0 + hpVec 1),
       (hpVec 0, hpVec 3),
       (hpVec 3 + hpVec 1, hpVec 3 + 2 • hpVec 2),
       (hpVec 3, hpVec 0 + hpVec 4),
       (hpVec 5, hpVec 0 + hpVec 2)} := rfl

/-- `hopcroftPansiotExtRN` is obtained from `hopcroftPansiotRN` by adjoining the initializing
reaction `S₅ → S₀ + S₂`. -/
theorem hopcroftPansiotExtRN_eq_union :
    hopcroftPansiotExtRN = {(hpVec 5, hpVec 0 + hpVec 2)} ∪ hopcroftPansiotRN := by
  ext r
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [hopcroftPansiotRN_def]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [hopcroftPansiotExtRN_def]

private lemma hopcroftPansiotRN_subset_ext : hopcroftPansiotRN ⊆ hopcroftPansiotExtRN := by
  rw [hopcroftPansiotExtRN_eq_union]
  exact Set.subset_union_right

/-- Every reaction in `hopcroftPansiotExtRN` is non-diagonal (`¬ (r ≈ᵣ (0, 0))`). -/
theorem hopcroftPansiotExtRN_no_zero_equiv :
    ∀ r ∈ hopcroftPansiotExtRN, ¬ (r ≈ᵣ (0, 0)) := by
  rintro r (rfl | rfl | rfl | rfl | rfl) <;> rw [reactionEquiv_zero_iff] <;> intro h
  · have h2 := congr_fun h 2; simp at h2
  · have h0 := congr_fun h 0; simp at h0
  · have h1 := congr_fun h 1; simp at h1
  · have h3 := congr_fun h 3; simp at h3
  · have h5 := congr_fun h 5; simp at h5

private lemma ext_fin6 {α : Type*} {f g : Fin 6 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | _ + 6 => omega

private def HPInv (x : Fin 6 → ℕ) : Prop :=
  x = hpVec 5 ∨
    (x 5 = 0 ∧ x 0 + x 3 = 1 ∧
      (x 0 = 1 → x 1 + x 2 ≤ 2 ^ x 4) ∧
      (x 3 = 1 → 2 * x 1 + x 2 ≤ 2 ^ (x 4 + 1)))

private lemma hpInv_step {x : Fin 6 → ℕ} {r : (Fin 6 → ℕ) × (Fin 6 → ℕ)}
    (hr : r ∈ hopcroftPansiotExtRN) (hle : r.1 ≤ x) (hx : HPInv x) :
    HPInv (x - r.1 + r.2) := by
  rcases hx with rfl | ⟨hx5, hx03, hx0_bound, hx3_bound⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h0 := hle 0; simp at h0
    · have h0 := hle 0; simp at h0
    · have h3 := hle 3; simp at h3
    · have h3 := hle 3; simp at h3
    · exact Or.inr ⟨by simp, by simp, fun _ ↦ by simp, fun h3 ↦ by simp at h3⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · have hle0 := hle 0; have hle2 := hle 2
      simp only [Pi.add_apply, hpVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hle0 hle2
      have hbound := hx0_bound (by omega)
      refine Or.inr ?_
      simp only [Pi.add_apply, Pi.sub_apply, hpVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        Nat.add_zero, Nat.sub_zero]
      exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have hle0 := hle 0
      simp only [hpVec_apply, ↓reduceIte, Fin.isValue] at hle0
      have hbound := hx0_bound (by omega)
      have hpow : 2 ^ (x 4 + 1) = 2 * 2 ^ x 4 := Nat.pow_succ'
      refine Or.inr ?_
      simp only [Pi.add_apply, Pi.sub_apply, hpVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        Nat.add_zero, Nat.sub_zero]
      exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have hle3 := hle 3; have hle1 := hle 1
      simp only [Pi.add_apply, hpVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hle3 hle1
      have hbound := hx3_bound (by omega)
      refine Or.inr ?_
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpVec_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_zero]
      exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have hle3 := hle 3
      simp only [hpVec_apply, ↓reduceIte, Fin.isValue] at hle3
      have hbound := hx3_bound (by omega)
      refine Or.inr ?_
      simp only [Pi.add_apply, Pi.sub_apply, hpVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        Nat.add_zero, Nat.zero_add, Nat.sub_zero]
      exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have hle5 := hle 5
      simp only [hpVec_apply, ↓reduceIte, Fin.isValue] at hle5
      omega

private lemma hpInv_of_rsumList_fst_le :
    ∀ (rs : List ((Fin 6 → ℕ) × (Fin 6 → ℕ))) (x x' : Fin 6 → ℕ),
      (∀ s ∈ rs, s ∈ hopcroftPansiotExtRN) →
      (rsumList rs).1 ≤ x →
      toIntVec x' = toIntVec x + (rs.map netGain).sum →
      HPInv x →
      HPInv x'
  | [], _, _, _, _, hgain, hx => by
    simp only [List.map_nil, List.sum_nil, add_zero, toIntVec_inj] at hgain
    exact hgain ▸ hx
  | r :: tail, x, x', hrs, hle, hgain, hx => by
    rw [rsumList_cons, rsum_fst_le_iff] at hle
    obtain ⟨hr_le, htail_le_int⟩ := hle
    let x₁ : Fin 6 → ℕ := x - r.1 + r.2
    have hx₁_int : toIntVec x₁ = toIntVec x + netGain r := by
      ext i
      have hi : r.1 i ≤ x i := hr_le i
      simp only [x₁, toIntVec_apply, Pi.add_apply, Pi.sub_apply, netGain_apply]
      omega
    have hgain_tail : toIntVec x' = toIntVec x₁ + (tail.map netGain).sum := by
      rwa [List.map_cons, List.sum_cons, ← add_assoc, ← hx₁_int] at hgain
    exact hpInv_of_rsumList_fst_le tail x₁ x'
      (fun s hs ↦ hrs s (List.mem_cons_of_mem r hs))
      (toIntVec_le_iff.1 (hx₁_int ▸ htail_le_int))
      hgain_tail (hpInv_step (hrs r List.mem_cons_self) hr_le hx)

private lemma hpInv_of_mem_rcl_hopcroftPansiotExtRN {y' : Fin 6 → ℕ}
    (hmem : (hpVec 5, y') ∈ rcl hopcroftPansiotExtRN) : HPInv y' := by
  obtain ⟨rs, hrs, hsum⟩ := mem_rcl_iff.1 hmem
  have hfst : (rsumList rs).1 ≤ hpVec 5 := by rw [hsum]
  have hnet : netGain (rsumList rs) = netGain (hpVec 5, y') := congrArg netGain hsum
  rw [netGain_rsumList, netGain_mk] at hnet
  have hy'_int : toIntVec y' = toIntVec (hpVec 5) + (rs.map netGain).sum := by
    ext i
    have hi := congr_fun hnet i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    omega
  exact hpInv_of_rsumList_fst_le rs (hpVec 5) y' hrs hfst hy'_int (Or.inl rfl)

/-- Every reaction `(S₅, y') ∈ rcl hopcroftPansiotExtRN` whose product `y'` has `y' 0 = 1` and
`y' 5 = 0` satisfies the exponential bound `y' 1 + y' 2 ≤ 2 ^ (y' 4)`. -/
theorem le_two_pow_of_mem_rcl_hopcroftPansiotExtRN {y' : Fin 6 → ℕ}
    (hmem : (hpVec 5, y') ∈ rcl hopcroftPansiotExtRN) (hy0 : y' 0 = 1) (hy5 : y' 5 = 0) :
    y' 1 + y' 2 ≤ 2 ^ y' 4 := by
  rcases hpInv_of_mem_rcl_hopcroftPansiotExtRN hmem with heq | ⟨_, _, h0, _⟩
  · have h5 := congr_fun heq 5
    simp [hy5] at h5
  · exact h0 hy0

private lemma move_iter_mem_rcl_hopcroftPansiotExtRN {m : ℕ} (hm : 1 ≤ m) :
    (hpVec 0 + m • hpVec 2, hpVec 0 + m • hpVec 1) ∈ rcl hopcroftPansiotExtRN := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [Nat.add_comm 1 d]
  induction d with
  | zero => simpa using mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inl rfl)
  | succ d ih =>
    have hstep := mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inl rfl)
    have hprod : (hpVec 0 + (d + 1) • hpVec 2, hpVec 0 + (d + 1) • hpVec 1) ⊕ᵣ
        (hpVec 0 + hpVec 2, hpVec 0 + hpVec 1) =
        (hpVec 0 + (d + 2) • hpVec 2, hpVec 0 + (d + 2) • hpVec 1) := by
      refine Prod.ext
        (ext_fin6 (by simp) (by simp) (by simp [Nat.add_assoc]) (by simp) (by simp) (by simp))
        (ext_fin6 (by simp) ?_ (by simp) (by simp) (by simp) (by simp))
      simp only [rsum_snd_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpVec_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]; omega
    exact hprod ▸ rsum_mem_rcl ih hstep

private lemma dbl_iter_mem_rcl_hopcroftPansiotExtRN {m : ℕ} (hm : 1 ≤ m) :
    (hpVec 3 + m • hpVec 1, hpVec 3 + (2 * m) • hpVec 2) ∈ rcl hopcroftPansiotExtRN := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [Nat.add_comm 1 d]
  induction d with
  | zero =>
    simpa using mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inr (Or.inr (Or.inl rfl)))
  | succ d ih =>
    have hstep := mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inr (Or.inr (Or.inl rfl)))
    have hprod : (hpVec 3 + (d + 1) • hpVec 1, hpVec 3 + (2 * (d + 1)) • hpVec 2) ⊕ᵣ
        (hpVec 3 + hpVec 1, hpVec 3 + 2 • hpVec 2) =
        (hpVec 3 + (d + 2) • hpVec 1, hpVec 3 + (2 * (d + 2)) • hpVec 2) := by
      refine Prod.ext
        (ext_fin6 (by simp) (by simp [Nat.add_assoc]) (by simp) (by simp) (by simp) (by simp))
        (ext_fin6 (by simp) (by simp) ?_ (by simp) (by simp) (by simp))
      simp only [rsum_snd_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpVec_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]; omega
    exact hprod ▸ rsum_mem_rcl ih hstep

private lemma cycle_mem_rcl_hopcroftPansiotExtRN {m : ℕ} (hm : 1 ≤ m) :
    (hpVec 0 + m • hpVec 2, hpVec 0 + (2 * m) • hpVec 2 + hpVec 4) ∈ rcl hopcroftPansiotExtRN := by
  have hu₁ := move_iter_mem_rcl_hopcroftPansiotExtRN hm
  have hu₂ := mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inr (Or.inl rfl))
  have hu₃ := dbl_iter_mem_rcl_hopcroftPansiotExtRN hm
  have hu₄ := mem_rcl_of_mem (A := hopcroftPansiotExtRN) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hprod : (((hpVec 0 + m • hpVec 2, hpVec 0 + m • hpVec 1) ⊕ᵣ (hpVec 0, hpVec 3)) ⊕ᵣ
      (hpVec 3 + m • hpVec 1, hpVec 3 + (2 * m) • hpVec 2)) ⊕ᵣ (hpVec 3, hpVec 0 + hpVec 4) =
      (hpVec 0 + m • hpVec 2, hpVec 0 + (2 * m) • hpVec 2 + hpVec 4) :=
    Prod.ext
      (ext_fin6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      (ext_fin6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  exact hprod ▸ rsum_mem_rcl (rsum_mem_rcl (rsum_mem_rcl hu₁ hu₂) hu₃) hu₄

/-- Exact exponential family inside `rcl hopcroftPansiotExtRN`: for every `c : ℕ`,
`(S₅, S₀ + 2^c S₂ + c S₄)` belongs to `rcl hopcroftPansiotExtRN`. -/
theorem mem_rcl_hopcroftPansiotExtRN_two_pow (c : ℕ) :
    (hpVec 5, hpVec 0 + (2 ^ c) • hpVec 2 + c • hpVec 4) ∈ rcl hopcroftPansiotExtRN := by
  induction c with
  | zero =>
    simpa using mem_rcl_of_mem (A := hopcroftPansiotExtRN)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | succ c ih =>
    have hcyc := cycle_mem_rcl_hopcroftPansiotExtRN (m := 2 ^ c) Nat.one_le_two_pow
    have hprod : (hpVec 5, hpVec 0 + (2 ^ c) • hpVec 2 + c • hpVec 4) ⊕ᵣ
        (hpVec 0 + (2 ^ c) • hpVec 2, hpVec 0 + (2 * 2 ^ c) • hpVec 2 + hpVec 4) =
        (hpVec 5, hpVec 0 + (2 ^ (c + 1)) • hpVec 2 + (c + 1) • hpVec 4) :=
      Prod.ext
        (ext_fin6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (ext_fin6 (by simp) (by simp) (by simp [Nat.pow_succ']) (by simp)
          (by simp [Nat.add_comm]) (by simp))
    exact hprod ▸ rsum_mem_rcl ih hcyc

private lemma init_mem_hopcroftPansiotExtRN :
    (hpVec 5, hpVec 0 + hpVec 2) ∈ hopcroftPansiotExtRN :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma snd_five_eq_zero_of_mem_hopcroftPansiotExtRN {s : (Fin 6 → ℕ) × (Fin 6 → ℕ)}
    (hs : s ∈ hopcroftPansiotExtRN) : s.2 5 = 0 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma fst_five_le_rsumList_fst_five {rs : List ((Fin 6 → ℕ) × (Fin 6 → ℕ))}
    (h2 : ∀ t ∈ rs, t.2 5 = 0) {s : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hs : s ∈ rs) :
    s.1 5 ≤ (rsumList rs).1 5 := by
  induction rs with
  | nil => cases hs
  | cons t tail ih =>
    simp only [rsumList_cons, rsum_fst_apply, h2 t List.mem_cons_self, Nat.sub_zero]
    rcases List.mem_cons.1 hs with rfl | hmem
    · exact Nat.le_add_right (s.1 5) _
    · exact le_trans (ih (fun u hu ↦ h2 u (List.mem_cons_of_mem t hu)) hmem)
        (Nat.le_add_left _ (t.1 5))

private lemma eq_init_of_mem_hopcroftPansiotExtRN_of_fst_le_hpVec5
    {s : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hs : s ∈ hopcroftPansiotExtRN) (hle : s.1 ≤ hpVec 5) :
    s = (hpVec 5, hpVec 0 + hpVec 2) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · have h0 := hle 0; simp at h0
  · have h0 := hle 0; simp at h0
  · have h3 := hle 3; simp at h3
  · have h3 := hle 3; simp at h3
  · rfl

private lemma rsum_mk_eq_mk_left_iff {n : ℕ} {a b y' : Fin n → ℕ}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    (a, b) ⊕ᵣ r = (a, y') ↔ r.1 ≤ b ∧ toIntVec y' = toIntVec b + netGain r := by
  simp only [Prod.ext_iff, funext_iff, Pi.le_def, rsum_fst_apply, rsum_snd_apply,
    toIntVec_apply, Pi.add_apply, netGain_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
    (first | { specialize h₁ i; omega } | { have hi₁ := h₁ i; have hi₂ := h₂ i; omega })

/-- The product projection of the reactant slice of `rcl hopcroftPansiotExtRN` at `S₅` coincides
with the set of states reachable from `S₀ + S₂` in `hopcroftPansiotRN`. -/
theorem snd_image_fstSlice_rcl_hopcroftPansiotExtRN :
    Prod.snd '' fstSlice (rcl hopcroftPansiotExtRN) (hpVec 5) =
      reachableStates hopcroftPansiotRN (hpVec 0 + hpVec 2) := by
  rw [snd_image_fstSlice]; ext y'
  simp only [Set.mem_ofPred_eq, mem_reachableStates_iff, leadsTo_iff_exists_mem_rcl]
  constructor
  · intro hmem
    obtain ⟨rs, hrs, hsum⟩ := mem_rcl_iff.1 hmem
    rcases rs with _ | ⟨s₀, tail⟩
    · have h5 := congr_fun (congrArg Prod.fst hsum) 5; simp at h5
    · have hs₀_eq := eq_init_of_mem_hopcroftPansiotExtRN_of_fst_le_hpVec5
        (hrs s₀ List.mem_cons_self)
        (le_trans (fun i ↦ Nat.le_add_right (s₀.1 i) _) (congrArg Prod.fst hsum).le)
      subst hs₀_eq
      have htail_fst5 : (rsumList tail).1 5 = 0 := by
        have h5 := congr_fun (congrArg Prod.fst hsum) 5
        simp only [rsumList_cons, rsum_fst_apply, Pi.add_apply, hpVec_apply, ↓reduceIte,
          Fin.isValue, Fin.reduceEq, Nat.add_zero, Nat.sub_zero] at h5
        omega
      have htail_RN : ∀ s ∈ tail, s ∈ hopcroftPansiotRN := fun s hs ↦ by
        rcases (hopcroftPansiotExtRN_eq_union ▸ hrs s (List.mem_cons_of_mem _ hs)) with hinit | hRN
        · rw [Set.mem_singleton_iff] at hinit
          have hle5 := fst_five_le_rsumList_fst_five
            (fun t ht ↦ snd_five_eq_zero_of_mem_hopcroftPansiotExtRN
              (hrs t (List.mem_cons_of_mem _ ht))) hs
          rw [hinit, htail_fst5] at hle5; simp at hle5
        · exact hRN
      obtain ⟨hle, hgain⟩ := rsum_mk_eq_mk_left_iff.1 hsum
      exact ⟨rsumList tail, ⟨tail, htail_RN, rfl⟩, hle, hgain⟩
  · rintro ⟨r, hr, hle, hgain⟩
    exact (rsum_mk_eq_mk_left_iff.2 ⟨hle, hgain⟩) ▸
      rsum_mem_rcl (mem_rcl_of_mem init_mem_hopcroftPansiotExtRN)
        (rcl_mono hopcroftPansiotRN_subset_ext hr)

/-- The states reachable from `S₅` in `hopcroftPansiotExtRN` consist of `S₅` (via the empty
reaction sequence) together with the states reachable from `S₀ + S₂` in `hopcroftPansiotRN`. -/
theorem reachableStates_hopcroftPansiotExtRN_hpVec5 :
    reachableStates hopcroftPansiotExtRN (hpVec 5) =
      {hpVec 5} ∪ reachableStates hopcroftPansiotRN (hpVec 0 + hpVec 2) := by
  ext y'; simp only [Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hy'
    rw [mem_reachableStates_iff, leadsTo_iff_exists_mem_rcl] at hy'
    obtain ⟨_, ⟨rs, hrs, rfl⟩, hle, hgain⟩ := hy'
    rcases rs with _ | ⟨s₀, tail⟩
    · exact Or.inl (by simpa [rsumList_nil, netGain_zero_pair] using hgain)
    · right
      have hs₀_eq := eq_init_of_mem_hopcroftPansiotExtRN_of_fst_le_hpVec5
        (hrs s₀ List.mem_cons_self) (le_trans (fun i ↦ Nat.le_add_right (s₀.1 i) _) hle)
      have hfst_eq : (rsumList (s₀ :: tail)).1 = hpVec 5 :=
        le_antisymm hle fun i ↦ by rw [rsumList_cons, hs₀_eq]; exact Nat.le_add_right (hpVec 5 i) _
      have hsnd_eq : (rsumList (s₀ :: tail)).2 = y' := funext fun i ↦ by
        have hi := congr_fun hgain i; have hfi := congr_fun hfst_eq i
        simp only [toIntVec_apply, Pi.add_apply, netGain_apply, hfi] at hi; omega
      rw [← snd_image_fstSlice_rcl_hopcroftPansiotExtRN, snd_image_fstSlice]
      exact ⟨s₀ :: tail, hrs, Prod.ext hfst_eq hsnd_eq⟩
  · rintro (rfl | hy')
    · exact self_mem_reachableStates hopcroftPansiotExtRN (hpVec 5)
    · exact (LeadsTo.of_mem init_mem_hopcroftPansiotExtRN).trans
        (hy'.mono hopcroftPansiotRN_subset_ext)

/-- The set of states reachable from `S₀ + S₂` in `hopcroftPansiotRN` is not semilinear. -/
theorem not_isSemilinearSet_reachableStates_hopcroftPansiotRN :
    ¬ IsSemilinearSet (reachableStates hopcroftPansiotRN (hpVec 0 + hpVec 2)) := by
  intro hsem
  have hS₅ : IsSemilinearSet {y' : Fin 6 → ℕ | (hpVec 5, y') ∈ rcl hopcroftPansiotExtRN} := by
    rwa [← snd_image_fstSlice_rcl_hopcroftPansiotExtRN, snd_image_fstSlice] at hsem
  let H : Set (Fin 6 → ℕ) :=
    hpVec 0 +ᵥ (AddSubmonoid.closure ({hpVec 2, hpVec 4} : Set (Fin 6 → ℕ)) : Set (Fin 6 → ℕ))
  have hH_lin : IsLinearSet H := ⟨hpVec 0, {hpVec 2, hpVec 4}, by simp, rfl⟩
  let proj24 : (Fin 6 → ℕ) →+ (ℕ × ℕ) :=
    { toFun := fun x ↦ (x 2, x 4), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let T : Set (ℕ × ℕ) :=
    proj24 '' ({y' : Fin 6 → ℕ | (hpVec 5, y') ∈ rcl hopcroftPansiotExtRN} ∩ H)
  have hT_sem : IsSemilinearSet T := (hS₅.inter hH_lin.isSemilinearSet).image proj24
  have hcl_coords : ∀ u ∈ AddSubmonoid.closure ({hpVec 2, hpVec 4} : Set (Fin 6 → ℕ)),
      u 0 = 0 ∧ u 1 = 0 ∧ u 5 = 0 := fun u hu ↦ by
    induction hu using AddSubmonoid.closure_induction with
    | mem v hv => rcases hv with rfl | rfl <;> simp
    | zero => simp
    | add u v _ _ ihu ihv => simp [ihu.1, ihu.2.1, ihu.2.2, ihv.1, ihv.2.1, ihv.2.2]
  have hub : ∀ p ∈ T, p.1 ≤ 2 ^ p.2 := by
    rintro _ ⟨y', ⟨hy'_rcl, u, hu, rfl⟩, rfl⟩
    obtain ⟨hu0, hu1, hu5⟩ := hcl_coords u hu
    have hle := le_two_pow_of_mem_rcl_hopcroftPansiotExtRN hy'_rcl
      (by simp [vadd_eq_add, hu0]) (by simp [vadd_eq_add, hu5])
    have hy1 : (hpVec 0 +ᵥ u) 1 = 0 := by simp [vadd_eq_add, hu1]
    simpa only [proj24, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy1, Nat.zero_add] using hle
  have hlb : ∀ c : ℕ, (2 ^ c, c) ∈ T := fun c ↦
    ⟨hpVec 0 + (2 ^ c) • hpVec 2 + c • hpVec 4,
      ⟨mem_rcl_hopcroftPansiotExtRN_two_pow c,
        (2 ^ c) • hpVec 2 + c • hpVec 4,
        add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) (2 ^ c))
          (nsmul_mem (AddSubmonoid.subset_closure (by simp)) c),
        by simp [vadd_eq_add, add_assoc]⟩,
      by simp [proj24]⟩
  exact not_isSemilinearSet_of_sub_exp hub hlb hT_sem

/-- The set of states reachable from `S₅` in `hopcroftPansiotExtRN` is not semilinear. -/
theorem not_isSemilinearSet_reachableStates_hopcroftPansiotExtRN :
    ¬ IsSemilinearSet (reachableStates hopcroftPansiotExtRN (hpVec 5)) := by
  rw [reachableStates_hopcroftPansiotExtRN_hpVec5]
  exact not_isSemilinearSet_union_of_finite (Set.finite_singleton _)
    not_isSemilinearSet_reachableStates_hopcroftPansiotRN

/-- The reaction-sum closure `rcl hopcroftPansiotExtRN` is not a semilinear set. -/
theorem not_isSemilinearSet_rcl_hopcroftPansiotExtRN :
    ¬ IsSemilinearSet (rcl hopcroftPansiotExtRN) := by
  intro hsem
  have hslice : IsSemilinearSet (reachableStates hopcroftPansiotRN (hpVec 0 + hpVec 2)) :=
    snd_image_fstSlice_rcl_hopcroftPansiotExtRN ▸ isSemilinearSet_snd_image_fstSlice hsem (hpVec 5)
  have hreach : IsSemilinearSet (reachableStates hopcroftPansiotExtRN (hpVec 5)) :=
    reachableStates_hopcroftPansiotExtRN_hpVec5 ▸ (IsSemilinearSet.singleton (hpVec 5)).union hslice
  exact not_isSemilinearSet_reachableStates_hopcroftPansiotExtRN hreach

/-- `hopcroftPansiotExtRN` is a reaction network (`IsReactionNetwork`). -/
theorem isReactionNetwork_hopcroftPansiotExtRN : IsReactionNetwork hopcroftPansiotExtRN :=
  hopcroftPansiotExtRN_no_zero_equiv

/-- There exists a reaction network `R` whose reaction-sum closure `rcl R` is not a semilinear
set. -/
theorem exists_isReactionNetwork_not_isSemilinearSet_rcl :
    ∃ (n : ℕ) (R : Set ((Fin n → ℕ) × (Fin n → ℕ))),
      IsReactionNetwork R ∧ ¬ IsSemilinearSet (rcl R) :=
  ⟨6, hopcroftPansiotExtRN, isReactionNetwork_hopcroftPansiotExtRN,
    not_isSemilinearSet_rcl_hopcroftPansiotExtRN⟩

end HopcroftPansiot

end ReactionNetwork
end Papers.arxiv_2105_04353
