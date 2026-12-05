module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Papers.arxiv_2111_08262.StrassenTypes

import Mathlib.Algebra.Field.ZMod

/-!
# Random Linear Hashing and Pruning for Strassen's Tight-Set Lower Bound

This module implements the random linear hash modulo a prime `p`, pair-collision pruning,
triple-collision pruning, induced-matching verification, and expectation bounds used in
`Papers.arxiv_2111_08262.StrassenLower` to prove Strassen's lower bound half of Theorem 35
(`\label{thm:tight}`).

## Main declarations

* `Papers.arxiv_2111_08262.exists_isInducedMatching_card_ge_of_isTightSet`:
  probabilistic existence of an induced matching inside `supportPow Φ n` of size at least
  `(|T_*| * |S_AP|) / (2 * p^2)` under the prime dominance condition on `p`, `U`, and fiber ratio.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 3.3 (L1896-1902, Theorem 35
  `\label{thm:tight}`).
-/

public section

namespace Papers.arxiv_2111_08262

open scoped BigOperators

/-! ### Hash functions and `3`-AP-free sets modulo a prime -/

private def uVec {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ) (i : Fin 3) (y : Fin n → V) :
    Fin n → ZMod p :=
  fun j ↦ (u i (y j) : ZMod p)

private def hash0 {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ)
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (y : Fin n → V) : ZMod p :=
  ω.2.1 + zmodDot ω.1 (uVec u p n 0 y)

private def hash1 {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ)
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (y : Fin n → V) : ZMod p :=
  ω.2.2 + zmodDot ω.1 (uVec u p n 1 y)

private def hash2 {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ)
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (y : Fin n → V) : ZMod p :=
  (ω.2.1 + ω.2.2 - zmodDot ω.1 (uVec u p n 2 y)) * (2 : ZMod p)⁻¹

private lemma two_ne_zero_zmod {p : ℕ} (hp4 : 4 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h0 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma zmodDot_uVec_add_eq_zero {V : Type*} {Φ : Set (Fin 3 → V)}
    {u : Fin 3 → V → ℤ} (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    (p n : ℕ) (w : Fin n → ZMod p) {z : Fin 3 → Fin n → V} (hz : z ∈ supportPow Φ n) :
    zmodDot w (uVec u p n 0 (z 0)) + zmodDot w (uVec u p n 1 (z 1)) +
        zmodDot w (uVec u p n 2 (z 2)) = 0 := by
  simp only [zmodDot_def, uVec]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : u 0 (z 0 j) + u 1 (z 1 j) + u 2 (z 2 j) = 0 := by
    simpa [Fin.sum_univ_three] using hu_sum (fun i ↦ z i j) ((mem_supportPow_iff.mp hz) j)
  have hj_z : ((u 0 (z 0 j) + u 1 (z 1 j) + u 2 (z 2 j) : ℤ) : ZMod p) = 0 := by simp [hj]
  push_cast at hj_z
  linear_combination w j * hj_z

private lemma hash0_add_hash1_eq_two_mul_hash2 {V : Type*} {Φ : Set (Fin 3 → V)}
    {u : Fin 3 → V → ℤ} (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {p n : ℕ} [Fact (Nat.Prime p)] (hp4 : 4 < p)
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) {z : Fin 3 → Fin n → V} (hz : z ∈ supportPow Φ n) :
    hash0 u p n ω (z 0) + hash1 u p n ω (z 1) = 2 * hash2 u p n ω (z 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp4
  have hdot := zmodDot_uVec_add_eq_zero hu_sum p n ω.1 hz
  simp only [hash0, hash1, hash2]
  rw [mul_left_comm, mul_inv_cancel₀ h2, mul_one]
  linear_combination hdot

private lemma hash2_eq_hash0_of_eq {V : Type*} {Φ : Set (Fin 3 → V)}
    {u : Fin 3 → V → ℤ} (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {p n : ℕ} [Fact (Nat.Prime p)] (hp4 : 4 < p)
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) {x : Fin 3 → Fin n → V} (hx : x ∈ supportPow Φ n)
    (heq : hash0 u p n ω (x 0) = hash1 u p n ω (x 1)) :
    hash2 u p n ω (x 2) = hash0 u p n ω (x 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp4
  have hsum := hash0_add_hash1_eq_two_mul_hash2 hu_sum hp4 ω hx
  rw [← heq, ← two_mul] at hsum
  exact mul_left_cancel₀ h2 hsum.symm

private lemma zmodDot_sub_uVec_of_hash0_eq {V : Type*} {u : Fin 3 → V → ℤ} {p n : ℕ}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {y₁ y₂ : Fin n → V}
    (heq : hash0 u p n ω y₁ = hash0 u p n ω y₂) :
    zmodDot ω.1 (uVec u p n 0 y₁ - uVec u p n 0 y₂) = 0 := by
  simp only [hash0] at heq
  rw [zmodDot_sub_right]
  linear_combination heq

private lemma zmodDot_sub_uVec_of_hash1_eq {V : Type*} {u : Fin 3 → V → ℤ} {p n : ℕ}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {y₁ y₂ : Fin n → V}
    (heq : hash1 u p n ω y₁ = hash1 u p n ω y₂) :
    zmodDot ω.1 (uVec u p n 1 y₁ - uVec u p n 1 y₂) = 0 := by
  simp only [hash1] at heq
  rw [zmodDot_sub_right]
  linear_combination heq

private lemma uVec_sub_ne_zero {V : Type*} {u : Fin 3 → V → ℤ} {U p n : ℕ}
    (hu_inj : ∀ i, Function.Injective (u i)) (hu_bdd : ∀ i v, (u i v).natAbs ≤ U)
    (hp : 4 * U < p) {i : Fin 3} {y₁ y₂ : Fin n → V} (hne : y₁ ≠ y₂) :
    uVec u p n i y₁ - uVec u p n i y₂ ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  intro hzero
  have hj_z : (u i (y₁ j) : ZMod p) = (u i (y₂ j) : ZMod p) :=
    sub_eq_zero.mp (congr_fun hzero j)
  have hj_int := int_eq_of_natAbs_le_of_zmod_eq hp ((hu_bdd i (y₁ j)).trans (by omega))
    ((hu_bdd i (y₂ j)).trans (by omega)) hj_z
  exact hj (hu_inj i hj_int)

private lemma natAbs_u_sub_le {V : Type*} {u : Fin 3 → V → ℤ} {U : ℕ}
    (hu_bdd : ∀ i v, (u i v).natAbs ≤ U) (i : Fin 3) (v₁ v₂ : V) :
    (u i v₁ - u i v₂).natAbs ≤ 2 * U := by
  have h1 := hu_bdd i v₁
  have h2 := hu_bdd i v₂
  have htri : (u i v₁ - u i v₂).natAbs ≤ (u i v₁).natAbs + (u i v₂).natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le (u i v₁) (-u i v₂)
  omega

private lemma card_image_natCast_of_subset_range {p : ℕ} (hp4 : 4 < p)
    {S_AP : Finset ℕ} (hsub : S_AP ⊆ Finset.range ((p + 1) / 2)) :
    (S_AP.image (Nat.cast : ℕ → ZMod p)).card = S_AP.card := by
  have : NeZero p := ⟨by omega⟩
  refine Finset.card_image_of_injOn fun a ha b hb heq ↦ ?_
  have hap : a < p := lt_of_lt_of_le (Finset.mem_range.mp (hsub ha)) (by omega)
  have hbp : b < p := lt_of_lt_of_le (Finset.mem_range.mp (hsub hb)) (by omega)
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval

private lemma threeAPFree_image_zmod {p : ℕ} (hp_prime : Nat.Prime p) (hp4 : 4 < p)
    {S_AP : Finset ℕ} (hsub : S_AP ⊆ Finset.range ((p + 1) / 2))
    (hAP : ThreeAPFree (S_AP : Set ℕ)) :
    ∀ a ∈ S_AP.image (Nat.cast : ℕ → ZMod p),
      ∀ b ∈ S_AP.image (Nat.cast : ℕ → ZMod p),
        ∀ c ∈ S_AP.image (Nat.cast : ℕ → ZMod p),
          a + c = 2 * b → a = b ∧ b = c := by
  have : NeZero p := ⟨by omega⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  intro a ha b hb c hc habc
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  have ha_lt : a' < (p + 1) / 2 := Finset.mem_range.mp (hsub ha')
  have hb_lt : b' < (p + 1) / 2 := Finset.mem_range.mp (hsub hb')
  have hc_lt : c' < (p + 1) / 2 := Finset.mem_range.mp (hsub hc')
  have hac_lt : a' + c' < p := by omega
  have hbb_lt : b' + b' < p := by omega
  have hcast : (((a' + c' : ℕ) : ZMod p)) = (((b' + b' : ℕ) : ZMod p)) := by
    push_cast
    simpa [two_mul] using habc
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hac_lt, ZMod.val_natCast_of_lt hbb_lt] at hval
  have hab' : a' = b' := hAP ha' hb' hc' hval
  have hbc' : b' = c' := by omega
  exact ⟨congrArg Nat.cast hab', congrArg Nat.cast hbc'⟩

/-! ### Good set, bad-pair pruning, bad-triple pruning, and induced matchings -/

private def goodSet {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ)
    (T_star : Finset (Fin 3 → Fin n → V)) (S_AP_ZMod : Finset (ZMod p))
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : Finset (Fin 3 → Fin n → V) :=
  T_star.filter fun x ↦
    hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧ hash0 u p n ω (x 0) ∈ S_AP_ZMod

private lemma mem_goodSet_iff {V : Type*} {u : Fin 3 → V → ℤ} {p n : ℕ}
    {T_star : Finset (Fin 3 → Fin n → V)} {S_AP_ZMod : Finset (ZMod p)}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {x : Fin 3 → Fin n → V} :
    x ∈ goodSet u p n T_star S_AP_ZMod ω ↔
      x ∈ T_star ∧
        (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧ hash0 u p n ω (x 0) ∈ S_AP_ZMod) := by
  rw [goodSet, Finset.mem_filter]

private noncomputable def bad1Set {V : Type*} (u : Fin 3 → V → ℤ) (p n : ℕ)
    (T_star : Finset (Fin 3 → Fin n → V)) (S_AP_ZMod : Finset (ZMod p))
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : Finset (Fin 3 → Fin n → V) := by
  classical
  exact (goodSet u p n T_star S_AP_ZMod ω).filter fun x ↦
    ∃ x' ∈ goodSet u p n T_star S_AP_ZMod ω,
      x' ≠ x ∧ (x 0 = x' 0 ∨ x 1 = x' 1 ∨ x 2 = x' 2)

private lemma mem_bad1Set_iff {V : Type*} {u : Fin 3 → V → ℤ} {p n : ℕ}
    {T_star : Finset (Fin 3 → Fin n → V)} {S_AP_ZMod : Finset (ZMod p)}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {x : Fin 3 → Fin n → V} :
    x ∈ bad1Set u p n T_star S_AP_ZMod ω ↔
      x ∈ goodSet u p n T_star S_AP_ZMod ω ∧
        ∃ x' ∈ goodSet u p n T_star S_AP_ZMod ω,
          x' ≠ x ∧ (x 0 = x' 0 ∨ x 1 = x' 1 ∨ x 2 = x' 2) := by
  simp only [bad1Set, Finset.mem_filter]

private noncomputable def bad2Set {V : Type*} (Φ : Set (Fin 3 → V))
    (u : Fin 3 → V → ℤ) (p n : ℕ) (T_star : Finset (Fin 3 → Fin n → V))
    (S_AP_ZMod : Finset (ZMod p)) (ω : (Fin n → ZMod p) × ZMod p × ZMod p) :
    Finset (Fin 3 → Fin n → V) := by
  classical
  let Gc := goodSet u p n T_star S_AP_ZMod ω \ bad1Set u p n T_star S_AP_ZMod ω
  exact Gc.filter fun x ↦
    ∃ x' ∈ Gc, ∃ x'' ∈ Gc,
      x ≠ x' ∧ x ≠ x'' ∧ x' ≠ x'' ∧ ![x 0, x' 1, x'' 2] ∈ supportPow Φ n

private lemma mem_bad2Set_iff {V : Type*} {Φ : Set (Fin 3 → V)} {u : Fin 3 → V → ℤ}
    {p n : ℕ} {T_star : Finset (Fin 3 → Fin n → V)} {S_AP_ZMod : Finset (ZMod p)}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {x : Fin 3 → Fin n → V} :
    x ∈ bad2Set Φ u p n T_star S_AP_ZMod ω ↔
      (x ∈ goodSet u p n T_star S_AP_ZMod ω ∧ x ∉ bad1Set u p n T_star S_AP_ZMod ω) ∧
        ∃ x' ∈ goodSet u p n T_star S_AP_ZMod ω, x' ∉ bad1Set u p n T_star S_AP_ZMod ω ∧
          ∃ x'' ∈ goodSet u p n T_star S_AP_ZMod ω, x'' ∉ bad1Set u p n T_star S_AP_ZMod ω ∧
            x ≠ x' ∧ x ≠ x'' ∧ x' ≠ x'' ∧ ![x 0, x' 1, x'' 2] ∈ supportPow Φ n := by
  simp only [bad2Set, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

private noncomputable def matchSet {V : Type*} (Φ : Set (Fin 3 → V))
    (u : Fin 3 → V → ℤ) (p n : ℕ) (T_star : Finset (Fin 3 → Fin n → V))
    (S_AP_ZMod : Finset (ZMod p)) (ω : (Fin n → ZMod p) × ZMod p × ZMod p) :
    Finset (Fin 3 → Fin n → V) := by
  classical
  exact (goodSet u p n T_star S_AP_ZMod ω \ bad1Set u p n T_star S_AP_ZMod ω) \
    bad2Set Φ u p n T_star S_AP_ZMod ω

private lemma mem_matchSet_iff {V : Type*} {Φ : Set (Fin 3 → V)} {u : Fin 3 → V → ℤ}
    {p n : ℕ} {T_star : Finset (Fin 3 → Fin n → V)} {S_AP_ZMod : Finset (ZMod p)}
    {ω : (Fin n → ZMod p) × ZMod p × ZMod p} {x : Fin 3 → Fin n → V} :
    x ∈ matchSet Φ u p n T_star S_AP_ZMod ω ↔
      (x ∈ goodSet u p n T_star S_AP_ZMod ω ∧ x ∉ bad1Set u p n T_star S_AP_ZMod ω) ∧
        x ∉ bad2Set Φ u p n T_star S_AP_ZMod ω := by
  simp only [matchSet, Finset.mem_sdiff]

private lemma card_goodSet_le_card_matchSet_add_bad {V : Type*} (Φ : Set (Fin 3 → V))
    (u : Fin 3 → V → ℤ) (p n : ℕ) (T_star : Finset (Fin 3 → Fin n → V))
    (S_AP_ZMod : Finset (ZMod p)) (ω : (Fin n → ZMod p) × ZMod p × ZMod p) :
    (goodSet u p n T_star S_AP_ZMod ω).card ≤
      (matchSet Φ u p n T_star S_AP_ZMod ω).card +
      (bad1Set u p n T_star S_AP_ZMod ω).card +
      (bad2Set Φ u p n T_star S_AP_ZMod ω).card := by
  classical
  let G := goodSet u p n T_star S_AP_ZMod ω
  let B1 := bad1Set u p n T_star S_AP_ZMod ω
  let B2 := bad2Set Φ u p n T_star S_AP_ZMod ω
  let D := matchSet Φ u p n T_star S_AP_ZMod ω
  have hsub : G ⊆ D ∪ (B1 ∪ B2) := fun x hx ↦ by
    by_cases hx1 : x ∈ B1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx1)
    · by_cases hx2 : x ∈ B2
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx2)
      · exact Finset.mem_union_left _ (mem_matchSet_iff.mpr ⟨⟨hx, hx1⟩, hx2⟩)
  calc
    G.card ≤ (D ∪ (B1 ∪ B2)).card := Finset.card_le_card hsub
    _ ≤ D.card + (B1 ∪ B2).card := Finset.card_union_le _ _
    _ ≤ D.card + (B1.card + B2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = D.card + B1.card + B2.card := by omega

private lemma eq_tuple_of_mem_supportPow_of_two_eq {V : Type*} {Φ : Set (Fin 3 → V)}
    (htight : IsTightSet Φ) {n : ℕ} {x y : Fin 3 → Fin n → V}
    (hx : x ∈ supportPow Φ n) (hy : y ∈ supportPow Φ n)
    {i₀ : Fin 3} (heq : ∀ i : Fin 3, i ≠ i₀ → x i = y i) : x = y := by
  ext i j
  have hcol : (fun r ↦ x r j) = (fun r ↦ y r j) :=
    eq_tuple_of_mem_of_isTightSet htight ((mem_supportPow_iff.mp hx) j)
      ((mem_supportPow_iff.mp hy) j) i₀ fun r hr ↦ congr_fun (heq r hr) j
  exact congr_fun hcol i

private lemma isInducedMatching_matchSet {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} (htight : IsTightSet Φ) (u : Fin 3 → V → ℤ) (p n : ℕ)
    {t : (Fin 3 → V) → ℕ} (S_AP_ZMod : Finset (ZMod p))
    (ω : (Fin n → ZMod p) × ZMod p × ZMod p) :
    IsInducedMatching (supportPow Φ n)
      (matchSet Φ u p n (jointTypeSet Φ n t) S_AP_ZMod ω : Set (Fin 3 → Fin n → V)) := by
  let T_star := jointTypeSet Φ n t
  let G := goodSet u p n T_star S_AP_ZMod ω
  let B1 := bad1Set u p n T_star S_AP_ZMod ω
  let D := matchSet Φ u p n T_star S_AP_ZMod ω
  have hD_Gc : ∀ x ∈ D, x ∈ G ∧ x ∉ B1 := fun x hx ↦ (mem_matchSet_iff.mp hx).1
  have hG_T : ∀ x ∈ G, x ∈ T_star := fun x hx ↦ (mem_goodSet_iff.mp hx).1
  have hD_sub : (D : Set (Fin 3 → Fin n → V)) ⊆ supportPow Φ n := fun x hx ↦
    jointTypeSet_subset_supportPow (hG_T x (hD_Gc x (Finset.mem_coe.mp hx)).1)
  have hno_pair : ∀ a, (a ∈ G ∧ a ∉ B1) → ∀ b, (b ∈ G ∧ b ∉ B1) → a ≠ b →
      ∀ i : Fin 3, a i ≠ b i := by
    intro a ha b hb hne i heq
    refine ha.2 (mem_bad1Set_iff.mpr ⟨ha.1, b, hb.1, hne.symm, ?_⟩)
    fin_cases i
    · exact Or.inl heq
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  rw [isInducedMatching_iff]
  refine ⟨isTupleMatching_iff.mpr ⟨hD_sub, fun a ha b hb hne i ↦
      hno_pair a (hD_Gc a (Finset.mem_coe.mp ha)) b (hD_Gc b (Finset.mem_coe.mp hb)) hne i⟩,
    Set.Subset.antisymm ?_ fun x hx ↦ ⟨hD_sub hx, fun i _ ↦ ⟨x, hx, rfl⟩⟩⟩
  rintro z ⟨hz_pow, hz_pi⟩
  obtain ⟨x, hxD, hx0⟩ := hz_pi 0 trivial
  obtain ⟨x', hx'D, hx'1⟩ := hz_pi 1 trivial
  obtain ⟨x'', hx''D, hx''2⟩ := hz_pi 2 trivial
  have hx_Gc : x ∈ G ∧ x ∉ B1 := hD_Gc x (Finset.mem_coe.mp hxD)
  have hx'_Gc : x' ∈ G ∧ x' ∉ B1 := hD_Gc x' (Finset.mem_coe.mp hx'D)
  have hx''_Gc : x'' ∈ G ∧ x'' ∉ B1 := hD_Gc x'' (Finset.mem_coe.mp hx''D)
  have hz_eq : z = ![x 0, x' 1, x'' 2] := by
    ext i j
    fin_cases i <;> simp [hx0, hx'1, hx''2]
  have hx_pow : x ∈ supportPow Φ n := hD_sub hxD
  have hx'_pow : x' ∈ supportPow Φ n := hD_sub hx'D
  by_cases hxx' : x = x'
  · subst hxx'
    have hzx : z = x := eq_tuple_of_mem_supportPow_of_two_eq htight hz_pow hx_pow (i₀ := 2)
      fun i hi ↦ by
        fin_cases i
        · exact hx0.symm
        · exact hx'1.symm
        · exact absurd rfl hi
    have hx''2_eq : x'' 2 = x 2 := hx''2.trans (congrFun hzx 2)
    have hxx'' : x = x'' := by_contra fun hne ↦
      hno_pair x hx_Gc x'' hx''_Gc hne 2 hx''2_eq.symm
    subst hxx''
    rwa [hzx]
  · by_cases hxx'' : x = x''
    · subst hxx''
      have hzx : z = x := eq_tuple_of_mem_supportPow_of_two_eq htight hz_pow hx_pow (i₀ := 1)
        fun i hi ↦ by
          fin_cases i
          · exact hx0.symm
          · exact absurd rfl hi
          · exact hx''2.symm
      have hx'1_eq : x' 1 = x 1 := hx'1.trans (congrFun hzx 1)
      exact False.elim (hno_pair x hx_Gc x' hx'_Gc hxx' 1 hx'1_eq.symm)
    · by_cases hx'x'' : x' = x''
      · subst hx'x''
        have hzx' : z = x' := eq_tuple_of_mem_supportPow_of_two_eq htight hz_pow hx'_pow (i₀ := 0)
          fun i hi ↦ by
            fin_cases i
            · exact absurd rfl hi
            · exact hx'1.symm
            · exact hx''2.symm
        have hx0_eq : x 0 = x' 0 := hx0.trans (congrFun hzx' 0)
        exact False.elim (hno_pair x hx_Gc x' hx'_Gc hxx' 0 hx0_eq)
      · have hxB2 : x ∈ bad2Set Φ u p n T_star S_AP_ZMod ω :=
          mem_bad2Set_iff.mpr ⟨hx_Gc, x', hx'_Gc.1, hx'_Gc.2, x'', hx''_Gc.1, hx''_Gc.2,
            hxx', hxx'', hx'x'', hz_eq ▸ hz_pow⟩
        exact False.elim ((mem_matchSet_iff.mp (Finset.mem_coe.mp hxD)).2 hxB2)

/-! ### Counting `goodSet`, `bad1Set`, and `bad2Set` over `ω` -/

private lemma card_omega_filter_good_and_dot {V : Type*} {p n : ℕ} [Fact (Nat.Prime p)]
    (u : Fin 3 → V → ℤ) (S_AP_ZMod : Finset (ZMod p)) (x : Fin 3 → Fin n → V)
    (P : (Fin n → ZMod p) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun ω : (Fin n → ZMod p) × ZMod p × ZMod p ↦
        (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧
          hash0 u p n ω (x 0) ∈ S_AP_ZMod) ∧ P ω.1).card =
      (Finset.univ.filter fun w : Fin n → ZMod p ↦ P w).card * S_AP_ZMod.card := by
  let W := Finset.univ.filter fun w : Fin n → ZMod p ↦ P w
  let f : (Fin n → ZMod p) × ZMod p → (Fin n → ZMod p) × ZMod p × ZMod p :=
    fun wb ↦ (wb.1, wb.2 - zmodDot wb.1 (uVec u p n 0 (x 0)),
      wb.2 - zmodDot wb.1 (uVec u p n 1 (x 1)))
  have hf_inj : Function.Injective f := by
    intro wb₁ wb₂ heq
    have h1 : wb₁.1 = wb₂.1 := congrArg (fun t ↦ t.1) heq
    have h2 : wb₁.2 - zmodDot wb₁.1 (uVec u p n 0 (x 0)) =
        wb₂.2 - zmodDot wb₂.1 (uVec u p n 0 (x 0)) := congrArg (fun t ↦ t.2.1) heq
    rw [h1] at h2
    exact Prod.ext h1 (sub_left_inj.mp h2)
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun (wb : (Fin n → ZMod p) × ZMod p) _ ↦ f wb) ?_ ?_ ?_).symm
  · intro wb hwb
    obtain ⟨hw, hb⟩ := Finset.mem_product.mp hwb
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩, hw.2⟩
    · simp only [f, hash0, hash1, sub_add_cancel]
    · simpa [f, hash0] using hb
  · intro wb₁ _ wb₂ _ heq
    exact hf_inj heq
  · intro ω hω
    rw [Finset.mem_filter] at hω
    refine ⟨(ω.1, hash0 u p n ω (x 0)), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.2.2⟩, hω.2.1.2⟩, ?_⟩
    rcases ω with ⟨w, s₀, s₁⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [f, hash0]
    · simp [f, hω.2.1.1, hash1]

private lemma sum_card_goodSet {V : Type*} {p n : ℕ} [Fact (Nat.Prime p)]
    (u : Fin 3 → V → ℤ) (T_star : Finset (Fin 3 → Fin n → V)) (S_AP_ZMod : Finset (ZMod p)) :
    ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p, (goodSet u p n T_star S_AP_ZMod ω).card =
      T_star.card * S_AP_ZMod.card * p ^ n := by
  simp_rw [goodSet, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ T_star,
      (∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
        if hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧ hash0 u p n ω (x 0) ∈ S_AP_ZMod
        then 1 else 0) = S_AP_ZMod.card * p ^ n := fun x _ ↦ by
    rw [← Finset.card_filter]
    have h := card_omega_filter_good_and_dot u S_AP_ZMod x (fun _ ↦ True)
    simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card] at h
    rw [h, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma sum_card_good_and_zmodDot_one_mul {V : Type*} {p n : ℕ} [Fact (Nat.Prime p)]
    (u : Fin 3 → V → ℤ) (S_AP_ZMod : Finset (ZMod p)) (x : Fin 3 → Fin n → V)
    {v₁ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) :
    (Finset.univ.filter fun ω : (Fin n → ZMod p) × ZMod p × ZMod p ↦
        (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧
          hash0 u p n ω (x 0) ∈ S_AP_ZMod) ∧ zmodDot ω.1 v₁ = 0).card * p ≤
      S_AP_ZMod.card * p ^ n := by
  have h := card_omega_filter_good_and_dot u S_AP_ZMod x (fun w ↦ zmodDot w v₁ = 0)
  rw [h, mul_right_comm, mul_comm _ S_AP_ZMod.card]
  exact Nat.mul_le_mul_left _ (card_filter_zmodDot_eq_zero_one_mul hv₁)

private lemma sum_card_good_and_zmodDot_two_mul {V : Type*} {p n : ℕ} [Fact (Nat.Prime p)]
    (u : Fin 3 → V → ℤ) (S_AP_ZMod : Finset (ZMod p)) (x : Fin 3 → Fin n → V)
    {v₁ v₂ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) (hv₂ : ∀ c : ZMod p, v₂ ≠ c • v₁) :
    (Finset.univ.filter fun ω : (Fin n → ZMod p) × ZMod p × ZMod p ↦
        (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧
          hash0 u p n ω (x 0) ∈ S_AP_ZMod) ∧
          zmodDot ω.1 v₁ = 0 ∧ zmodDot ω.1 v₂ = 0).card * p ^ 2 ≤
      S_AP_ZMod.card * p ^ n := by
  have h := card_omega_filter_good_and_dot u S_AP_ZMod x
    (fun w ↦ zmodDot w v₁ = 0 ∧ zmodDot w v₂ = 0)
  rw [h, mul_right_comm, mul_comm _ S_AP_ZMod.card]
  exact Nat.mul_le_mul_left _ (card_filter_zmodDot_eq_zero_two_mul hv₁ hv₂)

private lemma sum_card_good_and_zmodDot_three_mul {V : Type*} {p n : ℕ} [Fact (Nat.Prime p)]
    (u : Fin 3 → V → ℤ) (S_AP_ZMod : Finset (ZMod p)) (x : Fin 3 → Fin n → V)
    {v₁ v₂ v₃ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) (hv₂ : ∀ c : ZMod p, v₂ ≠ c • v₁)
    (hv₃ : ∀ c₁ c₂ : ZMod p, v₃ ≠ c₁ • v₁ + c₂ • v₂) :
    (Finset.univ.filter fun ω : (Fin n → ZMod p) × ZMod p × ZMod p ↦
        (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧
          hash0 u p n ω (x 0) ∈ S_AP_ZMod) ∧
          zmodDot ω.1 v₁ = 0 ∧ zmodDot ω.1 v₂ = 0 ∧ zmodDot ω.1 v₃ = 0).card * p ^ 3 ≤
      S_AP_ZMod.card * p ^ n := by
  have h := card_omega_filter_good_and_dot u S_AP_ZMod x
    (fun w ↦ zmodDot w v₁ = 0 ∧ zmodDot w v₂ = 0 ∧ zmodDot w v₃ = 0)
  rw [h, mul_right_comm, mul_comm _ S_AP_ZMod.card]
  exact Nat.mul_le_mul_left _ (card_filter_zmodDot_eq_zero_three_mul hv₁ hv₂ hv₃)

private lemma sum_omega_triple_sum_mul {Ω α β γ : Type*} [Fintype Ω]
    (S₁ : Finset α) (S₂ : α → Finset β) (S₃ : α → β → Finset γ)
    (P : Ω → α → β → γ → Prop) [∀ ω a b c, Decidable (P ω a b c)] (m : ℕ) :
    (∑ ω : Ω, ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ c ∈ S₃ a b, if P ω a b c then 1 else 0) * m =
      ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ c ∈ S₃ a b,
        (Finset.univ.filter fun ω : Ω ↦ P ω a b c).card * m := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul, Finset.card_filter]

private lemma sum_omega_quad_bound {Ω α β γ : Type*} [Fintype Ω]
    (S₁ : Finset α) (S₂ : α → Finset β) (S₃ : α → β → Finset γ)
    (P : Ω → α → β → γ → Prop) [∀ ω a b c, Decidable (P ω a b c)]
    {m M₁ M₂ M₃ W : ℕ}
    (hS₁ : S₁.card ≤ M₁)
    (hS₂ : ∀ a ∈ S₁, (S₂ a).card ≤ M₂)
    (hS₃ : ∀ a ∈ S₁, ∀ b ∈ S₂ a, (S₃ a b).card ≤ M₃)
    (hω : ∀ a ∈ S₁, ∀ b ∈ S₂ a, ∀ c ∈ S₃ a b,
      (Finset.univ.filter fun ω : Ω ↦ P ω a b c).card * m ≤ W) :
    (∑ ω : Ω, ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ c ∈ S₃ a b, if P ω a b c then 1 else 0) * m ≤
      M₁ * M₂ * M₃ * W := by
  rw [sum_omega_triple_sum_mul S₁ S₂ S₃ P m]
  calc
    ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ c ∈ S₃ a b, (Finset.univ.filter fun ω : Ω ↦ P ω a b c).card * m
      ≤ ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ _c ∈ S₃ a b, W :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
          Finset.sum_le_sum fun c hc ↦ hω a ha b hb c hc
    _ ≤ ∑ a ∈ S₁, ∑ _b ∈ S₂ a, M₃ * W := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right W (hS₃ a ha b hb)
    _ ≤ ∑ _a ∈ S₁, M₂ * (M₃ * W) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hS₂ a ha)
    _ ≤ M₁ * (M₂ * (M₃ * W)) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hS₁
    _ = M₁ * M₂ * M₃ * W := by ring

private lemma sum_card_bad1Set_mul {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} (htight : IsTightSet Φ) {u : Fin 3 → V → ℤ}
    (hu_inj : ∀ i, Function.Injective (u i))
    (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {U p n : ℕ} (hu_bdd : ∀ i v, (u i v).natAbs ≤ U)
    [Fact (Nat.Prime p)] (hp : 4 * U < p) (hp4 : 4 < p)
    {t : (Fin 3 → V) → ℕ} (ht_ne : (jointTypeSet Φ n t).Nonempty)
    (S_AP_ZMod : Finset (ZMod p)) :
    (∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
        (bad1Set u p n (jointTypeSet Φ n t) S_AP_ZMod ω).card) * p ≤
      3 * (jointTypeSet Φ n t).card * ((jointTypeSet Φ n t).card / minMarginalCard n t) *
        S_AP_ZMod.card * p ^ n := by
  let T_star := jointTypeSet Φ n t
  let k (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
  let P_ω (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (i : Fin 3)
      (x x' : Fin 3 → Fin n → V) : Prop :=
    (hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧ hash0 u p n ω (x 0) ∈ S_AP_ZMod) ∧
      zmodDot ω.1 (uVec u p n (k i) (x' (k i)) - uVec u p n (k i) (x (k i))) = 0
  have hpt : ∀ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
      (bad1Set u p n T_star S_AP_ZMod ω).card ≤
        ∑ i : Fin 3, ∑ x ∈ T_star, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
          if P_ω ω i x x' then 1 else 0 := fun ω ↦ by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    have hB1_sub : bad1Set u p n T_star S_AP_ZMod ω ⊆ T_star := fun x hx ↦
      (mem_goodSet_iff.mp (mem_bad1Set_iff.mp hx).1).1
    have hpt_x : ∀ x ∈ bad1Set u p n T_star S_AP_ZMod ω,
        1 ≤ ∑ i : Fin 3, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
          if P_ω ω i x x' then 1 else 0 := by
      intro x hxB
      obtain ⟨hxG, x', hx'G, hx'ne, hcoord⟩ := mem_bad1Set_iff.mp hxB
      have hxT : x ∈ T_star := (mem_goodSet_iff.mp hxG).1
      have hx'T : x' ∈ T_star := (mem_goodSet_iff.mp hx'G).1
      have hxk : ∃ i : Fin 3, x' i = x i := by
        rcases hcoord with h0 | h1 | h2
        · exact ⟨0, h0.symm⟩
        · exact ⟨1, h1.symm⟩
        · exact ⟨2, h2.symm⟩
      obtain ⟨i, hi⟩ := hxk
      have hx'mem : x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x :=
        Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_filter.mpr ⟨hx'T, hi⟩⟩
      have hx_g := (mem_goodSet_iff.mp hxG).2
      have hx'_g := (mem_goodSet_iff.mp hx'G).2
      have hdot : zmodDot ω.1
          (uVec u p n (k i) (x' (k i)) - uVec u p n (k i) (x (k i))) = 0 := by
        fin_cases i
        · exact zmodDot_sub_uVec_of_hash1_eq
            (hx'_g.1.symm.trans ((congrArg (hash0 u p n ω) hi).trans hx_g.1))
        · exact zmodDot_sub_uVec_of_hash0_eq
            (hx'_g.1.trans ((congrArg (hash1 u p n ω) hi).trans hx_g.1.symm))
        · have h2x := hash2_eq_hash0_of_eq hu_sum hp4 ω
            (jointTypeSet_subset_supportPow hxT) hx_g.1
          have h2x' := hash2_eq_hash0_of_eq hu_sum hp4 ω
            (jointTypeSet_subset_supportPow hx'T) hx'_g.1
          exact zmodDot_sub_uVec_of_hash0_eq
            (h2x'.symm.trans ((congrArg (hash2 u p n ω) hi).trans h2x))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx'mem)
      exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hx_g, hdot⟩)).ge
    calc
      (bad1Set u p n T_star S_AP_ZMod ω).card
        = ∑ _x ∈ bad1Set u p n T_star S_AP_ZMod ω, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ bad1Set u p n T_star S_AP_ZMod ω,
            ∑ i : Fin 3, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
              if P_ω ω i x x' then 1 else 0 := Finset.sum_le_sum hpt_x
      _ ≤ ∑ x ∈ T_star,
            ∑ i : Fin 3, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
              if P_ω ω i x x' then 1 else 0 := Finset.sum_le_sum_of_subset hB1_sub
  have hsum_quad :
      (∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
        ∑ i : Fin 3, ∑ x ∈ T_star, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
          if P_ω ω i x x' then 1 else 0) * p ≤
      3 * T_star.card * (T_star.card / minMarginalCard n t) * (S_AP_ZMod.card * p ^ n) := by
    have h := sum_omega_quad_bound (Finset.univ : Finset (Fin 3)) (fun _ ↦ T_star)
      (fun i x ↦ (T_star.filter fun x' ↦ x' i = x i).erase x) P_ω
      (m := p) (M₁ := 3) (M₂ := T_star.card) (M₃ := T_star.card / minMarginalCard n t)
      (W := S_AP_ZMod.card * p ^ n)
      (by simp) (fun _ _ ↦ le_rfl)
      (fun i _ x _ ↦ (Finset.card_erase_le).trans
        (card_jointTypeSet_filter_le_div_min ht_ne i (x i)))
      (fun i _ x hxT x' hx' ↦ by
        obtain ⟨hx'ne, hx'f⟩ := Finset.mem_erase.mp hx'
        obtain ⟨hx'T, hx'i⟩ := Finset.mem_filter.mp hx'f
        have hk_diff : x' (k i) ≠ x (k i) := fun hkeq ↦ by
          refine hx'ne (eq_tuple_of_mem_supportPow_of_two_eq htight
            (jointTypeSet_subset_supportPow hx'T) (jointTypeSet_subset_supportPow hxT)
            (i₀ := if i = 0 then 2 else if i = 1 then 2 else 1) fun r hr ↦ ?_)
          fin_cases i <;> fin_cases r <;> simp_all [k]
        exact sum_card_good_and_zmodDot_one_mul u S_AP_ZMod x
          (uVec_sub_ne_zero hu_inj hu_bdd hp hk_diff))
    exact h
  calc
    (∑ ω, (bad1Set u p n T_star S_AP_ZMod ω).card) * p
      ≤ (∑ ω, ∑ i : Fin 3, ∑ x ∈ T_star, ∑ x' ∈ (T_star.filter fun x' ↦ x' i = x i).erase x,
          if P_ω ω i x x' then 1 else 0) * p :=
        Nat.mul_le_mul_right p (Finset.sum_le_sum fun ω _ ↦ hpt ω)
    _ ≤ 3 * T_star.card * (T_star.card / minMarginalCard n t) * (S_AP_ZMod.card * p ^ n) :=
        hsum_quad
    _ = 3 * T_star.card * (T_star.card / minMarginalCard n t) * S_AP_ZMod.card * p ^ n := by ring

private lemma injOn_u0_sub_of_coord_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} (htight : IsTightSet Φ) {u : Fin 3 → V → ℤ}
    (hu_inj : ∀ i, Function.Injective (u i))
    (n : ℕ) (t : (Fin 3 → V) → ℕ) (x : Fin 3 → Fin n → V)
    (i₀ : Fin 3) (hi₀ : i₀ ≠ 0) (y₀ : Fin n → V) :
    Set.InjOn (fun (y : Fin 3 → Fin n → V) (j : Fin n) ↦ u 0 (y 0 j) - u 0 (x 0 j))
      ((jointTypeSet Φ n t).filter fun y ↦ y i₀ = y₀ ∧ y 0 ≠ x 0) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
  have hy0 : y₁ 0 = y₂ 0 := funext fun j ↦ by
    have hj : u 0 (y₁ 0 j) - u 0 (x 0 j) = u 0 (y₂ 0 j) - u 0 (x 0 j) := congr_fun heq j
    exact hu_inj 0 (sub_left_inj.mp hj)
  let k₀ : Fin 3 := if i₀ = 1 then 2 else 1
  refine eq_tuple_of_mem_supportPow_of_two_eq htight
    (jointTypeSet_subset_supportPow hy₁.1) (jointTypeSet_subset_supportPow hy₂.1) (i₀ := k₀)
    fun r hr ↦ ?_
  fin_cases i₀
  · exact absurd rfl hi₀
  · fin_cases r
    · exact hy0
    · exact hy₁.2.1.trans hy₂.2.1.symm
    · exact absurd rfl hr
  · fin_cases r
    · exact hy0
    · exact absurd rfl hr
    · exact hy₁.2.1.trans hy₂.2.1.symm

private lemma sum_card_bad2Set_mul {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} (htight : IsTightSet Φ) {u : Fin 3 → V → ℤ}
    (hu_inj : ∀ i, Function.Injective (u i))
    (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {U p n : ℕ} (hu_bdd : ∀ i v, (u i v).natAbs ≤ U)
    [Fact (Nat.Prime p)] (hp : 4 * U < p) (hp4 : 4 < p)
    {t : (Fin 3 → V) → ℕ} (ht_ne : (jointTypeSet Φ n t).Nonempty)
    {S_AP : Finset ℕ} (hAP_sub : S_AP ⊆ Finset.range ((p + 1) / 2))
    (hAP_free : ThreeAPFree (S_AP : Set ℕ)) :
    (∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
        (bad2Set Φ u p n (jointTypeSet Φ n t)
          (S_AP.image (Nat.cast : ℕ → ZMod p)) ω).card) * p ^ 3 ≤
      ((jointTypeSet Φ n t).card * ((jointTypeSet Φ n t).card / minMarginalCard n t) *
          (4 * U + 1) ^ 2 * p ^ 2 +
        (jointTypeSet Φ n t).card * ((jointTypeSet Φ n t).card / minMarginalCard n t) ^ 2 *
          (4 * U + 1) ^ 2 * p +
        (jointTypeSet Φ n t).card * ((jointTypeSet Φ n t).card / minMarginalCard n t) ^ 2 *
          (4 * U + 1) * p +
        (jointTypeSet Φ n t).card * ((jointTypeSet Φ n t).card / minMarginalCard n t) ^ 3) *
        (S_AP.image (Nat.cast : ℕ → ZMod p)).card * p ^ n := by
  classical
  let T_star := jointTypeSet Φ n t
  let S_AP_ZMod := S_AP.image (Nat.cast : ℕ → ZMod p)
  let E := T_star.card
  let q := E / minMarginalCard n t
  let A := 4 * U + 1
  let v₂ (x z : Fin 3 → Fin n → V) : Fin n → ZMod p := uVec u p n 1 (z 1) - uVec u p n 1 (x 1)
  let v₁ (x y : Fin 3 → Fin n → V) : Fin n → ZMod p := uVec u p n 0 (y 0) - uVec u p n 0 (x 0)
  let inSpan1 (x z y : Fin 3 → Fin n → V) : Prop := ∃ c : ZMod p, v₁ x y = c • v₂ x z
  let inSpan2 (x z x' x'' : Fin 3 → Fin n → V) : Prop :=
    ∃ c₁ c₂ : ZMod p, v₁ x x'' = c₁ • v₂ x z + c₂ • v₁ x x'
  let XZ : Finset ((Fin 3 → Fin n → V) × (Fin 3 → Fin n → V)) :=
    (T_star ×ˢ T_star).filter fun xz ↦ xz.2 0 = xz.1 0 ∧ xz.2 1 ≠ xz.1 1
  let F1 (x z : Fin 3 → Fin n → V) : Finset (Fin 3 → Fin n → V) :=
    T_star.filter fun x' ↦ x' 1 = z 1 ∧ x' 0 ≠ x 0
  let F2 (x z : Fin 3 → Fin n → V) : Finset (Fin 3 → Fin n → V) :=
    T_star.filter fun x'' ↦ x'' 2 = z 2 ∧ x'' 0 ≠ x 0
  let goodCond (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (x : Fin 3 → Fin n → V) : Prop :=
    hash0 u p n ω (x 0) = hash1 u p n ω (x 1) ∧ hash0 u p n ω (x 0) ∈ S_AP_ZMod
  let P1 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (xz : (Fin 3 → Fin n → V) × _)
      (_ _ : Fin 3 → Fin n → V) : Prop := goodCond ω xz.1 ∧ zmodDot ω.1 (v₂ xz.1 xz.2) = 0
  let P2 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (xz : (Fin 3 → Fin n → V) × _)
      (x' _ : Fin 3 → Fin n → V) : Prop :=
    goodCond ω xz.1 ∧ zmodDot ω.1 (v₂ xz.1 xz.2) = 0 ∧ zmodDot ω.1 (v₁ xz.1 x') = 0
  let P3 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (xz : (Fin 3 → Fin n → V) × _)
      (_ x'' : Fin 3 → Fin n → V) : Prop :=
    goodCond ω xz.1 ∧ zmodDot ω.1 (v₂ xz.1 xz.2) = 0 ∧ zmodDot ω.1 (v₁ xz.1 x'') = 0
  let P4 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) (xz : (Fin 3 → Fin n → V) × _)
      (x' x'' : Fin 3 → Fin n → V) : Prop :=
    goodCond ω xz.1 ∧ zmodDot ω.1 (v₂ xz.1 xz.2) = 0 ∧
      zmodDot ω.1 (v₁ xz.1 x') = 0 ∧ zmodDot ω.1 (v₁ xz.1 x'') = 0
  let c1 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : ℕ :=
    ∑ xz ∈ XZ, ∑ x' ∈ (F1 xz.1 xz.2).filter (inSpan1 xz.1 xz.2),
      ∑ x'' ∈ (F2 xz.1 xz.2).filter (inSpan1 xz.1 xz.2), if P1 ω xz x' x'' then 1 else 0
  let c2 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : ℕ :=
    ∑ xz ∈ XZ, ∑ x' ∈ (F1 xz.1 xz.2).filter (fun x' ↦ ¬inSpan1 xz.1 xz.2 x'),
      ∑ x'' ∈ (F2 xz.1 xz.2).filter (inSpan2 xz.1 xz.2 x'), if P2 ω xz x' x'' then 1 else 0
  let c3 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : ℕ :=
    ∑ xz ∈ XZ, ∑ x' ∈ (F1 xz.1 xz.2).filter (inSpan1 xz.1 xz.2),
      ∑ x'' ∈ (F2 xz.1 xz.2).filter (fun x'' ↦ ¬inSpan1 xz.1 xz.2 x''),
        if P3 ω xz x' x'' then 1 else 0
  let c4 (ω : (Fin n → ZMod p) × ZMod p × ZMod p) : ℕ :=
    ∑ xz ∈ XZ, ∑ x' ∈ (F1 xz.1 xz.2).filter (fun x' ↦ ¬inSpan1 xz.1 xz.2 x'),
      ∑ x'' ∈ (F2 xz.1 xz.2).filter (fun x'' ↦ ¬inSpan2 xz.1 xz.2 x' x''),
        if P4 ω xz x' x'' then 1 else 0
  have hpt : ∀ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
      (bad2Set Φ u p n T_star S_AP_ZMod ω).card ≤ c1 ω + c2 ω + c3 ω + c4 ω := fun ω ↦ by
    have hB2_sub : bad2Set Φ u p n T_star S_AP_ZMod ω ⊆ T_star := fun x hx ↦
      (mem_goodSet_iff.mp (mem_bad2Set_iff.mp hx).1.1).1
    let blk (x z : Fin 3 → Fin n → V) : ℕ :=
      (∑ x' ∈ (F1 x z).filter (inSpan1 x z), ∑ x'' ∈ (F2 x z).filter (inSpan1 x z),
        if P1 ω (x, z) x' x'' then 1 else 0) +
      (∑ x' ∈ (F1 x z).filter (fun x' ↦ ¬inSpan1 x z x'),
        ∑ x'' ∈ (F2 x z).filter (inSpan2 x z x'), if P2 ω (x, z) x' x'' then 1 else 0) +
      (∑ x' ∈ (F1 x z).filter (inSpan1 x z),
        ∑ x'' ∈ (F2 x z).filter (fun x'' ↦ ¬inSpan1 x z x''),
          if P3 ω (x, z) x' x'' then 1 else 0) +
      (∑ x' ∈ (F1 x z).filter (fun x' ↦ ¬inSpan1 x z x'),
        ∑ x'' ∈ (F2 x z).filter (fun x'' ↦ ¬inSpan2 x z x' x''),
          if P4 ω (x, z) x' x'' then 1 else 0)
    have hpt_x : ∀ x ∈ bad2Set Φ u p n T_star S_AP_ZMod ω,
        1 ≤ ∑ xz ∈ XZ.filter (fun xz ↦ xz.1 = x), blk x xz.2 := by
      intro x hxB2
      obtain ⟨⟨hxG, hxB1⟩, x', hx'G, hx'B1, x'', hx''G, hx''B1, hxx', hxx'', _, hz_pow⟩ :=
        mem_bad2Set_iff.mp hxB2
      let z : Fin 3 → Fin n → V := ![x 0, x' 1, x'' 2]
      have hxT : x ∈ T_star := (mem_goodSet_iff.mp hxG).1
      have hx'T : x' ∈ T_star := (mem_goodSet_iff.mp hx'G).1
      have hx''T : x'' ∈ T_star := (mem_goodSet_iff.mp hx''G).1
      have hzT : z ∈ T_star := mem_jointTypeSet_iff.mpr ⟨fun i ↦ by
        fin_cases i
        · exact (mem_jointTypeSet_iff.mp hxT).1 0
        · exact (mem_jointTypeSet_iff.mp hx'T).1 1
        · exact (mem_jointTypeSet_iff.mp hx''T).1 2, hz_pow⟩
      have hz1_ne : z 1 ≠ x 1 := fun h ↦
        hxB1 (mem_bad1Set_iff.mpr ⟨hxG, x', hx'G, hxx'.symm, Or.inr (Or.inl h.symm)⟩)
      have hx'0_ne : x' 0 ≠ x 0 := fun h ↦
        hxB1 (mem_bad1Set_iff.mpr ⟨hxG, x', hx'G, hxx'.symm, Or.inl h.symm⟩)
      have hx''0_ne : x'' 0 ≠ x 0 := fun h ↦
        hxB1 (mem_bad1Set_iff.mpr ⟨hxG, x'', hx''G, hxx''.symm, Or.inl h.symm⟩)
      have hxz : (x, z) ∈ XZ.filter (fun xz ↦ xz.1 = x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxT, hzT⟩, rfl,
          hz1_ne⟩, rfl⟩
      have hx'F1 : x' ∈ F1 x z := Finset.mem_filter.mpr ⟨hx'T, rfl, hx'0_ne⟩
      have hx''F2 : x'' ∈ F2 x z := Finset.mem_filter.mpr ⟨hx''T, rfl, hx''0_ne⟩
      have hgx := (mem_goodSet_iff.mp hxG).2
      have hgx' := (mem_goodSet_iff.mp hx'G).2
      have hgx'' := (mem_goodSet_iff.mp hx''G).2
      have h2x'' : hash2 u p n ω (x'' 2) = hash0 u p n ω (x'' 0) :=
        hash2_eq_hash0_of_eq hu_sum hp4 ω (jointTypeSet_subset_supportPow hx''T) hgx''.1
      have hap : hash0 u p n ω (x 0) + hash1 u p n ω (x' 1) = 2 * hash2 u p n ω (x'' 2) :=
        hash0_add_hash1_eq_two_mul_hash2 hu_sum hp4 ω hz_pow
      have h1_mem : hash1 u p n ω (x' 1) ∈ S_AP_ZMod := hgx'.1 ▸ hgx'.2
      have h2_mem : hash2 u p n ω (x'' 2) ∈ S_AP_ZMod := h2x'' ▸ hgx''.2
      obtain ⟨h02, h21⟩ := threeAPFree_image_zmod Fact.out hp4 hAP_sub hAP_free
        _ hgx.2 _ h2_mem _ h1_mem hap
      have hv2_dot : zmodDot ω.1 (v₂ x z) = 0 :=
        zmodDot_sub_uVec_of_hash1_eq ((h02.trans h21).symm.trans hgx.1)
      have hv1_dot : zmodDot ω.1 (v₁ x x') = 0 :=
        zmodDot_sub_uVec_of_hash0_eq (hgx'.1.trans (h02.trans h21).symm)
      have hv3_dot : zmodDot ω.1 (v₁ x x'') = 0 :=
        zmodDot_sub_uVec_of_hash0_eq (h2x''.symm.trans h02.symm)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hxz)
      dsimp only [blk]
      by_cases hs1 : inSpan1 x z x'
      · by_cases hs2 : inSpan1 x z x''
        · have hm1 : x' ∈ (F1 x z).filter (inSpan1 x z) := Finset.mem_filter.mpr ⟨hx'F1, hs1⟩
          have hm2 : x'' ∈ (F2 x z).filter (inSpan1 x z) := Finset.mem_filter.mpr ⟨hx''F2, hs2⟩
          refine Nat.le_add_right _ _ |>.trans' (Nat.le_add_right _ _ |>.trans'
            (Nat.le_add_right _ _ |>.trans' ?_))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm1)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2)
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hgx, hv2_dot⟩)).ge
        · have hm1 : x' ∈ (F1 x z).filter (inSpan1 x z) := Finset.mem_filter.mpr ⟨hx'F1, hs1⟩
          have hm2 : x'' ∈ (F2 x z).filter (fun b ↦ ¬inSpan1 x z b) :=
            Finset.mem_filter.mpr ⟨hx''F2, hs2⟩
          refine Nat.le_add_right _ _ |>.trans' (Nat.le_add_left _ _ |>.trans' ?_)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm1)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2)
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hgx, hv2_dot, hv3_dot⟩)).ge
      · by_cases hs2 : inSpan2 x z x' x''
        · have hm1 : x' ∈ (F1 x z).filter (fun a ↦ ¬inSpan1 x z a) :=
            Finset.mem_filter.mpr ⟨hx'F1, hs1⟩
          have hm2 : x'' ∈ (F2 x z).filter (inSpan2 x z x') := Finset.mem_filter.mpr ⟨hx''F2, hs2⟩
          refine Nat.le_add_right _ _ |>.trans' (Nat.le_add_right _ _ |>.trans'
            (Nat.le_add_left _ _ |>.trans' ?_))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm1)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2)
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hgx, hv2_dot, hv1_dot⟩)).ge
        · have hm1 : x' ∈ (F1 x z).filter (fun a ↦ ¬inSpan1 x z a) :=
            Finset.mem_filter.mpr ⟨hx'F1, hs1⟩
          have hm2 : x'' ∈ (F2 x z).filter (fun b ↦ ¬inSpan2 x z x' b) :=
            Finset.mem_filter.mpr ⟨hx''F2, hs2⟩
          refine Nat.le_add_left _ _ |>.trans' ?_
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm1)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2)
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hgx, hv2_dot, hv1_dot, hv3_dot⟩)).ge
    calc
      (bad2Set Φ u p n T_star S_AP_ZMod ω).card
        = ∑ _x ∈ bad2Set Φ u p n T_star S_AP_ZMod ω, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ bad2Set Φ u p n T_star S_AP_ZMod ω,
            ∑ xz ∈ XZ.filter (fun xz ↦ xz.1 = x), blk x xz.2 := Finset.sum_le_sum hpt_x
      _ ≤ ∑ x ∈ T_star, ∑ xz ∈ XZ.filter (fun xz ↦ xz.1 = x), blk x xz.2 :=
          Finset.sum_le_sum_of_subset hB2_sub
      _ = ∑ x ∈ T_star, ∑ xz ∈ XZ.filter (fun xz ↦ xz.1 = x), blk xz.1 xz.2 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xz hxz ↦ by
            rw [(Finset.mem_filter.mp hxz).2]
      _ = ∑ xz ∈ XZ, blk xz.1 xz.2 :=
          Finset.sum_fiberwise_of_maps_to (s := XZ) (t := T_star) (g := Prod.fst)
            (fun xz hxz ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hxz).1).1) _
      _ = c1 ω + c2 ω + c3 ω + c4 ω := by
          simp only [blk, Finset.sum_add_distrib, c1, c2, c3, c4]
  have hXZ_card : XZ.card ≤ E * q := by
    have hXZ_eq : XZ.card = ∑ x ∈ T_star, (T_star.filter fun z ↦ z 0 = x 0 ∧ z 1 ≠ x 1).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hXZ_eq]
    calc
      ∑ x ∈ T_star, (T_star.filter fun z ↦ z 0 = x 0 ∧ z 1 ≠ x 1).card
        ≤ ∑ x ∈ T_star, (T_star.filter fun z ↦ z 0 = x 0).card :=
          Finset.sum_le_sum fun x _ ↦ Finset.card_le_card fun z hz ↦ by
            rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩
      _ ≤ ∑ _x ∈ T_star, q := Finset.sum_le_sum fun x _ ↦
          card_jointTypeSet_filter_le_div_min ht_ne 0 (x 0)
      _ = E * q := by rw [Finset.sum_const, smul_eq_mul]
  have hF1_card : ∀ x z, (F1 x z).card ≤ q := fun x z ↦
    (Finset.card_le_card fun y hy ↦ by
      rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩).trans
      (card_jointTypeSet_filter_le_div_min ht_ne 1 (z 1))
  have hF2_card : ∀ x z, (F2 x z).card ≤ q := fun x z ↦
    (Finset.card_le_card fun y hy ↦ by
      rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩).trans
      (card_jointTypeSet_filter_le_div_min ht_ne 2 (z 2))
  have hF1_span1 : ∀ x z, ((F1 x z).filter (inSpan1 x z)).card ≤ A := fun x z ↦ by
    refine card_le_of_zmod_mem_span_one hp
      (injOn_u0_sub_of_coord_eq htight hu_inj n t x 1 (by decide) (z 1) |>.mono
        (fun y hy ↦ by
          have hyf := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).1,
            hyf⟩))
      (fun y _ j ↦ natAbs_u_sub_le hu_bdd 0 (y 0 j) (x 0 j)) (v₂ x z) (fun y hy ↦ ?_)
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨c, ?_⟩
    ext j
    simpa [v₁, uVec] using congr_fun hc j
  have hF2_span1 : ∀ x z, ((F2 x z).filter (inSpan1 x z)).card ≤ A := fun x z ↦ by
    refine card_le_of_zmod_mem_span_one hp
      (injOn_u0_sub_of_coord_eq htight hu_inj n t x 2 (by decide) (z 2) |>.mono
        (fun y hy ↦ by
          have hyf := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).1,
            hyf⟩))
      (fun y _ j ↦ natAbs_u_sub_le hu_bdd 0 (y 0 j) (x 0 j)) (v₂ x z) (fun y hy ↦ ?_)
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨c, ?_⟩
    ext j
    simpa [v₁, uVec] using congr_fun hc j
  have hF2_span2 : ∀ x z x', ((F2 x z).filter (inSpan2 x z x')).card ≤ A ^ 2 := fun x z x' ↦ by
    refine card_le_of_zmod_mem_span_two hp
      (injOn_u0_sub_of_coord_eq htight hu_inj n t x 2 (by decide) (z 2) |>.mono
        (fun y hy ↦ by
          have hyf := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).1,
            hyf⟩))
      (fun y _ j ↦ natAbs_u_sub_le hu_bdd 0 (y 0 j) (x 0 j)) (v₂ x z) (v₁ x x')
      (fun y hy ↦ ?_)
    obtain ⟨c₁, c₂, hc⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨c₁, c₂, ?_⟩
    ext j
    simpa [v₁, uVec] using congr_fun hc j
  have hv2_ne : ∀ xz ∈ XZ, v₂ xz.1 xz.2 ≠ 0 := fun xz hxz ↦
    uVec_sub_ne_zero hu_inj hu_bdd hp (Finset.mem_filter.mp hxz).2.2
  have hc1_sum : (∑ ω, c1 ω) * p ≤ E * q * A ^ 2 * S_AP_ZMod.card * p ^ n := by
    have h := sum_omega_quad_bound XZ (fun xz ↦ (F1 xz.1 xz.2).filter (inSpan1 xz.1 xz.2))
      (fun xz _ ↦ (F2 xz.1 xz.2).filter (inSpan1 xz.1 xz.2)) P1 hXZ_card
      (fun xz _ ↦ hF1_span1 xz.1 xz.2) (fun xz _ _ _ ↦ hF2_span1 xz.1 xz.2)
      (fun xz hxz _ _ _ _ ↦ sum_card_good_and_zmodDot_one_mul u S_AP_ZMod xz.1 (hv2_ne xz hxz))
    exact h.trans_eq (by ring)
  have hc2_sum : (∑ ω, c2 ω) * p ^ 2 ≤ E * q ^ 2 * A ^ 2 * S_AP_ZMod.card * p ^ n := by
    have h := sum_omega_quad_bound XZ
      (fun xz ↦ (F1 xz.1 xz.2).filter (fun x' ↦ ¬inSpan1 xz.1 xz.2 x'))
      (fun xz x' ↦ (F2 xz.1 xz.2).filter (inSpan2 xz.1 xz.2 x')) P2 hXZ_card
      (fun xz _ ↦ (Finset.card_filter_le _ _).trans (hF1_card xz.1 xz.2))
      (fun xz _ x' _ ↦ hF2_span2 xz.1 xz.2 x')
      (fun xz hxz x' hx' _ _ ↦ sum_card_good_and_zmodDot_two_mul u S_AP_ZMod xz.1
        (hv2_ne xz hxz) (fun c hc ↦ (Finset.mem_filter.mp hx').2 ⟨c, hc⟩))
    exact h.trans_eq (by ring)
  have hc3_sum : (∑ ω, c3 ω) * p ^ 2 ≤ E * q ^ 2 * A * S_AP_ZMod.card * p ^ n := by
    have h := sum_omega_quad_bound XZ (fun xz ↦ (F1 xz.1 xz.2).filter (inSpan1 xz.1 xz.2))
      (fun xz _ ↦ (F2 xz.1 xz.2).filter (fun x'' ↦ ¬inSpan1 xz.1 xz.2 x'')) P3 hXZ_card
      (fun xz _ ↦ hF1_span1 xz.1 xz.2)
      (fun xz _ _ _ ↦ (Finset.card_filter_le _ _).trans (hF2_card xz.1 xz.2))
      (fun xz hxz _ _ x'' hx'' ↦ sum_card_good_and_zmodDot_two_mul u S_AP_ZMod xz.1
        (hv2_ne xz hxz) (fun c hc ↦ (Finset.mem_filter.mp hx'').2 ⟨c, hc⟩))
    exact h.trans_eq (by ring)
  have hc4_sum : (∑ ω, c4 ω) * p ^ 3 ≤ E * q ^ 3 * S_AP_ZMod.card * p ^ n := by
    have h := sum_omega_quad_bound XZ
      (fun xz ↦ (F1 xz.1 xz.2).filter (fun x' ↦ ¬inSpan1 xz.1 xz.2 x'))
      (fun xz x' ↦ (F2 xz.1 xz.2).filter (fun x'' ↦ ¬inSpan2 xz.1 xz.2 x' x'')) P4 hXZ_card
      (fun xz _ ↦ (Finset.card_filter_le _ _).trans (hF1_card xz.1 xz.2))
      (fun xz _ _ _ ↦ (Finset.card_filter_le _ _).trans (hF2_card xz.1 xz.2))
      (fun xz hxz x' hx' x'' hx'' ↦ sum_card_good_and_zmodDot_three_mul u S_AP_ZMod xz.1
        (hv2_ne xz hxz) (fun c hc ↦ (Finset.mem_filter.mp hx').2 ⟨c, hc⟩)
        (fun c₁ c₂ hc ↦ (Finset.mem_filter.mp hx'').2 ⟨c₁, c₂, hc⟩))
    exact h.trans_eq (by ring)
  calc
    (∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
        (bad2Set Φ u p n T_star S_AP_ZMod ω).card) * p ^ 3
      ≤ (∑ ω, (c1 ω + c2 ω + c3 ω + c4 ω)) * p ^ 3 :=
        Nat.mul_le_mul_right (p ^ 3) (Finset.sum_le_sum fun ω _ ↦ hpt ω)
    _ = (∑ ω, c1 ω) * p * p ^ 2 + (∑ ω, c2 ω) * p ^ 2 * p +
          (∑ ω, c3 ω) * p ^ 2 * p + (∑ ω, c4 ω) * p ^ 3 := by
        simp only [Finset.sum_add_distrib]
        ring
    _ ≤ (E * q * A ^ 2 * S_AP_ZMod.card * p ^ n) * p ^ 2 +
          (E * q ^ 2 * A ^ 2 * S_AP_ZMod.card * p ^ n) * p +
          (E * q ^ 2 * A * S_AP_ZMod.card * p ^ n) * p +
          E * q ^ 3 * S_AP_ZMod.card * p ^ n :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_right (p ^ 2) hc1_sum) (Nat.mul_le_mul_right p hc2_sum))
          (Nat.mul_le_mul_right p hc3_sum)) hc4_sum
    _ = (E * q * A ^ 2 * p ^ 2 + E * q ^ 2 * A ^ 2 * p + E * q ^ 2 * A * p + E * q ^ 3) *
          S_AP_ZMod.card * p ^ n := by ring

/-- Probabilistic existence of a large induced matching in `supportPow Φ n` by random linear
hashing into a `3`-AP-free subset `S_AP ⊆ {0, ..., (p - 1)/2}` and pruning collisions. -/
theorem exists_isInducedMatching_card_ge_of_isTightSet
    {V : Type*} [Fintype V] [DecidableEq V] {Φ : Set (Fin 3 → V)}
    (htight : IsTightSet Φ) {u : Fin 3 → V → ℤ}
    (hu_inj : ∀ i, Function.Injective (u i))
    (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {U p n : ℕ} (hu_bdd : ∀ i v, (u i v).natAbs ≤ U)
    [Fact (Nat.Prime p)] (hp : 4 * U < p) (hp4 : 4 < p)
    {t : (Fin 3 → V) → ℕ} (ht_ne : (jointTypeSet Φ n t).Nonempty)
    {S_AP : Finset ℕ} (hAP_sub : S_AP ⊆ Finset.range ((p + 1) / 2))
    (hAP_free : ThreeAPFree (S_AP : Set ℕ))
    (hcoeff : 8 * ((jointTypeSet Φ n t).card / minMarginalCard n t) * (4 * U + 1) ^ 2 * p ^ 2 +
        4 * ((jointTypeSet Φ n t).card / minMarginalCard n t) ^ 2 * (4 * U + 1) ^ 2 * p +
        2 * ((jointTypeSet Φ n t).card / minMarginalCard n t) ^ 3 ≤ p ^ 3) :
    ∃ D : Finset (Fin 3 → Fin n → V),
      IsInducedMatching (supportPow Φ n) (D : Set (Fin 3 → Fin n → V)) ∧
      (jointTypeSet Φ n t).card * S_AP.card ≤ 2 * p ^ 2 * D.card := by
  let T_star := jointTypeSet Φ n t
  let E := T_star.card
  let q := E / minMarginalCard n t
  let A := 4 * U + 1
  let S_AP_ZMod := S_AP.image (Nat.cast : ℕ → ZMod p)
  have hS_card : S_AP_ZMod.card = S_AP.card := card_image_natCast_of_subset_range hp4 hAP_sub
  let sumG := ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
    (goodSet u p n T_star S_AP_ZMod ω).card
  let sumB1 := ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
    (bad1Set u p n T_star S_AP_ZMod ω).card
  let sumB2 := ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
    (bad2Set Φ u p n T_star S_AP_ZMod ω).card
  let sumD := ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
    (matchSet Φ u p n T_star S_AP_ZMod ω).card
  have hsumG : sumG = E * S_AP.card * p ^ n := by
    have h := sum_card_goodSet u T_star S_AP_ZMod
    rwa [hS_card] at h
  have hsumB1 : sumB1 * p ≤ 3 * E * q * S_AP.card * p ^ n := by
    have h := sum_card_bad1Set_mul htight hu_inj hu_sum hu_bdd hp hp4 ht_ne S_AP_ZMod
    rwa [hS_card] at h
  have hsumB2 : sumB2 * p ^ 3 ≤
      (E * q * A ^ 2 * p ^ 2 + E * q ^ 2 * A ^ 2 * p + E * q ^ 2 * A * p + E * q ^ 3) *
        S_AP.card * p ^ n := by
    have h := sum_card_bad2Set_mul htight hu_inj hu_sum hu_bdd hp hp4 ht_ne hAP_sub hAP_free
    rwa [hS_card] at h
  have hbad_le : 2 * (sumB1 + sumB2) * p ^ 3 ≤ p ^ 3 * (E * S_AP.card * p ^ n) := by
    have h1 : 2 * sumB1 * p ^ 3 ≤ (6 * q * A ^ 2 * p ^ 2) * (E * S_AP.card * p ^ n) := by
      have hA2 : 1 ≤ A ^ 2 := by
        have hA1 : 1 ≤ A := by omega
        nlinarith
      calc
        2 * sumB1 * p ^ 3 = 2 * (sumB1 * p) * p ^ 2 := by ring
        _ ≤ 2 * (3 * E * q * S_AP.card * p ^ n) * p ^ 2 :=
          Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 2 hsumB1)
        _ = (6 * q * 1 * p ^ 2) * (E * S_AP.card * p ^ n) := by ring
        _ ≤ (6 * q * A ^ 2 * p ^ 2) * (E * S_AP.card * p ^ n) := by gcongr
    have h2 : 2 * sumB2 * p ^ 3 ≤
        (2 * q * A ^ 2 * p ^ 2 + 4 * q ^ 2 * A ^ 2 * p + 2 * q ^ 3) * (E * S_AP.card * p ^ n) := by
      have hA_le : A ≤ A ^ 2 := by
        have hA1 : 1 ≤ A := by omega
        nlinarith
      calc
        2 * sumB2 * p ^ 3 = 2 * (sumB2 * p ^ 3) := by ring
        _ ≤ 2 * ((E * q * A ^ 2 * p ^ 2 + E * q ^ 2 * A ^ 2 * p +
              E * q ^ 2 * A * p + E * q ^ 3) * S_AP.card * p ^ n) :=
          Nat.mul_le_mul_left 2 hsumB2
        _ = (2 * q * A ^ 2 * p ^ 2 + 2 * q ^ 2 * A ^ 2 * p + 2 * q ^ 2 * A * p + 2 * q ^ 3) *
              (E * S_AP.card * p ^ n) := by ring
        _ ≤ (2 * q * A ^ 2 * p ^ 2 + 4 * q ^ 2 * A ^ 2 * p + 2 * q ^ 3) *
              (E * S_AP.card * p ^ n) := by
          refine Nat.mul_le_mul_right _ ?_
          have hA_term : 2 * q ^ 2 * A * p ≤ 2 * q ^ 2 * A ^ 2 * p := by gcongr
          linarith
    calc
      2 * (sumB1 + sumB2) * p ^ 3 = 2 * sumB1 * p ^ 3 + 2 * sumB2 * p ^ 3 := by ring
      _ ≤ (8 * q * A ^ 2 * p ^ 2 + 4 * q ^ 2 * A ^ 2 * p + 2 * q ^ 3) *
            (E * S_AP.card * p ^ n) := by
          have := Nat.add_le_add h1 h2
          linarith
      _ ≤ p ^ 3 * (E * S_AP.card * p ^ n) := Nat.mul_le_mul_right _ hcoeff
  have hbad_half : 2 * (sumB1 + sumB2) ≤ E * S_AP.card * p ^ n :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_comm (p ^ 3)] using hbad_le)
      (pow_pos (by omega : 0 < p) 3)
  have hsumD_ge : E * S_AP.card * p ^ n ≤ 2 * sumD := by
    have hsum_cov : sumG ≤ sumD + sumB1 + sumB2 := by
      simpa [sumG, sumD, sumB1, sumB2, Finset.sum_add_distrib] using
        Finset.sum_le_sum fun ω _ ↦ card_goodSet_le_card_matchSet_add_bad Φ u p n T_star S_AP_ZMod ω
    omega
  have hex_ω : ∃ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
      E * S_AP.card ≤ 2 * p ^ 2 * (matchSet Φ u p n T_star S_AP_ZMod ω).card := by
    by_contra hnone
    push Not at hnone
    have hcard_Ω : Fintype.card ((Fin n → ZMod p) × ZMod p × ZMod p) = p ^ 2 * p ^ n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      ring
    have hlt : ∑ ω : (Fin n → ZMod p) × ZMod p × ZMod p,
          (2 * p ^ 2 * (matchSet Φ u p n T_star S_AP_ZMod ω).card) <
        ∑ _ω : (Fin n → ZMod p) × ZMod p × ZMod p, (E * S_AP.card) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ hnone ω
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_Ω, smul_eq_mul] at hlt
    have hlt' : 2 * p ^ 2 * sumD < p ^ 2 * (E * S_AP.card * p ^ n) := by
      calc
        2 * p ^ 2 * sumD < p ^ 2 * p ^ n * (E * S_AP.card) := hlt
        _ = p ^ 2 * (E * S_AP.card * p ^ n) := by ring
    have hge' : p ^ 2 * (E * S_AP.card * p ^ n) ≤ 2 * p ^ 2 * sumD := by
      calc
        p ^ 2 * (E * S_AP.card * p ^ n) ≤ p ^ 2 * (2 * sumD) := Nat.mul_le_mul_left _ hsumD_ge
        _ = 2 * p ^ 2 * sumD := by ring
    exact absurd hge' (not_le_of_gt hlt')
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  exact ⟨matchSet Φ u p n T_star S_AP_ZMod ω₀,
    isInducedMatching_matchSet htight u p n S_AP_ZMod ω₀, hω₀⟩

end Papers.arxiv_2111_08262
