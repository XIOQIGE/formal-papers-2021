module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Dieter Jungnickel,
   "Partitioned difference families: the storm has not yet passed", arXiv:2103.00646,
   https://arxiv.org/abs/2103.00646. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00646.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Explicit Construction of `(v, k, (k - 1) / 2)`-DDFs, Result 2, and the `v = 1729` Example

Formalization of Section 2 and Subsection 2.2 ("Comments on Result 2") of Buratti–Jungnickel
(`arXiv:2103.00646`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Associate classes of a finite product of finite fields (`associateClass`,
   `associated_iff_support_eq`, `card_associateClass`, `biUnion_associateClass_nonempty`).
2. Explicit construction of `(v, k, (k - 1) / 2)`-DDFs (`explicitGen`, `explicitSubgroup`,
   `explicitSlice`, `explicitSigma`, `explicitRepSet`, `explicitBlock`,
   `isDisjointDifferenceFamily_explicitDDF`).
3. Proof of Result 2 (`result2`) in `RingOfPrimePowers v` for odd `k` and prime-power factors
   congruent to `1` modulo `2 * k`.
4. Verification of the concrete example `v = 1729, k = 3` in `ZMod 7 × ZMod 13 × ZMod 19` and
   `RingOfPrimePowers 1729`, with `|X| = 288` and `24` choice functions (`example1729_isDDF`,
   `example1729_isDDF_ringOfPrimePowers`, `example1729_choice_count`).
-/

public section

namespace Papers.arxiv_2103_00646

open Finset

section AssociateClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- The associate class indexed by `s : Finset ι` in `∀ i, F i`, consisting of elements whose
nonzero coordinates are precisely those in `s`. -/
def associateClass (s : Finset ι) : Finset (∀ i, F i) :=
  Finset.univ.filter fun x ↦ ∀ i, x i ≠ 0 ↔ i ∈ s

/-- Definitional unfolding of `associateClass`. -/
lemma associateClass_def (s : Finset ι) :
    associateClass (F := F) s = Finset.univ.filter fun x ↦ ∀ i, x i ≠ 0 ↔ i ∈ s := by rfl

/-- Membership characterization for `associateClass`. -/
@[simp, grind =]
lemma mem_associateClass_iff {s : Finset ι} {x : ∀ i, F i} :
    x ∈ associateClass (F := F) s ↔ ∀ i, x i ≠ 0 ↔ i ∈ s := by
  simp [associateClass]

/-- The empty-support associate class is `{0}`. -/
lemma associateClass_empty : associateClass (F := F) ∅ = {0} := by
  ext x
  simp [funext_iff]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
private lemma associated_iff_forall_ne_zero {x y : ∀ i, F i} :
    Associated x y ↔ ∀ i, x i ≠ 0 ↔ y i ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ i
    have hu : ((u : ∀ i, F i) i) ≠ 0 := (MulEquiv.piUnits u i).ne_zero
    simp [hu]
  · intro hxy
    classical
    let uCoord : ∀ i, (F i)ˣ := fun i ↦
      if h : x i ≠ 0 then Units.mk0 (y i / x i) (div_ne_zero ((hxy i).mp h) h) else 1
    refine ⟨MulEquiv.piUnits.symm uCoord, funext fun i ↦ ?_⟩
    change x i * (uCoord i : F i) = y i
    by_cases hx : x i = 0
    · have hy : y i = 0 := not_not.mp fun h ↦ (hxy i).mpr h hx
      simp [uCoord, hx, hy]
    · simp [uCoord, hx, mul_div_cancel₀ _ hx]

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- Two elements of a finite product of finite fields are associates iff they have the same
support of nonzero coordinates. -/
theorem associated_iff_support_eq {x y : ∀ i, F i} :
    Associated x y ↔ (Finset.univ.filter fun i ↦ x i ≠ 0) = Finset.univ.filter fun i ↦ y i ≠ 0 := by
  rw [associated_iff_forall_ne_zero, Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Elements in `associateClass s` are characterized up to `Associated` by any representative. -/
theorem mem_associateClass_iff_associated {s : Finset ι} {x y : ∀ i, F i}
    (hx : x ∈ associateClass (F := F) s) :
    y ∈ associateClass (F := F) s ↔ Associated x y := by
  classical
  have hx' : ∀ i, x i ≠ 0 ↔ i ∈ s := by
    simpa [associateClass] using hx
  rw [mem_associateClass_iff, associated_iff_forall_ne_zero]
  constructor
  · intro hy i
    exact (hx' i).trans (hy i).symm
  · intro hxy i
    exact (hxy i).symm.trans (hx' i)

/-- Cardinality of `associateClass s` is `∏ i ∈ s, (|F i| - 1)`. -/
theorem card_associateClass (s : Finset ι) :
    #(associateClass (F := F) s) = ∏ i ∈ s, (Fintype.card (F i) - 1) := by
  let e : {x : ∀ i, F i // x ∈ associateClass (F := F) s} ≃ ∀ i : s, (F i.1)ˣ :=
    { toFun := fun x i ↦ Units.mk0 (x.1 i.1) ((mem_associateClass_iff.mp x.2 i.1).mpr i.2)
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ s then ((f ⟨i, hi⟩ : (F i)ˣ) : F i) else 0,
         mem_associateClass_iff.mpr fun i ↦ by
           split_ifs with hi
           · simp [hi, Units.ne_zero]
           · simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ s
        · simp [hi]
        · have hx0 : x i = 0 := not_not.mp fun h ↦ hi ((mem_associateClass_iff.mp hx i).mp h)
          simp [hi, hx0]
      right_inv := fun f ↦ by
        ext i
        simp [i.2] }
  rw [← Fintype.card_coe (associateClass (F := F) s), Fintype.card_congr e, Fintype.card_pi]
  simp_rw [Fintype.card_units]
  exact Finset.prod_coe_sort s fun i ↦ Fintype.card (F i) - 1

/-- Distinct subsets of `ι` yield disjoint associate classes. -/
theorem pairwiseDisjoint_associateClass :
    (Set.univ : Set (Finset ι)).PairwiseDisjoint (associateClass (F := F)) := by
  intro s _ t _ hst
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxs hxt
  apply hst
  ext i
  exact (mem_associateClass_iff.mp hxs i).symm.trans (mem_associateClass_iff.mp hxt i)

/-- Nonempty associate classes partition `(∀ i, F i) \ {0}`. -/
theorem biUnion_associateClass_nonempty :
    (Finset.univ.filter Finset.Nonempty).biUnion (associateClass (F := F)) =
      Finset.univ.erase (0 : ∀ i, F i) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_associateClass_iff, Finset.mem_erase, ne_eq, and_true]
  constructor
  · rintro ⟨s, ⟨i, hi⟩, hxs⟩ hx0
    have hxi : x i ≠ 0 := (hxs i).mpr hi
    exact hxi (congrFun hx0 i)
  · intro hx0
    let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
    have hs : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hx0
      ext i
      by_contra hxi
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [hne] at hi
      simp at hi
    refine ⟨s, hs, fun i ↦ ?_⟩
    simp [s]

end AssociateClasses

section ExplicitDDF

section SingleFieldDecomp

private lemma units_neg_one_ne_one {K : Type*} [Field K] [Fintype K] {k n : ℕ}
    (hcard : Fintype.card K = 2 * k * n + 1) : (-1 : Kˣ) ≠ 1 := by
  intro h
  have h1 : (2 : K) = 0 := by
    have hval : (-1 : K) = 1 := congrArg Units.val h
    calc
      (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by rw [hval]
      _ = 0 := add_neg_cancel 1
  have h2smul : 2 • (1 : K) = 0 := by simpa [nsmul_eq_mul] using h1
  have hadd : addOrderOf (1 : K) = 2 := by
    rw [addOrderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨h2smul, fun m hm hpos ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    simp
  have hdvd : 2 ∣ Fintype.card K := hadd ▸ addOrderOf_dvd_card
  rw [hcard, mul_assoc] at hdvd
  exact absurd ((Nat.dvd_add_right (dvd_mul_right 2 (k * n))).mp hdvd) (by decide)

private lemma orderOf_pow_two_mul {K : Type*} [Field K] [Fintype K] {k n : ℕ}
    (hcard : Fintype.card K = 2 * k * n + 1)
    {ω : Kˣ} (hω : orderOf ω = 2 * k * n) : orderOf (ω ^ (2 * n)) = k := by
  have hpos : 0 < 2 * k * n := by
    have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  have hn : 0 < n := Nat.pos_of_mul_pos_left hpos
  rw [orderOf_pow, hω]
  have hmul : 2 * k * n = (2 * n) * k := by ring
  have hgcd : Nat.gcd (2 * k * n) (2 * n) = 2 * n := by
    rw [hmul]
    exact Nat.gcd_eq_right (dvd_mul_right (2 * n) k)
  rw [hgcd, hmul, Nat.mul_div_right k (by omega)]

private lemma field_unit_decomp_inj {K : Type*} [Field K] [Fintype K] {k n : ℕ}
    (hk : Odd k) (hcard : Fintype.card K = 2 * k * n + 1)
    {ω : Kˣ} (hω : orderOf ω = 2 * k * n) :
    Function.Injective (fun p : Bool × Finset.Icc 1 n × Fin k ↦
      (if p.1 then (1 : Kˣ) else -1) * ω ^ p.2.1.1 * (ω ^ (2 * n)) ^ p.2.2.1) := by
  have hkpos : 0 < k := by obtain ⟨t, rfl⟩ := hk; omega
  have hne : (-1 : Kˣ) ≠ 1 := units_neg_one_ne_one hcard
  have hord : orderOf (ω ^ (2 * n)) = k := orderOf_pow_two_mul hcard hω
  rintro ⟨b₁, ⟨j₁, hj₁⟩, ⟨m₁, hm₁⟩⟩ ⟨b₂, ⟨j₂, hj₂⟩, ⟨m₂, hm₂⟩⟩ heq
  dsimp only at heq
  simp only [Finset.mem_Icc] at hj₁ hj₂
  set u₁ : Kˣ := if b₁ then 1 else -1
  set u₂ : Kˣ := if b₂ then 1 else -1
  have hu₁k : u₁ ^ k = u₁ := by
    cases b₁
    · exact Units.ext (by simp [u₁, hk.neg_one_pow])
    · simp [u₁]
  have hu₂k : u₂ ^ k = u₂ := by
    cases b₂
    · exact Units.ext (by simp [u₂, hk.neg_one_pow])
    · simp [u₂]
  have hu₁2 : u₁ ^ 2 = 1 := by cases b₁ <;> simp [u₁]
  have hu₂2 : u₂ ^ 2 = 1 := by cases b₂ <;> simp [u₂]
  have hpowk := congrArg (· ^ k) heq
  have hmk₁ : ((ω ^ (2 * n)) ^ m₁) ^ k = 1 := by
    rw [← pow_mul, mul_comm m₁ k, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hmk₂ : ((ω ^ (2 * n)) ^ m₂) ^ k = 1 := by
    rw [← pow_mul, mul_comm m₂ k, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  simp only [mul_pow, hu₁k, hu₂k, hmk₁, hmk₂, mul_one] at hpowk
  have hpow2k := congrArg (· ^ 2) hpowk
  have hu₁k2 : ((u₁ : Kˣ) ^ 2) ^ k = 1 := by rw [hu₁2, one_pow]
  have hu₂k2 : ((u₂ : Kˣ) ^ 2) ^ k = 1 := by rw [hu₂2, one_pow]
  simp only [mul_pow, hu₁2, hu₂2, one_mul, ← pow_mul] at hpow2k
  have hj_eq : j₁ = j₂ := by
    rcases le_total j₁ j₂ with hle | hle
    · have hle_prod : j₁ * k * 2 ≤ j₂ * k * 2 :=
        Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right k hle)
      have hdvd : orderOf ω ∣ j₂ * k * 2 - j₁ * k * 2 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : ω ^ (j₁ * k * 2) * ω ^ (j₂ * k * 2 - j₁ * k * 2) = ω ^ (j₁ * k * 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hle_prod, ← hpow2k]
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      rw [hω] at hdvd
      have hdvd' : 2 * k * n ∣ 2 * k * (j₂ - j₁) := by
        convert hdvd using 1
        rw [Nat.mul_sub_left_distrib]
        ring_nf
      have hn_dvd : n ∣ j₂ - j₁ := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 * k)).mp hdvd'
      have hj0 : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hn_dvd (by omega)
      omega
    · have hle_prod : j₂ * k * 2 ≤ j₁ * k * 2 :=
        Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right k hle)
      have hdvd : orderOf ω ∣ j₁ * k * 2 - j₂ * k * 2 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : ω ^ (j₂ * k * 2) * ω ^ (j₁ * k * 2 - j₂ * k * 2) = ω ^ (j₂ * k * 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hle_prod, hpow2k]
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      rw [hω] at hdvd
      have hdvd' : 2 * k * n ∣ 2 * k * (j₁ - j₂) := by
        convert hdvd using 1
        rw [Nat.mul_sub_left_distrib]
        ring_nf
      have hn_dvd : n ∣ j₁ - j₂ := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 * k)).mp hdvd'
      have hj0 : j₁ - j₂ = 0 := Nat.eq_zero_of_dvd_of_lt hn_dvd (by omega)
      omega
  subst hj_eq
  have hu_eq : u₁ = u₂ := mul_right_cancel hpowk
  have hb_eq : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hu_eq hne
    · exact absurd hu_eq.symm hne
    · rfl
  subst hb_eq
  have hm_eq_pow : (ω ^ (2 * n)) ^ m₁ = (ω ^ (2 * n)) ^ m₂ := by
    rw [mul_assoc, mul_assoc] at heq
    exact mul_left_cancel (mul_left_cancel heq)
  have hm_eq : m₁ = m₂ := by
    rcases le_total m₁ m₂ with hle | hle
    · have hdvd : orderOf (ω ^ (2 * n)) ∣ m₂ - m₁ := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : (ω ^ (2 * n)) ^ m₁ * (ω ^ (2 * n)) ^ (m₂ - m₁) = (ω ^ (2 * n)) ^ m₁ := by
          rw [← pow_add, Nat.add_sub_cancel' hle, ← hm_eq_pow]
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      rw [hord] at hdvd
      have hm0 : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : orderOf (ω ^ (2 * n)) ∣ m₁ - m₂ := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : (ω ^ (2 * n)) ^ m₂ * (ω ^ (2 * n)) ^ (m₁ - m₂) = (ω ^ (2 * n)) ^ m₂ := by
          rw [← pow_add, Nat.add_sub_cancel' hle, hm_eq_pow]
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      rw [hord] at hdvd
      have hm0 : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  subst hm_eq
  rfl

private lemma field_unit_decomp_bij {K : Type*} [Field K] [Fintype K] {k n : ℕ}
    (hk : Odd k) (hcard : Fintype.card K = 2 * k * n + 1)
    {ω : Kˣ} (hω : orderOf ω = 2 * k * n) :
    Function.Bijective (fun p : Bool × Finset.Icc 1 n × Fin k ↦
      (if p.1 then (1 : Kˣ) else -1) * ω ^ p.2.1.1 * (ω ^ (2 * n)) ^ p.2.2.1) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨field_unit_decomp_inj hk hcard hω, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Nat.card_Icc, Fintype.card_fin, Fintype.card_units, hcard]
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have h2 : 2 * k * n + 1 - 1 = 2 * k * n := Nat.add_sub_cancel (2 * k * n) 1
  rw [h1, h2]
  ring

end SingleFieldDecomp

section Construction

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]

/-- Generator `(ω_1^{2n_1}, ..., ω_t^{2n_t})` of the subgroup `A` of order `k` in `U(R_v)`. -/
def explicitGen (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) : (∀ i, F i)ˣ :=
  MulEquiv.piUnits.symm fun i ↦ (ω i) ^ (2 * n i)

/-- Definitional unfolding of `explicitGen`. -/
lemma explicitGen_def (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) :
    explicitGen n ω = MulEquiv.piUnits.symm fun i ↦ (ω i) ^ (2 * n i) := by rfl

/-- Coordinate evaluation of `explicitGen` in `∀ i, F i`. -/
@[simp]
lemma explicitGen_apply (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (i : ι) :
    ((explicitGen n ω : (∀ i, F i)ˣ) : ∀ i, F i) i = ((ω i ^ (2 * n i) : (F i)ˣ) : F i) := by rfl

/-- Coordinate evaluation of `MulEquiv.piUnits (explicitGen n ω)`. -/
@[simp]
lemma mulEquiv_piUnits_explicitGen_apply (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (i : ι) :
    MulEquiv.piUnits (explicitGen n ω) i = ω i ^ (2 * n i) := by
  simp [explicitGen]

/-- Subgroup `A = ⟨(ω_1^{2n_1}, ..., ω_t^{2n_t})⟩` of `(∀ i, F i)ˣ`. -/
def explicitSubgroup (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) : Subgroup (∀ i, F i)ˣ :=
  Subgroup.zpowers (explicitGen n ω)

/-- Definitional unfolding of `explicitSubgroup`. -/
lemma explicitSubgroup_def (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) :
    explicitSubgroup n ω = Subgroup.zpowers (explicitGen n ω) := by rfl

/-- Membership characterization for `explicitSubgroup`. -/
@[simp]
lemma mem_explicitSubgroup_iff (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (a : (∀ i, F i)ˣ) :
    a ∈ explicitSubgroup n ω ↔ a ∈ Subgroup.zpowers (explicitGen n ω) := Iff.rfl

private lemma explicitGen_pow_eq_one {k : ℕ} (n : ι → ℕ) (ω : ∀ i, (F i)ˣ)
    (hω : ∀ i, orderOf (ω i) = 2 * k * n i) :
    explicitGen n ω ^ k = 1 := by
  apply MulEquiv.piUnits.injective
  rw [map_pow, map_one]
  ext1 i
  rw [Pi.pow_apply, Pi.one_apply, mulEquiv_piUnits_explicitGen_apply, ← pow_mul]
  have hmul : 2 * n i * k = 2 * k * n i := by ring
  rw [hmul, ← hω i, pow_orderOf_eq_one]

/-- The order of `explicitGen n ω` is `k` when `ι` is nonempty and `0 < k`. -/
theorem orderOf_explicitGen [Nonempty ι] [∀ i, Fintype (F i)] {k : ℕ} (hk : 0 < k)
    (n : ι → ℕ) (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i) :
    orderOf (explicitGen n ω) = k := by
  rw [orderOf_eq_iff hk]
  refine ⟨explicitGen_pow_eq_one n ω hω, fun m hm hpos hpow ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀ : (ω i₀ ^ (2 * n i₀)) ^ m = 1 := by
    have h := congrArg (fun u ↦ MulEquiv.piUnits u i₀) hpow
    simpa [map_pow] using h
  have hord : orderOf (ω i₀ ^ (2 * n i₀)) = k :=
    orderOf_pow_two_mul (hcard i₀) (hω i₀)
  have hdvd : k ∣ m := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hi₀
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hm)

/-- The subgroup `explicitSubgroup n ω` has cardinality `k`. -/
theorem card_explicitSubgroup [Nonempty ι] [∀ i, Fintype (F i)] {k : ℕ} (hk : 0 < k)
    (n : ι → ℕ) (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i) :
    Nat.card (explicitSubgroup n ω) = k := by
  rw [explicitSubgroup, Nat.card_zpowers, orderOf_explicitGen hk n hcard ω hω]

/-- The slice `S_i = {ω_i^j | 1 ≤ j ≤ n_i}` in coordinate field `F i`. -/
def explicitSlice [∀ i, DecidableEq (F i)] (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (i : ι) :
    Finset (F i) :=
  (Finset.Icc 1 (n i)).image fun j ↦ ((ω i ^ j : (F i)ˣ) : F i)

/-- Definitional unfolding of `explicitSlice`. -/
lemma explicitSlice_def [∀ i, DecidableEq (F i)] (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (i : ι) :
    explicitSlice n ω i = (Finset.Icc 1 (n i)).image fun j ↦ ((ω i ^ j : (F i)ˣ) : F i) := by
  rfl

/-- Membership characterization for `explicitSlice`. -/
@[simp]
lemma mem_explicitSlice_iff [∀ i, DecidableEq (F i)] {n : ι → ℕ} {ω : ∀ i, (F i)ˣ}
    {i : ι} {a : F i} :
    a ∈ explicitSlice n ω i ↔ ∃ j ∈ Finset.Icc 1 (n i), ((ω i ^ j : (F i)ˣ) : F i) = a := by
  simp [explicitSlice]

/-- Cardinality of `explicitSlice n ω i` is `n i`. -/
theorem card_explicitSlice [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {k : ℕ} (hk : 0 < k)
    (n : ι → ℕ) (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i) (i : ι) :
    #(explicitSlice n ω i) = n i := by
  rw [explicitSlice, Finset.card_image_of_injOn]
  · simp
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have heq' : ω i ^ j₁ = ω i ^ j₂ := Units.ext heq
    have h2 : 2 ≤ Fintype.card (F i) := Fintype.one_lt_card
    rw [hcard i] at h2
    have hpos : 0 < 2 * k * n i := by omega
    have hn : 0 < n i := Nat.pos_of_mul_pos_left hpos
    have hlt1 : j₁ < orderOf (ω i) := by rw [hω i]; nlinarith
    have hlt2 : j₂ < orderOf (ω i) := by rw [hω i]; nlinarith
    rcases le_total j₁ j₂ with hle | hle
    · have hdvd : orderOf (ω i) ∣ j₂ - j₁ := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : ω i ^ j₁ * ω i ^ (j₂ - j₁) = ω i ^ j₁ := by
          rw [← pow_add, Nat.add_sub_cancel' hle, ← heq']
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      have hj0 : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : orderOf (ω i) ∣ j₁ - j₂ := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : ω i ^ j₂ * ω i ^ (j₁ - j₂) = ω i ^ j₂ := by
          rw [← pow_add, Nat.add_sub_cancel' hle, heq']
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      have hj0 : j₁ - j₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega

section RepAndBlocks

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Representatives `σ(C_s)` inside the nonzero associate class `associateClass s`. -/
def explicitSigma (n : ι → ℕ) (ω : ∀ i, (F i)ˣ)
    (pick : (s : Finset ι) → s.Nonempty → ι) (s : Finset ι) (hs : s.Nonempty) :
    Finset (∀ i, F i) :=
  (associateClass s).filter fun x ↦ x (pick s hs) ∈ explicitSlice n ω (pick s hs)

/-- Definitional unfolding of `explicitSigma`. -/
lemma explicitSigma_def (n : ι → ℕ) (ω : ∀ i, (F i)ˣ)
    (pick : (s : Finset ι) → s.Nonempty → ι) (s : Finset ι) (hs : s.Nonempty) :
    explicitSigma (F := F) n ω pick s hs =
      (associateClass s).filter fun x ↦ x (pick s hs) ∈ explicitSlice n ω (pick s hs) := by rfl

/-- Membership characterization for `explicitSigma`. -/
@[simp]
lemma mem_explicitSigma_iff {n : ι → ℕ} {ω : ∀ i, (F i)ˣ}
    {pick : (s : Finset ι) → s.Nonempty → ι} {s : Finset ι} {hs : s.Nonempty} {x : ∀ i, F i} :
    x ∈ explicitSigma (F := F) n ω pick s hs ↔
      x ∈ associateClass (F := F) s ∧ x (pick s hs) ∈ explicitSlice n ω (pick s hs) := by
  simp [explicitSigma]

private noncomputable def sigmaEquiv {k : ℕ} (hk : Odd k) (n : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i)
    (pick : (s : Finset ι) → s.Nonempty → ι) (hpick : ∀ s hs, pick s hs ∈ s)
    (s : Finset ι) (hs : s.Nonempty) :
    Bool × Fin k × {x : ∀ i, F i // x ∈ explicitSigma (F := F) n ω pick s hs} ≃
      {y : ∀ i, F i // y ∈ associateClass (F := F) s} := by
  classical
  let f : Bool × Fin k × {x : ∀ i, F i // x ∈ explicitSigma (F := F) n ω pick s hs} →
      {y : ∀ i, F i // y ∈ associateClass (F := F) s} :=
    fun ⟨b, m, ⟨x, hx⟩⟩ ↦
      ⟨(if b then (1 : ∀ i, F i) else -1) * x *
          ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i),
       by
         have hxs := mem_explicitSigma_iff.mp hx
         rw [mem_associateClass_iff]
         intro i
         have hx_i : x i ≠ 0 ↔ i ∈ s := mem_associateClass_iff.mp hxs.1 i
         have hm : ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) i ≠ 0 :=
           (MulEquiv.piUnits (explicitGen n ω ^ m.1) i).ne_zero
         cases b <;> simpa [Pi.mul_apply, mul_ne_zero_iff, hm] using hx_i⟩
  have hbij : Function.Bijective f := by
    let i₀ := pick s hs
    have hi₀ : i₀ ∈ s := hpick s hs
    have hcoordBij := field_unit_decomp_bij hk (hcard i₀) (hω i₀)
    constructor
    · rintro ⟨b₁, m₁, ⟨x₁, hx₁⟩⟩ ⟨b₂, m₂, ⟨x₂, hx₂⟩⟩ heq
      have hval : (if b₁ then (1 : ∀ i, F i) else -1) * x₁ *
            ((explicitGen n ω ^ m₁.1 : (∀ i, F i)ˣ) : ∀ i, F i) =
          (if b₂ then (1 : ∀ i, F i) else -1) * x₂ *
            ((explicitGen n ω ^ m₂.1 : (∀ i, F i)ˣ) : ∀ i, F i) := congrArg Subtype.val heq
      rw [mem_explicitSigma_iff] at hx₁ hx₂
      rcases mem_explicitSlice_iff.mp hx₁.2 with ⟨j₁, hj₁, hxj₁⟩
      rcases mem_explicitSlice_iff.mp hx₂.2 with ⟨j₂, hj₂, hxj₂⟩
      have hval_i₀ :
          ((if b₁ then (1 : (F i₀)ˣ) else -1) * ω i₀ ^ j₁ * (ω i₀ ^ (2 * n i₀)) ^ m₁.1 :
            (F i₀)ˣ) =
          (if b₂ then (1 : (F i₀)ˣ) else -1) * ω i₀ ^ j₂ * (ω i₀ ^ (2 * n i₀)) ^ m₂.1 := by
        apply Units.ext
        have h := congrFun hval i₀
        dsimp only [Pi.mul_apply] at h
        have hb₁' : ((if b₁ then (1 : ∀ i, F i) else -1) i₀) =
            ((if b₁ then (1 : (F i₀)ˣ) else -1 : (F i₀)ˣ) : F i₀) := by cases b₁ <;> rfl
        have hb₂' : ((if b₂ then (1 : ∀ i, F i) else -1) i₀) =
            ((if b₂ then (1 : (F i₀)ˣ) else -1 : (F i₀)ˣ) : F i₀) := by cases b₂ <;> rfl
        have hm₁' : (((explicitGen n ω ^ m₁.1 : (∀ i, F i)ˣ) : ∀ i, F i) i₀) =
            (((ω i₀ ^ (2 * n i₀)) ^ m₁.1 : (F i₀)ˣ) : F i₀) := by
          simp [Units.val_pow_eq_pow_val]
        have hm₂' : (((explicitGen n ω ^ m₂.1 : (∀ i, F i)ˣ) : ∀ i, F i) i₀) =
            (((ω i₀ ^ (2 * n i₀)) ^ m₂.1 : (F i₀)ˣ) : F i₀) := by
          simp [Units.val_pow_eq_pow_val]
        rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
          ← hb₁', ← hb₂', hxj₁, hxj₂, ← hm₁', ← hm₂']
        exact h
      have hp := @hcoordBij.1 (b₁, ⟨j₁, hj₁⟩, m₁) (b₂, ⟨j₂, hj₂⟩, m₂) hval_i₀
      have hb_eq : b₁ = b₂ := congrArg Prod.fst hp
      have hm_eq : m₁ = m₂ := congrArg (fun z ↦ z.2.2) hp
      subst hb_eq hm_eq
      let u : (∀ i, F i)ˣ := (if b₁ then 1 else -1) * explicitGen n ω ^ m₁.1
      have hux : x₁ * (u : ∀ i, F i) = x₂ * (u : ∀ i, F i) := by
        have huval : (u : ∀ i, F i) =
            (if b₁ then (1 : ∀ i, F i) else -1) *
              ((explicitGen n ω ^ m₁.1 : (∀ i, F i)ˣ) : ∀ i, F i) := by
          cases b₁ <;> simp [u]
        calc
          x₁ * (u : ∀ i, F i) = (if b₁ then (1 : ∀ i, F i) else -1) * x₁ *
              ((explicitGen n ω ^ m₁.1 : (∀ i, F i)ˣ) : ∀ i, F i) := by
            rw [huval]; ring
          _ = (if b₁ then (1 : ∀ i, F i) else -1) * x₂ *
              ((explicitGen n ω ^ m₁.1 : (∀ i, F i)ˣ) : ∀ i, F i) := hval
          _ = x₂ * (u : ∀ i, F i) := by rw [huval]; ring
      have hx_eq : x₁ = x₂ := by
        have hinv := congrArg (· * ((u⁻¹ : (∀ i, F i)ˣ) : ∀ i, F i)) hux
        simpa [mul_assoc, ← Units.val_mul] using hinv
      subst hx_eq
      rfl
    · rintro ⟨y, hy⟩
      have hyi₀ : y i₀ ≠ 0 := (mem_associateClass_iff.mp hy i₀).mpr hi₀
      obtain ⟨⟨b, ⟨j, hj⟩, m⟩, hcoord⟩ := hcoordBij.2 (Units.mk0 (y i₀) hyi₀)
      let u : (∀ i, F i)ˣ := (if b then 1 else -1) * explicitGen n ω ^ m.1
      let x : ∀ i, F i := y * ((u⁻¹ : (∀ i, F i)ˣ) : ∀ i, F i)
      have hxu : x * (u : ∀ i, F i) = y := by simp [x, mul_assoc]
      have hx_assoc : x ∈ associateClass (F := F) s := by
        rw [mem_associateClass_iff_associated hy]
        exact ⟨u⁻¹, rfl⟩
      have hxi₀ : x i₀ = ((ω i₀ ^ j : (F i₀)ˣ) : F i₀) := by
        have hu_i₀ : ((u : (∀ i, F i)ˣ) : ∀ i, F i) i₀ =
            (((if b then (1 : (F i₀)ˣ) else -1) * (ω i₀ ^ (2 * n i₀)) ^ m.1 :
              (F i₀)ˣ) : F i₀) := by
          cases b <;> simp [u, Units.val_pow_eq_pow_val]
        have hy_i₀ : y i₀ = (((if b then (1 : (F i₀)ˣ) else -1) * ω i₀ ^ j *
            (ω i₀ ^ (2 * n i₀)) ^ m.1 : (F i₀)ˣ) : F i₀) :=
          congrArg Units.val hcoord.symm
        have hmul_eq : x i₀ * (((if b then (1 : (F i₀)ˣ) else -1) *
              (ω i₀ ^ (2 * n i₀)) ^ m.1 : (F i₀)ˣ) : F i₀) =
            ((ω i₀ ^ j : (F i₀)ˣ) : F i₀) * (((if b then (1 : (F i₀)ˣ) else -1) *
              (ω i₀ ^ (2 * n i₀)) ^ m.1 : (F i₀)ˣ) : F i₀) := by
          calc
            x i₀ * (((if b then (1 : (F i₀)ˣ) else -1) *
                  (ω i₀ ^ (2 * n i₀)) ^ m.1 : (F i₀)ˣ) : F i₀)
              = (x * (u : ∀ i, F i)) i₀ := by rw [Pi.mul_apply, hu_i₀]
            _ = y i₀ := by rw [hxu]
            _ = ((ω i₀ ^ j : (F i₀)ˣ) : F i₀) * (((if b then (1 : (F i₀)ˣ) else -1) *
                  (ω i₀ ^ (2 * n i₀)) ^ m.1 : (F i₀)ˣ) : F i₀) := by
              rw [hy_i₀]; simp only [Units.val_mul]; ring
        exact mul_right_cancel₀
          (((if b then (1 : (F i₀)ˣ) else -1) * (ω i₀ ^ (2 * n i₀)) ^ m.1).ne_zero) hmul_eq
      have hx_sigma : x ∈ explicitSigma (F := F) n ω pick s hs :=
        mem_explicitSigma_iff.mpr ⟨hx_assoc, mem_explicitSlice_iff.mpr ⟨j, hj, hxi₀.symm⟩⟩
      refine ⟨(b, m, ⟨x, hx_sigma⟩), Subtype.ext ?_⟩
      have huval : (u : ∀ i, F i) =
          (if b then (1 : ∀ i, F i) else -1) *
            ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) := by
        cases b <;> simp [u]
      calc
        (if b then (1 : ∀ i, F i) else -1) * x *
            ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i)
          = x * (u : ∀ i, F i) := by rw [huval]; ring
        _ = y := hxu
  exact Equiv.ofBijective f hbij

/-- Each `explicitSigma` slice has cardinality `|associateClass s| / (2 * k)`. -/
theorem card_explicitSigma {k : ℕ} (hk : Odd k) (n : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i)
    (pick : (s : Finset ι) → s.Nonempty → ι) (hpick : ∀ s hs, pick s hs ∈ s)
    (s : Finset ι) (hs : s.Nonempty) :
    2 * k * #(explicitSigma (F := F) n ω pick s hs) = #(associateClass (F := F) s) := by
  have hcard_eq := Fintype.card_congr (sigmaEquiv hk n hcard ω hω pick hpick s hs)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe, ← mul_assoc] at hcard_eq
  exact hcard_eq

/-- Set of base-block representatives `X = ⋃_{C ∈ C*} σ(C)`. -/
def explicitRepSet (n : ι → ℕ) (ω : ∀ i, (F i)ˣ)
    (pick : (s : Finset ι) → s.Nonempty → ι) : Finset (∀ i, F i) :=
  (Finset.univ.filter Finset.Nonempty).biUnion fun s ↦
    if hs : s.Nonempty then explicitSigma (F := F) n ω pick s hs else ∅

/-- Definitional unfolding of `explicitRepSet`. -/
lemma explicitRepSet_def (n : ι → ℕ) (ω : ∀ i, (F i)ˣ)
    (pick : (s : Finset ι) → s.Nonempty → ι) :
    explicitRepSet (F := F) n ω pick =
      (Finset.univ.filter Finset.Nonempty).biUnion fun s ↦
        if hs : s.Nonempty then explicitSigma (F := F) n ω pick s hs else ∅ := by rfl

/-- Membership characterization for `explicitRepSet`. -/
@[simp]
lemma mem_explicitRepSet_iff {n : ι → ℕ} {ω : ∀ i, (F i)ˣ}
    {pick : (s : Finset ι) → s.Nonempty → ι} {x : ∀ i, F i} :
    x ∈ explicitRepSet (F := F) n ω pick ↔
      ∃ (s : Finset ι) (hs : s.Nonempty), x ∈ explicitSigma (F := F) n ω pick s hs := by
  simp only [explicitRepSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [dite_eq_left_of_eq_true (eq_true hs)] at hx
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, by rwa [dite_eq_left_of_eq_true (eq_true hs)]⟩

/-- Total cardinality identity `2 * k * |X| = v - 1` for `explicitRepSet`. -/
theorem card_explicitRepSet {k : ℕ} (hk : Odd k) (n : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i)
    (pick : (s : Finset ι) → s.Nonempty → ι) (hpick : ∀ s hs, pick s hs ∈ s) :
    2 * k * #(explicitRepSet (F := F) n ω pick) = (∏ i, (2 * k * n i + 1)) - 1 := by
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter Finset.Nonempty : Finset (Finset ι)) : Set (Finset ι))
      (fun s ↦ if hs : s.Nonempty then explicitSigma (F := F) n ω pick s hs else ∅) := by
    intro s hs t ht hst
    have hs' : s.Nonempty := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have ht' : t.Nonempty := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true hs'), dite_eq_left_of_eq_true (eq_true ht')]
    exact (pairwiseDisjoint_associateClass (Set.mem_univ s) (Set.mem_univ t) hst).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcardX : #(explicitRepSet (F := F) n ω pick) =
      ∑ s ∈ Finset.univ.filter Finset.Nonempty,
        #(if hs : s.Nonempty then explicitSigma (F := F) n ω pick s hs else ∅) := by
    rw [explicitRepSet, Finset.card_biUnion hdisj]
  have hsum : 2 * k * #(explicitRepSet (F := F) n ω pick) =
      ∑ s ∈ Finset.univ.filter Finset.Nonempty, #(associateClass (F := F) s) := by
    rw [hcardX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s.Nonempty := (Finset.mem_filter.mp hs).2
    rw [dite_eq_left_of_eq_true (eq_true hs')]
    exact card_explicitSigma hk n hcard ω hω pick hpick s hs'
  rw [hsum, ← Finset.card_biUnion (fun s _ t _ hst ↦
        pairwiseDisjoint_associateClass (Set.mem_univ s) (Set.mem_univ t) hst),
    biUnion_associateClass_nonempty, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_pi]
  simp_rw [hcard]

/-- The block `x A = {x * g^m | m < k}` for `x : ∀ i, F i`. -/
def explicitBlock (k : ℕ) (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (x : ∀ i, F i) :
    Finset (∀ i, F i) :=
  (Finset.range k).image fun m ↦ x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i)

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- Definitional unfolding of `explicitBlock`. -/
lemma explicitBlock_def (k : ℕ) (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (x : ∀ i, F i) :
    explicitBlock k n ω x =
      (Finset.range k).image fun m ↦ x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i) := by
  rfl

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- Membership characterization for `explicitBlock`. -/
@[simp]
lemma mem_explicitBlock_iff {k : ℕ} {n : ι → ℕ} {ω : ∀ i, (F i)ˣ} {x y : ∀ i, F i} :
    y ∈ explicitBlock k n ω x ↔
      ∃ m ∈ Finset.range k, x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i) = y := by
  simp [explicitBlock]

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
private lemma explicitBlock_neg {k : ℕ} (n : ι → ℕ) (ω : ∀ i, (F i)ˣ) (x : ∀ i, F i) :
    explicitBlock k n ω (-x) =
      (explicitBlock k n ω x).map (AddEquiv.neg (∀ i, F i)).toEmbedding := by
  ext y
  simp only [mem_explicitBlock_iff, Finset.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i), ⟨m, hm, rfl⟩, ?_⟩
    change -(x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i)) = _
    exact (neg_mul x _).symm
  · rintro ⟨z, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨m, hm, ?_⟩
    change -x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i) =
      -(x * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i))
    exact neg_mul x _

private noncomputable def signedElemEquiv {k : ℕ} (hk : Odd k) (n : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i)
    (pick : (s : Finset ι) → s.Nonempty → ι) (hpick : ∀ s hs, pick s hs ∈ s) :
    (Bool × {x : ∀ i, F i // x ∈ explicitRepSet (F := F) n ω pick}) × Fin k ≃
      {y : ∀ i, F i // y ≠ 0} := by
  classical
  let f : (Bool × {x : ∀ i, F i // x ∈ explicitRepSet (F := F) n ω pick}) × Fin k →
      {y : ∀ i, F i // y ≠ 0} :=
    fun ⟨⟨b, ⟨x, _⟩⟩, m⟩ ↦
      ⟨(if b then x else -x) * ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i),
       by
         rcases mem_explicitRepSet_iff.mp ‹_› with ⟨s, hs, hxs⟩
         have hxs' := (mem_explicitSigma_iff.mp hxs).1
         rcases hs with ⟨i₀, hi₀⟩
         have hxi₀ : x i₀ ≠ 0 := (mem_associateClass_iff.mp hxs' i₀).mpr hi₀
         have hbxi₀ : (if b then x else -x) i₀ ≠ 0 := by cases b <;> simp [hxi₀]
         have hm₀ : ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) i₀ ≠ 0 :=
           (MulEquiv.piUnits (explicitGen n ω ^ m.1) i₀).ne_zero
         intro h0
         exact mul_ne_zero hbxi₀ hm₀ (congrFun h0 i₀)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨b₁, ⟨x₁, hx₁⟩⟩, m₁⟩ ⟨⟨b₂, ⟨x₂, hx₂⟩⟩, m₂⟩ heq
      obtain ⟨s₁, hs₁, hxs₁⟩ := mem_explicitRepSet_iff.mp hx₁
      obtain ⟨s₂, hs₂, hxs₂⟩ := mem_explicitRepSet_iff.mp hx₂
      have hy₁ : (f ((b₁, ⟨x₁, hx₁⟩), m₁)).1 ∈ associateClass (F := F) s₁ := by
        have hx₁_assoc := (mem_explicitSigma_iff.mp hxs₁).1
        rw [mem_associateClass_iff_associated hx₁_assoc]
        refine ⟨(if b₁ then 1 else -1) * explicitGen n ω ^ m₁.1, ?_⟩
        cases b₁ <;> simp [f]
      have hy₂ : (f ((b₂, ⟨x₂, hx₂⟩), m₂)).1 ∈ associateClass (F := F) s₂ := by
        have hx₂_assoc := (mem_explicitSigma_iff.mp hxs₂).1
        rw [mem_associateClass_iff_associated hx₂_assoc]
        refine ⟨(if b₂ then 1 else -1) * explicitGen n ω ^ m₂.1, ?_⟩
        cases b₂ <;> simp [f]
      have hs_eq : s₁ = s₂ := by
        by_contra hne
        have hdisj := pairwiseDisjoint_associateClass (F := F)
          (Set.mem_univ s₁) (Set.mem_univ s₂) hne
        have hy_eq : (f ((b₁, ⟨x₁, hx₁⟩), m₁)).1 = (f ((b₂, ⟨x₂, hx₂⟩), m₂)).1 :=
          congrArg Subtype.val heq
        exact Finset.disjoint_left.mp hdisj hy₁ (hy_eq ▸ hy₂)
      subst hs_eq
      have heq_sigma :
          sigmaEquiv hk n hcard ω hω pick hpick s₁ hs₁ (b₁, m₁, ⟨x₁, hxs₁⟩) =
            sigmaEquiv hk n hcard ω hω pick hpick s₁ hs₁ (b₂, m₂, ⟨x₂, hxs₂⟩) := by
        apply Subtype.ext
        have h1 : (sigmaEquiv hk n hcard ω hω pick hpick s₁ hs₁ (b₁, m₁, ⟨x₁, hxs₁⟩)).1 =
            (f ((b₁, ⟨x₁, hx₁⟩), m₁)).1 := by
          dsimp [sigmaEquiv, f]
          cases b₁ <;> simp
        have h2 : (sigmaEquiv hk n hcard ω hω pick hpick s₁ hs₁ (b₂, m₂, ⟨x₂, hxs₂⟩)).1 =
            (f ((b₂, ⟨x₂, hx₂⟩), m₂)).1 := by
          dsimp [sigmaEquiv, f]
          cases b₂ <;> simp
        rw [h1, h2]
        exact congrArg Subtype.val heq
      have hinj := (sigmaEquiv hk n hcard ω hω pick hpick s₁ hs₁).injective heq_sigma
      have hb_eq : b₁ = b₂ := congrArg Prod.fst hinj
      have hm_eq : m₁ = m₂ := congrArg (fun z ↦ z.2.1) hinj
      subst hb_eq hm_eq
      have hx_sub : (⟨x₁, hxs₁⟩ : {x // x ∈ explicitSigma (F := F) n ω pick s₁ hs₁}) =
          ⟨x₂, hxs₂⟩ := congrArg (fun z ↦ z.2.2) hinj
      have hx_val : x₁ = x₂ := congrArg Subtype.val hx_sub
      subst hx_val
      rfl
    · rintro ⟨y, hy0⟩
      have hy_mem : y ∈ Finset.univ.erase (0 : ∀ i, F i) :=
        Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
      rw [← biUnion_associateClass_nonempty] at hy_mem
      rcases Finset.mem_biUnion.mp hy_mem with ⟨s, hs_filt, hys⟩
      have hs : s.Nonempty := (Finset.mem_filter.mp hs_filt).2
      obtain ⟨⟨b, m, ⟨x, hxs⟩⟩, hxy⟩ :=
        (sigmaEquiv hk n hcard ω hω pick hpick s hs).surjective ⟨y, hys⟩
      refine ⟨((b, ⟨x, mem_explicitRepSet_iff.mpr ⟨s, hs, hxs⟩⟩), m), Subtype.ext ?_⟩
      have hf_eq : (f ((b, ⟨x, mem_explicitRepSet_iff.mpr ⟨s, hs, hxs⟩⟩), m)).1 =
          (sigmaEquiv hk n hcard ω hω pick hpick s hs (b, m, ⟨x, hxs⟩)).1 := by
        dsimp [sigmaEquiv, f]
        cases b <;> simp
      rw [hf_eq]
      exact congrArg Subtype.val hxy
  exact Equiv.ofBijective f hbij

/-- The explicit construction yields a `(∏ i, (2*k*n i + 1), k, (k - 1) / 2)`-DDF. -/
theorem isDisjointDifferenceFamily_explicitDDF {k : ℕ} (hk : Odd k) (n : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = 2 * k * n i + 1)
    (ω : ∀ i, (F i)ˣ) (hω : ∀ i, orderOf (ω i) = 2 * k * n i)
    (pick : (s : Finset ι) → s.Nonempty → ι) (hpick : ∀ s hs, pick s hs ∈ s) :
    IsDisjointDifferenceFamily (∏ i, (2 * k * n i + 1)) k ((k - 1) / 2)
      (fun x : explicitRepSet (F := F) n ω pick ↦ explicitBlock k n ω x.1) := by
  have hkpos : 0 < k := by obtain ⟨t, rfl⟩ := hk; omega
  have : NeZero k := ⟨hkpos.ne'⟩
  let eElem := signedElemEquiv hk n hcard ω hω pick hpick
  have heElem_apply : ∀ (b : Bool) (x : explicitRepSet (F := F) n ω pick) (m : Fin k),
      (eElem ((b, x), m)).1 =
        (if b then x.1 else -x.1) * ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) := by
    intro b x m
    rfl
  have hinjOn : ∀ (b : Bool) (x : explicitRepSet (F := F) n ω pick),
      Set.InjOn (fun m : ℕ ↦ (if b then x.1 else -x.1) *
          ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i))
        (Finset.range k : Set ℕ) := by
    intro b x m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    have heq' : eElem ((b, x), ⟨m₁, hm₁⟩) = eElem ((b, x), ⟨m₂, hm₂⟩) :=
      Subtype.ext heq
    exact congrArg Fin.val (congrArg Prod.snd (eElem.injective heq'))
  have hcard_block : ∀ x : explicitRepSet (F := F) n ω pick,
      #(explicitBlock k n ω x.1) = k := by
    intro x
    have hinj_true : Set.InjOn
        (fun m : ℕ ↦ x.1 * ((explicitGen n ω ^ m : (∀ i, F i)ˣ) : ∀ i, F i))
        (Finset.range k : Set ℕ) := by
      simpa only [ite_true] using hinjOn true x
    rw [explicitBlock, Finset.card_image_of_injOn hinj_true, Finset.card_range]
  have hdisj : Pairwise fun x₁ x₂ : explicitRepSet (F := F) n ω pick ↦
      Disjoint (explicitBlock k n ω x₁.1) (explicitBlock k n ω x₂.1) := by
    intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases mem_explicitBlock_iff.mp hy₁ with ⟨m₁, hm₁, rfl⟩
    rcases mem_explicitBlock_iff.mp hy₂ with ⟨m₂, hm₂, hy2⟩
    rw [Finset.mem_range] at hm₁ hm₂
    have heq' : eElem ((true, x₁), ⟨m₁, hm₁⟩) = eElem ((true, x₂), ⟨m₂, hm₂⟩) :=
      Subtype.ext hy2.symm
    have hpx := congrArg (fun z ↦ z.1.2) (eElem.injective heq')
    exact hne hpx
  refine isDisjointDifferenceFamily_iff.mpr ⟨Finset.isDifferenceFamily_iff.mpr ⟨?_, hcard_block,
    ?_⟩, hdisj⟩
  · rw [Fintype.card_pi]
    simp_rw [hcard]
  · intro d hd0
    have hgen_k : explicitGen n ω ^ k = 1 := explicitGen_pow_eq_one n ω hω
    have hpow_add : ∀ a b : Fin k,
        explicitGen n ω ^ (a + b).1 = explicitGen n ω ^ a.1 * explicitGen n ω ^ b.1 := by
      intro a b
      have hdiv := Nat.div_add_mod (a.1 + b.1) k
      calc
        explicitGen n ω ^ (a + b).1
            = explicitGen n ω ^ ((a.1 + b.1) % k) := by rw [Fin.val_add]
        _ = (explicitGen n ω ^ k) ^ ((a.1 + b.1) / k) * explicitGen n ω ^ ((a.1 + b.1) % k) := by
            rw [hgen_k, one_pow, one_mul]
        _ = explicitGen n ω ^ (k * ((a.1 + b.1) / k) + (a.1 + b.1) % k) := by
            rw [pow_add, pow_mul]
        _ = explicitGen n ω ^ (a.1 + b.1) := by rw [hdiv]
        _ = explicitGen n ω ^ a.1 * explicitGen n ω ^ b.1 := pow_add _ _ _
    have hSigned :
        ∀ (p : Bool × explicitRepSet (F := F) n ω pick),
          Finset.addDiffCount (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1))
            (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1)) d =
            #((Finset.univ : Finset (Fin k × Fin k)).filter fun mm ↦
              (eElem (p, mm.1)).1 - (eElem (p, mm.2)).1 = d) := by
      intro p
      rw [Finset.addDiffCount_eq_card_filter_sub]
      refine Finset.card_bij
        (fun ab hab ↦
          let q := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
          let h₁ := mem_explicitBlock_iff.mp q.1
          let h₂ := mem_explicitBlock_iff.mp q.2
          (⟨h₁.choose, Finset.mem_range.mp h₁.choose_spec.1⟩,
           ⟨h₂.choose, Finset.mem_range.mp h₂.choose_spec.1⟩))
        ?_ ?_ ?_
      · intro ab hab
        dsimp only
        have hab' := Finset.mem_filter.mp hab
        have ha := (Finset.mem_product.mp hab'.1).1
        have hb := (Finset.mem_product.mp hab'.1).2
        have hspec1 := (mem_explicitBlock_iff.mp ha).choose_spec.2
        have hspec2 := (mem_explicitBlock_iff.mp hb).choose_spec.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [heElem_apply p.1 p.2, heElem_apply p.1 p.2]
        dsimp only
        rw [hspec1, hspec2]
        exact hab'.2
      · intro ab₁ hab₁ ab₂ hab₂ heq_mm
        have hab₁' := Finset.mem_filter.mp hab₁
        have hab₂' := Finset.mem_filter.mp hab₂
        have h1a := (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₁'.1).1).choose_spec.2
        have h1b := (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₁'.1).2).choose_spec.2
        have h2a := (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₂'.1).1).choose_spec.2
        have h2b := (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₂'.1).2).choose_spec.2
        have hm1 : (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₁'.1).1).choose =
            (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₂'.1).1).choose :=
          congrArg (fun z ↦ z.1.1) heq_mm
        have hm2 : (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₁'.1).2).choose =
            (mem_explicitBlock_iff.mp (Finset.mem_product.mp hab₂'.1).2).choose :=
          congrArg (fun z ↦ z.2.1) heq_mm
        exact Prod.ext (h1a.symm.trans (hm1 ▸ h2a)) (h1b.symm.trans (hm2 ▸ h2b))
      · rintro ⟨m₁, m₂⟩ hmm
        have hmm' := (Finset.mem_filter.mp hmm).2
        let a := (eElem (p, m₁)).1
        let b := (eElem (p, m₂)).1
        have ha : a ∈ explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1) :=
          mem_explicitBlock_iff.mpr ⟨m₁.1, Finset.mem_range.mpr m₁.2, rfl⟩
        have hb : b ∈ explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1) :=
          mem_explicitBlock_iff.mpr ⟨m₂.1, Finset.mem_range.mpr m₂.2, rfl⟩
        have hab : (a, b) ∈ (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1) ×ˢ
            explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1)).filter
            fun q ↦ q.1 - q.2 = d :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hmm'⟩
        refine ⟨(a, b), hab, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
        · exact hinjOn p.1 p.2 (Finset.mem_coe.mpr (mem_explicitBlock_iff.mp ha).choose_spec.1)
            (Finset.mem_coe.mpr (Finset.mem_range.mpr m₁.2))
            (mem_explicitBlock_iff.mp ha).choose_spec.2
        · exact hinjOn p.1 p.2 (Finset.mem_coe.mpr (mem_explicitBlock_iff.mp hb).choose_spec.1)
            (Finset.mem_coe.mpr (Finset.mem_range.mpr m₂.2))
            (mem_explicitBlock_iff.mp hb).choose_spec.2
    have htotal :
        (∑ p : Bool × explicitRepSet (F := F) n ω pick,
          Finset.addDiffCount (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1))
            (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1)) d) = k - 1 := by
      simp_rw [hSigned]
      have hsum_eq :
          (∑ p : Bool × explicitRepSet (F := F) n ω pick,
            #((Finset.univ : Finset (Fin k × Fin k)).filter fun mm ↦
              (eElem (p, mm.1)).1 - (eElem (p, mm.2)).1 = d)) =
            #((Finset.univ : Finset
              ((Bool × explicitRepSet (F := F) n ω pick) × Fin k × Fin k)).filter
              fun q ↦ (eElem (q.1, q.2.1)).1 - (eElem (q.1, q.2.2)).1 = d) := by
        let P : Type _ := Bool × explicitRepSet (F := F) n ω pick
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun ⟨p, mm⟩ _ ↦ (p, mm)) ?_ ?_ ?_
        · rintro ⟨p, mm⟩ hpm
          rw [Finset.mem_sigma, Finset.mem_filter] at hpm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm.2.2⟩
        · rintro ⟨p₁, mm₁⟩ _ ⟨p₂, mm₂⟩ _ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨p, mm⟩ hq
          rw [Finset.mem_filter] at hq
          exact ⟨⟨p, mm⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩⟩, rfl⟩
      rw [hsum_eq]
      have hbij_m :
          #((Finset.univ : Finset
              ((Bool × explicitRepSet (F := F) n ω pick) × Fin k × Fin k)).filter
              fun q ↦ (eElem (q.1, q.2.1)).1 - (eElem (q.1, q.2.2)).1 = d) =
            #((Finset.univ : Finset (Fin k)).erase 0) := by
        have hunit : ∀ m : Fin k, m ≠ 0 →
            IsUnit (((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) - 1) := by
          intro m hm
          let cCoord : ∀ i, (F i)ˣ := fun i ↦ by
            have hne1 : (ω i ^ (2 * n i)) ^ m.1 ≠ 1 := by
              intro h1
              have hord : orderOf (ω i ^ (2 * n i)) = k :=
                orderOf_pow_two_mul (hcard i) (hω i)
              have hdvd : k ∣ m.1 := by
                conv_lhs => rw [← hord]
                exact orderOf_dvd_iff_pow_eq_one.mpr h1
              have hmpos : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
              exact absurd (Nat.le_of_dvd hmpos hdvd) (not_le_of_gt m.2)
            exact Units.mk0 (((((ω i ^ (2 * n i)) ^ m.1 : (F i)ˣ) : F i) - 1))
              (sub_ne_zero.mpr (fun h ↦ hne1 (Units.ext h)))
          refine ⟨MulEquiv.piUnits.symm cCoord, funext fun i ↦ ?_⟩
          change (((ω i ^ (2 * n i)) ^ m.1 : (F i)ˣ) : F i) - 1 =
            ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) i - 1
          simp [Units.val_pow_eq_pow_val]
        refine Finset.card_bij (fun q _ ↦ q.2.1 - q.2.2) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
          have hm_eq : q.2.1 = q.2.2 := sub_eq_zero.mp h0
          rw [hm_eq, sub_self] at hq
          exact hd0 hq.2.symm
        · rintro ⟨p₁, m₁, r₁⟩ h₁ ⟨p₂, m₂, r₂⟩ h₂ hm_diff
          rw [Finset.mem_filter] at h₁ h₂
          dsimp only at h₁ h₂ hm_diff
          have hmne : m₁ - r₁ ≠ 0 := fun h0 ↦ hd0 (by
            have hmr := sub_eq_zero.mp h0
            rw [hmr, sub_self] at h₁
            exact h₁.2.symm)
          obtain ⟨u, hu⟩ := hunit (m₁ - r₁) hmne
          have hcalc : ∀ (p : Bool × explicitRepSet (F := F) n ω pick) (a b : Fin k),
              (eElem (p, a)).1 - (eElem (p, b)).1 =
                (((explicitGen n ω ^ (a - b).1 : (∀ i, F i)ˣ) : ∀ i, F i) - 1) *
                  (eElem (p, b)).1 := by
            intro p a b
            have hab : a = (a - b) + b := (sub_add_cancel a b).symm
            conv_lhs => rw [hab]
            have hmul : (eElem (p, (a - b) + b)).1 =
                ((explicitGen n ω ^ (a - b).1 : (∀ i, F i)ˣ) : ∀ i, F i) * (eElem (p, b)).1 := by
              rw [heElem_apply, heElem_apply, hpow_add, Units.val_mul]
              ring
            rw [hmul, sub_mul, one_mul]
          have heq_y : (u : ∀ i, F i) * (eElem (p₁, r₁)).1 =
              (u : ∀ i, F i) * (eElem (p₂, r₂)).1 := by
            rw [hu, ← hcalc p₁ m₁ r₁, h₁.2, hm_diff, ← hcalc p₂ m₂ r₂, h₂.2]
          have hy_eq : eElem (p₁, r₁) = eElem (p₂, r₂) := by
            apply Subtype.ext
            have := congrArg (((u⁻¹ : (∀ i, F i)ˣ) : ∀ i, F i) * ·) heq_y
            simpa [← mul_assoc, ← Units.val_mul] using this
          have hp_r := eElem.injective hy_eq
          have hp_eq : p₁ = p₂ := congrArg Prod.fst hp_r
          have hr_eq : r₁ = r₂ := congrArg Prod.snd hp_r
          have hm_eq : m₁ = m₂ := by
            calc
              m₁ = (m₁ - r₁) + r₁ := (sub_add_cancel m₁ r₁).symm
              _ = (m₂ - r₂) + r₂ := by rw [hm_diff, hr_eq]
              _ = m₂ := sub_add_cancel m₂ r₂
          exact Prod.ext hp_eq (Prod.ext hm_eq hr_eq)
        · intro m hm
          have hmne : m ≠ 0 := (Finset.mem_erase.mp hm).1
          obtain ⟨u, hu⟩ := hunit m hmne
          let y : {z : ∀ i, F i // z ≠ 0} :=
            ⟨((u⁻¹ : (∀ i, F i)ˣ) : ∀ i, F i) * d, by
              intro h0
              have := congrArg ((u : ∀ i, F i) * ·) h0
              simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
                mul_zero] at this
              exact hd0 this⟩
          obtain ⟨⟨p, r⟩, hpr⟩ := eElem.surjective y
          refine ⟨(p, m + r, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            add_sub_cancel_right m r⟩
          have hmul : (eElem (p, m + r)).1 =
              ((explicitGen n ω ^ m.1 : (∀ i, F i)ˣ) : ∀ i, F i) * (eElem (p, r)).1 := by
            rw [heElem_apply, heElem_apply, hpow_add, Units.val_mul]
            ring
          rw [hmul, ← sub_one_mul, ← hu, congrArg Subtype.val hpr]
          simp only [y, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [hbij_m, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    have hsplit :
        (∑ p : Bool × explicitRepSet (F := F) n ω pick,
          Finset.addDiffCount (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1))
            (explicitBlock k n ω (if p.1 then p.2.1 else -p.2.1)) d) =
          2 * ∑ x : explicitRepSet (F := F) n ω pick,
            Finset.addDiffCount (explicitBlock k n ω x.1) (explicitBlock k n ω x.1) d := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hneg_eq :
          (∑ x : explicitRepSet (F := F) n ω pick,
            Finset.addDiffCount (explicitBlock k n ω (-x.1)) (explicitBlock k n ω (-x.1)) d) =
            ∑ x : explicitRepSet (F := F) n ω pick,
              Finset.addDiffCount (explicitBlock k n ω x.1) (explicitBlock k n ω x.1) d := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [explicitBlock_neg]
        have hmap := Finset.addDiffCount_map_addEquiv (AddEquiv.neg (∀ i, F i))
          (explicitBlock k n ω x.1) (explicitBlock k n ω x.1) (-d)
        have hneg_d : (AddEquiv.neg (∀ i, F i)) (-d) = d := neg_neg d
        rw [hneg_d, Finset.addDiffCount_neg] at hmap
        exact hmap
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hneg_eq, two_mul]
    rw [hsplit] at htotal
    omega

end RepAndBlocks

end Construction

section Result2

/-- Result 2 of Buratti–Jungnickel: for odd `k` and `v > 1` whose prime-power factors are all
congruent to `1` modulo `2 * k`, there exists a `(v, k, (k - 1) / 2)`-DDF in
`RingOfPrimePowers v`. -/
theorem result2 {v k : ℕ} (hk : Odd k) (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD 2 * k]) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (RingOfPrimePowers v)),
      IsDisjointDifferenceFamily v k ((k - 1) / 2) F := by
  classical
  have hkpos : 0 < k := by obtain ⟨t, rfl⟩ := hk; omega
  let ι := v.primeFactors
  let F : ι → Type := PrimePowerField v
  let n : ι → ℕ := fun p ↦ (p.1 ^ (v.factorization p.1)) / (2 * k)
  have hcard : ∀ p : ι, Fintype.card (F p) = 2 * k * n p + 1 := by
    intro p
    rw [card_primePowerField p]
    have hpmod := hmod p.1 p.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)] at hpmod
    have hdiv := Nat.div_add_mod (p.1 ^ (v.factorization p.1)) (2 * k)
    rw [hpmod] at hdiv
    exact hdiv.symm
  have hω_exists : ∀ p : ι, ∃ ωp : (F p)ˣ, orderOf ωp = 2 * k * n p := by
    intro p
    obtain ⟨ωp, hgen⟩ := IsCyclic.exists_generator (α := (F p)ˣ)
    refine ⟨ωp, ?_⟩
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard p]
    omega
  let ω : ∀ p : ι, (F p)ˣ := fun p ↦ (hω_exists p).choose
  have hω : ∀ p : ι, orderOf (ω p) = 2 * k * n p := fun p ↦ (hω_exists p).choose_spec
  let pick : (s : Finset ι) → s.Nonempty → ι := fun _ hs ↦ Classical.choose hs
  have hpick : ∀ s hs, pick s hs ∈ s := fun _ hs ↦ Classical.choose_spec hs
  have hDDF_pi := isDisjointDifferenceFamily_explicitDDF (F := F) hk n hcard ω hω pick hpick
  have hv_prod : ∏ p : ι, (2 * k * n p + 1) = v := by
    calc
      ∏ p : ι, (2 * k * n p + 1) = ∏ p : ι, Fintype.card (F p) :=
        Finset.prod_congr rfl fun p _ ↦ (hcard p).symm
      _ = Fintype.card (∀ p : ι, F p) := Fintype.card_pi.symm
      _ = Fintype.card (RingOfPrimePowers v) :=
        Fintype.card_congr (RingOfPrimePowers.equivPi v).symm.toEquiv
      _ = v := card_ringOfPrimePowers (by omega)
  rw [hv_prod] at hDDF_pi
  refine ⟨explicitRepSet (F := F) n ω pick, inferInstance,
    fun x ↦ (explicitBlock k n ω x.1).map (RingOfPrimePowers.equivPi v).symm.toAddEquiv.toEmbedding,
    ?_⟩
  exact (isDisjointDifferenceFamily_map_addEquiv_iff
    (RingOfPrimePowers.equivPi v).symm.toAddEquiv).mpr hDDF_pi

end Result2

section Example1729

/-- The three finite-field factors `F_7 × F_13 × F_19` for `v = 1729`. -/
@[expose] def Field1729 : Fin 3 → Type
  | 0 => ZMod 7
  | 1 => ZMod 13
  | 2 => ZMod 19

instance instField1729 (i : Fin 3) : Field (Field1729 i) :=
  match i with
  | 0 => let _ : Fact (Nat.Prime 7) := ⟨by decide⟩; inferInstanceAs (Field (ZMod 7))
  | 1 => let _ : Fact (Nat.Prime 13) := ⟨by decide⟩; inferInstanceAs (Field (ZMod 13))
  | 2 => let _ : Fact (Nat.Prime 19) := ⟨by decide⟩; inferInstanceAs (Field (ZMod 19))

instance instFintypeField1729 (i : Fin 3) : Fintype (Field1729 i) :=
  match i with
  | 0 => inferInstanceAs (Fintype (ZMod 7))
  | 1 => inferInstanceAs (Fintype (ZMod 13))
  | 2 => inferInstanceAs (Fintype (ZMod 19))

instance instDecidableEqField1729 (i : Fin 3) : DecidableEq (Field1729 i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq (ZMod 7))
  | 1 => inferInstanceAs (DecidableEq (ZMod 13))
  | 2 => inferInstanceAs (DecidableEq (ZMod 19))

/-- Ring isomorphism `(∀ i : Fin 3, Field1729 i) ≃+* ZMod 7 × ZMod 13 × ZMod 19`. -/
def pi1729EquivProd : (∀ i : Fin 3, Field1729 i) ≃+* ZMod 7 × ZMod 13 × ZMod 19 where
  toFun f := (f 0, f 1, f 2)
  invFun p
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma pi1729EquivProd_apply (f : ∀ i : Fin 3, Field1729 i) :
    pi1729EquivProd f = (f 0, f 1, f 2) := by rfl

@[simp]
lemma pi1729EquivProd_symm_apply (p : ZMod 7 × ZMod 13 × ZMod 19) :
    pi1729EquivProd.symm p = fun | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2 := by rfl

private lemma mem_primeFactors_1729_iff {p : ℕ} :
    p ∈ (1729 : ℕ).primeFactors ↔ p = 7 ∨ p = 13 ∨ p = 19 := by
  have h1729 : (1729 : ℕ) = 7 * (13 * 19) := by decide
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rw [h1729] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | h13_19
    · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
    · right
      rcases hp.dvd_mul.mp h13_19 with h13 | h19
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13
      · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, ⟨13 * 19, by decide⟩, by decide⟩
    · exact ⟨by decide, ⟨7 * 19, by decide⟩, by decide⟩
    · exact ⟨by decide, ⟨7 * 13, by decide⟩, by decide⟩

private lemma factorization_1729_eq_one {p : ℕ} (hp : p ∈ (1729 : ℕ).primeFactors) :
    (1729 : ℕ).factorization p = 1 := by
  have h1729 : (1729 : ℕ) = 7 * (13 * 19) := by decide
  have hmul : (1729 : ℕ).factorization =
      (7 : ℕ).factorization + ((13 : ℕ).factorization + (19 : ℕ).factorization) := by
    rw [h1729, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide)]
  rw [hmul, Finsupp.add_apply, Finsupp.add_apply]
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  rcases mem_primeFactors_1729_iff.mp hp with rfl | rfl | rfl
  · simp [hp7.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
  · simp [hp13.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
  · simp [hp19.factorization_self, Nat.factorization_eq_zero_of_not_dvd]

private noncomputable def zmodEquivPrimePower1729 (p : (1729 : ℕ).primeFactors) :
    ZMod p.1 ≃+* PrimePowerField 1729 p := by
  have hcard : Fintype.card (PrimePowerField 1729 p) = p.1 := by
    rw [card_primePowerField p, factorization_1729_eq_one p.2, pow_one]
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let f : ZMod p.1 →+* PrimePowerField 1729 p := ZMod.castHom (dvd_refl p.1) _
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨f.injective, by rw [ZMod.card, hcard]⟩
  exact RingEquiv.ofBijective f hbij

/-- Canonical ring isomorphism `RingOfPrimePowers 1729 ≃+* ZMod 7 × ZMod 13 × ZMod 19`. -/
noncomputable def ringOfPrimePowers1729Equiv :
    RingOfPrimePowers 1729 ≃+* ZMod 7 × ZMod 13 × ZMod 19 :=
  let p7 : (1729 : ℕ).primeFactors := ⟨7, mem_primeFactors_1729_iff.mpr (Or.inl rfl)⟩
  let p13 : (1729 : ℕ).primeFactors := ⟨13, mem_primeFactors_1729_iff.mpr (Or.inr (Or.inl rfl))⟩
  let p19 : (1729 : ℕ).primeFactors := ⟨19, mem_primeFactors_1729_iff.mpr (Or.inr (Or.inr rfl))⟩
  { toFun := fun x ↦
      ((zmodEquivPrimePower1729 p7).symm (x.val p7),
       (zmodEquivPrimePower1729 p13).symm (x.val p13),
       (zmodEquivPrimePower1729 p19).symm (x.val p19))
    invFun := fun y ↦ ⟨fun p ↦
      if h7 : p = p7 then h7 ▸ zmodEquivPrimePower1729 p7 y.1
      else if h13 : p = p13 then h13 ▸ zmodEquivPrimePower1729 p13 y.2.1
      else
        have h19 : p = p19 := by
          rcases mem_primeFactors_1729_iff.mp p.2 with h | h | h
          · exact absurd (Subtype.ext h) h7
          · exact absurd (Subtype.ext h) h13
          · exact Subtype.ext h
        h19 ▸ zmodEquivPrimePower1729 p19 y.2.2⟩
    left_inv := fun x ↦ by
      ext p
      rcases mem_primeFactors_1729_iff.mp p.2 with h7 | h13 | h19
      · obtain rfl : p = p7 := Subtype.ext h7
        simp
      · obtain rfl : p = p13 := Subtype.ext h13
        have hne : p13 ≠ p7 := fun h ↦ by cases congrArg Subtype.val h
        simp [hne]
      · obtain rfl : p = p19 := Subtype.ext h19
        have hne1 : p19 ≠ p7 := fun h ↦ by cases congrArg Subtype.val h
        have hne2 : p19 ≠ p13 := fun h ↦ by cases congrArg Subtype.val h
        simp [hne1, hne2]
    right_inv := fun ⟨a, b, c⟩ ↦ by
      have h13_7 : p13 ≠ p7 := fun h ↦ by cases congrArg Subtype.val h
      have h19_7 : p19 ≠ p7 := fun h ↦ by cases congrArg Subtype.val h
      have h19_13 : p19 ≠ p13 := fun h ↦ by cases congrArg Subtype.val h
      ext <;> simp [h13_7, h19_7, h19_13]
    map_mul' := fun x y ↦ by
      ext <;> simp [map_mul]
    map_add' := fun x y ↦ by
      ext <;> simp [map_add] }

/-- Step parameters `(n_1, n_2, n_3) = (1, 2, 3)` for `v = 1729, k = 3`. -/
def n1729 : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3

/-- Primitive elements `(ω_1, ω_2, ω_3) = (3, 2, 2)` in `F_7 × F_13 × F_19`. -/
def omega1729 : ∀ i : Fin 3, (Field1729 i)ˣ
  | 0 => let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ)
  | 1 => let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    (Units.mk0 (2 : ZMod 13) (by decide) : (ZMod 13)ˣ)
  | 2 => let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    (Units.mk0 (2 : ZMod 19) (by decide) : (ZMod 19)ˣ)

/-- The element `3` has multiplicative order `6` in `(ZMod 7)ˣ`. -/
lemma orderOf_omega1729_zero :
    orderOf (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      Units.mk0 (3 : ZMod 7) (by decide)) = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  interval_cases m <;> decide

/-- The element `2` has multiplicative order `12` in `(ZMod 13)ˣ`. -/
lemma orderOf_omega1729_one :
    orderOf (let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
      Units.mk0 (2 : ZMod 13) (by decide)) = 12 := by
  rw [orderOf_eq_iff (by decide : 0 < 12)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  interval_cases m <;> decide

/-- The element `2` has multiplicative order `18` in `(ZMod 19)ˣ`. -/
lemma orderOf_omega1729_two :
    orderOf (let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
      Units.mk0 (2 : ZMod 19) (by decide)) = 18 := by
  rw [orderOf_eq_iff (by decide : 0 < 18)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  interval_cases m <;> decide

/-- All three coordinates of `omega1729` are primitive elements of order `2 * 3 * n1729 i`. -/
theorem orderOf_omega1729 (i : Fin 3) : orderOf (omega1729 i) = 2 * 3 * n1729 i := by
  fin_cases i
  · exact orderOf_omega1729_zero
  · exact orderOf_omega1729_one
  · exact orderOf_omega1729_two

/-- Every coordinate field of `Field1729` has cardinality `2 * 3 * n1729 i + 1`. -/
theorem card_field1729 (i : Fin 3) : Fintype.card (Field1729 i) = 2 * 3 * n1729 i + 1 := by
  fin_cases i <;> decide

/-- The generator `(3^2, 2^4, 2^6)` of `A` equals `(2, 3, 7)` in `ZMod 7 × ZMod 13 × ZMod 19`. -/
theorem explicitGen1729_eq :
    pi1729EquivProd ((explicitGen n1729 omega1729 : (∀ i, Field1729 i)ˣ) : ∀ i, Field1729 i) =
      ((2 : ZMod 7), (3 : ZMod 13), (7 : ZMod 19)) := by
  ext <;> decide

/-- The subgroup `A = explicitSubgroup n1729 omega1729` equals `{(1,1,1), (2,3,7), (4,9,11)}`. -/
theorem mem_explicitSubgroup1729_iff (u : (∀ i : Fin 3, Field1729 i)ˣ) :
    u ∈ explicitSubgroup n1729 omega1729 ↔
      pi1729EquivProd (u : ∀ i, Field1729 i) ∈
        ({((1 : ZMod 7), (1 : ZMod 13), (1 : ZMod 19)), (2, 3, 7), (4, 9, 11)} :
          Finset (ZMod 7 × ZMod 13 × ZMod 19)) := by
  rw [mem_explicitSubgroup_iff, Subgroup.mem_zpowers_iff]
  have hord : orderOf (explicitGen n1729 omega1729) = 3 :=
    orderOf_explicitGen (by decide : 0 < 3) n1729 card_field1729 omega1729 orderOf_omega1729
  have hcheck : ∀ m : Fin 3,
      pi1729EquivProd ((explicitGen n1729 omega1729 ^ m.1 : (∀ i, Field1729 i)ˣ) :
        ∀ i, Field1729 i) =
        match m with | 0 => (1, 1, 1) | 1 => (2, 3, 7) | 2 => (4, 9, 11) := by
    intro m
    fin_cases m <;> decide
  constructor
  · rintro ⟨m, rfl⟩
    let r : ℕ := (m % (3 : ℤ)).toNat
    have hz : explicitGen n1729 omega1729 ^ m = explicitGen n1729 omega1729 ^ r := by
      have hm_mod : m = 3 * (m / 3) + m % 3 := (Int.mul_ediv_add_emod m 3).symm
      have h3 : explicitGen n1729 omega1729 ^ (3 : ℤ) = 1 := by
        simpa [hord] using pow_orderOf_eq_one (explicitGen n1729 omega1729)
      conv_lhs => rw [hm_mod, zpow_add, zpow_mul, h3, one_zpow, one_mul]
      have hnonneg : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hz]
    have hlt : r < 3 := by
      have h1 : m % (3 : ℤ) < 3 := Int.emod_lt_of_pos m (by decide)
      have h0 : 0 ≤ m % (3 : ℤ) := Int.emod_nonneg m (by decide)
      omega
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with h | h | h <;> rw [h]
    · have h0 := hcheck 0; simp only [Fin.val_zero] at h0; rw [h0]; decide
    · have h1 := hcheck 1; simp only [Fin.val_one] at h1; rw [h1]; decide
    · have h2 := hcheck 2; simp only [Fin.val_two] at h2; rw [h2]; decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · refine ⟨0, Units.ext (pi1729EquivProd.injective ?_)⟩
      rw [h]; exact (hcheck 0).trans rfl
    · refine ⟨1, Units.ext (pi1729EquivProd.injective ?_)⟩
      rw [h]; exact (hcheck 1).trans rfl
    · refine ⟨2, Units.ext (pi1729EquivProd.injective ?_)⟩
      rw [h]; exact (hcheck 2).trans rfl

/-- The coordinate choice function picking the minimum active coordinate in `Fin 3`. -/
def pick1729 (s : Finset (Fin 3)) (hs : s.Nonempty) : Fin 3 := s.min' hs

lemma pick1729_mem (s : Finset (Fin 3)) (hs : s.Nonempty) : pick1729 s hs ∈ s :=
  Finset.min'_mem s hs

/-- The explicit slices for `1729` are `{3}`, `{2, 4}`, and `{2, 4, 8}`. -/
theorem explicitSlice1729_eq :
    explicitSlice (F := Field1729) n1729 omega1729 0 = {(3 : ZMod 7)} ∧
      explicitSlice (F := Field1729) n1729 omega1729 1 = {(2 : ZMod 13), 4} ∧
      explicitSlice (F := Field1729) n1729 omega1729 2 = {(2 : ZMod 19), 4, 8} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The representative set `X` for the `1729` example has size `288`. -/
theorem example1729_card_repSet :
    #(explicitRepSet (F := Field1729) n1729 omega1729 pick1729) = 288 := by
  have h := card_explicitRepSet (F := Field1729) (by decide : Odd 3) n1729 card_field1729
    omega1729 orderOf_omega1729 pick1729 pick1729_mem
  have hprod : (∏ i : Fin 3, (2 * 3 * n1729 i + 1)) = 1729 := by decide
  rw [hprod] at h
  omega

/-- The explicit construction on `Field1729` yields a `(1729, 3, 1)`-DDF. -/
theorem example1729_isDDF_pi :
    IsDisjointDifferenceFamily 1729 3 1
      (fun x : explicitRepSet (F := Field1729) n1729 omega1729 pick1729 ↦
        explicitBlock 3 n1729 omega1729 x.1) := by
  have h := isDisjointDifferenceFamily_explicitDDF (F := Field1729) (by decide : Odd 3)
    n1729 card_field1729 omega1729 orderOf_omega1729 pick1729 pick1729_mem
  have hprod : (∏ i : Fin 3, (2 * 3 * n1729 i + 1)) = 1729 := by decide
  simpa only [hprod] using h

/-- Transported to `ZMod 7 × ZMod 13 × ZMod 19`, the explicit construction gives a
`(1729, 3, 1)`-DDF. -/
theorem example1729_isDDF :
    IsDisjointDifferenceFamily 1729 3 1
      (fun x : explicitRepSet (F := Field1729) n1729 omega1729 pick1729 ↦
        (explicitBlock 3 n1729 omega1729 x.1).map pi1729EquivProd.toAddEquiv.toEmbedding) :=
  (isDisjointDifferenceFamily_map_addEquiv_iff pi1729EquivProd.toAddEquiv).mpr
    example1729_isDDF_pi

/-- Transported to `RingOfPrimePowers 1729`, the explicit construction yields a
`(1729, 3, 1)`-DDF. -/
theorem example1729_isDDF_ringOfPrimePowers :
    IsDisjointDifferenceFamily 1729 3 1
      (fun x : explicitRepSet (F := Field1729) n1729 omega1729 pick1729 ↦
        (explicitBlock 3 n1729 omega1729 x.1).map
          (pi1729EquivProd.toAddEquiv.trans
            ringOfPrimePowers1729Equiv.symm.toAddEquiv).toEmbedding) :=
  (isDisjointDifferenceFamily_map_addEquiv_iff
    (pi1729EquivProd.toAddEquiv.trans ringOfPrimePowers1729Equiv.symm.toAddEquiv)).mpr
    example1729_isDDF_pi

/-- There are exactly `24` valid coordinate-choice functions on nonempty subsets of `Fin 3`. -/
theorem example1729_choice_count :
    Fintype.card (∀ s : {s : Finset (Fin 3) // s.Nonempty}, {i : Fin 3 // i ∈ s.1}) = 24 := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe]
  rw [← Finset.prod_subtype ((Finset.univ : Finset (Finset (Fin 3))).filter Finset.Nonempty)
    (by simp) (fun s ↦ #s)]
  decide

end Example1729

end ExplicitDDF

end Papers.arxiv_2103_00646
