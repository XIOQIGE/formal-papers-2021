module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucien Lapierre, Petr Lisonek,
   "Non-existence results for vectorial bent functions with Dillon exponent", arXiv:2110.15585
   (v1), https://arxiv.org/abs/2110.15585. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.BinaryCongruence
public import PaperLib.NumberTheory.Kloosterman.SubfieldZero
public import Papers.arxiv_2110_15585.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Section 1 Background: Subfield Zeros, Dillon Characterization, and Non-Existence Results

This module formalizes the Section 1 background theorems of `arXiv:2110.15585v1` (*Non-existence
results for vectorial bent functions with Dillon exponent* by Lucien Lapierre and Petr Lisoněk)
together with the sharp repair of the missing $m \ge 4$ hypothesis in the $m/2$-bit
non-existence theorem. All declarations reside in `namespace Papers.arxiv_2110_15585` and are
proved under standard Lean axioms.

## Main declarations

- `kloostermanZero_not_in_subfield`, `kloostermanZero_not_in_subfield_galoisField`:
  Lisoněk–Moisio characterization of Kloosterman zeros in proper subfields
  ($[E : \mathbb{F}_2] = 4$ and $a = 1$).
- `algebraMap_trace_eq_add_pow`, `unitCircleSubgroup`, `card_unitCircleSubgroup`,
  `polarEquiv`, `card_unitCircle_add_inv_eq`, `walshTransform_absDillonMonomial_zero`,
  `walshTransform_absDillonMonomial_ne_zero`, `isBent_absDillonMonomial_iff`,
  `isHyperbent_absDillonMonomial_iff`, `isHyperbent_dillonMonomial_ZMod2_iff`: polar decomposition
  $L^\times \simeq M^\times \times U$ and Dillon's Kloosterman characterization of Boolean bent
  and hyperbent Dillon monomials.
- `isBent_dillonMonomial_iff_forall_unitCoset`,
  `isBent_dillonMonomial_galoisField_iff_forall_unitCoset`: unit-coset Kloosterman criterion for
  vectorial Dillon monomials.
- `exists_mem_subfield_isBent_dillonMonomial_iff`: reduction of the Dillon coefficient from
  $\mathbb{F}_{2^{2m}}^\times$ to $\mathbb{F}_{2^m}^\times$.
- `not_isBent_dillonMonomial_self_of_mem_subfield`, `not_isBent_dillonMonomial_self`:
  non-existence of vectorial bent Dillon monomials from $\mathbb{F}_{2^{2m}}$ to
  $\mathbb{F}_{2^m}$.
- `not_isBent_dillonMonomial_half_of_mem_subfield`, `not_isBent_dillonMonomial_half`,
  `exists_isBent_dillonMonomial_half_of_binaryDegree_eq_two`,
  `exists_isBent_dillonMonomial_half_two`: sharp repair ($m \ge 4$) of the non-existence result
  from $\mathbb{F}_{2^{2m}}$ to $\mathbb{F}_{2^{m/2}}$, together with the $m = 2$ counterexample.
-/

public section

namespace Papers.arxiv_2110_15585

open FiniteField

/-! ### 1. Subfield Zeros of Binary Kloosterman Sums -/

section SubfieldZeros

/-- **Lisoněk–Moisio Subfield Zero Theorem**: for a proper extension $E / K$ of finite fields of
characteristic $2$ ($1 < [E : K]$) and $a \in K^\times$, if $\iota_{K/E}(a)$ is a Kloosterman
zero in $E$, then $[E : \mathbb{F}_2] = 4$ and $a = 1$. -/
theorem kloostermanZero_not_in_subfield {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E]
    [CharP E 2] [Algebra K E] (ht : 1 < Module.finrank K E) {a : K} (ha : a ≠ 0)
    (hzero : IsKloostermanZero E (algebraMap K E a)) :
    binaryDegree E = 4 ∧ a = 1 :=
  binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero ht ha
    ((isKloostermanZero_iff E _).mp hzero).2

/-- Specialization of `kloostermanZero_not_in_subfield` to the canonical tower
$\mathrm{GF}(2^k) \hookrightarrow \mathrm{GF}(2^{kt})$ for $t > 1$. -/
theorem kloostermanZero_not_in_subfield_galoisField {k t : ℕ} [Fact (0 < k)] (ht : 1 < t)
    {a : GaloisField 2 k} (ha : a ≠ 0) :
    let _ : Fact (0 < k * t) := ⟨Nat.mul_pos Fact.out (by omega)⟩
    let _ : Fintype (GaloisField 2 (k * t)) := Fintype.ofFinite _
    binaryKloostermanSum (GaloisField 2 (k * t))
        (galoisFieldRingHom (dvd_mul_right k t) a) = 0 →
      k * t = 4 ∧ a = 1 := by
  intro _ _ hzero
  let _ : Algebra (GaloisField 2 k) (GaloisField 2 (k * t)) :=
    (galoisFieldRingHom (dvd_mul_right k t)).toAlgebra
  have hfin : Module.finrank (GaloisField 2 k) (GaloisField 2 (k * t)) = t := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 k) (GaloisField 2 (k * t))
    rw [binaryDegree_galoisField, binaryDegree_galoisField] at hmul
    exact (Nat.mul_left_cancel Fact.out hmul).symm
  have hres := binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero
    (K := GaloisField 2 k) (E := GaloisField 2 (k * t)) (hfin.symm ▸ ht) ha hzero
  rw [binaryDegree_galoisField] at hres
  exact hres

end SubfieldZeros

/-! ### 2. Polar Decomposition and Dillon's Characterization -/

section DillonCharacterization

private lemma card_units_nat_eq_two_pow_sub_one (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card Fˣ = 2 ^ binaryDegree F - 1 := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_units, Nat.card_eq_fintype_card, card_eq_two_pow_binaryDegree]

private lemma card_units_eq_two_pow_sub_one (F : Type*) [Field F] [Finite F] [Fintype Fˣ]
    [CharP F 2] :
    Fintype.card Fˣ = 2 ^ binaryDegree F - 1 := by
  rw [← Nat.card_eq_fintype_card, card_units_nat_eq_two_pow_sub_one]

private lemma units_pow_two_pow_sub_one {F : Type*} [Field F] [Finite F] [CharP F 2] (u : Fˣ) :
    u ^ (2 ^ binaryDegree F - 1) = 1 := by
  let _ := Fintype.ofFinite Fˣ
  rw [← card_units_eq_two_pow_sub_one F]
  exact pow_card_eq_one

private lemma pow_two_pow_binaryDegree {F : Type*} [Field F] [Finite F] [CharP F 2] (x : F) :
    x ^ 2 ^ binaryDegree F = x := by
  let _ := Fintype.ofFinite F
  rw [← card_eq_two_pow_binaryDegree]
  exact FiniteField.pow_card x

private lemma zmod_two_isScalarTower (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) L] :
    IsScalarTower (ZMod 2) K L :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rcases ZMod.intCast_surjective c with ⟨n, rfl⟩
    simp

private lemma sum_units_binaryAddChar_mul {M : Type*} [Field M] [Finite M] [Fintype Mˣ]
    [DecidableEq M] [CharP M 2] (β : M) :
    ∑ u : Mˣ, binaryAddChar M ℤ ((u : M) * β) =
      if β = 0 then (2 : ℤ) ^ binaryDegree M - 1 else -1 := by
  classical
  let _ := Fintype.ofFinite M
  by_cases hβ : β = 0
  · subst hβ
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_units_eq_two_pow_sub_one]
    have hpos : 1 ≤ 2 ^ binaryDegree M := Nat.one_le_two_pow
    push_cast [hpos]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
    have hprim : (binaryAddChar M ℤ).IsPrimitive :=
      AddChar.IsPrimitive.of_ne_one (binaryAddChar_ne_one (by decide : (2 : ℤ) ≠ 0))
    have hsum : ∑ y : M, binaryAddChar M ℤ (y * β) = 0 := by
      simpa [AddChar.mulShift_apply, mul_comm β] using AddChar.sum_eq_zero_of_ne_one (hprim hβ)
    rw [Fintype.sum_eq_zero_add_sum_units] at hsum
    simp only [zero_mul, AddChar.map_zero_eq_one] at hsum
    omega

private lemma exists_sq_add_self_eq_iff_absTrace_eq_zero {F : Type*} [Field F] [Finite F]
    [CharP F 2] (c : F) :
    (∃ y : F, y ^ 2 + y = c) ↔ absTrace (binaryDegree F) c = 0 := by
  classical
  let _ := Fintype.ofFinite F
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let φ : F →+ F :=
    { toFun := fun y ↦ y ^ 2 + y
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [add_pow_char]; ring }
  let ψ : F →+ F :=
    { toFun := fun z ↦ absTrace (binaryDegree F) z
      map_zero' := absTrace_zero_arg _
      map_add' := fun x y ↦ absTrace_add _ x y }
  have hsub : φ.range ≤ ψ.ker := by
    rintro _ ⟨y, rfl⟩
    change absTrace (binaryDegree F) (y ^ 2 + y) = 0
    rw [absTrace_add, absTrace_sq_arg, absTrace_binaryDegree_sq_eq_self]
    exact CharTwo.add_self_eq_zero _
  have hker_φ : Nat.card φ.ker = 2 := by
    have hset : (Finset.univ.filter fun y : F ↦ y ∈ φ.ker) = ({0, 1} : Finset F) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_ker,
        Finset.mem_insert, Finset.mem_singleton]
      change y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1
      refine ⟨fun hy ↦ ?_, ?_⟩
      · have hfac : y * (y - 1) = 0 := by linear_combination hy - y * h2
        exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
      · rintro (rfl | rfl)
        · simp
        · linear_combination h2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    simp
  have hrange_ψ : Nat.card ψ.range = 2 := by
    have hex : ∃ b : F, ψ b = 1 := by
      by_contra hnone
      apply binaryAddChar_ne_one (F := F) (R := ℤ) (by decide : (2 : ℤ) ≠ 0)
      ext x
      have hx0 : ψ x = 0 := (absTrace_binaryDegree_eq_zero_or_one x).resolve_right
        fun h1 ↦ hnone ⟨x, h1⟩
      change binaryAddChar F ℤ x = (1 : AddChar F ℤ) x
      rw [binaryAddChar_def]
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hx0 h
    rcases hex with ⟨b, hb⟩
    have hset : (Finset.univ.filter fun z : F ↦ z ∈ ψ.range) = ({0, 1} : Finset F) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ absTrace_binaryDegree_eq_zero_or_one x,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0 ▸ ψ.map_zero⟩) (fun h1 ↦ ⟨b, h1 ▸ hb⟩)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    simp
  have hcard_φ : 2 * Nat.card φ.range = Nat.card F := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    rw [hq, hker_φ, mul_comm] at hlag
    exact hlag.symm
  have hcard_ψ : Nat.card ψ.ker * 2 = Nat.card F := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    rw [hq, hrange_ψ] at hlag
    exact (mul_comm _ _).trans hlag.symm
  have hle : Fintype.card (ψ.ker : Set F) ≤ Fintype.card (φ.range : Set F) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card ψ.ker ≤ Nat.card φ.range
    omega
  have heq : φ.range = ψ.ker := SetLike.coe_injective
    (Set.eq_of_subset_of_card_le hsub hle)
  exact ⟨fun hc ↦ hsub hc, fun hc ↦ by change c ∈ φ.range; rw [heq]; exact hc⟩

/-- Over a quadratic extension $L / M$ of finite fields of characteristic $2$, the relative trace
embeds into $L$ as $\iota(\mathrm{Tr}_{L/M}(x)) = x + x^{2^m}$, where $m = [M : \mathbb{F}_2]$. -/
theorem algebraMap_trace_eq_add_pow {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [Algebra M L] (hML : Module.finrank M L = 2) (x : L) :
    algebraMap M L (Algebra.trace M L x) = x + x ^ 2 ^ binaryDegree M := by
  let _ := Fintype.ofFinite M
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hML, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card, card_eq_two_pow_binaryDegree]

private lemma trace_algebraMap_mul {M L : Type*} [Field M] [Field L] [Algebra M L]
    (a : M) (x : L) :
    Algebra.trace M L (algebraMap M L a * x) = a * Algebra.trace M L x := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

private lemma trace_algebraMap_eq_zero {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2) (a : M) :
    Algebra.trace M L (algebraMap M L a) = 0 := by
  apply (algebraMap M L).injective
  rw [algebraMap_trace_eq_add_pow hML, map_zero, ← map_pow, pow_two_pow_binaryDegree,
    CharTwo.add_self_eq_zero]

/-- Subgroup $U = \{w \in L^\times \mid w^{2^m + 1} = 1\}$ of norm-one elements in the quadratic
extension $L / M$ ($m = [M : \mathbb{F}_2]$). -/
def unitCircleSubgroup (M L : Type*) [Field M] [CharP M 2] [Field L] :
    Subgroup Lˣ where
  carrier := { w : Lˣ | w ^ (2 ^ binaryDegree M + 1) = 1 }
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (2 ^ binaryDegree M + 1) = 1
    change a ^ (2 ^ binaryDegree M + 1) = 1 at ha
    change b ^ (2 ^ binaryDegree M + 1) = 1 at hb
    rw [mul_pow, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change (a⁻¹) ^ (2 ^ binaryDegree M + 1) = 1
    change a ^ (2 ^ binaryDegree M + 1) = 1 at ha
    rw [inv_pow, ha, inv_one]

/-- Membership characterization for `unitCircleSubgroup M L`. -/
@[simp, grind =]
theorem mem_unitCircleSubgroup_iff {M L : Type*} [Field M] [CharP M 2] [Field L]
    {w : Lˣ} :
    w ∈ unitCircleSubgroup M L ↔ w ^ (2 ^ binaryDegree M + 1) = 1 :=
  Iff.rfl

private lemma unitCircleSubgroup_pow_two_pow {M L : Type*} [Field M] [CharP M 2]
    [Field L] (w : unitCircleSubgroup M L) :
    (w.1 : L) ^ 2 ^ binaryDegree M = (w.1 : L)⁻¹ := by
  have hwval : (w.1 : L) ^ (2 ^ binaryDegree M + 1) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val w.2
  rw [pow_succ] at hwval
  exact eq_inv_of_mul_eq_one_left hwval

/-- Coprimality $\gcd(2^m - 1, 2^m + 1) = 1$ for $m \ge 1$. -/
theorem coprime_two_pow_sub_one_add_one {m : ℕ} (hm : 0 < m) :
    Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
  have hpow : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hodd : ¬ 2 ∣ (2 ^ m - 1) := by
    have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (Nat.ne_of_gt hm)
    omega
  set g := Nat.gcd (2 ^ m - 1) (2 ^ m + 1)
  have hg1 : g ∣ 2 ^ m - 1 := Nat.gcd_dvd_left _ _
  have hg_sub : g ∣ (2 ^ m + 1) - (2 ^ m - 1) := Nat.dvd_sub (Nat.gcd_dvd_right _ _) hg1
  rw [show (2 ^ m + 1) - (2 ^ m - 1) = 2 by omega] at hg_sub
  rcases (Nat.dvd_prime Nat.prime_two).mp hg_sub with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ hg1) hodd

/-- Order $|U| = 2^m + 1$ of `unitCircleSubgroup M L` when $[L : M] = 2$. -/
theorem card_unitCircleSubgroup {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2) :
    Nat.card (unitCircleSubgroup M L) = 2 ^ binaryDegree M + 1 := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite L
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  have hpow_ge : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
  have hdegL : binaryDegree L = m * 2 := by rw [binaryDegree_eq_mul_finrank M L, hML]
  have hcardL : Nat.card Lˣ = 2 ^ (m * 2) - 1 := by
    rw [card_units_nat_eq_two_pow_sub_one, hdegL]
  have hle_roots : Nat.card (unitCircleSubgroup M L) ≤ 2 ^ m + 1 := by
    let P : Polynomial L := Polynomial.X ^ (2 ^ m + 1) - 1
    have hdegP : P.natDegree = 2 ^ m + 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        omega
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegP; omega
    let f : unitCircleSubgroup M L → L := fun w ↦ (w.1 : L)
    have hf_inj : Function.Injective f := fun _ _ hab ↦ Subtype.ext (Units.ext hab)
    have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero, f]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val w.2
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card (unitCircleSubgroup M L) = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 2 ^ m + 1 := hdegP
  let φ : Lˣ →* Lˣ := powMonoidHom (2 ^ m - 1)
  have hmul_pow : (2 ^ m - 1) * (2 ^ m + 1) = 2 ^ (m * 2) - 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [mul_comm m 2, pow_mul']
    zify [h1, show 1 ≤ (2 ^ m) ^ 2 by nlinarith]
    ring
  have hrange_le : φ.range ≤ unitCircleSubgroup M L := by
    rintro _ ⟨x, rfl⟩
    rw [mem_unitCircleSubgroup_iff, powMonoidHom_apply, ← pow_mul, hmul_pow, ← hdegL]
    exact units_pow_two_pow_sub_one x
  let ι : Mˣ →* Lˣ := Units.map (algebraMap M L : M →* L)
  have hι_inj : Function.Injective ι := fun _ _ huv ↦ Units.ext ((algebraMap M L).injective (by
    simpa [ι] using congrArg Units.val huv))
  have hker_eq : φ.ker = ι.range := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply, MonoidHom.mem_range]
    constructor
    · intro hx
      have hx_pow : (x : L) ^ 2 ^ m = (x : L) := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hxval : (x : L) ^ (2 ^ m - 1) = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hx
        calc
          (x : L) ^ 2 ^ m = (x : L) ^ (2 ^ m - 1 + 1) := by rw [Nat.sub_add_cancel h1]
          _ = (x : L) ^ (2 ^ m - 1) * (x : L) := pow_succ _ _
          _ = (x : L) := by rw [hxval, one_mul]
      obtain ⟨c, hc⟩ := mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr hx_pow
      have hc0 : c ≠ 0 := fun hc0 ↦ x.ne_zero (by rw [hc0, map_zero] at hc; exact hc.symm)
      refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
      simpa [ι] using hc
    · rintro ⟨u, rfl⟩
      rw [← map_pow, units_pow_two_pow_sub_one, map_one]
  have hcard_ker : Nat.card φ.ker = 2 ^ m - 1 := by
    rw [hker_eq]
    let e : Mˣ ≃ ι.range :=
      { toFun := fun u ↦ ⟨ι u, u, rfl⟩
        invFun := fun y ↦ Classical.choose y.2
        left_inv := fun u ↦ hι_inj (Classical.choose_spec (⟨u, rfl⟩ : ι u ∈ ι.range))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2) }
    rw [← Nat.card_congr e, card_units_nat_eq_two_pow_sub_one M]
  have hcard_range : Nat.card φ.range = 2 ^ m + 1 := by
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [hq, hcard_ker, hcardL] at hlag
    rw [show 2 ^ (m * 2) - 1 = (2 ^ m + 1) * (2 ^ m - 1) by rw [← hmul_pow, mul_comm]] at hlag
    exact (Nat.mul_right_cancel (by omega : 0 < 2 ^ m - 1) hlag).symm
  have hle_card : Nat.card φ.range ≤ Nat.card (unitCircleSubgroup M L) :=
    Subgroup.card_le_of_le hrange_le
  dsimp only [m] at hle_roots hcard_range hle_card ⊢
  omega

private lemma polarEquiv_bijective (M L : Type*) [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2) :
    Function.Bijective
      ({ toFun := fun p : Mˣ × unitCircleSubgroup M L ↦
           Units.map (algebraMap M L : M →* L) p.1 * p.2.1
         map_one' := by simp
         map_mul' := fun p q ↦ by
           simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
           ac_rfl } : Mˣ × unitCircleSubgroup M L →* Lˣ) := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite L
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  let ι : Mˣ →* Lˣ := Units.map (algebraMap M L : M →* L)
  have hι_inj : Function.Injective ι := fun _ _ huv ↦ Units.ext ((algebraMap M L).injective (by
    simpa [ι] using congrArg Units.val huv))
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro p q hpq
    let u : Mˣ := p.1 * q.1⁻¹
    let w : unitCircleSubgroup M L := p.2 * q.2⁻¹
    have huw : ι u * w.1 = 1 := by
      dsimp only [u, w] at hpq ⊢
      rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      have hpq' : ι p.1 * p.2.1 = ι q.1 * q.2.1 := hpq
      calc
        ι p.1 * (ι q.1)⁻¹ * (p.2.1 * q.2.1⁻¹) = (ι p.1 * p.2.1) * (ι q.1 * q.2.1)⁻¹ := by
          rw [mul_inv]; ac_rfl
        _ = (ι q.1 * q.2.1) * (ι q.1 * q.2.1)⁻¹ := by rw [hpq']
        _ = 1 := mul_inv_cancel _
    have hw_sub : w.1 ^ (2 ^ m - 1) = 1 := by
      have h1 : (ι u * w.1) ^ (2 ^ m - 1) = 1 := by rw [huw, one_pow]
      rwa [mul_pow, ← map_pow, units_pow_two_pow_sub_one u, map_one, one_mul] at h1
    have hcop : Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := coprime_two_pow_sub_one_add_one hm_pos
    have hord1 : orderOf w.1 = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one hw_sub) (orderOf_dvd_of_pow_eq_one w.2))
    have hw1 : w = 1 := Subtype.ext (orderOf_eq_one_iff.mp hord1)
    have hu1 : ι u = 1 := by
      have hw1' : w.1 = 1 := congrArg Subtype.val hw1
      rwa [hw1', mul_one] at huw
    exact Prod.ext (mul_inv_eq_one.mp (hι_inj (hu1.trans (map_one ι).symm)))
      (mul_inv_eq_one.mp hw1)
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      card_units_nat_eq_two_pow_sub_one M, card_unitCircleSubgroup hML,
      card_units_nat_eq_two_pow_sub_one L, binaryDegree_eq_mul_finrank M L, hML]
    have h1 : 1 ≤ 2 ^ binaryDegree M := Nat.one_le_two_pow
    rw [mul_comm (binaryDegree M) 2, pow_mul']
    zify [h1, show 1 ≤ (2 ^ binaryDegree M) ^ 2 by nlinarith]
    ring

/-- Polar decomposition isomorphism $M^\times \times U \simeq^* L^\times$ for a quadratic
extension $L / M$ of finite fields of characteristic $2$. -/
noncomputable def polarEquiv (M L : Type*) [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2) :
    Mˣ × unitCircleSubgroup M L ≃* Lˣ :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ Units.map (algebraMap M L : M →* L) p.1 * p.2.1
       map_one' := by simp
       map_mul' := fun p q ↦ by
         simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
         ac_rfl } : Mˣ × unitCircleSubgroup M L →* Lˣ)
    (polarEquiv_bijective M L hML)

/-- Pointwise evaluation of the polar decomposition isomorphism `polarEquiv`. -/
@[simp, grind =]
theorem polarEquiv_apply {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    (p : Mˣ × unitCircleSubgroup M L) :
    polarEquiv M L hML p = Units.map (algebraMap M L : M →* L) p.1 * p.2.1 := by rfl

private lemma bijective_pow_of_coprime {G : Type*} [CommGroup G] [Finite G] {k : ℕ}
    (hk : Nat.Coprime k (Nat.card G)) :
    Function.Bijective (fun g : G ↦ g ^ k) := by
  let _ := Fintype.ofFinite G
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab ↦ ?_, rfl⟩
  dsimp only at hab
  have hpow : (a * b⁻¹) ^ k = 1 := by rw [mul_pow, inv_pow, hab, mul_inv_cancel]
  have hcard : (a * b⁻¹) ^ Nat.card G = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hord : orderOf (a * b⁻¹) = 1 := Nat.dvd_one.mp (hk.gcd_eq_one ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hcard))
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord)

/-- For every nonzero $t \in M^\times$, the number of $w \in U$ with $w + w^{-1} = \iota(t)$ is
$2$ if $\mathrm{Tr}_{M/\mathbb{F}_2}(t^{-1}) = 1$ and $0$ otherwise. -/
theorem card_unitCircle_add_inv_eq {M L : Type*} [Field M] [Finite M] [DecidableEq M]
    [CharP M 2] [Field L] [Finite L] [DecidableEq L] [CharP L 2] [Algebra M L]
    (hML : Module.finrank M L = 2) [Fintype (unitCircleSubgroup M L)] {t : M} (ht : t ≠ 0) :
    (Finset.univ.filter fun w : unitCircleSubgroup M L ↦
        (w.1 : L) + (w.1 : L)⁻¹ = algebraMap M L t).card =
      if absTrace (binaryDegree M) t⁻¹ = 1 then 2 else 0 := by
  classical
  let m := binaryDegree M
  have h2M : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have htL : algebraMap M L t ≠ 0 :=
    (map_ne_zero_iff (algebraMap M L) (algebraMap M L).injective).mpr ht
  let S : Finset (unitCircleSubgroup M L) :=
    Finset.univ.filter fun w ↦ (w.1 : L) + (w.1 : L)⁻¹ = algebraMap M L t
  rcases absTrace_binaryDegree_eq_zero_or_one t⁻¹ with htr | htr
  · have hno : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hw_eq : (w.1 : L) + (w.1 : L)⁻¹ = algebraMap M L t := (Finset.mem_filter.mp hw).2
      have htr_sq : absTrace m (t⁻¹ ^ 2) = 0 := by
        rw [absTrace_sq_arg, htr, zero_pow two_ne_zero]
      obtain ⟨y, hy⟩ := (exists_sq_add_self_eq_iff_absTrace_eq_zero (t⁻¹ ^ 2)).mpr htr_sq
      let r : M := t * y
      have hr : r ^ 2 + t * r + 1 = 0 := by
        have hty := congrArg (t ^ 2 * ·) hy
        have ht1 : (t ^ 2) * (t⁻¹ ^ 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
        dsimp only [r]
        linear_combination hty + ht1 + h2M
      have hrL : algebraMap M L r ^ 2 + algebraMap M L t * algebraMap M L r + 1 = 0 := by
        simpa [map_add, map_mul, map_pow, map_one, map_zero] using congrArg (algebraMap M L) hr
      have hw_quad : (w.1 : L) ^ 2 + algebraMap M L t * (w.1 : L) + 1 = 0 := by
        have hmul := congrArg ((w.1 : L) * ·) hw_eq
        rw [mul_add, mul_inv_cancel₀ w.1.ne_zero] at hmul
        linear_combination hmul + ((w.1 : L) * algebraMap M L t) * h2L
      have hfac : ((w.1 : L) + algebraMap M L r) *
          ((w.1 : L) + algebraMap M L r + algebraMap M L t) = 0 := by
        linear_combination hw_quad + hrL + ((w.1 : L) * algebraMap M L r) * h2L - h2L
      have hw_mem : (w.1 : L) ∈ Set.range (algebraMap M L) := by
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact ⟨r, by linear_combination -h0 + (algebraMap M L r) * h2L⟩
        · exact ⟨r + t, by
            rw [map_add]; linear_combination -h0 + (algebraMap M L r + algebraMap M L t) * h2L⟩
      have hw_pow : (w.1 : L) ^ 2 ^ m = (w.1 : L) :=
        mem_range_algebraMap_iff_pow_two_pow_eq_self.mp hw_mem
      rw [unitCircleSubgroup_pow_two_pow] at hw_pow
      rw [hw_pow] at hw_eq
      exact htL (hw_eq.symm.trans (CharTwo.add_self_eq_zero _))
    rw [show S.card = 0 by rw [hno, Finset.card_empty],
      ite_eq_right_iff.mpr fun h ↦ absurd (htr ▸ h) zero_ne_one]
  · have htrL : absTrace (binaryDegree L) (algebraMap M L (t⁻¹ ^ 2)) = 0 := by
      let _ := ZMod.algebra M 2
      let _ := ZMod.algebra L 2
      have _ := zmod_two_isScalarTower M L
      have hz := algebraMap_trace_zmod_two_eq_absTrace (algebraMap M L (t⁻¹ ^ 2))
      rw [← Algebra.trace_trace (R := ZMod 2) (S := M) (T := L),
        trace_algebraMap_eq_zero hML, map_zero, map_zero] at hz
      exact hz.symm
    obtain ⟨y, hy⟩ := (exists_sq_add_self_eq_iff_absTrace_eq_zero _).mpr htrL
    let v0 : L := algebraMap M L t * y
    have hv0_quad : v0 ^ 2 + algebraMap M L t * v0 + 1 = 0 := by
      have hmul := congrArg (algebraMap M L t ^ 2 * ·) hy
      have ht1 : algebraMap M L t ^ 2 * algebraMap M L (t⁻¹ ^ 2) = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, map_one]
      dsimp only [v0]
      linear_combination hmul + ht1 + h2L
    have hv0_ne : v0 ≠ 0 := fun h0 ↦ by rw [h0] at hv0_quad; simp at hv0_quad
    have hv0_add : v0 + v0⁻¹ = algebraMap M L t := by
      apply mul_left_cancel₀ hv0_ne
      rw [mul_add, mul_inv_cancel₀ hv0_ne]
      linear_combination hv0_quad - (algebraMap M L t * v0) * h2L
    have hv0_pow_quad : (v0 ^ 2 ^ m) ^ 2 + algebraMap M L t * (v0 ^ 2 ^ m) + 1 = 0 := by
      have hp := congrArg (· ^ 2 ^ m) hv0_quad
      rw [add_pow_char_pow, add_pow_char_pow, one_pow,
        zero_pow (pow_ne_zero m two_ne_zero)] at hp
      have h1 : (v0 ^ 2) ^ 2 ^ m = (v0 ^ 2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
      have h2 : (algebraMap M L t * v0) ^ 2 ^ m = algebraMap M L t * v0 ^ 2 ^ m := by
        rw [mul_pow, ← map_pow, pow_two_pow_binaryDegree]
      rw [h1, h2] at hp
      exact hp
    have hfac : (v0 ^ 2 ^ m + v0) * (v0 ^ 2 ^ m + v0 + algebraMap M L t) = 0 := by
      linear_combination hv0_pow_quad + hv0_quad + (v0 ^ 2 ^ m * v0) * h2L - h2L
    have hv0_ne_frob : v0 ^ 2 ^ m + v0 ≠ 0 := by
      intro heq
      have hfix : v0 ^ 2 ^ m = v0 := by linear_combination heq - v0 * h2L
      obtain ⟨r, hr⟩ := mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr hfix
      have hy_eq : y = algebraMap M L (t⁻¹ * r) := by
        have hmul := congrArg (algebraMap M L t⁻¹ * ·) hr
        dsimp only [v0] at hmul
        rw [← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul] at hmul
        exact hmul.symm
      have hM : (t⁻¹ * r) ^ 2 + t⁻¹ * r = t⁻¹ ^ 2 :=
        (algebraMap M L).injective (by simpa [map_add, map_pow, hy_eq] using hy)
      have htr0 := (exists_sq_add_self_eq_iff_absTrace_eq_zero (t⁻¹ ^ 2)).mp ⟨t⁻¹ * r, hM⟩
      rw [absTrace_sq_arg, htr, one_pow] at htr0
      exact one_ne_zero htr0
    have hv0_frob_eq : v0 ^ 2 ^ m = v0⁻¹ := by
      have h0 := (mul_eq_zero.mp hfac).resolve_left hv0_ne_frob
      linear_combination h0 - hv0_add - algebraMap M L t * h2L
    let v : Lˣ := Units.mk0 v0 hv0_ne
    have hv_mem : v ∈ unitCircleSubgroup M L := by
      rw [mem_unitCircleSubgroup_iff]
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      change v0 ^ (2 ^ m + 1) = 1
      rw [pow_succ, hv0_frob_eq, inv_mul_cancel₀ hv0_ne]
    let w1 : unitCircleSubgroup M L := ⟨v, hv_mem⟩
    let w2 : unitCircleSubgroup M L := w1⁻¹
    have hw12 : w1 ≠ w2 := fun heq ↦ htL (hv0_add.symm.trans (by
      have hval : v0 = v0⁻¹ := by simpa [w1, w2, v] using congrArg (fun x ↦ (x.1 : L)) heq
      rw [← hval]
      exact CharTwo.add_self_eq_zero v0))
    have hS_eq : S = {w1, w2} := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hw_eq
        have hw_quad : (w.1 : L) ^ 2 + algebraMap M L t * (w.1 : L) + 1 = 0 := by
          have hmul := congrArg ((w.1 : L) * ·) hw_eq
          rw [mul_add, mul_inv_cancel₀ w.1.ne_zero] at hmul
          linear_combination hmul + ((w.1 : L) * algebraMap M L t) * h2L
        have hfacw : ((w.1 : L) + v0) * ((w.1 : L) + v0⁻¹) = 0 := by
          have hrel := hv0_add
          have hinv := mul_inv_cancel₀ hv0_ne
          linear_combination hw_quad + (w.1 : L) * hrel + hinv
        rcases mul_eq_zero.mp hfacw with h1 | h2
        · left; exact Subtype.ext (Units.ext (by
            change (w.1 : L) = v0; linear_combination h1 - v0 * h2L))
        · right; exact Subtype.ext (Units.ext (by
            change (w.1 : L) = v0⁻¹; linear_combination h2 - v0⁻¹ * h2L))
      · rintro (rfl | rfl)
        · exact hv0_add
        · change v0⁻¹ + (v0⁻¹)⁻¹ = algebraMap M L t
          rw [inv_inv, add_comm]
          exact hv0_add
    change S.card = _
    rw [hS_eq, Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using hw12),
      Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd htr h]

private lemma sum_unitCircle_trace {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    [Fintype (unitCircleSubgroup M L)] {a : M} (ha : a ≠ 0) :
    ∑ v : unitCircleSubgroup M L, binaryAddChar M ℤ (a * Algebra.trace M L (v.1 : L)) =
      1 - binaryKloostermanSum M a := by
  classical
  let _ := Fintype.ofFinite L
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  let φ : unitCircleSubgroup M L → M := fun v ↦ Algebra.trace M L (v.1 : L)
  have hfib : ∑ v : unitCircleSubgroup M L, binaryAddChar M ℤ (a * φ v) =
      ∑ t : M, ((Finset.univ.filter fun v : unitCircleSubgroup M L ↦ φ v = t).card : ℤ) *
        binaryAddChar M ℤ (a * t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ (α := M))
      (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Fintype.sum_eq_zero_add_sum_units]
  have hzero_fib : (Finset.univ.filter fun v : unitCircleSubgroup M L ↦ φ v = 0) = {1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv0
      have hv_add : (v.1 : L) + (v.1 : L)⁻¹ = 0 := by
        have hinj := congrArg (algebraMap M L) hv0
        rwa [map_zero, algebraMap_trace_eq_add_pow hML, unitCircleSubgroup_pow_two_pow] at hinj
      have hv2 : (v.1 : L) ^ 2 = 1 := by
        have hmul := congrArg ((v.1 : L) * ·) hv_add
        rw [mul_add, mul_inv_cancel₀ v.1.ne_zero, mul_zero] at hmul
        linear_combination hmul - h2L
      have hsq : ((v.1 : L) - 1) ^ 2 = 0 :=
        by linear_combination hv2 - (v.1 : L) * h2L + h2L
      exact Subtype.ext (Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)))
    · rintro rfl
      change Algebra.trace M L (1 : L) = 0
      simpa using trace_algebraMap_eq_zero hML (1 : M)
  have hunit_fib : ∀ t : Mˣ,
      ((Finset.univ.filter fun v : unitCircleSubgroup M L ↦ φ v = (t : M)).card : ℤ) =
        1 - binaryAddChar M ℤ (t : M)⁻¹ := by
    intro t
    have hfilt : (Finset.univ.filter fun v : unitCircleSubgroup M L ↦ φ v = (t : M)) =
        Finset.univ.filter fun v : unitCircleSubgroup M L ↦
          (v.1 : L) + (v.1 : L)⁻¹ = algebraMap M L (t : M) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
      rw [← (algebraMap M L).injective.eq_iff, algebraMap_trace_eq_add_pow hML,
        unitCircleSubgroup_pow_two_pow]
    rw [hfilt, card_unitCircle_add_inv_eq hML t.ne_zero, binaryAddChar_def]
    dsimp only
    rcases absTrace_binaryDegree_eq_zero_or_one (t : M)⁻¹ with h0 | h1
    · rw [h0]; split_ifs <;> simp_all
    · rw [h1]; split_ifs <;> simp_all
  rw [hzero_fib, Finset.card_singleton, Nat.cast_one, one_mul, mul_zero,
    AddChar.map_zero_eq_one]
  simp_rw [hunit_fib, sub_mul, one_mul, Finset.sum_sub_distrib]
  have hsum1 : ∑ t : Mˣ, binaryAddChar M ℤ (a * (t : M)) = -1 := by
    have hmul := sum_units_binaryAddChar_mul a
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hmul
    simpa [mul_comm] using hmul
  have hsum2 : ∑ t : Mˣ, binaryAddChar M ℤ (t : M)⁻¹ * binaryAddChar M ℤ (a * (t : M)) =
      binaryKloostermanSum M a - 1 := by
    rw [binaryKloostermanSum_eq_one_add_sum_units]
    have hcon : ∑ t : Mˣ, binaryAddChar M ℤ (t : M)⁻¹ * binaryAddChar M ℤ (a * (t : M)) =
        ∑ t : Mˣ, binaryAddChar M ℤ ((t : M)⁻¹ + a * (t : M)) :=
      Finset.sum_congr rfl fun t _ ↦ (AddChar.map_add_eq_mul _ _ _).symm
    rw [hcon]
    omega
  rw [hsum1, hsum2]
  omega

private lemma existsUnique_unitCircle_trace_eq_zero {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Finite L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {c : L} (hc : c ≠ 0) :
    ∃! w₀ : unitCircleSubgroup M L, Algebra.trace M L (c * (w₀.1 : L)) = 0 := by
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  let cu : Lˣ := Units.mk0 c hc
  have hcu_mem : cu ^ (2 ^ m - 1) ∈ unitCircleSubgroup M L := by
    rw [mem_unitCircleSubgroup_iff, ← pow_mul]
    have hmul : (2 ^ m - 1) * (2 ^ m + 1) = 2 ^ (m * 2) - 1 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [mul_comm m 2, pow_mul']
      zify [h1, show 1 ≤ (2 ^ m) ^ 2 by nlinarith]
      ring
    have hdegL : binaryDegree L = m * 2 := by rw [binaryDegree_eq_mul_finrank M L, hML]
    rw [hmul, ← hdegL]
    exact units_pow_two_pow_sub_one cu
  let u0 : unitCircleSubgroup M L := ⟨cu ^ (2 ^ m - 1), hcu_mem⟩
  have hodd : Nat.Coprime 2 (Nat.card (unitCircleSubgroup M L)) := by
    rw [card_unitCircleSubgroup hML]
    rcases dvd_pow_self 2 (Nat.ne_of_gt hm_pos) with ⟨q, hq⟩
    rw [hq, Nat.coprime_two_left]
    exact ⟨q, by omega⟩
  have hsq_bij : Function.Bijective (fun w : unitCircleSubgroup M L ↦ w ^ 2) :=
    bijective_pow_of_coprime hodd
  have hiff : ∀ w : unitCircleSubgroup M L,
      Algebra.trace M L (c * (w.1 : L)) = 0 ↔ w ^ 2 = u0 := by
    intro w
    rw [← (algebraMap M L).injective.eq_iff, map_zero, algebraMap_trace_eq_add_pow hML, mul_pow,
      unitCircleSubgroup_pow_two_pow]
    have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
    constructor
    · intro hsum
      have heq : c * (w.1 : L) = c ^ 2 ^ m * (w.1 : L)⁻¹ := by
        linear_combination hsum - (c ^ 2 ^ m * (w.1 : L)⁻¹) * h2L
      have hmul := congrArg (c⁻¹ * (w.1 : L) * ·) heq
      have h1 : c⁻¹ * (w.1 : L) * (c * (w.1 : L)) = (w.1 : L) ^ 2 := by
        calc
          c⁻¹ * (w.1 : L) * (c * (w.1 : L)) = (c⁻¹ * c) * ((w.1 : L) * (w.1 : L)) := by ring
          _ = (w.1 : L) ^ 2 := by rw [inv_mul_cancel₀ hc, one_mul, sq]
      have h2 : c⁻¹ * (w.1 : L) * (c ^ 2 ^ m * (w.1 : L)⁻¹) = c ^ (2 ^ m - 1) := by
        have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        calc
          c⁻¹ * (w.1 : L) * (c ^ 2 ^ m * (w.1 : L)⁻¹) =
              ((w.1 : L) * (w.1 : L)⁻¹) * (c⁻¹ * c ^ (2 ^ m - 1 + 1)) := by
            rw [Nat.sub_add_cancel h1m]; ring
          _ = c ^ (2 ^ m - 1) := by
            rw [mul_inv_cancel₀ w.1.ne_zero, one_mul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hc,
              one_mul]
      rw [h1, h2] at hmul
      apply Subtype.ext; apply Units.ext
      simpa [u0, cu, Units.val_pow_eq_pow_val] using hmul
    · intro hw2
      have hval : (w.1 : L) ^ 2 = c ^ (2 ^ m - 1) := by
        simpa [u0, cu, Units.val_pow_eq_pow_val] using congrArg (fun x ↦ (x.1 : L)) hw2
      have hmul := congrArg (c * (w.1 : L)⁻¹ * ·) hval
      have h1 : c * (w.1 : L)⁻¹ * (w.1 : L) ^ 2 = c * (w.1 : L) := by
        calc
          c * (w.1 : L)⁻¹ * (w.1 : L) ^ 2 = c * ((w.1 : L)⁻¹ * (w.1 : L)) * (w.1 : L) := by ring
          _ = c * (w.1 : L) := by rw [inv_mul_cancel₀ w.1.ne_zero, mul_one]
      have h2 : c * (w.1 : L)⁻¹ * c ^ (2 ^ m - 1) = c ^ 2 ^ m * (w.1 : L)⁻¹ := by
        have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        calc
          c * (w.1 : L)⁻¹ * c ^ (2 ^ m - 1) = (c ^ (2 ^ m - 1) * c) * (w.1 : L)⁻¹ := by ring
          _ = c ^ 2 ^ m * (w.1 : L)⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel h1m]
      rw [h1, h2] at hmul
      rw [← hmul]
      exact CharTwo.add_self_eq_zero _
  obtain ⟨w0, hw0⟩ := hsq_bij.2 u0
  exact ⟨w0, (hiff w0).mpr hw0, fun w hw ↦ hsq_bij.1 (((hiff w).mp hw).trans hw0.symm)⟩

private lemma walshTransform_absDillonMonomial_polar {M L : Type*} [Field M] [Finite M]
    [CharP M 2] [Field L] [Fintype L] [CharP L 2] [Algebra M L]
    (hML : Module.finrank M L = 2) (a : M) {d : ℕ} (hd : 1 ≤ d)
    [Fintype Mˣ] [Fintype (unitCircleSubgroup M L)] (c : L) :
    walshTransform (fun x : L ↦ absDillonMonomial (binaryDegree M) (algebraMap M L a) (x ^ d))
        c (1 : ZMod 2) =
      1 + ∑ w : unitCircleSubgroup M L,
        binaryAddChar M ℤ (a * Algebra.trace M L (((w.1 : L) ^ d) ^ (2 ^ binaryDegree M - 1))) *
          ∑ u : Mˣ, binaryAddChar M ℤ ((u : M) * Algebra.trace M L (c * (w.1 : L))) := by
  classical
  let _ := ZMod.algebra M 2
  let _ := ZMod.algebra L 2
  have _ := zmod_two_isScalarTower M L
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  have hd0 : d ≠ 0 := by omega
  have hpow0 : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
    omega
  rw [walshTransform_def]
  have hterm : ∀ x : L,
      binaryAddChar (ZMod 2) ℤ
          (1 * absDillonMonomial (binaryDegree M) (algebraMap M L a) (x ^ d)) *
        binaryAddChar L ℤ (c * x) =
      binaryAddChar M ℤ
          (a * Algebra.trace M L ((x ^ d) ^ (2 ^ binaryDegree M - 1))) *
        binaryAddChar M ℤ (Algebra.trace M L (c * x)) := by
    intro x
    rw [one_mul, absDillonMonomial_eq_dillonMonomial, dillonMonomial_apply,
      ← binaryAddChar_comp_trace (F := ZMod 2) (E := L),
      binaryAddChar_comp_trace (F := M) (E := L), trace_algebraMap_mul,
      binaryAddChar_comp_trace (F := M) (E := L)]
  simp_rw [hterm]
  rw [Fintype.sum_eq_zero_add_sum_units]
  rw [zero_pow hd0, zero_pow hpow0, map_zero, mul_zero, AddChar.map_zero_eq_one, one_mul,
    mul_zero, map_zero, AddChar.map_zero_eq_one]
  congr 1
  rw [← (polarEquiv M L hML).toEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, polarEquiv_apply, Units.val_mul,
    Units.coe_map, MonoidHom.coe_ofClass]
  have hu_pow : (algebraMap M L (u : M) ^ d) ^ (2 ^ binaryDegree M - 1) = 1 := by
    have hu1 := units_pow_two_pow_sub_one u
    rw [← map_pow, ← map_pow, ← pow_mul, mul_comm d, pow_mul]
    have hu_val : ((u ^ (2 ^ binaryDegree M - 1) : Mˣ) : M) = 1 := by rw [hu1, Units.val_one]
    simp only [Units.val_pow_eq_pow_val] at hu_val
    rw [hu_val, one_pow, map_one]
  rw [mul_pow, mul_pow, hu_pow, one_mul, show c * (algebraMap M L (u : M) * (w.1 : L)) =
      algebraMap M L (u : M) * (c * (w.1 : L)) by ring, trace_algebraMap_mul]

private lemma sum_unitCircle_dillon_pow {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {a : M} (ha : a ≠ 0) {d : ℕ} (hcop : Nat.Coprime d (Fintype.card L - 1))
    [Fintype (unitCircleSubgroup M L)] :
    ∑ w : unitCircleSubgroup M L,
        binaryAddChar M ℤ
          (a * Algebra.trace M L (((w.1 : L) ^ d) ^ (2 ^ binaryDegree M - 1))) =
      1 - binaryKloostermanSum M a := by
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  have hcard_u : Nat.card (unitCircleSubgroup M L) = 2 ^ m + 1 := card_unitCircleSubgroup hML
  have hdvd : 2 ^ m + 1 ∣ Fintype.card L - 1 := by
    rw [card_eq_two_pow_binaryDegree, binaryDegree_eq_mul_finrank M L, hML]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    refine ⟨2 ^ m - 1, ?_⟩
    rw [mul_comm m 2, pow_mul']
    zify [h1, show 1 ≤ (2 ^ m) ^ 2 by nlinarith]
    ring
  have hcop_d : Nat.Coprime d (Nat.card (unitCircleSubgroup M L)) := by
    rw [hcard_u]
    exact hcop.coprime_dvd_right hdvd
  have hcop_pow : Nat.Coprime (2 ^ m - 1) (Nat.card (unitCircleSubgroup M L)) := by
    rw [hcard_u]
    exact coprime_two_pow_sub_one_add_one hm_pos
  let e : unitCircleSubgroup M L → unitCircleSubgroup M L :=
    fun w ↦ (w ^ d) ^ (2 ^ binaryDegree M - 1)
  have he_bij : Function.Bijective e :=
    (bijective_pow_of_coprime hcop_pow).comp (bijective_pow_of_coprime hcop_d)
  have he_eq : ∀ w : unitCircleSubgroup M L,
      ((w.1 : L) ^ d) ^ (2 ^ binaryDegree M - 1) = ((e w).1 : L) := fun w ↦ by
    dsimp only [e]
    simp [Units.val_pow_eq_pow_val]
  simp_rw [he_eq]
  rw [Fintype.sum_bijective e he_bij _
    (fun v : unitCircleSubgroup M L ↦ binaryAddChar M ℤ (a * Algebra.trace M L (v.1 : L)))
    fun _ ↦ rfl]
  exact sum_unitCircle_trace hML ha

/-- At $(0, 1)$, the Walsh transform of the bijectively substituted Boolean Dillon monomial
$x \mapsto \mathrm{Tr}_{L/\mathbb{F}_2}(a x^{d(2^m - 1)})$ equals
$2^m - (2^m - 1)\mathcal{K}_{2^m}(a)$. -/
theorem walshTransform_absDillonMonomial_zero {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {a : M} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d (Fintype.card L - 1)) :
    walshTransform
        (fun x : L ↦ absDillonMonomial (binaryDegree M) (algebraMap M L a) (x ^ d))
        0 (1 : ZMod 2) =
      (2 : ℤ) ^ binaryDegree M -
        ((2 : ℤ) ^ binaryDegree M - 1) * binaryKloostermanSum M a := by
  classical
  rw [walshTransform_absDillonMonomial_polar hML a hd 0]
  have hzero : ∀ w : unitCircleSubgroup M L,
      ∑ u : Mˣ, binaryAddChar M ℤ ((u : M) * Algebra.trace M L (0 * (w.1 : L))) =
        (2 : ℤ) ^ binaryDegree M - 1 := fun w ↦ by
    rw [zero_mul, map_zero, sum_units_binaryAddChar_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp_rw [hzero, ← Finset.sum_mul, sum_unitCircle_dillon_pow hML ha hcop]
  ring

/-- At $(c, 1)$ with $c \neq 0$, the Walsh transform of the bijectively substituted Boolean
Dillon monomial equals $\mathcal{K}_{2^m}(a) \pm 2^m$. -/
theorem walshTransform_absDillonMonomial_ne_zero {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {a : M} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d (Fintype.card L - 1))
    {c : L} (hc : c ≠ 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      walshTransform
          (fun x : L ↦ absDillonMonomial (binaryDegree M) (algebraMap M L a) (x ^ d))
          c (1 : ZMod 2) =
        binaryKloostermanSum M a + (2 : ℤ) ^ binaryDegree M * s := by
  classical
  rw [walshTransform_absDillonMonomial_polar hML a hd c]
  obtain ⟨w0, hw0, hw0_uniq⟩ := existsUnique_unitCircle_trace_eq_zero hML hc
  let g : unitCircleSubgroup M L → ℤ := fun w ↦
    binaryAddChar M ℤ (a * Algebra.trace M L (((w.1 : L) ^ d) ^ (2 ^ binaryDegree M - 1)))
  have hs_pm : g w0 = 1 ∨ g w0 = -1 := by
    dsimp only [g]
    rw [binaryAddChar_def]
    dsimp only
    split_ifs <;> simp
  refine ⟨g w0, hs_pm, ?_⟩
  have hinner : ∀ w : unitCircleSubgroup M L,
      ∑ u : Mˣ, binaryAddChar M ℤ ((u : M) * Algebra.trace M L (c * (w.1 : L))) =
        (if w = w0 then (2 : ℤ) ^ binaryDegree M else 0) - 1 := by
    intro w
    rw [sum_units_binaryAddChar_mul]
    by_cases hww0 : w = w0
    · subst hww0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw0 h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hne0 : Algebra.trace M L (c * (w.1 : L)) ≠ 0 := fun h ↦ hww0 (hw0_uniq w h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hww0]
      ring
  have hsplit : (∑ w : unitCircleSubgroup M L,
      g w * ((if w = w0 then (2 : ℤ) ^ binaryDegree M else 0) - 1)) =
      (2 : ℤ) ^ binaryDegree M * g w0 - ∑ w : unitCircleSubgroup M L, g w := by
    have hrew : ∀ w : unitCircleSubgroup M L,
        g w * ((if w = w0 then (2 : ℤ) ^ binaryDegree M else 0) - 1) =
          (if w = w0 then g w * (2 : ℤ) ^ binaryDegree M else 0) - g w := by
      intro w
      split_ifs <;> ring
    simp only [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  change 1 + ∑ w : unitCircleSubgroup M L,
      g w * ∑ u : Mˣ, binaryAddChar M ℤ ((u : M) * Algebra.trace M L (c * (w.1 : L))) = _
  simp_rw [hinner]
  rw [hsplit, show ∑ w : unitCircleSubgroup M L, g w = 1 - binaryKloostermanSum M a from
    sum_unitCircle_dillon_pow hML ha hcop]
  ring

/-- Dillon's Kloosterman criterion for Boolean bentness: for $a \in M^\times$ with $[L : M] = 2$,
$x \mapsto \mathrm{Tr}_{L/\mathbb{F}_2}(a x^{2^m - 1})$ is bent if and only if
$\mathcal{K}_{2^m}(a) = 0$. -/
theorem isBent_absDillonMonomial_iff {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {a : M} (ha : a ≠ 0) :
    IsBent (absDillonMonomial (binaryDegree M) (algebraMap M L a)) ↔
      binaryKloostermanSum M a = 0 := by
  classical
  have heven : Even (binaryDegree L) := by
    rw [binaryDegree_eq_mul_finrank M L, hML]
    exact ⟨binaryDegree M, by ring⟩
  have hhalf : binaryDegree L / 2 = binaryDegree M := by
    rw [binaryDegree_eq_mul_finrank M L, hML, Nat.mul_div_cancel _ (by decide)]
  rw [isBent_iff_of_even_binaryDegree heven, hhalf]
  constructor
  · intro hbent
    have h0 := hbent 0 (by decide : (1 : ZMod 2) ≠ 0)
    have hw := walshTransform_absDillonMonomial_zero hML ha (le_refl 1) (Nat.coprime_one_left _)
    simp only [pow_one] at hw
    rw [hw] at h0
    set m := binaryDegree M
    set K := binaryKloostermanSum M a
    rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m) |>.mp h0 with hpos | hneg
    · have hmul : ((2 : ℤ) ^ m - 1) * K = 0 := by linarith
      have h2m_ge : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
        have : 2 ≤ 2 ^ m := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (binaryDegree_pos M)
        exact_mod_cast this
      exact (mul_eq_zero.mp hmul).resolve_left (by omega)
    · exfalso
      have hmul : ((2 : ℤ) ^ m - 1) * K = 2 * (2 : ℤ) ^ m := by linarith
      by_cases hm1 : m = 1
      · have hcard : Fintype.card M = 2 := by
          rw [card_eq_two_pow_binaryDegree, show binaryDegree M = 1 from hm1, pow_one]
        let _ := ZMod.algebra M 2
        have hbij : Function.Bijective (algebraMap (ZMod 2) M) := by
          refine (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨FaithfulSMul.algebraMap_injective (ZMod 2) M, ?_⟩
          rw [ZMod.card, hcard]
        let e : ZMod 2 ≃+* M := RingEquiv.ofBijective (algebraMap (ZMod 2) M) hbij
        have ha1 : a = 1 := by
          have hsub : Subsingleton Mˣ := by
            rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card,
              card_units_nat_eq_two_pow_sub_one, show binaryDegree M = 1 from hm1]
            decide
          exact congrArg Units.val (Subsingleton.elim (Units.mk0 a ha) 1)
        have hK2 : K = 2 := by
          dsimp only [K]
          rw [ha1, ← map_one e, binaryKloostermanSum_ringEquiv e 1,
            binaryKloostermanSum_zmod_two_one]
        rw [hm1, hK2] at hmul
        norm_num at hmul
      · have hm2 : 2 ≤ m := by have := binaryDegree_pos M; omega
        have h2m_ge : 4 ≤ 2 ^ m := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
        have hcop : Nat.Coprime (2 ^ m - 1) (2 * 2 ^ m) := by
          have heven_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
          have hodd : Nat.Coprime (2 ^ m - 1) 2 := by
            rw [Nat.coprime_two_right]
            exact ⟨2 ^ m / 2 - 1, by omega⟩
          rw [show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
          exact hodd.pow_right (m + 1)
        have hdvd_nat : 2 ^ m - 1 ∣ 2 * 2 ^ m := by
          have hcast : ((2 ^ m - 1 : ℕ) : ℤ) ∣ ((2 * 2 ^ m : ℕ) : ℤ) := by
            refine ⟨K, ?_⟩
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            push_cast [h1]
            linarith
          exact Int.ofNat_dvd.mp hcast
        have hle1 : 2 ^ m - 1 = 1 := by
          have hgcd := Nat.dvd_gcd dvd_rfl hdvd_nat
          rw [hcop.gcd_eq_one] at hgcd
          exact Nat.dvd_one.mp hgcd
        omega
  · intro hK c b hb
    have hb1 : b = 1 := by revert b hb; decide
    subst hb1
    by_cases hc : c = 0
    · subst hc
      have hw := walshTransform_absDillonMonomial_zero hML ha (le_refl 1) (Nat.coprime_one_left _)
      simp only [pow_one] at hw
      rw [hw, hK, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    · obtain ⟨s, hs, hw⟩ :=
        walshTransform_absDillonMonomial_ne_zero hML ha (le_refl 1) (Nat.coprime_one_left _) hc
      simp only [pow_one] at hw
      rw [hw, hK, zero_add, abs_mul, abs_of_nonneg (by positivity)]
      rcases hs with rfl | rfl <;> simp

/-- **Dillon's Theorem**: for $a \in M^\times$ with $[L : M] = 2$, the Boolean Dillon monomial
$x \mapsto \mathrm{Tr}_{L/\mathbb{F}_2}(a x^{2^m - 1})$ is hyperbent if and only if
$\mathcal{K}_{2^m}(a) = 0$. -/
theorem isHyperbent_absDillonMonomial_iff {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] (hML : Module.finrank M L = 2)
    {a : M} (ha : a ≠ 0) :
    IsHyperbent (absDillonMonomial (binaryDegree M) (algebraMap M L a)) ↔
      binaryKloostermanSum M a = 0 := by
  constructor
  · intro hhyp
    exact (isBent_absDillonMonomial_iff hML ha).mp hhyp.isBent
  · rw [isHyperbent_iff]
    intro hK d hbij
    obtain ⟨hd, hcop⟩ := (bijective_pow_iff (E := L)).mp hbij
    have heven : Even (binaryDegree L) := by
      rw [binaryDegree_eq_mul_finrank M L, hML]
      exact ⟨binaryDegree M, by ring⟩
    have hhalf : binaryDegree L / 2 = binaryDegree M := by
      rw [binaryDegree_eq_mul_finrank M L, hML, Nat.mul_div_cancel _ (by decide)]
    rw [isBent_iff_of_even_binaryDegree heven, hhalf]
    intro c b hb
    have hb1 : b = 1 := by revert b hb; decide
    subst hb1
    by_cases hc : c = 0
    · subst hc
      rw [walshTransform_absDillonMonomial_zero hML ha hd hcop, hK, mul_zero, sub_zero,
        abs_of_nonneg (by positivity)]
    · obtain ⟨s, hs, hw⟩ := walshTransform_absDillonMonomial_ne_zero hML ha hd hcop hc
      rw [hw, hK, zero_add, abs_mul, abs_of_nonneg (by positivity)]
      rcases hs with rfl | rfl <;> simp

/-- Formulation of Dillon's hyperbentness characterization using `dillonMonomial (ZMod 2)` and an
explicit `[Algebra (ZMod 2) L]` instance. -/
theorem isHyperbent_dillonMonomial_ZMod2_iff {M L : Type*} [Field M] [Fintype M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L] [Algebra (ZMod 2) L]
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0) :
    IsHyperbent (dillonMonomial (ZMod 2) (binaryDegree M) (algebraMap M L a)) ↔
      binaryKloostermanSum M a = 0 := by
  rw [← absDillonMonomial_eq_dillonMonomial_fun]
  exact isHyperbent_absDillonMonomial_iff hML ha

end DillonCharacterization

/-! ### 3. Unit-Coset Characterization for Vectorial Dillon Monomials -/

section UnitCosetCharacterization

/-- Vectorial Dillon monomial $x \mapsto \mathrm{Tr}_{L/K}(a x^{2^m - 1})$ with $a \in M^\times$
and $K \subseteq M \subseteq L$, $[L : M] = 2$, is bent if and only if $\mathcal{K}_{2^m}(u) = 0$
for all $u \in a K^\times$. -/
theorem isBent_dillonMonomial_iff_forall_unitCoset {K M L : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Fintype M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0) :
    IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a)) ↔
      ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0 := by
  let _ := ZMod.algebra K 2
  rw [isBent_iff_forall_trace_comp]
  have hcomp : ∀ {b : K}, b ≠ 0 →
      (fun x : L ↦
          Algebra.trace (ZMod 2) K (b * dillonMonomial K (binaryDegree M) (algebraMap M L a) x)) =
        absDillonMonomial (binaryDegree M) (algebraMap M L (a * algebraMap K M b)) := by
    intro b _
    ext x
    rw [trace_mul_dillonMonomial_eq_absDillonMonomial, IsScalarTower.algebraMap_apply K M L b,
      mul_comm (algebraMap M L (algebraMap K M b)), ← map_mul]
  constructor
  · intro h u hu
    rcases (mem_unitCoset_iff K).mp hu with ⟨b, hb, rfl⟩
    have hbent := h hb
    rw [hcomp hb] at hbent
    have hab0 : a * algebraMap K M b ≠ 0 :=
      mul_ne_zero ha ((map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hb)
    exact (isBent_absDillonMonomial_iff hML hab0).mp hbent
  · intro h b hb
    rw [hcomp hb]
    have hab0 : a * algebraMap K M b ≠ 0 :=
      mul_ne_zero ha ((map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hb)
    rw [isBent_absDillonMonomial_iff hML hab0]
    exact h _ (mul_algebraMap_mem_unitCoset K a hb)

/-- Specialization of `isBent_dillonMonomial_iff_forall_unitCoset` to the canonical tower
$\mathrm{GF}(2^k) \subseteq \mathrm{GF}(2^m) \subseteq \mathrm{GF}(2^{2m})$ when $k \mid m$. -/
theorem isBent_dillonMonomial_galoisField_iff_forall_unitCoset {k m : ℕ} [Fact (0 < m)]
    (hk : k ∣ m) (a : GaloisField 2 m) (ha : a ≠ 0) :
    let _ : Fact (0 < 2 * m) := ⟨Nat.mul_pos (by decide) Fact.out⟩
    let _ := galoisFieldAlgebra hk
    let _ := galoisFieldAlgebra (dvd_mul_left m 2)
    let _ := galoisFieldTowerAlgebra hk (dvd_mul_left m 2)
    let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    let _ : Fintype (GaloisField 2 (2 * m)) := Fintype.ofFinite _
    IsBent (dillonMonomial (GaloisField 2 k) m
        (algebraMap (GaloisField 2 m) (GaloisField 2 (2 * m)) a)) ↔
      ∀ u ∈ unitCoset (GaloisField 2 k) a, binaryKloostermanSum (GaloisField 2 m) u = 0 := by
  intro _ _ _ _ _ _
  have _ := galoisField_isScalarTower hk (dvd_mul_left m 2)
  have hdeg : binaryDegree (GaloisField 2 m) = m := binaryDegree_galoisField
  have hML : Module.finrank (GaloisField 2 m) (GaloisField 2 (2 * m)) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 m) (GaloisField 2 (2 * m))
    rw [binaryDegree_galoisField, binaryDegree_galoisField] at hmul
    have hmul' : m * 2 = m * Module.finrank (GaloisField 2 m) (GaloisField 2 (2 * m)) := by
      rw [mul_comm]; exact hmul
    exact (Nat.mul_left_cancel Fact.out hmul').symm
  have hres := isBent_dillonMonomial_iff_forall_unitCoset (K := GaloisField 2 k) hML ha
  rwa [hdeg] at hres

end UnitCosetCharacterization

/-! ### 4. Without-Loss-of-Generality Coefficient Reduction -/

section WlogReduction

/-- Multiplicative domain rescaling reduces any nonzero coefficient $a \in L^\times$ of a
vectorial Dillon monomial $x \mapsto \mathrm{Tr}_{L/K}(a x^{2^m - 1})$ to a nonzero coefficient
$a' \in M^\times$ inside the degree-$2$ subfield $M \subset L$, preserving bentness. -/
theorem exists_mem_subfield_isBent_dillonMonomial_iff {K M L : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K L] [Algebra M L] (hML : Module.finrank M L = 2) {a : L} (ha : a ≠ 0) :
    ∃ a' : M, a' ≠ 0 ∧
      (IsBent (dillonMonomial K (binaryDegree M) a) ↔
        IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a'))) := by
  let m := binaryDegree M
  have hm_pos : 0 < m := binaryDegree_pos M
  have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  let u : L := a ^ (2 ^ m - 1)
  have hu0 : u ≠ 0 := pow_ne_zero _ ha
  have hdegL : binaryDegree L = 2 * m := by
    rw [binaryDegree_eq_mul_finrank M L, hML, mul_comm]
  have hcardL : Fintype.card L = 2 ^ (2 * m) := by
    rw [card_eq_two_pow_binaryDegree, hdegL]
  have hu_pow_add : u ^ (2 ^ m + 1) = 1 := by
    have hmul : (2 ^ m - 1) * (2 ^ m + 1) = 2 ^ (2 * m) - 1 := by
      rw [pow_mul']
      zify [h1m, show 1 ≤ (2 ^ m) ^ 2 by nlinarith]
      ring
    dsimp only [u]
    rw [← pow_mul, hmul, ← hdegL]
    simpa [Units.val_pow_eq_pow_val] using
      congrArg Units.val (units_pow_two_pow_sub_one (Units.mk0 a ha))
  have hu_frob : u ^ 2 ^ m = u⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
  let v : L := (u⁻¹) ^ 2 ^ (2 * m - 2)
  have hv0 : v ≠ 0 := pow_ne_zero _ (inv_ne_zero hu0)
  have hv_pow_add : v ^ (2 ^ m + 1) = 1 := by
    dsimp only [v]
    rw [← pow_mul, mul_comm (2 ^ (2 * m - 2)), pow_mul, inv_pow, hu_pow_add, inv_one, one_pow]
  have hv_sq : v ^ 2 = (u⁻¹) ^ 2 ^ (2 * m - 1) := by
    dsimp only [v]
    rw [← pow_mul, ← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hv_sub_one : v ^ (2 ^ m - 1) = u ^ 2 ^ (2 * m - 1) := by
    apply eq_of_mul_inv_eq_one
    rw [← inv_pow, ← hv_sq, ← pow_add, show 2 ^ m - 1 + 2 = 2 ^ m + 1 by omega]
    exact hv_pow_add
  have hu_half_sq : (u ^ 2 ^ (2 * m - 1)) ^ 2 = u := by
    rw [← pow_mul, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega, ← hcardL,
      FiniteField.pow_card]
  have hfix : (a * v ^ (2 ^ m - 1)) ^ 2 ^ m = a * v ^ (2 ^ m - 1) := by
    rw [mul_pow, hv_sub_one, ← pow_mul, mul_comm (2 ^ (2 * m - 1)), pow_mul, hu_frob]
    have ha_pow : a ^ 2 ^ m = a * u := by
      dsimp only [u]
      rw [← pow_succ', Nat.sub_add_cancel h1m]
    rw [ha_pow]
    calc
      a * u * (u⁻¹) ^ 2 ^ (2 * m - 1)
          = a * (u ^ 2 ^ (2 * m - 1)) ^ 2 * (u⁻¹) ^ 2 ^ (2 * m - 1) := by rw [hu_half_sq]
      _ = a * u ^ 2 ^ (2 * m - 1) * (u ^ 2 ^ (2 * m - 1) * (u⁻¹) ^ 2 ^ (2 * m - 1)) := by
          rw [sq]; ring
      _ = a * u ^ 2 ^ (2 * m - 1) := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
  obtain ⟨a', ha'⟩ := mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr hfix
  have ha'0 : a' ≠ 0 := fun h0 ↦ mul_ne_zero ha (pow_ne_zero _ hv0)
    (by rw [← ha', h0, map_zero])
  refine ⟨a', ha'0, ?_⟩
  have hfun : dillonMonomial K m (algebraMap M L a') = fun x ↦ dillonMonomial K m a (v * x) := by
    ext x
    rw [ha', dillonMonomial_mul_pow]
  rw [hfun, isBent_comp_mul_right_iff _ hv0]

end WlogReduction

/-! ### 5. Non-Existence for Output Degree $m$ ($k = m$) -/

section NonExistenceSelf

/-- No vectorial Dillon monomial $x \mapsto \mathrm{Tr}_{L/M}(a x^{2^m - 1})$ with $[L : M] = 2$
and $a \in M^\times$ is bent. -/
theorem not_isBent_dillonMonomial_self_of_mem_subfield {M L : Type*} [Field M] [Finite M]
    [CharP M 2] [Field L] [Fintype L] [CharP L 2] [Algebra M L]
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial M (binaryDegree M) (algebraMap M L a)) := by
  classical
  let _ := Fintype.ofFinite M
  intro hbent
  have hcoset := (isBent_dillonMonomial_iff_forall_unitCoset hML ha).mp hbent
  have hsum : ∑ u : Mˣ, binaryKloostermanSum M (u : M) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ hcoset (u : M) ?_
    rw [mem_unitCoset_iff]
    refine ⟨a⁻¹ * (u : M), mul_ne_zero (inv_ne_zero ha) u.ne_zero, ?_⟩
    rw [Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [sum_units_binaryKloostermanSum] at hsum
  have hpos : 0 < (Fintype.card M : ℤ) := by exact_mod_cast Fintype.card_pos (α := M)
  omega

/-- No vectorial Dillon monomial $x \mapsto \mathrm{Tr}_{L/M}(a x^{2^m - 1})$ with $[L : M] = 2$
and arbitrary $a \in L^\times$ is bent. -/
theorem not_isBent_dillonMonomial_self {M L : Type*} [Field M] [Finite M] [CharP M 2]
    [Field L] [Fintype L] [CharP L 2] [Algebra M L]
    (hML : Module.finrank M L = 2) {a : L} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial M (binaryDegree M) a) := by
  obtain ⟨a', ha'0, hiff⟩ := exists_mem_subfield_isBent_dillonMonomial_iff (K := M) hML ha
  rw [hiff]
  exact not_isBent_dillonMonomial_self_of_mem_subfield hML ha'0

end NonExistenceSelf

/-! ### 6. Non-Existence for Output Degree $m/2$ ($m \ge 4$) and $m = 2$ Counterexample -/

section NonExistenceHalf

/-- Sharp non-existence theorem for half-degree output ($k = m / 2$, $[M : K] = 2$,
$[L : M] = 2$) under the necessary hypothesis $m \ge 4$ ($a \in M^\times$): no vectorial Dillon
monomial $x \mapsto \mathrm{Tr}_{L/K}(a x^{2^m - 1})$ is bent. -/
theorem not_isBent_dillonMonomial_half_of_mem_subfield {K M L : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hKM : Module.finrank K M = 2) (hML : Module.finrank M L = 2)
    (hm : 4 ≤ binaryDegree M) {a : M} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a)) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  let _ := ZMod.algebra K 2
  let _ := ZMod.algebra M 2
  have _ := zmod_two_isScalarTower K M
  intro hbent
  have hcoset := (isBent_dillonMonomial_iff_forall_unitCoset hML ha).mp hbent
  have htr_prod : ∀ z : K, Algebra.trace (ZMod 2) K (Algebra.trace K M a * z) = 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [mul_zero, map_zero]
    · have hu_mem : a * algebraMap K M z ∈ unitCoset K a :=
        mul_algebraMap_mem_unitCoset K a hz
      have hu0 : a * algebraMap K M z ≠ 0 := ne_zero_of_mem_unitCoset ha hu_mem
      have hK0 : binaryKloostermanSum M (a * algebraMap K M z) = 0 := hcoset _ hu_mem
      have hdvd8 : (8 : ℤ) ∣ binaryKloostermanSum M (a * algebraMap K M z) := hK0 ▸ dvd_zero 8
      have habs0 : absTrace (binaryDegree M) (a * algebraMap K M z) = 0 :=
        (eight_dvd_binaryKloostermanSum_iff (by omega) hu0).mp hdvd8
      have htrM : Algebra.trace (ZMod 2) M (a * algebraMap K M z) = 0 := by
        apply (FaithfulSMul.algebraMap_injective (ZMod 2) M)
        rw [map_zero, algebraMap_trace_zmod_two_eq_absTrace, habs0]
      rw [← htrM, ← Algebra.trace_trace (R := ZMod 2) (S := K) (T := M), mul_comm a,
        trace_algebraMap_mul, mul_comm z]
  have htr_a : Algebra.trace K M a = 0 := by
    by_contra hne
    have hnondeg := (traceForm_nondegenerate (ZMod 2) K).1 (Algebra.trace K M a)
    simp_rw [Algebra.traceForm_apply] at hnondeg
    exact hne (hnondeg htr_prod)
  have ha_pow : a ^ 2 ^ binaryDegree K = a := by
    have hadd : a + a ^ 2 ^ binaryDegree K = 0 := by
      rw [← algebraMap_trace_eq_add_pow hKM, htr_a, map_zero]
    have h2M : (2 : M) = 0 := CharP.cast_eq_zero M 2
    linear_combination hadd - a * h2M
  obtain ⟨a0, ha0⟩ := mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr ha_pow
  have ha0_ne : a0 ≠ 0 := fun h0 ↦ ha (by rw [← ha0, h0, map_zero])
  have hdegK : 2 ≤ binaryDegree K := by
    have hmul := binaryDegree_eq_mul_finrank K M
    rw [hKM] at hmul
    omega
  have hcardK : 4 ≤ Fintype.card K := by
    rw [card_eq_two_pow_binaryDegree]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ binaryDegree K := Nat.pow_le_pow_right (by decide) hdegK
  have hsub_lt : ({0, 1} : Finset K) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hle : Fintype.card K ≤ 2 := by
      rw [← Finset.card_univ, ← heq]
      exact Finset.card_le_two
    omega
  obtain ⟨z0, _, hz0_not⟩ := Finset.exists_of_ssubset hsub_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz0_not
  have hz0_mem : algebraMap K M z0 ∈ unitCoset K a := by
    rw [mem_unitCoset_iff]
    refine ⟨a0⁻¹ * z0, mul_ne_zero (inv_ne_zero ha0_ne) hz0_not.1, ?_⟩
    rw [← ha0, ← map_mul, ← mul_assoc, mul_inv_cancel₀ ha0_ne, one_mul]
  have hKz0 : binaryKloostermanSum M (algebraMap K M z0) = 0 := hcoset _ hz0_mem
  have hres := binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero
    (K := K) (E := M) (by omega : 1 < Module.finrank K M) hz0_not.1 hKz0
  exact hz0_not.2 hres.2

/-- Sharp non-existence theorem for half-degree output ($k = m / 2$) with arbitrary coefficient
$a \in L^\times$ and $m \ge 4$. -/
theorem not_isBent_dillonMonomial_half {K M L : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hKM : Module.finrank K M = 2) (hML : Module.finrank M L = 2)
    (hm : 4 ≤ binaryDegree M) {a : L} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial K (binaryDegree M) a) := by
  obtain ⟨a', ha'0, hiff⟩ := exists_mem_subfield_isBent_dillonMonomial_iff (K := K) hML ha
  rw [hiff]
  exact not_isBent_dillonMonomial_half_of_mem_subfield hKM hML hm ha'0

/-- Sharpness of $m \ge 4$ in `not_isBent_dillonMonomial_half_of_mem_subfield`: whenever
$[K : \mathbb{F}_2] = 1$, $[M : K] = 2$, $[L : M] = 2$ (so $m = 2$), there exists
$a \in M^\times$ such that $x \mapsto \mathrm{Tr}_{L/K}(a x^3)$ is bent. -/
theorem exists_isBent_dillonMonomial_half_of_binaryDegree_eq_two {K M L : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hKM : Module.finrank K M = 2) (hML : Module.finrank M L = 2)
    (hm : binaryDegree M = 2) :
    ∃ a : M, a ≠ 0 ∧ IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a)) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  obtain ⟨a, ha0, _, hKa⟩ := exists_ne_one_binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two hm
  have hdegK : binaryDegree K = 1 := by
    have hmul := binaryDegree_eq_mul_finrank K M
    rw [hm, hKM] at hmul
    omega
  have hcardK : Fintype.card K = 2 := by
    rw [card_eq_two_pow_binaryDegree, hdegK, pow_one]
  have hsubK : Subsingleton Kˣ := by
    rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card, Nat.card_units,
      Nat.card_eq_fintype_card, hcardK]
  refine ⟨a, ha0, (isBent_dillonMonomial_iff_forall_unitCoset hML ha0).mpr ?_⟩
  intro u hu
  rcases (mem_unitCoset_iff K).mp hu with ⟨z, hz, rfl⟩
  have hz1 : z = 1 := congrArg Units.val (Subsingleton.elim (Units.mk0 z hz) 1)
  rw [hz1, map_one, mul_one]
  exact hKa

/-- Concrete $m = 2$ counterexample over $\mathbb{F}_2 \subset \mathrm{GF}(2^2) \subset
\mathrm{GF}(2^4)$ demonstrating that the hypothesis $m \ge 4$ is necessary in the half-degree
non-existence theorem. -/
theorem exists_isBent_dillonMonomial_half_two :
    let _ : Fact (0 < 2) := ⟨by decide⟩
    let _ : Fact (0 < 4) := ⟨by decide⟩
    let _ := galoisFieldAlgebra (show 2 ∣ 4 from by decide)
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    ∃ a : GaloisField 2 2, a ≠ 0 ∧
      IsBent (dillonMonomial (ZMod 2) 2 (algebraMap (GaloisField 2 2) (GaloisField 2 4) a)) := by
  let _ : Fact (0 < 2) := ⟨by decide⟩
  let _ : Fact (0 < 4) := ⟨by decide⟩
  let _ := galoisFieldAlgebra (show 2 ∣ 4 from by decide)
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have _ := zmod_two_isScalarTower (GaloisField 2 2) (GaloisField 2 4)
  have hm : binaryDegree (GaloisField 2 2) = 2 := binaryDegree_galoisField
  have hKM : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    rw [← binaryDegree_eq_finrank, hm]
  have hML : Module.finrank (GaloisField 2 2) (GaloisField 2 4) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 2) (GaloisField 2 4)
    rw [binaryDegree_galoisField, hm] at hmul
    omega
  obtain ⟨a, ha0, hbent⟩ := exists_isBent_dillonMonomial_half_of_binaryDegree_eq_two hKM hML hm
  rw [hm] at hbent
  exact ⟨a, ha0, hbent⟩

end NonExistenceHalf

end Papers.arxiv_2110_15585

end
