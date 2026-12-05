module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On a different weighted zero-sum constant", arXiv:2110.02539,
   https://arxiv.org/abs/2110.02539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ModularWeights
public import PaperLib.FieldTheory.IndexThreeSubgroup

import PaperLib.Combinatorics.Additive.PrimePowerWeights
import Mathlib.Data.ZMod.Units

/-!
# Cubic Unit-Power Weighted Zero-Sum Constants

This module formalizes Section 3 and Section 6 (together with Introduction Bullets 4, 5, and 6)
of Santanu Mondal, Krishnendu Paul, and Shameek Paul, *On a different weighted zero-sum constant*
(`main.tex`, arXiv:2110.02539), determining and bounding the
weighted Davenport constant `D_{U(n)^3}(n)` and consecutive weighted zero-sum constant
`C_{U(n)^3}(n)` for cubic unit-power weight sets `U(n)^3 = ZMod.unitPowSet n 3`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2110_02539`:
- **Prime modulo `3` classification & index-three sumsets**:
  `unitPowSet_three_prime_ne_one_mod_three`,
  `unitPowSet_three_index_three_of_one_mod_three`,
  `unitsVal_add_self_eq_univ_of_index_three`,
  `unitsVal_add_smul_eq_units_of_index_three`.
- **Prime `p ≡ 1 (mod 3)` cubic zero-sum constants (`D_{U(p)^3}(p)` and `C_{U(p)^3}(p)`)**:
  `isWeightedZeroSum_unitPowSet_three_prime_ne_seven_thirteen`,
  `cubic_prime_three_units_sharpness`,
  `le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one`,
  `weightedDavenport_and_consec_unitPowSet_three_of_ne_seven`,
  `weightedDavenport_and_consec_unitPowSet_three_seven`.
- **Composite lower bounds and squarefree exact evaluation (`C_{U(n)^3}(n)`)**:
  `weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul`,
  `weightedConsecZeroSum_unitPowSet_three_le_of_squarefree`,
  `weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree`,
  `cubic_squarefree_seven_dvd_sharpness`.
- **Prime-power cubic weighted zero-sum lemmas and general composite bounds**:
  `isWeightedZeroSum_unitPowSet_three_primePow_ge_thirteen`,
  `unitPowSet_three_eq_one_of_two_mod_three_primePow`,
  `isWeightedZeroSum_unitPowSet_three_primePow_ne_three_seven`,
  `cubic_four_units_sharpness`,
  `weightedConsecZeroSum_unitPowSet_three_le_of_not_dvd`,
  `weightedConsecZeroSum_unitPowSet_three_bounds`,
  `cubic_unitPowSet_composite_witnesses`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Remark (L212): `unitPowSet_three_prime_ne_one_mod_three`
- Section 3, Remark (L216): `unitPowSet_three_index_three_of_one_mod_three`
- Section 3, Theorem 5 (L222–224): `unitsVal_add_self_eq_univ_of_index_three`
- Section 3, Theorem 6 (L227–229): `unitsVal_add_smul_eq_units_of_index_three`
- Section 3, Lemma 1 (L232–234):
  `isWeightedZeroSum_unitPowSet_three_prime_ne_seven_thirteen`
- Section 3, Remark 3.1 (L245–247): `cubic_prime_three_units_sharpness`
- Section 3, Theorem 7 (L249–251) and Section 1 Bullet 4 (L136):
  `le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one`,
  `weightedDavenport_and_consec_unitPowSet_three_of_ne_seven`
- Section 3, Lemma 2 (L266–268) and Section 1 Bullet 4 (L136):
  `weightedDavenport_and_consec_unitPowSet_three_seven`
- Section 6, Corollary 7 (L503–505):
  `weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul`
- Section 6, Theorem 10 (L513–515):
  `weightedConsecZeroSum_unitPowSet_three_le_of_squarefree`
- Section 6, Corollary 8 (L557–559) and Section 1 Bullet 5 (L138):
  `weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree`
- Section 6, Remark 6.1 (L565–567): `cubic_squarefree_seven_dvd_sharpness`
- Section 6, Lemma 8 (L571–573):
  `isWeightedZeroSum_unitPowSet_three_primePow_ge_thirteen`
- Section 6, Remark 6.2 (L575–577): `unitPowSet_three_eq_one_of_two_mod_three_primePow`
- Section 6, Corollary 9 (L579–581):
  `isWeightedZeroSum_unitPowSet_three_primePow_ne_three_seven`
- Section 6, Remark 6.3 (L588–596): `cubic_four_units_sharpness`
- Section 6, Theorem 11 (L599–601) and Section 1 Bullet 6 (L140):
  `weightedConsecZeroSum_unitPowSet_three_le_of_not_dvd`,
  `weightedConsecZeroSum_unitPowSet_three_bounds`
- Section 6, composite non-vacuity witnesses: `cubic_unitPowSet_composite_witnesses`
-/

@[expose] public section

open scoped ArithmeticFunction.Omega Pointwise

namespace Papers.arxiv_2110_02539

/-! ### 1. Index-Three Field Sumset Theorems -/

/-- Over any field `F` with `Nat.card F ≠ 4, 7, 13, 16`, if `G : Subgroup Fˣ` has index `3`,
then `G.unitsVal + G.unitsVal = Set.univ`. -/
theorem unitsVal_add_self_eq_univ_of_index_three {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    (h13 : Nat.card F ≠ 13) (h16 : Nat.card F ≠ 16) :
    G.unitsVal + G.unitsVal = Set.univ :=
  Field.unitsVal_add_self_eq_univ_of_index_eq_three hidx h4 h7 h13 h16

/-- Over a finite field `F` with `Nat.card F ≠ 4, 7`, if `G : Subgroup Fˣ` has index `3` and
`a ∈ G.unitsVal + G.unitsVal` satisfies `a ∉ G.unitsVal ∪ {0}`, then
`G.unitsVal + a • G.unitsVal = {x : F | x ≠ 0}`. -/
theorem unitsVal_add_smul_eq_units_of_index_three {F : Type*} [Field F] [Finite F]
    {G : Subgroup Fˣ} (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    {a : F} (ha_add : a ∈ G.unitsVal + G.unitsVal) (ha_not : a ∉ G.unitsVal ∪ {0}) :
    G.unitsVal + a • G.unitsVal = {x : F | x ≠ 0} := by
  rcases Set.mem_add.mp ha_add with ⟨x, hx, y, hy, hsum⟩
  rcases Subgroup.mem_unitsVal_iff.mp hx with ⟨g₁, hg₁, rfl⟩
  rcases Subgroup.mem_unitsVal_iff.mp hy with ⟨g₂, hg₂, rfl⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ ha_not (Or.inr h0)
  have ha_not_mem : ∀ g ∈ G, (g : F) ≠ a :=
    fun g hg hga ↦ ha_not (Or.inl (Subgroup.mem_unitsVal_iff.mpr ⟨g, hg, hga⟩))
  exact Field.unitsVal_add_smul_eq_ne_zero_of_index_eq_three hidx h4 h7
    ⟨g₁, hg₁, g₂, hg₂, hsum⟩ ha_ne ha_not_mem

/-! ### 2. Cubic Weights over Prime Fields `ZMod p` -/

section Helpers

private lemma unitPowSet_three_prime_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 1) :
    ZMod.unitPowSet p 3 = ZMod.unitPowSet p 1 := by
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have h3 : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) ^ 3 = (u : ZMod 3) := by decide
    ext x
    simp only [ZMod.mem_unitPowSet_iff, pow_one]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, h3 u ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (h3 u).symm ▸ hu⟩⟩
  · have h := ZMod.unitPowSet_three_eq_one_of_prime_pow hp hp3 hp_eq3 (r := 1)
    rwa [pow_one] at h

private lemma weightedConsecZeroSum_unitPowSet_one_of_prime {p : ℕ} (hp : p.Prime) :
    Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 1) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlo : 2 ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 1) := by
    have h := ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow p hp.ne_zero
    rwa [ArithmeticFunction.cardFactors_apply_prime hp, pow_one] at h
  have hhi : Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 1) ≤ 2 := by
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty p 1)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hS
    by_cases hx : x = 0
    · subst hx
      exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 1) (by simp)
    · by_cases hy : y = 0
      · subst hy
        exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 1) (by simp)
      · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
        rw [List.isWeightedZeroSum_pair]
        have hU : ∀ z : ZMod p, z ≠ 0 → z ∈ ZMod.unitPowSet p 1 := fun z hz ↦ by
          rw [ZMod.unitPowSet_one_eq_ne_zero_of_prime hp]
          exact hz
        refine ⟨y, hU y hy, -x, hU (-x) (neg_ne_zero.mpr hx), ?_⟩
        simp only [smul_eq_mul]
        ring
  exact le_antisymm hhi hlo

private lemma unitPowSet_seven_three : ZMod.unitPowSet 7 3 = ({1, -1} : Set (ZMod 7)) := by
  have hmem : ∀ u : (ZMod 7)ˣ, (u : ZMod 7) ^ 3 = 1 ∨ (u : ZMod 7) ^ 3 = -1 := by decide
  ext x
  rw [ZMod.mem_unitPowSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ hmem u, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨1, by decide⟩
  · exact ⟨-1, by decide⟩

private lemma unitPowSet_thirteen_three :
    ZMod.unitPowSet 13 3 = ({1, -1, 5, -5} : Set (ZMod 13)) := by
  have hmem : ∀ u : (ZMod 13)ˣ,
      (u : ZMod 13) ^ 3 = 1 ∨ (u : ZMod 13) ^ 3 = -1 ∨
        (u : ZMod 13) ^ 3 = 5 ∨ (u : ZMod 13) ^ 3 = -5 := by decide
  ext x
  rw [ZMod.mem_unitPowSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ hmem u, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨1, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨ZMod.unitOfCoprime 7 (by decide), by decide⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩

private lemma unitPowSet_nine_three : ZMod.unitPowSet 9 3 = ({1, -1} : Set (ZMod 9)) := by
  have hmem : ∀ u : (ZMod 9)ˣ, (u : ZMod 9) ^ 3 = 1 ∨ (u : ZMod 9) ^ 3 = -1 := by decide
  ext x
  rw [ZMod.mem_unitPowSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ hmem u, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨1, by decide⟩
  · exact ⟨-1, by decide⟩

private lemma natCard_isUnit_triple {p : ℕ} (hp : p.Prime) {x y z : ZMod p}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Nat.card {i : Fin ([x, y, z] : List (ZMod p)).length //
      IsUnit ([x, y, z] : List (ZMod p))[i]} = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hall : ∀ i : Fin ([x, y, z] : List (ZMod p)).length,
      IsUnit ([x, y, z] : List (ZMod p))[i] := fun i ↦ by
    fin_cases i
    · exact hx.isUnit
    · exact hy.isUnit
    · exact hz.isUnit
  simpa using Nat.card_congr (Equiv.subtypeUnivEquiv hall)

private lemma zmod7_signed_pair_of_eq {x y : ZMod 7}
    (h : x + y = x - y ∨ x + y = -x + y ∨ x + y = -x - y ∨
         x - y = -x + y ∨ x - y = -x - y ∨ -x + y = -x - y) :
    ([x, y] : List (ZMod 7)).HasWeightedConsecZeroSum ({1, -1} : Set (ZMod 7)) := by
  have h2u : IsUnit (2 : ZMod 7) := by decide
  have hz : ∀ t : ZMod 7, 2 * t = 0 → t = 0 := fun t ht ↦ h2u.mul_right_eq_zero.mp ht
  have hx0 : x = 0 →
      ([x, y] : List (ZMod 7)).HasWeightedConsecZeroSum ({1, -1} : Set (ZMod 7)) := fun hx ↦
    List.hasWeightedConsecZeroSum_of_zero_mem (R := ZMod 7) ⟨1, Or.inl rfl⟩ (by simp [hx])
  have hy0 : y = 0 →
      ([x, y] : List (ZMod 7)).HasWeightedConsecZeroSum ({1, -1} : Set (ZMod 7)) := fun hy ↦
    List.hasWeightedConsecZeroSum_of_zero_mem (R := ZMod 7) ⟨1, Or.inl rfl⟩ (by simp [hy])
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact hy0 (hz y (by linear_combination h1))
  · exact hx0 (hz x (by linear_combination h2))
  · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
    rw [List.isWeightedZeroSum_pair]
    exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by
      have hxy : x + y = 0 := hz (x + y) (by linear_combination h3)
      simpa [smul_eq_mul] using hxy⟩
  · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
    rw [List.isWeightedZeroSum_pair]
    exact ⟨1, Or.inl rfl, -1, Or.inr rfl, by
      have hxy : x - y = 0 := hz (x - y) (by linear_combination h4)
      simpa [smul_eq_mul, sub_eq_add_neg] using hxy⟩
  · exact hx0 (hz x (by linear_combination h5))
  · exact hy0 (hz y (by linear_combination h6))

private def signAbs7 (w : ZMod 7) : ZMod 7 :=
  if w.val ≤ 3 then w else -w

private lemma signAbs7_spec :
    ∀ w : ZMod 7, (w = signAbs7 w ∨ w = -signAbs7 w) ∧
      (w ≠ 0 → signAbs7 w ∈ ([1, 2, 3] : List (ZMod 7))) := by
  decide

private lemma zmod7_distinct_123_sum :
    ∀ a ∈ ([1, 2, 3] : List (ZMod 7)),
      ∀ b ∈ ([1, 2, 3] : List (ZMod 7)),
        ∀ c ∈ ([1, 2, 3] : List (ZMod 7)),
          a ≠ b → a ≠ c → b ≠ c →
            a + b - c = 0 ∨ a - b + c = 0 ∨ -a + b + c = 0 := by
  decide

private lemma sign_mem_pair_mul {a b : ZMod 7}
    (ha : a ∈ ({1, -1} : Set (ZMod 7))) (hb : b ∈ ({1, -1} : Set (ZMod 7))) :
    a * b ∈ ({1, -1} : Set (ZMod 7)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma signed_triple_exists_weights {x y z : ZMod 7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ([x, y, z] : List (ZMod 7)).HasWeightedZeroSumSubseq ({1, -1} : Set (ZMod 7)) := by
  have hx' := signAbs7_spec x
  have hy' := signAbs7_spec y
  have hz' := signAbs7_spec z
  set sx := signAbs7 x
  set sy := signAbs7 y
  set sz := signAbs7 z
  have hpair : ∀ u v s : ZMod 7, (u = s ∨ u = -s) → (v = s ∨ v = -s) →
      ([u, v] : List (ZMod 7)).IsWeightedZeroSum ({1, -1} : Set (ZMod 7)) := by
    intro u v s hu hv
    rw [List.isWeightedZeroSum_pair]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨1, Or.inl rfl, -1, Or.inr rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, -1, Or.inr rfl, by simp⟩
  by_cases hxy : sx = sy
  · refine ⟨[x, y], by simp, ?_, hpair x y sx hx'.1 (hxy ▸ hy'.1)⟩
    exact List.Sublist.cons_cons x (List.Sublist.cons_cons y (List.nil_sublist _))
  · by_cases hxz : sx = sz
    · refine ⟨[x, z], by simp, ?_, hpair x z sx hx'.1 (hxz ▸ hz'.1)⟩
      exact List.Sublist.cons_cons x (List.Sublist.cons y (List.Sublist.cons_cons z
        (List.nil_sublist _)))
    · by_cases hyz : sy = sz
      · refine ⟨[y, z], by simp, ?_, hpair y z sy hy'.1 (hyz ▸ hz'.1)⟩
        exact List.Sublist.cons x (List.Sublist.cons_cons y (List.Sublist.cons_cons z
          (List.nil_sublist _)))
      · have hsum := zmod7_distinct_123_sum sx (hx'.2 hx) sy (hy'.2 hy) sz (hz'.2 hz)
          hxy hxz hyz
        have hmul : ∀ u s : ZMod 7, u = s ∨ u = -s →
            ∃ δ ∈ ({1, -1} : Set (ZMod 7)), s = δ * u := by
          rintro u s (rfl | rfl)
          · exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
          · exact ⟨-1, Or.inr rfl, by ring⟩
        obtain ⟨δ₁, hδ₁, hsx⟩ := hmul x sx hx'.1
        obtain ⟨δ₂, hδ₂, hsy⟩ := hmul y sy hy'.1
        obtain ⟨δ₃, hδ₃, hsz⟩ := hmul z sz hz'.1
        refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum (by simp) ?_
        rw [List.isWeightedZeroSum_triple]
        rcases hsum with hsum | hsum | hsum
        · refine ⟨1 * δ₁, sign_mem_pair_mul (Or.inl rfl) hδ₁,
            1 * δ₂, sign_mem_pair_mul (Or.inl rfl) hδ₂,
            (-1) * δ₃, sign_mem_pair_mul (Or.inr rfl) hδ₃, ?_⟩
          simp only [smul_eq_mul]
          linear_combination hsum - hsx - hsy + hsz
        · refine ⟨1 * δ₁, sign_mem_pair_mul (Or.inl rfl) hδ₁,
            (-1) * δ₂, sign_mem_pair_mul (Or.inr rfl) hδ₂,
            1 * δ₃, sign_mem_pair_mul (Or.inl rfl) hδ₃, ?_⟩
          simp only [smul_eq_mul]
          linear_combination hsum - hsx + hsy - hsz
        · refine ⟨(-1) * δ₁, sign_mem_pair_mul (Or.inr rfl) hδ₁,
            1 * δ₂, sign_mem_pair_mul (Or.inl rfl) hδ₂,
            1 * δ₃, sign_mem_pair_mul (Or.inl rfl) hδ₃, ?_⟩
          simp only [smul_eq_mul]
          linear_combination hsum + hsx - hsy - hsz

end Helpers

/-- When `p` is a prime with `p % 3 ≠ 1`, every unit in `ZMod p` is a cube, so
`U(p)^3 = U(p)` and `C_{U(p)^3}(p) = 2`. -/
theorem unitPowSet_three_prime_ne_one_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 1) :
    ZMod.unitPowSet p 3 = ZMod.unitPowSet p 1 ∧
      Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) = 2 := by
  have hpow := unitPowSet_three_prime_eq_one hp hp3
  exact ⟨hpow, hpow ▸ weightedConsecZeroSum_unitPowSet_one_of_prime hp⟩

/-- When `p` is a prime with `p ≡ 1 [MOD 3]`, the cubic residue subgroup `(powMonoidHom 3).range`
has index `3` in `(ZMod p)ˣ`. -/
theorem unitPowSet_three_index_three_of_one_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 3 :=
  ZMod.index_powMonoidHom_three_of_prime hp hp3

/-- If `p` is a prime with `p ≡ 1 [MOD 3]` and `p ≠ 7, 13`, then any sequence in `ZMod p` having
at least three unit terms is a `U(p)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_prime_ne_seven_thirteen {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) (hp7 : p ≠ 7) (hp13 : p ≠ 13) {S : List (ZMod p)}
    (hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet p 3) :=
  ZMod.isWeightedZeroSum_unitPowSet_three_of_prime hp hp3 hp7 hp13 hunits

/-- Sharpness of `p ≠ 7, 13` for the three-unit prime cubic zero-sum lemma:
`U(7)^3 = {1, -1}`, `U(13)^3 = {1, -1, 5, -5}`, and `[1, 1, 1]` has three unit terms yet fails
to be `U(p)^3`-weighted zero-sum in both `ZMod 7` and `ZMod 13`. -/
theorem cubic_prime_three_units_sharpness :
    ZMod.unitPowSet 7 3 = ({1, -1} : Set (ZMod 7)) ∧
      ZMod.unitPowSet 13 3 = ({1, -1, 5, -5} : Set (ZMod 13)) ∧
      3 ≤ Nat.card {i : Fin ([1, 1, 1] : List (ZMod 7)).length //
        IsUnit ([1, 1, 1] : List (ZMod 7))[i]} ∧
      ¬ ([1, 1, 1] : List (ZMod 7)).IsWeightedZeroSum (ZMod.unitPowSet 7 3) ∧
      3 ≤ Nat.card {i : Fin ([1, 1, 1] : List (ZMod 13)).length //
        IsUnit ([1, 1, 1] : List (ZMod 13))[i]} ∧
      ¬ ([1, 1, 1] : List (ZMod 13)).IsWeightedZeroSum (ZMod.unitPowSet 13 3) := by
  have hsharp := ZMod.cubic_unitPowSet_prime_sharpness
  have h7_units :
      Nat.card {i : Fin ([1, 1, 1] : List (ZMod 7)).length //
        IsUnit ([1, 1, 1] : List (ZMod 7))[i]} = 3 :=
    natCard_isUnit_triple (by decide)
      (by decide : (1 : ZMod 7) ≠ 0) (by decide) (by decide)
  have h13_units :
      Nat.card {i : Fin ([1, 1, 1] : List (ZMod 13)).length //
        IsUnit ([1, 1, 1] : List (ZMod 13))[i]} = 3 :=
    natCard_isUnit_triple (by decide)
      (by decide : (1 : ZMod 13) ≠ 0) (by decide) (by decide)
  exact ⟨unitPowSet_seven_three, unitPowSet_thirteen_three,
    h7_units.ge, hsharp.1, h13_units.ge, hsharp.2⟩

/-- For every prime `p ≡ 1 [MOD 3]`, `3 ≤ D_{U(p)^3}(p)`. -/
theorem le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    3 ≤ Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  set G : Subgroup (ZMod p)ˣ := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hidx : G.index = 3 := ZMod.index_powMonoidHom_three_of_prime hp hp3
  have hcard : Nat.card ((ZMod p)ˣ ⧸ G) = 3 := hidx
  have hfin : Finite ((ZMod p)ˣ ⧸ G) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial ((ZMod p)ˣ ⧸ G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq⟩ := exists_ne (QuotientGroup.mk (s := G) 1)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu : u ∉ G := fun h ↦ hq (QuotientGroup.eq.mpr (by simpa using G.inv_mem h))
  suffices hnot :
      ¬ ([-1, (u : ZMod p)] : List (ZMod p)).HasWeightedZeroSumSubseq (ZMod.unitPowSet p 3) by
    have hlt : 2 < Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) :=
      (Module.lt_weightedDavenport_iff (ZMod.unitPowSet_nonempty p 3)).mpr ⟨_, by simp, hnot⟩
    omega
  rintro ⟨T, hTne, hTsub, hTwzs⟩
  cases hTsub with
  | cons _ hTsub' =>
    rcases List.sublist_singleton.mp hTsub' with rfl | rfl
    · exact hTne rfl
    · simp only [List.isWeightedZeroSum_singleton, smul_eq_mul] at hTwzs
      rcases hTwzs with ⟨a, ha, hzero⟩
      exact ZMod.zero_notMem_unitPowSet ((Units.mul_left_eq_zero u).mp hzero ▸ ha)
  | cons_cons _ hTsub' =>
    rcases List.sublist_singleton.mp hTsub' with rfl | rfl
    · simp only [List.isWeightedZeroSum_singleton, smul_eq_mul, mul_neg_one,
        neg_eq_zero] at hTwzs
      rcases hTwzs with ⟨a, ha, rfl⟩
      exact ZMod.zero_notMem_unitPowSet ha
    · simp only [List.isWeightedZeroSum_pair, smul_eq_mul] at hTwzs
      rcases hTwzs with ⟨a, ha, b, hb, hsum⟩
      rcases ZMod.mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
      rcases ZMod.mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
      have heq : (ub : ZMod p) ^ 3 * (u : ZMod p) = (ua : ZMod p) ^ 3 := by
        linear_combination hsum
      have hu_eq : u = (ua * ub⁻¹) ^ 3 := by
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
          mul_pow, inv_pow]
        rw [← heq]
        field_simp [ub.ne_zero]
      exact hu ⟨ua * ub⁻¹, hu_eq.symm⟩

/-- For every prime `p ≡ 1 [MOD 3]` with `p ≠ 7`, `D_{U(p)^3}(p) = C_{U(p)^3}(p) = 3`. -/
theorem weightedDavenport_and_consec_unitPowSet_three_of_ne_seven {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) (hp7 : p ≠ 7) :
    Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) = 3 ∧
      Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hD_ge : 3 ≤ Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) :=
    le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one hp hp3
  have hDC :
      Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) ≤
        Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) :=
    Module.weightedDavenport_le_weightedConsecZeroSum (ZMod p) (ZMod p)
      (ZMod.unitPowSet_nonempty p 3)
  have hC_le : Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) ≤ 3 := by
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty p 3)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hS
    by_cases hx : x = 0
    · subst hx
      exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 3) (by simp)
    · by_cases hy : y = 0
      · subst hy
        exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 3) (by simp)
      · by_cases hz : z = 0
        · subst hz
          exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 3) (by simp)
        · by_cases hp13 : p = 13
          · subst hp13
            let ux : (ZMod 13)ˣ := Units.mk0 x hx
            rw [← List.hasWeightedConsecZeroSum_map_mul_unit_iff ux⁻¹]
            simp only [List.map_cons, List.map_nil]
            have hux : ((ux⁻¹ : (ZMod 13)ˣ) : ZMod 13) * x = 1 := by
              simp [ux, inv_mul_cancel₀ hx]
            set y' : ZMod 13 := ((ux⁻¹ : (ZMod 13)ˣ) : ZMod 13) * y
            set z' : ZMod 13 := ((ux⁻¹ : (ZMod 13)ˣ) : ZMod 13) * z
            have hy' : y' ≠ 0 := mul_ne_zero (ux⁻¹).ne_zero hy
            have hz' : z' ≠ 0 := mul_ne_zero (ux⁻¹).ne_zero hz
            rw [hux]
            let G : Subgroup (ZMod 13)ˣ :=
              (powMonoidHom 3 : (ZMod 13)ˣ →* (ZMod 13)ˣ).range
            have hidx : G.index = 3 := ZMod.index_powMonoidHom_three_of_prime hp hp3
            let uy' : (ZMod 13)ˣ := Units.mk0 y' hy'
            by_cases huy' : uy' ∈ G
            · refine ⟨[1, y'], by simp, ⟨[], [z'], rfl⟩, ?_⟩
              rw [List.isWeightedZeroSum_pair]
              refine ⟨y', ZMod.coe_mem_unitPowSet_iff.mpr huy', -1,
                ZMod.neg_one_mem_unitPowSet_of_odd (by decide), ?_⟩
              simp only [smul_eq_mul]
              ring
            · have h4 : Nat.card (ZMod 13) ≠ 4 := by rw [Nat.card_zmod]; decide
              have h7 : Nat.card (ZMod 13) ≠ 7 := by rw [Nat.card_zmod]; decide
              obtain ⟨g₁, hg₁, g₂, hg₂, hsum_y'⟩ :=
                Field.coset_subset_add_of_index_eq_three hidx h4 h7 huy'
              have hy'_notG : ∀ g ∈ G, (g : ZMod 13) ≠ y' := fun g hg hgy ↦
                huy' ((Units.ext hgy : g = uy') ▸ hg)
              obtain ⟨a, ha, b, hb, hsum_z'⟩ :=
                Field.exists_add_mul_eq_of_index_eq_three hidx h4 h7
                  ⟨g₁, hg₁, g₂, hg₂, hsum_y'⟩ hy' hy'_notG (neg_ne_zero.mpr hz')
              refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
              rw [List.isWeightedZeroSum_triple]
              refine ⟨(a : ZMod 13), ZMod.coe_mem_unitPowSet_iff.mpr ha,
                (b : ZMod 13), ZMod.coe_mem_unitPowSet_iff.mpr hb,
                1, ZMod.one_mem_unitPowSet 13 3, ?_⟩
              have huy'_val : (uy' : ZMod 13) = y' := rfl
              rw [huy'_val] at hsum_z'
              dsimp only [y', z'] at hsum_z'
              simp only [smul_eq_mul, mul_one]
              linear_combination hsum_z'
          · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
            exact isWeightedZeroSum_unitPowSet_three_prime_ne_seven_thirteen hp hp3 hp7 hp13
              (natCard_isUnit_triple hp hx hy hz).ge
  exact ⟨by omega, by omega⟩

/-- For `p = 7`, `D_{U(7)^3}(7) = 3` and `C_{U(7)^3}(7) = 4`. -/
theorem weightedDavenport_and_consec_unitPowSet_three_seven :
    Module.weightedDavenport (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) = 3 ∧
      Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) = 4 := by
  have hU7 := unitPowSet_seven_three
  have hD_ge : 3 ≤ Module.weightedDavenport (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) :=
    le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one (by decide) (by decide)
  have hD_le : Module.weightedDavenport (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) ≤ 3 := by
    rw [hU7, Module.weightedDavenport_le_iff ⟨1, Or.inl rfl⟩]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hS
    by_cases hx : x = 0
    · exact List.hasWeightedZeroSumSubseq_of_zero_mem ⟨1, Or.inl rfl⟩ (by simp [hx])
    · by_cases hy : y = 0
      · exact List.hasWeightedZeroSumSubseq_of_zero_mem ⟨1, Or.inl rfl⟩ (by simp [hy])
      · by_cases hz : z = 0
        · exact List.hasWeightedZeroSumSubseq_of_zero_mem ⟨1, Or.inl rfl⟩ (by simp [hz])
        · exact signed_triple_exists_weights hx hy hz
  have hC_ge : 4 ≤ Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) := by
    have hwit := ZMod.seven_signed_weightedConsecZeroSum_witnesses.1
    rw [← hU7] at hwit
    have hlt : 3 < Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) :=
      (Module.lt_weightedConsecZeroSum_iff (ZMod.unitPowSet_nonempty 7 3)).mpr
        ⟨[1, 3, 1], by simp, hwit⟩
    omega
  have hC_le : Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) ≤ 4 := by
    rw [hU7, Module.weightedConsecZeroSum_le_iff ⟨1, Or.inl rfl⟩]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    obtain ⟨x, y, z, w, rfl⟩ := List.length_eq_four.mp hS
    let f : Fin 8 → ZMod 7 :=
      ![x + y, x - y, -x + y, -x - y, z + w, z - w, -z + w, -z - w]
    have hcard : Fintype.card (ZMod 7) < Fintype.card (Fin 8) := by decide
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    suffices hord : ∀ i j : Fin 8, i.1 < j.1 → f i = f j →
        ([x, y, z, w] : List (ZMod 7)).HasWeightedConsecZeroSum ({1, -1} : Set (ZMod 7)) by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hord i j hlt hfeq
      · exact hord j i hgt hfeq.symm
    intro i j hlt hfeq
    by_cases hj4 : j.1 < 4
    · obtain ⟨i', hi'⟩ : ∃ i' : Fin 4, i'.castAdd 4 = i := ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
      obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, j'.castAdd 4 = j := ⟨⟨j.1, hj4⟩, Fin.ext rfl⟩
      rw [← hi', ← hj'] at hlt hfeq
      have hij' : i'.1 < j'.1 := by simpa [Fin.val_castAdd] using hlt
      have hp :
          x + y = x - y ∨ x + y = -x + y ∨ x + y = -x - y ∨
            x - y = -x + y ∨ x - y = -x - y ∨ -x + y = -x - y := by
        fin_cases i' <;> fin_cases j' <;>
          first | omega | (dsimp [f] at hfeq; tauto)
      exact (zmod7_signed_pair_of_eq hp).mono ⟨[], [z, w], rfl⟩
    · by_cases hi4 : 4 ≤ i.1
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin 4, Fin.natAdd 4 i' = i :=
          ⟨⟨i.1 - 4, by omega⟩, Fin.ext (by simp; omega)⟩
        obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, Fin.natAdd 4 j' = j :=
          ⟨⟨j.1 - 4, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [← hi', ← hj'] at hlt hfeq
        have hij' : i'.1 < j'.1 := by
          simp only [Fin.val_natAdd] at hlt
          omega
        have hp :
            z + w = z - w ∨ z + w = -z + w ∨ z + w = -z - w ∨
              z - w = -z + w ∨ z - w = -z - w ∨ -z + w = -z - w := by
          fin_cases i' <;> fin_cases j' <;>
            first | omega | (dsimp [f] at hfeq; tauto)
        exact (zmod7_signed_pair_of_eq hp).mono ⟨[x, y], [], rfl⟩
      · have hi_form : ∀ k : Fin 4, ∃ a ∈ ({1, -1} : Set (ZMod 7)),
            ∃ b ∈ ({1, -1} : Set (ZMod 7)), f (k.castAdd 4) = a * x + b * y := fun k ↦ by
          fin_cases k
          · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [f]⟩
          · exact ⟨1, Or.inl rfl, -1, Or.inr rfl, by simp [f, sub_eq_add_neg]⟩
          · exact ⟨-1, Or.inr rfl, 1, Or.inl rfl, by simp [f]⟩
          · exact ⟨-1, Or.inr rfl, -1, Or.inr rfl, by simp [f, sub_eq_add_neg]⟩
        have hj_form : ∀ k : Fin 4, ∃ c ∈ ({1, -1} : Set (ZMod 7)),
            ∃ d ∈ ({1, -1} : Set (ZMod 7)), f (Fin.natAdd 4 k) = c * z + d * w := fun k ↦ by
          fin_cases k
          · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [f]⟩
          · exact ⟨1, Or.inl rfl, -1, Or.inr rfl, by simp [f, sub_eq_add_neg]⟩
          · exact ⟨-1, Or.inr rfl, 1, Or.inl rfl, by simp [f]⟩
          · exact ⟨-1, Or.inr rfl, -1, Or.inr rfl, by simp [f, sub_eq_add_neg]⟩
        obtain ⟨i', hi'⟩ : ∃ i' : Fin 4, i'.castAdd 4 = i := ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
        obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, Fin.natAdd 4 j' = j :=
          ⟨⟨j.1 - 4, by omega⟩, Fin.ext (by simp; omega)⟩
        obtain ⟨a, ha, b, hb, hfi⟩ := hi_form i'
        obtain ⟨c, hc, d, hd, hfj⟩ := hj_form j'
        rw [hi'] at hfi
        rw [hj'] at hfj
        have hc_neg : -c ∈ ({1, -1} : Set (ZMod 7)) := by
          rcases hc with rfl | rfl <;> simp
        have hd_neg : -d ∈ ({1, -1} : Set (ZMod 7)) := by
          rcases hd with rfl | rfl <;> simp
        refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
          ⟨![a, b, -c, -d], fun k ↦ ?_, ?_⟩
        · fin_cases k <;> assumption
        · change (∑ k : Fin 4, ![a, b, -c, -d] k • ([x, y, z, w] : List (ZMod 7))[k]) = 0
          simp [Fin.sum_univ_four]
          linear_combination hfeq - hfi + hfj
  exact ⟨le_antisymm hD_le hD_ge, le_antisymm hC_le hC_ge⟩

/-! ### 3. Composite Lower Bounds, Squarefree Evaluation, and General Bounds -/

section CompositeHelpers

private lemma weightedConsecZeroSum_unitPowSet_three_seven_pow_ge (r : ℕ) :
    4 ^ r ≤
      Module.weightedConsecZeroSum (ZMod (7 ^ r)) (ZMod (7 ^ r)) (ZMod.unitPowSet (7 ^ r) 3) := by
  induction r with
  | zero =>
    have : NeZero (7 ^ 0) := ⟨by decide⟩
    rw [pow_zero]
    exact Module.one_le_weightedConsecZeroSum (ZMod 1) (ZMod 1) (ZMod.unitPowSet_nonempty 1 3)
  | succ r ih =>
    have : NeZero 7 := ⟨by decide⟩
    have : NeZero (7 ^ r) := ⟨pow_ne_zero r (by decide)⟩
    have h7 := weightedDavenport_and_consec_unitPowSet_three_seven.2
    have hmul := ZMod.weightedConsecZeroSum_unitPowSet_mul_ge 7 (7 ^ r) 3
    rw [← pow_succ'] at hmul
    calc
      4 ^ (r + 1) = 4 * 4 ^ r := by rw [pow_succ']
      _ ≤ Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) *
            Module.weightedConsecZeroSum (ZMod (7 ^ r)) (ZMod (7 ^ r))
              (ZMod.unitPowSet (7 ^ r) 3) := by
          rw [h7]
          exact Nat.mul_le_mul_left 4 ih
      _ ≤ Module.weightedConsecZeroSum (ZMod (7 ^ (r + 1))) (ZMod (7 ^ (r + 1)))
            (ZMod.unitPowSet (7 ^ (r + 1)) 3) := hmul

private lemma weightedConsecZeroSum_unitPowSet_three_ge_of_not_seven_dvd :
    ∀ n : ℕ, ¬ 7 ∣ n →
      2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart ≤
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) := by
  intro n h7
  have hn : n ≠ 0 := fun h0 ↦ h7 (h0 ▸ dvd_zero 7)
  induction hlen : Ω n generalizing n with
  | zero =>
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hlen).resolve_left hn
    subst hn1
    have : NeZero 1 := ⟨one_ne_zero⟩
    simp only [Nat.nonOneModThreePart_one, Nat.oneModThreePart_one,
      ArithmeticFunction.cardFactors_one, pow_zero, mul_one]
    exact Module.one_le_weightedConsecZeroSum (ZMod 1) (ZMod 1) (ZMod.unitPowSet_nonempty 1 3)
  | succ k ih =>
    have h1lt : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hn'0 : n / p ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
    have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have h7n' : ¬ 7 ∣ n / p := fun h ↦ h7 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
    have hp7 : p ≠ 7 := fun h ↦ h7 (h ▸ hdvd)
    have hΩ : Ω n = 1 + Ω (n / p) := by
      conv_lhs => rw [← hmul_eq]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hn'0,
        ArithmeticFunction.cardFactors_apply_prime hp]
    have hmk : Ω (n / p) = k := by omega
    have hih := ih (n / p) h7n' hn'0 hmk
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (n / p) := ⟨hn'0⟩
    have hmul := ZMod.weightedConsecZeroSum_unitPowSet_mul_ge p (n / p) 3
    rw [hmul_eq] at hmul
    by_cases hp3 : p % 3 = 1
    · obtain ⟨h1, h2⟩ := Nat.cardFactors_oneModThreePart_div_prime hn hp hdvd hp3
      have hp_div : 0 < Ω n.oneModThreePart := by
        by_contra h0
        have heq0 : Ω n.oneModThreePart = 0 := by omega
        have h1eq : n.oneModThreePart = 1 :=
          (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp heq0).resolve_left
            (Nat.oneModThreePart_ne_zero n)
        have hpd : p ∣ n.oneModThreePart :=
          (Nat.prime_dvd_oneModThreePart_iff hn hp).mpr ⟨hdvd, hp3⟩
        rw [h1eq, Nat.dvd_one] at hpd
        exact hp.ne_one hpd
      have hCp := (weightedDavenport_and_consec_unitPowSet_three_of_ne_seven hp hp3 hp7).2
      calc
        2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart
            = 2 ^ Ω (n / p).nonOneModThreePart * 3 ^ (Ω (n / p).oneModThreePart + 1) := by
              rw [h2, h1, Nat.sub_add_cancel hp_div]
        _ = 3 * (2 ^ Ω (n / p).nonOneModThreePart * 3 ^ Ω (n / p).oneModThreePart) := by
              rw [pow_succ']; ring
        _ ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) *
              Module.weightedConsecZeroSum (ZMod (n / p)) (ZMod (n / p))
                (ZMod.unitPowSet (n / p) 3) := by
              rw [hCp]
              exact Nat.mul_le_mul_left 3 hih
        _ ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) := hmul
    · obtain ⟨h1, h2⟩ := Nat.cardFactors_nonOneModThreePart_div_prime hn hp hdvd hp3
      have hp_div : 0 < Ω n.nonOneModThreePart := by
        by_contra h0
        have heq0 : Ω n.nonOneModThreePart = 0 := by omega
        have h1eq : n.nonOneModThreePart = 1 :=
          (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp heq0).resolve_left
            (Nat.nonOneModThreePart_ne_zero n)
        have hpd : p ∣ n.nonOneModThreePart :=
          (Nat.prime_dvd_nonOneModThreePart_iff hn hp).mpr ⟨hdvd, hp3⟩
        rw [h1eq, Nat.dvd_one] at hpd
        exact hp.ne_one hpd
      have hCp := (unitPowSet_three_prime_ne_one_mod_three hp hp3).2
      calc
        2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart
            = 2 ^ (Ω (n / p).nonOneModThreePart + 1) * 3 ^ Ω (n / p).oneModThreePart := by
              rw [h1, h2, Nat.sub_add_cancel hp_div]
        _ = 2 * (2 ^ Ω (n / p).nonOneModThreePart * 3 ^ Ω (n / p).oneModThreePart) := by
              rw [pow_succ']; ring
        _ ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 3) *
              Module.weightedConsecZeroSum (ZMod (n / p)) (ZMod (n / p))
                (ZMod.unitPowSet (n / p) 3) := by
              rw [hCp]
              exact Nat.mul_le_mul_left 2 hih
        _ ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) := hmul

private lemma hasWeightedConsecZeroSum_unitPowSet_three_of_countP_lt {n p d q : ℕ}
    (hn : n ≠ 0) (hp : p ∣ n) (hd : 0 < d) {S : List (ZMod n)}
    (hlen : S.length = d * q) (hcnt : S.countP (fun x ↦ decide (¬ p ∣ x.val)) < d)
    (ih : ∀ T' : List (ZMod (n / p)), T'.length = q →
      T'.HasWeightedConsecZeroSum (ZMod.unitPowSet (n / p) 3)) :
    S.HasWeightedConsecZeroSum (ZMod.unitPowSet n 3) := by
  obtain ⟨T, hTlen, hTinf, hTnot⟩ :=
    List.exists_infix_forall_not_of_countP_lt (fun x : ZMod n ↦ ¬ p ∣ x.val) hd hlen hcnt
  have hTdiv : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hTnot x hx)
  have hT' := ih (T.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))) (by simp [hTlen])
  exact (ZMod.hasWeightedConsecZeroSum_unitPowSet_of_dvd_val hn hp hTdiv hT').mono hTinf

private lemma exists_prime_dvd_oneModThreePart {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) (hp3 : p % 3 = 1) : 0 < Ω n.oneModThreePart := by
  by_contra h0
  have heq0 : Ω n.oneModThreePart = 0 := by omega
  have h1eq : n.oneModThreePart = 1 :=
    (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp heq0).resolve_left
      (Nat.oneModThreePart_ne_zero n)
  have hpd : p ∣ n.oneModThreePart :=
    (Nat.prime_dvd_oneModThreePart_iff hn hp).mpr ⟨hdvd, hp3⟩
  rw [h1eq, Nat.dvd_one] at hpd
  exact hp.ne_one hpd

private lemma exists_prime_dvd_nonOneModThreePart {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) (hp3 : p % 3 ≠ 1) : 0 < Ω n.nonOneModThreePart := by
  by_contra h0
  have heq0 : Ω n.nonOneModThreePart = 0 := by omega
  have h1eq : n.nonOneModThreePart = 1 :=
    (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp heq0).resolve_left
      (Nat.nonOneModThreePart_ne_zero n)
  have hpd : p ∣ n.nonOneModThreePart :=
    (Nat.prime_dvd_nonOneModThreePart_iff hn hp).mpr ⟨hdvd, hp3⟩
  rw [h1eq, Nat.dvd_one] at hpd
  exact hp.ne_one hpd

end CompositeHelpers

/-- If `m = 7 ^ r * n` with `¬ 7 ∣ n`, then
`2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart * 4 ^ r ≤ C_{U(m)^3}(m)`. -/
theorem weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul {m n : ℕ} (r : ℕ)
    (h7 : ¬ 7 ∣ n) (hm : m = 7 ^ r * n) :
    2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart * 4 ^ r ≤
      Module.weightedConsecZeroSum (ZMod m) (ZMod m) (ZMod.unitPowSet m 3) := by
  have hn : n ≠ 0 := fun h0 ↦ h7 (h0 ▸ dvd_zero 7)
  have : NeZero (7 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have : NeZero n := ⟨hn⟩
  have h7r := weightedConsecZeroSum_unitPowSet_three_seven_pow_ge r
  have hn_ge := weightedConsecZeroSum_unitPowSet_three_ge_of_not_seven_dvd n h7
  have hmul := ZMod.weightedConsecZeroSum_unitPowSet_mul_ge (7 ^ r) n 3
  subst hm
  calc
    2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart * 4 ^ r
        = 4 ^ r * (2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart) := by ring
    _ ≤ Module.weightedConsecZeroSum (ZMod (7 ^ r)) (ZMod (7 ^ r)) (ZMod.unitPowSet (7 ^ r) 3) *
          Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) :=
        Nat.mul_le_mul h7r hn_ge
    _ ≤ Module.weightedConsecZeroSum (ZMod (7 ^ r * n)) (ZMod (7 ^ r * n))
          (ZMod.unitPowSet (7 ^ r * n) 3) := hmul

/-- If `n` is squarefree and not divisible by `2`, `7`, or `13`, then
`C_{U(n)^3}(n) ≤ 2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart`. -/
theorem weightedConsecZeroSum_unitPowSet_three_le_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (h2 : ¬ 2 ∣ n) (h7 : ¬ 7 ∣ n) (h13 : ¬ 13 ∣ n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) ≤
      2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart := by
  have : NeZero n := ⟨hsq.ne_zero⟩
  suffices hmain : ∀ m : ℕ, ∀ n : ℕ, Ω n = m → Squarefree n → ¬ 2 ∣ n → ¬ 7 ∣ n → ¬ 13 ∣ n →
      ∀ S : List (ZMod n),
        S.length = 2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart →
        S.HasWeightedConsecZeroSum (ZMod.unitPowSet n 3) by
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 3)]
    exact ⟨by positivity, fun S hS ↦ hmain (Ω n) n rfl hsq h2 h7 h13 S hS⟩
  intro m
  induction m with
  | zero =>
    intro n hm hsq _ _ _ S hS
    have hn : n ≠ 0 := hsq.ne_zero
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hm).resolve_left hn
    subst hn1
    have hcard : Nat.card (ZMod 1) ≤ S.length := by
      rw [Nat.card_zmod, hS]
      simp
    exact List.hasWeightedConsecZeroSum_of_card_le (ZMod.unitPowSet_nonempty 1 3) hcard
  | succ m ih =>
    intro n hm hsq h2 h7 h13 S hS
    have hn : n ≠ 0 := hsq.ne_zero
    by_cases hcase1 : ∀ p ∈ n.primeFactors,
        (p % 3 = 1 → 3 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))) ∧
        (p % 3 ≠ 1 → 2 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val)))
    · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; positivity)
      refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne ?_
      rw [ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors hn 3]
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hp2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp_dvd)
      have hp7 : p ≠ 7 := fun h ↦ h7 (h ▸ hp_dvd)
      have hp13 : p ≠ 13 := fun h ↦ h13 (h ▸ hp_dvd)
      have hfac1 : n.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hsq hp hp_dvd
      by_cases hp3 : p % 3 = 1
      · have hcnt := ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd hp_mem
          ((hcase1 p hp_mem).1 hp3)
        exact ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow_ne_seven_thirteen hp hp3 hp7 hp13
          (n.factorization p) hcnt
      · have hcnt := ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd hp_mem
          ((hcase1 p hp_mem).2 hp3)
        have hpow_eq :
            ZMod.unitPowSet (p ^ n.factorization p) 3 =
              ZMod.unitPowSet (p ^ n.factorization p) 1 := by
          by_cases hp_eq3 : p = 3
          · rw [hfac1, pow_one, hp_eq3]
            exact unitPowSet_three_prime_eq_one Nat.prime_three (by decide)
          · exact ZMod.unitPowSet_three_eq_one_of_prime_pow hp hp3 hp_eq3
        rw [hpow_eq]
        exact ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow hp hp2 (n.factorization p) hcnt
    · push Not at hcase1
      rcases hcase1 with ⟨p, hp_mem, hbad⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hn'0 : n / p ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd⟩
      have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
      have hΩ' : Ω (n / p) = m := by
        have hΩ : Ω n = 1 + Ω (n / p) := by
          conv_lhs => rw [← hmul_eq]
          rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hn'0,
            ArithmeticFunction.cardFactors_apply_prime hp]
        omega
      have hsq' : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have h2' : ¬ 2 ∣ n / p := fun h ↦ h2 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      have h7' : ¬ 7 ∣ n / p := fun h ↦ h7 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      have h13' : ¬ 13 ∣ n / p := fun h ↦ h13 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      by_cases hp3 : p % 3 = 1
      · have hlt : S.countP (fun x ↦ decide (¬ p ∣ x.val)) < 3 := by
          by_contra hge
          exact (hbad (fun _ ↦ by omega)).1 hp3
        obtain ⟨h1, h2_eq⟩ := Nat.cardFactors_oneModThreePart_div_prime hn hp hp_dvd hp3
        have hpos := exists_prime_dvd_oneModThreePart hn hp hp_dvd hp3
        have hlen :
            S.length =
              3 * (2 ^ Ω (n / p).nonOneModThreePart * 3 ^ Ω (n / p).oneModThreePart) := by
          rw [hS, ← h2_eq, h1]
          have hpow : 3 ^ Ω n.oneModThreePart = 3 * 3 ^ (Ω n.oneModThreePart - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow]
          ring
        exact hasWeightedConsecZeroSum_unitPowSet_three_of_countP_lt hn hp_dvd (by omega) hlen hlt
          (ih (n / p) hΩ' hsq' h2' h7' h13')
      · have hlt : S.countP (fun x ↦ decide (¬ p ∣ x.val)) < 2 :=
          (hbad (fun h ↦ (hp3 h).elim)).2
        obtain ⟨h1, h2_eq⟩ := Nat.cardFactors_nonOneModThreePart_div_prime hn hp hp_dvd hp3
        have hpos := exists_prime_dvd_nonOneModThreePart hn hp hp_dvd hp3
        have hlen :
            S.length =
              2 * (2 ^ Ω (n / p).nonOneModThreePart * 3 ^ Ω (n / p).oneModThreePart) := by
          rw [hS, ← h1, h2_eq]
          have hpow : 2 ^ Ω n.nonOneModThreePart = 2 * 2 ^ (Ω n.nonOneModThreePart - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow]
          ring
        exact hasWeightedConsecZeroSum_unitPowSet_three_of_countP_lt hn hp_dvd (by omega) hlen hlt
          (ih (n / p) hΩ' hsq' h2' h7' h13')

/-- If `n` is squarefree and not divisible by `2`, `7`, or `13`, then
`C_{U(n)^3}(n) = 2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart`. -/
theorem weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (h2 : ¬ 2 ∣ n) (h7 : ¬ 7 ∣ n) (h13 : ¬ 13 ∣ n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) =
      2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart := by
  have hle := weightedConsecZeroSum_unitPowSet_three_le_of_squarefree hsq h2 h7 h13
  have hge := weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul (m := n) (n := n) 0 h7
    (by simp)
  simp only [pow_zero, mul_one] at hge
  exact le_antisymm hle hge

private lemma modThree_parts_prime {p : ℕ} (hp : p.Prime) :
    Ω p = 1 ∧
      (p % 3 = 1 → p.oneModThreePart = p ∧ p.nonOneModThreePart = 1) ∧
      (p % 3 ≠ 1 → p.oneModThreePart = 1 ∧ p.nonOneModThreePart = p) :=
  ⟨ArithmeticFunction.cardFactors_apply_prime hp,
   fun h ↦ ⟨Nat.oneModThreePart_prime_of_modEq hp h, Nat.nonOneModThreePart_prime_of_modEq hp h⟩,
   fun h ↦ ⟨Nat.oneModThreePart_prime_of_ne hp h, Nat.nonOneModThreePart_prime_of_ne hp h⟩⟩

/-- Sharpness of `¬ 7 ∣ n` for the squarefree cubic consecutive constant: both `n = 7` and the
composite squarefree multiple `n = 35 = 7 * 5` satisfy all remaining hypotheses yet exceed
`2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart`. -/
theorem cubic_squarefree_seven_dvd_sharpness :
    (Squarefree 7 ∧ ¬ 2 ∣ 7 ∧ ¬ 13 ∣ 7 ∧ 7 ∣ 7 ∧
      2 ^ Ω (7 : ℕ).nonOneModThreePart * 3 ^ Ω (7 : ℕ).oneModThreePart = 3 ∧
      Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (ZMod.unitPowSet 7 3) = 4) ∧
    (Squarefree 35 ∧ ¬ 2 ∣ 35 ∧ ¬ 13 ∣ 35 ∧ 7 ∣ 35 ∧
      2 ^ Ω (35 : ℕ).nonOneModThreePart * 3 ^ Ω (35 : ℕ).oneModThreePart = 6 ∧
      8 ≤ Module.weightedConsecZeroSum (ZMod 35) (ZMod 35) (ZMod.unitPowSet 35 3)) := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have h5_parts := (modThree_parts_prime hp5).2.2 (by decide)
  have h7_parts := (modThree_parts_prime hp7).2.1 (by decide)
  have hsq7 : Squarefree 7 := hp7.squarefree
  have hsq35 : Squarefree 35 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, hp5.squarefree, hp7.squarefree⟩
  have h35_one : (35 : ℕ).oneModThreePart = 7 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.oneModThreePart_mul (by decide) (by decide),
      h5_parts.1, h7_parts.1, one_mul]
  have h35_non : (35 : ℕ).nonOneModThreePart = 5 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.nonOneModThreePart_mul (by decide) (by decide),
      h5_parts.2, h7_parts.2, mul_one]
  have h35_ge : 8 ≤ Module.weightedConsecZeroSum (ZMod 35) (ZMod 35) (ZMod.unitPowSet 35 3) := by
    have h := weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul (m := 35) (n := 5) 1
      (by decide) (by norm_num)
    rwa [h5_parts.1, h5_parts.2, ArithmeticFunction.cardFactors_one,
      ArithmeticFunction.cardFactors_apply_prime hp5] at h
  refine ⟨⟨hsq7, by decide, by decide, by decide, ?_,
    weightedDavenport_and_consec_unitPowSet_three_seven.2⟩,
    ⟨hsq35, by decide, by decide, by decide, ?_, h35_ge⟩⟩
  · rw [h7_parts.1, h7_parts.2, ArithmeticFunction.cardFactors_one,
      ArithmeticFunction.cardFactors_apply_prime hp7]
    norm_num
  · rw [h35_one, h35_non, ArithmeticFunction.cardFactors_apply_prime hp7,
      ArithmeticFunction.cardFactors_apply_prime hp5]
    norm_num

/-- If `p` is prime with `13 ≤ p` and `p ≡ 1 [MOD 3]`, then any sequence in `ZMod (p ^ r)` having
at least four unit terms is a `U(p ^ r)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_primePow_ge_thirteen {p : ℕ} (hp : p.Prime)
    (hp13 : 13 ≤ p) (hp3 : p % 3 = 1) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 4 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 3) :=
  ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow hp hp13 hp3 r hunits

/-- For any prime `p ≡ 2 [MOD 3]` and any `r : ℕ`, `U(p ^ r)^3 = U(p ^ r)`. -/
theorem unitPowSet_three_eq_one_of_two_mod_three_primePow {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 2) (r : ℕ) :
    ZMod.unitPowSet (p ^ r) 3 = ZMod.unitPowSet (p ^ r) 1 :=
  ZMod.unitPowSet_three_eq_one_of_prime_pow hp (by omega) (fun h ↦ by omega)

/-- For any odd prime `p ≠ 3, 7` and any `r : ℕ`, if `S` in `ZMod (p ^ r)` has at least four
unit terms, then `S` is a `U(p ^ r)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_primePow_ne_three_seven {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 4 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 3) :=
  ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow_ne_three_seven hp hp2 hp3 hp7 r hunits

/-- Sharpness of `p ≠ 2, 3, 7` for the four-unit prime-power cubic zero-sum lemma:
`U(7)^3 = {1, -1}`, `U(9)^3 = {1, -1}`, the reduction of `U(2 ^ r)^3` modulo `2` is `{1}`,
and `[1, 1, 1, 1, 1]` fails to be `U(n)^3`-weighted zero-sum for `n = 7`, `n = 9`, and
`n = 2 ^ r` (`1 ≤ r`). -/
theorem cubic_four_units_sharpness :
    ZMod.unitPowSet 7 3 = ({1, -1} : Set (ZMod 7)) ∧
      ZMod.unitPowSet 9 3 = ({1, -1} : Set (ZMod 9)) ∧
      ¬ ([1, 1, 1, 1, 1] : List (ZMod 7)).IsWeightedZeroSum (ZMod.unitPowSet 7 3) ∧
      ¬ ([1, 1, 1, 1, 1] : List (ZMod 9)).IsWeightedZeroSum (ZMod.unitPowSet 9 3) ∧
      ∀ (r : ℕ) (hr : 1 ≤ r),
        ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt hr)) (ZMod 2) '' ZMod.unitPowSet (2 ^ r) 3 =
          {(1 : ZMod 2)} ∧
        ¬ ([1, 1, 1, 1, 1] : List (ZMod (2 ^ r))).IsWeightedZeroSum
          (ZMod.unitPowSet (2 ^ r) 3) := by
  have hsharp := ZMod.cubic_unitPowSet_four_units_sharpness
  refine ⟨unitPowSet_seven_three, unitPowSet_nine_three, hsharp.1, hsharp.2.1, fun r hr ↦ ?_⟩
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have himg :
      ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt hr)) (ZMod 2) '' ZMod.unitPowSet (2 ^ r) 3 =
        ZMod.unitPowSet 2 3 :=
    ZMod.castHom_image_unitPowSet_eq (m := 2) (n := 2 ^ r) (j := 3)
      (dvd_pow_self 2 (Nat.ne_of_gt hr))
  have h2_mem : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) ^ 3 = 1 := by decide
  have h2_eq : ZMod.unitPowSet 2 3 = {(1 : ZMod 2)} := by
    ext x
    rw [ZMod.mem_unitPowSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ h2_mem u, fun hx ↦ ⟨1, hx ▸ by decide⟩⟩
  exact ⟨himg.trans h2_eq, hsharp.2.2 r hr⟩

/-- If `n` is not divisible by `2`, `3`, or `7`, then
`C_{U(n)^3}(n) ≤ 2 ^ Ω n.nonOneModThreePart * 4 ^ Ω n.oneModThreePart`. -/
theorem weightedConsecZeroSum_unitPowSet_three_le_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (h7 : ¬ 7 ∣ n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) ≤
      2 ^ Ω n.nonOneModThreePart * 4 ^ Ω n.oneModThreePart := by
  have hn0 : n ≠ 0 := fun h0 ↦ h2 (h0 ▸ dvd_zero 2)
  have : NeZero n := ⟨hn0⟩
  suffices hmain : ∀ m : ℕ, ∀ n : ℕ, Ω n = m → ¬ 2 ∣ n → ¬ 3 ∣ n → ¬ 7 ∣ n →
      ∀ S : List (ZMod n),
        S.length = 2 ^ Ω n.nonOneModThreePart * 4 ^ Ω n.oneModThreePart →
        S.HasWeightedConsecZeroSum (ZMod.unitPowSet n 3) by
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 3)]
    exact ⟨by positivity, fun S hS ↦ hmain (Ω n) n rfl h2 h3 h7 S hS⟩
  intro m
  induction m with
  | zero =>
    intro n hm h2 _ _ S hS
    have hn : n ≠ 0 := fun h0 ↦ h2 (h0 ▸ dvd_zero 2)
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hm).resolve_left hn
    subst hn1
    have hcard : Nat.card (ZMod 1) ≤ S.length := by
      rw [Nat.card_zmod, hS]
      simp
    exact List.hasWeightedConsecZeroSum_of_card_le (ZMod.unitPowSet_nonempty 1 3) hcard
  | succ m ih =>
    intro n hm h2 h3 h7 S hS
    have hn : n ≠ 0 := fun h0 ↦ h2 (h0 ▸ dvd_zero 2)
    by_cases hcase1 : ∀ p ∈ n.primeFactors,
        (p % 3 = 1 → 4 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))) ∧
        (p % 3 ≠ 1 → 2 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val)))
    · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; positivity)
      refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne ?_
      rw [ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors hn 3]
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hp2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp_dvd)
      have hp3_ne : p ≠ 3 := fun h ↦ h3 (h ▸ hp_dvd)
      have hp7 : p ≠ 7 := fun h ↦ h7 (h ▸ hp_dvd)
      by_cases hp3 : p % 3 = 1
      · have hcnt := ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd hp_mem
          ((hcase1 p hp_mem).1 hp3)
        exact isWeightedZeroSum_unitPowSet_three_primePow_ne_three_seven hp hp2 hp3_ne hp7
          (n.factorization p) hcnt
      · have hcnt := ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd hp_mem
          ((hcase1 p hp_mem).2 hp3)
        rw [ZMod.unitPowSet_three_eq_one_of_prime_pow hp hp3 hp3_ne]
        exact ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow hp hp2 (n.factorization p) hcnt
    · push Not at hcase1
      rcases hcase1 with ⟨p, hp_mem, hbad⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hn'0 : n / p ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd⟩
      have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
      have hΩ' : Ω (n / p) = m := by
        have hΩ : Ω n = 1 + Ω (n / p) := by
          conv_lhs => rw [← hmul_eq]
          rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hn'0,
            ArithmeticFunction.cardFactors_apply_prime hp]
        omega
      have h2' : ¬ 2 ∣ n / p := fun h ↦ h2 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      have h3' : ¬ 3 ∣ n / p := fun h ↦ h3 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      have h7' : ¬ 7 ∣ n / p := fun h ↦ h7 (hmul_eq ▸ dvd_mul_of_dvd_right h p)
      by_cases hp3 : p % 3 = 1
      · have hlt : S.countP (fun x ↦ decide (¬ p ∣ x.val)) < 4 := by
          by_contra hge
          exact (hbad (fun _ ↦ by omega)).1 hp3
        obtain ⟨h1, h2_eq⟩ := Nat.cardFactors_oneModThreePart_div_prime hn hp hp_dvd hp3
        have hpos := exists_prime_dvd_oneModThreePart hn hp hp_dvd hp3
        have hlen :
            S.length =
              4 * (2 ^ Ω (n / p).nonOneModThreePart * 4 ^ Ω (n / p).oneModThreePart) := by
          rw [hS, ← h2_eq, h1]
          have hpow : 4 ^ Ω n.oneModThreePart = 4 * 4 ^ (Ω n.oneModThreePart - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow]
          ring
        exact hasWeightedConsecZeroSum_unitPowSet_three_of_countP_lt hn hp_dvd (by omega) hlen hlt
          (ih (n / p) hΩ' h2' h3' h7')
      · have hlt : S.countP (fun x ↦ decide (¬ p ∣ x.val)) < 2 :=
          (hbad (fun h ↦ (hp3 h).elim)).2
        obtain ⟨h1, h2_eq⟩ := Nat.cardFactors_nonOneModThreePart_div_prime hn hp hp_dvd hp3
        have hpos := exists_prime_dvd_nonOneModThreePart hn hp hp_dvd hp3
        have hlen :
            S.length =
              2 * (2 ^ Ω (n / p).nonOneModThreePart * 4 ^ Ω (n / p).oneModThreePart) := by
          rw [hS, ← h1, h2_eq]
          have hpow : 2 ^ Ω n.nonOneModThreePart = 2 * 2 ^ (Ω n.nonOneModThreePart - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow]
          ring
        exact hasWeightedConsecZeroSum_unitPowSet_three_of_countP_lt hn hp_dvd (by omega) hlen hlt
          (ih (n / p) hΩ' h2' h3' h7')

/-- For any natural number `n` not divisible by `2`, `3`, or `7`,
`2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart ≤ C_{U(n)^3}(n) ≤
2 ^ Ω n.nonOneModThreePart * 4 ^ Ω n.oneModThreePart`. -/
theorem weightedConsecZeroSum_unitPowSet_three_bounds {n : ℕ} (h2 : ¬ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (h7 : ¬ 7 ∣ n) :
    2 ^ Ω n.nonOneModThreePart * 3 ^ Ω n.oneModThreePart ≤
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 3) ≤
        2 ^ Ω n.nonOneModThreePart * 4 ^ Ω n.oneModThreePart := by
  have hge := weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul (m := n) (n := n) 0 h7
    (by simp)
  simp only [pow_zero, mul_one] at hge
  exact ⟨hge, weightedConsecZeroSum_unitPowSet_three_le_of_not_dvd h2 h3 h7⟩

/-- Authentic composite non-vacuity witnesses for the cubic consecutive zero-sum theorems:
- `n = 95 = 5 * 19` gives `C_{U(95)^3}(95) = 6`;
- `n = 285 = 3 * 5 * 19` (divisible by `3`, squarefree) gives `C_{U(285)^3}(285) = 12`;
- `n = 845 = 5 * 13 ^ 2` (non-squarefree, divisible by `13`) gives `18 ≤ C_{U(845)^3}(845) ≤ 32`;
- `m = 665 = 7 * 95` gives `24 ≤ C_{U(665)^3}(665)`. -/
theorem cubic_unitPowSet_composite_witnesses :
    Module.weightedConsecZeroSum (ZMod 95) (ZMod 95) (ZMod.unitPowSet 95 3) = 6 ∧
      Module.weightedConsecZeroSum (ZMod 285) (ZMod 285) (ZMod.unitPowSet 285 3) = 12 ∧
      (18 ≤ Module.weightedConsecZeroSum (ZMod 845) (ZMod 845) (ZMod.unitPowSet 845 3) ∧
        Module.weightedConsecZeroSum (ZMod 845) (ZMod 845) (ZMod.unitPowSet 845 3) ≤ 32) ∧
      24 ≤ Module.weightedConsecZeroSum (ZMod 665) (ZMod 665) (ZMod.unitPowSet 665 3) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have h3_parts := (modThree_parts_prime hp3).2.2 (by decide)
  have h5_parts := (modThree_parts_prime hp5).2.2 (by decide)
  have h13_parts := (modThree_parts_prime hp13).2.1 (by decide)
  have h19_parts := (modThree_parts_prime hp19).2.1 (by decide)
  have hsq95 : Squarefree 95 := by
    rw [show (95 : ℕ) = 5 * 19 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, hp5.squarefree, hp19.squarefree⟩
  have hsq285 : Squarefree 285 := by
    rw [show (285 : ℕ) = 3 * 95 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, hp3.squarefree, hsq95⟩
  have h95_one : (95 : ℕ).oneModThreePart = 19 := by
    rw [show (95 : ℕ) = 5 * 19 by norm_num, Nat.oneModThreePart_mul (by decide) (by decide),
      h5_parts.1, h19_parts.1, one_mul]
  have h95_non : (95 : ℕ).nonOneModThreePart = 5 := by
    rw [show (95 : ℕ) = 5 * 19 by norm_num, Nat.nonOneModThreePart_mul (by decide) (by decide),
      h5_parts.2, h19_parts.2, mul_one]
  have h285_one : (285 : ℕ).oneModThreePart = 19 := by
    rw [show (285 : ℕ) = 3 * 95 by norm_num, Nat.oneModThreePart_mul (by decide) (by decide),
      h3_parts.1, h95_one, one_mul]
  have h285_non : (285 : ℕ).nonOneModThreePart = 3 * 5 := by
    rw [show (285 : ℕ) = 3 * 95 by norm_num, Nat.nonOneModThreePart_mul (by decide) (by decide),
      h3_parts.2, h95_non]
  have h845_one : (845 : ℕ).oneModThreePart = 13 * 13 := by
    rw [show (845 : ℕ) = 5 * (13 * 13) by norm_num,
      Nat.oneModThreePart_mul (by decide) (by decide),
      Nat.oneModThreePart_mul (by decide) (by decide),
      h5_parts.1, h13_parts.1, one_mul]
  have h845_non : (845 : ℕ).nonOneModThreePart = 5 := by
    rw [show (845 : ℕ) = 5 * (13 * 13) by norm_num,
      Nat.nonOneModThreePart_mul (by decide) (by decide),
      Nat.nonOneModThreePart_mul (by decide) (by decide),
      h5_parts.2, h13_parts.2, mul_one, mul_one]
  have h95 : Module.weightedConsecZeroSum (ZMod 95) (ZMod 95) (ZMod.unitPowSet 95 3) = 6 := by
    have h := weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree hsq95
      (by decide) (by decide) (by decide)
    rw [h95_one, h95_non, ArithmeticFunction.cardFactors_apply_prime hp19,
      ArithmeticFunction.cardFactors_apply_prime hp5] at h
    simpa using h
  have h285 :
      Module.weightedConsecZeroSum (ZMod 285) (ZMod 285) (ZMod.unitPowSet 285 3) = 12 := by
    have h := weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree hsq285
      (by decide) (by decide) (by decide)
    rw [h285_one, h285_non, ArithmeticFunction.cardFactors_apply_prime hp19,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime hp3,
      ArithmeticFunction.cardFactors_apply_prime hp5] at h
    simpa using h
  have h845 := weightedConsecZeroSum_unitPowSet_three_bounds (n := 845)
    (by decide) (by decide) (by decide)
  rw [h845_one, h845_non, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
    ArithmeticFunction.cardFactors_apply_prime hp13,
    ArithmeticFunction.cardFactors_apply_prime hp5] at h845
  have h665 := weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul (m := 665) (n := 95) 1
    (by decide) (by norm_num)
  rw [h95_one, h95_non, ArithmeticFunction.cardFactors_apply_prime hp19,
    ArithmeticFunction.cardFactors_apply_prime hp5] at h665
  exact ⟨h95, h285, ⟨by simpa using h845.1, by simpa using h845.2⟩, by simpa using h665⟩

end Papers.arxiv_2110_02539

end
