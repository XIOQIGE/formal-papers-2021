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

public import PaperLib.Combinatorics.Additive.PrimePowerWeights

import Mathlib.Data.ZMod.Units

/-!
# Quadratic-Residue Weighted Zero-Sum Constants over `ZMod n`

This module formalizes Section 2 (quadratic-residue weights over prime fields) and Section 5
(quadratic unit-power weights `U(n)^2` over `ZMod n`) of Mondal–Paul–Paul (`arxiv-2110.02539`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2110_02539`:
- **Three-set Cauchy–Davenport over `ZMod p`**:
  `three_add_card_ge_without_nonempty_false` and `three_add_eq_univ_or_ncard_ge`.
- **Quadratic residues and non-residues over `ZMod p`**:
  `quadNonResidues`, `quadNonResidues_def`, `mem_quadNonResidues_iff`,
  `quadNonResidues_nonempty_of_odd_prime`, and `natCard_quadResidues_of_odd_prime`.
- **Prime-modulus weighted constants for `Q_p` and `N_p`**:
  `weightedConsecZeroSum_quadResidues_prime`, `isWeightedZeroSum_quadNonResidues_iff`,
  `weightedDavenport_and_consec_quadNonResidues_prime`, and
  `weightedDavenport_quadResidues_prime`.
- **Composite lower and upper bounds for `C_{U(n)^2}(n)`**:
  `weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul`,
  `isWeightedZeroSum_unitPowSet_two_of_primePow_ge_seven`,
  `quadratic_small_prime_sharpness_examples`,
  `weightedConsecZeroSum_unitPowSet_two_le_of_prime_ge_seven`,
  `weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven`, and
  `quadratic_unitPowSet_composite_witnesses`.

## Source correspondence

Corresponds to `main.tex` (Section 2, L160–188, and Section 5, L420–473,
plus Introduction bullets, L132–134):
- Theorem 3 (L164–166): `three_add_card_ge_without_nonempty_false`,
  `three_add_eq_univ_or_ncard_ge`.
- Quadratic residue/non-residue setup (L168): `quadNonResidues`, `quadNonResidues_def`,
  `mem_quadNonResidues_iff`, `quadNonResidues_nonempty_of_odd_prime`,
  `natCard_quadResidues_of_odd_prime`.
- Remark (L172): `isWeightedZeroSum_quadNonResidues_iff`,
  `weightedDavenport_and_consec_quadNonResidues_prime`,
  `weightedDavenport_quadResidues_prime`.
- Theorem 4 (L174–176) & Bullet 2 (L132): `weightedConsecZeroSum_quadResidues_prime`.
- Corollary 5 (L425–427): `weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul`.
- Lemma 7 (L435–437) & Remark 5.1 (L439–441):
  `isWeightedZeroSum_unitPowSet_two_of_primePow_ge_seven`,
  `quadratic_small_prime_sharpness_examples`.
- Theorem 9 (L443–445): `weightedConsecZeroSum_unitPowSet_two_le_of_prime_ge_seven`.
- Corollary 6 (L467–469) & Bullet 3 (L134):
  `weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven`.
-/

@[expose] public section

open scoped ArithmeticFunction.Omega Pointwise

namespace Papers.arxiv_2110_02539

/-! ### 1. Three-Set Cauchy–Davenport over `ZMod p` -/

section CauchyDavenport

/-- Disproof of the literal three-set Cauchy–Davenport claim without nonemptiness hypotheses,
witnessed by `p = 2`, `X = ∅`, `Y = Set.univ`, and `W = Set.univ`. -/
theorem three_add_card_ge_without_nonempty_false :
    ¬ (∀ (p : ℕ), p.Prime → ∀ (X Y W : Set (ZMod p)),
      X + Y + W = Set.univ ∨ X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard) := by
  intro h
  rcases h 2 Nat.prime_two ∅ Set.univ Set.univ with huniv | hcard
  · rw [Set.empty_add, Set.empty_add] at huniv
    exact Set.empty_ne_univ huniv
  · rw [Set.empty_add, Set.empty_add, Set.ncard_empty, Set.ncard_univ, Nat.card_zmod] at hcard
    omega

/-- Repaired three-set Cauchy–Davenport theorem over `ZMod p`: for a prime `p` and nonempty
subsets `X, Y, W ⊆ ZMod p`, either `X + Y + W = Set.univ` or
`X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard`. -/
theorem three_add_eq_univ_or_ncard_ge {p : ℕ} (hp : p.Prime) {X Y W : Set (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hW : W.Nonempty) :
    X + Y + W = Set.univ ∨ X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard :=
  ZMod.three_add_set_eq_univ_or_ncard_ge hp hX hY hW

end CauchyDavenport

/-! ### 2. Quadratic Residues, Non-Residues, and Prime-Modulus Constants -/

section PrimeQuadratic

/-- The set `N_p` of quadratic non-residues modulo `p`, i.e., units in `ZMod p` that are not
squares of units. -/
def quadNonResidues (p : ℕ) : Set (ZMod p) :=
  {x : ZMod p | IsUnit x} \ ZMod.unitPowSet p 2

/-- Defining equation for `quadNonResidues`. -/
theorem quadNonResidues_def (p : ℕ) :
    quadNonResidues p = {x : ZMod p | IsUnit x} \ ZMod.unitPowSet p 2 := rfl

@[simp, grind =]
theorem mem_quadNonResidues_iff {p : ℕ} {x : ZMod p} :
    x ∈ quadNonResidues p ↔ IsUnit x ∧ x ∉ ZMod.unitPowSet p 2 := Iff.rfl

private lemma exists_nonSquare_unit_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : (ZMod p)ˣ, g ∉ (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
  have hidx := ZMod.index_powMonoidHom_two_of_prime hp hp2
  obtain ⟨g, hg, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hidx
  exact ⟨g, hg⟩

/-- For every odd prime `p`, the quadratic non-residue set `N_p` is nonempty. -/
theorem quadNonResidues_nonempty_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (quadNonResidues p).Nonempty := by
  obtain ⟨g, hg⟩ := exists_nonSquare_unit_of_odd_prime hp hp2
  refine ⟨(g : ZMod p), g.isUnit, ?_⟩
  rwa [ZMod.coe_mem_unitPowSet_iff]

/-- For every odd prime `p`, the quadratic residue set `Q_p = U(p)^2` has cardinality
`(p - 1) / 2`. -/
theorem natCard_quadResidues_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (ZMod.unitPowSet p 2) = (p - 1) / 2 :=
  ZMod.natCard_unitPowSet_two_of_prime hp hp2

private lemma eq_of_sublist_pair {α : Type*} {x y : α} {T : List α}
    (hne : T ≠ []) (hsub : List.Sublist T [x, y]) : T = [x] ∨ T = [y] ∨ T = [x, y] := by
  cases hsub with
  | cons _ hsub' =>
    rcases List.sublist_singleton.mp hsub' with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inr (Or.inl rfl)
  | cons_cons _ hsub' =>
    rcases List.sublist_singleton.mp hsub' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

private lemma not_hasWeightedZeroSumSubseq_pair_neg_one_nonSquare {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {g : (ZMod p)ˣ} (hg : (g : ZMod p) ∉ ZMod.unitPowSet p 2) :
    ¬ ([-1, (g : ZMod p)] : List (ZMod p)).HasWeightedZeroSumSubseq (quadNonResidues p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hidx := ZMod.index_powMonoidHom_two_of_prime hp hp2
  set G : Subgroup (ZMod p)ˣ := (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hgG : g ∉ G := fun hmem ↦ hg (ZMod.coe_mem_unitPowSet_iff.mpr hmem)
  rintro ⟨T, hne, hsub, hT⟩
  rcases eq_of_sublist_pair hne hsub with rfl | rfl | rfl
  · rw [List.isWeightedZeroSum_singleton] at hT
    rcases hT with ⟨a, ha, hsum⟩
    rw [smul_eq_mul, mul_neg_one, neg_eq_zero] at hsum
    exact (mem_quadNonResidues_iff.mp ha).1.ne_zero hsum
  · rw [List.isWeightedZeroSum_singleton] at hT
    rcases hT with ⟨a, ha, hsum⟩
    rw [smul_eq_mul] at hsum
    exact ((mem_quadNonResidues_iff.mp ha).1.mul g.isUnit).ne_zero hsum
  · rw [List.isWeightedZeroSum_pair] at hT
    rcases hT with ⟨a, ha, b, hb, hsum⟩
    have ha' := mem_quadNonResidues_iff.mp ha
    have hb' := mem_quadNonResidues_iff.mp hb
    set ua : (ZMod p)ˣ := ha'.1.unit
    set ub : (ZMod p)ˣ := hb'.1.unit
    have hua_not : ua ∉ G := fun hmem ↦
      ha'.2 (by rw [← IsUnit.unit_spec ha'.1]; exact ZMod.coe_mem_unitPowSet_iff.mpr hmem)
    have hub_not : ub ∉ G := fun hmem ↦
      hb'.2 (by rw [← IsUnit.unit_spec hb'.1]; exact ZMod.coe_mem_unitPowSet_iff.mpr hmem)
    have heq_val : (ub : ZMod p) * (g : ZMod p) = (ua : ZMod p) := by
      have h' : (ua : ZMod p) * (-1) + (ub : ZMod p) * (g : ZMod p) = 0 := by
        simpa [ua, ub, smul_eq_mul] using hsum
      calc
        (ub : ZMod p) * (g : ZMod p)
            = (ua : ZMod p) + ((ua : ZMod p) * (-1) + (ub : ZMod p) * (g : ZMod p)) := by ring
        _ = (ua : ZMod p) := by rw [h', add_zero]
    have hg_eq : g = ub⁻¹ * ua := by
      apply Units.ext
      rw [Units.val_mul, Units.val_inv_eq_inv_val, ← heq_val, ← mul_assoc,
        inv_mul_cancel₀ ub.ne_zero, one_mul]
    have hmul_mem : ub⁻¹ * ua ∈ G := by
      rw [Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.inv_mem_iff]
      exact ⟨fun h ↦ (hub_not h).elim, fun h ↦ (hua_not h).elim⟩
    exact hgG (hg_eq ▸ hmul_mem)

/-- For an odd prime `p`, a sequence over `ZMod p` is `N_p`-weighted zero-sum if and only if it is
`Q_p`-weighted zero-sum. -/
theorem isWeightedZeroSum_quadNonResidues_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {S : List (ZMod p)} :
    S.IsWeightedZeroSum (quadNonResidues p) ↔ S.IsWeightedZeroSum (ZMod.unitPowSet p 2) := by
  have hidx := ZMod.index_powMonoidHom_two_of_prime hp hp2
  set G : Subgroup (ZMod p)ˣ := (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  obtain ⟨g, hg⟩ := exists_nonSquare_unit_of_odd_prime hp hp2
  have hg_inv : g⁻¹ ∉ G := fun h ↦ hg ((G.inv_mem_iff).mp h)
  constructor
  · rintro ⟨b, hb, hsum⟩
    have hb_unit : ∀ i, IsUnit (b i) := fun i ↦ (mem_quadNonResidues_iff.mp (hb i)).1
    have hb_not : ∀ i, (hb_unit i).unit ∉ G := fun i hmem ↦
      (mem_quadNonResidues_iff.mp (hb i)).2
        (by rw [← IsUnit.unit_spec (hb_unit i)]; exact ZMod.coe_mem_unitPowSet_iff.mpr hmem)
    refine ⟨fun i ↦ ((g⁻¹ * (hb_unit i).unit : (ZMod p)ˣ) : ZMod p), fun i ↦ ?_, ?_⟩
    · rw [ZMod.coe_mem_unitPowSet_iff, Subgroup.mul_mem_iff_of_index_two hidx]
      exact ⟨fun h ↦ (hg_inv h).elim, fun h ↦ (hb_not i h).elim⟩
    · have hmul :
          ∑ i : Fin S.length, ((g⁻¹ * (hb_unit i).unit : (ZMod p)ˣ) : ZMod p) • S[i] =
            ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * ∑ i : Fin S.length, b i • S[i] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_eq_mul, Units.val_mul, IsUnit.unit_spec, mul_assoc]
      rw [hmul, hsum, mul_zero]
  · rintro ⟨a, ha, hsum⟩
    have ha_unit : ∀ i, IsUnit (a i) := fun i ↦ ZMod.unitPowSet_subset_isUnit p 2 (ha i)
    have ha_mem : ∀ i, (ha_unit i).unit ∈ G := fun i ↦
      ZMod.coe_mem_unitPowSet_iff.mp (by rw [IsUnit.unit_spec]; exact ha i)
    refine ⟨fun i ↦ ((g * (ha_unit i).unit : (ZMod p)ˣ) : ZMod p), fun i ↦ ?_, ?_⟩
    · rw [mem_quadNonResidues_iff]
      refine ⟨(g * (ha_unit i).unit).isUnit, ?_⟩
      rw [ZMod.coe_mem_unitPowSet_iff, Subgroup.mul_mem_iff_of_index_two hidx]
      intro hiff
      exact hg (hiff.mpr (ha_mem i))
    · have hmul :
          ∑ i : Fin S.length, ((g * (ha_unit i).unit : (ZMod p)ˣ) : ZMod p) • S[i] =
            (g : ZMod p) * ∑ i : Fin S.length, a i • S[i] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_eq_mul, Units.val_mul, IsUnit.unit_spec, mul_assoc]
      rw [hmul, hsum, mul_zero]

private lemma zmod5_triple_hasWeightedConsecZeroSum (x y z : ZMod 5) :
    ([x, y, z] : List (ZMod 5)).HasWeightedConsecZeroSum (ZMod.unitPowSet 5 2) := by
  have h1_mem : (1 : ZMod 5) ∈ ZMod.unitPowSet 5 2 := ZMod.one_mem_unitPowSet 5 2
  have hm1_mem : (-1 : ZMod 5) ∈ ZMod.unitPowSet 5 2 :=
    ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩
  let f : Fin 6 → ZMod 5 := ![x + y, x - y, -x + y, -x - y, z, -z]
  have hcard : Fintype.card (ZMod 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hz2 : ∀ u : ZMod 5, 2 * u = 0 → u = 0 := fun u hu ↦ by
    calc u = (3 * 2 : ZMod 5) * u := by rw [show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
      _ = 3 * (2 * u) := by ring
      _ = 0 := by rw [hu, mul_zero]
  have hzero :
      x = 0 ∨ y = 0 ∨ z = 0 ∨ x + y = 0 ∨ x - y = 0 ∨
        ∃ a b c : ZMod 5, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧
          a * x + b * y + c * z = 0 := by
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide)) <;>
      dsimp only [f] at heq
    · exact Or.inr (Or.inl (hz2 y (by
        calc 2 * y = (x + y) - (x - y) := by ring
          _ = 0 := sub_eq_zero.mpr heq)))
    · exact Or.inl (hz2 x (by
        calc 2 * x = (x + y) - (-x + y) := by ring
          _ = 0 := sub_eq_zero.mpr heq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hz2 (x + y) (by
        calc 2 * (x + y) = (x + y) - (-x - y) := by ring
          _ = 0 := sub_eq_zero.mpr heq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 1, -1, Or.inl rfl, Or.inl rfl,
        Or.inr rfl, by calc 1 * x + 1 * y + (-1) * z = (x + y) - z := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 1, 1, Or.inl rfl, Or.inl rfl,
        Or.inl rfl, by calc 1 * x + 1 * y + 1 * z = (x + y) - (-z) := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hz2 (x - y) (by
        calc 2 * (x - y) = (x - y) - (-x + y) := by ring
          _ = 0 := sub_eq_zero.mpr heq))))))
    · exact Or.inl (hz2 x (by
        calc 2 * x = (x - y) - (-x - y) := by ring
          _ = 0 := sub_eq_zero.mpr heq))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, -1, -1, Or.inl rfl, Or.inr rfl,
        Or.inr rfl, by calc 1 * x + (-1) * y + (-1) * z = (x - y) - z := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, -1, 1, Or.inl rfl, Or.inr rfl,
        Or.inl rfl, by calc 1 * x + (-1) * y + 1 * z = (x - y) - (-z) := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inl (hz2 y (by
        calc 2 * y = (-x + y) - (-x - y) := by ring
          _ = 0 := sub_eq_zero.mpr heq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl,
        Or.inr rfl, by calc (-1) * x + 1 * y + (-1) * z = (-x + y) - z := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl,
        Or.inl rfl, by calc (-1) * x + 1 * y + 1 * z = (-x + y) - (-z) := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl,
        Or.inr rfl, by calc (-1) * x + (-1) * y + (-1) * z = (-x - y) - z := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl,
        Or.inl rfl, by calc (-1) * x + (-1) * y + 1 * z = (-x - y) - (-z) := by ring
          _ = 0 := sub_eq_zero.mpr heq⟩))))
    · exact Or.inr (Or.inr (Or.inl (hz2 z (by
        calc 2 * z = z - (-z) := by ring
          _ = 0 := sub_eq_zero.mpr heq))))
  rcases hzero with hx | hy | hz | hxy | hxmy | ⟨a, b, c, ha, hb, hc, hsum⟩
  · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty 5 2) (by simp [hx])
  · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty 5 2) (by simp [hy])
  · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty 5 2) (by simp [hz])
  · refine ⟨[x, y], by simp, ⟨[], [z], rfl⟩, ?_⟩
    rw [List.isWeightedZeroSum_pair]
    exact ⟨1, h1_mem, 1, h1_mem, by simpa [smul_eq_mul] using hxy⟩
  · refine ⟨[x, y], by simp, ⟨[], [z], rfl⟩, ?_⟩
    rw [List.isWeightedZeroSum_pair]
    exact ⟨1, h1_mem, -1, hm1_mem, by simpa [smul_eq_mul, sub_eq_add_neg, mul_neg_one] using hxmy⟩
  · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
    rw [List.isWeightedZeroSum_triple]
    have ha_mem : a ∈ ZMod.unitPowSet 5 2 := by rcases ha with rfl | rfl <;> assumption
    have hb_mem : b ∈ ZMod.unitPowSet 5 2 := by rcases hb with rfl | rfl <;> assumption
    have hc_mem : c ∈ ZMod.unitPowSet 5 2 := by rcases hc with rfl | rfl <;> assumption
    exact ⟨a, ha_mem, b, hb_mem, c, hc_mem, by simpa [smul_eq_mul] using hsum⟩

private lemma weightedConsecZeroSum_unitPowSet_two_two :
    Module.weightedConsecZeroSum (ZMod 2) (ZMod 2) (ZMod.unitPowSet 2 2) = 2 := by
  have hQ2 : ZMod.unitPowSet 2 2 = {1} := by
    ext x
    rw [ZMod.mem_unitPowSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      revert u; decide
    · rintro rfl
      exact ⟨1, by simp⟩
  rw [hQ2, ZMod.weightedConsecZeroSum_one 2]

private lemma weightedConsecZeroSum_unitPowSet_two_three :
    Module.weightedConsecZeroSum (ZMod 3) (ZMod 3) (ZMod.unitPowSet 3 2) = 3 := by
  have hQ3 : ZMod.unitPowSet 3 2 = {1} := by
    ext x
    rw [ZMod.mem_unitPowSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      revert u; decide
    · rintro rfl
      exact ⟨1, by simp⟩
  rw [hQ3, ZMod.weightedConsecZeroSum_one 3]

private lemma weightedConsecZeroSum_unitPowSet_two_ge_three_of_odd_prime {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    3 ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := exists_nonSquare_unit_of_odd_prime hp hp2
  have hgQ : (g : ZMod p) ∉ ZMod.unitPowSet p 2 :=
    fun hmem ↦ hg (ZMod.coe_mem_unitPowSet_iff.mp hmem)
  have hnotN : ¬ ([-1, (g : ZMod p)] : List (ZMod p)).HasWeightedZeroSumSubseq
      (quadNonResidues p) :=
    not_hasWeightedZeroSumSubseq_pair_neg_one_nonSquare hp hp2 hgQ
  have hnotQ :
      ¬ ([-1, (g : ZMod p)] : List (ZMod p)).HasWeightedConsecZeroSum (ZMod.unitPowSet p 2) := by
    intro hconsec
    apply hnotN
    rcases hconsec.hasWeightedZeroSumSubseq with ⟨T, hne, hsub, hT⟩
    exact ⟨T, hne, hsub, (isWeightedZeroSum_quadNonResidues_iff hp hp2).mpr hT⟩
  have hlt : 2 < Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) :=
    (Module.lt_weightedConsecZeroSum_iff (ZMod.unitPowSet_nonempty p 2)).mpr
      ⟨[-1, (g : ZMod p)], rfl, hnotQ⟩
  exact hlt

/-- For a prime `p`, the consecutive `Q_p`-weighted zero-sum constant `C_{Q_p}(p)` equals `3` when
`p ≠ 2` and `2` when `p = 2`. -/
theorem weightedConsecZeroSum_quadResidues_prime {p : ℕ} (hp : p.Prime) :
    (p ≠ 2 → Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3) ∧
      (p = 2 → Module.weightedConsecZeroSum (ZMod 2) (ZMod 2) (ZMod.unitPowSet 2 2) = 2) := by
  refine ⟨fun hp2 ↦ ?_, fun _ ↦ weightedConsecZeroSum_unitPowSet_two_two⟩
  have hge : 3 ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) :=
    weightedConsecZeroSum_unitPowSet_two_ge_three_of_odd_prime hp hp2
  have hle : Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) ≤ 3 := by
    rcases eq_or_ne p 3 with rfl | hp3
    · exact weightedConsecZeroSum_unitPowSet_two_three.le
    · rcases eq_or_ne p 5 with rfl | hp5
      · rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty 5 2)]
        refine ⟨by decide, fun S hS ↦ ?_⟩
        rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hS
        exact zmod5_triple_hasWeightedConsecZeroSum x y z
      · have hp7 : 7 ≤ p := by
          have hp_odd := hp.eq_two_or_odd.resolve_left hp2
          have := hp.two_le
          omega
        have : NeZero p := ⟨hp.ne_zero⟩
        have : Fact p.Prime := ⟨hp⟩
        rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty p 2)]
        refine ⟨by decide, fun S hS ↦ ?_⟩
        by_cases h0 : (0 : ZMod p) ∈ S
        · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 2) h0
        · have hunits_all : ∀ x ∈ S, IsUnit x := fun x hx ↦
            isUnit_iff_ne_zero.mpr (fun hxz ↦ h0 (hxz ▸ hx))
          let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
          have hcard1 : 3 ≤ Nat.card {i : Fin (S.map e).length // IsUnit (S.map e)[i]} := by
            have hall : ∀ i : Fin (S.map e).length, IsUnit (S.map e)[i] := fun i ↦ by
              rw [Fin.getElem_fin, List.getElem_map]
              exact (hunits_all _ (List.getElem_mem _)).map e.toRingHom
            have heq : Nat.card {i : Fin (S.map e).length // IsUnit (S.map e)[i]} =
                (S.map e).length := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have hsub : (Finset.univ.filter fun i : Fin (S.map e).length ↦
                  IsUnit (S.map e)[i]) = Finset.univ :=
                Finset.filter_true_of_mem fun i _ ↦ hall i
              rw [hsub, Finset.card_univ, Fintype.card_fin]
            rw [heq, List.length_map, hS]
          have h1 := ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 1 hcard1
          have h2 := (List.isWeightedZeroSum_map_ringEquiv_iff e.symm).mpr h1
          have hsub : (e.symm : ZMod (p ^ 1) →+* ZMod p) =
              ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) := Subsingleton.elim _ _
          have hpow : e.symm '' ZMod.unitPowSet (p ^ 1) 2 = ZMod.unitPowSet p 2 := by
            have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
            change (e.symm : ZMod (p ^ 1) →+* ZMod p) '' ZMod.unitPowSet (p ^ 1) 2 =
              ZMod.unitPowSet p 2
            rw [hsub]
            exact ZMod.castHom_image_unitPowSet_eq (m := p) (n := p ^ 1) (j := 2)
              (dvd_pow_self p one_ne_zero)
          have hmap : (S.map e).map e.symm = S := by simp [List.map_map, Function.comp_def]
          rw [hmap, hpow] at h2
          exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum
            (List.ne_nil_of_length_pos (by omega)) h2
  exact le_antisymm hle hge

/-- For an odd prime `p`, both the `N_p`-weighted Davenport constant `D_{N_p}(p)` and consecutive
zero-sum constant `C_{N_p}(p)` equal `3`. -/
theorem weightedDavenport_and_consec_quadNonResidues_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedDavenport (ZMod p) (ZMod p) (quadNonResidues p) = 3 ∧
      Module.weightedConsecZeroSum (ZMod p) (ZMod p) (quadNonResidues p) = 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN_ne : (quadNonResidues p).Nonempty := quadNonResidues_nonempty_of_odd_prime hp hp2
  have hC : Module.weightedConsecZeroSum (ZMod p) (ZMod p) (quadNonResidues p) = 3 := by
    have heq :
        Module.weightedConsecZeroSum (ZMod p) (ZMod p) (quadNonResidues p) =
          Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) := by
      simp only [Module.weightedConsecZeroSum_def, List.hasWeightedConsecZeroSum_iff,
        isWeightedZeroSum_quadNonResidues_iff hp hp2]
    rw [heq]
    exact (weightedConsecZeroSum_quadResidues_prime hp).1 hp2
  have hD_le : Module.weightedDavenport (ZMod p) (ZMod p) (quadNonResidues p) ≤ 3 :=
    (Module.weightedDavenport_le_weightedConsecZeroSum (ZMod p) (ZMod p) hN_ne).trans_eq hC
  have hD_gt : 2 < Module.weightedDavenport (ZMod p) (ZMod p) (quadNonResidues p) := by
    rw [Module.lt_weightedDavenport_iff hN_ne]
    obtain ⟨g, hg⟩ := exists_nonSquare_unit_of_odd_prime hp hp2
    have hgQ : (g : ZMod p) ∉ ZMod.unitPowSet p 2 :=
      fun hmem ↦ hg (ZMod.coe_mem_unitPowSet_iff.mp hmem)
    exact ⟨[-1, (g : ZMod p)], rfl,
      not_hasWeightedZeroSumSubseq_pair_neg_one_nonSquare hp hp2 hgQ⟩
  exact ⟨by omega, hC⟩

/-- For an odd prime `p`, the `Q_p`-weighted Davenport constant `D_{Q_p}(p)` equals `3`. -/
theorem weightedDavenport_quadResidues_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 := by
  have heq :
      Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) =
        Module.weightedDavenport (ZMod p) (ZMod p) (quadNonResidues p) := by
    simp only [Module.weightedDavenport_def, List.hasWeightedZeroSumSubseq_iff,
      isWeightedZeroSum_quadNonResidues_iff hp hp2]
  rw [heq]
  exact (weightedDavenport_and_consec_quadNonResidues_prime hp hp2).1

end PrimeQuadratic

/-! ### 3. Composite Bounds for `C_{U(n)^2}(n)` and Sharpness Witnesses -/

section CompositeQuadratic

private lemma weightedConsecZeroSum_unitPowSet_two_ge_of_odd :
    ∀ k m : ℕ, Odd m → Ω m = k →
      3 ^ k ≤ Module.weightedConsecZeroSum (ZMod m) (ZMod m) (ZMod.unitPowSet m 2) := by
  intro k
  induction k with
  | zero =>
    intro m hm hΩ
    have hm0 : m ≠ 0 := hm.pos.ne'
    have hm1 : m = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left hm0
    subst hm1
    have : NeZero 1 := ⟨one_ne_zero⟩
    rw [pow_zero]
    exact Module.one_le_weightedConsecZeroSum (ZMod 1) (ZMod 1) (ZMod.unitPowSet_nonempty 1 2)
  | succ k ih =>
    intro m hm hΩ
    have hm0 : m ≠ 0 := hm.pos.ne'
    have h1lt : 1 < m := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hdvd with ⟨m', rfl⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
    have hpm_odd := (Nat.odd_mul.mp hm)
    have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; exact absurd hpm_odd.1 (by decide)
    have hΩ' : Ω m' = k := by
      rw [ArithmeticFunction.cardFactors_mul hp0 hm'0,
        ArithmeticFunction.cardFactors_apply_prime hp] at hΩ
      omega
    have : NeZero p := ⟨hp0⟩
    have : NeZero m' := ⟨hm'0⟩
    have hC_p : Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 :=
      (weightedConsecZeroSum_quadResidues_prime hp).1 hp2
    have ih' := ih m' hpm_odd.2 hΩ'
    calc
      3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      _ ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) *
            Module.weightedConsecZeroSum (ZMod m') (ZMod m') (ZMod.unitPowSet m' 2) := by
          rw [hC_p]
          exact Nat.mul_le_mul_left 3 ih'
      _ ≤ Module.weightedConsecZeroSum (ZMod (p * m')) (ZMod (p * m'))
            (ZMod.unitPowSet (p * m') 2) :=
          ZMod.weightedConsecZeroSum_unitPowSet_mul_ge p m' 2

/-- Lower bound on `C_{U(n)^2}(n)`: if `n = 2 ^ r * m` with `m` odd, then
`2 ^ r * 3 ^ Ω(m) ≤ C_{U(n)^2}(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul {n m : ℕ} (r : ℕ) (hm : Odd m)
    (hn : n = 2 ^ r * m) :
    2 ^ r * 3 ^ Ω m ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 2) := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, one_mul] at hn ⊢
    subst hn
    exact weightedConsecZeroSum_unitPowSet_two_ge_of_odd (Ω n) n hm rfl
  | succ r ih =>
    have hm0 : m ≠ 0 := hm.pos.ne'
    set n' := 2 ^ r * m
    have hn'0 : n' ≠ 0 := mul_ne_zero (pow_ne_zero r two_ne_zero) hm0
    have hn_eq : n = 2 * n' := by rw [hn, pow_succ']; ring
    subst hn_eq
    have : NeZero n' := ⟨hn'0⟩
    have : NeZero 2 := ⟨two_ne_zero⟩
    have h2 : Module.weightedConsecZeroSum (ZMod 2) (ZMod 2) (ZMod.unitPowSet 2 2) = 2 :=
      (weightedConsecZeroSum_quadResidues_prime Nat.prime_two).2 rfl
    have hmul := ZMod.weightedConsecZeroSum_unitPowSet_mul_ge 2 n' 2
    have ih' := ih (n := n') rfl
    calc
      2 ^ (r + 1) * 3 ^ Ω m = 2 * (2 ^ r * 3 ^ Ω m) := by ring
      _ ≤ Module.weightedConsecZeroSum (ZMod 2) (ZMod 2) (ZMod.unitPowSet 2 2) *
            Module.weightedConsecZeroSum (ZMod n') (ZMod n') (ZMod.unitPowSet n' 2) := by
          rw [h2]
          exact Nat.mul_le_mul_left 2 ih'
      _ ≤ Module.weightedConsecZeroSum (ZMod (2 * n')) (ZMod (2 * n'))
            (ZMod.unitPowSet (2 * n') 2) := hmul

/-- **Chintamani–Moriya lemma**: for a prime `p ≥ 7` and `r : ℕ`, if a sequence `S` over
`ZMod (p ^ r)` has at least three unit entries, then `S` is a `U(p ^ r)^2`-weighted zero-sum
sequence. -/
theorem isWeightedZeroSum_unitPowSet_two_of_primePow_ge_seven {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 2) :=
  ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 r hunits

/-- Sharpness of `7 ≤ p` in Chintamani–Moriya's lemma: `[1, 1, 1]` fails to be
`U(p)^2`-weighted zero-sum for `p = 2, 5`, and `[1, 2, 1]` fails for `p = 3`. -/
theorem quadratic_small_prime_sharpness_examples :
    ¬ ([1, 1, 1] : List (ZMod 2)).IsWeightedZeroSum (ZMod.unitPowSet 2 2) ∧
      ¬ ([1, 2, 1] : List (ZMod 3)).IsWeightedZeroSum (ZMod.unitPowSet 3 2) ∧
      ¬ ([1, 1, 1] : List (ZMod 5)).IsWeightedZeroSum (ZMod.unitPowSet 5 2) :=
  ZMod.quadratic_unitPowSet_small_prime_sharpness

private lemma hasWeightedConsecZeroSum_unitPowSet_two_of_length_eq :
    ∀ k n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) → Ω n = k →
      ∀ S : List (ZMod n), S.length = 3 ^ k →
        S.HasWeightedConsecZeroSum (ZMod.unitPowSet n 2) := by
  intro k
  induction k with
  | zero =>
    intro n hn hΩ S hS
    have hn0 : n ≠ 0 := fun h0 ↦ by have := hn 2 Nat.prime_two (h0 ▸ dvd_zero 2); omega
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left hn0
    subst hn1
    have : NeZero 1 := ⟨one_ne_zero⟩
    exact List.hasWeightedConsecZeroSum_of_card_le (ZMod.unitPowSet_nonempty 1 2)
      (by simpa [Nat.card_zmod] using hS.ge)
  | succ k ih =>
    intro n hn hΩ S hS
    have hn0 : n ≠ 0 := fun h0 ↦ by have := hn 2 Nat.prime_two (h0 ▸ dvd_zero 2); omega
    classical
    by_cases hall : ∀ p ∈ n.primeFactors, 3 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))
    · have hne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; positivity)
      refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hne ?_
      rw [ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors hn0 2]
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp7 : 7 ≤ p := hn p hp_prime (Nat.dvd_of_mem_primeFactors hp)
      have hunits := ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd hp (hall p hp)
      exact isWeightedZeroSum_unitPowSet_two_of_primePow_ge_seven hp_prime hp7
        (n.factorization p) hunits
    · push Not at hall
      rcases hall with ⟨p, hp, hcnt⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hlen : S.length = 3 * 3 ^ k := by rw [hS, pow_succ']
      obtain ⟨T, hT_len, hT_inf, hT_div⟩ :=
        List.exists_infix_forall_not_of_countP_lt (fun x : ZMod n ↦ ¬ p ∣ x.val) (by decide)
          hlen hcnt
      have hT_dvd : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hT_div x hx)
      set n' := n / p
      have hn'0 : n' ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hp_prime.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd⟩
      have hn'dvd : n' ∣ n := Nat.div_dvd_of_dvd hdvd
      have hn' : ∀ q : ℕ, q.Prime → q ∣ n' → 7 ≤ q := fun q hq hqdvd ↦
        hn q hq (hqdvd.trans hn'dvd)
      have hΩ' : Ω n' = k := by
        have hmul : p * n' = n := Nat.mul_div_cancel' hdvd
        have hcard : Ω (p * n') = Ω p + Ω n' :=
          ArithmeticFunction.cardFactors_mul hp_prime.ne_zero hn'0
        rw [hmul, hΩ, ArithmeticFunction.cardFactors_apply_prime hp_prime] at hcard
        omega
      let T' : List (ZMod n') := T.map fun x ↦ ((x.val / p : ℕ) : ZMod n')
      have hT'_len : T'.length = 3 ^ k := by simpa [T'] using hT_len
      have hT'_consec := ih n' hn' hΩ' T' hT'_len
      exact (ZMod.hasWeightedConsecZeroSum_unitPowSet_of_dvd_val hn0 hdvd hT_dvd hT'_consec).mono
        hT_inf

/-- Upper bound on `C_{U(n)^2}(n)`: if every prime divisor of `n` is at least `7`, then
`C_{U(n)^2}(n) ≤ 3 ^ Ω(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_two_le_of_prime_ge_seven {n : ℕ}
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 2) ≤ 3 ^ Ω n := by
  have hn0 : n ≠ 0 := fun h0 ↦ by have := hn 2 Nat.prime_two (h0 ▸ dvd_zero 2); omega
  have : NeZero n := ⟨hn0⟩
  rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 2)]
  refine ⟨by positivity, fun S hS ↦ ?_⟩
  exact hasWeightedConsecZeroSum_unitPowSet_two_of_length_eq (Ω n) n hn rfl S hS

/-- Exact evaluation of `C_{U(n)^2}(n)`: if every prime divisor of `n` is at least `7`, then
`C_{U(n)^2}(n) = 3 ^ Ω(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven {n : ℕ}
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 2) = 3 ^ Ω n := by
  have hodd : Odd n := Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ by
    have h72 := hn 2 Nat.prime_two ⟨m, by omega⟩
    omega
  have hge : 3 ^ Ω n ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 2) := by
    simpa using weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul (n := n) (m := n) 0
      hodd (by simp)
  exact le_antisymm (weightedConsecZeroSum_unitPowSet_two_le_of_prime_ge_seven hn) hge

/-- Authentic composite witnesses for `C_{U(n)^2}(n)`: `C_{U(77)^2}(77) = 9`,
`C_{U(343)^2}(343) = 27`, and `36 ≤ C_{U(60)^2}(60)`. -/
theorem quadratic_unitPowSet_composite_witnesses :
    Module.weightedConsecZeroSum (ZMod 77) (ZMod 77) (ZMod.unitPowSet 77 2) = 9 ∧
      Module.weightedConsecZeroSum (ZMod 343) (ZMod 343) (ZMod.unitPowSet 343 2) = 27 ∧
      36 ≤ Module.weightedConsecZeroSum (ZMod 60) (ZMod 60) (ZMod.unitPowSet 60 2) := by
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have h77_primes : ∀ p : ℕ, p.Prime → p ∣ 77 → 7 ≤ p := by
    intro p hp hdvd
    rw [show (77 : ℕ) = 7 * 11 by decide] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | h11
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp h7]
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp11).mp h11]; omega
  have h343_primes : ∀ p : ℕ, p.Prime → p ∣ 343 → 7 ≤ p := by
    intro p hp hdvd
    rw [show (343 : ℕ) = 7 ^ 3 by decide] at hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp (hp.dvd_of_dvd_pow hdvd)]
  have hΩ77 : Ω (77 : ℕ) = 2 := by
    rw [show (77 : ℕ) = 7 * 11 by decide,
      ArithmeticFunction.cardFactors_mul hp7.ne_zero hp11.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp7,
      ArithmeticFunction.cardFactors_apply_prime hp11]
  have hΩ343 : Ω (343 : ℕ) = 3 := by
    rw [show (343 : ℕ) = 7 * (7 * 7) by decide,
      ArithmeticFunction.cardFactors_mul hp7.ne_zero (by decide),
      ArithmeticFunction.cardFactors_mul hp7.ne_zero hp7.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp7]
  have hΩ15 : Ω (15 : ℕ) = 2 := by
    rw [show (15 : ℕ) = 3 * 5 by decide,
      ArithmeticFunction.cardFactors_mul hp3.ne_zero hp5.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp3,
      ArithmeticFunction.cardFactors_apply_prime hp5]
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven h77_primes, hΩ77]; decide
  · rw [weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven h343_primes, hΩ343]; decide
  · have h60 := weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul (n := 60) (m := 15) 2
      (by decide) (by decide)
    rw [hΩ15] at h60
    exact h60

end CompositeQuadratic

end Papers.arxiv_2110_02539

end
