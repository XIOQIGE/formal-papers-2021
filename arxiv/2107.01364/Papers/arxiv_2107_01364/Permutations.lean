module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Gilula,
   "A Class of Simple Rearrangements of the Alternating Harmonic Series", arXiv:2107.01364 (v1),
   https://arxiv.org/abs/2107.01364, Amer. Math. Monthly 125 (2018), no. 3, 245-256,
   doi:10.1080/00029890.2017.1409571. Original paper copyright (c) 2018 Maxim Gilula, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.PNat.Interval
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Ring

/-!
# Residue-Class Permutations and Block Decompositions

Formalizes the residue-class swap maps, cyclic order-`m` residue-class permutations,
Chinese Remainder Theorem disjointness criteria, sharpness counterexamples, involutive
partial-sum difference identity, and `2 * ∏ a_i` block-sum decompositions from
Maxim Gilula, *A Class of Simple Rearrangements of the Alternating Harmonic Series*
(`arXiv:2107.01364v1`).

## Main declarations
- `Papers.arxiv_2107_01364.residueSwapInt`, `Papers.arxiv_2107_01364.residueSwapMap`,
  `Papers.arxiv_2107_01364.residueSwapPerm`, `Papers.arxiv_2107_01364.orderOf_residueSwapPerm`:
  two-class swap map, CRT disjointness criterion `modEq_and_modEq_iff_gcd_dvd`, permutation
  bundling, and proof of order `2`.
- `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff`,
  `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff_of_ne`,
  `Papers.arxiv_2107_01364.bijective_residueSwapMap_two_one_two_one`,
  `Papers.arxiv_2107_01364.gcd_two_two_dvd_one_sub_one`,
  `Papers.arxiv_2107_01364.residueSwapInt_two_three_four_two_one`,
  `Papers.arxiv_2107_01364.not_bijective_residueSwapMap_two_three_four_two`: exact bijectivity
  criterion and sharpness witnesses.
- `Papers.arxiv_2107_01364.introSwapPerm`: introductory `(2, 1, 4, 2)` permutation and its
  explicit action on `2k + 1`, `4k + 2`, and `4k + 4`.
- `Papers.arxiv_2107_01364.cyclicResidueMap`, `Papers.arxiv_2107_01364.cyclicResiduePerm`,
  `Papers.arxiv_2107_01364.orderOf_cyclicResiduePerm`: general order-`m` cyclic residue-class
  permutations.
- `Papers.arxiv_2107_01364.sum_Icc_sub_sum_Icc_perm_eq_sum_filter_lt`,
  `Papers.arxiv_2107_01364.sum_range_sub_sum_range_perm_eq_sum_filter_lt`,
  `Papers.arxiv_2107_01364.sum_Icc_nat_sub_sum_Icc_nat_perm_eq_sum_filter_lt`,
  `Papers.arxiv_2107_01364.sum_block_cyclicResiduePerm`,
  `Papers.arxiv_2107_01364.sum_block_cyclicResiduePerm_paired`,
  `Papers.arxiv_2107_01364.sum_block_residueSwapPerm`: involutive partial-sum difference identity
  and block-sum decompositions.

## Source correspondence
- Two-class swap map and permutation: introductory display and main theorem definition
  (`main.tex`, lines 68--72, 117--128).
- Sharpness examples for `b < a` and `(a, b) = (c, d)`: remarks following main theorem
  (`main.tex`, line 128).
- Intro `(2, 1, 4, 2)` permutation: Section 1 (`lines 73, 76--82`).
- Involutive partial-sum identity: Section 2.2(A), equation (1) (`lines 211--213`).
- `2 * a * c` block decomposition: Section 2.3 (`lines 261--281`).
- Order-`m` cyclic residue-class permutations: Section 2.4 (`lines 328--347`).

## Formalization notes
- The informal remark following the main two-class theorem (`line 128`) asserts that `b < a`
  and `d < c` are artificial and that `gcd(a, c) ∤ d - b` is necessary and sufficient for
  bijectivity. When `b ≥ a`, the integer formula leaves `ℕ+` (e.g.,
  `residueSwapInt 2 3 4 2 1 = -2`) and the `ℕ+` truncated map fails injectivity (`1` and `3`
  both map to `2` under `residueSwapMap 2 3 4 2`), and when `(a, b) = (c, d)` (e.g.,
  `(2, 1, 2, 1)`), the map is the identity (hence bijective) even though `gcd(a, c) ∣ d - b`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01364

/-! ### Helper arithmetic lemmas -/

private lemma le_of_modEq_of_lt {a b n : ℕ} (hb : b < a) (h : n ≡ b [MOD a]) : b ≤ n := by
  have hmod : n % a = b := Eq.trans h (Nat.mod_eq_of_lt hb)
  calc
    b = n % a := hmod.symm
    _ ≤ n := Nat.mod_le n a

private lemma dvd_sub_of_modEq_of_lt {a b n : ℕ} (hb : b < a) (h : n ≡ b [MOD a]) :
    a ∣ n - b :=
  (Nat.modEq_iff_dvd' (le_of_modEq_of_lt hb h)).mp h.symm

private lemma mul_div_sub_add_eq {a b n : ℕ} (hb : b < a) (h : n ≡ b [MOD a]) :
    a * ((n - b) / a) + b = n := by
  rw [Nat.mul_div_cancel' (dvd_sub_of_modEq_of_lt hb h),
    Nat.sub_add_cancel (le_of_modEq_of_lt hb h)]

private lemma mul_add_sub_div {a b q : ℕ} (ha : 0 < a) :
    (a * q + b - b) / a = q := by
  rw [Nat.add_sub_cancel, Nat.mul_div_right q ha]

private lemma mul_add_modEq (a b q : ℕ) : a * q + b ≡ b [MOD a] :=
  Nat.ModEq.modulus_mul_add

/-! ### Two-class swap map and CRT criterion -/

/-- Integer-valued two-class residue swap formula on `ℤ`. -/
def residueSwapInt (a b c d : ℕ+) (n : ℤ) : ℤ :=
  if n ≡ (b : ℤ) [ZMOD a] then (c : ℤ) * ((n - b) / a) + d
  else if n ≡ (d : ℤ) [ZMOD c] then (a : ℤ) * ((n - d) / c) + b
  else n

/-- Defining equation for `residueSwapInt`. -/
theorem residueSwapInt_def (a b c d : ℕ+) (n : ℤ) :
    residueSwapInt a b c d n =
      if n ≡ (b : ℤ) [ZMOD a] then (c : ℤ) * ((n - b) / a) + d
      else if n ≡ (d : ℤ) [ZMOD c] then (a : ℤ) * ((n - d) / c) + b
      else n :=
  rfl

/-- Two-class residue swap map on `ℕ+`. -/
def residueSwapMap (a b c d n : ℕ+) : ℕ+ :=
  if (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] then
    (⟨(c : ℕ) * (((n : ℕ) - b) / a) + d, Nat.add_pos_right _ d.pos⟩ : ℕ+)
  else if (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)] then
    (⟨(a : ℕ) * (((n : ℕ) - d) / c) + b, Nat.add_pos_right _ b.pos⟩ : ℕ+)
  else n

/-- Defining equation for `residueSwapMap`. -/
theorem residueSwapMap_def (a b c d n : ℕ+) :
    residueSwapMap a b c d n =
      if (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] then
        (⟨(c : ℕ) * (((n : ℕ) - b) / a) + d, Nat.add_pos_right _ d.pos⟩ : ℕ+)
      else if (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)] then
        (⟨(a : ℕ) * (((n : ℕ) - d) / c) + b, Nat.add_pos_right _ b.pos⟩ : ℕ+)
      else n :=
  rfl

/-- Evaluation of `residueSwapMap` on the first residue class `n ≡ b [MOD a]`. -/
theorem residueSwapMap_of_modEq_left {a b c d n : ℕ+}
    (h : (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]) :
    residueSwapMap a b c d n =
      (⟨(c : ℕ) * (((n : ℕ) - b) / a) + d, Nat.add_pos_right _ d.pos⟩ : ℕ+) := by
  rw [residueSwapMap_def, ite_eq_left h]

/-- Evaluation of `residueSwapMap` on the second residue class when outside the first. -/
theorem residueSwapMap_of_modEq_right {a b c d n : ℕ+}
    (h1 : ¬ (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)])
    (h2 : (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]) :
    residueSwapMap a b c d n =
      (⟨(a : ℕ) * (((n : ℕ) - d) / c) + b, Nat.add_pos_right _ b.pos⟩ : ℕ+) := by
  rw [residueSwapMap_def]
  simp [h1, h2]
  rfl

/-- Evaluation of `residueSwapMap` outside both residue classes. -/
theorem residueSwapMap_of_not_modEq {a b c d n : ℕ+}
    (h1 : ¬ (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)])
    (h2 : ¬ (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]) :
    residueSwapMap a b c d n = n := by
  rw [residueSwapMap_def]
  simp [h1, h2]

/-- When `(a, b) = (c, d)` with `b < a`, `residueSwapMap a b a b` fixes every `n : ℕ+`. -/
@[simp]
theorem residueSwapMap_self_apply {a b : ℕ+} (hb : b < a) (n : ℕ+) :
    residueSwapMap a b a b n = n := by
  by_cases h : (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]
  · rw [residueSwapMap_of_modEq_left h]
    exact PNat.eq (mul_div_sub_add_eq hb h)
  · rw [residueSwapMap_of_not_modEq h h]

/-- When `(a, b) = (c, d)` with `b < a`, `residueSwapMap a b a b` is the identity function. -/
theorem residueSwapMap_eq_id_of_eq {a b : ℕ+} (hb : b < a) :
    residueSwapMap a b a b = id :=
  funext (residueSwapMap_self_apply hb)

/-- Agreement of `residueSwapInt` and `residueSwapMap` on `ℕ+` when `b < a` and `d < c`. -/
theorem residueSwapInt_coe_eq_residueSwapMap {a b c d : ℕ+} (hb : b < a) (hd : d < c)
    (n : ℕ+) : residueSwapInt a b c d (n : ℤ) = (residueSwapMap a b c d n : ℤ) := by
  rw [residueSwapInt_def, residueSwapMap_def]
  have hmod1 : ((n : ℤ) ≡ (b : ℤ) [ZMOD a]) ↔ ((n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]) :=
    Int.natCast_modEq_iff
  have hmod2 : ((n : ℤ) ≡ (d : ℤ) [ZMOD c]) ↔ ((n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]) :=
    Int.natCast_modEq_iff
  by_cases h1 : (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]
  · rw [ite_eq_left (hmod1.mpr h1)]
    have hmap : residueSwapMap a b c d n =
        (⟨(c : ℕ) * (((n : ℕ) - b) / a) + d, Nat.add_pos_right _ d.pos⟩ : ℕ+) :=
      residueSwapMap_of_modEq_left h1
    rw [← residueSwapMap_def, hmap, PNat.mk_coe]
    have hle : (b : ℕ) ≤ n := le_of_modEq_of_lt hb h1
    push_cast [hle]
    rfl
  · by_cases h2 : (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]
    · rw [ite_eq_right (mt hmod1.mp h1), ite_eq_left (hmod2.mpr h2)]
      have hmap : residueSwapMap a b c d n =
          (⟨(a : ℕ) * (((n : ℕ) - d) / c) + b, Nat.add_pos_right _ b.pos⟩ : ℕ+) :=
        residueSwapMap_of_modEq_right h1 h2
      rw [← residueSwapMap_def, hmap, PNat.mk_coe]
      have hle : (d : ℕ) ≤ n := le_of_modEq_of_lt hd h2
      push_cast [hle]
      rfl
    · rw [ite_eq_right (mt hmod1.mp h1), ite_eq_right (mt hmod2.mp h2),
        ← residueSwapMap_def, residueSwapMap_of_not_modEq h1 h2]

/-- Chinese Remainder Theorem characterization of overlapping residue classes in `ℕ+`. -/
theorem modEq_and_modEq_iff_gcd_dvd (a b c d : ℕ+) :
    (∃ n : ℕ+, (n : ℕ) ≡ b [MOD a] ∧ (n : ℕ) ≡ d [MOD c]) ↔
      (Nat.gcd a c : ℤ) ∣ (d : ℤ) - b := by
  constructor
  · rintro ⟨n, hn1, hn2⟩
    have hb : (n : ℕ) ≡ b [MOD Nat.gcd a c] := hn1.of_dvd (Nat.gcd_dvd_left a c)
    have hd : (n : ℕ) ≡ d [MOD Nat.gcd a c] := hn2.of_dvd (Nat.gcd_dvd_right a c)
    exact Nat.modEq_iff_dvd.mp (hb.symm.trans hd)
  · intro hdvd
    have hmod : (b : ℕ) ≡ d [MOD Nat.gcd a c] := Nat.modEq_iff_dvd.mpr hdvd
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' hmod
    refine ⟨⟨k + (a : ℕ) * c, Nat.add_pos_right _ (Nat.mul_pos a.pos c.pos)⟩, ?_, ?_⟩
    · simpa [PNat.mk_coe] using hk1
    · simpa [PNat.mk_coe] using hk2

/-- Under `b < a`, `d < c`, and `gcd a c ∤ d - b`, `residueSwapMap a b c d` is an involution. -/
theorem residueSwapMap_involutive {a b c d : ℕ+} (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    Function.Involutive (residueSwapMap a b c d) := by
  intro n
  have hdisj : ∀ m : ℕ+,
      ¬ ((m : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] ∧ (m : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]) := by
    intro m hm
    exact hndvd ((modEq_and_modEq_iff_gcd_dvd a b c d).mp ⟨m, hm⟩)
  by_cases h1 : (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]
  · rw [residueSwapMap_of_modEq_left h1]
    set m : ℕ+ := ⟨(c : ℕ) * (((n : ℕ) - b) / a) + d, Nat.add_pos_right _ d.pos⟩
    have hm2 : (m : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)] := mul_add_modEq _ _ _
    have hm1 : ¬ (m : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] := fun hm1 ↦ hdisj m ⟨hm1, hm2⟩
    rw [residueSwapMap_of_modEq_right hm1 hm2]
    apply PNat.eq
    have hdiv : ((m : ℕ) - d) / c = ((n : ℕ) - b) / a := by
      simp only [m, PNat.mk_coe]
      exact mul_add_sub_div c.pos
    rw [PNat.mk_coe, hdiv]
    exact mul_div_sub_add_eq hb h1
  · by_cases h2 : (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]
    · rw [residueSwapMap_of_modEq_right h1 h2]
      set m : ℕ+ := ⟨(a : ℕ) * (((n : ℕ) - d) / c) + b, Nat.add_pos_right _ b.pos⟩
      have hm1 : (m : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] := mul_add_modEq _ _ _
      rw [residueSwapMap_of_modEq_left hm1]
      apply PNat.eq
      have hdiv : ((m : ℕ) - b) / a = ((n : ℕ) - d) / c := by
        simp only [m, PNat.mk_coe]
        exact mul_add_sub_div a.pos
      rw [PNat.mk_coe, hdiv]
      exact mul_div_sub_add_eq hd h2
    · rw [residueSwapMap_of_not_modEq h1 h2, residueSwapMap_of_not_modEq h1 h2]

/-- Two-class residue swap permutation on `ℕ+` when `b < a`, `d < c`, and `gcd a c ∤ d - b`. -/
def residueSwapPerm (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) : Equiv.Perm ℕ+ :=
  (residueSwapMap_involutive hb hd hndvd).toPerm

/-- Pointwise evaluation of `residueSwapPerm`. -/
@[simp]
theorem residueSwapPerm_apply (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) (n : ℕ+) :
    residueSwapPerm a b c d hb hd hndvd n = residueSwapMap a b c d n :=
  rfl

/-- `residueSwapPerm` is an involution. -/
theorem residueSwapPerm_involutive (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    Function.Involutive (residueSwapPerm a b c d hb hd hndvd) :=
  residueSwapMap_involutive hb hd hndvd

/-- `residueSwapPerm` equals its own inverse. -/
@[simp]
theorem residueSwapPerm_symm (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    (residueSwapPerm a b c d hb hd hndvd).symm = residueSwapPerm a b c d hb hd hndvd :=
  rfl

/-- Every admissible two-class swap permutation `residueSwapPerm` has order `2`. -/
theorem orderOf_residueSwapPerm (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    orderOf (residueSwapPerm a b c d hb hd hndvd) = 2 := by
  have hsq : residueSwapPerm a b c d hb hd hndvd ^ 2 = 1 := by
    ext n
    simp only [Equiv.Perm.coe_pow, Function.iterate_succ, Function.iterate_zero,
      Function.id_comp, Function.comp_apply, Equiv.Perm.one_apply, residueSwapPerm_apply]
    exact residueSwapMap_involutive hb hd hndvd n
  have hne : residueSwapPerm a b c d hb hd hndvd ≠ 1 := by
    intro heq
    have hval := congrArg (fun p : Equiv.Perm ℕ+ ↦ (p b : ℕ)) heq
    simp only [residueSwapPerm_apply, Equiv.Perm.one_apply] at hval
    rw [residueSwapMap_of_modEq_left (Nat.ModEq.refl _)] at hval
    have hdb : d = b := PNat.eq (by simpa using hval)
    apply hndvd
    rw [hdb, sub_self]
    exact dvd_zero _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime hsq hne

/-! ### Sharpness and boundary lemmas -/

/-- When `(a, b) = (c, d) = (2, 1)`, `residueSwapMap 2 1 2 1` is bijective (it is the identity). -/
theorem bijective_residueSwapMap_two_one_two_one :
    Function.Bijective (residueSwapMap 2 1 2 1) := by
  rw [residueSwapMap_eq_id_of_eq (by decide)]
  exact Function.bijective_id

/-- For `(2, 1, 2, 1)`, `gcd 2 2` divides `1 - 1`, showing the divisibility condition is not
necessary for bijectivity when `(a, b) = (c, d)`. -/
theorem gcd_two_two_dvd_one_sub_one : (Nat.gcd 2 2 : ℤ) ∣ (1 : ℤ) - 1 := by
  decide

/-- When `b ≥ a`, `residueSwapInt` can leave `ℕ+` even though `gcd a c ∤ d - b`. -/
theorem residueSwapInt_two_three_four_two_one :
    residueSwapInt 2 3 4 2 1 = -2 := by
  decide

/-- When `b ≥ a`, the `ℕ+` truncated swap map `residueSwapMap 2 3 4 2` fails injectivity (`1`
and `3` both map to `2`), hence fails bijectivity even though `gcd 2 4 ∤ 2 - 3`. -/
theorem not_bijective_residueSwapMap_two_three_four_two :
    ¬ Function.Bijective (residueSwapMap 2 3 4 2) := by
  intro hbij
  have h1 : residueSwapMap 2 3 4 2 1 = 2 := by decide
  have h3 : residueSwapMap 2 3 4 2 3 = 2 := by decide
  have heq : (1 : ℕ+) = 3 := hbij.injective (h1.trans h3.symm)
  exact (by decide : (1 : ℕ+) ≠ 3) heq

/-- Exact bijectivity characterization of `residueSwapMap a b c d` when `b < a` and `d < c`. -/
theorem bijective_residueSwapMap_iff {a b c d : ℕ+} (hb : b < a) (hd : d < c) :
    Function.Bijective (residueSwapMap a b c d) ↔
      ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b) ∨ (a = c ∧ b = d) := by
  constructor
  · intro hbij
    rw [Classical.or_iff_not_imp_left]
    push Not
    intro hdvd
    let A : ℕ → Prop := fun k ↦ (c : ℕ) * k + d ≡ b [MOD (a : ℕ)]
    let B : ℕ → Prop := fun k ↦ (a : ℕ) * k + b ≡ d [MOD (c : ℕ)]
    have hAB : ∀ k, A k → B k := by
      intro k hk
      let y : ℕ+ := ⟨(a : ℕ) * k + b, Nat.add_pos_right _ b.pos⟩
      obtain ⟨x, hx⟩ := hbij.surjective y
      by_cases h1 : (x : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]
      · rw [residueSwapMap_of_modEq_left h1] at hx
        have hy : (a : ℕ) * k + b = (c : ℕ) * (((x : ℕ) - b) / a) + d := by
          simpa [y] using (congrArg PNat.val hx).symm
        change (a : ℕ) * k + b ≡ d [MOD (c : ℕ)]
        rw [hy]
        exact mul_add_modEq _ _ _
      · by_cases h2 : (x : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]
        · rw [residueSwapMap_of_modEq_right h1 h2] at hx
          let m := ((x : ℕ) - d) / c
          have hxm : (a : ℕ) * m + b = (a : ℕ) * k + b := by
            simpa [y, m] using congrArg PNat.val hx
          have hmk : m = k := Nat.mul_left_cancel a.pos (Nat.add_right_cancel hxm)
          have hxk : (x : ℕ) = (c : ℕ) * k + d := by
            rw [← hmk]
            exact (mul_div_sub_add_eq hd h2).symm
          exfalso
          apply h1
          rw [hxk]
          exact hk
        · rw [residueSwapMap_of_not_modEq h1 h2] at hx
          exfalso
          apply h1
          have hxy : (x : ℕ) = (a : ℕ) * k + b := by
            simpa [y] using congrArg PNat.val hx
          rw [hxy]
          exact mul_add_modEq _ _ _
    have hBA : ∀ k, B k → A k := by
      intro k hk
      by_contra hnot
      let x1 : ℕ+ := ⟨(c : ℕ) * k + d, Nat.add_pos_right _ d.pos⟩
      have hx1_mod2 : (x1 : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)] := mul_add_modEq _ _ _
      have hx1_not1 : ¬ (x1 : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] := hnot
      have hfx1 : residueSwapMap a b c d x1 =
          ⟨(a : ℕ) * k + b, Nat.add_pos_right _ b.pos⟩ := by
        rw [residueSwapMap_of_modEq_right hx1_not1 hx1_mod2]
        apply PNat.eq
        simp only [x1, PNat.mk_coe, mul_add_sub_div c.pos]
      let m := ((a : ℕ) * k + b - d) / c
      have hm : (c : ℕ) * m + d = (a : ℕ) * k + b := mul_div_sub_add_eq hd hk
      let x2 : ℕ+ := ⟨(a : ℕ) * m + b, Nat.add_pos_right _ b.pos⟩
      have hx2_mod1 : (x2 : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] := mul_add_modEq _ _ _
      have hfx2 : residueSwapMap a b c d x2 =
          ⟨(a : ℕ) * k + b, Nat.add_pos_right _ b.pos⟩ := by
        rw [residueSwapMap_of_modEq_left hx2_mod1]
        apply PNat.eq
        simp only [x2, PNat.mk_coe, mul_add_sub_div a.pos]
        exact hm
      have hx12 : x1 = x2 := hbij.injective (hfx1.trans hfx2.symm)
      have hval : (x1 : ℕ) = (x2 : ℕ) := congrArg PNat.val hx12
      apply hx1_not1
      rw [hval]
      exact hx2_mod1
    obtain ⟨n, hn1, hn2⟩ := (modEq_and_modEq_iff_gcd_dvd a b c d).mpr hdvd
    let k0 := ((n : ℕ) - d) / c
    have hk0A : A k0 := by
      have hnk0 : (c : ℕ) * k0 + d = n := mul_div_sub_add_eq hd hn2
      change (c : ℕ) * k0 + d ≡ (b : ℕ) [MOD (a : ℕ)]
      rw [hnk0]
      exact hn1
    have hk0B : B k0 := hAB k0 hk0A
    let g := Nat.gcd a c
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
    let a' := (a : ℕ) / g
    let c' := (c : ℕ) / g
    have ha'g : a' * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
    have hc'g : c' * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
    have hcop : Nat.Coprime a' c' := Nat.coprime_div_gcd_div_gcd hg
    have hac_eq : (a : ℕ) * c' = a' * c := by
      calc
        (a : ℕ) * c' = (a' * g) * c' := by rw [ha'g]
        _ = a' * (c' * g) := by ring
        _ = a' * c := by rw [hc'g]
    have hca_eq : (c : ℕ) * a' = c' * a := by
      calc
        (c : ℕ) * a' = (c' * g) * a' := by rw [hc'g]
        _ = c' * (a' * g) := by ring
        _ = c' * a := by rw [ha'g]
    have hBk0' : B (k0 + c') := by
      change (a : ℕ) * (k0 + c') + b ≡ d [MOD (c : ℕ)]
      rw [Nat.mul_add, hac_eq, add_right_comm, add_comm ((a : ℕ) * k0 + b)]
      simpa using hk0B
    have hAk0' : A (k0 + c') := hBA (k0 + c') hBk0'
    have hdvd_a : (a : ℕ) ∣ (c : ℕ) * c' := by
      have h1 : (c : ℕ) * k0 + d + (c : ℕ) * c' ≡ (c : ℕ) * k0 + d [MOD (a : ℕ)] := by
        have hstep : (c : ℕ) * k0 + d + (c : ℕ) * c' ≡ b [MOD (a : ℕ)] := by
          have := hAk0'
          dsimp [A] at this
          rwa [Nat.mul_add, add_right_comm] at this
        exact hstep.trans hk0A.symm
      exact Nat.add_modEq_left_iff.mp h1
    have ha'_dvd : a' ∣ c' * c' := by
      have hcc : (c : ℕ) * c' = (c' * c') * g := by
        rw [← hc'g]
        ring
      rw [← ha'g, hcc] at hdvd_a
      exact (Nat.mul_dvd_mul_iff_right hg).mp hdvd_a
    have ha'1 : a' = 1 := Nat.dvd_one.mp ((hcop.mul_right hcop).dvd_of_dvd_mul_left
      (by simpa [mul_one] using ha'_dvd))
    have hAk0'' : A (k0 + a') := by
      change (c : ℕ) * (k0 + a') + d ≡ b [MOD (a : ℕ)]
      rw [Nat.mul_add, hca_eq, add_right_comm, add_comm ((c : ℕ) * k0 + d)]
      simpa using hk0A
    have hBk0'' : B (k0 + a') := hAB (k0 + a') hAk0''
    have hdvd_c : (c : ℕ) ∣ (a : ℕ) * a' := by
      have h1 : (a : ℕ) * k0 + b + (a : ℕ) * a' ≡ (a : ℕ) * k0 + b [MOD (c : ℕ)] := by
        have hstep : (a : ℕ) * k0 + b + (a : ℕ) * a' ≡ d [MOD (c : ℕ)] := by
          have := hBk0''
          dsimp [B] at this
          rwa [Nat.mul_add, add_right_comm] at this
        exact hstep.trans hk0B.symm
      exact Nat.add_modEq_left_iff.mp h1
    have hc'_dvd : c' ∣ a' * a' := by
      have haa : (a : ℕ) * a' = (a' * a') * g := by
        rw [← ha'g]
        ring
      rw [← hc'g, haa] at hdvd_c
      exact (Nat.mul_dvd_mul_iff_right hg).mp hdvd_c
    have hc'1 : c' = 1 := Nat.dvd_one.mp ((hcop.symm.mul_right hcop.symm).dvd_of_dvd_mul_left
      (by simpa [mul_one] using hc'_dvd))
    have hac : a = c := PNat.eq (by rw [← ha'g, ← hc'g, ha'1, hc'1])
    refine ⟨hac, ?_⟩
    have hgdvd : (a : ℤ) ∣ (d : ℤ) - b := by
      simpa [g, hac, Nat.gcd_self] using hdvd
    have habs : |(d : ℤ) - b| < a := by
      have hba : (b : ℤ) < a := by exact_mod_cast hb
      have hdc : (d : ℤ) < a := by exact_mod_cast hac ▸ hd
      have hb0 : (0 : ℤ) < b := by exact_mod_cast b.pos
      have hd0 : (0 : ℤ) < d := by exact_mod_cast d.pos
      exact abs_lt.mpr ⟨by lia, by lia⟩
    have hdiff0 : (d : ℤ) - b = 0 := Int.eq_zero_of_abs_lt_dvd hgdvd habs
    exact PNat.eq (by lia)
  · rintro (hndvd | ⟨rfl, rfl⟩)
    · exact (residueSwapMap_involutive hb hd hndvd).bijective
    · rw [residueSwapMap_eq_id_of_eq hb]
      exact Function.bijective_id

/-- For distinct pairs `(a, b) ≠ (c, d)` with `b < a` and `d < c`, `residueSwapMap a b c d` is
bijective iff `gcd a c ∤ d - b`. -/
theorem bijective_residueSwapMap_iff_of_ne {a b c d : ℕ+} (hb : b < a) (hd : d < c)
    (hne : (a, b) ≠ (c, d)) :
    Function.Bijective (residueSwapMap a b c d) ↔
      ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b) := by
  rw [bijective_residueSwapMap_iff hb hd]
  have hnot : ¬ (a = c ∧ b = d) := fun ⟨hac, hbd⟩ ↦ hne (Prod.ext hac hbd)
  exact or_iff_left hnot

/-! ### Introductory `(2, 1, 4, 2)` permutation -/

/-- Introductory permutation swapping odd positive integers with their doubles. -/
def introSwapPerm : Equiv.Perm ℕ+ :=
  residueSwapPerm 2 1 4 2 (by decide) (by decide) (by decide)

/-- Defining equation for `introSwapPerm`. -/
theorem introSwapPerm_def :
    introSwapPerm = residueSwapPerm 2 1 4 2 (by decide) (by decide) (by decide) :=
  rfl

/-- Pointwise evaluation of `introSwapPerm`. -/
@[simp]
theorem introSwapPerm_apply (n : ℕ+) :
    introSwapPerm n = residueSwapMap 2 1 4 2 n :=
  rfl

/-- `introSwapPerm` doubles every odd positive integer `2k + 1`. -/
theorem introSwapPerm_two_mul_add_one (k : ℕ) :
    introSwapPerm (⟨2 * k + 1, Nat.succ_pos _⟩ : ℕ+) = (⟨4 * k + 2, Nat.succ_pos _⟩ : ℕ+) := by
  have h0 := introSwapPerm_apply (⟨2 * k + 1, Nat.succ_pos _⟩ : ℕ+)
  have h1 := residueSwapMap_of_modEq_left (a := 2) (b := 1) (c := 4) (d := 2)
    (n := (⟨2 * k + 1, Nat.succ_pos _⟩ : ℕ+)) (by simp [Nat.ModEq])
  rw [h0, h1]
  apply PNat.eq
  simp only [PNat.mk_coe, PNat.val_ofNat]
  omega

/-- `introSwapPerm` halves every positive integer of the form `4k + 2`. -/
theorem introSwapPerm_four_mul_add_two (k : ℕ) :
    introSwapPerm (⟨4 * k + 2, Nat.succ_pos _⟩ : ℕ+) = (⟨2 * k + 1, Nat.succ_pos _⟩ : ℕ+) := by
  have h0 := introSwapPerm_apply (⟨4 * k + 2, Nat.succ_pos _⟩ : ℕ+)
  have h1 := residueSwapMap_of_modEq_right (a := 2) (b := 1) (c := 4) (d := 2)
    (n := (⟨4 * k + 2, Nat.succ_pos _⟩ : ℕ+))
    (by simp only [PNat.mk_coe, PNat.val_ofNat, Nat.ModEq]; omega)
    (by simp only [PNat.mk_coe, PNat.val_ofNat, Nat.ModEq]; omega)
  rw [h0, h1]
  apply PNat.eq
  simp only [PNat.mk_coe, PNat.val_ofNat]
  omega

/-- `introSwapPerm` fixes every positive integer divisible by `4`. -/
theorem introSwapPerm_four_mul_add_four (k : ℕ) :
    introSwapPerm (⟨4 * k + 4, Nat.succ_pos _⟩ : ℕ+) = (⟨4 * k + 4, Nat.succ_pos _⟩ : ℕ+) := by
  have h0 := introSwapPerm_apply (⟨4 * k + 4, Nat.succ_pos _⟩ : ℕ+)
  have h1 := residueSwapMap_of_not_modEq (a := 2) (b := 1) (c := 4) (d := 2)
    (n := (⟨4 * k + 4, Nat.succ_pos _⟩ : ℕ+))
    (by simp only [PNat.mk_coe, PNat.val_ofNat, Nat.ModEq]; omega)
    (by simp only [PNat.mk_coe, PNat.val_ofNat, Nat.ModEq]; omega)
  exact h0.trans h1

/-- `introSwapPerm` has order `2`. -/
theorem orderOf_introSwapPerm : orderOf introSwapPerm = 2 :=
  orderOf_residueSwapPerm 2 1 4 2 (by decide) (by decide) (by decide)

/-- `introSwapPerm` is an involution. -/
theorem introSwapPerm_involutive : Function.Involutive introSwapPerm :=
  residueSwapPerm_involutive 2 1 4 2 (by decide) (by decide) (by decide)

/-- `introSwapPerm` doubles every odd positive integer. -/
theorem introSwapPerm_of_mod_two_eq_one {n : ℕ+} (h : (n : ℕ) % 2 = 1) :
    introSwapPerm n = 2 * n := by
  have h0 := introSwapPerm_apply n
  have h1 := residueSwapMap_of_modEq_left (a := 2) (b := 1) (c := 4) (d := 2) (n := n)
    (by simpa [Nat.ModEq] using h)
  rw [h0, h1]
  apply PNat.eq
  simp only [PNat.mk_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

/-- `introSwapPerm` halves every positive integer congruent to `2` modulo `4`. -/
theorem introSwapPerm_of_mod_four_eq_two {n : ℕ+} (h : (n : ℕ) % 4 = 2) :
    (introSwapPerm n : ℕ) = (n : ℕ) / 2 := by
  have h0 := introSwapPerm_apply n
  have h1 := residueSwapMap_of_modEq_right (a := 2) (b := 1) (c := 4) (d := 2) (n := n)
    (by simp only [PNat.val_ofNat, Nat.ModEq]; omega)
    (by simp only [PNat.val_ofNat, Nat.ModEq]; omega)
  rw [h0, h1, PNat.mk_coe]
  simp only [PNat.val_ofNat]
  omega

/-- `introSwapPerm` fixes every positive integer divisible by `4`. -/
theorem introSwapPerm_of_mod_four_eq_zero {n : ℕ+} (h : (n : ℕ) % 4 = 0) :
    introSwapPerm n = n := by
  have h0 := introSwapPerm_apply n
  have h1 := residueSwapMap_of_not_modEq (a := 2) (b := 1) (c := 4) (d := 2) (n := n)
    (by simp only [PNat.val_ofNat, Nat.ModEq]; omega)
    (by simp only [PNat.val_ofNat, Nat.ModEq]; omega)
  exact h0.trans h1

/-! ### General order-`m` cyclic residue-class permutations -/

/-- Cyclic successor index on `Fin m`. -/
def cyclicNextIdx {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Defining equation for `cyclicNextIdx`. -/
theorem cyclicNextIdx_def {m : ℕ} (i : Fin m) :
    cyclicNextIdx i = ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
  rfl

/-- Cyclic predecessor index on `Fin m`. -/
def cyclicPrevIdx {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Defining equation for `cyclicPrevIdx`. -/
theorem cyclicPrevIdx_def {m : ℕ} (i : Fin m) :
    cyclicPrevIdx i = ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
  rfl

/-- When `m` is nonzero, `cyclicNextIdx i` coincides with `i + 1` in `Fin m`. -/
theorem cyclicNextIdx_eq_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    cyclicNextIdx i = i + 1 := by
  apply Fin.ext
  rcases m with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · cases n with
    | zero => simp [cyclicNextIdx, Fin.fin_one_eq_zero]
    | succ k =>
      simp [cyclicNextIdx, Fin.val_add]

@[simp]
theorem cyclicNextIdx_val {m : ℕ} (i : Fin m) :
    (cyclicNextIdx i).val = (i.val + 1) % m :=
  rfl

@[simp]
theorem cyclicPrevIdx_val {m : ℕ} (i : Fin m) :
    (cyclicPrevIdx i).val = (i.val + (m - 1)) % m :=
  rfl

@[simp]
theorem cyclicPrevIdx_cyclicNextIdx {m : ℕ} (i : Fin m) :
    cyclicPrevIdx (cyclicNextIdx i) = i := by
  apply Fin.ext
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [cyclicPrevIdx_val, cyclicNextIdx_val, Nat.mod_add_mod]
  rw [add_assoc, Nat.add_sub_cancel' hm, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem cyclicNextIdx_cyclicPrevIdx {m : ℕ} (i : Fin m) :
    cyclicNextIdx (cyclicPrevIdx i) = i := by
  apply Fin.ext
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [cyclicNextIdx_val, cyclicPrevIdx_val, Nat.mod_add_mod]
  rw [add_assoc, Nat.sub_add_cancel hm, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Equivalence on `Fin m` induced by cyclic shift `cyclicNextIdx`. -/
def cyclicNextEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := cyclicNextIdx
  invFun := cyclicPrevIdx
  left_inv := cyclicPrevIdx_cyclicNextIdx
  right_inv := cyclicNextIdx_cyclicPrevIdx

@[simp]
theorem cyclicNextEquiv_apply {m : ℕ} (i : Fin m) :
    cyclicNextEquiv m i = cyclicNextIdx i :=
  rfl

@[simp]
theorem cyclicNextEquiv_symm_apply {m : ℕ} (i : Fin m) :
    (cyclicNextEquiv m).symm i = cyclicPrevIdx i :=
  rfl

@[simp]
theorem cyclicNextIdx_zero_two : cyclicNextIdx (0 : Fin 2) = 1 := by
  decide

@[simp]
theorem cyclicNextIdx_one_two : cyclicNextIdx (1 : Fin 2) = 0 := by
  decide

/-- Cyclic order-`m` residue-class map on `ℕ+` sending `a i * k + b i` to
`a (cyclicNextIdx i) * k + b (cyclicNextIdx i)`. -/
def cyclicResidueMap {m : ℕ} (a b : Fin m → ℕ+) (n : ℕ+) : ℕ+ :=
  match Fin.find? (fun i : Fin m ↦ decide ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) with
  | none => n
  | some i =>
    let j := cyclicNextIdx i
    ⟨(a j : ℕ) * (((n : ℕ) - b i) / a i) + b j, Nat.add_pos_right _ (b j).pos⟩

/-- Defining equation for `cyclicResidueMap`. -/
theorem cyclicResidueMap_def {m : ℕ} (a b : Fin m → ℕ+) (n : ℕ+) :
    cyclicResidueMap a b n =
      match Fin.find? (fun i : Fin m ↦ decide ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) with
      | none => n
      | some i =>
        let j := cyclicNextIdx i
        ⟨(a j : ℕ) * (((n : ℕ) - b i) / a i) + b j, Nat.add_pos_right _ (b j).pos⟩ :=
  rfl

/-- For `m = 2`, `cyclicResidueMap ![a, c] ![b, d]` agrees identically with
`residueSwapMap a b c d`. -/
theorem cyclicResidueMap_two_eq_residueSwapMap (a b c d : ℕ+) :
    cyclicResidueMap ![a, c] ![b, d] = residueSwapMap a b c d := by
  funext n
  rw [cyclicResidueMap_def, residueSwapMap_def]
  rw [Fin.find?_succ, Fin.find?_one]
  by_cases h1 : (n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)]
  · simp [h1]
    rfl
  · by_cases h2 : (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]
    · simp [h1, h2]
      rfl
    · simp [h1, h2]

private lemma cyclic_modEq_unique {m : ℕ} {a b : Fin m → ℕ+}
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    {n : ℕ+} {i j : Fin m}
    (hi : (n : ℕ) ≡ (b i : ℕ) [MOD a i])
    (hj : (n : ℕ) ≡ (b j : ℕ) [MOD a j]) : i = j := by
  by_contra hij
  have hdvd : (Nat.gcd (a j) (a i) : ℤ) ∣ (b i : ℤ) - b j :=
    (modEq_and_modEq_iff_gcd_dvd (a j) (b j) (a i) (b i)).mp ⟨n, hj, hi⟩
  rw [Nat.gcd_comm] at hdvd
  exact hdisj i j hij hdvd

/-- Evaluation of `cyclicResidueMap` on class `i` under pairwise disjointness. -/
theorem cyclicResidueMap_of_modEq {m : ℕ} {a b : Fin m → ℕ+}
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    {n : ℕ+} {i : Fin m} (hi : (n : ℕ) ≡ (b i : ℕ) [MOD a i]) :
    cyclicResidueMap a b n =
      ⟨(a (cyclicNextIdx i) : ℕ) * (((n : ℕ) - b i) / a i) + b (cyclicNextIdx i),
        Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ := by
  have hfind : Fin.find? (fun k : Fin m ↦ decide ((n : ℕ) ≡ (b k : ℕ) [MOD a k])) = some i := by
    rw [Fin.find?_eq_some_iff]
    refine ⟨decide_eq_true hi, fun j hj ↦ ?_⟩
    rw [decide_eq_false_iff_not]
    intro hjn
    exact hj.ne (cyclic_modEq_unique hdisj hjn hi)
  rw [cyclicResidueMap_def, hfind]

/-- Evaluation of `cyclicResidueMap` outside all `m` residue classes. -/
theorem cyclicResidueMap_of_not_modEq {m : ℕ} {a b : Fin m → ℕ+} {n : ℕ+}
    (hnone : ∀ i : Fin m, ¬ ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) :
    cyclicResidueMap a b n = n := by
  have hfind : Fin.find? (fun k : Fin m ↦ decide ((n : ℕ) ≡ (b k : ℕ) [MOD a k])) = none := by
    rw [Fin.find?_eq_none_iff]
    intro i
    exact decide_eq_false (hnone i)
  rw [cyclicResidueMap_def, hfind]

/-- Inverse map to `cyclicResidueMap`, stepping backward by one cyclic index. -/
def cyclicResidueInvMap {m : ℕ} (a b : Fin m → ℕ+) (n : ℕ+) : ℕ+ :=
  match Fin.find? (fun i : Fin m ↦ decide ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) with
  | none => n
  | some i =>
    let j := cyclicPrevIdx i
    (⟨(a j : ℕ) * (((n : ℕ) - b i) / a i) + b j, Nat.add_pos_right _ (b j).pos⟩ : ℕ+)

/-- Defining equation for `cyclicResidueInvMap`. -/
theorem cyclicResidueInvMap_def {m : ℕ} (a b : Fin m → ℕ+) (n : ℕ+) :
    cyclicResidueInvMap a b n =
      match Fin.find? (fun i : Fin m ↦ decide ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) with
      | none => n
      | some i =>
        let j := cyclicPrevIdx i
        (⟨(a j : ℕ) * (((n : ℕ) - b i) / a i) + b j, Nat.add_pos_right _ (b j).pos⟩ : ℕ+) :=
  rfl

private lemma cyclicResidueInvMap_of_modEq {m : ℕ} {a b : Fin m → ℕ+}
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    {n : ℕ+} {i : Fin m} (hi : (n : ℕ) ≡ (b i : ℕ) [MOD a i]) :
    cyclicResidueInvMap a b n =
      (⟨(a (cyclicPrevIdx i) : ℕ) * (((n : ℕ) - b i) / a i) + b (cyclicPrevIdx i),
        Nat.add_pos_right _ (b (cyclicPrevIdx i)).pos⟩ : ℕ+) := by
  have hfind : Fin.find? (fun k : Fin m ↦ decide ((n : ℕ) ≡ (b k : ℕ) [MOD a k])) = some i := by
    rw [Fin.find?_eq_some_iff]
    refine ⟨decide_eq_true hi, fun j hj ↦ ?_⟩
    rw [decide_eq_false_iff_not]
    intro hjn
    exact hj.ne (cyclic_modEq_unique hdisj hjn hi)
  simp only [cyclicResidueInvMap, hfind]
  rfl

private lemma cyclicResidueInvMap_of_not_modEq {m : ℕ} {a b : Fin m → ℕ+} {n : ℕ+}
    (hnone : ∀ i : Fin m, ¬ ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) :
    cyclicResidueInvMap a b n = n := by
  have hfind : Fin.find? (fun k : Fin m ↦ decide ((n : ℕ) ≡ (b k : ℕ) [MOD a k])) = none := by
    rw [Fin.find?_eq_none_iff]
    intro i
    exact decide_eq_false (hnone i)
  simp only [cyclicResidueInvMap, hfind]

/-- Cyclic order-`m` residue-class permutation on `ℕ+`. -/
def cyclicResiduePerm {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) :
    Equiv.Perm ℕ+ where
  toFun := cyclicResidueMap a b
  invFun := cyclicResidueInvMap a b
  left_inv n := by
    by_cases h : ∃ i : Fin m, (n : ℕ) ≡ (b i : ℕ) [MOD a i]
    · obtain ⟨i, hi⟩ := h
      rw [cyclicResidueMap_of_modEq hdisj hi]
      set next := cyclicNextIdx i
      set y : ℕ+ := ⟨(a next : ℕ) * (((n : ℕ) - b i) / a i) + b next,
        Nat.add_pos_right _ (b next).pos⟩
      have hy : (y : ℕ) ≡ (b next : ℕ) [MOD a next] := mul_add_modEq _ _ _
      rw [cyclicResidueInvMap_of_modEq hdisj hy]
      apply PNat.eq
      have hdiv : ((y : ℕ) - b next) / a next = ((n : ℕ) - b i) / a i := by
        simp only [y, PNat.mk_coe]
        exact mul_add_sub_div (a next).pos
      rw [PNat.mk_coe, hdiv, cyclicPrevIdx_cyclicNextIdx]
      exact mul_div_sub_add_eq (hb i) hi
    · push Not at h
      rw [cyclicResidueMap_of_not_modEq h, cyclicResidueInvMap_of_not_modEq h]
  right_inv n := by
    by_cases h : ∃ i : Fin m, (n : ℕ) ≡ (b i : ℕ) [MOD a i]
    · obtain ⟨i, hi⟩ := h
      rw [cyclicResidueInvMap_of_modEq hdisj hi]
      set prev := cyclicPrevIdx i
      set y : ℕ+ := ⟨(a prev : ℕ) * (((n : ℕ) - b i) / a i) + b prev,
        Nat.add_pos_right _ (b prev).pos⟩
      have hy : (y : ℕ) ≡ (b prev : ℕ) [MOD a prev] := mul_add_modEq _ _ _
      rw [cyclicResidueMap_of_modEq hdisj hy]
      apply PNat.eq
      have hdiv : ((y : ℕ) - b prev) / a prev = ((n : ℕ) - b i) / a i := by
        simp only [y, PNat.mk_coe]
        exact mul_add_sub_div (a prev).pos
      rw [PNat.mk_coe, hdiv, cyclicNextIdx_cyclicPrevIdx]
      exact mul_div_sub_add_eq (hb i) hi
    · push Not at h
      rw [cyclicResidueInvMap_of_not_modEq h, cyclicResidueMap_of_not_modEq h]

/-- Pointwise evaluation of `cyclicResiduePerm`. -/
@[simp]
theorem cyclicResiduePerm_apply {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) (n : ℕ+) :
    cyclicResiduePerm a b hb hdisj n = cyclicResidueMap a b n :=
  rfl

/-- Pointwise evaluation of `(cyclicResiduePerm a b hb hdisj).symm`. -/
@[simp]
theorem cyclicResiduePerm_symm_apply {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) (n : ℕ+) :
    (cyclicResiduePerm a b hb hdisj).symm n = cyclicResidueInvMap a b n :=
  rfl

private lemma cyclicResiduePerm_pow_of_modEq {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    (i : Fin m) (q : ℕ) :
    ∀ k : ℕ,
      (cyclicResiduePerm a b hb hdisj ^ k)
        (⟨(a i : ℕ) * q + b i, Nat.add_pos_right _ (b i).pos⟩ : ℕ+) =
        (⟨(a ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : ℕ) * q +
          b ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩,
          Nat.add_pos_right _
            (b ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).pos⟩ : ℕ+)
  | 0 => by
    apply PNat.eq
    rw [pow_zero, Equiv.Perm.coe_one]
    simp [Nat.mod_eq_of_lt i.isLt]
    rfl
  | k + 1 => by
    have ih := cyclicResiduePerm_pow_of_modEq a b hb hdisj i q k
    have hpow : (cyclicResiduePerm a b hb hdisj ^ (k + 1))
        (⟨(a i : ℕ) * q + b i, Nat.add_pos_right _ (b i).pos⟩ : ℕ+) =
        cyclicResiduePerm a b hb hdisj ((cyclicResiduePerm a b hb hdisj ^ k)
          (⟨(a i : ℕ) * q + b i, Nat.add_pos_right _ (b i).pos⟩ : ℕ+)) := by
      rw [pow_succ']
      exact Equiv.Perm.mul_apply _ _ _
    rw [hpow, ih]
    set idx : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have happ := cyclicResiduePerm_apply a b hb hdisj
      (⟨(a idx : ℕ) * q + b idx, Nat.add_pos_right _ (b idx).pos⟩ : ℕ+)
    have hmod : ((⟨(a idx : ℕ) * q + b idx, Nat.add_pos_right _ (b idx).pos⟩ : ℕ+) : ℕ) ≡
        (b idx : ℕ) [MOD a idx] := mul_add_modEq _ _ _
    rw [happ, cyclicResidueMap_of_modEq hdisj hmod]
    apply PNat.eq
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    have hnext : cyclicNextIdx idx =
        ⟨(i.val + (k + 1)) % m, Nat.mod_lt _ hm⟩ := by
      apply Fin.ext
      simp [cyclicNextIdx_val, idx, Nat.mod_add_mod, add_assoc]
    rw [hnext, PNat.mk_coe, PNat.mk_coe, mul_add_sub_div (a idx).pos]
    rfl

private lemma cyclicResiduePerm_pow_of_not_modEq {m : ℕ} (a b : Fin m → ℕ+)
    (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    {n : ℕ+} (hnone : ∀ i : Fin m, ¬ ((n : ℕ) ≡ (b i : ℕ) [MOD a i])) :
    ∀ k : ℕ, (cyclicResiduePerm a b hb hdisj ^ k) n = n
  | 0 => rfl
  | k + 1 => by
    have ih := cyclicResiduePerm_pow_of_not_modEq a b hb hdisj hnone k
    simp [pow_succ', ih, cyclicResidueMap_of_not_modEq hnone]

/-- The `m`-th power of `cyclicResiduePerm` is the identity permutation. -/
theorem cyclicResiduePerm_pow_eq_one {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) :
    cyclicResiduePerm a b hb hdisj ^ m = 1 := by
  ext n
  rw [Equiv.Perm.one_apply]
  by_cases h : ∃ i : Fin m, (n : ℕ) ≡ (b i : ℕ) [MOD a i]
  · obtain ⟨i, hi⟩ := h
    let q := ((n : ℕ) - b i) / a i
    have hn : n = ⟨(a i : ℕ) * q + b i, Nat.add_pos_right _ (b i).pos⟩ :=
      PNat.eq (mul_div_sub_add_eq (hb i) hi).symm
    rw [hn, cyclicResiduePerm_pow_of_modEq a b hb hdisj i q m]
    apply PNat.eq
    simp [Nat.mod_eq_of_lt i.isLt]
  · push Not at h
    exact cyclicResiduePerm_pow_of_not_modEq a b hb hdisj h m

/-- When `0 < m`, `cyclicResiduePerm` has order exactly `m`. -/
theorem orderOf_cyclicResiduePerm {m : ℕ} (hm : 0 < m) (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) :
    orderOf (cyclicResiduePerm a b hb hdisj) = m := by
  rw [orderOf_eq_iff hm]
  refine ⟨cyclicResiduePerm_pow_eq_one a b hb hdisj, fun k hkm hk0 heq ↦ ?_⟩
  let i0 : Fin m := ⟨0, hm⟩
  have hval := congrArg (fun p : Equiv.Perm ℕ+ ↦ p (b i0)) heq
  rw [Equiv.Perm.one_apply] at hval
  have hb0 : b i0 = ⟨(a i0 : ℕ) * 0 + b i0, Nat.add_pos_right _ (b i0).pos⟩ :=
    PNat.eq (by simp)
  conv_lhs at hval => rw [hb0]
  rw [cyclicResiduePerm_pow_of_modEq a b hb hdisj i0 0 k] at hval
  let ik : Fin m := ⟨(i0.val + k) % m, Nat.mod_lt _ hm⟩
  have hik_ne : ik ≠ i0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [ik, i0, zero_add, Nat.mod_eq_of_lt hkm] at hv
    exact hk0.ne' hv
  have hbeq : b ik = b i0 := by
    apply PNat.eq
    simpa [ik] using congrArg PNat.val hval
  apply hdisj ik i0 hik_ne
  rw [hbeq, sub_self]
  exact dvd_zero _

/-! ### Involutive partial-sum identity and `2 * ∏ a_i` block decomposition -/

/-- Partial-sum difference identity for an involution `φ : ℕ+ → ℕ+`: terms staying in
`[1, N]` cancel pairwise, leaving only elements `n ≤ N` mapped above `N`. -/
theorem sum_Icc_sub_sum_Icc_perm_eq_sum_filter_lt {E : Type*} [AddCommGroup E]
    {φ : ℕ+ → ℕ+} (hφ : Function.Involutive φ) (f : ℕ+ → E) (N : ℕ+) :
    ∑ n ∈ Finset.Icc (1 : ℕ+) N, f n - ∑ n ∈ Finset.Icc (1 : ℕ+) N, f (φ n) =
      ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ N < φ n), (f n - f (φ n)) := by
  classical
  have hsplit1 :
      ∑ n ∈ Finset.Icc (1 : ℕ+) N, f n =
        ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ N < φ n), f n +
        ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ ¬ N < φ n), f n :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ+) N) (fun n ↦ N < φ n) f).symm
  have hsplit2 :
      ∑ n ∈ Finset.Icc (1 : ℕ+) N, f (φ n) =
        ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ N < φ n), f (φ n) +
        ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ ¬ N < φ n), f (φ n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ+) N) (fun n ↦ N < φ n)
      (fun n ↦ f (φ n))).symm
  have hcancel :
      ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ ¬ N < φ n), f (φ n) =
        ∑ n ∈ (Finset.Icc (1 : ℕ+) N).filter (fun n ↦ ¬ N < φ n), f n := by
    refine Finset.sum_bij (fun n _ ↦ φ n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨(φ n).pos, not_lt.mp hn.2⟩, ?_⟩
      rw [hφ n, not_lt]
      exact hn.1.2
    · intro n1 _ n2 _ heq
      exact hφ.injective heq
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨φ n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(φ n).pos, not_lt.mp hn.2⟩, ?_⟩,
        hφ n⟩
      rw [hφ n, not_lt]
      exact hn.1.2
  rw [hsplit1, hsplit2, hcancel, add_sub_add_right_eq_sub, Finset.sum_sub_distrib]

/-- Range-indexed partial-sum difference identity for an involution `φ : ℕ+ → ℕ+`. -/
theorem sum_range_sub_sum_range_perm_eq_sum_filter_lt {E : Type*} [AddCommGroup E]
    {φ : ℕ+ → ℕ+} (hφ : Function.Involutive φ) (f : ℕ+ → E) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n.succPNat - ∑ n ∈ Finset.range N, f (φ n.succPNat) =
      ∑ n ∈ (Finset.range N).filter (fun n ↦ N < (φ n.succPNat : ℕ)),
        (f n.succPNat - f (φ n.succPNat)) := by
  cases N with
  | zero => simp
  | succ m =>
    let Np : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hIcc : ∀ g : ℕ+ → E, ∑ n ∈ Finset.range (m + 1), g n.succPNat =
        ∑ n ∈ Finset.Icc (1 : ℕ+) Np, g n := by
      intro g
      refine Finset.sum_bij (fun n _ ↦ n.succPNat) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro n hn
        rw [Finset.mem_Icc, ← PNat.coe_le_coe, ← PNat.coe_le_coe]
        exact ⟨Nat.succ_pos n, Finset.mem_range.mp hn⟩
      · intro _ _ _ _ h
        exact Nat.succPNat_injective h
      · intro n hn
        rw [Finset.mem_Icc, ← PNat.coe_le_coe] at hn
        have hle : (n : ℕ) ≤ m + 1 := hn.2
        have hpos : 0 < (n : ℕ) := n.pos
        refine ⟨n.natPred, Finset.mem_range.mpr ?_, PNat.succPNat_natPred n⟩
        rw [PNat.natPred]
        omega
    have hfilt :
        ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ m + 1 < (φ n.succPNat : ℕ)),
          (f n.succPNat - f (φ n.succPNat)) =
        ∑ n ∈ (Finset.Icc (1 : ℕ+) Np).filter (fun n ↦ Np < φ n), (f n - f (φ n)) := by
      refine Finset.sum_bij (fun n _ ↦ n.succPNat) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨(Nat.succPNat n).pos, hn.1⟩, hn.2⟩
      · intro _ _ _ _ h
        exact Nat.succPNat_injective h
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨n.natPred, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
          PNat.succPNat_natPred n⟩
        · have hle : (n : ℕ) ≤ m + 1 := hn.1.2
          have hpos : 0 < (n : ℕ) := n.pos
          rw [PNat.natPred]
          omega
        · rw [PNat.succPNat_natPred]
          exact (PNat.coe_lt_coe Np (φ n)).mpr hn.2
    rw [hIcc f, hIcc (fun x ↦ f (φ x)), hfilt]
    exact sum_Icc_sub_sum_Icc_perm_eq_sum_filter_lt hφ f Np

/-- `Finset.Icc 1 N`-indexed partial-sum difference identity on `ℕ` for an involution
`φ : ℕ+ → ℕ+`. -/
theorem sum_Icc_nat_sub_sum_Icc_nat_perm_eq_sum_filter_lt {E : Type*} [AddCommGroup E]
    {φ : ℕ+ → ℕ+} (hφ : Function.Involutive φ) (f : ℕ+ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n.toPNat' - ∑ n ∈ Finset.Icc 1 N, f (φ n.toPNat') =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ N < (φ n.toPNat' : ℕ)),
        (f n.toPNat' - f (φ n.toPNat')) := by
  have hconv : ∀ g : ℕ+ → E,
      ∑ n ∈ Finset.Icc 1 N, g n.toPNat' = ∑ n ∈ Finset.range N, g n.succPNat := by
    intro g
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro n1 hn1 n2 hn2 h
      rw [Finset.mem_Icc] at hn1 hn2
      omega
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  have hfilt :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ N < (φ n.toPNat' : ℕ)),
        (f n.toPNat' - f (φ n.toPNat')) =
      ∑ n ∈ (Finset.range N).filter (fun n ↦ N < (φ n.succPNat : ℕ)),
        (f n.succPNat - f (φ n.succPNat)) := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hn.2⟩
    · intro n1 hn1 n2 hn2 h
      rw [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      exact ⟨n + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn.2⟩,
        by simp⟩
  rw [hconv f, hconv (fun x ↦ f (φ x)), hfilt]
  exact sum_range_sub_sum_range_perm_eq_sum_filter_lt hφ f N

/-- Product `∏ i : Fin m, (a i : ℕ)` giving the half-block period `A`. -/
def cyclicBlockPeriod {m : ℕ} (a : Fin m → ℕ+) : ℕ :=
  ∏ i : Fin m, (a i : ℕ)

/-- Defining equation for `cyclicBlockPeriod`. -/
theorem cyclicBlockPeriod_def {m : ℕ} (a : Fin m → ℕ+) :
    cyclicBlockPeriod a = ∏ i : Fin m, (a i : ℕ) :=
  rfl

/-- Positivity of `cyclicBlockPeriod a`. -/
theorem cyclicBlockPeriod_pos {m : ℕ} (a : Fin m → ℕ+) : 0 < cyclicBlockPeriod a :=
  Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (a i).ne_zero)

/-- Specialization of `cyclicBlockPeriod` to two moduli `![a, c]`. -/
@[simp]
theorem cyclicBlockPeriod_two (a c : ℕ+) :
    cyclicBlockPeriod ![a, c] = (a : ℕ) * c := by
  simp [cyclicBlockPeriod, Fin.prod_univ_two]

/-- Complementary block quotient `A / a_i = ∏_{r ≠ i} a_r`. -/
def cyclicBlockQuotient {m : ℕ} (a : Fin m → ℕ+) (i : Fin m) : ℕ :=
  cyclicBlockPeriod a / (a i : ℕ)

/-- Defining equation for `cyclicBlockQuotient`. -/
theorem cyclicBlockQuotient_def {m : ℕ} (a : Fin m → ℕ+) (i : Fin m) :
    cyclicBlockQuotient a i = cyclicBlockPeriod a / (a i : ℕ) :=
  rfl

/-- `a_i` divides `cyclicBlockPeriod a`. -/
theorem dvd_cyclicBlockPeriod {m : ℕ} (a : Fin m → ℕ+) (i : Fin m) :
    (a i : ℕ) ∣ cyclicBlockPeriod a :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- Identity `(a i : ℕ) * cyclicBlockQuotient a i = cyclicBlockPeriod a`. -/
@[simp]
theorem mul_cyclicBlockQuotient {m : ℕ} (a : Fin m → ℕ+) (i : Fin m) :
    (a i : ℕ) * cyclicBlockQuotient a i = cyclicBlockPeriod a :=
  Nat.mul_div_cancel' (dvd_cyclicBlockPeriod a i)

/-- Positivity of `cyclicBlockQuotient a i`. -/
theorem cyclicBlockQuotient_pos {m : ℕ} (a : Fin m → ℕ+) (i : Fin m) :
    0 < cyclicBlockQuotient a i :=
  Nat.div_pos (Nat.le_of_dvd (cyclicBlockPeriod_pos a) (dvd_cyclicBlockPeriod a i)) (a i).pos

@[simp]
theorem cyclicBlockQuotient_two_zero (a c : ℕ+) :
    cyclicBlockQuotient ![a, c] 0 = c := by
  simp [cyclicBlockQuotient, Nat.mul_div_cancel_left _ a.pos]

@[simp]
theorem cyclicBlockQuotient_two_one (a c : ℕ+) :
    cyclicBlockQuotient ![a, c] 1 = a := by
  simp [cyclicBlockQuotient, Nat.mul_div_cancel _ c.pos]

private lemma block_add_modEq {m : ℕ} {a b : Fin m → ℕ+} (i : Fin m) (k j : ℕ)
    (h : ((Nat.succPNat (2 * cyclicBlockPeriod a * k + j) : ℕ+) : ℕ) ≡ (b i : ℕ) [MOD a i]) :
    j + 1 ≡ (b i : ℕ) [MOD a i] := by
  have h2Ak : (a i : ℕ) ∣ 2 * cyclicBlockPeriod a * k := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ 2) k
    exact dvd_cyclicBlockPeriod a i
  have hP : 2 * cyclicBlockPeriod a * k + (j + 1) ≡ (b i : ℕ) [MOD a i] := by
    simpa [Nat.succPNat_coe, add_assoc] using h
  have hcon : j + 1 ≡ 2 * cyclicBlockPeriod a * k + (j + 1) [MOD a i] := by
    simpa using (h2Ak.zero_modEq_nat).add_right (j + 1)
  exact hcon.trans hP

/-- Block-sum decomposition of `cyclicResiduePerm` on the `k`-th block of length
`2 * cyclicBlockPeriod a`, expressing the permuted block sum as the unpermuted block sum plus
the moved-in minus moved-out arithmetic-progression sums for each class `i : Fin m`. -/
theorem sum_block_cyclicResiduePerm {E : Type*} [AddCommGroup E]
    {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    (f : ℕ+ → E) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * cyclicBlockPeriod a),
        f (cyclicResiduePerm a b hb hdisj (Nat.succPNat (2 * cyclicBlockPeriod a * k + j))) =
      ∑ j ∈ Finset.range (2 * cyclicBlockPeriod a),
        f (Nat.succPNat (2 * cyclicBlockPeriod a * k + j)) +
      ∑ i : Fin m,
        (∑ t ∈ Finset.range (2 * cyclicBlockQuotient a i),
          f ⟨2 * (a (cyclicNextIdx i) : ℕ) * cyclicBlockQuotient a i * k +
            (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
            Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ -
        ∑ t ∈ Finset.range (2 * cyclicBlockQuotient a i),
          f ⟨2 * cyclicBlockPeriod a * k + (a i : ℕ) * t + b i,
            Nat.add_pos_right _ (b i).pos⟩) := by
  classical
  let A := cyclicBlockPeriod a
  let Q := cyclicBlockQuotient a
  let φ := cyclicResiduePerm a b hb hdisj
  let s : ℕ → ℕ+ := fun j ↦ Nat.succPNat (2 * A * k + j)
  let P : Fin m → ℕ → Prop := fun i j ↦ (s j : ℕ) ≡ (b i : ℕ) [MOD a i]
  let C : Fin m → Finset ℕ := fun i ↦ (Finset.range (2 * A)).filter (P i)
  have hsub_eq :
      ∑ j ∈ Finset.range (2 * A), (f (φ (s j)) - f (s j)) =
        ∑ i : Fin m,
          (∑ t ∈ Finset.range (2 * Q i),
            f ⟨2 * (a (cyclicNextIdx i) : ℕ) * Q i * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
              Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ -
          ∑ t ∈ Finset.range (2 * Q i),
            f ⟨2 * A * k + (a i : ℕ) * t + b i,
              Nat.add_pos_right _ (b i).pos⟩) := by
    have hdisjC : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) C := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hij (cyclic_modEq_unique hdisj hx1.2 hx2.2)
    have hzero_off : ∀ j ∈ Finset.range (2 * A),
        j ∉ (Finset.univ : Finset (Fin m)).biUnion C → f (φ (s j)) - f (s j) = 0 := by
      intro j hj hmem
      have hnone : ∀ i : Fin m, ¬ ((s j : ℕ) ≡ (b i : ℕ) [MOD a i]) := by
        intro i hi
        exact hmem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hj, hi⟩⟩)
      rw [cyclicResiduePerm_apply, cyclicResidueMap_of_not_modEq hnone, sub_self]
    have hunion_sub : (Finset.univ : Finset (Fin m)).biUnion C ⊆ Finset.range (2 * A) := by
      intro j hj
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hi).1
    rw [← Finset.sum_subset hunion_sub hzero_off, Finset.sum_biUnion hdisjC]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbij :
        ∑ j ∈ C i, (f (φ (s j)) - f (s j)) =
          ∑ t ∈ Finset.range (2 * Q i),
            (f ⟨2 * (a (cyclicNextIdx i) : ℕ) * Q i * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
              Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ -
            f ⟨2 * A * k + (a i : ℕ) * t + b i,
              Nat.add_pos_right _ (b i).pos⟩) := by
      refine Finset.sum_bij (fun j _ ↦ ((j + 1) - (b i : ℕ)) / (a i : ℕ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_range]
        have hmod := block_add_modEq i k j hj.2
        have hmul := mul_div_sub_add_eq (hb i) hmod
        by_contra hge
        rw [not_lt] at hge
        have hbound : 2 * A + 1 ≤ j + 1 := by
          calc
            2 * A + 1 = (a i : ℕ) * (2 * Q i) + 1 := by
              rw [mul_left_comm, mul_cyclicBlockQuotient]
            _ ≤ (a i : ℕ) * ((j + 1 - b i) / a i) + b i :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hge) (b i).pos
            _ = j + 1 := hmul
        omega
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_filter] at hj1 hj2
        have h1 := mul_div_sub_add_eq (hb i) (block_add_modEq i k j1 hj1.2)
        have h2 := mul_div_sub_add_eq (hb i) (block_add_modEq i k j2 hj2.2)
        have hmul : (a i : ℕ) * (((j1 + 1) - (b i : ℕ)) / (a i : ℕ)) + (b i : ℕ) =
            (a i : ℕ) * (((j2 + 1) - (b i : ℕ)) / (a i : ℕ)) + (b i : ℕ) :=
          congrArg (fun x ↦ (a i : ℕ) * x + (b i : ℕ)) heq
        exact Nat.succ_injective (h1.symm.trans (hmul.trans h2))
      · intro t ht
        rw [Finset.mem_range] at ht
        let j := (a i : ℕ) * t + (b i : ℕ) - 1
        have hj1 : j + 1 = (a i : ℕ) * t + b i := Nat.sub_add_cancel
          (le_trans (b i).pos (Nat.le_add_left _ _))
        have hj_lt : j < 2 * A := by
          have hlt1 : (a i : ℕ) * t + (b i : ℕ) < (a i : ℕ) * t + a i :=
            Nat.add_lt_add_left (hb i) _
          have hle2 : (a i : ℕ) * t + (a i : ℕ) ≤ 2 * A := by
            calc
              (a i : ℕ) * t + (a i : ℕ) = (a i : ℕ) * (t + 1) := by ring
              _ ≤ (a i : ℕ) * (2 * Q i) := Nat.mul_le_mul_left _ ht
              _ = 2 * A := by rw [mul_left_comm, mul_cyclicBlockQuotient]
          omega
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, ?_⟩
        · change 2 * A * k + j + 1 ≡ (b i : ℕ) [MOD a i]
          rw [add_assoc, hj1, show 2 * A = (a i : ℕ) * (2 * Q i) by
            rw [mul_left_comm, mul_cyclicBlockQuotient]]
          rw [mul_assoc, ← add_assoc, ← Nat.mul_add]
          exact mul_add_modEq _ _ _
        · rw [hj1]
          exact mul_add_sub_div (a i).pos
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hmodj := block_add_modEq i k j hj.2
        set t := (j + 1 - (b i : ℕ)) / (a i : ℕ)
        have hjt : j + 1 = (a i : ℕ) * t + b i := (mul_div_sub_add_eq (hb i) hmodj).symm
        have hsj : s j = (⟨2 * A * k + (a i : ℕ) * t + b i,
            Nat.add_pos_right _ (b i).pos⟩ : ℕ+) := by
          apply PNat.eq
          simp only [s, Nat.succPNat_coe, PNat.mk_coe]
          omega
        have hsj' : s j = (⟨(a i : ℕ) * (2 * Q i * k + t) + b i,
            Nat.add_pos_right _ (b i).pos⟩ : ℕ+) := by
          apply PNat.eq
          simp only [hsj, PNat.mk_coe]
          have h2A : 2 * A = (a i : ℕ) * (2 * Q i) := by
            rw [mul_left_comm, mul_cyclicBlockQuotient]
          rw [h2A]
          ring
        have hphi : φ (s j) = (⟨2 * (a (cyclicNextIdx i) : ℕ) * Q i * k +
            (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
            Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ : ℕ+) := by
          have h1 := cyclicResiduePerm_apply a b hb hdisj (s j)
          have hmod_sj : ((s j : ℕ+) : ℕ) ≡ (b i : ℕ) [MOD a i] := by
            rw [hsj']
            exact mul_add_modEq _ _ _
          have h2 := cyclicResidueMap_of_modEq hdisj hmod_sj
          change cyclicResiduePerm a b hb hdisj (s j) = _
          rw [h1, h2]
          apply PNat.eq
          have hdiv : ((s j : ℕ) - b i) / a i = 2 * Q i * k + t := by
            rw [hsj', PNat.mk_coe]
            exact mul_add_sub_div (a i).pos
          rw [PNat.mk_coe, PNat.mk_coe, hdiv]
          ring
        rw [hphi, hsj]
    rw [hbij, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add, add_comm] at hsub_eq
  exact hsub_eq

/-- Paired block-sum decomposition of `cyclicResiduePerm`, pairing the moved-in sum from
index `i` with the moved-out sum from `cyclicNextIdx i` so both sums share `(a_{i+1}, b_{i+1})`. -/
theorem sum_block_cyclicResiduePerm_paired {E : Type*} [AddCommGroup E]
    {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j))
    (f : ℕ+ → E) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * cyclicBlockPeriod a),
        f (cyclicResiduePerm a b hb hdisj (Nat.succPNat (2 * cyclicBlockPeriod a * k + j))) =
      ∑ j ∈ Finset.range (2 * cyclicBlockPeriod a),
        f (Nat.succPNat (2 * cyclicBlockPeriod a * k + j)) +
      ∑ i : Fin m,
        (∑ t ∈ Finset.range (2 * cyclicBlockQuotient a i),
          f ⟨2 * (a (cyclicNextIdx i) : ℕ) * cyclicBlockQuotient a i * k +
            (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
            Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ -
        ∑ t ∈ Finset.range (2 * cyclicBlockQuotient a (cyclicNextIdx i)),
          f ⟨2 * cyclicBlockPeriod a * k + (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
            Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩) := by
  rw [sum_block_cyclicResiduePerm a b hb hdisj f k]
  congr 1
  simp only [Finset.sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (cyclicNextEquiv m).symm _ _ fun i ↦ ?_
  simp

/-- Two-class `2 * a * c` block-sum decomposition for `residueSwapPerm a b c d`. -/
theorem sum_block_residueSwapPerm {E : Type*} [AddCommGroup E]
    (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) (f : ℕ+ → E) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * (a : ℕ) * c),
        f (residueSwapPerm a b c d hb hd hndvd (Nat.succPNat (2 * (a : ℕ) * c * k + j))) =
      ∑ j ∈ Finset.range (2 * (a : ℕ) * c),
        f (Nat.succPNat (2 * (a : ℕ) * c * k + j)) +
      (∑ n ∈ Finset.range (2 * (a : ℕ)),
        f ⟨2 * (a : ℕ) ^ 2 * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩ -
      ∑ n ∈ Finset.range (2 * (c : ℕ)),
        f ⟨2 * (a : ℕ) * c * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩) +
      (∑ n ∈ Finset.range (2 * (c : ℕ)),
        f ⟨2 * (c : ℕ) ^ 2 * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩ -
      ∑ n ∈ Finset.range (2 * (a : ℕ)),
        f ⟨2 * (a : ℕ) * c * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩) := by
  let aa : Fin 2 → ℕ+ := ![a, c]
  let bb : Fin 2 → ℕ+ := ![b, d]
  have hbb : ∀ i : Fin 2, bb i < aa i := Fin.forall_fin_two.mpr ⟨hb, hd⟩
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      ¬ ((Nat.gcd (aa i) (aa j) : ℤ) ∣ (bb i : ℤ) - bb j) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨fun h ↦ absurd rfl h, fun _ hdvd ↦ hndvd ?_⟩
      simp only [aa, bb, Matrix.cons_val_zero, Matrix.cons_val_one] at hdvd
      rw [← neg_sub (d : ℤ) b] at hdvd
      exact Int.dvd_neg.mp hdvd
    · rw [Fin.forall_fin_two]
      refine ⟨fun _ hdvd ↦ hndvd ?_, fun h ↦ absurd rfl h⟩
      simp only [aa, bb, Matrix.cons_val_zero, Matrix.cons_val_one] at hdvd
      rwa [Nat.gcd_comm] at hdvd
  have hperm : ∀ n : ℕ+, residueSwapPerm a b c d hb hd hndvd n =
      cyclicResiduePerm aa bb hbb hdisj n := by
    intro n
    rw [residueSwapPerm_apply, cyclicResiduePerm_apply,
      ← cyclicResidueMap_two_eq_residueSwapMap a b c d]
  have hmain := sum_block_cyclicResiduePerm_paired aa bb hbb hdisj f k
  simp only [cyclicBlockPeriod_two, Fin.sum_univ_two, cyclicNextIdx_zero_two,
    cyclicNextIdx_one_two, cyclicBlockQuotient_two_zero, cyclicBlockQuotient_two_one,
    aa, bb, Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  have hmul_ac : 2 * ((a : ℕ) * c) = 2 * (a : ℕ) * c := by ring
  have hpow_a : 2 * (a : ℕ) * (a : ℕ) * k = 2 * (a : ℕ) ^ 2 * k := by ring
  have hpow_c : 2 * (c : ℕ) * (c : ℕ) * k = 2 * (c : ℕ) ^ 2 * k := by ring
  have hpermeq :
      ∑ j ∈ Finset.range (2 * (a : ℕ) * c),
        f (residueSwapPerm a b c d hb hd hndvd (Nat.succPNat (2 * (a : ℕ) * c * k + j))) =
      ∑ j ∈ Finset.range (2 * ((a : ℕ) * c)),
        f (cyclicResiduePerm aa bb hbb hdisj (Nat.succPNat (2 * ((a : ℕ) * c) * k + j))) := by
    simp only [hmul_ac, hperm]
  rw [hpermeq, hmain]
  simp only [hmul_ac, hpow_a, hpow_c]
  rw [add_assoc, add_comm
    (∑ n ∈ Finset.range (2 * (c : ℕ)),
      f ⟨2 * (c : ℕ) ^ 2 * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩ -
    ∑ n ∈ Finset.range (2 * (a : ℕ)),
      f ⟨2 * (a : ℕ) * c * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩), ← add_assoc]

end Papers.arxiv_2107_01364
