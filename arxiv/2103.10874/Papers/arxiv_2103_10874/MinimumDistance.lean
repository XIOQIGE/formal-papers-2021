module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqin Qian, Xiwang Cao, Wei Lu, Patrick
   Sole, "A new method for constructing linear codes with small hulls", arXiv:2103.10874 (v1),
   https://arxiv.org/abs/2103.10874. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CharacterSums
public import Papers.arxiv_2103_10874.CodeConstruction
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Minimum Distance Lower Bounds for Quadratic-Character Systematic Codes

This module formalizes Section 6 of Qian, Cao, Lu, and Solé (`arXiv:2103.10874v1`), establishing
spectral diagonalization of the parity matrix $P$ over an extension field $K$ for order-$2$
multiplicative homomorphisms $\varphi : E^\times \to F^\times$ and deriving minimum Hamming
distance lower bounds for $C_{(\varphi, 0)}$ from linear independence of submatrices of the
character table.

Ordering $E = \mathbb{F}_{r^m}$ so that $x_0, \dots, x_{(r^m - 3)/2}$ are the nonzero squares,
$x_{(r^m - 1)/2}, \dots, x_{r^m - 2}$ are the non-squares, and $x_{r^m - 1} = 0$, the character
matrix $Q_{i, j} = \chi_{x_j}(x_i)$ satisfies $P_K Q = Q \Lambda$ with eigenvalues
$\theta_a = v_K + g(\varphi_K, \chi_a)$. When $N = 2$ and $v = 0$, $\Lambda$ equals
$g(\varphi_K, \chi_1) \mathrm{diag}(1, \dots, 1, -1, \dots, -1, 0)$, yielding linear relations on
the row vectors $\mu_{x_i}$ and $\nu_{x_i}$ of the square and non-square blocks of $Q$ and
implying $d_{\min}(C_{(\varphi, 0)}) \ge A + 1$ whenever every $A$-element subset of
$\{\mu_{x_i}\}$ and of $\{\nu_{x_i}\}$ is $K$-linearly independent.

## Main declarations

- `Papers.arxiv_2103_10874.IsSquareOrderedEquiv`,
  `Papers.arxiv_2103_10874.isSquareOrderedEquiv_def`,
  `Papers.arxiv_2103_10874.exists_isSquareOrderedEquiv`:
  enumeration of an odd-order finite field `E` into nonzero squares, non-squares, and `0`.
- `Papers.arxiv_2103_10874.diagBasisMatrix`,
  `Papers.arxiv_2103_10874.thetaEigenvalue`,
  `Papers.arxiv_2103_10874.codeMatrix_mul_diagBasisMatrix`,
  `Papers.arxiv_2103_10874.codeMatrix_mul_diagBasisMatrix_eq_smul_diagonal`:
  diagonalization `P_K * Q = Q * Λ` and its `N = 2`, `v = 0` specialization.
- `Papers.arxiv_2103_10874.muVec`,
  `Papers.arxiv_2103_10874.nuVec`,
  `Papers.arxiv_2103_10874.codeword_muVec_sum_eq_zero`,
  `Papers.arxiv_2103_10874.codeword_nuVec_sum_eq_zero`,
  `Papers.arxiv_2103_10874.codeword_parity_sum_eq_zero`:
  character-block codeword relations for systematic codewords `(k, k * P)`.
- `Papers.arxiv_2103_10874.hammingMinDist_ge_succ_of_linearIndependent`,
  `Papers.arxiv_2103_10874.hammingMinDist_ge_succ_of_linearIndependent_indexed`,
  `Papers.arxiv_2103_10874.two_le_hammingMinDist_systematicCode`,
  `Papers.arxiv_2103_10874.three_le_hammingMinDist_systematicCode`:
  minimum distance lower bound `d_min(C) ≥ A + 1` and the `A = 1` and `A = 2` cases.
- `Papers.arxiv_2103_10874.MinDistConjecturePart1`,
  `Papers.arxiv_2103_10874.MinDistConjecturePart2`,
  `Papers.arxiv_2103_10874.MinDistConjecture`,
  `Papers.arxiv_2103_10874.minDistConjecturePart1_zmod3_zmod5`:
  formalization of Conjecture 6.3 and verification of the `[6, 3, 3]_5` witness at `r = 3, q = 5`.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 6 (square ordering): `IsSquareOrderedEquiv`, `isSquareOrderedEquiv_def`,
  `exists_isSquareOrderedEquiv`.
- Section 6: `diagBasisMatrix`, `thetaEigenvalue`,
  `codeMatrix_mul_diagBasisMatrix`, `thetaEigenvalue_zero_of_ne_one`,
  `thetaEigenvalue_eq_zero_of_sq_eq_one_of_isSquare`,
  `thetaEigenvalue_eq_zero_of_sq_eq_one_of_not_isSquare`,
  `codeMatrix_mul_diagBasisMatrix_eq_smul_diagonal`.
- Section 6 (`\label{eqcc}` and `\label{eqc1c}`): `muVec`, `nuVec`,
  `codeword_muVec_sum_eq_zero`, `codeword_nuVec_sum_eq_zero`, `codeword_parity_sum_eq_zero`.
- Section 6 (Theorem `\label{6.1}`): `hammingMinDist_ge_succ_of_linearIndependent`,
  `hammingMinDist_ge_succ_of_linearIndependent_indexed`.
- Section 6 (Remark 6.2): `linearIndependent_muVec_card_one`,
  `linearIndependent_nuVec_card_one`, `two_le_hammingMinDist_systematicCode`,
  `linearIndependent_muVec_card_two`, `linearIndependent_nuVec_card_two`,
  `three_le_hammingMinDist_systematicCode`.
- Section 6 (Conjecture `\label{Conj}`): `MinDistConjecturePart1`, `MinDistConjecturePart2`,
  `MinDistConjecture`, `minDistConjecturePart1_zmod3_zmod5`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2103_10874

/-- For a finite field `E` of cardinality `n`, `n - 1 = Fintype.card Eˣ`. -/
theorem card_units_eq_of_card_eq {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {n : ℕ} (hE : Fintype.card E = n) : n - 1 = Fintype.card Eˣ := by
  classical
  convert (Fintype.card_units E).symm
  exact hE.symm

private lemma odd_of_prime_of_two_dvd_pow_sub_one {r m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (h2r : 2 ∣ r ^ m - 1) : Odd r := by
  rcases hr.eq_two_or_odd with rfl | hodd
  · obtain ⟨k, hk⟩ := h2r
    have hpow : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
    have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
    obtain ⟨t, ht⟩ := heven
    omega
  · exact Nat.odd_iff.mpr hodd

/-!
### Square / Non-Square / Zero Enumeration of `E`
-/

/-- An enumeration `x : Fin (r ^ m) ≃ E` of a finite field `E` of cardinality `r ^ m` is
square-ordered if the first `(r ^ m - 1) / 2` elements are nonzero squares, the next
`(r ^ m - 1) / 2` elements are non-squares, and the final element at index `r ^ m - 1` is `0`. -/
def IsSquareOrderedEquiv {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    (hE : Fintype.card E = r ^ m) (x : Fin (r ^ m) ≃ E) : Prop :=
  (∀ i : Fin (r ^ m), i.val < (r ^ m - 1) / 2 → x i ≠ 0 ∧ IsSquare (x i)) ∧
  (∀ i : Fin (r ^ m), (r ^ m - 1) / 2 ≤ i.val → i.val < r ^ m - 1 →
    x i ≠ 0 ∧ ¬ IsSquare (x i)) ∧
  x ⟨r ^ m - 1, Nat.sub_lt (hE ▸ Fintype.card_pos) zero_lt_one⟩ = 0

/-- Definitional characterization of `IsSquareOrderedEquiv`. -/
theorem isSquareOrderedEquiv_def {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    (hE : Fintype.card E = r ^ m) (x : Fin (r ^ m) ≃ E) :
    IsSquareOrderedEquiv hE x ↔
      (∀ i : Fin (r ^ m), i.val < (r ^ m - 1) / 2 → x i ≠ 0 ∧ IsSquare (x i)) ∧
      (∀ i : Fin (r ^ m), (r ^ m - 1) / 2 ≤ i.val → i.val < r ^ m - 1 →
        x i ≠ 0 ∧ ¬ IsSquare (x i)) ∧
      x ⟨r ^ m - 1, Nat.sub_lt (hE ▸ Fintype.card_pos) zero_lt_one⟩ = 0 :=
  Iff.rfl

/-- In a square-ordered enumeration, elements at indices `< (r ^ m - 1) / 2` are nonzero. -/
theorem IsSquareOrderedEquiv.ne_zero_of_lt_half {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    {hE : Fintype.card E = r ^ m} {x : Fin (r ^ m) ≃ E}
    (hx : IsSquareOrderedEquiv hE x) {i : Fin (r ^ m)} (hi : i.val < (r ^ m - 1) / 2) :
    x i ≠ 0 :=
  (hx.1 i hi).1

/-- In a square-ordered enumeration, elements at indices `< (r ^ m - 1) / 2` are squares. -/
theorem IsSquareOrderedEquiv.isSquare {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    {hE : Fintype.card E = r ^ m} {x : Fin (r ^ m) ≃ E}
    (hx : IsSquareOrderedEquiv hE x) {i : Fin (r ^ m)} (hi : i.val < (r ^ m - 1) / 2) :
    IsSquare (x i) :=
  (hx.1 i hi).2

/-- In a square-ordered enumeration, elements at indices in `[(r ^ m - 1) / 2, r ^ m - 1)` are
nonzero. -/
theorem IsSquareOrderedEquiv.ne_zero_of_half_le {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    {hE : Fintype.card E = r ^ m} {x : Fin (r ^ m) ≃ E}
    (hx : IsSquareOrderedEquiv hE x) {i : Fin (r ^ m)}
    (hi1 : (r ^ m - 1) / 2 ≤ i.val) (hi2 : i.val < r ^ m - 1) :
    x i ≠ 0 :=
  (hx.2.1 i hi1 hi2).1

/-- In a square-ordered enumeration, elements at indices in `[(r ^ m - 1) / 2, r ^ m - 1)` are
non-squares. -/
theorem IsSquareOrderedEquiv.not_isSquare {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    {hE : Fintype.card E = r ^ m} {x : Fin (r ^ m) ≃ E}
    (hx : IsSquareOrderedEquiv hE x) {i : Fin (r ^ m)}
    (hi1 : (r ^ m - 1) / 2 ≤ i.val) (hi2 : i.val < r ^ m - 1) :
    ¬ IsSquare (x i) :=
  (hx.2.1 i hi1 hi2).2

/-- In a square-ordered enumeration, the last element `x (r ^ m - 1)` is `0`. -/
theorem IsSquareOrderedEquiv.last {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    {hE : Fintype.card E = r ^ m} {x : Fin (r ^ m) ≃ E}
    (hx : IsSquareOrderedEquiv hE x) :
    x ⟨r ^ m - 1, Nat.sub_lt (hE ▸ Fintype.card_pos) zero_lt_one⟩ = 0 :=
  hx.2.2

/-- Every finite field `E` of odd cardinality `r ^ m` admits a square-ordered enumeration
`x : Fin (r ^ m) ≃ E`. -/
theorem exists_isSquareOrderedEquiv {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    (hr : Odd r) (hE : Fintype.card E = r ^ m) :
    ∃ x : Fin (r ^ m) ≃ E, IsSquareOrderedEquiv hE x := by
  classical
  have hpos : 0 < r ^ m := hE ▸ Fintype.card_pos
  have hEodd : Odd (r ^ m) := hr.pow
  have h2r : 2 ∣ r ^ m - 1 := by
    obtain ⟨t, ht⟩ := hEodd
    exact ⟨t, by omega⟩
  have hcardU : Fintype.card Eˣ = r ^ m - 1 := by rw [Fintype.card_units, hE]
  have hm1_ne : (-1 : Eˣ) ≠ 1 := by
    intro h
    have h2 : (2 : E) = 0 := by
      have hval : (-1 : E) = 1 := congrArg Units.val h
      linear_combination -hval
    have hchar2 : CharP E 2 := ⟨fun n ↦ by
      rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul,
        zero_add]
      rcases Nat.mod_two_eq_zero_or_one n with hm2 | hm2 <;>
        simp [hm2, Nat.dvd_iff_mod_eq_zero]⟩
    obtain ⟨n, _, hn⟩ := FiniteField.card E 2
    have hdvd2 : 2 ∣ Fintype.card E := hn ▸ dvd_pow_self 2 n.pos.ne'
    rw [hE] at hdvd2
    obtain ⟨k, hk⟩ := hdvd2
    obtain ⟨t, ht⟩ := hEodd
    omega
  let sqHom : Eˣ →* Eˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b ↦ mul_pow a b 2 }
  let sKer : Finset Eˣ := {1, -1}
  have hmem_ker : ∀ u : Eˣ, u ∈ sqHom.ker ↔ u ∈ sKer := by
    intro u
    rw [MonoidHom.mem_ker]
    change u ^ 2 = 1 ↔ u ∈ ({1, -1} : Finset Eˣ)
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Units.val_inj, Units.val_one,
      Units.val_neg]
  let eKer : sqHom.ker ≃ sKer :=
    ⟨fun u ↦ ⟨u.1, (hmem_ker u.1).mp u.2⟩, fun u ↦ ⟨u.1, (hmem_ker u.1).mpr u.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hcard_ker : Fintype.card sqHom.ker = 2 := by
    rw [Fintype.card_congr eKer, Fintype.card_coe, Finset.card_pair hm1_ne.symm]
  have hprod : Fintype.card (Eˣ ⧸ sqHom.ker) * Fintype.card sqHom.ker = Fintype.card Eˣ := by
    simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using
      Subgroup.index_mul_card sqHom.ker
  have hquot : Fintype.card (Eˣ ⧸ sqHom.ker) = Fintype.card sqHom.range :=
    Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  have hcard_range : Fintype.card sqHom.range = (r ^ m - 1) / 2 := by
    rw [hcard_ker, hquot, hcardU] at hprod
    omega
  let eSq : sqHom.range ≃ {a : E // a ≠ 0 ∧ IsSquare a} :=
    ⟨fun u ↦ ⟨(u.1 : E), u.1.ne_zero, by
        obtain ⟨v, hv⟩ := u.2
        exact ⟨(v : E), by rw [← hv]; simp [sqHom, sq]⟩⟩,
      fun a ↦ ⟨Units.mk0 a.1 a.2.1, ⟨Units.mk0 a.2.2.choose (fun h ↦
        a.2.1 (by rw [a.2.2.choose_spec, h, mul_zero])), Units.ext (by
          simpa [sqHom, sq] using a.2.2.choose_spec.symm)⟩⟩,
      fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hcard_sq : Fintype.card {a : E // a ≠ 0 ∧ IsSquare a} = (r ^ m - 1) / 2 := by
    rw [← Fintype.card_congr eSq, hcard_range]
  let eNZ : Eˣ ≃ {a : E // a ≠ 0} :=
    ⟨fun u ↦ ⟨(u : E), u.ne_zero⟩, fun a ↦ Units.mk0 a.1 a.2,
      fun _ ↦ Units.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let eSplitNZ : {a : E // a ≠ 0} ≃
      {a : E // a ≠ 0 ∧ IsSquare a} ⊕ {a : E // a ≠ 0 ∧ ¬ IsSquare a} :=
    ⟨fun a ↦ if hsq : IsSquare a.1 then Sum.inl ⟨a.1, a.2, hsq⟩ else Sum.inr ⟨a.1, a.2, hsq⟩,
      Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun a ↦ ⟨a.1, a.2.1⟩),
      fun a ↦ by by_cases hsq : IsSquare a.1 <;> simp [hsq],
      by rintro (⟨a, ha, hsq⟩ | ⟨a, ha, hnsq⟩) <;> simp [*]⟩
  have hcard_nsq : Fintype.card {a : E // a ≠ 0 ∧ ¬ IsSquare a} = (r ^ m - 1) / 2 := by
    have htot : Fintype.card {a : E // a ≠ 0} = r ^ m - 1 := by
      rw [← Fintype.card_congr eNZ, hcardU]
    have hsum := Fintype.card_congr eSplitNZ
    rw [htot, Fintype.card_sum, hcard_sq] at hsum
    omega
  let e₁ : Fin ((r ^ m - 1) / 2) ≃ {a : E // a ≠ 0 ∧ IsSquare a} :=
    (Fintype.equivFinOfCardEq hcard_sq).symm
  let e₂ : Fin ((r ^ m - 1) / 2) ≃ {a : E // a ≠ 0 ∧ ¬ IsSquare a} :=
    (Fintype.equivFinOfCardEq hcard_nsq).symm
  let e₀ : Unit ≃ {a : E // a = 0} :=
    ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ (), fun ⟨⟩ ↦ rfl, fun ⟨a, ha⟩ ↦ Subtype.ext ha.symm⟩
  let eSum : {a : E // a ≠ 0 ∧ IsSquare a} ⊕
      ({a : E // a ≠ 0 ∧ ¬ IsSquare a} ⊕ {a : E // a = 0}) ≃ E :=
    ⟨Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val),
      fun a ↦ if ha : a = 0 then Sum.inr (Sum.inr ⟨a, ha⟩)
        else if hsq : IsSquare a then Sum.inl ⟨a, ha, hsq⟩ else Sum.inr (Sum.inl ⟨a, ha, hsq⟩),
      by rintro (⟨a, ha, hsq⟩ | ⟨a, ha, hnsq⟩ | ⟨a, ha⟩) <;> simp [*],
      fun a ↦ by by_cases ha : a = 0 <;> by_cases hsq : IsSquare a <;> simp [ha, hsq]⟩
  let toSum : Fin (r ^ m) → Fin ((r ^ m - 1) / 2) ⊕ (Fin ((r ^ m - 1) / 2) ⊕ Unit) := fun i ↦
    if h1 : i.val < (r ^ m - 1) / 2 then Sum.inl ⟨i.val, h1⟩
    else if h2 : i.val < r ^ m - 1 then
      Sum.inr (Sum.inl ⟨i.val - (r ^ m - 1) / 2, by omega⟩)
    else Sum.inr (Sum.inr ())
  let ofSum : Fin ((r ^ m - 1) / 2) ⊕ (Fin ((r ^ m - 1) / 2) ⊕ Unit) → Fin (r ^ m)
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨(r ^ m - 1) / 2 + j.val, by omega⟩
    | Sum.inr (Sum.inr ()) => ⟨r ^ m - 1, by omega⟩
  let eFin : Fin (r ^ m) ≃ Fin ((r ^ m - 1) / 2) ⊕ (Fin ((r ^ m - 1) / 2) ⊕ Unit) :=
    ⟨toSum, ofSum,
      fun ⟨i, hi⟩ ↦ by
        dsimp only [toSum]
        split_ifs <;> ext <;> dsimp only [ofSum] <;> omega,
      by
        rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨⟩) <;> dsimp only [ofSum, toSum]
        · rw [dite_eq_left_of_eq_true (eq_true hj)]
        · have h1 : ¬ ((r ^ m - 1) / 2 + j < (r ^ m - 1) / 2) := by omega
          have h2 : (r ^ m - 1) / 2 + j < r ^ m - 1 := by omega
          simp only [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          congr 1; congr 1; ext; dsimp only; omega
        · have h1 : ¬ (r ^ m - 1 < (r ^ m - 1) / 2) := by omega
          have h2 : ¬ (r ^ m - 1 < r ^ m - 1) := lt_irrefl _
          simp only [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2)]⟩
  let x : Fin (r ^ m) ≃ E :=
    eFin.trans ((Equiv.sumCongr e₁ (Equiv.sumCongr e₂ e₀)).trans eSum)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    have hfin : eFin i = Sum.inl ⟨i.val, hi⟩ := dite_eq_left_of_eq_true (eq_true hi)
    have hx : x i = (e₁ ⟨i.val, hi⟩).1 := by simp [x, hfin, eSum]
    exact hx ▸ (e₁ ⟨i.val, hi⟩).2
  · intro i hi1 hi2
    have hnot1 : ¬ i.val < (r ^ m - 1) / 2 := not_lt.mpr hi1
    have hfin : eFin i = Sum.inr (Sum.inl ⟨i.val - (r ^ m - 1) / 2, by omega⟩) := by
      change toSum i = _
      dsimp only [toSum]
      simp only [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hi2)]
    have hx : x i = (e₂ ⟨i.val - (r ^ m - 1) / 2, by omega⟩).1 := by simp [x, hfin, eSum]
    exact hx ▸ (e₂ ⟨i.val - (r ^ m - 1) / 2, by omega⟩).2
  · have hnot1 : ¬ (r ^ m - 1) < (r ^ m - 1) / 2 := by omega
    have hfin : eFin ⟨r ^ m - 1, Nat.sub_lt hpos zero_lt_one⟩ = Sum.inr (Sum.inr ()) := by
      change toSum ⟨r ^ m - 1, _⟩ = _
      dsimp only [toSum]
      simp only [dite_eq_right_of_eq_false (eq_false hnot1),
        dite_eq_right_of_eq_false (eq_false (lt_irrefl _))]
    simp [x, hfin, e₀, eSum]

/-!
### Matrix Diagonalization `P_K * Q = Q * Λ`
-/

/-- The `ι × ι` character matrix `Q` associated with an enumeration `x : ι ≃ E`, whose
`(i, j)`-entry is `(traceAddChar r ζ hζ (x j) (x i) : K)`. -/
def diagBasisMatrix (r : ℕ) [NeZero r] {E K ι : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : ι ≃ E) : Matrix ι ι K :=
  Matrix.of fun i j ↦ (traceAddChar r ζ hζ (x j) (x i) : K)

/-- Entry evaluation lemma for `diagBasisMatrix`. -/
@[simp]
theorem diagBasisMatrix_apply (r : ℕ) [NeZero r] {E K ι : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : ι ≃ E) (i j : ι) :
    diagBasisMatrix r ζ hζ x i j = (traceAddChar r ζ hζ (x j) (x i) : K) :=
  rfl

/-- Eigenvalue `θ_a = algebraMap F K v + g(φ_K, χ_a)` of `P_K` on the eigenvector `η_a`. -/
def thetaEigenvalue (r : ℕ) [NeZero r] {E F K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) : K :=
  algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)

/-- Definitional equation for `thetaEigenvalue`. -/
theorem thetaEigenvalue_def (r : ℕ) [NeZero r] {E F K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    thetaEigenvalue r ζ hζ φ v a =
      algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a) :=
  rfl

/-- Diagonalization identity `P_K * Q = Q * diagonal (fun j ↦ θ_{x j})` over `K`. -/
theorem codeMatrix_mul_diagBasisMatrix (r : ℕ) [NeZero r] {E F K ι : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (x : ι ≃ E) :
    ((codeMatrix φ v).submatrix x x).map (algebraMap F K) * diagBasisMatrix r ζ hζ x =
      diagBasisMatrix r ζ hζ x * Matrix.diagonal (fun j ↦ thetaEigenvalue r ζ hζ φ v (x j)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hcol :
      (∑ k : ι, ((codeMatrix φ v).submatrix x x).map (algebraMap F K) i k *
        diagBasisMatrix r ζ hζ x k j) =
        ((codeMatrix φ v).map (algebraMap F K) *ᵥ charEigenvector r ζ hζ (x j)) (x i) := by
    rw [Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv x
      (fun k ↦ ((codeMatrix φ v).submatrix x x).map (algebraMap F K) i k *
        diagBasisMatrix r ζ hζ x k j)
      (fun y ↦ ((codeMatrix φ v).map (algebraMap F K)) (x i) y *
        charEigenvector r ζ hζ (x j) y)
      fun k ↦ by simp [charEigenvector_apply]
  rw [hcol, codeMatrix_mulVec_charEigenvector, Pi.smul_apply, smul_eq_mul, charEigenvector_apply,
    diagBasisMatrix_apply, thetaEigenvalue_def, mul_comm]

/-- For `v = 0` and nontrivial `φ`, `thetaEigenvalue` vanishes at `a = 0`. -/
theorem thetaEigenvalue_zero_of_ne_one (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) :
    thetaEigenvalue r ζ hζ φ 0 0 = 0 := by
  rw [thetaEigenvalue_def, map_zero, zero_add, traceAddChar_zero,
    gaussPairSum_of_ne_one_one ((liftMulHom_ne_one_iff φ).mpr hφ)]

/-- For `v = 0` and `φ ^ 2 = 1`, `thetaEigenvalue` equals `g(φ_K, χ_1)` on nonzero squares `a`. -/
theorem thetaEigenvalue_eq_zero_of_sq_eq_one_of_isSquare (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (hφ2 : φ ^ 2 = 1)
    {a : E} (ha : a ≠ 0) (hsq : IsSquare a) :
    thetaEigenvalue r ζ hζ φ 0 a =
      gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1) := by
  rw [thetaEigenvalue_def, map_zero, zero_add]
  let u : Eˣ := Units.mk0 a ha
  have hu : (u : E) = a := rfl
  obtain ⟨y, hy⟩ := hsq
  have hy0 : y ≠ 0 := fun h ↦ ha (by rw [hy, h, mul_zero])
  let w : Eˣ := Units.mk0 y hy0
  have huw : u = w ^ 2 := Units.ext (by simp [u, w, hy, sq])
  have hφu : φ⁻¹ u = 1 := by
    rw [huw, map_pow, ← MonoidHom.pow_apply, inv_pow, hφ2, inv_one, MonoidHom.one_apply]
  rw [← hu, gaussPairSum_traceAddChar_unit]
  have hφu' : φ u⁻¹ = 1 := by rw [map_inv, ← MonoidHom.inv_apply, hφu]
  have hlift : ((liftMulHom (K := K) φ)⁻¹ u : K) = 1 := by
    rw [MonoidHom.inv_apply, ← map_inv, liftMulHom_apply, hφu', Units.val_one, map_one]
  rw [hlift, one_mul]

private lemma eq_neg_one_of_sq_eq_one_of_ne_one_of_not_isSquare {E F : Type*}
    [Field E] [Finite E] [Field F]
    {φ : Eˣ →* Fˣ} (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1) {u : Eˣ} (hnsq : ¬ IsSquare u) :
    φ u = -1 := by
  classical
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp hφ
  have hsq0 : (φ u₀ : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hφ2, MonoidHom.one_apply,
      Units.val_one]
  have hφu₀ : φ u₀ = -1 := by
    rcases sq_eq_one_iff.mp hsq0 with h1 | hm1
    · exact absurd (Units.ext h1) hu₀
    · exact Units.ext hm1
  have hnsq₀ : ¬ IsSquare u₀ := by
    rintro ⟨w, hw⟩
    have h1 : φ (w * w) = 1 := by
      rw [← sq, map_pow, ← MonoidHom.pow_apply, hφ2, MonoidHom.one_apply]
    exact hu₀ (hw ▸ h1)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  obtain ⟨k₀, hk₀⟩ := Subgroup.mem_zpowers_iff.mp (hg u₀)
  have hk_odd : Odd k := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    apply hnsq
    refine ⟨g ^ t, ?_⟩
    rw [← hk, ← zpow_add]
  have hk₀_odd : Odd k₀ := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    apply hnsq₀
    refine ⟨g ^ t, ?_⟩
    rw [← hk₀, ← zpow_add]
  obtain ⟨d, hd⟩ := hk_odd.sub_odd hk₀_odd
  have hsq_div : IsSquare (u * u₀⁻¹) := by
    refine ⟨g ^ d, ?_⟩
    rw [← hk, ← hk₀, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, hd, zpow_add]
  obtain ⟨w, hw⟩ := hsq_div
  have hφ_div : φ (u * u₀⁻¹) = 1 := by
    rw [hw, ← sq, map_pow, ← MonoidHom.pow_apply, hφ2, MonoidHom.one_apply]
  rw [map_mul, map_inv, hφu₀, inv_neg_one] at hφ_div
  have hmul : (φ u : F) * (-1) = 1 := by
    simpa using congrArg Units.val hφ_div
  have hval : (φ u : F) = -1 := by linear_combination -hmul
  exact Units.ext hval

/-- For `v = 0` and order-`2` `φ` (`φ ≠ 1` and `φ ^ 2 = 1`), `thetaEigenvalue` equals
`-g(φ_K, χ_1)` on non-squares `a ≠ 0`. -/
theorem thetaEigenvalue_eq_zero_of_sq_eq_one_of_not_isSquare (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1)
    {a : E} (ha : a ≠ 0) (hnsq : ¬ IsSquare a) :
    thetaEigenvalue r ζ hζ φ 0 a =
      -gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1) := by
  rw [thetaEigenvalue_def, map_zero, zero_add]
  let u : Eˣ := Units.mk0 a ha
  have hu : (u : E) = a := rfl
  have hnsq_u : ¬ IsSquare u := by
    rintro ⟨w, hw⟩
    apply hnsq
    exact ⟨(w : E), by rw [← hu, hw, Units.val_mul]⟩
  have hφu : φ⁻¹ u = -1 := by
    rw [MonoidHom.inv_apply,
      eq_neg_one_of_sq_eq_one_of_ne_one_of_not_isSquare hφ hφ2 hnsq_u, inv_neg_one]
  rw [← hu, gaussPairSum_traceAddChar_unit]
  have hφu' : φ u⁻¹ = -1 := by rw [map_inv, ← MonoidHom.inv_apply, hφu]
  have hlift : ((liftMulHom (K := K) φ)⁻¹ u : K) = -1 := by
    rw [MonoidHom.inv_apply, ← map_inv, liftMulHom_apply, hφu',
      Units.val_neg, Units.val_one, map_neg, map_one]
  rw [hlift, neg_one_mul]

/-- Explicit diagonalization for `N = 2` and `v = 0`:
`P_K * Q = Q * (g(φ_K, χ_1) • diag(1, ..., 1, -1, ..., -1, 0))`. -/
theorem codeMatrix_mul_diagBasisMatrix_eq_smul_diagonal {r m : ℕ} [NeZero r]
    {E F K : Type*} [Field E] [Fintype E] [Algebra (ZMod r) E]
    [Field F] [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x) :
    ((codeMatrix φ 0).submatrix x x).map (algebraMap F K) * diagBasisMatrix r ζ hζ x =
      diagBasisMatrix r ζ hζ x *
        (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1) •
          Matrix.diagonal (fun j : Fin (r ^ m) ↦
            if j.val < (r ^ m - 1) / 2 then (1 : K)
            else if j.val < r ^ m - 1 then -1
            else 0)) := by
  rw [codeMatrix_mul_diagBasisMatrix]
  congr 1
  rw [← Matrix.diagonal_smul]
  congr 1
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with h1 h2
  · rw [thetaEigenvalue_eq_zero_of_sq_eq_one_of_isSquare r ζ hζ φ hφ2
      (hx.ne_zero_of_lt_half h1) (hx.isSquare h1), mul_one]
  · have hge : (r ^ m - 1) / 2 ≤ j.val := not_lt.mp h1
    rw [thetaEigenvalue_eq_zero_of_sq_eq_one_of_not_isSquare r ζ hζ φ hφ hφ2
      (hx.ne_zero_of_half_le hge h2) (hx.not_isSquare hge h2), mul_neg_one]
  · have hj_val : j.val = r ^ m - 1 := by omega
    have hj : j = ⟨r ^ m - 1, Nat.sub_lt (hE ▸ Fintype.card_pos) zero_lt_one⟩ :=
      Fin.ext hj_val
    rw [hj, hx.last, thetaEigenvalue_zero_of_ne_one r ζ hζ φ hφ, mul_zero]

/-!
### Character-Block Row Vectors `μ_{x_i}` and `ν_{x_i}` and Codeword Equations
-/

/-- The `i`-th row vector `μ_{x_i} : Fin ((r ^ m - 1) / 2) → K` of the nonzero-square character
block `(η_{x_0}, ..., η_{x_{(r^m - 3) / 2}})`. -/
def muVec (r : ℕ) [NeZero r] {m : ℕ} {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (i : Fin (r ^ m)) : Fin ((r ^ m - 1) / 2) → K :=
  fun j ↦ (traceAddChar r ζ hζ (x ⟨j.val, by omega⟩) (x i) : K)

/-- Entry evaluation lemma for `muVec`. -/
@[simp]
theorem muVec_apply (r : ℕ) [NeZero r] {m : ℕ} {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (i : Fin (r ^ m)) (j : Fin ((r ^ m - 1) / 2)) :
    muVec r ζ hζ x i j = (traceAddChar r ζ hζ (x ⟨j.val, by omega⟩) (x i) : K) :=
  rfl

/-- The `i`-th row vector `ν_{x_i} : Fin ((r ^ m - 1) / 2) → K` of the non-square character
block `(η_{x_{(r^m - 1) / 2}}, ..., η_{x_{r^m - 2}})`. -/
def nuVec (r : ℕ) [NeZero r] {m : ℕ} {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (i : Fin (r ^ m)) : Fin ((r ^ m - 1) / 2) → K :=
  fun j ↦ (traceAddChar r ζ hζ (x ⟨(r ^ m - 1) / 2 + j.val, by omega⟩) (x i) : K)

/-- Entry evaluation lemma for `nuVec`. -/
@[simp]
theorem nuVec_apply (r : ℕ) [NeZero r] {m : ℕ} {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (i : Fin (r ^ m)) (j : Fin ((r ^ m - 1) / 2)) :
    nuVec r ζ hζ x i j =
      (traceAddChar r ζ hζ (x ⟨(r ^ m - 1) / 2 + j.val, by omega⟩) (x i) : K) :=
  rfl

private lemma vecMul_diagBasisMatrix_eq {r m : ℕ} [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ)
    (x : Fin (r ^ m) ≃ E) (k : Fin (r ^ m) → F) (j : Fin (r ^ m)) :
    let l := k ᵥ* ((codeMatrix φ 0).submatrix x x)
    (∑ i : Fin (r ^ m), algebraMap F K (l i) * diagBasisMatrix r ζ hζ x i j) =
      (∑ i : Fin (r ^ m), algebraMap F K (k i) * diagBasisMatrix r ζ hζ x i j) *
        thetaEigenvalue r ζ hζ φ 0 (x j) := by
  intro l
  let kK : Fin (r ^ m) → K := fun i ↦ algebraMap F K (k i)
  let lK : Fin (r ^ m) → K := fun i ↦ algebraMap F K (l i)
  have hlK : lK = kK ᵥ* (((codeMatrix φ 0).submatrix x x).map (algebraMap F K)) := by
    ext i'
    simp [lK, l, kK, Matrix.vecMul_apply, dotProduct, map_sum, map_mul]
  calc (∑ i : Fin (r ^ m), algebraMap F K (l i) * diagBasisMatrix r ζ hζ x i j)
      = (lK ᵥ* diagBasisMatrix r ζ hζ x) j := rfl
    _ = ((kK ᵥ* (((codeMatrix φ 0).submatrix x x).map (algebraMap F K))) ᵥ*
          diagBasisMatrix r ζ hζ x) j := by rw [hlK]
    _ = (kK ᵥ* ((((codeMatrix φ 0).submatrix x x).map (algebraMap F K)) *
          diagBasisMatrix r ζ hζ x)) j := by rw [Matrix.vecMul_vecMul]
    _ = (kK ᵥ* (diagBasisMatrix r ζ hζ x *
          Matrix.diagonal (fun j' ↦ thetaEigenvalue r ζ hζ φ 0 (x j')))) j := by
            rw [codeMatrix_mul_diagBasisMatrix]
    _ = ((kK ᵥ* diagBasisMatrix r ζ hζ x) ᵥ*
          Matrix.diagonal (fun j' ↦ thetaEigenvalue r ζ hζ φ 0 (x j'))) j := by
            rw [Matrix.vecMul_vecMul]
    _ = (∑ i : Fin (r ^ m), algebraMap F K (k i) * diagBasisMatrix r ζ hζ x i j) *
          thetaEigenvalue r ζ hζ φ 0 (x j) := by
            rw [Matrix.vecMul_diagonal]
            rfl

/-- Square-block codeword equation: for `l = k ᵥ* P_x` and `v = 0` with `φ ^ 2 = 1`,
`∑ i, (l_i - g k_i) • μ_{x_i} = 0`. -/
theorem codeword_muVec_sum_eq_zero {r m : ℕ} [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m) (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (φ : Eˣ →* Fˣ) (hφ2 : φ ^ 2 = 1)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x) (k : Fin (r ^ m) → F) :
    let l := k ᵥ* ((codeMatrix φ 0).submatrix x x)
    let g := gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1)
    ∑ i : Fin (r ^ m),
      (algebraMap F K (l i) - g * algebraMap F K (k i)) • muVec r ζ hζ x i = 0 := by
  intro l g
  ext j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, muVec_apply]
  let j : Fin (r ^ m) := ⟨j'.val, by omega⟩
  have hj_lt : j.val < (r ^ m - 1) / 2 := j'.isLt
  have hθ : thetaEigenvalue r ζ hζ φ 0 (x j) = g :=
    thetaEigenvalue_eq_zero_of_sq_eq_one_of_isSquare r ζ hζ φ hφ2
      (hx.ne_zero_of_lt_half hj_lt) (hx.isSquare hj_lt)
  have hrel := vecMul_diagBasisMatrix_eq ζ hζ φ x k j
  dsimp only at hrel
  rw [hθ] at hrel
  simp only [diagBasisMatrix_apply] at hrel
  calc ∑ i : Fin (r ^ m),
        (algebraMap F K (l i) - g * algebraMap F K (k i)) *
          (traceAddChar r ζ hζ (x j) (x i) : K)
      = ∑ i : Fin (r ^ m),
          (algebraMap F K (l i) * (traceAddChar r ζ hζ (x j) (x i) : K) -
            (algebraMap F K (k i) * (traceAddChar r ζ hζ (x j) (x i) : K)) * g) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : Fin (r ^ m), algebraMap F K (l i) * (traceAddChar r ζ hζ (x j) (x i) : K)) -
          (∑ i : Fin (r ^ m),
            algebraMap F K (k i) * (traceAddChar r ζ hζ (x j) (x i) : K)) * g := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = 0 := by rw [hrel, sub_self]

/-- Non-square-block codeword equation: for `l = k ᵥ* P_x` and `v = 0` with `φ ≠ 1` and `φ ^ 2 = 1`,
`∑ i, (l_i + g k_i) • ν_{x_i} = 0`. -/
theorem codeword_nuVec_sum_eq_zero {r m : ℕ} [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m)
    (h2r : 2 ∣ r ^ m - 1) (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x) (k : Fin (r ^ m) → F) :
    let l := k ᵥ* ((codeMatrix φ 0).submatrix x x)
    let g := gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1)
    ∑ i : Fin (r ^ m),
      (algebraMap F K (l i) + g * algebraMap F K (k i)) • nuVec r ζ hζ x i = 0 := by
  intro l g
  ext j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nuVec_apply]
  let j : Fin (r ^ m) := ⟨(r ^ m - 1) / 2 + j'.val, by omega⟩
  have hj_ge : (r ^ m - 1) / 2 ≤ j.val := Nat.le_add_right _ _
  have hj_lt : j.val < r ^ m - 1 := by
    obtain ⟨t, ht⟩ := h2r
    have hlt : j'.val < (r ^ m - 1) / 2 := j'.isLt
    dsimp only [j]
    omega
  have hθ : thetaEigenvalue r ζ hζ φ 0 (x j) = -g :=
    thetaEigenvalue_eq_zero_of_sq_eq_one_of_not_isSquare r ζ hζ φ hφ hφ2
      (hx.ne_zero_of_half_le hj_ge hj_lt) (hx.not_isSquare hj_ge hj_lt)
  have hrel := vecMul_diagBasisMatrix_eq ζ hζ φ x k j
  dsimp only at hrel
  rw [hθ] at hrel
  simp only [diagBasisMatrix_apply] at hrel
  calc ∑ i : Fin (r ^ m),
        (algebraMap F K (l i) + g * algebraMap F K (k i)) *
          (traceAddChar r ζ hζ (x j) (x i) : K)
      = ∑ i : Fin (r ^ m),
          (algebraMap F K (l i) * (traceAddChar r ζ hζ (x j) (x i) : K) -
            (algebraMap F K (k i) * (traceAddChar r ζ hζ (x j) (x i) : K)) * (-g)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : Fin (r ^ m), algebraMap F K (l i) * (traceAddChar r ζ hζ (x j) (x i) : K)) -
          (∑ i : Fin (r ^ m),
            algebraMap F K (k i) * (traceAddChar r ζ hζ (x j) (x i) : K)) * (-g) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = 0 := by rw [hrel, sub_self]

/-- Parity-check coordinate sum equation: for `l = k ᵥ* P_x` and nontrivial `φ`,
`∑ i, l i = 0`. -/
theorem codeword_parity_sum_eq_zero {E F ι : Type*} [Field E] [Finite E]
    [Field F] [Fintype ι] (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (x : ι ≃ E) (k : ι → F) :
    ∑ i : ι, (k ᵥ* ((codeMatrix φ 0).submatrix x x)) i = 0 := by
  classical
  let _ := Fintype.ofFinite E
  simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.submatrix_apply,
    codeMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  have hcol : (∑ i : ι, codeMatrixEntry φ 0 (x i - x a)) = 0 := by
    calc (∑ i : ι, codeMatrixEntry φ 0 (x i - x a))
        = ∑ y : E, codeMatrixEntry φ 0 (y - x a) :=
            Fintype.sum_equiv x _ _ fun _ ↦ rfl
      _ = ∑ z : E, codeMatrixEntry φ 0 z :=
            Fintype.sum_equiv (Equiv.subRight (x a)) _ _ fun _ ↦ rfl
      _ = codeMatrixEntry φ 0 0 + ∑ u : Eˣ, codeMatrixEntry φ 0 (u : E) := by
            have h1 : (∑ z : E, codeMatrixEntry φ 0 z) =
                codeMatrixEntry φ 0 0 +
                  ∑ z ∈ Finset.univ.erase (0 : E), codeMatrixEntry φ 0 z :=
              (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))).symm
            have h2 : (∑ u : Eˣ, codeMatrixEntry φ 0 (u : E)) =
                ∑ z ∈ Finset.univ.erase (0 : E), codeMatrixEntry φ 0 z := by
              refine Finset.sum_bij (fun u _ ↦ (u : E))
                (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ Units.ext h)
                (fun z hz ↦ ⟨Units.mk0 z (Finset.mem_erase.mp hz).1, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [h1, h2]
      _ = 0 := by
            rw [codeMatrixEntry_zero, zero_add]
            simp_rw [codeMatrixEntry_units]
            exact sum_units_mulHom_of_ne_one hφ
  rw [hcol, mul_zero]

/-!
### Theorem 6.1: Minimum Distance Lower Bound
-/

private lemma hammingNorm_sum_elim {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    (k l : ι → F) :
    hammingNorm (Sum.elim k l) = hammingNorm k + hammingNorm l := by
  classical
  simp only [hammingNorm]
  have huniv : (Finset.univ : Finset (ι ⊕ ι)) =
      (Finset.univ : Finset ι).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset ι).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (i | i) <;> simp
  have hdisj : Disjoint
      ((Finset.univ : Finset ι).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset ι).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at h1 h2
    rcases h1 with ⟨a, rfl⟩
    rcases h2 with ⟨b, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
  rfl

private lemma vecMul_one_fromCols_eq_sum_elim {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing F] (P : Matrix ι ι F) (k : ι → F) :
    k ᵥ* Matrix.fromCols (1 : Matrix ι ι F) P = Sum.elim k (k ᵥ* P) := by
  ext (i | i)
  · simp [Matrix.vecMul_fromCols]
  · simp [Matrix.vecMul_fromCols]

private lemma eq_zero_of_linearIndependent_subset {α V K : Type*}
    [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    {v : α → V} {u : α → K} {A : ℕ} [Fintype α]
    (hsum : (∑ i : α, u i • v i) = 0)
    (hcard : (Finset.univ.filter (fun i ↦ u i ≠ 0)).card ≤ A)
    (hA : A ≤ Fintype.card α)
    (hli : ∀ s : Finset α, s.card = A → LinearIndependent K (fun i : s ↦ v i.1)) :
    ∀ i : α, u i = 0 := by
  let S : Finset α := Finset.univ.filter (fun i ↦ u i ≠ 0)
  classical
  obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hcard hA
  have hsum_T : (∑ i : T, u i.1 • v i.1) = 0 := by
    calc (∑ i : T, u i.1 • v i.1)
        = ∑ i ∈ T, u i • v i := Finset.sum_coe_sort T (fun i ↦ u i • v i)
      _ = ∑ i : α, u i • v i := by
          refine Finset.sum_subset (Finset.subset_univ T) fun i _ hiT ↦ ?_
          have hiS : i ∉ S := fun h ↦ hiT (hST h)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
          rw [hiS, zero_smul]
      _ = 0 := hsum
  have hT_zero := (Fintype.linearIndependent_iff.mp (hli T hT_card)) (fun i : T ↦ u i.1) hsum_T
  intro i
  by_cases hiT : i ∈ T
  · exact hT_zero ⟨i, hiT⟩
  · have hiS : i ∉ S := fun h ↦ hiT (hST h)
    simpa [S] using hiS

/-- General minimum distance lower bound for `systematicCode φ 0` when `φ : Eˣ →* Fˣ` has
`φ ≠ 1` and `φ ^ 2 = 1`: if every `A`-element subset of `{μ_{x_i}}` and of `{ν_{x_i}}` is
`K`-linearly independent (`0 < A ≤ r ^ m`), then `d_min(C_{(φ, 0)}) ≥ A + 1`. -/
theorem hammingMinDist_ge_succ_of_linearIndependent_of_sq_eq_one
    {r m p A : ℕ} [NeZero r] (hr : r.Prime) (hm : 0 < m)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Finite F] [DecidableEq F] [CharP F p]
    [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m) (hp : p.Prime) (hp_odd : Odd p) (hpr : p ≠ r)
    (h2r : 2 ∣ r ^ m - 1)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x)
    (hA_pos : 0 < A) (hA_le : A ≤ r ^ m)
    (hmu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ muVec r ζ hζ x i.1))
    (hnu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ nuVec r ζ hζ x i.1)) :
    A + 1 ≤ ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist := by
  classical
  let _ := Fintype.ofFinite F
  have hreindex :
      ((systematicCodeIndexed φ 0 x : Set (Fin (r ^ m) ⊕ Fin (r ^ m) → F))).hammingMinDist =
        ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist := by
    rw [systematicCodeIndexed_eq_reindex]
    exact (TauCeti.isPermutationEquivalent_reindex (systematicCode φ 0)
      (Equiv.sumCongr x x)).hammingMinDist_eq
  rw [← hreindex]
  have hcard_pos : 0 < r ^ m := lt_of_lt_of_le hA_pos hA_le
  have hdim : Module.finrank F (systematicCodeIndexed φ 0 x) = r ^ m := by
    rw [finrank_systematicCodeIndexed, Fintype.card_fin]
  have hne_bot : systematicCodeIndexed φ 0 x ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  have hne_bot' : (systematicCodeIndexed φ 0 x).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne_bot']
  intro c hc hc0
  rw [Submodule.mem_toAddSubgroup, systematicCodeIndexed_def, Matrix.mem_generatedBy_iff] at hc
  obtain ⟨k, rfl⟩ := hc
  by_contra! hwt
  have hwt_le : hammingNorm
      (k ᵥ* Matrix.fromCols (1 : Matrix (Fin (r ^ m)) (Fin (r ^ m)) F)
        ((codeMatrix φ 0).submatrix x x)) ≤ A := by omega
  let Px : Matrix (Fin (r ^ m)) (Fin (r ^ m)) F := (codeMatrix φ 0).submatrix x x
  let l : Fin (r ^ m) → F := k ᵥ* Px
  let g : K := gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ 1)
  let u : Fin (r ^ m) → K := fun i ↦ algebraMap F K (l i) - g * algebraMap F K (k i)
  let w : Fin (r ^ m) → K := fun i ↦ algebraMap F K (l i) + g * algebraMap F K (k i)
  have hnorm_eq :
      hammingNorm (k ᵥ* Matrix.fromCols (1 : Matrix (Fin (r ^ m)) (Fin (r ^ m)) F) Px) =
        hammingNorm k + hammingNorm l := by
    rw [vecMul_one_fromCols_eq_sum_elim, hammingNorm_sum_elim]
  let Sk : Finset (Fin (r ^ m)) := Finset.univ.filter (fun i ↦ k i ≠ 0)
  let Sl : Finset (Fin (r ^ m)) := Finset.univ.filter (fun i ↦ l i ≠ 0)
  let Su : Finset (Fin (r ^ m)) := Finset.univ.filter (fun i ↦ u i ≠ 0)
  let Sw : Finset (Fin (r ^ m)) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  have hSu_sub : Su ⊆ Sk ∪ Sl := by
    intro i hi
    simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    by_contra! hkl
    simp only [Sk, Sl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkl
    apply hi
    simp [u, hkl.1, hkl.2]
  have hSw_sub : Sw ⊆ Sk ∪ Sl := by
    intro i hi
    simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    by_contra! hkl
    simp only [Sk, Sl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkl
    apply hi
    simp [w, hkl.1, hkl.2]
  have hSu_card : Su.card ≤ A :=
    calc Su.card ≤ (Sk ∪ Sl).card := Finset.card_le_card hSu_sub
      _ ≤ Sk.card + Sl.card := Finset.card_union_le Sk Sl
      _ = hammingNorm k + hammingNorm l := rfl
      _ ≤ A := hnorm_eq ▸ hwt_le
  have hSw_card : Sw.card ≤ A :=
    calc Sw.card ≤ (Sk ∪ Sl).card := Finset.card_le_card hSw_sub
      _ ≤ Sk.card + Sl.card := Finset.card_union_le Sk Sl
      _ = hammingNorm k + hammingNorm l := rfl
      _ ≤ A := hnorm_eq ▸ hwt_le
  have hA_fin : A ≤ Fintype.card (Fin (r ^ m)) := (Fintype.card_fin (r ^ m)).symm ▸ hA_le
  have hu_zero : ∀ i : Fin (r ^ m), u i = 0 :=
    eq_zero_of_linearIndependent_subset (codeword_muVec_sum_eq_zero hE ζ hζ φ hφ2 x hx k)
      hSu_card hA_fin hmu
  have hw_zero : ∀ i : Fin (r ^ m), w i = 0 :=
    eq_zero_of_linearIndependent_subset (codeword_nuVec_sum_eq_zero hE h2r ζ hζ φ hφ hφ2 x hx k)
      hSw_card hA_fin hnu
  have hcharK : CharP K p := RingHom.charP_iff_charP (algebraMap F K) p |>.mp inferInstance
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hgK : g ≠ 0 := by
    have hφK : liftMulHom (K := K) φ ≠ 1 := (liftMulHom_ne_one_iff φ).mpr hφ
    have hχK : traceAddChar r (E := E) (K := K) ζ hζ 1 ≠ 1 :=
      (traceAddChar_ne_one_iff hr ζ hζ 1).mpr one_ne_zero
    have hmul := gaussPairSum_mul_conj hφK hχK
    have hrF : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
    have hrK : (r : K) ≠ 0 := by
      have hmap : algebraMap F K (r : F) = (r : K) := map_natCast (algebraMap F K) r
      rw [← hmap]
      exact map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective |>.mpr hrF.ne
    have hcardK : (Fintype.card E : K) ≠ 0 := by
      rw [hE]
      rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨m', rfl⟩
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow]
      exact mul_ne_zero (pow_ne_zero m' hrK) hrK
    intro hg0
    have hg0' : gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ 1) = 0 := hg0
    rw [hg0', zero_mul] at hmul
    exact hcardK hmul.symm
  have hk_zero : k = 0 := by
    ext i
    have hui := hu_zero i
    have hwi := hw_zero i
    have hdiff : (2 : K) * g * algebraMap F K (k i) = 0 := by
      calc (2 : K) * g * algebraMap F K (k i)
          = w i - u i := by simp only [w, u]; ring
        _ = 0 - 0 := by rw [hwi, hui]
        _ = 0 := sub_zero 0
    have hmap0 : algebraMap F K (k i) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2K hgK)
    exact (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hmap0
  apply hc0
  rw [hk_zero, Matrix.zero_vecMul]

/-- Minimum distance lower bound for `systematicCode φ 0` with `N = 2` and odd `p`: if every
`A`-element subset of `{μ_{x_i}}` and of `{ν_{x_i}}` is `K`-linearly independent (`0 < A ≤ r ^ m`),
then `C_{(φ, 0)}` has minimum Hamming distance at least `A + 1`. -/
theorem hammingMinDist_ge_succ_of_linearIndependent
    {r m p q A : ℕ} [NeZero r] (hr : r.Prime) (hm : 0 < m)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m) (hp : p.Prime) (hp_odd : Odd p) (hpr : p ≠ r)
    (hF : Fintype.card F = q) (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1))
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x)
    (hA_pos : 0 < A) (hA_le : A ≤ r ^ m)
    (hmu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ muVec r ζ hζ x i.1))
    (hnu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ nuVec r ζ hζ x i.1)) :
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    A + 1 ≤ ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist := by
  intro φ
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ
    (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q one_lt_two
  have hφ2 : φ ^ 2 = 1 := pow_order_mulHomOfPrimRoots hα hβ
    (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
  exact hammingMinDist_ge_succ_of_linearIndependent_of_sq_eq_one hr hm hE hp hp_odd hpr h2r
    ζ hζ φ hφ hφ2 x hx hA_pos hA_le hmu hnu

/-- Coordinate-indexed minimum distance lower bound `A + 1 ≤ d_min(systematicCodeIndexed φ 0 x)`
for `N = 2` and odd `p` under `A`-wise linear independence of `{μ_{x_i}}` and `{ν_{x_i}}`. -/
theorem hammingMinDist_ge_succ_of_linearIndependent_indexed
    {r m p q A : ℕ} [NeZero r] (hr : r.Prime) (hm : 0 < m)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    [Field K] [Algebra F K]
    (hE : Fintype.card E = r ^ m) (hp : p.Prime) (hp_odd : Odd p) (hpr : p ≠ r)
    (hF : Fintype.card F = q) (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1))
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (x : Fin (r ^ m) ≃ E) (hx : IsSquareOrderedEquiv hE x)
    (hA_pos : 0 < A) (hA_le : A ≤ r ^ m)
    (hmu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ muVec r ζ hζ x i.1))
    (hnu : ∀ s : Finset (Fin (r ^ m)), s.card = A →
      LinearIndependent K (fun i : s ↦ nuVec r ζ hζ x i.1)) :
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    A + 1 ≤
      ((systematicCodeIndexed φ 0 x : Set (Fin (r ^ m) ⊕ Fin (r ^ m) → F))).hammingMinDist := by
  intro φ
  rw [systematicCodeIndexed_eq_reindex,
    (TauCeti.isPermutationEquivalent_reindex (systematicCode φ 0)
      (Equiv.sumCongr x x)).hammingMinDist_eq]
  exact hammingMinDist_ge_succ_of_linearIndependent hr hm hE hp hp_odd hpr hF h2r h2q hα hβ
    ζ hζ x hx hA_pos hA_le hmu hnu

/-!
### Small-`A` Specializations (`A = 1` and `A = 2`)
-/

private lemma linearIndependent_card_one_of_ne_zero {α V K : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (v : α → V) (hv : ∀ i : α, v i ≠ 0) (s : Finset α) (hs : s.card = 1) :
    LinearIndependent K (fun i : s ↦ v i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs
  intro c hc ⟨i, hi⟩
  rw [Finset.mem_singleton] at hi
  subst hi
  have hsum : c ⟨i, Finset.mem_singleton_self i⟩ • v i = 0 := by
    have h1 := Fintype.sum_subsingleton
      (fun x : ({i} : Finset α) ↦ c x • v x.1) ⟨i, Finset.mem_singleton_self i⟩
    exact h1.symm.trans hc
  exact (smul_eq_zero.mp hsum).resolve_right (hv i)

/-- Every `1`-element subset of `{μ_{x_i}}` is `K`-linearly independent whenever `3 ≤ r ^ m`. -/
theorem linearIndependent_muVec_card_one {r m : ℕ} [NeZero r] (hrm : 3 ≤ r ^ m)
    {E K : Type*} [Field E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (x : Fin (r ^ m) ≃ E)
    (s : Finset (Fin (r ^ m))) (hs : s.card = 1) :
    LinearIndependent K (fun i : s ↦ muVec r ζ hζ x i.1) := by
  refine linearIndependent_card_one_of_ne_zero (muVec r ζ hζ x) (fun i h0 ↦ ?_) s hs
  have hval := congrFun h0 ⟨0, by omega⟩
  rw [muVec_apply] at hval
  exact Units.ne_zero _ hval

/-- Every `1`-element subset of `{ν_{x_i}}` is `K`-linearly independent whenever `3 ≤ r ^ m`. -/
theorem linearIndependent_nuVec_card_one {r m : ℕ} [NeZero r] (hrm : 3 ≤ r ^ m)
    {E K : Type*} [Field E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (x : Fin (r ^ m) ≃ E)
    (s : Finset (Fin (r ^ m))) (hs : s.card = 1) :
    LinearIndependent K (fun i : s ↦ nuVec r ζ hζ x i.1) := by
  refine linearIndependent_card_one_of_ne_zero (nuVec r ζ hζ x) (fun i h0 ↦ ?_) s hs
  have hval := congrFun h0 ⟨0, by omega⟩
  rw [nuVec_apply] at hval
  exact Units.ne_zero _ hval

/-- For `3 ≤ r ^ m`, odd `p ≠ r`, and quadratic `φ`, the systematic code `C_{(φ, 0)}` has minimum
Hamming distance at least `2` (`A = 1` specialization). -/
theorem two_le_hammingMinDist_systematicCode
    {r m p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hrm : 3 ≤ r ^ m)
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    (hE : Fintype.card E = r ^ m) (hp : p.Prime) (hp_odd : Odd p) (hpr : p ≠ r)
    (hF : Fintype.card F = q) (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1)) :
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    2 ≤ ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  have hrodd : Odd r := odd_of_prime_of_two_dvd_pow_sub_one hr hm h2r
  obtain ⟨x, hx⟩ := exists_isSquareOrderedEquiv hrodd hE
  exact hammingMinDist_ge_succ_of_linearIndependent hr hm hE hp hp_odd hpr hF h2r h2q hα hβ
    (canonicalPrimRoot F r) (isPrimitiveRoot_canonicalPrimRoot F r) x hx zero_lt_one
    (by omega) (linearIndependent_muVec_card_one hrm _ _ x)
    (linearIndependent_nuVec_card_one hrm _ _ x)

private lemma traceAddChar_one_injective_of_card_eq_prime
    {r : ℕ} [NeZero r] (hr : r.Prime) {E K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (hE : Fintype.card E = r) :
    Function.Injective (fun y : E ↦ (traceAddChar r ζ hζ 1 y : K)) := by
  intro y₁ y₂ hy
  have hu : traceAddChar r ζ hζ 1 y₁ = traceAddChar r ζ hζ 1 y₂ := Units.ext hy
  have hsub1 : traceAddChar r ζ hζ 1 (y₁ - y₂) = 1 := by
    rw [AddChar.map_sub_eq_div, hu, div_self']
  let w : E := y₁ - y₂
  have hpow : ζ ^ (Algebra.trace (ZMod r) E w).val = 1 := by
    simpa [w] using hsub1
  have hdvd : r ∣ (Algebra.trace (ZMod r) E w).val := hζ.dvd_of_pow_eq_one _ hpow
  have hlt : (Algebra.trace (ZMod r) E w).val < r := ZMod.val_lt _
  have htr0 : Algebra.trace (ZMod r) E w = 0 :=
    (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  let _ : Fact r.Prime := ⟨hr⟩
  have hcard : Fintype.card E = (Fintype.card (ZMod r)) ^ Module.finrank (ZMod r) E :=
    Module.card_eq_pow_finrank (K := ZMod r) (V := E)
  rw [hE, ZMod.card] at hcard
  have hfin : Module.finrank (ZMod r) E = 1 :=
    (Nat.pow_right_injective hr.one_lt (by simpa using hcard)).symm
  have hspan : Submodule.span (ZMod r) {(1 : E)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)).trans hfin.symm)
  have hw_mem : w ∈ Submodule.span (ZMod r) {(1 : E)} := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_mem
  have hlmul : Algebra.lmul (ZMod r) E (1 : E) = LinearMap.id :=
    LinearMap.ext fun z ↦ one_mul z
  have htr1 : Algebra.trace (ZMod r) E (1 : E) = 1 := by
    rw [Algebra.trace_apply, hlmul, LinearMap.trace_id, hfin, Nat.cast_one]
  have htrw : Algebra.trace (ZMod r) E w = c := by
    rw [← hc, map_smul, htr1, smul_eq_mul, mul_one]
  have hc0 : c = 0 := htrw.symm.trans htr0
  have hw0 : w = 0 := by
    rw [← hc, hc0, zero_smul]
  exact sub_eq_zero.mp hw0

private lemma linearIndependent_pair_traceAddChar {r m : ℕ} [NeZero r] (hr : r.Prime)
    {E K : Type*} [Field E] [Fintype E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (hE : Fintype.card E = r)
    {y₀ y₁ z₁ z₂ : E} (hy : y₀ ≠ y₁) (hz : z₁ ≠ z₂)
    (j₀ j₁ : Fin ((r ^ m - 1) / 2))
    (f : Fin 2 → Fin ((r ^ m - 1) / 2) → K)
    (hf00 : f 0 j₀ = (traceAddChar r ζ hζ y₀ z₁ : K))
    (hf01 : f 0 j₁ = (traceAddChar r ζ hζ y₁ z₁ : K))
    (hf10 : f 1 j₀ = (traceAddChar r ζ hζ y₀ z₂ : K))
    (hf11 : f 1 j₁ = (traceAddChar r ζ hζ y₁ z₂ : K)) :
    LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 * f 0 j₀ + c 1 * f 1 j₀ = 0 := by
    simpa [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using congrFun hc j₀
  have h1 : c 0 * f 0 j₁ + c 1 * f 1 j₁ = 0 := by
    simpa [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using congrFun hc j₁
  rw [hf00, hf10] at h0
  rw [hf01, hf11] at h1
  have hdet_ne :
      (traceAddChar r ζ hζ y₀ z₁ : K) * (traceAddChar r ζ hζ y₁ z₂ : K) -
        (traceAddChar r ζ hζ y₀ z₂ : K) * (traceAddChar r ζ hζ y₁ z₁ : K) ≠ 0 := by
    intro hdet
    have heq :
        (traceAddChar r ζ hζ y₀ z₁ : K) * (traceAddChar r ζ hζ y₁ z₂ : K) =
          (traceAddChar r ζ hζ y₀ z₂ : K) * (traceAddChar r ζ hζ y₁ z₁ : K) :=
      sub_eq_zero.mp hdet
    have hmul : ∀ a b : E,
        traceAddChar r (E := E) (K := K) ζ hζ a b = traceAddChar r ζ hζ 1 (a * b) := by
      intro a b
      ext
      simp [traceAddChar_apply]
    rw [hmul y₀ z₁, hmul y₁ z₂, hmul y₀ z₂, hmul y₁ z₁,
      ← Units.val_mul, ← AddChar.map_add_eq_mul, ← Units.val_mul, ← AddChar.map_add_eq_mul]
      at heq
    have hinj := traceAddChar_one_injective_of_card_eq_prime hr ζ hζ hE heq
    have hfac : (y₀ - y₁) * (z₁ - z₂) = 0 := by linear_combination hinj
    rcases mul_eq_zero.mp hfac with hy0 | hz0
    · exact hy (sub_eq_zero.mp hy0)
    · exact hz (sub_eq_zero.mp hz0)
  have hc0_eq : c 0 *
      ((traceAddChar r ζ hζ y₀ z₁ : K) * (traceAddChar r ζ hζ y₁ z₂ : K) -
        (traceAddChar r ζ hζ y₀ z₂ : K) * (traceAddChar r ζ hζ y₁ z₁ : K)) = 0 := by
    linear_combination (traceAddChar r ζ hζ y₁ z₂ : K) * h0 -
      (traceAddChar r ζ hζ y₀ z₂ : K) * h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_eq).resolve_right hdet_ne
  rw [hc0, zero_mul, zero_add] at h0
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h0).resolve_right (Units.ne_zero _)
  fin_cases i
  · exact hc0
  · exact hc1

private lemma linearIndependent_card_two_of_pair {α V K : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (v : α → V) (hpair : ∀ i₁ i₂ : α, i₁ ≠ i₂ →
      LinearIndependent K (fun t : Fin 2 ↦ v (if t = 0 then i₁ else i₂)))
    (s : Finset α) (hs : s.card = 2) :
    LinearIndependent K (fun i : s ↦ v i.1) := by
  classical
  obtain ⟨i₁, i₂, hi, hs_eq⟩ := Finset.card_eq_two.mp hs
  let e : s ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = i₁ then 0 else 1
      invFun := fun t ↦ if t = 0 then ⟨i₁, by simp [hs_eq]⟩ else ⟨i₂, by simp [hs_eq]⟩
      left_inv := by
        rintro ⟨i, hi_mem⟩
        have hmem : i = i₁ ∨ i = i₂ := by simpa [hs_eq] using hi_mem
        rcases hmem with rfl | rfl <;> simp [hi.symm]
      right_inv := fun t ↦ by fin_cases t <;> simp [hi.symm] }
  have hcomp :
      (fun i : s ↦ v i.1) = (fun t : Fin 2 ↦ v (if t = 0 then i₁ else i₂)) ∘ e := by
    ext ⟨i, hi_mem⟩
    have hmem : i = i₁ ∨ i = i₂ := by simpa [hs_eq] using hi_mem
    rcases hmem with rfl | rfl <;> simp [e, hi.symm]
  rw [hcomp]
  exact (hpair i₁ i₂ hi).comp e e.injective

/-- Every `2`-element subset of `{μ_{x_i}}` is `K`-linearly independent when `m = 1` and
`5 ≤ r`. -/
theorem linearIndependent_muVec_card_two {r m : ℕ} [NeZero r] (hr : r.Prime)
    (hm : m = 1) (hr5 : 5 ≤ r) {E K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field K] (hE : Fintype.card E = r ^ m)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (x : Fin (r ^ m) ≃ E)
    (s : Finset (Fin (r ^ m))) (hs : s.card = 2) :
    LinearIndependent K (fun i : s ↦ muVec r ζ hζ x i.1) := by
  subst hm
  have hE1 : Fintype.card E = r := by simpa using hE
  refine linearIndependent_card_two_of_pair (muVec r ζ hζ x) (fun i₁ i₂ hi ↦ ?_) s hs
  let j₀ : Fin ((r ^ 1 - 1) / 2) := ⟨0, by omega⟩
  let j₁ : Fin ((r ^ 1 - 1) / 2) := ⟨1, by omega⟩
  have hy : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := fun h ↦ by
    have hval := Fin.ext_iff.mp (x.injective h)
    dsimp only at hval
    omega
  exact linearIndependent_pair_traceAddChar hr ζ hζ hE1 hy (fun h ↦ hi (x.injective h))
    j₀ j₁ _ rfl rfl rfl rfl

/-- Every `2`-element subset of `{ν_{x_i}}` is `K`-linearly independent when `m = 1` and
`5 ≤ r`. -/
theorem linearIndependent_nuVec_card_two {r m : ℕ} [NeZero r] (hr : r.Prime)
    (hm : m = 1) (hr5 : 5 ≤ r) {E K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field K] (hE : Fintype.card E = r ^ m)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (x : Fin (r ^ m) ≃ E)
    (s : Finset (Fin (r ^ m))) (hs : s.card = 2) :
    LinearIndependent K (fun i : s ↦ nuVec r ζ hζ x i.1) := by
  subst hm
  have hE1 : Fintype.card E = r := by simpa using hE
  refine linearIndependent_card_two_of_pair (nuVec r ζ hζ x) (fun i₁ i₂ hi ↦ ?_) s hs
  let j₀ : Fin ((r ^ 1 - 1) / 2) := ⟨0, by omega⟩
  let j₁ : Fin ((r ^ 1 - 1) / 2) := ⟨1, by omega⟩
  have hy :
      x ⟨(r ^ 1 - 1) / 2 + 0, by omega⟩ ≠ x ⟨(r ^ 1 - 1) / 2 + 1, by omega⟩ := fun h ↦ by
    have hval := Fin.ext_iff.mp (x.injective h)
    dsimp only at hval
    omega
  exact linearIndependent_pair_traceAddChar hr ζ hζ hE1 hy (fun h ↦ hi (x.injective h))
    j₀ j₁ _ rfl rfl rfl rfl

/-- When `m = 1`, `5 ≤ r`, odd `p ≠ r`, and quadratic `φ`, the systematic code `C_{(φ, 0)}` has
minimum Hamming distance at least `3` (`A = 2` specialization). -/
theorem three_le_hammingMinDist_systematicCode
    {r m p q : ℕ} (hr : r.Prime) (hm : m = 1) (hr5 : 5 ≤ r)
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    (hE : Fintype.card E = r ^ m) (hp : p.Prime) (hp_odd : Odd p) (hpr : p ≠ r)
    (hF : Fintype.card F = q) (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1)) :
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    3 ≤ ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist := by
  have hm_pos : 0 < m := by omega
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm_pos hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  have hrodd : Odd r := odd_of_prime_of_two_dvd_pow_sub_one hr hm_pos h2r
  obtain ⟨x, hx⟩ := exists_isSquareOrderedEquiv hrodd hE
  exact hammingMinDist_ge_succ_of_linearIndependent hr hm_pos hE hp hp_odd hpr hF h2r h2q hα hβ
    (canonicalPrimRoot F r) (isPrimitiveRoot_canonicalPrimRoot F r) x hx (by omega)
    (by rw [hm, pow_one]; omega) (linearIndependent_muVec_card_two hr hm hr5 hE _ _ x)
    (linearIndependent_nuVec_card_two hr hm hr5 hE _ _ x)

/-!
### Minimum Distance Conjecture for `N = 2` and Concrete Witness at `r = 3, q = 5`
-/

/-- First part of the `N = 2` minimum distance conjecture: when `p > 3` and `r` are distinct
primes, `0 < m`, `N = 2`, and `v = 0`, the minimum distance of `C_{(φ, 0)}` is `3` if `r ^ m = 3`
and `(r ^ m + 5) / 2` otherwise. -/
def MinDistConjecturePart1 : Prop :=
  ∀ {p r m q : ℕ} (_hp : p.Prime) (_hp3 : 3 < p) (_hr : r.Prime) (_hpr : p ≠ r) (_hm : 0 < m)
    {E F : Type} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    (hE : Fintype.card E = r ^ m) (hF : Fintype.card F = q)
    (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1)),
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist =
      if r ^ m = 3 then 3 else (r ^ m + 5) / 2

/-- Definitional unfolding of `MinDistConjecturePart1`. -/
theorem minDistConjecturePart1_def :
    MinDistConjecturePart1 ↔
      ∀ {p r m q : ℕ} (_hp : p.Prime) (_hp3 : 3 < p) (_hr : r.Prime) (_hpr : p ≠ r) (_hm : 0 < m)
        {E F : Type} [Field E] [Fintype E] [DecidableEq E]
        [Field F] [Fintype F] [DecidableEq F] [CharP F p]
        (hE : Fintype.card E = r ^ m) (hF : Fintype.card F = q)
        (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
        {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1)),
        let φ := mulHomOfPrimRoots hα hβ
          (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
        ((systematicCode φ 0 : Set (E ⊕ E → F))).hammingMinDist =
          if r ^ m = 3 then 3 else (r ^ m + 5) / 2 :=
  Iff.rfl

/-- Second part of the `N = 2` minimum distance conjecture: when `p > 3` and `r` are distinct
primes, `0 < m`, `N = 2`, `v ≠ 0`, and `r ^ m ≡ 1 (mod 4)`, the minimum distance of `C_{(φ, v)}`
is `(r ^ m + 1) / 2` if `v = ±1` and `(r ^ m + 5) / 2` otherwise. -/
def MinDistConjecturePart2 : Prop :=
  ∀ {p r m q : ℕ} (_hp : p.Prime) (_hp3 : 3 < p) (_hr : r.Prime) (_hpr : p ≠ r) (_hm : 0 < m)
    {E F : Type} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    (hE : Fintype.card E = r ^ m) (hF : Fintype.card F = q)
    (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1))
    (v : F) (_hv : v ≠ 0) (_hmod4 : r ^ m % 4 = 1),
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    ((systematicCode φ v : Set (E ⊕ E → F))).hammingMinDist =
      if v = 1 ∨ v = -1 then (r ^ m + 1) / 2 else (r ^ m + 5) / 2

/-- Definitional unfolding of `MinDistConjecturePart2`. -/
theorem minDistConjecturePart2_def :
    MinDistConjecturePart2 ↔
      ∀ {p r m q : ℕ} (_hp : p.Prime) (_hp3 : 3 < p) (_hr : r.Prime) (_hpr : p ≠ r) (_hm : 0 < m)
        {E F : Type} [Field E] [Fintype E] [DecidableEq E]
        [Field F] [Fintype F] [DecidableEq F] [CharP F p]
        (hE : Fintype.card E = r ^ m) (hF : Fintype.card F = q)
        (h2r : 2 ∣ r ^ m - 1) (h2q : 2 ∣ q - 1)
        {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1)) (hβ : IsPrimitiveRoot β (q - 1))
        (v : F) (_hv : v ≠ 0) (_hmod4 : r ^ m % 4 = 1),
        let φ := mulHomOfPrimRoots hα hβ
          (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
        ((systematicCode φ v : Set (E ⊕ E → F))).hammingMinDist =
          if v = 1 ∨ v = -1 then (r ^ m + 1) / 2 else (r ^ m + 5) / 2 :=
  Iff.rfl

/-- Combined minimum distance conjecture for `C_{(φ, v)}` when `N = 2`. -/
def MinDistConjecture : Prop :=
  MinDistConjecturePart1 ∧ MinDistConjecturePart2

/-- Definitional unfolding of `MinDistConjecture`. -/
theorem minDistConjecture_def :
    MinDistConjecture ↔ MinDistConjecturePart1 ∧ MinDistConjecturePart2 :=
  Iff.rfl

local instance instFactPrimeThreeMinDist : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveMinDist : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma three_le_hammingNorm_zmod3 {x : ZMod 3 ⊕ ZMod 3 → ZMod 5}
    (i j k : ZMod 3 ⊕ ZMod 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x i ≠ 0) (hj : x j ≠ 0) (hk : x k ≠ 0) :
    3 ≤ hammingNorm x := by
  classical
  have hsub : ({i, j, k} : Finset (ZMod 3 ⊕ ZMod 3)) ⊆ Finset.univ.filter (x · ≠ 0) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [hi, hj, hk]
  have hi_notMem : i ∉ ({j, k} : Finset (ZMod 3 ⊕ ZMod 3)) := by simp [hij, hik]
  simpa [hammingNorm, hi_notMem, hjk] using Finset.card_le_card hsub

/-- The element `2` is a primitive `2`-nd root of unity in `(ZMod 3)ˣ`. -/
theorem isPrimitiveRoot_two_zmod3 :
    IsPrimitiveRoot (Units.mk0 (2 : ZMod 3) (by decide)) (3 ^ 1 - 1) := by
  let α₃ : (ZMod 3)ˣ := Units.mk0 (2 : ZMod 3) (by decide)
  change IsPrimitiveRoot α₃ (3 ^ 1 - 1)
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [← Nat.div_add_mod l 2, pow_add, pow_mul, (by decide : α₃ ^ 2 = 1), one_pow, one_mul] at hl
  rcases Nat.mod_two_eq_zero_or_one l with hm2 | hm2
  · exact Nat.dvd_of_mod_eq_zero hm2
  · rw [hm2, pow_one] at hl
    exact absurd hl (by decide)

/-- The element `2` is a primitive `4`-th root of unity in `(ZMod 5)ˣ`. -/
theorem isPrimitiveRoot_two_zmod5 :
    IsPrimitiveRoot (Units.mk0 (2 : ZMod 5) (by decide)) (5 - 1) := by
  let β₅ : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
  change IsPrimitiveRoot β₅ (5 - 1)
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [← Nat.div_add_mod l 4, pow_add, pow_mul, (by decide : β₅ ^ 4 = 1), one_pow, one_mul] at hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
  rcases Nat.lt_trichotomy (l % 4) 1 with h0 | h1 | _
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [h1, pow_one] at hl
    exact absurd hl (by decide)
  · rcases Nat.lt_trichotomy (l % 4) 2 with hlt2 | h2 | _
    · omega
    · rw [h2] at hl
      exact absurd hl (by decide)
    · have hm3 : l % 4 = 3 := by omega
      rw [hm3] at hl
      exact absurd hl (by decide)

/-- Concrete witness for the `N = 2, v = 0` minimum distance formula at `r = 3, m = 1, p = q = 5`:
the `[6, 3]_5` code `C_{(φ, 0)}` has minimum Hamming distance `3`. -/
theorem minDistConjecturePart1_zmod3_zmod5 :
    let hE : Fintype.card (ZMod 3) = 3 ^ 1 := by decide
    let hF : Fintype.card (ZMod 5) = 5 := by decide
    let h2r : 2 ∣ 3 ^ 1 - 1 := by decide
    let h2q : 2 ∣ 5 - 1 := by decide
    let φ := mulHomOfPrimRoots isPrimitiveRoot_two_zmod3 isPrimitiveRoot_two_zmod5
      (card_units_eq_of_card_eq hE) (card_units_eq_of_card_eq hF) h2r h2q
    ((systematicCode φ (0 : ZMod 5) : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5))).hammingMinDist = 3 := by
  intro hE hF h2r h2q φ
  let α₃ : (ZMod 3)ˣ := Units.mk0 (2 : ZMod 3) (by decide)
  have hφ1 : (φ 1 : ZMod 5) = 1 := by simp
  have hφ2 : (φ α₃ : ZMod 5) = 4 := by
    have hpow : α₃ = α₃ ^ 1 := (pow_one _).symm
    dsimp only [φ]
    rw [hpow, mulHomOfPrimRoots_apply_pow isPrimitiveRoot_two_zmod3 isPrimitiveRoot_two_zmod5]
    decide
  have hα3_val : (α₃ : ZMod 3) = 2 := rfl
  have h1_eq : ∀ a b : ZMod 3, b - a = 1 → b - a = ((1 : (ZMod 3)ˣ) : ZMod 3) :=
    fun _ _ h ↦ h.trans rfl
  have h2_eq : ∀ a b : ZMod 3, b - a = 2 → b - a = (α₃ : ZMod 3) :=
    fun _ _ h ↦ h.trans hα3_val.symm
  have hP00 : codeMatrix φ (0 : ZMod 5) (0 : ZMod 3) 0 = 0 := by simp
  have hP01 : codeMatrix φ (0 : ZMod 5) (0 : ZMod 3) 1 = 1 := by
    rw [codeMatrix_apply, h1_eq 0 1 (by decide), codeMatrixEntry_units, hφ1]
  have hP02 : codeMatrix φ (0 : ZMod 5) (0 : ZMod 3) 2 = 4 := by
    rw [codeMatrix_apply, h2_eq 0 2 (by decide), codeMatrixEntry_units, hφ2]
  have hP10 : codeMatrix φ (0 : ZMod 5) (1 : ZMod 3) 0 = 4 := by
    rw [codeMatrix_apply, h2_eq 1 0 (by decide), codeMatrixEntry_units, hφ2]
  have hP11 : codeMatrix φ (0 : ZMod 5) (1 : ZMod 3) 1 = 0 := by simp
  have hP12 : codeMatrix φ (0 : ZMod 5) (1 : ZMod 3) 2 = 1 := by
    rw [codeMatrix_apply, h1_eq 1 2 (by decide), codeMatrixEntry_units, hφ1]
  have hP20 : codeMatrix φ (0 : ZMod 5) (2 : ZMod 3) 0 = 1 := by
    rw [codeMatrix_apply, h1_eq 2 0 (by decide), codeMatrixEntry_units, hφ1]
  have hP21 : codeMatrix φ (0 : ZMod 5) (2 : ZMod 3) 1 = 4 := by
    rw [codeMatrix_apply, h2_eq 2 1 (by decide), codeMatrixEntry_units, hφ2]
  have hP22 : codeMatrix φ (0 : ZMod 5) (2 : ZMod 3) 2 = 0 := by simp
  have hsum3 : ∀ f : ZMod 3 → ZMod 5, (∑ i : ZMod 3, f i) = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hl0 : ∀ a : ZMod 3 → ZMod 5, (a ᵥ* codeMatrix φ (0 : ZMod 5)) 0 = 4 * a 1 + a 2 :=
    fun a ↦ by
      rw [Matrix.vecMul_apply, dotProduct, hsum3, Matrix.col_apply, Matrix.col_apply,
        Matrix.col_apply, hP00, hP10, hP20]
      ring
  have hl1 : ∀ a : ZMod 3 → ZMod 5, (a ᵥ* codeMatrix φ (0 : ZMod 5)) 1 = a 0 + 4 * a 2 :=
    fun a ↦ by
      rw [Matrix.vecMul_apply, dotProduct, hsum3, Matrix.col_apply, Matrix.col_apply,
        Matrix.col_apply, hP01, hP11, hP21]
      ring
  have hl2 : ∀ a : ZMod 3 → ZMod 5, (a ᵥ* codeMatrix φ (0 : ZMod 5)) 2 = 4 * a 0 + a 1 :=
    fun a ↦ by
      rw [Matrix.vecMul_apply, dotProduct, hsum3, Matrix.col_apply, Matrix.col_apply,
        Matrix.col_apply, hP02, hP12, hP22]
      ring
  let a₀ : ZMod 3 → ZMod 5 := fun i ↦ if i = 0 then 1 else 0
  have ha0_0 : a₀ 0 = 1 := rfl
  have ha0_1 : a₀ 1 = 0 := by decide
  have ha0_2 : a₀ 2 = 0 := by decide
  let x₀ : ZMod 3 ⊕ ZMod 3 → ZMod 5 :=
    a₀ ᵥ* Matrix.fromCols (1 : Matrix (ZMod 3) (ZMod 3) (ZMod 5)) (codeMatrix φ (0 : ZMod 5))
  have hx₀_eq : x₀ = Sum.elim a₀ (fun j ↦ if j = 0 then 0 else if j = 1 then 1 else 4) := by
    ext (i | j)
    · simp [x₀, Matrix.vecMul_fromCols]
    · simp only [x₀, Matrix.vecMul_fromCols, Sum.elim_inr]
      rcases j with ⟨j, hj⟩
      interval_cases j
      · change (a₀ ᵥ* codeMatrix φ (0 : ZMod 5)) 0 =
          if (0 : ZMod 3) = 0 then 0 else if (0 : ZMod 3) = 1 then 1 else 4
        rw [hl0, ha0_1, ha0_2]; decide
      · change (a₀ ᵥ* codeMatrix φ (0 : ZMod 5)) 1 =
          if (1 : ZMod 3) = 0 then 0 else if (1 : ZMod 3) = 1 then 1 else 4
        rw [hl1, ha0_0, ha0_2]; decide
      · change (a₀ ᵥ* codeMatrix φ (0 : ZMod 5)) 2 =
          if (2 : ZMod 3) = 0 then 0 else if (2 : ZMod 3) = 1 then 1 else 4
        rw [hl2, ha0_0, ha0_1]; decide
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ (Sum.inl 0) = 0 := congrFun h (Sum.inl 0)
    rw [hx₀_eq, Sum.elim_inl, ha0_0] at h0
    exact one_ne_zero h0
  have hx₀_norm : hammingNorm x₀ = 3 := by
    rw [hx₀_eq, hammingNorm_sum_elim]
    have h1 : hammingNorm a₀ = 1 := by decide
    have h2 : hammingNorm (fun j : ZMod 3 ↦ if j = 0 then (0 : ZMod 5)
        else if j = 1 then 1 else 4) = 2 := by decide
    rw [h1, h2]
  have hd_le :
      ((systematicCode φ (0 : ZMod 5) : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5))).hammingMinDist ≤ 3 :=
    calc ((systematicCode φ (0 : ZMod 5) : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5))).hammingMinDist
        ≤ hammingNorm x₀ := Set.hammingMinDist_le_hammingNorm
          (systematicCode φ (0 : ZMod 5)).zero_mem
          (Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩) hx₀_ne
      _ = 3 := hx₀_norm
  have hdim : Module.finrank (ZMod 5) (systematicCode φ (0 : ZMod 5)) = 3 := by
    rw [finrank_systematicCode, ZMod.card]
  have hne_bot : systematicCode φ (0 : ZMod 5) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  have hne_bot' : (systematicCode φ (0 : ZMod 5)).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)
  have hd_ge :
      3 ≤ ((systematicCode φ (0 : ZMod 5) : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5))).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne_bot']
    intro c hc hc0
    rw [Submodule.mem_toAddSubgroup, systematicCode_def, Matrix.mem_generatedBy_iff] at hc
    obtain ⟨a, rfl⟩ := hc
    have ha_ne : a ≠ 0 := fun h ↦ hc0 (by rw [h, Matrix.zero_vecMul])
    rw [vecMul_one_fromCols_eq_sum_elim]
    have h4 : (4 : ZMod 5) ≠ 0 := by decide
    by_cases ha0 : a 0 = 0
    · by_cases ha1 : a 1 = 0
      · have ha2 : a 2 ≠ 0 := fun ha2 ↦ ha_ne (by
          ext i; rcases i with ⟨i, hi⟩; interval_cases i <;> assumption)
        exact three_le_hammingNorm_zmod3 (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)
          (by decide) (by decide) (by decide) ha2
          (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 0 ≠ 0
              rw [hl0, ha1, mul_zero, zero_add]; exact ha2)
          (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 1 ≠ 0
              rw [hl1, ha0, zero_add]; exact mul_ne_zero h4 ha2)
      · by_cases ha2 : a 2 = 0
        · exact three_le_hammingNorm_zmod3 (Sum.inl 1) (Sum.inr 0) (Sum.inr 2)
            (by decide) (by decide) (by decide) ha1
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 0 ≠ 0
                rw [hl0, ha2, add_zero]; exact mul_ne_zero h4 ha1)
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 2 ≠ 0
                rw [hl2, ha0, mul_zero, zero_add]; exact ha1)
        · exact three_le_hammingNorm_zmod3 (Sum.inl 1) (Sum.inl 2) (Sum.inr 1)
            (by decide) (by decide) (by decide) ha1 ha2
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 1 ≠ 0
                rw [hl1, ha0, zero_add]; exact mul_ne_zero h4 ha2)
    · by_cases ha1 : a 1 = 0
      · by_cases ha2 : a 2 = 0
        · exact three_le_hammingNorm_zmod3 (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
            (by decide) (by decide) (by decide) ha0
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 1 ≠ 0
                rw [hl1, ha2, mul_zero, add_zero]; exact ha0)
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 2 ≠ 0
                rw [hl2, ha1, add_zero]; exact mul_ne_zero h4 ha0)
        · exact three_le_hammingNorm_zmod3 (Sum.inl 0) (Sum.inl 2) (Sum.inr 0)
            (by decide) (by decide) (by decide) ha0 ha2
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 0 ≠ 0
                rw [hl0, ha1, mul_zero, zero_add]; exact ha2)
      · by_cases ha2 : a 2 = 0
        · exact three_le_hammingNorm_zmod3 (Sum.inl 0) (Sum.inl 1) (Sum.inr 1)
            (by decide) (by decide) (by decide) ha0 ha1
            (by change (a ᵥ* codeMatrix φ (0 : ZMod 5)) 1 ≠ 0
                rw [hl1, ha2, mul_zero, add_zero]; exact ha0)
        · exact three_le_hammingNorm_zmod3 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
            (by decide) (by decide) (by decide) ha0 ha1 ha2
  exact le_antisymm hd_le hd_ge

end Papers.arxiv_2103_10874

end
