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

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2103_10874.CharacterSums
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Trace.Basic
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Linear Codes Associated with Finite-Field Homomorphisms

This module formalizes Section 3 of Qian, Cao, Lu, and Solé (`arXiv:2103.10874v1`), constructing
systematic linear codes over finite fields from multiplicative and additive homomorphisms and
determining the complete eigenspectrum of `P * Pᵀ` over an extension field `K` (such as
$\overline{\mathbb{F}}_q$).

Given finite fields $E$ of order $r^m$ (with primitive unit $\alpha$) and $F$ of order $q$ (with
primitive unit $\beta$), and a divisor $N \mid \gcd(r^m - 1, q - 1)$, we construct the order-$N$
multiplicative homomorphism $\varphi : E^\times \to F^\times$ sending $\alpha^i \mapsto
(\beta^{(q - 1) / N})^i$. When $\gcd(p, r) = 1$, a primitive $r$-th root of unity $\zeta$ in an
extension field $K$ (such as `AlgebraicClosure F`) defines additive trace characters
$\chi_a(x) = \zeta^{\mathrm{Tr}_r^{r^m}(ax)}$. For any $v \in F$, the matrix $P \in M_E(F)$
with entries $P_{x, y} = v$ if $y = x$ and $\varphi(y - x)$ otherwise defines a systematic
$[2r^m, r^m]$ linear code $C_{(\varphi, v)}$ with generator matrix $[I \mid P]$, and the character
vectors $\eta_a = (\chi_a(x))_{x \in E}$ form an eigenbasis of $P * Pᵀ$ over $K$ with eigenvalues
$$\lambda_a = v^2 + (1 + \varphi(-1)) v g(\varphi, \chi_a) + \varphi(-1) g(\varphi, \chi_a)^2.$$

## Main declarations

- `Papers.arxiv_2103_10874.mulHomOfPrimRoots`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_apply_generator`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_apply_pow`,
  `Papers.arxiv_2103_10874.pow_order_mulHomOfPrimRoots`,
  `Papers.arxiv_2103_10874.orderOf_mulHomOfPrimRoots`,
  `Papers.arxiv_2103_10874.ne_one_mulHomOfPrimRoots`,
  `Papers.arxiv_2103_10874.mem_ker_mulHomOfPrimRoots_iff`,
  `Papers.arxiv_2103_10874.generator_pow_half_eq_neg_one`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_neg_one`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_two_eq_one_iff_isSquare`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_two_eq_neg_one_iff_not_isSquare`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_two_eq_one_or_neg_one`:
  multiplicative homomorphisms `Eˣ →* Fˣ` from primitive roots and their order, kernel, `-1`, and
  quadratic-character specializations.
- `Papers.arxiv_2103_10874.charP_of_card_eq_prime_pow`,
  `Papers.arxiv_2103_10874.neZero_natCast_of_prime_ne`,
  `Papers.arxiv_2103_10874.exists_primitiveRoot_algebraicClosure`,
  `Papers.arxiv_2103_10874.canonicalPrimRoot`,
  `Papers.arxiv_2103_10874.isPrimitiveRoot_canonicalPrimRoot`,
  `Papers.arxiv_2103_10874.traceAddChar`,
  `Papers.arxiv_2103_10874.traceAddChar_eq_one_iff`,
  `Papers.arxiv_2103_10874.traceAddChar_ne_one_iff`,
  `Papers.arxiv_2103_10874.gaussPairSum_traceAddChar_mul`,
  `Papers.arxiv_2103_10874.gaussPairSum_traceAddChar_unit`:
  additive trace characters `χ_a : AddChar E Kˣ`, nondegeneracy, and Gauss-sum shift identities.
- `Papers.arxiv_2103_10874.codeMatrixEntry`,
  `Papers.arxiv_2103_10874.codeMatrix`,
  `Papers.arxiv_2103_10874.systematicCode`,
  `Papers.arxiv_2103_10874.systematicCodeIndexed`,
  `Papers.arxiv_2103_10874.systematicCodeIndexed_eq_reindex`,
  `Papers.arxiv_2103_10874.finrank_systematicCode`,
  `Papers.arxiv_2103_10874.finrank_systematicCode_of_card_eq`,
  `Papers.arxiv_2103_10874.finrank_systematicCodeIndexed`:
  parity matrix `P`, systematic code `C_{(φ, v)}`, coordinate reindexing, and code dimensions.
- `Papers.arxiv_2103_10874.liftMulHom`,
  `Papers.arxiv_2103_10874.charEigenvector`,
  `Papers.arxiv_2103_10874.codeMatrix_mulVec_charEigenvector`,
  `Papers.arxiv_2103_10874.codeMatrix_transpose_mulVec_charEigenvector`,
  `Papers.arxiv_2103_10874.codeMatrixEigenvalue`,
  `Papers.arxiv_2103_10874.codeMatrixEigenvalue_eq_mul`,
  `Papers.arxiv_2103_10874.codeMatrix_mul_transpose_mulVec_charEigenvector`,
  `Papers.arxiv_2103_10874.linearIndependent_charEigenvector`,
  `Papers.arxiv_2103_10874.charpoly_codeMatrix_mul_transpose`,
  `Papers.arxiv_2103_10874.isLCD_systematicCode_of_eigenvalue_ne_neg_one`,
  `Papers.arxiv_2103_10874.isOneDimHull_systematicCode_of_unique_eigenvalue`:
  eigenvector basis `η_a`, eigenvalue formula `\label{den4}`, characteristic polynomial of
  `P * Pᵀ`, and LCD / one-dimensional hull spectral criteria.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 3 (`\label{eq1}` and kernel): `mulHomOfPrimRoots`,
  `mulHomOfPrimRoots_apply_generator`, `mulHomOfPrimRoots_apply_pow`,
  `pow_order_mulHomOfPrimRoots`, `orderOf_mulHomOfPrimRoots`, `ne_one_mulHomOfPrimRoots`,
  `mem_ker_mulHomOfPrimRoots_iff`, `generator_pow_half_eq_neg_one`, `mulHomOfPrimRoots_neg_one`,
  `mulHomOfPrimRoots_two_eq_one_iff_isSquare`,
  `mulHomOfPrimRoots_two_eq_neg_one_iff_not_isSquare`,
  `mulHomOfPrimRoots_two_eq_one_or_neg_one`.
- Section 3 (`\label{eq2}` and `\label{eqn8}`): `charP_of_card_eq_prime_pow`,
  `neZero_natCast_of_prime_ne`, `exists_primitiveRoot_algebraicClosure`, `canonicalPrimRoot`,
  `isPrimitiveRoot_canonicalPrimRoot`, `traceAddChar`, `traceAddChar_apply`, `traceAddChar_zero`,
  `traceAddChar_add`, `traceAddChar_neg_apply`, `traceAddChar_inv`, `traceAddChar_mulShift`,
  `traceAddChar_pow`, `traceAddChar_eq_one_iff`, `traceAddChar_ne_one_iff`,
  `gaussPairSum_traceAddChar_mul`, `gaussPairSum_traceAddChar_unit`.
- Section 3 (`\label{mat}` and `\label{den4}`): `codeMatrixEntry`, `codeMatrix`,
  `systematicCode`, `systematicCodeIndexed`, `systematicCodeIndexed_eq_reindex`,
  `finrank_systematicCode`, `finrank_systematicCode_of_card_eq`, `finrank_systematicCodeIndexed`,
  `liftMulHom`, `liftMulHom_apply`, `liftMulHom_ne_one_iff`, `charEigenvector`,
  `codeMatrix_mulVec_charEigenvector`, `codeMatrix_transpose_mulVec_charEigenvector`,
  `codeMatrixEigenvalue`, `codeMatrixEigenvalue_eq_mul`,
  `codeMatrix_mul_transpose_mulVec_charEigenvector`, `linearIndependent_charEigenvector`,
  `charpoly_codeMatrix_mul_transpose`, `isLCD_systematicCode_of_eigenvalue_ne_neg_one`,
  `isOneDimHull_systematicCode_of_unique_eigenvalue`, and eigenvalue specializations at `a = 0`
  and `v = 0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2103_10874

/-!
### Multiplicative Homomorphisms from Primitive Roots
-/

private lemma zpowers_eq_top_of_isPrimitiveRoot {G : Type*} [CommGroup G] [Fintype G]
    {g : G} {k : ℕ} (hg : IsPrimitiveRoot g k) (hk : k = Fintype.card G) :
    Subgroup.zpowers g = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ← hg.eq_orderOf, hk,
    Nat.card_eq_fintype_card]

private lemma exists_pow_eq_of_isPrimitiveRoot {G : Type*} [CommGroup G] [Fintype G]
    {g : G} {k : ℕ} (hg : IsPrimitiveRoot g k) (hk : k = Fintype.card G) (x : G) :
    ∃ i : ℕ, x = g ^ i := by
  have hzp : Subgroup.zpowers g = ⊤ := zpowers_eq_top_of_isPrimitiveRoot hg hk
  have hx : x ∈ Subgroup.zpowers g := hzp.symm ▸ Subgroup.mem_top x
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hkpos : 0 < k := hk ▸ Fintype.card_pos
  have hz : z = (z % (k : ℤ)) + (k : ℤ) * (z / (k : ℤ)) :=
    (Int.emod_add_mul_ediv z k).symm
  refine ⟨(z % (k : ℤ)).toNat, ?_⟩
  nth_rw 1 [hz]
  rw [zpow_add, zpow_mul, zpow_natCast, hg.pow_eq_one, one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_ne_zero.mpr hkpos.ne'))]

/-- Multiplicative homomorphism `Eˣ →* Fˣ` mapping a primitive generator `α` of `Eˣ` to
`β ^ (m' / N)`, where `β` is a primitive generator of `Fˣ` and `N` divides both `|Eˣ|` and
`|Fˣ|`. -/
def mulHomOfPrimRoots {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (_hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') : Eˣ →* Fˣ :=
  have hzp : Subgroup.zpowers α = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ← hα.eq_orderOf, hk,
      Nat.card_eq_fintype_card]
  let e1 : Eˣ ≃* Subgroup.zpowers α :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hzp).symm
  let e2 : Additive (Subgroup.zpowers α) ≃+ ZMod k := hα.zmodEquivZPowers.symm
  let hN0 : N ≠ 0 := fun hN ↦ by
    have hk0 : k ≠ 0 := hk ▸ Fintype.card_ne_zero
    rw [hN, zero_dvd_iff] at hNk
    exact hk0 hNk
  let _ : NeZero N := ⟨hN0⟩
  let huN : (β ^ (m' / N)) ^ N = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hNm, hβ.pow_eq_one]
  let ψ : ZMod N →+ Additive Fˣ := (AddChar.zmodChar N huN).toAddMonoidHom
  let cast : ZMod k →+ ZMod N := (ZMod.castHom hNk (ZMod N)).toAddMonoidHom
  { toFun := fun x ↦ Additive.toMul (ψ (cast (e2 (Additive.ofMul (e1 x)))))
    map_one' := by simp
    map_mul' := fun x y ↦ by simp }

/-- Evaluation of `mulHomOfPrimRoots` on powers `α ^ i` (`i : ℕ`) of the primitive generator `α`:
maps `α ^ i ↦ (β ^ (m' / N)) ^ i`. -/
@[simp]
theorem mulHomOfPrimRoots_apply_pow {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (i : ℕ) :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm (α ^ i) = (β ^ (m' / N)) ^ i := by
  have hN0 : N ≠ 0 := fun hN ↦ by
    have hk0 : k ≠ 0 := hk ▸ Fintype.card_ne_zero
    rw [hN, zero_dvd_iff] at hNk
    exact hk0 hNk
  let _ : NeZero N := ⟨hN0⟩
  dsimp only [mulHomOfPrimRoots, MonoidHom.coe_mk, OneHom.coe_mk]
  have he1 :
      ((MulEquiv.subgroupCongr (zpowers_eq_top_of_isPrimitiveRoot hα hk)).symm
        (Subgroup.topEquiv.symm (α ^ i))) = ⟨α ^ i, i, rfl⟩ :=
    Subtype.ext rfl
  rw [MulEquiv.trans_apply, he1, hα.zmodEquivZPowers_symm_apply_pow i]
  change Additive.toMul ((AddChar.zmodChar N _).toAddMonoidHom (ZMod.castHom hNk (ZMod N) i)) =
    (β ^ (m' / N)) ^ i
  rw [map_natCast, AddChar.toAddMonoidHom_apply]
  exact AddChar.zmodChar_apply' (by rw [← pow_mul, Nat.div_mul_cancel hNm, hβ.pow_eq_one]) i

/-- Evaluation of `mulHomOfPrimRoots` on the primitive generator `α`:
maps `α ↦ β ^ (m' / N)`. -/
@[simp]
theorem mulHomOfPrimRoots_apply_generator {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm α = β ^ (m' / N) := by
  simpa using mulHomOfPrimRoots_apply_pow hα hβ hk hm' hNk hNm 1

/-- Raising `mulHomOfPrimRoots` to the `N`-th power yields the trivial homomorphism `1`. -/
theorem pow_order_mulHomOfPrimRoots {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm ^ N = 1 := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨i, hx⟩ := exists_pow_eq_of_isPrimitiveRoot hα hk x
  calc (mulHomOfPrimRoots hα hβ hk hm' hNk hNm ^ N) x
      = ((β ^ (m' / N)) ^ N) ^ i := by
          rw [hx, MonoidHom.pow_apply, mulHomOfPrimRoots_apply_pow, pow_right_comm]
    _ = 1 := by
        rw [← pow_mul β (m' / N) N, Nat.div_mul_cancel hNm, hβ.pow_eq_one, one_pow]

/-- For `0 < N`, the order of `mulHomOfPrimRoots` in `Eˣ →* Fˣ` is `N`. -/
theorem orderOf_mulHomOfPrimRoots {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (hN : 0 < N) :
    orderOf (mulHomOfPrimRoots hα hβ hk hm' hNk hNm) = N := by
  let φ := mulHomOfPrimRoots hα hβ hk hm' hNk hNm
  refine Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (pow_order_mulHomOfPrimRoots hα hβ hk hm' hNk hNm)) ?_
  have hpow : (φ ^ orderOf φ) α = 1 := by
    rw [pow_orderOf_eq_one, MonoidHom.one_apply]
  rw [MonoidHom.pow_apply, mulHomOfPrimRoots_apply_generator, ← pow_mul] at hpow
  have hdvd : m' ∣ (m' / N) * orderOf φ := hβ.dvd_of_pow_eq_one _ hpow
  have hm'pos : 0 < m' := hm' ▸ Fintype.card_pos
  have hdiv_pos : 0 < m' / N := Nat.div_pos (Nat.le_of_dvd hm'pos hNm) hN
  have hmul_dvd : (m' / N) * N ∣ (m' / N) * orderOf φ := by
    rwa [Nat.div_mul_cancel hNm]
  exact (Nat.mul_dvd_mul_iff_left hdiv_pos).mp hmul_dvd

/-- For `1 < N`, `mulHomOfPrimRoots` is nontrivial (`φ ≠ 1`). -/
theorem ne_one_mulHomOfPrimRoots {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (hN : 1 < N) :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm ≠ 1 := by
  intro h1
  have hord := orderOf_mulHomOfPrimRoots hα hβ hk hm' hNk hNm (by omega)
  rw [h1, orderOf_one] at hord
  omega

/-- The kernel of `mulHomOfPrimRoots` is generated by `α ^ N`. -/
theorem mem_ker_mulHomOfPrimRoots_iff {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (x : Eˣ) :
    x ∈ (mulHomOfPrimRoots hα hβ hk hm' hNk hNm).ker ↔ ∃ i : ℕ, x = (α ^ N) ^ i := by
  have hN0 : N ≠ 0 := fun hN ↦ by
    have hk0 : k ≠ 0 := hk ▸ Fintype.card_ne_zero
    rw [hN, zero_dvd_iff] at hNk
    exact hk0 hNk
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  constructor
  · intro hx
    obtain ⟨j, hxpow⟩ := exists_pow_eq_of_isPrimitiveRoot hα hk x
    rw [hxpow, MonoidHom.mem_ker, mulHomOfPrimRoots_apply_pow, ← pow_mul] at hx
    have hdvd : m' ∣ (m' / N) * j := hβ.dvd_of_pow_eq_one _ hx
    have hm'pos : 0 < m' := hm' ▸ Fintype.card_pos
    have hdiv_pos : 0 < m' / N := Nat.div_pos (Nat.le_of_dvd hm'pos hNm) hNpos
    have hNj : N ∣ j := (Nat.mul_dvd_mul_iff_left hdiv_pos).mp (by
      rwa [Nat.div_mul_cancel hNm])
    obtain ⟨i, rfl⟩ := hNj
    exact ⟨i, hxpow.trans (pow_mul α N i)⟩
  · rintro ⟨i, rfl⟩
    rw [MonoidHom.mem_ker, ← pow_mul, mulHomOfPrimRoots_apply_pow, ← pow_mul,
      ← mul_assoc, Nat.div_mul_cancel hNm, pow_mul, hβ.pow_eq_one, one_pow]

/-- In a finite field `L` of odd cardinality, a primitive generator `γ` of `Lˣ` satisfies
`γ ^ (|Lˣ| / 2) = -1`. -/
theorem generator_pow_half_eq_neg_one {L : Type*} [Field L] [Fintype L] [Fintype Lˣ]
    (hL : Odd (Fintype.card L)) {γ : Lˣ} (hγ : IsPrimitiveRoot γ (Fintype.card Lˣ)) :
    γ ^ (Fintype.card Lˣ / 2) = (-1 : Lˣ) := by
  have hcardU : Fintype.card Lˣ = Fintype.card L - 1 := by
    classical
    convert Fintype.card_units L
  have hpos : 0 < Fintype.card Lˣ := Fintype.card_pos
  have heven : 2 ∣ Fintype.card Lˣ := by
    rw [hcardU]
    obtain ⟨t, ht⟩ := hL
    exact ⟨t, by omega⟩
  have hsq : ((γ ^ (Fintype.card Lˣ / 2) : Lˣ) : L) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel heven, hγ.pow_eq_one,
      Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have h1u : γ ^ (Fintype.card Lˣ / 2) = 1 := Units.ext h1
    have hdvd : Fintype.card Lˣ ∣ Fintype.card Lˣ / 2 := hγ.dvd_of_pow_eq_one _ h1u
    have hlt : Fintype.card Lˣ / 2 < Fintype.card Lˣ := Nat.div_lt_self hpos one_lt_two
    have hzero : Fintype.card Lˣ / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    obtain ⟨t, ht⟩ := heven
    rw [ht, Nat.mul_div_right _ zero_lt_two] at hzero
    omega
  · exact Units.ext hm1

/-- Evaluation of `mulHomOfPrimRoots` at `-1` when `|E| = r ^ m` (`r` odd) and `|F| = q` (`q` odd):
`φ (-1) = (-1 : Fˣ) ^ ((r ^ m - 1) / N)`. -/
theorem mulHomOfPrimRoots_neg_one {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype F] [Fintype Fˣ] {r m q : ℕ}
    (hE : Fintype.card E = r ^ m) (hr : Odd r) (hF : Fintype.card F = q) (hq : Odd q)
    {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm (-1) = (-1 : Fˣ) ^ ((r ^ m - 1) / N) := by
  have hE_odd : Odd (Fintype.card E) := hE ▸ hr.pow
  have hF_odd : Odd (Fintype.card F) := hF ▸ hq
  have hα' : IsPrimitiveRoot α (Fintype.card Eˣ) := hk ▸ hα
  have hβ' : IsPrimitiveRoot β (Fintype.card Fˣ) := hm' ▸ hβ
  have hm1E : (-1 : Eˣ) = α ^ (k / 2) := by
    rw [hk]
    exact (generator_pow_half_eq_neg_one hE_odd hα').symm
  have hm1F : (-1 : Fˣ) = β ^ (m' / 2) := by
    rw [hm']
    exact (generator_pow_half_eq_neg_one hF_odd hβ').symm
  have hk_eq : k = r ^ m - 1 := by
    have hcardU : Fintype.card Eˣ = Fintype.card E - 1 := by
      classical
      convert Fintype.card_units E
    rw [hk, hcardU, hE]
  have h2k : 2 ∣ k := by
    rw [hk_eq]
    obtain ⟨t, ht⟩ := hE_odd
    rw [hE] at ht
    exact ⟨t, by omega⟩
  have h2m : 2 ∣ m' := by
    have hcardU : Fintype.card Fˣ = Fintype.card F - 1 := by
      classical
      convert Fintype.card_units F
    rw [hm', hcardU]
    obtain ⟨t, ht⟩ := hF_odd
    exact ⟨t, by omega⟩
  have hN0 : N ≠ 0 := fun hN ↦ by
    have hk0 : k ≠ 0 := hk ▸ Fintype.card_ne_zero
    rw [hN, zero_dvd_iff] at hNk
    exact hk0 hNk
  have hexp : (m' / N) * (k / 2) = (m' / 2) * (k / N) := by
    refine Nat.mul_right_cancel (by positivity : 0 < 2 * N) ?_
    calc ((m' / N) * (k / 2)) * (2 * N)
        = ((m' / N) * N) * ((k / 2) * 2) := by ring
      _ = m' * k := by rw [Nat.div_mul_cancel hNm, Nat.div_mul_cancel h2k]
      _ = ((m' / 2) * 2) * ((k / N) * N) := by rw [Nat.div_mul_cancel h2m, Nat.div_mul_cancel hNk]
      _ = ((m' / 2) * (k / N)) * (2 * N) := by ring
  rw [hm1E, mulHomOfPrimRoots_apply_pow, hm1F, ← pow_mul, ← pow_mul, hexp, hk_eq]

/-- For `N = 2`, every value of `mulHomOfPrimRoots` is `1` or `-1`. -/
theorem mulHomOfPrimRoots_two_eq_one_or_neg_one {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (h2k : 2 ∣ k) (h2m : 2 ∣ m') (x : Eˣ) :
    mulHomOfPrimRoots hα hβ hk hm' h2k h2m x = 1 ∨
      mulHomOfPrimRoots hα hβ hk hm' h2k h2m x = -1 := by
  have hsq : ((mulHomOfPrimRoots hα hβ hk hm' h2k h2m x : Fˣ) : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply,
      pow_order_mulHomOfPrimRoots hα hβ hk hm' h2k h2m, MonoidHom.one_apply, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hm1)

/-- For `N = 2`, `mulHomOfPrimRoots` takes the value `1` at `x : Eˣ` if and only if `x` is a
square in `Eˣ`. -/
theorem mulHomOfPrimRoots_two_eq_one_iff_isSquare {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype Fˣ] {α : Eˣ} {β : Fˣ} {k m' : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (h2k : 2 ∣ k) (h2m : 2 ∣ m') (x : Eˣ) :
    mulHomOfPrimRoots hα hβ hk hm' h2k h2m x = 1 ↔ IsSquare x := by
  rw [← MonoidHom.mem_ker, mem_ker_mulHomOfPrimRoots_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨α ^ i, ?_⟩
    rw [← pow_two, ← pow_mul, mul_comm 2 i, pow_mul]
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hy⟩ := exists_pow_eq_of_isPrimitiveRoot hα hk y
    refine ⟨i, ?_⟩
    rw [hy, ← pow_two, ← pow_mul, mul_comm i 2, pow_mul]

/-- For `N = 2` and odd `|F| = q`, `mulHomOfPrimRoots` takes the value `-1` at `x : Eˣ` if and only
if `x` is not a square in `Eˣ`. -/
theorem mulHomOfPrimRoots_two_eq_neg_one_iff_not_isSquare {E F : Type*}
    [Field E] [Fintype E] [Fintype Eˣ] [Field F] [Fintype F] [Fintype Fˣ] {q : ℕ}
    (hF : Fintype.card F = q) (hq : Odd q) {α : Eˣ} {β : Fˣ} {k m' : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (h2k : 2 ∣ k) (h2m : 2 ∣ m') (x : Eˣ) :
    mulHomOfPrimRoots hα hβ hk hm' h2k h2m x = -1 ↔ ¬ IsSquare x := by
  have hF_odd : Odd (Fintype.card F) := hF ▸ hq
  have hβ' : IsPrimitiveRoot β (Fintype.card Fˣ) := hm' ▸ hβ
  have hm1_ne_one : (-1 : Fˣ) ≠ 1 := by
    intro h1
    rw [← generator_pow_half_eq_neg_one hF_odd hβ'] at h1
    have hdvd : Fintype.card Fˣ ∣ Fintype.card Fˣ / 2 := hβ'.dvd_of_pow_eq_one _ h1
    have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
    have hlt : Fintype.card Fˣ / 2 < Fintype.card Fˣ := Nat.div_lt_self hpos one_lt_two
    have hzero : Fintype.card Fˣ / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have h2 : 2 ∣ Fintype.card Fˣ := hm' ▸ h2m
    obtain ⟨t, ht⟩ := h2
    rw [ht, Nat.mul_div_right _ zero_lt_two] at hzero
    omega
  rw [← mulHomOfPrimRoots_two_eq_one_iff_isSquare hα hβ hk hm' h2k h2m x]
  rcases mulHomOfPrimRoots_two_eq_one_or_neg_one hα hβ hk hm' h2k h2m x with h | h
  · simp [h, hm1_ne_one.symm]
  · simp [h, hm1_ne_one]

/-!
### Additive Trace Characters `χ_a : AddChar E Kˣ`
-/

/-- A finite field of cardinality `r ^ m` with `r` prime and `0 < m` has characteristic `r`. -/
theorem charP_of_card_eq_prime_pow {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m) : CharP E r := by
  obtain ⟨p, hcp, n, hp, hn⟩ := FiniteField.card' E
  have hpow : p ^ (n : ℕ) = r ^ m := hn.symm.trans hE
  have hr_dvd : r ∣ p ^ (n : ℕ) := hpow ▸ dvd_pow_self r hm.ne'
  have hpr : p = r :=
    ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hr_dvd) |>.resolve_left hr.ne_one).symm
  exact hpr ▸ hcp

/-- In a field of characteristic `p`, the cast of a distinct prime `r ≠ p` is nonzero. -/
theorem neZero_natCast_of_prime_ne (F : Type*) [Field F] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) [CharP F p] (hpr : p ≠ r) : NeZero (r : F) := by
  refine ⟨fun h0 ↦ hpr ?_⟩
  have hdvd : p ∣ r := (CharP.cast_eq_zero_iff F p r).mp h0
  exact (Nat.dvd_prime hr).mp hdvd |>.resolve_left hp.ne_one

/-- Whenever `(r : F) ≠ 0`, `AlgebraicClosure F` contains a primitive `r`-th root of unity. -/
theorem exists_primitiveRoot_algebraicClosure (F : Type*) [Field F] (r : ℕ) [NeZero (r : F)] :
    ∃ ζ : (AlgebraicClosure F)ˣ, IsPrimitiveRoot ζ r := by
  have : NeZero r := NeZero.of_neZero_natCast F
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) r
  have hne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne r)
  exact ⟨Units.mk0 ζ hne, IsPrimitiveRoot.coe_units_iff.mp hζ⟩

/-- Choice of a canonical primitive `r`-th root of unity in `(AlgebraicClosure F)ˣ` when
`(r : F) ≠ 0`. -/
noncomputable def canonicalPrimRoot (F : Type*) [Field F] (r : ℕ) [NeZero (r : F)] :
    (AlgebraicClosure F)ˣ :=
  (exists_primitiveRoot_algebraicClosure F r).choose

/-- `canonicalPrimRoot F r` is a primitive `r`-th root of unity in `(AlgebraicClosure F)ˣ`. -/
theorem isPrimitiveRoot_canonicalPrimRoot (F : Type*) [Field F] (r : ℕ) [NeZero (r : F)] :
    IsPrimitiveRoot (canonicalPrimRoot F r) r :=
  (exists_primitiveRoot_algebraicClosure F r).choose_spec

/-- Additive trace character `χ_a : E → Kˣ` sending `x ↦ ζ ^ (Tr_{E / ZMod r}(a * x)).val`,
where `ζ : Kˣ` is a primitive `r`-th root of unity. -/
noncomputable def traceAddChar (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) :
    AddChar E Kˣ :=
  ((AddChar.zmodChar r hζ.pow_eq_one).compAddMonoidHom
    (Algebra.trace (ZMod r) E).toAddMonoidHom).mulShift a

/-- Explicit formula `traceAddChar r ζ hζ a x = ζ ^ (Algebra.trace (ZMod r) E (a * x)).val`. -/
@[simp]
theorem traceAddChar_apply (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a x : E) :
    traceAddChar r ζ hζ a x = ζ ^ (Algebra.trace (ZMod r) E (a * x)).val := by
  rw [traceAddChar, AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply]
  exact AddChar.zmodChar_apply hζ.pow_eq_one _

/-- At `a = 0`, `traceAddChar` is the trivial additive character `1`. -/
@[simp]
theorem traceAddChar_zero (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) :
    traceAddChar r ζ hζ (0 : E) = 1 := by
  rw [traceAddChar]
  exact AddChar.mulShift_zero _

/-- Additivity in the index parameter: `χ_{a + b} = χ_a * χ_b`. -/
theorem traceAddChar_add (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a b : E) :
    traceAddChar r ζ hζ (a + b) = traceAddChar r ζ hζ a * traceAddChar r ζ hζ b := by
  rw [traceAddChar, traceAddChar, traceAddChar]
  exact (AddChar.mulShift_mul _ a b).symm

/-- Negating the index parameter negates the argument: `χ_{-a}(x) = χ_a(-x)`. -/
theorem traceAddChar_neg_apply (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a x : E) :
    traceAddChar r ζ hζ (-a) x = traceAddChar r ζ hζ a (-x) := by
  simp only [traceAddChar_apply, neg_mul, mul_neg]

/-- Character inversion identity: `(χ_a)⁻¹ = χ_{-a}`. -/
@[simp]
theorem traceAddChar_inv (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) :
    (traceAddChar r ζ hζ a)⁻¹ = traceAddChar r ζ hζ (-a) := by
  ext x
  rw [AddChar.inv_apply, traceAddChar_neg_apply]

/-- Multiplicative shift of `χ_a` by `b`: `(χ_a).mulShift b = χ_{a * b}`. -/
theorem traceAddChar_mulShift (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a b : E) :
    (traceAddChar r ζ hζ a).mulShift b = traceAddChar r ζ hζ (a * b) := by
  rw [traceAddChar, traceAddChar]
  exact AddChar.mulShift_mulShift _ a b

/-- Natural-number power of `χ_a`: `(χ_a) ^ s = χ_{s * a}`. -/
theorem traceAddChar_pow (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) (s : ℕ) :
    (traceAddChar r ζ hζ a) ^ s = traceAddChar r ζ hζ ((s : E) * a) := by
  rw [AddChar.pow_mulShift, traceAddChar, traceAddChar, AddChar.mulShift_mulShift,
    mul_comm a (s : E)]

/-- When `r` is prime, `χ_a = 1` if and only if `a = 0`, by nondegeneracy of the trace bilinear
form on `E / ZMod r`. -/
theorem traceAddChar_eq_one_iff {r : ℕ} [NeZero r] (hr : r.Prime) {E K : Type*}
    [Field E] [Finite E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) :
    traceAddChar r ζ hζ a = 1 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ by rw [ha, traceAddChar_zero]⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have htr : ∀ x : E, Algebra.trace (ZMod r) E (a * x) = 0 := by
    intro x
    have hx := DFunLike.congr_fun h x
    rw [one_apply, traceAddChar_apply] at hx
    have hdvd : r ∣ (Algebra.trace (ZMod r) E (a * x)).val := hζ.dvd_of_pow_eq_one _ hx
    have hlt : (Algebra.trace (ZMod r) E (a * x)).val < r := ZMod.val_lt _
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  exact (traceForm_nondegenerate (ZMod r) E).1 a fun x ↦ by
    simpa [Algebra.traceForm_apply] using htr x

/-- When `r` is prime, `χ_a ≠ 1` if and only if `a ≠ 0`. -/
theorem traceAddChar_ne_one_iff {r : ℕ} [NeZero r] (hr : r.Prime) {E K : Type*}
    [Field E] [Finite E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) :
    traceAddChar r ζ hζ a ≠ 1 ↔ a ≠ 0 :=
  (traceAddChar_eq_one_iff hr ζ hζ a).not

/-- Gauss-sum shift identity for trace characters: `g(φ, χ_{a * b}) = φ⁻¹ b * g(φ, χ_a)` for
`b : Eˣ`. -/
theorem gaussPairSum_traceAddChar_mul (r : ℕ) [NeZero r] {E K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Kˣ) (a : E) (b : Eˣ) :
    gaussPairSum φ (traceAddChar r ζ hζ (a * (b : E))) =
      (φ⁻¹ b : K) * gaussPairSum φ (traceAddChar r ζ hζ a) := by
  rw [← traceAddChar_mulShift, gaussPairSum_mulShift]

/-- Specialization of `gaussPairSum_traceAddChar_mul` at `a = 1`:
`g(φ, χ_a) = φ⁻¹ a * g(φ, χ_1)` for `a : Eˣ`. -/
theorem gaussPairSum_traceAddChar_unit (r : ℕ) [NeZero r] {E K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Kˣ) (a : Eˣ) :
    gaussPairSum φ (traceAddChar r ζ hζ (a : E)) =
      (φ⁻¹ a : K) * gaussPairSum φ (traceAddChar r ζ hζ 1) := by
  simpa using gaussPairSum_traceAddChar_mul r ζ hζ φ 1 a

/-!
### Systematic Parity Matrix `P`, Code `C_{(φ, v)}`, and Eigenspectrum of `P * Pᵀ`
-/

/-- Entry function `ρ(y)` defining the parity matrix `P`: `v` if `y = 0`, and `φ y` otherwise. -/
def codeMatrixEntry {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) (y : E) : F :=
  let _ := Classical.decEq E
  if hy : y = 0 then v else (φ (Units.mk0 y hy) : F)

/-- At `0`, `codeMatrixEntry φ v 0 = v`. -/
@[simp]
theorem codeMatrixEntry_zero {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) :
    codeMatrixEntry φ v 0 = v := by
  rw [codeMatrixEntry]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- At a nonzero element `y ≠ 0`, `codeMatrixEntry φ v y = φ (Units.mk0 y hy)`. -/
theorem codeMatrixEntry_of_ne_zero {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) {y : E} (hy : y ≠ 0) :
    codeMatrixEntry φ v y = (φ (Units.mk0 y hy) : F) := by
  rw [codeMatrixEntry]
  split_ifs with h
  · exact absurd h hy
  · rfl

/-- On a unit `u : Eˣ`, `codeMatrixEntry φ v (u : E) = φ u`. -/
@[simp]
theorem codeMatrixEntry_units {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) (u : Eˣ) :
    codeMatrixEntry φ v (u : E) = (φ u : F) := by
  rw [codeMatrixEntry_of_ne_zero φ v u.ne_zero]
  congr 2
  exact Units.ext rfl

/-- Parity matrix `P : Matrix E E F` with `(x, y)`-entry `codeMatrixEntry φ v (y - x)`. -/
def codeMatrix {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) : Matrix E E F :=
  Matrix.of fun x y ↦ codeMatrixEntry φ v (y - x)

/-- Entry evaluation lemma for `codeMatrix`. -/
@[simp]
theorem codeMatrix_apply {E F : Type*} [Field E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) (x y : E) :
    codeMatrix φ v x y = codeMatrixEntry φ v (y - x) :=
  rfl

/-- Systematic linear code `C_{(φ, v)}` over `F` with generator matrix `[I | P]`. -/
def systematicCode {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) : TauCeti.LinearCode F (E ⊕ E) :=
  (Matrix.fromCols (1 : Matrix E E F) (codeMatrix φ v)).generatedBy

/-- Definitional unfolding of `systematicCode`. -/
theorem systematicCode_def {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) :
    systematicCode φ v =
      (Matrix.fromCols (1 : Matrix E E F) (codeMatrix φ v)).generatedBy :=
  rfl

/-- Coordinate-indexed variant of `systematicCode` along an enumeration `e : ι ≃ E`. -/
def systematicCodeIndexed {E F ι : Type*} [Field E] [Field F] [Fintype ι] [DecidableEq ι]
    (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E) : TauCeti.LinearCode F (ι ⊕ ι) :=
  (Matrix.fromCols (1 : Matrix ι ι F) ((codeMatrix φ v).submatrix e e)).generatedBy

/-- Definitional unfolding of `systematicCodeIndexed`. -/
theorem systematicCodeIndexed_def {E F ι : Type*} [Field E] [Field F] [Fintype ι] [DecidableEq ι]
    (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E) :
    systematicCodeIndexed φ v e =
      (Matrix.fromCols (1 : Matrix ι ι F) ((codeMatrix φ v).submatrix e e)).generatedBy :=
  rfl

/-- `systematicCodeIndexed φ v e` is the coordinate reindexing of `systematicCode φ v` along
`Equiv.sumCongr e e`. -/
theorem systematicCodeIndexed_eq_reindex {E F ι : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype ι] [DecidableEq ι] (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E) :
    systematicCodeIndexed φ v e =
      TauCeti.reindex (systematicCode φ v) (Equiv.sumCongr e e) := by
  let G0 : Matrix E (E ⊕ E) F := Matrix.fromCols (1 : Matrix E E F) (codeMatrix φ v)
  have hmat : Matrix.fromCols (1 : Matrix ι ι F) ((codeMatrix φ v).submatrix e e) =
      (G0.submatrix id (Equiv.sumCongr e e)).submatrix e id := by
    ext i (j | j)
    · simp [G0, Matrix.fromCols_apply_inl, Matrix.one_apply, e.injective.eq_iff]
    · simp [G0, Matrix.fromCols_apply_inr]
  rw [systematicCodeIndexed, hmat,
    Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e e.surjective,
    Matrix.generatedBy_submatrix_equiv, ← TauCeti.reindex_def]
  rfl

/-- Dimension of `systematicCode φ v`: equals `|E|`. -/
theorem finrank_systematicCode {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) :
    Module.finrank F (systematicCode φ v) = Fintype.card E :=
  Matrix.finrank_generatedBy_one_fromCols (codeMatrix φ v)

/-- Dimension of `systematicCode φ v` when `|E| = r ^ m`: equals `r ^ m`. -/
theorem finrank_systematicCode_of_card_eq {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] {r m : ℕ} (hE : Fintype.card E = r ^ m) (φ : Eˣ →* Fˣ) (v : F) :
    Module.finrank F (systematicCode φ v) = r ^ m := by
  rw [finrank_systematicCode, hE]

/-- Dimension of `systematicCodeIndexed φ v e`: equals `|ι|`. -/
theorem finrank_systematicCodeIndexed {E F ι : Type*} [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E) :
    Module.finrank F (systematicCodeIndexed φ v e) = Fintype.card ι :=
  Matrix.finrank_generatedBy_one_fromCols ((codeMatrix φ v).submatrix e e)

/-- Lift a multiplicative homomorphism `φ : Eˣ →* Fˣ` to `Eˣ →* Kˣ` along `algebraMap F K`. -/
def liftMulHom {E F K : Type*} [Field E] [Field F] [Field K] [Algebra F K]
    (φ : Eˣ →* Fˣ) : Eˣ →* Kˣ :=
  (Units.map (algebraMap F K : F →* K)).comp φ

/-- Coercion evaluation for `liftMulHom`. -/
@[simp]
theorem liftMulHom_apply {E F K : Type*} [Field E] [Field F] [Field K] [Algebra F K]
    (φ : Eˣ →* Fˣ) (x : Eˣ) :
    ((liftMulHom φ x : Kˣ) : K) = algebraMap F K (φ x) :=
  rfl

/-- `liftMulHom φ` is nontrivial in `Eˣ →* Kˣ` if and only if `φ` is nontrivial in `Eˣ →* Fˣ`. -/
theorem liftMulHom_ne_one_iff {E F K : Type*} [Field E] [Field F] [Field K] [Algebra F K]
    (φ : Eˣ →* Fˣ) :
    liftMulHom (K := K) φ ≠ 1 ↔ φ ≠ 1 := by
  refine not_congr ?_
  simp only [DFunLike.ext_iff, MonoidHom.one_apply, ← Units.val_inj, liftMulHom_apply,
    Units.val_one, ← map_one (algebraMap F K), (algebraMap F K).injective.eq_iff]

/-- Character eigenvector `η_a : E → K` given by `x ↦ (χ_a x : K)`. -/
def charEigenvector (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a : E) : E → K :=
  fun x ↦ (traceAddChar r ζ hζ a x : K)

/-- Entry evaluation lemma for `charEigenvector`. -/
@[simp]
theorem charEigenvector_apply (r : ℕ) [NeZero r] {E K : Type*} [Field E]
    [Algebra (ZMod r) E] [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (a x : E) :
    charEigenvector r ζ hζ a x = (traceAddChar r ζ hζ a x : K) :=
  rfl

private lemma sum_eq_zero_add_sum_units' {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [AddCommMonoid K] (f : E → K) :
    ∑ x : E, f x = f 0 + ∑ u : Eˣ, f (u : E) := by
  classical
  have h1 : ∑ x : E, f x = f 0 + ∑ x ∈ Finset.univ.erase (0 : E), f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : E))).symm
  have h2 : ∑ u : Eˣ, f (u : E) = ∑ x ∈ Finset.univ.erase (0 : E), f x := by
    refine Finset.sum_bij (fun u _ ↦ (u : E)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  rw [h1, h2]

/-- Eigenvector equation for `P` over `K`: `P_K *ᵥ η_a = (v_K + g(φ_K, χ_a)) • η_a`. -/
theorem codeMatrix_mulVec_charEigenvector (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    (codeMatrix φ v).map (algebraMap F K) *ᵥ charEigenvector r ζ hζ a =
      (algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) •
        charEigenvector r ζ hζ a := by
  classical
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, codeMatrix_apply, charEigenvector_apply,
    Pi.smul_apply, smul_eq_mul]
  have hshift :
      (∑ y : E, algebraMap F K (codeMatrixEntry φ v (y - x)) * (traceAddChar r ζ hζ a y : K)) =
        ∑ z : E, algebraMap F K (codeMatrixEntry φ v z) *
          ((traceAddChar r ζ hζ a z : K) * (traceAddChar r ζ hζ a x : K)) := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [← Units.val_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [hshift, sum_eq_zero_add_sum_units', codeMatrixEntry_zero, AddChar.map_zero_eq_one,
    Units.val_one, one_mul, gaussPairSum_def, add_mul, Finset.sum_mul]
  congr 1
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  rw [codeMatrixEntry_units, ← liftMulHom_apply (K := K) φ u, mul_assoc]

/-- Eigenvector equation for `Pᵀ` over `K`: `P_Kᵀ *ᵥ η_a = (v_K + g(φ_K, χ_a⁻¹)) • η_a`. -/
theorem codeMatrix_transpose_mulVec_charEigenvector (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    ((codeMatrix φ v).map (algebraMap F K))ᵀ *ᵥ charEigenvector r ζ hζ a =
      (algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)⁻¹) •
        charEigenvector r ζ hζ a := by
  classical
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, codeMatrix_apply,
    charEigenvector_apply, Pi.smul_apply, smul_eq_mul]
  have hshift :
      (∑ y : E, algebraMap F K (codeMatrixEntry φ v (x - y)) * (traceAddChar r ζ hζ a y : K)) =
        ∑ z : E, algebraMap F K (codeMatrixEntry φ v z) *
          (((traceAddChar r ζ hζ a)⁻¹ z : K) * (traceAddChar r ζ hζ a x : K)) := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
    simp only [Equiv.subLeft_apply, AddChar.inv_apply]
    rw [← Units.val_mul, ← AddChar.map_add_eq_mul, neg_sub, sub_add_cancel]
  rw [hshift, sum_eq_zero_add_sum_units', codeMatrixEntry_zero, AddChar.map_zero_eq_one,
    Units.val_one, one_mul, gaussPairSum_def, add_mul, Finset.sum_mul]
  congr 1
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  rw [codeMatrixEntry_units, ← liftMulHom_apply (K := K) φ u, mul_assoc]

/-- Eigenvalue `λ_a` of `(P * Pᵀ).map (algebraMap F K)` associated with `η_a`:
`v_K ^ 2 + (1 + φ_K(-1)) * v_K * g(φ_K, χ_a) + φ_K(-1) * g(φ_K, χ_a) ^ 2`. -/
def codeMatrixEigenvalue (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) : K :=
  let vK := algebraMap F K v
  let φK := liftMulHom (K := K) φ
  let g := gaussPairSum φK (traceAddChar r ζ hζ a)
  vK ^ 2 + (1 + (φK (-1) : K)) * vK * g + (φK (-1) : K) * g ^ 2

/-- Definitional expansion of `codeMatrixEigenvalue`. -/
theorem codeMatrixEigenvalue_def (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ v a =
      (algebraMap F K v) ^ 2 +
        (1 + ((liftMulHom (K := K) φ (-1) : Kˣ) : K)) * algebraMap F K v *
          gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a) +
        ((liftMulHom (K := K) φ (-1) : Kˣ) : K) *
          (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) ^ 2 :=
  rfl

/-- Factored form of `codeMatrixEigenvalue`:
`λ_a = (v_K + g(φ_K, χ_a)) * (v_K + g(φ_K, χ_a⁻¹))`. -/
theorem codeMatrixEigenvalue_eq_mul (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ v a =
      (algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) *
        (algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)⁻¹) := by
  rw [codeMatrixEigenvalue, gaussPairSum_inv_right]
  ring

/-- Eigenvector equation for `P * Pᵀ` over `K`:
`((P * Pᵀ).map (algebraMap F K)) *ᵥ η_a = λ_a • η_a`. -/
theorem codeMatrix_mul_transpose_mulVec_charEigenvector (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (a : E) :
    ((codeMatrix φ v * (codeMatrix φ v)ᵀ).map (algebraMap F K)) *ᵥ
        charEigenvector r ζ hζ a =
      codeMatrixEigenvalue r ζ hζ φ v a • charEigenvector r ζ hζ a := by
  rw [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec,
    codeMatrix_transpose_mulVec_charEigenvector, Matrix.mulVec_smul,
    codeMatrix_mulVec_charEigenvector, smul_smul, mul_comm, ← codeMatrixEigenvalue_eq_mul]

/-- The family of character eigenvectors `{η_a : a ∈ E}` is linearly independent over `K`. -/
theorem linearIndependent_charEigenvector {r : ℕ} [NeZero r] (hr : r.Prime)
    {E K : Type*} [Field E] [Finite E] [Algebra (ZMod r) E] [Field K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) :
    LinearIndependent K (charEigenvector r (E := E) ζ hζ) := by
  classical
  let _ := Fintype.ofFinite E
  rw [Fintype.linearIndependent_iff]
  intro k hk a₀
  have hsum :
      (∑ a : E, k a * ∑ x : E, (traceAddChar r (E := E) ζ hζ (a - a₀) x : K)) = 0 := by
    calc (∑ a : E, k a * ∑ x : E, (traceAddChar r (E := E) ζ hζ (a - a₀) x : K))
        = ∑ a : E, ∑ x : E, k a * (traceAddChar r (E := E) ζ hζ (a - a₀) x : K) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ x : E, ∑ a : E, k a * (traceAddChar r (E := E) ζ hζ (a - a₀) x : K) :=
            Finset.sum_comm
      _ = ∑ x : E, (∑ a : E, k a * (traceAddChar r (E := E) ζ hζ a x : K)) *
            (traceAddChar r (E := E) ζ hζ (-a₀) x : K) := by
            refine Fintype.sum_congr _ _ fun x ↦ ?_
            rw [Finset.sum_mul]
            refine Fintype.sum_congr _ _ fun a ↦ ?_
            rw [sub_eq_add_neg, traceAddChar_add, mul_apply, Units.val_mul, mul_assoc]
      _ = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            have hx : (∑ a : E, k a * (traceAddChar r (E := E) ζ hζ a x : K)) = 0 := by
              simpa [charEigenvector, smul_eq_mul] using congrFun hk x
            rw [hx, zero_mul]
  have hsingle : ∀ a : E,
      k a * ∑ x : E, (traceAddChar r (E := E) ζ hζ (a - a₀) x : K) =
        if a = a₀ then k a₀ * (Fintype.card E : K) else 0 := by
    intro a
    rw [sum_addChar_eq]
    split_ifs with h1 h2 h2
    · rw [h2]
    · exfalso
      exact h2 (sub_eq_zero.mp ((traceAddChar_eq_one_iff hr ζ hζ (a - a₀)).mp h1))
    · exfalso
      exact h1 ((traceAddChar_eq_one_iff hr ζ hζ (a - a₀)).mpr (sub_eq_zero.mpr h2))
    · rw [mul_zero]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hcard_ne : (Fintype.card E : K) ≠ 0 := by
    let _ : Fact r.Prime := ⟨hr⟩
    obtain ⟨n, hn⟩ := VectorSpace.card_fintype (ZMod r) E
    rw [ZMod.card] at hn
    have hrK : NeZero (r : K) := (IsPrimitiveRoot.coe_units_iff.mpr hζ).neZero'
    rw [hn, Nat.cast_pow]
    exact pow_ne_zero n hrK.ne
  exact (mul_eq_zero.mp hsum).resolve_right hcard_ne

/-- Characteristic polynomial of `(P * Pᵀ).map (algebraMap F K)` over `K`:
`∏ a : E, (X - C (λ_a))`. -/
theorem charpoly_codeMatrix_mul_transpose {r : ℕ} [NeZero r] (hr : r.Prime)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) :
    ((codeMatrix φ v * (codeMatrix φ v)ᵀ).map (algebraMap F K)).charpoly =
      ∏ a : E, (Polynomial.X - Polynomial.C (codeMatrixEigenvalue r ζ hζ φ v a)) :=
  Matrix.charpoly_eq_prod_of_linearIndependent_mulVec _
    (charEigenvector r (E := E) ζ hζ)
    (codeMatrixEigenvalue r ζ hζ φ v)
    (linearIndependent_charEigenvector hr ζ hζ)
    (codeMatrix_mul_transpose_mulVec_charEigenvector r ζ hζ φ v)

/-- Spectral LCD criterion for `systematicCode φ v`: if `λ_a ≠ -1` for all `a : E`, then
`systematicCode φ v` is an LCD code. -/
theorem isLCD_systematicCode_of_eigenvalue_ne_neg_one {r : ℕ} [NeZero r] (hr : r.Prime)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F)
    (hne : ∀ a : E, codeMatrixEigenvalue r ζ hζ φ v a ≠ -1) :
    (systematicCode φ v).IsLCD :=
  Matrix.generatedBy_one_fromCols_isLCD_of_eigenvector_basis
    (codeMatrix φ v)
    (charEigenvector r (E := E) ζ hζ)
    (codeMatrixEigenvalue r ζ hζ φ v)
    (linearIndependent_charEigenvector hr ζ hζ)
    (codeMatrix_mul_transpose_mulVec_charEigenvector r ζ hζ φ v)
    hne

/-- Spectral one-dimensional hull criterion for `systematicCode φ v`: if there is a unique `a : E`
with `λ_a = -1`, then `systematicCode φ v` has a one-dimensional Euclidean hull. -/
theorem isOneDimHull_systematicCode_of_unique_eigenvalue {r : ℕ} [NeZero r] (hr : r.Prime)
    {E F K : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod r) E]
    [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F)
    (huniq : ∃! a : E, codeMatrixEigenvalue r ζ hζ φ v a = -1) :
    (systematicCode φ v).IsOneDimHull :=
  Matrix.generatedBy_one_fromCols_isOneDimHull_of_eigenvector_basis
    (codeMatrix φ v)
    (charEigenvector r (E := E) ζ hζ)
    (codeMatrixEigenvalue r ζ hζ φ v)
    (linearIndependent_charEigenvector hr ζ hζ)
    (codeMatrix_mul_transpose_mulVec_charEigenvector r ζ hζ φ v)
    huniq

/-- Spectral LCD criterion for `systematicCodeIndexed φ v e`. -/
theorem isLCD_systematicCodeIndexed_of_eigenvalue_ne_neg_one {r : ℕ} [NeZero r] (hr : r.Prime)
    {E F K ι : Type*} [Field E] [Fintype E] [Algebra (ZMod r) E]
    [Field F] [Field K] [Algebra F K] [Fintype ι] [DecidableEq ι]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E)
    (hne : ∀ a : E, codeMatrixEigenvalue r ζ hζ φ v a ≠ -1) :
    (systematicCodeIndexed φ v e).IsLCD := by
  let _ := Classical.decEq E
  rw [systematicCodeIndexed_eq_reindex, Submodule.isLCD_iff_hull_eq_bot, Submodule.hull_reindex,
    TauCeti.reindex_def, Submodule.map_eq_bot_iff, ← Submodule.isLCD_iff_hull_eq_bot]
  exact isLCD_systematicCode_of_eigenvalue_ne_neg_one hr ζ hζ φ v hne

/-- Spectral one-dimensional hull criterion for `systematicCodeIndexed φ v e`. -/
theorem isOneDimHull_systematicCodeIndexed_of_unique_eigenvalue {r : ℕ} [NeZero r]
    (hr : r.Prime) {E F K ι : Type*} [Field E] [Fintype E]
    [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K] [Fintype ι] [DecidableEq ι]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (e : ι ≃ E)
    (huniq : ∃! a : E, codeMatrixEigenvalue r ζ hζ φ v a = -1) :
    (systematicCodeIndexed φ v e).IsOneDimHull := by
  let _ := Classical.decEq E
  rw [systematicCodeIndexed_eq_reindex, Submodule.isOneDimHull_reindex_iff]
  exact isOneDimHull_systematicCode_of_unique_eigenvalue hr ζ hζ φ v huniq

/-- Specialization of `codeMatrixEigenvalue` at `a = 0` when `φ ≠ 1`: `λ_0 = v_K ^ 2`. -/
theorem codeMatrixEigenvalue_zero_of_ne_one (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F) (hφ : φ ≠ 1) :
    codeMatrixEigenvalue r ζ hζ φ v 0 = (algebraMap F K v) ^ 2 := by
  have hφK : liftMulHom (K := K) φ ≠ 1 := (liftMulHom_ne_one_iff φ).mpr hφ
  have hg : gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ 0) = 0 := by
    rw [traceAddChar_zero]
    exact gaussPairSum_of_ne_one_one hφK
  rw [codeMatrixEigenvalue, hg]
  ring

/-- Specialization of `codeMatrixEigenvalue` at `a = 0` and `v = 0` when `φ ≠ 1`: `λ_0 = 0`. -/
theorem codeMatrixEigenvalue_zero_of_ne_one_of_eq_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) :
    codeMatrixEigenvalue r ζ hζ φ 0 0 = 0 := by
  rw [codeMatrixEigenvalue_zero_of_ne_one r ζ hζ φ 0 hφ, map_zero, sq, mul_zero]

/-- Specialization of `codeMatrixEigenvalue` at `v = 0`:
`λ_a = φ_K(-1) * g(φ_K, χ_a) ^ 2`. -/
theorem codeMatrixEigenvalue_of_eq_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ 0 a =
      ((liftMulHom (K := K) φ (-1) : Kˣ) : K) *
        (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) ^ 2 := by
  rw [codeMatrixEigenvalue, map_zero]
  ring

end Papers.arxiv_2103_10874

end
