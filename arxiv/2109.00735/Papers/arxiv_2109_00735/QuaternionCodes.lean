module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_00735.EvenCharacteristicQuaternions
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Quaternion Block Codes, Image Codes over Galois Rings, and Example 1

This module formalizes Section 3.2 (Quaternion codes) and Section 3.3, Example 1 (Eqs. (19)–(20)) of
Pierre Lance A. Tan and Virgilio P. Sison, *Quaternions over Galois rings and their codes*
(`arXiv:2109.00735v1`), under standard Lean axioms. Examples 2 and 3 are formalized in
`QuaternionCodeExamples.lean`.

## Main declarations
* `tauEquiv`, `tauWordEquiv`, `tauLeftImageCode`, `tauRightImageCode`: the $R$-linear coordinate
  bijection $\tau : \mathcal{H}_{a,b}(R) \simeq_R R^4$ (Eq. (15)), its length-$n$ extension, and
  image codes $\tau(B), \tau(B') \le R^{4n}$.
* `minCodeDist_tauLeftImageCode_homogeneous_bounds`,
  `minCodeDist_tauLeftImageCode_normalized_bounds`,
  `minCodeDist_tauRightImageCode_homogeneous_bounds`,
  `minCodeDist_tauRightImageCode_normalized_bounds`: minimum distance bounds for $\tau(B)$ and
  $\tau(B')$ over $GR(p^r, m)$ (Proposition 3.13, Eqs. (16)–(17)).
* `IsTypeAlphaImageCode`, `isTypeAlphaImageCode_of_r_eq_one`,
  `isTypeAlphaImageCode_iff_of_m_eq_one`, `isTypeAlphaImageCode_iff_zmod_four`: Type $\alpha$
  image codes (Eq. (18)) and specializations to $r = 1$, $m = 1$, and $\mathbb{Z}_4$.
* `example1GeneratorMatrix`, `example1LeftCode`, `example1RightCode`,
  `example1LeftCode_isFree`, `example1RightCode_isFree`,
  `example1LeftCode_isLeftGeneratorMatrix`, `example1RightCode_isRightGeneratorMatrix`,
  `example1LeftCode_hammingMinDist`, `example1RightCode_hammingMinDist`,
  `example1LeftCode_weightEnumerator`, `example1RightCode_weightEnumerator`,
  `example1LeftCode_singleton_bound_eq`, `example1RightCode_singleton_bound_eq`,
  `f3QuaternionNormalizedWeight_eq_oddFieldQuaternionHomogeneousWeight`,
  `isHomogeneousWeight_f3QuaternionNormalizedWeight`,
  `example1LeftCode_minCodeDist_normalized`, `example1RightCode_minCodeDist_normalized`,
  `example1LeftCode_tauImage_hammingMinDist`, `example1RightCode_tauImage_hammingMinDist`,
  `example1LeftCode_tauImage_minCodeDist_homogeneous`,
  `example1RightCode_tauImage_minCodeDist_homogeneous`,
  `example1LeftCode_tauImage_isTypeAlpha`, `example1RightCode_tauImage_isTypeAlpha`,
  `example1SeparatingWord`, `example1_tauLeftImageCode_ne_tauRightImageCode`: Example 1 over
  $\mathcal{H}(\mathbb{F}_3)$ (Eqs. (19)–(20)).

## Source correspondence
* Section 3.2 (lines 292–320) and Section 3.3, Example 1 (lines 321–344).
-/

public section
open scoped Matrix Quaternion
open Finset MvPolynomial
namespace Papers.arxiv_2109_00735

/-! ### Scoped decidability, finiteness, and general distance helpers -/

/-- Scoped `DecidableEq` instance for `QuaternionRing R a b`. -/
scoped instance quaternionCodesDecidableEqQuaternionRing {R : Type*} [CommRing R] [DecidableEq R]
    (a b : R) : DecidableEq (QuaternionRing R a b) :=
  fun x y ↦ decidable_of_iff (x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ QuaternionAlgebra.ext h1 h2 h3 h4,
      fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h, congrArg _ h⟩⟩
/-- Scoped `Fintype` instance for `QuaternionRing R a b`. -/
scoped instance quaternionCodesFintypeQuaternionRing {R : Type*} [CommRing R] [Fintype R]
    (a b : R) : Fintype (QuaternionRing R a b) :=
  Fintype.ofEquiv (Fin 4 → R) (QuaternionAlgebra.equivTuple a 0 b).symm
/-- Explicit indicator formula for `hammingSymbolWeight`. -/
theorem hammingSymbolWeight_eq_ite {R : Type*} [Zero R] [DecidableEq R] (q : R) :
    hammingSymbolWeight q = if q = 0 then 0 else 1 := by
  have h := wordWeight_hammingSymbolWeight (fun _ : Fin 1 ↦ q)
  rw [wordWeight_def, Fin.sum_univ_one, hammingNorm, Finset.card_filter, Fin.sum_univ_one] at h
  rw [h]; split_ifs <;> simp_all
private theorem hammingNorm_sub_eq_hammingDist {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    (x y : Fin n → R) : hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
/-- Minimum Hamming distance of an additive code equals `d` when every nonzero codeword has
Hamming weight at least `d` and `c₀` attains `d`. -/
theorem hammingMinDist_eq_of_sub_mem {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} (h0 : 0 ∈ C) (hsub : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ C)
    {d : ℕ} (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    {c₀ : Fin n → R} (hc₀ : c₀ ∈ C) (hc₀_ne : c₀ ≠ 0) (hnorm₀ : hammingNorm c₀ = d) :
    C.hammingMinDist = d := by
  have hnt : C.Nontrivial := ⟨c₀, hc₀, 0, h0, hc₀_ne⟩
  refine le_antisymm (by simpa [hnorm₀] using Set.hammingMinDist_le hc₀ h0 hc₀_ne) ?_
  rw [Set.le_hammingMinDist_iff hnt]; intro x hx y hy hxy
  rw [← hammingNorm_sub_eq_hammingDist]; exact hd (x - y) (hsub x hx y hy) (sub_ne_zero.mpr hxy)
/-- Minimum weight of a code with respect to `w ≥ c_min * hammingSymbolWeight` equals
`c_min * d` when every nonzero codeword has Hamming weight at least `d` and `c₀` attains it. -/
theorem minCodeWeight_eq_of_ge_hamming {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    {w : R → ℝ} {c_min : ℝ} (hc_min : 0 ≤ c_min)
    (hw_ge : ∀ x : R, c_min * hammingSymbolWeight x ≤ w x)
    {C : Set (Fin n → R)} {d : ℕ} (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    {c₀ : Fin n → R} (hc₀ : c₀ ∈ C) (hc₀_ne : c₀ ≠ 0) (hw₀ : wordWeight w c₀ = c_min * (d : ℝ)) :
    minCodeWeight w C = c_min * (d : ℝ) := by
  rw [minCodeWeight_def]; apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨c₀, ⟨hc₀, hc₀_ne⟩, hw₀⟩
    rintro _ ⟨c, -, rfl⟩; rw [wordWeight_def]
    refine Finset.sum_nonneg fun i _ ↦ le_trans ?_ (hw_ge (c i))
    rw [hammingSymbolWeight_eq_ite]; split_ifs <;> nlinarith
  · refine le_csInf ⟨c_min * (d : ℝ), c₀, ⟨hc₀, hc₀_ne⟩, hw₀⟩ ?_
    rintro _ ⟨c, ⟨hc, hc0⟩, rfl⟩
    have hd_le : (d : ℝ) ≤ (hammingNorm c : ℝ) := Nat.cast_le.mpr (hd c hc hc0)
    have hsum : c_min * (hammingNorm c : ℝ) ≤ wordWeight w c := by
      rw [← wordWeight_hammingSymbolWeight, wordWeight_def, wordWeight_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hw_ge (c i)
    exact le_trans (mul_le_mul_of_nonneg_left hd_le hc_min) hsum
/-- Cardinality of `leftCodeOfGeneratorMatrix G` when left encoding is injective. -/
theorem natCard_leftCode_of_injective {R : Type*} [Ring R] [Fintype R] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) R}
    (hinj : Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, u i * G i j)) :
    Nat.card (leftCodeOfGeneratorMatrix G) = Fintype.card R ^ k := by
  let f : (Fin k → R) → leftCodeOfGeneratorMatrix G :=
    fun u ↦ ⟨fun j ↦ ∑ i : Fin k, u i * G i j, mem_leftCodeOfGeneratorMatrix.mpr ⟨u, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ let ⟨u, hu⟩ := mem_leftCodeOfGeneratorMatrix.mp hv; ⟨u, Subtype.ext hu.symm⟩⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]
/-- Cardinality of `rightCodeOfGeneratorMatrix G` when right encoding is injective. -/
theorem natCard_rightCode_of_injective {R : Type*} [Ring R] [Fintype R] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) R}
    (hinj : Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, G i j * u i)) :
    Nat.card (rightCodeOfGeneratorMatrix G) = Fintype.card R ^ k := by
  let f : (Fin k → R) → rightCodeOfGeneratorMatrix G :=
    fun u ↦ ⟨fun j ↦ ∑ i : Fin k, G i j * u i, mem_rightCodeOfGeneratorMatrix.mpr ⟨u, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ let ⟨u, hu⟩ := mem_rightCodeOfGeneratorMatrix.mp hv; ⟨u, Subtype.ext hu.symm⟩⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]
/-! ### Section 3.2: Coordinate bijection $\tau$, word extension, and image codes -/

section TauMapAndImageCodes
variable {R : Type*} [CommRing R]
/-- The $R$-linear coordinate bijection $\tau : \mathcal{H}_{a,b}(R) \simeq_R R^4$ sending
$x_0 + x_1 i + x_2 j + x_3 k$ to $(x_0, x_1, x_2, x_3)$. -/
@[expose] def tauEquiv (a b : R) : QuaternionRing R a b ≃ₗ[R] (Fin 4 → R) :=
  QuaternionAlgebra.linearEquivTuple a 0 b
/-- Evaluation of `tauEquiv` as a $4$-tuple. -/
theorem tauEquiv_apply (a b : R) (x : QuaternionRing R a b) :
    tauEquiv a b x = ![x.re, x.imI, x.imJ, x.imK] := by rfl
@[simp, grind =] theorem tauEquiv_apply_zero (a b : R) (x : QuaternionRing R a b) :
    tauEquiv a b x 0 = x.re := by rfl
@[simp, grind =] theorem tauEquiv_apply_one (a b : R) (x : QuaternionRing R a b) :
    tauEquiv a b x 1 = x.imI := by rfl
@[simp, grind =] theorem tauEquiv_apply_two (a b : R) (x : QuaternionRing R a b) :
    tauEquiv a b x 2 = x.imJ := by rfl
@[simp, grind =] theorem tauEquiv_apply_three (a b : R) (x : QuaternionRing R a b) :
    tauEquiv a b x 3 = x.imK := by rfl
/-- Evaluation of `tauEquiv.symm` on a $4$-tuple. -/
@[simp, grind =] theorem tauEquiv_symm_apply (a b : R) (v : Fin 4 → R) :
    (tauEquiv a b).symm v = ⟨v 0, v 1, v 2, v 3⟩ := by rfl
/-- `tauEquiv` is bijective. -/
theorem tauEquiv_bijective (a b : R) : Function.Bijective (tauEquiv a b) := (tauEquiv a b).bijective
/-- Block-coordinate index bijection $\mathrm{Fin}\, n \times \mathrm{Fin}\, 4 \simeq
\mathrm{Fin}(4n)$ sending $(i, j)$ to $4i + j$. -/
@[expose] def tauIndexEquiv (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun idx := (⟨idx.1 / 4, by omega⟩, ⟨idx.1 % 4, by omega⟩)
  left_inv p := by rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; ext <;> dsimp <;> omega
  right_inv idx := by rcases idx with ⟨k, hk⟩; ext; dsimp; omega
@[simp] theorem tauIndexEquiv_apply (n : ℕ) (i : Fin n) (j : Fin 4) :
    tauIndexEquiv n (i, j) = ⟨4 * i.1 + j.1, by omega⟩ := by rfl
@[simp] theorem tauIndexEquiv_symm_apply (n : ℕ) (idx : Fin (4 * n)) :
    (tauIndexEquiv n).symm idx = (⟨idx.1 / 4, by omega⟩, ⟨idx.1 % 4, by omega⟩) := by rfl
/-- Coordinate-wise extension of $\tau$ to words of length $n$:
$\tau : \mathcal{H}_{a,b}(R)^n \simeq_R R^{4n}$. -/
@[expose] def tauWordEquiv (a b : R) (n : ℕ) :
    (Fin n → QuaternionRing R a b) ≃ₗ[R] (Fin (4 * n) → R) where
  toFun v idx := tauEquiv a b (v ((tauIndexEquiv n).symm idx).1) ((tauIndexEquiv n).symm idx).2
  invFun w i := (tauEquiv a b).symm (fun j ↦ w (tauIndexEquiv n (i, j)))
  map_add' u v := by funext idx; simp
  map_smul' c v := by funext idx; simp
  left_inv v := by
    funext i; apply (tauEquiv a b).injective; funext j
    simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv w := by
    funext idx; change tauEquiv a b ((tauEquiv a b).symm _) ((tauIndexEquiv n).symm idx).2 = w idx
    rw [LinearEquiv.apply_symm_apply]; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
/-- Evaluation of `tauWordEquiv` at block-coordinate index `tauIndexEquiv n (i, j)`. -/
@[grind =] theorem tauWordEquiv_apply_tauIndexEquiv (a b : R) (n : ℕ)
    (v : Fin n → QuaternionRing R a b) (i : Fin n) (j : Fin 4) :
    tauWordEquiv a b n v (tauIndexEquiv n (i, j)) = tauEquiv a b (v i) j := by
  change tauEquiv a b (v ((tauIndexEquiv n).symm (tauIndexEquiv n (i, j))).1)
    ((tauIndexEquiv n).symm (tauIndexEquiv n (i, j))).2 = tauEquiv a b (v i) j
  rw [Equiv.symm_apply_apply]
/-- For any symbol weight $w : R \to \mathbb{R}$, the coordinate-wise weight of $\tau(v) \in R^{4n}$
is the sum over $i \in \mathrm{Fin}\, n$ of the coordinate-wise weights of $\tau(v_i) \in R^4$. -/
theorem wordWeight_tauWordEquiv (a b : R) (n : ℕ) (w : R → ℝ) (v : Fin n → QuaternionRing R a b) :
    wordWeight w (tauWordEquiv a b n v) = ∑ i : Fin n, wordWeight w (tauEquiv a b (v i)) := by
  simp only [wordWeight_def]
  rw [← (tauIndexEquiv n).sum_comp (fun idx ↦ w (tauWordEquiv a b n v idx)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tauWordEquiv_apply_tauIndexEquiv]
/-- For any symbol weight $w : R \to \mathbb{R}$, the distance between $\tau(x)$ and $\tau(y)$ in
$R^{4n}$ equals `wordWeight w (tauWordEquiv a b n (x - y))`. -/
theorem wordDist_tauWordEquiv (a b : R) (n : ℕ) (w : R → ℝ) (x y : Fin n → QuaternionRing R a b) :
    wordDist w (tauWordEquiv a b n x) (tauWordEquiv a b n y) =
      wordWeight w (tauWordEquiv a b n (x - y)) := by rw [wordDist_def, ← map_sub]
/-- The $R$-linear image code $\tau(B) \le R^{4n}$ of a left $\mathcal{H}_{a,b}(R)$-linear block
code $B \le \mathcal{H}_{a,b}(R)^n$. -/
def tauLeftImageCode {a b : R} {n : ℕ}
    (B : LeftLinearBlockCode (QuaternionRing R a b) n) : LeftLinearBlockCode R (4 * n) :=
  (B.restrictScalars R).map (tauWordEquiv a b n).toLinearMap
/-- Underlying set of `tauLeftImageCode B`. -/
@[simp, grind =] theorem coe_tauLeftImageCode {a b : R} {n : ℕ}
    (B : LeftLinearBlockCode (QuaternionRing R a b) n) :
    (tauLeftImageCode B : Set (Fin (4 * n) → R)) =
      (tauWordEquiv a b n) '' (B : Set (Fin n → QuaternionRing R a b)) := by
  rw [tauLeftImageCode, Submodule.map_coe]; rfl
/-- Restriction of a right $\mathcal{H}_{a,b}(R)$-submodule of $\mathcal{H}_{a,b}(R)^n$ to an
$R$-submodule via the central algebra map $R \to \mathcal{H}_{a,b}(R)$. -/
def rightCodeRestrictScalars {a b : R} {n : ℕ}
    (B' : RightLinearBlockCode (QuaternionRing R a b) n) :
    Submodule R (Fin n → QuaternionRing R a b) where
  carrier := (B' : Set (Fin n → QuaternionRing R a b))
  zero_mem' := B'.zero_mem
  add_mem' := fun hx hy ↦ B'.add_mem hx hy
  smul_mem' := fun r x hx ↦ by
    have hcentral : r • x = (MulOpposite.op (algebraMap R (QuaternionRing R a b) r)) • x := by
      funext i; rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]; rfl
    rw [hcentral]; exact B'.smul_mem _ hx
/-- The $R$-linear image code $\tau(B') \le R^{4n}$ of a right $\mathcal{H}_{a,b}(R)$-linear block
code $B' \le \mathcal{H}_{a,b}(R)^n$. -/
def tauRightImageCode {a b : R} {n : ℕ}
    (B' : RightLinearBlockCode (QuaternionRing R a b) n) : LeftLinearBlockCode R (4 * n) :=
  (rightCodeRestrictScalars B').map (tauWordEquiv a b n).toLinearMap
/-- Underlying set of `tauRightImageCode B'`. -/
@[simp, grind =] theorem coe_tauRightImageCode {a b : R} {n : ℕ}
    (B' : RightLinearBlockCode (QuaternionRing R a b) n) :
    (tauRightImageCode B' : Set (Fin (4 * n) → R)) =
      (tauWordEquiv a b n) '' (B' : Set (Fin n → QuaternionRing R a b)) := by
  rw [tauRightImageCode, Submodule.map_coe]; rfl
end TauMapAndImageCodes
/-! ### Proposition 3.13 and Type $\alpha$ image codes over Galois rings -/

section Proposition313AndTypeAlpha
variable {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
/-- The average value $\Gamma = (p^m - 1) p^{m(r-2)}$ of the homogeneous weight on $GR(p^r, m)$ is
strictly positive. -/
theorem galoisRingGamma_pos (hh : IsBasicIrreducible m h) : 0 < galoisRingGamma p r m := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hpm_gt : (1 : ℝ) < (p : ℝ) ^ m := by
    exact_mod_cast one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.m_pos.ne'
  have hmul : 0 < galoisRingGamma p r m * (p : ℝ) ^ m := by
    rw [galoisRingGamma_mul_pow_m hh.r_pos]; exact mul_pos (sub_pos.mpr hpm_gt) (pow_pos hp_pos _)
  exact pos_of_mul_pos_left hmul hpm_pos.le
/-- The homogeneous weight on $GR(p^r, m)$ is nonnegative at every element. -/
theorem galoisRingHomogeneousWeight_nonneg (hh : IsBasicIrreducible m h) (x : GaloisRing h) :
    0 ≤ galoisRingHomogeneousWeight hh x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact le_trans galoisRingGamma_nonneg
      (galoisRingGamma_le_galoisRingHomogeneousWeight_of_ne_zero hh hx)
/-- Pointwise lower and upper bounds for the homogeneous weight of $\tau(q) \in GR(p^r, m)^4$ in
terms of the Hamming symbol weight of $q \in \mathcal{H}_{a,b}(GR(p^r, m))$. -/
theorem wordWeight_tauEquiv_homogeneous_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] (a b : GaloisRing h) (q : QuaternionRing (GaloisRing h) a b) :
    galoisRingGamma p r m * hammingSymbolWeight q ≤
        wordWeight (galoisRingHomogeneousWeight hh) (tauEquiv a b q) ∧
      wordWeight (galoisRingHomogeneousWeight hh) (tauEquiv a b q) ≤
        (p : ℝ) ^ (m * (r - 1)) * 4 * hammingSymbolWeight q := by
  rw [hammingSymbolWeight_eq_ite]; split_ifs with hq
  · subst hq
    rw [mul_zero, mul_zero, map_zero, wordWeight_zero (galoisRingHomogeneousWeight_zero hh)]
    exact ⟨le_rfl, le_rfl⟩
  · rw [mul_one, mul_one, wordWeight_def]
    refine ⟨?_, ?_⟩
    · have htau_ne : tauEquiv a b q ≠ 0 := fun h0 ↦ hq ((tauEquiv a b).map_eq_zero_iff.mp h0)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp htau_ne
      exact le_trans (galoisRingGamma_le_galoisRingHomogeneousWeight_of_ne_zero hh hj₀)
        (Finset.single_le_sum (fun j _ ↦ galoisRingHomogeneousWeight_nonneg hh _)
          (Finset.mem_univ j₀))
    · calc ∑ j : Fin 4, galoisRingHomogeneousWeight hh (tauEquiv a b q j)
            ≤ ∑ _j : Fin 4, (p : ℝ) ^ (m * (r - 1)) :=
          Finset.sum_le_sum fun j _ ↦ galoisRingHomogeneousWeight_le_max hh _
        _ = (p : ℝ) ^ (m * (r - 1)) * 4 := by simp [mul_comm]
/-- Word-level homogeneous weight bounds for $\tau(v) \in GR(p^r, m)^{4n}$ in terms of the
Hamming weight of $v \in \mathcal{H}_{a,b}(GR(p^r, m))^n$. -/
theorem wordWeight_tauWordEquiv_homogeneous_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] (a b : GaloisRing h) (n : ℕ)
    (v : Fin n → QuaternionRing (GaloisRing h) a b) : galoisRingGamma p r m * (hammingNorm v : ℝ) ≤
        wordWeight (galoisRingHomogeneousWeight hh) (tauWordEquiv a b n v) ∧
      wordWeight (galoisRingHomogeneousWeight hh) (tauWordEquiv a b n v) ≤
        (p : ℝ) ^ (m * (r - 1)) * 4 * (hammingNorm v : ℝ) := by
  rw [← wordWeight_hammingSymbolWeight v, wordWeight_def, wordWeight_tauWordEquiv,
    Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (wordWeight_tauEquiv_homogeneous_bounds hh a b (v i)).1,
    Finset.sum_le_sum fun i _ ↦ (wordWeight_tauEquiv_homogeneous_bounds hh a b (v i)).2⟩
/-- General minimum homogeneous distance bounds for the $\tau$-image of any subset
$C \subseteq \mathcal{H}_{a,b}(GR(p^r, m))^n$. -/
theorem minCodeDist_tauImage_homogeneous_bounds_of_set (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] (a b : GaloisRing h) {n : ℕ}
    (C : Set (Fin n → QuaternionRing (GaloisRing h) a b)) :
    galoisRingGamma p r m * (C.hammingMinDist : ℝ) ≤
        minCodeDist (galoisRingHomogeneousWeight hh) ((tauWordEquiv a b n) '' C) ∧
      minCodeDist (galoisRingHomogeneousWeight hh) ((tauWordEquiv a b n) '' C) ≤
        (p : ℝ) ^ (m * (r - 1)) * 4 * (C.hammingMinDist : ℝ) := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · have hs_img : ((tauWordEquiv a b n) '' C).Subsingleton := hs.image _
    have hemp : {d : ℝ | ∃ x ∈ (tauWordEquiv a b n) '' C, ∃ y ∈ (tauWordEquiv a b n) '' C,
          x ≠ y ∧ wordDist (galoisRingHomogeneousWeight hh) x y = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, y, hy, hxy, _⟩ ↦ hxy (hs_img hx hy)
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero, mul_zero, mul_zero,
      minCodeDist_def, hemp, Real.sInf_empty]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hd₀⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    have htau_ne : tauWordEquiv a b n x₀ ≠ tauWordEquiv a b n y₀ :=
      fun h ↦ hxy₀ ((tauWordEquiv a b n).injective h)
    let S := {d : ℝ | ∃ x ∈ (tauWordEquiv a b n) '' C, ∃ y ∈ (tauWordEquiv a b n) '' C,
      x ≠ y ∧ wordDist (galoisRingHomogeneousWeight hh) x y = d}
    have hmem₀ : wordDist (galoisRingHomogeneousWeight hh)
        (tauWordEquiv a b n x₀) (tauWordEquiv a b n y₀) ∈ S :=
      ⟨tauWordEquiv a b n x₀, ⟨x₀, hx₀, rfl⟩, tauWordEquiv a b n y₀, ⟨y₀, hy₀, rfl⟩, htau_ne, rfl⟩
    have hS_bdd : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, ⟨x, -, rfl⟩, _, ⟨y, -, rfl⟩, -, rfl⟩; rw [wordDist_def, wordWeight_def]
      exact Finset.sum_nonneg fun idx _ ↦ galoisRingHomogeneousWeight_nonneg hh _
    rw [minCodeDist_def]; constructor
    · refine le_csInf ⟨_, hmem₀⟩ ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
      have hle : (C.hammingMinDist : ℝ) ≤ (hammingDist x y : ℝ) :=
        Nat.cast_le.mpr (Set.hammingMinDist_le hx hy hxy)
      have hlow := (wordWeight_tauWordEquiv_homogeneous_bounds hh a b n (x - y)).1
      rw [hammingNorm_sub_eq_hammingDist, ← wordDist_tauWordEquiv] at hlow
      exact le_trans (mul_le_mul_of_nonneg_left hle galoisRingGamma_nonneg) hlow
    · have hhigh := (wordWeight_tauWordEquiv_homogeneous_bounds hh a b n (x₀ - y₀)).2
      rw [hammingNorm_sub_eq_hammingDist, hd₀, ← wordDist_tauWordEquiv] at hhigh
      exact le_trans (csInf_le hS_bdd hmem₀) hhigh
/-- Rescaling `minCodeDist` under `normalizedWeight Γ w` for $\Gamma > 0$. -/
theorem minCodeDist_normalizedWeight {R : Type*} [Ring R] {n : ℕ} {Γ : ℝ} (hΓ : 0 < Γ)
    (w : R → ℝ) (C : Set (Fin n → R)) :
    minCodeDist (normalizedWeight Γ w) C = Γ⁻¹ * minCodeDist w C := by
  have hdist : ∀ x y : Fin n → R,
      wordDist (normalizedWeight Γ w) x y = Γ⁻¹ * wordDist w x y := fun x y ↦ by
    simp only [wordDist_def, wordWeight_def, normalizedWeight_apply, ← Finset.mul_sum]
  have hsmul := Real.sInf_smul_of_nonneg (inv_nonneg.mpr hΓ.le)
    {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ wordDist w x y = d}
  rw [smul_eq_mul] at hsmul; rw [minCodeDist_def, minCodeDist_def, ← hsmul]; congr 1; ext d
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  exact ⟨fun ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨wordDist w x y, ⟨x, hx, y, hy, hxy, rfl⟩,
      (hdist x y).symm.trans hd⟩,
    fun ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, hd⟩ ↦ ⟨x, hx, y, hy, hxy, (hdist x y).trans hd⟩⟩
/-- General minimum normalized homogeneous distance bounds for the $\tau$-image of any subset
$C \subseteq \mathcal{H}_{a,b}(GR(p^r, m))^n$. -/
theorem minCodeDist_tauImage_normalized_bounds_of_set (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] (a b : GaloisRing h) {n : ℕ}
    (C : Set (Fin n → QuaternionRing (GaloisRing h) a b)) : (C.hammingMinDist : ℝ) ≤
        minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
          ((tauWordEquiv a b n) '' C) ∧
      minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
          ((tauWordEquiv a b n) '' C) ≤
        ((p : ℝ) ^ m / ((p : ℝ) ^ m - 1)) * 4 * (C.hammingMinDist : ℝ) := by
  have hΓ : 0 < galoisRingGamma p r m := galoisRingGamma_pos hh
  rw [minCodeDist_normalizedWeight hΓ]
  obtain ⟨hlow, hhigh⟩ := minCodeDist_tauImage_homogeneous_bounds_of_set hh a b C; constructor
  · calc
      (C.hammingMinDist : ℝ) =
          (galoisRingGamma p r m)⁻¹ * (galoisRingGamma p r m * (C.hammingMinDist : ℝ)) := by
        rw [inv_mul_cancel_left₀ hΓ.ne']
      _ ≤ (galoisRingGamma p r m)⁻¹ *
          minCodeDist (galoisRingHomogeneousWeight hh) ((tauWordEquiv a b n) '' C) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hΓ.le)
  · have hpm_gt : (1 : ℝ) < (p : ℝ) ^ m := by
      exact_mod_cast one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.m_pos.ne'
    have hpm_sub_ne : (p : ℝ) ^ m - 1 ≠ 0 := by linarith
    have hratio : (galoisRingGamma p r m)⁻¹ * (p : ℝ) ^ (m * (r - 1)) =
          (p : ℝ) ^ m / ((p : ℝ) ^ m - 1) := by
      rw [inv_mul_eq_div, div_eq_iff hΓ.ne', div_mul_eq_mul_div, eq_div_iff hpm_sub_ne,
        mul_comm ((p : ℝ) ^ m), galoisRingGamma_mul_pow_m hh.r_pos, mul_comm]
    calc
      (galoisRingGamma p r m)⁻¹ *
          minCodeDist (galoisRingHomogeneousWeight hh) ((tauWordEquiv a b n) '' C) ≤
        (galoisRingGamma p r m)⁻¹ * ((p : ℝ) ^ (m * (r - 1)) * 4 * (C.hammingMinDist : ℝ)) :=
        mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hΓ.le)
      _ = ((galoisRingGamma p r m)⁻¹ * (p : ℝ) ^ (m * (r - 1))) * 4 * (C.hammingMinDist : ℝ) := by
        ring
      _ = ((p : ℝ) ^ m / ((p : ℝ) ^ m - 1)) * 4 * (C.hammingMinDist : ℝ) := by rw [hratio]
/-- For any left $\mathcal{H}_{a,b}(GR(p^r, m))$-linear block code $B$ of length $n$ with minimum
Hamming distance $d$, the minimum homogeneous distance $\delta$ of $\tau(B)$ satisfies
$\Gamma d \le \delta \le p^{m(r-1)} 4 d$. -/
theorem minCodeDist_tauLeftImageCode_homogeneous_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] {a b : GaloisRing h} {n : ℕ}
    (B : LeftLinearBlockCode (QuaternionRing (GaloisRing h) a b) n) : galoisRingGamma p r m *
        ((B : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) ≤
      minCodeDist (galoisRingHomogeneousWeight hh)
        (tauLeftImageCode B : Set (Fin (4 * n) → GaloisRing h)) ∧
    minCodeDist (galoisRingHomogeneousWeight hh)
        (tauLeftImageCode B : Set (Fin (4 * n) → GaloisRing h)) ≤ (p : ℝ) ^ (m * (r - 1)) * 4 *
        ((B : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) := by
  rw [coe_tauLeftImageCode]; exact minCodeDist_tauImage_homogeneous_bounds_of_set hh a b
    (B : Set (Fin n → QuaternionRing (GaloisRing h) a b))
/-- For any left $\mathcal{H}_{a,b}(GR(p^r, m))$-linear block code $B$ of length $n$ with minimum
Hamming distance $d$, the minimum normalized homogeneous distance $\widetilde{\delta}$ of $\tau(B)$
satisfies $d \le \widetilde{\delta} \le \frac{p^m}{p^m - 1} 4 d$. -/
theorem minCodeDist_tauLeftImageCode_normalized_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] {a b : GaloisRing h} {n : ℕ}
    (B : LeftLinearBlockCode (QuaternionRing (GaloisRing h) a b) n) :
    ((B : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) ≤
      minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
        (tauLeftImageCode B : Set (Fin (4 * n) → GaloisRing h)) ∧
    minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
        (tauLeftImageCode B : Set (Fin (4 * n) → GaloisRing h)) ≤
      ((p : ℝ) ^ m / ((p : ℝ) ^ m - 1)) * 4 *
        ((B : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) := by
  rw [coe_tauLeftImageCode]; exact minCodeDist_tauImage_normalized_bounds_of_set hh a b
    (B : Set (Fin n → QuaternionRing (GaloisRing h) a b))
/-- For any right $\mathcal{H}_{a,b}(GR(p^r, m))$-linear block code $B'$ of length $n$ with minimum
Hamming distance $d$, the minimum homogeneous distance $\delta$ of $\tau(B')$ satisfies
$\Gamma d \le \delta \le p^{m(r-1)} 4 d$. -/
theorem minCodeDist_tauRightImageCode_homogeneous_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] {a b : GaloisRing h} {n : ℕ}
    (B' : RightLinearBlockCode (QuaternionRing (GaloisRing h) a b) n) : galoisRingGamma p r m *
        ((B' : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) ≤
      minCodeDist (galoisRingHomogeneousWeight hh)
        (tauRightImageCode B' : Set (Fin (4 * n) → GaloisRing h)) ∧
    minCodeDist (galoisRingHomogeneousWeight hh)
        (tauRightImageCode B' : Set (Fin (4 * n) → GaloisRing h)) ≤ (p : ℝ) ^ (m * (r - 1)) * 4 *
        ((B' : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) := by
  rw [coe_tauRightImageCode]; exact minCodeDist_tauImage_homogeneous_bounds_of_set hh a b
    (B' : Set (Fin n → QuaternionRing (GaloisRing h) a b))
/-- For any right $\mathcal{H}_{a,b}(GR(p^r, m))$-linear block code $B'$ of length $n$ with minimum
Hamming distance $d$, the minimum normalized homogeneous distance $\widetilde{\delta}$ of $\tau(B')$
satisfies $d \le \widetilde{\delta} \le \frac{p^m}{p^m - 1} 4 d$. -/
theorem minCodeDist_tauRightImageCode_normalized_bounds (hh : IsBasicIrreducible m h)
    [DecidableEq (GaloisRing h)] {a b : GaloisRing h} {n : ℕ}
    (B' : RightLinearBlockCode (QuaternionRing (GaloisRing h) a b) n) :
    ((B' : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) ≤
      minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
        (tauRightImageCode B' : Set (Fin (4 * n) → GaloisRing h)) ∧
    minCodeDist (normalizedWeight (galoisRingGamma p r m) (galoisRingHomogeneousWeight hh))
        (tauRightImageCode B' : Set (Fin (4 * n) → GaloisRing h)) ≤
      ((p : ℝ) ^ m / ((p : ℝ) ^ m - 1)) * 4 *
        ((B' : Set (Fin n → QuaternionRing (GaloisRing h) a b)).hammingMinDist : ℝ) := by
  rw [coe_tauRightImageCode]; exact minCodeDist_tauImage_normalized_bounds_of_set hh a b
    (B' : Set (Fin n → QuaternionRing (GaloisRing h) a b))
/-- A block code $C \subseteq GR(p^r, m)^{4n}$ is Type $\alpha$ if its minimum homogeneous distance
$\delta$ equals $p^{m(r-1)} d_C$. -/
def IsTypeAlphaImageCode (hh : IsBasicIrreducible m h) [DecidableEq (GaloisRing h)] {n : ℕ}
    (C : Set (Fin (4 * n) → GaloisRing h)) : Prop :=
  minCodeDist (galoisRingHomogeneousWeight hh) C = (p : ℝ) ^ (m * (r - 1)) * (C.hammingMinDist : ℝ)
omit [Fact (Nat.Prime p)] in
/-- Defining equation for `IsTypeAlphaImageCode`. -/
@[simp, grind =]
theorem isTypeAlphaImageCode_iff (hh : IsBasicIrreducible m h) [DecidableEq (GaloisRing h)]
    {n : ℕ} (C : Set (Fin (4 * n) → GaloisRing h)) : IsTypeAlphaImageCode hh C ↔
      minCodeDist (galoisRingHomogeneousWeight hh) C =
        (p : ℝ) ^ (m * (r - 1)) * (C.hammingMinDist : ℝ) := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- When $r = 1$, the Type $\alpha$ condition reduces to $\delta = d_C$. -/
theorem isTypeAlphaImageCode_iff_of_r_eq_one (hh : IsBasicIrreducible m h) (hr1 : r = 1)
    [DecidableEq (GaloisRing h)] {n : ℕ} (C : Set (Fin (4 * n) → GaloisRing h)) :
    IsTypeAlphaImageCode hh C ↔
      minCodeDist (galoisRingHomogeneousWeight hh) C = (C.hammingMinDist : ℝ) := by
  simp [IsTypeAlphaImageCode, hr1]
omit [Fact (Nat.Prime p)] in
/-- When $r = 1$ (so $GR(p, m) \cong \mathbb{F}_{p^m}$), the homogeneous weight coincides with the
Hamming weight and every code $C \subseteq GR(p, m)^{4n}$ is Type $\alpha$. -/
theorem isTypeAlphaImageCode_of_r_eq_one (hh : IsBasicIrreducible m h) (hr1 : r = 1)
    [DecidableEq (GaloisRing h)] {n : ℕ} (C : Set (Fin (4 * n) → GaloisRing h)) :
    IsTypeAlphaImageCode hh C := by
  rw [isTypeAlphaImageCode_iff_of_r_eq_one hh hr1]
  have hw : galoisRingHomogeneousWeight hh = hammingSymbolWeight := by
    funext x; rw [galoisRingHomogeneousWeight_r_eq_one hh hr1 x, hammingSymbolWeight_eq_ite]
    split_ifs <;> rfl
  rw [hw, minCodeDist_hammingSymbolWeight]
omit [Fact (Nat.Prime p)] in
/-- When $m = 1$ (so $GR(p^r, 1) \cong \mathbb{Z}_{p^r}$), the Type $\alpha$ condition reduces to
$\delta = p^{r-1} d_C$. -/
theorem isTypeAlphaImageCode_iff_of_m_eq_one (hh : IsBasicIrreducible 1 h)
    [DecidableEq (GaloisRing h)] {n : ℕ} (C : Set (Fin (4 * n) → GaloisRing h)) :
    IsTypeAlphaImageCode hh C ↔ minCodeDist (galoisRingHomogeneousWeight hh) C =
        (p : ℝ) ^ (r - 1) * (C.hammingMinDist : ℝ) := by simp [IsTypeAlphaImageCode]
/-- For codes over $\mathcal{H}(\mathbb{Z}_4)$ ($p = 2, r = 2, m = 1$), the Type $\alpha$ condition
reduces to $\delta = 2 d_{\tau(B)}$. -/
theorem isTypeAlphaImageCode_iff_zmod_four {h4 : Polynomial (ZMod (2 ^ 2))}
    (hh : IsBasicIrreducible 1 h4) [DecidableEq (GaloisRing h4)] {n : ℕ}
    (C : Set (Fin (4 * n) → GaloisRing h4)) : IsTypeAlphaImageCode hh C ↔
      minCodeDist (galoisRingHomogeneousWeight hh) C = 2 * (C.hammingMinDist : ℝ) := by
  rw [isTypeAlphaImageCode_iff_of_m_eq_one hh]; norm_num
end Proposition313AndTypeAlpha
/-! ### Shared helper for $2 \times 6$ $3$-quasi-cyclic generator matrices -/

section TwoBySixQuasiCyclic
/-- On $R^6$, the $3$-step cyclic shift evaluates at coordinate $j$ to $v_{(j + 3) \bmod 6}$. -/
theorem quasiCyclicShift_six_three_apply {R : Type*} (v : Fin 6 → R) (j : Fin 6) :
    quasiCyclicShift R 6 3 v j = v ⟨(j.1 + 3) % 6, by omega⟩ :=
  quasiCyclicShift_apply_of_le (by decide : 3 ≤ 6) v j
/-- If a $2 \times 6$ generator matrix $G$ has its two rows swapped by the $3$-step cyclic shift,
then `leftCodeOfGeneratorMatrix G` is $3$-quasi-cyclic. -/
theorem isQuasiCyclicCode_left_of_row_swap {R : Type*} [Ring R] (G : Matrix (Fin 2) (Fin 6) R)
    (h01 : (fun j : Fin 6 ↦ G 0 ⟨(j.1 + 3) % 6, by omega⟩) = G 1)
    (h10 : (fun j : Fin 6 ↦ G 1 ⟨(j.1 + 3) % 6, by omega⟩) = G 0) :
    IsQuasiCyclicCode 3 (leftCodeOfGeneratorMatrix G : Set (Fin 6 → R)) := by
  rw [isQuasiCyclicCode_iff]; intro c hc
  rw [SetLike.mem_coe, mem_leftCodeOfGeneratorMatrix] at hc ⊢
  rcases hc with ⟨u, rfl⟩; refine ⟨![u 1, u 0], ?_⟩
  funext j; rw [quasiCyclicShift_six_three_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [congrFun h01 j, congrFun h10 j, add_comm]
/-- If a $2 \times 6$ generator matrix $G$ has its two rows swapped by the $3$-step cyclic shift,
then `rightCodeOfGeneratorMatrix G` is $3$-quasi-cyclic. -/
theorem isQuasiCyclicCode_right_of_row_swap {R : Type*} [Ring R] (G : Matrix (Fin 2) (Fin 6) R)
    (h01 : (fun j : Fin 6 ↦ G 0 ⟨(j.1 + 3) % 6, by omega⟩) = G 1)
    (h10 : (fun j : Fin 6 ↦ G 1 ⟨(j.1 + 3) % 6, by omega⟩) = G 0) :
    IsQuasiCyclicCode 3 (rightCodeOfGeneratorMatrix G : Set (Fin 6 → R)) := by
  rw [isQuasiCyclicCode_iff]; intro c hc
  rw [SetLike.mem_coe, mem_rightCodeOfGeneratorMatrix] at hc ⊢
  rcases hc with ⟨u, rfl⟩; refine ⟨![u 1, u 0], ?_⟩
  funext j; rw [quasiCyclicShift_six_three_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [congrFun h01 j, congrFun h10 j, add_comm]
end TwoBySixQuasiCyclic
/-! ### Section 3.3, Example 1: Rate-$2/6$ $3$-quasi-cyclic MDS quaternion code over
$\mathcal{H}(\mathbb{F}_3)$ -/

section Example1
/-- The $2 \times 6$ generator matrix of Example 1 over $\mathcal{H}(\mathbb{F}_3)$:
$\begin{pmatrix} 1 & 1 & i & i & 1+i & 1+i \\ i & 1+i & 1+i & 1 & 1 & i \end{pmatrix}$. -/
def example1GeneratorMatrix : Matrix (Fin 2) (Fin 6) (HamiltonQuaternionRing (ZMod 3)) :=
  !![⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩;
     ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
/-- Symbolic basis-unit representation of `example1GeneratorMatrix`. -/
theorem example1GeneratorMatrix_eq : example1GeneratorMatrix =
      !![1, 1, quatI, quatI, 1 + quatI, 1 + quatI; quatI, 1 + quatI, 1 + quatI, 1, 1, quatI] := by
  rw [quatI_def]; decide
/-- The left $\mathcal{H}(\mathbb{F}_3)$-linear block code $B$ of Example 1. -/
def example1LeftCode : LeftLinearBlockCode (HamiltonQuaternionRing (ZMod 3)) 6 :=
  leftCodeOfGeneratorMatrix example1GeneratorMatrix
/-- The right $\mathcal{H}(\mathbb{F}_3)$-linear block code $B'$ of Example 1. -/
def example1RightCode : RightLinearBlockCode (HamiltonQuaternionRing (ZMod 3)) 6 :=
  rightCodeOfGeneratorMatrix example1GeneratorMatrix
/-- The rate of Example 1 is $2/6 = 1/3$. -/
theorem example1_codeRate : codeRate 2 6 = 1 / 3 := by rw [codeRate_def]; norm_num
/-- `example1LeftCode` is $3$-quasi-cyclic. -/
theorem example1LeftCode_isQuasiCyclic :
    IsQuasiCyclicCode 3 (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) :=
  isQuasiCyclicCode_left_of_row_swap example1GeneratorMatrix (by decide) (by decide)
/-- `example1RightCode` is $3$-quasi-cyclic. -/
theorem example1RightCode_isQuasiCyclic :
    IsQuasiCyclicCode 3 (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) :=
  isQuasiCyclicCode_right_of_row_swap example1GeneratorMatrix (by decide) (by decide)
private theorem example1_recover_all (x y : HamiltonQuaternionRing (ZMod 3)) :
    (-((x * example1GeneratorMatrix 0 0 + y * example1GeneratorMatrix 1 0) -
      (x * example1GeneratorMatrix 0 3 + y * example1GeneratorMatrix 1 3) * ⟨0, 1, 0, 0⟩) = x) ∧
    (-((x * example1GeneratorMatrix 0 3 + y * example1GeneratorMatrix 1 3) -
      (x * example1GeneratorMatrix 0 0 + y * example1GeneratorMatrix 1 0) * ⟨0, 1, 0, 0⟩) = y) ∧
    (-((example1GeneratorMatrix 0 0 * x + example1GeneratorMatrix 1 0 * y) -
      ⟨0, 1, 0, 0⟩ * (example1GeneratorMatrix 0 3 * x + example1GeneratorMatrix 1 3 * y)) = x) ∧
    (-((example1GeneratorMatrix 0 3 * x + example1GeneratorMatrix 1 3 * y) -
      ⟨0, 1, 0, 0⟩ * (example1GeneratorMatrix 0 0 * x + example1GeneratorMatrix 1 0 * y)) = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext <;> simp only [example1GeneratorMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    (ring_nf; simp [show (2 : ZMod 3) = -1 by rfl])
private theorem example1_left_recover0 (x y : HamiltonQuaternionRing (ZMod 3)) :
    (-((x * example1GeneratorMatrix 0 0 + y * example1GeneratorMatrix 1 0) -
      (x * example1GeneratorMatrix 0 3 + y * example1GeneratorMatrix 1 3) * ⟨0, 1, 0, 0⟩)) = x :=
  (example1_recover_all x y).1
private theorem example1_left_recover1 (x y : HamiltonQuaternionRing (ZMod 3)) :
    (-((x * example1GeneratorMatrix 0 3 + y * example1GeneratorMatrix 1 3) -
      (x * example1GeneratorMatrix 0 0 + y * example1GeneratorMatrix 1 0) * ⟨0, 1, 0, 0⟩)) = y :=
  (example1_recover_all x y).2.1
private theorem example1_right_recover0 (x y : HamiltonQuaternionRing (ZMod 3)) :
    (-((example1GeneratorMatrix 0 0 * x + example1GeneratorMatrix 1 0 * y) -
      ⟨0, 1, 0, 0⟩ * (example1GeneratorMatrix 0 3 * x + example1GeneratorMatrix 1 3 * y))) = x :=
  (example1_recover_all x y).2.2.1
private theorem example1_right_recover1 (x y : HamiltonQuaternionRing (ZMod 3)) :
    (-((example1GeneratorMatrix 0 3 * x + example1GeneratorMatrix 1 3 * y) -
      ⟨0, 1, 0, 0⟩ * (example1GeneratorMatrix 0 0 * x + example1GeneratorMatrix 1 0 * y))) = y :=
  (example1_recover_all x y).2.2.2
/-- The left row-combination encoding map of `example1GeneratorMatrix` is injective. -/
theorem example1_leftEncoding_injective : Function.Injective
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 3) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, u i * example1GeneratorMatrix i j) := by
  intro u v huv
  have h0 := congrFun huv 0; have h3 := congrFun huv 3; simp only [Fin.sum_univ_two] at h0 h3
  funext i; fin_cases i <;> dsimp
  · rw [← example1_left_recover0 (u 0) (u 1), ← example1_left_recover0 (v 0) (v 1), h0, h3]
  · rw [← example1_left_recover1 (u 0) (u 1), ← example1_left_recover1 (v 0) (v 1), h0, h3]
/-- The right row-combination encoding map of `example1GeneratorMatrix` is injective. -/
theorem example1_rightEncoding_injective : Function.Injective
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 3) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, example1GeneratorMatrix i j * u i) := by
  intro u v huv
  have h0 := congrFun huv 0; have h3 := congrFun huv 3; simp only [Fin.sum_univ_two] at h0 h3
  funext i; fin_cases i <;> dsimp
  · rw [← example1_right_recover0 (u 0) (u 1), ← example1_right_recover0 (v 0) (v 1), h0, h3]
  · rw [← example1_right_recover1 (u 0) (u 1), ← example1_right_recover1 (v 0) (v 1), h0, h3]
/-- `example1LeftCode` is a free left code of rank $2$ over $\mathcal{H}(\mathbb{F}_3)$. -/
theorem example1LeftCode_isFree : IsFreeLeftCodeOfRank example1LeftCode 2 :=
  ⟨example1GeneratorMatrix, rfl, example1_leftEncoding_injective⟩
/-- `example1RightCode` is a free right code of rank $2$ over $\mathcal{H}(\mathbb{F}_3)$. -/
theorem example1RightCode_isFree : IsFreeRightCodeOfRank example1RightCode 2 :=
  ⟨example1GeneratorMatrix, rfl, example1_rightEncoding_injective⟩
/-- `example1GeneratorMatrix` is a minimal left generator matrix for `example1LeftCode`. -/
theorem example1LeftCode_isLeftGeneratorMatrix :
    IsLeftGeneratorMatrix example1LeftCode example1GeneratorMatrix :=
  isLeftGeneratorMatrix_of_injective rfl example1_leftEncoding_injective
/-- `example1GeneratorMatrix` is a minimal right generator matrix for `example1RightCode`. -/
theorem example1RightCode_isRightGeneratorMatrix :
    IsRightGeneratorMatrix example1RightCode example1GeneratorMatrix :=
  isRightGeneratorMatrix_of_injective rfl example1_rightEncoding_injective
/-- `example1LeftCode` has $81^2 = 6561$ codewords. -/
theorem example1LeftCode_natCard : Nat.card example1LeftCode = 6561 := by
  rw [example1LeftCode, natCard_leftCode_of_injective example1_leftEncoding_injective,
    fintype_card_quaternionRing, ZMod.card]; norm_num
/-- `(example1LeftCode : Set _).ncard = 6561`. -/
theorem example1LeftCode_ncard :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).ncard = 6561 := by
  rw [← Nat.card_coe_set_eq]; exact example1LeftCode_natCard
/-- `example1RightCode` has $81^2 = 6561$ codewords. -/
theorem example1RightCode_natCard : Nat.card example1RightCode = 6561 := by
  rw [example1RightCode, natCard_rightCode_of_injective example1_rightEncoding_injective,
    fintype_card_quaternionRing, ZMod.card]; norm_num
/-- `(example1RightCode : Set _).ncard = 6561`. -/
theorem example1RightCode_ncard :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).ncard = 6561 := by
  rw [← Nat.card_coe_set_eq]; exact example1RightCode_natCard
private theorem example1_re_imI_zero_of_two_cols : ∀ p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
      ∀ t₁ t₂ : Fin 6, t₁ ≠ t₂ →
        (let g01 := example1GeneratorMatrix 0 t₁; let g11 := example1GeneratorMatrix 1 t₁
         let g02 := example1GeneratorMatrix 0 t₂; let g12 := example1GeneratorMatrix 1 t₂
         p.1.1 * g01.re - p.1.2 * g01.imI + (p.2.1 * g11.re - p.2.2 * g11.imI) = 0 ∧
         p.1.1 * g01.imI + p.1.2 * g01.re + (p.2.1 * g11.imI + p.2.2 * g11.re) = 0 ∧
         p.1.1 * g02.re - p.1.2 * g02.imI + (p.2.1 * g12.re - p.2.2 * g12.imI) = 0 ∧
         p.1.1 * g02.imI + p.1.2 * g02.re + (p.2.1 * g12.imI + p.2.2 * g12.re) = 0) →
        p = ((0, 0), (0, 0)) := by decide
private theorem example1_imJ_imK_zero_of_two_cols : ∀ p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
      ∀ t₁ t₂ : Fin 6, t₁ ≠ t₂ →
        (let g01 := example1GeneratorMatrix 0 t₁; let g11 := example1GeneratorMatrix 1 t₁
         let g02 := example1GeneratorMatrix 0 t₂; let g12 := example1GeneratorMatrix 1 t₂
         p.1.1 * g01.re + p.1.2 * g01.imI + (p.2.1 * g11.re + p.2.2 * g11.imI) = 0 ∧
         -p.1.1 * g01.imI + p.1.2 * g01.re + (-p.2.1 * g11.imI + p.2.2 * g11.re) = 0 ∧
         p.1.1 * g02.re + p.1.2 * g02.imI + (p.2.1 * g12.re + p.2.2 * g12.imI) = 0 ∧
         -p.1.1 * g02.imI + p.1.2 * g02.re + (-p.2.1 * g12.imI + p.2.2 * g12.re) = 0) →
        p = ((0, 0), (0, 0)) := by decide
private theorem example1_imJ_eq_zero (i : Fin 2) (t : Fin 6) :
    (example1GeneratorMatrix i t).imJ = 0 := by fin_cases i <;> fin_cases t <;> rfl
private theorem example1_imK_eq_zero (i : Fin 2) (t : Fin 6) :
    (example1GeneratorMatrix i t).imK = 0 := by fin_cases i <;> fin_cases t <;> rfl
private theorem u_eq_zero_of_slices {u : Fin 2 → HamiltonQuaternionRing (ZMod 3)}
    (hp1 : (((u 0).re, (u 0).imI), ((u 1).re, (u 1).imI)) = ((0, 0), (0, 0)))
    (hp2 : (((u 0).imJ, (u 0).imK), ((u 1).imJ, (u 1).imK)) = ((0, 0), (0, 0))) : u = 0 := by
  funext i; fin_cases i
  · ext
    · exact congrArg (·.1.1) hp1
    · exact congrArg (·.1.2) hp1
    · exact congrArg (·.1.1) hp2
    · exact congrArg (·.1.2) hp2
  · ext
    · exact congrArg (·.2.1) hp1
    · exact congrArg (·.2.2) hp1
    · exact congrArg (·.2.1) hp2
    · exact congrArg (·.2.2) hp2
/-- If a left codeword $u G \in B$ vanishes at two distinct coordinates $t_1 \ne t_2$, then
$u = 0$. -/
theorem example1_left_eq_zero_of_two_zero_coords
    {u : Fin 2 → HamiltonQuaternionRing (ZMod 3)} {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂)
    (ht₁ : ∑ i : Fin 2, u i * example1GeneratorMatrix i t₁ = 0)
    (ht₂ : ∑ i : Fin 2, u i * example1GeneratorMatrix i t₂ = 0) : u = 0 := by
  rw [Fin.sum_univ_two] at ht₁ ht₂
  have hre1 := congrArg QuaternionAlgebra.re ht₁; have himI1 := congrArg QuaternionAlgebra.imI ht₁
  have himJ1 := congrArg QuaternionAlgebra.imJ ht₁; have himK1 := congrArg QuaternionAlgebra.imK ht₁
  have hre2 := congrArg QuaternionAlgebra.re ht₂; have himI2 := congrArg QuaternionAlgebra.imI ht₂
  have himJ2 := congrArg QuaternionAlgebra.imJ ht₂; have himK2 := congrArg QuaternionAlgebra.imK ht₂
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, example1_imJ_eq_zero,
    example1_imK_eq_zero, mul_zero, add_zero, sub_zero, zero_mul, neg_one_mul,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero] at hre1 himI1 himJ1 himK1 hre2 himI2 himJ2 himK2
  exact u_eq_zero_of_slices (example1_re_imI_zero_of_two_cols _ t₁ t₂ hne
      ⟨by linear_combination hre1, by linear_combination himI1,
       by linear_combination hre2, by linear_combination himI2⟩)
    (example1_imJ_imK_zero_of_two_cols _ t₁ t₂ hne
      ⟨by linear_combination himJ1, by linear_combination himK1,
       by linear_combination himJ2, by linear_combination himK2⟩)
/-- If a right codeword $G u \in B'$ vanishes at two distinct coordinates $t_1 \ne t_2$, then
$u = 0$. -/
theorem example1_right_eq_zero_of_two_zero_coords
    {u : Fin 2 → HamiltonQuaternionRing (ZMod 3)} {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂)
    (ht₁ : ∑ i : Fin 2, example1GeneratorMatrix i t₁ * u i = 0)
    (ht₂ : ∑ i : Fin 2, example1GeneratorMatrix i t₂ * u i = 0) : u = 0 := by
  rw [Fin.sum_univ_two] at ht₁ ht₂
  have hre1 := congrArg QuaternionAlgebra.re ht₁; have himI1 := congrArg QuaternionAlgebra.imI ht₁
  have himJ1 := congrArg QuaternionAlgebra.imJ ht₁; have himK1 := congrArg QuaternionAlgebra.imK ht₁
  have hre2 := congrArg QuaternionAlgebra.re ht₂; have himI2 := congrArg QuaternionAlgebra.imI ht₂
  have himJ2 := congrArg QuaternionAlgebra.imJ ht₂; have himK2 := congrArg QuaternionAlgebra.imK ht₂
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, example1_imJ_eq_zero,
    example1_imK_eq_zero, mul_zero, add_zero, sub_zero, zero_mul, neg_one_mul,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero] at hre1 himI1 himJ1 himK1 hre2 himI2 himJ2 himK2
  exact u_eq_zero_of_slices (example1_re_imI_zero_of_two_cols _ t₁ t₂ hne
      ⟨by linear_combination hre1, by linear_combination himI1,
       by linear_combination hre2, by linear_combination himI2⟩)
    (example1_re_imI_zero_of_two_cols _ t₁ t₂ hne
      ⟨by linear_combination himJ1, by linear_combination himK1,
       by linear_combination himJ2, by linear_combination himK2⟩)
private theorem five_le_hammingNorm_of_no_two_zeros {R : Type*} [Zero R] [DecidableEq R]
    {c : Fin 6 → R} (h : ∀ t₁ t₂ : Fin 6, t₁ ≠ t₂ → ¬ (c t₁ = 0 ∧ c t₂ = 0)) :
    5 ≤ hammingNorm c := by
  have hcompl : (Finset.univ.filter (fun t : Fin 6 ↦ c t = 0)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro t₁ t₂ ht₁ ht₂; by_contra hne
    exact h t₁ t₂ hne ⟨(Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
    (fun t : Fin 6 ↦ c t ≠ 0)
  simp only [hammingNorm, not_ne_iff, Finset.card_fin] at hadd ⊢; omega
/-- Every nonzero codeword of `example1LeftCode` has Hamming weight at least $5$. -/
theorem five_le_hammingNorm_of_mem_example1LeftCode
    {c : Fin 6 → HamiltonQuaternionRing (ZMod 3)} (hc : c ∈ example1LeftCode) (hne : c ≠ 0) :
    5 ≤ hammingNorm c := by
  rw [example1LeftCode, mem_leftCodeOfGeneratorMatrix] at hc; rcases hc with ⟨u, rfl⟩
  refine five_le_hammingNorm_of_no_two_zeros fun t₁ t₂ ht ⟨h1, h2⟩ ↦ hne ?_
  have hu0 := example1_left_eq_zero_of_two_zero_coords ht h1 h2; funext j; simp [hu0]
/-- Every nonzero codeword of `example1RightCode` has Hamming weight at least $5$. -/
theorem five_le_hammingNorm_of_mem_example1RightCode
    {c : Fin 6 → HamiltonQuaternionRing (ZMod 3)} (hc : c ∈ example1RightCode) (hne : c ≠ 0) :
    5 ≤ hammingNorm c := by
  rw [example1RightCode, mem_rightCodeOfGeneratorMatrix] at hc; rcases hc with ⟨u, rfl⟩
  refine five_le_hammingNorm_of_no_two_zeros fun t₁ t₂ ht ⟨h1, h2⟩ ↦ hne ?_
  have hu0 := example1_right_eq_zero_of_two_zero_coords ht h1 h2; funext j; simp [hu0]
/-- Explicit weight-$5$ codeword of both `example1LeftCode` and `example1RightCode` generated by
$u = (1, -i)$. -/
def example1WeightFiveWord : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
  fun j ↦ example1GeneratorMatrix 0 j + ⟨0, 2, 0, 0⟩ * example1GeneratorMatrix 1 j
theorem example1WeightFiveWord_mem_left : example1WeightFiveWord ∈ example1LeftCode := by
  rw [example1LeftCode, mem_leftCodeOfGeneratorMatrix]
  exact ⟨![1, ⟨0, 2, 0, 0⟩], by funext j; simp [example1WeightFiveWord, Fin.sum_univ_two]⟩
theorem example1WeightFiveWord_mem_right : example1WeightFiveWord ∈ example1RightCode := by
  rw [example1RightCode, mem_rightCodeOfGeneratorMatrix]; exact ⟨![1, ⟨0, 2, 0, 0⟩], by decide⟩
theorem hammingNorm_example1WeightFiveWord : hammingNorm example1WeightFiveWord = 5 := by decide
/-- `example1LeftCode` has minimum Hamming distance $d = 5$. -/
theorem example1LeftCode_hammingMinDist :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).hammingMinDist = 5 :=
  hammingMinDist_eq_of_sub_mem example1LeftCode.zero_mem
    (fun _ hx _ hy ↦ example1LeftCode.sub_mem hx hy)
    (fun _ hc hne ↦ five_le_hammingNorm_of_mem_example1LeftCode hc hne)
    example1WeightFiveWord_mem_left (by decide) hammingNorm_example1WeightFiveWord
/-- `example1RightCode` has minimum Hamming distance $d = 5$. -/
theorem example1RightCode_hammingMinDist :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).hammingMinDist = 5 :=
  hammingMinDist_eq_of_sub_mem example1RightCode.zero_mem
    (fun _ hx _ hy ↦ example1RightCode.sub_mem hx hy)
    (fun _ hc hne ↦ five_le_hammingNorm_of_mem_example1RightCode hc hne)
    example1WeightFiveWord_mem_right (by decide) hammingNorm_example1WeightFiveWord
/-- `example1LeftCode` meets the Singleton bound with equality (and is therefore MDS). -/
theorem example1LeftCode_singleton_bound_eq :
    ((example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).hammingMinDist : ℝ) =
      6 - Real.logb (Fintype.card (HamiltonQuaternionRing (ZMod 3)) : ℝ)
        ((example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).ncard : ℝ) + 1 := by
  rw [example1LeftCode_hammingMinDist, example1LeftCode_ncard, fintype_card_quaternionRing,
    ZMod.card]
  push_cast
  have hpow : (6561 : ℝ) = (81 : ℝ) ^ (2 : ℕ) := by norm_num
  have hgt : (1 : ℝ) < 81 := by norm_num
  rw [hpow, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hgt).ne']; norm_num
/-- `example1RightCode` meets the Singleton bound with equality (and is therefore MDS). -/
theorem example1RightCode_singleton_bound_eq :
    ((example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).hammingMinDist : ℝ) =
      6 - Real.logb (Fintype.card (HamiltonQuaternionRing (ZMod 3)) : ℝ)
        ((example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).ncard : ℝ) + 1 := by
  rw [example1RightCode_hammingMinDist, example1RightCode_ncard, fintype_card_quaternionRing,
    ZMod.card]
  push_cast
  have hpow : (6561 : ℝ) = (81 : ℝ) ^ (2 : ℕ) := by norm_num
  have hgt : (1 : ℝ) < 81 := by norm_num
  rw [hpow, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hgt).ne']; norm_num
private def example1Row1Inv : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
  ![⟨0, 2, 0, 0⟩, ⟨2, 1, 0, 0⟩, ⟨2, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩]
private theorem example1_mul_row1Inv : ∀ (x : HamiltonQuaternionRing (ZMod 3)) (t : Fin 6),
      x * example1Row1Inv t * example1GeneratorMatrix 1 t = x ∧
        x * example1GeneratorMatrix 1 t * example1Row1Inv t = x := by decide
private theorem not_hammingNorm_eq_five_of_forall_ne_zero
    {c : Fin 6 → HamiltonQuaternionRing (ZMod 3)} (hwt : hammingNorm c = 5) :
    ∃ t : Fin 6, c t = 0 := by
  by_contra hall; push Not at hall
  have h6 : hammingNorm c = 6 := by
    rw [hammingNorm, Finset.filter_true_of_mem (fun t _ ↦ hall t), Finset.card_fin]
  omega
private theorem mem_example1LeftCode_two_iff {c : Fin 6 → HamiltonQuaternionRing (ZMod 3)} :
    c ∈ example1LeftCode ↔ ∃ u₀ u₁ : HamiltonQuaternionRing (ZMod 3),
        c = fun j ↦ u₀ * example1GeneratorMatrix 0 j + u₁ * example1GeneratorMatrix 1 j := by
  rw [example1LeftCode, mem_leftCodeOfGeneratorMatrix]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, u 1, by rw [hu]; funext j; exact Fin.sum_univ_two _⟩,
    fun ⟨u₀, u₁, hu⟩ ↦ ⟨![u₀, u₁], by rw [hu]; funext j; simp [Fin.sum_univ_two]⟩⟩
private theorem example1_two_zero_coords_imp_zero
    {u₀ u₁ : HamiltonQuaternionRing (ZMod 3)} {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂)
    (ht₁ : u₀ * example1GeneratorMatrix 0 t₁ + u₁ * example1GeneratorMatrix 1 t₁ = 0)
    (ht₂ : u₀ * example1GeneratorMatrix 0 t₂ + u₁ * example1GeneratorMatrix 1 t₂ = 0) :
    u₀ = 0 ∧ u₁ = 0 := by
  have hu := example1_left_eq_zero_of_two_zero_coords (u := ![u₀, u₁]) hne
    (by simpa [Fin.sum_univ_two] using ht₁) (by simpa [Fin.sum_univ_two] using ht₂)
  exact ⟨congrFun hu 0, congrFun hu 1⟩
/-- Bijection between weight-$5$ codewords of `example1LeftCode` and
$\mathrm{Fin}\, 6 \times \{u_0 \in \mathcal{H}(\mathbb{F}_3) \mid u_0 \ne 0\}$. -/
private noncomputable def example1WeightFiveEquiv :
    (Fin 6 × {u₀ : HamiltonQuaternionRing (ZMod 3) // u₀ ≠ 0}) ≃
      {c : Fin 6 → HamiltonQuaternionRing (ZMod 3) //
        c ∈ (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) ∧
          hammingNorm c = 5} where
  toFun p :=
    let t := p.1; let u₀ := p.2.1
    let u₁ := -(u₀ * example1GeneratorMatrix 0 t * example1Row1Inv t)
    let c : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
      fun j ↦ u₀ * example1GeneratorMatrix 0 j + u₁ * example1GeneratorMatrix 1 j
    have hc_mem : c ∈ example1LeftCode := mem_example1LeftCode_two_iff.mpr ⟨u₀, u₁, rfl⟩
    ⟨c, hc_mem, by
      have hct : c t = 0 := by
        dsimp [c, u₁]
        rw [neg_mul, (example1_mul_row1Inv (u₀ * example1GeneratorMatrix 0 t) t).1, add_neg_cancel]
      have hc_ne : c ≠ 0 := fun hc0 ↦ p.2.2 <| by
        have h0 := congrFun hc0 0; have h3 := congrFun hc0 3; dsimp [c] at h0 h3; change u₀ = 0
        rw [← example1_left_recover0 u₀ u₁, h0, h3, zero_mul, sub_zero, neg_zero]
      have hle5 := five_le_hammingNorm_of_mem_example1LeftCode hc_mem hc_ne
      have hlt6 : hammingNorm c < 6 := by
        rw [hammingNorm]
        have hnot : t ∉ Finset.univ.filter (fun j : Fin 6 ↦ c j ≠ 0) := by simp [hct]
        exact Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr fun h ↦ hnot (by rw [h]; exact Finset.mem_univ t))
      omega⟩
  invFun c := by
    classical
    have hex := not_hammingNorm_eq_five_of_forall_ne_zero c.2.2
    let t := Classical.choose hex
    let u₀ := -((c.1 0 - c.1 3 * ⟨0, 1, 0, 0⟩))
    have hu₀_ne : u₀ ≠ 0 := by
      obtain ⟨v₀, v₁, hv⟩ := mem_example1LeftCode_two_iff.mp c.2.1
      have hu0_eq : u₀ = v₀ := by
        dsimp [u₀]; rw [hv]; exact example1_left_recover0 v₀ v₁
      intro hu₀0
      have hct : c.1 t = 0 := Classical.choose_spec hex
      rw [hv] at hct; dsimp at hct; rw [← hu0_eq, hu₀0, zero_mul, zero_add] at hct
      have hv10 : v₁ = 0 := by
        simpa [(example1_mul_row1Inv v₁ t).2] using congrArg (· * example1Row1Inv t) hct
      have hc0 : c.1 = 0 := by rw [hv]; funext j; simp [← hu0_eq, hu₀0, hv10]
      have : hammingNorm c.1 = 0 := by simp [hc0]
      omega
    exact (t, ⟨u₀, hu₀_ne⟩)
  left_inv p := by
    classical
    rcases p with ⟨t, ⟨u₀, hu₀⟩⟩
    let u₁ := -(u₀ * example1GeneratorMatrix 0 t * example1Row1Inv t)
    let c : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
      fun j ↦ u₀ * example1GeneratorMatrix 0 j + u₁ * example1GeneratorMatrix 1 j
    have hct : c t = 0 := by
      dsimp [c, u₁]
      rw [neg_mul, (example1_mul_row1Inv (u₀ * example1GeneratorMatrix 0 t) t).1, add_neg_cancel]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp; by_contra hne
      exact hu₀ (example1_two_zero_coords_imp_zero hne
        (Classical.choose_spec (p := fun s : Fin 6 ↦ c s = 0) ⟨t, hct⟩) hct).1
    · exact example1_left_recover0 u₀ u₁
  right_inv c := by
    classical
    rcases c with ⟨c, hc_mem, hwt⟩; obtain ⟨u₀, u₁, rfl⟩ := mem_example1LeftCode_two_iff.mp hc_mem
    apply Subtype.ext; funext j; dsimp
    let hex := not_hammingNorm_eq_five_of_forall_ne_zero hwt
    let t := Classical.choose hex
    have hct : u₀ * example1GeneratorMatrix 0 t + u₁ * example1GeneratorMatrix 1 t = 0 :=
      Classical.choose_spec hex
    have hu0 := example1_left_recover0 u₀ u₁
    have hu1 : -(u₀ * example1GeneratorMatrix 0 t * example1Row1Inv t) = u₁ := by
      have h1 := eq_neg_of_add_eq_zero_right hct
      simpa [neg_mul, (example1_mul_row1Inv u₁ t).2] using
        (congrArg (· * example1Row1Inv t) h1).symm
    rw [hu0, hu1]
/-- Number of codewords of Hamming weight $0$ in `example1LeftCode` is $1$. -/
theorem example1LeftCode_weightDistribution_zero :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero example1LeftCode.zero_mem
/-- Number of codewords of Hamming weight $w \in \{1, 2, 3, 4\}$ in `example1LeftCode` is $0$. -/
theorem example1LeftCode_weightDistribution_eq_zero_of_lt_five {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution w =
      0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨c, hc, hwt⟩ ↦ ?_⟩
  have hne : c ≠ 0 := by rintro rfl; simp at hwt; omega
  have h5 := five_le_hammingNorm_of_mem_example1LeftCode hc hne; omega
/-- Number of codewords of Hamming weight $5$ in `example1LeftCode` is $6 \times 80 = 480$. -/
theorem example1LeftCode_weightDistribution_five :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 5 =
      480 := by
  rw [Set.weightDistribution_def, ← Nat.card_congr example1WeightFiveEquiv, Nat.card_prod,
    Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, fintype_card_quaternionRing, ZMod.card]; norm_num
/-- Number of codewords of Hamming weight $6$ in `example1LeftCode` is $6080$. -/
theorem example1LeftCode_weightDistribution_six :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 6 =
      6080 := by
  have hsum := Set.sum_weightDistribution
    (Set.toFinite (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))))
  rw [Fintype.card_fin, Nat.card_coe_set_eq, example1LeftCode_ncard] at hsum
  iterate 7 rw [Finset.sum_range_succ] at hsum
  rw [Finset.sum_range_zero, zero_add, example1LeftCode_weightDistribution_zero,
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_five] at hsum; omega
/-- The homogeneous Hamming weight enumerator of `example1LeftCode` is
$W(X, Y) = X^6 + 480 X Y^5 + 6080 Y^6$. -/
theorem example1LeftCode_weightEnumerator :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightEnumerator =
      X 0 ^ 6 + 480 * X 0 * X 1 ^ 5 + 6080 * X 1 ^ 6 := by
  rw [Set.weightEnumerator_def, Fintype.card_fin]; iterate 7 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add, example1LeftCode_weightDistribution_zero,
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1LeftCode_weightDistribution_five, example1LeftCode_weightDistribution_six]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, map_zero, map_one, map_ofNat,
    zero_mul, add_zero, one_mul, pow_zero, pow_one, mul_one]; ring
private theorem example1_row1Inv_mul : ∀ (x : HamiltonQuaternionRing (ZMod 3)) (t : Fin 6),
      example1Row1Inv t * (example1GeneratorMatrix 1 t * x) = x ∧
        example1GeneratorMatrix 1 t * (example1Row1Inv t * x) = x := by decide
private theorem mem_example1RightCode_two_iff {c : Fin 6 → HamiltonQuaternionRing (ZMod 3)} :
    c ∈ example1RightCode ↔ ∃ u₀ u₁ : HamiltonQuaternionRing (ZMod 3),
        c = fun j ↦ example1GeneratorMatrix 0 j * u₀ + example1GeneratorMatrix 1 j * u₁ := by
  rw [example1RightCode, mem_rightCodeOfGeneratorMatrix]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, u 1, by rw [hu]; funext j; exact Fin.sum_univ_two _⟩,
    fun ⟨u₀, u₁, hu⟩ ↦ ⟨![u₀, u₁], by rw [hu]; funext j; simp [Fin.sum_univ_two]⟩⟩
private theorem example1_right_two_zero_coords_imp_zero
    {u₀ u₁ : HamiltonQuaternionRing (ZMod 3)} {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂)
    (ht₁ : example1GeneratorMatrix 0 t₁ * u₀ + example1GeneratorMatrix 1 t₁ * u₁ = 0)
    (ht₂ : example1GeneratorMatrix 0 t₂ * u₀ + example1GeneratorMatrix 1 t₂ * u₁ = 0) :
    u₀ = 0 ∧ u₁ = 0 := by
  have hu := example1_right_eq_zero_of_two_zero_coords (u := ![u₀, u₁]) hne
    (by simpa [Fin.sum_univ_two] using ht₁) (by simpa [Fin.sum_univ_two] using ht₂)
  exact ⟨congrFun hu 0, congrFun hu 1⟩
private noncomputable def example1RightWeightFiveEquiv :
    (Fin 6 × {u₀ : HamiltonQuaternionRing (ZMod 3) // u₀ ≠ 0}) ≃
      {c : Fin 6 → HamiltonQuaternionRing (ZMod 3) //
        c ∈ (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) ∧
          hammingNorm c = 5} where
  toFun p :=
    let t := p.1; let u₀ := p.2.1
    let u₁ := -(example1Row1Inv t * (example1GeneratorMatrix 0 t * u₀))
    let c : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
      fun j ↦ example1GeneratorMatrix 0 j * u₀ + example1GeneratorMatrix 1 j * u₁
    have hc_mem : c ∈ example1RightCode := mem_example1RightCode_two_iff.mpr ⟨u₀, u₁, rfl⟩
    ⟨c, hc_mem, by
      have hct : c t = 0 := by
        dsimp [c, u₁]
        rw [mul_neg, (example1_row1Inv_mul (example1GeneratorMatrix 0 t * u₀) t).2,
          add_neg_cancel]
      have hc_ne : c ≠ 0 := fun hc0 ↦ p.2.2 <| by
        have h0 := congrFun hc0 0; have h3 := congrFun hc0 3; dsimp [c] at h0 h3; change u₀ = 0
        rw [← example1_right_recover0 u₀ u₁, h0, h3, mul_zero, sub_zero, neg_zero]
      have hle5 := five_le_hammingNorm_of_mem_example1RightCode hc_mem hc_ne
      have hlt6 : hammingNorm c < 6 := by
        rw [hammingNorm]
        have hnot : t ∉ Finset.univ.filter (fun j : Fin 6 ↦ c j ≠ 0) := by simp [hct]
        exact Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr fun h ↦ hnot (by rw [h]; exact Finset.mem_univ t))
      omega⟩
  invFun c := by
    classical
    have hex := not_hammingNorm_eq_five_of_forall_ne_zero c.2.2
    let t := Classical.choose hex
    let u₀ := -(c.1 0 - ⟨0, 1, 0, 0⟩ * c.1 3)
    have hu₀_ne : u₀ ≠ 0 := by
      obtain ⟨v₀, v₁, hv⟩ := mem_example1RightCode_two_iff.mp c.2.1
      have hu0_eq : u₀ = v₀ := by
        dsimp [u₀]; rw [hv]; exact example1_right_recover0 v₀ v₁
      intro hu₀0
      have hct : c.1 t = 0 := Classical.choose_spec hex
      rw [hv] at hct; dsimp at hct; rw [← hu0_eq, hu₀0, mul_zero, zero_add] at hct
      have hv10 : v₁ = 0 := by
        simpa [(example1_row1Inv_mul v₁ t).1] using congrArg (example1Row1Inv t * ·) hct
      have hc0 : c.1 = 0 := by rw [hv]; funext j; simp [← hu0_eq, hu₀0, hv10]
      have : hammingNorm c.1 = 0 := by simp [hc0]
      omega
    exact (t, ⟨u₀, hu₀_ne⟩)
  left_inv p := by
    classical
    rcases p with ⟨t, ⟨u₀, hu₀⟩⟩
    let u₁ := -(example1Row1Inv t * (example1GeneratorMatrix 0 t * u₀))
    let c : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
      fun j ↦ example1GeneratorMatrix 0 j * u₀ + example1GeneratorMatrix 1 j * u₁
    have hct : c t = 0 := by
      dsimp [c, u₁]
      rw [mul_neg, (example1_row1Inv_mul (example1GeneratorMatrix 0 t * u₀) t).2, add_neg_cancel]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp; by_contra hne
      exact hu₀ (example1_right_two_zero_coords_imp_zero hne
        (Classical.choose_spec (p := fun s : Fin 6 ↦ c s = 0) ⟨t, hct⟩) hct).1
    · exact example1_right_recover0 u₀ u₁
  right_inv c := by
    classical
    rcases c with ⟨c, hc_mem, hwt⟩
    obtain ⟨u₀, u₁, rfl⟩ := mem_example1RightCode_two_iff.mp hc_mem
    apply Subtype.ext; funext j; dsimp
    let hex := not_hammingNorm_eq_five_of_forall_ne_zero hwt
    let t := Classical.choose hex
    have hct : example1GeneratorMatrix 0 t * u₀ + example1GeneratorMatrix 1 t * u₁ = 0 :=
      Classical.choose_spec hex
    have hu0 := example1_right_recover0 u₀ u₁
    have hu1 : -(example1Row1Inv t * (example1GeneratorMatrix 0 t * u₀)) = u₁ := by
      have h1 := eq_neg_of_add_eq_zero_right hct
      simpa [mul_neg, (example1_row1Inv_mul u₁ t).1] using
        (congrArg (example1Row1Inv t * ·) h1).symm
    rw [hu0, hu1]
/-- Number of codewords of Hamming weight $0$ in `example1RightCode` is $1$. -/
theorem example1RightCode_weightDistribution_zero :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero example1RightCode.zero_mem
/-- Number of codewords of Hamming weight $w \in \{1, 2, 3, 4\}$ in `example1RightCode` is $0$. -/
theorem example1RightCode_weightDistribution_eq_zero_of_lt_five {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤
    4) :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution w =
      0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨c, hc, hwt⟩ ↦ ?_⟩
  have hne : c ≠ 0 := by rintro rfl; simp at hwt; omega
  have h5 := five_le_hammingNorm_of_mem_example1RightCode hc hne; omega
/-- Number of codewords of Hamming weight $5$ in `example1RightCode` is $6 \times 80 = 480$. -/
theorem example1RightCode_weightDistribution_five :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 5 =
      480 := by
  rw [Set.weightDistribution_def, ← Nat.card_congr example1RightWeightFiveEquiv, Nat.card_prod,
    Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, fintype_card_quaternionRing, ZMod.card]; norm_num
/-- Number of codewords of Hamming weight $6$ in `example1RightCode` is $6080$. -/
theorem example1RightCode_weightDistribution_six :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightDistribution 6 =
      6080 := by
  have hsum := Set.sum_weightDistribution
    (Set.toFinite (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))))
  rw [Fintype.card_fin, Nat.card_coe_set_eq, example1RightCode_ncard] at hsum
  iterate 7 rw [Finset.sum_range_succ] at hsum
  rw [Finset.sum_range_zero, zero_add, example1RightCode_weightDistribution_zero,
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_five] at hsum; omega
/-- The homogeneous Hamming weight enumerator of `example1RightCode` is
$W(X, Y) = X^6 + 480 X Y^5 + 6080 Y^6$. -/
theorem example1RightCode_weightEnumerator :
    (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))).weightEnumerator =
      X 0 ^ 6 + 480 * X 0 * X 1 ^ 5 + 6080 * X 1 ^ 6 := by
  rw [Set.weightEnumerator_def, Fintype.card_fin]; iterate 7 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add, example1RightCode_weightDistribution_zero,
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_eq_zero_of_lt_five (by decide) (by decide),
    example1RightCode_weightDistribution_five, example1RightCode_weightDistribution_six]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, map_zero, map_one, map_ofNat,
    zero_mul, add_zero, one_mul, pow_zero, pow_one, mul_one]; ring
/-- The normalized homogeneous weight on $\mathcal{H}(\mathbb{F}_3)$, taking value $0$ at $0$,
$15/16$ on units ($N(x) \ne 0$), and $9/8$ on nonzero zero divisors ($x \ne 0$, $N(x) = 0$). -/
noncomputable def f3QuaternionNormalizedWeight (x : HamiltonQuaternionRing (ZMod 3)) : ℝ :=
  if x = 0 then 0 else if x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 then 9 / 8 else 15 / 16
private def f3QuatNormSq (x : HamiltonQuaternionRing (ZMod 3)) : ZMod 3 :=
  x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2
private theorem f3QuatNormSq_mul (x y : HamiltonQuaternionRing (ZMod 3)) :
    f3QuatNormSq (x * y) = f3QuatNormSq x * f3QuatNormSq y := by
  simp only [f3QuatNormSq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring
private theorem isUnit_iff_f3QuatNormSq_ne_zero (x : HamiltonQuaternionRing (ZMod 3)) :
    IsUnit x ↔ f3QuatNormSq x ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ hn ↦ ?_, fun hn ↦ ?_⟩
  · have h1 : f3QuatNormSq (1 : HamiltonQuaternionRing (ZMod 3)) = 1 := by decide
    have hmul : f3QuatNormSq ((u : HamiltonQuaternionRing (ZMod 3)) * ↑u⁻¹) = 1 := by
      rw [Units.mul_inv, h1]
    rw [f3QuatNormSq_mul, hu, hn, zero_mul] at hmul
    exact one_ne_zero hmul.symm
  · let invN : ZMod 3 := (f3QuatNormSq x)⁻¹
    have hmul : invN * f3QuatNormSq x = 1 := inv_mul_cancel₀ hn
    let y : HamiltonQuaternionRing (ZMod 3) :=
      ⟨invN * x.re, -(invN * x.imI), -(invN * x.imJ), -(invN * x.imK)⟩
    have hy1 : x * y = 1 := by
      ext <;> dsimp [y]
      · dsimp [f3QuatNormSq] at hmul; linear_combination hmul
      · ring
      · ring
      · ring
    have hy2 : y * x = 1 := by
      ext <;> dsimp [y]
      · dsimp [f3QuatNormSq] at hmul; linear_combination hmul
      · ring
      · ring
      · ring
    exact ⟨⟨x, y, hy1, hy2⟩, rfl⟩
/-- `f3QuaternionNormalizedWeight` coincides with `oddFieldQuaternionHomogeneousWeight 1` over
$\mathbb{F}_3$. -/
theorem f3QuaternionNormalizedWeight_eq_oddFieldQuaternionHomogeneousWeight :
    f3QuaternionNormalizedWeight = oddFieldQuaternionHomogeneousWeight (F := ZMod 3)
      (a := (-1 : ZMod 3)) (b := (-1 : ZMod 3)) 1 := by
  funext x
  by_cases hx0 : x = 0
  · subst hx0; simp [f3QuaternionNormalizedWeight]
  · by_cases hnorm : f3QuatNormSq x = 0
    · have hnu : ¬ IsUnit x := by rw [isUnit_iff_f3QuatNormSq_ne_zero]; exact not_not.mpr hnorm
      rw [oddFieldQuaternionHomogeneousWeight_of_not_isUnit 1 hx0 hnu, Nat.card_zmod]
      dsimp [f3QuaternionNormalizedWeight]; dsimp [f3QuatNormSq] at hnorm
      simp [hx0, hnorm]; norm_num
    · have hu : IsUnit x := (isUnit_iff_f3QuatNormSq_ne_zero x).mpr hnorm
      rw [oddFieldQuaternionHomogeneousWeight_of_isUnit 1 hx0 hu, Nat.card_zmod]
      dsimp [f3QuaternionNormalizedWeight]; dsimp [f3QuatNormSq] at hnorm
      simp [hx0, hnorm]; norm_num
/-- `f3QuaternionNormalizedWeight` is a two-sided homogeneous weight on $\mathcal{H}(\mathbb{F}_3)$
with average value $1$. -/
theorem isHomogeneousWeight_f3QuaternionNormalizedWeight :
    IsHomogeneousWeight f3QuaternionNormalizedWeight 1 := by
  rw [f3QuaternionNormalizedWeight_eq_oddFieldQuaternionHomogeneousWeight]
  exact isHomogeneousWeight_oddFieldQuaternionHomogeneousWeight (F := ZMod 3)
    (by decide) (-1 : (ZMod 3)ˣ) (-1 : (ZMod 3)ˣ) zero_le_one
theorem f3QuaternionNormalizedWeight_ge_hamming (x : HamiltonQuaternionRing (ZMod 3)) :
    (15 / 16 : ℝ) * hammingSymbolWeight x ≤ f3QuaternionNormalizedWeight x := by
  rw [hammingSymbolWeight_eq_ite]; dsimp [f3QuaternionNormalizedWeight]; split_ifs <;> linarith
private theorem wordWeight_f3_example1WeightFiveWord :
    wordWeight f3QuaternionNormalizedWeight example1WeightFiveWord = (15 / 16 : ℝ) * (5 : ℕ) := by
  have hno : ∀ j : Fin 6, example1WeightFiveWord j ≠ 0 →
      (example1WeightFiveWord j).re ^ 2 + (example1WeightFiveWord j).imI ^ 2 +
      (example1WeightFiveWord j).imJ ^ 2 + (example1WeightFiveWord j).imK ^ 2 ≠ 0 := by decide
  have heq : wordWeight f3QuaternionNormalizedWeight example1WeightFiveWord =
      (15 / 16 : ℝ) * (hammingNorm example1WeightFiveWord : ℝ) := by
    rw [wordWeight_def, hammingNorm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hno j; dsimp [f3QuaternionNormalizedWeight]; split_ifs <;> simp_all
  rw [heq, hammingNorm_example1WeightFiveWord]
/-- The minimum normalized homogeneous distance of `example1LeftCode` is $75/16$. -/
theorem example1LeftCode_minCodeDist_normalized : minCodeDist f3QuaternionNormalizedWeight
      (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) = 75 / 16 := by
  rw [minCodeDist_eq_minCodeWeight_leftLinear,
    minCodeWeight_eq_of_ge_hamming (by norm_num) f3QuaternionNormalizedWeight_ge_hamming
      (fun _ hc hne ↦ five_le_hammingNorm_of_mem_example1LeftCode hc hne)
      example1WeightFiveWord_mem_left (by decide) wordWeight_f3_example1WeightFiveWord]
  norm_num
/-- The minimum normalized homogeneous distance of `example1RightCode` is $75/16$. -/
theorem example1RightCode_minCodeDist_normalized : minCodeDist f3QuaternionNormalizedWeight
      (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) = 75 / 16 := by
  rw [minCodeDist_eq_minCodeWeight_rightLinear,
    minCodeWeight_eq_of_ge_hamming (by norm_num) f3QuaternionNormalizedWeight_ge_hamming
      (fun _ hc hne ↦ five_le_hammingNorm_of_mem_example1RightCode hc hne)
      example1WeightFiveWord_mem_right (by decide) wordWeight_f3_example1WeightFiveWord]
  norm_num
private def ex1Slice1 (p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (t : Fin 6) : ℕ :=
  (if p.1.1 * (example1GeneratorMatrix 0 t).re - p.1.2 * (example1GeneratorMatrix 0 t).imI +
      (p.2.1 * (example1GeneratorMatrix 1 t).re - p.2.2 * (example1GeneratorMatrix 1 t).imI) ≠ 0
   then 1 else 0) +
  (if p.1.1 * (example1GeneratorMatrix 0 t).imI + p.1.2 * (example1GeneratorMatrix 0 t).re +
      (p.2.1 * (example1GeneratorMatrix 1 t).imI + p.2.2 * (example1GeneratorMatrix 1 t).re) ≠ 0
   then 1 else 0)
private def ex1Slice2 (p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (t : Fin 6) : ℕ :=
  (if p.1.1 * (example1GeneratorMatrix 0 t).re + p.1.2 * (example1GeneratorMatrix 0 t).imI +
      (p.2.1 * (example1GeneratorMatrix 1 t).re + p.2.2 * (example1GeneratorMatrix 1 t).imI) ≠ 0
   then 1 else 0) +
  (if -p.1.1 * (example1GeneratorMatrix 0 t).imI + p.1.2 * (example1GeneratorMatrix 0 t).re +
      (-p.2.1 * (example1GeneratorMatrix 1 t).imI + p.2.2 * (example1GeneratorMatrix 1 t).re) ≠ 0
   then 1 else 0)
private theorem example1_re_imI_slice_weight_ge_six :
    ∀ p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3), p ≠ ((0, 0), (0, 0)) →
      6 ≤ ∑ t : Fin 6, ex1Slice1 p t := by decide
private theorem example1_imJ_imK_slice_weight_ge_six :
    ∀ p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3), p ≠ ((0, 0), (0, 0)) →
      6 ≤ ∑ t : Fin 6, ex1Slice2 p t := by decide
/-- Decomposition of the Hamming weight of $\tau(v) \in R^{4n}$ as the sum over
$t \in \mathrm{Fin}\, n$ of the $4$ component indicators of $v_t$. -/
theorem hammingNorm_tauWordEquiv {R : Type*} [CommRing R] [DecidableEq R] (a b : R) (n : ℕ)
    (v : Fin n → QuaternionRing R a b) : hammingNorm (tauWordEquiv a b n v) = ∑ t : Fin n,
        ((if (v t).re ≠ 0 then 1 else 0) + (if (v t).imI ≠ 0 then 1 else 0) +
         (if (v t).imJ ≠ 0 then 1 else 0) + (if (v t).imK ≠ 0 then 1 else 0)) := by
  rw [hammingNorm, Finset.card_filter,
    ← (tauIndexEquiv n).sum_comp (fun idx ↦ if tauWordEquiv a b n v idx ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Fin.sum_univ_four, tauWordEquiv_apply_tauIndexEquiv, tauEquiv_apply_zero,
    tauEquiv_apply_one, tauEquiv_apply_two, tauEquiv_apply_three]
private theorem ex1_quat_norm_eq (q : HamiltonQuaternionRing (ZMod 3)) (a b c d : ZMod 3)
    (h1 : q.re = a) (h2 : q.imI = b) (h3 : q.imJ = c) (h4 : q.imK = d) :
    (if q.re ≠ 0 then 1 else 0) + (if q.imI ≠ 0 then 1 else 0) +
      (if q.imJ ≠ 0 then 1 else 0) + (if q.imK ≠ 0 then 1 else 0) =
    ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)) +
      ((if c ≠ 0 then 1 else 0) + (if d ≠ 0 then 1 else 0)) := by subst h1 h2 h3 h4; omega
private theorem six_le_hammingNorm_tauImage_left {w : Fin 24 → ZMod 3}
    (hw : w ∈ (tauLeftImageCode example1LeftCode : Set (Fin 24 → ZMod 3))) (hne : w ≠ 0) :
    6 ≤ hammingNorm w := by
  rw [coe_tauLeftImageCode] at hw; rcases hw with ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, example1LeftCode, mem_leftCodeOfGeneratorMatrix] at hc
  rcases hc with ⟨u, rfl⟩
  let p1 : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) := (((u 0).re, (u 0).imI), ((u 1).re, (u 1).imI))
  let p2 : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) := (((u 0).imJ, (u 0).imK), ((u 1).imJ, (u 1).imK))
  have hsum_eq : hammingNorm (tauWordEquiv (-1) (-1) 6
        (fun j ↦ ∑ i : Fin 2, u i * example1GeneratorMatrix i j)) =
      (∑ t : Fin 6, ex1Slice1 p1 t) + (∑ t : Fin 6, ex1Slice2 p2 t) := by
    rw [hammingNorm_tauWordEquiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ex1_quat_norm_eq _ _ _ _ _
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p1])
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p1])
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p2])
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p2])
  rw [hsum_eq]
  by_cases hp1 : p1 = ((0, 0), (0, 0))
  · have hp2 : p2 ≠ ((0, 0), (0, 0)) := fun hp2 ↦ hne <| by
      have hu0 := u_eq_zero_of_slices hp1 hp2
      have hc0 : (fun j ↦ ∑ i : Fin 2, u i * example1GeneratorMatrix i j) = 0 := by
        funext j; simp [hu0]
      rw [hc0, map_zero]
    have hge := example1_imJ_imK_slice_weight_ge_six p2 hp2; omega
  · have hge := example1_re_imI_slice_weight_ge_six p1 hp1; omega
private theorem six_le_hammingNorm_tauImage_right {w : Fin 24 → ZMod 3}
    (hw : w ∈ (tauRightImageCode example1RightCode : Set (Fin 24 → ZMod 3))) (hne : w ≠ 0) :
    6 ≤ hammingNorm w := by
  rw [coe_tauRightImageCode] at hw; rcases hw with ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, example1RightCode, mem_rightCodeOfGeneratorMatrix] at hc
  rcases hc with ⟨u, rfl⟩
  let p1 : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) := (((u 0).re, (u 0).imI), ((u 1).re, (u 1).imI))
  let p2 : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) := (((u 0).imJ, (u 0).imK), ((u 1).imJ, (u 1).imK))
  have hsum_eq : hammingNorm (tauWordEquiv (-1) (-1) 6
        (fun j ↦ ∑ i : Fin 2, example1GeneratorMatrix i j * u i)) =
      (∑ t : Fin 6, ex1Slice1 p1 t) + (∑ t : Fin 6, ex1Slice1 p2 t) := by
    rw [hammingNorm_tauWordEquiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ex1_quat_norm_eq _ _ _ _ _
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p1]; ring)
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p1]; ring)
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p2]; ring)
      (by simp [Fin.sum_univ_two, example1_imJ_eq_zero, example1_imK_eq_zero, p2]; ring)
  rw [hsum_eq]
  by_cases hp1 : p1 = ((0, 0), (0, 0))
  · have hp2 : p2 ≠ ((0, 0), (0, 0)) := fun hp2 ↦ hne <| by
      have hu0 := u_eq_zero_of_slices hp1 hp2
      have hc0 : (fun j ↦ ∑ i : Fin 2, example1GeneratorMatrix i j * u i) = 0 := by
        funext j; simp [hu0]
      rw [hc0, map_zero]
    have hge := example1_re_imI_slice_weight_ge_six p2 hp2; omega
  · have hge := example1_re_imI_slice_weight_ge_six p1 hp1; omega
/-- Codeword $(2i, 1, 2, 2i, 1, 2) \in \mathcal{H}(\mathbb{F}_3)^6$ of `example1LeftCode` and
`example1RightCode` generated by $u = (1 + i, 1 + i)$, whose $\tau$-image in $\mathbb{F}_3^{24}$
attains minimum Hamming weight $6$. -/
def example1TauWeightSixWord : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
  fun j ↦ ⟨1, 1, 0, 0⟩ * example1GeneratorMatrix 0 j + ⟨1, 1, 0, 0⟩ * example1GeneratorMatrix 1 j
theorem example1TauWeightSixWord_mem_left : example1TauWeightSixWord ∈ example1LeftCode := by
  rw [example1LeftCode, mem_leftCodeOfGeneratorMatrix]; exact ⟨![⟨1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩],
    by funext j; simp [example1TauWeightSixWord, Fin.sum_univ_two]⟩
theorem example1TauWeightSixWord_mem_right : example1TauWeightSixWord ∈ example1RightCode := by
  rw [example1RightCode, mem_rightCodeOfGeneratorMatrix]
  exact ⟨![⟨1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩], by decide⟩
/-- The image code $\tau(B) \le \mathbb{F}_3^{24}$ of `example1LeftCode` has minimum Hamming
distance $d_{\tau(B)} = 6$. -/
theorem example1LeftCode_tauImage_hammingMinDist :
    (tauLeftImageCode example1LeftCode : Set (Fin 24 → ZMod 3)).hammingMinDist = 6 :=
  hammingMinDist_eq_of_sub_mem (tauLeftImageCode example1LeftCode).zero_mem
    (fun _ hx _ hy ↦ (tauLeftImageCode example1LeftCode).sub_mem hx hy)
    (fun _ hw hne ↦ six_le_hammingNorm_tauImage_left hw hne) (by
      rw [coe_tauLeftImageCode]
      exact ⟨example1TauWeightSixWord, example1TauWeightSixWord_mem_left, rfl⟩)
    (by decide) (by decide)
/-- The image code $\tau(B') \le \mathbb{F}_3^{24}$ of `example1RightCode` has minimum Hamming
distance $d_{\tau(B')} = 6$. -/
theorem example1RightCode_tauImage_hammingMinDist :
    (tauRightImageCode example1RightCode : Set (Fin 24 → ZMod 3)).hammingMinDist = 6 :=
  hammingMinDist_eq_of_sub_mem (tauRightImageCode example1RightCode).zero_mem
    (fun _ hx _ hy ↦ (tauRightImageCode example1RightCode).sub_mem hx hy)
    (fun _ hw hne ↦ six_le_hammingNorm_tauImage_right hw hne) (by
      rw [coe_tauRightImageCode]
      exact ⟨example1TauWeightSixWord, example1TauWeightSixWord_mem_right, rfl⟩)
    (by decide) (by decide)
private theorem f3_galoisRingHomogeneousWeight_eq_hamming
    {h : Polynomial (ZMod (3 ^ 1))} (hh : IsBasicIrreducible 1 h) :
    (fun x : ZMod 3 ↦ galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x)) =
      hammingSymbolWeight := by
  funext x
  rw [galoisRingHomogeneousWeight_r_eq_one hh rfl, hammingSymbolWeight_eq_ite]
  have hz : ((galoisRingEquivZMod hh).symm x = 0) ↔ x = 0 :=
    (galoisRingEquivZMod hh).symm.map_eq_zero_iff
  split_ifs <;> simp_all
/-- The image code $\tau(B) \le \mathbb{F}_3^{24}$ of `example1LeftCode` has minimum homogeneous
distance $\delta = 6$ over $\mathbb{F}_3 = GR(3, 1)$. -/
theorem example1LeftCode_tauImage_minCodeDist_homogeneous {h : Polynomial (ZMod (3 ^ 1))}
    (hh : IsBasicIrreducible 1 h) : minCodeDist
      (fun x : ZMod 3 ↦ galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x))
      (tauLeftImageCode example1LeftCode : Set (Fin 24 → ZMod 3)) = 6 := by
  rw [f3_galoisRingHomogeneousWeight_eq_hamming hh, minCodeDist_hammingSymbolWeight,
    example1LeftCode_tauImage_hammingMinDist]; norm_num
/-- The image code $\tau(B') \le \mathbb{F}_3^{24}$ of `example1RightCode` has minimum homogeneous
distance $\delta = 6$ over $\mathbb{F}_3 = GR(3, 1)$. -/
theorem example1RightCode_tauImage_minCodeDist_homogeneous {h : Polynomial (ZMod (3 ^ 1))}
    (hh : IsBasicIrreducible 1 h) : minCodeDist
      (fun x : ZMod 3 ↦ galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x))
      (tauRightImageCode example1RightCode : Set (Fin 24 → ZMod 3)) = 6 := by
  rw [f3_galoisRingHomogeneousWeight_eq_hamming hh, minCodeDist_hammingSymbolWeight,
    example1RightCode_tauImage_hammingMinDist]; norm_num
/-- The image code $\tau(B)$ of `example1LeftCode` over $\mathbb{F}_3 = GR(3, 1)$ is Type $\alpha$.
-/
theorem example1LeftCode_tauImage_isTypeAlpha {h : Polynomial (ZMod (3 ^ 1))}
    (hh : IsBasicIrreducible 1 h) [DecidableEq (GaloisRing h)] : IsTypeAlphaImageCode (n := 6) hh
      ((fun w i ↦ (galoisRingEquivZMod hh).symm (w i)) ''
        (tauLeftImageCode example1LeftCode : Set (Fin 24 → ZMod 3))) :=
  isTypeAlphaImageCode_of_r_eq_one hh rfl _
/-- The image code $\tau(B')$ of `example1RightCode` over $\mathbb{F}_3 = GR(3, 1)$ is Type
$\alpha$. -/
theorem example1RightCode_tauImage_isTypeAlpha {h : Polynomial (ZMod (3 ^ 1))}
    (hh : IsBasicIrreducible 1 h) [DecidableEq (GaloisRing h)] : IsTypeAlphaImageCode (n := 6) hh
      ((fun w i ↦ (galoisRingEquivZMod hh).symm (w i)) ''
        (tauRightImageCode example1RightCode : Set (Fin 24 → ZMod 3))) :=
  isTypeAlphaImageCode_of_r_eq_one hh rfl _
/-- The separating word
$(1 + 2k, 1 + j + 2k, i + j + 2k, i + j, 1 + i + j, 1 + i + 2k) \in \mathcal{H}(\mathbb{F}_3)^6$
that belongs to `example1LeftCode` but not to `example1RightCode`. -/
def example1SeparatingWord : Fin 6 → HamiltonQuaternionRing (ZMod 3) :=
  ![⟨1, 0, 0, 2⟩, ⟨1, 0, 1, 2⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 0⟩, ⟨1, 1, 1, 0⟩, ⟨1, 1, 0, 2⟩]
/-- Symbolic basis-unit representation of `example1SeparatingWord`. -/
theorem example1SeparatingWord_eq : example1SeparatingWord =
      ![1 + 2 * quatK, 1 + quatJ + 2 * quatK, quatI + quatJ + 2 * quatK,
        quatI + quatJ, 1 + quatI + quatJ, 1 + quatI + 2 * quatK] := by
  rw [quatI_def, quatJ_def, quatK_def]; decide
/-- `example1SeparatingWord` belongs to `example1LeftCode` (generated by $u = (1, j)$). -/
theorem example1SeparatingWord_mem_leftCode : example1SeparatingWord ∈ example1LeftCode := by
  rw [example1LeftCode, mem_leftCodeOfGeneratorMatrix]
  exact ⟨![⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩], by decide⟩
/-- `example1SeparatingWord` does not belong to `example1RightCode`. -/
theorem example1SeparatingWord_not_mem_rightCode : example1SeparatingWord ∉ example1RightCode := by
  rw [example1RightCode, mem_rightCodeOfGeneratorMatrix]; rintro ⟨u, hu⟩
  have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h3 := congrFun hu 3
  simp only [Fin.sum_univ_two] at h0 h1 h3
  have hu0 : u 0 = -((example1SeparatingWord 0 - ⟨0, 1, 0, 0⟩ * example1SeparatingWord 3)) := by
    rw [← example1_right_recover0 (u 0) (u 1), ← h0, ← h3]
  have hu1 : u 1 = -((example1SeparatingWord 3 - ⟨0, 1, 0, 0⟩ * example1SeparatingWord 0)) := by
    rw [← example1_right_recover1 (u 0) (u 1), ← h0, ← h3]
  rw [hu0, hu1] at h1; exact absurd h1 (by decide)
/-- The left and right codes of Example 1 are not equal. -/
theorem example1LeftCode_ne_example1RightCode :
    (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) ≠
      (example1RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) := by
  intro heq
  have hmem : example1SeparatingWord ∈
      (example1LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 3))) :=
    example1SeparatingWord_mem_leftCode
  rw [heq] at hmem; exact example1SeparatingWord_not_mem_rightCode hmem
/-- The image codes $\tau(B)$ and $\tau(B')$ of Example 1 over $\mathbb{F}_3$ are not equal. -/
theorem example1_tauLeftImageCode_ne_tauRightImageCode :
    tauLeftImageCode example1LeftCode ≠ tauRightImageCode example1RightCode := by
  intro heq; apply example1LeftCode_ne_example1RightCode
  have hset := congrArg (fun C : LeftLinearBlockCode (ZMod 3) 24 ↦ (C : Set (Fin 24 → ZMod 3))) heq
  rw [coe_tauLeftImageCode, coe_tauRightImageCode] at hset
  exact (tauWordEquiv (-1) (-1) 6).injective.image_injective hset
end Example1
end Papers.arxiv_2109_00735
