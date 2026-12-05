module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruth Nascimento Ferreira, Bruno Leonardo
   Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa, "$*$-Lie-type maps on
   $C^*$-algebras", arXiv:2108.00025, https://arxiv.org/abs/2108.00025. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Module
public import Papers.arxiv_2108_00025.StarAdditivity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $*$-Algebra Isomorphism of Multiplicative $*$-Lie-Type Maps on $C^*$-Algebras

This module proves that every complex-homogeneous bijective unital map $\varphi : A \to A'$ between
unital $C^*$-algebras preserving the $n$-ary $*$-Lie polynomial $p_{n_*}(a, b, \xi, \dots, \xi)$
across $\xi \in \{P_1, 1 - P_1, 1\}$ for some nontrivial $*$-projection $P_1 \in A$ with trivial
right sandwich annihilators is a $\mathbb{C}$-linear $*$-algebra isomorphism, formalizing the
second half of Section 2 (`lines 408–539`) of Ruth Nascimento Ferreira, Bruno Leonardo Macedo
Ferreira, Henrique Guzzo Junior, and Bruno Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras*
(`arXiv:2108.00025`, `main.tex`).

All results are proved under standard Lean axioms for every arity $n \ge 2$. In addition to the
paper's explicit target-annihilator formulation assuming $(\clubsuit)$
($\varphi(P_j) A' y = \{0\} \implies y = 0$), this module proves
`CStarAlgebra.peirceProj_image_mul_eq_zero_imp_of_starLiePoly`, showing that $(\clubsuit)$ holds
automatically on unital $C^*$-algebras from $(\spadesuit)$ and the remaining standing hypotheses
(used implicitly in Section 3 when deducing Corollary 3.3 from Theorem 2.2), and derives the
$(\clubsuit)$-free consequence `CStarAlgebra.isStarAlgIso_of_starLiePoly_of_spade`.

## Main declarations

* `CStarAlgebra.isStarProjection_map_peirceProj`: under complex scalar preservation, surjectivity,
  $\varphi(1) = 1$, and $(\bullet)$, the images $\varphi(P_j)$ ($j \in \mathrm{Fin}\, 2$) of the
  Peirce projections of a $*$-projection $P_1$ are $*$-projections in $A'$.
* `CStarAlgebra.map_peirceProj_eq`: compatibility $\varphi(\mathrm{peirceProj}\, P_1\, j) =
  \mathrm{peirceProj}\, (\varphi(P_1))\, j$ for both $j \in \mathrm{Fin}\, 2$.
* `CStarAlgebra.map_realPart_of_starLiePoly`, `CStarAlgebra.map_imaginaryPart_of_starLiePoly`:
  preservation of real parts $\Re a$ and imaginary parts $\Im a$, together with the $2^{n-1}$-scaled
  $*$-Lie polynomial identities for $p_{n_*}(i a, 1, \dots, 1)$ and $p_{n_*}(a, 1, \dots, 1)$.
* `CStarAlgebra.map_peirceProj_mul`, `CStarAlgebra.map_mul_peirceProj`,
  `CStarAlgebra.map_peirceProj_mul_and_mul_peirceProj`: multiplicativity of $\varphi$ against
  left and right multiplication by the Peirce projections $P_j$.
* `CStarAlgebra.map_mem_peirceSet_of_starLiePoly`,
  `CStarAlgebra.image_peirceSet_subset_of_starLiePoly`: inclusion $\varphi(A_{jk}) \subseteq
  A'_{jk}$ into the Peirce subspaces associated with $\varphi(P_1)$.
* `CStarAlgebra.map_mul_offDiag_diag`, `CStarAlgebra.map_mul_diag_offDiag`,
  `CStarAlgebra.map_mul_offDiag_offDiag`, `CStarAlgebra.map_mul_offDiag_triple`: multiplicativity
  of $\varphi$ on $A_{jk} A_{kk}$, $A_{jj} A_{jk}$, and $A_{jk} A_{kj}$ for $j \ne k$.
* `CStarAlgebra.peirceProj_image_mul_eq_zero_imp_of_starLiePoly`: automatic derivation of the
  target right sandwich annihilator property $(\clubsuit)$ from $(\spadesuit)$ on $C^*$-algebras.
* `CStarAlgebra.map_mul_same_diag_of_mem_peirceSet`: multiplicativity of $\varphi$ on each diagonal
  Peirce block $A_{jj}$.
* `CStarAlgebra.isStarAlgIso_of_starLiePoly`, `CStarAlgebra.starAlgEquivOfStarLiePoly`,
  `CStarAlgebra.isStarAlgIso_of_starLiePoly_of_spade`: unbundled and bundled $\mathbb{C}$-linear
  $*$-algebra isomorphism theorems with and without the explicit $(\clubsuit)$ hypothesis.

## Source correspondence

* `main.tex`, Section 2 (`lines 408–539`):
  - Theorem 2.2 (`\label{mainthm2}`, `lines 408–421` and `537–538`):
    `CStarAlgebra.isStarAlgIso_of_starLiePoly`, `CStarAlgebra.starAlgEquivOfStarLiePoly`,
    `CStarAlgebra.peirceProj_image_mul_eq_zero_imp_of_starLiePoly`,
    `CStarAlgebra.isStarAlgIso_of_starLiePoly_of_spade`.
  - Remark 2.1 (`lines 425–442`):
    `CStarAlgebra.map_realPart_of_starLiePoly`, `CStarAlgebra.map_imaginaryPart_of_starLiePoly`.
  - Claim 2.4 (`\label{claim4}`, `lines 445–461`):
    `CStarAlgebra.isStarProjection_map_peirceProj`.
  - Lemma 2.6 (`\label{lemanovo}`, `lines 463–491`):
    `CStarAlgebra.map_peirceProj_eq`, `CStarAlgebra.map_peirceProj_mul`,
    `CStarAlgebra.map_mul_peirceProj`, `CStarAlgebra.map_peirceProj_mul_and_mul_peirceProj`.
  - Lemma 2.7 (`\label{lemadireto}`, `lines 492–497`):
    `CStarAlgebra.map_mem_peirceSet_of_starLiePoly`,
    `CStarAlgebra.image_peirceSet_subset_of_starLiePoly`.
  - Lemma 2.8 (`\label{lemam2}`, `lines 499–521`):
    `CStarAlgebra.map_mul_offDiag_diag`, `CStarAlgebra.map_mul_diag_offDiag`,
    `CStarAlgebra.map_mul_offDiag_offDiag`, `CStarAlgebra.map_mul_offDiag_triple`.
  - Lemma 2.9 (`\label{lemam3}`, `lines 522–536`):
    `CStarAlgebra.map_mul_same_diag_of_mem_peirceSet`.

## Source notes

* `main.tex`, Remark 2.1 (`line 429`, `arXiv:2108.00025`): the
  displayed chain writes $\varphi(2^{n-2}(A + A^*)) = \varphi(p_{n_*}(i A, -i I_{\mathfrak{A}},
  I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}}))$. Because $p_{2_*}(i A, -i I_{\mathfrak{A}}) =
  A + A^*$ is self-adjoint rather than skew-adjoint, the next $*$-Lie bracket with
  $I_{\mathfrak{A}}$ vanishes, giving $p_{n_*}(i A, -i I_{\mathfrak{A}}, I_{\mathfrak{A}}, \dots,
  I_{\mathfrak{A}}) = 0$ for every $n \ge 3$ (documented with a concrete $M_2(\mathbb{C})$
  counterexample in `Papers.arxiv_2108_00025.Examples`). Downstream proofs in Section 2 remain
  unaffected, and `CStarAlgebra.map_realPart_of_starLiePoly` records both $\varphi(\Re a) =
  \Re(\varphi(a))$ and the repaired polynomial identity $\varphi(2^{n-1} \Re a) =
  -i \varphi(p_{n_*}(i a, 1, \dots, 1))$ valid for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2108_00025

namespace CStarAlgebra

open _root_.Papers.arxiv_2108_00025.StarRing
open scoped ComplexStarModule

/-! ### 1. Private scalar, involution, and Peirce helpers -/

section PrivateHelpers

variable {B : Type*} [CStarAlgebra B]

private lemma two_pow_mul_I_ne_zero (m : ℕ) : (2 ^ m : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (pow_ne_zero m two_ne_zero) Complex.I_ne_zero

private lemma eq_of_nsmul_eq {m : ℕ} {x y : B} (hm : m ≠ 0) (h : m • x = m • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h
  exact smul_right_injective B (Nat.cast_ne_zero.mpr hm) h

private lemma eq_of_two_pow_nsmul_eq (m : ℕ) {x y : B} (h : (2 ^ m) • x = (2 ^ m) • y) : x = y :=
  eq_of_nsmul_eq (pow_ne_zero m (by decide)) h

private lemma two_pow_nsmul_realPart {n : ℕ} (hn : 2 ≤ n) (x : B) :
    (2 ^ (n - 1) : ℕ) • (ℜ x : B) = (2 ^ (n - 2) : ℕ) • (x + star x) := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  have hscal : (((2 ^ (n - 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹) = ((2 ^ (n - 2) : ℕ) : ℝ) := by
    rw [hsub, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel_right₀ two_ne_zero]
  rw [realPart_apply_coe, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hscal, Nat.cast_smul_eq_nsmul ℝ]

private lemma two_pow_mul_I_smul_imaginaryPart {n : ℕ} (hn : 2 ≤ n) (x : B) :
    ((2 ^ (n - 1) : ℂ) * Complex.I) • (ℑ x : B) = (2 ^ (n - 2) : ℕ) • (x - star x) := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  have hscal : ((2 ^ (n - 1) : ℂ) * Complex.I) * (-Complex.I) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
      ((2 ^ (n - 2) : ℕ) : ℂ) := by
    rw [hsub, pow_succ, Complex.ofReal_inv, Complex.ofReal_ofNat]
    calc
      (2 ^ (n - 2) * 2 : ℂ) * Complex.I * -Complex.I * 2⁻¹ =
          (2 ^ (n - 2) * 2 : ℂ) * (-(Complex.I * Complex.I)) * 2⁻¹ := by ring
      _ = (2 ^ (n - 2) : ℂ) * (2 * 2⁻¹) := by rw [Complex.I_mul_I, neg_neg]; ring
      _ = ((2 ^ (n - 2) : ℕ) : ℂ) := by
        rw [mul_inv_cancel₀ two_ne_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [imaginaryPart_apply_coe, ← Complex.coe_smul, smul_smul, smul_smul, mul_assoc, ← mul_assoc,
    hscal, Nat.cast_smul_eq_nsmul ℂ]

private lemma eq_of_sub_star_eq_and_I_smul {u v : B} (h1 : u - star u = v - star v)
    (h2 : Complex.I • u - star (Complex.I • u) = Complex.I • v - star (Complex.I • v)) :
    u = v := by
  have hstarI : star (Complex.I : ℂ) = -Complex.I := by simp
  rw [star_smul, star_smul, hstarI, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add,
    ← smul_add, ← smul_add] at h2
  have hsum : u + star u = v + star v := smul_right_injective B Complex.I_ne_zero h2
  refine eq_of_nsmul_eq (by decide : (2 : ℕ) ≠ 0) ?_
  calc
    (2 : ℕ) • u = (u - star u) + (u + star u) := by rw [two_nsmul]; abel
    _ = (v - star v) + (v + star v) := by rw [h1, hsum]
    _ = (2 : ℕ) • v := by rw [two_nsmul]; abel

private lemma eq_sum_peirceComp_of_ne (P₁ : B) {j k : Fin 2} (hjk : j ≠ k) (x : B) :
    x = peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x + peirceComp P₁ k k x := by
  calc
    x = (peirceProj P₁ j + peirceProj P₁ k) * x * (peirceProj P₁ j + peirceProj P₁ k) := by
      rw [peirceProj_add_of_ne P₁ hjk, one_mul, mul_one]
    _ = peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x + peirceComp P₁ k k x := by
      simp only [peirceComp_def, add_mul, mul_add]; abel

private lemma map_starLie_of_hbullet_two {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
    {P₁ : A} {φ : A → A'}
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly 2 (starLieTuple 2 a b ξ)) =
        starLiePoly 2 (starLieTuple 2 (φ a) (φ b) (φ ξ)))
    (a b : A) : φ (starLie a b) = starLie (φ a) (φ b) := by
  simpa only [starLiePoly_starLieTuple_two] using hbullet a b 1 (one_mem_triple P₁)

end PrivateHelpers

/-! ### 2. Preservation of $*$-projections -/

section MapPeirceProjStarProjection

/-- If a surjective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commutes with
complex scalar multiplication and preserves $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a $*$-projection $P_1 \in A$, then $\varphi(P_j)$ is a $*$-projection in
$A'$ for each $j \in \mathrm{Fin}\, 2$. -/
theorem isStarProjection_map_peirceProj {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
    {P₁ : A} (hP₁ : IsStarProjection P₁) {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
    (hsurj : Function.Surjective φ) (hunital : φ 1 = 1)
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    (j : Fin 2) : IsStarProjection (φ (peirceProj P₁ j)) := by
  let Pj : A := peirceProj P₁ j
  let Qj : A' := φ Pj
  have hPj : IsStarProjection Pj := isStarProjection_peirceProj hP₁ j
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hsurj hunital hbullet
  have hQj_sa : IsSelfAdjoint Qj := by
    have hvan : starLiePoly n (starLieTuple n Pj 1 1) = 0 := by
      rw [starLiePoly_starLieTuple_one hn Pj, hPj.isSelfAdjoint.star_eq, sub_self, smul_zero]
    have hcalc : (2 ^ (n - 2)) • (Qj - star Qj) = (2 ^ (n - 2)) • (0 : A') := by
      calc
        (2 ^ (n - 2)) • (Qj - star Qj) = starLiePoly n (starLieTuple n Qj 1 1) :=
          (starLiePoly_starLieTuple_one hn Qj).symm
        _ = starLiePoly n (starLieTuple n Qj (φ 1) (φ 1)) := by rw [hunital]
        _ = φ (starLiePoly n (starLieTuple n Pj 1 1)) :=
          (hbullet Pj 1 1 (one_mem_triple P₁)).symm
        _ = 0 := by rw [hvan, hzero]
        _ = (2 ^ (n - 2)) • (0 : A') := (smul_zero _).symm
    exact isSelfAdjoint_iff.mpr (sub_eq_zero.mp (eq_of_two_pow_nsmul_eq (n - 2) hcalc)).symm
  have hQj_idem : IsIdempotentElem Qj := by
    have hcalc : ((2 ^ (n - 1) : ℂ) * Complex.I) • (Qj * Qj) =
        ((2 ^ (n - 1) : ℂ) * Complex.I) • Qj := by
      calc
        ((2 ^ (n - 1) : ℂ) * Complex.I) • (Qj * Qj) =
            starLiePoly n (starLieTuple n (Complex.I • Qj) Qj 1) :=
          (starLiePoly_starLieTuple_I_smul_self_of_isSelfAdjoint hn hQj_sa).symm
        _ = starLiePoly n (starLieTuple n (φ (Complex.I • Pj)) Qj (φ 1)) := by
          rw [hsmul Complex.I Pj, hunital]
        _ = φ (starLiePoly n (starLieTuple n (Complex.I • Pj) Pj 1)) :=
          (hbullet (Complex.I • Pj) Pj 1 (one_mem_triple P₁)).symm
        _ = φ (((2 ^ (n - 1) : ℂ) * Complex.I) • Pj) := by
          rw [starLiePoly_starLieTuple_I_smul_self_of_isSelfAdjoint hn hPj.isSelfAdjoint,
            hPj.isIdempotentElem.eq]
        _ = ((2 ^ (n - 1) : ℂ) * Complex.I) • Qj := hsmul _ Pj
    exact smul_right_injective A' (two_pow_mul_I_ne_zero (n - 1)) hcalc
  exact ⟨hQj_idem, hQj_sa⟩

private lemma isStarProjection_map_proj {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
    {P₁ : A} (hP₁ : IsStarProjection P₁) {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
    (hsurj : Function.Surjective φ) (hunital : φ 1 = 1)
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ))) :
    IsStarProjection (φ P₁) := by
  simpa only [peirceProj_zero] using
    isStarProjection_map_peirceProj hP₁ hn hsmul hsurj hunital hbullet 0

end MapPeirceProjStarProjection

/-! ### 3. Compatibility of Peirce projections under $*$-additive maps -/

section MapPeirceProjEq

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
  {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
  (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
  {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
  (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
  (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
    φ (starLiePoly n (starLieTuple n a b ξ)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))

include hP₁ hspade hn hbij hunital hbullet

/-- Under the hypotheses ensuring $*$-additivity of $\varphi$, the image of the $j$-th Peirce
projection of $P_1$ coincides with the $j$-th Peirce projection of $\varphi(P_1)$ for each
$j \in \mathrm{Fin}\, 2$. -/
theorem map_peirceProj_eq (j : Fin 2) : φ (peirceProj P₁ j) = peirceProj (φ P₁) j := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  rw [peirceProj_def, peirceProj_def]
  split_ifs
  · rfl
  · rw [hadd.map_sub, hunital]

end MapPeirceProjEq

/-! ### 4. Real/imaginary parts, Peirce blocks, off-diagonal products, and $(\clubsuit)$ -/

section WithoutClub

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
  {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
  (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
  {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
  (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
  (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
  (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
    φ (starLiePoly n (starLieTuple n a b ξ)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))

include hP₁ hspade hn hsmul hbij hunital hbullet

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators preserves real parts $\Re a$, commutes with $2^{n-1}$-scaling on $\Re a$, and
satisfies $\varphi(2^{n-1} \Re a) = -i \varphi(p_{n_*}(i a, 1, \dots, 1))$. -/
theorem map_realPart_of_starLiePoly (a : A) :
    φ (ℜ a : A) = (ℜ (φ a) : A') ∧
      φ ((2 ^ (n - 1) : ℕ) • (ℜ a : A)) = (2 ^ (n - 1) : ℕ) • (ℜ (φ a) : A') ∧
      φ ((2 ^ (n - 1) : ℕ) • (ℜ a : A)) =
        (-Complex.I) • φ (starLiePoly n (starLieTuple n (Complex.I • a) 1 1)) := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hre : φ (ℜ a : A) = (ℜ (φ a) : A') := by
    rw [realPart_apply_coe, ← Complex.coe_smul, hsmul, hadd.map_add, hadd.map_star,
      Complex.coe_smul, ← realPart_apply_coe]
  refine ⟨hre, ?_, ?_⟩
  · rw [hadd.map_nsmul, hre]
  · rw [← hsmul (-Complex.I), starLiePoly_starLieTuple_I_smul_one hn a, smul_smul,
      two_pow_nsmul_realPart hn a]
    congr 1
    have hscal : (-Complex.I) * ((2 ^ (n - 2) : ℂ) * Complex.I) = ((2 ^ (n - 2) : ℕ) : ℂ) := by
      calc
        (-Complex.I) * ((2 ^ (n - 2) : ℂ) * Complex.I) =
            (-(Complex.I * Complex.I)) * (2 ^ (n - 2) : ℂ) := by ring
        _ = ((2 ^ (n - 2) : ℕ) : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hscal, Nat.cast_smul_eq_nsmul ℂ]

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators preserves imaginary parts $\Im a$ and satisfies the $2^{n-1} i$-scaled evaluation
chain through $p_{n_*}(a, 1, \dots, 1)$. -/
theorem map_imaginaryPart_of_starLiePoly (a : A) :
    φ (ℑ a : A) = (ℑ (φ a) : A') ∧
      φ (((2 ^ (n - 1) : ℂ) * Complex.I) • (ℑ a : A)) = φ ((2 ^ (n - 2) : ℕ) • (a - star a)) ∧
      φ ((2 ^ (n - 2) : ℕ) • (a - star a)) = φ (starLiePoly n (starLieTuple n a 1 1)) ∧
      φ (starLiePoly n (starLieTuple n a 1 1)) = starLiePoly n (starLieTuple n (φ a) 1 1) ∧
      starLiePoly n (starLieTuple n (φ a) 1 1) = (2 ^ (n - 2) : ℕ) • (φ a - star (φ a)) ∧
      (2 ^ (n - 2) : ℕ) • (φ a - star (φ a)) =
        ((2 ^ (n - 1) : ℂ) * Complex.I) • (ℑ (φ a) : A') := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have him : φ (ℑ a : A) = (ℑ (φ a) : A') := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul, smul_smul, hsmul, hadd.map_sub, hadd.map_star,
      ← smul_smul, Complex.coe_smul, ← imaginaryPart_apply_coe]
  refine ⟨him, congrArg φ (two_pow_mul_I_smul_imaginaryPart hn a),
    congrArg φ (starLiePoly_starLieTuple_one hn a).symm, ?_, starLiePoly_starLieTuple_one hn (φ a),
    (two_pow_mul_I_smul_imaginaryPart hn (φ a)).symm⟩
  simpa only [hunital] using hbullet a 1 1 (one_mem_triple P₁)

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators preserves right multiplication by each Peirce projection $P_j$. -/
theorem map_mul_peirceProj (j : Fin 2) (a : A) :
    φ (a * peirceProj P₁ j) = φ a * φ (peirceProj P₁ j) := by
  let Pj : A := peirceProj P₁ j
  let Qj : A' := φ Pj
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hPj : IsSelfAdjoint Pj := (isStarProjection_peirceProj hP₁.isStarProjection j).isSelfAdjoint
  have hQj : IsSelfAdjoint Qj :=
    (isStarProjection_map_peirceProj hP₁.isStarProjection hn hsmul hbij.2 hunital hbullet
      j).isSelfAdjoint
  have hsum : φ (a * Pj) + φ (Pj * star a) = φ a * Qj + Qj * star (φ a) := by
    have hcalc : ((2 ^ (n - 2) : ℂ) * Complex.I) • φ (a * Pj + Pj * star a) =
        ((2 ^ (n - 2) : ℂ) * Complex.I) • (φ a * Qj + Qj * star (φ a)) := by
      calc
        ((2 ^ (n - 2) : ℂ) * Complex.I) • φ (a * Pj + Pj * star a) =
            φ (((2 ^ (n - 2) : ℂ) * Complex.I) • (a * Pj + Pj * star a)) := (hsmul _ _).symm
        _ = φ (starLiePoly n (starLieTuple n (Complex.I • a) Pj 1)) := by
          rw [starLiePoly_starLieTuple_I_smul_proj_one hn a hPj]
        _ = starLiePoly n (starLieTuple n (Complex.I • φ a) Qj 1) := by
          simpa only [hsmul Complex.I a, hunital] using
            hbullet (Complex.I • a) Pj 1 (one_mem_triple P₁)
        _ = ((2 ^ (n - 2) : ℂ) * Complex.I) • (φ a * Qj + Qj * star (φ a)) :=
          starLiePoly_starLieTuple_I_smul_proj_one hn (φ a) hQj
    have heq := smul_right_injective A' (two_pow_mul_I_ne_zero (n - 2)) hcalc
    rwa [hadd.map_add] at heq
  have hdiff : φ (a * Pj) - φ (Pj * star a) = φ a * Qj - Qj * star (φ a) := by
    have hcalc : (2 ^ (n - 2)) • φ (a * Pj - Pj * star a) =
        (2 ^ (n - 2)) • (φ a * Qj - Qj * star (φ a)) := by
      calc
        (2 ^ (n - 2)) • φ (a * Pj - Pj * star a) =
            φ ((2 ^ (n - 2)) • (a * Pj - Pj * star a)) := (hadd.map_nsmul _ _).symm
        _ = φ (starLiePoly n (starLieTuple n a Pj 1)) := by
          rw [starLiePoly_starLieTuple_proj_one hn a hPj]
        _ = starLiePoly n (starLieTuple n (φ a) Qj 1) := by
          simpa only [hunital] using hbullet a Pj 1 (one_mem_triple P₁)
        _ = (2 ^ (n - 2)) • (φ a * Qj - Qj * star (φ a)) :=
          starLiePoly_starLieTuple_proj_one hn (φ a) hQj
    have heq := eq_of_two_pow_nsmul_eq (n - 2) hcalc
    rwa [hadd.map_sub] at heq
  refine eq_of_nsmul_eq (by decide : (2 : ℕ) ≠ 0) ?_
  calc
    (2 : ℕ) • φ (a * Pj) =
        (φ (a * Pj) + φ (Pj * star a)) + (φ (a * Pj) - φ (Pj * star a)) := by
      rw [two_nsmul]; abel
    _ = (φ a * Qj + Qj * star (φ a)) + (φ a * Qj - Qj * star (φ a)) := by rw [hsum, hdiff]
    _ = (2 : ℕ) • (φ a * Qj) := by rw [two_nsmul]; abel

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators preserves left multiplication by each Peirce projection $P_j$. -/
theorem map_peirceProj_mul (j : Fin 2) (a : A) :
    φ (peirceProj P₁ j * a) = φ (peirceProj P₁ j) * φ a := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hPj : IsSelfAdjoint (peirceProj P₁ j) :=
    (isStarProjection_peirceProj hP₁.isStarProjection j).isSelfAdjoint
  have hQj : IsSelfAdjoint (φ (peirceProj P₁ j)) :=
    (isStarProjection_map_peirceProj hP₁.isStarProjection hn hsmul hbij.2 hunital hbullet
      j).isSelfAdjoint
  calc
    φ (peirceProj P₁ j * a) = φ (star (star a * peirceProj P₁ j)) := by
      rw [star_mul, hPj.star_eq, star_star]
    _ = star (φ (star a * peirceProj P₁ j)) := hadd.map_star _
    _ = star (φ (star a) * φ (peirceProj P₁ j)) := by
      rw [map_mul_peirceProj hP₁ hspade hn hsmul hbij hunital hbullet j (star a)]
    _ = φ (peirceProj P₁ j) * φ a := by
      rw [hadd.map_star, star_mul, hQj.star_eq, star_star]

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators preserves both left and right multiplication by each Peirce projection $P_j$. -/
theorem map_peirceProj_mul_and_mul_peirceProj (j : Fin 2) (a : A) :
    φ (peirceProj P₁ j * a) = φ (peirceProj P₁ j) * φ a ∧
      φ (a * peirceProj P₁ j) = φ a * φ (peirceProj P₁ j) :=
  ⟨map_peirceProj_mul hP₁ hspade hn hsmul hbij hunital hbullet j a,
    map_mul_peirceProj hP₁ hspade hn hsmul hbij hunital hbullet j a⟩

private lemma map_peirceComp_eq (j k : Fin 2) (x : A) :
    φ (peirceComp P₁ j k x) = peirceComp (φ P₁) j k (φ x) := by
  rw [peirceComp_def, peirceComp_def,
    map_mul_peirceProj hP₁ hspade hn hsmul hbij hunital hbullet k,
    map_peirceProj_mul hP₁ hspade hn hsmul hbij hunital hbullet j,
    map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet j,
    map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet k]

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators maps the $(j, k)$-Peirce subspace of $P_1$ into the $(j, k)$-Peirce subspace of
$\varphi(P_1)$. -/
theorem map_mem_peirceSet_of_starLiePoly {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k) :
    φ x ∈ peirceSet (φ P₁) j k := by
  have hcomp : peirceComp P₁ j k x = x := peirceComp_of_mem_peirceSet hP₁.isStarProjection hx
  rw [← hcomp, map_peirceComp_eq hP₁ hspade hn hsmul hbij hunital hbullet j k x]
  exact peirceComp_mem_peirceSet (φ P₁) j k (φ x)

/-- Set-image form of Peirce subspace preservation: $\varphi(A_{jk}) \subseteq A'_{jk}$ for all
$j, k \in \mathrm{Fin}\, 2$. -/
theorem image_peirceSet_subset_of_starLiePoly (j k : Fin 2) :
    φ '' peirceSet P₁ j k ⊆ peirceSet (φ P₁) j k := by
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hx

/-- For distinct indices $j \ne k$, any complex-homogeneous bijective unital map
$\varphi : A \to A'$ between unital $C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples
with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with
trivial right sandwich annihilators is multiplicative on products $A_{jj} A_{jk}$. -/
theorem map_mul_diag_offDiag {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j j) (hb : b ∈ peirceSet P₁ j k) :
    φ (a * b) = φ a * φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hP' : IsStarProjection (φ P₁) :=
    isStarProjection_map_proj hP hn hsmul hbij.2 hunital hbullet
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hφa : φ a ∈ peirceSet (φ P₁) j j :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet ha
  have hφb : φ b ∈ peirceSet (φ P₁) j k :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hb
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlieA : starLie a b = a * b := by
      rw [starLie_def, mul_eq_zero_of_mem_peirceSet_of_ne hP hjk.symm hb (star_mem_peirceSet hP ha),
        sub_zero]
    have hlieA' : starLie (φ a) (φ b) = φ a * φ b := by
      rw [starLie_def,
        mul_eq_zero_of_mem_peirceSet_of_ne hP' hjk.symm hφb (star_mem_peirceSet hP' hφa), sub_zero]
    rw [← hlieA, map_starLie_of_hbullet_two hbullet a b, hlieA']
  · have hstep : ∀ {x : A}, x ∈ peirceSet P₁ j j →
        φ (x * b) - star (φ (x * b)) = φ x * φ b - star (φ x * φ b) := fun {x} hx ↦ by
      have hφx : φ x ∈ peirceSet (φ P₁) j j :=
        map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hx
      calc
        φ (x * b) - star (φ (x * b)) = φ (x * b - star (x * b)) := by
          rw [hadd.map_sub, hadd.map_star]
        _ = φ (starLiePoly n (starLieTuple n x b (peirceProj P₁ k))) := by
          rw [starLiePoly_starLieTuple_diag_mul_offDiag hn3 hP hjk hx hb]
        _ = starLiePoly n (starLieTuple n (φ x) (φ b) (peirceProj (φ P₁) k)) := by
          rw [hbullet x b (peirceProj P₁ k) (peirceProj_mem_triple P₁ k),
            map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet k]
        _ = φ x * φ b - star (φ x * φ b) :=
          starLiePoly_starLieTuple_diag_mul_offDiag hn3 hP' hjk hφx hφb
    refine eq_of_sub_star_eq_and_I_smul (hstep ha) ?_
    have hIa := hstep (smul_mem_peirceSet Complex.I ha)
    rwa [smul_mul_assoc, hsmul Complex.I (a * b), hsmul Complex.I a, smul_mul_assoc] at hIa

/-- For distinct indices $j \ne k$, any complex-homogeneous bijective unital map
$\varphi : A \to A'$ between unital $C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples
with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with
trivial right sandwich annihilators is multiplicative on products $A_{jk} A_{kk}$. -/
theorem map_mul_offDiag_diag {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k k) :
    φ (a * b) = φ a * φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  calc
    φ (a * b) = φ (star (star b * star a)) := by rw [star_mul, star_star, star_star]
    _ = star (φ (star b * star a)) := hadd.map_star _
    _ = star (φ (star b) * φ (star a)) := by
      rw [map_mul_diag_offDiag hP₁ hspade hn hsmul hbij hunital hbullet hjk.symm
        (star_mem_peirceSet hP hb) (star_mem_peirceSet hP ha)]
    _ = φ a * φ b := by rw [hadd.map_star, hadd.map_star, star_mul, star_star, star_star]

/-- For distinct indices $j \ne k$, any complex-homogeneous bijective unital map
$\varphi : A \to A'$ between unital $C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples
with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with
trivial right sandwich annihilators is multiplicative on products $A_{jk} A_{kj}$. -/
theorem map_mul_offDiag_offDiag {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k j) :
    φ (a * b) = φ a * φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hP' : IsStarProjection (φ P₁) :=
    isStarProjection_map_proj hP hn hsmul hbij.2 hunital hbullet
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hφa : φ a ∈ peirceSet (φ P₁) j k :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet ha
  have hφb : φ b ∈ peirceSet (φ P₁) k j :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hb
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [← starLie_offDiag_mul_offDiag hP hjk ha hb,
      map_starLie_of_hbullet_two hbullet a b,
      starLie_offDiag_mul_offDiag hP' hjk hφa hφb]
  · have hstep : ∀ {x : A}, x ∈ peirceSet P₁ j k →
        φ (x * b) - star (φ (x * b)) = φ x * φ b - star (φ x * φ b) := fun {x} hx ↦ by
      have hφx : φ x ∈ peirceSet (φ P₁) j k :=
        map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hx
      have hcalc : (2 ^ (n - 3)) • (φ (x * b) - star (φ (x * b))) =
          (2 ^ (n - 3)) • (φ x * φ b - star (φ x * φ b)) := by
        calc
          (2 ^ (n - 3)) • (φ (x * b) - star (φ (x * b))) =
              φ ((2 ^ (n - 3)) • (x * b - star (x * b))) := by
            rw [hadd.map_nsmul, hadd.map_sub, hadd.map_star]
          _ = φ (starLiePoly n (starLieTuple n x b (peirceProj P₁ j))) := by
            rw [starLiePoly_starLieTuple_offDiag_mul_offDiag hn3 hP hjk hx hb]
          _ = starLiePoly n (starLieTuple n (φ x) (φ b) (peirceProj (φ P₁) j)) := by
            rw [hbullet x b (peirceProj P₁ j) (peirceProj_mem_triple P₁ j),
              map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet j]
          _ = (2 ^ (n - 3)) • (φ x * φ b - star (φ x * φ b)) :=
            starLiePoly_starLieTuple_offDiag_mul_offDiag hn3 hP' hjk hφx hφb
      exact eq_of_two_pow_nsmul_eq (n - 3) hcalc
    refine eq_of_sub_star_eq_and_I_smul (hstep ha) ?_
    have hIa := hstep (smul_mem_peirceSet Complex.I ha)
    rwa [smul_mul_assoc, hsmul Complex.I (a * b), hsmul Complex.I a, smul_mul_assoc] at hIa

/-- Bundled three-case multiplicativity of $\varphi$ across off-diagonal Peirce products
$A_{jk} A_{kk}$, $A_{jj} A_{jk}$, and $A_{jk} A_{kj}$ for distinct indices $j \ne k$. -/
theorem map_mul_offDiag_triple {j k : Fin 2} (hjk : j ≠ k) :
    (∀ {a b : A}, a ∈ peirceSet P₁ j k → b ∈ peirceSet P₁ k k → φ (a * b) = φ a * φ b) ∧
      (∀ {a b : A}, a ∈ peirceSet P₁ j j → b ∈ peirceSet P₁ j k → φ (a * b) = φ a * φ b) ∧
      (∀ {a b : A}, a ∈ peirceSet P₁ j k → b ∈ peirceSet P₁ k j → φ (a * b) = φ a * φ b) :=
  ⟨fun ha hb ↦ map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk ha hb,
    fun ha hb ↦ map_mul_diag_offDiag hP₁ hspade hn hsmul hbij hunital hbullet hjk ha hb,
    fun ha hb ↦ map_mul_offDiag_offDiag hP₁ hspade hn hsmul hbij hunital hbullet hjk ha hb⟩

/-- On unital $C^*$-algebras, if $P_1 \in A$ is a nontrivial $*$-projection with trivial right
sandwich annihilators ($P_j A x = \{0\} \implies x = 0$) and $\varphi : A \to A'$ is a
complex-homogeneous bijective unital map commuting with $p_{n_*}$ ($2 \le n$) on tuples with
repeated tail in $\{P_1, 1 - P_1, 1\}$, then each image $\varphi(P_j)$ also has trivial right
sandwich annihilators in $A'$ ($\varphi(P_j) A' y = \{0\} \implies y = 0$). -/
theorem peirceProj_image_mul_eq_zero_imp_of_starLiePoly (j : Fin 2) (y : A')
    (hy : ∀ r : A', φ (peirceProj P₁ j) * r * y = 0) : y = 0 := by
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : j ≠ k := by fin_cases j <;> decide
  let P' : A' := φ P₁
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hP' : IsStarProjection P' :=
    isStarProjection_map_proj hP hn hsmul hbij.2 hunital hbullet
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hy' : ∀ r : A', peirceProj P' j * r * y = 0 := fun r ↦ by
    simpa only [map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet j] using hy r
  have hQjy : peirceProj P' j * y = 0 := by simpa only [mul_one] using hy' 1
  have hy_jj : peirceComp P' j j y = 0 := by rw [peirceComp_def, hQjy, zero_mul]
  have hy_jk : peirceComp P' j k y = 0 := by rw [peirceComp_def, hQjy, zero_mul]
  let y_kj : A' := peirceComp P' k j y
  let y_kk : A' := peirceComp P' k k y
  have hy_kj_mem : y_kj ∈ peirceSet P' k j := peirceComp_mem_peirceSet P' k j y
  have hy_kk_mem : y_kk ∈ peirceSet P' k k := peirceComp_mem_peirceSet P' k k y
  have hy_decomp : y = y_kj + y_kk := by
    have h4 := eq_sum_peirceComp_of_ne P' hjk y
    rw [hy_jj, hy_jk, add_zero, zero_add] at h4
    exact h4
  have hy_kj_zero : y_kj = 0 := by
    have hstar_mem : star y_kj ∈ peirceSet P' j k := star_mem_peirceSet hP' hy_kj_mem
    have hmul_y : star y_kj * y = 0 := by
      have h0 := hy' (star y_kj)
      rwa [peirceProj_mul_of_mem_peirceSet_eq_self hP' hstar_mem] at h0
    have hself : star y_kj * y_kj = 0 := by
      calc
        star y_kj * y_kj = star y_kj * (y_kj * peirceProj P' j + y_kk * peirceProj P' j) := by
          rw [mul_peirceProj_of_mem_peirceSet_eq_self hP' hy_kj_mem,
            mul_peirceProj_of_mem_peirceSet_of_ne hP' hjk.symm hy_kk_mem, add_zero]
        _ = star y_kj * y * peirceProj P' j := by rw [← add_mul, ← hy_decomp, mul_assoc]
        _ = 0 := by rw [hmul_y, zero_mul]
    exact star_mul_self_eq_zero.mp hself
  have hy_eq_kk : y = y_kk := by rw [hy_decomp, hy_kj_zero, zero_add]
  have hy_mem : y ∈ peirceSet P' k k := hy_eq_kk ▸ hy_kk_mem
  obtain ⟨x, hx⟩ := hbij.2 y
  let x_kk : A := peirceComp P₁ k k x
  have hx_kk_mem : x_kk ∈ peirceSet P₁ k k := peirceComp_mem_peirceSet P₁ k k x
  have hφx_kk : φ x_kk = y := by
    rw [map_peirceComp_eq hP₁ hspade hn hsmul hbij hunital hbullet k k x, hx,
      peirceComp_of_mem_peirceSet hP' hy_mem]
  have hx_kk_zero : x_kk = 0 := by
    refine hspade j x_kk fun s ↦ ?_
    let b_jk : A := peirceComp P₁ j k s
    have hb_mem : b_jk ∈ peirceSet P₁ j k := peirceComp_mem_peirceSet P₁ j k s
    have hφb_mem : φ b_jk ∈ peirceSet P' j k :=
      map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hb_mem
    have hprod_eq : peirceProj P₁ j * s * x_kk = b_jk * x_kk := by
      calc
        peirceProj P₁ j * s * x_kk = peirceProj P₁ j * s * (peirceProj P₁ k * x_kk) := by
          rw [peirceProj_mul_of_mem_peirceSet_eq_self hP hx_kk_mem]
        _ = b_jk * x_kk := by simp only [b_jk, peirceComp_def, mul_assoc]
    rw [hprod_eq]
    refine hbij.1 ?_
    rw [map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk hb_mem hx_kk_mem,
      hφx_kk, ← peirceProj_mul_of_mem_peirceSet_eq_self hP' hφb_mem, hy' (φ b_jk), hadd.map_zero]
  rw [← hφx_kk, hx_kk_zero, hadd.map_zero]

end WithoutClub

/-! ### 5. Diagonal multiplicativity and $*$-algebra isomorphism -/

section WithClub

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
  {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
  (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
  {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
  (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
  (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
  (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
    φ (starLiePoly n (starLieTuple n a b ξ)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
  (hclub : ∀ (j : Fin 2) (y : A'), (∀ r : A', φ (peirceProj P₁ j) * r * y = 0) → y = 0)

include hP₁ hspade hn hsmul hbij hunital hbullet hclub

/-- Any complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ such that both $P_j$ in $A$ and
$\varphi(P_j)$ in $A'$ have trivial right sandwich annihilators is multiplicative on each diagonal
Peirce subspace $A_{jj}$. -/
theorem map_mul_same_diag_of_mem_peirceSet (j : Fin 2) {a b : A}
    (ha : a ∈ peirceSet P₁ j j) (hb : b ∈ peirceSet P₁ j j) :
    φ (a * b) = φ a * φ b := by
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : j ≠ k := by fin_cases j <;> decide
  let P' : A' := φ P₁
  have hP' : IsStarProjection P' :=
    isStarProjection_map_proj hP₁.isStarProjection hn hsmul hbij.2 hunital hbullet
  have hφab : φ (a * b) ∈ peirceSet P' j j :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet
      (mul_mem_peirceSet ha hb)
  have hφa : φ a ∈ peirceSet (φ P₁) j j :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet ha
  have hφb : φ b ∈ peirceSet (φ P₁) j j :=
    map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hb
  have hdiff_mem : φ (a * b) - φ a * φ b ∈ peirceSet P' j j :=
    sub_mem_peirceSet hφab (mul_mem_peirceSet hφa hφb)
  suffices hsub : φ (a * b) - φ a * φ b = 0 from sub_eq_zero.mp hsub
  refine hclub k (φ (a * b) - φ a * φ b) fun r ↦ ?_
  obtain ⟨s, rfl⟩ := hbij.2 r
  let x_kj : A := peirceComp P₁ k j s
  have hx_kj : x_kj ∈ peirceSet P₁ k j := peirceComp_mem_peirceSet P₁ k j s
  have hsand : φ (peirceProj P₁ k) * φ s * (φ (a * b) - φ a * φ b) =
      φ x_kj * (φ (a * b) - φ a * φ b) := by
    calc
      φ (peirceProj P₁ k) * φ s * (φ (a * b) - φ a * φ b) =
          peirceProj P' k * φ s * (peirceProj P' j * (φ (a * b) - φ a * φ b)) := by
        rw [map_peirceProj_eq hP₁ hspade hn hbij hunital hbullet k,
          peirceProj_mul_of_mem_peirceSet_eq_self hP' hdiff_mem]
      _ = peirceComp P' k j (φ s) * (φ (a * b) - φ a * φ b) := by
        simp only [peirceComp_def, mul_assoc]
      _ = φ x_kj * (φ (a * b) - φ a * φ b) := by
        rw [map_peirceComp_eq hP₁ hspade hn hsmul hbij hunital hbullet k j s]
  have hprod : φ x_kj * φ (a * b) = φ x_kj * (φ a * φ b) := by
    calc
      φ x_kj * φ (a * b) = φ (x_kj * (a * b)) :=
        (map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk.symm hx_kj
          (mul_mem_peirceSet ha hb)).symm
      _ = φ ((x_kj * a) * b) := by rw [mul_assoc]
      _ = φ (x_kj * a) * φ b :=
        map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk.symm
          (mul_mem_peirceSet hx_kj ha) hb
      _ = (φ x_kj * φ a) * φ b := by
        rw [map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk.symm hx_kj ha]
      _ = φ x_kj * (φ a * φ b) := mul_assoc _ _ _
  rw [hsand, mul_sub, hprod, sub_self]

private lemma map_mul_of_mem_peirceSet {j k l m : Fin 2} {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ l m) :
    φ (a * b) = φ a * φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hP' : IsStarProjection (φ P₁) :=
    isStarProjection_map_proj hP hn hsmul hbij.2 hunital hbullet
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  by_cases hkl : k = l
  · subst hkl
    by_cases hjk : j = k
    · subst hjk
      by_cases hjm : j = m
      · subst hjm
        exact map_mul_same_diag_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub j
          ha hb
      · exact map_mul_diag_offDiag hP₁ hspade hn hsmul hbij hunital hbullet hjm ha hb
    · by_cases hkm : k = m
      · subst hkm
        exact map_mul_offDiag_diag hP₁ hspade hn hsmul hbij hunital hbullet hjk ha hb
      · have hmj : m = j := by fin_cases j <;> fin_cases k <;> fin_cases m <;> trivial
        subst hmj
        exact map_mul_offDiag_offDiag hP₁ hspade hn hsmul hbij hunital hbullet hjk ha hb
  · have hφa : φ a ∈ peirceSet (φ P₁) j k :=
      map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet ha
    have hφb : φ b ∈ peirceSet (φ P₁) l m :=
      map_mem_peirceSet_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hb
    rw [mul_eq_zero_of_mem_peirceSet_of_ne hP hkl ha hb, hadd.map_zero,
      mul_eq_zero_of_mem_peirceSet_of_ne hP' hkl hφa hφb]

private lemma map_mul_left_of_mem_peirceSet {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k)
    (b : A) : φ (x * b) = φ x * φ b := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hm := peirceComp_mem_peirceSet P₁
  calc
    φ (x * b) = φ (x * peirceComp P₁ 0 0 b + x * peirceComp P₁ 0 1 b +
        x * peirceComp P₁ 1 0 b + x * peirceComp P₁ 1 1 b) := by
      nth_rw 1 [eq_sum_peirceComp P₁ b]
      simp only [mul_add]
    _ = φ (x * peirceComp P₁ 0 0 b) + φ (x * peirceComp P₁ 0 1 b) +
          φ (x * peirceComp P₁ 1 0 b) + φ (x * peirceComp P₁ 1 1 b) := by
      rw [hadd.map_add, hadd.map_add, hadd.map_add]
    _ = φ x * φ (peirceComp P₁ 0 0 b) + φ x * φ (peirceComp P₁ 0 1 b) +
          φ x * φ (peirceComp P₁ 1 0 b) + φ x * φ (peirceComp P₁ 1 1 b) := by
      rw [map_mul_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub hx (hm 0 0 b),
        map_mul_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub hx (hm 0 1 b),
        map_mul_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub hx (hm 1 0 b),
        map_mul_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub hx (hm 1 1 b)]
    _ = φ x * (φ (peirceComp P₁ 0 0 b) + φ (peirceComp P₁ 0 1 b) +
          φ (peirceComp P₁ 1 0 b) + φ (peirceComp P₁ 1 1 b)) := by
      simp only [mul_add]
    _ = φ x * φ b := by
      rw [← hadd.map_add, ← hadd.map_add, ← hadd.map_add, ← eq_sum_peirceComp P₁ b]

/-- Every complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ such that both $P_j$ in $A$ and
$\varphi(P_j)$ in $A'$ have trivial right sandwich annihilators is a $\mathbb{C}$-linear
$*$-algebra isomorphism. -/
theorem isStarAlgIso_of_starLiePoly : IsStarAlgIso ℂ φ := by
  have hadd : IsStarAdditive φ := isStarAdditive_of_starLiePoly hP₁ hspade hn hbij hunital hbullet
  have hm := peirceComp_mem_peirceSet P₁
  have hmul : ∀ a b : A, φ (a * b) = φ a * φ b := fun a b ↦ by
    calc
      φ (a * b) = φ (peirceComp P₁ 0 0 a * b + peirceComp P₁ 0 1 a * b +
          peirceComp P₁ 1 0 a * b + peirceComp P₁ 1 1 a * b) := by
        nth_rw 1 [eq_sum_peirceComp P₁ a]
        simp only [add_mul]
      _ = φ (peirceComp P₁ 0 0 a * b) + φ (peirceComp P₁ 0 1 a * b) +
            φ (peirceComp P₁ 1 0 a * b) + φ (peirceComp P₁ 1 1 a * b) := by
        rw [hadd.map_add, hadd.map_add, hadd.map_add]
      _ = φ (peirceComp P₁ 0 0 a) * φ b + φ (peirceComp P₁ 0 1 a) * φ b +
            φ (peirceComp P₁ 1 0 a) * φ b + φ (peirceComp P₁ 1 1 a) * φ b := by
        rw [map_mul_left_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub
            (hm 0 0 a) b,
          map_mul_left_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub
            (hm 0 1 a) b,
          map_mul_left_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub
            (hm 1 0 a) b,
          map_mul_left_of_mem_peirceSet hP₁ hspade hn hsmul hbij hunital hbullet hclub
            (hm 1 1 a) b]
      _ = (φ (peirceComp P₁ 0 0 a) + φ (peirceComp P₁ 0 1 a) +
            φ (peirceComp P₁ 1 0 a) + φ (peirceComp P₁ 1 1 a)) * φ b := by
        simp only [add_mul]
      _ = φ a * φ b := by
        rw [← hadd.map_add, ← hadd.map_add, ← hadd.map_add, ← eq_sum_peirceComp P₁ a]
  exact isStarAlgIso_iff.mpr ⟨hbij, hadd.map_add, hmul, hsmul, hadd.map_star⟩

/-- Bundled `StarAlgEquiv` associated with a complex-homogeneous bijective unital map
$\varphi : A \to A'$ between unital $C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples
with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ such that
both $P_j$ in $A$ and $\varphi(P_j)$ in $A'$ have trivial right sandwich annihilators. -/
noncomputable def starAlgEquivOfStarLiePoly : A ≃⋆ₐ[ℂ] A' :=
  (isStarAlgIso_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hclub).toStarAlgEquiv

theorem starAlgEquivOfStarLiePoly_def :
    starAlgEquivOfStarLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hclub =
      (isStarAlgIso_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet
        hclub).toStarAlgEquiv := by
  rfl

@[simp, grind =]
theorem starAlgEquivOfStarLiePoly_apply (a : A) :
    starAlgEquivOfStarLiePoly hP₁ hspade hn hsmul hbij hunital hbullet hclub a = φ a := by
  rw [starAlgEquivOfStarLiePoly_def, IsStarAlgIso.toStarAlgEquiv_apply]

end WithClub

section ConsequenceOfSpade

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
  {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
  (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
  {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
  (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
  (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
  (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
    φ (starLiePoly n (starLieTuple n a b ξ)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))

include hP₁ hspade hn hsmul hbij hunital hbullet

/-- Every complex-homogeneous bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras commuting with $p_{n_*}$ ($2 \le n$) on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for a nontrivial $*$-projection $P_1 \in A$ with trivial right sandwich
annihilators is a $\mathbb{C}$-linear $*$-algebra isomorphism, without assuming a separate right
sandwich annihilator hypothesis on $\varphi(P_j)$ in $A'$. -/
theorem isStarAlgIso_of_starLiePoly_of_spade : IsStarAlgIso ℂ φ :=
  isStarAlgIso_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet
    (peirceProj_image_mul_eq_zero_imp_of_starLiePoly hP₁ hspade hn hsmul hbij hunital hbullet)

end ConsequenceOfSpade

end CStarAlgebra

end Papers.arxiv_2108_00025
