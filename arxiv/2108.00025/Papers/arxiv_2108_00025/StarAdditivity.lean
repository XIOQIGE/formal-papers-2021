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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Papers.arxiv_2108_00025.Defs

import Mathlib.Tactic.Abel

/-!
# $*$-Additivity of Multiplicative $*$-Lie-Type Maps on $C^*$-Algebras

This module proves that every bijective unital map $\varphi : A \to A'$ between unital
$C^*$-algebras preserving the $n$-ary $*$-Lie polynomial $p_{n_*}(a, b, \xi, \dots, \xi)$ across
$\xi \in \{P_1, 1 - P_1, 1\}$ for some nontrivial $*$-projection $P_1 \in A$ with trivial right
sandwich annihilators ($P_j A x = \{0\} \implies x = 0$) is $*$-additive, formalizing the first
half of Section 2 (`lines 99–407`) of Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira,
Henrique Guzzo Junior, and Bruno Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras*
(`arXiv:2108.00025`, `main.tex`).

All results are proved under standard Lean axioms for every arity $n \ge 2$: for $n \ge 3$ the
Peirce block extraction formulas from `Papers.arxiv_2108_00025.Defs` apply directly, whereas for
$n = 2$ evaluating the preservation condition at $\xi = 1$ yields preservation of the binary
$*$-Lie product $[a, b]_* = a b - b a^*$.

## Main declarations

* `StarRing.map_starLiePoly_starLieTuple_add_left_of_eq_add`,
  `StarRing.map_starLiePoly_starLieTuple_add_right_of_eq_add`,
  `StarRing.map_starLiePoly_starLieTuple_add_of_eq_add`: transfer of $\varphi(h) = \varphi(x) +
  \varphi(y)$ into slotwise additivity of $\varphi(p_{n_*}(h, z, \xi, \dots, \xi))$ and
  $\varphi(p_{n_*}(z, h, \xi, \dots, \xi))$ for $\xi \in \{P_1, 1 - P_1, 1\}$ on arbitrary
  $*$-rings.
* `StarRing.map_zero_of_surjective_of_map_one`: any surjective unital map between $*$-rings
  satisfying the $\{P_1, 1 - P_1, 1\}$ preservation identity maps $0$ to $0$.
* `CStarAlgebra.map_add_diag_of_mem_peirceSet`: additivity of $\varphi$ across opposite diagonal
  Peirce subspaces $A_{00}$ and $A_{11}$.
* `CStarAlgebra.map_add_offDiag_of_mem_peirceSet`: additivity of $\varphi$ across opposite
  off-diagonal Peirce subspaces $A_{01}$ and $A_{10}$.
* `CStarAlgebra.map_add_peirce_four`: additivity of $\varphi$ across all four Peirce subspaces
  $A_{00} \oplus A_{01} \oplus A_{10} \oplus A_{11}$.
* `CStarAlgebra.map_add_same_offDiag_of_mem_peirceSet`: additivity of $\varphi$ within each
  off-diagonal Peirce subspace $A_{jk}$ ($j \ne k$).
* `CStarAlgebra.map_add_same_diag_of_mem_peirceSet`: additivity of $\varphi$ within each diagonal
  Peirce subspace $A_{jj}$.
* `CStarAlgebra.isStarAdditive_of_starLiePoly`: $*$-additivity of $\varphi$ on the full
  $C^*$-algebra $A$.

## Source correspondence

* `main.tex`, Section 2 (`lines 103–407`):
  - Claim 2.2 (`\label{claim2}`, `lines 128–165`):
    `StarRing.map_starLiePoly_starLieTuple_add_left_of_eq_add`,
    `StarRing.map_starLiePoly_starLieTuple_add_right_of_eq_add`,
    `StarRing.map_starLiePoly_starLieTuple_add_of_eq_add`.
  - Claim 2.3 (`\label{claim3}`, `lines 167–172`):
    `StarRing.map_zero_of_surjective_of_map_one`.
  - Lemma 2.1 (`\label{lema1}`, `lines 175–209`):
    `CStarAlgebra.map_add_diag_of_mem_peirceSet`.
  - Lemma 2.2 (`\label{lema2}`, `lines 211–246`):
    `CStarAlgebra.map_add_offDiag_of_mem_peirceSet`.
  - Lemma 2.3 (`\label{lema3}`, `lines 248–285`):
    `CStarAlgebra.map_add_peirce_four`.
  - Lemma 2.4 (`\label{lema4}`, `lines 287–337`):
    `CStarAlgebra.map_add_same_offDiag_of_mem_peirceSet`.
  - Lemma 2.5 (`\label{lema5}`, `lines 339–385`):
    `CStarAlgebra.map_add_same_diag_of_mem_peirceSet`.
  - Theorem 2.1 (`\label{mainthm1}`, `lines 103–116` and `387–406`):
    `CStarAlgebra.isStarAdditive_of_starLiePoly`.

-/

public section

namespace Papers.arxiv_2108_00025

namespace StarRing

/-! ### 1. Slotwise additivity transfer and preservation of zero on $*$-rings -/

section StarRingClaims

variable {A A' : Type*} [Ring A] [StarRing A] [Ring A'] [StarRing A']

/-- If $\varphi : A \to A'$ commutes with $p_{n_*}$ on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for $2 \le n$ and satisfies $\varphi(h) = \varphi(x) + \varphi(y)$, then
$\varphi(p_{n_*}(h, z, \xi, \dots, \xi)) = \varphi(p_{n_*}(x, z, \xi, \dots, \xi)) +
\varphi(p_{n_*}(y, z, \xi, \dots, \xi))$ for every $z \in A$ and $\xi \in \{P_1, 1 - P_1, 1\}$. -/
theorem map_starLiePoly_starLieTuple_add_left_of_eq_add {P₁ : A} {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    {x y h : A} (hφ : φ h = φ x + φ y) (z : A) {ξ : A}
    (hξ : ξ ∈ ({P₁, 1 - P₁, 1} : Set A)) :
    φ (starLiePoly n (starLieTuple n h z ξ)) =
      φ (starLiePoly n (starLieTuple n x z ξ)) +
        φ (starLiePoly n (starLieTuple n y z ξ)) := by
  rw [hbullet h z ξ hξ, hφ, starLiePoly_starLieTuple_add_left hn, ← hbullet x z ξ hξ,
    ← hbullet y z ξ hξ]

/-- If $\varphi : A \to A'$ commutes with $p_{n_*}$ on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for $2 \le n$ and satisfies $\varphi(h) = \varphi(x) + \varphi(y)$, then
$\varphi(p_{n_*}(z, h, \xi, \dots, \xi)) = \varphi(p_{n_*}(z, x, \xi, \dots, \xi)) +
\varphi(p_{n_*}(z, y, \xi, \dots, \xi))$ for every $z \in A$ and $\xi \in \{P_1, 1 - P_1, 1\}$. -/
theorem map_starLiePoly_starLieTuple_add_right_of_eq_add {P₁ : A} {n : ℕ} (hn : 2 ≤ n)
    {φ : A → A'} (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    {x y h : A} (hφ : φ h = φ x + φ y) (z : A) {ξ : A}
    (hξ : ξ ∈ ({P₁, 1 - P₁, 1} : Set A)) :
    φ (starLiePoly n (starLieTuple n z h ξ)) =
      φ (starLiePoly n (starLieTuple n z x ξ)) +
        φ (starLiePoly n (starLieTuple n z y ξ)) := by
  rw [hbullet z h ξ hξ, hφ, starLiePoly_starLieTuple_add_right hn, ← hbullet z x ξ hξ,
    ← hbullet z y ξ hξ]

/-- If $\varphi : A \to A'$ commutes with $p_{n_*}$ on tuples with repeated tail in
$\{P_1, 1 - P_1, 1\}$ for $2 \le n$ and satisfies $\varphi(h) = \varphi(x) + \varphi(y)$, then
$\varphi$ distributes over $h$ in both the first and second slots of
$p_{n_*}(\cdot, \cdot, \xi, \dots, \xi)$ for every $z \in A$ and $\xi \in \{P_1, 1 - P_1, 1\}$. -/
theorem map_starLiePoly_starLieTuple_add_of_eq_add {P₁ : A} {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    {x y h : A} (hφ : φ h = φ x + φ y) (z : A) {ξ : A}
    (hξ : ξ ∈ ({P₁, 1 - P₁, 1} : Set A)) :
    φ (starLiePoly n (starLieTuple n h z ξ)) =
        φ (starLiePoly n (starLieTuple n x z ξ)) +
          φ (starLiePoly n (starLieTuple n y z ξ)) ∧
      φ (starLiePoly n (starLieTuple n z h ξ)) =
        φ (starLiePoly n (starLieTuple n z x ξ)) +
          φ (starLiePoly n (starLieTuple n z y ξ)) :=
  ⟨map_starLiePoly_starLieTuple_add_left_of_eq_add hn hbullet hφ z hξ,
    map_starLiePoly_starLieTuple_add_right_of_eq_add hn hbullet hφ z hξ⟩

/-- Every surjective unital map $\varphi : A \to A'$ between $*$-rings commuting with $p_{n_*}$ on
tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for $2 \le n$ satisfies $\varphi(0) = 0$. -/
theorem map_zero_of_surjective_of_map_one {P₁ : A} {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hsurj : Function.Surjective φ) (hunital : φ 1 = 1)
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ))) :
    φ 0 = 0 := by
  obtain ⟨x, hx⟩ := hsurj 0
  calc
    φ 0 = φ (starLiePoly n (starLieTuple n 0 x 1)) := by
      rw [starLiePoly_starLieTuple_zero_left hn]
    _ = starLiePoly n (starLieTuple n (φ 0) (φ x) (φ 1)) :=
      hbullet 0 x 1 (one_mem_triple P₁)
    _ = starLiePoly n (starLieTuple n (φ 0) 0 1) := by rw [hx, hunital]
    _ = 0 := starLiePoly_starLieTuple_zero_right hn (φ 0) 1

end StarRingClaims

end StarRing

namespace CStarAlgebra

open _root_.Papers.arxiv_2108_00025.StarRing

/-! ### 2. Private Peirce-block and $*$-Lie algebraic helpers -/

section PeirceCompRing

variable {A : Type*} [Ring A]

private lemma peirceComp_zero (P₁ : A) (j k : Fin 2) : peirceComp P₁ j k 0 = 0 := by
  rw [peirceComp_def, mul_zero, zero_mul]

private lemma peirceComp_add (P₁ : A) (j k : Fin 2) (x y : A) :
    peirceComp P₁ j k (x + y) = peirceComp P₁ j k x + peirceComp P₁ j k y := by
  simp only [peirceComp_def, mul_add, add_mul]

private lemma peirceComp_neg (P₁ : A) (j k : Fin 2) (x : A) :
    peirceComp P₁ j k (-x) = -peirceComp P₁ j k x := by
  simp only [peirceComp_def, mul_neg, neg_mul]

private lemma peirceComp_sub (P₁ : A) (j k : Fin 2) (x y : A) :
    peirceComp P₁ j k (x - y) = peirceComp P₁ j k x - peirceComp P₁ j k y := by
  simp only [peirceComp_def, mul_sub, sub_mul]

private lemma eq_sum_peirceComp_of_ne (P₁ : A) {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    x = peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x + peirceComp P₁ k k x := by
  calc
    x = (peirceProj P₁ j + peirceProj P₁ k) * x * (peirceProj P₁ j + peirceProj P₁ k) := by
      rw [peirceProj_add_of_ne P₁ hjk, one_mul, mul_one]
    _ = peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x + peirceComp P₁ k k x := by
      simp only [peirceComp_def, add_mul, mul_add]; abel

end PeirceCompRing

section PeirceAlgebraHelpers

variable {A : Type*} [Ring A] [StarRing A]

private lemma peirceComp_eq_zero_of_mem_peirceSet_of_ne {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k l m : Fin 2} (hne : (j, k) ≠ (l, m)) {x : A} (hx : x ∈ peirceSet P₁ l m) :
    peirceComp P₁ j k x = 0 := by
  rw [peirceComp_def]
  by_cases hjl : j = l
  · subst hjl
    rw [mul_assoc, mul_peirceProj_of_mem_peirceSet_of_ne hP₁
      (fun h ↦ hne (congrArg (Prod.mk j) h.symm)) hx, mul_zero]
  · rw [peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjl hx, zero_mul]

private lemma peirceComp_sub_star_of_mem_offDiag {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {u : A} (hu : u ∈ peirceSet P₁ k j) :
    peirceComp P₁ k j (u - star u) = u := by
  rw [peirceComp_sub, peirceComp_of_mem_peirceSet hP₁ hu,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).2)
      (star_mem_peirceSet hP₁ hu), sub_zero]

private lemma peirceComp_neg_add_star_of_mem_offDiag {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {u : A} (hu : u ∈ peirceSet P₁ k j) :
    peirceComp P₁ k j (-u + star u) = -u := by
  rw [peirceComp_add, peirceComp_neg, peirceComp_of_mem_peirceSet hP₁ hu,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).2)
      (star_mem_peirceSet hP₁ hu), add_zero]

private lemma peirceComp_add_eq_left {P₁ : A} (hP₁ : IsStarProjection P₁) {j k l m : Fin 2}
    (hne : (j, k) ≠ (l, m)) {x y : A} (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ l m) :
    peirceComp P₁ j k (x + y) = x := by
  rw [peirceComp_add, peirceComp_of_mem_peirceSet hP₁ hx,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne hy, add_zero]

private lemma peirceComp_add_eq_right {P₁ : A} (hP₁ : IsStarProjection P₁) {j k l m : Fin 2}
    (hne : (j, k) ≠ (l, m)) {x y : A} (hx : x ∈ peirceSet P₁ l m) (hy : y ∈ peirceSet P₁ j k) :
    peirceComp P₁ j k (x + y) = y := by
  rw [peirceComp_add, peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne hx,
    peirceComp_of_mem_peirceSet hP₁ hy, zero_add]

private lemma peirceComp_add_eq_zero {P₁ : A} (hP₁ : IsStarProjection P₁) (j k : Fin 2)
    {l₁ m₁ l₂ m₂ : Fin 2} (hne₁ : (j, k) ≠ (l₁, m₁)) (hne₂ : (j, k) ≠ (l₂, m₂))
    {x y : A} (hx : x ∈ peirceSet P₁ l₁ m₁) (hy : y ∈ peirceSet P₁ l₂ m₂) :
    peirceComp P₁ j k (x + y) = 0 := by
  rw [peirceComp_add, peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne₁ hx,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne₂ hy, add_zero]

private lemma peirceComp_diag_one_of_sub_eq {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {h u v : A}
    (hu : u ∈ peirceSet P₁ j j) (hv : v ∈ peirceSet P₁ k k)
    (hdiff : peirceComp P₁ j j h - peirceComp P₁ k k h = u - v) :
    peirceComp P₁ j j h = u := by
  have hne : (j, j) ≠ (k, k) := fun e ↦ hjk (Prod.mk.inj e).1
  have heq := congrArg (peirceComp P₁ j j) hdiff
  rwa [peirceComp_sub, peirceComp_sub,
    peirceComp_of_mem_peirceSet hP₁ (peirceComp_mem_peirceSet P₁ j j h),
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne (peirceComp_mem_peirceSet P₁ k k h),
    peirceComp_of_mem_peirceSet hP₁ hu,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne hv, sub_zero, sub_zero] at heq

private lemma peirceComp_diag_pair_of_sub_eq {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {h u v : A}
    (hu : u ∈ peirceSet P₁ j j) (hv : v ∈ peirceSet P₁ k k)
    (hdiff : peirceComp P₁ j j h - peirceComp P₁ k k h = u - v) :
    peirceComp P₁ j j h = u ∧ peirceComp P₁ k k h = v :=
  ⟨peirceComp_diag_one_of_sub_eq hP₁ hjk hu hv hdiff,
    peirceComp_diag_one_of_sub_eq hP₁ hjk.symm hv hu (by rw [← neg_sub, hdiff, neg_sub])⟩

private lemma eq_zero_of_forall_offDiag_mul_eq_zero {P₁ : A} (hP₁ : IsStarProjection P₁)
    (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
    (k : Fin 2) {j l : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j l)
    (hd : ∀ d ∈ peirceSet P₁ k j, d * x = 0) : x = 0 := by
  refine hspade k x fun r ↦ ?_
  calc
    peirceProj P₁ k * r * x = peirceProj P₁ k * r * (peirceProj P₁ j * x) := by
      rw [peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hx]
    _ = peirceComp P₁ k j r * x := by simp only [peirceComp_def, mul_assoc]
    _ = 0 := hd (peirceComp P₁ k j r) (peirceComp_mem_peirceSet P₁ k j r)

private lemma starLiePoly_starLieTuple_eq_zero_of_starLie_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {x y : A} (z : A) (hxy : starLie x y = 0) :
    starLiePoly n (starLieTuple n x y z) = 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, hxy]
  | succ m hm ih => rw [starLiePoly_starLieTuple_succ hm, ih, starLie_zero_left]

private lemma starLie_peirceProj_left_of_mem_diag {P₁ : A} (hP₁ : IsStarProjection P₁)
    (j l : Fin 2) {x : A} (hx : x ∈ peirceSet P₁ l l) :
    starLie (peirceProj P₁ j) x = 0 := by
  rw [starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq]
  by_cases hjl : j = l
  · subst hjl
    rw [peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hx,
      mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hx, sub_self]
  · rw [peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjl hx,
      mul_peirceProj_of_mem_peirceSet_of_ne hP₁ (Ne.symm hjl) hx, sub_zero]

private lemma peirceComp_starLie_peirceProj_left_same {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    peirceComp P₁ j k (starLie (peirceProj P₁ j) x) = peirceComp P₁ j k x := by
  rw [peirceComp_def, starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    mul_sub, sub_mul, ← mul_assoc (peirceProj P₁ j) (peirceProj P₁ j) x,
    peirceProj_mul_self hP₁ j, mul_assoc (peirceProj P₁ j) (x * peirceProj P₁ j) (peirceProj P₁ k),
    mul_assoc x (peirceProj P₁ j) (peirceProj P₁ k), peirceProj_mul_of_ne hP₁ hjk,
    mul_zero, mul_zero, sub_zero, peirceComp_def]

private lemma peirceComp_starLie_peirceProj_left_swap {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    peirceComp P₁ k j (starLie (peirceProj P₁ j) x) = -peirceComp P₁ k j x := by
  rw [peirceComp_def, starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    mul_sub, sub_mul, ← mul_assoc (peirceProj P₁ k) (peirceProj P₁ j) x,
    peirceProj_mul_of_ne hP₁ hjk.symm, zero_mul, zero_mul,
    mul_assoc (peirceProj P₁ k) (x * peirceProj P₁ j) (peirceProj P₁ j),
    mul_assoc x (peirceProj P₁ j) (peirceProj P₁ j), peirceProj_mul_self hP₁ j,
    ← mul_assoc, zero_sub, peirceComp_def]

private lemma peirceComp_offDiag_pair_of_starLie_eq_zero {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {h : A} (hoff : starLie (peirceProj P₁ j) h = 0) :
    peirceComp P₁ j k h = 0 ∧ peirceComp P₁ k j h = 0 :=
  ⟨by rw [← peirceComp_starLie_peirceProj_left_same hP₁ hjk h, hoff, peirceComp_zero], by
    have hneg := peirceComp_starLie_peirceProj_left_swap hP₁ hjk h
    rw [hoff, peirceComp_zero] at hneg; exact neg_eq_zero.mp hneg.symm⟩

private lemma starLie_peirceProj_right_of_mem_offDiag_ne {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {x : A} (hx : x ∈ peirceSet P₁ j k) :
    starLie x (peirceProj P₁ j) = 0 := by
  rw [starLie_def, mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk.symm hx,
    peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjk (star_mem_peirceSet hP₁ hx), sub_zero]

private lemma starLie_peirceProj_right_of_mem_offDiag_same {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k) :
    starLie x (peirceProj P₁ k) = x - star x := by
  rw [starLie_def, mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hx,
    peirceProj_mul_of_mem_peirceSet_eq_self hP₁ (star_mem_peirceSet hP₁ hx)]

private lemma peirceComp_starLie_peirceProj_right {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    peirceComp P₁ j k (starLie x (peirceProj P₁ k)) = peirceComp P₁ j k x := by
  rw [peirceComp_def, starLie_def, mul_sub, sub_mul,
    mul_assoc (peirceProj P₁ j) (x * peirceProj P₁ k) (peirceProj P₁ k),
    mul_assoc x (peirceProj P₁ k) (peirceProj P₁ k), peirceProj_mul_self hP₁ k,
    ← mul_assoc (peirceProj P₁ j) x (peirceProj P₁ k),
    ← mul_assoc (peirceProj P₁ j) (peirceProj P₁ k) (star x),
    peirceProj_mul_of_ne hP₁ hjk, zero_mul, zero_mul, sub_zero, peirceComp_def]

private lemma starLie_offDiag_left_of_mem_other_diag {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {d x : A} (hd : d ∈ peirceSet P₁ k j) (hx : x ∈ peirceSet P₁ k k) :
    starLie d x = 0 := by
  rw [starLie_def, mul_eq_zero_of_mem_peirceSet_of_ne hP₁ hjk hd hx,
    mul_eq_zero_of_mem_peirceSet_of_ne hP₁ hjk.symm hx (star_mem_peirceSet hP₁ hd), sub_zero]

private lemma peirceComp_starLie_offDiag_left {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {d : A} (hd : d ∈ peirceSet P₁ k j) (x : A) :
    peirceComp P₁ k j (starLie d x) = d * peirceComp P₁ j j x := by
  have hsd : star d ∈ peirceSet P₁ j k := star_mem_peirceSet hP₁ hd
  have h1 : peirceProj P₁ k * (d * x) * peirceProj P₁ j = d * peirceComp P₁ j j x := by
    rw [← mul_assoc (peirceProj P₁ k) d x, peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hd]
    nth_rw 1 [← mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hd]
    simp only [peirceComp_def, mul_assoc]
  have h2 : peirceProj P₁ k * (x * star d) * peirceProj P₁ j = 0 := by
    rw [mul_assoc (peirceProj P₁ k) (x * star d) (peirceProj P₁ j),
      mul_assoc x (star d) (peirceProj P₁ j),
      mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk.symm hsd, mul_zero, mul_zero]
  rw [peirceComp_def, starLie_def, mul_sub, sub_mul, h1, h2, sub_zero]

private lemma starLie_peirceProj_left_of_mem_offDiag {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {b : A} (hb : b ∈ peirceSet P₁ j k) :
    starLie (peirceProj P₁ j) b = b := by
  rw [starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hb,
    mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk.symm hb, sub_zero]

private lemma starLie_same_offDiag {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k)
    {a b : A} (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ j k) :
    starLie a b = -b * star a := by
  rw [starLie_def, mul_eq_zero_of_mem_peirceSet_of_ne hP₁ hjk.symm ha hb, zero_sub, neg_mul]

private lemma starLie_peirceProj_ne {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2}
    (hjk : j ≠ k) : starLie (peirceProj P₁ j) (peirceProj P₁ k) = 0 := by
  rw [starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    peirceProj_mul_of_ne hP₁ hjk, peirceProj_mul_of_ne hP₁ hjk.symm, sub_zero]

private lemma starLiePoly_starLieTuple_same_offDiag_peirceProj {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ j k) :
    starLiePoly n (starLieTuple n a b (peirceProj P₁ k)) = 0 := by
  have hprod : -b * star a ∈ peirceSet P₁ j j :=
    mul_mem_peirceSet (neg_mem_peirceSet hb) (star_mem_peirceSet hP₁ ha)
  induction n, hn using Nat.le_induction with
  | base =>
    rw [starLiePoly_starLieTuple_succ le_rfl, starLiePoly_starLieTuple_two,
      starLie_same_offDiag hP₁ hjk ha hb, starLie_def,
      mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk hprod,
      peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjk.symm (star_mem_peirceSet hP₁ hprod), sub_zero]
  | succ m hm ih => rw [starLiePoly_starLieTuple_succ (by omega), ih, starLie_zero_left]

end PeirceAlgebraHelpers

section ComplexPeirceHelpers

variable {A : Type*} [CStarAlgebra A]

private lemma two_mul_I_ne_zero : (2 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

private lemma starLie_I_smul_peirceProj {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    starLie (Complex.I • peirceProj P₁ j) x =
      (2 * Complex.I) • peirceComp P₁ j j x + Complex.I • peirceComp P₁ j k x +
        Complex.I • peirceComp P₁ k j x := by
  have hstarI : star (Complex.I : ℂ) = -Complex.I := by simp
  have hdecomp : peirceProj P₁ j * x + x * peirceProj P₁ j =
      (2 : ℕ) • peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x := by
    calc
      peirceProj P₁ j * x + x * peirceProj P₁ j =
          peirceProj P₁ j * x * (peirceProj P₁ j + peirceProj P₁ k) +
            (peirceProj P₁ j + peirceProj P₁ k) * x * peirceProj P₁ j := by
        rw [peirceProj_add_of_ne P₁ hjk, mul_one, one_mul]
      _ = (2 : ℕ) • peirceComp P₁ j j x + peirceComp P₁ j k x + peirceComp P₁ k j x := by
        simp only [peirceComp_def, mul_add, add_mul, two_nsmul]; abel
  rw [starLie_def, star_smul, hstarI, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    smul_mul_assoc, neg_smul, mul_neg, sub_neg_eq_add, mul_smul_comm, ← smul_add, hdecomp,
    smul_add, smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm Complex.I]
  push_cast; rfl

private lemma starLie_I_smul_peirceProj_of_mem_offDiag_left {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {u : A} (hu : u ∈ peirceSet P₁ j k) :
    starLie (Complex.I • peirceProj P₁ j) u = Complex.I • u := by
  rw [starLie_I_smul_peirceProj hP₁ hjk u,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).2) hu,
    peirceComp_of_mem_peirceSet hP₁ hu,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).1.symm) hu]
  simp only [smul_zero, zero_add, add_zero]

private lemma starLie_I_smul_peirceProj_of_mem_offDiag_right {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {u : A} (hu : u ∈ peirceSet P₁ k j) :
    starLie (Complex.I • peirceProj P₁ j) u = Complex.I • u := by
  rw [starLie_I_smul_peirceProj hP₁ hjk u,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).1) hu,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ (fun h ↦ hjk (Prod.mk.inj h).1) hu,
    peirceComp_of_mem_peirceSet hP₁ hu]
  simp only [smul_zero, zero_add, add_zero]

private lemma starLie_I_smul_sub_peirceProj {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    starLie (Complex.I • (peirceProj P₁ j - peirceProj P₁ k)) x =
      (2 * Complex.I) • (peirceComp P₁ j j x - peirceComp P₁ k k x) := by
  rw [smul_sub, starLie_sub_left, starLie_I_smul_peirceProj hP₁ hjk x,
    starLie_I_smul_peirceProj hP₁ hjk.symm x, smul_sub]; abel

end ComplexPeirceHelpers

/-! ### 3. Extraction helpers for $n = 2$ and $3 \le n$ -/

section ExtractionHelpers

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']

private lemma map_starLie_of_hbullet_two {P₁ : A} {φ : A → A'}
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly 2 (starLieTuple 2 a b ξ)) =
        starLiePoly 2 (starLieTuple 2 (φ a) (φ b) (φ ξ)))
    (a b : A) : φ (starLie a b) = starLie (φ a) (φ b) := by
  simpa only [starLiePoly_starLieTuple_two] using hbullet a b 1 (one_mem_triple P₁)

private lemma peirceComp_offDiag_eq_of_eq_add_ge_three {P₁ : A} (hP₁ : IsStarProjection P₁)
    {n : ℕ} (hn3 : 3 ≤ n) {φ : A → A'} (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    {j k : Fin 2} (hjk : j ≠ k) {x y h u : A} (hφ : φ h = φ x + φ y)
    (hu : u ∈ peirceSet P₁ k j) (hx : peirceComp P₁ k j x = u)
    (hy : peirceComp P₁ k j y = 0) :
    peirceComp P₁ k j h = u := by
  have hn : 2 ≤ n := by omega
  have hξ : peirceProj P₁ j ∈ ({P₁, 1 - P₁, 1} : Set A) := peirceProj_mem_triple P₁ j
  have hadd := map_starLiePoly_starLieTuple_add_right_of_eq_add hn hbullet hφ (peirceProj P₁ j) hξ
  rw [starLiePoly_starLieTuple_peirceProj_self hn3 hP₁ hjk h,
    starLiePoly_starLieTuple_peirceProj_self hn3 hP₁ hjk x,
    starLiePoly_starLieTuple_peirceProj_self hn3 hP₁ hjk y, hx, hy,
    neg_zero, star_zero, add_zero, hzero, add_zero] at hadd
  have heq := congrArg (peirceComp P₁ k j) (hinj hadd)
  rw [peirceComp_neg_add_star_of_mem_offDiag hP₁ hjk (peirceComp_mem_peirceSet P₁ k j h),
    peirceComp_neg_add_star_of_mem_offDiag hP₁ hjk hu] at heq
  exact neg_inj.mp heq

private lemma peirceComp_diag_eq_of_eq_add_ge_three {P₁ : A} (hP₁ : IsStarProjection P₁)
    (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
    {n : ℕ} (hn3 : 3 ≤ n) {φ : A → A'} (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))
    {j k : Fin 2} (hjk : j ≠ k) {x y h u : A} (hφ : φ h = φ x + φ y)
    (hu : u ∈ peirceSet P₁ j j) (hx : peirceComp P₁ j j x = u)
    (hy : peirceComp P₁ j j y = 0) :
    peirceComp P₁ j j h = u := by
  have hn : 2 ≤ n := by omega
  have hξ : peirceProj P₁ j ∈ ({P₁, 1 - P₁, 1} : Set A) := peirceProj_mem_triple P₁ j
  suffices hsub : peirceComp P₁ j j h - u = 0 from sub_eq_zero.mp hsub
  refine eq_zero_of_forall_offDiag_mul_eq_zero hP₁ hspade k
    (sub_mem_peirceSet (peirceComp_mem_peirceSet P₁ j j h) hu) fun d hd ↦ ?_
  have hadd := map_starLiePoly_starLieTuple_add_right_of_eq_add hn hbullet hφ d hξ
  rw [starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP₁ hjk hd h,
    starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP₁ hjk hd x,
    starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP₁ hjk hd y, hx, hy,
    mul_zero, star_zero, sub_zero, hzero, add_zero] at hadd
  have heq := congrArg (peirceComp P₁ k j) (hinj hadd)
  rw [peirceComp_sub_star_of_mem_offDiag hP₁ hjk
      (mul_mem_peirceSet hd (peirceComp_mem_peirceSet P₁ j j h)),
    peirceComp_sub_star_of_mem_offDiag hP₁ hjk (mul_mem_peirceSet hd hu)] at heq
  rw [mul_sub, heq, sub_self]

private lemma peirceComp_offDiag_eq_of_eq_add_two {P₁ : A} (hP₁ : IsStarProjection P₁)
    {φ : A → A'} (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hlie : ∀ a b : A, φ (starLie a b) = starLie (φ a) (φ b))
    {j k : Fin 2} (hjk : j ≠ k) {u v h : A} (hφ : φ h = φ u + φ v)
    (hu : u ∈ peirceSet P₁ j k) (hv : v ∈ peirceSet P₁ k j) :
    peirceComp P₁ j k h = u := by
  have hcalc : φ (starLie h (peirceProj P₁ k)) = φ (starLie u (peirceProj P₁ k)) := by
    rw [hlie, hφ, starLie_add_left, ← hlie, ← hlie,
      starLie_peirceProj_right_of_mem_offDiag_ne hP₁ hjk.symm hv, hzero, add_zero]
  have heq := congrArg (peirceComp P₁ j k) (hinj hcalc)
  rwa [peirceComp_starLie_peirceProj_right hP₁ hjk h,
    peirceComp_starLie_peirceProj_right hP₁ hjk u, peirceComp_of_mem_peirceSet hP₁ hu] at heq

private lemma peirceComp_diag_eq_of_eq_add_two {P₁ : A} (hP₁ : IsStarProjection P₁)
    (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
    {φ : A → A'} (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hlie : ∀ a b : A, φ (starLie a b) = starLie (φ a) (φ b))
    {j k : Fin 2} (hjk : j ≠ k) {u v h : A} (hφ : φ h = φ u + φ v)
    (hu : u ∈ peirceSet P₁ j j) (hv : v ∈ peirceSet P₁ k k) :
    peirceComp P₁ j j h = u := by
  suffices hsub : peirceComp P₁ j j h - u = 0 from sub_eq_zero.mp hsub
  refine eq_zero_of_forall_offDiag_mul_eq_zero hP₁ hspade k
    (sub_mem_peirceSet (peirceComp_mem_peirceSet P₁ j j h) hu) fun d hd ↦ ?_
  have hcalc : φ (starLie d h) = φ (starLie d u) := by
    rw [hlie, hφ, starLie_add_right, ← hlie, ← hlie,
      starLie_offDiag_left_of_mem_other_diag hP₁ hjk hd hv, hzero, add_zero]
  have heq := congrArg (peirceComp P₁ k j) (hinj hcalc)
  rw [peirceComp_starLie_offDiag_left hP₁ hjk hd h,
    peirceComp_starLie_offDiag_left hP₁ hjk hd u, peirceComp_of_mem_peirceSet hP₁ hu] at heq
  rw [mul_sub, heq, sub_self]

private lemma mem_peirceSet_offDiag_of_eq_add_two {P₁ : A} (hP₁ : IsStarProjection P₁)
    {φ : A → A'} (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hlie : ∀ a b : A, φ (starLie a b) = starLie (φ a) (φ b))
    {j k : Fin 2} (hjk : j ≠ k) {a b h : A} (hh : φ h = φ a + φ b)
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ j k) :
    h ∈ peirceSet P₁ j k := by
  have hne_jj : (j, j) ≠ (j, k) := fun e ↦ hjk (Prod.mk.inj e).2
  have hne_kk : (k, k) ≠ (j, k) := fun e ↦ hjk (Prod.mk.inj e).1.symm
  have hdiag_van : ∀ {u : A}, u ∈ peirceSet P₁ j k →
      starLie (Complex.I • (peirceProj P₁ j - peirceProj P₁ k)) u = 0 := fun {u} hu ↦ by
    rw [starLie_I_smul_sub_peirceProj hP₁ hjk u,
      peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne_jj hu,
      peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne_kk hu, sub_zero, smul_zero]
  have hdiag_h : starLie (Complex.I • (peirceProj P₁ j - peirceProj P₁ k)) h = 0 := by
    refine hinj ?_
    rw [hlie, hh, starLie_add_right, ← hlie, ← hlie, hdiag_van ha, hdiag_van hb, hzero, add_zero]
  rw [starLie_I_smul_sub_peirceProj hP₁ hjk h] at hdiag_h
  have hdiff0 : peirceComp P₁ j j h - peirceComp P₁ k k h = 0 - 0 := by
    rw [sub_zero]; exact (smul_eq_zero.mp hdiag_h).resolve_left two_mul_I_ne_zero
  obtain ⟨hjj_h, hkk_h⟩ := peirceComp_diag_pair_of_sub_eq hP₁ hjk
    (zero_mem_peirceSet P₁ j j) (zero_mem_peirceSet P₁ k k) hdiff0
  have hkj_h : peirceComp P₁ k j h = 0 := by
    have hcalc : starLie h (peirceProj P₁ j) = 0 := by
      refine hinj ?_
      rw [hlie, hh, starLie_add_left, ← hlie, ← hlie,
        starLie_peirceProj_right_of_mem_offDiag_ne hP₁ hjk ha,
        starLie_peirceProj_right_of_mem_offDiag_ne hP₁ hjk hb, hzero, add_zero]
    rw [← peirceComp_starLie_peirceProj_right hP₁ hjk.symm h, hcalc, peirceComp_zero]
  have hh_eq : h = peirceComp P₁ j k h := by
    nth_rw 1 [eq_sum_peirceComp_of_ne P₁ hjk h]
    rw [hjj_h, hkj_h, hkk_h, zero_add, add_zero, add_zero]
  rw [hh_eq]
  exact peirceComp_mem_peirceSet P₁ j k h

private lemma peirceComp_other_diag_eq_zero_of_eq_add_two {P₁ : A} (hP₁ : IsStarProjection P₁)
    {φ : A → A'} (hinj : Function.Injective φ)
    (hlie : ∀ a b : A, φ (starLie a b) = starLie (φ a) (φ b))
    {j k : Fin 2} (hjk : j ≠ k) {a b u v h w : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k j)
    (hu : u ∈ peirceSet P₁ j k) (hv : v ∈ peirceSet P₁ k j)
    (hIu : Complex.I • u = a) (hIv : Complex.I • v = b)
    (hh : φ h = φ u + φ v) (hw : φ w = φ a + φ b)
    (hh_jk : peirceComp P₁ j k h = u) (hh_kj : peirceComp P₁ k j h = v) :
    peirceComp P₁ k k w = 0 := by
  have hw_eq : w = (2 * Complex.I) • peirceComp P₁ j j h + a + b := by
    refine hinj (hw.trans ?_)
    have hcalc : φ (starLie (Complex.I • peirceProj P₁ j) h) = φ a + φ b := by
      rw [hlie, hh, starLie_add_right, ← hlie, ← hlie,
        starLie_I_smul_peirceProj_of_mem_offDiag_left hP₁ hjk hu,
        starLie_I_smul_peirceProj_of_mem_offDiag_right hP₁ hjk hv, hIu, hIv]
    rw [starLie_I_smul_peirceProj hP₁ hjk h, hh_jk, hh_kj, hIu, hIv] at hcalc
    exact hcalc.symm
  have hne_jj : (k, k) ≠ (j, j) := fun e ↦ hjk (Prod.mk.inj e).1.symm
  have hne_jk : (k, k) ≠ (j, k) := fun e ↦ hjk (Prod.mk.inj e).1.symm
  have hne_kj : (k, k) ≠ (k, j) := fun e ↦ hjk (Prod.mk.inj e).2.symm
  rw [hw_eq, peirceComp_add, peirceComp_add,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne_jj
      (smul_mem_peirceSet _ (peirceComp_mem_peirceSet P₁ j j h)),
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne_jk ha,
    peirceComp_eq_zero_of_mem_peirceSet_of_ne hP₁ hne_kj hb, add_zero, add_zero]

end ExtractionHelpers

/-! ### 4. Additivity on Peirce blocks and $*$-additivity on $C^*$-algebras -/

section StarAdditivity

variable {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
  {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
  (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
  {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
  (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
  (hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
    φ (starLiePoly n (starLieTuple n a b ξ)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)))

include hP₁ hspade hn hbij hunital hbullet

/-- Any bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial
$*$-projection $P_1$ with trivial right sandwich annihilators is additive across the opposite
diagonal Peirce subspaces $A_{00}$ and $A_{11}$. -/
theorem map_add_diag_of_mem_peirceSet {a₁₁ b₂₂ : A} (ha : a₁₁ ∈ peirceSet P₁ 0 0)
    (hb : b₂₂ ∈ peirceSet P₁ 1 1) : φ (a₁₁ + b₂₂) = φ a₁₁ + φ b₂₂ := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨h, hh⟩ := hbij.2 (φ a₁₁ + φ b₂₂)
  suffices h_eq : h = a₁₁ + b₂₂ by rwa [← h_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlie := map_starLie_of_hbullet_two hbullet
    have h_off : starLie (peirceProj P₁ 0) h = 0 := hbij.1 <| by
      rw [hlie, hh, starLie_add_right, ← hlie, ← hlie,
        starLie_peirceProj_left_of_mem_diag hP 0 0 ha,
        starLie_peirceProj_left_of_mem_diag hP 0 1 hb, hzero, add_zero]
    obtain ⟨hh01, hh10⟩ := peirceComp_offDiag_pair_of_starLie_eq_zero hP h01 h_off
    have hh00 := peirceComp_diag_eq_of_eq_add_two hP hspade hbij.1 hzero hlie h01 hh ha hb
    have hh11 := peirceComp_diag_eq_of_eq_add_two hP hspade hbij.1 hzero hlie h01.symm
      (hh.trans (add_comm _ _)) hb ha
    rw [eq_sum_peirceComp P₁ h, hh00, hh01, hh10, hh11, add_zero, add_zero]
  · have hh10 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01 hh
      (zero_mem_peirceSet P₁ 1 0) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    have hh01 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01.symm hh
      (zero_mem_peirceSet P₁ 0 1) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    have hh00 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01 hh ha
      (peirceComp_of_mem_peirceSet hP ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    have hh11 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01.symm
      (hh.trans (add_comm _ _)) hb (peirceComp_of_mem_peirceSet hP hb)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
    rw [eq_sum_peirceComp P₁ h, hh00, hh01, hh10, hh11, add_zero, add_zero]

/-- Any bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial
$*$-projection $P_1$ with trivial right sandwich annihilators is additive across the opposite
off-diagonal Peirce subspaces $A_{01}$ and $A_{10}$. -/
theorem map_add_offDiag_of_mem_peirceSet {a₁₂ b₂₁ : A} (ha : a₁₂ ∈ peirceSet P₁ 0 1)
    (hb : b₂₁ ∈ peirceSet P₁ 1 0) : φ (a₁₂ + b₂₁) = φ a₁₂ + φ b₂₁ := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlie := map_starLie_of_hbullet_two hbullet
    let u₁₂ : A := (-Complex.I) • a₁₂
    let v₂₁ : A := (-Complex.I) • b₂₁
    have hu : u₁₂ ∈ peirceSet P₁ 0 1 := smul_mem_peirceSet (-Complex.I) ha
    have hv : v₂₁ ∈ peirceSet P₁ 1 0 := smul_mem_peirceSet (-Complex.I) hb
    have hIu : Complex.I • u₁₂ = a₁₂ := by
      simp only [u₁₂, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hIv : Complex.I • v₂₁ = b₂₁ := by
      simp only [v₂₁, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    obtain ⟨h, hh⟩ := hbij.2 (φ u₁₂ + φ v₂₁)
    obtain ⟨w, hw⟩ := hbij.2 (φ a₁₂ + φ b₂₁)
    suffices hw_eq : w = a₁₂ + b₂₁ by rwa [← hw_eq]
    have hh01 := peirceComp_offDiag_eq_of_eq_add_two hP hbij.1 hzero hlie h01 hh hu hv
    have hh10 := peirceComp_offDiag_eq_of_eq_add_two hP hbij.1 hzero hlie h01.symm
      (hh.trans (add_comm _ _)) hv hu
    have hw01 := peirceComp_offDiag_eq_of_eq_add_two hP hbij.1 hzero hlie h01 hw ha hb
    have hw10 := peirceComp_offDiag_eq_of_eq_add_two hP hbij.1 hzero hlie h01.symm
      (hw.trans (add_comm _ _)) hb ha
    have hw11 := peirceComp_other_diag_eq_zero_of_eq_add_two hP hbij.1 hlie h01 ha hb hu hv hIu
      hIv hh hw hh01 hh10
    have hw00 := peirceComp_other_diag_eq_zero_of_eq_add_two hP hbij.1 hlie h01.symm hb ha hv hu
      hIv hIu (hh.trans (add_comm _ _)) (hw.trans (add_comm _ _)) hh10 hh01
    rw [eq_sum_peirceComp P₁ w, hw00, hw01, hw10, hw11, zero_add, add_zero]
  · obtain ⟨h, hh⟩ := hbij.2 (φ a₁₂ + φ b₂₁)
    suffices h_eq : h = a₁₂ + b₂₁ by rwa [← h_eq]
    have hh10 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01
      (hh.trans (add_comm _ _)) hb (peirceComp_of_mem_peirceSet hP hb)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
    have hh01 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01.symm hh
      ha (peirceComp_of_mem_peirceSet hP ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    have hh00 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01 hh
      (zero_mem_peirceSet P₁ 0 0) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    have hh11 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01.symm
      hh (zero_mem_peirceSet P₁ 1 1) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (by decide) hb)
    rw [eq_sum_peirceComp P₁ h, hh00, hh01, hh10, hh11, zero_add, add_zero]

/-- Any bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial
$*$-projection $P_1$ with trivial right sandwich annihilators is additive across all four Peirce
subspaces $A_{00}$, $A_{01}$, $A_{10}$, and $A_{11}$. -/
theorem map_add_peirce_four {a₁₁ b₁₂ c₂₁ d₂₂ : A} (ha : a₁₁ ∈ peirceSet P₁ 0 0)
    (hb : b₁₂ ∈ peirceSet P₁ 0 1) (hc : c₂₁ ∈ peirceSet P₁ 1 0)
    (hd : d₂₂ ∈ peirceSet P₁ 1 1) :
    φ (a₁₁ + b₁₂ + c₂₁ + d₂₂) = φ a₁₁ + φ b₁₂ + φ c₂₁ + φ d₂₂ := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨h, hh0⟩ := hbij.2 (φ a₁₁ + φ b₁₂ + φ c₂₁ + φ d₂₂)
  have hh : φ h = φ (a₁₁ + d₂₂) + φ (b₁₂ + c₂₁) := by
    rw [hh0, map_add_diag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet ha hd,
      map_add_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet hb hc]; abel
  suffices h_eq : h = a₁₁ + b₁₂ + c₂₁ + d₂₂ by rwa [← h_eq]
  have had_00 := peirceComp_add_eq_left hP (by decide) ha hd
  have had_11 := peirceComp_add_eq_right hP (by decide) ha hd
  have had_01 := peirceComp_add_eq_zero hP 0 1 (by decide) (by decide) ha hd
  have had_10 := peirceComp_add_eq_zero hP 1 0 (by decide) (by decide) ha hd
  have hbc_00 := peirceComp_add_eq_zero hP 0 0 (by decide) (by decide) hb hc
  have hbc_11 := peirceComp_add_eq_zero hP 1 1 (by decide) (by decide) hb hc
  have hbc_01 := peirceComp_add_eq_left hP (by decide) hb hc
  have hbc_10 := peirceComp_add_eq_right hP (by decide) hb hc
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlie := map_starLie_of_hbullet_two hbullet
    have hoff : starLie (peirceProj P₁ 0) h = starLie (peirceProj P₁ 0) (b₁₂ + c₂₁) := hbij.1 <| by
      rw [hlie, hh, starLie_add_right, ← hlie, ← hlie, starLie_add_right,
        starLie_peirceProj_left_of_mem_diag hP 0 0 ha,
        starLie_peirceProj_left_of_mem_diag hP 0 1 hd, add_zero, hzero, zero_add]
    have hh01 : peirceComp P₁ 0 1 h = b₁₂ := by
      have heq := congrArg (peirceComp P₁ 0 1) hoff
      rwa [peirceComp_starLie_peirceProj_left_same hP h01 h,
        peirceComp_starLie_peirceProj_left_same hP h01 (b₁₂ + c₂₁), hbc_01] at heq
    have hh10 : peirceComp P₁ 1 0 h = c₂₁ := by
      have heq := congrArg (peirceComp P₁ 1 0) hoff
      rw [peirceComp_starLie_peirceProj_left_swap hP h01 h,
        peirceComp_starLie_peirceProj_left_swap hP h01 (b₁₂ + c₂₁), hbc_10] at heq
      exact neg_inj.mp heq
    have hdiag : starLie (Complex.I • (peirceProj P₁ 0 - peirceProj P₁ 1)) h =
        starLie (Complex.I • (peirceProj P₁ 0 - peirceProj P₁ 1)) (a₁₁ + d₂₂) := hbij.1 <| by
      have hbc_van : starLie (Complex.I • (peirceProj P₁ 0 - peirceProj P₁ 1)) (b₁₂ + c₂₁) = 0 := by
        rw [starLie_I_smul_sub_peirceProj hP h01 (b₁₂ + c₂₁), hbc_00, hbc_11, sub_zero, smul_zero]
      rw [hlie, hh, starLie_add_right, ← hlie, ← hlie, hbc_van, hzero, add_zero]
    rw [starLie_I_smul_sub_peirceProj hP h01 h, starLie_I_smul_sub_peirceProj hP h01 (a₁₁ + d₂₂),
      had_00, had_11] at hdiag
    obtain ⟨hh00, hh11⟩ := peirceComp_diag_pair_of_sub_eq hP h01 ha hd
      (smul_right_injective A two_mul_I_ne_zero hdiag)
    rw [eq_sum_peirceComp P₁ h, hh00, hh01, hh10, hh11]
  · have hh10 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01
      (hh.trans (add_comm _ _)) hc hbc_10 had_10
    have hh01 := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet h01.symm
      (hh.trans (add_comm _ _)) hb hbc_01 had_01
    have hh00 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01 hh ha
      had_00 hbc_00
    have hh11 := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet h01.symm
      hh hd had_11 hbc_11
    rw [eq_sum_peirceComp P₁ h, hh00, hh01, hh10, hh11]

private lemma map_add_three_peirceSet {j k : Fin 2} (hjk : j ≠ k) {x y z : A}
    (hx : x ∈ peirceSet P₁ j j) (hy : y ∈ peirceSet P₁ j k) (hz : z ∈ peirceSet P₁ k j) :
    φ (x + y + z) = φ x + φ y + φ z := by
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · have h4 := map_add_peirce_four hP₁ hspade hn hbij hunital hbullet hx hy hz
      (zero_mem_peirceSet P₁ 1 1)
    rwa [add_zero, hzero, add_zero] at h4
  · have h4 := map_add_peirce_four hP₁ hspade hn hbij hunital hbullet
      (zero_mem_peirceSet P₁ 0 0) hz hy hx
    rw [zero_add, hzero, zero_add] at h4
    exact (congrArg φ (by abel : x + y + z = z + y + x)).trans (h4.trans (by abel))
  · exact absurd rfl hjk

private lemma map_add_diag_offDiag {l j k : Fin 2} (hjk : j ≠ k) {x y : A}
    (hx : x ∈ peirceSet P₁ l l) (hy : y ∈ peirceSet P₁ j k) :
    φ (x + y) = φ x + φ y := by
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  by_cases hlj : l = j
  · subst hlj
    have h3 := map_add_three_peirceSet hP₁ hspade hn hbij hunital hbullet hjk hx hy
      (zero_mem_peirceSet P₁ k l)
    rwa [add_zero, hzero, add_zero] at h3
  · have hlk : l = k := by fin_cases l <;> fin_cases j <;> fin_cases k <;> trivial
    subst hlk
    have h3 := map_add_three_peirceSet hP₁ hspade hn hbij hunital hbullet hjk.symm hx
      (zero_mem_peirceSet P₁ l j) hy
    rwa [add_zero, hzero, add_zero] at h3

private lemma map_add_offDiag_pair {j k : Fin 2} (hjk : j ≠ k) {x y : A}
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ k j) :
    φ (x + y) = φ x + φ y := by
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have h3 := map_add_three_peirceSet hP₁ hspade hn hbij hunital hbullet hjk
    (zero_mem_peirceSet P₁ j j) hx hy
  rwa [zero_add, hzero, zero_add] at h3

private lemma mem_peirceSet_offDiag_of_eq_add_ge_three {j k : Fin 2} (hjk : j ≠ k)
    (hn3 : 3 ≤ n) {x y h : A} (hφ : φ h = φ x + φ y)
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ j k) :
    h ∈ peirceSet P₁ j k := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have hne_kj : (k, j) ≠ (j, k) := fun e ↦ hjk (Prod.mk.inj e).1.symm
  have hne_jj : (j, j) ≠ (j, k) := fun e ↦ hjk (Prod.mk.inj e).2
  have hkj := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet hjk hφ
    (zero_mem_peirceSet P₁ k j) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj hx)
    (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj hy)
  have hjj := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet hjk hφ
    (zero_mem_peirceSet P₁ j j) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_jj hx)
    (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_jj hy)
  have hkk := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet hjk.symm hφ
    (zero_mem_peirceSet P₁ k k)
    (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (fun e ↦ hjk (Prod.mk.inj e).1.symm) hx)
    (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (fun e ↦ hjk (Prod.mk.inj e).1.symm) hy)
  have hh_eq : h = peirceComp P₁ j k h := by
    nth_rw 1 [eq_sum_peirceComp_of_ne P₁ hjk h]; rw [hjj, hkj, hkk, zero_add, add_zero, add_zero]
  exact hh_eq ▸ peirceComp_mem_peirceSet P₁ j k h

/-- Any bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial
$*$-projection $P_1$ with trivial right sandwich annihilators is additive on each off-diagonal
Peirce subspace $A_{jk}$ ($j \ne k$). -/
theorem map_add_same_offDiag_of_mem_peirceSet {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ j k) :
    φ (a + b) = φ a + φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  obtain ⟨h, hh⟩ := hbij.2 (φ a + φ b)
  suffices h_eq : h = a + b by rwa [← h_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlie := map_starLie_of_hbullet_two hbullet
    have hh_mem := mem_peirceSet_offDiag_of_eq_add_two hP hbij.1 hzero hlie hjk hh ha hb
    have hnsa : -star a ∈ peirceSet P₁ k j := neg_mem_peirceSet (star_mem_peirceSet hP ha)
    have hprod : -b * star a ∈ peirceSet P₁ j j :=
      mul_mem_peirceSet (neg_mem_peirceSet hb) (star_mem_peirceSet hP ha)
    have hlhs : starLie (peirceProj P₁ j + a) (peirceProj P₁ k + b) =
        (-b * star a) + (a + b) + (-star a) := by
      rw [starLie_add_left, starLie_add_right, starLie_add_right, starLie_peirceProj_ne hP hjk,
        starLie_peirceProj_left_of_mem_offDiag hP hjk hb,
        starLie_peirceProj_right_of_mem_offDiag_same hP ha, starLie_same_offDiag hP hjk ha hb]; abel
    have hrhs : φ (starLie (peirceProj P₁ j + a) (peirceProj P₁ k + b)) =
        φ ((-b * star a) + h + (-star a)) := by
      rw [hlie,
        map_add_diag_offDiag hP₁ hspade hn hbij hunital hbullet hjk
          (peirceProj_mem_peirceSet hP j) ha,
        map_add_diag_offDiag hP₁ hspade hn hbij hunital hbullet hjk
          (peirceProj_mem_peirceSet hP k) hb,
        starLie_add_left, starLie_add_right, starLie_add_right, ← hlie, ← hlie, ← hlie, ← hlie,
        starLie_peirceProj_ne hP hjk, starLie_peirceProj_left_of_mem_offDiag hP hjk hb,
        starLie_peirceProj_right_of_mem_offDiag_same hP ha, starLie_same_offDiag hP hjk ha hb,
        hzero, sub_eq_add_neg a (star a),
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk ha hnsa,
        map_add_three_peirceSet hP₁ hspade hn hbij hunital hbullet hjk hprod hh_mem hnsa, hh]; abel
    have heq := hbij.1 hrhs
    rw [hlhs] at heq
    exact (add_left_cancel (add_right_cancel heq)).symm
  · have hnsa : -star a ∈ peirceSet P₁ k j := neg_mem_peirceSet (star_mem_peirceSet hP ha)
    have hnsb : -star b ∈ peirceSet P₁ k j := neg_mem_peirceSet (star_mem_peirceSet hP hb)
    obtain ⟨t, ht⟩ := hbij.2 (φ (-star a) + φ (-star b))
    have hh_mem :=
      mem_peirceSet_offDiag_of_eq_add_ge_three hP₁ hspade hn hbij hunital hbullet hjk hn3 hh ha hb
    have ht_mem := mem_peirceSet_offDiag_of_eq_add_ge_three hP₁ hspade hn hbij hunital hbullet
      hjk.symm hn3 ht hnsa hnsb
    have hξ : peirceProj P₁ k ∈ ({P₁, 1 - P₁, 1} : Set A) := peirceProj_mem_triple P₁ k
    have hp1 := starLiePoly_starLieTuple_eq_zero_of_starLie_eq_zero hn (peirceProj P₁ k)
      (starLie_peirceProj_ne hP hjk)
    have hp2 : starLiePoly n (starLieTuple n (peirceProj P₁ j) b (peirceProj P₁ k)) =
        b - star b := by
      rw [starLiePoly_starLieTuple_diag_mul_offDiag hn3 hP hjk (peirceProj_mem_peirceSet hP j) hb,
        peirceProj_mul_of_mem_peirceSet_eq_self hP hb]
    have hp3 : starLiePoly n (starLieTuple n a (peirceProj P₁ k) (peirceProj P₁ k)) =
        a - star a := by
      rw [starLiePoly_starLieTuple_offDiag_mul_diag hn3 hP hjk ha (peirceProj_mem_peirceSet hP k),
        mul_peirceProj_of_mem_peirceSet_eq_self hP ha]
    have hp4 := starLiePoly_starLieTuple_same_offDiag_peirceProj hn3 hP hjk ha hb
    have hlhs : starLiePoly n (starLieTuple n (peirceProj P₁ j + a) (peirceProj P₁ k + b)
        (peirceProj P₁ k)) = (a + b) + (-star a + -star b) := by
      rw [starLiePoly_starLieTuple_add_left hn, starLiePoly_starLieTuple_add_right hn,
        starLiePoly_starLieTuple_add_right hn, hp1, hp2, hp3, hp4]; abel
    have hrhs : φ (starLiePoly n (starLieTuple n (peirceProj P₁ j + a) (peirceProj P₁ k + b)
        (peirceProj P₁ k))) = φ (h + t) := by
      rw [hbullet _ _ _ hξ,
        map_add_diag_offDiag hP₁ hspade hn hbij hunital hbullet hjk
          (peirceProj_mem_peirceSet hP j) ha,
        map_add_diag_offDiag hP₁ hspade hn hbij hunital hbullet hjk
          (peirceProj_mem_peirceSet hP k) hb,
        starLiePoly_starLieTuple_add_left hn, starLiePoly_starLieTuple_add_right hn,
        starLiePoly_starLieTuple_add_right hn,
        ← hbullet _ _ _ hξ, ← hbullet _ _ _ hξ, ← hbullet _ _ _ hξ, ← hbullet _ _ _ hξ,
        hp1, hp2, hp3, hp4, hzero, sub_eq_add_neg b (star b), sub_eq_add_neg a (star a),
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk hb hnsb,
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk ha hnsa,
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk hh_mem ht_mem, hh, ht]; abel
    have heq := congrArg (peirceComp P₁ j k) (hbij.1 hrhs)
    have hne_kj : (j, k) ≠ (k, j) := fun e ↦ hjk (Prod.mk.inj e).1
    rw [hlhs, peirceComp_add P₁ j k (a + b), peirceComp_add P₁ j k h t,
      peirceComp_of_mem_peirceSet hP (add_mem_peirceSet ha hb),
      peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj (add_mem_peirceSet hnsa hnsb),
      peirceComp_of_mem_peirceSet hP hh_mem,
      peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj ht_mem, add_zero, add_zero] at heq
    exact heq.symm

/-- Any bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for a nontrivial
$*$-projection $P_1$ with trivial right sandwich annihilators is additive on each diagonal Peirce
subspace $A_{jj}$. -/
theorem map_add_same_diag_of_mem_peirceSet (j : Fin 2) {a b : A} (ha : a ∈ peirceSet P₁ j j)
    (hb : b ∈ peirceSet P₁ j j) : φ (a + b) = φ a + φ b := by
  have hP : IsStarProjection P₁ := hP₁.isStarProjection
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : j ≠ k := by fin_cases j <;> decide
  obtain ⟨h, hh⟩ := hbij.2 (φ a + φ b)
  suffices h_eq : h = a + b by rwa [← h_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlie := map_starLie_of_hbullet_two hbullet
    have hoff : starLie (peirceProj P₁ j) h = 0 := hbij.1 <| by
      rw [hlie, hh, starLie_add_right, ← hlie, ← hlie,
        starLie_peirceProj_left_of_mem_diag hP j j ha,
        starLie_peirceProj_left_of_mem_diag hP j j hb, hzero, add_zero]
    obtain ⟨hjk_h, hkj_h⟩ := peirceComp_offDiag_pair_of_starLie_eq_zero hP hjk hoff
    have hkk_h : peirceComp P₁ k k h = 0 := by
      refine eq_zero_of_forall_offDiag_mul_eq_zero hP hspade j
        (peirceComp_mem_peirceSet P₁ k k h) fun d hd ↦ ?_
      have hcalc : starLie d h = 0 := hbij.1 <| by
        rw [hlie, hh, starLie_add_right, ← hlie, ← hlie,
          starLie_offDiag_left_of_mem_other_diag hP hjk.symm hd ha,
          starLie_offDiag_left_of_mem_other_diag hP hjk.symm hd hb, hzero, add_zero]
      rw [← peirceComp_starLie_offDiag_left hP hjk.symm hd h, hcalc, peirceComp_zero]
    have hjj_h : peirceComp P₁ j j h = a + b := by
      suffices hsub : peirceComp P₁ j j h - (a + b) = 0 from sub_eq_zero.mp hsub
      refine eq_zero_of_forall_offDiag_mul_eq_zero hP hspade k
        (sub_mem_peirceSet (peirceComp_mem_peirceSet P₁ j j h) (add_mem_peirceSet ha hb))
        fun d hd ↦ ?_
      have hsd : star d ∈ peirceSet P₁ j k := star_mem_peirceSet hP hd
      have hcalc : φ (starLie d h) = φ (starLie d (a + b)) := by
        rw [hlie, hh, starLie_add_right, ← hlie, ← hlie,
          starLie_def d a, starLie_def d b, starLie_def d (a + b),
          sub_eq_add_neg (d * a), sub_eq_add_neg (d * b), sub_eq_add_neg (d * (a + b)),
          ← neg_mul a (star d), ← neg_mul b (star d), ← neg_mul (a + b) (star d),
          map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm
            (mul_mem_peirceSet hd ha) (mul_mem_peirceSet (neg_mem_peirceSet ha) hsd),
          map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm
            (mul_mem_peirceSet hd hb) (mul_mem_peirceSet (neg_mem_peirceSet hb) hsd),
          map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm
            (mul_mem_peirceSet hd (add_mem_peirceSet ha hb))
            (mul_mem_peirceSet (neg_mem_peirceSet (add_mem_peirceSet ha hb)) hsd),
          mul_add d a b, neg_add, add_mul (-a) (-b) (star d),
          map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet hjk.symm
            (mul_mem_peirceSet hd ha) (mul_mem_peirceSet hd hb),
          map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet hjk
            (mul_mem_peirceSet (neg_mem_peirceSet ha) hsd)
            (mul_mem_peirceSet (neg_mem_peirceSet hb) hsd)]; abel
      have heq := congrArg (peirceComp P₁ k j) (hbij.1 hcalc)
      rw [peirceComp_starLie_offDiag_left hP hjk hd h,
        peirceComp_starLie_offDiag_left hP hjk hd (a + b),
        peirceComp_of_mem_peirceSet hP (add_mem_peirceSet ha hb)] at heq
      rw [mul_sub, heq, sub_self]
    rw [eq_sum_peirceComp_of_ne P₁ hjk h, hjj_h, hjk_h, hkj_h, hkk_h, add_zero, add_zero, add_zero]
  · have hne_kj : (k, j) ≠ (j, j) := fun e ↦ hjk (Prod.mk.inj e).1.symm
    have hne_jk : (j, k) ≠ (j, j) := fun e ↦ hjk (Prod.mk.inj e).2.symm
    have hkj_h := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet hjk hh
      (zero_mem_peirceSet P₁ k j) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_kj hb)
    have hjk_h := peirceComp_offDiag_eq_of_eq_add_ge_three hP hn3 hbij.1 hzero hbullet hjk.symm hh
      (zero_mem_peirceSet P₁ j k) (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_jk ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP hne_jk hb)
    have hkk_h := peirceComp_diag_eq_of_eq_add_ge_three hP hspade hn3 hbij.1 hzero hbullet hjk.symm
      hh (zero_mem_peirceSet P₁ k k)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (fun e ↦ hjk (Prod.mk.inj e).1.symm) ha)
      (peirceComp_eq_zero_of_mem_peirceSet_of_ne hP (fun e ↦ hjk (Prod.mk.inj e).1.symm) hb)
    have hjj_h : peirceComp P₁ j j h = a + b := by
      have hξ : peirceProj P₁ j ∈ ({P₁, 1 - P₁, 1} : Set A) := peirceProj_mem_triple P₁ j
      suffices hsub : peirceComp P₁ j j h - (a + b) = 0 from sub_eq_zero.mp hsub
      refine eq_zero_of_forall_offDiag_mul_eq_zero hP hspade k
        (sub_mem_peirceSet (peirceComp_mem_peirceSet P₁ j j h) (add_mem_peirceSet ha hb))
        fun d hd ↦ ?_
      have hda : d * a ∈ peirceSet P₁ k j := mul_mem_peirceSet hd ha
      have hdb : d * b ∈ peirceSet P₁ k j := mul_mem_peirceSet hd hb
      have hnsda : -star (d * a) ∈ peirceSet P₁ j k := neg_mem_peirceSet (star_mem_peirceSet hP hda)
      have hnsdb : -star (d * b) ∈ peirceSet P₁ j k := neg_mem_peirceSet (star_mem_peirceSet hP hdb)
      have hadd := map_starLiePoly_starLieTuple_add_right_of_eq_add hn hbullet hh d hξ
      rw [starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP hjk hd h,
        starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP hjk hd a,
        starLiePoly_starLieTuple_offDiag_peirceProj hn3 hP hjk hd b,
        peirceComp_of_mem_peirceSet hP ha, peirceComp_of_mem_peirceSet hP hb,
        sub_eq_add_neg (d * a), sub_eq_add_neg (d * b),
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm hda hnsda,
        map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm hdb hnsdb] at hadd
      have hrhs : φ (d * a) + φ (-star (d * a)) + (φ (d * b) + φ (-star (d * b))) =
          φ (d * (a + b) - star (d * (a + b))) := by
        calc
          φ (d * a) + φ (-star (d * a)) + (φ (d * b) + φ (-star (d * b))) =
              (φ (d * a) + φ (d * b)) + (φ (-star (d * a)) + φ (-star (d * b))) := by abel
          _ = φ (d * a + d * b) + φ (-star (d * a) + -star (d * b)) := by
            rw [← map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet hjk.symm
                hda hdb,
              ← map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet hjk
                hnsda hnsdb]
          _ = φ ((d * a + d * b) + (-star (d * a) + -star (d * b))) :=
            (map_add_offDiag_pair hP₁ hspade hn hbij hunital hbullet hjk.symm
              (add_mem_peirceSet hda hdb) (add_mem_peirceSet hnsda hnsdb)).symm
          _ = φ (d * (a + b) - star (d * (a + b))) := by
            congr 1; rw [mul_add, StarAddMonoid.star_add]; abel
      rw [hrhs] at hadd
      have heq := congrArg (peirceComp P₁ k j) (hbij.1 hadd)
      rw [peirceComp_sub_star_of_mem_offDiag hP hjk
          (mul_mem_peirceSet hd (peirceComp_mem_peirceSet P₁ j j h)),
        peirceComp_sub_star_of_mem_offDiag hP hjk
          (mul_mem_peirceSet hd (add_mem_peirceSet ha hb))] at heq
      rw [mul_sub, heq, sub_self]
    rw [eq_sum_peirceComp_of_ne P₁ hjk h, hjj_h, hjk_h, hkj_h, hkk_h, add_zero, add_zero, add_zero]

/-- Every bijective unital map $\varphi : A \to A'$ between unital $C^*$-algebras commuting with
$p_{n_*}$ ($2 \le n$) on tuples with repeated tail in $\{P_1, 1 - P_1, 1\}$ for some nontrivial
$*$-projection $P_1 \in A$ with trivial right sandwich annihilators ($P_j A x = \{0\} \implies
x = 0$ for both $j \in \mathrm{Fin}\, 2$) is $*$-additive. -/
theorem isStarAdditive_of_starLiePoly : IsStarAdditive φ := by
  have hadd : ∀ a b : A, φ (a + b) = φ a + φ b := fun a b ↦ by
    have hm := peirceComp_mem_peirceSet P₁
    calc
      φ (a + b) = φ ((peirceComp P₁ 0 0 a + peirceComp P₁ 0 0 b) +
            (peirceComp P₁ 0 1 a + peirceComp P₁ 0 1 b) +
            (peirceComp P₁ 1 0 a + peirceComp P₁ 1 0 b) +
            (peirceComp P₁ 1 1 a + peirceComp P₁ 1 1 b)) := by
        rw [← peirceComp_add, ← peirceComp_add, ← peirceComp_add, ← peirceComp_add,
          ← eq_sum_peirceComp P₁ (a + b)]
      _ = φ (peirceComp P₁ 0 0 a + peirceComp P₁ 0 0 b) +
            φ (peirceComp P₁ 0 1 a + peirceComp P₁ 0 1 b) +
            φ (peirceComp P₁ 1 0 a + peirceComp P₁ 1 0 b) +
            φ (peirceComp P₁ 1 1 a + peirceComp P₁ 1 1 b) :=
        map_add_peirce_four hP₁ hspade hn hbij hunital hbullet
          (add_mem_peirceSet (hm 0 0 a) (hm 0 0 b)) (add_mem_peirceSet (hm 0 1 a) (hm 0 1 b))
          (add_mem_peirceSet (hm 1 0 a) (hm 1 0 b)) (add_mem_peirceSet (hm 1 1 a) (hm 1 1 b))
      _ = (φ (peirceComp P₁ 0 0 a) + φ (peirceComp P₁ 0 0 b)) +
            (φ (peirceComp P₁ 0 1 a) + φ (peirceComp P₁ 0 1 b)) +
            (φ (peirceComp P₁ 1 0 a) + φ (peirceComp P₁ 1 0 b)) +
            (φ (peirceComp P₁ 1 1 a) + φ (peirceComp P₁ 1 1 b)) := by
        rw [map_add_same_diag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet 0
            (hm 0 0 a) (hm 0 0 b),
          map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet
            (by decide) (hm 0 1 a) (hm 0 1 b),
          map_add_same_offDiag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet
            (by decide) (hm 1 0 a) (hm 1 0 b),
          map_add_same_diag_of_mem_peirceSet hP₁ hspade hn hbij hunital hbullet 1
            (hm 1 1 a) (hm 1 1 b)]
      _ = (φ (peirceComp P₁ 0 0 a) + φ (peirceComp P₁ 0 1 a) +
            φ (peirceComp P₁ 1 0 a) + φ (peirceComp P₁ 1 1 a)) +
          (φ (peirceComp P₁ 0 0 b) + φ (peirceComp P₁ 0 1 b) +
            φ (peirceComp P₁ 1 0 b) + φ (peirceComp P₁ 1 1 b)) := by abel
      _ = φ a + φ b := by
        rw [← map_add_peirce_four hP₁ hspade hn hbij hunital hbullet
            (hm 0 0 a) (hm 0 1 a) (hm 1 0 a) (hm 1 1 a),
          ← map_add_peirce_four hP₁ hspade hn hbij hunital hbullet
            (hm 0 0 b) (hm 0 1 b) (hm 1 0 b) (hm 1 1 b),
          ← eq_sum_peirceComp P₁ a, ← eq_sum_peirceComp P₁ b]
  let f : A →+ A' := AddMonoidHom.mk' φ hadd
  have hstar : ∀ a : A, φ (star a) = star (φ a) := fun a ↦ by
    have hnsmul : (2 ^ (n - 2)) • (φ a - star (φ a)) = (2 ^ (n - 2)) • (φ a - φ (star a)) := by
      calc
        (2 ^ (n - 2)) • (φ a - star (φ a)) = starLiePoly n (starLieTuple n (φ a) 1 1) :=
          (starLiePoly_starLieTuple_one hn (φ a)).symm
        _ = starLiePoly n (starLieTuple n (φ a) (φ 1) (φ 1)) := by rw [hunital]
        _ = φ (starLiePoly n (starLieTuple n a 1 1)) := (hbullet a 1 1 (one_mem_triple P₁)).symm
        _ = f ((2 ^ (n - 2)) • (a - star a)) := by rw [starLiePoly_starLieTuple_one hn a]; rfl
        _ = (2 ^ (n - 2)) • (φ a - φ (star a)) := by rw [map_nsmul, map_sub]; rfl
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at hnsmul
    have hc_ne : ((2 ^ (n - 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    exact (sub_right_inj.mp (smul_right_injective A' hc_ne hnsmul)).symm
  exact isStarAdditive_iff.mpr ⟨hadd, hstar⟩

end StarAdditivity

end CStarAlgebra

end Papers.arxiv_2108_00025
