module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, Yongbo Xia, Chunlei Li, Tor
   Helleseth, Maosheng Xiong, Jinquan Luo, "The Differential Spectrum of the Power Mapping
   x^{p^n-3}", arXiv:2108.03088 (v1), https://arxiv.org/abs/2108.03088, DOI:
   https://doi.org/10.1109/tit.2022.3162334. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_03088.CharacterSums

/-!
# Alternating Difference System Solutions for $x^{p^n - 3}$

This module formalizes Section III of `arXiv:2108.03088v1`, determining the solution count
$M = |\mathcal{M}|$ of the four-variable alternating difference system
$$x_0 - x_1 + x_2 - x_3 = 0, \qquad F(x_0) - F(x_1) + F(x_2) - F(x_3) = 0$$
for the inverse-square mapping $x \mapsto x^{-2}$ (`invSqMap`) over finite fields of
odd characteristic and the power mapping $x \mapsto x^{p^n - 3}$ (`powerSubThree`) over
$\mathbb{F}_{p^n}$ (`GaloisField p n`):

1. **Coordinate-zero subsets $\mathcal{M}_i$, all-nonzero subset $\mathcal{M}^\circ$, and
   Klein-four symmetry**:
   defines `alternatingCoordZeroSet` ($\mathcal{M}_i = \{x \in \mathcal{M} : x_i = 0\}$)
   and `alternatingNonzeroSet`
   ($\mathcal{M}^\circ = \{x \in \mathcal{M} : x_0 x_1 x_2 x_3 \neq 0\}$), characterizes
   $\mathcal{M}^\circ$ over domains by coordinatewise nonvanishing, and proves
   $|\mathcal{M}_i| = |\mathcal{M}_3|$ for all $i \in \{0, 1, 2, 3\}$ via Klein four-group
   coordinate symmetries.
2. **Pairwise, triple, and quadruple intersections**:
   evaluates $|\mathcal{M}_i \cap \mathcal{M}_j|$ ($i < j$) for `invSqMap` in odd characteristic
   and for `powerSubThree p n` when $p \ge 3$, $n > 0$, and $p^n > 3$, proves the $(p, n) = (3, 1)$
   counterexample $|\mathcal{M}_0 \cap \mathcal{M}_2| = 3 \neq 1$, and establishes the
   unconditional singleton counts $|\mathcal{M}_i \cap \mathcal{M}_j \cap \mathcal{M}_k| = 1$
   ($i < j < k$) and $|\bigcap_{i=0}^3 \mathcal{M}_i| = 1$ over any commutative additive group.
3. **Coordinate-zero set cardinality $|\mathcal{M}_i|$ via unit-shift multiplicity**:
   proves $|\mathcal{M}_i| = |K| + (|K| - 1)\,\delta_F(1, 1)$ for `invSqMap` over any finite field
   and for `powerSubThree p n` when $n > 0$ and $p^n > 3$, plus $|\mathcal{M}_i| = 9$ at $(3, 1)$.
4. **All-nonzero solution count $|\mathcal{M}^\circ|$**:
   proves via projective normalization $y_k = x_k / x_3$ and the symmetric Vieta substitution
   $z = y_0 y_2$ that in any finite field $K$ of odd characteristic,
   $|\mathcal{M}^\circ| = (|K| - 1)(3|K| - 8 - 2\eta(-1) - \eta(-3)(2 + \eta(-3)) + \lambda_2(K))$,
   and deduces the unconditional specialization for `powerSubThree p n` for all primes $p \ge 3$
   and $n > 0$ (including $(p, n) = (3, 1)$).
5. **Four-set inclusion–exclusion for $M = |\mathcal{M}|$**:
   decomposes $\mathcal{M} = \mathcal{M}^\circ \sqcup \bigcup_{i=0}^3 \mathcal{M}_i$ over domains
   and evaluates `alternatingDiffCount invSqMap`, `alternatingDiffCount (powerSubThree p n)`
   ($p \ge 3$, $n > 0$, $p^n > 3$), and `alternatingDiffCount (powerSubThree 3 1) = 27`.

## Main declarations

- `alternatingCoordZeroSet`, `alternatingNonzeroSet`,
  `mem_alternatingNonzeroSet_iff_forall_ne_zero`,
  `natCard_alternatingCoordZeroSet_eq_three`: coordinate-zero and all-nonzero subsets
  and Klein-four coordinate symmetry.
- `natCard_inter_alternatingCoordZeroSet_invSqMap`,
  `natCard_inter_alternatingCoordZeroSet_powerSubThree`,
  `natCard_inter_alternatingCoordZeroSet_three_one_zero_two`,
  `natCard_inter_alternatingCoordZeroSet_three_one_zero_two_ne_one`,
  `natCard_inter_three_alternatingCoordZeroSet`,
  `natCard_inter_three_alternatingCoordZeroSet_powerSubThree`,
  `natCard_iInter_alternatingCoordZeroSet`,
  `natCard_iInter_alternatingCoordZeroSet_powerSubThree`: intersection cardinalities.
- `natCard_alternatingCoordZeroSet_invSqMap`,
  `natCard_alternatingCoordZeroSet_powerSubThree_eq_diffEntry`,
  `natCard_alternatingCoordZeroSet_three_one`: $|\mathcal{M}_i|$ via unit-shift
  `diffEntry` and $(3, 1)$ evaluation.
- `natCard_alternatingNonzeroSet_invSqMap`,
  `natCard_alternatingNonzeroSet_powerSubThree`: exact formula for
  $|\mathcal{M}^\circ|$.
- `alternatingDiffSet_eq_union`, `disjoint_alternatingNonzeroSet_iUnion`,
  `alternatingDiffCount_invSqMap`,
  `alternatingDiffCount_powerSubThree_eq_diffEntry`,
  `alternatingDiffCount_powerSubThree_three_one`: inclusion–exclusion partition and
  total solution count $M$.

## Source correspondence

- `main.tex` (Section III, `arXiv:2108.03088v1`):
  - Eq. (9): `alternatingCoordZeroSet`, `alternatingCoordZeroSet_def`,
    `mem_alternatingCoordZeroSet`, `alternatingNonzeroSet`, `alternatingNonzeroSet_def`,
    `mem_alternatingNonzeroSet`, `mem_alternatingNonzeroSet_iff_forall_ne_zero`,
    `natCard_alternatingCoordZeroSet_eq_three`.
  - Eq. (10): `natCard_inter_alternatingCoordZeroSet_invSqMap`,
    `natCard_inter_alternatingCoordZeroSet_powerSubThree`,
    `natCard_inter_alternatingCoordZeroSet_three_one_zero_two`,
    `natCard_inter_alternatingCoordZeroSet_three_one_zero_two_ne_one`.
  - Eq. (11): `natCard_inter_three_alternatingCoordZeroSet`,
    `natCard_inter_three_alternatingCoordZeroSet_powerSubThree`,
    `natCard_iInter_alternatingCoordZeroSet`,
    `natCard_iInter_alternatingCoordZeroSet_powerSubThree`.
  - Lemma 5: `natCard_alternatingCoordZeroSet_invSqMap`,
    `natCard_alternatingCoordZeroSet_powerSubThree_eq_diffEntry`,
    `natCard_alternatingCoordZeroSet_three_one`.
  - Lemma 6: `natCard_alternatingNonzeroSet_invSqMap`,
    `natCard_alternatingNonzeroSet_powerSubThree`.
  - Theorem 7: `alternatingDiffSet_eq_union`,
    `disjoint_alternatingNonzeroSet_iUnion`,
    `alternatingDiffCount_invSqMap`,
    `alternatingDiffCount_powerSubThree_eq_diffEntry`,
    `alternatingDiffCount_powerSubThree_three_one`.

## Formalization notes

For $(p, n) = (3, 1)$, the exponent $d = 3^1 - 3 = 0$ makes $x^d = x^0 = 1$ identically on
$\mathbb{F}_3$ (including at $x = 0$, whereas $x^{-2}$ maps $0 \mapsto 0$). Consequently:
- Eq. (10) fails on same-sign pairs for $(p, n) = (3, 1)$:
  $|\mathcal{M}_0 \cap \mathcal{M}_2| = 3 \neq 1$
  (`natCard_inter_alternatingCoordZeroSet_three_one_zero_two`).
- Lemma 5 and Theorem 7 require $p^n > 3$: for $(p, n) = (3, 1)$, $|\mathcal{M}_i| = 9$
  (`natCard_alternatingCoordZeroSet_three_one`) and $M = 27$
  (`alternatingDiffCount_powerSubThree_three_one`).
- By contrast, Eq. (11) holds unconditionally for every map on a commutative additive group,
  and Lemma 6 holds unconditionally for all primes $p \ge 3$ and $n > 0$ (including
  $(p, n) = (3, 1)$, where $|\mathcal{M}^\circ| = 6$) because all four coordinates are nonzero on
  $\mathcal{M}^\circ$.
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Coordinate-Zero Subsets $\mathcal{M}_i$, All-Nonzero Subset, and Symmetry -/

private abbrev mkFour {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private lemma fin_four_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  revert m; decide

private lemma mkFour_eq {α : Type*} {a b c d : α} {x : Fin 4 → α}
    (h0 : x 0 = a) (h1 : x 1 = b) (h2 : x 2 = c) (h3 : x 3 = d) :
    mkFour a b c d = x := by
  funext m
  rcases fin_four_cases m with rfl | rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

private lemma fun_fin_four_eq_zero {α : Type*} [Zero α] {x : Fin 4 → α}
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) :
    x = 0 :=
  (mkFour_eq h0 h1 h2 h3).symm.trans (mkFour_eq rfl rfl rfl rfl)

section Definitions

/-- The $i$-th coordinate-zero subset $\mathcal{M}_i = \{x \in \mathcal{M}(F) : x_i = 0\}$ of the
four-variable alternating difference solution set of $F : R \to R$. -/
def alternatingCoordZeroSet {R : Type*} [AddGroup R] (F : R → R) (i : Fin 4) : Set (Fin 4 → R) :=
  {x | x ∈ alternatingDiffSet F ∧ x i = 0}

/-- Definitional unfolding of `alternatingCoordZeroSet`. -/
theorem alternatingCoordZeroSet_def {R : Type*} [AddGroup R] (F : R → R) (i : Fin 4) :
    alternatingCoordZeroSet F i = {x | x ∈ alternatingDiffSet F ∧ x i = 0} := by rfl

/-- Membership characterization for `alternatingCoordZeroSet`. -/
@[simp, grind =]
theorem mem_alternatingCoordZeroSet {R : Type*} [AddGroup R] {F : R → R} {i : Fin 4}
    {x : Fin 4 → R} :
    x ∈ alternatingCoordZeroSet F i ↔ x ∈ alternatingDiffSet F ∧ x i = 0 := by rfl

/-- The all-nonzero subset $\mathcal{M}^\circ = \{x \in \mathcal{M}(F) : x_0 x_1 x_2 x_3 \neq 0\}$
of the four-variable alternating difference solution set of $F : R \to R$. -/
def alternatingNonzeroSet {R : Type*} [Ring R] (F : R → R) : Set (Fin 4 → R) :=
  {x | x ∈ alternatingDiffSet F ∧ x 0 * x 1 * x 2 * x 3 ≠ 0}

/-- Definitional unfolding of `alternatingNonzeroSet`. -/
theorem alternatingNonzeroSet_def {R : Type*} [Ring R] (F : R → R) :
    alternatingNonzeroSet F = {x | x ∈ alternatingDiffSet F ∧ x 0 * x 1 * x 2 * x 3 ≠ 0} := by rfl

/-- Membership characterization for `alternatingNonzeroSet`. -/
@[simp, grind =]
theorem mem_alternatingNonzeroSet {R : Type*} [Ring R] {F : R → R} {x : Fin 4 → R} :
    x ∈ alternatingNonzeroSet F ↔ x ∈ alternatingDiffSet F ∧ x 0 * x 1 * x 2 * x 3 ≠ 0 := by rfl

/-- Over a ring without zero divisors, a four-tuple in $\mathcal{M}(F)$ belongs to
$\mathcal{M}^\circ(F)$ if and only if all four of its coordinates are nonzero. -/
theorem mem_alternatingNonzeroSet_iff_forall_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R]
    {F : R → R} {x : Fin 4 → R} :
    x ∈ alternatingNonzeroSet F ↔ x ∈ alternatingDiffSet F ∧ ∀ i : Fin 4, x i ≠ 0 := by
  rw [mem_alternatingNonzeroSet, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  refine and_congr_right' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i ↦ ?_, fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> assumption

end Definitions

section KleinFourSymmetry

private lemma natCard_coordZero_congr {G : Type*} [AddCommGroup G] (F : G → G) (i : Fin 4)
    (σ : (Fin 4 → G) → (Fin 4 → G)) (hinv : ∀ x, σ (σ x) = x)
    (hmem : ∀ x, x ∈ alternatingDiffSet F → σ x ∈ alternatingDiffSet F)
    (hi : ∀ x, σ x 3 = x i) (h3 : ∀ x, σ x i = x 3) :
    Nat.card ↥(alternatingCoordZeroSet F i) = Nat.card ↥(alternatingCoordZeroSet F 3) :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨σ x.1, mem_alternatingCoordZeroSet.mpr
        ⟨hmem x.1 (mem_alternatingCoordZeroSet.mp x.2).1,
          (hi x.1).trans (mem_alternatingCoordZeroSet.mp x.2).2⟩⟩
      invFun := fun x ↦ ⟨σ x.1, mem_alternatingCoordZeroSet.mpr
        ⟨hmem x.1 (mem_alternatingCoordZeroSet.mp x.2).1,
          (h3 x.1).trans (mem_alternatingCoordZeroSet.mp x.2).2⟩⟩
      left_inv := fun x ↦ Subtype.ext (hinv x.1)
      right_inv := fun x ↦ Subtype.ext (hinv x.1) }

/-- Klein-four coordinate symmetry: over any commutative additive group $G$, every coordinate-zero
subset $\mathcal{M}_i(F)$ ($i \in \{0, 1, 2, 3\}$) has the same cardinality as
$\mathcal{M}_3(F)$. -/
theorem natCard_alternatingCoordZeroSet_eq_three {G : Type*} [AddCommGroup G] (F : G → G)
    (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet F i) = Nat.card ↥(alternatingCoordZeroSet F 3) := by
  have hneg {a b c d : G} (h : a - b + c - d = 0) : d - c + b - a = 0 := by
    calc d - c + b - a = -(a - b + c - d) := by abel
      _ = 0 := by rw [h, neg_zero]
  have hrot {a b c d : G} (h : a - b + c - d = 0) : c - d + a - b = 0 := by
    calc c - d + a - b = a - b + c - d := by abel
      _ = 0 := h
  have hswp {a b c d : G} (h : a - b + c - d = 0) : b - a + d - c = 0 := by
    calc b - a + d - c = -(a - b + c - d) := by abel
      _ = 0 := by rw [h, neg_zero]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · exact natCard_coordZero_congr F 0 (fun x ↦ mkFour (x 3) (x 2) (x 1) (x 0))
      (fun x ↦ mkFour_eq rfl rfl rfl rfl)
      (fun x hx ↦ by
        rw [mem_alternatingDiffSet] at hx ⊢; exact ⟨hneg hx.1, hneg hx.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact natCard_coordZero_congr F 1 (fun x ↦ mkFour (x 2) (x 3) (x 0) (x 1))
      (fun x ↦ mkFour_eq rfl rfl rfl rfl)
      (fun x hx ↦ by
        rw [mem_alternatingDiffSet] at hx ⊢; exact ⟨hrot hx.1, hrot hx.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact natCard_coordZero_congr F 2 (fun x ↦ mkFour (x 1) (x 0) (x 3) (x 2))
      (fun x ↦ mkFour_eq rfl rfl rfl rfl)
      (fun x hx ↦ by
        rw [mem_alternatingDiffSet] at hx ⊢; exact ⟨hswp hx.1, hswp hx.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rfl

end KleinFourSymmetry

/-! ### 2. Pairwise, Triple, and Quadruple Intersections -/

section Intersections

private lemma zero_mem_alternatingDiffSet {G : Type*} [AddCommGroup G] (F : G → G) :
    (0 : Fin 4 → G) ∈ alternatingDiffSet F := by
  rw [mem_alternatingDiffSet]; exact ⟨by dsimp; abel, by dsimp; abel⟩

private lemma natCard_eq_one_of_eq_singleton_zero {G : Type*} [AddCommGroup G]
    {S : Set (Fin 4 → G)} (hS : S = {0}) :
    Nat.card ↥S = 1 := by
  rw [hS]; exact Nat.card_unique

private lemma inter_three_eq_one {G : Type*} [AddCommGroup G] (F : G → G) (i j k : Fin 4)
    (hall : ∀ x : Fin 4 → G, x 0 - x 1 + x 2 - x 3 = 0 →
      x i = 0 → x j = 0 → x k = 0 → x = 0) :
    Nat.card ↥(alternatingCoordZeroSet F i ∩ alternatingCoordZeroSet F j ∩
        alternatingCoordZeroSet F k) = 1 :=
  natCard_eq_one_of_eq_singleton_zero <| Set.ext fun x ↦
    ⟨fun ⟨⟨⟨hM, hi⟩, ⟨_, hj⟩⟩, ⟨_, hk⟩⟩ ↦
      hall x (mem_alternatingDiffSet.mp hM).1 hi hj hk,
     fun hx ↦ hx.symm ▸ ⟨⟨⟨zero_mem_alternatingDiffSet F, rfl⟩,
      ⟨zero_mem_alternatingDiffSet F, rfl⟩⟩, ⟨zero_mem_alternatingDiffSet F, rfl⟩⟩⟩

/-- Unconditional triple-intersection identity: for any map $F : G \to G$ on a commutative additive
group $G$ and any $0 \le i < j < k < 4$, $|\mathcal{M}_i(F) \cap \mathcal{M}_j(F) \cap
\mathcal{M}_k(F)| = 1$. -/
theorem natCard_inter_three_alternatingCoordZeroSet {G : Type*} [AddCommGroup G] (F : G → G)
    {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    Nat.card
        ↥(alternatingCoordZeroSet F i ∩ alternatingCoordZeroSet F j ∩
            alternatingCoordZeroSet F k) = 1 := by
  have hcases : ∀ a b c : Fin 4, a < b → b < c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
        (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by decide
  rcases hcases i j k hij hjk with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine inter_three_eq_one F 0 1 2 fun x hlin h0 h1 h2 ↦ fun_fin_four_eq_zero h0 h1 h2 ?_
    rw [h0, h1, h2] at hlin
    calc x 3 = -(0 - 0 + 0 - x 3) := by abel
      _ = 0 := by rw [hlin, neg_zero]
  · refine inter_three_eq_one F 0 1 3 fun x hlin h0 h1 h3 ↦ fun_fin_four_eq_zero h0 h1 ?_ h3
    rw [h0, h1, h3] at hlin
    calc x 2 = 0 - 0 + x 2 - 0 := by abel
      _ = 0 := hlin
  · refine inter_three_eq_one F 0 2 3 fun x hlin h0 h2 h3 ↦ fun_fin_four_eq_zero h0 ?_ h2 h3
    rw [h0, h2, h3] at hlin
    calc x 1 = -(0 - x 1 + 0 - 0) := by abel
      _ = 0 := by rw [hlin, neg_zero]
  · refine inter_three_eq_one F 1 2 3 fun x hlin h1 h2 h3 ↦ fun_fin_four_eq_zero ?_ h1 h2 h3
    rw [h1, h2, h3] at hlin
    calc x 0 = x 0 - 0 + 0 - 0 := by abel
      _ = 0 := hlin

/-- Triple-intersection specialization for `powerSubThree p n`: for any prime $p$, any
$n \in \mathbb{N}$ (including $(p, n) = (3, 1)$), and any $0 \le i < j < k < 4$,
$|\mathcal{M}_i \cap \mathcal{M}_j \cap \mathcal{M}_k| = 1$. -/
theorem natCard_inter_three_alternatingCoordZeroSet_powerSubThree (p n : ℕ) [Fact p.Prime]
    {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    Nat.card
        ↥(alternatingCoordZeroSet (powerSubThree p n) i ∩
            alternatingCoordZeroSet (powerSubThree p n) j ∩
            alternatingCoordZeroSet (powerSubThree p n) k) = 1 :=
  natCard_inter_three_alternatingCoordZeroSet (powerSubThree p n) hij hjk

/-- Unconditional quadruple-intersection identity: for any map $F : G \to G$ on a commutative
additive group $G$, $|\bigcap_{i=0}^3 \mathcal{M}_i(F)| = 1$. -/
theorem natCard_iInter_alternatingCoordZeroSet {G : Type*} [AddCommGroup G] (F : G → G) :
    Nat.card ↥(⋂ i : Fin 4, alternatingCoordZeroSet F i) = 1 := by
  refine natCard_eq_one_of_eq_singleton_zero (Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
  · funext i; exact (mem_alternatingCoordZeroSet.mp (Set.mem_iInter.mp hx i)).2
  · rintro rfl; exact Set.mem_iInter.mpr fun _ ↦ ⟨zero_mem_alternatingDiffSet F, rfl⟩

/-- Quadruple-intersection specialization for `powerSubThree p n`: for any prime $p$ and any
$n \in \mathbb{N}$ (including $(p, n) = (3, 1)$), $|\bigcap_{i=0}^3 \mathcal{M}_i| = 1$. -/
theorem natCard_iInter_alternatingCoordZeroSet_powerSubThree (p n : ℕ) [Fact p.Prime] :
    Nat.card ↥(⋂ i : Fin 4, alternatingCoordZeroSet (powerSubThree p n) i) = 1 :=
  natCard_iInter_alternatingCoordZeroSet (powerSubThree p n)

private lemma invSqMap_eq_zero_iff {K : Type*} [Field K] {x : K} :
    invSqMap x = 0 ↔ x = 0 := by
  rw [invSqMap_eq_inv_sq, inv_eq_zero, sq_eq_zero_iff]

private lemma inter_pair_eq_card {G : Type*} [AddCommGroup G] (F : G → G) (i j : Fin 4)
    (g : G → Fin 4 → G) (π : (Fin 4 → G) → G)
    (hg : ∀ t, g t ∈ alternatingCoordZeroSet F i ∩ alternatingCoordZeroSet F j)
    (hπg : ∀ t, π (g t) = t)
    (hgπ : ∀ x, x ∈ alternatingCoordZeroSet F i ∩ alternatingCoordZeroSet F j → g (π x) = x) :
    Nat.card ↥(alternatingCoordZeroSet F i ∩ alternatingCoordZeroSet F j) = Nat.card G :=
  Nat.card_congr
    { toFun := fun x ↦ π x.1
      invFun := fun t ↦ ⟨g t, hg t⟩
      left_inv := fun x ↦ Subtype.ext (hgπ x.1 x.2)
      right_inv := hπg }

/-- Pairwise coordinate-zero intersection counts for `invSqMap` over a finite field $K$ of odd
characteristic: for $0 \le i < j < 4$, $|\mathcal{M}_i \cap \mathcal{M}_j| = 1$ when
$(i, j) \in \{(0, 2), (1, 3)\}$ and $|K|$ when $(i, j) \in \{(0, 1), (0, 3), (1, 2), (2, 3)\}$. -/
theorem natCard_inter_alternatingCoordZeroSet_invSqMap {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) {i j : Fin 4} (hij : i < j) :
    Nat.card
        ↥(alternatingCoordZeroSet (invSqMap : K → K) i ∩
            alternatingCoordZeroSet (invSqMap : K → K) j) =
      if (i, j) = (0, 2) ∨ (i, j) = (1, 3) then 1 else Nat.card K := by
  let _ := Fintype.ofFinite K
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hcases : ∀ a b : Fin 4, a < b →
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide
  rcases hcases i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right (by decide)]
    exact inter_pair_eq_card invSqMap 0 1 (fun t ↦ mkFour 0 0 t t) (fun x ↦ x 2)
      (fun t ↦ ⟨⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩,
        ⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩⟩)
      (fun _ ↦ rfl)
      (fun x ⟨⟨hM, h0⟩, ⟨_, h1⟩⟩ ↦ mkFour_eq h0 h1 rfl
        (by linear_combination -(mem_alternatingDiffSet.mp hM).1 + h0 - h1))
  · rw [ite_eq_left (by decide)]
    refine natCard_eq_one_of_eq_singleton_zero (Set.ext fun x ↦ ⟨fun ⟨⟨hM, h0⟩, ⟨_, h2z⟩⟩ ↦ ?_,
      fun hx ↦ hx.symm ▸ ⟨⟨zero_mem_alternatingDiffSet _, rfl⟩,
        ⟨zero_mem_alternatingDiffSet _, rfl⟩⟩⟩)
    rw [mem_alternatingDiffSet] at hM
    have h3 : x 3 = -x 1 := by linear_combination -hM.1 + h0 + h2z
    have hinv := hM.2
    rw [h0, h2z, h3, invSqMap_zero, invSqMap_neg] at hinv
    have hx1 : x 1 = 0 := invSqMap_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linear_combination -hinv : 2 * invSqMap (x 1) = 0)).resolve_left h2)
    exact fun_fin_four_eq_zero h0 hx1 h2z (by rw [h3, hx1, neg_zero])
  · rw [ite_eq_right (by decide)]
    exact inter_pair_eq_card invSqMap 0 3 (fun t ↦ mkFour 0 t t 0) (fun x ↦ x 1)
      (fun t ↦ ⟨⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩,
        ⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩⟩)
      (fun _ ↦ rfl)
      (fun x ⟨⟨hM, h0⟩, ⟨_, h3⟩⟩ ↦ mkFour_eq h0 rfl
        (by linear_combination (mem_alternatingDiffSet.mp hM).1 - h0 + h3) h3)
  · rw [ite_eq_right (by decide)]
    exact inter_pair_eq_card invSqMap 1 2 (fun t ↦ mkFour t 0 0 t) (fun x ↦ x 0)
      (fun t ↦ ⟨⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩,
        ⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩⟩)
      (fun _ ↦ rfl)
      (fun x ⟨⟨hM, h1⟩, ⟨_, h2z⟩⟩ ↦ mkFour_eq rfl h1 h2z
        (by linear_combination -(mem_alternatingDiffSet.mp hM).1 - h1 + h2z))
  · rw [ite_eq_left (by decide)]
    refine natCard_eq_one_of_eq_singleton_zero (Set.ext fun x ↦ ⟨fun ⟨⟨hM, h1⟩, ⟨_, h3⟩⟩ ↦ ?_,
      fun hx ↦ hx.symm ▸ ⟨⟨zero_mem_alternatingDiffSet _, rfl⟩,
        ⟨zero_mem_alternatingDiffSet _, rfl⟩⟩⟩)
    rw [mem_alternatingDiffSet] at hM
    have h2eq : x 2 = -x 0 := by linear_combination hM.1 + h1 + h3
    have hinv := hM.2
    rw [h1, h3, h2eq, invSqMap_zero, invSqMap_neg] at hinv
    have hx0 : x 0 = 0 := invSqMap_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linear_combination hinv : 2 * invSqMap (x 0) = 0)).resolve_left h2)
    exact fun_fin_four_eq_zero hx0 h1 (by rw [h2eq, hx0, neg_zero]) h3
  · rw [ite_eq_right (by decide)]
    exact inter_pair_eq_card invSqMap 2 3 (fun t ↦ mkFour t t 0 0) (fun x ↦ x 0)
      (fun t ↦ ⟨⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩,
        ⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩⟩)
      (fun _ ↦ rfl)
      (fun x ⟨⟨hM, h2z⟩, ⟨_, h3⟩⟩ ↦ mkFour_eq rfl
        (by linear_combination -(mem_alternatingDiffSet.mp hM).1 + h2z - h3) h2z h3)

/-- Pairwise coordinate-zero intersection counts for `powerSubThree p n` on $\mathbb{F}_{p^n}$ when
$p \ge 3$, $n > 0$, and $p^n > 3$: for $0 \le i < j < 4$,
$|\mathcal{M}_i \cap \mathcal{M}_j| = 1$ if $(i, j) \in \{(0, 2), (1, 3)\}$ and $p^n$ otherwise. -/
theorem natCard_inter_alternatingCoordZeroSet_powerSubThree {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : 0 < n) (hp3 : 3 < p ^ n) {i j : Fin 4} (hij : i < j) :
    Nat.card
        ↥(alternatingCoordZeroSet (powerSubThree p n) i ∩
            alternatingCoordZeroSet (powerSubThree p n) j) =
      if (i, j) = (0, 2) ∨ (i, j) = (1, 3) then 1 else p ^ n := by
  have hchar : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rw [powerSubThree_eq_invSqMap hn hp3,
    natCard_inter_alternatingCoordZeroSet_invSqMap hchar hij, GaloisField.card p n hn.ne']

private lemma powerSubThree_three_one_eq_const_one :
    powerSubThree 3 1 = fun _ : GaloisField 3 1 ↦ 1 := by
  funext x; rw [powerSubThree_def]; norm_num

private lemma mem_alternatingDiffSet_three_one {x : Fin 4 → GaloisField 3 1} :
    x ∈ alternatingDiffSet (powerSubThree 3 1) ↔ x 0 - x 1 + x 2 - x 3 = 0 := by
  rw [powerSubThree_three_one_eq_const_one, mem_alternatingDiffSet]; simp

/-- Counterexample for $(p, n) = (3, 1)$: because $x^{3^1 - 3} = x^0 = 1$ identically on
$\mathbb{F}_3$, the same-sign intersection $\mathcal{M}_0 \cap \mathcal{M}_2$ for
`powerSubThree 3 1` consists of all $(0, t, 0, -t)$ ($t \in \mathbb{F}_3$) and has cardinality
$3$. -/
theorem natCard_inter_alternatingCoordZeroSet_three_one_zero_two :
    Nat.card
        ↥(alternatingCoordZeroSet (powerSubThree 3 1) 0 ∩
            alternatingCoordZeroSet (powerSubThree 3 1) 2) = 3 := by
  refine (inter_pair_eq_card (powerSubThree 3 1) 0 2 (fun t ↦ mkFour 0 t 0 (-t)) (fun x ↦ x 1)
    (fun t ↦ ?_) (fun _ ↦ rfl) (fun x ⟨⟨hM, h0⟩, ⟨_, h2⟩⟩ ↦ ?_)).trans
    (GaloisField.card 3 1 one_ne_zero)
  · have hlin : (0 : GaloisField 3 1) - t + 0 - -t = 0 := by abel
    exact ⟨⟨mem_alternatingDiffSet_three_one.mpr hlin, rfl⟩,
      ⟨mem_alternatingDiffSet_three_one.mpr hlin, rfl⟩⟩
  · rw [mem_alternatingDiffSet_three_one] at hM
    exact mkFour_eq h0 rfl h2 (by linear_combination -hM + h0 + h2)

/-- Disproof of the $(0, 2)$ pairwise intersection claim at $(p, n) = (3, 1)$:
$|\mathcal{M}_0 \cap \mathcal{M}_2| \neq 1$. -/
theorem natCard_inter_alternatingCoordZeroSet_three_one_zero_two_ne_one :
    Nat.card
        ↥(alternatingCoordZeroSet (powerSubThree 3 1) 0 ∩
            alternatingCoordZeroSet (powerSubThree 3 1) 2) ≠ 1 := by
  rw [natCard_inter_alternatingCoordZeroSet_three_one_zero_two]; decide

end Intersections

/-! ### 3. Coordinate-Zero Set Cardinality $|\mathcal{M}_i|$ via Unit-Shift `diffEntry` -/

section CoordZeroCard

private lemma natCard_ne_zero {K : Type*} [Field K] [Finite K] :
    Nat.card {a : K // a ≠ 0} = Nat.card K - 1 := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma invSqMap_mul {K : Type*} [Field K] (a b : K) :
    invSqMap (a * b) = invSqMap a * invSqMap b := by
  rw [invSqMap_def, invSqMap_def, invSqMap_def, mul_zpow]

private lemma invSqMap_ne_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    invSqMap a ≠ 0 :=
  mt invSqMap_eq_zero_iff.mp ha

/-- Over any finite field $K$, each coordinate-zero subset $\mathcal{M}_i$ ($i \in \{0, 1, 2, 3\}$)
of `invSqMap` has cardinality $|K| + (|K| - 1)\,\delta_{x \mapsto x^{-2}}(1, 1)$. -/
theorem natCard_alternatingCoordZeroSet_invSqMap {K : Type*} [Field K] [Finite K] (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (invSqMap : K → K) i) =
      Nat.card K + (Nat.card K - 1) * diffEntry (invSqMap : K → K) 1 1 := by
  classical
  rw [natCard_alternatingCoordZeroSet_eq_three (invSqMap : K → K) i, ← natCard_ne_zero,
    diffEntry_def, ← Nat.card_prod, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x ↦
        if h2 : x.1 2 = 0 then Sum.inl (x.1 0)
        else Sum.inr (⟨x.1 2, h2⟩, ⟨x.1 0 / x.1 2, ?_⟩)
      invFun := fun s ↦ match s with
        | Sum.inl t => ⟨mkFour t t 0 0, ?_⟩
        | Sum.inr ⟨⟨a, ha⟩, ⟨y, hy⟩⟩ => ⟨mkFour (a * y) (a * (y + 1)) a 0, ?_⟩
      left_inv := fun x ↦ ?_
      right_inv := fun s ↦ ?_ }
  · obtain ⟨hM, h3⟩ := mem_alternatingCoordZeroSet.mp x.2
    rw [mem_alternatingDiffSet] at hM
    set a := x.1 2
    set y := x.1 0 / a
    have hx0 : x.1 0 = a * y := (mul_div_cancel₀ (x.1 0) h2).symm
    have hx1 : x.1 1 = a * (y + 1) := by
      rw [show x.1 1 = x.1 0 + a by linear_combination -hM.1 - h3, hx0]; ring
    have hinv := hM.2
    rw [hx0, hx1, h3, invSqMap_zero, sub_zero, invSqMap_mul, invSqMap_mul] at hinv
    have hder : invSqMap y - invSqMap (y + 1) + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hinv :
        invSqMap a * (invSqMap y - invSqMap (y + 1) + 1) = 0)).resolve_left (invSqMap_ne_zero h2)
    rw [discreteDeriv_def]; linear_combination -hder
  · exact mem_alternatingCoordZeroSet.mpr
      ⟨mem_alternatingDiffSet.mpr ⟨by abel, by abel⟩, rfl⟩
  · refine mem_alternatingCoordZeroSet.mpr
      ⟨mem_alternatingDiffSet.mpr ⟨by ring, ?_⟩, rfl⟩
    rw [discreteDeriv_def] at hy
    change invSqMap (a * y) - invSqMap (a * (y + 1)) + invSqMap a - invSqMap 0 = 0
    rw [invSqMap_mul, invSqMap_mul, invSqMap_zero, sub_zero]
    linear_combination -invSqMap a * hy
  · dsimp only
    obtain ⟨hM, h3⟩ := mem_alternatingCoordZeroSet.mp x.2
    rw [mem_alternatingDiffSet] at hM
    by_cases h2 : x.1 2 = 0
    · rw [dite_eq_left h2]
      exact Subtype.ext (mkFour_eq rfl (by linear_combination -hM.1 + h2 - h3) h2 h3)
    · rw [dite_eq_right h2]
      have hx0 : x.1 2 * (x.1 0 / x.1 2) = x.1 0 := mul_div_cancel₀ (x.1 0) h2
      exact Subtype.ext (mkFour_eq hx0.symm
        (by rw [mul_add, hx0, mul_one]; linear_combination -hM.1 - h3) rfl h3)
  · rcases s with t | ⟨⟨a, ha⟩, ⟨y, _⟩⟩
    · dsimp only; exact dite_eq_left rfl
    · dsimp only
      rw [dite_eq_right ha]
      congr 2
      exact Subtype.ext (mul_div_cancel_left₀ y ha)

/-- Over $\mathbb{F}_{p^n}$ with $n > 0$ and $p^n > 3$, each coordinate-zero subset $\mathcal{M}_i$
of `powerSubThree p n` has cardinality
$p^n + (p^n - 1)\,\delta_{x \mapsto x^{p^n - 3}}(1, 1)$. -/
theorem natCard_alternatingCoordZeroSet_powerSubThree_eq_diffEntry {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hp3 : 3 < p ^ n) (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (powerSubThree p n) i) =
      p ^ n + (p ^ n - 1) * diffEntry (powerSubThree p n) 1 1 := by
  rw [powerSubThree_eq_invSqMap hn hp3, natCard_alternatingCoordZeroSet_invSqMap,
    GaloisField.card p n hn.ne']

/-- Counterexample evaluation at $(p, n) = (3, 1)$: for every $i \in \{0, 1, 2, 3\}$, the
coordinate-zero subset $\mathcal{M}_i$ of `powerSubThree 3 1` over $\mathbb{F}_3$ has cardinality
$9$. -/
theorem natCard_alternatingCoordZeroSet_three_one (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (powerSubThree 3 1) i) = 9 := by
  rw [natCard_alternatingCoordZeroSet_eq_three (powerSubThree 3 1) i]
  have heq :
      Nat.card ↥(alternatingCoordZeroSet (powerSubThree 3 1) 3) =
        Nat.card (GaloisField 3 1 × GaloisField 3 1) :=
    Nat.card_congr
      { toFun := fun x ↦ (x.1 0, x.1 1)
        invFun := fun p ↦ ⟨mkFour p.1 p.2 (p.2 - p.1) 0, mem_alternatingCoordZeroSet.mpr
          ⟨mem_alternatingDiffSet_three_one.mpr
            (by change p.1 - p.2 + (p.2 - p.1) - 0 = 0; ring), rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨hM, h3⟩ := mem_alternatingCoordZeroSet.mp x.2
          rw [mem_alternatingDiffSet_three_one] at hM
          exact mkFour_eq rfl rfl (by linear_combination hM + h3) h3
        right_inv := fun _ ↦ rfl }
  rw [heq, Nat.card_prod, GaloisField.card 3 1 one_ne_zero]
  norm_num

end CoordZeroCard

/-! ### 4. All-Nonzero Solution Count $|\mathcal{M}^\circ|$ -/

section NonzeroSetCard

private abbrev NormTriple (K : Type*) [Field K] : Type _ :=
  {t : K × K × K //
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 - t.2.1 + t.2.2 - 1 = 0 ∧
      invSqMap t.1 - invSqMap t.2.1 + invSqMap t.2.2 - 1 = 0}

private abbrev VietaTriple (K : Type*) [Field K] : Type _ :=
  {t : K × K × K //
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧
      (t.2.2 - t.2.1) * ((t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2) = 0}

private lemma invSqMap_div {K : Type*} [Field K] (a b : K) :
    invSqMap (a / b) = invSqMap a / invSqMap b := by
  rw [invSqMap_def, invSqMap_def, invSqMap_def, div_zpow]

private def alternatingNonzeroEquivProdNormTriple {K : Type*} [Field K] :
    ↥(alternatingNonzeroSet (invSqMap : K → K)) ≃ {a : K // a ≠ 0} × NormTriple K where
  toFun x :=
    have hx := (mem_alternatingNonzeroSet_iff_forall_ne_zero.mp x.2).2
    have hM := mem_alternatingDiffSet.mp (mem_alternatingNonzeroSet.mp x.2).1
    have ha : x.1 3 ≠ 0 := hx 3
    (⟨x.1 3, ha⟩,
      ⟨(x.1 0 / x.1 3, x.1 1 / x.1 3, x.1 2 / x.1 3),
        div_ne_zero (hx 0) ha, div_ne_zero (hx 1) ha, div_ne_zero (hx 2) ha,
        by
          calc x.1 0 / x.1 3 - x.1 1 / x.1 3 + x.1 2 / x.1 3 - 1
              = (x.1 0 - x.1 1 + x.1 2 - x.1 3) / x.1 3 := by field_simp
            _ = 0 := by rw [hM.1, zero_div],
        by
          have hinv3 : invSqMap (x.1 3) ≠ 0 := invSqMap_ne_zero ha
          rw [invSqMap_div, invSqMap_div, invSqMap_div]
          calc invSqMap (x.1 0) / invSqMap (x.1 3) - invSqMap (x.1 1) / invSqMap (x.1 3) +
                invSqMap (x.1 2) / invSqMap (x.1 3) - 1
              = (invSqMap (x.1 0) - invSqMap (x.1 1) + invSqMap (x.1 2) - invSqMap (x.1 3)) /
                  invSqMap (x.1 3) := by field_simp
            _ = 0 := by rw [hM.2, zero_div]⟩)
  invFun p :=
    ⟨mkFour (p.1.1 * p.2.1.1) (p.1.1 * p.2.1.2.1) (p.1.1 * p.2.1.2.2) p.1.1, by
      rcases p with ⟨⟨a, ha⟩, ⟨⟨y1, y2, y3⟩, hy1, hy2, hy3, hlin, hinv⟩⟩
      refine mem_alternatingNonzeroSet_iff_forall_ne_zero.mpr
        ⟨mem_alternatingDiffSet.mpr ⟨by linear_combination a * hlin, ?_⟩, ?_⟩
      · change invSqMap (a * y1) - invSqMap (a * y2) + invSqMap (a * y3) - invSqMap a = 0
        rw [invSqMap_mul, invSqMap_mul, invSqMap_mul]
        linear_combination invSqMap a * hinv
      · intro i
        rcases fin_four_cases i with rfl | rfl | rfl | rfl
        · exact mul_ne_zero ha hy1
        · exact mul_ne_zero ha hy2
        · exact mul_ne_zero ha hy3
        · exact ha⟩
  left_inv x := Subtype.ext <| by
    have ha : x.1 3 ≠ 0 := (mem_alternatingNonzeroSet_iff_forall_ne_zero.mp x.2).2 3
    exact mkFour_eq (mul_div_cancel₀ _ ha).symm (mul_div_cancel₀ _ ha).symm
      (mul_div_cancel₀ _ ha).symm rfl
  right_inv := fun ⟨⟨a, ha⟩, ⟨⟨y1, y2, y3⟩, _⟩⟩ ↦
    Prod.ext rfl <| Subtype.ext <| Prod.ext (mul_div_cancel_left₀ y1 ha) <|
      Prod.ext (mul_div_cancel_left₀ y2 ha) (mul_div_cancel_left₀ y3 ha)

private def normTripleEquivVietaTriple {K : Type*} [Field K] :
    NormTriple K ≃ VietaTriple K where
  toFun t :=
    ⟨(t.1.1, t.1.2.1, t.1.1 * t.1.2.2), by
      rcases t with ⟨⟨y1, y2, y3⟩, hy1, hy2, hy3, hlin, hinv⟩
      refine ⟨hy1, hy2, mul_ne_zero hy1 hy3, by linear_combination y1 * hlin, ?_⟩
      rw [invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq] at hinv
      have hy1s : y1 ^ 2 ≠ 0 := pow_ne_zero 2 hy1
      have hy2s : y2 ^ 2 ≠ 0 := pow_ne_zero 2 hy2
      have hy3s : y3 ^ 2 ≠ 0 := pow_ne_zero 2 hy3
      have hclear : y2 ^ 2 * y3 ^ 2 - y1 ^ 2 * y3 ^ 2 + y1 ^ 2 * y2 ^ 2 -
          y1 ^ 2 * y2 ^ 2 * y3 ^ 2 = 0 := by
        have hmul : ((y1 ^ 2)⁻¹ - (y2 ^ 2)⁻¹ + (y3 ^ 2)⁻¹ - 1) *
            (y1 ^ 2 * y2 ^ 2 * y3 ^ 2) = 0 := by rw [hinv, zero_mul]
        have hid : ((y1 ^ 2)⁻¹ - (y2 ^ 2)⁻¹ + (y3 ^ 2)⁻¹ - 1) *
            (y1 ^ 2 * y2 ^ 2 * y3 ^ 2) =
            y2 ^ 2 * y3 ^ 2 - y1 ^ 2 * y3 ^ 2 + y1 ^ 2 * y2 ^ 2 -
              y1 ^ 2 * y2 ^ 2 * y3 ^ 2 := by field_simp
        rwa [hid] at hmul
      linear_combination -hclear + y2 ^ 2 * (y1 + y3 + y2 + 1) * hlin⟩
  invFun t :=
    ⟨(t.1.1, t.1.2.1, t.1.2.2 / t.1.1), by
      rcases t with ⟨⟨y, y2, z⟩, hy, hy2, hz, hquad, hfac⟩
      have hy3 : z / y ≠ 0 := div_ne_zero hz hy
      have hyz : y * (z / y) = z := mul_div_cancel₀ z hy
      have hlin : y - y2 + z / y - 1 = 0 := by
        have hmul : y * (y - y2 + z / y - 1) = 0 := by
          calc y * (y - y2 + z / y - 1) = y ^ 2 - (1 + y2) * y + y * (z / y) := by ring
            _ = y ^ 2 - (1 + y2) * y + z := by rw [hyz]
            _ = 0 := hquad
        exact (mul_eq_zero.mp hmul).resolve_left hy
      refine ⟨hy, hy2, hy3, hlin, ?_⟩
      rw [invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq]
      set y3 := z / y
      have hclear : y2 ^ 2 * y3 ^ 2 - y ^ 2 * y3 ^ 2 + y ^ 2 * y2 ^ 2 -
          y ^ 2 * y2 ^ 2 * y3 ^ 2 = 0 := by
        have hfac' : (y * y3 - y2) * ((y2 ^ 2 + 1) * (y * y3) + y2 * (y2 + 1) ^ 2) = 0 := by
          rwa [hyz]
        linear_combination -hfac' + y2 ^ 2 * (y + y3 + y2 + 1) * hlin
      have hprod : y ^ 2 * y2 ^ 2 * y3 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hy2)) (pow_ne_zero 2 hy3)
      refine mul_right_cancel₀ hprod ?_
      rw [zero_mul]
      calc ((y ^ 2)⁻¹ - (y2 ^ 2)⁻¹ + (y3 ^ 2)⁻¹ - 1) * (y ^ 2 * y2 ^ 2 * y3 ^ 2)
          = y2 ^ 2 * y3 ^ 2 - y ^ 2 * y3 ^ 2 + y ^ 2 * y2 ^ 2 -
              y ^ 2 * y2 ^ 2 * y3 ^ 2 := by field_simp
        _ = 0 := hclear⟩
  left_inv := fun ⟨⟨y1, y2, y3⟩, hy1, _⟩ ↦
    Subtype.ext <| Prod.ext rfl <| Prod.ext rfl (mul_div_cancel_left₀ y3 hy1)
  right_inv := fun ⟨⟨y, y2, z⟩, hy, _⟩ ↦
    Subtype.ext <| Prod.ext rfl <| Prod.ext rfl (mul_div_cancel₀ z hy)

private lemma card_branchA {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ((Finset.univ.filter fun t : K × K × K ↦
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0).card : ℤ) =
      2 * (Fintype.card K : ℤ) - 3 := by
  set nz : Finset K := Finset.univ.erase 0
  have hnz_card : nz.card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  set A1 : Finset (K × K × K) := nz.image fun y2 ↦ (1, y2, y2)
  set A2 : Finset (K × K × K) := nz.image fun y2 ↦ (y2, y2, y2)
  have hA_eq :
      (Finset.univ.filter fun t : K × K × K ↦
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0) = A1 ∪ A2 := by
    ext ⟨y, y2, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A1, A2,
      Finset.mem_image, nz, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨_, hy2, _, hquad, hz⟩
      have hzeq : z = y2 := sub_eq_zero.mp hz
      rw [hzeq] at hquad ⊢
      have hfac : (y - 1) * (y - y2) = 0 := by linear_combination hquad
      rcases mul_eq_zero.mp hfac with hy1 | hyy2
      · exact Or.inl ⟨y2, ⟨hy2, trivial⟩, by rw [sub_eq_zero.mp hy1]⟩
      · exact Or.inr ⟨y2, ⟨hy2, trivial⟩, by rw [sub_eq_zero.mp hyy2]⟩
    · rintro (⟨u, ⟨hu, _⟩, h⟩ | ⟨u, ⟨hu, _⟩, h⟩)
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        exact ⟨one_ne_zero, hu, hu, by ring, sub_self u⟩
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        exact ⟨hu, hu, hu, by ring, sub_self u⟩
  have hA1_card : A1.card = Fintype.card K - 1 :=
    (Finset.card_image_of_injective nz fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1).trans hnz_card
  have hA2_card : A2.card = Fintype.card K - 1 :=
    (Finset.card_image_of_injective nz fun _ _ h ↦ (Prod.mk.inj h).1).trans hnz_card
  have hinter : A1 ∩ A2 = {(1, 1, 1)} := by
    ext ⟨y, y2, z⟩
    simp only [Finset.mem_inter, A1, A2, Finset.mem_image, nz, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, _, rfl, rfl, rfl⟩, ⟨v, _, hv1, hv2, _⟩⟩
      exact ⟨rfl, hv2.symm.trans hv1, hv2.symm.trans hv1⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨⟨1, one_ne_zero, rfl, rfl, rfl⟩, ⟨1, one_ne_zero, rfl, rfl, rfl⟩⟩
  have h1le : 1 ≤ Fintype.card K := Fintype.card_pos
  have hcard_union := Finset.card_union_add_card_inter A1 A2
  rw [hinter, Finset.card_singleton, hA1_card, hA2_card] at hcard_union
  rw [hA_eq]
  omega

private lemma card_branchAB_inter {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) :
    ((Finset.univ.filter fun t : K × K × K ↦
        (t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0) ∧
        ((t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0)).card : ℤ) =
      1 + quadChar K (-3) * (2 + quadChar K (-3)) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set Sω : Finset K := Finset.univ.filter fun y2 : K ↦ y2 ^ 2 + y2 + 1 = 0
  have hSω_card : (Sω.card : ℤ) = 1 + quadChar K (-3) := by
    have hsub : Sω.card = Nat.card {y2 : K // y2 ^ 2 + y2 + 1 = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let aff : K ≃ K :=
      { toFun := fun u ↦ 2 * u + 1
        invFun := fun v ↦ (v - 1) / 2
        left_inv := fun u ↦ by dsimp only; rw [add_sub_cancel_right, mul_div_cancel_left₀ u h2]
        right_inv := fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ h2, sub_add_cancel] }
    have hiff (y2 : K) : y2 ^ 2 + y2 + 1 = 0 ↔ (aff y2) ^ 2 = -3 := by
      have hid : (aff y2) ^ 2 - (-3) = 4 * (y2 ^ 2 + y2 + 1) := by
        change (2 * y2 + 1) ^ 2 - _ = _; ring
      rw [← sub_eq_zero (a := (aff y2) ^ 2), hid, mul_eq_zero, or_iff_right h4]
    have hcongr : {y2 : K // y2 ^ 2 + y2 + 1 = 0} ≃ {u : K // u ^ 2 = -3} :=
      (Equiv.subtypeEquivRight hiff).trans (aff.subtypeEquiv fun _ ↦ Iff.rfl)
    rw [hsub, Nat.card_congr hcongr, natCard_sq_eq_eq_quadChar_add_one hK, add_comm]
  set AB := Finset.univ.filter fun t : K × K × K ↦
    (t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0) ∧
    ((t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0)
  have hAB_mem (t : K × K × K) :
      t ∈ AB ↔ t.2.1 ∈ Sω ∧ t.2.2 = t.2.1 ∧ (t.1 = 1 ∨ t.1 = t.2.1) := by
    rcases t with ⟨y, y2, z⟩
    simp only [AB, Sω, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hy2, _, hquad, hz⟩, hb⟩
      have hzeq : z = y2 := sub_eq_zero.mp hz
      rw [hzeq] at hquad hb ⊢
      have hcyc : y2 ^ 2 + y2 + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hb : 2 * y2 * (y2 ^ 2 + y2 + 1) = 0)).resolve_left
          (mul_ne_zero h2 hy2)
      rcases mul_eq_zero.mp (by linear_combination hquad : (y - 1) * (y - y2) = 0) with h1 | h2'
      · exact ⟨hcyc, rfl, Or.inl (sub_eq_zero.mp h1)⟩
      · exact ⟨hcyc, rfl, Or.inr (sub_eq_zero.mp h2')⟩
    · rintro ⟨hcyc, hzy2, hy_or⟩
      rw [hzy2]
      have hy2 : y2 ≠ 0 := by rintro rfl; norm_num at hcyc
      have hb : (y2 ^ 2 + 1) * y2 + y2 * (y2 + 1) ^ 2 = 0 := by linear_combination 2 * y2 * hcyc
      rcases hy_or with rfl | hyy2
      · exact ⟨⟨one_ne_zero, hy2, hy2, by ring, sub_self y2⟩, hb⟩
      · rw [hyy2]; exact ⟨⟨hy2, hy2, hy2, by ring, sub_self y2⟩, hb⟩
  rcases eq_or_ne (-3 : K) 0 with h30 | h3ne
  · have hAB_one : AB = {(1, 1, 1)} := by
      ext ⟨y, y2, z⟩
      rw [hAB_mem, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      simp only [Sω, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcyc, hzy2, hy_or⟩
        have hsq : (y2 - 1) ^ 2 = 0 := by linear_combination hcyc + y2 * h30
        have hy21 : y2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hy21] at hzy2 hy_or ⊢
        rcases hy_or with rfl | rfl <;> exact ⟨rfl, rfl, hzy2⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨by linear_combination -h30, rfl, Or.inl rfl⟩
    rw [hAB_one, Finset.card_singleton, h30, quadChar_zero]; norm_num
  · set B1 : Finset (K × K × K) := Sω.image fun y2 ↦ (1, y2, y2)
    set B2 : Finset (K × K × K) := Sω.image fun y2 ↦ (y2, y2, y2)
    have hAB_eq : AB = B1 ∪ B2 := by
      ext ⟨y, y2, z⟩
      rw [hAB_mem]
      simp only [Finset.mem_union, B1, B2, Finset.mem_image]
      constructor
      · rintro ⟨hω, hzy2, rfl | hyy2⟩
        · rw [hzy2]; exact Or.inl ⟨y2, hω, rfl⟩
        · rw [hzy2, hyy2]; exact Or.inr ⟨y2, hω, rfl⟩
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          exact ⟨hu, rfl, Or.inl rfl⟩
        · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          exact ⟨hu, rfl, Or.inr rfl⟩
    have hdisj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp ht2
      have huv : v = u := (Prod.mk.inj (Prod.mk.inj hv).2).1
      have hv1 : v = 1 := (Prod.mk.inj hv).1
      have hu1 : u = 1 := huv.symm.trans hv1
      rw [hu1] at hu
      exact h3ne (by linear_combination -(Finset.mem_filter.mp hu).2)
    have hB1 : B1.card = Sω.card :=
      Finset.card_image_of_injective Sω fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1
    have hB2 : B2.card = Sω.card :=
      Finset.card_image_of_injective Sω fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hAB_eq, Finset.card_union_of_disjoint hdisj, hB1, hB2, Nat.cast_add, hSω_card]
    linear_combination -(quadChar_sq_one h3ne)

private lemma card_branchB {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) :
    ((Finset.univ.filter fun t : K × K × K ↦
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧
          (t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0).card : ℤ) =
      (Fintype.card K : ℤ) - 4 - 2 * quadChar K (-1) + lambdaTwoSum K := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set SB : Finset K := Finset.univ.filter fun y2 : K ↦ y2 ≠ 0 ∧ y2 ≠ -1 ∧ y2 ^ 2 + 1 ≠ 0
  let zOf : K → K := fun y2 ↦ -(y2 * (y2 + 1) ^ 2) / (y2 ^ 2 + 1)
  set B := Finset.univ.filter fun t : K × K × K ↦
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧
      (t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0
  have hB_mem (t : K × K × K) :
      t ∈ B ↔ t.2.1 ∈ SB ∧ t.2.2 = zOf t.2.1 ∧ t.1 ^ 2 - (1 + t.2.1) * t.1 + zOf t.2.1 = 0 := by
    rcases t with ⟨y, y2, z⟩
    simp only [B, SB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hy2, hz, hquad, hb⟩
      have hy2_neg1 : y2 ≠ -1 := by
        rintro rfl
        exact hz ((mul_eq_zero.mp (by linear_combination hb : 2 * z = 0)).resolve_left h2)
      have hy2_sq : y2 ^ 2 + 1 ≠ 0 := by
        intro hsq
        have hmul : 2 * y2 ^ 2 = 0 := by linear_combination hb - (z + y2) * hsq
        exact pow_ne_zero 2 hy2 ((mul_eq_zero.mp hmul).resolve_left h2)
      have hzeq : z = zOf y2 := (eq_div_iff hy2_sq).mpr (by linear_combination hb)
      rw [hzeq] at hquad ⊢
      exact ⟨⟨hy2, hy2_neg1, hy2_sq⟩, rfl, hquad⟩
    · rintro ⟨⟨hy2, hy2_neg1, hy2_sq⟩, rfl, hquad⟩
      have hy21 : y2 + 1 ≠ 0 := fun h ↦ hy2_neg1 (eq_neg_of_add_eq_zero_left h)
      have hz : zOf y2 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hy2 (pow_ne_zero 2 hy21))) hy2_sq
      have hy : y ≠ 0 := by rintro rfl; exact hz (by linear_combination hquad)
      exact ⟨hy, hy2, hz, hquad, by dsimp only [zOf]; field_simp; ring⟩
  have hB_fiber :
      (B.card : ℤ) =
        ∑ y2 ∈ SB, (Nat.card {y : K // y ^ 2 - (1 + y2) * y + zOf y2 = 0} : ℤ) := by
    have hcongr :
        {t : K × K × K // t ∈ B} ≃
          Σ y2 : {x : K // x ∈ SB}, {y : K // y ^ 2 - (1 + y2.1) * y + zOf y2.1 = 0} :=
      { toFun := fun ⟨⟨y, y2, z⟩, ht⟩ ↦
          let ⟨h1, _, h3⟩ := (hB_mem (y, y2, z)).mp ht; ⟨⟨y2, h1⟩, ⟨y, h3⟩⟩
        invFun := fun ⟨⟨y2, h1⟩, ⟨y, h3⟩⟩ ↦
          ⟨(y, y2, zOf y2), (hB_mem (y, y2, zOf y2)).mpr ⟨h1, rfl, h3⟩⟩
        left_inv := fun ⟨⟨y, y2, z⟩, ht⟩ ↦
          Subtype.ext <| Prod.ext rfl <| Prod.ext rfl ((hB_mem (y, y2, z)).mp ht).2.1.symm
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [← Fintype.card_coe B, Fintype.card_congr hcongr, Fintype.card_sigma, Nat.cast_sum,
      ← Finset.sum_coe_sort SB]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.card_eq_fintype_card]
  have hfib_val : ∀ y2 ∈ SB,
      (Nat.card {y : K // y ^ 2 - (1 + y2) * y + zOf y2 = 0} : ℤ) =
        1 + quadChar K ((y2 ^ 2 + 1) * (y2 ^ 2 + 4 * y2 + 1)) := by
    intro y2 hy2_mem
    obtain ⟨_, hy2_neg1, hy2_sq⟩ := (Finset.mem_filter.mp hy2_mem).2
    have hy21 : y2 + 1 ≠ 0 := fun h ↦ hy2_neg1 (eq_neg_of_add_eq_zero_left h)
    let aff : K ≃ K :=
      { toFun := fun u ↦ 2 * u - (1 + y2)
        invFun := fun v ↦ (v + (1 + y2)) / 2
        left_inv := fun u ↦ by dsimp only; rw [sub_add_cancel, mul_div_cancel_left₀ u h2]
        right_inv := fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ h2, add_sub_cancel_right] }
    have hiff (y : K) :
        y ^ 2 - (1 + y2) * y + zOf y2 = 0 ↔
          (aff y) ^ 2 = (y2 + 1) ^ 2 * ((y2 ^ 2 + 4 * y2 + 1) / (y2 ^ 2 + 1)) := by
      have hid : (aff y) ^ 2 - (y2 + 1) ^ 2 * ((y2 ^ 2 + 4 * y2 + 1) / (y2 ^ 2 + 1)) =
          4 * (y ^ 2 - (1 + y2) * y + zOf y2) := by
        change (2 * y - (1 + y2)) ^ 2 - _ = 4 * (y ^ 2 - (1 + y2) * y + zOf y2)
        dsimp only [zOf]; field_simp; ring
      rw [← sub_eq_zero (a := (aff y) ^ 2), hid, mul_eq_zero, or_iff_right h4]
    have hcongr :
        {y : K // y ^ 2 - (1 + y2) * y + zOf y2 = 0} ≃
          {u : K // u ^ 2 = (y2 + 1) ^ 2 * ((y2 ^ 2 + 4 * y2 + 1) / (y2 ^ 2 + 1))} :=
      (Equiv.subtypeEquivRight hiff).trans (aff.subtypeEquiv fun _ ↦ Iff.rfl)
    rw [Nat.card_congr hcongr,
      natCard_sq_eq_eq_quadChar_add_one hK, map_mul, quadChar_sq_one' hy21, one_mul, quadChar_div,
      ← map_mul, mul_comm (y2 ^ 2 + 4 * y2 + 1), add_comm]
  rw [hB_fiber, Finset.sum_congr rfl hfib_val, Finset.sum_add_distrib, Finset.sum_const, nsmul_one]
  set Si : Finset K := Finset.univ.filter fun x : K ↦ x ^ 2 + 1 = 0
  have hSi_card : (Si.card : ℤ) = 1 + quadChar K (-1) := by
    have hsub : Si.card = Nat.card {x : K // x ^ 2 = -1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x
      simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [hsub, natCard_sq_eq_eq_quadChar_add_one hK, add_comm]
  have hpart : Finset.univ = SB ∪ ({0, -1} ∪ Si) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, SB, Si, Finset.mem_filter, true_and,
      Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hx0 : x = 0; · exact Or.inr (Or.inl (Or.inl hx0))
    by_cases hx1 : x = -1; · exact Or.inr (Or.inl (Or.inr hx1))
    by_cases hxsq : x ^ 2 + 1 = 0; · exact Or.inr (Or.inr hxsq)
    exact Or.inl ⟨hx0, hx1, hxsq⟩
  have hdisj1 : Disjoint SB ({0, -1} ∪ Si) := by
    rw [Finset.disjoint_left]
    intro x hxSB hxrest
    obtain ⟨hx0, hx1, hxsq⟩ := (Finset.mem_filter.mp hxSB).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Si, Finset.mem_filter,
      Finset.mem_univ, true_and] at hxrest
    rcases hxrest with (rfl | rfl) | h
    · exact hx0 rfl
    · exact hx1 rfl
    · exact hxsq h
  have hdisj2 : Disjoint ({0, -1} : Finset K) Si := by
    rw [Finset.disjoint_left]
    intro x hxpair hxi
    have hxsq : x ^ 2 + 1 = 0 := (Finset.mem_filter.mp hxi).2
    rcases Finset.mem_insert.mp hxpair with rfl | hxneg1
    · norm_num at hxsq
    · rw [Finset.mem_singleton.mp hxneg1] at hxsq
      exact h2 (by linear_combination hxsq)
  have h0_ne_neg1 : (0 : K) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have hSB_card : (SB.card : ℤ) = (Fintype.card K : ℤ) - 3 - quadChar K (-1) := by
    have hu := congrArg Finset.card hpart
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2, Finset.card_pair h0_ne_neg1] at hu
    have huz : (Fintype.card K : ℤ) = (SB.card : ℤ) + (2 + (Si.card : ℤ)) := by exact_mod_cast hu
    rw [hSi_card] at huz; linarith
  let f : K → ℤ := fun x ↦ quadChar K ((x ^ 2 + 1) * (x ^ 2 + 4 * x + 1))
  have hf_sum : (∑ x : K, f x) = lambdaTwoSum K := by
    rw [lambdaTwoSum_def, finsum_eq_sum_of_fintype]
  have hf_Si : (∑ x ∈ Si, f x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      dsimp only [f]; rw [(Finset.mem_filter.mp hx).2, zero_mul, quadChar_zero]
  have hf0 : f 0 = 1 := by dsimp only [f]; norm_num
  have hf_neg1 : f (-1) = quadChar K (-1) := by
    dsimp only [f]
    rw [show ((-1 : K) ^ 2 + 1) * ((-1) ^ 2 + 4 * (-1) + 1) = (-1) * 2 ^ 2 by ring,
      map_mul, quadChar_sq_one' h2, mul_one]
  have hsum_split : (∑ x : K, f x) = (∑ x ∈ SB, f x) + (1 + quadChar K (-1)) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_pair h0_ne_neg1,
      hf0, hf_neg1, hf_Si, add_zero]
  change (SB.card : ℤ) + ∑ x ∈ SB, f x = _
  rw [hSB_card]; linarith

/-- Exact cardinality of the all-nonzero alternating difference subset $\mathcal{M}^\circ$ for
`invSqMap` over any finite field $K$ of odd characteristic:
$|\mathcal{M}^\circ| = (|K| - 1)(3|K| - 8 - 2\eta(-1) - \eta(-3)(2 + \eta(-3)) + \lambda_2(K))$. -/
theorem natCard_alternatingNonzeroSet_invSqMap {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) :
    (Nat.card ↥(alternatingNonzeroSet (invSqMap : K → K)) : ℤ) =
      ((Nat.card K : ℤ) - 1) *
        (3 * (Nat.card K : ℤ) - 8 - 2 * quadChar K (-1) -
          quadChar K (-3) * (2 + quadChar K (-3)) + lambdaTwoSum K) := by
  classical
  let _ := Fintype.ofFinite K
  have h1le : 1 ≤ Nat.card K := Finite.one_lt_card.le
  rw [Nat.card_congr (alternatingNonzeroEquivProdNormTriple.trans
    (Equiv.prodCongr (Equiv.refl _) normTripleEquivVietaTriple)),
    Nat.card_prod, natCard_ne_zero, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one]
  congr 1
  rw [Nat.card_eq_fintype_card (α := VietaTriple K), Fintype.card_subtype,
    Nat.card_eq_fintype_card (α := K)]
  set A := Finset.univ.filter fun t : K × K × K ↦
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0
  set B := Finset.univ.filter fun t : K × K × K ↦
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
      t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧
      (t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0
  have hunion :
      (Finset.univ.filter fun t : K × K × K ↦
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧
          (t.2.2 - t.2.1) * ((t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2) = 0) =
        A ∪ B := by
    ext t
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mul_eq_zero]
    tauto
  have hinter_eq :
      A ∩ B = Finset.univ.filter fun t : K × K × K ↦
        (t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 2 - (1 + t.2.1) * t.1 + t.2.2 = 0 ∧ t.2.2 - t.2.1 = 0) ∧
        ((t.2.1 ^ 2 + 1) * t.2.2 + t.2.1 * (t.2.1 + 1) ^ 2 = 0) := by
    ext t; simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hiez : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  rw [hunion]
  have hA := card_branchA (K := K)
  have hB := card_branchB hK
  have hAB : ((A ∩ B).card : ℤ) = 1 + quadChar K (-3) * (2 + quadChar K (-3)) := by
    rw [hinter_eq]; exact card_branchAB_inter hK
  linarith

/-- Unconditional exact cardinality of $\mathcal{M}^\circ$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ for every odd prime $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$):
$|\mathcal{M}^\circ| = (p^n - 1)(3 p^n - 8 - 2\eta(-1) - \eta(-3)(2 + \eta(-3)) +
\lambda_{2,p^n})$. -/
theorem natCard_alternatingNonzeroSet_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    (Nat.card ↥(alternatingNonzeroSet (powerSubThree p n)) : ℤ) =
      ((p : ℤ) ^ n - 1) *
        (3 * (p : ℤ) ^ n - 8 - 2 * quadChar (GaloisField p n) (-1) -
          quadChar (GaloisField p n) (-3) * (2 + quadChar (GaloisField p n) (-3)) +
          lambdaTwoSum (GaloisField p n)) := by
  have hset :
      alternatingNonzeroSet (powerSubThree p n) =
        alternatingNonzeroSet (invSqMap : GaloisField p n → GaloisField p n) := by
    ext x
    rw [mem_alternatingNonzeroSet_iff_forall_ne_zero, mem_alternatingNonzeroSet_iff_forall_ne_zero]
    refine and_congr_left fun hx ↦ ?_
    rw [mem_alternatingDiffSet, mem_alternatingDiffSet,
      powerSubThree_apply_of_three_le_of_ne_zero hp hn (hx 0),
      powerSubThree_apply_of_three_le_of_ne_zero hp hn (hx 1),
      powerSubThree_apply_of_three_le_of_ne_zero hp hn (hx 2),
      powerSubThree_apply_of_three_le_of_ne_zero hp hn (hx 3)]
  have hchar : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rw [hset, natCard_alternatingNonzeroSet_invSqMap hchar, GaloisField.card p n hn.ne',
    Nat.cast_pow]

end NonzeroSetCard

/-! ### 5. Four-Set Inclusion–Exclusion Identity for `alternatingDiffCount` -/

section InclusionExclusion

/-- Over any ring without zero divisors, the alternating difference solution set $\mathcal{M}(F)$
decomposes as $\mathcal{M}^\circ(F) \cup \bigcup_{i=0}^3 \mathcal{M}_i(F)$. -/
theorem alternatingDiffSet_eq_union {R : Type*} [Ring R] [NoZeroDivisors R] (F : R → R) :
    alternatingDiffSet F = alternatingNonzeroSet F ∪ ⋃ i : Fin 4, alternatingCoordZeroSet F i := by
  ext x
  simp only [Set.mem_union, mem_alternatingNonzeroSet_iff_forall_ne_zero, Set.mem_iUnion,
    mem_alternatingCoordZeroSet]
  constructor
  · intro hx
    by_cases hall : ∀ i : Fin 4, x i ≠ 0
    · exact Or.inl ⟨hx, hall⟩
    · push Not at hall; obtain ⟨i, hi⟩ := hall; exact Or.inr ⟨i, hx, hi⟩
  · rintro (⟨hx, _⟩ | ⟨_, hx, _⟩) <;> exact hx

/-- Over any ring $R$, the all-nonzero subset $\mathcal{M}^\circ(F)$ is disjoint from the union
$\bigcup_{i=0}^3 \mathcal{M}_i(F)$ of the coordinate-zero subsets. -/
theorem disjoint_alternatingNonzeroSet_iUnion {R : Type*} [Ring R] (F : R → R) :
    Disjoint (alternatingNonzeroSet F) (⋃ i : Fin 4, alternatingCoordZeroSet F i) := by
  rw [Set.disjoint_left]
  intro x hx0 hxi
  obtain ⟨_, hprod⟩ := mem_alternatingNonzeroSet.mp hx0
  obtain ⟨i, _, hi0⟩ := Set.mem_iUnion.mp hxi
  apply hprod
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> simp [hi0]

private lemma card_union_four_finset {α : Type*} [DecidableEq α] (s0 s1 s2 s3 : Finset α) :
    ((s0 ∪ s1 ∪ s2 ∪ s3).card : ℤ) =
      (s0.card : ℤ) + s1.card + s2.card + s3.card -
        ((s0 ∩ s1).card + (s0 ∩ s2).card + (s0 ∩ s3).card +
          (s1 ∩ s2).card + (s1 ∩ s3).card + (s2 ∩ s3).card) +
        ((s0 ∩ s1 ∩ s2).card + (s0 ∩ s1 ∩ s3).card +
          (s0 ∩ s2 ∩ s3).card + (s1 ∩ s2 ∩ s3).card) -
        (s0 ∩ s1 ∩ s2 ∩ s3).card := by
  set U := s0 ∪ s1 ∪ s2 ∪ s3
  let ind : Finset α → α → ℤ := fun A x ↦ if x ∈ A then 1 else 0
  have hind_sum : ∀ A : Finset α, A ⊆ U → (∑ x ∈ U, ind A x) = (A.card : ℤ) := fun A hAU ↦ by
    dsimp only [ind]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU]
  have hind_mul : ∀ (A B : Finset α) (x : α), ind A x * ind B x = ind (A ∩ B) x := fun A B x ↦ by
    dsimp only [ind]
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (Finset.mem_inter.mpr ⟨hA, hB⟩), mul_one]
    · rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right (fun h ↦ hB (Finset.mem_inter.mp h).2),
        mul_zero]
    · rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right (fun h ↦ hA (Finset.mem_inter.mp h).1),
        zero_mul]
    · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right (fun h ↦ hA (Finset.mem_inter.mp h).1),
        zero_mul]
  have hprod_zero : ∀ x ∈ U,
      (1 - ind s0 x) * (1 - ind s1 x) * (1 - ind s2 x) * (1 - ind s3 x) = 0 := by
    intro x hx
    simp only [U, Finset.mem_union] at hx
    dsimp only [ind]
    rcases hx with ((h0 | h1) | h2) | h3 <;> simp [*]
  have hexpand : ∀ x : α,
      (1 : ℤ) - ((1 - ind s0 x) * (1 - ind s1 x) * (1 - ind s2 x) * (1 - ind s3 x)) =
        ind s0 x + ind s1 x + ind s2 x + ind s3 x -
          (ind (s0 ∩ s1) x + ind (s0 ∩ s2) x + ind (s0 ∩ s3) x +
            ind (s1 ∩ s2) x + ind (s1 ∩ s3) x + ind (s2 ∩ s3) x) +
          (ind (s0 ∩ s1 ∩ s2) x + ind (s0 ∩ s1 ∩ s3) x +
            ind (s0 ∩ s2 ∩ s3) x + ind (s1 ∩ s2 ∩ s3) x) -
          ind (s0 ∩ s1 ∩ s2 ∩ s3) x := fun x ↦ by simp only [← hind_mul]; ring
  have hsumU : (U.card : ℤ) =
      ∑ x ∈ U, (1 - (1 - ind s0 x) * (1 - ind s1 x) * (1 - ind s2 x) * (1 - ind s3 x)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hprod_zero x hx, sub_zero]]; simp
  rw [hsumU]
  simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs0 : s0 ⊆ U := Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs1 : s1 ⊆ U := Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs2 : s2 ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hs3 : s3 ⊆ U := Finset.subset_union_right
  rw [hind_sum s0 hs0, hind_sum s1 hs1, hind_sum s2 hs2, hind_sum s3 hs3,
    hind_sum (s0 ∩ s1) (Finset.inter_subset_left.trans hs0),
    hind_sum (s0 ∩ s2) (Finset.inter_subset_left.trans hs0),
    hind_sum (s0 ∩ s3) (Finset.inter_subset_left.trans hs0),
    hind_sum (s1 ∩ s2) (Finset.inter_subset_left.trans hs1),
    hind_sum (s1 ∩ s3) (Finset.inter_subset_left.trans hs1),
    hind_sum (s2 ∩ s3) (Finset.inter_subset_left.trans hs2),
    hind_sum (s0 ∩ s1 ∩ s2) (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hs0)),
    hind_sum (s0 ∩ s1 ∩ s3) (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hs0)),
    hind_sum (s0 ∩ s2 ∩ s3) (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hs0)),
    hind_sum (s1 ∩ s2 ∩ s3) (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hs1)),
    hind_sum (s0 ∩ s1 ∩ s2 ∩ s3)
      (Finset.inter_subset_left.trans
        (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hs0)))]

/-- Total alternating difference solution count $M$ for `invSqMap` over any finite field $K$ of odd
characteristic:
$M = 1 + (|K| - 1)(3|K| + \lambda_2(K) + 4\,\delta_{x \mapsto x^{-2}}(1, 1) - 8 - 2\eta(-1) -
\eta(-3)(2 + \eta(-3)))$. -/
theorem alternatingDiffCount_invSqMap {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    (alternatingDiffCount (invSqMap : K → K) : ℤ) =
      1 + ((Nat.card K : ℤ) - 1) *
        (3 * (Nat.card K : ℤ) + lambdaTwoSum K +
          4 * (diffEntry (invSqMap : K → K) 1 1 : ℤ) - 8 -
          2 * quadChar K (-1) - quadChar K (-3) * (2 + quadChar K (-3))) := by
  classical
  let _ := Fintype.ofFinite (Fin 4 → K)
  let finOf : Set (Fin 4 → K) → Finset (Fin 4 → K) :=
    fun S ↦ @Finset.filter _ (· ∈ S) (Classical.decPred _) Finset.univ
  have hmem_finOf {S : Set (Fin 4 → K)} {x : Fin 4 → K} : x ∈ finOf S ↔ x ∈ S := by
    dsimp only [finOf]
    rw [@Finset.mem_filter _ (· ∈ S) (Classical.decPred _)]
    exact and_iff_right (Finset.mem_univ x)
  have hcard_finOf (S : Set (Fin 4 → K)) : ((finOf S).card : ℤ) = (Nat.card ↥S : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfinOf_union (A B : Set (Fin 4 → K)) : finOf (A ∪ B) = finOf A ∪ finOf B := by
    ext x; simp only [Finset.mem_union, hmem_finOf, Set.mem_union]
  have hfinOf_inter (A B : Set (Fin 4 → K)) : finOf (A ∩ B) = finOf A ∩ finOf B := by
    ext x; simp only [Finset.mem_inter, hmem_finOf, Set.mem_inter_iff]
  set F : K → K := invSqMap
  set M0 : Set (Fin 4 → K) := alternatingNonzeroSet F
  set Mi : Fin 4 → Set (Fin 4 → K) := alternatingCoordZeroSet F
  have h1le : 1 ≤ Nat.card K := Finite.one_lt_card.le
  have hunion_set : alternatingDiffSet F = M0 ∪ (Mi 0 ∪ Mi 1 ∪ Mi 2 ∪ Mi 3) := by
    rw [alternatingDiffSet_eq_union F]
    congr 1; ext x; simp only [Set.mem_iUnion, Set.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> tauto,
      fun h ↦ by
        rcases h with ((h | h) | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩⟩
  have hdisj_set : Disjoint M0 (Mi 0 ∪ Mi 1 ∪ Mi 2 ∪ Mi 3) := by
    refine Disjoint.mono_right (fun x hx ↦ ?_) (disjoint_alternatingNonzeroSet_iUnion F)
    simp only [Set.mem_union] at hx; rw [Set.mem_iUnion]
    rcases hx with ((h | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hiInter_eq : Mi 0 ∩ Mi 1 ∩ Mi 2 ∩ Mi 3 = ⋂ i : Fin 4, Mi i := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i ↦ by
        rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> assumption,
      fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩
  have hdisj_fin : Disjoint (finOf M0) (finOf (Mi 0 ∪ Mi 1 ∪ Mi 2 ∪ Mi 3)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Set.disjoint_left.mp hdisj_set (hmem_finOf.mp hx1) (hmem_finOf.mp hx2)
  rw [alternatingDiffCount_def]
  have hM_card :
      (Nat.card ↥(alternatingDiffSet F) : ℤ) =
        ((finOf M0).card : ℤ) +
          (finOf (Mi 0) ∪ finOf (Mi 1) ∪ finOf (Mi 2) ∪ finOf (Mi 3)).card := by
    rw [← hcard_finOf, hunion_set, hfinOf_union M0 _,
      Finset.card_union_of_disjoint hdisj_fin, Nat.cast_add]
    simp only [hfinOf_union]
  rw [hM_card, hcard_finOf, natCard_alternatingNonzeroSet_invSqMap hK, card_union_four_finset]
  simp only [← hfinOf_inter, hcard_finOf]
  have hMi (i : Fin 4) :
      (Nat.card ↥(Mi i) : ℤ) =
        (Nat.card K : ℤ) + ((Nat.card K : ℤ) - 1) * (diffEntry F 1 1 : ℤ) := by
    rw [natCard_alternatingCoordZeroSet_invSqMap i]; push_cast [Nat.cast_sub h1le]; rfl
  rw [hMi 0, hMi 1, hMi 2, hMi 3,
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (0 : Fin 4) < 1),
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (0 : Fin 4) < 2),
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (0 : Fin 4) < 3),
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (1 : Fin 4) < 2),
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (1 : Fin 4) < 3),
    natCard_inter_alternatingCoordZeroSet_invSqMap hK (by decide : (2 : Fin 4) < 3),
    natCard_inter_three_alternatingCoordZeroSet F (by decide : (0 : Fin 4) < 1) (by decide),
    natCard_inter_three_alternatingCoordZeroSet F (by decide : (0 : Fin 4) < 1) (by decide),
    natCard_inter_three_alternatingCoordZeroSet F (by decide : (0 : Fin 4) < 2) (by decide),
    natCard_inter_three_alternatingCoordZeroSet F (by decide : (1 : Fin 4) < 2) (by decide),
    hiInter_eq, natCard_iInter_alternatingCoordZeroSet F,
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  push_cast
  ring

/-- Specialization of the total alternating difference solution count $M$ to `powerSubThree p n`
over $\mathbb{F}_{p^n}$ for any odd prime $p \ge 3$, $n > 0$, and $p^n > 3$:
$M = 1 + (p^n - 1)(3 p^n + \lambda_{2,p^n} + 4\,\delta_F(1, 1) - 8 - 2\eta(-1) -
\eta(-3)(2 + \eta(-3)))$. -/
theorem alternatingDiffCount_powerSubThree_eq_diffEntry {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (hp3 : 3 < p ^ n) :
    (alternatingDiffCount (powerSubThree p n) : ℤ) =
      1 + ((p : ℤ) ^ n - 1) *
        (3 * (p : ℤ) ^ n + lambdaTwoSum (GaloisField p n) +
          4 * (diffEntry (powerSubThree p n) 1 1 : ℤ) - 8 -
          2 * quadChar (GaloisField p n) (-1) -
          quadChar (GaloisField p n) (-3) * (2 + quadChar (GaloisField p n) (-3))) := by
  have hchar : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rw [powerSubThree_eq_invSqMap hn hp3, alternatingDiffCount_invSqMap hchar,
    GaloisField.card p n hn.ne', Nat.cast_pow]

/-- Counterexample evaluation at $(p, n) = (3, 1)$: because $x^{3^1 - 3} = 1$ identically on
$\mathbb{F}_3$, the alternating difference system has $3^3 = 27$ solutions. -/
theorem alternatingDiffCount_powerSubThree_three_one :
    alternatingDiffCount (powerSubThree 3 1) = 27 := by
  rw [alternatingDiffCount_def]
  have heq :
      Nat.card ↥(alternatingDiffSet (powerSubThree 3 1)) =
        Nat.card (GaloisField 3 1 × GaloisField 3 1 × GaloisField 3 1) :=
    Nat.card_congr
      { toFun := fun x ↦ (x.1 0, x.1 1, x.1 2)
        invFun := fun t ↦ ⟨mkFour t.1 t.2.1 t.2.2 (t.1 - t.2.1 + t.2.2),
          mem_alternatingDiffSet_three_one.mpr
            (by change t.1 - t.2.1 + t.2.2 - (t.1 - t.2.1 + t.2.2) = 0; ring)⟩
        left_inv := fun x ↦ Subtype.ext <| mkFour_eq rfl rfl rfl
          (by linear_combination -(mem_alternatingDiffSet_three_one.mp x.2))
        right_inv := fun _ ↦ rfl }
  rw [heq, Nat.card_prod, Nat.card_prod, GaloisField.card 3 1 one_ne_zero]
  norm_num

end InclusionExclusion

end Papers.arxiv_2108_03088
