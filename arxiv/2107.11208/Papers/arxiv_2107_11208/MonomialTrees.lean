module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Burton, "Entropy, Derivation
   Operators and Huffman Trees", arXiv:2107.11208 (v1), https://arxiv.org/abs/2107.11208.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11208.Trees

/-!
# Section 3 (Continued): Tree Weight, Derivation Theorem, Monomial Trees, and Entropy Bound

This module formalizes Definition 6, Theorem 7, Theorem 8, the iterated power formula,
Definition 9, Lemma 10, and Theorem 11 of Simon Burton, *Entropy, Derivation Operators and
Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.treeWeight`: Definition 6 (weight
  $W(\Delta_X) = \sum_{\mathrm{Leaf}(Y, \Delta_X)} \mathrm{Depth}(Y, \Delta_X) |Y|$).
* `Papers.arxiv_2107_11208.iteratedMultisetPow` and `iteratedTreePow`: iterated Cartesian
  powers $X^n$ and $\Delta_X^n$.
* `Papers.arxiv_2107_11208.IsMonomialTree`: Definition 9 (monomial tree over a multiset $X$).
* `Papers.arxiv_2107_11208.IsEquiNormTree`: a monomial tree in which every internal node
  joins two subtrees of equal norm $|X_1| = |X_2|$.

## Main results

* `Papers.arxiv_2107_11208.treeWeight_scalarAct` and `treeWeight_leftThickening`:
  Theorem 7 ($W(k \cdot \Delta_X) = k W(\Delta_X)$ and $W(Y \cdot \Delta_X) = |Y| W(\Delta_X)$).
* `Papers.arxiv_2107_11208.treeWeight_treeProd`: Theorem 8
  ($W(\Delta_X \times \Delta_Y) = |X| W(\Delta_Y) + W(\Delta_X) |Y|$).
* `Papers.arxiv_2107_11208.treeWeight_iteratedTreePow`: the power formula
  $W(\Delta_X^n) = n |X|^{n-1} W(\Delta_X)$ on line 401.
* `Papers.arxiv_2107_11208.IsMonomialTree.treeProd`: Lemma 10 (the product of two monomial
  trees is monomial).
* `Papers.arxiv_2107_11208.multisetEntropy_le_treeWeight`: Theorem 11
  ($w(X) \le W(\Delta_X)$ for any monomial tree $\Delta_X$).
* `Papers.arxiv_2107_11208.multisetEntropy_eq_treeWeight_iff_isEquiNormTree`: equality
  $w(X) = W(\Delta_X)$ holds for a monomial tree $\Delta_X$ if and only if $\Delta_X$ is an
  equi-norm tree.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Definition 6: Weight $W(\Delta_X)$ and Theorems 7 and 8 -/

/-- Definition 6: The weight $W(\Delta_X) \in \mathbb{N}$ of a tree $\Delta_X$ is the
depth-weighted sum of the norms of the leaves of $\Delta_X$:
$$W(\Delta_X) := \sum_{\mathrm{Leaf}(Y, \Delta_X)} \mathrm{Depth}(Y, \Delta_X) |Y|.$$
Source: `entropy.tex`, lines 370–376 (Definition 6). -/
noncomputable def treeWeight {A : Type*} (Δ : Tree A) : ℕ :=
  ∑ Y ∈ Δ.leaves, leafDepth Y Δ * multisetNorm Y

lemma treeWeight_def {A : Type*} (Δ : Tree A) :
    treeWeight Δ = ∑ Y ∈ Δ.leaves, leafDepth Y Δ * multisetNorm Y := by rfl

@[simp]
theorem treeWeight_single {A : Type*} (X : A →₀ ℕ) :
    treeWeight (Tree.single X) = 0 := by
  simp [treeWeight]

/-- In any valid tree $\Delta_X$ over $X$, the sum of the norms of its leaves equals $|X|$.
Source: `entropy.tex`, lines 266–273 and 370–376. -/
theorem sum_leaves_multisetNorm {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsTreeOver Δ X) :
    ∑ Y ∈ Δ.leaves, multisetNorm Y = multisetNorm X := by
  classical
  induction Δ using Tree.inductionOn generalizing X with
  | single X₀ =>
    rcases (isTreeOver_single_iff X₀ X).mp h with rfl
    simp
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp h with ⟨X₁, X₂, hXY, rfl, h₁, h₂⟩
    rw [Tree.leaves_pair, multisetNorm_add, ← ih₁ h₁, ← ih₂ h₂]
    have hdisj : AreDisjoint Δ₁.root Δ₂.root := by rwa [h₁.root_eq, h₂.root_eq]
    have hinter : ∑ Y ∈ Δ₁.leaves ∩ Δ₂.leaves, multisetNorm Y = 0 := by
      refine Finset.sum_eq_zero (fun Y hY => ?_)
      rw [Finset.mem_inter, ← isLeaf_def, ← isLeaf_def] at hY
      have h0 : Y = 0 := eq_zero_of_isLeaf_both hdisj hY.1 hY.2
      simp [h0]
    have hunion := Finset.sum_union_inter (s₁ := Δ₁.leaves) (s₂ := Δ₂.leaves) (f := multisetNorm)
    linarith

/-- Recursive weight decomposition for a valid tree $\mathrm{Tree}(X+Y, \Delta_X, \Delta_Y)$:
increasing every leaf's depth by $1$ adds $|X| + |Y|$ to $W(\Delta_X) + W(\Delta_Y)$.
Source: `entropy.tex`, lines 358–376 (Definitions 5 and 6). -/
theorem treeWeight_pair {A : Type*} {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    treeWeight (Tree.pair Δ_X Δ_Y) =
      treeWeight Δ_X + treeWeight Δ_Y + multisetNorm X + multisetNorm Y := by
  classical
  have hdisj : AreDisjoint Δ_X.root Δ_Y.root := by rwa [hX.root_eq, hY.root_eq]
  rw [treeWeight, Tree.leaves_pair]
  have hinter : ∑ L ∈ Δ_X.leaves ∩ Δ_Y.leaves,
      leafDepth L (Tree.pair Δ_X Δ_Y) * multisetNorm L = 0 := by
    refine Finset.sum_eq_zero (fun L hL => ?_)
    rw [Finset.mem_inter, ← isLeaf_def, ← isLeaf_def] at hL
    have h0 : L = 0 := eq_zero_of_isLeaf_both hdisj hL.1 hL.2
    simp [h0]
  have hunion := Finset.sum_union_inter (s₁ := Δ_X.leaves) (s₂ := Δ_Y.leaves)
    (f := fun L => leafDepth L (Tree.pair Δ_X Δ_Y) * multisetNorm L)
  have hleft : ∑ L ∈ Δ_X.leaves, leafDepth L (Tree.pair Δ_X Δ_Y) * multisetNorm L =
      treeWeight Δ_X + multisetNorm X := by
    rw [treeWeight, ← sum_leaves_multisetNorm hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun L hL => ?_)
    rw [← isLeaf_def] at hL
    by_cases hL0 : L = 0
    · simp [hL0]
    · rw [leafDepth_pair_left hdisj hL0 hL, add_one_mul]
  have hright : ∑ L ∈ Δ_Y.leaves, leafDepth L (Tree.pair Δ_X Δ_Y) * multisetNorm L =
      treeWeight Δ_Y + multisetNorm Y := by
    rw [treeWeight, ← sum_leaves_multisetNorm hY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun L hL => ?_)
    rw [← isLeaf_def] at hL
    by_cases hL0 : L = 0
    · simp [hL0]
    · rw [leafDepth_pair_right hdisj hL0 hL, add_one_mul]
  linarith

theorem treeWeight_node {A : Type*} {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    treeWeight (Tree.node (X + Y) Δ_X Δ_Y) =
      treeWeight Δ_X + treeWeight Δ_Y + multisetNorm X + multisetNorm Y := by
  rw [Tree.node_def]
  exact treeWeight_pair hXY hX hY

/-- Theorem 7 (first equation): $W(k \cdot \Delta_X) = k W(\Delta_X)$ for any $k \in \mathbb{N}$
and any tree $\Delta_X$ over $X$.
Source: `entropy.tex`, lines 379–386 (Theorem 7). -/
theorem treeWeight_scalarAct {A : Type*} (k : ℕ) {Δ_X : Tree A} {X : A →₀ ℕ}
    (hX : IsTreeOver Δ_X X) :
    treeWeight (scalarAct k Δ_X) = k * treeWeight Δ_X := by
  induction Δ_X using Tree.inductionOn generalizing X with
  | single X₀ =>
    rw [scalarAct_single, treeWeight_single, treeWeight_single, mul_zero]
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp hX with ⟨X₁, X₂, h₁₂, rfl, h₁, h₂⟩
    rw [scalarAct_pair,
      treeWeight_pair ((h₁₂.smul_left k).smul_right k) (h₁.scalarAct k) (h₂.scalarAct k),
      treeWeight_pair h₁₂ h₁ h₂, ih₁ h₁, ih₂ h₂, multisetNorm_smul, multisetNorm_smul]
    ring

/-- Theorem 7 (second equation): $W(Y \cdot \Delta_X) = |Y| W(\Delta_X)$ for any multiset $Y$
and any tree $\Delta_X$ over $X$.
Source: `entropy.tex`, lines 379–386 (Theorem 7). -/
theorem treeWeight_leftThickening {A B : Type*} (Y : B →₀ ℕ) {Δ_X : Tree A} {X : A →₀ ℕ}
    (hX : IsTreeOver Δ_X X) :
    treeWeight (leftThickening Y Δ_X) = multisetNorm Y * treeWeight Δ_X := by
  induction Δ_X using Tree.inductionOn generalizing X with
  | single X₀ =>
    rw [leftThickening_single, treeWeight_single, treeWeight_single, mul_zero]
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp hX with ⟨X₁, X₂, h₁₂, rfl, h₁, h₂⟩
    rw [leftThickening_pair,
      treeWeight_pair (h₁₂.multisetProd_right Y) (h₁.leftThickening Y) (h₂.leftThickening Y),
      treeWeight_pair h₁₂ h₁ h₂, ih₁ h₁, ih₂ h₂, multisetNorm_multisetProd,
      multisetNorm_multisetProd]
    ring

/-- Right-thickening analog of Theorem 7: $W(\Delta_X \cdot Y) = W(\Delta_X) |Y|$.
Source: `entropy.tex`, lines 379–386 and 391–397. -/
theorem treeWeight_rightThickening {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hX : IsTreeOver Δ_X X) (Y : B →₀ ℕ) :
    treeWeight (rightThickening Δ_X Y) = treeWeight Δ_X * multisetNorm Y := by
  induction Δ_X using Tree.inductionOn generalizing X with
  | single X₀ =>
    rw [rightThickening_single, treeWeight_single, treeWeight_single, zero_mul]
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp hX with ⟨X₁, X₂, h₁₂, rfl, h₁, h₂⟩
    rw [rightThickening_pair,
      treeWeight_pair (h₁₂.multisetProd_left Y) (h₁.rightThickening Y) (h₂.rightThickening Y),
      treeWeight_pair h₁₂ h₁ h₂, ih₁ h₁, ih₂ h₂, multisetNorm_multisetProd,
      multisetNorm_multisetProd]
    ring

/-- Theorem 8: $W(\cdot)$ is a derivation on trees:
$$W(\Delta_X \times \Delta_Y) = |X| W(\Delta_Y) + W(\Delta_X) |Y|.$$
Source: `entropy.tex`, lines 390–397 (Theorem 8). -/
theorem treeWeight_treeProd {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Δ_Y : Tree B} {Y : B →₀ ℕ} (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    treeWeight (treeProd Δ_X Δ_Y) =
      multisetNorm X * treeWeight Δ_Y + treeWeight Δ_X * multisetNorm Y := by
  induction Δ_Y using Tree.inductionOn generalizing Y with
  | single Y₀ =>
    rcases (isTreeOver_single_iff Y₀ Y).mp hY with rfl
    rw [treeProd_single_right, treeWeight_rightThickening hX Y₀, treeWeight_single, mul_zero,
      zero_add]
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp hY with ⟨Y₁, Y₂, h₁₂, rfl, h₁, h₂⟩
    rw [treeProd_pair_right,
      treeWeight_pair (h₁₂.multisetProd_right X) (hX.treeProd h₁) (hX.treeProd h₂),
      treeWeight_pair h₁₂ h₁ h₂, ih₁ h₁, ih₂ h₂, multisetNorm_multisetProd,
      multisetNorm_multisetProd, multisetNorm_add]
    ring

/-- Iterated product carrier $A^n$ for the power formula $W(\Delta_X^n) = n |X|^{n-1} W(\Delta_X)$
on line 401 and the asymptotic limit in Section 5. -/
@[expose]
def IteratedCarrier.{u} (A : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => IteratedCarrier A n × A

/-- Iterated multiset power $X^n$.
Source: `entropy.tex`, lines 399–402 and 595–598. -/
noncomputable def iteratedMultisetPow {A : Type*} (X : A →₀ ℕ) :
    ∀ n : ℕ, IteratedCarrier A n →₀ ℕ
  | 0 => Finsupp.single PUnit.unit 1
  | n + 1 => multisetProd (iteratedMultisetPow X n) X

@[simp]
theorem iteratedMultisetPow_zero {A : Type*} (X : A →₀ ℕ) :
    iteratedMultisetPow X 0 = Finsupp.single PUnit.unit 1 := by rfl

@[simp]
theorem iteratedMultisetPow_succ {A : Type*} (X : A →₀ ℕ) (n : ℕ) :
    iteratedMultisetPow X (n + 1) = multisetProd (iteratedMultisetPow X n) X := by rfl

@[simp]
theorem multisetNorm_iteratedMultisetPow {A : Type*} (X : A →₀ ℕ) (n : ℕ) :
    multisetNorm (iteratedMultisetPow X n) = multisetNorm X ^ n := by
  induction n with
  | zero => exact multisetNorm_single PUnit.unit 1
  | succ n ih =>
    change multisetNorm (multisetProd (iteratedMultisetPow X n) X) = multisetNorm X ^ (n + 1)
    rw [multisetNorm_multisetProd, ih, pow_succ]

@[simp]
theorem multisetEntropy_iteratedMultisetPow {A : Type*} (X : A →₀ ℕ) (n : ℕ) :
    multisetEntropy (iteratedMultisetPow X n) =
      (n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1) * multisetEntropy X := by
  induction n with
  | zero =>
    change multisetEntropy (Finsupp.single PUnit.unit 1) = _
    rw [multisetEntropy_single]
    simp
  | succ n ih =>
    change multisetEntropy (multisetProd (iteratedMultisetPow X n) X) = _
    rw [multisetEntropy_multisetProd, ih, multisetNorm_iteratedMultisetPow]
    rcases n with _ | n
    · push_cast; ring
    · push_cast
      have hpow : (multisetNorm X : ℝ) ^ (n + 1) =
          (multisetNorm X : ℝ) ^ n * (multisetNorm X : ℝ) := pow_succ _ _
      rw [hpow]
      ring

/-- Iterated tree power $\Delta_X^n$ over $X^n$.
Source: `entropy.tex`, lines 399–402. -/
noncomputable def iteratedTreePow {A : Type*} (Δ_X : Tree A) :
    ∀ n : ℕ, Tree (IteratedCarrier A n)
  | 0 => Tree.single (Finsupp.single PUnit.unit 1)
  | n + 1 => treeProd (iteratedTreePow Δ_X n) Δ_X

theorem IsTreeOver.iteratedTreePow {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hX : IsTreeOver Δ_X X) (n : ℕ) :
    IsTreeOver (iteratedTreePow Δ_X n) (iteratedMultisetPow X n) := by
  induction n with
  | zero => exact isTreeOver_single _
  | succ n ih => exact ih.treeProd hX

/-- The power formula $W(\Delta_X^n) = n |X|^{n-1} W(\Delta_X)$ deduced from Theorem 8.
Source: `entropy.tex`, lines 399–402. -/
theorem treeWeight_iteratedTreePow {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hX : IsTreeOver Δ_X X) (n : ℕ) :
    treeWeight (iteratedTreePow Δ_X n) =
      n * multisetNorm X ^ (n - 1) * treeWeight Δ_X := by
  induction n with
  | zero =>
    change treeWeight (Tree.single (Finsupp.single PUnit.unit 1)) = _
    rw [treeWeight_single]
    simp
  | succ n ih =>
    change treeWeight (treeProd (iteratedTreePow Δ_X n) Δ_X) = _
    rw [treeWeight_treeProd (hX.iteratedTreePow n) hX, ih, multisetNorm_iteratedMultisetPow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [pow_succ (multisetNorm X) n]
      ring

/-! ## Definition 9 and Lemma 10: Monomial trees -/

/-- Definition 9: A *monomial tree over a multiset* $X$ is defined recursively as:
(1) For any monomial $X$, $\mathrm{Tree}(X)$ is a monomial tree over $X$.
(2) If $X$ and $Y$ are disjoint multisets, $\Delta_X$ is a monomial tree over $X$, and
$\Delta_Y$ is a monomial tree over $Y$, then $\mathrm{Tree}(X+Y, \Delta_X, \Delta_Y)$ is a
monomial tree over $X+Y$.
Source: `entropy.tex`, lines 406–413 (Definition 9). -/
inductive IsMonomialTree {A : Type*} : Tree A → (A →₀ ℕ) → Prop
  | single {X : A →₀ ℕ} (hX : IsMonomial X) : IsMonomialTree (Tree.single X) X
  | pair {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
      (hXY : AreDisjoint X Y) (hX : IsMonomialTree Δ_X X) (hY : IsMonomialTree Δ_Y Y) :
      IsMonomialTree (Tree.pair Δ_X Δ_Y) (X + Y)

theorem IsMonomialTree.node {A : Type*} {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) (hX : IsMonomialTree Δ_X X) (hY : IsMonomialTree Δ_Y Y) :
    IsMonomialTree (Tree.node (X + Y) Δ_X Δ_Y) (X + Y) := by
  rw [Tree.node_def]
  exact IsMonomialTree.pair hXY hX hY

theorem IsMonomialTree.isTreeOver {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsMonomialTree Δ X) : IsTreeOver Δ X := by
  induction h with
  | single hX => exact isTreeOver_single _
  | pair hXY _ _ ih₁ ih₂ => exact IsTreeOver.pair hXY ih₁ ih₂

theorem IsMonomialTree.root_eq {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsMonomialTree Δ X) : Δ.root = X :=
  h.isTreeOver.root_eq

theorem IsMonomialTree.ne_zero {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsMonomialTree Δ X) : X ≠ 0 := by
  induction h with
  | single hX => exact hX.ne_zero
  | pair _ _ _ ih₁ _ =>
    have hpos : 0 < multisetNorm _ := multisetNorm_pos_iff.mpr ih₁
    rw [← multisetNorm_pos_iff, multisetNorm_add]
    omega

theorem IsMonomialTree.multisetNorm_pos {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsMonomialTree Δ X) : 0 < multisetNorm X :=
  multisetNorm_pos_iff.mpr h.ne_zero

theorem IsMonomialTree.rightThickening {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Y : B →₀ ℕ} (hX : IsMonomialTree Δ_X X) (hY : IsMonomial Y) :
    IsMonomialTree (rightThickening Δ_X Y) (multisetProd X Y) := by
  induction hX with
  | single hm =>
    rw [rightThickening_single]
    exact IsMonomialTree.single (hm.multisetProd hY)
  | pair h₁₂ _ _ ih₁ ih₂ =>
    rw [rightThickening_pair, multisetProd_add_left]
    exact IsMonomialTree.pair (h₁₂.multisetProd_left Y) ih₁ ih₂

/-- Lemma 10: The product of two monomial trees is monomial.
Source: `entropy.tex`, lines 415–419 (Lemma 10). -/
theorem IsMonomialTree.treeProd {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Δ_Y : Tree B} {Y : B →₀ ℕ} (hX : IsMonomialTree Δ_X X) (hY : IsMonomialTree Δ_Y Y) :
    IsMonomialTree (treeProd Δ_X Δ_Y) (multisetProd X Y) := by
  induction hY with
  | single hm =>
    rw [treeProd_single_right]
    exact hX.rightThickening hm
  | pair h₁₂ _ _ ih₁ ih₂ =>
    rw [treeProd_pair_right, multisetProd_add_right]
    exact IsMonomialTree.pair (h₁₂.multisetProd_right X) ih₁ ih₂

/-! ## Theorem 11: $w(X) \le W(\Delta_X)$ and Equi-Norm Equality Characterization -/

/-- Binary grouping entropy bound: for any $u, v > 0$,
$(u + v) \log_2 (u + v) - (u \log_2 u + v \log_2 v) \le u + v$.
Source: `entropy.tex`, lines 93–99 and 421–426. -/
theorem mulLogBase_two_add_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    mulLogBase 2 (u + v) - (mulLogBase 2 u + mulLogBase 2 v) ≤ u + v := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have huv : 0 < u + v := add_pos hu hv
  have h1 : Real.log ((u + v) / (2 * u)) ≤ (u + v) / (2 * u) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos huv (mul_pos zero_lt_two hu))
  have h2 : Real.log ((u + v) / (2 * v)) ≤ (u + v) / (2 * v) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos huv (mul_pos zero_lt_two hv))
  have hu_step : u * Real.log ((u + v) / (2 * u)) ≤ (v - u) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hu.le
    have hsimpl : u * ((u + v) / (2 * u) - 1) = (v - u) / 2 := by
      field_simp [hu.ne']
      ring
    linarith
  have hv_step : v * Real.log ((u + v) / (2 * v)) ≤ (u - v) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 hv.le
    have hsimpl : v * ((u + v) / (2 * v) - 1) = (u - v) / 2 := by
      field_simp [hv.ne']
      ring
    linarith
  have hlog_u : Real.log ((u + v) / (2 * u)) =
      Real.log (u + v) - Real.log 2 - Real.log u := by
    rw [Real.log_div huv.ne' (mul_pos zero_lt_two hu).ne',
      Real.log_mul two_ne_zero hu.ne']
    ring
  have hlog_v : Real.log ((u + v) / (2 * v)) =
      Real.log (u + v) - Real.log 2 - Real.log v := by
    rw [Real.log_div huv.ne' (mul_pos zero_lt_two hv).ne',
      Real.log_mul two_ne_zero hv.ne']
    ring
  rw [hlog_u] at hu_step
  rw [hlog_v] at hv_step
  have hsum : (u + v) * Real.log (u + v) - (u * Real.log u + v * Real.log v) ≤
      (u + v) * Real.log 2 := by
    linarith
  simp only [mulLogBase_def, logBase_def, Real.logb]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hdiv := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hlog2.le)
  have hcancel : (u + v) * Real.log 2 * (Real.log 2)⁻¹ = u + v := by
    rw [mul_assoc, mul_inv_cancel₀ hlog2.ne', mul_one]
  linarith

/-- Equality in the binary grouping entropy bound holds if and only if $u = v$.
Source: `entropy.tex`, lines 421–428 and 537–540. -/
theorem mulLogBase_two_add_sub_eq_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    mulLogBase 2 (u + v) - (mulLogBase 2 u + mulLogBase 2 v) = u + v ↔ u = v := by
  constructor
  · intro hEq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have huv : 0 < u + v := add_pos hu hv
    have h1 : Real.log ((u + v) / (2 * u)) ≤ (u + v) / (2 * u) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos huv (mul_pos zero_lt_two hu))
    have h2 : Real.log ((u + v) / (2 * v)) ≤ (u + v) / (2 * v) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos huv (mul_pos zero_lt_two hv))
    have hsimpl_u : u * ((u + v) / (2 * u) - 1) = (v - u) / 2 := by
      field_simp [hu.ne']; ring
    have hsimpl_v : v * ((u + v) / (2 * v) - 1) = (u - v) / 2 := by
      field_simp [hv.ne']; ring
    have hu_step : u * Real.log ((u + v) / (2 * u)) ≤ (v - u) / 2 := by
      linarith [mul_le_mul_of_nonneg_left h1 hu.le]
    have hv_step : v * Real.log ((u + v) / (2 * v)) ≤ (u - v) / 2 := by
      linarith [mul_le_mul_of_nonneg_left h2 hv.le]
    have hlog_u : Real.log ((u + v) / (2 * u)) =
        Real.log (u + v) - Real.log 2 - Real.log u := by
      rw [Real.log_div huv.ne' (mul_pos zero_lt_two hu).ne',
        Real.log_mul two_ne_zero hu.ne']
      ring
    have hlog_v : Real.log ((u + v) / (2 * v)) =
        Real.log (u + v) - Real.log 2 - Real.log v := by
      rw [Real.log_div huv.ne' (mul_pos zero_lt_two hv).ne',
        Real.log_mul two_ne_zero hv.ne']
      ring
    simp only [mulLogBase_def, logBase_def, Real.logb] at hEq
    have hEq_log : (u + v) * Real.log (u + v) - (u * Real.log u + v * Real.log v) =
        (u + v) * Real.log 2 := by
      have hmul := congrArg (· * Real.log 2) hEq
      have hcancel : ∀ a : ℝ, a * (Real.log a / Real.log 2) * Real.log 2 = a * Real.log a := by
        intro a
        rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
      linarith [hcancel (u + v), hcancel u, hcancel v]
    have hsum_zero : u * Real.log ((u + v) / (2 * u)) + v * Real.log ((u + v) / (2 * v)) = 0 := by
      rw [hlog_u, hlog_v]
      linarith
    have hu_eq : u * Real.log ((u + v) / (2 * u)) = u * ((u + v) / (2 * u) - 1) := by
      linarith
    have hlog_eq : Real.log ((u + v) / (2 * u)) = (u + v) / (2 * u) - 1 :=
      mul_left_cancel₀ hu.ne' hu_eq
    have hdiv_one : (u + v) / (2 * u) = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (div_pos huv (mul_pos zero_lt_two hu)) hne).ne hlog_eq
    have huv_eq : u + v = 1 * (2 * u) :=
      (div_eq_iff (mul_pos zero_lt_two hu).ne').mp hdiv_one
    linarith
  · rintro rfl
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [mulLogBase_def, logBase_def, Real.logb]
    have h2u : u + u = 2 * u := by ring
    rw [h2u, Real.log_mul two_ne_zero hu.ne']
    field_simp [hlog2.ne']
    ring

/-- Theorem 11: For any monomial tree $\Delta_X$ over $X$, we have $w(X) \le W(\Delta_X)$.
Source: `entropy.tex`, lines 421–426 (Theorem 11). -/
theorem multisetEntropy_le_treeWeight {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hΔ : IsMonomialTree Δ_X X) :
    multisetEntropy X ≤ (treeWeight Δ_X : ℝ) := by
  induction hΔ with
  | single hm =>
    rw [hm.multisetEntropy_eq_zero, treeWeight_single, Nat.cast_zero]
  | @pair Δ₁ Δ₂ X₁ X₂ h₁₂ h₁ h₂ ih₁ ih₂ =>
    rw [multisetEntropy_add_of_disjoint h₁₂,
      treeWeight_pair h₁₂ h₁.isTreeOver h₂.isTreeOver]
    push_cast
    have hpos₁ : (0 : ℝ) < (multisetNorm X₁ : ℝ) := Nat.cast_pos.mpr h₁.multisetNorm_pos
    have hpos₂ : (0 : ℝ) < (multisetNorm X₂ : ℝ) := Nat.cast_pos.mpr h₂.multisetNorm_pos
    have hbin := mulLogBase_two_add_sub_le hpos₁ hpos₂
    linarith

/-! ## Equi-norm monomial trees and equality condition in Theorem 11 -/

/-- An equi-norm monomial tree over $X$ is a monomial tree over $X$ in which every internal node
joins two subtrees of equal norm $|X_1| = |X_2|$.
Source: `entropy.tex`, lines 421–428 and 525–583. -/
inductive IsEquiNormTree {A : Type*} : Tree A → (A →₀ ℕ) → Prop
  | single {X : A →₀ ℕ} (hX : IsMonomial X) : IsEquiNormTree (Tree.single X) X
  | pair {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
      (hXY : AreDisjoint X Y) (hnorm : multisetNorm X = multisetNorm Y)
      (hX : IsEquiNormTree Δ_X X) (hY : IsEquiNormTree Δ_Y Y) :
      IsEquiNormTree (Tree.pair Δ_X Δ_Y) (X + Y)

theorem IsEquiNormTree.isMonomialTree {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ X) : IsMonomialTree Δ X := by
  induction h with
  | single hm => exact IsMonomialTree.single hm
  | pair h₁₂ _ _ _ ih₁ ih₂ => exact IsMonomialTree.pair h₁₂ ih₁ ih₂

theorem IsEquiNormTree.isTreeOver {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ X) : IsTreeOver Δ X :=
  h.isMonomialTree.isTreeOver

theorem IsEquiNormTree.root_eq {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ X) : Δ.root = X :=
  h.isMonomialTree.root_eq

/-- Exact characterization of equality in Theorem 11: for any monomial tree $\Delta_X$ over $X$,
$w(X) = W(\Delta_X)$ if and only if $\Delta_X$ is an equi-norm monomial tree over $X$.
Source: `entropy.tex`, lines 421–428 and 537–540. -/
theorem multisetEntropy_eq_treeWeight_iff_isEquiNormTree {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hΔ : IsMonomialTree Δ_X X) :
    multisetEntropy X = (treeWeight Δ_X : ℝ) ↔ IsEquiNormTree Δ_X X := by
  constructor
  · intro hEq
    induction hΔ with
    | single hm => exact IsEquiNormTree.single hm
    | @pair Δ₁ Δ₂ X₁ X₂ h₁₂ h₁ h₂ ih₁ ih₂ =>
      rw [multisetEntropy_add_of_disjoint h₁₂,
        treeWeight_pair h₁₂ h₁.isTreeOver h₂.isTreeOver] at hEq
      push_cast at hEq
      have hpos₁ : (0 : ℝ) < (multisetNorm X₁ : ℝ) := Nat.cast_pos.mpr h₁.multisetNorm_pos
      have hpos₂ : (0 : ℝ) < (multisetNorm X₂ : ℝ) := Nat.cast_pos.mpr h₂.multisetNorm_pos
      have hbin := mulLogBase_two_add_sub_le hpos₁ hpos₂
      have hle₁ := multisetEntropy_le_treeWeight h₁
      have hle₂ := multisetEntropy_le_treeWeight h₂
      have hEq_bin : mulLogBase 2 ((multisetNorm X₁ : ℝ) + (multisetNorm X₂ : ℝ)) -
          (mulLogBase 2 (multisetNorm X₁ : ℝ) + mulLogBase 2 (multisetNorm X₂ : ℝ)) =
          (multisetNorm X₁ : ℝ) + (multisetNorm X₂ : ℝ) := by linarith
      have hEq₁ : multisetEntropy X₁ = (treeWeight Δ₁ : ℝ) := by linarith
      have hEq₂ : multisetEntropy X₂ = (treeWeight Δ₂ : ℝ) := by linarith
      have hnorm : multisetNorm X₁ = multisetNorm X₂ :=
        Nat.cast_inj.mp ((mulLogBase_two_add_sub_eq_iff hpos₁ hpos₂).mp hEq_bin)
      exact IsEquiNormTree.pair h₁₂ hnorm (ih₁ hEq₁) (ih₂ hEq₂)
  · intro hEqui
    clear hΔ
    induction hEqui with
    | single hm =>
      rw [hm.multisetEntropy_eq_zero, treeWeight_single, Nat.cast_zero]
    | @pair Δ₁ Δ₂ X₁ X₂ h₁₂ hnorm h₁ h₂ ih₁ ih₂ =>
      have hm₁ := h₁.isMonomialTree
      have hm₂ := h₂.isMonomialTree
      rw [multisetEntropy_add_of_disjoint h₁₂,
        treeWeight_pair h₁₂ hm₁.isTreeOver hm₂.isTreeOver]
      push_cast
      have hpos₁ : (0 : ℝ) < (multisetNorm X₁ : ℝ) := Nat.cast_pos.mpr hm₁.multisetNorm_pos
      have hpos₂ : (0 : ℝ) < (multisetNorm X₂ : ℝ) := Nat.cast_pos.mpr hm₂.multisetNorm_pos
      have hEq_bin : mulLogBase 2 ((multisetNorm X₁ : ℝ) + (multisetNorm X₂ : ℝ)) -
          (mulLogBase 2 (multisetNorm X₁ : ℝ) + mulLogBase 2 (multisetNorm X₂ : ℝ)) =
          (multisetNorm X₁ : ℝ) + (multisetNorm X₂ : ℝ) :=
        (mulLogBase_two_add_sub_eq_iff hpos₁ hpos₂).mpr (congrArg Nat.cast hnorm)
      linarith

/-! ## Section 3 Figure Examples (`pic_a_b_2c.pdf`, `pic_left_a_b_2c.pdf`, `pic_add.pdf`,
`pic_prod.pdf`) -/

theorem areDisjoint_single_single {A : Type*} {a b : A} (hab : a ≠ b) (m n : ℕ) :
    AreDisjoint (Finsupp.single a m) (Finsupp.single b n) := by
  classical
  rw [areDisjoint_def]
  ext c
  by_cases hca : c = a
  · subst hca; simp [hab]
  · simp [Ne.symm hca]

theorem areDisjoint_add_left {A : Type*} (X₁ X₂ Y : A →₀ ℕ) :
    AreDisjoint (X₁ + X₂) Y ↔ AreDisjoint X₁ Y ∧ AreDisjoint X₂ Y := by
  simp only [areDisjoint_def, Finsupp.ext_iff, multisetInter_apply, Finsupp.coe_add,
    Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_mul, add_eq_zero, forall_and]

theorem areDisjoint_add_right {A : Type*} (X Y₁ Y₂ : A →₀ ℕ) :
    AreDisjoint X (Y₁ + Y₂) ↔ AreDisjoint X Y₁ ∧ AreDisjoint X Y₂ := by
  simp only [areDisjoint_def, Finsupp.ext_iff, multisetInter_apply, Finsupp.coe_add,
    Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, mul_add, add_eq_zero, forall_and]

/-- The multiset $a + b \in \mathbb{N}[\mathrm{Fin}\ 3]$ from Section 3.
Source: `entropy.tex`, lines 284–355. -/
noncomputable def figMultisetAB : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

/-- The multiset $a + b + 2c \in \mathbb{N}[\mathrm{Fin}\ 3]$ from Section 3.
Source: `entropy.tex`, lines 284–292 (`pic_a_b_2c.pdf`). -/
noncomputable def figMultisetAB2C : Fin 3 →₀ ℕ :=
  figMultisetAB + Finsupp.single 2 2

/-- The monomial tree $\Delta_{a+b} = \mathrm{Tree}(a+b, \mathrm{Tree}(a), \mathrm{Tree}(b))$.
Source: `entropy.tex`, lines 286 and 312–355. -/
noncomputable def figTreeAB : Tree (Fin 3) :=
  Tree.node figMultisetAB
    (Tree.single (Finsupp.single 0 1))
    (Tree.single (Finsupp.single 1 1))

/-- The monomial tree $\mathrm{Tree}(a+b+2c, \mathrm{Tree}(a+b, \mathrm{Tree}(a), \mathrm{Tree}(b)),
\mathrm{Tree}(2c))$ depicted in `pic_a_b_2c.pdf`.
Source: `entropy.tex`, lines 284–292 (`pic_a_b_2c.pdf`). -/
noncomputable def figTreeAB2C : Tree (Fin 3) :=
  Tree.node figMultisetAB2C figTreeAB (Tree.single (Finsupp.single 2 2))

theorem isMonomialTree_figTreeAB : IsMonomialTree figTreeAB figMultisetAB := by
  refine IsMonomialTree.node ?_
    (IsMonomialTree.single (isMonomial_single 0 one_pos))
    (IsMonomialTree.single (isMonomial_single 1 one_pos))
  exact areDisjoint_single_single (by decide) 1 1

theorem isMonomialTree_figTreeAB2C : IsMonomialTree figTreeAB2C figMultisetAB2C := by
  refine IsMonomialTree.node ?_ isMonomialTree_figTreeAB
    (IsMonomialTree.single (isMonomial_single 2 two_pos))
  rw [figMultisetAB, areDisjoint_add_left]
  exact ⟨areDisjoint_single_single (by decide) 1 2,
    areDisjoint_single_single (by decide) 1 2⟩

/-- Figure `pic_left_a_b_2c.pdf`: the $(a+b)$-thickened tree $(a+b) \cdot (((a)+(b))+(2c))$.
Source: `entropy.tex`, lines 312–315 (`pic_left_a_b_2c.pdf`). -/
noncomputable def figTreeLeftAB2C : Tree (Fin 3 × Fin 3) :=
  leftThickening figMultisetAB figTreeAB2C

theorem figTreeLeftAB2C_eq :
    figTreeLeftAB2C =
      Tree.pair
        (Tree.pair
          (Tree.single (multisetProd figMultisetAB (Finsupp.single (0 : Fin 3) 1)))
          (Tree.single (multisetProd figMultisetAB (Finsupp.single (1 : Fin 3) 1))))
        (Tree.single (multisetProd figMultisetAB (Finsupp.single (2 : Fin 3) 2))) := by
  simp [figTreeLeftAB2C, figTreeAB2C, figTreeAB, Tree.node_def]

/-- Figure `pic_add.pdf`: attaching $((a)+(b)) \cdot a = \mathrm{Tree}(aa+ba, \mathrm{Tree}(aa),
\mathrm{Tree}(ba))$ at the leaf $aa+ba$ of $(a+b) \cdot (((a)+(b))+(2c))$.
Source: `entropy.tex`, lines 329–335 (`pic_add.pdf`). -/
theorem figTreeAdd_eq :
    treeAdd figTreeLeftAB2C (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1)) =
      Tree.pair
        (Tree.pair
          (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1))
          (Tree.single (multisetProd figMultisetAB (Finsupp.single (1 : Fin 3) 1))))
        (Tree.single (multisetProd figMultisetAB (Finsupp.single (2 : Fin 3) 2))) := by
  rw [figTreeLeftAB2C_eq, treeAdd_pair, treeAdd_pair]
  have hroot : (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1)).root =
      multisetProd figMultisetAB (Finsupp.single (0 : Fin 3) 1) := by
    simp [figTreeAB, Tree.node_def, figMultisetAB, multisetProd_add_left]
  have hne₁ : multisetProd figMultisetAB (Finsupp.single (1 : Fin 3) 1) ≠
      (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1)).root := by
    rw [hroot]
    intro h
    have hval := congrArg (fun f => f (0, 1)) h
    simp [figMultisetAB] at hval
  have hne₂ : multisetProd figMultisetAB (Finsupp.single (2 : Fin 3) 2) ≠
      (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1)).root := by
    rw [hroot]
    intro h
    have hval := congrArg (fun f => f (0, 2)) h
    simp [figMultisetAB] at hval
  rw [treeAdd_single_of_eq _ hroot.symm, treeAdd_single_of_ne _ hne₁,
    treeAdd_single_of_ne _ hne₂]

/-- Figure `pic_prod.pdf`: the product tree
$((a)+(b)) \times (((a)+(b))+(2c)) = (((aa)+(ba))+((ab)+(bb)))+((2ac)+(2bc))$.
Source: `entropy.tex`, lines 351–355 (`pic_prod.pdf`). -/
theorem figTreeProd_eq :
    treeProd figTreeAB figTreeAB2C =
      Tree.pair
        (Tree.pair
          (rightThickening figTreeAB (Finsupp.single (0 : Fin 3) 1))
          (rightThickening figTreeAB (Finsupp.single (1 : Fin 3) 1)))
        (rightThickening figTreeAB (Finsupp.single (2 : Fin 3) 2)) := by
  simp [figTreeAB2C, figTreeAB, Tree.node_def]

end Papers.arxiv_2107_11208
