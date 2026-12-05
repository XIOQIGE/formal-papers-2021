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

public import Papers.arxiv_2107_11208.Huffman

/-!
# Section 4 (Continued): Dyadic Multisets, Decategorification, and Huffman Derivations

This module formalizes Definition 15, Theorem 16, Corollary 17, the Figure 6 dyadic Huffman tree
example (`pic_dyadic.pdf`), Theorem 18, and Theorem 19 of Simon Burton, *Entropy, Derivation
Operators and Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.IsDyadicMultiset`: Definition 15 (a multiset $X \in \mathbb{N}[A]$
  whose support coefficients are powers of $2$, $X(a) = 2^{k_a}$, summing to $|X| = 2^k$).
* `Papers.arxiv_2107_11208.IsScalarMultipleOfDyadic`: a multiset $X = c \cdot D$ that is a
  scalar multiple of a dyadic multiset $D$.

## Main results

* `Papers.arxiv_2107_11208.IsEquiNormTree.isHuffmanTree`: every equi-norm monomial tree over $X$
  is constructible by the bottom-up greedy Huffman algorithm (Definition 12).
* `Papers.arxiv_2107_11208.isScalarMultipleOfDyadic_iff_multisetEntropy_eq_huffmanWeight`:
  Theorem 16 ($X$ is a scalar multiple of a dyadic multiset if and only if $w(X) = W(X)$).
* `Papers.arxiv_2107_11208.IsHuffmanTree.scalarAct_of_isScalarMultipleOfDyadic`: Corollary 17
  ($k \cdot \Gamma_X$ is a Huffman tree for $kX$).
* `Papers.arxiv_2107_11208.isHuffmanTree_figDyadicTree` and `treeWeight_figDyadicTree`: Figure 6
  example (`pic_dyadic.pdf`) on $a + b + 2c + 4d$ with weight $14$.
* `Papers.arxiv_2107_11208.IsHuffmanTree.pair_of_isDyadicMultiset` and
  `treeWeight_huffman_add_of_isDyadicMultiset`: Theorem 18
  ($W(\Gamma_{X+Y}) = W(\mathrm{Tree}(X+Y, \Gamma_X, \mathrm{Tree}(Y))) + W(\Gamma_Y)$).
* `Papers.arxiv_2107_11208.IsHuffmanTree.treeProd_of_isScalarMultipleOfDyadic`: Theorem 19
  (for scalar multiples of dyadic multisets $X$ and $Y$, $\Gamma_X \times \Gamma_Y$ is a Huffman
  tree for $X \times Y$).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Equi-norm tree decomposition and proof that every equi-norm tree is a Huffman tree -/

private lemma mem_iff_singleton_le' {α : Type*} {x : α} {s : Multiset α} :
    x ∈ s ↔ {x} ≤ s := by
  constructor
  · intro hx
    rcases Multiset.exists_cons_of_mem hx with ⟨t, rfl⟩
    rw [← Multiset.singleton_add]
    exact Multiset.le_add_right _ _
  · intro hle
    exact Multiset.mem_of_le hle (Multiset.mem_singleton_self x)

theorem support_single_of_pos {A : Type*} (a : A) {n : ℕ} (hn : 0 < n) :
    (Finsupp.single a n).support = {a} := by
  classical
  refine Finset.Subset.antisymm Finsupp.support_single_subset ?_
  rw [Finset.singleton_subset_iff, Finsupp.mem_support_iff]
  simp [hn.ne']

theorem IsMonomial.smul {A : Type*} {k : ℕ} (hk : 0 < k) {X : A →₀ ℕ} (hX : IsMonomial X) :
    IsMonomial (k • X) := by
  rcases isMonomial_iff_exists_single.mp hX with ⟨a, n, hn, rfl⟩
  rw [Finsupp.smul_single']
  exact isMonomial_single a (Nat.mul_pos hk hn)

theorem initialForest_of_isMonomial {A : Type*} {X : A →₀ ℕ} (hX : IsMonomial X) :
    initialForest X = {Tree.single X} := by
  rcases isMonomial_iff_exists_single.mp hX with ⟨a, n, hn, rfl⟩
  rw [initialForest_def, support_single_of_pos a hn]
  simp

theorem support_add_eq_union {A : Type*} [DecidableEq A] (X Y : A →₀ ℕ) :
    (X + Y).support = X.support ∪ Y.support := by
  refine Finset.Subset.antisymm Finsupp.support_add (fun a ha => ?_)
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at ha
  rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
  rcases ha with ha | ha <;> omega

theorem initialForest_add_of_areDisjoint {A : Type*} {X Y : A →₀ ℕ} (hXY : AreDisjoint X Y) :
    initialForest (X + Y) = initialForest X + initialForest Y := by
  classical
  have hdisj : Disjoint X.support Y.support :=
    areDisjoint_iff_disjoint_support.mp hXY
  have hsupp : (X + Y).support = X.support ∪ Y.support :=
    support_add_eq_union X Y
  have hval : (X.support ∪ Y.support).val = X.support.val + Y.support.val := by
    rw [← Finset.disjUnion_eq_union X.support Y.support hdisj, Finset.disjUnion_val]
  rw [initialForest_def, initialForest_def, initialForest_def, hsupp, hval, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl (fun a ha => ?_)
    have haY : a ∉ Y.support := Finset.disjoint_left.mp hdisj (Finset.mem_def.mpr ha)
    have hYa : Y a = 0 := Finsupp.notMem_support_iff.mp haY
    simp [hYa]
  · refine Multiset.map_congr rfl (fun a ha => ?_)
    have haX : a ∉ X.support := Finset.disjoint_right.mp hdisj (Finset.mem_def.mpr ha)
    have hXa : X a = 0 := Finsupp.notMem_support_iff.mp haX
    simp [hXa]

/-- Inductive decomposition of a tree $\Delta$ into a forest $\Omega$ by splitting along internal
nodes whose two children have equal root norm. -/
inductive EquiNormDecomp {A : Type*} : Tree A → Multiset (Tree A) → Prop
  | refl (Δ : Tree A) : EquiNormDecomp Δ {Δ}
  | split {Δ₁ Δ₂ : Tree A} {Ω₁ Ω₂ : Multiset (Tree A)}
      (hnorm : multisetNorm Δ₁.root = multisetNorm Δ₂.root)
      (h₁ : EquiNormDecomp Δ₁ Ω₁) (h₂ : EquiNormDecomp Δ₂ Ω₂) :
      EquiNormDecomp (Tree.pair Δ₁ Δ₂) (Ω₁ + Ω₂)

theorem IsEquiNormTree.equiNormDecomp_initialForest {A : Type*} {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ X) :
    EquiNormDecomp Δ (initialForest X) := by
  induction h with
  | single hm =>
    rw [initialForest_of_isMonomial hm]
    exact EquiNormDecomp.refl _
  | @pair Δ₁ Δ₂ X₁ X₂ hXY hnorm h₁ h₂ ih₁ ih₂ =>
    rw [initialForest_add_of_areDisjoint hXY]
    refine EquiNormDecomp.split ?_ ih₁ ih₂
    rw [h₁.root_eq, h₂.root_eq, hnorm]

theorem EquiNormDecomp.norm_le_root {A : Type*} {Δ : Tree A} {Ω : Multiset (Tree A)}
    (h : EquiNormDecomp Δ Ω) :
    ∀ T ∈ Ω, multisetNorm T.root ≤ multisetNorm Δ.root := by
  induction h with
  | refl Δ =>
    intro T hT
    rw [Multiset.mem_singleton.mp hT]
  | @split Δ₁ Δ₂ Ω₁ Ω₂ _ _ _ ih₁ ih₂ =>
    intro T hT
    rw [Tree.root_pair, multisetNorm_add]
    rcases Multiset.mem_add.mp hT with h₁ | h₂
    · exact (ih₁ T h₁).trans (Nat.le_add_right _ _)
    · exact (ih₂ T h₂).trans (Nat.le_add_left _ _)

theorem EquiNormDecomp.eq_singleton_or_exists_contract {A : Type*} {Δ : Tree A}
    {Ω : Multiset (Tree A)} (h : EquiNormDecomp Δ Ω) :
    Ω = {Δ} ∨
      ∃ (Ω' : Multiset (Tree A)) (P Q : Tree A),
        Ω = Ω' + ({P} + {Q}) ∧
        multisetNorm P.root = multisetNorm Q.root ∧
        (∀ T ∈ Ω, multisetNorm P.root ≤ multisetNorm T.root) ∧
        EquiNormDecomp Δ (Ω' + {Tree.pair P Q}) := by
  induction h with
  | refl Δ =>
    exact Or.inl rfl
  | @split Δ₁ Δ₂ Ω₁ Ω₂ hnorm h₁ h₂ ih₁ ih₂ =>
    right
    rcases ih₁ with rfl | ⟨Ω₁', P₁, Q₁, hΩ₁, hPQ₁, hmin₁, hdec₁⟩
    · rcases ih₂ with rfl | ⟨Ω₂', P₂, Q₂, hΩ₂, hPQ₂, hmin₂, hdec₂⟩
      · refine ⟨0, Δ₁, Δ₂, by simp, hnorm, ?_, ?_⟩
        · intro T hT
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hT
          rcases hT with rfl | rfl <;> omega
        · rw [zero_add]
          exact EquiNormDecomp.refl (Tree.pair Δ₁ Δ₂)
      · refine ⟨{Δ₁} + Ω₂', P₂, Q₂, ?_, hPQ₂, ?_, ?_⟩
        · rw [hΩ₂]; ac_rfl
        · intro T hT
          rcases Multiset.mem_add.mp hT with hT₁ | hT₂
          · rw [Multiset.mem_singleton.mp hT₁, hnorm]
            refine h₂.norm_le_root P₂ ?_
            rw [hΩ₂]; simp
          · exact hmin₂ T hT₂
        · have heq : ({Δ₁} + Ω₂' : Multiset (Tree A)) + {Tree.pair P₂ Q₂} =
              {Δ₁} + (Ω₂' + {Tree.pair P₂ Q₂}) := by ac_rfl
          rw [heq]
          exact EquiNormDecomp.split hnorm (EquiNormDecomp.refl Δ₁) hdec₂
    · rcases ih₂ with rfl | ⟨Ω₂', P₂, Q₂, hΩ₂, hPQ₂, hmin₂, hdec₂⟩
      · refine ⟨Ω₁' + {Δ₂}, P₁, Q₁, ?_, hPQ₁, ?_, ?_⟩
        · rw [hΩ₁]; ac_rfl
        · intro T hT
          rcases Multiset.mem_add.mp hT with hT₁ | hT₂
          · exact hmin₁ T hT₁
          · rw [Multiset.mem_singleton.mp hT₂, ← hnorm]
            refine h₁.norm_le_root P₁ ?_
            rw [hΩ₁]; simp
        · have heq : (Ω₁' + {Δ₂} : Multiset (Tree A)) + {Tree.pair P₁ Q₁} =
              (Ω₁' + {Tree.pair P₁ Q₁}) + {Δ₂} := by ac_rfl
          rw [heq]
          exact EquiNormDecomp.split hnorm hdec₁ (EquiNormDecomp.refl Δ₂)
      · rcases le_total (multisetNorm P₁.root) (multisetNorm P₂.root) with hle₁₂ | hle₂₁
        · refine ⟨Ω₁' + Ω₂, P₁, Q₁, ?_, hPQ₁, ?_, ?_⟩
          · rw [hΩ₁]; ac_rfl
          · intro T hT
            rcases Multiset.mem_add.mp hT with hT₁ | hT₂
            · exact hmin₁ T hT₁
            · exact hle₁₂.trans (hmin₂ T hT₂)
          · have heq : (Ω₁' + Ω₂ : Multiset (Tree A)) + {Tree.pair P₁ Q₁} =
                (Ω₁' + {Tree.pair P₁ Q₁}) + Ω₂ := by ac_rfl
            rw [heq]
            exact EquiNormDecomp.split hnorm hdec₁ h₂
        · refine ⟨Ω₁ + Ω₂', P₂, Q₂, ?_, hPQ₂, ?_, ?_⟩
          · rw [hΩ₂]; ac_rfl
          · intro T hT
            rcases Multiset.mem_add.mp hT with hT₁ | hT₂
            · exact hle₂₁.trans (hmin₁ T hT₁)
            · exact hmin₂ T hT₂
          · have heq : (Ω₁ + Ω₂' : Multiset (Tree A)) + {Tree.pair P₂ Q₂} =
                Ω₁ + (Ω₂' + {Tree.pair P₂ Q₂}) := by ac_rfl
            rw [heq]
            exact EquiNormDecomp.split hnorm h₁ hdec₂

theorem EquiNormDecomp.huffmanReduces {A : Type*} :
    ∀ {Δ : Tree A} {Ω : Multiset (Tree A)}, EquiNormDecomp Δ Ω → HuffmanReduces Ω Δ := by
  intro Δ Ω hdec
  generalize hn : Multiset.card Ω = n
  induction n using Nat.strong_induction_on generalizing Ω with
  | ind n ih =>
    rcases hdec.eq_singleton_or_exists_contract with
      rfl | ⟨Ω', P, Q, hΩ, hPQ, hmin, hdec'⟩
    · exact HuffmanReduces.done Δ
    · have hcard' : Multiset.card (Ω' + {Tree.pair P Q}) < n := by
        rw [← hn, hΩ]
        simp
      have hred' := ih (Multiset.card (Ω' + {Tree.pair P Q})) hcard' hdec' rfl
      rw [hΩ]
      refine HuffmanReduces.step ?_ hred'
      intro Δ₁' Δ₂' hle
      have hmem₁ : Δ₁' ∈ Ω := by
        rw [hΩ]
        exact mem_iff_singleton_le'.mpr ((Multiset.le_add_right _ _).trans hle)
      have hmem₂ : Δ₂' ∈ Ω := by
        rw [hΩ]
        exact mem_iff_singleton_le'.mpr ((Multiset.le_add_left _ _).trans hle)
      have h₁ := hmin Δ₁' hmem₁
      have h₂ := hmin Δ₂' hmem₂
      simp only [multisetNorm_add]
      omega

/-- Every equi-norm monomial tree $\Delta_X$ over $X$ is a Huffman tree over $X$.
Source: `entropy.tex`, lines 454–485 and 537–583. -/
theorem IsEquiNormTree.isHuffmanTree {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ_X X) :
    IsHuffmanTree Δ_X X := by
  rw [isHuffmanTree_def]
  exact h.equiNormDecomp_initialForest.huffmanReduces

/-! ## Preservation of `IsEquiNormTree` under scalar action, thickening, and tree product -/

theorem IsEquiNormTree.scalarAct {A : Type*} {k : ℕ} (hk : 0 < k)
    {Δ_X : Tree A} {X : A →₀ ℕ} (h : IsEquiNormTree Δ_X X) :
    IsEquiNormTree (scalarAct k Δ_X) (k • X) := by
  induction h with
  | single hm =>
    rw [scalarAct_single]
    exact IsEquiNormTree.single (hm.smul hk)
  | pair hXY hnorm _ _ ih₁ ih₂ =>
    rw [scalarAct_pair, smul_add]
    refine IsEquiNormTree.pair ((hXY.smul_left k).smul_right k) ?_ ih₁ ih₂
    simp [multisetNorm_smul, hnorm]

theorem IsEquiNormTree.rightThickening {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Y : B →₀ ℕ} (hX : IsEquiNormTree Δ_X X) (hY : IsMonomial Y) :
    IsEquiNormTree (rightThickening Δ_X Y) (multisetProd X Y) := by
  induction hX with
  | single hm =>
    rw [rightThickening_single]
    exact IsEquiNormTree.single (hm.multisetProd hY)
  | pair hXY hnorm _ _ ih₁ ih₂ =>
    rw [rightThickening_pair, multisetProd_add_left]
    refine IsEquiNormTree.pair (hXY.multisetProd_left Y) ?_ ih₁ ih₂
    simp [multisetNorm_multisetProd, hnorm]

theorem IsEquiNormTree.treeProd {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Δ_Y : Tree B} {Y : B →₀ ℕ} (hX : IsEquiNormTree Δ_X X) (hY : IsEquiNormTree Δ_Y Y) :
    IsEquiNormTree (treeProd Δ_X Δ_Y) (multisetProd X Y) := by
  induction hY with
  | single hm =>
    rw [treeProd_single_right]
    exact hX.rightThickening hm
  | pair hYZ hnorm _ _ ih₁ ih₂ =>
    rw [treeProd_pair_right, multisetProd_add_right]
    refine IsEquiNormTree.pair (hYZ.multisetProd_right X) ?_ ih₁ ih₂
    simp [multisetNorm_multisetProd, hnorm]

/-! ## Definition 15: Dyadic multisets and scalar multiples of dyadic multisets -/

/-- Definition 15: A multiset $X \in \mathbb{N}[A]$ is *dyadic* when
$$X = \sum_{a \in A} 2^{k_a} \cdot a \quad \text{and} \quad \sum_{a \in A} 2^{k_a} = 2^k$$
with $k_a \in \mathbb{N}$ (for every $a \in \mathrm{support}(X)$) and $k \in \mathbb{N}$.
Source: `entropy.tex`, lines 525–531 (Definition 15). -/
def IsDyadicMultiset {A : Type*} (X : A →₀ ℕ) : Prop :=
  (∀ a ∈ X.support, ∃ k_a : ℕ, X a = 2 ^ k_a) ∧ ∃ k : ℕ, multisetNorm X = 2 ^ k

lemma isDyadicMultiset_def {A : Type*} (X : A →₀ ℕ) :
    IsDyadicMultiset X =
      ((∀ a ∈ X.support, ∃ k_a : ℕ, X a = 2 ^ k_a) ∧ ∃ k : ℕ, multisetNorm X = 2 ^ k) := by
  rfl

theorem IsDyadicMultiset.ne_zero {A : Type*} {X : A →₀ ℕ} (h : IsDyadicMultiset X) :
    X ≠ 0 := by
  rcases h.2 with ⟨k, hk⟩
  rw [← multisetNorm_pos_iff, hk]
  exact pow_pos two_pos k

theorem isDyadicMultiset_single_one {A : Type*} (a : A) :
    IsDyadicMultiset (Finsupp.single a 1) := by
  refine ⟨?_, ⟨0, by simp⟩⟩
  intro b hb
  rw [support_single_of_pos a one_pos, Finset.mem_singleton] at hb
  subst hb
  exact ⟨0, by simp⟩

theorem IsDyadicMultiset.two_pow_smul {A : Type*} {D : A →₀ ℕ}
    (hD : IsDyadicMultiset D) (d : ℕ) :
    IsDyadicMultiset ((2 ^ d) • D) := by
  rcases hD with ⟨hcoeff, k, hnorm⟩
  refine ⟨?_, ⟨d + k, ?_⟩⟩
  · intro a ha
    have haD : a ∈ D.support := Finsupp.support_smul ha
    rcases hcoeff a haD with ⟨k_a, hka⟩
    refine ⟨d + k_a, ?_⟩
    simp [hka, pow_add]
  · rw [multisetNorm_smul, hnorm, pow_add]

theorem IsDyadicMultiset.add_of_areDisjoint_of_norm_eq {A : Type*} {D₁ D₂ : A →₀ ℕ}
    (h₁₂ : AreDisjoint D₁ D₂) (h₁ : IsDyadicMultiset D₁) (h₂ : IsDyadicMultiset D₂)
    (hnorm : multisetNorm D₁ = multisetNorm D₂) :
    IsDyadicMultiset (D₁ + D₂) := by
  classical
  rcases h₁ with ⟨hcoeff₁, k₁, hk₁⟩
  rcases h₂ with ⟨hcoeff₂, _⟩
  have hdisj : Disjoint D₁.support D₂.support := areDisjoint_iff_disjoint_support.mp h₁₂
  refine ⟨?_, ⟨k₁ + 1, ?_⟩⟩
  · intro a ha
    rw [support_add_eq_union D₁ D₂, Finset.mem_union] at ha
    rcases ha with ha₁ | ha₂
    · have ha₂' : a ∉ D₂.support := Finset.disjoint_left.mp hdisj ha₁
      have hD₂a : D₂ a = 0 := Finsupp.notMem_support_iff.mp ha₂'
      rcases hcoeff₁ a ha₁ with ⟨k_a, hka⟩
      exact ⟨k_a, by simp [hD₂a, hka]⟩
    · have ha₁' : a ∉ D₁.support := Finset.disjoint_right.mp hdisj ha₂
      have hD₁a : D₁ a = 0 := Finsupp.notMem_support_iff.mp ha₁'
      rcases hcoeff₂ a ha₂ with ⟨k_a, hka⟩
      exact ⟨k_a, by simp [hD₁a, hka]⟩
  · rw [multisetNorm_add, ← hnorm, hk₁, pow_succ]
    omega

/-- A multiset $X \in \mathbb{N}[A]$ is a *scalar multiple of a dyadic multiset* when
$X = c \cdot D$ for some scalar $c \in \mathbb{N}$ and dyadic multiset $D \in \mathbb{N}[A]$.
Source: `entropy.tex`, lines 168–170 and 533–549. -/
def IsScalarMultipleOfDyadic {A : Type*} (X : A →₀ ℕ) : Prop :=
  ∃ c : ℕ, ∃ D : A →₀ ℕ, IsDyadicMultiset D ∧ X = c • D

lemma isScalarMultipleOfDyadic_def {A : Type*} (X : A →₀ ℕ) :
    IsScalarMultipleOfDyadic X = (∃ c : ℕ, ∃ D : A →₀ ℕ, IsDyadicMultiset D ∧ X = c • D) := by
  rfl

theorem IsDyadicMultiset.isScalarMultipleOfDyadic {A : Type*} {D : A →₀ ℕ}
    (hD : IsDyadicMultiset D) :
    IsScalarMultipleOfDyadic D :=
  ⟨1, D, hD, (one_smul ℕ D).symm⟩

theorem isScalarMultipleOfDyadic_zero {A : Type*} [Nonempty A] :
    IsScalarMultipleOfDyadic (0 : A →₀ ℕ) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨0, Finsupp.single a 1, isDyadicMultiset_single_one a, (zero_smul ℕ _).symm⟩

theorem IsScalarMultipleOfDyadic.smul {A : Type*} (k : ℕ) {X : A →₀ ℕ}
    (hX : IsScalarMultipleOfDyadic X) :
    IsScalarMultipleOfDyadic (k • X) := by
  rcases hX with ⟨c, D, hD, rfl⟩
  exact ⟨k * c, D, hD, by rw [mul_smul]⟩

/-! ## Equivalence between `IsEquiNormTree` existence and `IsScalarMultipleOfDyadic` -/

/-- Every equi-norm monomial tree $\Delta_X$ over $X$ has root multiset $X$ equal to a scalar
multiple of a dyadic multiset.
Source: `entropy.tex`, lines 525–540 (Theorem 16). -/
theorem IsEquiNormTree.isScalarMultipleOfDyadic {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (h : IsEquiNormTree Δ_X X) :
    IsScalarMultipleOfDyadic X := by
  induction h with
  | single hm =>
    rcases isMonomial_iff_exists_single.mp hm with ⟨a, c, _, rfl⟩
    refine ⟨c, Finsupp.single a 1, isDyadicMultiset_single_one a, ?_⟩
    simp
  | @pair Δ₁ Δ₂ X₁ X₂ h₁₂ hnorm h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, D₁, hD₁, rfl⟩
    rcases ih₂ with ⟨c₂, D₂, hD₂, rfl⟩
    have hc₁ : 0 < c₁ := by
      have hpos := h₁.isMonomialTree.multisetNorm_pos
      rw [multisetNorm_smul] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    have hc₂ : 0 < c₂ := by
      have hpos := h₂.isMonomialTree.multisetNorm_pos
      rw [multisetNorm_smul] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    rcases hD₁.2 with ⟨k₁, hk₁⟩
    rcases hD₂.2 with ⟨k₂, hk₂⟩
    rw [multisetNorm_smul, multisetNorm_smul, hk₁, hk₂] at hnorm
    rcases le_total k₁ k₂ with hle | hle
    · have hk₂_eq : k₂ = (k₂ - k₁) + k₁ := (Nat.sub_add_cancel hle).symm
      have hc₁_eq : c₁ = c₂ * 2 ^ (k₂ - k₁) := by
        have hmul : c₁ * 2 ^ k₁ = (c₂ * 2 ^ (k₂ - k₁)) * 2 ^ k₁ := by
          rw [mul_assoc, ← pow_add, ← hk₂_eq, hnorm]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos k₁) hmul
      subst hc₁_eq
      have hdisj_D₁ : AreDisjoint ((2 ^ (k₂ - k₁)) • D₁) D₂ := by
        rw [areDisjoint_iff_disjoint_support] at h₁₂ ⊢
        have hsupp₁ : (c₂ • (2 ^ (k₂ - k₁)) • D₁).support = ((2 ^ (k₂ - k₁)) • D₁).support :=
          Finsupp.support_smul_eq hc₂.ne'
        have hsupp₂ : (c₂ • D₂).support = D₂.support :=
          Finsupp.support_smul_eq hc₂.ne'
        rwa [mul_smul, hsupp₁, hsupp₂] at h₁₂
      have hnorm_D₁ : multisetNorm ((2 ^ (k₂ - k₁)) • D₁) = multisetNorm D₂ := by
        rw [multisetNorm_smul, hk₁, hk₂, ← pow_add, ← hk₂_eq]
      refine ⟨c₂, (2 ^ (k₂ - k₁)) • D₁ + D₂,
        IsDyadicMultiset.add_of_areDisjoint_of_norm_eq hdisj_D₁
          (hD₁.two_pow_smul (k₂ - k₁)) hD₂ hnorm_D₁, ?_⟩
      rw [smul_add, mul_smul]
    · have hk₁_eq : k₁ = (k₁ - k₂) + k₂ := (Nat.sub_add_cancel hle).symm
      have hc₂_eq : c₂ = c₁ * 2 ^ (k₁ - k₂) := by
        have hmul : c₂ * 2 ^ k₂ = (c₁ * 2 ^ (k₁ - k₂)) * 2 ^ k₂ := by
          rw [mul_assoc, ← pow_add, ← hk₁_eq, ← hnorm]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos k₂) hmul
      subst hc₂_eq
      have hdisj_D₂ : AreDisjoint D₁ ((2 ^ (k₁ - k₂)) • D₂) := by
        rw [areDisjoint_iff_disjoint_support] at h₁₂ ⊢
        have hsupp₁ : (c₁ • D₁).support = D₁.support :=
          Finsupp.support_smul_eq hc₁.ne'
        have hsupp₂ : (c₁ • (2 ^ (k₁ - k₂)) • D₂).support = ((2 ^ (k₁ - k₂)) • D₂).support :=
          Finsupp.support_smul_eq hc₁.ne'
        rwa [mul_smul, hsupp₁, hsupp₂] at h₁₂
      have hnorm_D₂ : multisetNorm D₁ = multisetNorm ((2 ^ (k₁ - k₂)) • D₂) := by
        rw [multisetNorm_smul, hk₁, hk₂, ← pow_add, ← hk₁_eq]
      refine ⟨c₁, D₁ + (2 ^ (k₁ - k₂)) • D₂,
        IsDyadicMultiset.add_of_areDisjoint_of_norm_eq hdisj_D₂
          hD₁ (hD₂.two_pow_smul (k₁ - k₂)) hnorm_D₂, ?_⟩
      rw [smul_add, mul_smul]

/-- In any multiset $M$ of at least two natural-number exponents whose powers of $2$ sum to $2^k$,
the minimum exponent $r$ occurs at least twice ($\{r\} + \{r\} \le M$). -/
private lemma exists_dup_min_of_sum_two_pow_eq {M : Multiset ℕ} {k : ℕ}
    (hcard : 2 ≤ Multiset.card M) (hsum : (M.map (fun r => 2 ^ r)).sum = 2 ^ k) :
    ∃ r : ℕ, {r} + {r} ≤ M := by
  classical
  have hne : M ≠ 0 := Multiset.card_pos.mp (by omega)
  have hex : ∃ r : ℕ, r ∈ M := Multiset.exists_mem_of_ne_zero hne
  let r := Nat.find hex
  have hr_mem : r ∈ M := Nat.find_spec hex
  have hr_min : ∀ x ∈ M, r ≤ x := fun x hx => Nat.find_min' hex hx
  rcases Multiset.exists_cons_of_mem hr_mem with ⟨M', hM⟩
  have hM'_card : 1 ≤ Multiset.card M' := by
    rw [hM, Multiset.card_cons] at hcard
    omega
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hM'_card)
  have hy_pos : 0 < (M'.map (fun x => 2 ^ x)).sum := by
    rcases Multiset.exists_cons_of_mem hy with ⟨M'', rfl⟩
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hpow : 0 < 2 ^ y := pow_pos two_pos y
    omega
  have hsum_split : (M'.map (fun x => 2 ^ x)).sum + 2 ^ r = 2 ^ k := by
    rw [← hsum, hM, Multiset.map_cons, Multiset.sum_cons, add_comm]
  have hr_lt_k : r + 1 ≤ k := by
    have hlt : 2 ^ r < 2 ^ k := by omega
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  by_cases hrM' : r ∈ M'
  · refine ⟨r, ?_⟩
    rcases Multiset.exists_cons_of_mem hrM' with ⟨M'', hM'⟩
    rw [hM, hM', ← Multiset.singleton_add, ← Multiset.singleton_add, ← add_assoc]
    exact Multiset.le_add_right _ _
  · exfalso
    have hdvd_M' : 2 ^ (r + 1) ∣ (M'.map (fun x => 2 ^ x)).sum := by
      refine Multiset.dvd_sum (fun z hz => ?_)
      rw [Multiset.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      have hrx : r ≤ x := hr_min x (hM ▸ Multiset.mem_cons_of_mem hx)
      have hne_rx : x ≠ r := fun h => hrM' (h ▸ hx)
      exact Nat.pow_dvd_pow 2 (by omega)
    have hdvd_2k : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hr_lt_k
    rw [← hsum_split] at hdvd_2k
    have hdvd_2r : 2 ^ (r + 1) ∣ 2 ^ r := (Nat.dvd_add_right hdvd_M').mp hdvd_2k
    have hle_2r : 2 ^ (r + 1) ≤ 2 ^ r := Nat.le_of_dvd (pow_pos two_pos r) hdvd_2r
    have hlt_2r : 2 ^ r < 2 ^ (r + 1) :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mpr (Nat.lt_succ_self r)
    omega

private lemma exists_pair_of_dup_le_map {α β : Type*} (f : α → β) {y : β} {s : Multiset α}
    (h : {y} + {y} ≤ s.map f) :
    ∃ a b : α, {a} + {b} ≤ s ∧ f a = y ∧ f b = y := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons c s ih =>
    rcases Multiset.le_iff_exists_add.mp h with ⟨R, hR⟩
    by_cases hfc : f c = y
    · subst hfc
      have hR' : f c ::ₘ s.map f = f c ::ₘ (f c ::ₘ R) := by
        simpa [Multiset.singleton_add] using hR
      have hs_eq : s.map f = f c ::ₘ R := (Multiset.cons_inj_right (f c)).mp hR'
      have h_mem : f c ∈ s.map f := by
        rw [hs_eq]
        exact Multiset.mem_cons_self (f c) R
      rw [Multiset.mem_map] at h_mem
      rcases h_mem with ⟨b, hb, hfb⟩
      rcases Multiset.exists_cons_of_mem hb with ⟨s', rfl⟩
      refine ⟨c, b, ?_, rfl, hfb⟩
      rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← add_assoc]
      exact Multiset.le_add_right _ _
    · have hmem_fc : f c ∈ ({y} + {y}) + R := by
        rw [← hR]
        simp
      have hfc_R : f c ∈ R := by
        rcases Multiset.mem_add.mp hmem_fc with hyy | hR'
        · simp only [Multiset.mem_add, Multiset.mem_singleton] at hyy
          rcases hyy with hy1 | hy2
          · exfalso; exact hfc hy1
          · exfalso; exact hfc hy2
        · exact hR'
      rcases Multiset.exists_cons_of_mem hfc_R with ⟨R', rfl⟩
      have hEq : f c ::ₘ s.map f = f c ::ₘ (({y} + {y}) + R') := by
        rw [Multiset.map_cons] at hR
        rw [← Multiset.singleton_add, ← Multiset.singleton_add] at hR ⊢
        rw [hR]
        ac_rfl
      have h_in_s : {y} + {y} ≤ s.map f :=
        Multiset.le_iff_exists_add.mpr ⟨R', (Multiset.cons_inj_right (f c)).mp hEq⟩
      rcases ih h_in_s with ⟨a, b, hab, hfa, hfb⟩
      refine ⟨a, b, ?_, hfa, hfb⟩
      rw [← Multiset.singleton_add, add_comm {c} s]
      exact hab.trans (Multiset.le_add_right _ _)

/-- Dyadic forest invariant: $\Omega$ is a valid forest over $D$ in which every tree is an
equi-norm monomial tree over its root, every tree's root norm is a power of $2$, and $|D| = 2^k$. -/
private structure IsDyadicForest {A : Type*} (Ω : Multiset (Tree A)) (D : A →₀ ℕ) (k : ℕ) :
    Prop where
  valid : IsValidForest Ω D
  equiNorm : ∀ Δ ∈ Ω, IsEquiNormTree Δ Δ.root
  pow_two : ∀ Δ ∈ Ω, ∃ r : ℕ, multisetNorm Δ.root = 2 ^ r
  norm_eq : multisetNorm D = 2 ^ k

private lemma isDyadicForest_initialForest {A : Type*} {D : A →₀ ℕ} (hD : IsDyadicMultiset D) :
    ∃ k : ℕ, IsDyadicForest (initialForest D) D k := by
  rcases hD with ⟨hcoeff, k, hk⟩
  refine ⟨k, isValidForest_initialForest D, ?_, ?_, hk⟩
  · intro Δ hΔ
    rw [initialForest_def, Multiset.mem_map] at hΔ
    rcases hΔ with ⟨a, ha, rfl⟩
    rw [Tree.root_single]
    have hpos : 0 < D a :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_def.mpr ha))
    exact IsEquiNormTree.single (isMonomial_single a hpos)
  · intro Δ hΔ
    rw [initialForest_def, Multiset.mem_map] at hΔ
    rcases hΔ with ⟨a, ha, rfl⟩
    rcases hcoeff a (Finset.mem_def.mpr ha) with ⟨k_a, hka⟩
    exact ⟨k_a, by simp [hka]⟩

private lemma multisetNorm_sum_roots {A : Type*} (Ω : Multiset (Tree A)) :
    multisetNorm (Ω.map Tree.root).sum = (Ω.map (fun Δ => multisetNorm Δ.root)).sum := by
  induction Ω using Multiset.induction_on with
  | empty => simp
  | cons Δ Ω ih => simp [ih]

private lemma exists_isEquiNormTree_of_isDyadicForest {A : Type*} :
    ∀ {Ω : Multiset (Tree A)} {D : A →₀ ℕ} {k : ℕ},
      IsDyadicForest Ω D k → ∃ Δ : Tree A, IsEquiNormTree Δ D := by
  intro Ω D k hforest
  generalize hn : Multiset.card Ω = n
  induction n using Nat.strong_induction_on generalizing Ω with
  | ind n ih =>
    rcases n with _ | _ | m
    · exfalso
      have h0 : Ω = 0 := Multiset.card_eq_zero.mp hn
      subst h0
      have hsum : D = 0 := by simpa using hforest.valid.sum_roots.symm
      subst hsum
      have hpow : 0 < 2 ^ k := pow_pos two_pos k
      have hk := hforest.norm_eq
      simp at hk
      omega
    · rcases Multiset.card_eq_one.mp hn with ⟨Δ, rfl⟩
      have hsum : Δ.root = D := by simpa using hforest.valid.sum_roots
      rw [← hsum]
      exact ⟨Δ, hforest.equiNorm Δ (Multiset.mem_singleton_self Δ)⟩
    · classical
      let expOf : Tree A → ℕ := fun Δ =>
        if h : ∃ r : ℕ, multisetNorm Δ.root = 2 ^ r then Nat.find h else 0
      have hexpOf : ∀ Δ ∈ Ω, 2 ^ expOf Δ = multisetNorm Δ.root := by
        intro Δ hΔ
        have hex : ∃ r : ℕ, multisetNorm Δ.root = 2 ^ r := hforest.pow_two Δ hΔ
        simp only [expOf, hex, ↓reduceDIte]
        exact (Nat.find_spec hex).symm
      let M : Multiset ℕ := Ω.map expOf
      have hM_card : 2 ≤ Multiset.card M := by
        dsimp [M]
        rw [Multiset.card_map, hn]
        omega
      have hM_sum : (M.map (fun r => 2 ^ r)).sum = 2 ^ k := by
        dsimp [M]
        rw [Multiset.map_map]
        have hcongr : Ω.map ((fun r => 2 ^ r) ∘ expOf) =
            Ω.map (fun Δ => multisetNorm Δ.root) := by
          refine Multiset.map_congr rfl (fun Δ hΔ => ?_)
          exact hexpOf Δ hΔ
        rw [hcongr, ← multisetNorm_sum_roots, hforest.valid.sum_roots, hforest.norm_eq]
      obtain ⟨r, hr_dup⟩ := exists_dup_min_of_sum_two_pow_eq hM_card hM_sum
      obtain ⟨Δ₁, Δ₂, hle, hr₁, hr₂⟩ := exists_pair_of_dup_le_map expOf hr_dup
      rcases Multiset.le_iff_exists_add.mp hle with ⟨Ω', hΩ'⟩
      rw [add_comm] at hΩ'
      have h₁_mem : Δ₁ ∈ Ω := by rw [hΩ']; simp
      have h₂_mem : Δ₂ ∈ Ω := by rw [hΩ']; simp
      have hnorm₁ : multisetNorm Δ₁.root = 2 ^ r := by
        rw [← hexpOf Δ₁ h₁_mem, hr₁]
      have hnorm₂ : multisetNorm Δ₂.root = 2 ^ r := by
        rw [← hexpOf Δ₂ h₂_mem, hr₂]
      have hnorm_eq : multisetNorm Δ₁.root = multisetNorm Δ₂.root := by
        rw [hnorm₁, hnorm₂]
      have hval_Ω : IsValidForest (Ω' + ({Δ₁} + {Δ₂})) D := hΩ' ▸ hforest.valid
      have hdisj₁₂ : AreDisjoint Δ₁.root Δ₂.root :=
        hval_Ω.pairwise_disjoint Δ₁ Δ₂ (Multiset.le_add_left _ _)
      have hforest' : IsDyadicForest (Ω' + {Tree.pair Δ₁ Δ₂}) D k := by
        refine ⟨hval_Ω.step, ?_, ?_, hforest.norm_eq⟩
        · intro T hT
          rcases Multiset.mem_add.mp hT with hTΩ | hTP
          · exact hforest.equiNorm T (by rw [hΩ']; exact Multiset.mem_add.mpr (Or.inl hTΩ))
          · rw [Multiset.mem_singleton.mp hTP, Tree.root_pair]
            exact IsEquiNormTree.pair hdisj₁₂ hnorm_eq
              (hforest.equiNorm Δ₁ h₁_mem) (hforest.equiNorm Δ₂ h₂_mem)
        · intro T hT
          rcases Multiset.mem_add.mp hT with hTΩ | hTP
          · exact hforest.pow_two T (by rw [hΩ']; exact Multiset.mem_add.mpr (Or.inl hTΩ))
          · rw [Multiset.mem_singleton.mp hTP, Tree.root_pair, multisetNorm_add,
              hnorm₁, hnorm₂]
            exact ⟨r + 1, by rw [pow_succ]; omega⟩
      have hcard' : Multiset.card (Ω' + {Tree.pair Δ₁ Δ₂}) = m + 1 := by
        rw [hΩ', Multiset.card_add] at hn
        simp at hn ⊢
        omega
      exact ih (m + 1) (by omega) hforest' hcard'

/-- Every dyadic multiset $D$ admits an equi-norm monomial tree $\Delta_D$ over $D$.
Source: `entropy.tex`, lines 525–540 (Definition 15 and
Theorem 16). -/
theorem IsDyadicMultiset.exists_isEquiNormTree {A : Type*} {D : A →₀ ℕ}
    (hD : IsDyadicMultiset D) :
    ∃ Δ_D : Tree A, IsEquiNormTree Δ_D D := by
  obtain ⟨k, hforest⟩ := isDyadicForest_initialForest hD
  exact exists_isEquiNormTree_of_isDyadicForest hforest

/-- Every non-zero scalar multiple of a dyadic multiset $X$ admits an equi-norm monomial tree
$\Delta_X$ over $X$.
Source: `entropy.tex`, lines 533–540 (Theorem 16). -/
theorem IsScalarMultipleOfDyadic.exists_isEquiNormTree {A : Type*} {X : A →₀ ℕ}
    (hX : IsScalarMultipleOfDyadic X) (hne : X ≠ 0) :
    ∃ Δ_X : Tree A, IsEquiNormTree Δ_X X := by
  rcases hX with ⟨c, D, hD, rfl⟩
  have hc : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    exact hne (zero_smul ℕ D)
  obtain ⟨Δ_D, hΔ_D⟩ := hD.exists_isEquiNormTree
  exact ⟨scalarAct c Δ_D, hΔ_D.scalarAct hc⟩

/-- Every Huffman tree $\Gamma_X$ over a scalar multiple of a dyadic multiset $X$ is an equi-norm
monomial tree over $X$.
Source: `entropy.tex`, lines 533–583. -/
theorem IsHuffmanTree.isEquiNormTree_of_isScalarMultipleOfDyadic {A : Type*}
    {Γ_X : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) (hX : IsScalarMultipleOfDyadic X) :
    IsEquiNormTree Γ_X X := by
  obtain ⟨Δ_X, hΔ⟩ := hX.exists_isEquiNormTree hΓ.ne_zero
  have hwt_eq : treeWeight Γ_X = treeWeight Δ_X :=
    hΓ.treeWeight_eq hΔ.isHuffmanTree
  have hent_eq : multisetEntropy X = (treeWeight Γ_X : ℝ) := by
    rw [hwt_eq]
    exact (multisetEntropy_eq_treeWeight_iff_isEquiNormTree hΔ.isMonomialTree).mpr hΔ
  exact (multisetEntropy_eq_treeWeight_iff_isEquiNormTree hΓ.isMonomialTree).mp hent_eq

theorem IsHuffmanTree.isEquiNormTree_of_isDyadicMultiset {A : Type*}
    {Γ_X : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) (hX : IsDyadicMultiset X) :
    IsEquiNormTree Γ_X X :=
  hΓ.isEquiNormTree_of_isScalarMultipleOfDyadic hX.isScalarMultipleOfDyadic

/-! ## Theorem 16 and Corollary 17 -/

/-- Theorem 16 (for any non-zero multiset $X$): $X$ is a scalar multiple of a dyadic multiset if
and only if $w(X) = W(X)$.
Source: `entropy.tex`, lines 537–540 (Theorem 16). -/
theorem isScalarMultipleOfDyadic_iff_multisetEntropy_eq_huffmanWeight_of_ne_zero
    {A : Type*} {X : A →₀ ℕ} (hX : X ≠ 0) :
    IsScalarMultipleOfDyadic X ↔ multisetEntropy X = (huffmanWeight X : ℝ) := by
  constructor
  · intro hdyad
    obtain ⟨Δ_X, hΔ⟩ := hdyad.exists_isEquiNormTree hX
    rw [← hΔ.isHuffmanTree.treeWeight_eq_huffmanWeight]
    exact (multisetEntropy_eq_treeWeight_iff_isEquiNormTree hΔ.isMonomialTree).mpr hΔ
  · intro hEq
    obtain ⟨Γ_X, hΓ⟩ := exists_isHuffmanTree hX
    rw [← hΓ.treeWeight_eq_huffmanWeight] at hEq
    have hEqui : IsEquiNormTree Γ_X X :=
      (multisetEntropy_eq_treeWeight_iff_isEquiNormTree hΓ.isMonomialTree).mp hEq
    exact hEqui.isScalarMultipleOfDyadic

/-- Theorem 16: $X$ is a scalar multiple of a dyadic multiset if and only if
$$w(X) = W(X).$$
Source: `entropy.tex`, lines 537–540 (Theorem 16). -/
theorem isScalarMultipleOfDyadic_iff_multisetEntropy_eq_huffmanWeight
    {A : Type*} [Nonempty A] (X : A →₀ ℕ) :
    IsScalarMultipleOfDyadic X ↔ multisetEntropy X = (huffmanWeight X : ℝ) := by
  by_cases hX : X = 0
  · subst hX
    simp [isScalarMultipleOfDyadic_zero]
  · exact isScalarMultipleOfDyadic_iff_multisetEntropy_eq_huffmanWeight_of_ne_zero hX

/-- Corollary 17: For $k \in \mathbb{N}$ ($k > 0$) and $X$ a scalar multiple of a dyadic multiset,
if $\Gamma_X$ is a Huffman tree for $X$, then $\Gamma_{kX} := k \cdot \Gamma_X$ is a Huffman tree
for $kX$.
Source: `entropy.tex`, lines 543–549 (Corollary 17). -/
theorem IsHuffmanTree.scalarAct_of_isScalarMultipleOfDyadic {A : Type*}
    {k : ℕ} (hk : 0 < k) {Γ_X : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) (hX : IsScalarMultipleOfDyadic X) :
    IsHuffmanTree (scalarAct k Γ_X) (k • X) :=
  ((hΓ.isEquiNormTree_of_isScalarMultipleOfDyadic hX).scalarAct hk).isHuffmanTree

/-! ## Figure 6 Example (`pic_dyadic.pdf`): $a + b + 2c + 4d$ -/

/-- The dyadic multiset $a + b + 2c + 4d \in \mathbb{N}[\mathrm{Fin}\ 4]$ from Section 4
(`pic_dyadic.pdf`).
Source: `entropy.tex`, lines 552–556 (`pic_dyadic.pdf`). -/
noncomputable def figDyadicMultiset : Fin 4 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2 + Finsupp.single 3 4

/-- The Huffman tree $(((a + b) + 2c) + 4d)$ depicted in `pic_dyadic.pdf` for
$a + b + 2c + 4d$.
Source: `entropy.tex`, lines 552–556 (`pic_dyadic.pdf`). -/
noncomputable def figDyadicTree : Tree (Fin 4) :=
  Tree.pair
    (Tree.pair
      (Tree.pair (Tree.single (Finsupp.single 0 1)) (Tree.single (Finsupp.single 1 1)))
      (Tree.single (Finsupp.single 2 2)))
    (Tree.single (Finsupp.single 3 4))

private lemma dyad01_disj : AreDisjoint (Finsupp.single (0 : Fin 4) 1) (Finsupp.single 1 1) :=
  areDisjoint_single_single (by decide) 1 1

private lemma dyad01_2_disj :
    AreDisjoint (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1) (Finsupp.single 2 2) := by
  rw [areDisjoint_add_left]
  exact ⟨areDisjoint_single_single (by decide) 1 2, areDisjoint_single_single (by decide) 1 2⟩

private lemma dyad012_3_disj :
    AreDisjoint ((Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1) + Finsupp.single 2 2)
      (Finsupp.single 3 4) := by
  rw [areDisjoint_add_left, areDisjoint_add_left]
  exact ⟨⟨areDisjoint_single_single (by decide) 1 4, areDisjoint_single_single (by decide) 1 4⟩,
    areDisjoint_single_single (by decide) 2 4⟩

theorem isEquiNormTree_figDyadicTree :
    IsEquiNormTree figDyadicTree figDyadicMultiset := by
  refine IsEquiNormTree.pair dyad012_3_disj (by simp)
    (IsEquiNormTree.pair dyad01_2_disj (by simp)
      (IsEquiNormTree.pair dyad01_disj (by simp)
        (IsEquiNormTree.single (isMonomial_single 0 one_pos))
        (IsEquiNormTree.single (isMonomial_single 1 one_pos)))
      (IsEquiNormTree.single (isMonomial_single 2 two_pos)))
    (IsEquiNormTree.single (isMonomial_single 3 (by decide)))

theorem isDyadicMultiset_figDyadicMultiset :
    IsDyadicMultiset figDyadicMultiset := by
  refine ⟨?_, ⟨3, ?_⟩⟩
  · intro a _
    fin_cases a
    · exact ⟨0, by simp [figDyadicMultiset]⟩
    · exact ⟨0, by simp [figDyadicMultiset]⟩
    · exact ⟨1, by simp [figDyadicMultiset]⟩
    · exact ⟨2, by simp [figDyadicMultiset]⟩
  · simp [figDyadicMultiset]

theorem isHuffmanTree_figDyadicTree :
    IsHuffmanTree figDyadicTree figDyadicMultiset :=
  isEquiNormTree_figDyadicTree.isHuffmanTree

/-- The Huffman tree in Figure 6 (`pic_dyadic.pdf`) has weight $3 + 3 + 2 \cdot 2 + 4 = 14$.
Source: `entropy.tex`, line 556. -/
theorem treeWeight_figDyadicTree :
    treeWeight figDyadicTree = 14 := by
  have h01 : IsTreeOver
      (Tree.pair (Tree.single (Finsupp.single (0 : Fin 4) 1))
        (Tree.single (Finsupp.single 1 1)))
      (Finsupp.single 0 1 + Finsupp.single 1 1) :=
    IsTreeOver.pair dyad01_disj (isTreeOver_single _) (isTreeOver_single _)
  have h012 : IsTreeOver
      (Tree.pair
        (Tree.pair (Tree.single (Finsupp.single (0 : Fin 4) 1))
          (Tree.single (Finsupp.single 1 1)))
        (Tree.single (Finsupp.single 2 2)))
      ((Finsupp.single 0 1 + Finsupp.single 1 1) + Finsupp.single 2 2) :=
    IsTreeOver.pair dyad01_2_disj h01 (isTreeOver_single _)
  rw [figDyadicTree,
    treeWeight_pair dyad012_3_disj h012 (isTreeOver_single _),
    treeWeight_pair dyad01_2_disj h01 (isTreeOver_single _),
    treeWeight_pair dyad01_disj (isTreeOver_single _) (isTreeOver_single _)]
  simp

/-- Using the literal negative Section 1 sign convention `multisetEntropySigned`
($\sum_a X(a) \log_2 X(a) - |X| \log_2 |X|$) instead of the non-negative sign convention
`multisetEntropy` ($|X| \log_2 |X| - \sum_a X(a) \log_2 X(a)$), the dyadic multiset
`figDyadicMultiset` ($a + b + 2c + 4d$) has signed entropy $-14 \neq 14 = W(a + b + 2c + 4d)$,
confirming that Theorem 16 uses the non-negative sign convention `multisetEntropy`.
Source: `entropy.tex`, lines 107–108 and 537–540. -/
theorem multisetEntropySigned_ne_huffmanWeight_figDyadicMultiset :
    IsScalarMultipleOfDyadic figDyadicMultiset ∧
      multisetEntropySigned figDyadicMultiset ≠ (huffmanWeight figDyadicMultiset : ℝ) := by
  refine ⟨isDyadicMultiset_figDyadicMultiset.isScalarMultipleOfDyadic, ?_⟩
  have hW : huffmanWeight figDyadicMultiset = 14 :=
    isHuffmanTree_figDyadicTree.treeWeight_eq_huffmanWeight.symm.trans treeWeight_figDyadicTree
  have hw : multisetEntropy figDyadicMultiset = 14 := by
    rw [(isScalarMultipleOfDyadic_iff_multisetEntropy_eq_huffmanWeight figDyadicMultiset).mp
      isDyadicMultiset_figDyadicMultiset.isScalarMultipleOfDyadic, hW]
    norm_num
  have hneg := multisetEntropy_eq_neg_signed figDyadicMultiset
  rw [hW]
  norm_num
  linarith

/-! ## Theorem 18 and Theorem 19 -/

/-- If $X$ and $Y$ are dyadic multisets such that $X + Y$ is dyadic, then $|X| = |Y|$.
Source: `entropy.tex`, lines 559–568 (Theorem 18). -/
theorem multisetNorm_eq_of_isDyadicMultiset_add {A : Type*} {X Y : A →₀ ℕ}
    (hX : IsDyadicMultiset X) (hY : IsDyadicMultiset Y) (hXY : IsDyadicMultiset (X + Y)) :
    multisetNorm X = multisetNorm Y := by
  rcases hX.2 with ⟨k₁, hk₁⟩
  rcases hY.2 with ⟨k₂, hk₂⟩
  rcases hXY.2 with ⟨k, hk⟩
  rw [multisetNorm_add, hk₁, hk₂] at hk
  rw [hk₁, hk₂]
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
  · exfalso
    have hk₁_lt_k : k₁ + 1 ≤ k := by
      have hpos : 0 < 2 ^ k₂ := pow_pos two_pos k₂
      have hlt_pow : 2 ^ k₁ < 2 ^ k := by omega
      exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt_pow
    have hdvd₂ : 2 ^ (k₁ + 1) ∣ 2 ^ k₂ := Nat.pow_dvd_pow 2 hlt
    have hdvd_k : 2 ^ (k₁ + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk₁_lt_k
    have hk' : 2 ^ k₂ + 2 ^ k₁ = 2 ^ k := by omega
    rw [← hk'] at hdvd_k
    have hdvd₁ : 2 ^ (k₁ + 1) ∣ 2 ^ k₁ := (Nat.dvd_add_right hdvd₂).mp hdvd_k
    have hle₁ : 2 ^ (k₁ + 1) ≤ 2 ^ k₁ := Nat.le_of_dvd (pow_pos two_pos k₁) hdvd₁
    have hlt₁ : 2 ^ k₁ < 2 ^ (k₁ + 1) :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mpr (Nat.lt_succ_self k₁)
    omega
  · rfl
  · exfalso
    have hk₂_lt_k : k₂ + 1 ≤ k := by
      have hpos : 0 < 2 ^ k₁ := pow_pos two_pos k₁
      have hlt_pow : 2 ^ k₂ < 2 ^ k := by omega
      exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt_pow
    have hdvd₁ : 2 ^ (k₂ + 1) ∣ 2 ^ k₁ := Nat.pow_dvd_pow 2 hlt
    have hdvd_k : 2 ^ (k₂ + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk₂_lt_k
    rw [← hk] at hdvd_k
    have hdvd₂ : 2 ^ (k₂ + 1) ∣ 2 ^ k₂ := (Nat.dvd_add_right hdvd₁).mp hdvd_k
    have hle₂ : 2 ^ (k₂ + 1) ≤ 2 ^ k₂ := Nat.le_of_dvd (pow_pos two_pos k₂) hdvd₂
    have hlt₂ : 2 ^ k₂ < 2 ^ (k₂ + 1) :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mpr (Nat.lt_succ_self k₂)
    omega

/-- Proof of Theorem 18: If $X, Y$ are disjoint dyadic multisets with $X + Y$ dyadic, and
$\Gamma_X, \Gamma_Y$ are Huffman trees for $X, Y$, then
$\mathrm{Tree}(X + Y, \Gamma_X, \Gamma_Y)$ is a Huffman tree for $X + Y$.
Source: `entropy.tex`, lines 565–568 (Theorem 18 proof). -/
theorem IsHuffmanTree.pair_of_isDyadicMultiset {A : Type*}
    {Γ_X Γ_Y : Tree A} {X Y : A →₀ ℕ}
    (hdisj : AreDisjoint X Y)
    (hX : IsDyadicMultiset X) (hY : IsDyadicMultiset Y) (hXY : IsDyadicMultiset (X + Y))
    (hΓX : IsHuffmanTree Γ_X X) (hΓY : IsHuffmanTree Γ_Y Y) :
    IsHuffmanTree (Tree.node (X + Y) Γ_X Γ_Y) (X + Y) := by
  rw [Tree.node_def]
  have hnorm : multisetNorm X = multisetNorm Y :=
    multisetNorm_eq_of_isDyadicMultiset_add hX hY hXY
  have hEqui : IsEquiNormTree (Tree.pair Γ_X Γ_Y) (X + Y) :=
    IsEquiNormTree.pair hdisj hnorm
      (hΓX.isEquiNormTree_of_isDyadicMultiset hX)
      (hΓY.isEquiNormTree_of_isDyadicMultiset hY)
  exact hEqui.isHuffmanTree

/-- Theorem 18: For disjoint dyadic multisets $X, Y$ with $X + Y$ dyadic, and any Huffman trees
$\Gamma_X$ over $X$, $\Gamma_Y$ over $Y$, and $\Gamma_{X+Y}$ over $X + Y$, we have
$$W(\Gamma_{X+Y}) = W(\mathrm{Tree}(X+Y, \Gamma_X, \mathrm{Tree}(Y))) + W(\Gamma_Y).$$
Source: `entropy.tex`, lines 559–568 (Theorem 18). -/
theorem treeWeight_huffman_add_of_isDyadicMultiset {A : Type*}
    {Γ_XY Γ_X Γ_Y : Tree A} {X Y : A →₀ ℕ}
    (hdisj : AreDisjoint X Y)
    (hX : IsDyadicMultiset X) (hY : IsDyadicMultiset Y) (hXY : IsDyadicMultiset (X + Y))
    (hΓXY : IsHuffmanTree Γ_XY (X + Y))
    (hΓX : IsHuffmanTree Γ_X X) (hΓY : IsHuffmanTree Γ_Y Y) :
    treeWeight Γ_XY =
      treeWeight (Tree.node (X + Y) Γ_X (Tree.single Y)) + treeWeight Γ_Y := by
  have hpair : IsHuffmanTree (Tree.node (X + Y) Γ_X Γ_Y) (X + Y) :=
    IsHuffmanTree.pair_of_isDyadicMultiset hdisj hX hY hXY hΓX hΓY
  rw [hΓXY.treeWeight_eq hpair,
    treeWeight_node hdisj hΓX.isTreeOver hΓY.isTreeOver,
    treeWeight_node hdisj hΓX.isTreeOver (isTreeOver_single Y),
    treeWeight_single]
  omega

/-- Theorem 19: If the multisets $X$ and $Y$ are scalar multiples of dyadic multisets, and
$\Gamma_X$ and $\Gamma_Y$ are Huffman trees for $X$ and $Y$, then the product tree
$\Gamma_X \times \Gamma_Y$ is a Huffman tree for $X \times Y$.
Source: `entropy.tex`, lines 572–583 (Theorem 19). -/
theorem IsHuffmanTree.treeProd_of_isScalarMultipleOfDyadic {A B : Type*}
    {Γ_X : Tree A} {X : A →₀ ℕ} {Γ_Y : Tree B} {Y : B →₀ ℕ}
    (hX : IsScalarMultipleOfDyadic X) (hY : IsScalarMultipleOfDyadic Y)
    (hΓX : IsHuffmanTree Γ_X X) (hΓY : IsHuffmanTree Γ_Y Y) :
    IsHuffmanTree (treeProd Γ_X Γ_Y) (multisetProd X Y) :=
  ((hΓX.isEquiNormTree_of_isScalarMultipleOfDyadic hX).treeProd
    (hΓY.isEquiNormTree_of_isScalarMultipleOfDyadic hY)).isHuffmanTree

/-- Corollary of Theorem 19 and Theorem 8: for scalar multiples of dyadic multisets $X$ and $Y$,
the optimal Huffman weight $W(\cdot)$ satisfies the derivation identity
$$W(X \times Y) = |X| W(Y) + W(X) |Y|.$$
Source: `entropy.tex`, lines 390–397 and 570–583. -/
theorem huffmanWeight_multisetProd_of_isScalarMultipleOfDyadic {A B : Type*}
    {X : A →₀ ℕ} {Y : B →₀ ℕ}
    (hX : IsScalarMultipleOfDyadic X) (hY : IsScalarMultipleOfDyadic Y) :
    huffmanWeight (multisetProd X Y) =
      multisetNorm X * huffmanWeight Y + huffmanWeight X * multisetNorm Y := by
  by_cases hX0 : X = 0
  · subst hX0; simp
  by_cases hY0 : Y = 0
  · subst hY0; simp
  obtain ⟨Γ_X, hΓX⟩ := exists_isHuffmanTree hX0
  obtain ⟨Γ_Y, hΓY⟩ := exists_isHuffmanTree hY0
  have hprod := IsHuffmanTree.treeProd_of_isScalarMultipleOfDyadic hX hY hΓX hΓY
  rw [← hprod.treeWeight_eq_huffmanWeight, ← hΓX.treeWeight_eq_huffmanWeight,
    ← hΓY.treeWeight_eq_huffmanWeight,
    treeWeight_treeProd hΓX.isTreeOver hΓY.isTreeOver]

end Papers.arxiv_2107_11208
