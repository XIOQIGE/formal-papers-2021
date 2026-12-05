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

public import Papers.arxiv_2107_11208.WeightTrees

/-!
# Section 4: Huffman Trees, Optimality (Theorem 13), and Weight Invariance (Corollary 14)

This module formalizes Definition 12, Theorem 13 (both the optimality bound, the sharp
converse characterization of minimum-weight monomial trees, and the counterexample to the
literal converse), and Corollary 14 of Simon Burton, *Entropy, Derivation Operators and
Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.initialForest`: Step 1 of Definition 12,
  $\Omega_1 := \{\mathrm{Tree}(n_a \cdot a)\}_{a \in A}$.
* `Papers.arxiv_2107_11208.HuffmanReduces` and `IsHuffmanTree`: Definition 12 (agglomerative
  bottom-up Huffman tree construction over a multiset $X$).
* `Papers.arxiv_2107_11208.huffmanWeight`: the optimal Huffman weight $W(X) := W(\Gamma_X)$
  of a multiset $X$ (defined following Corollary 14).

## Main results

* `Papers.arxiv_2107_11208.IsHuffmanTree.isMonomialTree`: any Huffman tree is a monomial tree
  (line 487).
* `Papers.arxiv_2107_11208.exists_isHuffmanTree`: for every non-zero multiset $X$, there exists
  a Huffman tree $\Gamma_X$ over $X$.
* `Papers.arxiv_2107_11208.IsHuffmanTree.treeWeight_le`: Theorem 13 (forward direction),
  $W(\Gamma_X) \le W(\Delta_X)$ for any Huffman tree $\Gamma_X$ and monomial tree $\Delta_X$
  over $X$.
* `Papers.arxiv_2107_11208.IsHuffmanTree.treeWeight_eq`: Corollary 14,
  $W(\Gamma_X) = W(\Gamma_X')$ for any two Huffman trees over $X$.
* `Papers.arxiv_2107_11208.min_treeWeight_iff_treeWeight_eq_huffmanWeight`: Theorem 13
  (repaired converse), a monomial tree $\Delta_X'$ minimizes $W$ over all monomial trees over $X$
  if and only if $W(\Delta_X') = W(X)$.
* `Papers.arxiv_2107_11208.not_all_min_treeWeight_isHuffmanTree`: counterexample to the literal
  converse of Theorem 13 on $X = 2a + 2b + 3c + 3d \in \mathbb{N}[\mathrm{Fin}\ 4]$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Definition 12: Bottom-up Huffman tree construction -/

/-- Step 1 of Definition 12: the initial forest
$\Omega_1 := \{\mathrm{Tree}(n_a \cdot a)\}_{a \in A}$ of single-monomial trees for the support
of $X$.
Source: `entropy.tex`, lines 467–468 (Definition 12, Step 1). -/
noncomputable def initialForest {A : Type*} (X : A →₀ ℕ) : Multiset (Tree A) :=
  X.support.val.map (fun a => Tree.single (Finsupp.single a (X a)))

lemma initialForest_def {A : Type*} (X : A →₀ ℕ) :
    initialForest X = X.support.val.map (fun a => Tree.single (Finsupp.single a (X a))) := by rfl

@[simp]
lemma card_initialForest {A : Type*} (X : A →₀ ℕ) :
    Multiset.card (initialForest X) = X.support.card := by
  rw [initialForest, Multiset.card_map, Finset.card_val]

@[simp]
lemma initialForest_eq_zero_iff {A : Type*} {X : A →₀ ℕ} :
    initialForest X = 0 ↔ X = 0 := by
  rw [← Multiset.card_eq_zero, card_initialForest, Finset.card_eq_zero, Finsupp.support_eq_empty]

/-- Inductive agglomerative reduction of a finite forest $\Omega_n$ of trees to a single tree
$\Gamma$, where at each step a pair $\Delta_{X_i}, \Delta_{X_j}$ minimizing $|X_i + X_j|$ among
all pairs in $\Omega_n$ is replaced by $\mathrm{Tree}(X_i + X_j, \Delta_{X_i}, \Delta_{X_j})$.
Source: `entropy.tex`, lines 470–485 (Definition 12). -/
inductive HuffmanReduces {A : Type*} : Multiset (Tree A) → Tree A → Prop
  | done (Δ : Tree A) : HuffmanReduces {Δ} Δ
  | step {Ω : Multiset (Tree A)} {Δ₁ Δ₂ Γ : Tree A}
      (hmin : ∀ Δ₁' Δ₂' : Tree A,
        {Δ₁'} + {Δ₂'} ≤ Ω + ({Δ₁} + {Δ₂}) →
        multisetNorm (Δ₁.root + Δ₂.root) ≤ multisetNorm (Δ₁'.root + Δ₂'.root))
      (hnext : HuffmanReduces (Ω + {Tree.pair Δ₁ Δ₂}) Γ) :
      HuffmanReduces (Ω + ({Δ₁} + {Δ₂})) Γ

/-- Definition 12: A *Huffman tree over $X$* is any tree $\Gamma$ over $X$ constructed by
agglomeratively reducing the initial monomial forest $\Omega_1 = \mathrm{initialForest}(X)$ to a
single tree.
Source: `entropy.tex`, lines 454–485 (Definition 12). -/
def IsHuffmanTree {A : Type*} (Γ : Tree A) (X : A →₀ ℕ) : Prop :=
  HuffmanReduces (initialForest X) Γ

lemma isHuffmanTree_def {A : Type*} (Γ : Tree A) (X : A →₀ ℕ) :
    IsHuffmanTree Γ X = HuffmanReduces (initialForest X) Γ := by rfl

theorem HuffmanReduces.forest_ne_zero {A : Type*} {Ω : Multiset (Tree A)} {Γ : Tree A}
    (h : HuffmanReduces Ω Γ) : Ω ≠ 0 := by
  induction h with
  | done Δ => exact Multiset.singleton_ne_zero Δ
  | step _ _ =>
    intro h0
    have hcard := congrArg Multiset.card h0
    simp at hcard

theorem IsHuffmanTree.ne_zero {A : Type*} {Γ : Tree A} {X : A →₀ ℕ}
    (h : IsHuffmanTree Γ X) : X ≠ 0 :=
  initialForest_eq_zero_iff.not.mp h.forest_ne_zero

/-! ## Forest validity invariant and proof that every Huffman tree is a monomial tree -/

/-- Invariant satisfied by every intermediate forest $\Omega_n$ during the Huffman construction
for a multiset $X$: every tree in $\Omega_n$ is a monomial tree over its root, any two trees in
$\Omega_n$ have disjoint roots, and the roots sum to $X$.
Source: `entropy.tex`, lines 467–487. -/
structure IsValidForest {A : Type*} (Ω : Multiset (Tree A)) (X : A →₀ ℕ) : Prop where
  monomial : ∀ Δ ∈ Ω, IsMonomialTree Δ Δ.root
  pairwise_disjoint : ∀ Δ₁ Δ₂ : Tree A, {Δ₁} + {Δ₂} ≤ Ω → AreDisjoint Δ₁.root Δ₂.root
  sum_roots : (Ω.map Tree.root).sum = X

private lemma pair_le_add_singleton {α : Type*} {U V P : α} {Ω : Multiset α}
    (h : {U} + {V} ≤ Ω + {P}) :
    {U} + {V} ≤ Ω ∨ (U = P ∧ V ∈ Ω) ∨ (V = P ∧ U ∈ Ω) := by
  classical
  rcases Multiset.le_iff_exists_add.mp h with ⟨R, hR⟩
  by_cases hPR : P ∈ R
  · left
    have hR_eq : R = R.erase P + {P} := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hPR]
    have hΩ : Ω + {P} = ({U} + {V} + R.erase P) + {P} :=
      calc Ω + {P} = {U} + {V} + R := hR
        _ = {U} + {V} + (R.erase P + {P}) := by rw [← hR_eq]
        _ = ({U} + {V} + R.erase P) + {P} := by ac_rfl
    exact Multiset.le_iff_exists_add.mpr ⟨R.erase P, add_right_cancel hΩ⟩
  · have hmem : P ∈ ({U} + {V}) + R := by
      rw [← hR]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self P))
    rcases (Multiset.mem_add.mp hmem).resolve_right hPR |> Multiset.mem_add.mp with hU | hV
    · rw [Multiset.mem_singleton] at hU
      subst hU
      right; left
      have hΩ : Ω + {P} = ({V} + R) + {P} := by
        rw [hR]
        ac_rfl
      have hΩ_eq : Ω = {V} + R := add_right_cancel hΩ
      refine ⟨rfl, ?_⟩
      rw [hΩ_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self V))
    · rw [Multiset.mem_singleton] at hV
      subst hV
      right; right
      have hΩ : Ω + {P} = ({U} + R) + {P} := by
        rw [hR]
        ac_rfl
      have hΩ_eq : Ω = {U} + R := add_right_cancel hΩ
      refine ⟨rfl, ?_⟩
      rw [hΩ_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self U))

private lemma mem_iff_singleton_le {α : Type*} {x : α} {s : Multiset α} :
    x ∈ s ↔ {x} ≤ s := by
  constructor
  · intro hx
    rcases Multiset.exists_cons_of_mem hx with ⟨t, rfl⟩
    rw [← Multiset.singleton_add]
    exact Multiset.le_add_right _ _
  · intro hle
    exact Multiset.mem_of_le hle (Multiset.mem_singleton_self x)

theorem IsValidForest.step {A : Type*} {Ω : Multiset (Tree A)} {Δ₁ Δ₂ : Tree A} {X : A →₀ ℕ}
    (h : IsValidForest (Ω + ({Δ₁} + {Δ₂})) X) :
    IsValidForest (Ω + {Tree.pair Δ₁ Δ₂}) X := by
  have h₁_mem : Δ₁ ∈ Ω + ({Δ₁} + {Δ₂}) := by simp
  have h₂_mem : Δ₂ ∈ Ω + ({Δ₁} + {Δ₂}) := by simp
  have h₁₂_le : {Δ₁} + {Δ₂} ≤ Ω + ({Δ₁} + {Δ₂}) := Multiset.le_add_left _ _
  have h₁₂_disj : AreDisjoint Δ₁.root Δ₂.root := h.pairwise_disjoint Δ₁ Δ₂ h₁₂_le
  have hpair_mono : IsMonomialTree (Tree.pair Δ₁ Δ₂) (Tree.pair Δ₁ Δ₂).root := by
    rw [Tree.root_pair]
    exact IsMonomialTree.pair h₁₂_disj (h.monomial Δ₁ h₁_mem) (h.monomial Δ₂ h₂_mem)
  refine ⟨?_, ?_, ?_⟩
  · intro Δ hΔ
    rcases Multiset.mem_add.mp hΔ with hΩ | hP
    · exact h.monomial Δ (Multiset.mem_add.mpr (Or.inl hΩ))
    · rw [Multiset.mem_singleton.mp hP]
      exact hpair_mono
  · intro U V hUV
    rcases pair_le_add_singleton hUV with hΩ | ⟨rfl, hV⟩ | ⟨rfl, hU⟩
    · exact h.pairwise_disjoint U V (hΩ.trans (Multiset.le_add_right _ _))
    · rw [Tree.root_pair, areDisjoint_add_left]
      have hV_le : {V} ≤ Ω := mem_iff_singleton_le.mp hV
      have hV₁ : {Δ₁} + {V} ≤ Ω + ({Δ₁} + {Δ₂}) := by
        have heq : Ω + ({Δ₁} + {Δ₂}) = (Ω + {Δ₂}) + {Δ₁} := by ac_rfl
        rw [heq, add_comm ({Δ₁} : Multiset (Tree A))]
        exact add_le_add (hV_le.trans (Multiset.le_add_right _ _)) (le_refl _)
      have hV₂ : {Δ₂} + {V} ≤ Ω + ({Δ₁} + {Δ₂}) := by
        have heq : Ω + ({Δ₁} + {Δ₂}) = (Ω + {Δ₁}) + {Δ₂} := by ac_rfl
        rw [heq, add_comm ({Δ₂} : Multiset (Tree A))]
        exact add_le_add (hV_le.trans (Multiset.le_add_right _ _)) (le_refl _)
      exact ⟨h.pairwise_disjoint Δ₁ V hV₁, h.pairwise_disjoint Δ₂ V hV₂⟩
    · rw [Tree.root_pair, areDisjoint_add_right]
      have hU_le : {U} ≤ Ω := mem_iff_singleton_le.mp hU
      have hU₁ : {U} + {Δ₁} ≤ Ω + ({Δ₁} + {Δ₂}) := by
        have heq : Ω + ({Δ₁} + {Δ₂}) = (Ω + {Δ₂}) + {Δ₁} := by ac_rfl
        rw [heq]
        exact add_le_add (hU_le.trans (Multiset.le_add_right _ _)) (le_refl _)
      have hU₂ : {U} + {Δ₂} ≤ Ω + ({Δ₁} + {Δ₂}) := by
        have heq : Ω + ({Δ₁} + {Δ₂}) = (Ω + {Δ₁}) + {Δ₂} := by ac_rfl
        rw [heq]
        exact add_le_add (hU_le.trans (Multiset.le_add_right _ _)) (le_refl _)
      exact ⟨h.pairwise_disjoint U Δ₁ hU₁, h.pairwise_disjoint U Δ₂ hU₂⟩
  · have hsum := h.sum_roots
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, Tree.root_pair] at hsum ⊢
    exact hsum

theorem isValidForest_initialForest {A : Type*} (X : A →₀ ℕ) :
    IsValidForest (initialForest X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ hΔ
    rw [initialForest, Multiset.mem_map] at hΔ
    rcases hΔ with ⟨a, ha, rfl⟩
    rw [Tree.root_single]
    have hpos : 0 < X a :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_def.mpr ha))
    exact IsMonomialTree.single (isMonomial_single a hpos)
  · have hdisj : ∀ s : Finset A,
        ∀ Δ₁ Δ₂ : Tree A,
          {Δ₁} + {Δ₂} ≤ s.val.map (fun a => Tree.single (Finsupp.single a (X a))) →
          AreDisjoint Δ₁.root Δ₂.root := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro Δ₁ Δ₂ hle
        simp at hle
      | cons a s ha ih =>
        intro Δ₁ Δ₂ hle
        have hmap : (Finset.cons a s ha).val.map
            (fun b => Tree.single (Finsupp.single b (X b))) =
            s.val.map (fun b => Tree.single (Finsupp.single b (X b))) +
              {Tree.single (Finsupp.single a (X a))} := by
          simp [Finset.cons_val, Multiset.singleton_add, add_comm]
        rw [hmap] at hle
        rcases pair_le_add_singleton hle with hs | ⟨rfl, h₂⟩ | ⟨rfl, h₁⟩
        · exact ih Δ₁ Δ₂ hs
        · rw [Multiset.mem_map] at h₂
          rcases h₂ with ⟨b, hb, rfl⟩
          have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_def.mpr hb)
          simpa using areDisjoint_single_single hab (X a) (X b)
        · rw [Multiset.mem_map] at h₁
          rcases h₁ with ⟨b, hb, rfl⟩
          have hba : b ≠ a := fun h => ha (h ▸ Finset.mem_def.mpr hb)
          simpa using areDisjoint_single_single hba (X b) (X a)
    exact hdisj X.support
  · simp only [initialForest, Multiset.map_map, Function.comp_apply, Tree.root_single]
    change X.support.sum (fun a => Finsupp.single a (X a)) = X
    exact Finsupp.sum_single X

theorem HuffmanReduces.isMonomialTree {A : Type*} {Ω : Multiset (Tree A)} {Γ : Tree A}
    {X : A →₀ ℕ} (hred : HuffmanReduces Ω Γ) (hval : IsValidForest Ω X) :
    IsMonomialTree Γ X := by
  induction hred with
  | done Δ =>
    have hsum : Δ.root = X := by
      simpa using hval.sum_roots
    rw [← hsum]
    exact hval.monomial Δ (Multiset.mem_singleton_self Δ)
  | step _ _ ih =>
    exact ih hval.step

/-- Any Huffman tree over $X$ is a monomial tree over $X$.
Source: `entropy.tex`, line 487. -/
theorem IsHuffmanTree.isMonomialTree {A : Type*} {Γ : Tree A} {X : A →₀ ℕ}
    (h : IsHuffmanTree Γ X) : IsMonomialTree Γ X :=
  HuffmanReduces.isMonomialTree h (isValidForest_initialForest X)

theorem IsHuffmanTree.isTreeOver {A : Type*} {Γ : Tree A} {X : A →₀ ℕ}
    (h : IsHuffmanTree Γ X) : IsTreeOver Γ X :=
  h.isMonomialTree.isTreeOver

theorem IsHuffmanTree.root_eq {A : Type*} {Γ : Tree A} {X : A →₀ ℕ}
    (h : IsHuffmanTree Γ X) : Γ.root = X :=
  h.isMonomialTree.root_eq

/-! ## Termination and existence of a Huffman tree for every non-zero multiset -/

/-- Any non-empty forest $\Omega$ reduces in finitely many steps (`|Ω| - 1` steps) to a single
tree $\Gamma$ via `HuffmanReduces`.
Source: `entropy.tex`, lines 482–485 (Definition 12, Final step). -/
theorem exists_huffmanReduces {A : Type*} :
    ∀ {Ω : Multiset (Tree A)}, Ω ≠ 0 → ∃ Γ : Tree A, HuffmanReduces Ω Γ := by
  intro Ω hne
  generalize hn : Multiset.card Ω = n
  induction n using Nat.strong_induction_on generalizing Ω with
  | ind n ih =>
    rcases n with _ | _ | m
    · exfalso
      exact hne (Multiset.card_eq_zero.mp hn)
    · rcases Multiset.card_eq_one.mp hn with ⟨Δ, rfl⟩
      exact ⟨Δ, HuffmanReduces.done Δ⟩
    · have hpair_ex : ∃ k : ℕ, ∃ Δ₁ Δ₂ : Tree A,
          {Δ₁} + {Δ₂} ≤ Ω ∧ multisetNorm (Δ₁.root + Δ₂.root) = k := by
        obtain ⟨Δ₁, hx₁⟩ := Multiset.exists_mem_of_ne_zero hne
        obtain ⟨Ω₁, rfl⟩ := Multiset.exists_cons_of_mem hx₁
        have hne₁ : Ω₁ ≠ 0 := by
          simp at hn
          exact Multiset.card_pos.mp (by omega)
        obtain ⟨Δ₂, hx₂⟩ := Multiset.exists_mem_of_ne_zero hne₁
        obtain ⟨Ω₂, rfl⟩ := Multiset.exists_cons_of_mem hx₂
        refine ⟨multisetNorm (Δ₁.root + Δ₂.root), Δ₁, Δ₂, ?_, rfl⟩
        rw [← Multiset.singleton_add, ← Multiset.singleton_add,
          ← add_assoc]
        exact Multiset.le_add_right _ _
      classical
      obtain ⟨Δ₁, Δ₂, hle, hfind⟩ := Nat.find_spec hpair_ex
      rcases Multiset.le_iff_exists_add.mp hle with ⟨Ω', hΩ'⟩
      rw [add_comm] at hΩ'
      have hcard' : Multiset.card (Ω' + {Tree.pair Δ₁ Δ₂}) = m + 1 := by
        rw [hΩ', Multiset.card_add] at hn
        simp at hn ⊢
        omega
      have hne' : Ω' + {Tree.pair Δ₁ Δ₂} ≠ 0 :=
        Multiset.card_pos.mp (by omega)
      obtain ⟨Γ, hred⟩ := ih (m + 1) (by omega) hne' hcard'
      rw [hΩ']
      refine ⟨Γ, HuffmanReduces.step ?_ hred⟩
      intro Δ₁' Δ₂' hle'
      rw [hfind]
      exact Nat.find_min' hpair_ex ⟨Δ₁', Δ₂', hΩ' ▸ hle', rfl⟩

/-- For every non-zero multiset $X$, there exists a Huffman tree $\Gamma_X$ over $X$.
Source: `entropy.tex`, lines 454–485 (Definition 12). -/
theorem exists_isHuffmanTree {A : Type*} {X : A →₀ ℕ} (hX : X ≠ 0) :
    ∃ Γ : Tree A, IsHuffmanTree Γ X :=
  exists_huffmanReduces (initialForest_eq_zero_iff.not.mpr hX)

/-! ## Theorem 13 (Forward Direction) and Corollary 14 -/

private lemma exists_pair_of_pair_le_map {α β : Type*} (f : α → β) {x y : β} {s : Multiset α}
    (h : {x} + {y} ≤ s.map f) :
    ∃ a b : α, {a} + {b} ≤ s ∧ f a = x ∧ f b = y := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons c s ih =>
    have hmap : (c ::ₘ s).map f = s.map f + {f c} := by
      rw [Multiset.map_cons, add_comm, Multiset.singleton_add]
    rw [hmap] at h
    have hcons : c ::ₘ s = s + {c} := by
      rw [add_comm, Multiset.singleton_add]
    rcases pair_le_add_singleton h with hs | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rcases ih hs with ⟨a, b, hab, rfl, rfl⟩
      rw [hcons]
      exact ⟨a, b, hab.trans (Multiset.le_add_right _ _), rfl, rfl⟩
    · rw [Multiset.mem_map] at hy
      rcases hy with ⟨b, hb, rfl⟩
      rw [hcons, add_comm s {c}]
      refine ⟨c, b, ?_, hx.symm, rfl⟩
      exact add_le_add (le_refl _) (mem_iff_singleton_le.mp hb)
    · rw [Multiset.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      rw [hcons]
      refine ⟨a, c, ?_, rfl, hy.symm⟩
      exact add_le_add (mem_iff_singleton_le.mp ha) (le_refl _)

/-- Inductive optimality invariant for `HuffmanReduces`: if $\Omega$ is a valid forest over $X$
that reduces to $\Gamma$, and $T$ is any `WeightTree` whose leaf multiset matches the root norms
of $\Omega$, then $W(\Gamma) \le \sum_{\Delta \in \Omega} W(\Delta) + \mathrm{cost}(T)$.
Source: `entropy.tex`, lines 497–503 (Theorem 13). -/
theorem HuffmanReduces.treeWeight_le_sum_add_cost {A : Type*}
    {Ω : Multiset (Tree A)} {Γ : Tree A} {X : A →₀ ℕ}
    (hred : HuffmanReduces Ω Γ) (hval : IsValidForest Ω X)
    (T : WeightTree) (hT : T.leafMultiset = Ω.map (fun Δ => multisetNorm Δ.root)) :
    treeWeight Γ ≤ (Ω.map treeWeight).sum + T.cost := by
  induction hred generalizing T with
  | done Δ =>
    simp
  | @step Ω Δ₁ Δ₂ Γ hmin _ ih =>
    have h₁_mem : Δ₁ ∈ Ω + ({Δ₁} + {Δ₂}) := by simp
    have h₂_mem : Δ₂ ∈ Ω + ({Δ₁} + {Δ₂}) := by simp
    have h₁₂_disj : AreDisjoint Δ₁.root Δ₂.root :=
      hval.pairwise_disjoint Δ₁ Δ₂ (Multiset.le_add_left _ _)
    have h₁ : IsMonomialTree Δ₁ Δ₁.root := hval.monomial Δ₁ h₁_mem
    have h₂ : IsMonomialTree Δ₂ Δ₂.root := hval.monomial Δ₂ h₂_mem
    have hT_decomp : T.leafMultiset =
        (Ω.map (fun Δ => multisetNorm Δ.root)) +
          ({multisetNorm Δ₁.root} + {multisetNorm Δ₂.root}) := by
      simpa using hT
    have hmin_wt : ∀ x y : ℕ,
        {x} + {y} ≤ (Ω.map (fun Δ => multisetNorm Δ.root)) +
          ({multisetNorm Δ₁.root} + {multisetNorm Δ₂.root}) →
        multisetNorm Δ₁.root + multisetNorm Δ₂.root ≤ x + y := by
      intro x y hxy
      rw [← hT_decomp, hT] at hxy
      rcases exists_pair_of_pair_le_map (fun Δ : Tree A => multisetNorm (Tree.root Δ)) hxy with
        ⟨Δ₁', Δ₂', hle', rfl, rfl⟩
      have hle_norm := hmin Δ₁' Δ₂' hle'
      simpa [multisetNorm_add] using hle_norm
    obtain ⟨T', hT'_M, hT'_cost⟩ :=
      WeightTree.exists_contract_of_min_pair T hT_decomp hmin_wt
    have hT'_map : T'.leafMultiset =
        (Ω + {Tree.pair Δ₁ Δ₂}).map (fun Δ => multisetNorm Δ.root) := by
      simpa [Tree.root_pair, multisetNorm_add] using hT'_M
    have hstep := ih hval.step T' hT'_map
    have hwt_pair : treeWeight (Tree.pair Δ₁ Δ₂) =
        treeWeight Δ₁ + treeWeight Δ₂ + multisetNorm Δ₁.root + multisetNorm Δ₂.root :=
      treeWeight_pair h₁₂_disj h₁.isTreeOver h₂.isTreeOver
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton] at hstep ⊢
    omega

/-- Theorem 13 (Forward Direction): For any Huffman tree $\Gamma_X$ over $X$ and any monomial
tree $\Delta_X$ over $X$, we have
$$W(\Gamma_X) \le W(\Delta_X).$$
Source: `entropy.tex`, lines 497–500 (Theorem 13). -/
theorem IsHuffmanTree.treeWeight_le {A : Type*} {Γ_X Δ_X : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) (hΔ : IsMonomialTree Δ_X X) :
    treeWeight Γ_X ≤ treeWeight Δ_X := by
  obtain ⟨T, hTM, _, hTC⟩ := hΔ.exists_weightTree
  have hmap : T.leafMultiset =
      (initialForest X).map (fun Δ => multisetNorm Δ.root) := by
    rw [hTM, initialForest, Multiset.map_map]
    refine Multiset.map_congr rfl (fun a _ => ?_)
    simp
  have hsum_zero : ((initialForest X).map treeWeight).sum = 0 := by
    rw [initialForest, Multiset.map_map]
    simp
  have hle := HuffmanReduces.treeWeight_le_sum_add_cost hΓ (isValidForest_initialForest X) T hmap
  omega

/-- Corollary 14: If $\Gamma_X$ and $\Gamma_X'$ are two Huffman trees for the same multiset $X$,
then
$$W(\Gamma_X) = W(\Gamma_X').$$
Source: `entropy.tex`, lines 505–511 (Corollary 14). -/
theorem IsHuffmanTree.treeWeight_eq {A : Type*} {Γ_X Γ_X' : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) (hΓ' : IsHuffmanTree Γ_X' X) :
    treeWeight Γ_X = treeWeight Γ_X' :=
  le_antisymm (hΓ.treeWeight_le hΓ'.isMonomialTree) (hΓ'.treeWeight_le hΓ.isMonomialTree)

/-- The Huffman weight $W(X) := W(\Gamma_X)$ of a multiset $X$, where $\Gamma_X$ is any Huffman
tree over $X$ (and $W(0) = 0$). By Corollary 14, this is independent of the choice of Huffman
tree $\Gamma_X$.
Source: `entropy.tex`, lines 513–514. -/
noncomputable def huffmanWeight {A : Type*} (X : A →₀ ℕ) : ℕ := by
  classical
  exact if hX : X = 0 then 0 else treeWeight (Classical.choose (exists_isHuffmanTree hX))

@[simp]
theorem huffmanWeight_zero (A : Type*) : huffmanWeight (0 : A →₀ ℕ) = 0 := by
  simp [huffmanWeight]

theorem IsHuffmanTree.treeWeight_eq_huffmanWeight {A : Type*} {Γ_X : Tree A} {X : A →₀ ℕ}
    (hΓ : IsHuffmanTree Γ_X X) :
    treeWeight Γ_X = huffmanWeight X := by
  classical
  have hX : X ≠ 0 := hΓ.ne_zero
  simp only [huffmanWeight, hX, ↓reduceDIte]
  exact hΓ.treeWeight_eq (Classical.choose_spec (exists_isHuffmanTree hX))

theorem huffmanWeight_le_treeWeight {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hΔ : IsMonomialTree Δ_X X) :
    huffmanWeight X ≤ treeWeight Δ_X := by
  obtain ⟨Γ_X, hΓ⟩ := exists_isHuffmanTree hΔ.ne_zero
  rw [← hΓ.treeWeight_eq_huffmanWeight]
  exact hΓ.treeWeight_le hΔ

theorem multisetEntropy_le_huffmanWeight {A : Type*} (X : A →₀ ℕ) :
    multisetEntropy X ≤ (huffmanWeight X : ℝ) := by
  by_cases hX : X = 0
  · subst hX; simp
  · obtain ⟨Γ_X, hΓ⟩ := exists_isHuffmanTree hX
    rw [← hΓ.treeWeight_eq_huffmanWeight]
    exact multisetEntropy_le_treeWeight hΓ.isMonomialTree

/-- Theorem 13 (Repaired Converse): A monomial tree $\Delta_X'$ over $X$ satisfies
$W(\Delta_X') \le W(\Delta_X)$ for all monomial trees $\Delta_X$ over $X$ if and only if
$W(\Delta_X') = W(X)$ (equivalently, $W(\Delta_X') = W(\Gamma_X)$ for every Huffman tree
$\Gamma_X$ over $X$).
Source: `entropy.tex`, lines 500–503 (Theorem 13; see
`Papers/arxiv_2107_11208/README.md`, `## Formalization Notes`). -/
theorem min_treeWeight_iff_treeWeight_eq_huffmanWeight {A : Type*} {Δ_X' : Tree A} {X : A →₀ ℕ}
    (hΔ' : IsMonomialTree Δ_X' X) :
    (∀ Δ_X : Tree A, IsMonomialTree Δ_X X → treeWeight Δ_X' ≤ treeWeight Δ_X) ↔
      treeWeight Δ_X' = huffmanWeight X := by
  constructor
  · intro hmin
    obtain ⟨Γ_X, hΓ⟩ := exists_isHuffmanTree hΔ'.ne_zero
    rw [← hΓ.treeWeight_eq_huffmanWeight]
    exact le_antisymm (hmin Γ_X hΓ.isMonomialTree) (hΓ.treeWeight_le hΔ')
  · intro hEq Δ_X hΔ
    rw [hEq]
    exact huffmanWeight_le_treeWeight hΔ

/-! ## Theorem 13 Converse Counterexample: $X = 2a + 2b + 3c + 3d$ -/

/-- The counterexample multiset $X = 2a + 2b + 3c + 3d \in \mathbb{N}[\mathrm{Fin}\ 4]$ for the
literal converse of Theorem 13.
Source: `entropy.tex`, lines 500–503 (see
`Papers/arxiv_2107_11208/README.md`, `## Formalization Notes`). -/
noncomputable def counterexampleMultiset13 : Fin 4 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 3 + Finsupp.single 3 3

/-- The unique Huffman tree $\Gamma_X = ((2a + 2b) + (3c + 3d))$ over $2a + 2b + 3c + 3d$. -/
noncomputable def counterexampleHuffmanTree13 : Tree (Fin 4) :=
  Tree.pair
    (Tree.pair (Tree.single (Finsupp.single 0 2)) (Tree.single (Finsupp.single 1 2)))
    (Tree.pair (Tree.single (Finsupp.single 2 3)) (Tree.single (Finsupp.single 3 3)))

/-- The non-Huffman minimum-weight monomial tree $\Delta_X' = ((2a + 3c) + (2b + 3d))$ over
$2a + 2b + 3c + 3d$, which has the same optimal weight $W(\Delta_X') = 20 = W(\Gamma_X)$ because
every leaf is at depth $2$, but cannot be produced by Definition 12 because the unique minimum
pair $\{2a, 2b\}$ of norm $4 < 5$ must be joined at Step 1. -/
noncomputable def counterexampleAltTree13 : Tree (Fin 4) :=
  Tree.pair
    (Tree.pair (Tree.single (Finsupp.single 0 2)) (Tree.single (Finsupp.single 2 3)))
    (Tree.pair (Tree.single (Finsupp.single 1 2)) (Tree.single (Finsupp.single 3 3)))

private lemma ce01_disj : AreDisjoint (Finsupp.single (0 : Fin 4) 2) (Finsupp.single 1 2) :=
  areDisjoint_single_single (by decide) 2 2

private lemma ce23_disj : AreDisjoint (Finsupp.single (2 : Fin 4) 3) (Finsupp.single 3 3) :=
  areDisjoint_single_single (by decide) 3 3

private lemma ce0123_disj : AreDisjoint (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 2)
    (Finsupp.single 2 3 + Finsupp.single 3 3) := by
  rw [areDisjoint_add_left, areDisjoint_add_right, areDisjoint_add_right]
  exact ⟨⟨areDisjoint_single_single (by decide) 2 3, areDisjoint_single_single (by decide) 2 3⟩,
    ⟨areDisjoint_single_single (by decide) 2 3, areDisjoint_single_single (by decide) 2 3⟩⟩

private lemma ce02_disj : AreDisjoint (Finsupp.single (0 : Fin 4) 2) (Finsupp.single 2 3) :=
  areDisjoint_single_single (by decide) 2 3

private lemma ce13_disj : AreDisjoint (Finsupp.single (1 : Fin 4) 2) (Finsupp.single 3 3) :=
  areDisjoint_single_single (by decide) 2 3

private lemma ce0213_disj : AreDisjoint (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 2 3)
    (Finsupp.single 1 2 + Finsupp.single 3 3) := by
  rw [areDisjoint_add_left, areDisjoint_add_right, areDisjoint_add_right]
  exact ⟨⟨areDisjoint_single_single (by decide) 2 2, areDisjoint_single_single (by decide) 2 3⟩,
    ⟨areDisjoint_single_single (by decide) 3 2, areDisjoint_single_single (by decide) 3 3⟩⟩

theorem isMonomialTree_counterexampleHuffmanTree13 :
    IsMonomialTree counterexampleHuffmanTree13 counterexampleMultiset13 := by
  have hEq : (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 2) +
      (Finsupp.single 2 3 + Finsupp.single 3 3) = counterexampleMultiset13 := by
    simp [counterexampleMultiset13, add_assoc]
  rw [← hEq]
  exact IsMonomialTree.pair ce0123_disj
    (IsMonomialTree.pair ce01_disj
      (IsMonomialTree.single (isMonomial_single 0 two_pos))
      (IsMonomialTree.single (isMonomial_single 1 two_pos)))
    (IsMonomialTree.pair ce23_disj
      (IsMonomialTree.single (isMonomial_single 2 (by decide)))
      (IsMonomialTree.single (isMonomial_single 3 (by decide))))

theorem isMonomialTree_counterexampleAltTree13 :
    IsMonomialTree counterexampleAltTree13 counterexampleMultiset13 := by
  have hEq : (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 2 3) +
      (Finsupp.single 1 2 + Finsupp.single 3 3) = counterexampleMultiset13 := by
    rw [counterexampleMultiset13]; ac_rfl
  rw [← hEq]
  exact IsMonomialTree.pair ce0213_disj
    (IsMonomialTree.pair ce02_disj
      (IsMonomialTree.single (isMonomial_single 0 two_pos))
      (IsMonomialTree.single (isMonomial_single 2 (by decide))))
    (IsMonomialTree.pair ce13_disj
      (IsMonomialTree.single (isMonomial_single 1 two_pos))
      (IsMonomialTree.single (isMonomial_single 3 (by decide))))

theorem treeWeight_counterexampleHuffmanTree13 :
    treeWeight counterexampleHuffmanTree13 = 20 := by
  rw [counterexampleHuffmanTree13,
    treeWeight_pair ce0123_disj
      (IsTreeOver.pair ce01_disj (isTreeOver_single _) (isTreeOver_single _))
      (IsTreeOver.pair ce23_disj (isTreeOver_single _) (isTreeOver_single _)),
    treeWeight_pair ce01_disj (isTreeOver_single _) (isTreeOver_single _),
    treeWeight_pair ce23_disj (isTreeOver_single _) (isTreeOver_single _)]
  simp

theorem treeWeight_counterexampleAltTree13 :
    treeWeight counterexampleAltTree13 = 20 := by
  rw [counterexampleAltTree13,
    treeWeight_pair ce0213_disj
      (IsTreeOver.pair ce02_disj (isTreeOver_single _) (isTreeOver_single _))
      (IsTreeOver.pair ce13_disj (isTreeOver_single _) (isTreeOver_single _)),
    treeWeight_pair ce02_disj (isTreeOver_single _) (isTreeOver_single _),
    treeWeight_pair ce13_disj (isTreeOver_single _) (isTreeOver_single _)]
  simp

/-- Predicate on `Tree (Fin 4)` that every internal node has equal coefficients at coordinates
`0` and `1`. -/
def Tree.AllInternalEq01 (Δ : Tree (Fin 4)) : Prop :=
  Δ.ForallInternal (fun Y => Y 0 = Y 1)

@[simp]
lemma Tree.allInternalEq01_single (X : Fin 4 →₀ ℕ) :
    (Tree.single X).AllInternalEq01 :=
  Tree.forallInternal_single _ X

@[simp]
lemma Tree.allInternalEq01_pair (Δ₁ Δ₂ : Tree (Fin 4)) :
    (Tree.pair Δ₁ Δ₂).AllInternalEq01 ↔
      (Δ₁.root + Δ₂.root) 0 = (Δ₁.root + Δ₂.root) 1 ∧
        Δ₁.AllInternalEq01 ∧ Δ₂.AllInternalEq01 :=
  Tree.forallInternal_pair _ Δ₁ Δ₂

private lemma huffmanReduces_allInternalEq01 {Ω : Multiset (Tree (Fin 4))} {Γ : Tree (Fin 4)}
    (hred : HuffmanReduces Ω Γ)
    (hΩ : ∀ Δ ∈ Ω, Δ.root 0 = Δ.root 1 ∧ Δ.AllInternalEq01) :
    Γ.AllInternalEq01 := by
  induction hred with
  | done Δ =>
    exact (hΩ Δ (Multiset.mem_singleton_self Δ)).2
  | @step Ω Δ₁ Δ₂ _ _ _ ih =>
    apply ih
    intro Δ hΔ
    rcases Multiset.mem_add.mp hΔ with hmem | hpair
    · exact hΩ Δ (Multiset.mem_add.mpr (Or.inl hmem))
    · rw [Multiset.mem_singleton.mp hpair]
      obtain ⟨hr₁, hi₁⟩ := hΩ Δ₁ (by simp)
      obtain ⟨hr₂, hi₂⟩ := hΩ Δ₂ (by simp)
      rw [Tree.root_pair, Tree.allInternalEq01_pair]
      simp [hr₁, hr₂, hi₁, hi₂]

private noncomputable abbrev ceTree0 : Tree (Fin 4) := Tree.single (Finsupp.single 0 2)
private noncomputable abbrev ceTree1 : Tree (Fin 4) := Tree.single (Finsupp.single 1 2)
private noncomputable abbrev ceTree2 : Tree (Fin 4) := Tree.single (Finsupp.single 2 3)
private noncomputable abbrev ceTree3 : Tree (Fin 4) := Tree.single (Finsupp.single 3 3)

private lemma initialForest_counterexampleMultiset13_eq :
    initialForest counterexampleMultiset13 =
      ({ceTree0} + {ceTree1} + ({ceTree2} + {ceTree3}) : Multiset (Tree (Fin 4))) := by
  have hsupp : counterexampleMultiset13.support = {0, 1, 2, 3} := by
    ext i
    fin_cases i <;> simp [counterexampleMultiset13]
  have h0 : counterexampleMultiset13 0 = 2 := by simp [counterexampleMultiset13]
  have h1 : counterexampleMultiset13 1 = 2 := by simp [counterexampleMultiset13]
  have h2 : counterexampleMultiset13 2 = 3 := by simp [counterexampleMultiset13]
  have h3 : counterexampleMultiset13 3 = 3 := by simp [counterexampleMultiset13]
  rw [initialForest, hsupp]
  change Multiset.map (fun a => Tree.single (Finsupp.single a (counterexampleMultiset13 a)))
      (0 ::ₘ 1 ::ₘ 2 ::ₘ {3}) = _
  simp only [Multiset.map_cons, Multiset.map_singleton, h0, h1, h2, h3]
  simp only [← Multiset.singleton_add]
  ac_rfl

theorem isHuffmanTree_counterexampleHuffmanTree13 :
    IsHuffmanTree counterexampleHuffmanTree13 counterexampleMultiset13 := by
  rw [IsHuffmanTree, initialForest_counterexampleMultiset13_eq]
  have hforest1 :
      ({ceTree0} + {ceTree1} + ({ceTree2} + {ceTree3}) : Multiset (Tree (Fin 4))) =
      ({ceTree2} + {ceTree3}) + ({ceTree0} + {ceTree1}) := by
    ac_rfl
  rw [hforest1]
  refine HuffmanReduces.step ?_ ?_
  · intro Δ₁' Δ₂' hle
    have hmem₁ : Δ₁' ∈ ({ceTree2} + {ceTree3}) + ({ceTree0} + {ceTree1}) :=
      mem_iff_singleton_le.mpr ((Multiset.le_add_right _ _).trans hle)
    have hmem₂ : Δ₂' ∈ ({ceTree2} + {ceTree3}) + ({ceTree0} + {ceTree1}) :=
      mem_iff_singleton_le.mpr ((Multiset.le_add_left _ _).trans hle)
    have hge₁ : 2 ≤ multisetNorm Δ₁'.root := by
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem₁
      rcases hmem₁ with (rfl | rfl) | (rfl | rfl) <;> simp
    have hge₂ : 2 ≤ multisetNorm Δ₂'.root := by
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem₂
      rcases hmem₂ with (rfl | rfl) | (rfl | rfl) <;> simp
    simp only [multisetNorm_add, Tree.root_single, multisetNorm_single]
    omega
  · have hforest2 :
        ({ceTree2} + {ceTree3} : Multiset (Tree (Fin 4))) + {Tree.pair ceTree0 ceTree1} =
        {Tree.pair ceTree0 ceTree1} + ({ceTree2} + {ceTree3}) := by
      ac_rfl
    rw [hforest2]
    refine HuffmanReduces.step ?_ ?_
    · intro Δ₁' Δ₂' hle
      have hmem₁ : Δ₁' ∈ ({Tree.pair ceTree0 ceTree1} : Multiset (Tree (Fin 4))) +
          ({ceTree2} + {ceTree3}) :=
        mem_iff_singleton_le.mpr ((Multiset.le_add_right _ _).trans hle)
      have hmem₂ : Δ₂' ∈ ({Tree.pair ceTree0 ceTree1} : Multiset (Tree (Fin 4))) +
          ({ceTree2} + {ceTree3}) :=
        mem_iff_singleton_le.mpr ((Multiset.le_add_left _ _).trans hle)
      have hge₁ : 3 ≤ multisetNorm Δ₁'.root := by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem₁
        rcases hmem₁ with rfl | (rfl | rfl) <;> simp
      have hge₂ : 3 ≤ multisetNorm Δ₂'.root := by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem₂
        rcases hmem₂ with rfl | (rfl | rfl) <;> simp
      simp only [multisetNorm_add, Tree.root_single, multisetNorm_single]
      omega
    · have hforest3 :
          ({Tree.pair ceTree0 ceTree1} : Multiset (Tree (Fin 4))) +
            {Tree.pair ceTree2 ceTree3} =
          0 + ({Tree.pair ceTree0 ceTree1} + {Tree.pair ceTree2 ceTree3}) := by
        simp
      rw [hforest3]
      refine HuffmanReduces.step ?_ ?_
      · intro Δ₁' Δ₂' hle
        rw [zero_add] at hle
        rcases pair_le_add_singleton hle with h₀ | ⟨rfl, h₂⟩ | ⟨rfl, h₁⟩
        · exfalso
          have hcard := Multiset.card_le_card h₀
          simp at hcard
        · rw [Multiset.mem_singleton.mp h₂]
          simp [add_comm]
        · rw [Multiset.mem_singleton.mp h₁]
      · rw [zero_add]
        exact HuffmanReduces.done counterexampleHuffmanTree13

theorem not_isHuffmanTree_counterexampleAltTree13 :
    ¬IsHuffmanTree counterexampleAltTree13 counterexampleMultiset13 := by
  intro hHuff
  have hval_Ω₁ := isValidForest_initialForest counterexampleMultiset13
  rw [IsHuffmanTree, initialForest_counterexampleMultiset13_eq] at hHuff
  rw [initialForest_counterexampleMultiset13_eq] at hval_Ω₁
  generalize hΩ₁ :
      ({ceTree0} + {ceTree1} + ({ceTree2} + {ceTree3}) : Multiset (Tree (Fin 4))) = Ω₁
      at hHuff hval_Ω₁
  cases hHuff with
  | done Δ =>
    have hcard := congrArg Multiset.card hΩ₁
    simp at hcard
  | @step Ω Δ₁ Δ₂ _ hmin hnext =>
    have hle₀₁ : ({ceTree0} + {ceTree1} : Multiset (Tree (Fin 4))) ≤ Ω + ({Δ₁} + {Δ₂}) := by
      rw [← hΩ₁]
      exact Multiset.le_add_right _ _
    have hnorm_le : multisetNorm (Δ₁.root + Δ₂.root) ≤ 4 := by
      have h := hmin _ _ hle₀₁
      simpa using h
    have hmem_info : ∀ T ∈ Ω + ({Δ₁} + {Δ₂}),
        T.AllInternalEq01 ∧
        (2 ≤ multisetNorm T.root) ∧
        (3 ≤ multisetNorm T.root → T.root 0 = 0 ∧ T.root 1 = 0) ∧
        (multisetNorm T.root ≤ 2 → T.root 0 + T.root 1 = 2) := by
      intro T hT
      rw [← hΩ₁] at hT
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hT
      rcases hT with (rfl | rfl) | (rfl | rfl) <;>
        refine ⟨by simp, by simp, ?_, ?_⟩ <;> simp
    obtain ⟨hi₁, hge₁, _, hle₁⟩ := hmem_info Δ₁ (by simp)
    obtain ⟨hi₂, hge₂, _, hle₂⟩ := hmem_info Δ₂ (by simp)
    rw [multisetNorm_add] at hnorm_le
    have hn₁ : multisetNorm Δ₁.root ≤ 2 := by omega
    have hn₂ : multisetNorm Δ₂.root ≤ 2 := by omega
    have hsum₁₂ : (Δ₁.root + Δ₂.root) 0 + (Δ₁.root + Δ₂.root) 1 = 4 := by
      have s₁ := hle₁ hn₁
      have s₂ := hle₂ hn₂
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    have htot := hval_Ω₁.sum_roots
    have hle_tot : Δ₁.root + Δ₂.root ≤ counterexampleMultiset13 := by
      rw [← htot]
      simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
        Multiset.sum_singleton]
      exact le_add_self
    have hc0 : counterexampleMultiset13 0 = 2 := by simp [counterexampleMultiset13]
    have hc1 : counterexampleMultiset13 1 = 2 := by simp [counterexampleMultiset13]
    have h0_le : (Δ₁.root + Δ₂.root) 0 ≤ 2 := by
      have h := hle_tot 0
      omega
    have h1_le : (Δ₁.root + Δ₂.root) 1 ≤ 2 := by
      have h := hle_tot 1
      omega
    have _h0_eq : (Δ₁.root + Δ₂.root) 0 = 2 := by omega
    have _h1_eq : (Δ₁.root + Δ₂.root) 1 = 2 := by omega
    have hΩ_rest : ∀ T ∈ Ω, T.root 0 = 0 ∧ T.root 1 = 0 := by
      intro T hT
      have hle_T : T.root + (Δ₁.root + Δ₂.root) ≤ counterexampleMultiset13 := by
        rw [← htot]
        rcases Multiset.exists_cons_of_mem hT with ⟨Ω', rfl⟩
        simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton]
        have hEq_sum : T.root + (Ω'.map Tree.root).sum + (Δ₁.root + Δ₂.root) =
            (T.root + (Δ₁.root + Δ₂.root)) + (Ω'.map Tree.root).sum := by
          ac_rfl
        rw [hEq_sum]
        exact le_self_add
      have hT0 := hle_T 0
      have hT1 := hle_T 1
      have h0_split : (T.root + (Δ₁.root + Δ₂.root)) 0 =
          T.root 0 + (Δ₁.root + Δ₂.root) 0 := rfl
      have h1_split : (T.root + (Δ₁.root + Δ₂.root)) 1 =
          T.root 1 + (Δ₁.root + Δ₂.root) 1 := rfl
      omega
    have hall : counterexampleAltTree13.AllInternalEq01 := by
      refine huffmanReduces_allInternalEq01 hnext (fun T hT => ?_)
      rcases Multiset.mem_add.mp hT with hTΩ | hTP
      · obtain ⟨hT0, hT1⟩ := hΩ_rest T hTΩ
        exact ⟨by omega, (hmem_info T (Multiset.mem_add.mpr (Or.inl hTΩ))).1⟩
      · rw [Multiset.mem_singleton.mp hTP, Tree.root_pair, Tree.allInternalEq01_pair]
        exact ⟨by omega, by omega, hi₁, hi₂⟩
    simp only [counterexampleAltTree13, Tree.allInternalEq01_pair,
      Tree.root_pair, Tree.root_single] at hall
    have hbad := hall.2.1.1
    simp at hbad

/-- Disproof of the literal converse of Theorem 13: the monomial tree
$\Delta_X' = \mathrm{counterexampleAltTree13}$ over $X = 2a + 2b + 3c + 3d$ achieves the
minimum weight $W(\Delta_X') \le W(\Delta_X)$ over all monomial trees $\Delta_X$ over $X$,
yet $\Delta_X'$ is not a Huffman tree over $X$.
Source: `entropy.tex`, lines 500–503 (see
`Papers/arxiv_2107_11208/README.md`, `## Formalization Notes`). -/
theorem not_all_min_treeWeight_isHuffmanTree :
    IsMonomialTree counterexampleAltTree13 counterexampleMultiset13 ∧
    (∀ Δ_X : Tree (Fin 4),
      IsMonomialTree Δ_X counterexampleMultiset13 →
      treeWeight counterexampleAltTree13 ≤ treeWeight Δ_X) ∧
    ¬IsHuffmanTree counterexampleAltTree13 counterexampleMultiset13 := by
  refine ⟨isMonomialTree_counterexampleAltTree13, ?_, not_isHuffmanTree_counterexampleAltTree13⟩
  intro Δ_X hΔ
  rw [treeWeight_counterexampleAltTree13, ← treeWeight_counterexampleHuffmanTree13]
  exact isHuffmanTree_counterexampleHuffmanTree13.treeWeight_le hΔ

end Papers.arxiv_2107_11208
