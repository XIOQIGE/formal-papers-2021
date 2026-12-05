module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Dieter Jungnickel,
   "Partitioned difference families: the storm has not yet passed", arXiv:2103.00646,
   https://arxiv.org/abs/2103.00646. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00646.BurattiFurino

import Mathlib.Algebra.Group.Prod

/-!
# Composition Theorem, Strengthened Result 1, and Result 1

This module formalizes Subsection 2.1 ("Comments on Result 1") of Buratti and Jungnickel (2021),
*Partitioned difference families: the storm has not yet passed*:

1. **Theorem 2.1 (Composition Theorem)**:
   - `compBlock` and `isDisjointDifferenceFamily_composition`: given a `(u, k, k - 1)`-DDF `A`
     in `G`, a `(v, k, k - 1)`-DDF `B` in `H`, and a `(v, k, 1)`-HDM `M` in `H` (`2 ≤ k`), the
     product blocks `{(a_{i,r}, M_{r,j})}` together with `{g} × B` (for the unique uncovered
     element `g` of `G`) form a `(u * v, k, k - 1)`-DDF in `G × H`.
   - `exists_composition_ddf_of_hdm` and `exists_composition_ddf`: general existential forms using
     the HDM ↔ DM normalization equivalence from `Defs.lean`.
2. **Ingredients (i)–(iii) for Result 1**:
   - `isDisjointDifferenceFamily_erase_zero` and `ingredient_i_zmod_ddf`: Ingredient (i), the
     trivial `(k + 1, k, k - 1)` difference set `G \ {0}` in any group `G` of order `k + 1`
     (in particular `ZMod (k + 1)`).
   - Ingredient (ii): supplied by `furino_ringOfPrimePowers_ddf` (Corollary 1.2).
   - `isRowDifferenceMatrix_of_le_card`, `ingredient_iii_piFiniteField_dm`, and
     `ingredient_iii_ringOfPrimePowers_dm`: Ingredient (iii), constructing a `(v, k + 1, 1)`-DM
     in `RingOfPrimePowers v` (and in general finite products of finite fields).
3. **Strengthened Result 1 and Result 1**:
   - `result1_strengthened`: for any (possibly non-abelian) finite additive group `G` of order
     `k + 1` and any `v > 1` whose maximal prime-power divisors are all `≡ 1 [MOD k]`, there
     exists a `(v * (k + 1), k, k - 1)`-DDF in `G × RingOfPrimePowers v`.
   - `result1_piFiniteField`: general product of finite fields version.
   - `result1_paper`: Result 1 of `[AMC]` (`(v * (k + 1), k, k - 1)`-DDF in
     `ZMod (k + 1) × RingOfPrimePowers v` when all prime-power factors are `≡ 1 [MOD k * (k + 1)]`).

Source: `main.tex` (`arXiv:2103.00646`), lines 114–117, 134–171.
All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_00646

open Finset

section CompositionTheorem

/-- Chosen enumeration `Fin k ↪ G` of each block `A i` in a `(u, k, k - 1)`-DDF `A`. -/
noncomputable def compEnum {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {u k : ℕ} {A : ι → Finset G}
    (hA : IsDisjointDifferenceFamily u k (k - 1) A) (i : ι) : Fin k ↪ G :=
  let e : Fin k ≃ A i :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA.card_block i])).symm
  e.toEmbedding.trans (Function.Embedding.subtype _)

private lemma compEnum_mem {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {u k : ℕ} {A : ι → Finset G}
    (hA : IsDisjointDifferenceFamily u k (k - 1) A) (i : ι) (r : Fin k) :
    compEnum hA i r ∈ A i := by
  let e : Fin k ≃ A i :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA.card_block i])).symm
  exact (e r).2

private lemma image_compEnum_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {u k : ℕ} {A : ι → Finset G}
    (hA : IsDisjointDifferenceFamily u k (k - 1) A) (i : ι) :
    (Finset.univ : Finset (Fin k)).image (compEnum hA i) = A i := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    exact compEnum_mem hA i r
  · intro hx
    let e : Fin k ≃ A i :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA.card_block i])).symm
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

/-- The product block `A_j = {(a_{i, r}, M_{r, j}) | r < k}` in `G × H` used in Theorem 2.1. -/
def compBlock {G H : Type*} [DecidableEq G] [DecidableEq H] {ι₁ : Type*} {v k : ℕ}
    (a : ι₁ → Fin k ↪ G) (M : Matrix (Fin k) (Fin v) H) (i : ι₁) (j : Fin v) :
    Finset (G × H) :=
  (Finset.univ : Finset (Fin k)).image fun r ↦ (a i r, M r j)

/-- Definitional unfolding of `compBlock`. -/
lemma compBlock_def {G H : Type*} [DecidableEq G] [DecidableEq H] {ι₁ : Type*} {v k : ℕ}
    (a : ι₁ → Fin k ↪ G) (M : Matrix (Fin k) (Fin v) H) (i : ι₁) (j : Fin v) :
    compBlock a M i j = (Finset.univ : Finset (Fin k)).image fun r ↦ (a i r, M r j) := by rfl

/-- Membership characterization for `compBlock`. -/
@[simp, grind =]
lemma mem_compBlock_iff {G H : Type*} [DecidableEq G] [DecidableEq H] {ι₁ : Type*} {v k : ℕ}
    {a : ι₁ → Fin k ↪ G} {M : Matrix (Fin k) (Fin v) H} {i : ι₁} {j : Fin v} {p : G × H} :
    p ∈ compBlock a M i j ↔ ∃ r : Fin k, (a i r, M r j) = p := by
  simp [compBlock_def]

/-- Every `compBlock` has cardinality `k`. -/
lemma card_compBlock {G H : Type*} [DecidableEq G] [DecidableEq H] {ι₁ : Type*} {v k : ℕ}
    (a : ι₁ → Fin k ↪ G) (M : Matrix (Fin k) (Fin v) H) (i : ι₁) (j : Fin v) :
    #(compBlock a M i j) = k := by
  rw [compBlock_def, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact (a i).injective (congrArg Prod.fst h)

private lemma addDiffCount_compBlock {G H : Type*} [AddGroup G] [DecidableEq G]
    [AddGroup H] [DecidableEq H] {ι₁ : Type*} {v k : ℕ}
    (a : ι₁ → Fin k ↪ G) (M : Matrix (Fin k) (Fin v) H) (i : ι₁) (j : Fin v)
    (d₁ : G) (d₂ : H) :
    Finset.addDiffCount (compBlock a M i j) (compBlock a M i j) (d₁, d₂) =
      #((Finset.univ : Finset (Fin k × Fin k)).filter
        fun rr ↦ a i rr.1 - a i rr.2 = d₁ ∧ M rr.1 j - M rr.2 j = d₂) := by
  rw [Finset.addDiffCount_eq_card_filter_sub]
  refine (Finset.card_bij (fun (rr : Fin k × Fin k) _ ↦
      ((a i rr.1, M rr.1 j), (a i rr.2, M rr.2 j))) ?_ ?_ ?_).symm
  · rintro ⟨r₁, r₂⟩ hrr
    rw [Finset.mem_filter] at hrr
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_compBlock_iff.mpr ⟨r₁, rfl⟩, mem_compBlock_iff.mpr ⟨r₂, rfl⟩⟩, ?_⟩
    exact Prod.ext hrr.2.1 hrr.2.2
  · rintro ⟨r₁, r₂⟩ _ ⟨s₁, s₂⟩ _ heq
    have h1 := (a i).injective (congrArg (fun z ↦ z.1.1) heq)
    have h2 := (a i).injective (congrArg (fun z ↦ z.2.1) heq)
    exact Prod.ext h1 h2
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, mem_compBlock_iff, mem_compBlock_iff] at hp
    rcases hp.1.1 with ⟨r₁, hr₁⟩
    rcases hp.1.2 with ⟨r₂, hr₂⟩
    refine ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hr₁ hr₂⟩
    have hsub := hp.2
    rw [← hr₁, ← hr₂] at hsub
    exact ⟨congrArg Prod.fst hsub, congrArg Prod.snd hsub⟩

private lemma addDiffCount_singleton_prod {G H : Type*} [AddGroup G] [DecidableEq G]
    [AddGroup H] [DecidableEq H] (g : G) (B : Finset H) (d₁ : G) (d₂ : H) :
    Finset.addDiffCount (({g} : Finset G) ×ˢ B) (({g} : Finset G) ×ˢ B) (d₁, d₂) =
      if d₁ = 0 then Finset.addDiffCount B B d₂ else 0 := by
  rw [Finset.addDiffCount_eq_card_filter_sub]
  split_ifs with hd₁
  · subst hd₁
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine (Finset.card_bij (fun (yy : H × H) _ ↦ ((g, yy.1), (g, yy.2))) ?_ ?_ ?_).symm
    · rintro ⟨y₁, y₂⟩ hy
      rw [Finset.mem_filter, Finset.mem_product] at hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self g, hy.1.1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self g, hy.1.2⟩⟩, ?_⟩
      exact Prod.ext (sub_self g) hy.2
    · rintro ⟨y₁, y₂⟩ _ ⟨z₁, z₂⟩ _ heq
      exact Prod.ext (congrArg (fun p ↦ p.1.2) heq) (congrArg (fun p ↦ p.2.2) heq)
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hxy
      rcases hxy with ⟨⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩, hsub⟩
      refine ⟨(y₁, y₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩,
        congrArg Prod.snd hsub⟩, ?_⟩
      simp [hx₁, hx₂]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hxy
    simp only [Finset.mem_product, Finset.mem_singleton] at hxy
    rcases hxy with ⟨⟨hx₁, _⟩, ⟨hx₂, _⟩⟩
    intro hsub
    have hfst : x₁ - x₂ = d₁ := congrArg Prod.fst hsub
    rw [hx₁, hx₂, sub_self] at hfst
    exact hd₁ hfst.symm

/-- **Theorem 2.1 (Explicit Composition Construction, `2 ≤ k`)**: given a `(u, k, k - 1)`-DDF `A`
in `G`, a `(v, k, k - 1)`-DDF `B` in `H`, and a `(v, k, 1)`-HDM `M` in `H`, the lifted product
blocks `{A_j}` together with `{g} × B` (where `g` is the unique element of `G` outside `⋃ A`) form
a `(u * v, k, k - 1)`-DDF in `G × H`. -/
theorem isDisjointDifferenceFamily_composition {G H : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {u v k : ℕ} (hk : 2 ≤ k)
    {A : ι₁ → Finset G} {B : ι₂ → Finset H} {M : Matrix (Fin k) (Fin v) H}
    (hA : IsDisjointDifferenceFamily u k (k - 1) A)
    (hB : IsDisjointDifferenceFamily v k (k - 1) B)
    (hM : IsHomogeneousDifferenceMatrix v k M) :
    let g : G := (hA.existsUnique_notMem_of_index_pred hk).choose
    IsDisjointDifferenceFamily (u * v) k (k - 1)
      (Sum.elim (fun p : ι₁ × Fin v ↦ compBlock (compEnum hA) M p.1 p.2)
        (fun b : ι₂ ↦ ({g} : Finset G) ×ˢ B b)) := by
  classical
  intro g
  have hg : g ∉ Finset.univ.biUnion A := (hA.existsUnique_notMem_of_index_pred hk).choose_spec.1
  let a := compEnum hA
  let F : ι₁ × Fin v ⊕ ι₂ → Finset (G × H) :=
    Sum.elim (fun p : ι₁ × Fin v ↦ compBlock a M p.1 p.2)
      (fun b : ι₂ ↦ ({g} : Finset G) ×ˢ B b)
  refine isDisjointDifferenceFamily_iff.mpr
    ⟨Finset.isDifferenceFamily_iff.mpr ⟨?_, ?_, fun d hd ↦ ?_⟩, ?_⟩
  · rw [Fintype.card_prod, hA.card_group, hB.card_group]
  · rintro (⟨i, j⟩ | b)
    · exact card_compBlock a M i j
    · simp only [Sum.elim_inr, Finset.card_product, Finset.card_singleton, one_mul,
        hB.card_block b]
  · rcases d with ⟨d₁, d₂⟩
    rw [Fintype.sum_sum_type]
    change (∑ p : ι₁ × Fin v, Finset.addDiffCount (compBlock a M p.1 p.2)
        (compBlock a M p.1 p.2) (d₁, d₂)) +
      (∑ b : ι₂, Finset.addDiffCount (({g} : Finset G) ×ˢ B b)
        (({g} : Finset G) ×ˢ B b) (d₁, d₂)) = k - 1
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      have hd₂ : d₂ ≠ 0 := fun h0 ↦ hd (Prod.ext rfl h0)
      have hfirst : (∑ p : ι₁ × Fin v, Finset.addDiffCount (compBlock a M p.1 p.2)
          (compBlock a M p.1 p.2) (0, d₂)) = 0 := by
        refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
        rw [addDiffCount_compBlock, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨r₁, r₂⟩ _ ⟨hsub1, hsub2⟩
        have hr : r₁ = r₂ := (a i).injective (sub_eq_zero.mp hsub1)
        rw [hr, sub_self] at hsub2
        exact hd₂ hsub2.symm
      have hsecond : (∑ b : ι₂, Finset.addDiffCount (({g} : Finset G) ×ˢ B b)
          (({g} : Finset G) ×ˢ B b) (0, d₂)) = k - 1 := by
        simp_rw [addDiffCount_singleton_prod, ite_true]
        exact hB.sum_addDiffCount_eq hd₂
      rw [hfirst, zero_add, hsecond]
    · have hsecond : (∑ b : ι₂, Finset.addDiffCount (({g} : Finset G) ×ˢ B b)
          (({g} : Finset G) ×ˢ B b) (d₁, d₂)) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [addDiffCount_singleton_prod]
        simp [hd₁]
      rw [hsecond, add_zero, Fintype.sum_prod_type]
      have hinner : ∀ i : ι₁,
          (∑ j : Fin v, Finset.addDiffCount (compBlock a M i j) (compBlock a M i j) (d₁, d₂)) =
            Finset.addDiffCount (A i) (A i) d₁ := by
        intro i
        simp_rw [addDiffCount_compBlock, Finset.card_eq_sum_ones, Finset.sum_filter]
        let S_i : Finset (Fin k × Fin k) :=
          (Finset.univ : Finset (Fin k × Fin k)).filter fun rr ↦ a i rr.1 - a i rr.2 = d₁
        have hswap :
            (∑ j : Fin v, ∑ rr : Fin k × Fin k,
              if a i rr.1 - a i rr.2 = d₁ ∧ M rr.1 j - M rr.2 j = d₂ then 1 else 0) =
              ∑ rr ∈ S_i, ∑ j : Fin v, if M rr.1 j - M rr.2 j = d₂ then 1 else 0 := by
          rw [Finset.sum_comm]
          have hcond :
              (∑ rr : Fin k × Fin k, ∑ j : Fin v,
                if a i rr.1 - a i rr.2 = d₁ ∧ M rr.1 j - M rr.2 j = d₂ then 1 else 0) =
              ∑ rr : Fin k × Fin k, if a i rr.1 - a i rr.2 = d₁ then
                ∑ j : Fin v, if M rr.1 j - M rr.2 j = d₂ then 1 else 0 else 0 := by
            refine Finset.sum_congr rfl fun rr _ ↦ ?_
            by_cases hr₁ : a i rr.1 - a i rr.2 = d₁ <;> simp [hr₁]
          rw [hcond, ← Finset.sum_filter]
        rw [hswap]
        have hcol : ∀ rr ∈ S_i,
            (∑ j : Fin v, if M rr.1 j - M rr.2 j = d₂ then 1 else 0) = 1 := by
          intro ⟨r₁, r₂⟩ hrr
          have hr_sub : a i r₁ - a i r₂ = d₁ := (Finset.mem_filter.mp hrr).2
          have hr_ne : r₁ ≠ r₂ := by
            intro heq
            rw [heq, sub_self] at hr_sub
            exact hd₁ hr_sub.symm
          have hbij := hM.isRowDifferenceMatrix.bijective_sub hr_ne
          obtain ⟨j₀, hj₀⟩ := hbij.2 d₂
          have huniq : ∀ j : Fin v, M r₁ j - M r₂ j = d₂ ↔ j = j₀ := fun j ↦
            ⟨fun h ↦ hbij.1 (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩
          simp_rw [huniq]
          simp
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.addDiffCount_eq_card_filter_sub]
        refine Finset.card_bij (fun (rr : Fin k × Fin k) _ ↦ (a i rr.1, a i rr.2)) ?_ ?_ ?_
        · rintro ⟨r₁, r₂⟩ hrr
          rw [Finset.mem_filter] at hrr
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨compEnum_mem hA i r₁, compEnum_mem hA i r₂⟩, hrr.2⟩
        · rintro ⟨r₁, r₂⟩ _ ⟨s₁, s₂⟩ _ heq
          exact Prod.ext ((a i).injective (congrArg Prod.fst heq))
            ((a i).injective (congrArg Prod.snd heq))
        · rintro ⟨x₁, x₂⟩ hx
          rw [Finset.mem_filter, Finset.mem_product, ← image_compEnum_eq hA i,
            Finset.mem_image, Finset.mem_image] at hx
          rcases hx.1.1 with ⟨r₁, _, rfl⟩
          rcases hx.1.2 with ⟨r₂, _, rfl⟩
          exact ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
      simp_rw [hinner]
      exact hA.sum_addDiffCount_eq hd₁
  · intro x y hxy
    rcases x with ⟨i₁, j₁⟩ | b₁ <;> rcases y with ⟨i₂, j₂⟩ | b₂
    · rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ hp₁ hp₂
      rcases mem_compBlock_iff.mp hp₁ with ⟨r₁, hr₁⟩
      rcases mem_compBlock_iff.mp hp₂ with ⟨r₂, hr₂⟩
      have hpx : a i₁ r₁ = a i₂ r₂ := (congrArg Prod.fst hr₁).trans (congrArg Prod.fst hr₂).symm
      have hpy : M r₁ j₁ = M r₂ j₂ := (congrArg Prod.snd hr₁).trans (congrArg Prod.snd hr₂).symm
      by_cases hi : i₁ = i₂
      · subst hi
        have hr : r₁ = r₂ := (a i₁).injective hpx
        subst hr
        have hj : j₁ = j₂ := (hM.bijective_row r₁).1 hpy
        exact hxy (congrArg Sum.inl (Prod.ext rfl hj))
      · exact Finset.disjoint_left.mp (hA.pairwise_disjoint hi)
          (compEnum_mem hA i₁ r₁) (hpx ▸ compEnum_mem hA i₂ r₂)
    · rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ hp₁ hp₂
      rcases mem_compBlock_iff.mp hp₁ with ⟨r, hr⟩
      have hpx : a i₁ r = g := (congrArg Prod.fst hr).trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1)
      exact hg (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁, hpx ▸ compEnum_mem hA i₁ r⟩)
    · rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ hp₁ hp₂
      rcases mem_compBlock_iff.mp hp₂ with ⟨r, hr⟩
      have hpx : a i₂ r = g := (congrArg Prod.fst hr).trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1)
      exact hg (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ i₂, hpx ▸ compEnum_mem hA i₂ r⟩)
    · rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ hp₁ hp₂
      have hb₁ : py ∈ B b₁ := (Finset.mem_product.mp hp₁).2
      have hb₂ : py ∈ B b₂ := (Finset.mem_product.mp hp₂).2
      exact Finset.disjoint_left.mp (hB.pairwise_disjoint fun h ↦ hxy (congrArg Sum.inr h))
        hb₁ hb₂

section
universe u₁ u₂ u₃ u₄

/-- **Theorem 2.1 (HDM form)**: if there exist a `(u, k, k - 1)`-DDF in `G`, a `(v, k, k - 1)`-DDF
in `H`, and a `(v, k, 1)`-HDM in `H`, then there exists a `(u * v, k, k - 1)`-DDF in `G × H`. -/
theorem exists_composition_ddf_of_hdm {G : Type u₁} {H : Type u₂} [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H] {u v k : ℕ}
    (hA : ∃ (ι₁ : Type u₃) (_ : Fintype ι₁) (A : ι₁ → Finset G),
      IsDisjointDifferenceFamily u k (k - 1) A)
    (hB : ∃ (ι₂ : Type u₄) (_ : Fintype ι₂) (B : ι₂ → Finset H),
      IsDisjointDifferenceFamily v k (k - 1) B)
    (hM : ∃ M : Matrix (Fin k) (Fin v) H, IsHomogeneousDifferenceMatrix v k M) :
    ∃ (ι : Type (max u₃ u₄)) (_ : Fintype ι) (F : ι → Finset (G × H)),
      IsDisjointDifferenceFamily (u * v) k (k - 1) F := by
  classical
  obtain ⟨ι₁, _, A, hA'⟩ := hA
  obtain ⟨ι₂, _, B, hB'⟩ := hB
  obtain ⟨M, hM'⟩ := hM
  by_cases hk : 2 ≤ k
  · exact ⟨ι₁ × Fin v ⊕ ι₂, inferInstance, _,
      isDisjointDifferenceFamily_composition hk hA' hB' hM'⟩
  · have hk1 : k - 1 = 0 := by omega
    refine ⟨PEmpty, inferInstance, fun i ↦ PEmpty.elim i, ?_⟩
    refine isDisjointDifferenceFamily_iff.mpr
      ⟨Finset.isDifferenceFamily_iff.mpr ⟨?_, fun i ↦ PEmpty.elim i, fun d _ ↦ ?_⟩,
        fun i ↦ PEmpty.elim i⟩
    · rw [Fintype.card_prod, hA'.card_group, hB'.card_group]
    · simp [hk1]

/-- **Theorem 2.1 (Composition Theorem)**: if there exist a `(u, k, k - 1)`-DDF in `G`, a
`(v, k, k - 1)`-DDF in `H`, and a `(v, k + 1, 1)`-DM in `H`, then there also exists a
`(u * v, k, k - 1)`-DDF in `G × H`. -/
theorem exists_composition_ddf {G : Type u₁} {H : Type u₂} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] {u v k : ℕ}
    (hA : ∃ (ι₁ : Type u₃) (_ : Fintype ι₁) (A : ι₁ → Finset G),
      IsDisjointDifferenceFamily u k (k - 1) A)
    (hB : ∃ (ι₂ : Type u₄) (_ : Fintype ι₂) (B : ι₂ → Finset H),
      IsDisjointDifferenceFamily v k (k - 1) B)
    (hM : ∃ M : Matrix (Fin (k + 1)) (Fin v) H, IsRowDifferenceMatrix v (k + 1) M) :
    ∃ (ι : Type (max u₃ u₄)) (_ : Fintype ι) (F : ι → Finset (G × H)),
      IsDisjointDifferenceFamily (u * v) k (k - 1) F := by
  obtain ⟨M, hM'⟩ := hM
  exact exists_composition_ddf_of_hdm hA hB
    ⟨_, isHomogeneousDifferenceMatrix_normalize_of_rowDM hM'⟩

end

end CompositionTheorem

section Result1Ingredients

/-- **Ingredient (i)** (general finite group of order `k + 1`): the single block `G \ {0}` is a
`(k + 1, k, k - 1)`-DDF in `G`. -/
theorem isDisjointDifferenceFamily_erase_zero {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hG : Fintype.card G = k + 1) :
    IsDisjointDifferenceFamily (k + 1) k (k - 1)
      (fun _ : Unit ↦ (Finset.univ : Finset G).erase 0) := by
  rw [isDisjointDifferenceFamily_unique_iff_isDifferenceSet]
  have hds := Finset.isDifferenceSet_univ_erase (0 : G)
  simpa [hG] using hds

/-- **Ingredient (i)** (cyclic group `ZMod (k + 1)`): the single block `ZMod (k + 1) \ {0}` is a
`(k + 1, k, k - 1)`-DDF in `ZMod (k + 1)`. -/
theorem ingredient_i_zmod_ddf (k : ℕ) :
    IsDisjointDifferenceFamily (k + 1) k (k - 1)
      (fun _ : Unit ↦ (Finset.univ : Finset (ZMod (k + 1))).erase 0) :=
  isDisjointDifferenceFamily_erase_zero (ZMod.card (k + 1))

/-- **Ingredient (iii)** (general finite product of finite fields): if each finite field `F i` has
cardinality at least `k + 1`, then `∀ i, F i` admits a `(|∀ i, F i|, k + 1, 1)`-DM. -/
theorem ingredient_iii_piFiniteField_dm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] {k v : ℕ}
    (hv : Fintype.card (∀ i, F i) = v) (hle : ∀ i : ι, k + 1 ≤ Fintype.card (F i)) :
    ∃ M : Matrix (Fin (k + 1)) (Fin v) (∀ i, F i), IsRowDifferenceMatrix v (k + 1) M := by
  classical
  let col : Fin (k + 1) → ∀ i, F i := fun r i ↦
    (Fintype.equivFin (F i)).symm (Fin.castLE (hle i) r)
  have hcol_inj : ∀ i : ι, Function.Injective fun r : Fin (k + 1) ↦ col r i := by
    intro i r₁ r₂ heq
    exact Fin.castLE_injective (hle i) ((Fintype.equivFin (F i)).symm.injective heq)
  let eCol : Fin v ≃ ∀ i, F i := (Fintype.equivFinOfCardEq hv).symm
  let M : Matrix (Fin (k + 1)) (Fin v) (∀ i, F i) := Matrix.of fun r j ↦ col r * eCol j
  refine ⟨M, isRowDifferenceMatrix_iff_bijective.mpr ⟨hv, fun r₁ r₂ hr ↦ ?_⟩⟩
  have hunit : IsUnit (col r₁ - col r₂) := by
    rw [Pi.isUnit_iff]
    intro i
    rw [isUnit_iff_ne_zero, Pi.sub_apply, sub_ne_zero]
    exact (hcol_inj i).ne hr
  obtain ⟨u, hu⟩ := hunit
  have heq : (fun j : Fin v ↦ M r₁ j - M r₂ j) = fun j ↦ (u : ∀ i, F i) * eCol j := by
    ext j
    simp only [M, Matrix.of_apply, ← sub_mul, hu]
  rw [heq]
  have hmul : Function.Bijective fun x : ∀ i, F i ↦ (u : ∀ i, F i) * x :=
    ⟨fun x y h ↦ by simpa [← mul_assoc] using congrArg (fun z ↦ (↑u⁻¹ : ∀ i, F i) * z) h,
     fun y ↦ ⟨(↑u⁻¹ : ∀ i, F i) * y, by simp [← mul_assoc]⟩⟩
  exact hmul.comp eCol.bijective

private lemma le_primePower_of_modEq {v k : ℕ}
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k])
    {p : ℕ} (hp : p ∈ v.primeFactors) : k + 1 ≤ p ^ (v.factorization p) := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < v.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization v ▸ hp))
  have hpow1 : 1 < p ^ (v.factorization p) := one_lt_pow₀ hp_prime.one_lt he.ne'
  have hkpos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    have hmod0 := hmod p hp
    rw [Nat.modEq_zero_iff] at hmod0
    omega
  by_cases hk1 : k = 1
  · omega
  · have hkdvd : k ∣ p ^ (v.factorization p) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp (hmod p hp).symm
    have hkle : k ≤ p ^ (v.factorization p) - 1 := Nat.le_of_dvd (by omega) hkdvd
    omega

/-- **Ingredient (iii)** (ring `R_v`): if `v > 1` and every maximal prime-power divisor of `v` is
congruent to `1` modulo `k`, there exists a `(v, k + 1, 1)`-DM in `RingOfPrimePowers v`. -/
theorem ingredient_iii_ringOfPrimePowers_dm {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k]) :
    ∃ M : Matrix (Fin (k + 1)) (Fin v) (RingOfPrimePowers v),
      IsRowDifferenceMatrix v (k + 1) M := by
  have hcard_pi : Fintype.card (∀ p : v.primeFactors, PrimePowerField v p) = v := by
    rw [Fintype.card_congr (RingOfPrimePowers.equivPi v).symm.toEquiv,
      card_ringOfPrimePowers (by omega)]
  have hle : ∀ p : v.primeFactors, k + 1 ≤ Fintype.card (PrimePowerField v p) := by
    intro p
    rw [card_primePowerField p]
    exact le_primePower_of_modEq hmod p.2
  obtain ⟨M, hM⟩ := ingredient_iii_piFiniteField_dm hcard_pi hle
  let e := (RingOfPrimePowers.equivPi v).symm.toAddEquiv
  let M' : Matrix (Fin (k + 1)) (Fin v) (RingOfPrimePowers v) := Matrix.of fun r j ↦ e (M r j)
  refine ⟨M', isRowDifferenceMatrix_iff_bijective.mpr ⟨card_ringOfPrimePowers (by omega), ?_⟩⟩
  intro r₁ r₂ hr
  have heq : (fun j : Fin v ↦ M' r₁ j - M' r₂ j) = fun j ↦ e (M r₁ j - M r₂ j) := by
    ext j
    simp [M', map_sub]
  rw [heq]
  exact e.bijective.comp (hM.bijective_sub hr)

end Result1Ingredients

section Result1

/-- **Strengthened Result 1**: for any finite additive group `G` (even non-abelian) of order
`k + 1` and any integer `v > 1` whose maximal prime-power divisors are all congruent to `1` modulo
`k`, there exists a `(v * (k + 1), k, k - 1)`-DDF in `G × RingOfPrimePowers v`. -/
theorem result1_strengthened {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k : ℕ} (hG : Fintype.card G = k + 1) (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k]) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (G × RingOfPrimePowers v)),
      IsDisjointDifferenceFamily (v * (k + 1)) k (k - 1) F := by
  have hA : ∃ (ι₁ : Type) (_ : Fintype ι₁) (A : ι₁ → Finset G),
      IsDisjointDifferenceFamily (k + 1) k (k - 1) A :=
    ⟨Unit, inferInstance, _, isDisjointDifferenceFamily_erase_zero hG⟩
  have hB := furino_ringOfPrimePowers_ddf hv hmod
  have hM := ingredient_iii_ringOfPrimePowers_dm hv hmod
  obtain ⟨ι, hfin, F, hF⟩ := exists_composition_ddf hA hB hM
  rw [mul_comm (k + 1) v] at hF
  exact ⟨ι, hfin, F, hF⟩

section
universe u₁ u₂

/-- **Strengthened Result 1** for a finite product of finite fields `∀ i, F i` with `|F i| ≡ 1`
modulo `k`. -/
theorem result1_piFiniteField {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι₀ : Type u₁} [Fintype ι₀] [DecidableEq ι₀] [Nonempty ι₀] {F : ι₀ → Type u₂}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {k : ℕ} (hk : 0 < k)
    (hG : Fintype.card G = k + 1) (hmod : ∀ i : ι₀, Fintype.card (F i) ≡ 1 [MOD k]) :
    ∃ (ι : Type (max u₁ u₂)) (_ : Fintype ι) (D : ι → Finset (G × (∀ i, F i))),
      IsDisjointDifferenceFamily (Fintype.card (∀ i, F i) * (k + 1)) k (k - 1) D := by
  have hA : ∃ (ι₁ : Type) (_ : Fintype ι₁) (A : ι₁ → Finset G),
      IsDisjointDifferenceFamily (k + 1) k (k - 1) A :=
    ⟨Unit, inferInstance, _, isDisjointDifferenceFamily_erase_zero hG⟩
  have hB := furino_piFiniteField_ddf (F := F) hk hmod
  have hle : ∀ i : ι₀, k + 1 ≤ Fintype.card (F i) := by
    intro i
    have hcard_i : 2 ≤ Fintype.card (F i) := Fintype.one_lt_card
    by_cases hk1 : k = 1
    · omega
    · have hkdvd : k ∣ Fintype.card (F i) - 1 :=
        (Nat.modEq_iff_dvd' (by omega)).mp (hmod i).symm
      have hkle : k ≤ Fintype.card (F i) - 1 := Nat.le_of_dvd (by omega) hkdvd
      omega
  have hM := ingredient_iii_piFiniteField_dm (F := F) rfl hle
  obtain ⟨ι, hfin, D, hD⟩ := exists_composition_ddf hA hB hM
  rw [mul_comm (k + 1) _] at hD
  exact ⟨ι, hfin, D, hD⟩

end

/-- **Result 1** (statement of `[AMC]`): if `v > 1` is a product of prime powers all congruent to
`1` modulo `k * (k + 1)`, then there exists a `(v * (k + 1), k, k - 1)`-DDF in
`ZMod (k + 1) × RingOfPrimePowers v`. -/
theorem result1_paper {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k * (k + 1)]) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (ZMod (k + 1) × RingOfPrimePowers v)),
      IsDisjointDifferenceFamily (v * (k + 1)) k (k - 1) F :=
  result1_strengthened (ZMod.card (k + 1)) hv fun p hp ↦ (hmod p hp).of_mul_right (k + 1)

end Result1

end Papers.arxiv_2103_00646
