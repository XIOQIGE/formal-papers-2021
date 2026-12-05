module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09468.Witnesses
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Counterexamples for Proof-Step Discrepancies in `arXiv:2106.09468v1`

This module provides compiling Lean 4 counterexamples on genuine carriers satisfying all standing
hypotheses of Lemma 4.1 (`main.tex:341-363`) and Theorem 5.2 (`main.tex:502-530`) in
`arXiv:2106.09468v1`, illustrating the three proof-step discrepancies documented in
`README.md#formalization-notes` and repaired in `Papers/arxiv_2106_09468/CompleteEquipartite.lean`
and `Papers/arxiv_2106_09468/Subfactorizations.lean`:

1. **Missing identity in centralizer decomposition (`main.tex:353`)**: in `G = Multiplicative ℤ`
   with `x = Multiplicative.ofAdd 1 ∈ U = (involutionSet G ∪ {1})ᶜ`, the identity `1` belongs to
   `Subgroup.centralizer {x}` yet lies in neither `J = C_G(x) ∩ involutionSet G` nor `C_G(x) ∩ U`,
   refuting `C_G(x) = J ∪ (C_G(x) ∩ U)` (`counterexample_centralizer_union_missing_one`).
2. **Swapped factor orders (`main.tex:512-513`)**: for `m' = 2, n' = 1, m = 2, n = ℵ₀` (satisfying
   `ℵ₀ ≤ m * n`, `CardinalDivides m' m`, and `CardinalDivides n' n`), choosing `|G₁| = n / n' = ℵ₀`
   and `|L₁| = m / m' = 1` (`L₁ = Multiplicative (ZMod 1)`) with `L = L₁ × K` and
   `G = G₁ × L₁ × H` yields `#L = 1 ≠ n` and `#(G ⧸ L) = ℵ₀ ≠ m`, so `mulCayley (L : Set G)ᶜ` is
   isomorphic to `K_{ℵ₀}[1]` rather than `K_2[ℵ₀]` (`counterexample_swapped_factor_orders_not_iso`).
3. **Subset claim in Case 2 (`main.tex:523-525`)**: for `m' = 2, n' = ℵ₀, m = 2, n = ℵ₀` with
   `H = DihedralGroup 0` and `K = dihedralRotSubgroup` (so `#H = ℵ₀`, `#K = ℵ₀`, `#(H ⧸ K) = 2`),
   taking `G₁ = Multiplicative (ZMod 1)` (`#G₁ = m / m' = 1`) and
   `L₁ = Multiplicative (ℕ →₀ ZMod 2)` (`#L₁ = n / n' = ℵ₀`, an elementary abelian `2`-group)
   makes the non-involution set `U` of `G₁ × L₁` empty while the non-involution set `U_H` of `H`
   is nonempty (`r 1 ∈ U_H ∩ K`); however, for any nontrivial `l₁ ∈ L₁`, the element
   `((1, l₁), r 1)` lies in `((G₁ × L₁) \ {1}) × U_H` yet belongs to `L`
   (`counterexample_product_nonInvolutions_not_disjoint_L`).

## Main declarations

* `counterexample_centralizer_union_missing_one`: disproves `C_G(x) = J ∪ (C_G(x) ∩ U)` on
  `Multiplicative ℤ` (`main.tex:353`).
* `counterexampleOneSubgroup`, `counterexample_swapped_factor_orders_not_iso`: disproves
  `Cay[G : G \ L] ≃g K_m[n]` under the swapped assignment `|G₁| = n / n'`, `|L₁| = m / m'` of
  `main.tex:512`.
* `counterexample_product_nonInvolutions_not_disjoint_L`: disproves
  `((G₁ × L₁) \ {1}) × U_H ⊆ G \ (H ∪ L)` when `G₁` is trivial and `U_H ∩ K ≠ ∅`
  (`main.tex:523-525`).

## Source correspondence

Corresponds to `main.tex` line 353 and lines 512–525
(`arXiv:2106.09468v1`).

## Formalization notes

Documents the three proof-level discrepancies in Lemma 4.1 (`main.tex:353`) and Theorem 5.2
(`main.tex:512-525`); all theorem and lemma statements hold as written and are proved in full
generality in `CompleteEquipartite.lean` and `Subfactorizations.lean`.
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

/-- In the infinite group `G = Multiplicative ℤ` with `x = Multiplicative.ofAdd 1` belonging to
`U = (involutionSet G ∪ {1})ᶜ`, the identity element `1` belongs to `Subgroup.centralizer {x}`
yet lies outside `(C ∩ involutionSet G) ∪ (C ∩ U)`, so `(C : Set G) ≠ J ∪ (C ∩ U)`. -/
theorem counterexample_centralizer_union_missing_one :
    let x : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    let U : Set (Multiplicative ℤ) :=
      (involutionSet (Multiplicative ℤ) ∪ {(1 : Multiplicative ℤ)})ᶜ
    let C : Set (Multiplicative ℤ) := (Subgroup.centralizer {x} : Set (Multiplicative ℤ))
    x ∈ U ∧
    C ≠ (C ∩ involutionSet (Multiplicative ℤ)) ∪ (C ∩ U) := by
  intro x U C
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro (hinv | h1)
    · have hsq := (mem_involutionSet_iff.mp hinv).2
      have hadd : Multiplicative.toAdd (x * x) = Multiplicative.toAdd (1 : Multiplicative ℤ) :=
        congrArg Multiplicative.toAdd hsq
      change (1 : ℤ) + 1 = 0 at hadd
      omega
    · rw [Set.mem_singleton_iff] at h1
      have hadd : Multiplicative.toAdd x = Multiplicative.toAdd (1 : Multiplicative ℤ) :=
        congrArg Multiplicative.toAdd h1
      change (1 : ℤ) = 0 at hadd
      omega
  · have h1C : (1 : Multiplicative ℤ) ∈ C := (Subgroup.centralizer {x}).one_mem
    rw [heq] at h1C
    rcases h1C with ⟨-, hinv⟩ | ⟨-, hU⟩
    · exact one_notMem_involutionSet hinv
    · exact hU (Or.inr (Set.mem_singleton 1))

/-- The subgroup `L = {1} × Multiplicative (ZMod 1) × {1}` inside
`(Multiplicative ℤ × Multiplicative (ZMod 1)) × Multiplicative (ZMod 2)` arising when
`|G₁| = n / n' = ℵ₀` and `|L₁| = m / m' = 1` for `m' = 2, n' = 1, m = 2, n = ℵ₀`. -/
def counterexampleOneSubgroup :
    Subgroup ((Multiplicative ℤ × Multiplicative (ZMod 1)) × Multiplicative (ZMod 2)) where
  carrier := {p | p.1.1 = 1 ∧ p.2 = 1}
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- For `m' = 2`, `n' = 1`, `m = 2`, `n = ℵ₀`, `H = Multiplicative (ZMod 2)` with `K = ⊥`, all
cardinal divisibility and infinity hypotheses hold (`m * n` is infinite, `CardinalDivides m' m`,
and `CardinalDivides n' n`), while setting `#G₁ = cardinalQuot n n' = ℵ₀` (`G₁ = Multiplicative ℤ`)
and `#L₁ = cardinalQuot m m' = 1` (`L₁ = Multiplicative (ZMod 1)`) makes
`counterexampleOneSubgroup` trivial, so its complement Cayley graph is not isomorphic to
`completeEquipartiteGraphCard 2 ℵ₀`. -/
theorem counterexample_swapped_factor_orders_not_iso :
    Cardinal.aleph0 ≤ (2 : Cardinal.{0}) * Cardinal.aleph0 ∧
    CardinalDivides 2 2 ∧
    CardinalDivides 1 Cardinal.aleph0 ∧
    cardinalQuot Cardinal.aleph0 1 = Cardinal.aleph0 ∧
    cardinalQuot 2 2 = 1 ∧
    IsEmpty
      (Iso.{0, 0}
        (mulCayley
          (counterexampleOneSubgroup :
            Set ((Multiplicative ℤ × Multiplicative (ZMod 1)) × Multiplicative (ZMod 2)))ᶜ)
        (completeEquipartiteGraphCard 2 Cardinal.aleph0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cardinal.mul_eq_max_of_aleph0_le_right (by norm_num) (le_refl _),
      max_eq_right (by norm_num : (2 : Cardinal.{0}) < Cardinal.aleph0).le]
  · exact Or.inr ⟨by norm_num, dvd_refl 2⟩
  · exact Or.inl ⟨le_refl _, Cardinal.one_le_aleph0⟩
  · exact cardinalQuot_of_aleph0_le (le_refl _)
  · rw [cardinalQuot_of_lt_aleph0 (by norm_num)]
    simp
  · refine ⟨fun iso ↦ ?_⟩
    obtain ⟨H_ext, hH_carr, hH_card, -⟩ :=
      exists_subgroup_of_completeEquipartite_iso_mulCayley
        (isConnectionSet_subgroup_compl counterexampleOneSubgroup) iso.symm
    have hHL :
        (H_ext : Set ((Multiplicative ℤ × Multiplicative (ZMod 1)) × Multiplicative (ZMod 2))) =
          (counterexampleOneSubgroup :
            Set ((Multiplicative ℤ × Multiplicative (ZMod 1)) × Multiplicative (ZMod 2))) := by
      rw [hH_carr, compl_compl]
    have hsub : Subsingleton counterexampleOneSubgroup := by
      refine ⟨fun ⟨⟨⟨g₁, l₁⟩, h₁⟩, hg₁, hh₁⟩ ⟨⟨⟨g₂, l₂⟩, h₂⟩, hg₂, hh₂⟩ ↦ ?_⟩
      apply Subtype.ext
      dsimp at hg₁ hh₁ hg₂ hh₂
      subst hg₁ hh₁ hg₂ hh₂
      have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
      subst hl
      rfl
    have hL_le1 : #counterexampleOneSubgroup ≤ 1 :=
      Cardinal.le_one_iff_subsingleton.mpr hsub
    have hcard_eq : #H_ext = #counterexampleOneSubgroup := by
      have heq_sub : H_ext = counterexampleOneSubgroup := SetLike.ext' hHL
      rw [heq_sub]
    rw [hH_card] at hcard_eq
    have haleph_le1 : Cardinal.aleph0 ≤ 1 := hcard_eq ▸ hL_le1
    exact Cardinal.one_lt_aleph0.not_ge haleph_le1

/-- For `G₁ = Multiplicative (ZMod 1)`, `L₁ = Multiplicative (ℕ →₀ ZMod 2)`, `H = DihedralGroup 0`,
and `K = dihedralRotSubgroup`, the product `G₁ × L₁` has no non-identity non-involutions, whereas
`U_H = (involutionSet H ∪ {1})ᶜ` is nonempty (`DihedralGroup.r 1 ∈ U_H`), and the set
`{p : (G₁ × L₁) × H | p.1 ≠ 1 ∧ p.2 ∈ U_H}` is not disjoint from `L = {1} × L₁ × K`. -/
theorem counterexample_product_nonInvolutions_not_disjoint_L :
    (involutionSet (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) ∪
        {(1 : Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2))})ᶜ = ∅ ∧
    ((involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ).Nonempty ∧
    ¬ ({p : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 |
          p.1 ≠ 1 ∧ p.2 ∈ (involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ} ⊆
        ({p : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 |
            p.1 = 1} ∪
          {p : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 |
            p.1.1 = 1 ∧ p.2 ∈ dihedralRotSubgroup})ᶜ) := by
  have hr1_UH :
      DihedralGroup.r 1 ∈ (involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ := by
    rintro (hinv | h1)
    · rw [involutionSet_def, Set.mem_ofPred_eq, DihedralGroup.orderOf_r_one] at hinv
      omega
    · rw [Set.mem_singleton_iff, DihedralGroup.one_def] at h1
      injection h1 with h0
      change (1 : ℤ) = 0 at h0
      omega
  refine ⟨?_, ⟨DihedralGroup.r 1, hr1_UH⟩, ?_⟩
  · ext ⟨g₁, l₁⟩
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_compl_iff, Set.mem_union,
      Set.mem_singleton_iff, not_not]
    by_cases hl : l₁ = 1
    · right
      exact Prod.ext (Subsingleton.elim g₁ 1) hl
    · left
      rw [mem_involutionSet_iff]
      refine ⟨fun h1 ↦ hl (congrArg Prod.snd h1), Prod.ext (Subsingleton.elim _ _) ?_⟩
      change l₁ * l₁ = 1
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd l₁ + Multiplicative.toAdd l₁ = 0
      ext n
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact match Multiplicative.toAdd l₁ n with
        | 0 => rfl
        | 1 => rfl
  · intro hsub
    let l₀ : Multiplicative (ℕ →₀ ZMod 2) :=
      Multiplicative.ofAdd (Finsupp.single 0 (1 : ZMod 2))
    have hl₀_ne : l₀ ≠ 1 := by
      intro heq
      have h0 : (Multiplicative.toAdd l₀) 0 = 0 := by
        rw [heq]
        rfl
      have h1 : (Multiplicative.toAdd l₀) 0 = 1 := by simp [l₀]
      rw [h1] at h0
      exact one_ne_zero h0
    let p : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 :=
      (((1 : Multiplicative (ZMod 1)), l₀), DihedralGroup.r 1)
    have hp_lhs :
        p ∈ {q : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 |
          q.1 ≠ 1 ∧ q.2 ∈ (involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ} :=
      ⟨fun h1 ↦ hl₀_ne (congrArg Prod.snd h1), hr1_UH⟩
    have hp_L :
        p ∈ {q : (Multiplicative (ZMod 1) × Multiplicative (ℕ →₀ ZMod 2)) × DihedralGroup 0 |
          q.1.1 = 1 ∧ q.2 ∈ dihedralRotSubgroup} :=
      ⟨rfl, mem_dihedralRotSubgroup_iff.mpr ⟨1, rfl⟩⟩
    exact hsub hp_lhs (Or.inr hp_L)

end Papers.arxiv_2106_09468
