module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2112_13766.CosetLike
public import Papers.arxiv_2112_13766.ExamplesSubspacePartition
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partition Lattices $\Pi_2, \Pi_3, \Pi_4$ vs. Coset Lattices and Coset Embeddings

This module formalizes the opening remarks and Question 1 of Section 7 ("Questions") of Besfort
Shala, *"The Probabilistic Zeta Function of a Finite Lattice"* (Rocky Mountain J. Math. 54 (5),
1511–1526, 2024; `arXiv:2112.13766`):

* explicit order isomorphisms $\Pi_2 \simeq_o \mathscr C(\{1\})$
  (`finpartition_two_orderIso_cosetLattice_punit`) and
  $\Pi_3 \simeq_o \mathscr C(\mathbb Z / 3 \mathbb Z)$
  (`finpartition_three_orderIso_cosetLattice_zmod3`);
* cardinality computation $|\Pi_4| = 15$ (`card_finpartition_four`) and Sylow classification
  showing $|\mathscr C(G)| \in \{13, 19\}$ for every group $G$ of order $6$
  (`card_cosetLattice_of_card_eq_six`), with explicit witnesses $|\mathscr C(\mathbb Z/6)| = 13$
  (`card_cosetLattice_zmod_six`) and $|\mathscr C(S_3)| = 19$
  (`card_cosetLattice_perm_fin_three`), proving $\Pi_4 \not\simeq_o \mathscr C(G)$ for all
  finite groups $G$ (`not_orderIso_finpartition_four_cosetLattice`);
* formal statement of the open coset-embedding question (`CosetEmbeddingQuestion`).

## Main declarations

- `finpartition_two_orderIso_cosetLattice_punit`,
  `finpartition_three_orderIso_cosetLattice_zmod3`
- `card_finpartition_four`, `card_cosetLattice_of_card_eq_six`, `card_cosetLattice_zmod_six`,
  `card_cosetLattice_perm_fin_three`, `not_orderIso_finpartition_four_cosetLattice`
- `CosetEmbeddingQuestion`, `cosetEmbeddingQuestion_def`

## Source correspondence

- `paper.tex`, Section 7 (`lines 349–355`):
  - Partition/coset remarks (`paper.tex:351`): `finpartition_two_orderIso_cosetLattice_punit`,
    `finpartition_three_orderIso_cosetLattice_zmod3`, `card_finpartition_four`,
    `card_cosetLattice_of_card_eq_six`, `card_cosetLattice_zmod_six`,
    `card_cosetLattice_perm_fin_three`, `not_orderIso_finpartition_four_cosetLattice`
  - Question 1 (`paper.tex:353–355`): `CosetEmbeddingQuestion`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped Papers.arxiv_2112_13766

public section

/-! ### Partition Lattices $\Pi_2, \Pi_3, \Pi_4$ vs. Coset Lattices (`paper.tex:351–355`) -/

section PartitionVsCoset

private lemma finpartition_fin_top_ne_bot {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin n))) ≠ ⊥ := by
  have hlt : (⊥ : Finpartition (Finset.univ : Finset (Fin n))) < ⊤ :=
    Finpartition.lt_top_iff_two_le_card_parts.mpr (by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]; exact hn)
  exact hlt.ne'

private lemma finpartition_two_eq_bot_or_top
    (P : Finpartition (Finset.univ : Finset (Fin 2))) : P = ⊥ ∨ P = ⊤ := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have h1 : 1 ≤ #P.parts := (P.parts_nonempty hne.ne_empty).card_pos
  have h2 : #P.parts ≤ 2 := by simpa using P.card_parts_le_card
  rcases (by omega : #P.parts = 1 ∨ #P.parts = 2) with hcard1 | hcard2
  · exact Or.inr ((Finpartition.card_parts_eq_one_iff hne.ne_empty).mp hcard1)
  · left
    by_contra hbot
    have hlt : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) < P := bot_lt_iff_ne_bot.mpr hbot
    have hlt_c := Finpartition.card_parts_lt_of_lt hlt
    rw [Finpartition.card_bot] at hlt_c
    simp at hlt_c
    omega

private lemma cosetLattice_punit_eq_bot_or_top (C : AffineMulCoset PUnit.{1}) :
    C = ⊥ ∨ C = ⊤ := by
  by_cases h : (PUnit.unit : PUnit.{1}) ∈ C
  · right; ext x; cases x; simp [h]
  · left; ext x; cases x; simp [h]

/-- Order isomorphism `Π_2 ≃o 𝒞({1})` between the partition lattice on two elements and the
coset lattice of the trivial group `PUnit` (Section 7, `paper.tex:351`). -/
noncomputable def finpartition_two_orderIso_cosetLattice_punit :
    Finpartition (Finset.univ : Finset (Fin 2)) ≃o AffineMulCoset PUnit.{1} where
  toFun P := if P = ⊥ then ⊥ else ⊤
  invFun C := if C = ⊥ then ⊥ else ⊤
  left_inv P := by
    rcases finpartition_two_eq_bot_or_top P with rfl | rfl
    · simp
    · simp [finpartition_fin_top_ne_bot (n := 2) le_rfl]
  right_inv C := by
    rcases cosetLattice_punit_eq_bot_or_top C with rfl | rfl
    · simp
    · simp [finpartition_fin_top_ne_bot (n := 2) le_rfl]
  map_rel_iff' := by
    intro P Q
    have hne := finpartition_fin_top_ne_bot (n := 2) le_rfl
    rcases finpartition_two_eq_bot_or_top P with rfl | rfl <;>
      rcases finpartition_two_eq_bot_or_top Q with rfl | rfl <;>
      simp [hne]

private noncomputable def p3At : Fin 5 → Finpartition (Finset.univ : Finset (Fin 3))
  | 0 => ⊥
  | 1 => Finpartition.pairPartition Finset.univ 0 1 (Finset.subset_univ _)
  | 2 => Finpartition.pairPartition Finset.univ 0 2 (Finset.subset_univ _)
  | 3 => Finpartition.pairPartition Finset.univ 1 2 (Finset.subset_univ _)
  | 4 => ⊤

private lemma p3At_isAtom (i : Fin 5) (hi1 : i = 1 ∨ i = 2 ∨ i = 3) : IsAtom (p3At i) := by
  rcases hi1 with rfl | rfl | rfl
  · exact (isAtom_finpartition_iff _).mpr ⟨0, 1, by decide, rfl⟩
  · exact (isAtom_finpartition_iff _).mpr ⟨0, 2, by decide, rfl⟩
  · exact (isAtom_finpartition_iff _).mpr ⟨1, 2, by decide, rfl⟩

private lemma p3At_pair_card {a b : Fin 3} (hab : a ≠ b) :
    #(Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) a b (Finset.subset_univ _)).parts =
      2 := by
  have hdec := Finpartition.card_parts_sup_pairPartition_add_one
    (P := (⊥ : Finpartition (Finset.univ : Finset (Fin 3)))) (Finset.subset_univ {a, b})
    (Finpartition.not_sameBlock_bot_of_ne hab)
  rw [bot_sup_eq, Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] at hdec
  omega

private lemma p3At_surj (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    ∃ i : Fin 5, p3At i = P := by
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have h1 : 1 ≤ #P.parts := (P.parts_nonempty hne.ne_empty).card_pos
  have h3 : #P.parts ≤ 3 := by simpa using P.card_parts_le_card
  rcases (by omega : #P.parts = 1 ∨ #P.parts = 2 ∨ #P.parts = 3) with hc1 | hc2 | hc3
  · exact ⟨4, ((Finpartition.card_parts_eq_one_iff hne.ne_empty).mp hc1).symm⟩
  · have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ by rw [hbot, Finpartition.card_bot] at hc2; simp at hc2
    obtain ⟨a, b, hab, rfl⟩ := (isAtom_finpartition_iff P).mp (by
      have hnot : ¬ ∀ B ∈ P.parts, #B = 1 := fun hall ↦
        hP_ne_bot (Finpartition.eq_bot_iff_forall_card_eq_one.mpr hall)
      push Not at hnot
      obtain ⟨B, hBP, hB_ne1⟩ := hnot
      have hB_pos : 0 < #B := (P.nonempty_of_mem_parts hBP).card_pos
      obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
      let Q := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) x y (Finset.subset_univ _)
      have hQP : Q = P := by
        refine le_antisymm (Finpartition.pairPartition_le_iff.mpr
          ((P.sameBlock_iff x y).mpr ⟨B, hBP, hxB, hyB⟩)) ?_
        by_contra hnot_le
        have hlt_c := Finpartition.card_parts_lt_of_lt
          (lt_of_le_of_ne (Finpartition.pairPartition_le_iff.mpr
            ((P.sameBlock_iff x y).mpr ⟨B, hBP, hxB, hyB⟩)) fun h ↦ hnot_le h.symm.le)
        rw [p3At_pair_card hxy] at hlt_c
        omega
      rw [← hQP]
      exact (isAtom_finpartition_iff Q).mpr ⟨x, y, hxy, rfl⟩)
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, (pairPartition_eq_pairPartition_iff (Finset.subset_univ _) (Finset.subset_univ _)
        (by decide : (0 : Fin 3) ≠ 1)).mpr (by decide)⟩
    · exact (hab rfl).elim
    · exact ⟨3, rfl⟩
    · exact ⟨2, (pairPartition_eq_pairPartition_iff (Finset.subset_univ _) (Finset.subset_univ _)
        (by decide : (0 : Fin 3) ≠ 2)).mpr (by decide)⟩
    · exact ⟨3, (pairPartition_eq_pairPartition_iff (Finset.subset_univ _) (Finset.subset_univ _)
        (by decide : (1 : Fin 3) ≠ 2)).mpr (by decide)⟩
    · exact (hab rfl).elim
  · refine ⟨0, le_antisymm bot_le ?_⟩
    by_contra hnot
    have hlt_c := Finpartition.card_parts_lt_of_lt (bot_lt_iff_ne_bot.mpr fun h ↦ hnot h.le)
    rw [Finpartition.card_bot] at hlt_c
    simp at hlt_c
    omega

private lemma p3At_le_iff (i j : Fin 5) : p3At i ≤ p3At j ↔ i = 0 ∨ j = 4 ∨ i = j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne_top : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → p3At k ≠ ⊤ := by
      intro k hk heq
      have h2 : #(p3At k).parts = 2 := by
        rcases hk with rfl | rfl | rfl
        · exact p3At_pair_card (by decide)
        · exact p3At_pair_card (by decide)
        · exact p3At_pair_card (by decide)
      rw [heq, Finpartition.parts_top (Finset.univ_nonempty (α := Fin 3)).ne_empty,
        Finset.card_singleton] at h2
      omega
    have hatom_not_le (a b : Fin 5) (ha : a = 1 ∨ a = 2 ∨ a = 3)
        (hb : b = 1 ∨ b = 2 ∨ b = 3) (hne : a ≠ b) : ¬ p3At a ≤ p3At b := fun hle ↦ by
      have heq := ((p3At_isAtom b hb).le_iff.mp hle).resolve_left (p3At_isAtom a ha).1
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact (hne rfl).elim
        | (dsimp [p3At] at heq
           rw [pairPartition_eq_pairPartition_iff (Finset.subset_univ _)
             (Finset.subset_univ _) (by decide)] at heq
           revert heq; decide)
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd (le_bot_iff.mp h) (p3At_isAtom 1 (Or.inl rfl)).1
      | exact absurd (le_bot_iff.mp h) (p3At_isAtom 2 (Or.inr (Or.inl rfl))).1
      | exact absurd (le_bot_iff.mp h) (p3At_isAtom 3 (Or.inr (Or.inr rfl))).1
      | exact absurd (le_bot_iff.mp h) (finpartition_fin_top_ne_bot (n := 3) (by decide))
      | exact absurd (top_le_iff.mp h) (hne_top 1 (Or.inl rfl))
      | exact absurd (top_le_iff.mp h) (hne_top 2 (Or.inr (Or.inl rfl)))
      | exact absurd (top_le_iff.mp h) (hne_top 3 (Or.inr (Or.inr rfl)))
      | exact absurd h (hatom_not_le _ _ (by decide) (by decide) (by decide))
  · rintro (rfl | rfl | rfl)
    · exact bot_le
    · exact le_top
    · exact le_rfl

private noncomputable def c3At : Fin 5 → AffineMulCoset (Multiplicative (ZMod 3))
  | 0 => ⊥
  | 1 => singletonCoset (.ofAdd 0)
  | 2 => singletonCoset (.ofAdd 1)
  | 3 => singletonCoset (.ofAdd 2)
  | 4 => ⊤

private def c3MemB : Fin 5 → ZMod 3 → Bool
  | 0, _ => false
  | 1, k => decide (k = 0)
  | 2, k => decide (k = 1)
  | 3, k => decide (k = 2)
  | 4, _ => true

private lemma mem_c3At_iff (i : Fin 5) (k : ZMod 3) :
    Multiplicative.ofAdd k ∈ c3At i ↔ c3MemB i k = true := by
  fin_cases i <;> simp [c3At, c3MemB]

private lemma c3At_surj (C : AffineMulCoset (Multiplicative (ZMod 3))) :
    ∃ i : Fin 5, c3At i = C := by
  rcases eq_bot_or_exists_ofLeftCoset C with rfl | ⟨g, H, rfl⟩
  · exact ⟨0, rfl⟩
  · have hdvd : Nat.card ↥H ∣ 3 := by
      have hcard := H.card_subgroup_dvd_card
      rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod 3)),
        Fintype.card_multiplicative, ZMod.card] at hcard
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with hc1 | hc3
    · rw [Subgroup.eq_bot_of_card_eq H hc1]
      obtain ⟨a, ha⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = g := ⟨Multiplicative.toAdd g, rfl⟩
      rw [← ha]
      fin_cases a
      · exact ⟨1, by dsimp [c3At]; rw [singletonCoset_def]; rfl⟩
      · exact ⟨2, by dsimp [c3At]; rw [singletonCoset_def]; rfl⟩
      · exact ⟨3, by dsimp [c3At]; rw [singletonCoset_def]; rfl⟩
    · rw [Subgroup.eq_top_of_card_eq H (by
        rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod 3)),
          Fintype.card_multiplicative, ZMod.card]; exact hc3),
        ofLeftCoset_top]
      exact ⟨4, rfl⟩

private lemma c3At_le_iff (i j : Fin 5) : c3At i ≤ c3At j ↔ i = 0 ∨ j = 4 ∨ i = j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdec : ∀ a b : Fin 5,
        (∀ k : ZMod 3, c3MemB a k = true → c3MemB b k = true) → a = 0 ∨ b = 4 ∨ a = b := by
      decide
    exact hdec i j fun k hk ↦ (mem_c3At_iff j k).mp (h ((mem_c3At_iff i k).mpr hk))
  · rintro (rfl | rfl | rfl)
    · exact bot_le
    · exact le_top
    · exact le_rfl

/-- Order isomorphism `Π_3 ≃o 𝒞(ℤ / 3ℤ)` between the partition lattice on three elements and the
coset lattice of the cyclic group of order 3 (Section 7, `paper.tex:351`). -/
noncomputable def finpartition_three_orderIso_cosetLattice_zmod3 :
    Finpartition (Finset.univ : Finset (Fin 3)) ≃o AffineMulCoset (Multiplicative (ZMod 3)) := by
  have hp_inj : Function.Injective p3At := fun a b hab ↦ by
    have h1 := (p3At_le_iff a b).mp hab.le
    have h2 := (p3At_le_iff b a).mp hab.ge
    omega
  have hc_inj : Function.Injective c3At := fun a b hab ↦ by
    have h1 := (c3At_le_iff a b).mp hab.le
    have h2 := (c3At_le_iff b a).mp hab.ge
    omega
  let eP := Equiv.ofBijective p3At ⟨hp_inj, fun P ↦ p3At_surj P⟩
  let eC := Equiv.ofBijective c3At ⟨hc_inj, fun C ↦ c3At_surj C⟩
  exact
    { toEquiv := eP.symm.trans eC
      map_rel_iff' := fun {P Q} ↦ by
        obtain ⟨i, rfl⟩ := p3At_surj P
        obtain ⟨j, rfl⟩ := p3At_surj Q
        change c3At (eP.symm (p3At i)) ≤ c3At (eP.symm (p3At j)) ↔ p3At i ≤ p3At j
        rw [show eP.symm (p3At i) = i from eP.symm_apply_apply i,
          show eP.symm (p3At j) = j from eP.symm_apply_apply j, c3At_le_iff, p3At_le_iff] }

private abbrev P4Tuple : Type := Fin 2 × Fin 3 × Fin 4

private def p4Fn (t : P4Tuple) : Fin 4 → Fin 4 :=
  ![0, t.1.castLE (by decide), t.2.1.castLE (by decide), t.2.2]

private def p4IdemB (t : P4Tuple) : Bool :=
  decide (∀ i : Fin 4, p4Fn t (p4Fn t i) = p4Fn t i)

private noncomputable def p4MinRep
    (P : Finpartition (Finset.univ : Finset (Fin 4))) (i : Fin 4) : Fin 4 :=
  (P.part i).min' ⟨i, P.mem_part (Finset.mem_univ i)⟩

private lemma p4MinRep_zero (P : Finpartition (Finset.univ : Finset (Fin 4))) :
    p4MinRep P 0 = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ 0))))

private lemma p4MinRep_eq_iff (P : Finpartition (Finset.univ : Finset (Fin 4))) (i j : Fin 4) :
    p4MinRep P j = p4MinRep P i ↔ j ∈ P.part i := by
  refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
  · have hm : p4MinRep P i ∈ P.part j :=
      h ▸ Finset.min'_mem (P.part j) ⟨j, P.mem_part (Finset.mem_univ j)⟩
    have hpeq := P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i))
      (P.part_mem.mpr (Finset.mem_univ j)) (Finset.min'_mem _ _) hm
    exact hpeq ▸ P.mem_part (Finset.mem_univ j)
  · have hpeq := (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mp hj
    exact le_antisymm (Finset.min'_le _ _ (hpeq ▸ Finset.min'_mem _ _))
      (Finset.min'_le _ _ (hpeq.symm ▸ Finset.min'_mem _ _))

private lemma p4MinRep_le (P : Finpartition (Finset.univ : Finset (Fin 4))) (i : Fin 4) :
    p4MinRep P i ≤ i :=
  Finset.min'_le _ _ (P.mem_part (Finset.mem_univ i))

private lemma p4MinRep_idem (P : Finpartition (Finset.univ : Finset (Fin 4))) (i : Fin 4) :
    p4MinRep P (p4MinRep P i) = p4MinRep P i :=
  (p4MinRep_eq_iff P i (p4MinRep P i)).mpr (Finset.min'_mem _ _)

private lemma p4RGS_bij :
    Nonempty (Finpartition (Finset.univ : Finset (Fin 4)) ≃ {t : P4Tuple // p4IdemB t = true}) := by
  classical
  let toP4 : Finpartition (Finset.univ : Finset (Fin 4)) → P4Tuple := fun P ↦
    (⟨(p4MinRep P 1).1, Nat.lt_succ_of_le (p4MinRep_le P 1)⟩,
     ⟨(p4MinRep P 2).1, Nat.lt_succ_of_le (p4MinRep_le P 2)⟩,
     p4MinRep P 3)
  have hp4Fn_toP4 : ∀ P i, p4Fn (toP4 P) i = p4MinRep P i := by
    intro P i
    fin_cases i
    · exact (p4MinRep_zero P).symm
    all_goals exact Fin.ext rfl
  refine ⟨
    { toFun := fun P ↦ ⟨toP4 P, by
        rw [p4IdemB, decide_eq_true_eq]
        intro i
        rw [hp4Fn_toP4, hp4Fn_toP4, p4MinRep_idem]⟩
      invFun := fun t ↦ Finpartition.ker (p4Fn t.1)
      left_inv := fun P ↦ by
        refine Finpartition.ext_of_part fun i _ ↦ ?_
        rw [Finpartition.part_ker_eq_filter]
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp4Fn_toP4]
        rw [eq_comm, p4MinRep_eq_iff]
      right_inv := fun ⟨t, ht⟩ ↦ by
        rw [p4IdemB, decide_eq_true_eq] at ht
        have hle : ∀ i : Fin 4, p4Fn t i ≤ i := fun i ↦ by
          fin_cases i <;> simp [p4Fn, Fin.le_def] <;> omega
        have hmin (i : Fin 4) : p4MinRep (Finpartition.ker (p4Fn t)) i = p4Fn t i := by
          refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
          · rw [Finpartition.part_ker_eq_filter, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (ht i).symm⟩
          · rw [Finpartition.part_ker_eq_filter, Finset.mem_filter] at hj
            exact hj.2 ▸ hle j
        dsimp only [toP4]
        refine Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_))
        · simpa [p4Fn] using congrArg Fin.val (hmin 1)
        · simpa [p4Fn] using congrArg Fin.val (hmin 2)
        · simpa [p4Fn] using hmin 3 }⟩

/-- Cardinality of the partition lattice `Π_4` equals `15` (Bell number `B_4 = 15`,
Section 7, `paper.tex:351`). -/
theorem card_finpartition_four :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 4))) = 15 := by
  obtain ⟨e⟩ := p4RGS_bij
  rw [Fintype.card_congr e, Fintype.card_subtype]
  decide

private lemma factorization_six_two : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide), add_zero]

private lemma factorization_six_three : (6 : ℕ).factorization 3 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
    Nat.Prime.factorization_self Nat.prime_three, zero_add]

private lemma card_sylow_two_cases (G : Type*) [Group G] [Fintype G]
    (hG : Fintype.card G = 6) :
    Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have hP_card : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, hG, factorization_six_two, pow_one]
  have hP_idx : P.1.index = 3 := by
    have hmul := Subgroup.card_mul_index (P : Subgroup G)
    rw [hP_card, Nat.card_eq_fintype_card, hG] at hmul
    omega
  exact (Nat.dvd_prime Nat.prime_three).mp (hP_idx ▸ P.card_dvd_index)

private lemma card_sylow_three_eq_one (G : Type*) [Group G] [Fintype G]
    (hG : Fintype.card G = 6) : Nat.card (Sylow 3 G) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  have hP_card : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, hG, factorization_six_three, pow_one]
  have hP_idx : P.1.index = 2 := by
    have hmul := Subgroup.card_mul_index (P : Subgroup G)
    rw [hP_card, Nat.card_eq_fintype_card, hG] at hmul
    omega
  have hmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  rcases (Nat.dvd_prime Nat.prime_two).mp (hP_idx ▸ P.card_dvd_index) with h1 | h2
  · exact h1
  · exfalso; rw [h2] at hmod; revert hmod; decide

private lemma card_filter_subgroup_card_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hpow : p ^ (Nat.card G).factorization p = p) :
    #((Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = p)) =
      Nat.card (Sylow p G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij
    (fun H hH ↦ Sylow.ofCard H ((Finset.mem_filter.mp hH).2.trans hpow.symm))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ by simpa using congrArg (fun P : Sylow p G ↦ (P : Subgroup G)) heq)
    (fun P _ ↦ ⟨(P : Subgroup G), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [P.card_eq_multiplicity, hpow]⟩, Sylow.ext (by simp)⟩)

private lemma card_cosetLattice_of_card_eq_six_eq (G : Type*) [Group G] [Fintype G]
    (hG : Fintype.card G = 6) :
    Fintype.card (AffineMulCoset G) = 10 + 3 * Nat.card (Sylow 2 G) := by
  classical
  rw [card_cosetLattice_eq_one_add_sum_index]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmaps : ∀ H ∈ (Finset.univ : Finset (Subgroup G)),
      Nat.card ↥H ∈ ({1, 2, 3, 6} : Finset ℕ) := by
    intro H _
    have hdvd : Nat.card ↥H ∣ 6 := by
      have h := H.card_subgroup_dvd_card
      rwa [Nat.card_eq_fintype_card (α := G), hG] at h
    have hle : Nat.card ↥H ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card ↥H := Nat.card_pos
    interval_cases m : Nat.card ↥H
    · exact Finset.mem_insert_self 1 _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 _))
    · exfalso; obtain ⟨k, hk⟩ := hdvd; omega
    · exfalso; obtain ⟨k, hk⟩ := hdvd; omega
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self 6)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1_sum :
      ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 1),
        H.index = 6 := by
    have hfilt :
        (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 1) =
          {⊥} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Subgroup.card_eq_one
    rw [hfilt, Finset.sum_singleton, Subgroup.index_bot, Nat.card_eq_fintype_card, hG]
  have h6_sum :
      ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 6),
        H.index = 1 := by
    have hfilt :
        (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 6) =
          {⊤} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← hG, ← Nat.card_eq_fintype_card (α := G), Subgroup.card_eq_iff_eq_top]
    rw [hfilt, Finset.sum_singleton, Subgroup.index_top]
  have h3_sum :
      ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 3),
        H.index = 2 := by
    have hterm :
        ∀ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 3),
          H.index = 2 := fun H hH ↦ by
      have hmul := H.card_mul_index
      rw [(Finset.mem_filter.mp hH).2, Nat.card_eq_fintype_card (α := G), hG] at hmul; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_filter_subgroup_card_eq_prime (p := 3) (by
        rw [Nat.card_eq_fintype_card, hG, factorization_six_three, pow_one]),
      card_sylow_three_eq_one G hG, one_mul]
  have h2_sum :
      ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 2),
        H.index = 3 * Nat.card (Sylow 2 G) := by
    have hterm :
        ∀ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G ↦ Nat.card ↥H = 2),
          H.index = 3 := fun H hH ↦ by
      have hmul := H.card_mul_index
      rw [(Finset.mem_filter.mp hH).2, Nat.card_eq_fintype_card (α := G), hG] at hmul; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_filter_subgroup_card_eq_prime (p := 2) (by
        rw [Nat.card_eq_fintype_card, hG, factorization_six_two, pow_one]),
      mul_comm]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1_sum, h2_sum, h3_sum, h6_sum]
  omega

/-- Every finite group `G` of order `6` has coset lattice of cardinality `13` or `19`
(Section 7, `paper.tex:351`). -/
theorem card_cosetLattice_of_card_eq_six (G : Type*) [Group G] [Fintype G]
    (hG : Fintype.card G = 6) :
    Fintype.card (AffineMulCoset G) = 13 ∨ Fintype.card (AffineMulCoset G) = 19 := by
  rw [card_cosetLattice_of_card_eq_six_eq G hG]
  rcases card_sylow_two_cases G hG with h1 | h3
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The coset lattice `𝒞(ℤ / 6ℤ)` has `13` elements (Section 7, `paper.tex:351`). -/
theorem card_cosetLattice_zmod_six :
    Fintype.card (AffineMulCoset (Multiplicative (ZMod 6))) = 13 := by
  have hG : Fintype.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (Multiplicative (ZMod 6)) := Classical.arbitrary _
  let _ : Unique (Sylow 2 (Multiplicative (ZMod 6))) := P.unique_of_normal inferInstance
  rw [card_cosetLattice_of_card_eq_six_eq _ hG, Nat.card_unique]

/-- The coset lattice `𝒞(S_3)` has `19` elements (Section 7, `paper.tex:351`). -/
theorem card_cosetLattice_perm_fin_three :
    Fintype.card (AffineMulCoset (Equiv.Perm (Fin 3))) = 19 := by
  have hG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hs1_ord : orderOf s1 = 2 :=
    orderOf_eq_prime (by ext i; fin_cases i <;> decide) (by decide)
  have hs2_ord : orderOf s2 = 2 :=
    orderOf_eq_prime (by ext i; fin_cases i <;> decide) (by decide)
  let P1 : Sylow 2 (Equiv.Perm (Fin 3)) := Sylow.ofCard (Subgroup.zpowers s1) (by
    rw [Nat.card_zpowers, hs1_ord, Nat.card_eq_fintype_card, hG, factorization_six_two, pow_one])
  let P2 : Sylow 2 (Equiv.Perm (Fin 3)) := Sylow.ofCard (Subgroup.zpowers s2) (by
    rw [Nat.card_zpowers, hs2_ord, Nat.card_eq_fintype_card, hG, factorization_six_two, pow_one])
  have hne : P1 ≠ P2 := fun heq ↦ by
    have hs1_mem : s1 ∈ Subgroup.zpowers s2 := by
      have : s1 ∈ (P2 : Subgroup (Equiv.Perm (Fin 3))) := heq ▸ Subgroup.mem_zpowers s1
      exact this
    let fixOne : Subgroup (Equiv.Perm (Fin 3)) :=
      { carrier := {π | π 1 = 1}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb ↦ by change a (b 1) = 1; rw [hb, ha]
        inv_mem' := fun {a} ha ↦ by
          change a.symm 1 = 1; nth_rw 1 [← ha]; exact a.symm_apply_apply 1 }
    have h1 : s1 1 = 1 :=
      (Subgroup.zpowers_le.mpr (by decide : s2 1 = 1) : _ ≤ fixOne) hs1_mem
    revert h1; decide
  have hgt1 : 1 < Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) := by
    let _ : Fintype (Sylow 2 (Equiv.Perm (Fin 3))) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨P1, P2, hne⟩
  have h3 : Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) = 3 :=
    (card_sylow_two_cases _ hG).resolve_left (by omega)
  rw [card_cosetLattice_of_card_eq_six_eq _ hG, h3]

/-- The partition lattice `Π_4` is not order-isomorphic to the coset lattice `𝒞(G)` of any
finite group `G` (Section 7, `paper.tex:351`). -/
theorem not_orderIso_finpartition_four_cosetLattice (G : Type*) [Group G] [Finite G] :
    IsEmpty (Finpartition (Finset.univ : Finset (Fin 4)) ≃o AffineMulCoset G) := by
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun e ↦ ?_⟩
  have hJ_iso : #(joinIrreds (Finpartition (Finset.univ : Finset (Fin 4)))) =
      #(joinIrreds (AffineMulCoset G)) := by
    refine Finset.card_bij (fun P _ ↦ e P)
      (fun _ hP ↦ mem_joinIrreds.mpr (e.supIrred_iff.mpr (mem_joinIrreds.mp hP)))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun C hC ↦ ⟨e.symm C,
        mem_joinIrreds.mpr (e.symm.supIrred_iff.mpr (mem_joinIrreds.mp hC)),
        e.apply_symm_apply C⟩)
  rw [card_joinIrreds_finpartition 4, card_joinIrreds_cosetLattice G] at hJ_iso
  have hG : Fintype.card G = 6 := by rw [← hJ_iso]; decide
  have hcard : Fintype.card (AffineMulCoset G) = 15 := by
    rw [← card_finpartition_four]
    exact (Fintype.card_congr e.toEquiv).symm
  rcases card_cosetLattice_of_card_eq_six G hG with h13 | h19 <;> omega

/-- **Open Question 1** (Section 7, `paper.tex:353–355`): may every strongly coset-like finite
lattice `L` be embedded into the coset lattice `𝒞(G)` of some finite group `G` compatibly with
the ingredients of `P(L, s)` (namely, as a sublattice `S` containing `⊥`, and preserving
join-irreducibles whenever `L` is atomistic)? -/
@[expose]
def CosetEmbeddingQuestion : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L],
    StronglyCosetLike L →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (S : Sublattice (AffineMulCoset G)) (_ : (⊥ : AffineMulCoset G) ∈ S),
      Nonempty (L ≃o S) ∧
        (IsAtomistic L → ∀ (C : AffineMulCoset G) (hC : C ∈ S), SupIrred (⟨C, hC⟩ : S) → SupIrred C)

/-- Definitional unfolding of `CosetEmbeddingQuestion`. -/
theorem cosetEmbeddingQuestion_def :
    CosetEmbeddingQuestion =
      (∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L],
        StronglyCosetLike L →
        ∃ (G : Type) (_ : Group G) (_ : Fintype G)
          (S : Sublattice (AffineMulCoset G)) (_ : (⊥ : AffineMulCoset G) ∈ S),
          Nonempty (L ≃o S) ∧
            (IsAtomistic L → ∀ (C : AffineMulCoset G) (hC : C ∈ S),
              SupIrred (⟨C, hC⟩ : S) → SupIrred C)) := rfl

end PartitionVsCoset

end

end Papers.arxiv_2112_13766
