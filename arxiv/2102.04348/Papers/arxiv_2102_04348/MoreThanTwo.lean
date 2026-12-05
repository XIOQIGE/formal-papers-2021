module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04348.LocalRatio

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# More Than Two Matroids: 3-Matroid Domination Counterexample and `k`-Matroid Conjecture

This module formalizes Section `\ref{morethantwo}` of `arxiv.tex`:
the three symmetric 5-element matroids (`Papers.arxiv_2102_04348.badM`), the execution trace
of Algorithm `\ref{ssmlrk}` (`Papers.arxiv_2102_04348.runLocalRatio_badM_spec`), the failure of
3-matroid ordered domination on the generated stack
(`Papers.arxiv_2102_04348.proposition_3bad`, `\ref{3bad}`), the `{a, b}` remark
(`Papers.arxiv_2102_04348.proposition_3bad_remark`), and the open `k`-matroid local-ratio
approximation conjecture (`Papers.arxiv_2102_04348.KMatroidLocalRatioConjecture`, `\ref{conj}`)
together with its `k = 1, 2` proofs, `k = 0` boundary refutation, and `k ≥ 1` partition-matroid
tightness family.

## Main declarations

- `Papers.arxiv_2102_04348.badForbidden`, `Papers.arxiv_2102_04348.badRequired`,
  `Papers.arxiv_2102_04348.badIndep`, `Papers.arxiv_2102_04348.badM`,
  `Papers.arxiv_2102_04348.badM_ground`, `Papers.arxiv_2102_04348.badM_indep_iff`,
  `Papers.arxiv_2102_04348.badM_notMem_closure_empty`: three symmetric rank-`3` matroids on
  `Fin 5` (`{a, x, y, z, b}`).
- `Papers.arxiv_2102_04348.badWeights`, `Papers.arxiv_2102_04348.badStream`,
  `Papers.arxiv_2102_04348.runLocalRatio_badM_spec`,
  `Papers.arxiv_2102_04348.proposition_3bad`,
  `Papers.arxiv_2102_04348.proposition_3bad_arrival_order`,
  `Papers.arxiv_2102_04348.proposition_3bad_remark`:
  full trace of `\ref{ssmlrk}` for `1 ≤ α_thr < 4 / 3` and `y ≥ 2`, nonexistence of a dominating
  common-independent set under arbitrary or arrival-order tie-breakers, and the `{0, 4}` witness
  of gain `9`.
- `Papers.arxiv_2102_04348.KMatroidLocalRatioConjecture`,
  `Papers.arxiv_2102_04348.kMatroidLocalRatioConjecture_def`,
  `Papers.arxiv_2102_04348.FullKMatroidLocalRatioConjecture`,
  `Papers.arxiv_2102_04348.fullKMatroidLocalRatioConjecture_def`,
  `Papers.arxiv_2102_04348.kMatroidLocalRatioConjecture_one`,
  `Papers.arxiv_2102_04348.kMatroidLocalRatioConjecture_two`,
  `Papers.arxiv_2102_04348.not_kMatroidLocalRatioConjecture_zero`,
  `Papers.arxiv_2102_04348.k_matroid_tightness_remark`: universe-polymorphic statement (under
  standard Lean axioms) of Conjecture `\ref{conj}`, unconditional `k = 1` and `k = 2` proofs,
  `k = 0` boundary failure across all universes, and uniform `k ≥ 1` tightness construction via
  `Matroid.partitionMatroid`.

## Source correspondence

In `arxiv.tex`:

- Section `\ref{morethantwo}` (lines 847–875): `Papers.arxiv_2102_04348.badForbidden`,
  `Papers.arxiv_2102_04348.badRequired`, `Papers.arxiv_2102_04348.badIndep`,
  `Papers.arxiv_2102_04348.badM`.
- Proposition `\ref{3bad}` (``, lines 852–894):
  `Papers.arxiv_2102_04348.badWeights`, `Papers.arxiv_2102_04348.badStream`,
  `Papers.arxiv_2102_04348.runLocalRatio_badM_spec`,
  `Papers.arxiv_2102_04348.proposition_3bad`,
  `Papers.arxiv_2102_04348.proposition_3bad_arrival_order`.
- Remark (lines 896–898): `Papers.arxiv_2102_04348.proposition_3bad_remark`.
- Conjecture `\ref{conj}` (``, lines 901–906):
  `Papers.arxiv_2102_04348.KMatroidLocalRatioConjecture`,
  `Papers.arxiv_2102_04348.FullKMatroidLocalRatioConjecture`,
  `Papers.arxiv_2102_04348.kMatroidLocalRatioConjecture_one`,
  `Papers.arxiv_2102_04348.kMatroidLocalRatioConjecture_two`,
  `Papers.arxiv_2102_04348.not_kMatroidLocalRatioConjecture_zero`,
  `Papers.arxiv_2102_04348.k_matroid_tightness_remark`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators Function
open Set Matroid

/-! ### 1. The Three Symmetric 5-Element Matroids (`badM`) -/

section BadMatroids

/-- Forbidden companion vertex paired with `0` (`a`) in the `i`-th 5-element matroid:
`1` (`x`) for `i = 0`, `2` (`y`) for `i = 1`, and `3` (`z`) for `i = 2`. -/
def badForbidden (i : Fin 3) : Fin 5 := ![1, 2, 3] i

/-- Definitional formula for `Papers.arxiv_2102_04348.badForbidden`. -/
lemma badForbidden_def (i : Fin 3) : badForbidden i = ![1, 2, 3] i := by rfl

@[simp] lemma badForbidden_zero : badForbidden 0 = 1 := by rfl
@[simp] lemma badForbidden_one : badForbidden 1 = 2 := by rfl
@[simp] lemma badForbidden_two : badForbidden 2 = 3 := by rfl

/-- Required vertex for 3-element independent sets in the `i`-th 5-element matroid:
`3` (`z`) for `i = 0`, `1` (`x`) for `i = 1`, and `2` (`y`) for `i = 2`. -/
def badRequired (i : Fin 3) : Fin 5 := ![3, 1, 2] i

/-- Definitional formula for `Papers.arxiv_2102_04348.badRequired`. -/
lemma badRequired_def (i : Fin 3) : badRequired i = ![3, 1, 2] i := by rfl

@[simp] lemma badRequired_zero : badRequired 0 = 3 := by rfl
@[simp] lemma badRequired_one : badRequired 1 = 1 := by rfl
@[simp] lemma badRequired_two : badRequired 2 = 2 := by rfl

/-- Independence predicate for the `i`-th 5-element matroid on `Fin 5` (`0 = a`, `1 = x`,
`2 = y`, `3 = z`, `4 = b`): `I` avoids `{0, badForbidden i}` and either has cardinality at most `2`
or has cardinality `3` and contains `badRequired i`. -/
def badIndep (i : Fin 3) (I : Set (Fin 5)) : Prop :=
  ¬ ({(0 : Fin 5), badForbidden i} ⊆ I) ∧ (I.encard ≤ 2 ∨ (I.encard = 3 ∧ badRequired i ∈ I))

/-- Unfolded characterization of `Papers.arxiv_2102_04348.badIndep`. -/
lemma badIndep_def (i : Fin 3) (I : Set (Fin 5)) :
    badIndep i I ↔
      ¬ ({(0 : Fin 5), badForbidden i} ⊆ I) ∧
        (I.encard ≤ 2 ∨ (I.encard = 3 ∧ badRequired i ∈ I)) := Iff.rfl

private lemma badM_indep_empty (i : Fin 3) : badIndep i ∅ :=
  ⟨fun hsub ↦ notMem_empty 0 (hsub (mem_insert 0 {badForbidden i})), Or.inl (by simp)⟩

private lemma badM_indep_subset (i : Fin 3) ⦃I J : Set (Fin 5)⦄
    (hJ : badIndep i J) (hIJ : I ⊆ J) : badIndep i I := by
  rw [badIndep_def] at hJ ⊢
  refine ⟨fun hsub ↦ hJ.1 (hsub.trans hIJ), ?_⟩
  have hle : I.ncard ≤ J.ncard := ncard_le_ncard hIJ J.toFinite
  rw [← J.toFinite.cast_ncard_eq] at hJ
  rw [← I.toFinite.cast_ncard_eq]
  rcases hJ.2 with h2 | ⟨h3, hcR⟩
  · exact Or.inl (le_trans (Nat.cast_le.mpr hle) h2)
  · have hJ3 : J.ncard = 3 := Nat.cast_injective h3
    rcases Nat.lt_or_eq_of_le (hle.trans_eq hJ3) with hlt | heq
    · exact Or.inl (by exact_mod_cast (by omega : I.ncard ≤ 2))
    · have hIJ_eq : I = J := eq_of_subset_of_ncard_le hIJ (by omega) J.toFinite
      exact Or.inr ⟨Nat.cast_inj.mpr heq, hIJ_eq ▸ hcR⟩

private lemma badM_indep_aug (i : Fin 3) ⦃I J : Set (Fin 5)⦄
    (hI : badIndep i I) (hJ : badIndep i J) (hcard : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ badIndep i (insert e I) := by
  classical
  let cF : Fin 5 := badForbidden i
  let cR : Fin 5 := badRequired i
  have hcF0 : cF ≠ 0 := by fin_cases i <;> decide
  have hcR0 : cR ≠ 0 := by fin_cases i <;> decide
  have hcFR : cF ≠ cR := by fin_cases i <;> decide
  simp only [badIndep_def] at hI hJ ⊢
  rw [← I.toFinite.cast_ncard_eq, ← J.toFinite.cast_ncard_eq, Nat.cast_lt] at hcard
  have hJ_le : J.ncard ≤ 3 := by
    rw [← J.toFinite.cast_ncard_eq] at hJ
    rcases hJ.2 with h2 | ⟨h3, _⟩
    · have h2' : J.ncard ≤ 2 := by exact_mod_cast h2
      omega
    · exact (Nat.cast_inj.mp h3).le
  have hI_le : I.ncard ≤ 2 := by
    rw [← I.toFinite.cast_ncard_eq] at hI
    rcases hI.2 with h2 | ⟨h3, _⟩
    · exact_mod_cast h2
    · have : I.ncard = 3 := Nat.cast_inj.mp h3
      omega
  have hnot_pair_of_disj : ∀ {e : Fin 5},
      (0 : Fin 5) ∉ I → cF ∉ I → ¬ ({(0 : Fin 5), cF} ⊆ insert e I) := by
    intro e h0 hF hsub
    have h0' : (0 : Fin 5) = e :=
      (mem_insert_iff.mp (hsub (mem_insert 0 {cF}))).resolve_right h0
    have hF' : cF = e :=
      (mem_insert_iff.mp (hsub (mem_insert_of_mem 0 (mem_singleton cF)))).resolve_right hF
    exact hcF0 (hF'.trans h0'.symm)
  rcases Nat.lt_or_eq_of_le hI_le with hI_lt2 | hI_eq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hI_lt2) with hI1 | hI_eq1
    · have hI0 : I = ∅ := (ncard_eq_zero I.toFinite).mp (by omega)
      subst hI0
      obtain ⟨e, heJ⟩ := (ncard_pos J.toFinite).mp (by omega)
      refine ⟨e, heJ, notMem_empty e, hnot_pair_of_disj (notMem_empty 0) (notMem_empty cF),
        Or.inl ?_⟩
      rw [insert_empty_eq, encard_singleton]; decide
    · by_cases hIsub : I ⊆ ({0, cF} : Set (Fin 5))
      · have hnot_Jsub : ¬ (J ⊆ ({0, cF} : Set (Fin 5))) := by
          intro hJsub
          have hpair_card : ({(0 : Fin 5), cF} : Set (Fin 5)).ncard = 2 :=
            ncard_pair hcF0.symm
          have hJ_eq : J = {0, cF} :=
            eq_of_subset_of_ncard_le hJsub (by omega) (finite_singleton _ |>.insert 0)
          exact hJ.1 (hJ_eq ▸ Subset.rfl)
        obtain ⟨e, heJ, he_not⟩ := not_subset.mp hnot_Jsub
        have heI : e ∉ I := fun h ↦ he_not (hIsub h)
        refine ⟨e, heJ, heI, fun hsub ↦ hI.1 fun x hx ↦ ?_, Or.inl ?_⟩
        · exact (mem_insert_iff.mp (hsub hx)).resolve_left (fun hxe ↦ he_not (hxe ▸ hx))
        · rw [← (insert e I).toFinite.cast_ncard_eq, ncard_insert_of_notMem heI I.toFinite,
            hI_eq1]
          norm_num
      · obtain ⟨u, huI, hu_not⟩ := not_subset.mp hIsub
        have hI_eq : I = {u} := (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr huI)
          (by rw [ncard_singleton]; omega) I.toFinite).symm
        have h0_not : (0 : Fin 5) ∉ I := fun h ↦
          hu_not ((hI_eq ▸ h) ▸ mem_insert 0 {cF})
        have hcF_not : cF ∉ I := fun h ↦
          hu_not ((hI_eq ▸ h) ▸ mem_insert_of_mem 0 (mem_singleton cF))
        have hJ_sdiff : (J \ I).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hJI : J ⊆ I := fun x hx ↦ by_contra fun hxI ↦
            notMem_empty x (hemp ▸ (⟨hx, hxI⟩ : x ∈ J \ I))
          exact absurd (ncard_le_ncard hJI I.toFinite) (by omega)
        obtain ⟨e, heJ, heI⟩ := hJ_sdiff
        refine ⟨e, heJ, heI, hnot_pair_of_disj h0_not hcF_not, Or.inl ?_⟩
        rw [← (insert e I).toFinite.cast_ncard_eq, ncard_insert_of_notMem heI I.toFinite,
          hI_eq1]
        norm_num
  · have hJ3 : J.ncard = 3 := by omega
    have hcRJ : cR ∈ J := by
      rw [← J.toFinite.cast_ncard_eq] at hJ
      rcases hJ.2 with h2 | ⟨_, hcR⟩
      · have h2' : J.ncard ≤ 2 := by exact_mod_cast h2
        omega
      · exact hcR
    by_cases hcRI : cR ∈ I
    · by_cases hhit : (0 : Fin 5) ∈ I ∨ cF ∈ I
      · let miss : Fin 5 := if (0 : Fin 5) ∈ I then cF else 0
        have hmiss_pair : miss ∈ ({(0 : Fin 5), cF} : Set (Fin 5)) := by
          dsimp only [miss]; split_ifs <;> simp
        have hmiss_not_I : miss ∉ I := by
          dsimp only [miss]
          split_ifs with h0
          · exact fun hF ↦ hI.1 (insert_subset h0 (singleton_subset_iff.mpr hF))
          · exact h0
        have hpair_sub : ({(0 : Fin 5), cF} : Set (Fin 5)) ⊆ insert miss I := by
          dsimp only [miss]
          split_ifs with h0
          · exact insert_subset (mem_insert_of_mem cF h0)
              (singleton_subset_iff.mpr (mem_insert cF I))
          · exact insert_subset (mem_insert 0 I)
              (singleton_subset_iff.mpr (mem_insert_of_mem 0 (hhit.resolve_left h0)))
        have hnot_J_sub : ¬ (J ⊆ insert miss I) := by
          intro hJsub
          have hcard_ins : (insert miss I).ncard = 3 := by
            rw [ncard_insert_of_notMem hmiss_not_I I.toFinite, hI_eq2]
          have hJ_eq : J = insert miss I :=
            eq_of_subset_of_ncard_le hJsub (by omega) (insert miss I).toFinite
          exact hJ.1 (hJ_eq ▸ hpair_sub)
        obtain ⟨e, heJ, he_not_ins⟩ := not_subset.mp hnot_J_sub
        have heI : e ∉ I := fun h ↦ he_not_ins (mem_insert_of_mem miss h)
        have he_ne_miss : e ≠ miss := fun h ↦ he_not_ins (h ▸ mem_insert miss I)
        have hmiss_not_ins : miss ∉ insert e I := by
          rintro (rfl | hmI)
          · exact he_ne_miss rfl
          · exact hmiss_not_I hmI
        refine ⟨e, heJ, heI, fun hsub ↦ hmiss_not_ins (hsub hmiss_pair), Or.inr ⟨?_, ?_⟩⟩
        · rw [← (insert e I).toFinite.cast_ncard_eq, ncard_insert_of_notMem heI I.toFinite,
            hI_eq2]
          norm_num
        · exact mem_insert_of_mem e hcRI
      · push Not at hhit
        have hJ_sdiff : (J \ I).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hJI : J ⊆ I := fun x hx ↦ by_contra fun hxI ↦
            notMem_empty x (hemp ▸ (⟨hx, hxI⟩ : x ∈ J \ I))
          exact absurd (ncard_le_ncard hJI I.toFinite) (by omega)
        obtain ⟨e, heJ, heI⟩ := hJ_sdiff
        refine ⟨e, heJ, heI, hnot_pair_of_disj hhit.1 hhit.2,
          Or.inr ⟨?_, mem_insert_of_mem e hcRI⟩⟩
        rw [← (insert e I).toFinite.cast_ncard_eq, ncard_insert_of_notMem heI I.toFinite,
          hI_eq2]
        norm_num
    · refine ⟨cR, hcRJ, hcRI, fun hsub ↦ hI.1 fun x hx ↦ ?_, Or.inr ⟨?_, mem_insert cR I⟩⟩
      · refine (mem_insert_iff.mp (hsub hx)).resolve_left fun hxcR ↦ ?_
        rcases hxcR ▸ hx with h0 | hF
        · exact hcR0 h0
        · exact hcFR (mem_singleton_iff.mp hF).symm
      · rw [← (insert cR I).toFinite.cast_ncard_eq, ncard_insert_of_notMem hcRI I.toFinite,
          hI_eq2]
        norm_num

private lemma badM_indep_bdd (i : Fin 3) :
    ∃ n : ℕ, ∀ I : Set (Fin 5), badIndep i I → I.encard ≤ n :=
  ⟨3, fun I hI ↦ by
    rw [badIndep_def] at hI
    rcases hI.2 with h2 | ⟨h3, _⟩
    · exact h2.trans (by decide)
    · exact h3.le⟩

/-- The three symmetric rank-`3` matroids on `Fin 5` (`{a, x, y, z, b}`): `badM i` has ground
set `Set.univ` and independent sets `badIndep i`. -/
def badM (i : Fin 3) : Matroid (Fin 5) :=
  (IndepMatroid.ofBddAugment Set.univ (badIndep i)
    (badM_indep_empty i)
    (badM_indep_subset i)
    (badM_indep_aug i)
    (badM_indep_bdd i)
    (fun _ _ ↦ subset_univ _)).matroid

/-- Ground set of `Papers.arxiv_2102_04348.badM i`. -/
@[simp]
lemma badM_ground (i : Fin 3) : (badM i).E = Set.univ := by rfl

/-- Independence characterization of `Papers.arxiv_2102_04348.badM i`. -/
@[simp, grind =]
lemma badM_indep_iff (i : Fin 3) {I : Set (Fin 5)} :
    (badM i).Indep I ↔ badIndep i I := Iff.rfl

/-- Every element of `Fin 5` is a non-loop in `Papers.arxiv_2102_04348.badM i`. -/
lemma badM_notMem_closure_empty (i : Fin 3) (e : Fin 5) :
    e ∉ (badM i).closure ∅ := by
  have hind : (badM i).Indep {e} := by
    rw [badM_indep_iff, badIndep_def]
    refine ⟨fun hsub ↦ ?_, Or.inl (by rw [encard_singleton]; decide)⟩
    have h0 : (0 : Fin 5) = e := mem_singleton_iff.mp (hsub (mem_insert 0 {badForbidden i}))
    have hF : badForbidden i = e :=
      mem_singleton_iff.mp (hsub (mem_insert_of_mem 0 (mem_singleton (badForbidden i))))
    have hne : badForbidden i ≠ 0 := by fin_cases i <;> decide
    exact hne (hF.trans h0.symm)
  exact ((badM i).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (badM_ground i ▸ mem_univ e)).mpr (by simpa using hind)

end BadMatroids

/-! ### 2. Execution Trace of `ssmlrk` and Proposition `\ref{3bad}` -/

section Counterexample3Bad

/-- Weights `[1, 3, 3, 3, 8]` on `Fin 5` (`w(a) = 1`, `w(x) = w(y) = w(z) = 3`, `w(b) = 8`). -/
def badWeights : Fin 5 → ℝ := ![1, 3, 3, 3, 8]

/-- Definitional formula for `Papers.arxiv_2102_04348.badWeights`. -/
lemma badWeights_def : badWeights = ![1, 3, 3, 3, 8] := by rfl

@[simp] lemma badWeights_zero : badWeights 0 = 1 := by rfl
@[simp] lemma badWeights_one : badWeights 1 = 3 := by rfl
@[simp] lemma badWeights_two : badWeights 2 = 3 := by rfl
@[simp] lemma badWeights_three : badWeights 3 = 3 := by rfl
@[simp] lemma badWeights_four : badWeights 4 = 8 := by rfl

/-- Stream order `[0, 1, 2, 3, 4]` (`[a, x, y, z, b]`) on `Fin 5`. -/
def badStream : List (Fin 5) := [0, 1, 2, 3, 4]

/-- Definitional formula for `Papers.arxiv_2102_04348.badStream`. -/
lemma badStream_def : badStream = [0, 1, 2, 3, 4] := by rfl

private lemma badM_indep_finset_iff (i : Fin 3) (S : Finset (Fin 5)) :
    (badM i).Indep (S : Set (Fin 5)) ↔
      ¬ ((0 : Fin 5) ∈ S ∧ badForbidden i ∈ S) ∧
        (S.card ≤ 2 ∨ (S.card = 3 ∧ badRequired i ∈ S)) := by
  rw [badM_indep_iff, badIndep_def, insert_subset_iff, singleton_subset_iff,
    encard_coe_eq_coe_finsetCard]
  simp only [Finset.mem_coe]
  refine and_congr_right fun _ ↦ or_congr ?_ (and_congr_left fun _ ↦ Nat.cast_inj)
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

private lemma badM_mem_closure_of_dep {i : Fin 3} {B : Finset (Fin 5)} {x : Fin 5}
    (hxB : x ∉ B) (hB : (badM i).Indep (B : Set (Fin 5)))
    (hx : ¬ (badM i).Indep (insert x (B : Set (Fin 5)))) :
    x ∈ (badM i).closure (B : Set (Fin 5)) :=
  by_contra fun hnc ↦ hx ((hB.notMem_closure_iff_of_notMem hxB (badM_ground i ▸ mem_univ x)).mp hnc)

private lemma badM_realThreshold_eq {i : Fin 3} {S B_lb B_ub : Finset (Fin 5)}
    {w : Fin 5 → ℝ} {e : Fin 5} {c : ℝ} (hc : 0 ≤ c)
    (hlb : c = 0 ∨ (e ∉ B_lb ∧ B_lb ⊆ S ∧ (∀ f ∈ B_lb, c ≤ w f) ∧
      (badM i).Indep (B_lb : Set (Fin 5)) ∧ ¬ (badM i).Indep (insert e (B_lb : Set (Fin 5)))))
    (hub_e : e ∉ B_ub) (hub_ins : (badM i).Indep (insert e (B_ub : Set (Fin 5))))
    (hub_span : ∀ x ∈ S, c < w x → x ∈ (badM i).closure (B_ub : Set (Fin 5))) :
    realThreshold (badM i) S w e = c := by
  have he_nl := badM_notMem_closure_empty i e
  refine le_antisymm ?_ ?_
  · refine not_lt.mp fun hlt ↦ ?_
    have hpos : 0 < realThreshold (badM i) S w e := hc.trans_lt hlt
    have hcl := ((le_realThreshold_iff he_nl _).mp le_rfl).resolve_left hpos.not_ge
    have hcl_B : e ∈ (badM i).closure (B_ub : Set (Fin 5)) := by
      refine (badM i).closure_subset_closure_of_subset_closure (fun x hx ↦ ?_) hcl
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      exact hub_span x hx.1 (hlt.trans_le hx.2)
    have hB_ind : (badM i).Indep (B_ub : Set (Fin 5)) := hub_ins.subset (subset_insert e _)
    exact ((hB_ind.notMem_closure_iff_of_notMem hub_e (badM_ground i ▸ mem_univ e)).mpr
      hub_ins) hcl_B
  · rcases hlb with rfl | ⟨heB, hBS, hcw, hB_ind, hB_dep⟩
    · exact realThreshold_nonneg _ _ _ _
    · rw [le_realThreshold_iff he_nl c]
      refine Or.inr ((badM i).closure_mono ?_ (badM_mem_closure_of_dep heB hB_ind hB_dep))
      intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hBS hf, hcw f hf⟩

private lemma badStep_mem_eq_insert {α_thr : ℝ} {y : WithTop ℝ}
    (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀)
    {st : LocalRatioState 3 (Fin 5)} {S : Finset (Fin 5)} (hmem : st.mem = S)
    {e : Fin 5} (hacc : LocalRatioAccepts badM badWeights α_thr st e)
    (hg_lo : ∀ x ∈ insert e S, 1 ≤ (localRatioStep badM badWeights α_thr y st e).gain x)
    (hg_hi : ∀ x ∈ insert e S, (localRatioStep badM badWeights α_thr y st e).gain x ≤ 2) :
    (localRatioStep badM badWeights α_thr y st e).mem = insert e S := by
  cases y with
  | top => rw [localRatioStep_mem_top_of_accept hacc, hmem]
  | coe y₀ =>
    have hy2 : 2 ≤ y₀ := hy y₀ rfl
    ext x
    rw [localRatioStep_mem_coe_iff_of_accept hacc, hmem]
    refine ⟨And.left, fun hx ↦ ⟨hx, Or.inr fun z hz ↦ ?_⟩⟩
    have hzx : (localRatioStep badM badWeights α_thr (y₀ : WithTop ℝ) st e).gain z ≤ 2 :=
      hg_hi z hz
    have h1x : 1 ≤ (localRatioStep badM badWeights α_thr (y₀ : WithTop ℝ) st e).gain x :=
      hg_lo x hx
    nlinarith

private lemma badStep1_spec {α_thr : ℝ} (y : WithTop ℝ)
    (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st1 := runLocalRatio badM badWeights α_thr y [0]
    st1.accepted = {0} ∧ st1.mem = {0} ∧
      (∀ x : Fin 5, st1.gain x = if x = 0 then 1 else 0) ∧
      (∀ i x, st1.wMat i x = if x = 0 then 1 else 0) := by
  let st1 := runLocalRatio badM badWeights α_thr y [0]
  have hacc : LocalRatioAccepts badM badWeights α_thr (LocalRatioState.empty 3 (Fin 5)) 0 := by
    rw [localRatioAccepts_iff]
    exact ⟨fun i ↦ badM_notMem_closure_empty i 0, by simp [realThreshold_empty]⟩
  have heq : st1 = localRatioStep badM badWeights α_thr y (LocalRatioState.empty 3 (Fin 5)) 0 := by
    dsimp only [st1]; rw [← List.nil_append [0], runLocalRatio_snoc, runLocalRatio_nil]
  have hgain : ∀ x : Fin 5, st1.gain x = if x = 0 then 1 else 0 := fun x ↦ by
    rw [heq]
    by_cases hx0 : x = 0
    · subst hx0; rw [localRatioStep_gain_self_of_accept hacc]; simp [realThreshold_empty]
    · rw [localRatioStep_gain_of_ne _ _ _ _ _ hx0]; simp [hx0]
  change st1.accepted = {0} ∧ st1.mem = {0} ∧
    (∀ x : Fin 5, st1.gain x = if x = 0 then 1 else 0) ∧
    (∀ i x, st1.wMat i x = if x = 0 then 1 else 0)
  refine ⟨by rw [heq, localRatioStep_accepted_of_accept hacc]; simp, ?_, hgain, fun i x ↦ ?_⟩
  · rw [heq]
    exact badStep_mem_eq_insert hy (LocalRatioState.empty_mem 3 (Fin 5)) hacc
      (fun x hx ↦ by
        rw [← heq, hgain, (Finset.mem_insert.mp hx).resolve_right (by simp)]; simp)
      (fun x hx ↦ by
        rw [← heq, hgain, (Finset.mem_insert.mp hx).resolve_right (by simp)]; norm_num)
  · rw [heq]
    by_cases hx0 : x = 0
    · subst hx0; rw [localRatioStep_wMat_self_of_accept hacc i]; simp [realThreshold_empty]
    · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hx0 i]; simp [hx0]

private lemma badStep2_spec {α_thr : ℝ} (hα2 : α_thr < 4 / 3) (y : WithTop ℝ)
    (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st2 := runLocalRatio badM badWeights α_thr y [0, 1]
    st2.accepted = {0, 1} ∧ st2.mem = ({0, 1} : Finset (Fin 5)) ∧
      (∀ x : Fin 5, st2.gain x = if x = 1 then 2 else if x = 0 then 1 else 0) ∧
      (∀ i x, st2.wMat i x =
        if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0) := by
  obtain ⟨hst1_acc, hst1_mem, hst1_gain, hst1_w⟩ := badStep1_spec y hy
  set st1 := runLocalRatio badM badWeights α_thr y [0]
  have h1_thr0 : realThreshold (badM 0) st1.mem (st1.wMat 0) 1 = 1 := by
    rw [hst1_mem]
    refine badM_realThreshold_eq (B_lb := {0}) (B_ub := ∅) zero_le_one (Or.inr ⟨by decide,
      by decide, fun f hf ↦ by simp [Finset.mem_singleton.mp hf, hst1_w],
      by rw [badM_indep_finset_iff]; decide,
      by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide⟩)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx hlt ↦ by rw [Finset.mem_singleton.mp hx, hst1_w] at hlt; norm_num at hlt)
  have h1_thr1 : realThreshold (badM 1) st1.mem (st1.wMat 1) 1 = 0 := by
    rw [hst1_mem]
    exact badM_realThreshold_eq (B_lb := ∅) (B_ub := {0}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx _ ↦ (badM 1).mem_closure_of_mem' (Finset.mem_coe.mpr hx) (mem_univ x))
  have h1_thr2 : realThreshold (badM 2) st1.mem (st1.wMat 2) 1 = 0 := by
    rw [hst1_mem]
    exact badM_realThreshold_eq (B_lb := ∅) (B_ub := {0}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx _ ↦ (badM 2).mem_closure_of_mem' (Finset.mem_coe.mpr hx) (mem_univ x))
  have hacc : LocalRatioAccepts badM badWeights α_thr st1 1 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ badM_notMem_closure_empty i 1, ?_⟩
    rw [Fin.sum_univ_three, h1_thr0, h1_thr1, h1_thr2]; simp; linarith
  let st2 := runLocalRatio badM badWeights α_thr y [0, 1]
  have heq : st2 = localRatioStep badM badWeights α_thr y st1 1 :=
    runLocalRatio_snoc badM badWeights α_thr y [0] 1
  have hgain : ∀ x : Fin 5, st2.gain x = if x = 1 then 2 else if x = 0 then 1 else 0 := fun x ↦ by
    rw [heq]
    by_cases hx1 : x = 1
    · subst hx1
      rw [localRatioStep_gain_self_of_accept hacc, Fin.sum_univ_three, h1_thr0, h1_thr1, h1_thr2]
      norm_num
    · rw [localRatioStep_gain_of_ne _ _ _ _ _ hx1, hst1_gain]; simp [hx1]
  change st2.accepted = {0, 1} ∧ st2.mem = ({0, 1} : Finset (Fin 5)) ∧
    (∀ x : Fin 5, st2.gain x = if x = 1 then 2 else if x = 0 then 1 else 0) ∧
    (∀ i x, st2.wMat i x =
      if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0)
  refine ⟨by rw [heq, localRatioStep_accepted_of_accept hacc, hst1_acc,
      Finset.pair_comm (1 : Fin 5)],
    ?_, hgain, fun i x ↦ ?_⟩
  · rw [heq]
    have hins : insert (1 : Fin 5) {0} = ({0, 1} : Finset (Fin 5)) :=
      Finset.pair_comm (1 : Fin 5) 0
    have h := badStep_mem_eq_insert hy hst1_mem hacc
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
    rwa [hins] at h
  · rw [heq]
    by_cases hx1 : x = 1
    · subst hx1
      rw [localRatioStep_wMat_self_of_accept hacc i, Fin.sum_univ_three, h1_thr0, h1_thr1, h1_thr2]
      fin_cases i <;> simp [h1_thr0, h1_thr1, h1_thr2] <;> norm_num
    · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hx1 i, hst1_w]; simp [hx1]

private lemma badStep3_spec {α_thr : ℝ} (hα2 : α_thr < 4 / 3) (y : WithTop ℝ)
    (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st3 := runLocalRatio badM badWeights α_thr y [0, 1, 2]
    st3.accepted = {0, 1, 2} ∧ st3.mem = {0, 1, 2} ∧
      (∀ x : Fin 5, st3.gain x =
        if x = 2 then 2 else if x = 1 then 2 else if x = 0 then 1 else 0) ∧
      (∀ i x, st3.wMat i x =
        if x = 2 then (if i = 1 then 3 else 2)
        else if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0) := by
  obtain ⟨hst2_acc, hst2_mem, hst2_gain, hst2_w⟩ := badStep2_spec hα2 y hy
  set st2 := runLocalRatio badM badWeights α_thr y [0, 1]
  have h2_thr0 : realThreshold (badM 0) st2.mem (st2.wMat 0) 2 = 0 := by
    rw [hst2_mem]
    refine badM_realThreshold_eq (B_lb := ∅) (B_ub := {1}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide) (fun x hx _ ↦ ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact badM_mem_closure_of_dep (by decide) (by rw [badM_indep_finset_iff]; decide)
        (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
    · rw [Finset.mem_singleton.mp hx1]
      exact (badM 0).mem_closure_of_mem' (Finset.mem_coe.mpr (Finset.mem_singleton_self 1))
        (mem_univ 1)
  have h2_thr1 : realThreshold (badM 1) st2.mem (st2.wMat 1) 2 = 1 := by
    rw [hst2_mem]
    refine badM_realThreshold_eq (B_lb := {0}) (B_ub := {1}) zero_le_one (Or.inr ⟨by decide,
      by decide, fun f hf ↦ by simp [Finset.mem_singleton.mp hf, hst2_w],
      by rw [badM_indep_finset_iff]; decide,
      by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide⟩)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx hlt ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · rw [hst2_w] at hlt; norm_num at hlt
        · rw [Finset.mem_singleton.mp hx1]
          exact (badM 1).mem_closure_of_mem' (Finset.mem_coe.mpr (Finset.mem_singleton_self 1))
            (mem_univ 1))
  have h2_thr2 : realThreshold (badM 2) st2.mem (st2.wMat 2) 2 = 0 := by
    rw [hst2_mem]
    exact badM_realThreshold_eq (B_lb := ∅) (B_ub := {0, 1}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx _ ↦ (badM 2).mem_closure_of_mem' (Finset.mem_coe.mpr hx) (mem_univ x))
  have hacc : LocalRatioAccepts badM badWeights α_thr st2 2 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ badM_notMem_closure_empty i 2, ?_⟩
    rw [Fin.sum_univ_three, h2_thr0, h2_thr1, h2_thr2]; simp; linarith
  let st3 := runLocalRatio badM badWeights α_thr y [0, 1, 2]
  have heq : st3 = localRatioStep badM badWeights α_thr y st2 2 :=
    runLocalRatio_snoc badM badWeights α_thr y [0, 1] 2
  have hgain : ∀ x : Fin 5, st3.gain x =
      if x = 2 then 2 else if x = 1 then 2 else if x = 0 then 1 else 0 := fun x ↦ by
    rw [heq]
    by_cases hx2 : x = 2
    · subst hx2
      rw [localRatioStep_gain_self_of_accept hacc, Fin.sum_univ_three, h2_thr0, h2_thr1, h2_thr2]
      norm_num
    · rw [localRatioStep_gain_of_ne _ _ _ _ _ hx2, hst2_gain]; simp [hx2]
  change st3.accepted = {0, 1, 2} ∧ st3.mem = {0, 1, 2} ∧
    (∀ x : Fin 5, st3.gain x =
      if x = 2 then 2 else if x = 1 then 2 else if x = 0 then 1 else 0) ∧
    (∀ i x, st3.wMat i x =
      if x = 2 then (if i = 1 then 3 else 2)
      else if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0)
  refine ⟨by rw [heq, localRatioStep_accepted_of_accept hacc, hst2_acc]
             ext x; fin_cases x <;> simp,
    ?_, hgain, fun i x ↦ ?_⟩
  · rw [heq]
    have hins : insert (2 : Fin 5) ({0, 1} : Finset (Fin 5)) = {0, 1, 2} := by
      ext x; fin_cases x <;> simp
    have h := badStep_mem_eq_insert hy hst2_mem hacc
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
    rwa [hins] at h
  · rw [heq]
    by_cases hx2 : x = 2
    · subst hx2
      rw [localRatioStep_wMat_self_of_accept hacc i, Fin.sum_univ_three, h2_thr0, h2_thr1, h2_thr2]
      fin_cases i <;> simp [h2_thr0, h2_thr1, h2_thr2] <;> norm_num
    · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hx2 i, hst2_w]; simp [hx2]

private lemma badStep4_spec {α_thr : ℝ} (hα2 : α_thr < 4 / 3) (y : WithTop ℝ)
    (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st4 := runLocalRatio badM badWeights α_thr y [0, 1, 2, 3]
    st4.accepted = {0, 1, 2, 3} ∧ st4.mem = {0, 1, 2, 3} ∧
      (∀ x : Fin 5, st4.gain x = if x = 4 then 0 else if x = 0 then 1 else 2) ∧
      (∀ i x, st4.wMat i x =
        if x = 3 then (if i = 2 then 3 else 2)
        else if x = 2 then (if i = 1 then 3 else 2)
        else if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0) := by
  obtain ⟨hst3_acc, hst3_mem, hst3_gain, hst3_w⟩ := badStep3_spec hα2 y hy
  set st3 := runLocalRatio badM badWeights α_thr y [0, 1, 2]
  have h3_thr0 : realThreshold (badM 0) st3.mem (st3.wMat 0) 3 = 0 := by
    rw [hst3_mem]
    refine badM_realThreshold_eq (B_lb := ∅) (B_ub := {1, 2}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide) (fun x hx _ ↦ ?_)
    fin_cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    · refine (badM 0).closure_mono
        (Finset.coe_subset.mpr (by decide : ({1} : Finset (Fin 5)) ⊆ {1, 2}))
        (badM_mem_closure_of_dep (by decide) (by rw [badM_indep_finset_iff]; decide)
          (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide))
    · exact (badM 0).mem_closure_of_mem' (by simp) (mem_univ 1)
    · exact (badM 0).mem_closure_of_mem' (by simp) (mem_univ 2)
    all_goals exact False.elim (by simp_all)
  have h3_thr1 : realThreshold (badM 1) st3.mem (st3.wMat 1) 3 = 0 := by
    rw [hst3_mem]
    refine badM_realThreshold_eq (B_lb := ∅) (B_ub := {1, 2}) le_rfl (Or.inl rfl)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide) (fun x hx _ ↦ ?_)
    fin_cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    · refine (badM 1).closure_mono
        (Finset.coe_subset.mpr (by decide : ({2} : Finset (Fin 5)) ⊆ {1, 2}))
        (badM_mem_closure_of_dep (by decide) (by rw [badM_indep_finset_iff]; decide)
          (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide))
    · exact (badM 1).mem_closure_of_mem' (by simp) (mem_univ 1)
    · exact (badM 1).mem_closure_of_mem' (by simp) (mem_univ 2)
    all_goals exact False.elim (by simp_all)
  have h3_thr2 : realThreshold (badM 2) st3.mem (st3.wMat 2) 3 = 1 := by
    rw [hst3_mem]
    refine badM_realThreshold_eq (B_lb := {0}) (B_ub := {1, 2}) zero_le_one (Or.inr ⟨by decide,
      by decide, fun f hf ↦ by simp [Finset.mem_singleton.mp hf, hst3_w],
      by rw [badM_indep_finset_iff]; decide,
      by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide⟩)
      (by decide) (by rw [← Finset.coe_insert, badM_indep_finset_iff]; decide)
      (fun x hx hlt ↦ ?_)
    fin_cases x
    · rw [hst3_w] at hlt; norm_num at hlt
    · exact (badM 2).mem_closure_of_mem' (by simp) (mem_univ 1)
    · exact (badM 2).mem_closure_of_mem' (by simp) (mem_univ 2)
    all_goals exact False.elim (by simp_all)
  have hacc : LocalRatioAccepts badM badWeights α_thr st3 3 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ badM_notMem_closure_empty i 3, ?_⟩
    rw [Fin.sum_univ_three, h3_thr0, h3_thr1, h3_thr2]; simp; linarith
  let st4 := runLocalRatio badM badWeights α_thr y [0, 1, 2, 3]
  have heq : st4 = localRatioStep badM badWeights α_thr y st3 3 :=
    runLocalRatio_snoc badM badWeights α_thr y [0, 1, 2] 3
  have hgain : ∀ x : Fin 5, st4.gain x = if x = 4 then 0 else if x = 0 then 1 else 2 := fun x ↦ by
    rw [heq]
    by_cases hx3 : x = 3
    · subst hx3
      rw [localRatioStep_gain_self_of_accept hacc, Fin.sum_univ_three, h3_thr0, h3_thr1, h3_thr2]
      norm_num
    · rw [localRatioStep_gain_of_ne _ _ _ _ _ hx3, hst3_gain]; fin_cases x <;> simp_all
  change st4.accepted = {0, 1, 2, 3} ∧ st4.mem = {0, 1, 2, 3} ∧
    (∀ x : Fin 5, st4.gain x = if x = 4 then 0 else if x = 0 then 1 else 2) ∧
    (∀ i x, st4.wMat i x =
      if x = 3 then (if i = 2 then 3 else 2)
      else if x = 2 then (if i = 1 then 3 else 2)
      else if x = 1 then (if i = 0 then 3 else 2) else if x = 0 then 1 else 0)
  refine ⟨by rw [heq, localRatioStep_accepted_of_accept hacc, hst3_acc]
             ext x; fin_cases x <;> simp,
    ?_, hgain, fun i x ↦ ?_⟩
  · rw [heq]
    have hins : insert (3 : Fin 5) ({0, 1, 2} : Finset (Fin 5)) = {0, 1, 2, 3} := by
      ext x; fin_cases x <;> simp
    have h := badStep_mem_eq_insert hy hst3_mem hacc
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
    rwa [hins] at h
  · rw [heq]
    by_cases hx3 : x = 3
    · subst hx3
      rw [localRatioStep_wMat_self_of_accept hacc i, Fin.sum_univ_three, h3_thr0, h3_thr1, h3_thr2]
      fin_cases i <;> simp [h3_thr0, h3_thr1, h3_thr2] <;> norm_num
    · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hx3 i, hst3_w]; simp [hx3]

/-- Exact execution trace of `Papers.arxiv_2102_04348.runLocalRatio` on `badM`, `badWeights`,
`badStream` for all `1 ≤ α_thr < 4 / 3` and `y` with
`∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀`: all `5` elements are accepted and retained, with
gains `[1, 2, 2, 2, 2]` and symmetric cyclic weights `wMat`. -/
theorem runLocalRatio_badM_spec {α_thr : ℝ} (hα1 : 1 ≤ α_thr) (hα2 : α_thr < 4 / 3)
    (y : WithTop ℝ) (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st := runLocalRatio badM badWeights α_thr y badStream
    st.accepted = Finset.univ ∧ st.mem = Finset.univ ∧
      st.gain 0 = 1 ∧ st.gain 1 = 2 ∧ st.gain 2 = 2 ∧ st.gain 3 = 2 ∧ st.gain 4 = 2 ∧
      st.wMat 0 = ![1, 3, 2, 2, 4] ∧
      st.wMat 1 = ![1, 2, 3, 2, 4] ∧
      st.wMat 2 = ![1, 2, 2, 3, 4] := by
  obtain ⟨hst4_acc, hst4_mem, hst4_gain, hst4_w⟩ := badStep4_spec hα2 y hy
  set st4 := runLocalRatio badM badWeights α_thr y [0, 1, 2, 3]
  have h4_thr_i : ∀ i : Fin 3, realThreshold (badM i) st4.mem (st4.wMat i) 4 = 2 := by
    intro i
    rw [hst4_mem]
    let B_ub : Fin 3 → Finset (Fin 5) := ![{1}, {2}, {3}]
    refine badM_realThreshold_eq (B_lb := {1, 2, 3}) (B_ub := B_ub i) (by norm_num)
      (Or.inr ⟨by decide, by decide, fun f hf ↦ ?_, ?_, ?_⟩) ?_ ?_ ?_
    · fin_cases f <;> fin_cases i <;> simp [hst4_w] at hf ⊢ <;> norm_num at hf ⊢
    · fin_cases i <;> rw [badM_indep_finset_iff] <;> decide
    · fin_cases i <;> rw [← Finset.coe_insert, badM_indep_finset_iff] <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> dsimp only [B_ub] <;> rw [← Finset.coe_insert, badM_indep_finset_iff] <;>
        decide
    · intro x hx hlt
      dsimp only [B_ub]
      fin_cases x <;> fin_cases i <;> simp [hst4_w] at hx hlt <;> norm_num at hlt
      · exact (badM 0).mem_closure_of_mem' (by simp) (mem_univ 1)
      · exact (badM 1).mem_closure_of_mem' (by simp) (mem_univ 2)
      · exact (badM 2).mem_closure_of_mem' (by simp) (mem_univ 3)
  have hacc : LocalRatioAccepts badM badWeights α_thr st4 4 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ badM_notMem_closure_empty i 4, ?_⟩
    rw [Fin.sum_univ_three, h4_thr_i 0, h4_thr_i 1, h4_thr_i 2]; simp; linarith
  let st := runLocalRatio badM badWeights α_thr y badStream
  have heq : st = localRatioStep badM badWeights α_thr y st4 4 := by
    dsimp only [st, badStream]; exact runLocalRatio_snoc badM badWeights α_thr y [0, 1, 2, 3] 4
  have haccepted : st.accepted = Finset.univ := by
    rw [heq, localRatioStep_accepted_of_accept hacc, hst4_acc]; ext x; fin_cases x <;> simp
  have hgain : ∀ x : Fin 5, st.gain x = if x = 0 then 1 else 2 := fun x ↦ by
    rw [heq]
    by_cases hx4 : x = 4
    · subst hx4
      rw [localRatioStep_gain_self_of_accept hacc, Fin.sum_univ_three,
        h4_thr_i 0, h4_thr_i 1, h4_thr_i 2]
      norm_num
    · rw [localRatioStep_gain_of_ne _ _ _ _ _ hx4, hst4_gain]; simp [hx4]
  have hmem : st.mem = Finset.univ := by
    rw [heq]
    have hins : insert (4 : Fin 5) ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ := by
      ext x; fin_cases x <;> simp
    have h := badStep_mem_eq_insert hy hst4_mem hacc
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
      (fun x hx ↦ by rw [← heq, hgain]; fin_cases x <;> simp at hx ⊢)
    rwa [hins] at h
  have hw01 : ∀ i : Fin 3, i ≠ 2 → ∀ x, st.wMat i x =
      if x = 4 then 4 else st4.wMat i x := fun i _ x ↦ by
    rw [heq]
    by_cases hx4 : x = 4
    · subst hx4
      rw [localRatioStep_wMat_self_of_accept hacc i, Fin.sum_univ_three,
        h4_thr_i 0, h4_thr_i 1, h4_thr_i 2, h4_thr_i i]
      norm_num
    · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hx4 i]; simp [hx4]
  have hinv := runLocalRatio_invariant badM badWeights hα1 y (by decide : badStream.Nodup)
    (fun _ _ _ ↦ mem_univ _)
  have hw0_eq : st.wMat 0 = ![1, 3, 2, 2, 4] := by
    ext x; fin_cases x <;> simp [hw01 0 (by decide), hst4_w]
  have hw1_eq : st.wMat 1 = ![1, 2, 3, 2, 4] := by
    ext x; fin_cases x <;> simp [hw01 1 (by decide), hst4_w]
  change st.accepted = Finset.univ ∧ st.mem = Finset.univ ∧
    st.gain 0 = 1 ∧ st.gain 1 = 2 ∧ st.gain 2 = 2 ∧ st.gain 3 = 2 ∧ st.gain 4 = 2 ∧
    st.wMat 0 = ![1, 3, 2, 2, 4] ∧
    st.wMat 1 = ![1, 2, 3, 2, 4] ∧
    st.wMat 2 = ![1, 2, 2, 3, 4]
  refine ⟨haccepted, hmem, by simp [hgain], by simp [hgain], by simp [hgain], by simp [hgain],
    by simp [hgain], hw0_eq, hw1_eq, ?_⟩
  ext x
  have hsum := hinv.sum_wMat_accepted x
    (by change x ∈ st.accepted; rw [haccepted]; exact Finset.mem_univ x)
  change ∑ i : Fin 3, st.wMat i x = badWeights x + ((3 : ℕ) - 1 : ℝ) * st.gain x at hsum
  rw [Fin.sum_univ_three, hw0_eq, hw1_eq] at hsum
  fin_cases x <;> simp [hgain] at hsum ⊢ <;> linarith

private lemma notMem_domSet_badM {w : Fin 5 → ℝ} {lt_tie : Fin 5 → Fin 5 → Prop}
    {i : Fin 3} {T S : Finset (Fin 5)} {e : Fin 5}
    (heT : e ∉ T) (heS : e ∉ S) (hsub : ∀ c ∈ T, ltWeight w lt_tie c e → c ∈ S)
    (hins : (badM i).Indep (insert e (S : Set (Fin 5)))) :
    e ∉ (badM i).domSet (ltWeight w lt_tie) (T : Set (Fin 5)) := by
  intro hdom
  rw [mem_domSet_iff] at hdom
  rcases hdom.2 with heT' | hecl
  · exact heT heT'
  · have hS_ind : (badM i).Indep (S : Set (Fin 5)) := hins.subset (subset_insert e _)
    have hcl_S : e ∈ (badM i).closure (S : Set (Fin 5)) :=
      (badM i).closure_mono (by rintro c ⟨hcT, hlt⟩; exact hsub c hcT hlt) hecl
    exact ((hS_ind.notMem_closure_iff_of_notMem heS (badM_ground i ▸ mem_univ e)).mpr hins) hcl_S

private lemma not_pair_mem_badM_indep {T : Finset (Fin 5)} {a b : Fin 5} {i : Fin 3}
    (h4 : (4 : Fin 5) ∈ T) (hind : (badM i).Indep (T : Set (Fin 5)))
    (hdep : ¬ (badM i).Indep (({a, b, 4} : Finset (Fin 5)) : Set (Fin 5))) :
    ¬ (a ∈ T ∧ b ∈ T) := by
  rintro ⟨ha, hb⟩
  have hsub : (({a, b, 4} : Finset (Fin 5)) : Set (Fin 5)) ⊆ (T : Set (Fin 5)) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact hdep (hind.subset hsub)

/-- Nonexistence of a 3-matroid ordered dominating common-independent set on `badM` after
running `runLocalRatio badM badWeights α_thr y badStream` with `1 ≤ α_thr < 4 / 3`,
`∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀`, and arbitrary strict total order tie-breakers. -/
theorem proposition_3bad {α_thr : ℝ} (hα1 : 1 ≤ α_thr) (hα2 : α_thr < 4 / 3)
    (y : WithTop ℝ) (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀)
    (lt_tie : Fin 3 → Fin 5 → Fin 5 → Prop) (hlt : ∀ i, IsStrictTotalOrder (Fin 5) (lt_tie i)) :
    let st := runLocalRatio badM badWeights α_thr y badStream
    ¬ ∃ T : Finset (Fin 5), T ⊆ st.mem ∧ (∀ i, (badM i).Indep (T : Set (Fin 5))) ∧
      (Set.univ : Set (Fin 5)) ⊆
        ⋃ i : Fin 3, (badM i).domSet (ltWeight (st.wMat i) (lt_tie i)) (T : Set (Fin 5)) := by
  intro st ⟨T, _, hT_ind, hcov⟩
  obtain ⟨_, _, _, _, _, _, _, hw0_raw, hw1_raw, hw2_raw⟩ := runLocalRatio_badM_spec hα1 hα2 y hy
  have hw0 : st.wMat 0 = ![1, 3, 2, 2, 4] := hw0_raw
  have hw1 : st.wMat 1 = ![1, 2, 3, 2, 4] := hw1_raw
  have hw2 : st.wMat 2 = ![1, 2, 2, 3, 4] := hw2_raw
  have h4_mem : (4 : Fin 5) ∈ T := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (4 : Fin 5)))
    rw [mem_domSet_iff] at hi
    rcases hi.2 with h4T | h4cl
    · exact h4T
    · have hemp : {c ∈ (T : Set (Fin 5)) | ltWeight (st.wMat i) (lt_tie i) c 4} = ∅ := by
        ext c
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hlt_c4
        by_cases hc4 : c = 4
        · subst hc4
          exact absurd hlt_c4
            ((@instIsStrictTotalOrderLtWeight _ (st.wMat i) (lt_tie i) (hlt i)).irrefl 4)
        · have hle := ltWeight_anti hlt_c4
          fin_cases c <;> dsimp only at hc4 hle
          · fin_cases i <;> simp [hw0, hw1, hw2] at hle
          · fin_cases i <;> simp [hw0, hw1, hw2] at hle <;> norm_num at hle
          · fin_cases i <;> simp [hw0, hw1, hw2] at hle <;> norm_num at hle
          · fin_cases i <;> simp [hw0, hw1, hw2] at hle <;> norm_num at hle
          · exact hc4 rfl
      rw [hemp] at h4cl
      exact False.elim (badM_notMem_closure_empty i 4 h4cl)
  have h0_not : (0 : Fin 5) ∉ T := by
    intro h0T
    have h1_not : (1 : Fin 5) ∉ T := fun h1T ↦
      ((badM_indep_finset_iff 0 T).mp (hT_ind 0)).1 ⟨h0T, h1T⟩
    have h2_not : (2 : Fin 5) ∉ T := fun h2T ↦
      ((badM_indep_finset_iff 1 T).mp (hT_ind 1)).1 ⟨h0T, h2T⟩
    have h3_not : (3 : Fin 5) ∉ T := fun h3T ↦
      ((badM_indep_finset_iff 2 T).mp (hT_ind 2)).1 ⟨h0T, h3T⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (1 : Fin 5)))
    refine notMem_domSet_badM (S := {4}) h1_not (by decide) (fun c hc hlt_c1 ↦ ?_)
      (by fin_cases i <;> rw [← Finset.coe_insert, badM_indep_finset_iff] <;> decide) hi
    have hle := ltWeight_anti hlt_c1
    fin_cases c <;> dsimp only at hc hle
    · fin_cases i <;> simp [hw0, hw1, hw2] at hle
    · exact False.elim (h1_not hc)
    · exact False.elim (h2_not hc)
    · exact False.elim (h3_not hc)
    · exact Finset.mem_singleton_self 4
  have hnot_12 : ¬ ((1 : Fin 5) ∈ T ∧ (2 : Fin 5) ∈ T) :=
    not_pair_mem_badM_indep h4_mem (hT_ind 0) (by rw [badM_indep_finset_iff]; decide)
  have hnot_13 : ¬ ((1 : Fin 5) ∈ T ∧ (3 : Fin 5) ∈ T) :=
    not_pair_mem_badM_indep h4_mem (hT_ind 2) (by rw [badM_indep_finset_iff]; decide)
  have hnot_23 : ¬ ((2 : Fin 5) ∈ T ∧ (3 : Fin 5) ∈ T) :=
    not_pair_mem_badM_indep h4_mem (hT_ind 1) (by rw [badM_indep_finset_iff]; decide)
  by_cases h1 : (1 : Fin 5) ∈ T
  · have h2 : (2 : Fin 5) ∉ T := fun h2 ↦ hnot_12 ⟨h1, h2⟩
    have h3 : (3 : Fin 5) ∉ T := fun h3 ↦ hnot_13 ⟨h1, h3⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (3 : Fin 5)))
    let S : Finset (Fin 5) := if i = 2 then {4} else {1, 4}
    refine notMem_domSet_badM (S := S) h3 (by fin_cases i <;> decide)
      (fun c hc hlt_c3 ↦ ?_)
      (by fin_cases i <;> simp only [S, Fin.isValue] <;>
        rw [← Finset.coe_insert, badM_indep_finset_iff] <;> decide) hi
    have hle := ltWeight_anti hlt_c3
    fin_cases c <;> dsimp only at hc hle
    · exact False.elim (h0_not hc)
    · fin_cases i
      · decide
      · decide
      · simp [hw2] at hle; norm_num at hle
    · exact False.elim (h2 hc)
    · exact False.elim (h3 hc)
    · fin_cases i <;> decide
  · by_cases h2 : (2 : Fin 5) ∈ T
    · have h3 : (3 : Fin 5) ∉ T := fun h3 ↦ hnot_23 ⟨h2, h3⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (1 : Fin 5)))
      let S : Finset (Fin 5) := if i = 0 then {4} else {2, 4}
      refine notMem_domSet_badM (S := S) h1 (by fin_cases i <;> decide)
        (fun c hc hlt_c1 ↦ ?_)
        (by fin_cases i <;> simp only [S, Fin.isValue] <;>
          rw [← Finset.coe_insert, badM_indep_finset_iff] <;> decide) hi
      have hle := ltWeight_anti hlt_c1
      fin_cases c <;> dsimp only at hc hle
      · exact False.elim (h0_not hc)
      · exact False.elim (h1 hc)
      · fin_cases i
        · simp [hw0] at hle; norm_num at hle
        · decide
        · decide
      · exact False.elim (h3 hc)
      · fin_cases i <;> decide
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (2 : Fin 5)))
      let S : Finset (Fin 5) := if i = 1 then {4} else {3, 4}
      refine notMem_domSet_badM (S := S) h2 (by fin_cases i <;> decide)
        (fun c hc hlt_c2 ↦ ?_)
        (by fin_cases i <;> simp only [S, Fin.isValue] <;>
          rw [← Finset.coe_insert, badM_indep_finset_iff] <;> decide) hi
      have hle := ltWeight_anti hlt_c2
      fin_cases c <;> dsimp only at hc hle
      · exact False.elim (h0_not hc)
      · exact False.elim (h1 hc)
      · exact False.elim (h2 hc)
      · fin_cases i
        · decide
        · simp [hw1] at hle; norm_num at hle
        · decide
      · fin_cases i <;> decide

/-- Arrival-order specialization of `Papers.arxiv_2102_04348.proposition_3bad`: instantiating
all three tie-breakers to `fun _ (a b : Fin 5) ↦ a < b` (`arxiv.tex:556`), no common-independent
subset `T ⊆ st.mem` dominates `Fin 5` in `⋃ i, domSet`. -/
theorem proposition_3bad_arrival_order {α_thr : ℝ} (hα1 : 1 ≤ α_thr) (hα2 : α_thr < 4 / 3)
    (y : WithTop ℝ) (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st := runLocalRatio badM badWeights α_thr y badStream
    ¬ ∃ T : Finset (Fin 5), T ⊆ st.mem ∧ (∀ i, (badM i).Indep (T : Set (Fin 5))) ∧
      (Set.univ : Set (Fin 5)) ⊆
        ⋃ i : Fin 3,
          (badM i).domSet (ltWeight (st.wMat i) (fun a b : Fin 5 ↦ a < b)) (T : Set (Fin 5)) :=
  proposition_3bad hα1 hα2 y hy (fun _ a b ↦ a < b) fun _ ↦ inferInstance

/-- Remark on the 3-matroid counterexample: `{0, 4}` (`{a, b}`) is retained in `st.mem`,
independent in all three matroids `badM 0, badM 1, badM 2`, and achieves weight `1 + 8 = 9`,
matching the total gain `∑ x ∈ st.mem, st.gain x`. -/
theorem proposition_3bad_remark {α_thr : ℝ} (hα1 : 1 ≤ α_thr) (hα2 : α_thr < 4 / 3)
    (y : WithTop ℝ) (hy : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → 2 ≤ y₀) :
    let st := runLocalRatio badM badWeights α_thr y badStream
    ({0, 4} : Finset (Fin 5)) ⊆ st.mem ∧
      (∀ i, (badM i).Indep (({0, 4} : Finset (Fin 5)) : Set (Fin 5))) ∧
      ∑ x ∈ ({0, 4} : Finset (Fin 5)), badWeights x = ∑ x ∈ st.mem, st.gain x ∧
      ∑ x ∈ st.mem, st.gain x = 9 := by
  obtain ⟨_, hmem, hg0, hg1, hg2, hg3, hg4, _, _, _⟩ := runLocalRatio_badM_spec hα1 hα2 y hy
  have hgain : ∑ x ∈ (runLocalRatio badM badWeights α_thr y badStream).mem,
      (runLocalRatio badM badWeights α_thr y badStream).gain x = 9 := by
    rw [hmem, Fin.sum_univ_five, hg0, hg1, hg2, hg3, hg4]
    norm_num
  refine ⟨by rw [hmem]; exact Finset.subset_univ _, ?_, ?_, hgain⟩
  · intro i
    fin_cases i <;> rw [badM_indep_finset_iff] <;> decide
  · rw [hgain, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4), badWeights_zero, badWeights_four]
    norm_num

end Counterexample3Bad

/-! ### 3. Open `k`-Matroid Local-Ratio Conjecture (`\ref{conj}`) -/

section KMatroidConjecture

/-- Open `k`-matroid local-ratio conjecture at fixed `k`: for every family of `k` matroids on a
type `α : Type u` with nonnegative weights `w` and duplicate-free stream `L` inside the common
ground set, `(runLocalRatio M w 1 ⊤ L).mem` contains a common-independent subset `T` whose
`w`-weight is at least `1 / k` of any common-independent subset `I ⊆ L`. -/
def KMatroidLocalRatioConjecture.{u} (k : ℕ) : Prop :=
  ∀ {α : Type u} [DecidableEq α] (M : Fin k → Matroid α) (w : α → ℝ), (∀ x, 0 ≤ w x) →
    ∀ (L : List α), L.Nodup → (∀ i, ∀ e ∈ L, e ∈ (M i).E) →
      let st := runLocalRatio M w 1 ⊤ L
      ∃ T ⊆ st.mem, (∀ i, (M i).Indep (T : Set α)) ∧
        ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → (∀ i, (M i).Indep (I : Set α)) →
          ∑ e ∈ I, w e ≤ (k : ℝ) * ∑ x ∈ T, w x

/-- Unfolded characterization of `Papers.arxiv_2102_04348.KMatroidLocalRatioConjecture`. -/
lemma kMatroidLocalRatioConjecture_def.{u} (k : ℕ) :
    KMatroidLocalRatioConjecture.{u} k ↔
      ∀ {α : Type u} [DecidableEq α] (M : Fin k → Matroid α) (w : α → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (L : List α), L.Nodup → (∀ i, ∀ e ∈ L, e ∈ (M i).E) →
          let st := runLocalRatio M w 1 ⊤ L
          ∃ T ⊆ st.mem, (∀ i, (M i).Indep (T : Set α)) ∧
            ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → (∀ i, (M i).Indep (I : Set α)) →
              ∑ e ∈ I, w e ≤ (k : ℝ) * ∑ x ∈ T, w x := Iff.rfl

/-- Full open `k`-matroid local-ratio conjecture (`\ref{conj}`):
`KMatroidLocalRatioConjecture.{u} k` holds for every `k ≥ 1`. -/
def FullKMatroidLocalRatioConjecture.{u} : Prop :=
  ∀ k ≥ 1, KMatroidLocalRatioConjecture.{u} k

/-- Unfolded characterization of `Papers.arxiv_2102_04348.FullKMatroidLocalRatioConjecture`. -/
lemma fullKMatroidLocalRatioConjecture_def.{u} :
    FullKMatroidLocalRatioConjecture.{u} ↔ ∀ k ≥ 1, KMatroidLocalRatioConjecture.{u} k :=
  Iff.rfl

/-- Verification (under standard Lean axioms) of `KMatroidLocalRatioConjecture.{u} 1`: for a
single matroid, the protected threshold basis `st.protectedSet 0` is retained in `st.mem`,
independent in `M 0`, and exact optimal over independent subsets of `L`. -/
theorem kMatroidLocalRatioConjecture_one.{u} : KMatroidLocalRatioConjecture.{u} 1 := by
  intro α _ M w hw L hNodup hLE
  set st := runLocalRatio M w 1 ⊤ L
  have hinv := runLocalRatio_invariant M w le_rfl ⊤ hNodup hLE
  refine ⟨st.protectedSet 0, (hinv.basis_mem 0).subset, fun i ↦ ?_, fun I hIL hI ↦ ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (hinv.basis_mem 0).indep
  · have hsum_le_wMat : ∑ e ∈ I, w e ≤ ∑ e ∈ I, st.wMat 0 e := by
      refine Finset.sum_le_sum fun e heI ↦ ?_
      have he_seen : e ∈ st.seen := by
        change e ∈ (runLocalRatio M w 1 ⊤ L).seen
        rw [runLocalRatio_seen, List.mem_toFinset]
        exact hIL e heI
      have he_nl : ∀ i : Fin 1, e ∉ (M i).closure ∅ := fun i ↦
        ((M i).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
          ((hI i).subset_ground heI)).mpr
            (by simpa using (hI i).subset (singleton_subset_iff.mpr heI))
      have hle := hinv.w_le_alpha_mul_sum_wMat le_rfl he_seen he_nl
      simpa using hle
    have hopt := goodsubset_global_opt M w le_rfl ⊤ hNodup hLE 0 (hI 0) hIL
    have hacc_eq : ∑ x ∈ st.protectedSet 0, st.wMat 0 x = ∑ x ∈ st.protectedSet 0, w x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_acc : x ∈ st.accepted := (hinv.basis_accepted 0).subset hx
      have hsum := hinv.sum_wMat_accepted x hx_acc
      simpa using hsum
    norm_num
    exact hsum_le_wMat.trans (hopt.trans_eq hacc_eq)

/-- Verification (under standard Lean axioms) of `KMatroidLocalRatioConjecture.{u} 2`: reduces
directly to the two-matroid kernel `2`-approximation theorem. -/
theorem kMatroidLocalRatioConjecture_two.{u} : KMatroidLocalRatioConjecture.{u} 2 := by
  intro α _ M w hw L hNodup hLE
  have hM : twoMatroids (M 0) (M 1) = M := by
    funext i
    fin_cases i
    · exact twoMatroids_zero (M 0) (M 1)
    · exact twoMatroids_one (M 0) (M 1)
  have hLE' : ∀ e ∈ L, e ∈ (M 0).E ∧ e ∈ (M 1).E := fun e he ↦ ⟨hLE 0 e he, hLE 1 e he⟩
  obtain ⟨T, hTS, hT0, hT1, hbound⟩ := k2 (M 0) (M 1) w hNodup hLE'
  rw [runLocalRatioTwo_def, hM] at hTS
  refine ⟨T, hTS, fun i ↦ ?_, fun I hIL hI ↦ ?_⟩
  · fin_cases i
    · exact hT0
    · exact hT1
  · exact_mod_cast hbound I hIL (hI 0) (hI 1)

/-- Boundary refutation at `k = 0`: on `ULift.{u} (Fin 1)` with unit weight `1` and stream
`[ULift.up 0]`, the empty matroid family vacuously accepts `I = {ULift.up 0}` of weight
`1 > 0 * ∑ x ∈ T, w x`. -/
theorem not_kMatroidLocalRatioConjecture_zero.{u} : ¬ KMatroidLocalRatioConjecture.{u} 0 := by
  intro h
  obtain ⟨T, -, -, hbound⟩ := h (Fin.elim0 : Fin 0 → Matroid (ULift.{u} (Fin 1))) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) [ULift.up (0 : Fin 1)] (List.nodup_singleton (ULift.up (0 : Fin 1)))
    (fun i ↦ Fin.elim0 i)
  have hle := hbound ({ULift.up (0 : Fin 1)} : Finset (ULift.{u} (Fin 1)))
    (fun e he ↦ by simp_all) (fun i ↦ Fin.elim0 i)
  norm_num at hle

private def tightBlocks (k : ℕ) (i : Fin k) (x : Fin (k + 1)) : Set (Fin (k + 1)) :=
  if x = 0 then {(0 : Fin (k + 1)), i.succ} else if x = i.succ then ∅ else {x}

private lemma eq_of_mem_tightBlocks {k : ℕ} {i : Fin k} {x z : Fin (k + 1)}
    (hz : z ∈ tightBlocks k i x) :
    x = if z = 0 ∨ z = i.succ then 0 else z := by
  dsimp only [tightBlocks] at hz
  split_ifs at hz with hx0 hxi
  · subst hx0; rcases hz with rfl | rfl <;> simp
  · exact False.elim hz
  · have hzx : z = x := hz
    subst hzx
    simp [hx0, hxi]

private lemma tightBlocks_pairwiseDisjoint (k : ℕ) (i : Fin k) :
    Pairwise (Disjoint on tightBlocks k i) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro z hzx hzy
  exact hxy ((eq_of_mem_tightBlocks hzx).trans (eq_of_mem_tightBlocks hzy).symm)

private def tightM (k : ℕ) (i : Fin k) : Matroid (Fin (k + 1)) :=
  partitionMatroid Set.univ (tightBlocks k i) (fun _ ↦ 1) (tightBlocks_pairwiseDisjoint k i)

private lemma tightM_ground (k : ℕ) (i : Fin k) : (tightM k i).E = Set.univ := rfl

private lemma tightM_indep_iff {k : ℕ} {i : Fin k} {I : Set (Fin (k + 1))} :
    (tightM k i).Indep I ↔ ¬ ({(0 : Fin (k + 1)), i.succ} ⊆ I) := by
  have hcov : (Set.univ : Set (Fin (k + 1))) ⊆ ⋃ x, tightBlocks k i x := by
    intro z _
    by_cases hz : z = 0 ∨ z = i.succ
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      dsimp only [tightBlocks]
      simp [hz]
    · push Not at hz
      refine mem_iUnion.mpr ⟨z, ?_⟩
      dsimp only [tightBlocks]
      simp [hz.1, hz.2]
  dsimp only [tightM]
  rw [partitionMatroid_indep_iff_of_subset hcov]
  simp only [subset_univ, true_and]
  constructor
  · intro h hsub
    have h0 := h 0
    have hsub' : ({(0 : Fin (k + 1)), i.succ} : Set (Fin (k + 1))) ⊆ I ∩ tightBlocks k i 0 :=
      fun z hz ↦ ⟨hsub hz, by dsimp only [tightBlocks]; simp [hz]⟩
    have h2 : (2 : ℕ∞) ≤ (I ∩ tightBlocks k i 0).encard := by
      have hc := encard_le_encard hsub'
      rwa [encard_pair (Fin.succ_ne_zero i).symm] at hc
    exact absurd (h2.trans h0) (by decide)
  · intro h x
    dsimp only [tightBlocks]
    split_ifs with hx0 hxi
    · rw [Nat.cast_one, Set.encard_le_one_iff]
      rintro a b ⟨haI, haB⟩ ⟨hbI, hbB⟩
      rcases haB with rfl | rfl <;> rcases hbB with rfl | rfl
      · rfl
      · exact False.elim (h (insert_subset haI (singleton_subset_iff.mpr hbI)))
      · exact False.elim (h (insert_subset hbI (singleton_subset_iff.mpr haI)))
      · rfl
    · simp
    · rw [Nat.cast_one, Set.encard_le_one_iff]
      rintro a b ⟨_, haB⟩ ⟨_, hbB⟩
      exact (mem_singleton_iff.mp haB).trans (mem_singleton_iff.mp hbB).symm

private lemma tightM_notMem_closure_empty (k : ℕ) (i : Fin k) (e : Fin (k + 1)) :
    e ∉ (tightM k i).closure ∅ := by
  have hind : (tightM k i).Indep {e} := by
    rw [tightM_indep_iff]
    intro hsub
    have h0 : (0 : Fin (k + 1)) = e := mem_singleton_iff.mp (hsub (mem_insert 0 {i.succ}))
    have h1 : i.succ = e :=
      mem_singleton_iff.mp (hsub (mem_insert_of_mem 0 (mem_singleton i.succ)))
    exact Fin.succ_ne_zero i (h1.trans h0.symm)
  exact ((tightM k i).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (tightM_ground k i ▸ mem_univ e)).mpr (by simpa using hind)

private lemma tightM_runLocalRatioFrom_mem {k : ℕ}
    (L' : List (Fin (k + 1))) (hL' : ∀ e ∈ L', ∃ j : Fin k, e = j.succ)
    (st : LocalRatioState k (Fin (k + 1)))
    (hmem : st.mem = {0}) (hw : ∀ i : Fin k, st.wMat i 0 = 1) :
    (runLocalRatioFrom (tightM k) (fun _ ↦ 1) 1 ⊤ st L').mem = {0} := by
  induction L' generalizing st with
  | nil => exact hmem
  | cons e L' ih =>
    obtain ⟨j, rfl⟩ := hL' e (by simp)
    have hnot : ¬ LocalRatioAccepts (tightM k) (fun _ ↦ 1) 1 st j.succ := by
      rw [localRatioAccepts_iff, not_and, not_lt]
      intro _
      rw [one_mul]
      have hj_cl : j.succ ∈ (tightM k j).closure ({(0 : Fin (k + 1))} : Set (Fin (k + 1))) := by
        have h0_ind : (tightM k j).Indep ({(0 : Fin (k + 1))} : Set (Fin (k + 1))) := by
          rw [tightM_indep_iff]
          intro hsub
          exact Fin.succ_ne_zero j (mem_singleton_iff.mp
            (hsub (mem_insert_of_mem 0 (mem_singleton j.succ))))
        have h0j_dep : ¬ (tightM k j).Indep (insert j.succ ({(0 : Fin (k + 1))} : Set _)) := by
          rw [tightM_indep_iff]
          intro hnot
          exact hnot (insert_subset (mem_insert_of_mem j.succ (mem_singleton 0))
            (singleton_subset_iff.mpr (mem_insert j.succ {0})))
        exact by_contra fun hnc ↦ h0j_dep ((h0_ind.notMem_closure_iff_of_notMem
          (fun h ↦ Fin.succ_ne_zero j (mem_singleton_iff.mp h))
          (tightM_ground k j ▸ mem_univ j.succ)).mp hnc)
      have h1_le : 1 ≤ realThreshold (tightM k j) st.mem (st.wMat j) j.succ := by
        rw [le_realThreshold_iff (tightM_notMem_closure_empty k j j.succ) 1]
        refine Or.inr ((tightM k j).closure_mono ?_ hj_cl)
        intro f hf
        rw [mem_singleton_iff.mp hf]
        simp only [Finset.mem_coe, Finset.mem_filter, hmem, Finset.mem_singleton, hw j, le_refl,
          and_self]
      exact h1_le.trans (Finset.single_le_sum
        (fun i _ ↦ realThreshold_nonneg (tightM k i) st.mem (st.wMat i) j.succ)
        (Finset.mem_univ j))
    rw [runLocalRatioFrom_cons]
    refine ih (fun x hx ↦ hL' x (by simp [hx])) _ ?_ ?_
    · rw [localRatioStep_mem_of_not_accept hnot, hmem]
    · intro i
      rw [localRatioStep_wMat_of_ne _ _ _ _ _ (Fin.succ_ne_zero j).symm i, hw i]

/-- Tightness remark for the `k`-matroid local-ratio conjecture: for every `k ≥ 1`, there exist
`k` partition matroids on `Fin (k + 1)`, unit weights `w ≡ 1`, and a duplicate-free stream `L`
such that `runLocalRatio M w 1 ⊤ L` retains only `{0}` while an independent set of `k` elements
exists, so `st.mem` cannot contain better than a `k`-approximation (`c < k`). -/
theorem k_matroid_tightness_remark {k : ℕ} (hk : 1 ≤ k) :
    ∃ (M : Fin k → Matroid (Fin (k + 1))) (w : Fin (k + 1) → ℝ) (L : List (Fin (k + 1))),
      (∀ x, 0 ≤ w x) ∧ L.Nodup ∧ (∀ i, ∀ e ∈ L, e ∈ (M i).E) ∧
      let st := runLocalRatio M w 1 ⊤ L
      st.mem = {0} ∧
        ∃ I : Finset (Fin (k + 1)), (∀ e ∈ I, e ∈ L) ∧ (∀ i, (M i).Indep (I : Set (Fin (k + 1)))) ∧
          ∑ e ∈ I, w e = (k : ℝ) ∧
          ∀ T ⊆ st.mem, (∀ i, (M i).Indep (T : Set (Fin (k + 1)))) →
            ∀ c : ℝ, c < (k : ℝ) → c * ∑ x ∈ T, w x < ∑ e ∈ I, w e := by
  let w : Fin (k + 1) → ℝ := fun _ ↦ 1
  let L : List (Fin (k + 1)) := List.finRange (k + 1)
  refine ⟨tightM k, w, L, fun _ ↦ zero_le_one, List.nodup_finRange (k + 1),
    fun i e _ ↦ tightM_ground k i ▸ mem_univ e, ?_⟩
  have hL_eq : L = [0] ++ (List.finRange k).map Fin.succ := by
    dsimp only [L]
    rw [List.finRange_succ, List.singleton_append]
  have hacc0 : LocalRatioAccepts (tightM k) w 1 (LocalRatioState.empty k (Fin (k + 1))) 0 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ tightM_notMem_closure_empty k i 0, ?_⟩
    simp [realThreshold_empty, w]
  let st0 := runLocalRatio (tightM k) w 1 ⊤ [0]
  have hst0_eq :
      st0 = localRatioStep (tightM k) w 1 ⊤ (LocalRatioState.empty k (Fin (k + 1))) 0 := by
    dsimp only [st0]
    rw [← List.nil_append [0], runLocalRatio_snoc, runLocalRatio_nil]
  have hst0_mem : st0.mem = {0} := by
    rw [hst0_eq, localRatioStep_mem_top_of_accept hacc0, LocalRatioState.empty_mem, insert_empty_eq]
  have hst0_w : ∀ i : Fin k, st0.wMat i 0 = 1 := fun i ↦ by
    rw [hst0_eq, localRatioStep_wMat_self_of_accept hacc0 i]
    simp [realThreshold_empty, w]
  have hst_mem : (runLocalRatio (tightM k) w 1 ⊤ L).mem = {0} := by
    rw [hL_eq, runLocalRatio_append]
    refine tightM_runLocalRatioFrom_mem ((List.finRange k).map Fin.succ) ?_ st0 hst0_mem hst0_w
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact ⟨j, rfl⟩
  refine ⟨hst_mem, Finset.univ.erase (0 : Fin (k + 1)), fun e _ ↦ List.mem_finRange e, ?_, ?_, ?_⟩
  · intro i
    rw [tightM_indep_iff]
    intro hsub
    have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.erase (0 : Fin (k + 1)) := hsub (mem_insert 0 _)
    exact Finset.notMem_erase 0 Finset.univ h0
  · simp [w, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (k + 1)))]
  · intro T hT_sub _ c hc
    rw [hst_mem] at hT_sub
    have hT_le : ∑ x ∈ T, w x ≤ 1 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hT_sub
        (fun (_ : Fin (k + 1)) _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      simpa [w] using hsub
    have hsum_I : ∑ e ∈ Finset.univ.erase (0 : Fin (k + 1)), w e = (k : ℝ) := by
      simp [w, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (k + 1)))]
    rw [hsum_I]
    rcases le_or_gt c 0 with hc0 | hcpos
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hT_nn : 0 ≤ ∑ x ∈ T, w x := Finset.sum_nonneg fun _ _ ↦ zero_le_one
      nlinarith
    · nlinarith

end KMatroidConjecture

end Papers.arxiv_2102_04348
