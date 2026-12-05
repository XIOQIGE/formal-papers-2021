module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12900.MatroidFamilies

import Mathlib.Data.Finset.Powerset

/-!
# Paving Characterizations, Facts 2–3, and Simple Separation Matroids

This module formalizes Facts 2 and 3 and the remaining matroid constructions from Sections 3.4–3.5
of `arXiv:2111.12900`:

- **Fact 2 (``)**: `exists_dep_ncard_rank_sub_one_of_isCircuit_le`,
  `isPaving_of_rank_le_one`, and `isPaving_iff_forall_card_rank_sub_one_indep`.
- **Fact 3 (``) and non-paving matroids `nonPavingMatroid`**
  (`M_A`, Section 3.4):
  - `fact_difference_in_string_combinatorial` (`1 ≤ r ≤ n`)
  - `fact_difference_in_string` (matroid form on sharp domain `2 ≤ r < n`)
  - `not_exists_matroid_bases_eq_pavingBaseFamily_of_boundary` &
    `pavingBaseFamily_boundary_witness` (boundary counterexample at `r = 1` and `r = n` where
    `B_A = ∅` cannot be the base family of any matroid, documented in `README.md`)
- **Trivial and loopless separation matroids** (Section 3.5): `singletonBaseMatroid` and
  `singleLoopRankOneMatroid`.
-/

public section

namespace Papers.arxiv_2111_12900

open Set

/-! ### Fact 2: Paving Matroid Characterization (Section 3.4) -/

section PavingFact

/-- **Fact 2** (`main.tex`, Section 3.4, ``):
in a finite matroid `M` of rank `r ≥ 2`, if there exists a circuit `C` with `|C| ≤ r - 2`, then
there exists a dependent subset `J ⊆ M.E` of cardinality `r - 1`. -/
theorem exists_dep_ncard_rank_sub_one_of_isCircuit_le {α : Type*} {M : Matroid α} [M.Finite]
    (hr : 2 ≤ M.rank) {C : Set α} (hC : M.IsCircuit C) (hCle : C.ncard ≤ M.rank - 2) :
    ∃ J ⊆ M.E, J.ncard = M.rank - 1 ∧ M.Dep J := by
  have hrle : M.rank ≤ M.E.ncard := by
    simpa only [Matroid.rk_ground] using M.rk_le_ncard M.ground_finite
  have hCfin : C.Finite := M.ground_finite.subset hC.subset_ground
  have hsum : C.ncard + (M.E \ C).ncard = M.E.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right hCfin M.ground_finite.sdiff,
      union_sdiff_cancel hC.subset_ground]
  have hdiff : M.rank - 1 - C.ncard ≤ (M.E \ C).ncard := by omega
  obtain ⟨X, hXsub, hXcard⟩ := Set.exists_subset_card_eq (s := M.E \ C) hdiff
  have hXfin : X.Finite := M.ground_finite.sdiff.subset hXsub
  have hdisj : Disjoint C X := disjoint_sdiff_right.mono_right hXsub
  have hJE : C ∪ X ⊆ M.E := union_subset hC.subset_ground (hXsub.trans sdiff_subset)
  refine ⟨C ∪ X, hJE, ?_, hC.dep.superset subset_union_left hJE⟩
  rw [Set.ncard_union_eq hdisj hCfin hXfin, hXcard]
  omega

/-- Every finite matroid of rank at most `1` is paving. -/
theorem isPaving_of_rank_le_one {α : Type*} {M : Matroid α} [M.Finite] (hr : M.rank ≤ 1) :
    M.IsPaving := by
  rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
  intro C hC
  have hCpos : 1 ≤ C.ncard :=
    (Set.ncard_pos (M.ground_finite.subset hC.subset_ground)).mpr hC.nonempty
  omega

/-- For a matroid `M` on `Fin n` with ground set `Set.univ` and rank `r ≥ 2`, `M` is paving if and
only if every `(r - 1)`-element subset of `Fin n` is independent
(`main.tex`, proof of Theorem 7, ``). -/
theorem isPaving_iff_forall_card_rank_sub_one_indep {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (hr : 2 ≤ M.rank) :
    M.IsPaving ↔ ∀ S : Finset (Fin n), S.card = M.rank - 1 → M.Indep (S : Set (Fin n)) := by
  constructor
  · intro hP S hS
    exact hP.indep_of_ncard_lt_rank (by rw [hE]; exact Set.subset_univ _) (Finset.finite_toSet S)
      (by rw [Set.ncard_coe_finset, hS]; omega)
  · intro hall
    rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
    intro C hC
    by_contra hlt
    push Not at hlt
    by_cases hCeq : C.ncard = M.rank - 1
    · set Cf := Set.Finite.toFinset (Set.toFinite C)
      have hCf_eq : (Cf : Set (Fin n)) = C := Set.Finite.coe_toFinset _
      have hcard : Cf.card = M.rank - 1 := by
        rw [← Set.ncard_coe_finset, hCf_eq]; exact hCeq
      exact hC.not_indep (hCf_eq ▸ hall Cf hcard)
    · have hCle : C.ncard ≤ M.rank - 2 := by omega
      obtain ⟨J, _, hJcard, hJdep⟩ := exists_dep_ncard_rank_sub_one_of_isCircuit_le hr hC hCle
      set Jf := Set.Finite.toFinset (Set.toFinite J)
      have hJf_eq : (Jf : Set (Fin n)) = J := Set.Finite.coe_toFinset _
      have hcard : Jf.card = M.rank - 1 := by
        rw [← Set.ncard_coe_finset, hJf_eq]; exact hJcard
      exact hJdep.not_indep (hJf_eq ▸ hall Jf hcard)

end PavingFact

/-! ### Fact 3 and Non-Paving Matroids `M_A` (Section 3.4) -/

section PavingLowerBoundConstructions

/-- The family `J_r = {J ⊆ Fin n | |J| = r}` (`main.tex`, Section 2.1, Notations). -/
def rSets (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard r (Finset.univ : Finset (Fin n))

/-- The family `J_A = {A ∪ {e} | e ∈ Fin n \ A}` (`main.tex`, Section 2.1, Notations). -/
def extSets {n : ℕ} (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ \ A).image (fun e => insert e A)

/-- The base family `B_A = J_r \ J_A` (`main.tex`, Section 3.4, Fact 3 & Theorem 8). -/
def pavingBaseFamily (n r : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  rSets n r \ extSets A

/-- **Fact 3 (combinatorial intersection bound for all `1 ≤ r ≤ n`)**
(`main.tex`, Section 3.4, ``):
for any `1 ≤ r ≤ n` and distinct `(r - 1)`-subsets `A ≠ C` of `Fin n`, at most one `r`-subset lies
in `J_A ∩ J_C`. -/
theorem fact_difference_in_string_combinatorial {n r : ℕ}
    {A C : Finset (Fin n)} (hA : A.card = r - 1) (hC : C.card = r - 1) (hne : A ≠ C) :
    (extSets A ∩ extSets C).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => ?_
  have hsub : ∀ S ∈ extSets A ∩ extSets C, S = A ∪ C := by
    intro S hS
    obtain ⟨hSA, hSC⟩ := Finset.mem_inter.mp hS
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hSA
    obtain ⟨e₂, _, hEq⟩ := Finset.mem_image.mp hSC
    have he₁A : e₁ ∉ A := (Finset.mem_sdiff.mp he₁).2
    have hAC_sub : A ∪ C ⊆ insert e₁ A :=
      Finset.union_subset (Finset.subset_insert e₁ A) (hEq ▸ Finset.subset_insert e₂ C)
    have hA_lt : A.card < (A ∪ C).card := by
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩)
      intro heq
      have hCA : C ⊆ A := heq ▸ Finset.subset_union_right
      exact hne (Finset.eq_of_subset_of_card_le hCA (by omega)).symm
    have hcard_le : (insert e₁ A).card ≤ (A ∪ C).card := by
      rw [Finset.card_insert_of_notMem he₁A, hA]; omega
    exact (Finset.eq_of_subset_of_card_le hAC_sub hcard_le).symm
  rw [hsub S₁ hS₁, hsub S₂ hS₂]

/-- Boundary counterexample to the matroid-existence clause of Fact 3 (`main.tex:774-788`) at
`r = 1` and `r = n`: for `r = 1` or `r = n` (with `1 ≤ r ≤ n` and `|A| = r - 1`), `B_A = ∅`, so no
matroid on `Fin n` has `B_A` as its collection of bases. -/
theorem not_exists_matroid_bases_eq_pavingBaseFamily_of_boundary {n r : ℕ}
    (hr1 : 1 ≤ r) (_hrn : r ≤ n) (hbd : r = 1 ∨ r = n)
    {A : Finset (Fin n)} (hA : A.card = r - 1) :
    pavingBaseFamily n r A = ∅ ∧
      ¬ ∃ M : Matroid (Fin n), M.E = Set.univ ∧
        ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ pavingBaseFamily n r A := by
  have hemp : pavingBaseFamily n r A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hSr, hSnA⟩ := Finset.mem_sdiff.mp hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hSr).2
    rcases hbd with rfl | rfl
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by simpa using hA)
      obtain ⟨e, heS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hSeq : S = insert e A := by
        rw [hA0]
        exact (Finset.card_eq_one.mp hScard).elim fun x hx => by
          have : e = x := Finset.mem_singleton.mp (hx ▸ heS)
          subst this; simpa using hx
      exact hSnA (Finset.mem_image.mpr ⟨e, by simp [hA0], hSeq.symm⟩)
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hA]
        omega : 0 < (Finset.univ \ A).card)
      have heA : e ∉ A := (Finset.mem_sdiff.mp he).2
      have hins_univ : insert e A = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem heA, hA]; simp; omega)
      exact hSnA (Finset.mem_image.mpr ⟨e, he, by rw [hins_univ, hSuniv]⟩)
  refine ⟨hemp, ?_⟩
  rintro ⟨M, _, hB⟩
  obtain ⟨B, hBbase⟩ := M.exists_isBase
  set Bf := Set.Finite.toFinset (Set.toFinite B)
  have hmem : Bf ∈ pavingBaseFamily n r A := (hB Bf).mp (by simpa [Bf] using hBbase)
  rw [hemp] at hmem
  exact Finset.notMem_empty Bf hmem

/-- Non-vacuity witness for the Fact 3 boundary counterexample (`n = 2, r = 2, A = {0}, C = {1}`):
distinct `(r - 1)`-sets satisfy all hypotheses of Fact 3 yet `B_A = ∅` determines no matroid. -/
theorem pavingBaseFamily_boundary_witness :
    let A : Finset (Fin 2) := {0}
    let C : Finset (Fin 2) := {1}
    A.card = 2 - 1 ∧ C.card = 2 - 1 ∧ A ≠ C ∧
      pavingBaseFamily 2 2 A = ∅ ∧
      ¬ ∃ M : Matroid (Fin 2), M.E = Set.univ ∧
        ∀ B : Finset (Fin 2), M.IsBase (B : Set (Fin 2)) ↔ B ∈ pavingBaseFamily 2 2 A := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact not_exists_matroid_bases_eq_pavingBaseFamily_of_boundary (n := 2) (r := 2)
    (by decide) (by decide) (Or.inr rfl) (by decide)

/-- The non-paving rank-`r` matroid `M_A` on `Fin n` with base family `B_A = J_r \ J_A`
(`2 ≤ r < n`, `|A| = r - 1`), whose independent sets are `{S ⊆ Fin n | |S| ≤ r ∧ ¬ A ⊆ S}`
(`main.tex`, Section 3.4, Fact 3 & proof of Theorem 8). -/
def nonPavingMatroid (n r : ℕ) (A : Finset (Fin n)) (hA : A.card = r - 1)
    (hr2 : 2 ≤ r) (_hrn : r < n) : Matroid (Fin n) :=
  mkFinMatroid (fun S : Finset (Fin n) => S.card ≤ r ∧ ¬ A ⊆ S)
    ⟨by simp, fun h => by
      have hc := Finset.card_le_card h
      simp [hA] at hc
      omega⟩
    (fun I J ⟨hJr, hJn⟩ hIJ =>
      ⟨(Finset.card_le_card hIJ).trans hJr, fun hAI => hJn (hAI.trans hIJ)⟩)
    (fun I J ⟨hIr, hIn⟩ ⟨hJr, hJn⟩ hlt => by
      obtain ⟨e₁, he₁J, he₁I⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      by_cases h1 : ¬ A ⊆ insert e₁ I
      · exact ⟨e₁, he₁J, he₁I, by rw [Finset.card_insert_of_notMem he₁I]; omega, h1⟩
      · push Not at h1
        have hnotSub : ¬ J ⊆ insert e₁ I := by
          intro hsub
          have heq : J = insert e₁ I := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_insert_of_notMem he₁I]; omega)
          exact hJn (heq ▸ h1)
        obtain ⟨e₂, he₂J, he₂not⟩ := Finset.not_subset.mp hnotSub
        have he₂I : e₂ ∉ I := fun h => he₂not (Finset.mem_insert_of_mem h)
        refine ⟨e₂, he₂J, he₂I, by rw [Finset.card_insert_of_notMem he₂I]; omega, fun h2 => ?_⟩
        have he₁A : e₁ ∈ A := by
          by_contra hnot
          exact hIn fun a ha => by
            rcases Finset.mem_insert.mp (h1 ha) with rfl | haI
            · exact (hnot ha).elim
            · exact haI
        rcases Finset.mem_insert.mp (h2 he₁A) with rfl | he₁I'
        · exact he₂not (Finset.mem_insert_self e₁ I)
        · exact he₁I he₁I')

/-- The ground set of `M_A` is `Set.univ`. -/
@[simp] theorem nonPavingMatroid_ground {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) :
    (nonPavingMatroid n r A hA hr2 hrn).E = Set.univ :=
  mkFinMatroid_ground _ _ _ _

/-- A finset `S` is independent in `M_A` iff `|S| ≤ r` and `¬ A ⊆ S`. -/
theorem nonPavingMatroid_indep_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) (S : Finset (Fin n)) :
    (nonPavingMatroid n r A hA hr2 hrn).Indep (S : Set (Fin n)) ↔ S.card ≤ r ∧ ¬ A ⊆ S :=
  mkFinMatroid_indep_finset_iff _ _ _ _ S

/-- The bases of `M_A` are precisely `pavingBaseFamily n r A = J_r \ J_A`. -/
theorem nonPavingMatroid_isBase_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) (B : Finset (Fin n)) :
    (nonPavingMatroid n r A hA hr2 hrn).IsBase (B : Set (Fin n)) ↔
      B ∈ pavingBaseFamily n r A := by
  have hpav_iff : B ∈ pavingBaseFamily n r A ↔ B.card = r ∧ ¬ A ⊆ B := by
    simp only [pavingBaseFamily, rSets, extSets, Finset.mem_sdiff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hBcard, hnot⟩
      refine ⟨hBcard, fun hAB => ?_⟩
      obtain ⟨e, heB, heA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : A.card < B.card)
      refine hnot ⟨e, ⟨Finset.mem_univ e, heA⟩, ?_⟩
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset heB hAB)
        (by rw [Finset.card_insert_of_notMem heA, hA, hBcard]; omega)
    · rintro ⟨hBcard, hnot⟩
      refine ⟨hBcard, ?_⟩
      rintro ⟨e, _, rfl⟩
      exact hnot (Finset.subset_insert e A)
  rw [hpav_iff, isBase_finset_iff, nonPavingMatroid_indep_finset_iff]
  constructor
  · rintro ⟨⟨hBr, hBnA⟩, hmax⟩
    refine ⟨?_, hBnA⟩
    by_contra hlt
    have hBlt : B.card < r := Nat.lt_of_le_of_ne hBr hlt
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hBnA
    have hcompl_pos : 0 < (Finset.univ \ insert a B).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem haB]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcompl_pos
    have henot : e ∉ insert a B := (Finset.mem_sdiff.mp he).2
    have hea : e ≠ a := fun h => henot (h ▸ Finset.mem_insert_self a B)
    have heB : e ∉ B := fun h => henot (Finset.mem_insert_of_mem h)
    refine hmax e heB ?_
    rw [nonPavingMatroid_indep_finset_iff]
    refine ⟨by rw [Finset.card_insert_of_notMem heB]; omega, fun hsub => ?_⟩
    rcases Finset.mem_insert.mp (hsub haA) with rfl | haB'
    · exact hea rfl
    · exact haB haB'
  · rintro ⟨hBr, hBnA⟩
    refine ⟨⟨hBr.le, hBnA⟩, fun e heB hins => ?_⟩
    rw [nonPavingMatroid_indep_finset_iff, Finset.card_insert_of_notMem heB] at hins
    omega

/-- The rank of `M_A` is `r`. -/
theorem nonPavingMatroid_rank {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) :
    (nonPavingMatroid n r A hA hr2 hrn).rank = r := by
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hcompl : r ≤ (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcompl
  have haB : a ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hBnA : ¬ A ⊆ B := fun h => haB (h haA)
  have hBbase : (nonPavingMatroid n r A hA hr2 hrn).IsBase (B : Set (Fin n)) := by
    rw [nonPavingMatroid_isBase_finset_iff]
    simp only [pavingBaseFamily, rSets, extSets, Finset.mem_sdiff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_image]
    refine ⟨hBcard, ?_⟩
    rintro ⟨e, _, rfl⟩
    exact hBnA (Finset.subset_insert e A)
  have hnc := hBbase.ncard_eq_rank
  rw [Set.ncard_coe_finset, hBcard] at hnc
  exact hnc.symm

/-- `M_A` is not a paving matroid. -/
theorem nonPavingMatroid_not_isPaving {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) :
    ¬ (nonPavingMatroid n r A hA hr2 hrn).IsPaving := by
  rw [isPaving_iff_forall_card_rank_sub_one_indep (nonPavingMatroid_ground hA hr2 hrn)
    (by rw [nonPavingMatroid_rank]; exact hr2)]
  intro hall
  have hind := hall A (by rw [nonPavingMatroid_rank, hA])
  exact ((nonPavingMatroid_indep_finset_iff hA hr2 hrn A).mp hind).2 (Finset.Subset.refl A)

/-- **Fact 3 (matroid form, sharp domain `2 ≤ r < n`)**
(`main.tex`, Section 3.4, ``):
for `2 ≤ r < n` and distinct `(r - 1)`-subsets `A ≠ C`, the rank-`r` matroids `M_A` and `M_C`
determined by base families `B_A` and `B_C` have at most one `r`-subset `S` where both
independence oracles return `false`. -/
theorem fact_difference_in_string {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r < n)
    {A C : Finset (Fin n)} (hA : A.card = r - 1) (hC : C.card = r - 1) (hne : A ≠ C) :
    ((rSets n r).filter fun S =>
      indepOracle (nonPavingMatroid n r A hA hr2 hrn) (finsetEquivFin n S) = false ∧
      indepOracle (nonPavingMatroid n r C hC hr2 hrn) (finsetEquivFin n S) = false).card ≤ 1 := by
  have hsub : ((rSets n r).filter fun S =>
      indepOracle (nonPavingMatroid n r A hA hr2 hrn) (finsetEquivFin n S) = false ∧
      indepOracle (nonPavingMatroid n r C hC hr2 hrn) (finsetEquivFin n S) = false) ⊆
      extSets A ∩ extSets C := by
    intro S hS
    obtain ⟨hSr, hFA, hFC⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hSr).2
    have hnotA : ¬ (nonPavingMatroid n r A hA hr2 hrn).Indep (S : Set (Fin n)) := by
      rw [← indepOracle_finsetEquivFin_eq_true, hFA]; decide
    have hnotC : ¬ (nonPavingMatroid n r C hC hr2 hrn).Indep (S : Set (Fin n)) := by
      rw [← indepOracle_finsetEquivFin_eq_true, hFC]; decide
    rw [nonPavingMatroid_indep_finset_iff] at hnotA hnotC
    have hAS : A ⊆ S := by by_contra h; exact hnotA ⟨hScard.le, h⟩
    have hCS : C ⊆ S := by by_contra h; exact hnotC ⟨hScard.le, h⟩
    have hmem_ext : ∀ D : Finset (Fin n), D.card = r - 1 → D ⊆ S → S ∈ extSets D := by
      intro D hD hDS
      obtain ⟨e, heS, heD⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : D.card < S.card)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heD⟩,
        Finset.eq_of_subset_of_card_le (Finset.insert_subset heS hDS)
          (by rw [Finset.card_insert_of_notMem heD, hD, hScard]; omega)⟩
    exact Finset.mem_inter.mpr ⟨hmem_ext A hA hAS, hmem_ext C hC hCS⟩
  exact (Finset.card_le_card hsub).trans (fact_difference_in_string_combinatorial hA hC hne)

/-- `indepOracle (U_{r,n})` and `indepOracle (M_A)` differ at bit `i` iff the encoded subset `S`
satisfies `A ⊆ S` and `|S| ≤ r`. -/
theorem indepOracle_nonPavingMatroid_ne_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r - 1) (hr2 : 2 ≤ r) (hrn : r < n) (i : Fin (2 ^ n)) :
    indepOracle (uniformMatroid n r) i ≠
      indepOracle (nonPavingMatroid n r A hA hr2 hrn) i ↔
      A ⊆ (finsetEquivFin n).symm i ∧ ((finsetEquivFin n).symm i).card ≤ r := by
  set S := (finsetEquivFin n).symm i
  have h1 : indepOracle (uniformMatroid n r) i = true ↔ S.card ≤ r := by
    rw [indepOracle_apply_eq_true, uniformMatroid_indep_finset_iff]
  have h2 : indepOracle (nonPavingMatroid n r A hA hr2 hrn) i = true ↔ S.card ≤ r ∧ ¬ A ⊆ S := by
    rw [indepOracle_apply_eq_true, nonPavingMatroid_indep_finset_iff]
  constructor
  · intro hne
    by_contra hnot
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    exact ⟨fun hcard => ⟨hcard, fun hAS => hnot ⟨hAS, hcard⟩⟩, And.left⟩
  · rintro ⟨hAS, hcard⟩ heq
    have ht : indepOracle (uniformMatroid n r) i = true := h1.mpr hcard
    rw [heq, h2] at ht
    exact ht.2 hAS

end PavingLowerBoundConstructions

/-! ### Trivial and Loopless Lower-Bound Matroids (Section 3.5) -/

section TrivialAndLooplessConstructions

/-- The rank-1 matroid on `Fin n` whose unique base is `{e}`: not trivial, and its independence
oracle differs from `loopyOn Set.univ` only at `{e}`. -/
def singletonBaseMatroid {n : ℕ} (e : Fin n) : Matroid (Fin n) :=
  Matroid.uniqueBaseOn {e} Set.univ

/-- The ground set of `singletonBaseMatroid e` is `Set.univ`. -/
@[simp] theorem singletonBaseMatroid_ground {n : ℕ} (e : Fin n) :
    (singletonBaseMatroid e).E = Set.univ := by
  rfl

/-- A finset `S` is independent in `singletonBaseMatroid e` iff `S = ∅` or `S = {e}`. -/
theorem singletonBaseMatroid_indep_finset_iff {n : ℕ} (e : Fin n) (S : Finset (Fin n)) :
    (singletonBaseMatroid e).Indep (S : Set (Fin n)) ↔ S = ∅ ∨ S = {e} := by
  rw [singletonBaseMatroid, Matroid.uniqueBaseOn_indep_iff (Set.subset_univ _),
    ← Finset.coe_singleton, Finset.coe_subset, Finset.subset_singleton_iff]

/-- `singletonBaseMatroid e` is not trivial. -/
theorem singletonBaseMatroid_not_trivial {n : ℕ} (e : Fin n) :
    ¬ IsTrivialMatroid (singletonBaseMatroid e) := by
  rw [isTrivialMatroid_iff_forall_singleton_not_indep]
  intro h
  have hind : (singletonBaseMatroid e).Indep (({e} : Finset (Fin n)) : Set (Fin n)) :=
    (singletonBaseMatroid_indep_finset_iff e {e}).mpr (Or.inr rfl)
  rw [Finset.coe_singleton] at hind
  exact h e (by simp) hind

/-- `indepOracle (loopyOn Set.univ)` and `indepOracle (singletonBaseMatroid e)` differ only at
`{e}`. -/
theorem indepOracle_singletonBaseMatroid_ne_iff {n : ℕ} (e : Fin n) (i : Fin (2 ^ n)) :
    indepOracle (Matroid.loopyOn (Set.univ : Set (Fin n))) i ≠
      indepOracle (singletonBaseMatroid e) i ↔ (finsetEquivFin n).symm i = {e} := by
  set S := (finsetEquivFin n).symm i
  have h1 : indepOracle (Matroid.loopyOn (Set.univ : Set (Fin n))) i = true ↔ S = ∅ := by
    rw [indepOracle_apply_eq_true, Matroid.loopyOn_indep_iff, Finset.coe_eq_empty]
  have h2 : indepOracle (singletonBaseMatroid e) i = true ↔ S = ∅ ∨ S = {e} := by
    rw [indepOracle_apply_eq_true, singletonBaseMatroid_indep_finset_iff]
  constructor
  · intro hne
    by_contra hSe
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    simp [hSe]
  · intro hSe heq
    have ht : indepOracle (singletonBaseMatroid e) i = true := h2.mpr (Or.inr hSe)
    rw [← heq, h1] at ht
    rw [ht] at hSe
    exact (Finset.singleton_ne_empty e) hSe.symm

/-- The matroid on `Fin n` whose independent sets are `∅` and all singletons `{v}` for `v ≠ e`:
not loopless, and its independence oracle differs from `U_{1,n}` only at `{e}`. -/
def singleLoopRankOneMatroid {n : ℕ} (e : Fin n) : Matroid (Fin n) :=
  mkFinMatroid (fun S : Finset (Fin n) => S.card ≤ 1 ∧ e ∉ S)
    ⟨by simp, by simp⟩
    (fun I J ⟨hJ1, heJ⟩ hIJ => ⟨(Finset.card_le_card hIJ).trans hJ1, fun h => heJ (hIJ h)⟩)
    (fun I J ⟨_, _⟩ ⟨hJ1, heJ⟩ hlt => by
      have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI0
      obtain ⟨v, hvJ⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      exact ⟨v, hvJ, Finset.notMem_empty v, by simp, by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
        exact fun h => heJ (h ▸ hvJ)⟩)

/-- The ground set of `singleLoopRankOneMatroid e` is `Set.univ`. -/
@[simp] theorem singleLoopRankOneMatroid_ground {n : ℕ} (e : Fin n) :
    (singleLoopRankOneMatroid e).E = Set.univ :=
  mkFinMatroid_ground _ _ _ _

/-- A finset `S` is independent in `singleLoopRankOneMatroid e` iff `|S| ≤ 1` and `e ∉ S`. -/
theorem singleLoopRankOneMatroid_indep_finset_iff {n : ℕ} (e : Fin n) (S : Finset (Fin n)) :
    (singleLoopRankOneMatroid e).Indep (S : Set (Fin n)) ↔ S.card ≤ 1 ∧ e ∉ S :=
  mkFinMatroid_indep_finset_iff _ _ _ _ S

/-- `singleLoopRankOneMatroid e` is not loopless. -/
theorem singleLoopRankOneMatroid_not_loopless {n : ℕ} (e : Fin n) :
    ¬ (singleLoopRankOneMatroid e).Loopless := by
  rw [loopless_iff_forall_singleton_indep]
  intro h
  have hind := h e (by simp)
  rw [← Finset.coe_singleton, singleLoopRankOneMatroid_indep_finset_iff] at hind
  exact hind.2 (Finset.mem_singleton_self e)

/-- `U_{1,n}` is loopless. -/
theorem uniformMatroid_one_loopless (n : ℕ) : (uniformMatroid n 1).Loopless := by
  rw [loopless_iff_forall_singleton_indep]
  intro e _
  rw [← Finset.coe_singleton, uniformMatroid_indep_finset_iff]
  simp

/-- `indepOracle (U_{1,n})` and `indepOracle (singleLoopRankOneMatroid e)` differ only at `{e}`. -/
theorem indepOracle_singleLoopRankOneMatroid_ne_iff {n : ℕ} (e : Fin n) (i : Fin (2 ^ n)) :
    indepOracle (uniformMatroid n 1) i ≠ indepOracle (singleLoopRankOneMatroid e) i ↔
      (finsetEquivFin n).symm i = {e} := by
  set S := (finsetEquivFin n).symm i
  have h1 : indepOracle (uniformMatroid n 1) i = true ↔ S.card ≤ 1 := by
    rw [indepOracle_apply_eq_true, uniformMatroid_indep_finset_iff]
  have h2 : indepOracle (singleLoopRankOneMatroid e) i = true ↔ S.card ≤ 1 ∧ e ∉ S := by
    rw [indepOracle_apply_eq_true, singleLoopRankOneMatroid_indep_finset_iff]
  constructor
  · intro hne
    by_contra hSe
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    refine ⟨fun h1S => ⟨h1S, fun heS => hSe ?_⟩, And.left⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr heS)
      (by simpa using h1S)).symm
  · intro hSe heq
    have ht : indepOracle (uniformMatroid n 1) i = true := h1.mpr (by rw [hSe]; simp)
    rw [heq, h2] at ht
    exact ht.2 (by rw [hSe]; simp)

end TrivialAndLooplessConstructions

end Papers.arxiv_2111_12900
