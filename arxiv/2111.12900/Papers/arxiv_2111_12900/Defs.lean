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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.Loop
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for Matroid Property Problems and the Quantum Query Model

This module formalizes the preliminaries of Xiaowei Huang, Jingquan Luo, and Lvzhou Li,
*"Quantum Speedup and Limitations on Matroid Property Problems"* (`arXiv:2111.12900`, Section 2):

- **Section 2.1 (Matroid Theory, Definitions 1–14)**: bridges canonical
  `Mathlib.Combinatorics.Matroid` and `PaperLib.Combinatorics.Matroid` definitions (`Matroid`,
  `Indep`, `Dep`, `IsCircuit`, `IsLoop`, `rank`, `rk`, `IsBase`, `Loopless`, `IsPaving`,
  `closure`, `IsFlat`, `IsHyperplane`, `Spanning`, `IsIso`, `unifOn`, `freeOn`, `loopyOn`), and
  defines parallel elements (`IsParallel`), extended girth (`matroidGirth`),
  free/trivial/uniform/Eulerian matroids (`IsFreeMatroid`, `IsTrivialMatroid`, `IsUniformMatroid`,
  `IsEulerianMatroid`), and finite counting invariants (`circuitCount`, `baseCount`, `flatCount`,
  `hyperplaneCount`, `maxHyperplaneSize`).
- **Independence Oracle & Matroid Representation**: defines the bijection
  `finsetEquivFin n : Finset (Fin n) ≃ Fin (2 ^ n)` and the `2^n`-bit independence-oracle encoding
  `indepOracle M : Cslib.BitString (2 ^ n)`.
- **Section 2.2 (Quantum Query Model)**: defines bounded-error quantum query computation
  `ComputesWithError` directly on top of `Cslib.Quantum.run` and `Cslib.Quantum.measureProb` from
  `CslibFrontier.Computability.QueryComplexity.Quantum.Search`.
-/

public section

namespace Papers.arxiv_2111_12900

open Set

/-! ### Section 2.1: Matroid Theory Definitions and Characterizations -/

section MatroidDefs

variable {α : Type*} {M : Matroid α}

/-- Two distinct elements `e₁, e₂` of a matroid `M` are *parallel* if `{e₁, e₂}` is a circuit
of `M` (`main.tex`, Section 2.1, Definition 3). -/
def IsParallel (M : Matroid α) (e₁ e₂ : α) : Prop :=
  e₁ ≠ e₂ ∧ M.IsCircuit {e₁, e₂}

/-- The *girth* `matroidGirth M : ℕ∞` of a matroid `M` is the minimum cardinality of a circuit of
`M`, equal to `⊤` (`∞`) when `M` has no circuits (`main.tex`, Section 2.1, Definition 4). -/
noncomputable def matroidGirth (M : Matroid α) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k}

/-- Every circuit `C` of `M` has extended cardinality at least `matroidGirth M`. -/
theorem matroidGirth_le_of_isCircuit {C : Set α} (hC : M.IsCircuit C) :
    matroidGirth M ≤ C.encard :=
  sInf_le ⟨C, hC, rfl⟩

/-- Lower-bound characterization of `matroidGirth M`. -/
theorem le_matroidGirth_iff {q : ℕ∞} :
    q ≤ matroidGirth M ↔ ∀ ⦃C : Set α⦄, M.IsCircuit C → q ≤ C.encard := by
  rw [matroidGirth, le_sInf_iff]
  exact ⟨fun h C hC => h C.encard ⟨C, hC, rfl⟩, by rintro h _ ⟨C, hC, rfl⟩; exact h hC⟩

/-- In a finitary matroid `M`, `matroidGirth M = ⊤` iff `M` has no circuits. -/
theorem matroidGirth_eq_top_iff_forall_not_isCircuit [M.Finitary] :
    matroidGirth M = ⊤ ↔ ∀ C, ¬ M.IsCircuit C := by
  constructor
  · intro htop C hC
    have hle := matroidGirth_le_of_isCircuit hC
    rw [htop, top_le_iff, Set.encard_eq_top_iff] at hle
    exact hle hC.finite
  · intro h
    rw [matroidGirth, sInf_eq_top]
    rintro _ ⟨C, hC, rfl⟩
    exact (h C hC).elim

/-- In a finitary matroid `M`, `matroidGirth M = ⊤` iff the ground set `M.E` is independent. -/
theorem matroidGirth_eq_top_iff_indep_ground [M.Finitary] :
    matroidGirth M = ⊤ ↔ M.Indep M.E := by
  rw [matroidGirth_eq_top_iff_forall_not_isCircuit,
    Matroid.indep_iff_forall_subset_not_isCircuit Subset.rfl]
  exact ⟨fun h C _ => h C, fun h C hC => h C hC.subset_ground hC⟩

/-- If `matroidGirth M < ⊤`, there exists a finite circuit achieving `C.encard = matroidGirth M`. -/
theorem exists_isCircuit_encard_eq_matroidGirth (h : matroidGirth M < ⊤) :
    ∃ C, M.IsCircuit C ∧ C.Finite ∧ C.encard = matroidGirth M := by
  have hne : {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [matroidGirth, hemp, sInf_empty] at h
    exact lt_irrefl ⊤ h
  obtain ⟨C, hC, hEq⟩ := csInf_mem hne
  refine ⟨C, hC, ?_, hEq⟩
  rw [← Set.encard_lt_top_iff, hEq]
  exact h

/-- In a finite matroid `M`, for `k ≤ M.E.ncard`, `matroidGirth M ≤ k` iff there exists a dependent
subset of `M.E` of cardinality `k` (`main.tex`, proof of Theorem 6). -/
theorem matroidGirth_le_iff_exists_dep_ncard [M.Finite] {k : ℕ} (hk : k ≤ M.E.ncard) :
    matroidGirth M ≤ k ↔ ∃ S ⊆ M.E, S.ncard = k ∧ M.Dep S := by
  constructor
  · intro hle
    have hlt : matroidGirth M < ⊤ := hle.trans_lt (ENat.natCast_lt_top k)
    obtain ⟨C, hC, hCfin, hCeq⟩ := exists_isCircuit_encard_eq_matroidGirth hlt
    have hCcard : C.ncard ≤ k := by
      rw [← hCeq, ← hCfin.cast_ncard_eq] at hle
      exact Nat.cast_le.mp hle
    have hdiff : k - C.ncard ≤ (M.E \ C).ncard := by
      have hsum : C.ncard + (M.E \ C).ncard = M.E.ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_self_right hCfin M.ground_finite.sdiff,
          union_sdiff_cancel hC.subset_ground]
      omega
    obtain ⟨X, hXsub, hXcard⟩ := Set.exists_subset_card_eq (s := M.E \ C) hdiff
    have hXfin : X.Finite := M.ground_finite.sdiff.subset hXsub
    have hdisj : Disjoint C X := disjoint_sdiff_right.mono_right hXsub
    refine ⟨C ∪ X, union_subset hC.subset_ground (hXsub.trans sdiff_subset), ?_, ?_⟩
    · rw [Set.ncard_union_eq hdisj hCfin hXfin, hXcard]
      omega
    · exact hC.dep.superset subset_union_left
        (union_subset hC.subset_ground (hXsub.trans sdiff_subset))
  · rintro ⟨S, hSE, hScard, hSdep⟩
    obtain ⟨C, hCS, hC⟩ := hSdep.exists_isCircuit_subset
    have hSfin : S.Finite := M.ground_finite.subset hSE
    have hCfin : C.Finite := hSfin.subset hCS
    calc
      matroidGirth M ≤ C.encard := matroidGirth_le_of_isCircuit hC
      _ ≤ S.encard := Set.encard_le_encard hCS
      _ = k := by rw [← hSfin.cast_ncard_eq, hScard]

/-- A matroid `M` is *free* if its ground set `M.E` is its unique base
(`main.tex`, Section 2.1, Definition 7, ``). -/
def IsFreeMatroid (M : Matroid α) : Prop :=
  ∀ B, M.IsBase B ↔ B = M.E

/-- A matroid `M` is *trivial* if `∅` is its unique base
(`main.tex`, Section 2.1, Definition 7, ``). -/
def IsTrivialMatroid (M : Matroid α) : Prop :=
  ∀ B, M.IsBase B ↔ B = ∅

/-- A matroid `M` is *uniform* if there exists `r : ℕ` such that `M = Matroid.unifOn M.E r`
(`main.tex`, Section 2.1, Definition 9). -/
def IsUniformMatroid (M : Matroid α) : Prop :=
  ∃ r : ℕ, M = Matroid.unifOn M.E r

/-- Characterization of `IsUniformMatroid`. -/
theorem isUniformMatroid_iff : IsUniformMatroid M ↔ ∃ r : ℕ, M = Matroid.unifOn M.E r :=
  Iff.rfl

/-- A matroid `M` is *Eulerian* if its ground set `M.E` is a disjoint union of finitely many
circuits of `M` (`main.tex`, Section 2.1, Definition 14). -/
def IsEulerianMatroid (M : Matroid α) : Prop :=
  ∃ (p : ℕ) (C : Fin p → Set α),
    (∀ i, M.IsCircuit (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = M.E

/-- Characterization of `IsEulerianMatroid`. -/
theorem isEulerianMatroid_iff :
    IsEulerianMatroid M ↔
      ∃ (p : ℕ) (C : Fin p → Set α),
        (∀ i, M.IsCircuit (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = M.E :=
  Iff.rfl

/-- A matroid `M` is free if and only if `M = Matroid.freeOn M.E`. -/
theorem isFreeMatroid_iff_eq_freeOn : IsFreeMatroid M ↔ M = Matroid.freeOn M.E := by
  constructor
  · intro h
    refine Matroid.ext_isBase rfl fun B _ => ?_
    rw [h B, Matroid.freeOn_isBase_iff]
  · intro h B
    rw [h, Matroid.freeOn_isBase_iff, Matroid.freeOn_ground]

/-- A matroid `M` is trivial if and only if `M = Matroid.loopyOn M.E`. -/
theorem isTrivialMatroid_iff_eq_loopyOn : IsTrivialMatroid M ↔ M = Matroid.loopyOn M.E := by
  constructor
  · intro h
    refine Matroid.ext_isBase rfl fun B _ => ?_
    rw [h B, Matroid.loopyOn_isBase_iff]
  · intro h B
    rw [h, Matroid.loopyOn_isBase_iff]

/-- A matroid `M` is trivial if and only if every singleton `{e}` with `e ∈ M.E` is dependent
(`main.tex`, proof of Theorem 9, ``). -/
theorem isTrivialMatroid_iff_forall_singleton_dep :
    IsTrivialMatroid M ↔ ∀ e ∈ M.E, M.Dep {e} := by
  rw [isTrivialMatroid_iff_eq_loopyOn, Matroid.eq_loopyOn_iff_loops]
  simp only [and_true]
  constructor
  · intro h e he
    rw [Matroid.singleton_dep, Matroid.isLoop_iff, h]
    exact he
  · intro h
    refine Subset.antisymm M.loops_subset_ground fun e he => ?_
    rw [← Matroid.isLoop_iff, ← Matroid.singleton_dep]
    exact h e he

/-- A matroid `M` is trivial if and only if every singleton `{e}` with `e ∈ M.E` is not
independent. -/
theorem isTrivialMatroid_iff_forall_singleton_not_indep :
    IsTrivialMatroid M ↔ ∀ e ∈ M.E, ¬ M.Indep {e} := by
  rw [isTrivialMatroid_iff_forall_singleton_dep]
  refine forall₂_congr fun e he => ?_
  rw [Matroid.singleton_dep, Matroid.singleton_not_indep he]

/-- A matroid `M` is loopless if and only if every singleton `{e}` with `e ∈ M.E` is independent
(`main.tex`, Section 2.1, Definition 8, ``). -/
theorem loopless_iff_forall_singleton_indep :
    M.Loopless ↔ ∀ e ∈ M.E, M.Indep {e} := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  refine forall₂_congr fun e he => ?_
  rw [← Matroid.singleton_not_indep he, not_not]

/-- A finite matroid `M` is uniform if and only if there exists `r ≤ M.E.ncard` whose independent
sets are precisely the subsets of `M.E` of cardinality at most `r`
(`main.tex`, Section 2.1, Definition 9). -/
theorem isUniformMatroid_iff_exists_le_ncard [M.Finite] :
    IsUniformMatroid M ↔
      ∃ r ≤ M.E.ncard, ∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.ncard ≤ r := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨min r M.E.ncard, min_le_right _ _, fun I => ?_⟩
    rw [hr, Matroid.unifOn_indep_iff]
    constructor
    · rintro ⟨hIE, hcard⟩
      refine ⟨hIE, le_min ?_ ?_⟩
      · have hfin : I.Finite := M.ground_finite.subset hIE
        rw [← hfin.cast_ncard_eq] at hcard
        exact Nat.cast_le.mp hcard
      · exact Set.ncard_le_ncard hIE M.ground_finite
    · rintro ⟨hIE, hcard⟩
      refine ⟨hIE, ?_⟩
      have hfin : I.Finite := M.ground_finite.subset hIE
      rw [← hfin.cast_ncard_eq]
      exact Nat.cast_le.mpr (hcard.trans (min_le_left _ _))
  · rintro ⟨r, _, hI⟩
    refine ⟨r, Matroid.ext_indep rfl fun I _ => ?_⟩
    rw [hI, Matroid.unifOn_indep_iff]
    constructor
    · rintro ⟨hIE, hcard⟩
      refine ⟨hIE, ?_⟩
      have hfin : I.Finite := M.ground_finite.subset hIE
      rw [← hfin.cast_ncard_eq]
      exact Nat.cast_le.mpr hcard
    · rintro ⟨hIE, hcard⟩
      refine ⟨hIE, ?_⟩
      have hfin : I.Finite := M.ground_finite.subset hIE
      rw [← hfin.cast_ncard_eq] at hcard
      exact Nat.cast_le.mp hcard

/-- A finite matroid `M` is uniform if and only if every subset of `M.E` of cardinality `M.rank`
is independent (`main.tex`, proof of Theorem 5, ``). -/
theorem isUniformMatroid_iff_forall_rank_indep [M.Finite] :
    IsUniformMatroid M ↔ ∀ I ⊆ M.E, I.ncard = M.rank → M.Indep I := by
  constructor
  · rintro ⟨r, hr⟩ I hIE hcard
    rw [hr] at hcard ⊢
    rw [Matroid.unifOn_indep_iff]
    have hfin : I.Finite := M.ground_finite.subset hIE
    have hrk : (Matroid.unifOn M.E r).rank ≤ r := by
      rw [Matroid.rank_def, Matroid.unifOn_eRank_eq]
      exact ENat.toNat_le_of_le_natCast (min_le_right _ _)
    refine ⟨hIE, ?_⟩
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr (hcard.le.trans hrk)
  · intro hall
    rw [isUniformMatroid_iff_exists_le_ncard]
    have hrle : M.rank ≤ M.E.ncard := by
      simpa only [Matroid.rk_ground] using M.rk_le_ncard M.ground_finite
    refine ⟨M.rank, hrle, fun I => ?_⟩
    constructor
    · intro hI
      exact ⟨hI.subset_ground, hI.rk_eq_ncard ▸ M.rk_le_rank I⟩
    · rintro ⟨hIE, hcard⟩
      have hfinE : M.E.Finite := M.ground_finite
      have hfinI : I.Finite := hfinE.subset hIE
      have hdiff : M.rank - I.ncard ≤ (M.E \ I).ncard := by
        have hsum : I.ncard + (M.E \ I).ncard = M.E.ncard := by
          rw [← Set.ncard_union_eq disjoint_sdiff_self_right hfinI hfinE.sdiff,
            union_sdiff_cancel hIE]
        omega
      obtain ⟨J, hJsub, hJcard⟩ := Set.exists_subset_card_eq (s := M.E \ I) hdiff
      have hJfin : J.Finite := hfinE.sdiff.subset hJsub
      have hdisj : Disjoint I J := disjoint_sdiff_right.mono_right hJsub
      have hIJ_sub : I ∪ J ⊆ M.E := union_subset hIE (hJsub.trans sdiff_subset)
      have hIJ_card : (I ∪ J).ncard = M.rank := by
        rw [Set.ncard_union_eq hdisj hfinI hJfin, hJcard]
        omega
      exact (hall (I ∪ J) hIJ_sub hIJ_card).subset subset_union_left

/-- Every uniform matroid is paving (`main.tex`, Section 2.1, Definition 10). -/
theorem IsUniformMatroid.isPaving (hU : IsUniformMatroid M) : M.IsPaving := by
  rcases hU with ⟨r, hr⟩
  rw [hr]
  exact Matroid.isPaving_unifOn M.E r

/-- In a finite matroid `M`, `M.rank` equals the maximum cardinality of an independent subset of
`M.E` (`main.tex`, Section 2.1, Definition 5). -/
theorem rank_eq_max_indep_ncard [M.Finite] :
    (∀ I, M.Indep I → I.ncard ≤ M.rank) ∧ ∃ I, M.Indep I ∧ I.ncard = M.rank := by
  refine ⟨fun I hI => hI.rk_eq_ncard ▸ M.rk_le_rank I, ?_⟩
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact ⟨B, hB.indep, hB.ncard_eq_rank⟩

/-- In a finite matroid `M`, `M.rk S` equals the maximum cardinality of an independent subset of
`S` for every `S ⊆ M.E` (`main.tex`, Section 2.1, Definition 5). -/
theorem rk_eq_max_indep_ncard [M.Finite] {S : Set α} (hSE : S ⊆ M.E) :
    (∀ T ⊆ S, M.Indep T → T.ncard ≤ M.rk S) ∧ ∃ T ⊆ S, M.Indep T ∧ T.ncard = M.rk S := by
  refine ⟨fun T hTS hT => hT.rk_eq_ncard ▸ M.rk_mono hTS, ?_⟩
  obtain ⟨T, hT⟩ := M.exists_isBasis S hSE
  exact ⟨T, hT.subset, hT.indep, hT.rk_eq_ncard.symm⟩

/-- In a finite matroid `M`, the closure `M.closure X` of `X ⊆ M.E` is precisely
`{x ∈ M.E | M.rk (insert x X) = M.rk X}` (`main.tex`, Section 2.1, Definition 11). -/
theorem closure_eq_setOf_rk_insert [M.Finite] (X : Set α) :
    M.closure X = {x ∈ M.E | M.rk (insert x X) = M.rk X} := by
  ext x
  by_cases hx : x ∈ M.E
  · simp only [mem_ofPred_eq, hx, true_and]
    exact M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) hx
  · simp only [mem_ofPred_eq, hx, false_and, iff_false]
    exact fun h => hx (M.closure_subset_ground X h)

/-- In a finite matroid `M`, a subset `H` is a hyperplane if and only if `H` is a flat of rank
`M.rank - 1` (with `M.rank ≥ 1`, i.e., `M.rk H + 1 = M.rank`)
(`main.tex`, Section 2.1, Definition 12). -/
theorem isHyperplane_iff_isFlat_rk_add_one [M.Finite] {H : Set α} :
    M.IsHyperplane H ↔ M.IsFlat H ∧ M.rk H + 1 = M.rank :=
  M.isHyperplane_iff_rk_add_one_eq_rank

end MatroidDefs

/-! ### Finite Counting Invariants on `Fin n` -/

section CountingInvariants

/-- The number of circuits of a matroid `M` on `Fin n` (`main.tex`, Section 2.1 & Theorem 3). -/
noncomputable def circuitCount {n : ℕ} (M : Matroid (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n) => M.IsCircuit (C : Set (Fin n))).card

/-- The number of bases of a matroid `M` on `Fin n` (`main.tex`, Section 2.1 & Theorem 3). -/
noncomputable def baseCount {n : ℕ} (M : Matroid (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun B : Finset (Fin n) => M.IsBase (B : Set (Fin n))).card

/-- The number of flats of a matroid `M` on `Fin n` (`main.tex`, Section 2.1 & Theorem 3). -/
noncomputable def flatCount {n : ℕ} (M : Matroid (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun F : Finset (Fin n) => M.IsFlat (F : Set (Fin n))).card

/-- The number of hyperplanes of a matroid `M` on `Fin n` (`main.tex`, Section 2.1 & Theorem 3). -/
noncomputable def hyperplaneCount {n : ℕ} (M : Matroid (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun H : Finset (Fin n) => M.IsHyperplane (H : Set (Fin n))).card

/-- The maximum cardinality of a hyperplane of a matroid `M` on `Fin n`, or `0` if `M` has no
hyperplanes (`main.tex`, Section 3.1, proof of Theorem 3). -/
noncomputable def maxHyperplaneSize {n : ℕ} (M : Matroid (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun H : Finset (Fin n) => M.IsHyperplane (H : Set (Fin n))).sup
    Finset.card

/-- Compute `circuitCount M` from any finset characterizing the circuits of `M`. -/
theorem circuitCount_eq_card_of_iff {n : ℕ} {M : Matroid (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : ∀ C, C ∈ S ↔ M.IsCircuit (C : Set (Fin n))) : circuitCount M = S.card := by
  classical
  change (Finset.univ.filter fun C : Finset (Fin n) => M.IsCircuit (C : Set (Fin n))).card = S.card
  congr 1
  ext C
  simp [hS]

/-- Compute `baseCount M` from any finset characterizing the bases of `M`. -/
theorem baseCount_eq_card_of_iff {n : ℕ} {M : Matroid (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : ∀ B, B ∈ S ↔ M.IsBase (B : Set (Fin n))) : baseCount M = S.card := by
  classical
  change (Finset.univ.filter fun B : Finset (Fin n) => M.IsBase (B : Set (Fin n))).card = S.card
  congr 1
  ext B
  simp [hS]

/-- Compute `flatCount M` from any finset characterizing the flats of `M`. -/
theorem flatCount_eq_card_of_iff {n : ℕ} {M : Matroid (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : ∀ F, F ∈ S ↔ M.IsFlat (F : Set (Fin n))) : flatCount M = S.card := by
  classical
  change (Finset.univ.filter fun F : Finset (Fin n) => M.IsFlat (F : Set (Fin n))).card = S.card
  congr 1
  ext F
  simp [hS]

/-- Compute `hyperplaneCount M` from any finset characterizing the hyperplanes of `M`. -/
theorem hyperplaneCount_eq_card_of_iff {n : ℕ} {M : Matroid (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : ∀ H, H ∈ S ↔ M.IsHyperplane (H : Set (Fin n))) : hyperplaneCount M = S.card := by
  classical
  change (Finset.univ.filter fun H : Finset (Fin n) =>
    M.IsHyperplane (H : Set (Fin n))).card = S.card
  congr 1
  ext H
  simp [hS]

/-- Compute `maxHyperplaneSize M` from any finset characterizing the hyperplanes of `M`. -/
theorem maxHyperplaneSize_eq_sup_of_iff {n : ℕ} {M : Matroid (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : ∀ H, H ∈ S ↔ M.IsHyperplane (H : Set (Fin n))) :
    maxHyperplaneSize M = S.sup Finset.card := by
  classical
  change (Finset.univ.filter fun H : Finset (Fin n) =>
    M.IsHyperplane (H : Set (Fin n))).sup Finset.card = S.sup Finset.card
  congr 1
  ext H
  simp [hS]

end CountingInvariants

/-! ### Independence Oracle Encoding and Quantum Query Model -/

section OracleAndQueryModel

/-- Canonical equivalence between subsets of `Fin n` and indices in `Fin (2 ^ n)`. -/
noncomputable def finsetEquivFin (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The `2^n`-bit independence-oracle string `x(M) ∈ {0, 1}^{2^n}` of a matroid `M` on `Fin n`:
bit `i` is `true` if and only if the subset corresponding to `i` is independent in `M`
(`main.tex`, Section 2.1, Matroid Representation & Independence Oracle). -/
noncomputable def indepOracle {n : ℕ} (M : Matroid (Fin n)) : Cslib.BitString (2 ^ n) :=
  fun i => by
    classical
    exact decide (M.Indep ((finsetEquivFin n).symm i : Set (Fin n)))

/-- Bit `i` of `indepOracle M` is `true` iff `(finsetEquivFin n).symm i` is independent in `M`. -/
@[simp] theorem indepOracle_apply_eq_true {n : ℕ} (M : Matroid (Fin n)) (i : Fin (2 ^ n)) :
    indepOracle M i = true ↔ M.Indep ((finsetEquivFin n).symm i : Set (Fin n)) := by
  classical
  simp [indepOracle]

/-- Querying `indepOracle M` on the encoding of `S` returns `true` iff `S` is independent in `M`. -/
theorem indepOracle_finsetEquivFin_eq_true {n : ℕ} (M : Matroid (Fin n))
    (S : Finset (Fin n)) :
    indepOracle M (finsetEquivFin n S) = true ↔ M.Indep (S : Set (Fin n)) := by
  simp

/-- Boolean indicator of a predicate `P`, used to cast matroid decision problems to `Bool`. -/
noncomputable def propBool {α : Type*} (P : α → Prop) (a : α) : Bool := by
  classical
  exact decide (P a)

/-- `propBool P a = true` if and only if `P a` holds. -/
@[simp] theorem propBool_eq_true {α : Type*} (P : α → Prop) (a : α) :
    propBool P a = true ↔ P a := by
  classical
  simp [propBool]

/-- `propBool P a = false` if and only if `¬ P a`. -/
@[simp] theorem propBool_eq_false {α : Type*} (P : α → Prop) (a : α) :
    propBool P a = false ↔ ¬ P a := by
  classical
  simp [propBool]

/-- A `T`-query quantum algorithm `(U, ψ₀)` with workspace `W` and outcome decoder `out` computes
`f : α → β` on inputs satisfying `dom` (encoded into `N`-bit oracle strings by `enc`) with error
at most `ε` if `ψ₀` is a unit state and, for every `a` with `dom a`, measuring the final state
`Cslib.Quantum.run U ψ₀ (enc a) T` yields `f a` with probability at least `1 - ε`
(`main.tex`, Section 2.2.1, Quantum Query Model). -/
def ComputesWithError {N : ℕ} {W α β : Type*} [Fintype W] [DecidableEq β]
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    (ψ₀ : Cslib.Quantum.State N W) (T : ℕ)
    (out : Fin N × Bool × W → β)
    (dom : α → Prop) (enc : α → Cslib.BitString N) (f : α → β) (ε : ℝ) : Prop :=
  ‖ψ₀‖ = 1 ∧ ∀ a, dom a →
    1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (enc a) T)
      (Finset.univ.filter fun p => out p = f a)

/-- Characterization of `ComputesWithError`. -/
theorem computesWithError_iff {N : ℕ} {W α β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W}
    {ψ₀ : Cslib.Quantum.State N W} {T : ℕ}
    {out : Fin N × Bool × W → β}
    {dom : α → Prop} {enc : α → Cslib.BitString N} {f : α → β} {ε : ℝ} :
    ComputesWithError U ψ₀ T out dom enc f ε ↔
      ‖ψ₀‖ = 1 ∧ ∀ a, dom a →
        1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (enc a) T)
          (Finset.univ.filter fun p => out p = f a) :=
  Iff.rfl

/-- The initial state of a bounded-error quantum query algorithm is a unit vector. -/
theorem ComputesWithError.norm_init {N : ℕ} {W α β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W}
    {ψ₀ : Cslib.Quantum.State N W} {T : ℕ}
    {out : Fin N × Bool × W → β}
    {dom : α → Prop} {enc : α → Cslib.BitString N} {f : α → β} {ε : ℝ}
    (h : ComputesWithError U ψ₀ T out dom enc f ε) : ‖ψ₀‖ = 1 :=
  h.1

/-- Correctness probability bound of a bounded-error quantum query algorithm. -/
theorem ComputesWithError.prob_ge {N : ℕ} {W α β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W}
    {ψ₀ : Cslib.Quantum.State N W} {T : ℕ}
    {out : Fin N × Bool × W → β}
    {dom : α → Prop} {enc : α → Cslib.BitString N} {f : α → β} {ε : ℝ}
    (h : ComputesWithError U ψ₀ T out dom enc f ε) {a : α} (ha : dom a) :
    1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (enc a) T)
      (Finset.univ.filter fun p => out p = f a) :=
  h.2 a ha

/-- Specialization of `ComputesWithError` to functions on matroids `M : Matroid (Fin n)` with
ground set `M.E = Set.univ` accessed via the `2^n`-bit independence oracle `indepOracle`. -/
def ComputesMatroidFunc {n : ℕ} {W β : Type*} [Fintype W] [DecidableEq β]
    (U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    (ψ₀ : Cslib.Quantum.State (2 ^ n) W) (T : ℕ)
    (out : Fin (2 ^ n) × Bool × W → β)
    (f : Matroid (Fin n) → β) (ε : ℝ) : Prop :=
  ComputesWithError U ψ₀ T out (fun M : Matroid (Fin n) => M.E = Set.univ) indepOracle f ε

/-- Specialization of `ComputesMatroidFunc` to deciding a matroid property `P` on `Fin n`. -/
def DecidesMatroidProp {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    (ψ₀ : Cslib.Quantum.State (2 ^ n) W) (T : ℕ)
    (out : Fin (2 ^ n) × Bool × W → Bool)
    (P : Matroid (Fin n) → Prop) (ε : ℝ) : Prop :=
  ComputesMatroidFunc U ψ₀ T out (propBool P) ε

/-- Unfolding characterization of `ComputesMatroidFunc`. -/
theorem computesMatroidFunc_iff {n : ℕ} {W β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W}
    {ψ₀ : Cslib.Quantum.State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → β}
    {f : Matroid (Fin n) → β} {ε : ℝ} :
    ComputesMatroidFunc U ψ₀ T out f ε ↔
      ‖ψ₀‖ = 1 ∧ ∀ M : Matroid (Fin n), M.E = Set.univ →
        1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (indepOracle M) T)
          (Finset.univ.filter fun p => out p = f M) :=
  Iff.rfl

/-- Characterization of `DecidesMatroidProp`: the algorithm outputs `true` with probability at
least `1 - ε` on matroids satisfying `P` and `false` with probability at least `1 - ε` otherwise. -/
theorem decidesMatroidProp_iff {n : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W}
    {ψ₀ : Cslib.Quantum.State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool}
    {P : Matroid (Fin n) → Prop} {ε : ℝ} :
    DecidesMatroidProp U ψ₀ T out P ε ↔
      ‖ψ₀‖ = 1 ∧ ∀ M : Matroid (Fin n), M.E = Set.univ →
        (P M → 1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (indepOracle M) T)
          (Finset.univ.filter fun p => out p = true)) ∧
        (¬ P M → 1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (indepOracle M) T)
          (Finset.univ.filter fun p => out p = false)) := by
  constructor
  · rintro ⟨hψ, h⟩
    refine ⟨hψ, fun M hE => ⟨fun hP => ?_, fun hP => ?_⟩⟩
    · simpa only [(propBool_eq_true P M).mpr hP] using h M hE
    · simpa only [(propBool_eq_false P M).mpr hP] using h M hE
  · rintro ⟨hψ, h⟩
    refine ⟨hψ, fun M hE => ?_⟩
    by_cases hP : P M
    · simpa only [(propBool_eq_true P M).mpr hP] using (h M hE).1 hP
    · simpa only [(propBool_eq_false P M).mpr hP] using (h M hE).2 hP

end OracleAndQueryModel

end Papers.arxiv_2111_12900
