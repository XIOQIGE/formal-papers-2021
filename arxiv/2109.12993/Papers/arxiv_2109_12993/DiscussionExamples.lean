module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeRealizations
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2109_12993.Defs

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Special Color-Degree Matrices (Sections 3 and 5)

Formalization of the Section 3 monochromatic-forest counterexample (`main.tex:364-409`) and the
Section 5 special color-degree matrix and caterpillar counterexamples $C_1, C_2$
(`main.tex:818-890`, Figures `fig:3232cat` and `fig:3322cat`) of Uroš Čibej, Aaron Li, István
Miklós, Sohaib Nasir, and Varun Srikanth, *Constructing bounded degree graphs with prescribed degree
and neighbor degree sequences* (`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Section 3 monochromatic-forest counterexample (`main.tex:364-409`)**:
  - `sec3CounterexampleEnsemble`: 4-vertex ensemble with partitions `(3, 2)`, `(3, 2)`, `(3)`, and
    `(2, 2, 1)`.
  - `isForestRealizable_sec3Counterexample_mono`: every monochromatic degree sequence
    `monoDegSeq i sec3CounterexampleEnsemble` is forest-realizable.
  - `isBipartiteForestRealizable_sec3Counterexample`: every off-diagonal bipartite degree sequence
    `(bipartiteDegLeft i j sec3CounterexampleEnsemble, bipartiteDegRight i j ...)` (`i ≠ j`) is
    bipartite-forest-realizable.
  - `multiChromaticDegSeq_sec3Counterexample`, `not_isForestRealizable_multiChromatic_sec3`:
    for `I = {s(2, 2), s(2, 3)}`, `multiChromaticDegSeq I ... = ![2, 2, 0, 2]` which is not
    forest-realizable.
  - `sec3PawGraph`, `isSimpleEnsembleRealization_sec3PawGraph`,
    `unique_simpleRealization_sec3Counterexample`,
    `not_isForestEnsembleRealizable_sec3Counterexample`:
    `sec3PawGraph` is the unique simple realization of `sec3CounterexampleEnsemble`, and since it
    contains the triangle `0 - 1 - 3 - 0`, the ensemble has no forest realization.
- **Section 5 special color-degree matrix & caterpillar counterexamples (`main.tex:818-890`)**:
  - `specialColorDegreeMatrix`: the `orderedColorPairs Δ × V` matrix with entry
    `chromaticDeg c.1.1 c.1.2 (S l)`.
  - `specialColorDegreeMatrix_disjoint_colors`: disjoint color rows cannot both be nonzero in the
    same column.
  - `caterpillarC1`, `isCaterpillar_caterpillarC1`, `specialColorDegreeMatrix_caterpillarC1`:
    the 8-vertex caterpillar $C_1$ (`fig:3232cat`) and exact verification of its `6 × 8` special
    color-degree matrix `M`.
  - `c2PlainSubgraph`, `c2DashedSubgraph`, `c2DottedSubgraph`, `caterpillarC2`,
    `pairwiseDisjoint_c2Subgraphs`, `c2PlainSubgraph_deg`, `c2DashedSubgraph_deg`,
    `c2DottedSubgraph_deg`, `isBipartite_c2DottedSubgraph`,
    `not_forced_bipartite_c2DottedSubgraph`, `isCaterpillar_caterpillarC2`,
    `not_isSimpleEnsembleRealization_caterpillarC2`, `monoSimpleSubgraph_caterpillarC2_22_ne_bot`,
    `monoSimpleSubgraph_caterpillarC2_33_ne_bot`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`):
- Section 3 counterexample (`main.tex:364-409`): `sec3CounterexampleEnsemble`,
  `isForestRealizable_sec3Counterexample_mono`, `isBipartiteForestRealizable_sec3Counterexample`,
  `sec3PawGraph`, `unique_simpleRealization_sec3Counterexample`,
  `not_isForestEnsembleRealizable_sec3Counterexample`, `multiChromaticDegSeq_sec3Counterexample`,
  `not_isForestRealizable_multiChromatic_sec3`.
- Section 5 (`main.tex:818-890`, Figs. `fig:3232cat`, `fig:3322cat`): `specialColorDegreeMatrix`,
  `specialColorDegreeMatrix_disjoint_colors`, `caterpillarC1`, `isCaterpillar_caterpillarC1`,
  `specialColorDegreeMatrix_caterpillarC1`, `c2PlainSubgraph`, `c2DashedSubgraph`,
  `c2DottedSubgraph`, `caterpillarC2`, `isCaterpillar_caterpillarC2`,
  `not_isSimpleEnsembleRealization_caterpillarC2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Sym2 Matrix

/-! ### 1. Section 3 Monochromatic-Forest Counterexample (`main.tex:364-409`) -/

section Sec3Counterexample

private def stubStar32 : StubStar := ⟨{3, 2}, fun x hx ↦ by simp at hx; omega⟩
private def stubStar3 : StubStar := ⟨{3}, fun x hx ↦ by simp at hx; omega⟩
private def stubStar221 : StubStar := ⟨{2, 2, 1}, fun x hx ↦ by simp at hx; omega⟩

@[simp] private lemma stubStar32_labels : stubStar32.labels = {3, 2} := (rfl)
@[simp] private lemma stubStar3_labels : stubStar3.labels = {3} := (rfl)
@[simp] private lemma stubStar221_labels : stubStar221.labels = {2, 2, 1} := (rfl)

@[simp] private lemma stubStar32_deg : stubStar32.degree = 2 := by
  rw [StubStar.degree_def, stubStar32_labels]; decide
@[simp] private lemma stubStar3_deg : stubStar3.degree = 1 := by
  rw [StubStar.degree_def, stubStar3_labels]; decide
@[simp] private lemma stubStar221_deg : stubStar221.degree = 3 := by
  rw [StubStar.degree_def, stubStar221_labels]; decide

@[simp] private lemma stubStar32_count (j : ℕ) :
    stubStar32.count j = (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0) := by
  rw [StubStar.count_def, stubStar32_labels]
  change Multiset.count j (3 ::ₘ {2}) = _
  rw [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

@[simp] private lemma stubStar3_count (j : ℕ) :
    stubStar3.count j = if j = 3 then 1 else 0 := by
  rw [StubStar.count_def, stubStar3_labels, Multiset.count_singleton]

@[simp] private lemma stubStar221_count (j : ℕ) :
    stubStar221.count j =
      (if j = 2 then 2 else 0) + (if j = 1 then 1 else 0) := by
  rw [StubStar.count_def, stubStar221_labels]
  change Multiset.count j (2 ::ₘ 2 ::ₘ {1}) = _
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

/-- Section 3 counterexample ensemble `S₁, ..., S₄` (`main.tex:364-366`), 0-indexed on `Fin 4`
with stub partitions `(3, 2)`, `(3, 2)`, `(3)`, and `(2, 2, 1)`. -/
def sec3CounterexampleEnsemble : Fin 4 → StubStar
  | 0 => stubStar32
  | 1 => stubStar32
  | 2 => stubStar3
  | 3 => stubStar221

@[simp] theorem sec3CounterexampleEnsemble_0 :
    (sec3CounterexampleEnsemble 0).labels = {3, 2} := (rfl)
@[simp] theorem sec3CounterexampleEnsemble_1 :
    (sec3CounterexampleEnsemble 1).labels = {3, 2} := (rfl)
@[simp] theorem sec3CounterexampleEnsemble_2 :
    (sec3CounterexampleEnsemble 2).labels = {3} := (rfl)
@[simp] theorem sec3CounterexampleEnsemble_3 :
    (sec3CounterexampleEnsemble 3).labels = {2, 2, 1} := (rfl)

private lemma sec3_deg_val (v : Fin 4) :
    (sec3CounterexampleEnsemble v).degree = ![2, 2, 1, 3] v := by
  fin_cases v <;> simp [sec3CounterexampleEnsemble]

private lemma sec3_count_val (v : Fin 4) (j : ℕ) :
    (sec3CounterexampleEnsemble v).count j =
      match v with
      | 0 => (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0)
      | 1 => (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0)
      | 2 => if j = 3 then 1 else 0
      | 3 => (if j = 2 then 2 else 0) + (if j = 1 then 1 else 0) := by
  fin_cases v <;> simp [sec3CounterexampleEnsemble]

private lemma sec3_monoDegSeq_val (i : ℕ) (v : Fin 4) :
    monoDegSeq i sec3CounterexampleEnsemble v =
      if i = 2 ∧ (v = 0 ∨ v = 1) then 1 else 0 := by
  rw [monoDegSeq_apply, chromaticDeg_self]
  rcases eq_or_ne i 2 with rfl | hi2
  · fin_cases v <;> simp [sec3_deg_val, sec3_count_val]
  · fin_cases v
    · simp [sec3_deg_val, hi2, hi2.symm]
    · simp [sec3_deg_val, hi2, hi2.symm]
    · suffices (if (1 : ℕ) = i then if i = 3 then 1 else 0 else 0) = 0 from by
        simpa [sec3_deg_val, sec3_count_val, hi2]
      split_ifs <;> omega
    · suffices (if (3 : ℕ) = i then (if i = 2 then 2 else 0) + (if i = 1 then 1 else 0) else 0) =
          0 from by
        simpa [sec3_deg_val, sec3_count_val, hi2]
      split_ifs <;> omega

/-- Every monochromatic degree sequence `monoDegSeq i sec3CounterexampleEnsemble` is
forest-realizable (`main.tex:381`). -/
theorem isForestRealizable_sec3Counterexample_mono (i : ℕ) :
    SimpleGraph.IsForestRealizable (monoDegSeq i sec3CounterexampleEnsemble) := by
  rw [SimpleGraph.isForestRealizable_iff_even_and_sum_le]
  by_cases hi2 : i = 2
  · subst hi2
    have hval : ∀ v : Fin 4,
        monoDegSeq 2 sec3CounterexampleEnsemble v = if v = 0 ∨ v = 1 then 1 else 0 := fun v ↦ by
      rw [sec3_monoDegSeq_val]; simp
    have hsum : ∑ v : Fin 4, monoDegSeq 2 sec3CounterexampleEnsemble v = 2 := by
      simp_rw [hval]; decide
    have hcard : (Finset.univ.filter fun v : Fin 4 ↦
        0 < monoDegSeq 2 sec3CounterexampleEnsemble v).card = 2 := by
      simp_rw [hval]; decide
    rw [hsum, hcard]
    exact ⟨⟨1, rfl⟩, Or.inr (by omega)⟩
  · have hzero : ∀ v : Fin 4, monoDegSeq i sec3CounterexampleEnsemble v = 0 := fun v ↦ by
      rw [sec3_monoDegSeq_val]; simp [hi2]
    simp_rw [hzero]
    simp

private lemma sec3_bipartite_eq_2_3 :
    ∑ u : Fin 4, bipartiteDegLeft 2 3 sec3CounterexampleEnsemble u = 2 ∧
      ∑ w : Fin 4, bipartiteDegRight 2 3 sec3CounterexampleEnsemble w = 2 ∧
      2 + 1 ≤
        (Finset.univ.filter fun u : Fin 4 ↦
          0 < bipartiteDegLeft 2 3 sec3CounterexampleEnsemble u).card +
        (Finset.univ.filter fun w : Fin 4 ↦
          0 < bipartiteDegRight 2 3 sec3CounterexampleEnsemble w).card := by
  have hl : ∀ u : Fin 4, bipartiteDegLeft 2 3 sec3CounterexampleEnsemble u =
      if u = 0 ∨ u = 1 then 1 else 0 := fun u ↦ by
    fin_cases u <;> simp [bipartiteDegLeft_apply, sec3_deg_val, sec3_count_val]
  have hr : ∀ w : Fin 4, bipartiteDegRight 2 3 sec3CounterexampleEnsemble w =
      if w = 3 then 2 else 0 := fun w ↦ by
    fin_cases w <;> simp [bipartiteDegRight_apply, sec3_deg_val, sec3_count_val]
  have hsumL : ∑ u : Fin 4, bipartiteDegLeft 2 3 sec3CounterexampleEnsemble u = 2 := by
    simp_rw [hl]; decide
  have hsumR : ∑ w : Fin 4, bipartiteDegRight 2 3 sec3CounterexampleEnsemble w = 2 := by
    simp_rw [hr]; decide
  have hcardL : (Finset.univ.filter fun u : Fin 4 ↦
      0 < bipartiteDegLeft 2 3 sec3CounterexampleEnsemble u).card = 2 := by
    simp_rw [hl]; decide
  have hcardR : (Finset.univ.filter fun w : Fin 4 ↦
      0 < bipartiteDegRight 2 3 sec3CounterexampleEnsemble w).card = 1 := by
    simp_rw [hr]; decide
  exact ⟨hsumL, hsumR, by omega⟩

private lemma sec3_bipartite_eq_1_3 :
    ∑ u : Fin 4, bipartiteDegLeft 1 3 sec3CounterexampleEnsemble u = 1 ∧
      ∑ w : Fin 4, bipartiteDegRight 1 3 sec3CounterexampleEnsemble w = 1 ∧
      1 + 1 ≤
        (Finset.univ.filter fun u : Fin 4 ↦
          0 < bipartiteDegLeft 1 3 sec3CounterexampleEnsemble u).card +
        (Finset.univ.filter fun w : Fin 4 ↦
          0 < bipartiteDegRight 1 3 sec3CounterexampleEnsemble w).card := by
  have hl : ∀ u : Fin 4, bipartiteDegLeft 1 3 sec3CounterexampleEnsemble u =
      if u = 2 then 1 else 0 := fun u ↦ by
    fin_cases u <;> simp [bipartiteDegLeft_apply, sec3_deg_val, sec3_count_val]
  have hr : ∀ w : Fin 4, bipartiteDegRight 1 3 sec3CounterexampleEnsemble w =
      if w = 3 then 1 else 0 := fun w ↦ by
    fin_cases w <;> simp [bipartiteDegRight_apply, sec3_deg_val, sec3_count_val]
  have hsumL : ∑ u : Fin 4, bipartiteDegLeft 1 3 sec3CounterexampleEnsemble u = 1 := by
    simp_rw [hl]; decide
  have hsumR : ∑ w : Fin 4, bipartiteDegRight 1 3 sec3CounterexampleEnsemble w = 1 := by
    simp_rw [hr]; decide
  have hcardL : (Finset.univ.filter fun u : Fin 4 ↦
      0 < bipartiteDegLeft 1 3 sec3CounterexampleEnsemble u).card = 1 := by
    simp_rw [hl]; decide
  have hcardR : (Finset.univ.filter fun w : Fin 4 ↦
      0 < bipartiteDegRight 1 3 sec3CounterexampleEnsemble w).card = 1 := by
    simp_rw [hr]; decide
  exact ⟨hsumL, hsumR, by omega⟩

private lemma sec3_bipartite_zero (i j : ℕ) (hne : i ≠ j) (hij : ¬ (i = 2 ∧ j = 3))
    (hji : ¬ (i = 3 ∧ j = 2)) (h13 : ¬ (i = 1 ∧ j = 3)) (h31 : ¬ (i = 3 ∧ j = 1)) :
    (∀ u : Fin 4, bipartiteDegLeft i j sec3CounterexampleEnsemble u = 0) ∧
      (∀ w : Fin 4, bipartiteDegRight i j sec3CounterexampleEnsemble w = 0) := by
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · rw [bipartiteDegLeft_apply]
    fin_cases u <;> simp [sec3_deg_val, sec3_count_val] <;> omega
  · rw [bipartiteDegRight_apply]
    fin_cases w <;> simp [sec3_deg_val, sec3_count_val] <;> omega

/-- Every off-diagonal bipartite degree sequence `(bipartiteDegLeft i j, bipartiteDegRight i j)`
(`i ≠ j`) of `sec3CounterexampleEnsemble` is bipartite-forest-realizable (`main.tex:381`). -/
theorem isBipartiteForestRealizable_sec3Counterexample {i j : ℕ} (hne : i ≠ j) :
    SimpleGraph.IsBipartiteForestRealizable
      (bipartiteDegLeft i j sec3CounterexampleEnsemble)
      (bipartiteDegRight i j sec3CounterexampleEnsemble) := by
  have hcomm : ∀ a b,
      bipartiteDegLeft a b sec3CounterexampleEnsemble =
        bipartiteDegRight b a sec3CounterexampleEnsemble := fun a b ↦ by
    ext v; simp [bipartiteDegLeft_apply, bipartiteDegRight_apply]
  have hcommR : ∀ a b,
      bipartiteDegRight a b sec3CounterexampleEnsemble =
        bipartiteDegLeft b a sec3CounterexampleEnsemble := fun a b ↦ by
    ext v; simp [bipartiteDegLeft_apply, bipartiteDegRight_apply]
  by_cases h23 : i = 2 ∧ j = 3
  · rcases h23 with ⟨rfl, rfl⟩
    rw [SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
    obtain ⟨hL, hR, hcard⟩ := sec3_bipartite_eq_2_3
    exact ⟨hL.trans hR.symm, Or.inr (by omega)⟩
  by_cases h32 : i = 3 ∧ j = 2
  · rcases h32 with ⟨rfl, rfl⟩
    rw [hcomm 3 2, hcommR 3 2, SimpleGraph.isBipartiteForestRealizable_comm,
      SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
    obtain ⟨hL, hR, hcard⟩ := sec3_bipartite_eq_2_3
    exact ⟨hL.trans hR.symm, Or.inr (by omega)⟩
  by_cases h13 : i = 1 ∧ j = 3
  · rcases h13 with ⟨rfl, rfl⟩
    rw [SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
    obtain ⟨hL, hR, hcard⟩ := sec3_bipartite_eq_1_3
    exact ⟨hL.trans hR.symm, Or.inr (by omega)⟩
  by_cases h31 : i = 3 ∧ j = 1
  · rcases h31 with ⟨rfl, rfl⟩
    rw [hcomm 3 1, hcommR 3 1, SimpleGraph.isBipartiteForestRealizable_comm,
      SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
    obtain ⟨hL, hR, hcard⟩ := sec3_bipartite_eq_1_3
    exact ⟨hL.trans hR.symm, Or.inr (by omega)⟩
  · obtain ⟨hL0, hR0⟩ := sec3_bipartite_zero i j hne h23 h32 h13 h31
    rw [SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
    simp_rw [hL0, hR0]
    simp

/-- Evaluation of `multiChromaticDegSeq {s(2, 2), s(2, 3)} sec3CounterexampleEnsemble` as
`![2, 2, 0, 2]` (`main.tex:409`). -/
theorem multiChromaticDegSeq_sec3Counterexample :
    multiChromaticDegSeq ({s(2, 2), s(2, 3)} : Finset (Sym2 ℕ)) sec3CounterexampleEnsemble =
      ![2, 2, 0, 2] := by
  ext v
  have hne : (s(2, 2) : Sym2 ℕ) ≠ s(2, 3) := by decide
  rw [multiChromaticDegSeq_apply, multiChromaticDeg_def, Finset.sum_pair hne]
  simp only [Sym2.lift_mk, chromaticDeg_self, chromaticDeg_def]
  fin_cases v <;> simp [sec3_deg_val, sec3_count_val]

/-- The multichromatic degree sequence `![2, 2, 0, 2]` is not forest-realizable
(`main.tex:409`). -/
theorem not_isForestRealizable_multiChromatic_sec3 :
    ¬ SimpleGraph.IsForestRealizable
      (multiChromaticDegSeq ({s(2, 2), s(2, 3)} : Finset (Sym2 ℕ))
        sec3CounterexampleEnsemble) := by
  rw [multiChromaticDegSeq_sec3Counterexample, SimpleGraph.isForestRealizable_iff_even_and_sum_le]
  decide

private def edgesToSimpleGraph {n : ℕ} (E : List (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := s(u, v) ∈ E ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨Sym2.eq_swap ▸ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private instance instDecidableRelEdgesToSimpleGraph {n : ℕ} (E : List (Sym2 (Fin n))) :
    DecidableRel (edgesToSimpleGraph E).Adj := fun u v ↦
  inferInstanceAs <| Decidable (s(u, v) ∈ E ∧ u ≠ v)

/-- The unique simple realization `sec3PawGraph` of `sec3CounterexampleEnsemble`
(`main.tex:386-398`), having edges `{0, 1}`, `{0, 3}`, `{1, 3}`, and `{3, 2}`. -/
def sec3PawGraph : SimpleGraph (Fin 4) :=
  edgesToSimpleGraph [s(0, 1), s(0, 3), s(1, 3), s(3, 2)]

private instance instDecidableRelSec3PawAdj : DecidableRel sec3PawGraph.Adj :=
  instDecidableRelEdgesToSimpleGraph _

@[simp] theorem sec3PawGraph_adj (u v : Fin 4) :
    sec3PawGraph.Adj u v ↔ s(u, v) ∈ ([s(0, 1), s(0, 3), s(1, 3), s(3, 2)] :
      List (Sym2 (Fin 4))) ∧ u ≠ v :=
  Iff.rfl

/-- `sec3PawGraph` is a simple-graph realization of `sec3CounterexampleEnsemble`. -/
theorem isSimpleEnsembleRealization_sec3PawGraph :
    IsSimpleEnsembleRealization sec3PawGraph sec3CounterexampleEnsemble := by
  rw [isSimpleEnsembleRealization_iff]
  intro v
  rw [simpleStubLabels_eq_map_degree]
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, sec3CounterexampleEnsemble_0, Multiset.insert_eq_cons]
    decide
  · simp only [Fin.mk_one, Fin.isValue, sec3CounterexampleEnsemble_1, Multiset.insert_eq_cons]
    decide
  · simp only [Fin.reduceFinMk, Fin.isValue, sec3CounterexampleEnsemble_2]
    decide
  · simp only [Fin.reduceFinMk, Fin.isValue, sec3CounterexampleEnsemble_3, Multiset.insert_eq_cons]
    decide

private lemma count_degree_eq_card_filter_of_realization {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S : Fin n → StubStar} (hG : IsSimpleEnsembleRealization G S)
    (v : Fin n) (k : ℕ) :
    ((G.neighborFinset v).filter fun w ↦ G.degree w = k).card = (S v).count k := by
  have hc := congrArg (Multiset.count k) (isSimpleEnsembleRealization_iff.mp hG v)
  rw [← StubStar.count_def, simpleStubLabels_eq_map_degree, Multiset.count_map] at hc
  rw [← hc, ← Finset.filter_val, ← Finset.card_def]
  congr 1; ext w; simp [eq_comm]

/-- `sec3PawGraph` is the **unique** simple-graph realization of `sec3CounterexampleEnsemble`
(`main.tex:381`). -/
theorem unique_simpleRealization_sec3Counterexample (G : SimpleGraph (Fin 4))
    (hG : IsSimpleEnsembleRealization G sec3CounterexampleEnsemble) : G = sec3PawGraph := by
  classical
  have hdeg : ∀ v : Fin 4, G.degree v = (sec3CounterexampleEnsemble v).degree := fun v ↦ by
    rw [← G.ncard_neighborSet, hG.ncard_neighborSet_eq]
  have h3_card : (G.neighborFinset 3).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 3, sec3_deg_val]
    decide
  have h3_adj : G.Adj 3 0 ∧ G.Adj 3 1 ∧ G.Adj 3 2 := by
    have hsub : G.neighborFinset 3 ⊆ {0, 1, 2} := fun w hw ↦ by
      have hne : w ≠ 3 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G 3 w).mp hw)).symm
      fin_cases w <;> simp_all
    have heq : G.neighborFinset 3 = {0, 1, 2} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3_card]; decide)
    exact ⟨(SimpleGraph.mem_neighborFinset G 3 0).mp (heq ▸ by decide),
      (SimpleGraph.mem_neighborFinset G 3 1).mp (heq ▸ by decide),
      (SimpleGraph.mem_neighborFinset G 3 2).mp (heq ▸ by decide)⟩
  have h2_uniq : ∀ w : Fin 4, G.Adj 2 w ↔ w = 3 := fun w ↦ by
    constructor
    · intro hw
      have hcard2 : (G.neighborFinset 2).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 2, sec3_deg_val]; decide
      have hmem3 : (3 : Fin 4) ∈ G.neighborFinset 2 :=
        (SimpleGraph.mem_neighborFinset G 2 3).mpr h3_adj.2.2.symm
      have hmemw : w ∈ G.neighborFinset 2 := (SimpleGraph.mem_neighborFinset G 2 w).mpr hw
      exact Finset.card_le_one.mp hcard2.le w hmemw 3 hmem3
    · rintro rfl; exact h3_adj.2.2.symm
  have h0_deg2 : (G.neighborFinset 0).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 0, sec3_deg_val]; decide
  have h0_n2 : ¬ G.Adj 0 2 := fun h ↦ absurd ((h2_uniq 0).mp h.symm) (by decide)
  have h0_1 : G.Adj 0 1 := by
    have hsub : G.neighborFinset 0 ⊆ {1, 3} := fun w hw ↦ by
      have hadj := (SimpleGraph.mem_neighborFinset G 0 w).mp hw
      have hne0 := G.ne_of_adj hadj
      fin_cases w <;> simp_all
    have heq : G.neighborFinset 0 = {1, 3} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h0_deg2]; decide)
    exact (SimpleGraph.mem_neighborFinset G 0 1).mp (heq ▸ by decide)
  have h1_n2 : ¬ G.Adj 1 2 := fun h ↦ absurd ((h2_uniq 1).mp h.symm) (by decide)
  have h0_3 : G.Adj 0 3 := h3_adj.1.symm
  have h1_0 : G.Adj 1 0 := h0_1.symm
  have h1_3 : G.Adj 1 3 := h3_adj.2.1.symm
  have h2_3 : G.Adj 2 3 := h3_adj.2.2.symm
  have h2_0 : ¬ G.Adj 2 0 := fun h ↦ h0_n2 h.symm
  have h2_1 : ¬ G.Adj 2 1 := fun h ↦ h1_n2 h.symm
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [sec3PawGraph_adj, h3_adj.1, h3_adj.2.1, h3_adj.2.2, h0_1, h0_3, h0_n2, h1_0, h1_3,
      h1_n2, h2_0, h2_1, h2_3]

/-- `sec3CounterexampleEnsemble` has no forest realization (`main.tex:381`), because its unique
simple realization `sec3PawGraph` contains the 3-cycle `0 - 1 - 3 - 0`. -/
theorem not_isForestEnsembleRealizable_sec3Counterexample :
    ¬ IsForestEnsembleRealizable sec3CounterexampleEnsemble := by
  rw [isForestEnsembleRealizable_iff]
  rintro ⟨G, hacyc, hG⟩
  rw [unique_simpleRealization_sec3Counterexample G hG] at hacyc
  let c : sec3PawGraph.Walk 0 0 :=
    .cons (by decide : sec3PawGraph.Adj 0 1)
      (.cons (by decide : sec3PawGraph.Adj 1 3)
        (.cons (by decide : sec3PawGraph.Adj 3 0) .nil))
  have hc : c.IsCycle := (SimpleGraph.Walk.isCycle_def c).mpr
    ⟨⟨by decide⟩, by simp [c], by decide⟩
  exact hacyc c hc

end Sec3Counterexample

/-! ### 2. Section 5 Special Color-Degree Matrix & Caterpillars (`main.tex:818-890`) -/

section Sec5Examples

/-- The **special color-degree matrix** $M$ (`main.tex:818-826`) of an ensemble
`S : Fin n → StubStar` with maximum degree `Δ`, indexed by `orderedColorPairs Δ` and `Fin n`,
with entry `chromaticDeg c.1.1 c.1.2 (S l)`. -/
def specialColorDegreeMatrix {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) :
    Matrix (orderedColorPairs Δ) (Fin n) ℕ :=
  Matrix.of fun c l ↦ chromaticDeg c.1.1 c.1.2 (S l)

@[simp] theorem specialColorDegreeMatrix_apply {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar)
    (c : orderedColorPairs Δ) (l : Fin n) :
    specialColorDegreeMatrix Δ S c l = chromaticDeg c.1.1 c.1.2 (S l) := (rfl)

/-- **Special color-degree sparsity property** (`main.tex:828`): if two color rows `c, c'` have
disjoint endpoint degrees (`c.1.1 ∉ {c'.1.1, c'.1.2}` and `c.1.2 ∉ {c'.1.1, c'.1.2}`), then at most
one of `specialColorDegreeMatrix Δ S c l` and `specialColorDegreeMatrix Δ S c' l` is nonzero. -/
theorem specialColorDegreeMatrix_disjoint_colors {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar)
    (c c' : orderedColorPairs Δ) (l : Fin n)
    (h11 : c.1.1 ≠ c'.1.1) (h12 : c.1.1 ≠ c'.1.2)
    (h21 : c.1.2 ≠ c'.1.1) (h22 : c.1.2 ≠ c'.1.2)
    (hne : specialColorDegreeMatrix Δ S c l ≠ 0) :
    specialColorDegreeMatrix Δ S c' l = 0 := by
  rw [specialColorDegreeMatrix_apply] at hne ⊢
  have hdeg : (S l).degree = c.1.1 ∨ (S l).degree = c.1.2 := by
    by_contra hnot
    push Not at hnot
    exact hne (chromaticDeg_of_ne_of_ne hnot.1 hnot.2)
  rcases hdeg with h | h
  · exact chromaticDeg_of_ne_of_ne (h ▸ h11) (h ▸ h12)
  · exact chromaticDeg_of_ne_of_ne (h ▸ h21) (h ▸ h22)

/-- Caterpillar counterexample $C_1$ (`fig:3232cat`, `main.tex:835-848`), 0-indexed on `Fin 8`
(vertices `0..7` corresponding to `1..8` in Figure `fig:3232cat`), with edges
`{0,1}, {1,3}, {3,4}, {4,6}, {6,7}, {1,2}, {4,5}`. -/
def caterpillarC1 : SimpleGraph (Fin 8) :=
  edgesToSimpleGraph [s(0, 1), s(1, 3), s(3, 4), s(4, 6), s(6, 7), s(1, 2), s(4, 5)]

private instance instDecidableRelCaterpillarC1Adj : DecidableRel caterpillarC1.Adj :=
  instDecidableRelEdgesToSimpleGraph _

@[simp] theorem caterpillarC1_adj (u v : Fin 8) :
    caterpillarC1.Adj u v ↔ s(u, v) ∈ ([s(0, 1), s(1, 3), s(3, 4), s(4, 6), s(6, 7),
      s(1, 2), s(4, 5)] : List (Sym2 (Fin 8))) ∧ u ≠ v :=
  Iff.rfl

private lemma isTree_fin8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hreach : ∀ u : Fin 8, G.Reachable 0 u) (hedge : G.edgeFinset.card = 7) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma caterpillar_spine_of_card_le_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcard : ∀ v : Fin n, ((G.neighborFinset v).filter fun u ↦ 2 ≤ G.degree u).card ≤ 2) :
    ∀ v u₁ u₂ u₃ : Fin n, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
      2 ≤ G.degree u₁ → 2 ≤ G.degree u₂ → 2 ≤ G.degree u₃ →
      u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  intro v u₁ u₂ u₃ h1 h2 h3 d1 d2 d3
  let S := (G.neighborFinset v).filter fun u ↦ 2 ≤ G.degree u
  have m1 : u₁ ∈ S := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u₁).mpr h1, d1⟩
  have m2 : u₂ ∈ S := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u₂).mpr h2, d2⟩
  have m3 : u₃ ∈ S := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u₃).mpr h3, d3⟩
  by_contra hno
  push Not at hno
  have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ S := by
    simp [Finset.insert_subset_iff, m1, m2, m3]
  have hc3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2.1]), Finset.card_pair hno.2.2]
  have := (Finset.card_le_card hsub).trans (hcard v)
  omega

private lemma isCaterpillar_fin8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hreach : ∀ u : Fin 8, G.Reachable 0 u) (hedge : G.edgeFinset.card = 7)
    (hcard : ∀ v : Fin 8, ((G.neighborFinset v).filter fun u ↦ 2 ≤ G.degree u).card ≤ 2) :
    G.IsCaterpillar := by
  have htree := isTree_fin8 G hreach hedge
  refine ⟨htree, htree.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  have hdeg2 : ∀ u, (G.neighborSet u).Nontrivial → 2 ≤ G.degree u := fun _ h ↦
    (SimpleGraph.isNonLeaf_iff_two_le_degree).mp h
  exact caterpillar_spine_of_card_le_two G hcard v u₁ u₂ u₃ h1 h2 h3
    (hdeg2 u₁ hn1) (hdeg2 u₂ hn2) (hdeg2 u₃ hn3)

/-- The 8-vertex graph `caterpillarC1` is a caterpillar (`main.tex:850`). -/
theorem isCaterpillar_caterpillarC1 : caterpillarC1.IsCaterpillar := by
  refine isCaterpillar_fin8 caterpillarC1 (fun u ↦ ?_) (by decide) (fun v ↦ by
    fin_cases v <;> decide)
  have h01 : caterpillarC1.Adj 0 1 := by decide
  have h13 : caterpillarC1.Adj 1 3 := by decide
  have h34 : caterpillarC1.Adj 3 4 := by decide
  have h46 : caterpillarC1.Adj 4 6 := by decide
  have h67 : caterpillarC1.Adj 6 7 := by decide
  have h12 : caterpillarC1.Adj 1 2 := by decide
  have h45 : caterpillarC1.Adj 4 5 := by decide
  fin_cases u
  · exact .refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.reachable.trans h13.reachable
  · exact (h01.reachable.trans h13.reachable).trans h34.reachable
  · exact ((h01.reachable.trans h13.reachable).trans h34.reachable).trans h45.reachable
  · exact ((h01.reachable.trans h13.reachable).trans h34.reachable).trans h46.reachable
  · exact (((h01.reachable.trans h13.reachable).trans h34.reachable).trans h46.reachable).trans
      h67.reachable

private lemma caterpillarC1_deg_val (v : Fin 8) :
    (simpleGraphToEnsemble caterpillarC1 v).degree =
      ![1, 3, 1, 2, 3, 1, 2, 1] v := by
  rw [StubStar.degree_def, simpleGraphToEnsemble_labels, card_simpleStubLabels,
    caterpillarC1.ncard_neighborSet]
  fin_cases v <;> decide

private lemma caterpillarC1_count_val (v : Fin 8) (j : ℕ) :
    (simpleGraphToEnsemble caterpillarC1 v).count j =
      (match v with
      | 0 => if j = 3 then 1 else 0
      | 1 => (if j = 1 then 2 else 0) + (if j = 2 then 1 else 0)
      | 2 => if j = 3 then 1 else 0
      | 3 => if j = 3 then 2 else 0
      | 4 => (if j = 1 then 1 else 0) + (if j = 2 then 2 else 0)
      | 5 => if j = 3 then 1 else 0
      | 6 => (if j = 1 then 1 else 0) + (if j = 3 then 1 else 0)
      | 7 => if j = 2 then 1 else 0) := by
  have hreal : IsSimpleEnsembleRealization caterpillarC1 (simpleGraphToEnsemble caterpillarC1) :=
    isSimpleEnsembleRealization_iff.mpr fun v ↦ (simpleGraphToEnsemble_labels _ v).symm
  have hdeg : ∀ w : Fin 8, caterpillarC1.degree w = ![1, 3, 1, 2, 3, 1, 2, 1] w := fun w ↦ by
    fin_cases w <;> decide
  rw [← count_degree_eq_card_filter_of_realization hreal v j]
  fin_cases v
  · have hnf : caterpillarC1.neighborFinset (0 : Fin 8) = {1} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (0 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter, Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (1 : Fin 8) = {0, 2, 3} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (1 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter,
      Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({2, 3} : Finset (Fin 8))),
      Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3} : Finset (Fin 8))),
      Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (2 : Fin 8) = {1} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (2 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter, Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (3 : Fin 8) = {1, 4} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (3 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter,
      Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({4} : Finset (Fin 8))),
      Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (4 : Fin 8) = {3, 5, 6} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (4 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter,
      Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
      Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
      Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (5 : Fin 8) = {4} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (5 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter, Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (6 : Fin 8) = {4, 7} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (6 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter,
      Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({7} : Finset (Fin 8))),
      Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega
  · have hnf : caterpillarC1.neighborFinset (7 : Fin 8) = {6} := by decide
    change ({w ∈ caterpillarC1.neighborFinset (7 : Fin 8) | caterpillarC1.degree w = j}).card = _
    rw [hnf, Finset.card_filter, Finset.sum_singleton]
    simp [hdeg]; split_ifs <;> omega

/-- Exact `6 × 8` special color-degree matrix `M` of `caterpillarC1` (`main.tex:852-868`). -/
theorem specialColorDegreeMatrix_caterpillarC1 (c : orderedColorPairs 3) (l : Fin 8) :
    specialColorDegreeMatrix 3 (simpleGraphToEnsemble caterpillarC1) c l =
      (match c.1 with
      | (1, 2) => ![0, 0, 0, 0, 0, 0, 1, 1] l
      | (1, 3) => ![1, 2, 1, 0, 1, 1, 0, 0] l
      | (2, 3) => ![0, 1, 0, 2, 2, 0, 1, 0] l
      | _ => 0) := by
  rw [specialColorDegreeMatrix_apply, chromaticDeg_def]
  have hc := mem_orderedColorPairs_iff.mp c.2
  rcases c with ⟨⟨i, j⟩, _⟩
  dsimp only at hc ⊢
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl <;>
    rcases hj_cases with rfl | rfl | rfl <;>
    (try omega) <;>
    fin_cases l <;>
    simp [caterpillarC1_deg_val, caterpillarC1_count_val]

/-- Plain `(1, 2)`-colored subgraph of `C_2` (`main.tex:886`, edge `{6, 7}`). -/
def c2PlainSubgraph : SimpleGraph (Fin 8) := edgesToSimpleGraph [s(6, 7)]

/-- Dashed `(1, 3)`-colored subgraph of `C_2` (`main.tex:884`, edges `{0, 1}, {1, 2}, {4, 5}`). -/
def c2DashedSubgraph : SimpleGraph (Fin 8) := edgesToSimpleGraph [s(0, 1), s(1, 2), s(4, 5)]

/-- Dotted `(2, 3)`-colored subgraph of `C_2` (`main.tex:885`, edges `{1, 4}, {4, 3}, {3, 6}`). -/
def c2DottedSubgraph : SimpleGraph (Fin 8) := edgesToSimpleGraph [s(1, 4), s(4, 3), s(3, 6)]

/-- Caterpillar counterexample $C_2$ (`fig:3322cat`, `main.tex:872-890`) as the union of
`c2PlainSubgraph`, `c2DashedSubgraph`, and `c2DottedSubgraph`. -/
def caterpillarC2 : SimpleGraph (Fin 8) :=
  c2PlainSubgraph ⊔ c2DashedSubgraph ⊔ c2DottedSubgraph

private instance instDecidableRelC2PlainAdj : DecidableRel c2PlainSubgraph.Adj :=
  instDecidableRelEdgesToSimpleGraph _

private instance instDecidableRelC2DashedAdj : DecidableRel c2DashedSubgraph.Adj :=
  instDecidableRelEdgesToSimpleGraph _

private instance instDecidableRelC2DottedAdj : DecidableRel c2DottedSubgraph.Adj :=
  instDecidableRelEdgesToSimpleGraph _

private instance instDecidableRelC2Adj : DecidableRel caterpillarC2.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((c2PlainSubgraph.Adj u v ∨ c2DashedSubgraph.Adj u v) ∨ c2DottedSubgraph.Adj u v)

@[simp] theorem c2PlainSubgraph_adj (u v : Fin 8) :
    c2PlainSubgraph.Adj u v ↔ s(u, v) ∈ ([s(6, 7)] : List (Sym2 (Fin 8))) ∧ u ≠ v :=
  Iff.rfl

@[simp] theorem c2DashedSubgraph_adj (u v : Fin 8) :
    c2DashedSubgraph.Adj u v ↔
      s(u, v) ∈ ([s(0, 1), s(1, 2), s(4, 5)] : List (Sym2 (Fin 8))) ∧ u ≠ v :=
  Iff.rfl

@[simp] theorem c2DottedSubgraph_adj (u v : Fin 8) :
    c2DottedSubgraph.Adj u v ↔
      s(u, v) ∈ ([s(1, 4), s(4, 3), s(3, 6)] : List (Sym2 (Fin 8))) ∧ u ≠ v :=
  Iff.rfl

/-- The plain, dashed, and dotted subgraphs of `caterpillarC2` are pairwise edge-disjoint
(`main.tex:872`). -/
theorem pairwiseDisjoint_c2Subgraphs :
    Disjoint c2PlainSubgraph c2DashedSubgraph ∧
      Disjoint c2PlainSubgraph c2DottedSubgraph ∧
      Disjoint c2DashedSubgraph c2DottedSubgraph := by
  refine ⟨SimpleGraph.disjoint_left.mpr fun u v h1 h2 ↦ ?_,
    SimpleGraph.disjoint_left.mpr fun u v h1 h2 ↦ ?_,
    SimpleGraph.disjoint_left.mpr fun u v h1 h2 ↦ ?_⟩ <;>
  · revert h1 h2; fin_cases u <;> fin_cases v <;> decide

/-- Degree sequence of `c2PlainSubgraph` equals the `(1, 2)` row `![0, 0, 0, 0, 0, 0, 1, 1]`
of `M`. -/
theorem c2PlainSubgraph_deg :
    simpleDeg c2PlainSubgraph = ![0, 0, 0, 0, 0, 0, 1, 1] := by
  ext v; rw [simpleDeg_eq_degree]; fin_cases v <;> decide

/-- Degree sequence of `c2DashedSubgraph` equals the `(1, 3)` row `![1, 2, 1, 0, 1, 1, 0, 0]`
of `M`. -/
theorem c2DashedSubgraph_deg :
    simpleDeg c2DashedSubgraph = ![1, 2, 1, 0, 1, 1, 0, 0] := by
  ext v; rw [simpleDeg_eq_degree]; fin_cases v <;> decide

/-- Degree sequence of `c2DottedSubgraph` equals the `(2, 3)` row `![0, 1, 0, 2, 2, 0, 1, 0]`
of `M`. -/
theorem c2DottedSubgraph_deg :
    simpleDeg c2DottedSubgraph = ![0, 1, 0, 2, 2, 0, 1, 0] := by
  ext v; rw [simpleDeg_eq_degree]; fin_cases v <;> decide

/-- `c2DottedSubgraph` is a bipartite graph (`main.tex:872`). -/
theorem isBipartite_c2DottedSubgraph : c2DottedSubgraph.IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  refine ⟨({1, 3} : Finset (Fin 8)), ({4, 6} : Finset (Fin 8)), ?_, ?_⟩
  · rw [Finset.disjoint_coe]; decide
  · intro u v hadj
    revert hadj; fin_cases u <;> fin_cases v <;> decide

/-- However, `c2DottedSubgraph` is **not** forced bipartite between degree-`2` vertices and
degree-`3` vertices of `caterpillarC1` (`main.tex:872`): edge `{1, 4}` joins two degree-`3`
vertices (`1` and `4`), and edge `{3, 6}` joins two degree-`2` vertices (`3` and `6`). -/
theorem not_forced_bipartite_c2DottedSubgraph :
    ¬ c2DottedSubgraph.IsBipartiteWith
      {v : Fin 8 | simpleDeg caterpillarC1 v = 2}
      {v : Fin 8 | simpleDeg caterpillarC1 v = 3} := by
  intro h
  have h1 : (1 : Fin 8) ∈ {v : Fin 8 | simpleDeg caterpillarC1 v = 3} := by
    rw [Set.mem_ofPred_eq, simpleDeg_eq_degree]; decide
  have h14 : c2DottedSubgraph.Adj 1 4 := by decide
  have h4_in := h.mem_of_mem_adj' h1 h14.symm
  rw [Set.mem_ofPred_eq, simpleDeg_eq_degree] at h4_in
  exact absurd h4_in (by decide)

/-- `caterpillarC2` is itself a caterpillar (`fig:3322cat`, `main.tex:888`). -/
theorem isCaterpillar_caterpillarC2 : caterpillarC2.IsCaterpillar := by
  refine isCaterpillar_fin8 caterpillarC2 (fun u ↦ ?_) (by decide) (fun v ↦ by
    fin_cases v <;> decide)
  have h01 : caterpillarC2.Adj 0 1 := by decide
  have h12 : caterpillarC2.Adj 1 2 := by decide
  have h14 : caterpillarC2.Adj 1 4 := by decide
  have h45 : caterpillarC2.Adj 4 5 := by decide
  have h43 : caterpillarC2.Adj 4 3 := by decide
  have h36 : caterpillarC2.Adj 3 6 := by decide
  have h67 : caterpillarC2.Adj 6 7 := by decide
  fin_cases u
  · exact .refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h14.reachable).trans h43.reachable
  · exact h01.reachable.trans h14.reachable
  · exact (h01.reachable.trans h14.reachable).trans h45.reachable
  · exact ((h01.reachable.trans h14.reachable).trans h43.reachable).trans h36.reachable
  · exact (((h01.reachable.trans h14.reachable).trans h43.reachable).trans h36.reachable).trans
      h67.reachable

/-- `caterpillarC2` is **not** a realization of `simpleGraphToEnsemble caterpillarC1`
(`main.tex:872`), because edge `{3, 6}` creates a `(2, 2)` edge and edge `{1, 4}` creates a
`(3, 3)` edge. -/
theorem not_isSimpleEnsembleRealization_caterpillarC2 :
    ¬ IsSimpleEnsembleRealization caterpillarC2 (simpleGraphToEnsemble caterpillarC1) := by
  intro h
  have h3_c1 : (simpleGraphToEnsemble caterpillarC1 3).count 2 = 0 := by
    rw [caterpillarC1_count_val 3 2]; decide
  have hcount2 : ((caterpillarC2.neighborFinset 3).filter fun w ↦ caterpillarC2.degree w = 2).card =
      (simpleGraphToEnsemble caterpillarC1 3).count 2 :=
    count_degree_eq_card_filter_of_realization h 3 2
  have hpos : 0 < ((caterpillarC2.neighborFinset 3).filter fun w ↦
      caterpillarC2.degree w = 2).card :=
    Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset caterpillarC2 3 6).mpr (by decide), by decide⟩⟩
  omega

/-- `caterpillarC2` contains a `(2, 2)` monochromatic edge `{3, 6}` (`main.tex:872`). -/
theorem monoSimpleSubgraph_caterpillarC2_22_ne_bot :
    monoSimpleSubgraph caterpillarC2 2 2 ≠ ⊥ := by
  intro heq
  have hadj : (monoSimpleSubgraph caterpillarC2 2 2).Adj 3 6 := by
    rw [monoSimpleSubgraph_adj, caterpillarC2.ncard_neighborSet, caterpillarC2.ncard_neighborSet]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  rw [heq] at hadj
  exact hadj

/-- `caterpillarC2` contains a `(3, 3)` monochromatic edge `{1, 4}` (`main.tex:872`). -/
theorem monoSimpleSubgraph_caterpillarC2_33_ne_bot :
    monoSimpleSubgraph caterpillarC2 3 3 ≠ ⊥ := by
  intro heq
  have hadj : (monoSimpleSubgraph caterpillarC2 3 3).Adj 1 4 := by
    rw [monoSimpleSubgraph_adj, caterpillarC2.ncard_neighborSet, caterpillarC2.ncard_neighborSet]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  rw [heq] at hadj
  exact hadj

/-- Concrete non-vacuity witness for `IsConnectedSimpleDFRealizable` on `caterpillarC1`. -/
theorem isConnectedSimpleDFRealizable_caterpillarC1 :
    IsConnectedSimpleDFRealizable
      (fun v ↦ (caterpillarC1.neighborSet v).ncard)
      (fun v ↦ simpleNeighborDegSum caterpillarC1 v) := by
  rw [isConnectedSimpleDFRealizable_iff]
  exact ⟨caterpillarC1, isCaterpillar_caterpillarC1.1.connected,
    isSimpleDFRealization_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end Sec5Examples

end Papers.arxiv_2109_12993
