module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity

/-!
# Section 2 (Theory): Twin-Class Threshold Lemmas and ILP Characterization

This module formalizes the structural lemmas of Section 2 (`main.tex:308–500`) of Gaikwad &
Maity, *The Harmless Set Problem*:

* **Lemmas 1–3** (`hslemma1`, `hslemma2`, `hslemma3`): threshold sufficiency inside independent
  and clique twin classes, together with the compiling counterexample
  `hslemma3_literal_counterexample` documenting that Lemma 3 (`main.tex:458–462`) implicitly
  assumes that all minimum-threshold vertices of a clique class lie inside `S`.
* **Lemma 4** (`nd_ilp_characterization`): exact characterization of `HasHarmlessSet` on a
  finite `k`-class twin partition `FinTwinPartition` via `2 ^ k` clique-regime masks and class
  cardinality vectors.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

/-! ### Threshold invariants of twin classes and Lemmas 1–3 -/

section TwinClassLemmas

variable {V : Type*}

/-- The minimum threshold `t(C) = min {t(v) | v ∈ C}` of a nonempty vertex class `C`. -/
@[expose] def classThreshold (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) : ℕ :=
  C.inf' hC t

/-- The multiplicity `α(C) = |{v ∈ C | t(v) = t(C)}|` of minimum-threshold vertices in `C`. -/
@[expose] def classMinCount (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) : ℕ :=
  (C.filter fun v => t v = classThreshold t C hC).card

/-- Equation lemma for `classMinCount`. -/
theorem classMinCount_def (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) :
    classMinCount t C hC = (C.filter fun v => t v = classThreshold t C hC).card := rfl

theorem classThreshold_le (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) {v : V} (hv : v ∈ C) :
    classThreshold t C hC ≤ t v :=
  Finset.inf'_le t hv

theorem exists_mem_classThreshold (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) :
    ∃ v ∈ C, t v = classThreshold t C hC := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image C t hC
  refine ⟨v, hv, le_antisymm ?_ (classThreshold_le t C hC hv)⟩
  exact Finset.le_inf' hC t fun w hw => hmin w hw

theorem one_le_classMinCount (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) :
    1 ≤ classMinCount t C hC := by
  obtain ⟨v, hv, htv⟩ := exists_mem_classThreshold t C hC
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, htv⟩⟩

theorem classMinCount_le_card (t : V → ℕ) (C : Finset V) (hC : C.Nonempty) :
    classMinCount t C hC ≤ C.card :=
  Finset.card_filter_le _ _

/-- In an independent twin class `C`, any two vertices have the same `S`-degree. -/
theorem degIn_eq_of_isTwinClass_isIndepSet {G : SimpleGraph V}
    {C S : Finset V} (htwin : G.IsTwinClass (C : Set V)) (hind : G.IsIndepSet (C : Set V))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    degIn G S u = degIn G S v := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  rcases eq_or_ne u v with rfl | huv
  · rfl
  · by_cases hwu : w = u
    · subst hwu
      exact iff_of_false (G.loopless.irrefl w) (hind hv hu huv.symm)
    · by_cases hwv : w = v
      · subst hwv
        exact iff_of_false (hind hu hv huv) (G.loopless.irrefl w)
      · exact ((SimpleGraph.isTwinClass_iff.mp htwin) hu hv huv).adj_iff hwu hwv

/-- In a clique twin class `C`, two vertices `u ∈ S ∩ C` and `v ∈ C \ S` satisfy
`degIn G S u + 1 = degIn G S v`, while two vertices on the same side of `S` have equal
`S`-degree. -/
theorem degIn_clique_twinClass [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} (S : Finset V) (htwin : G.IsTwinClass (C : Set V))
    (hclq : G.IsClique (C : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    degIn G S u + (if u ∈ S then 1 else 0) = degIn G S v + (if v ∈ S then 1 else 0) := by
  classical
  have hcard : ∀ x ∈ C,
      degIn G S x + (if x ∈ S then 1 else 0) =
        (S.filter fun w => G.Adj x w ∨ w = x).card := by
    intro x _
    rw [degIn_eq_card_filter]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      have hsub : S.filter (fun w => G.Adj x w ∨ w = x) =
          insert x (S.filter fun w => G.Adj x w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hwS, hadj | rfl⟩
          · exact Or.inr ⟨hwS, hadj⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hwS, hadj⟩)
          · exact ⟨hxS, Or.inr rfl⟩
          · exact ⟨hwS, Or.inl hadj⟩
      rw [hsub, Finset.card_insert_of_notMem]
      simp
    · simp only [hxS, ↓reduceIte, Nat.add_zero]
      congr 1
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwS, hadj⟩; exact ⟨hwS, Or.inl hadj⟩
      · rintro ⟨hwS, hadj | rfl⟩
        · exact ⟨hwS, hadj⟩
        · exact (hxS hwS).elim
  rw [hcard u hu, hcard v hv]
  congr 1
  ext w
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  rcases eq_or_ne u v with rfl | huv
  · rfl
  · by_cases hwu : w = u
    · subst hwu
      exact iff_of_true (Or.inr rfl) (Or.inl (hclq hv hu huv.symm))
    · by_cases hwv : w = v
      · subst hwv
        exact iff_of_true (Or.inl (hclq hu hv huv)) (Or.inr rfl)
      · simp only [hwu, hwv, or_false]
        exact ((SimpleGraph.isTwinClass_iff.mp htwin) hu hv huv).adj_iff hwu hwv

/-- **Lemma 1** (`hslemma1`, `main.tex:422`): In an independent twin class `C`, every vertex
`u ∈ C` satisfies `degIn G S u < t u` if and only if a minimum-threshold vertex `u₀ ∈ C` satisfies
`degIn G S u₀ < t(C)`. -/
theorem hslemma1 (G : SimpleGraph V)
    (t : V → ℕ) (C S : Finset V) (hC : C.Nonempty)
    (htwin : G.IsTwinClass (C : Set V)) (hind : G.IsIndepSet (C : Set V))
    (u₀ : V) (hu₀ : u₀ ∈ C) (ht₀ : t u₀ = classThreshold t C hC) :
    (∀ u ∈ C, degIn G S u < t u) ↔ degIn G S u₀ < classThreshold t C hC := by
  constructor
  · intro h; rw [← ht₀]; exact h u₀ hu₀
  · intro h u hu
    rw [degIn_eq_of_isTwinClass_isIndepSet htwin hind hu hu₀]
    exact lt_of_lt_of_le h (classThreshold_le t C hC hu)

/-- **Lemma 2** (`hslemma2`, `main.tex:440`): In a clique twin class `C`, if `u₀ ∈ C \ S` has
minimum threshold `t(C)` (which always exists when `|S ∩ C| < α(C)`), then every vertex `u ∈ C`
satisfies `degIn G S u < t u` if and only if `degIn G S u₀ < t(C)`. -/
theorem hslemma2 (G : SimpleGraph V)
    (t : V → ℕ) (C S : Finset V) (hC : C.Nonempty)
    (htwin : G.IsTwinClass (C : Set V)) (hclq : G.IsClique (C : Set V))
    (u₀ : V) (hu₀C : u₀ ∈ C) (hu₀S : u₀ ∉ S) (ht₀ : t u₀ = classThreshold t C hC) :
    (∀ u ∈ C, degIn G S u < t u) ↔ degIn G S u₀ < classThreshold t C hC := by
  classical
  constructor
  · intro h; rw [← ht₀]; exact h u₀ hu₀C
  · intro h u hu
    have hdeg := degIn_clique_twinClass S htwin hclq hu hu₀C
    simp only [hu₀S, ↓reduceIte, Nat.add_zero] at hdeg
    have hle : degIn G S u ≤ degIn G S u₀ := by
      split_ifs at hdeg <;> omega
    exact lt_of_le_of_lt hle (lt_of_lt_of_le h (classThreshold_le t C hC hu))

/-- **Compiling counterexample to the literal statement of Lemma 3** (`hslemma3`,
`main.tex:458–462`): on `K_3` with clique twin class `C = {0, 1, 2}` and thresholds `t = (2, 2, 3)`
(`t(C) = 2`, `α(C) = 2`), the subset `S = {0, 2}` satisfies `|S ∩ C| = 2 ≥ α(C)` and
`u₀ = 0 ∈ S ∩ C` has `t(0) = 2 = t(C)` and `degIn K_3 S 0 = 1 < 2`, yet `1 ∈ C \ S` has
`degIn K_3 S 1 = 2 ≮ 2 = t(1)`. The proof in `main.tex:469` implicitly assumes that all
minimum-threshold vertices of `C` lie inside `S`. -/
theorem hslemma3_literal_counterexample :
    let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
    let t : Fin 3 → ℕ := ![2, 2, 3]
    let C : Finset (Fin 3) := Finset.univ
    let S : Finset (Fin 3) := {0, 2}
    let hC : C.Nonempty := ⟨0, Finset.mem_univ _⟩
    G.IsTwinClass (C : Set (Fin 3)) ∧
    G.IsClique (C : Set (Fin 3)) ∧
    classMinCount t C hC ≤ (S ∩ C).card ∧
    (0 : Fin 3) ∈ S ∩ C ∧
    t 0 = classThreshold t C hC ∧
    degIn G S 0 < classThreshold t C hC ∧
    ¬ (∀ u ∈ C, degIn G S u < t u) := by
  dsimp only
  have htw : (completeGraph (Fin 3)).IsTwinClass
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [SimpleGraph.isTwinClass_iff]
    intro u v _ _ huv
    refine ⟨huv, fun w hwu hwv => ?_⟩
    simp [completeGraph, hwu.symm, hwv.symm]
  have hcl : (completeGraph (Fin 3)).IsClique
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u _ v _ huv; exact huv
  have hd0 : degIn (completeGraph (Fin 3)) ({0, 2} : Finset (Fin 3)) 0 <
      classThreshold (![2, 2, 3] : Fin 3 → ℕ) Finset.univ ⟨0, Finset.mem_univ _⟩ := by
    rw [degIn_eq_card_filter]; decide
  refine ⟨htw, hcl, by decide, by decide, by decide, hd0, ?_⟩
  intro hall
  have h1 : degIn (completeGraph (Fin 3)) ({0, 2} : Finset (Fin 3)) 1 <
      (![2, 2, 3] : Fin 3 → ℕ) 1 :=
    hall 1 (Finset.mem_univ _)
  rw [degIn_eq_card_filter] at h1
  exact absurd h1 (by decide)

/-- **Repaired Lemma 3** (`hslemma3`, `main.tex:458–472`): in a clique twin class `C`, if all
minimum-threshold vertices of `C` belong to `S` and `u₀ ∈ S ∩ C` has threshold `t(C)`, then every
vertex `u ∈ C` satisfies `degIn G S u < t u` if and only if `degIn G S u₀ < t(C)`. -/
theorem hslemma3 (G : SimpleGraph V)
    (t : V → ℕ) (C S : Finset V) (hC : C.Nonempty)
    (htwin : G.IsTwinClass (C : Set V)) (hclq : G.IsClique (C : Set V))
    (hmin_sub : ∀ v ∈ C, t v = classThreshold t C hC → v ∈ S)
    (u₀ : V) (hu₀C : u₀ ∈ C) (hu₀S : u₀ ∈ S) (ht₀ : t u₀ = classThreshold t C hC) :
    (∀ u ∈ C, degIn G S u < t u) ↔ degIn G S u₀ < classThreshold t C hC := by
  classical
  constructor
  · intro h; rw [← ht₀]; exact h u₀ hu₀C
  · intro h u hu
    have hdeg := degIn_clique_twinClass S htwin hclq hu hu₀C
    simp only [hu₀S, ↓reduceIte] at hdeg
    by_cases huS : u ∈ S
    · simp only [huS, ↓reduceIte] at hdeg
      have heq : degIn G S u = degIn G S u₀ := by omega
      rw [heq]
      exact lt_of_lt_of_le h (classThreshold_le t C hC hu)
    · simp only [huS, ↓reduceIte, Nat.add_zero] at hdeg
      have hgt : classThreshold t C hC < t u := by
        have hle := classThreshold_le t C hC hu
        have hne : t u ≠ classThreshold t C hC := fun heq => huS (hmin_sub u hu heq)
        omega
      omega

end TwinClassLemmas

/-! ### Lemma 4: Exact ILP characterization on a twin partition -/

section NDILPCharacterization

variable {V : Type*}

/-- A finite twin partition of `G` indexed by `Fin k` with nonempty pairwise disjoint classes. -/
structure FinTwinPartition (G : SimpleGraph V) (k : ℕ) where
  /-- The `k` twin classes. -/
  cls : Fin k → Finset V
  /-- Every class is nonempty. -/
  nonempty : ∀ i, (cls i).Nonempty
  /-- Distinct classes are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (cls i) (cls j)
  /-- Every vertex belongs to some class. -/
  cover : ∀ v, ∃ i, v ∈ cls i
  /-- Every class is a twin class of `G`. -/
  isTwin : ∀ i, G.IsTwinClass (cls i : Set V)

/-- Whether class `i` is a nontrivial clique (contains at least one internal edge). -/
@[expose] def FinTwinPartition.isCliqueClass {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) (i : Fin k) : Prop :=
  ∃ u ∈ P.cls i, ∃ v ∈ P.cls i, G.Adj u v

/-- Characterization lemma for `FinTwinPartition.isCliqueClass`. -/
theorem FinTwinPartition.isCliqueClass_def {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) (i : Fin k) :
    P.isCliqueClass i ↔ ∃ u ∈ P.cls i, ∃ v ∈ P.cls i, G.Adj u v := Iff.rfl

/-- Adjacency in the type graph `H` between distinct twin classes `i` and `j`. -/
@[expose] def FinTwinPartition.typeAdj {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) (i j : Fin k) : Prop :=
  i ≠ j ∧ ∃ u ∈ P.cls i, ∃ v ∈ P.cls j, G.Adj u v

theorem FinTwinPartition.isClique_of_isCliqueClass {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) {i : Fin k} (h : P.isCliqueClass i) :
    G.IsClique (P.cls i : Set V) := by
  rcases (P.isTwin i).isClique_or_isIndepSet with hc | hi
  · exact hc
  · obtain ⟨u, hu, v, hv, huv⟩ := h
    exact (hi hu hv huv.ne huv).elim

theorem FinTwinPartition.isIndepSet_of_not_isCliqueClass {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) {i : Fin k} (h : ¬ P.isCliqueClass i) :
    G.IsIndepSet (P.cls i : Set V) := by
  intro u hu v hv _ hadj
  exact h ⟨u, hu, v, hv, hadj⟩

/-- Between distinct classes `i ≠ j`, either all pairs are adjacent (when `P.typeAdj i j`) or none
are. -/
theorem FinTwinPartition.adj_between_iff {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) {i j : Fin k} (hij : i ≠ j)
    {u v : V} (hu : u ∈ P.cls i) (hv : v ∈ P.cls j) :
    G.Adj u v ↔ P.typeAdj i j := by
  have hdisj : Disjoint (P.cls i : Set V) (P.cls j : Set V) :=
    Finset.disjoint_coe.mpr (P.disjoint i j hij)
  rcases (P.isTwin i).adj_between_disjoint (P.isTwin j) hdisj with hall | hnone
  · constructor
    · intro hadj; exact ⟨hij, u, hu, v, hv, hadj⟩
    · intro _; exact hall hu hv
  · constructor
    · intro hadj; exact (hnone hu hv hadj).elim
    · rintro ⟨_, u', hu', v', hv', hadj⟩; exact (hnone hu' hv' hadj).elim

/-- Exact decomposition of `degIn G S u` for `u ∈ P.cls i` in terms of class cardinalities
`x j = (S ∩ P.cls j).card`. -/
theorem FinTwinPartition.degIn_eq_sum {G : SimpleGraph V} {k : ℕ}
    [DecidableEq V] (P : FinTwinPartition G k)
    [DecidablePred P.isCliqueClass] [DecidableRel P.typeAdj]
    (S : Finset V) (i : Fin k) (u : V) (hu : u ∈ P.cls i) :
    degIn G S u =
      (if P.isCliqueClass i then (S ∩ P.cls i).card - (if u ∈ S then 1 else 0) else 0) +
      ∑ j ∈ Finset.univ.filter (fun j => P.typeAdj i j), (S ∩ P.cls j).card := by
  classical
  rw [degIn_eq_card_filter]
  have hpart : S = Finset.univ.biUnion (fun j : Fin k => S ∩ P.cls j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hwS; obtain ⟨j, hj⟩ := P.cover w; exact ⟨j, hwS, hj⟩
    · rintro ⟨_, hwS, _⟩; exact hwS
  have hfilt : S.filter (fun w => G.Adj u w) =
      Finset.univ.biUnion (fun j : Fin k => (S ∩ P.cls j).filter (fun w => G.Adj u w)) := by
    conv_lhs => rw [hpart]
    rw [Finset.filter_biUnion]
  have hpwd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun j => (S ∩ P.cls j).filter (fun w => G.Adj u w)) := by
    intro a _ b _ hab
    exact ((P.disjoint a b hab).mono Finset.inter_subset_right Finset.inter_subset_right).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hfilt, Finset.card_biUnion (fun a ha b hb hab => hpwd ha hb hab)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · by_cases hclq : P.isCliqueClass i
    · simp only [hclq, ↓reduceIte]
      have hC := P.isClique_of_isCliqueClass hclq
      have hfilt_i : (S ∩ P.cls i).filter (fun w => G.Adj u w) = (S ∩ P.cls i).erase u := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hwS, hwC⟩, hadj⟩; exact ⟨hadj.ne.symm, hwS, hwC⟩
        · rintro ⟨hne, hwS, hwC⟩; exact ⟨⟨hwS, hwC⟩, hC hu hwC hne.symm⟩
      rw [hfilt_i]
      by_cases huS : u ∈ S
      · simp only [huS, ↓reduceIte]
        exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨huS, hu⟩)
      · simp only [huS, ↓reduceIte, Nat.sub_zero]
        rw [Finset.erase_eq_of_notMem (by simp [huS])]
    · simp only [hclq, ↓reduceIte]
      have hind := P.isIndepSet_of_not_isCliqueClass hclq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw hadj
      exact hind hu (Finset.mem_inter.mp hw).2 hadj.ne hadj
  · have herase : Finset.univ.filter (fun j => P.typeAdj i j) ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1.symm, Finset.mem_univ j⟩
    rw [← Finset.sum_subset herase]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hadj_ij : P.typeAdj i j := (Finset.mem_filter.mp hj).2
      have hfilt_j : (S ∩ P.cls j).filter (fun w => G.Adj u w) = S ∩ P.cls j := by
        rw [Finset.filter_eq_self]
        intro w hw
        exact (P.adj_between_iff hadj_ij.1 hu (Finset.mem_inter.mp hw).2).mpr hadj_ij
      rw [hfilt_j]
    · intro j hj hnot
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hnt : ¬ P.typeAdj i j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw hadj
      exact hnt ((P.adj_between_iff hij hu (Finset.mem_inter.mp hw).2).mp hadj)

/-- **Lemma 4** (`main.tex:481–492`): Exact characterization of `HasHarmlessSet G t target` on a
`k`-class twin partition `P` via guesses `mask : Fin k → Bool` (`false` = `𝒞_1`, `true` = `𝒞_2`
for clique classes) and class counts `x : Fin k → ℕ`. -/
theorem nd_ilp_characterization {G : SimpleGraph V} {k : ℕ}
    (P : FinTwinPartition G k) [DecidablePred P.isCliqueClass] [DecidableRel P.typeAdj]
    (t : V → ℕ) (target : ℕ) :
    HasHarmlessSet G t target ↔
      ∃ (mask : Fin k → Bool) (x : Fin k → ℕ),
        (∀ i : Fin k, x i ≤ (P.cls i).card) ∧
        (∀ i : Fin k, P.isCliqueClass i →
          if mask i then classMinCount t (P.cls i) (P.nonempty i) ≤ x i
          else x i < classMinCount t (P.cls i) (P.nonempty i)) ∧
        (∀ i : Fin k,
          let extSum := ∑ j ∈ Finset.univ.filter (fun j => P.typeAdj i j), x j
          if P.isCliqueClass i then
            if mask i then
              (x i - 1) + extSum < classThreshold t (P.cls i) (P.nonempty i)
            else
              x i + extSum < classThreshold t (P.cls i) (P.nonempty i)
          else
            extSum < classThreshold t (P.cls i) (P.nonempty i)) ∧
        target ≤ ∑ i : Fin k, x i := by
  classical
  constructor
  · rintro ⟨S, hharmless, hcard⟩
    let x : Fin k → ℕ := fun i => (S ∩ P.cls i).card
    let mask : Fin k → Bool := fun i =>
      decide (classMinCount t (P.cls i) (P.nonempty i) ≤ x i)
    refine ⟨mask, x, fun i => Finset.card_le_card Finset.inter_subset_right, ?_, ?_, ?_⟩
    · intro i _
      dsimp only [mask]
      by_cases hle : classMinCount t (P.cls i) (P.nonempty i) ≤ x i
      · simp [hle]
      · simp [hle]; omega
    · intro i
      dsimp only
      by_cases hclq : P.isCliqueClass i
      · simp only [hclq, ↓reduceIte]
        by_cases hle : classMinCount t (P.cls i) (P.nonempty i) ≤ x i
        · have hmi : mask i = true := decide_eq_true hle
          simp only [hmi, ↓reduceIte]
          obtain ⟨u₀, hu₀C, ht₀⟩ := exists_mem_classThreshold t (P.cls i) (P.nonempty i)
          have hdeg := P.degIn_eq_sum S i u₀ hu₀C
          simp only [hclq, ↓reduceIte] at hdeg
          have hlt := hharmless u₀
          rw [ht₀, hdeg] at hlt
          by_cases hu₀S : u₀ ∈ S
          · simpa [hu₀S, x] using hlt
          · simp only [hu₀S, ↓reduceIte, Nat.sub_zero] at hlt
            dsimp only [x]
            omega
        · have hmi : mask i = false := decide_eq_false hle
          simp only [hmi, Bool.false_eq_true, ↓reduceIte]
          have hlt_α : x i < classMinCount t (P.cls i) (P.nonempty i) := by omega
          have hex : ∃ u₀ ∈ P.cls i, u₀ ∉ S ∧ t u₀ = classThreshold t (P.cls i) (P.nonempty i) := by
            by_contra hnone; push Not at hnone
            have hsub : (P.cls i).filter (fun v => t v = classThreshold t (P.cls i) (P.nonempty i))
                ⊆ S ∩ P.cls i := by
              intro v hv
              obtain ⟨hvC, htv⟩ := Finset.mem_filter.mp hv
              exact Finset.mem_inter.mpr ⟨by_contra fun hvS => hnone v hvC hvS htv, hvC⟩
            have hle' := Finset.card_le_card hsub
            exact absurd hle' (not_le_of_gt hlt_α)
          obtain ⟨u₀, hu₀C, hu₀S, ht₀⟩ := hex
          have hdeg := P.degIn_eq_sum S i u₀ hu₀C
          simp only [hclq, hu₀S, ↓reduceIte, Nat.sub_zero] at hdeg
          have hlt := hharmless u₀
          rw [ht₀, hdeg] at hlt
          exact hlt
      · simp only [hclq, ↓reduceIte]
        obtain ⟨u₀, hu₀C, ht₀⟩ := exists_mem_classThreshold t (P.cls i) (P.nonempty i)
        have hdeg := P.degIn_eq_sum S i u₀ hu₀C
        simp only [hclq, ↓reduceIte, Nat.zero_add] at hdeg
        have hlt := hharmless u₀
        rw [ht₀, hdeg] at hlt
        exact hlt
    · have hpart : S = Finset.univ.biUnion (fun i : Fin k => S ∩ P.cls i) := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hwS; obtain ⟨i, hi⟩ := P.cover w; exact ⟨i, hwS, hi⟩
        · rintro ⟨_, hwS, _⟩; exact hwS
      have hpwd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          (fun i => S ∩ P.cls i) :=
        fun a _ b _ hab =>
          (P.disjoint a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum : S.card = ∑ i : Fin k, x i := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion (fun a ha b hb hab => hpwd ha hb hab)
      omega
  · rintro ⟨mask, x, hx_le, hx_mask, hx_thr, hx_target⟩
    have hchoose : ∀ i : Fin k, ∃ Si : Finset V, Si ⊆ P.cls i ∧ Si.card = x i ∧
        (classMinCount t (P.cls i) (P.nonempty i) ≤ x i →
          ∀ v ∈ P.cls i, t v = classThreshold t (P.cls i) (P.nonempty i) → v ∈ Si) := by
      intro i
      let M := (P.cls i).filter (fun v => t v = classThreshold t (P.cls i) (P.nonempty i))
      by_cases hle : M.card ≤ x i
      · have hrest : x i - M.card ≤ ((P.cls i) \ M).card := by
          have hdisj : M ⊆ P.cls i := Finset.filter_subset _ _
          have hcard_sdiff := Finset.card_sdiff_of_subset hdisj
          have hle_i := hx_le i
          omega
        obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest
        refine ⟨M ∪ R, Finset.union_subset (Finset.filter_subset _ _)
          (hRsub.trans Finset.sdiff_subset), ?_, fun _ v hv htv =>
            Finset.mem_union_left R (Finset.mem_filter.mpr ⟨hv, htv⟩)⟩
        have hdisj : Disjoint M R :=
          Finset.disjoint_sdiff.mono_right hRsub
        rw [Finset.card_union_of_disjoint hdisj, hRcard]
        omega
      · obtain ⟨Si, hSisub, hSicard⟩ := Finset.exists_subset_card_eq (hx_le i)
        exact ⟨Si, hSisub, hSicard, fun hle' => (hle hle').elim⟩
    choose S_cls hSsub hScard hSmin using hchoose
    let S : Finset V := Finset.univ.biUnion S_cls
    have hS_inter : ∀ i : Fin k, S ∩ P.cls i = S_cls i := by
      intro i
      ext v
      simp only [S, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hvj⟩, hvi⟩
        have hij : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.disjoint j i hne) (hSsub j hvj) hvi
        exact hij ▸ hvj
      · intro hvi; exact ⟨⟨i, hvi⟩, hSsub i hvi⟩
    have hS_card : S.card = ∑ i : Fin k, x i := by
      have hpwd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S_cls :=
        fun a _ b _ hab => (P.disjoint a b hab).mono (hSsub a) (hSsub b)
      rw [Finset.card_biUnion (fun a ha b hb hab => hpwd ha hb hab)]
      exact Finset.sum_congr rfl fun i _ => hScard i
    refine ⟨S, fun u => ?_, by omega⟩
    obtain ⟨i, huC⟩ := P.cover u
    have hdeg := P.degIn_eq_sum S i u huC
    have hsum_x : ∑ j ∈ Finset.univ.filter (fun j => P.typeAdj i j), (S ∩ P.cls j).card =
        ∑ j ∈ Finset.univ.filter (fun j => P.typeAdj i j), x j :=
      Finset.sum_congr rfl fun j _ => by rw [hS_inter j, hScard j]
    rw [hsum_x, hS_inter i, hScard i] at hdeg
    have hthr_i := hx_thr i
    dsimp only at hthr_i
    by_cases hclq : P.isCliqueClass i
    · simp only [hclq, ↓reduceIte] at hdeg hthr_i
      have hmask_i := hx_mask i hclq
      by_cases hmi : mask i = true
      · simp only [hmi, ↓reduceIte] at hmask_i hthr_i
        by_cases huS : u ∈ S
        · simp only [huS, ↓reduceIte] at hdeg
          exact lt_of_lt_of_le (hdeg ▸ hthr_i) (classThreshold_le t (P.cls i) (P.nonempty i) huC)
        · simp only [huS, ↓reduceIte, Nat.sub_zero] at hdeg
          have hu_not_min : t u ≠ classThreshold t (P.cls i) (P.nonempty i) := by
            intro heq
            have hmem : u ∈ S_cls i := hSmin i hmask_i u huC heq
            exact huS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
          have hgt : classThreshold t (P.cls i) (P.nonempty i) < t u := by
            have hle := classThreshold_le t (P.cls i) (P.nonempty i) huC
            omega
          have hx_pos : 1 ≤ x i := (one_le_classMinCount t (P.cls i) (P.nonempty i)).trans hmask_i
          omega
      · have hmf : mask i = false := Bool.eq_false_iff.mpr hmi
        simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hmask_i hthr_i
        have hle_deg :
            degIn G S u ≤ x i + ∑ j ∈ Finset.univ.filter (fun j => P.typeAdj i j), x j := by
          rw [hdeg]; split_ifs <;> omega
        exact lt_of_le_of_lt hle_deg
          (lt_of_lt_of_le hthr_i (classThreshold_le t (P.cls i) (P.nonempty i) huC))
    · simp only [hclq, ↓reduceIte, Nat.zero_add] at hdeg hthr_i
      rw [hdeg]
      exact lt_of_lt_of_le hthr_i (classThreshold_le t (P.cls i) (P.nonempty i) huC)

end NDILPCharacterization

end Papers.arxiv_2111_06267
