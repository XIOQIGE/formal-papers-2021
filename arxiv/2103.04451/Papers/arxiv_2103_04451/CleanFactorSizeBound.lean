module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.CleanFactorBijection
import Mathlib.Algebra.BigOperators.Fin

/-!
# Level Bijections at Arbitrary Steps, Terminal Clean-Factor Graph, and Size Bounds

Establishes canonical level bijections across arbitrary steps `m ≥ j` of the clean-factor series,
defines the terminal clean-factor multipartite graph `cleanTerminalGraph G`, decomposes its vertex
count into vertices, maximal cliques, and nonempty strict chains of non-simple clique
intersections, and proves the linear size bound (`Theorem 3`).

## Main declarations

- `partZeroEquiv`, `partOneEquiv`, `partLiftEquiv`.
- `partZeroVertexCliqueEquivAt`, `partOneVertexCliqueEquivAt`, `partTwoVertexCliqueEquivAt`,
  `cleanNbr1_map_eq_maximalCliquesContaining`, `levelVertexCliqueListEquiv`.
- `cleanTerminalIndex`, `cleanTerminalGraph`, `factorSeries_cleanTerminalIndex_eq_some`,
  `factorSeries_cleanTerminalIndex_succ_eq_none`, `eq_cleanTerminalIndex_of_terminal`,
  `heq_cleanTerminalGraph_of_terminal`.
- `nonemptyNonSimpleCliqueChains`, `card_terminalGraph_eq`.
- `card_terminalGraph_le`, `card_cleanTerminalGraph_le` (Theorem 3).

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Lemma 2 (lines 478–492): `partZeroVertexCliqueEquivAt`,
    `partOneVertexCliqueEquivAt`, `partTwoVertexCliqueEquivAt`,
    `cleanNbr1_map_eq_maximalCliquesContaining`.
  - Theorem 1 at arbitrary step `m ≥ j` (lines 541–544): `partLiftEquiv`,
    `levelVertexCliqueListEquiv`, `card_terminalGraph_eq`.
  - Theorem 3 (lines 784–794): `card_terminalGraph_le`,
    `card_cleanTerminalGraph_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

/-! ### 1. Level-`0`, level-`1`, and lifted level-`j` bijections -/

section GeneralLevelBijections

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Canonical bijection between level `0` of step `m` and `PartZero H`. -/
@[expose] noncomputable def partZeroEquiv {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P) :
    { x : P.Vertex // x ∈ P.graph.part 0 } ≃ PartZero H := by
  refine (Equiv.ofBijective
    (fun u : PartZero H ↦
      (⟨cleanSeriesEmbedBase H hP u.1,
        (cleanSeriesEmbedBase_mem_part_zero_iff H hP u.1).mpr u.2⟩ :
        { x : P.Vertex // x ∈ P.graph.part 0 }))
    ⟨fun u₁ u₂ h ↦ Subtype.ext ((cleanSeriesEmbedBase H hP).injective (congrArg Subtype.val h)),
      fun x ↦ ?_⟩).symm
  obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP x.2
  exact ⟨u, Subtype.ext hu⟩

@[simp]
theorem partZeroEquiv_symm_apply_val {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P) (u : PartZero H) :
    ((partZeroEquiv H hP).symm u).1 = cleanSeriesEmbedBase H hP u.1 := rfl

@[simp]
theorem cleanSeriesEmbedBase_partZeroEquiv {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part 0 }) :
    cleanSeriesEmbedBase H hP (partZeroEquiv H hP x).1 = x.1 :=
  congrArg Subtype.val ((partZeroEquiv H hP).symm_apply_apply x)

/-- Canonical bijection between level `1` of step `m` and `PartOne H`. -/
@[expose] noncomputable def partOneEquiv {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P) :
    { x : P.Vertex //
        x ∈ P.graph.part ⟨1, Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)⟩ } ≃
      PartOne H := by
  refine (Equiv.ofBijective
    (fun y : PartOne H ↦
      (⟨cleanSeriesEmbedBase H hP y.1,
        (cleanSeriesEmbedBase_mem_part_one_iff H hP y.1).mpr y.2⟩ :
        { x : P.Vertex //
          x ∈ P.graph.part ⟨1, Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)⟩ }))
    ⟨fun y₁ y₂ h ↦ Subtype.ext ((cleanSeriesEmbedBase H hP).injective (congrArg Subtype.val h)),
      fun x ↦ ?_⟩).symm
  obtain ⟨y, hy⟩ := exists_cleanSeriesEmbedBase_of_mem_part_one H hP x.2
  exact ⟨y, Subtype.ext hy⟩

@[simp]
theorem partOneEquiv_symm_apply_val {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P) (y : PartOne H) :
    ((partOneEquiv H hP).symm y).1 = cleanSeriesEmbedBase H hP y.1 := rfl

@[simp]
theorem cleanSeriesEmbedBase_partOneEquiv {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (x : { x : P.Vertex //
      x ∈ P.graph.part ⟨1, Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)⟩ }) :
    cleanSeriesEmbedBase H hP (partOneEquiv H hP x).1 = x.1 :=
  congrArg Subtype.val ((partOneEquiv H hP).symm_apply_apply x)

/-- Canonical lifting bijection from level `j` of step `j` onto level `j` of any step `m ≥ j`. -/
@[expose] noncomputable def partLiftEquiv {j m : ℕ} (hjm : j ≤ m) {Pj : PartiteGraphAt (j + 1)}
    {Pm : PartiteGraphAt (m + 1)} (hPj : factorSeries cleanFactorCandidates H j = some Pj)
    (hPm : factorSeries cleanFactorCandidates H m = some Pm) :
    { x : Pj.Vertex // x ∈ Pj.graph.part ⟨j, Nat.lt_succ_self j⟩ } ≃
      { x : Pm.Vertex // x ∈ Pm.graph.part ⟨j, Nat.lt_succ_of_le hjm⟩ } :=
  Equiv.ofBijective
    (fun x ↦ ⟨cleanSeriesLift H hjm hPj hPm x.1,
      (cleanSeriesLift_mem_part_iff H hjm hPj hPm (Nat.lt_succ_self j) x.1).mpr x.2⟩)
    ⟨fun x₁ x₂ h ↦ Subtype.ext ((cleanSeriesLift H hjm hPj hPm).injective (congrArg Subtype.val h)),
      fun y ↦ by
        obtain ⟨x, hx, hlift⟩ :=
          exists_cleanSeriesLift_of_mem_part H hjm hPj hPm (Nat.lt_succ_self j) y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hlift⟩⟩

@[simp]
theorem partLiftEquiv_apply_val {j m : ℕ} (hjm : j ≤ m) {Pj : PartiteGraphAt (j + 1)}
    {Pm : PartiteGraphAt (m + 1)} (hPj : factorSeries cleanFactorCandidates H j = some Pj)
    (hPm : factorSeries cleanFactorCandidates H m = some Pm)
    (x : { x : Pj.Vertex // x ∈ Pj.graph.part ⟨j, Nat.lt_succ_self j⟩ }) :
    (partLiftEquiv H hjm hPj hPm x).1 = cleanSeriesLift H hjm hPj hPm x.1 := rfl

@[simp]
theorem cleanSeriesLift_partLiftEquiv_symm {j m : ℕ} (hjm : j ≤ m) {Pj : PartiteGraphAt (j + 1)}
    {Pm : PartiteGraphAt (m + 1)} (hPj : factorSeries cleanFactorCandidates H j = some Pj)
    (hPm : factorSeries cleanFactorCandidates H m = some Pm)
    (y : { x : Pm.Vertex // x ∈ Pm.graph.part ⟨j, Nat.lt_succ_of_le hjm⟩ }) :
    cleanSeriesLift H hjm hPj hPm ((partLiftEquiv H hjm hPj hPm).symm y).1 = y.1 :=
  congrArg Subtype.val ((partLiftEquiv H hjm hPj hPm).apply_symm_apply y)

end GeneralLevelBijections

section GraphLevelBijections

variable {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- Lemma 2 (level `0` at step `m`): canonical bijection between `V₀` at step `m`
and `V`. -/
@[expose] noncomputable def partZeroVertexCliqueEquivAt {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P) :
    { x : P.Vertex // x ∈ P.graph.part 0 } ≃ V :=
  (partZeroEquiv (vertexCliqueIncidence G) hP).trans (partZeroVertexCliqueEquiv G)

@[simp]
theorem partZeroVertexCliqueEquivAt_apply {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part 0 }) :
    partZeroVertexCliqueEquivAt G hP x =
      partZeroVertexCliqueEquiv G (partZeroEquiv (vertexCliqueIncidence G) hP x) := rfl

/-- Lemma 2 (level `1` at step `m`): canonical bijection between `V₁` at step `m`
and the maximal cliques of `G`. -/
@[expose] noncomputable def partOneVertexCliqueEquivAt {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P) :
    { x : P.Vertex //
        x ∈ P.graph.part ⟨1, Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)⟩ } ≃
      { C : Finset V // C ∈ G.maximalCliquesFinset } :=
  (partOneEquiv (vertexCliqueIncidence G) hP).trans (partOneVertexCliqueEquiv G)

@[simp]
theorem partOneVertexCliqueEquivAt_apply {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P)
    (x : { x : P.Vertex //
      x ∈ P.graph.part ⟨1, Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)⟩ }) :
    partOneVertexCliqueEquivAt G hP x =
      partOneVertexCliqueEquiv G (partOneEquiv (vertexCliqueIncidence G) hP x) := rfl

/-- Lemma 2 (level `2` at step `m ≥ 2`): canonical bijection between `V₂` at step
`m` and `nonSimpleCliqueInters G`. -/
noncomputable def partTwoVertexCliqueEquivAt {m : ℕ} (hm : 2 ≤ m) {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨2, Nat.lt_succ_of_le hm⟩ } ≃
      { O : Finset V // O ∈ nonSimpleCliqueInters G } :=
  let hs₂ := isSome_factorSeries_of_le (cand := cleanFactorCandidates)
    (H := vertexCliqueIncidence G) (by omega) hm (Option.isSome_iff_exists.mpr ⟨P, hP⟩)
  ((partLiftEquiv (vertexCliqueIncidence G) hm (Option.some_get hs₂).symm hP).symm.trans
    (levels012Equiv (vertexCliqueIncidence G) _ (Option.some_get hs₂).symm)).trans
    (nonSimpleFamilyIntersVertexCliqueEquiv G)

@[simp]
theorem partTwoVertexCliqueEquivAt_apply_val {m : ℕ} (hm : 2 ≤ m) {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨2, Nat.lt_succ_of_le hm⟩ }) :
    (partTwoVertexCliqueEquivAt G hm hP x).1 =
      (cleanNbr0 (vertexCliqueIncidence G) P hP x.1).map
        (partZeroVertexCliqueEquiv G).toEmbedding := by
  let hs₂ := isSome_factorSeries_of_le (cand := cleanFactorCandidates)
    (H := vertexCliqueIncidence G) (by omega) hm (Option.isSome_iff_exists.mpr ⟨P, hP⟩)
  have hP₂ : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) 2 =
      some ((factorSeries cleanFactorCandidates (vertexCliqueIncidence G) 2).get hs₂) :=
    (Option.some_get hs₂).symm
  change (cleanNbr0 (vertexCliqueIncidence G) _ hP₂
    ((partLiftEquiv (vertexCliqueIncidence G) hm hP₂ hP).symm x).1).map
    (partZeroVertexCliqueEquiv G).toEmbedding = _
  rw [← cleanNbr0_cleanSeriesLift (vertexCliqueIncidence G) hm hP₂ hP,
    cleanSeriesLift_partLiftEquiv_symm]

/-- Lemma 2 (second part specialized to `G`): for every `x ∈ V₂` at step `m ≥ 2`,
its level-`1` neighbourhood in `G.maximalCliquesFinset` equals `maximalCliquesContaining G` of its
level-`0` neighbourhood in `V`. -/
theorem cleanNbr1_map_eq_maximalCliquesContaining {m : ℕ} (hm : 2 ≤ m)
    {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨2, Nat.lt_succ_of_le hm⟩) :
    (cleanNbr1 (vertexCliqueIncidence G) P hP x).map (partOneVertexCliqueEquiv G).toEmbedding =
      maximalCliquesContaining G
        ((cleanNbr0 (vertexCliqueIncidence G) P hP x).map
          (partZeroVertexCliqueEquiv G).toEmbedding) := by
  rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two (vertexCliqueIncidence G) hm hP hx,
    maximalCliquesContaining_def]
  ext C
  rw [Finset.mem_map_equiv, mem_containing_iff, mem_containing_iff, Finset.subset_iff,
    Finset.subset_iff]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun u _ ↦ by
    simpa using (mem_baseFamily_vertexCliqueIncidence_iff G
      ((partOneVertexCliqueEquiv G).symm C) u)

/-- Theorem 1 at arbitrary step `m ≥ j ≥ 2`: level `j` at step `m` is in canonical
bijection with strict `(· ⊂ ·)`-chains of length `j - 1` in `nonSimpleCliqueInters G`. -/
noncomputable def levelVertexCliqueListEquiv {j m : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m)
    {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨j, Nat.lt_succ_of_le hjm⟩ } ≃
      { L : List (Finset V) //
        L.length = j - 1 ∧ L.IsChain (· ⊂ ·) ∧ ∀ O ∈ L, O ∈ nonSimpleCliqueInters G } :=
  let hsj := isSome_factorSeries_of_le (cand := cleanFactorCandidates)
    (H := vertexCliqueIncidence G) (by omega) hjm (Option.isSome_iff_exists.mpr ⟨P, hP⟩)
  (partLiftEquiv (vertexCliqueIncidence G) hjm (Option.some_get hsj).symm hP).symm.trans
    (cleanCharListVertexCliqueEquiv G hj (Option.some_get hsj).symm)

@[simp]
theorem levelVertexCliqueListEquiv_apply_val {j m : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m)
    {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨j, Nat.lt_succ_of_le hjm⟩ }) :
    (levelVertexCliqueListEquiv G hj hjm hP x).1 =
      (cleanCharSeq (vertexCliqueIncidence G) P hP j x.1).map
        (Finset.map (partZeroVertexCliqueEquiv G).toEmbedding) := by
  let hsj := isSome_factorSeries_of_le (cand := cleanFactorCandidates)
    (H := vertexCliqueIncidence G) (by omega) hjm (Option.isSome_iff_exists.mpr ⟨P, hP⟩)
  have hPj : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) j =
      some ((factorSeries cleanFactorCandidates (vertexCliqueIncidence G) j).get hsj) :=
    (Option.some_get hsj).symm
  change (cleanCharListVertexCliqueEquiv G hj hPj
    ((partLiftEquiv (vertexCliqueIncidence G) hjm hPj hP).symm x)).1 = _
  rw [cleanCharListVertexCliqueEquiv_apply_val]
  congr 1
  rw [← cleanCharSeq_cleanSeriesLift (vertexCliqueIncidence G) hjm hPj hP (Nat.le_succ j),
    cleanSeriesLift_partLiftEquiv_symm]

end GraphLevelBijections

/-! ### 2. Terminal clean-factor graph API and exact vertex decomposition -/

section TerminalGraph

variable {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- The step index `m ≥ 1` at which the clean-factor series of `G` terminates. -/
noncomputable def cleanTerminalIndex : ℕ := by
  classical exact Nat.find (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G)

/-- The terminal step index of `G` is at least `1`. -/
theorem one_le_cleanTerminalIndex : 1 ≤ cleanTerminalIndex G := by
  classical
  exact (Nat.find_spec (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G)).1

/-- At step `cleanTerminalIndex G + 1`, the clean-factor series of `G` is `none`. -/
@[simp]
theorem factorSeries_cleanTerminalIndex_succ_eq_none :
    factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (cleanTerminalIndex G + 1) =
      none := by
  classical
  exact (Nat.find_spec (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G)).2

/-- `cleanTerminalIndex G` equals `Nat.find` applied to the termination proof. -/
theorem cleanTerminalIndex_def :
    cleanTerminalIndex G =
      Nat.find (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G) := by
  refine le_antisymm ?_
    (Nat.find_min' _ ⟨one_le_cleanTerminalIndex G, factorSeries_cleanTerminalIndex_succ_eq_none G⟩)
  classical
  rw [cleanTerminalIndex]

/-- At step `cleanTerminalIndex G`, the clean-factor series of `G` is `some`. -/
theorem isSome_factorSeries_cleanTerminalIndex :
    (factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (cleanTerminalIndex G)).isSome :=
  by
  classical
  have h1 : 1 ≤ cleanTerminalIndex G := one_le_cleanTerminalIndex G
  rcases eq_or_lt_of_le h1 with heq | hlt
  · rw [← heq]
    simp
  · rw [Option.isSome_iff_ne_none]
    intro hnone
    have hlt' : 1 < Nat.find (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G) := by
      rwa [← cleanTerminalIndex_def]
    have hmin := Nat.find_min (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G)
      (m := cleanTerminalIndex G - 1) (by rw [cleanTerminalIndex_def]; omega)
    exact hmin ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- The multipartite graph `M` obtained at termination of the clean-factor series of `G`. -/
noncomputable def cleanTerminalGraph : PartiteGraphAt (cleanTerminalIndex G + 1) :=
  (factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (cleanTerminalIndex G)).get
    (isSome_factorSeries_cleanTerminalIndex G)

/-- `factorSeries` at `cleanTerminalIndex G` evaluates to `some (cleanTerminalGraph G)`. -/
@[simp]
theorem factorSeries_cleanTerminalIndex_eq_some :
    factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (cleanTerminalIndex G) =
      some (cleanTerminalGraph G) :=
  (Option.some_get (isSome_factorSeries_cleanTerminalIndex G)).symm

/-- Uniqueness of the terminal step index: if step `m` is `some M` and step `m + 1` is `none`, then
`m = cleanTerminalIndex G`. -/
theorem eq_cleanTerminalIndex_of_terminal {m : ℕ} {M : PartiteGraphAt (m + 1)}
    (hM : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some M)
    (hstop : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (m + 1) = none) :
    m = cleanTerminalIndex G := by
  classical
  have hm1 : 1 ≤ m := one_le_of_factorSeries_eq_some hM
  have hle : cleanTerminalIndex G ≤ m :=
    Nat.find_min' (seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence G) ⟨hm1, hstop⟩
  by_contra hne
  have hlt : cleanTerminalIndex G + 1 ≤ m := by omega
  have hnone := factorSeries_eq_none_of_le (factorSeries_cleanTerminalIndex_succ_eq_none G)
    (by omega) hlt
  rw [hM] at hnone
  simp at hnone

/-- Uniqueness of the terminal graph: if step `m` is `some M` and step `m + 1` is `none`, then
`HEq M (cleanTerminalGraph G)`. -/
theorem heq_cleanTerminalGraph_of_terminal {m : ℕ} {M : PartiteGraphAt (m + 1)}
    (hM : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some M)
    (hstop : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (m + 1) = none) :
    HEq M (cleanTerminalGraph G) := by
  have hm : m = cleanTerminalIndex G := eq_cleanTerminalIndex_of_terminal G hM hstop
  subst hm
  exact heq_of_eq (factorSeries_prev_unique hM (factorSeries_cleanTerminalIndex_eq_some G))

/-- The finset of nonempty strict `(· ⊂ ·)`-chains in `nonSimpleCliqueInters G`. -/
noncomputable def nonemptyNonSimpleCliqueChains : Finset (List (Finset V)) := by
  classical
  exact (strictNonemptyChains Finset.univ).filter
    fun L ↦ L ≠ [] ∧ ∀ O ∈ L, O ∈ nonSimpleCliqueInters G

omit [Nonempty V] in
@[simp, grind =]
theorem mem_nonemptyNonSimpleCliqueChains_iff {L : List (Finset V)} :
    L ∈ nonemptyNonSimpleCliqueChains G ↔
      L ≠ [] ∧ L.IsChain (· ⊂ ·) ∧ ∀ O ∈ L, O ∈ nonSimpleCliqueInters G := by
  classical
  rw [nonemptyNonSimpleCliqueChains, Finset.mem_filter, mem_strictNonemptyChains_iff]
  refine ⟨fun ⟨⟨hch, _⟩, hne, hmem⟩ ↦ ⟨hne, hch, hmem⟩,
    fun ⟨hne, hch, hmem⟩ ↦ ⟨⟨hch, ?_⟩, hne, hmem⟩⟩
  intro A hA
  have hcard : 2 ≤ A.card := (mem_nonSimpleFamilyInters_iff.mp
    ((mem_nonSimpleCliqueInters_iff).mp (hmem A hA))).2.1
  exact ⟨Finset.card_pos.mp (by omega), Finset.subset_univ A⟩

/-- When `factorSeries` stops at `m + 1` (`step (m + 1) = none`), every chain in
`nonemptyNonSimpleCliqueChains G` has length at most `m - 1`. -/
theorem length_le_of_mem_nonemptyNonSimpleCliqueChains {m : ℕ} (hm1 : 1 ≤ m)
    (hstop : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (m + 1) = none)
    {L : List (Finset V)} (hL : L ∈ nonemptyNonSimpleCliqueChains G) :
    L.length ≤ m - 1 := by
  obtain ⟨hne, hch, hmem⟩ := (mem_nonemptyNonSimpleCliqueChains_iff G).mp hL
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  by_contra hgt
  have hk2 : 2 ≤ L.length + 1 := by omega
  have hpair : L.Pairwise (· ⊂ ·) := List.isChain_iff_pairwise.mp hch
  have hs : (factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (L.length + 1)).isSome :=
    (isSome_cleanFactorSeries_vertexCliqueIncidence_iff G hk2).mpr
      ⟨⟨fun i : Fin L.length ↦ L[i.1],
        fun _ _ hij ↦ hpair.rel_get_of_lt hij,
        fun i ↦ hmem _ (List.getElem_mem _)⟩⟩
  have hnone := factorSeries_eq_none_of_le hstop (by omega) (n := L.length + 1) (by omega)
  rw [hnone] at hs
  simp at hs

private lemma card_vertex_eq_sum_parts {W : Type*} {k : ℕ} (P : OrderedPartiteGraph W k)
    [Fintype W] : Fintype.card W = ∑ i : Fin k, (P.partFinset i).card := by
  classical
  have hcov : (Finset.univ : Finset W) = Finset.univ.biUnion P.partFinset := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, P.mem_partFinset, true_and, true_iff]
    exact P.exists_mem_part x
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint P.partFinset := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [P.mem_partFinset] at hxi hxj
    exact Set.disjoint_left.mp (P.part_disjoint hij) hxi hxj
  calc
    Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
    _ = (Finset.univ.biUnion P.partFinset).card := by rw [← hcov]
    _ = ∑ i : Fin k, (P.partFinset i).card := Finset.card_biUnion hdisj

/-- Exact vertex-cardinality decomposition of the terminal clean-factor graph `M`: its vertices
decompose into `V`, `G.maximalCliquesFinset`, and `nonemptyNonSimpleCliqueChains G`. -/
theorem card_terminalGraph_eq {m : ℕ} {M : PartiteGraphAt (m + 1)}
    (hM : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some M)
    (hstop : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (m + 1) = none) :
    Fintype.card M.Vertex =
      Fintype.card V + G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card := by
  classical
  have hm1 : 1 ≤ m := one_le_of_factorSeries_eq_some hM
  rw [card_vertex_eq_sum_parts M.graph]
  have hsum_parts :
      (∑ i : Fin (m + 1), (M.graph.partFinset i).card) =
        ∑ i : Fin (m + 1), Fintype.card { x : M.Vertex // x ∈ M.graph.part i } := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ M.graph.mem_partFinset)
  rw [hsum_parts]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : Fintype.card { x : M.Vertex // x ∈ M.graph.part (0 : Fin (d + 2)) } =
      Fintype.card V :=
    Fintype.card_congr (partZeroVertexCliqueEquivAt G hM)
  have h1 : Fintype.card { x : M.Vertex // x ∈ M.graph.part (0 : Fin (d + 1)).succ } =
      G.maximalCliquesFinset.card := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_coe _)
    refine (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans (partOneVertexCliqueEquivAt G hM)
  have htail :
      (∑ t : Fin d, Fintype.card { x : M.Vertex // x ∈ M.graph.part t.succ.succ }) =
        (nonemptyNonSimpleCliqueChains G).card := by
    let fiber : Fin d → Finset (List (Finset V)) :=
      fun t ↦ (nonemptyNonSimpleCliqueChains G).filter fun L ↦ L.length = t.1 + 1
    have hterm : ∀ t : Fin d,
        Fintype.card { x : M.Vertex // x ∈ M.graph.part t.succ.succ } = (fiber t).card := by
      intro t
      have ht2 : 2 ≤ t.1 + 2 := by omega
      have htd : t.1 + 2 ≤ d + 1 := by omega
      let ePart : { x : M.Vertex // x ∈ M.graph.part t.succ.succ } ≃
          { x : M.Vertex // x ∈ M.graph.part ⟨t.1 + 2, Nat.lt_succ_of_le htd⟩ } :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      let eFiber : { L : List (Finset V) // L.length = (t.1 + 2) - 1 ∧ L.IsChain (· ⊂ ·) ∧
            ∀ O ∈ L, O ∈ nonSimpleCliqueInters G } ≃ fiber t :=
        { toFun := fun L ↦ ⟨L.1, Finset.mem_filter.mpr
            ⟨(mem_nonemptyNonSimpleCliqueChains_iff G).mpr
              ⟨List.length_pos_iff.mp (by omega), L.2.2.1, L.2.2.2⟩,
             by omega⟩⟩
          invFun := fun L ↦ ⟨L.1, by
            have hf := Finset.mem_filter.mp L.2
            have hmem := (mem_nonemptyNonSimpleCliqueChains_iff G).mp hf.1
            exact ⟨by omega, hmem.2.1, hmem.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr
        (ePart.trans ((levelVertexCliqueListEquiv G ht2 htd hM).trans eFiber))).trans
          (Fintype.card_coe (fiber t))
    have hcov : Finset.univ.biUnion fiber = nonemptyNonSimpleCliqueChains G := by
      ext L
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, fiber]
      refine ⟨fun ⟨_, hL, _⟩ ↦ hL, fun hL ↦ ?_⟩
      have hne := ((mem_nonemptyNonSimpleCliqueChains_iff G).mp hL).1
      have hpos : 0 < L.length := List.length_pos_iff.mpr hne
      have hle := length_le_of_mem_nonemptyNonSimpleCliqueChains G hm1 hstop hL
      exact ⟨⟨L.length - 1, by omega⟩, hL, by dsimp; omega⟩
    have hdisj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint fiber := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun L h₁ h₂ ↦ ?_
      simp only [Finset.mem_filter, fiber] at h₁ h₂
      exact hne (Fin.ext (by omega))
    calc
      (∑ t : Fin d, Fintype.card { x : M.Vertex // x ∈ M.graph.part t.succ.succ })
          = ∑ t : Fin d, (fiber t).card := Finset.sum_congr rfl fun t _ ↦ hterm t
      _ = (Finset.univ.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ = (nonemptyNonSimpleCliqueChains G).card := by rw [hcov]
  rw [h0, h1, htail, ← add_assoc]

end TerminalGraph

/-! ### 3. Linear size bound (`Theorem 3`) -/

section SizeBound

variable {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)

private lemma mem_subset_getLast_of_pairwise_ssubset {α : Type*} {L : List (Finset α)}
    (hpair : L.Pairwise (· ⊂ ·)) (hne : L ≠ []) :
    ∀ {O : Finset α}, O ∈ L → O ⊆ L.getLast hne := by
  induction L with
  | nil => exact absurd rfl hne
  | cons A tl ih =>
    intro O hO
    rw [List.pairwise_cons] at hpair
    by_cases htl : tl = []
    · subst htl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
      subst hO; simp
    · rw [List.getLast_cons htl]
      rcases List.mem_cons.mp hO with rfl | hO'
      · obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil tl htl
        exact (hpair.1 B hB).1.trans (ih hpair.2 htl hB)
      · exact ih hpair.2 htl hO'

private lemma head_subset_mem_of_pairwise_ssubset {α : Type*} {L : List (Finset α)}
    (hpair : L.Pairwise (· ⊂ ·)) (hne : L ≠ []) {O : Finset α} (hO : O ∈ L) :
    L.head hne ⊆ O := by
  cases L with
  | nil => exact absurd rfl hne
  | cons A tl =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp hO with rfl | hO'
    · exact Finset.Subset.rfl
    · exact (hpair.1 O hO').1

private lemma card_terminalGraph_le_first {k c : ℕ} (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) :
    Fintype.card V + G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card ≤
      k * 2 ^ c * c.factorial * Fintype.card V := by
  classical
  let Cliques := { C : Finset V // C ∈ G.maximalCliquesFinset }
  let Chains := { L : List (Finset V) // L ∈ nonemptyNonSimpleCliqueChains G }
  let Target := Σ C : Cliques, { M : List (Finset V) // M ∈ strictNonemptyChains C.1 }
  have hexV : ∀ v : V, ∃ C : Cliques, v ∈ C.1 := fun v ↦
    let ⟨C, hC, hv⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
    ⟨⟨C, hC⟩, hv (Finset.mem_singleton_self v)⟩
  choose cliqueV hcliqueV using hexV
  have hexL : ∀ L : Chains, ∃ C : Cliques, ∀ O ∈ L.1, O ⊆ C.1 := fun L ↦ by
    obtain ⟨hne, hch, hmem⟩ := (mem_nonemptyNonSimpleCliqueChains_iff G).mp L.2
    have hlast_mem : L.1.getLast hne ∈ nonSimpleCliqueInters G := hmem _ (List.getLast_mem hne)
    have hKcard : 2 ≤ (containing (cliqueInterFun G) (L.1.getLast hne)).card :=
      (mem_nonSimpleFamilyInters_iff.mp ((mem_nonSimpleCliqueInters_iff).mp hlast_mem)).2.2
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hKcard)
    refine ⟨C, fun O hO ↦ ?_⟩
    exact (mem_subset_getLast_of_pairwise_ssubset (List.isChain_iff_pairwise.mp hch) hne hO).trans
      (mem_containing_iff.mp hC)
  choose cliqueL hcliqueL using hexL
  let f : V ⊕ Cliques ⊕ Chains → Target
    | .inl v => ⟨cliqueV v, ⟨[{v}], mem_strictNonemptyChains_iff.mpr ⟨List.isChain_singleton _,
        fun A hA ↦ by
          rw [List.mem_singleton] at hA; subst hA
          exact ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr (hcliqueV v)⟩⟩⟩⟩
    | .inr (.inl C) => ⟨C, ⟨[], mem_strictNonemptyChains_iff.mpr
        ⟨List.isChain_nil, fun _ hA ↦ absurd hA List.not_mem_nil⟩⟩⟩
    | .inr (.inr L) => ⟨cliqueL L, ⟨L.1, mem_strictNonemptyChains_iff.mpr (by
        obtain ⟨-, hch, hmem⟩ := (mem_nonemptyNonSimpleCliqueChains_iff G).mp L.2
        refine ⟨hch, fun O hO ↦ ⟨?_, hcliqueL L O hO⟩⟩
        have hcard : 2 ≤ O.card := (mem_nonSimpleFamilyInters_iff.mp
          ((mem_nonSimpleCliqueInters_iff).mp (hmem O hO))).2.1
        exact Finset.card_pos.mp (by omega))⟩⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hlist : (f x).2.1 = (f y).2.1 := congrArg (fun p : Target ↦ p.2.1) hxy
    rcases x with v₁ | C₁ | L₁ <;> rcases y with v₂ | C₂ | L₂
    · simp only [f, List.cons.injEq, and_true, Finset.singleton_inj] at hlist
      rw [hlist]
    · simp [f] at hlist
    · simp only [f] at hlist
      have hv_mem : ({v₁} : Finset V) ∈ L₂.1 := hlist ▸ List.mem_singleton_self _
      have hcard : 2 ≤ ({v₁} : Finset V).card := (mem_nonSimpleFamilyInters_iff.mp
        ((mem_nonSimpleCliqueInters_iff).mp
          (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₂.2).2.2 _ hv_mem))).2.1
      simp at hcard
    · simp [f] at hlist
    · exact congrArg (Sum.inr ∘ Sum.inl) (congrArg Sigma.fst hxy)
    · simp only [f] at hlist
      exact absurd hlist.symm (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₂.2).1)
    · simp only [f] at hlist
      have hv_mem : ({v₂} : Finset V) ∈ L₁.1 := hlist.symm ▸ List.mem_singleton_self _
      have hcard : 2 ≤ ({v₂} : Finset V).card := (mem_nonSimpleFamilyInters_iff.mp
        ((mem_nonSimpleCliqueInters_iff).mp
          (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₁.2).2.2 _ hv_mem))).2.1
      simp at hcard
    · simp only [f] at hlist
      exact absurd hlist (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₁.2).1)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hlist)
  calc
    Fintype.card V + G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card
        = Fintype.card (V ⊕ Cliques ⊕ Chains) := by
      dsimp only [Cliques, Chains]
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, add_assoc]
    _ ≤ Fintype.card Target := Fintype.card_le_of_injective f hf_inj
    _ = ∑ C : Cliques, (strictNonemptyChains C.1).card := by
      dsimp only [Target]
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun C _ ↦ Fintype.card_coe _
    _ ≤ ∑ _C : Cliques, 2 ^ c * c.factorial :=
      Finset.sum_le_sum fun C _ ↦ card_strictNonemptyChains_le C.1 (hc C.1 C.2)
    _ = G.maximalCliquesFinset.card * (2 ^ c * c.factorial) := by
      dsimp only [Cliques]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    _ ≤ (k * Fintype.card V) * (2 ^ c * c.factorial) :=
      Nat.mul_le_mul_right _ (card_maximalCliquesFinset_le G hk)
    _ = k * 2 ^ c * c.factorial * Fintype.card V := by
      rw [Nat.mul_assoc k (Fintype.card V), Nat.mul_comm (Fintype.card V) (2 ^ c * c.factorial),
        ← Nat.mul_assoc k, ← Nat.mul_assoc k]

private lemma card_terminalGraph_le_second {k : ℕ} (hk : ∀ v : V, G.cliqueDegree v ≤ k) :
    Fintype.card V + G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card ≤
      (2 ^ k * k.factorial + 1) * Fintype.card V := by
  classical
  let Cliques := { C : Finset V // C ∈ G.maximalCliquesFinset }
  let Chains := { L : List (Finset V) // L ∈ nonemptyNonSimpleCliqueChains G }
  let Mins := { M : Finset V // M ∈ minimalNonemptyClosure (cliqueInterFun G) }
  let Target := Σ M : Mins,
    { K : List (Finset Cliques) //
      K ∈ strictNonemptyChains (containing (cliqueInterFun G) M.1) }
  have hexC : ∀ C : Cliques, ∃ M : Mins, M.1 ⊆ C.1 := fun C ↦
    let ⟨M, hM, hMC⟩ := exists_subset_minimalNonemptyClosure
      (apply_mem_familyClosure (cliqueInterFun G) C) (nonempty_of_mem_maximalCliquesFinset C.2)
    ⟨⟨M, hM⟩, hMC⟩
  choose minC hminC using hexC
  have hexL : ∀ L : Chains, ∃ M : Mins, ∀ O ∈ L.1, M.1 ⊆ O := fun L ↦ by
    obtain ⟨hne, hch, hmem⟩ := (mem_nonemptyNonSimpleCliqueChains_iff G).mp L.2
    have hhead := (mem_nonSimpleFamilyInters_iff.mp
      ((mem_nonSimpleCliqueInters_iff).mp (hmem _ (List.head_mem hne)))).1
    have hhead_card : 2 ≤ (L.1.head hne).card := (mem_nonSimpleFamilyInters_iff.mp
      ((mem_nonSimpleCliqueInters_iff).mp (hmem _ (List.head_mem hne)))).2.1
    obtain ⟨M, hM, hMO⟩ := exists_subset_minimalNonemptyClosure hhead
      (Finset.card_pos.mp (by omega))
    refine ⟨⟨M, hM⟩, fun O hO ↦ hMO.trans ?_⟩
    exact head_subset_mem_of_pairwise_ssubset (List.isChain_iff_pairwise.mp hch) hne hO
  choose minL hminL using hexL
  let g : Cliques ⊕ Chains → Target
    | .inl C => ⟨minC C, ⟨[{C}], mem_strictNonemptyChains_iff.mpr ⟨List.isChain_singleton _,
        fun S hS ↦ by
          rw [List.mem_singleton] at hS; subst hS
          exact ⟨Finset.singleton_nonempty C,
            Finset.singleton_subset_iff.mpr (mem_containing_iff.mpr (hminC C))⟩⟩⟩⟩
    | .inr L => ⟨minL L, ⟨(L.1.map (containing (cliqueInterFun G))).reverse,
        mem_strictNonemptyChains_iff.mpr (by
          obtain ⟨-, hch, hmem⟩ := (mem_nonemptyNonSimpleCliqueChains_iff G).mp L.2
          have hpair_rev : L.1.Pairwise fun O₁ O₂ ↦
              containing (cliqueInterFun G) O₂ ⊂ containing (cliqueInterFun G) O₁ := by
            refine (List.isChain_iff_pairwise.mp hch).imp_of_mem fun {O₁ O₂} h₁ h₂ h12 ↦ ?_
            have hcl₁ := (mem_nonSimpleFamilyInters_iff.mp
              ((mem_nonSimpleCliqueInters_iff).mp (hmem O₁ h₁))).1
            have hcl₂ := (mem_nonSimpleFamilyInters_iff.mp
              ((mem_nonSimpleCliqueInters_iff).mp (hmem O₂ h₂))).1
            refine Finset.ssubset_iff_subset_ne.mpr ⟨containing_anti h12.1, fun heq ↦ h12.2 ?_⟩
            exact (eq_of_containing_eq hcl₂ hcl₁ heq).subset
          have hch_rev : ((L.1.map (containing (cliqueInterFun G))).reverse).IsChain (· ⊂ ·) := by
            rw [← List.map_reverse, List.isChain_iff_pairwise, List.pairwise_map]
            exact List.pairwise_reverse.mpr hpair_rev
          refine ⟨hch_rev, fun S hS ↦ ?_⟩
          rw [List.mem_reverse, List.mem_map] at hS
          obtain ⟨O, hO, rfl⟩ := hS
          have hKcard : 2 ≤ (containing (cliqueInterFun G) O).card :=
            (mem_nonSimpleFamilyInters_iff.mp
              ((mem_nonSimpleCliqueInters_iff).mp (hmem O hO))).2.2
          exact ⟨Finset.card_pos.mp (by omega), containing_anti (hminL L O hO)⟩)⟩⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hlist : (g x).2.1 = (g y).2.1 := congrArg (fun p : Target ↦ p.2.1) hxy
    rcases x with C₁ | L₁ <;> rcases y with C₂ | L₂
    · simp only [g, List.cons.injEq, and_true, Finset.singleton_inj] at hlist
      rw [hlist]
    · simp only [g] at hlist
      have hne := ((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₂.2).1
      have hmem : containing (cliqueInterFun G) (L₂.1.head hne) ∈
          (L₂.1.map (containing (cliqueInterFun G))).reverse :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨_, List.head_mem hne, rfl⟩)
      rw [← hlist, List.mem_singleton] at hmem
      have hcard : 2 ≤ (containing (cliqueInterFun G) (L₂.1.head hne)).card :=
        (mem_nonSimpleFamilyInters_iff.mp ((mem_nonSimpleCliqueInters_iff).mp
          (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₂.2).2.2 _ (List.head_mem hne)))).2.2
      rw [hmem, Finset.card_singleton] at hcard
      omega
    · simp only [g] at hlist
      have hne := ((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₁.2).1
      have hmem : containing (cliqueInterFun G) (L₁.1.head hne) ∈
          (L₁.1.map (containing (cliqueInterFun G))).reverse :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨_, List.head_mem hne, rfl⟩)
      rw [hlist, List.mem_singleton] at hmem
      have hcard : 2 ≤ (containing (cliqueInterFun G) (L₁.1.head hne)).card :=
        (mem_nonSimpleFamilyInters_iff.mp ((mem_nonSimpleCliqueInters_iff).mp
          (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L₁.2).2.2 _ (List.head_mem hne)))).2.2
      rw [hmem, Finset.card_singleton] at hcard
      omega
    · simp only [g] at hlist
      have hmap : L₁.1.map (containing (cliqueInterFun G)) =
          L₂.1.map (containing (cliqueInterFun G)) := List.reverse_inj.mp hlist
      have hback := congrArg (List.map (finsetInter (cliqueInterFun G))) hmap
      rw [List.map_map, List.map_map] at hback
      have hid : ∀ L : Chains,
          L.1.map (finsetInter (cliqueInterFun G) ∘ containing (cliqueInterFun G)) = L.1 := by
        intro L
        refine (List.map_congr_left fun O hO ↦ ?_).trans (List.map_id L.1)
        exact finsetInter_containing_eq (mem_nonSimpleFamilyInters_iff.mp
          ((mem_nonSimpleCliqueInters_iff).mp
            (((mem_nonemptyNonSimpleCliqueChains_iff G).mp L.2).2.2 O hO))).1
      rw [hid L₁, hid L₂] at hback
      exact congrArg Sum.inr (Subtype.ext hback)
  have hsum_le :
      G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card ≤
        2 ^ k * k.factorial * Fintype.card V := by
    calc
      G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card
          = Fintype.card (Cliques ⊕ Chains) := by
        dsimp only [Cliques, Chains]
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      _ ≤ Fintype.card Target := Fintype.card_le_of_injective g hg_inj
      _ = ∑ M : Mins, (strictNonemptyChains (containing (cliqueInterFun G) M.1)).card := by
        dsimp only [Target]
        rw [Fintype.card_sigma]
        exact Finset.sum_congr rfl fun M _ ↦ Fintype.card_coe _
      _ ≤ ∑ _M : Mins, 2 ^ k * k.factorial :=
        Finset.sum_le_sum fun M _ ↦
          card_strictNonemptyChains_le _ (card_containing_le_of_cliqueDegree_le M.2 hk)
      _ = (minimalNonemptyClosure (cliqueInterFun G)).card * (2 ^ k * k.factorial) := by
        dsimp only [Mins]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ Fintype.card V * (2 ^ k * k.factorial) :=
        Nat.mul_le_mul_right _ (card_minimalNonemptyClosure_le (cliqueInterFun G))
      _ = 2 ^ k * k.factorial * Fintype.card V := Nat.mul_comm _ _
  calc
    Fintype.card V + G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card
        = Fintype.card V +
          (G.maximalCliquesFinset.card + (nonemptyNonSimpleCliqueChains G).card) :=
      Nat.add_assoc _ _ _
    _ ≤ Fintype.card V + 2 ^ k * k.factorial * Fintype.card V := Nat.add_le_add_left hsum_le _
    _ = (2 ^ k * k.factorial + 1) * Fintype.card V := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Theorem 3: if every vertex of `G` belongs to at most `k` maximal cliques and
every maximal clique of `G` has at most `c` vertices, then any terminal clean-factor graph `M`
of `G` satisfies
`Fintype.card M.Vertex ≤ min (k * 2 ^ c * c.factorial) (2 ^ k * k.factorial + 1) * Fintype.card V`.
-/
theorem card_terminalGraph_le {k c : ℕ} (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) {m : ℕ} {M : PartiteGraphAt (m + 1)}
    (hM : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) m = some M)
    (hstop : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) (m + 1) = none) :
    Fintype.card M.Vertex ≤
      min (k * 2 ^ c * c.factorial) (2 ^ k * k.factorial + 1) * Fintype.card V := by
  rw [card_terminalGraph_eq G hM hstop]
  rcases le_total (k * 2 ^ c * c.factorial) (2 ^ k * k.factorial + 1) with h | h
  · rw [min_eq_left h]
    exact card_terminalGraph_le_first G hk hc
  · rw [min_eq_right h]
    exact card_terminalGraph_le_second G hk

/-- Theorem 3 applied to `cleanTerminalGraph G`. -/
theorem card_cleanTerminalGraph_le {k c : ℕ} (hk : ∀ v : V, G.cliqueDegree v ≤ k)
    (hc : ∀ C ∈ G.maximalCliquesFinset, C.card ≤ c) :
    Fintype.card (cleanTerminalGraph G).Vertex ≤
      min (k * 2 ^ c * c.factorial) (2 ^ k * k.factorial + 1) * Fintype.card V :=
  card_terminalGraph_le G hk hc (factorSeries_cleanTerminalIndex_eq_some G)
    (factorSeries_cleanTerminalIndex_succ_eq_none G)

/-- Non-degenerate joint-hypothesis witness for Theorem 3 on `diamondGraph`
(`Fin 4`, `k = 2`, `c = 3`). -/
theorem card_cleanTerminalGraph_diamondGraph :
    Fintype.card (cleanTerminalGraph diamondGraph).Vertex ≤
      min (2 * 2 ^ 3 * Nat.factorial 3) (2 ^ 2 * Nat.factorial 2 + 1) *
        Fintype.card (Fin 4) := by
  refine card_cleanTerminalGraph_le diamondGraph (fun v ↦ ?_) (fun C hC ↦ ?_)
  · rw [cliqueDegree_def, maximalCliquesFinset_diamondGraph]
    fin_cases v <;> decide
  · rw [maximalCliquesFinset_diamondGraph] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide

end SizeBound

end Papers.arxiv_2103_04451
