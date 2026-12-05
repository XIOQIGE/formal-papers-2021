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

public import Papers.arxiv_2103_04451.CleanFactorLevels

/-!
# Clean-Factor Induction Helpers and Inductive Invariants

Establishes step-level neighbourhood, generating-set uniqueness, maximality, and cardinality
lemmas for upper-level vertices in `factorSeries cleanFactorCandidates`, and defines the five
inductive invariants `CleanHN`, `CleanHTar`, `CleanHInj`, `CleanHSur`, and `CleanHE`.

## Main declarations

- `set_eq_of_union_commonNbrFinset`, `union_commonNbrFinset_mem_maximalCandidates`.
- `exists_cand_data_of_mem_part_last`, `levelNbrFinset_lt_eq_map_of_stepIso`,
  `two_le_card_levelNbrFinset_pred`, `eq_of_levelNbrFinset_pred_eq`, `eq_of_levelNbr_pred_eq`,
  `exists_cleanCand_spec_of_mem_part_last`, `two_le_card_cleanNbr1_of_mem_part_last`,
  `two_le_card_cleanNbr0_of_mem_part_three`, `levelNbr_lt_eq_iInter_of_mem_part_last`,
  `levelNbr_eq_of_forall_mem_levelNbrFinset`.
- `CleanHN`, `CleanHTar`, `CleanHInj`, `CleanHSur`, `CleanHE` (with `_def` and `_iff` lemmas).

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Theorem 1 (lines 541–557): inductive invariants `H_N`, `H_tar`, `H_inj`,
    `H_sur`, and `H_E`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section StepHelpers

/-- Two nonempty subsets of the same part `G.part i` determining the same `S ∪ commonNbrFinset S`
are equal. -/
theorem set_eq_of_union_commonNbrFinset {V : Type*} [Fintype V] {k : ℕ}
    {G : OrderedPartiteGraph V k} {i : Fin k} {S₁ S₂ : Finset V}
    (hS₁ : (S₁ : Set V) ⊆ G.part i) (hS₁ne : S₁.Nonempty)
    (hS₂ : (S₂ : Set V) ⊆ G.part i) (hS₂ne : S₂.Nonempty)
    (heq : (S₁ : Set V) ∪ G.commonNbrFinset S₁ = (S₂ : Set V) ∪ G.commonNbrFinset S₂) :
    S₁ = S₂ := by
  have not_mem : ∀ {A : Finset V}, (A : Set V) ⊆ G.part i → A.Nonempty →
      ∀ v ∈ G.part i, v ∉ (G.commonNbrFinset A : Set V) := by
    intro A hA ⟨a, ha⟩ v hv hcom
    exact G.not_adj_of_mem_part (hA ha) hv ((G.mem_commonNbrFinset.mp hcom) a ha)
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hmem : v ∈ (S₂ : Set V) ∪ G.commonNbrFinset S₂ := heq ▸ Or.inl hv
    exact hmem.resolve_right (not_mem hS₂ hS₂ne v (hS₁ hv))
  · have hmem : v ∈ (S₁ : Set V) ∪ G.commonNbrFinset S₁ := heq.symm ▸ Or.inl hv
    exact hmem.resolve_right (not_mem hS₁ hS₁ne v (hS₂ hv))

/-- Reusable maximality criterion for `Y ∪ commonNbrFinset Y` in `cleanFactorCandidates P'.graph`:
if `Y ∪ commonNbrFinset Y ∈ cleanFactorCandidates P'.graph`, `2 ≤ Y.card`, and for every
`z ∈ P'.part m \ Y`, either no `cleanFactorCandidates` set contains `Y ∪ {z}` or `commonNbrFinset Y`
is not contained in `N(z)`, then `Y ∪ commonNbrFinset Y` is maximal in
`cleanFactorCandidates P'.graph`. -/
theorem union_commonNbrFinset_mem_maximalCandidates {m : ℕ} (hm : 2 ≤ m)
    {P' : PartiteGraphAt (m + 1)} [DecidableEq P'.Vertex] {Y : Finset P'.Vertex}
    (hYsub : (Y : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩) (hYcard : 2 ≤ Y.card)
    (hYcand : Y ∪ P'.graph.commonNbrFinset Y ∈ cleanFactorCandidates P'.graph)
    (hmax_z : ∀ z : P'.Vertex, z ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ → z ∉ Y →
      (∀ X' ∈ cleanFactorCandidates P'.graph,
        Y ∪ P'.graph.commonNbrFinset Y ⊆ X' → z ∉ X') ∨
      ∃ w ∈ P'.graph.commonNbrFinset Y, ¬ P'.graph.graph.Adj z w) :
    Y ∪ P'.graph.commonNbrFinset Y ∈ maximalCandidates (cleanFactorCandidates P'.graph) := by
  classical
  rw [mem_maximalCandidates_iff]
  refine ⟨hYcand, fun X' hX' hsub ↦ ?_⟩
  have hX'weak := factorCandidates_subset_weakFactorCandidates P'.graph
    (cleanFactorCandidates_subset_factorCandidates P'.graph hX')
  obtain ⟨S', hS'sub, hS'c, _, hX'eq⟩ := (mem_weakFactorCandidates_iff (by omega)).mp hX'weak
  have hS'sub' : (S' : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ := by
    simpa [Nat.add_sub_cancel] using hS'sub
  have hYS' : Y ⊆ S' := fun y hy ↦ by
    have hyX' : y ∈ (X' : Set P'.Vertex) := hsub (Finset.mem_union_left _ hy)
    rw [hX'eq] at hyX'
    refine hyX'.elim id fun hcom ↦ ?_
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hcom
    exact absurd (hcom s hs) (P'.graph.not_adj_of_mem_part (hS'sub' hs) (hYsub hy))
  have hS'Y : S' ⊆ Y := by
    intro z hzS'
    by_contra hzY
    rcases hmax_z z (hS'sub' hzS') hzY with hnot | ⟨w, hwY, hnadj⟩
    · exact hnot X' hX' hsub (by rw [← Finset.mem_coe, hX'eq]; exact Or.inl hzS')
    · have hwX' : w ∈ (X' : Set P'.Vertex) := hsub (Finset.mem_union_right _ hwY)
      rw [hX'eq] at hwX'
      rcases hwX' with hwS' | hwcom
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        exact P'.graph.not_adj_of_mem_part (hS'sub' hwS') (hYsub hy)
          (((P'.graph.mem_commonNbrFinset.mp hwY) y hy).symm)
      · exact hnadj ((P'.graph.mem_commonNbrFinset.mp hwcom) z hzS')
  have hS'_eq_Y : S' = Y := Finset.Subset.antisymm hS'Y hYS'
  apply Finset.coe_subset.mp
  rw [hX'eq, hS'_eq_Y, Finset.coe_union]

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Every upper-level vertex `x` at step `m + 1` (`1 ≤ m`) originates from a maximal candidate `X`
having a generating subset `S ⊆ V_m` with `2 ≤ S.card`, `N_m(x) = S.map stepEmbed`, and
`X.1 = S ∪ commonNbrFinset S`. -/
theorem exists_cand_data_of_mem_part_last {m : ℕ} (hm : 1 ≤ m) {P' : PartiteGraphAt (m + 1)}
    {P : PartiteGraphAt (m + 2)} (hP' : factorSeries cleanFactorCandidates H m = some P')
    (hP : factorSeries cleanFactorCandidates H (m + 1) = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :
    ∃ (X : { X : Finset P'.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P'.graph) })
      (S : Finset P'.Vertex),
      x = cleanSeriesStepIso H hP' hP (Sum.inr X) ∧
      (S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ ∧
      2 ≤ S.card ∧ 2 ≤ (P'.graph.commonNbrFinset S).card ∧
      (X.1 : Set P'.Vertex) = (S : Set P'.Vertex) ∪ P'.graph.commonNbrFinset S ∧
      P.graph.levelNbrFinset ⟨m, by omega⟩ x = S.map (cleanSeriesStepEmbed H hP' hP) := by
  classical
  obtain ⟨X, hX⟩ := exists_stepIso_inr_of_mem_part_last H hP' hP hx
  have hXweak : X.1 ∈ weakFactorCandidates P'.graph :=
    factorCandidates_subset_weakFactorCandidates P'.graph
      (cleanFactorCandidates_subset_factorCandidates P'.graph (mem_maximalCandidates_iff.mp X.2).1)
  obtain ⟨S, hSsub, hScard, hcom, hXeq⟩ := (mem_weakFactorCandidates_iff (by omega)).mp hXweak
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSsub' : (S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ := by
    simpa [Nat.add_sub_cancel] using hSsub
  have hN : P.graph.levelNbrFinset ⟨m, by omega⟩ x = S.map (cleanSeriesStepEmbed H hP' hP) := by
    ext w
    simp only [OrderedPartiteGraph.mem_levelNbrFinset, Finset.mem_map]
    constructor
    · rintro ⟨hadj, hwpart⟩
      obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
        (Nat.lt_succ_self m) hwpart
      refine ⟨v, ?_, rfl⟩
      rw [hX, stepIso_inr_adj_stepEmbed_iff] at hadj
      have hvX : v ∈ (X.1 : Set P'.Vertex) := hadj
      rw [hXeq] at hvX
      refine hvX.elim id fun hvc ↦ ?_
      obtain ⟨s, hs⟩ := hSne
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hvc
      exact absurd (hvc s hs) (P'.graph.not_adj_of_mem_part (hSsub' hs) hv)
    · rintro ⟨v, hvS, rfl⟩
      refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (Nat.lt_succ_self m) v).mpr
        (hSsub' hvS)⟩
      rw [hX, stepIso_inr_adj_stepEmbed_iff, ← Finset.mem_coe, hXeq]
      exact Or.inl hvS
  exact ⟨X, S, hX, hSsub', hScard, hcom, hXeq, hN⟩

/-- Lower-level neighbours (`j < m`) of an upper-level vertex `x ∈ V_{m+1}` equal the mapped
`commonLevelNbrFinset` of `x`'s generating set `S ⊆ V_m`. -/
theorem levelNbrFinset_lt_eq_map_of_stepIso {m j : ℕ} (hj : j < m)
    {P' : PartiteGraphAt (m + 1)} {P : PartiteGraphAt (m + 2)}
    (hP' : factorSeries cleanFactorCandidates H m = some P')
    (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {X : { X : Finset P'.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P'.graph) }}
    {S : Finset P'.Vertex} (hSsub : (S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩)
    (hXeq : (X.1 : Set P'.Vertex) = (S : Set P'.Vertex) ∪ P'.graph.commonNbrFinset S) :
    P.graph.levelNbrFinset ⟨j, by omega⟩ (cleanSeriesStepIso H hP' hP (Sum.inr X)) =
      (P'.graph.commonLevelNbrFinset S ⟨j, by omega⟩).map (cleanSeriesStepEmbed H hP' hP) := by
  ext w
  simp only [OrderedPartiteGraph.mem_levelNbrFinset, Finset.mem_map,
    OrderedPartiteGraph.mem_commonLevelNbrFinset]
  constructor
  · rintro ⟨hadj, hwpart⟩
    obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
      (j := j) (by omega) hwpart
    rw [stepIso_inr_adj_stepEmbed_iff] at hadj
    have hvX : v ∈ (X.1 : Set P'.Vertex) := hadj
    rw [hXeq] at hvX
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    refine hvX.elim (fun hvS ↦ ?_) (fun hvc ↦ ?_)
    · have hEq : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        P'.graph.eq_of_mem_part hv (hSsub hvS)
      exact absurd (congrArg Fin.val hEq) (by dsimp; omega)
    · exact fun s hs ↦ (P'.graph.mem_commonNbrFinset.mp hvc) s hs
  · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩
    refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (j := j) (by omega) v).mpr hv⟩
    rw [stepIso_inr_adj_stepEmbed_iff, ← Finset.mem_coe, hXeq]
    exact Or.inr (P'.graph.mem_commonNbrFinset.mpr fun s hs ↦ hadj s hs)

/-- For any `2 ≤ k`, `x ∈ V_k` has at least `2` neighbours in `V_{k-1}`. -/
theorem two_le_card_levelNbrFinset_pred {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩) :
    2 ≤ (P.graph.levelNbrFinset ⟨k - 1, by omega⟩ x).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X, S, -, -, hScard, -, -, hN⟩ := exists_cand_data_of_mem_part_last H (by omega) hP' hP hx
  simpa [hN, Finset.card_map] using hScard

/-- For any `2 ≤ k`, a vertex `x ∈ V_k` is uniquely determined by its `V_{k-1}`-neighbourhood
finset. -/
theorem eq_of_levelNbrFinset_pred_eq {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x y : P.Vertex}
    (hx : x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩)
    (hy : y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩)
    (heq : P.graph.levelNbrFinset ⟨k - 1, by omega⟩ x =
      P.graph.levelNbrFinset ⟨k - 1, by omega⟩ y) : x = y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X₁, S₁, rfl, -, -, -, hX₁, hN₁⟩ :=
    exists_cand_data_of_mem_part_last H (by omega) hP' hP hx
  obtain ⟨X₂, S₂, rfl, -, -, -, hX₂, hN₂⟩ :=
    exists_cand_data_of_mem_part_last H (by omega) hP' hP hy
  have hS : S₁ = S₂ := Finset.map_injective (cleanSeriesStepEmbed H hP' hP)
    (hN₁.symm.trans (heq.trans hN₂))
  have hX : X₁ = X₂ := Subtype.ext (Finset.coe_injective (by rw [hX₁, hX₂, hS]))
  rw [hX]

/-- Set-level version of `eq_of_levelNbrFinset_pred_eq`. -/
theorem eq_of_levelNbr_pred_eq {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x y : P.Vertex}
    (hx : x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩)
    (hy : y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩)
    (heq : P.graph.levelNbr ⟨k - 1, by omega⟩ x = P.graph.levelNbr ⟨k - 1, by omega⟩ y) :
    x = y := by
  apply eq_of_levelNbrFinset_pred_eq H hk hP hx hy
  apply Finset.coe_injective
  simpa [OrderedPartiteGraph.coe_levelNbrFinset] using heq

/-- Extract the generating `cleanFactorCandidates` invariants on the exact generating set `S` for
an upper-level vertex `x ∈ V_{m+1}` (`2 ≤ m`). -/
theorem exists_cleanCand_spec_of_mem_part_last {m : ℕ} (hm : 2 ≤ m) {P' : PartiteGraphAt (m + 1)}
    {P : PartiteGraphAt (m + 2)} (hP' : factorSeries cleanFactorCandidates H m = some P')
    (hP : factorSeries cleanFactorCandidates H (m + 1) = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :
    ∃ (X : { X : Finset P'.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P'.graph) })
      (S : Finset P'.Vertex),
      x = cleanSeriesStepIso H hP' hP (Sum.inr X) ∧
      (S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ ∧
      2 ≤ S.card ∧ 2 ≤ (P'.graph.commonNbrFinset S).card ∧
      (X.1 : Set P'.Vertex) = (S : Set P'.Vertex) ∪ P'.graph.commonNbrFinset S ∧
      P.graph.levelNbrFinset ⟨m, by omega⟩ x = S.map (cleanSeriesStepEmbed H hP' hP) ∧
      2 ≤ (P'.graph.commonLevelNbrFinset S ⟨1, by omega⟩).card ∧
      2 ≤ (P'.graph.commonLevelNbrFinset S ⟨m - 1, by omega⟩).card ∧
      (m = 2 → 2 ≤ (P'.graph.commonLevelNbrFinset S ⟨0, by omega⟩).card) ∧
      (m = 3 → ∀ a ∈ S, ∀ b ∈ S, P'.graph.levelNbr ⟨0, by omega⟩ a =
        P'.graph.levelNbr ⟨0, by omega⟩ b) ∧
      (4 ≤ m → ∀ a ∈ S, ∀ b ∈ S, P'.graph.levelNbr ⟨m - 2, by omega⟩ a =
        P'.graph.levelNbr ⟨m - 2, by omega⟩ b) := by
  obtain ⟨X, S, hxEq, hSsub, hScard, hcom, hXeq, hN⟩ :=
    exists_cand_data_of_mem_part_last H (by omega) hP' hP hx
  have hXcand := (mem_maximalCandidates_iff.mp X.2).1
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨X, S, hxEq, hSsub, hScard, hcom, hXeq, hN, ?_⟩
  rcases Nat.lt_trichotomy m 3 with hm2 | rfl | hm4
  · obtain rfl : m = 2 := by omega
    obtain ⟨S', hS'sub, hS'c, -, hX', h1c, h0c⟩ := mem_cleanFactorCandidates_three_iff.mp hXcand
    have hS_eq := set_eq_of_union_commonNbrFinset hSsub hSne hS'sub (Finset.card_pos.mp (by omega))
      (hXeq.symm.trans hX')
    subst hS_eq
    exact ⟨h1c, h1c, fun _ ↦ h0c, fun h ↦ by omega, fun h ↦ by omega⟩
  · obtain ⟨S', hS'sub, hS'c, -, hX', h2c, h1c, heq0⟩ :=
      mem_cleanFactorCandidates_four_iff.mp hXcand
    have hS_eq := set_eq_of_union_commonNbrFinset hSsub hSne hS'sub (Finset.card_pos.mp (by omega))
      (hXeq.symm.trans hX')
    subst hS_eq
    exact ⟨h1c, h2c, fun h ↦ by omega, fun _ ↦ heq0, fun h ↦ by omega⟩
  · obtain ⟨S', hS'sub, hS'c, -, hX', hmc, heqm, h1c⟩ :=
      (mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ m + 1)).mp hXcand
    have hS'sub' : (S' : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ := by
      simpa [Nat.add_sub_cancel] using hS'sub
    have hS_eq := set_eq_of_union_commonNbrFinset hSsub hSne hS'sub'
      (Finset.card_pos.mp (by omega)) (hXeq.symm.trans hX')
    subst hS_eq
    refine ⟨?_, ?_, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ?_⟩
    · simpa using h1c
    · simpa [Nat.add_sub_cancel] using hmc
    · simpa [Nat.add_sub_cancel] using heqm

/-- For every `2 ≤ k` and `x ∈ V_k`, `cleanNbr1 H P hP x` has cardinality at least `2`. -/
theorem two_le_card_cleanNbr1_of_mem_part_last {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩) :
    2 ≤ (cleanNbr1 H P hP x).card := by
  have h1 : 1 < k + 1 := by omega
  rw [card_cleanNbr1 H P hP (h1 := h1) x]
  rcases Nat.lt_trichotomy k 2 with hlt | rfl | hk3
  · omega
  · exact two_le_card_levelNbrFinset_pred H le_rfl hP hx
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
    obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨X, S, rfl, hSsub, -, -, hXeq, -, h1c, -⟩ :=
      exists_cleanCand_spec_of_mem_part_last H (by omega) hP' hP hx
    rw [levelNbrFinset_lt_eq_map_of_stepIso H (by omega) hP' hP hSsub hXeq,
      Finset.card_map]
    exact h1c

/-- For `k = 3` and `x ∈ V_3`, `cleanNbr0 H P hP x` has cardinality at least `2`. -/
theorem two_le_card_cleanNbr0_of_mem_part_three {P : PartiteGraphAt 4}
    (hP : factorSeries cleanFactorCandidates H 3 = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨3, Nat.lt_succ_self 3⟩) :
    2 ≤ (cleanNbr0 H P hP x).card := by
  rw [card_cleanNbr0 H P hP x]
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ 2) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X, S, rfl, hSsub, -, -, hXeq, -, -, -, h0c, -⟩ :=
    exists_cleanCand_spec_of_mem_part_last H (by omega : 2 ≤ 2) hP' hP hx
  rw [levelNbrFinset_lt_eq_map_of_stepIso H (by omega) hP' hP hSsub hXeq,
    Finset.card_map]
  exact h0c rfl

/-- For `2 ≤ m`, `x ∈ V_{m+1}`, and `j < m`, the level-`j` neighbourhood of `x` is the
intersection of the level-`j` neighbourhoods of its `V_m`-neighbours. -/
theorem levelNbr_lt_eq_iInter_of_mem_part_last {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    {P : PartiteGraphAt (m + 2)} (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :
    P.graph.levelNbr ⟨j, by omega⟩ x =
      ⋂ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x, P.graph.levelNbr ⟨j, by omega⟩ a := by
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X, S, rfl, hSsub, hScard, -, hXeq, hNm⟩ :=
    exists_cand_data_of_mem_part_last H (by omega) hP' hP hx
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  ext w
  rw [← OrderedPartiteGraph.coe_levelNbrFinset, Finset.mem_coe,
    levelNbrFinset_lt_eq_map_of_stepIso H hj hP' hP hSsub hXeq, hNm]
  simp only [Finset.mem_map, OrderedPartiteGraph.mem_commonLevelNbrFinset, Set.mem_iInter,
    OrderedPartiteGraph.mem_levelNbr_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩ a ha
    refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (j := j) (by omega) v).mpr hv⟩
    rw [cleanSeriesStepEmbed_adj_iff]
    exact hadj a ha
  · intro h
    obtain ⟨a₀, ha₀⟩ := hSne
    obtain ⟨_, hwpart⟩ := h a₀ ha₀
    obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
      (j := j) (by omega) hwpart
    refine ⟨v, ⟨hv, fun a ha ↦ ?_⟩, rfl⟩
    exact (cleanSeriesStepEmbed_adj_iff H hP' hP a v).mp (h a ha).1

/-- For `m ≥ 2` and `x ∈ V_{m+1}`, `P.graph.levelNbr ⟨j, _⟩ a = P.graph.levelNbr ⟨j, _⟩ x` when
`j < m` and all `V_m`-neighbours of `x` share the same level-`j` neighbourhood. -/
theorem levelNbr_eq_of_forall_mem_levelNbrFinset {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    {P : PartiteGraphAt (m + 2)} (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    (heq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ b ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      P.graph.levelNbr ⟨j, by omega⟩ a = P.graph.levelNbr ⟨j, by omega⟩ b)
    {a : P.Vertex} (ha : a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x) :
    P.graph.levelNbr ⟨j, by omega⟩ a = P.graph.levelNbr ⟨j, by omega⟩ x := by
  rw [levelNbr_lt_eq_iInter_of_mem_part_last H hm hj hP hx]
  ext w; simp only [Set.mem_iInter]
  exact ⟨fun hw b hb ↦ (heq a ha b hb) ▸ hw, fun hw ↦ hw a ha⟩

end StepHelpers

section Invariants

variable {W₀ : Type u} [Fintype W₀]

/-- Inductive hypothesis `H_N(k)`: for every `x ∈ V_k` and `2 ≤ j < k`, `N_j(x) = W_j(x)`. -/
@[expose] def CleanHN (H : OrderedPartiteGraph W₀ 2) (k : ℕ) : Prop :=
  ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P),
    ∀ {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    ∀ {j : ℕ}, 2 ≤ j → ∀ (hjk : j < k),
    P.graph.levelNbr ⟨j, by omega⟩ x = cleanWSet H P hP x j

lemma cleanHN_def (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHN H k =
      (∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P),
        ∀ {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        ∀ {j : ℕ}, 2 ≤ j → ∀ (hjk : j < k),
        P.graph.levelNbr ⟨j, by omega⟩ x = cleanWSet H P hP x j) := rfl

theorem cleanHN_iff (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHN H k ↔
      ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P),
        ∀ {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        ∀ {j : ℕ}, 2 ≤ j → ∀ (hjk : j < k),
        P.graph.levelNbr ⟨j, by omega⟩ x = cleanWSet H P hP x j := Iff.rfl

/-- Inductive hypothesis `H_tar(k)`: for every `x ∈ V_k`,
`cleanCharO x 1, ..., cleanCharO x (k - 1)` lie in `nonSimpleFamilyInters (baseFamily H)` and are
strictly increasing under `⊂`. -/
@[expose] def CleanHTar (H : OrderedPartiteGraph W₀ 2) (k : ℕ) : Prop :=
  ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    (∀ j, 1 ≤ j → j < k → cleanCharO H P hP x j ∈ nonSimpleFamilyInters (baseFamily H)) ∧
    (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < k → cleanCharO H P hP x j₁ ⊂ cleanCharO H P hP x j₂)

lemma cleanHTar_def (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHTar H k =
      (∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
        {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        (∀ j, 1 ≤ j → j < k → cleanCharO H P hP x j ∈ nonSimpleFamilyInters (baseFamily H)) ∧
        (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < k →
          cleanCharO H P hP x j₁ ⊂ cleanCharO H P hP x j₂)) := rfl

theorem cleanHTar_iff (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHTar H k ↔
      ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
        {x : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        (∀ j, 1 ≤ j → j < k → cleanCharO H P hP x j ∈ nonSimpleFamilyInters (baseFamily H)) ∧
        (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < k →
          cleanCharO H P hP x j₁ ⊂ cleanCharO H P hP x j₂) := Iff.rfl

/-- Inductive hypothesis `H_inj(k)`: `cleanCharSeq` is injective on `V_k`. -/
@[expose] def CleanHInj (H : OrderedPartiteGraph W₀ 2) (k : ℕ) : Prop :=
  ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x y : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    cleanCharSeq H P hP k x = cleanCharSeq H P hP k y → x = y

lemma cleanHInj_def (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHInj H k =
      (∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
        {x y : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        cleanCharSeq H P hP k x = cleanCharSeq H P hP k y → x = y) := rfl

theorem cleanHInj_iff (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHInj H k ↔
      ∀ {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
        {x y : P.Vertex}, x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        cleanCharSeq H P hP k x = cleanCharSeq H P hP k y → x = y := Iff.rfl

/-- Inductive hypothesis `H_sur(k)`: every strict `(k - 1)`-chain in
`nonSimpleFamilyInters (baseFamily H)` is realized by some `x ∈ V_k`. -/
@[expose] def CleanHSur (H : OrderedPartiteGraph W₀ 2) (k : ℕ) : Prop :=
  ∀ O : Fin (k - 1) → Finset (PartZero H), StrictMono O →
    (∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H)) →
    ∃ (P : PartiteGraphAt (k + 1)) (hP : factorSeries cleanFactorCandidates H k = some P)
      (x : P.Vertex), x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
        ∀ i : Fin (k - 1), cleanCharO H P hP x (i.1 + 1) = O i

lemma cleanHSur_def (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHSur H k =
      (∀ O : Fin (k - 1) → Finset (PartZero H), StrictMono O →
        (∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H)) →
        ∃ (P : PartiteGraphAt (k + 1)) (hP : factorSeries cleanFactorCandidates H k = some P)
          (x : P.Vertex), x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
            ∀ i : Fin (k - 1), cleanCharO H P hP x (i.1 + 1) = O i) := rfl

theorem cleanHSur_iff (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHSur H k ↔
      ∀ O : Fin (k - 1) → Finset (PartZero H), StrictMono O →
        (∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H)) →
        ∃ (P : PartiteGraphAt (k + 1)) (hP : factorSeries cleanFactorCandidates H k = some P)
          (x : P.Vertex), x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
            ∀ i : Fin (k - 1), cleanCharO H P hP x (i.1 + 1) = O i := Iff.rfl

/-- Inductive hypothesis `H_E(k)` (`4 ≤ k`): equal `V_{k-2}`-neighbourhoods on `V_k` force equal
`V_p`-neighbourhoods for all `p ∈ ⟦0, k - 2⟧ \ {1}`. -/
@[expose] def CleanHE (H : OrderedPartiteGraph W₀ 2) (k : ℕ) : Prop :=
  ∀ {P : PartiteGraphAt (k + 1)}, factorSeries cleanFactorCandidates H k = some P →
    ∀ {y₁ y₂ : P.Vertex}, y₁ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    y₂ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
    P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₁ =
      P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₂ →
    ∀ (p : ℕ) (hp : p ≤ k - 2), p ≠ 1 →
      P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₁ =
        P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₂

lemma cleanHE_def (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHE H k =
      (∀ {P : PartiteGraphAt (k + 1)}, factorSeries cleanFactorCandidates H k = some P →
        ∀ {y₁ y₂ : P.Vertex}, y₁ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        y₂ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₁ =
          P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₂ →
        ∀ (p : ℕ) (hp : p ≤ k - 2), p ≠ 1 →
          P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₁ =
            P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₂) := rfl

theorem cleanHE_iff (H : OrderedPartiteGraph W₀ 2) (k : ℕ) :
    CleanHE H k ↔
      ∀ {P : PartiteGraphAt (k + 1)}, factorSeries cleanFactorCandidates H k = some P →
        ∀ {y₁ y₂ : P.Vertex}, y₁ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        y₂ ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
        P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₁ =
          P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ y₂ →
        ∀ (p : ℕ) (hp : p ≤ k - 2), p ≠ 1 →
          P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₁ =
            P.graph.levelNbr ⟨p, Nat.lt_succ_of_le (le_trans hp (Nat.sub_le k 2))⟩ y₂ := Iff.rfl

end Invariants

end Papers.arxiv_2103_04451
