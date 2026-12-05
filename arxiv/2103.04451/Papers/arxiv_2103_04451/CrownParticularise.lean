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

public import Papers.arxiv_2103_04451.FactorOperators

/-!
# Crown Bipartite Graph, Particularisation, and Proof-Discrepancy Counterexample

Formalizes the crown (anti-matching) bipartite graph `crownBipartite`, termination of its factor
series for `1 ≤ n ≤ 3` (including `n = 3`), the particularisation construction
`particulariseBipartite`, and the counterexample showing that
`particulariseBipartite (crownBipartite 3)` is not isomorphic to `vertexCliqueIncidence G` for any
finite nonempty simple graph `G`.

## Main declarations

- `crownBipartite`, `factorSeries_factorCandidates_crownBipartite_three_two`,
  `seriesTerminates_factorCandidates_crownBipartite_three`,
  `seriesTerminates_factorCandidates_crownBipartite_of_le_three`.
- `particulariseBipartite`,
  `not_exists_iso_vertexCliqueIncidence_particularise_crownThree`,
  `not_exists_partiteIso_vertexCliqueIncidence_particularise_crownThree`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Section 2.2 (lines 380–385): `crownBipartite`,
    `seriesTerminates_factorCandidates_crownBipartite_three`,
    `seriesTerminates_factorCandidates_crownBipartite_of_le_three`.
  - Proof of Corollary 1 (lines 745–752 & footnote 6):
    `particulariseBipartite`,
    `not_exists_iso_vertexCliqueIncidence_particularise_crownThree`,
    `not_exists_partiteIso_vertexCliqueIncidence_particularise_crownThree`.

## Formalization notes

- In the proof of Corollary 1 (`Multipartie.tex`, lines 750–752 and
  footnote 6), adding one degree-`1` neighbor in `V'₀` for each vertex of `V₁` makes the upper
  neighborhoods pairwise incomparable, but does not ensure that the resulting bipartite graph `H'`
  is the vertex-clique-incidence graph `B(G')` of a simple graph `G'`. For `H = crownBipartite 3`,
  the three neighborhoods force a triangle `(0, 1, 2)` absent from `V₁`, and no finite nonempty
  simple graph `G` has `vertexCliqueIncidence G` isomorphic to `particulariseBipartite H`.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

/-! ### 3. Crown bipartite graph, particularisation,
  and Corollary 1 proof note -/

section CrownAndParticularise

/-- The crown (anti-matching) ordered `2`-partite graph on `Fin n ⊕ Fin n`, where `Sum.inl i`
is adjacent to `Sum.inr j` iff `i ≠ j`. -/
def crownBipartite (n : ℕ) [NeZero n] : OrderedPartiteGraph (Fin n ⊕ Fin n) 2 :=
  bipartiteOrderedPartite fun i j ↦ i ≠ j

/-- Definitional expansion of `crownBipartite`. -/
lemma crownBipartite_def (n : ℕ) [NeZero n] :
    crownBipartite n = bipartiteOrderedPartite (fun (i j : Fin n) ↦ i ≠ j) := rfl

@[simp] theorem crownBipartite_adj_inl_inr (n : ℕ) [NeZero n] (i j : Fin n) :
    (crownBipartite n).graph.Adj (Sum.inl i) (Sum.inr j) ↔ i ≠ j := Iff.rfl
@[simp] theorem crownBipartite_adj_inr_inl (n : ℕ) [NeZero n] (j i : Fin n) :
    (crownBipartite n).graph.Adj (Sum.inr j) (Sum.inl i) ↔ i ≠ j := Iff.rfl
@[simp] theorem crownBipartite_adj_inl_inl (n : ℕ) [NeZero n] (i₁ i₂ : Fin n) :
    ¬ (crownBipartite n).graph.Adj (Sum.inl i₁) (Sum.inl i₂) := not_false
@[simp] theorem crownBipartite_adj_inr_inr (n : ℕ) [NeZero n] (j₁ j₂ : Fin n) :
    ¬ (crownBipartite n).graph.Adj (Sum.inr j₁) (Sum.inr j₂) := not_false
@[simp] theorem crownBipartite_part_zero (n : ℕ) [NeZero n] :
    (crownBipartite n).part 0 = Set.range Sum.inl := rfl
@[simp] theorem crownBipartite_part_one (n : ℕ) [NeZero n] :
    (crownBipartite n).part 1 = Set.range Sum.inr := rfl

/-- Step `2` of the factor series starting at `crownBipartite 3` is `none`. -/
theorem factorSeries_factorCandidates_crownBipartite_three_two :
    factorSeries factorCandidates (crownBipartite 3) 2 = none := by
  classical
  refine factorSeries_succ_succ_of_not_nonempty factorSeries_one ?_
  rw [maximalCandidates_nonempty_iff]
  rintro ⟨X, hX⟩
  obtain ⟨S, hSsub, hSc, hcom, -, -⟩ := (mem_factorCandidates_iff (by omega : 2 ≤ 2)).mp hX
  let I : Finset (Fin 3) := Finset.univ.filter fun j ↦ Sum.inr j ∈ S
  let J : Finset (Fin 3) :=
    Finset.univ.filter fun i ↦ Sum.inl i ∈ (crownBipartite 3).commonNbrFinset S
  have hS_img : S = I.image Sum.inr := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
    exact ⟨fun hw ↦ let ⟨j, hj⟩ := crownBipartite_part_one 3 ▸ hSsub hw; ⟨j, hj ▸ hw, hj⟩,
      fun ⟨j, hj, h⟩ ↦ h ▸ hj⟩
  have hC_img : (crownBipartite 3).commonNbrFinset S = J.image Sum.inl := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J]
    refine ⟨fun hw ↦ ?_, fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
    cases w with
    | inl i => exact ⟨i, hw, rfl⟩
    | inr j =>
      obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨k, rfl⟩ := crownBipartite_part_one 3 ▸ hSsub hj'
      exact absurd (((crownBipartite 3).mem_commonNbrFinset.mp hw) (Sum.inr k) hj')
        (crownBipartite_adj_inr_inr 3 k j)
  have hIcard : 2 ≤ I.card := by
    rw [hS_img, Finset.card_image_of_injective I Sum.inr_injective] at hSc; exact hSc
  have hJcard : 2 ≤ J.card := by
    rw [hC_img, Finset.card_image_of_injective J Sum.inl_injective] at hcom; exact hcom
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j hjI hjJ ↦ by
    rw [Finset.mem_filter] at hjI hjJ
    exact ((crownBipartite_adj_inr_inl 3 j j).mp
      (((crownBipartite 3).mem_commonNbrFinset.mp hjJ.2) (Sum.inr j) hjI.2)) rfl
  have hcard_union : (I ∪ J).card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hle : (I ∪ J).card ≤ 3 := by simpa using Finset.card_le_univ (I ∪ J)
  omega

/-- The factor series starting at `crownBipartite 3` terminates (at step `2`). -/
theorem seriesTerminates_factorCandidates_crownBipartite_three :
    SeriesTerminates factorCandidates (crownBipartite 3) :=
  seriesTerminates_iff.mpr ⟨1, le_rfl, factorSeries_factorCandidates_crownBipartite_three_two⟩

section CrownGeneralTermination

private lemma factorSeries_crown_eq_none_of_le_three {n : ℕ} [NeZero n] (hn : n ≤ 3) :
    factorSeries factorCandidates (crownBipartite n) 2 = none := by
  classical
  refine factorSeries_succ_succ_of_not_nonempty factorSeries_one ?_
  rw [maximalCandidates_nonempty_iff]
  rintro ⟨X, hX⟩
  obtain ⟨S, hSsub, hSc, hcom, -, -⟩ := (mem_factorCandidates_iff (by omega : 2 ≤ 2)).mp hX
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inr j ∈ S
  let J : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ Sum.inl i ∈ (crownBipartite n).commonNbrFinset S
  have hS_img : S = I.image Sum.inr := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
    exact ⟨fun hw ↦ let ⟨j, hj⟩ := crownBipartite_part_one n ▸ hSsub hw; ⟨j, hj ▸ hw, hj⟩,
      fun ⟨j, hj, h⟩ ↦ h ▸ hj⟩
  have hC_img : (crownBipartite n).commonNbrFinset S = J.image Sum.inl := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J]
    refine ⟨fun hw ↦ ?_, fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
    cases w with
    | inl i => exact ⟨i, hw, rfl⟩
    | inr j =>
      obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨k, rfl⟩ := crownBipartite_part_one n ▸ hSsub hj'
      exact absurd (((crownBipartite n).mem_commonNbrFinset.mp hw) (Sum.inr k) hj')
        (crownBipartite_adj_inr_inr n k j)
  have hIcard : 2 ≤ I.card := by
    rw [hS_img, Finset.card_image_of_injective I Sum.inr_injective] at hSc; exact hSc
  have hJcard : 2 ≤ J.card := by
    rw [hC_img, Finset.card_image_of_injective J Sum.inl_injective] at hcom; exact hcom
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j hjI hjJ ↦ by
    rw [Finset.mem_filter] at hjI hjJ
    exact ((crownBipartite_adj_inr_inl n j j).mp
      (((crownBipartite n).mem_commonNbrFinset.mp hjJ.2) (Sum.inr j) hjI.2)) rfl
  have hcard_union : (I ∪ J).card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hle : (I ∪ J).card ≤ n := by simpa using Finset.card_le_univ (I ∪ J)
  omega

end CrownGeneralTermination

/-- The factor series starting at `crownBipartite n` terminates for every `1 ≤ n ≤ 3` (Section 2.2,
anti-matching on `2n` vertices). -/
theorem seriesTerminates_factorCandidates_crownBipartite_of_le_three {n : ℕ} [NeZero n]
    (hn : n ≤ 3) :
    SeriesTerminates factorCandidates (crownBipartite n) :=
  seriesTerminates_iff.mpr ⟨1, le_rfl, factorSeries_crown_eq_none_of_le_three hn⟩

/-- Given an ordered `2`-partite graph `H` on `W₀`, `particulariseBipartite H` adds one degree-`1`
vertex `Sum.inr y` in part `0` adjacent solely to `y.1`, for each `y : {y : W₀ // y ∈ H.part 1}`
(formalizing `H' = (V'₀, V₁, E')` from the proof of Corollary 1). -/
def particulariseBipartite {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2) :
    OrderedPartiteGraph (W₀ ⊕ { y : W₀ // y ∈ H.part 1 }) 2 where
  graph :=
    { Adj := fun a b ↦ match a, b with
        | .inl u, .inl v => H.graph.Adj u v
        | .inr y, .inl v => v = y.1 | .inl u, .inr y => u = y.1 | .inr _, .inr _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h.symm | exact h⟩
      loopless := ⟨fun a h ↦ by
        cases a with | inl _ => exact H.graph.loopless.irrefl _ h | inr _ => exact h⟩ }
  part i := if i = 0 then Sum.inl '' H.part 0 ∪ Set.range Sum.inr else Sum.inl '' H.part 1
  part_nonempty i := by
    fin_cases i
    · obtain ⟨u, hu⟩ := H.part_nonempty 0; exact ⟨.inl u, by simp [hu]⟩
    · obtain ⟨v, hv⟩ := H.part_nonempty 1; exact ⟨.inl v, by simp [hv]⟩
  part_disjoint i j hij := by
    have hdisj : Disjoint (H.part 0) (H.part 1) := H.part_disjoint (by decide)
    have hdisj01 : Disjoint (Sum.inl '' H.part 0 ∪ Set.range Sum.inr)
        (Sum.inl '' H.part 1 : Set (W₀ ⊕ { y : W₀ // y ∈ H.part 1 })) := by
      simp only [Set.disjoint_left, Set.mem_union, Set.mem_image, Set.mem_range]
      rintro _ (⟨u, hu, rfl⟩ | ⟨y, rfl⟩) ⟨v, hv, hEq⟩
      · cases Sum.inl_injective hEq; exact Set.disjoint_left.mp hdisj hu hv
      · cases hEq
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, hdisj01, hdisj01.symm, (hij rfl).elim]
  iUnion_part := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | inl w =>
      obtain ⟨i, hi⟩ := H.exists_mem_part w
      fin_cases i <;> [exact ⟨0, by simpa using hi⟩; exact ⟨1, by simpa using hi⟩]
    | inr y => exact ⟨0, by simp⟩
  not_adj_of_mem_part {i u v} hu hv := by
    have hdisj : Disjoint (H.part 0) (H.part 1) := H.part_disjoint (by decide)
    fin_cases i
    · dsimp at hu hv
      rcases hu with ⟨u₀, hu₀, rfl⟩ | ⟨y₁, rfl⟩ <;> rcases hv with ⟨v₀, hv₀, rfl⟩ | ⟨y₂, rfl⟩
      · exact H.not_adj_of_mem_part hu₀ hv₀
      · rintro rfl; exact Set.disjoint_left.mp hdisj hu₀ y₂.2
      · rintro rfl; exact Set.disjoint_left.mp hdisj hv₀ y₁.2
      · exact not_false
    · dsimp at hu hv; rcases hu with ⟨u₁, hu₁, rfl⟩; rcases hv with ⟨v₁, hv₁, rfl⟩
      exact H.not_adj_of_mem_part hu₁ hv₁

section ParticulariseSimp
variable {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2)

@[simp↓]
theorem particulariseBipartite_adj_inl_inl (u v : W₀) :
    (particulariseBipartite H).graph.Adj (Sum.inl u) (Sum.inl v) ↔ H.graph.Adj u v := Iff.rfl
@[simp↓]
theorem particulariseBipartite_adj_inl_inr (u : W₀) (y : { y : W₀ // y ∈ H.part 1 }) :
    (particulariseBipartite H).graph.Adj (Sum.inl u) (Sum.inr y) ↔ u = y.1 := Iff.rfl
@[simp↓]
theorem particulariseBipartite_adj_inr_inl (y : { y : W₀ // y ∈ H.part 1 }) (v : W₀) :
    (particulariseBipartite H).graph.Adj (Sum.inr y) (Sum.inl v) ↔ v = y.1 := Iff.rfl
@[simp↓]
theorem particulariseBipartite_adj_inr_inr (y₁ y₂ : { y : W₀ // y ∈ H.part 1 }) :
    ¬ (particulariseBipartite H).graph.Adj (Sum.inr y₁) (Sum.inr y₂) := not_false
@[simp↓]
theorem particulariseBipartite_part_zero :
    (particulariseBipartite H).part 0 = Sum.inl '' H.part 0 ∪ Set.range Sum.inr := rfl
@[simp↓]
theorem particulariseBipartite_part_one :
    (particulariseBipartite H).part 1 = Sum.inl '' H.part 1 := rfl

end ParticulariseSimp

private lemma not_adj_vci_inl {W : Type u} [Fintype W] [Nonempty W] (G : SimpleGraph W)
    (u₁ u₂ : W) : ¬ (vertexCliqueIncidence G).graph.Adj (Sum.inl u₁) (Sum.inl u₂) :=
  (vertexCliqueIncidence G).not_adj_of_mem_part (i := 0) (by simp) (by simp)

private lemma not_adj_vci_inr {W : Type u} [Fintype W] [Nonempty W] (G : SimpleGraph W)
    (C₁ C₂ : { C : Finset W // C ∈ G.maximalCliquesFinset }) :
    ¬ (vertexCliqueIncidence G).graph.Adj (Sum.inr C₁) (Sum.inr C₂) :=
  (vertexCliqueIncidence G).not_adj_of_mem_part (i := 1) (by simp) (by simp)

private abbrev CrownPartVertex : Type :=
  (Fin 3 ⊕ Fin 3) ⊕ { y : Fin 3 ⊕ Fin 3 // y ∈ (crownBipartite 3).part 1 }

private def crownA (i : Fin 3) : CrownPartVertex := Sum.inl (Sum.inl i)
private def crownB (j : Fin 3) : CrownPartVertex := Sum.inl (Sum.inr j)
private def crownX (j : Fin 3) : CrownPartVertex := Sum.inr ⟨Sum.inr j, by simp⟩

private lemma crown_adj_ab (i j : Fin 3) :
    (particulariseBipartite (crownBipartite 3)).graph.Adj (crownA i) (crownB j) ↔ i ≠ j := Iff.rfl

private lemma crown_adj_xb (j k : Fin 3) :
    (particulariseBipartite (crownBipartite 3)).graph.Adj (crownX j) (crownB k) ↔ k = j :=
  ⟨fun h ↦ Sum.inr_injective h, fun h ↦ congrArg Sum.inr h⟩

private lemma not_exists_iso_particularise_crownThree_inl {W : Type u} [Fintype W] [Nonempty W]
    {G : SimpleGraph W}
    (e : (particulariseBipartite (crownBipartite 3)).graph ≃g (vertexCliqueIncidence G).graph)
    {w₀ : W} (hb0 : e (crownB 0) = Sum.inl w₀) : False := by
  have hx0_adj : (vertexCliqueIncidence G).graph.Adj (e (crownX 0)) (Sum.inl w₀) := by
    rw [← hb0, e.map_adj_iff]; exact (crown_adj_xb 0 0).mpr rfl
  cases hx0 : e (crownX 0) with
  | inl u => exact not_adj_vci_inl G u w₀ (hx0 ▸ hx0_adj)
  | inr Cx =>
    have hw0_Cx : w₀ ∈ Cx.1 := (vertexCliqueIncidence_adj_inr_inl G Cx w₀).mp (hx0 ▸ hx0_adj)
    have hCx_sub : ∀ w ∈ Cx.1, w = w₀ := fun w hw ↦ by
      have hadj_pre : (particulariseBipartite (crownBipartite 3)).graph.Adj
          (crownX 0) (e.symm (Sum.inl w)) := by
        rw [← e.map_adj_iff, e.apply_symm_apply, hx0, vertexCliqueIncidence_adj_inr_inl]; exact hw
      have hpre : e.symm (Sum.inl w) = crownB 0 := by
        cases hz : e.symm (Sum.inl w) with
        | inr y =>
          rw [hz] at hadj_pre; exact absurd hadj_pre (particulariseBipartite_adj_inr_inr _ _ _)
        | inl z =>
          rw [hz] at hadj_pre
          exact congrArg Sum.inl ((particulariseBipartite_adj_inr_inl _ _ _).mp hadj_pre)
      have hsum := congrArg e hpre; rw [e.apply_symm_apply, hb0] at hsum
      exact Sum.inl_injective hsum
    have ha1_adj : (vertexCliqueIncidence G).graph.Adj (Sum.inl w₀) (e (crownA 1)) := by
      rw [← hb0, e.map_adj_iff]; exact ((crown_adj_ab 1 0).mpr (by decide)).symm
    cases ha1 : e (crownA 1) with
    | inl u => exact not_adj_vci_inl G w₀ u (ha1 ▸ ha1_adj)
    | inr C₁ =>
      have hw0_C₁ : w₀ ∈ C₁.1 := (vertexCliqueIncidence_adj_inl_inr G w₀ C₁).mp (ha1 ▸ ha1_adj)
      have hb2_adj : (vertexCliqueIncidence G).graph.Adj (Sum.inr C₁) (e (crownB 2)) := by
        rw [← ha1, e.map_adj_iff]; exact (crown_adj_ab 1 2).mpr (by decide)
      cases hb2 : e (crownB 2) with
      | inr D => exact not_adj_vci_inr G C₁ D (hb2 ▸ hb2_adj)
      | inl w₂ =>
        have hw2_C₁ : w₂ ∈ C₁.1 := (vertexCliqueIncidence_adj_inr_inl G C₁ w₂).mp (hb2 ▸ hb2_adj)
        have hne02 : w₀ ≠ w₂ := fun heq ↦ (by decide : (0 : Fin 3) ≠ 2)
          (Sum.inr_injective (Sum.inl_injective (e.injective (hb0.trans (heq ▸ hb2.symm)))))
        have heq := (mem_maximalCliquesFinset_iff.mp Cx.2).eq_of_ge
          (isClique_of_mem_maximalCliquesFinset C₁.2) (fun w hw ↦ (hCx_sub w hw).symm ▸ hw0_C₁)
        exact hne02 (hCx_sub w₂ (by rw [← Finset.mem_coe, ← heq]; exact hw2_C₁)).symm

private lemma not_exists_iso_particularise_crownThree_inr {W : Type u} [Fintype W] [Nonempty W]
    {G : SimpleGraph W}
    (e : (particulariseBipartite (crownBipartite 3)).graph ≃g (vertexCliqueIncidence G).graph)
    {C₀ : { C : Finset W // C ∈ G.maximalCliquesFinset }}
    (hb0 : e (crownB 0) = Sum.inr C₀) : False := by
  classical
  have map_inl {z₁ z₂} (hadj : (particulariseBipartite (crownBipartite 3)).graph.Adj z₁ z₂)
      {C} (hz₁ : e z₁ = Sum.inr C) : ∃ v : W, e z₂ = Sum.inl v := by
    have hadj' : (vertexCliqueIncidence G).graph.Adj (Sum.inr C) (e z₂) := by
      rw [← hz₁, e.map_adj_iff]; exact hadj
    cases hz₂ : e z₂ with
    | inl v => exact ⟨v, rfl⟩ | inr D => exact (not_adj_vci_inr G C D (hz₂ ▸ hadj')).elim
  have map_inr {z₁ z₂} (hadj : (particulariseBipartite (crownBipartite 3)).graph.Adj z₁ z₂)
      {v} (hz₁ : e z₁ = Sum.inl v) :
      ∃ C : { C : Finset W // C ∈ G.maximalCliquesFinset }, e z₂ = Sum.inr C := by
    have hadj' : (vertexCliqueIncidence G).graph.Adj (Sum.inl v) (e z₂) := by
      rw [← hz₁, e.map_adj_iff]; exact hadj
    cases hz₂ : e z₂ with
    | inl u => exact (not_adj_vci_inl G v u (hz₂ ▸ hadj')).elim | inr D => exact ⟨D, rfl⟩
  obtain ⟨v₁, hv1⟩ := map_inl ((crown_adj_ab 1 0).mpr (by decide)).symm hb0
  obtain ⟨v₂, hv2⟩ := map_inl ((crown_adj_ab 2 0).mpr (by decide)).symm hb0
  obtain ⟨C₁, hC1⟩ := map_inr ((crown_adj_ab 2 1).mpr (by decide)) hv2
  obtain ⟨C₂, hC2⟩ := map_inr ((crown_adj_ab 1 2).mpr (by decide)) hv1
  obtain ⟨v₀, hv0⟩ := map_inl ((crown_adj_ab 0 1).mpr (by decide)).symm hC1
  have hx_inl : ∀ j : Fin 3, ∃ u : W, e (crownX j) = Sum.inl u := fun j ↦ by
    fin_cases j
    exacts [map_inl ((crown_adj_xb 0 0).mpr rfl).symm hb0,
      map_inl ((crown_adj_xb 1 1).mpr rfl).symm hC1, map_inl ((crown_adj_xb 2 2).mpr rfl).symm hC2]
  have hmem_of_adj : ∀ {i j : Fin 3} {v : W} {C},
      e (crownA i) = Sum.inl v → e (crownB j) = Sum.inr C → i ≠ j → v ∈ C.1 := fun hai hbj hij ↦
    (vertexCliqueIncidence_adj_inl_inr G _ _).mp
      (by rw [← hai, ← hbj, e.map_adj_iff]; exact (crown_adj_ab _ _).mpr hij)
  have hne_v : ∀ {i j : Fin 3} {u w : W},
      i ≠ j → e (crownA i) = Sum.inl u → e (crownA j) = Sum.inl w → u ≠ w := fun hij hu hw heq ↦
    hij (Sum.inl_injective (Sum.inl_injective (e.injective (hu.trans (heq ▸ hw.symm)))))
  have hadj01 : G.Adj v₀ v₁ := (isClique_of_mem_maximalCliquesFinset C₂.2)
    (hmem_of_adj hv0 hC2 (by decide)) (hmem_of_adj hv1 hC2 (by decide)) (hne_v (by decide) hv0 hv1)
  have hadj12 : G.Adj v₁ v₂ := (isClique_of_mem_maximalCliquesFinset C₀.2)
    (hmem_of_adj hv1 hb0 (by decide)) (hmem_of_adj hv2 hb0 (by decide)) (hne_v (by decide) hv1 hv2)
  have hadj02 : G.Adj v₀ v₂ := (isClique_of_mem_maximalCliquesFinset C₁.2)
    (hmem_of_adj hv0 hC1 (by decide)) (hmem_of_adj hv2 hC1 (by decide)) (hne_v (by decide) hv0 hv2)
  have hcl : G.IsClique (({v₀, v₁, v₂} : Finset W) : Set W) := fun u hu w hw hne ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    exacts [(hne rfl).elim, hadj01, hadj02, hadj01.symm, (hne rfl).elim, hadj12,
      hadj02.symm, hadj12.symm, (hne rfl).elim]
  obtain ⟨C, hCmem, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
  let z := e.symm (Sum.inr ⟨C, hCmem⟩)
  have hz_eq : e z = Sum.inr ⟨C, hCmem⟩ := e.apply_symm_apply _
  have hnot_inl : ∀ {u : W}, e z ≠ Sum.inl u := fun h ↦ by cases hz_eq.symm.trans h
  have hz_b : z = crownB 0 ∨ z = crownB 1 ∨ z = crownB 2 := by
    rcases hzw : z with (i | j) | ⟨y, hy⟩
    · fin_cases i
      exacts [absurd (hv0 ▸ congrArg e hzw) hnot_inl,
        absurd (hv1 ▸ congrArg e hzw) hnot_inl, absurd (hv2 ▸ congrArg e hzw) hnot_inl]
    · fin_cases j <;> simp [crownB]
    · obtain ⟨j, hj⟩ := crownBipartite_part_one 3 ▸ hy
      have hxj : z = crownX j := by rw [hzw]; congr 1; exact Subtype.ext hj.symm
      obtain ⟨u, hu⟩ := hx_inl j; exact absurd (hxj ▸ hu) hnot_inl
  have hcontra : ∀ {i : Fin 3} {u : W}, e (crownA i) = Sum.inl u → u ∈ C → z = crownB i → False :=
    fun {i u} hai huC hzi ↦ ((crown_adj_ab i i).mp (e.map_adj_iff.mp (by
      rw [hai, ← hzi, hz_eq, vertexCliqueIncidence_adj_inl_inr]; exact huC))) rfl
  rcases hz_b with hz | hz | hz
  exacts [hcontra hv0 (hsub (by simp)) hz, hcontra hv1 (hsub (by simp)) hz,
    hcontra hv2 (hsub (by simp)) hz]

/-- No finite nonempty simple graph `G` has `(vertexCliqueIncidence G)` graph-isomorphic to
`particulariseBipartite (crownBipartite 3)`. -/
theorem not_exists_iso_vertexCliqueIncidence_particularise_crownThree :
    ¬ ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
      Nonempty ((particulariseBipartite (crownBipartite 3)).graph ≃g
        (vertexCliqueIncidence G).graph) := by
  rintro ⟨W, _, _, G, ⟨e⟩⟩
  cases hb0 : e (Sum.inl (Sum.inr 0)) with
  | inl w₀ => exact not_exists_iso_particularise_crownThree_inl e hb0
  | inr C₀ => exact not_exists_iso_particularise_crownThree_inr e hb0

/-- No finite nonempty simple graph `G` has `(vertexCliqueIncidence G)` part-preservingly
isomorphic to `particulariseBipartite (crownBipartite 3)` (counterexample to the claim in the
proof of Corollary 1). -/
theorem not_exists_partiteIso_vertexCliqueIncidence_particularise_crownThree :
    ¬ ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
      Nonempty (PartiteIso (particulariseBipartite (crownBipartite 3)) (vertexCliqueIncidence G)) :=
  fun ⟨W, hF, hN, G, ⟨e⟩⟩ ↦
    not_exists_iso_vertexCliqueIncidence_particularise_crownThree
      ⟨W, hF, hN, G, ⟨e.toRelIso⟩⟩

end CrownAndParticularise


end Papers.arxiv_2103_04451
