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
# Concrete Weak-Factor Series Examples

Formalizes the concrete weak-factor series examples from `arXiv:2103.04451v1`:

1. **Non-terminating weak-factor series (`Figure 2`, Section 2.1)**:
   the `4`-wheel graph `wheelFourGraph` on `Fin 5`, whose weak-factor series remains `some` at
   every step `m ≥ 1` and therefore fails to terminate.
2. **Terminating weak-factor series (`Figure 1`, `ex3.pdf`, Section 1 / 2.1)**:
   the `7`-vertex chordal graph `exThreeGraph`, whose weak-factor series produces `G₁, G₂, G₃`
   and terminates at step `4`.

## Main declarations

- `wheelFourGraph`, `maximalCliquesFinset_wheelFourGraph`,
  `exists_factorSeries_weakFactorCandidates_wheelFourGraph`,
  `not_seriesTerminates_weakFactorCandidates_wheelFourGraph`.
- `exThreeGraph`, `maximalCliquesFinset_exThreeGraph`,
  `factorSeries_weakFactorCandidates_exThreeGraph_one_isSome`,
  `factorSeries_weakFactorCandidates_exThreeGraph_two_isSome`,
  `factorSeries_weakFactorCandidates_exThreeGraph_three_isSome`,
  `factorSeries_weakFactorCandidates_exThreeGraph_four`,
  `seriesTerminates_weakFactorCandidates_exThreeGraph`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Figure 1 (`ex3.pdf`, lines 191–197): `exThreeGraph`,
    `maximalCliquesFinset_exThreeGraph`, `seriesTerminates_weakFactorCandidates_exThreeGraph`.
  - Section 2.1 & Figure 2 (lines 345–361): `wheelFourGraph`,
    `maximalCliquesFinset_wheelFourGraph`,
    `exists_factorSeries_weakFactorCandidates_wheelFourGraph`,
    `not_seriesTerminates_weakFactorCandidates_wheelFourGraph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

/-! ### 1. Figure 2: non-terminating weak-factor series of `W₄` -/

section WheelFour

/-- The `4`-wheel graph on `Fin 5` with hub `4` adjacent to `0, 1, 2, 3` and rim cycle
`0 ~ 1 ~ 2 ~ 3 ~ 0`. -/
def wheelFourGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `wheelFourGraph`. -/
instance instDecidableRelWheelFourGraph : DecidableRel wheelFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1)))

/-- Definitional expansion of `wheelFourGraph`. -/
lemma wheelFourGraph_def :
    wheelFourGraph =
      { Adj := fun (u v : Fin 5) ↦
          u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem wheelFourGraph_adj {u v : Fin 5} :
    wheelFourGraph.Adj u v ↔
      u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1) :=
  Iff.rfl

/-- The inclusion-maximal cliques of `wheelFourGraph` are `{4, 0, 1}`, `{4, 1, 2}`,
`{4, 2, 3}`, and `{4, 3, 0}`. -/
theorem maximalCliquesFinset_wheelFourGraph :
    wheelFourGraph.maximalCliquesFinset = {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}, {4, 3, 0}} := by
  have hdec : ∀ C : Finset (Fin 5),
      (wheelFourGraph.IsClique (C : Set (Fin 5)) ∧
        ∀ x : Fin 5, x ∉ C → ∃ y ∈ C, ¬ wheelFourGraph.Adj x y) ↔
      C ∈ ({{4, 0, 1}, {4, 1, 2}, {4, 2, 3}, {4, 3, 0}} : Finset (Finset (Fin 5))) := by
    decide
  ext C
  rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

private def HasWheelPattern {m : ℕ} (P : PartiteGraphAt (m + 1)) : Prop :=
  ∃ (e : P.Vertex) (f : Fin 4 → P.Vertex),
    Function.Injective f ∧
    Set.range f = P.graph.part (Fin.last m) ∧
    (∀ i : Fin 4, P.graph.graph.Adj e (f i)) ∧
    (∀ i : Fin 4, ∃ p : P.Vertex,
      p ≠ e ∧ P.graph.graph.Adj p (f i) ∧ P.graph.graph.Adj p (f (i + 1))) ∧
    (∀ i : Fin 4, ∀ w : P.Vertex,
      P.graph.graph.Adj w (f i) → P.graph.graph.Adj w (f (i + 2)) → w = e)

private lemma wheelFour_base_pattern :
    HasWheelPattern ⟨_, (vertexCliqueIncidence wheelFourGraph)⟩ := by
  classical
  let C : Fin 4 → { C : Finset (Fin 5) // C ∈ wheelFourGraph.maximalCliquesFinset }
    | 0 => ⟨{4, 0, 1}, by rw [maximalCliquesFinset_wheelFourGraph]; decide⟩
    | 1 => ⟨{4, 1, 2}, by rw [maximalCliquesFinset_wheelFourGraph]; decide⟩
    | 2 => ⟨{4, 2, 3}, by rw [maximalCliquesFinset_wheelFourGraph]; decide⟩
    | 3 => ⟨{4, 3, 0}, by rw [maximalCliquesFinset_wheelFourGraph]; decide⟩
  have hC_val : ∀ i : Fin 4, (C i).1 =
      match i with | 0 => {4, 0, 1} | 1 => {4, 1, 2} | 2 => {4, 2, 3} | 3 => {4, 3, 0} := by
    intro i; fin_cases i <;> rfl
  let f : Fin 4 → Fin 5 ⊕ { C : Finset (Fin 5) // C ∈ wheelFourGraph.maximalCliquesFinset } :=
    fun i ↦ Sum.inr (C i)
  have hC_inj : Function.Injective C := fun i j hij ↦ by
    have hval := congrArg Subtype.val hij; rw [hC_val i, hC_val j] at hval
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
  refine ⟨Sum.inl 4, f, Sum.inr_injective.comp hC_inj, ?_,
    fun i ↦ by rw [vertexCliqueIncidence_adj_inl_inr, hC_val i]; fin_cases i <;> decide,
    fun i ↦ ?_, fun i w h1 h2 ↦ ?_⟩
  · ext x; simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (by simp : Sum.inr (C i) ∈
      (vertexCliqueIncidence wheelFourGraph).part 1), fun hx ↦ ?_⟩
    rw [show (Fin.last 1 : Fin 2) = 1 from rfl, vertexCliqueIncidence_part_one] at hx
    obtain ⟨⟨D, hD⟩, rfl⟩ := hx; rw [maximalCliquesFinset_wheelFourGraph] at hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · let v : Fin 5 := ⟨(i + 1 : Fin 4).1, by omega⟩
    refine ⟨Sum.inl v, fun h ↦ by have hv := Sum.inl_injective h; fin_cases i <;> simp [v] at hv,
      by rw [vertexCliqueIncidence_adj_inl_inr, hC_val i]; fin_cases i <;> simp [v],
      by rw [vertexCliqueIncidence_adj_inl_inr, hC_val (i + 1)]; fin_cases i <;> simp [v]⟩
  · cases w with
    | inr D => exact absurd h1 ((vertexCliqueIncidence wheelFourGraph).not_adj_of_mem_part
        (i := 1) (by simp) (by simp [f]))
    | inl v =>
      rw [vertexCliqueIncidence_adj_inl_inr, hC_val i] at h1
      rw [vertexCliqueIncidence_adj_inl_inr, hC_val (i + 2)] at h2
      congr 1; fin_cases i <;> fin_cases v <;> simp at h1 h2 ⊢

private lemma wheelPattern_cand_eq {m : ℕ} (hm : 1 ≤ m) {P : PartiteGraphAt (m + 1)}
    {e : P.Vertex} {f : Fin 4 → P.Vertex} (hfinj : Function.Injective f)
    (hfrange : Set.range f = P.graph.part (Fin.last m))
    (he_adj : ∀ i : Fin 4, P.graph.graph.Adj e (f i))
    (hconsec : ∀ i : Fin 4, ∃ p : P.Vertex,
      p ≠ e ∧ P.graph.graph.Adj p (f i) ∧ P.graph.graph.Adj p (f (i + 1)))
    (hopp : ∀ i : Fin 4, ∀ w : P.Vertex,
      P.graph.graph.Adj w (f i) → P.graph.graph.Adj w (f (i + 2)) → w = e) :
    let candSet := fun i : Fin 4 ↦ by
      classical exact {f i, f (i + 1)} ∪ P.graph.commonNbrFinset {f i, f (i + 1)}
    (∀ X : Finset P.Vertex, X ∈ weakFactorCandidates P.graph ↔ ∃ i : Fin 4, X = candSet i) ∧
    (∀ i j : Fin 4, candSet i ⊆ candSet j → i = j) ∧
    (∀ i : Fin 4, candSet i ∈ maximalCandidates (weakFactorCandidates P.graph)) := by
  classical
  intro candSet
  have hf_mem : ∀ i : Fin 4, f i ∈ P.graph.part (Fin.last m) := fun i ↦
    hfrange ▸ Set.mem_range_self i
  have hfin4_pair : ∀ I : Finset (Fin 4), 2 ≤ I.card →
      (∀ i : Fin 4, ¬ (i ∈ I ∧ i + 2 ∈ I)) → ∃ i : Fin 4, I = {i, i + 1} := by decide
  have hfin4_mem_pair : ∀ i j : Fin 4,
      i ∈ ({j, j + 1} : Finset (Fin 4)) → i + 1 ∈ ({j, j + 1} : Finset (Fin 4)) → i = j := by
    decide
  have hS_eq : ∀ {S : Finset P.Vertex}, (S : Set P.Vertex) ⊆ P.graph.part (Fin.last m) →
      2 ≤ S.card → 2 ≤ (P.graph.commonNbrFinset S).card → ∃ i : Fin 4, S = {f i, f (i + 1)} := by
    intro S hSsub hSc hcom
    let I : Finset (Fin 4) := Finset.univ.filter fun i ↦ f i ∈ S
    have hS_img : S = I.image f := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
      exact ⟨fun hv ↦ let ⟨i, hi⟩ := hfrange ▸ hSsub hv; ⟨i, hi ▸ hv, hi⟩,
        fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
    have hIcard : 2 ≤ I.card := by
      rw [hS_img, Finset.card_image_of_injective I hfinj] at hSc; exact hSc
    have hno_opp : ∀ i : Fin 4, ¬ (i ∈ I ∧ i + 2 ∈ I) := by
      rintro i ⟨hi1, hi2⟩; rw [Finset.mem_filter] at hi1 hi2
      have hsub : P.graph.commonNbrFinset S ⊆ {e} := fun w hw ↦ Finset.mem_singleton.mpr
        (hopp i w ((P.graph.mem_commonNbrFinset.mp hw) _ hi1.2).symm
          ((P.graph.mem_commonNbrFinset.mp hw) _ hi2.2).symm)
      have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; omega
    obtain ⟨i, hi⟩ := hfin4_pair I hIcard hno_opp
    exact ⟨i, by rw [hS_img, hi, Finset.image_insert, Finset.image_singleton]⟩
  have hcand_mem : ∀ i : Fin 4, candSet i ∈ weakFactorCandidates P.graph := fun i ↦ by
    rw [mem_weakFactorCandidates_iff (by omega : 2 ≤ m + 1)]
    refine ⟨{f i, f (i + 1)}, ?_, ?_, ?_, by ext v; simp [candSet, or_assoc]⟩
    · rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl]
      intro v hv; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact hf_mem _
    · rw [Finset.card_pair (hfinj.ne (by fin_cases i <;> decide))]
    · obtain ⟨p, hpne, hp1, hp2⟩ := hconsec i
      refine Finset.one_lt_card.mpr ⟨e, ?_, p, ?_, hpne.symm⟩ <;>
        rw [P.graph.mem_commonNbrFinset] <;> rintro x hx <;>
        rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [(he_adj i).symm, (Finset.mem_singleton.mp hx) ▸ (he_adj (i + 1)).symm,
        hp1.symm, (Finset.mem_singleton.mp hx) ▸ hp2.symm]
  have hcand_iff : ∀ X : Finset P.Vertex,
      X ∈ weakFactorCandidates P.graph ↔ ∃ i : Fin 4, X = candSet i := fun X ↦ by
    refine ⟨fun hX ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hcand_mem i⟩
    obtain ⟨S, hSsub, hSc, hcom, hXeq⟩ :=
      (mem_weakFactorCandidates_iff (by omega : 2 ≤ m + 1)).mp hX
    obtain ⟨i, rfl⟩ := hS_eq
      ((show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl) ▸ hSsub) hSc hcom
    exact ⟨i, Finset.coe_injective (by rw [hXeq]; ext v; simp [candSet, or_assoc])⟩
  have hcand_sub_imp : ∀ i j : Fin 4, candSet i ⊆ candSet j → i = j := fun i j hsub ↦ by
    have hmem_pair : ∀ k : Fin 4, f k ∈ candSet j → k ∈ ({j, j + 1} : Finset (Fin 4)) := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
        exact hk.imp hfinj.eq_iff.mp hfinj.eq_iff.mp
      · exfalso; rw [P.graph.mem_commonNbrFinset] at hk
        exact P.graph.not_adj_of_mem_part (hf_mem j) (hf_mem k)
          (hk (f j) (Finset.mem_insert_self _ _))
    exact hfin4_mem_pair i j
      (hmem_pair i (hsub (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      (hmem_pair (i + 1)
        (hsub (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  refine ⟨hcand_iff, hcand_sub_imp, fun i ↦ (mem_maximalCandidates_iff.mpr ⟨hcand_mem i,
    fun Y hY hXY ↦ let ⟨j, hj⟩ := (hcand_iff Y).mp hY; by rw [hj, hcand_sub_imp i j (hj ▸ hXY)]⟩)⟩

private lemma hasWheelPattern_step {m : ℕ} (hm : 1 ≤ m) {P : PartiteGraphAt (m + 1)}
    (hP : HasWheelPattern P) :
    ∃ hne : (maximalCandidates (weakFactorCandidates P.graph)).Nonempty,
      HasWheelPattern
        ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (weakFactorCandidates P.graph) },
          factorise P.graph (weakFactorCandidates P.graph) hne⟩ := by
  classical
  obtain ⟨e, f, hfinj, hfrange, he_adj, hconsec, hopp⟩ := hP
  have hf_mem : ∀ i : Fin 4, f i ∈ P.graph.part (Fin.last m) := fun i ↦
    hfrange ▸ Set.mem_range_self i
  have he_notMem : e ∉ P.graph.part (Fin.last m) := fun he ↦
    P.graph.not_adj_of_mem_part he (hf_mem 0) (he_adj 0)
  let candSet (i : Fin 4) : Finset P.Vertex :=
    {f i, f (i + 1)} ∪ P.graph.commonNbrFinset {f i, f (i + 1)}
  obtain ⟨hcand_iff, hcand_sub_imp, hcand_max⟩ :=
    wheelPattern_cand_eq hm hfinj hfrange he_adj hconsec hopp
  have hfin4_disj : ∀ i : Fin 4, Disjoint ({i, i + 1} : Finset (Fin 4)) {i + 2, i + 3} := by
    decide
  have hne : (maximalCandidates (weakFactorCandidates P.graph)).Nonempty :=
    ⟨candSet 0, hcand_max 0⟩
  refine ⟨hne, Sum.inl e, fun i ↦ Sum.inr ⟨candSet i, hcand_max i⟩,
    fun i j hij ↦ hcand_sub_imp i j (congrArg Subtype.val (Sum.inr_injective hij)).subset,
    ?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_range, factorise_part_last]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨⟨candSet i, hcand_max i⟩, rfl⟩, fun ⟨⟨X, hX⟩, hx⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (hcand_iff X).mp (mem_maximalCandidates_iff.mp hX).1
    exact ⟨i, hx⟩
  · intro i; rw [factorise_adj_inl_inr]
    refine Finset.mem_union_right _ (P.graph.mem_commonNbrFinset.mpr fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (he_adj i).symm
    · rw [Finset.mem_singleton.mp hx]; exact (he_adj (i + 1)).symm
  · intro i
    refine ⟨Sum.inl (f (i + 1)), fun h ↦ he_notMem (Sum.inl_injective h ▸ hf_mem (i + 1)),
      (factorise_adj_inl_inr (hne := hne) _ _).mpr
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
      (factorise_adj_inl_inr (hne := hne) _ _).mpr
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩
  · intro i w h1 h2
    cases w with
    | inr Y => exact absurd h1 (factorise_adj_inr_inr (hne := hne) Y ⟨candSet i, hcand_max i⟩)
    | inl v =>
      rw [factorise_adj_inl_inr] at h1 h2
      have hcom : ∀ k : Fin 4, v ∈ candSet k →
          (∀ a ∈ ({k, k + 1} : Finset (Fin 4)), f a ≠ v) →
          v ∈ P.graph.commonNbrFinset {f k, f (k + 1)} := fun k hk hne' ↦ by
        rcases Finset.mem_union.mp hk with hv | hv
        · exfalso; rcases Finset.mem_insert.mp hv with rfl | hv'
          exacts [hne' k (Finset.mem_insert_self _ _) rfl,
            hne' (k + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_singleton.mp hv').symm]
        · exact hv
      have hnot_pair : ∀ k : Fin 4, v ∈ candSet (k + 2) →
          ∀ a ∈ ({k, k + 1} : Finset (Fin 4)), f a ≠ v := fun k hk a ha hfa ↦ by
        subst hfa
        rcases Finset.mem_union.mp hk with hv | hv
        · rw [show k + 2 + 1 = k + 3 by fin_cases k <;> rfl] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          exact Finset.disjoint_left.mp (hfin4_disj k) ha (by
            simp [Finset.mem_insert, Finset.mem_singleton, hv.imp (hfinj ·) (hfinj ·)])
        · exact P.graph.not_adj_of_mem_part (hf_mem (k + 2)) (hf_mem a)
            ((P.graph.mem_commonNbrFinset.mp hv) (f (k + 2)) (Finset.mem_insert_self _ _))
      have hcom1 := hcom i h1 (hnot_pair i h2)
      have hcom2 := hcom (i + 2) h2 fun b hb hfb ↦ by
        subst hfb; exact P.graph.not_adj_of_mem_part (hf_mem i) (hf_mem b)
          ((P.graph.mem_commonNbrFinset.mp hcom1) (f i) (Finset.mem_insert_self _ _))
      rw [P.graph.mem_commonNbrFinset] at hcom1 hcom2
      exact congrArg Sum.inl (hopp i v (hcom1 (f i) (Finset.mem_insert_self _ _)).symm
        (hcom2 (f (i + 2)) (Finset.mem_insert_self _ _)).symm)

private lemma factorSeries_wheelFourGraph_spec :
    ∀ m : ℕ, 1 ≤ m →
      ∃ P : PartiteGraphAt (m + 1),
        factorSeries weakFactorCandidates (vertexCliqueIncidence wheelFourGraph) m = some P ∧
        HasWheelPattern P
  | 0, hm => by omega
  | 1, _ => ⟨⟨_, (vertexCliqueIncidence wheelFourGraph)⟩, factorSeries_one, wheelFour_base_pattern⟩
  | k + 2, _ =>
    let ⟨P, hP, hpat⟩ := factorSeries_wheelFourGraph_spec (k + 1) (by omega)
    let ⟨hne, hpat'⟩ := hasWheelPattern_step (by omega) hpat
    ⟨_, factorSeries_succ_succ_of_nonempty hP hne, hpat'⟩

/-- Every term `m ≥ 1` of the weak-factor series starting from
`(vertexCliqueIncidence wheelFourGraph)` is defined (`isSome`). -/
theorem exists_factorSeries_weakFactorCandidates_wheelFourGraph {m : ℕ} (hm : 1 ≤ m) :
    (factorSeries weakFactorCandidates (vertexCliqueIncidence wheelFourGraph) m).isSome := by
  obtain ⟨P, hP, _⟩ := factorSeries_wheelFourGraph_spec m hm
  simp [hP]

/-- The weak-factor series of `wheelFourGraph` does not terminate (Figure 2). -/
theorem not_seriesTerminates_weakFactorCandidates_wheelFourGraph :
    ¬ SeriesTerminates weakFactorCandidates (vertexCliqueIncidence wheelFourGraph) := by
  rw [seriesTerminates_iff]
  rintro ⟨i, -, hnone⟩
  have hsome := exists_factorSeries_weakFactorCandidates_wheelFourGraph (m := i + 1) (by omega)
  simp [hnone] at hsome

end WheelFour

/-! ### 2. Figure 1 (`ex3.pdf`): terminating weak-factor series -/

section ExThree

/-- The `7`-vertex chordal graph with maximal cliques `{0, 1}`, `{1, 2, 3}`, `{2, 3, 4, 5}`, and
`{3, 4, 5, 6}` (Figure 1). -/
def exThreeGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧
    ((u.1 ≤ 1 ∧ v.1 ≤ 1) ∨
     (1 ≤ u.1 ∧ u.1 ≤ 3 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
     (2 ≤ u.1 ∧ u.1 ≤ 5 ∧ 2 ≤ v.1 ∧ v.1 ≤ 5) ∨
     (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `exThreeGraph`. -/
instance instDecidableRelExThreeGraph : DecidableRel exThreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.1 ≤ 1 ∧ v.1 ≤ 1) ∨
     (1 ≤ u.1 ∧ u.1 ≤ 3 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
     (2 ≤ u.1 ∧ u.1 ≤ 5 ∧ 2 ≤ v.1 ∧ v.1 ≤ 5) ∨
     (3 ≤ u.1 ∧ 3 ≤ v.1))))

/-- Definitional expansion of `exThreeGraph`. -/
lemma exThreeGraph_def :
    exThreeGraph =
      { Adj := fun (u v : Fin 7) ↦ u ≠ v ∧
          ((u.1 ≤ 1 ∧ v.1 ≤ 1) ∨ (1 ≤ u.1 ∧ u.1 ≤ 3 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
           (2 ≤ u.1 ∧ u.1 ≤ 5 ∧ 2 ≤ v.1 ∧ v.1 ≤ 5) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem exThreeGraph_adj {u v : Fin 7} :
    exThreeGraph.Adj u v ↔ u ≠ v ∧
      ((u.1 ≤ 1 ∧ v.1 ≤ 1) ∨ (1 ≤ u.1 ∧ u.1 ≤ 3 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
       (2 ≤ u.1 ∧ u.1 ≤ 5 ∧ 2 ≤ v.1 ∧ v.1 ≤ 5) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1)) := Iff.rfl

/-- The inclusion-maximal cliques of `exThreeGraph` are `{0, 1}`, `{1, 2, 3}`, `{2, 3, 4, 5}`,
and `{3, 4, 5, 6}`. -/
theorem maximalCliquesFinset_exThreeGraph :
    exThreeGraph.maximalCliquesFinset = {{0, 1}, {1, 2, 3}, {2, 3, 4, 5}, {3, 4, 5, 6}} := by
  have hmax0 : Maximal exThreeGraph.IsClique (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]; decide
  have hmax1 : Maximal exThreeGraph.IsClique (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]; decide
  have hmax2 : Maximal exThreeGraph.IsClique (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]; decide
  have hmax3 : Maximal exThreeGraph.IsClique (({3, 4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]; decide
  ext C; rw [mem_maximalCliquesFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hC ↦ ?_,
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl; exacts [hmax0, hmax1, hmax2, hmax3]⟩
  have hCl := hC.prop
  by_cases h0 : (0 : Fin 7) ∈ C
  · exact Or.inl (Finset.coe_injective (hC.eq_of_ge hmax0.prop fun y hy ↦ by
      by_cases hy0 : y = 0; · simp [hy0]
      · have := hCl h0 hy (Ne.symm hy0); fin_cases y <;> simp_all).symm)
  · by_cases h1 : (1 : Fin 7) ∈ C
    · exact Or.inr (Or.inl (Finset.coe_injective (hC.eq_of_ge hmax1.prop fun y hy ↦ by
        by_cases hy1 : y = 1; · simp [hy1]
        · have := hCl h1 hy (Ne.symm hy1); fin_cases y <;> simp_all).symm))
    · by_cases h2 : (2 : Fin 7) ∈ C
      · exact Or.inr (Or.inr (Or.inl (Finset.coe_injective (hC.eq_of_ge hmax2.prop fun y hy ↦ by
          by_cases hy2 : y = 2; · simp [hy2]
          · have := hCl h2 hy (Ne.symm hy2); fin_cases y <;> simp_all).symm)))
      · exact Or.inr (Or.inr (Or.inr (Finset.coe_injective (hC.eq_of_ge hmax3.prop
          (fun y hy ↦ by fin_cases y <;> simp_all)).symm)))

private noncomputable def exThreeClique :
    Fin 4 → { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }
  | 0 => ⟨{0, 1}, by rw [maximalCliquesFinset_exThreeGraph]; decide⟩
  | 1 => ⟨{1, 2, 3}, by rw [maximalCliquesFinset_exThreeGraph]; decide⟩
  | 2 => ⟨{2, 3, 4, 5}, by rw [maximalCliquesFinset_exThreeGraph]; decide⟩
  | 3 => ⟨{3, 4, 5, 6}, by rw [maximalCliquesFinset_exThreeGraph]; decide⟩

private lemma exThreeClique_val (i : Fin 4) : (exThreeClique i).1 = match i with
    | 0 => {0, 1} | 1 => {1, 2, 3} | 2 => {2, 3, 4, 5} | 3 => {3, 4, 5, 6} := by
  fin_cases i <;> rfl

private lemma exThreeClique_inj : Function.Injective exThreeClique := fun i j hij ↦ by
  have hval := congrArg Subtype.val hij; rw [exThreeClique_val i, exThreeClique_val j] at hval
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)

private lemma exThreeClique_surj
    (c : { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }) :
    ∃ i : Fin 4, exThreeClique i = c := by
  rcases c with ⟨C, hC⟩; rw [maximalCliquesFinset_exThreeGraph] at hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private noncomputable def exThreeX₁₂ :
    Finset (Fin 7 ⊕ { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }) := by
  classical exact {Sum.inr (exThreeClique 1), Sum.inr (exThreeClique 2)} ∪ {Sum.inl 2, Sum.inl 3}

private noncomputable def exThreeX₂₃ :
    Finset (Fin 7 ⊕ { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }) := by
  classical exact
    {Sum.inr (exThreeClique 2), Sum.inr (exThreeClique 3)} ∪ {Sum.inl 3, Sum.inl 4, Sum.inl 5}

private lemma exThree_not_adj_inr
    (c d : { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }) :
    ¬ (vertexCliqueIncidence exThreeGraph).graph.Adj (Sum.inr c) (Sum.inr d) :=
  (vertexCliqueIncidence exThreeGraph).not_adj_of_mem_part (i := 1) (by simp) (by simp)

private lemma exThree_commonNbr₁₂ :
    (vertexCliqueIncidence exThreeGraph).commonNbrFinset
      {Sum.inr (exThreeClique 1), Sum.inr (exThreeClique 2)} = {Sum.inl 2, Sum.inl 3} := by
  classical
  ext w; rw [(vertexCliqueIncidence exThreeGraph).mem_commonNbrFinset]
  cases w with
  | inr c =>
    exact iff_of_false (fun h ↦ exThree_not_adj_inr _ c (h (Sum.inr (exThreeClique 1)) (by simp)))
      (by simp)
  | inl v =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, forall_eq_or_imp,
      forall_eq, vertexCliqueIncidence_adj_inr_inl, exThreeClique_val]; fin_cases v <;> simp

private lemma exThree_commonNbr₂₃ :
    (vertexCliqueIncidence exThreeGraph).commonNbrFinset
      {Sum.inr (exThreeClique 2), Sum.inr (exThreeClique 3)} =
      {Sum.inl 3, Sum.inl 4, Sum.inl 5} := by
  classical
  ext w; rw [(vertexCliqueIncidence exThreeGraph).mem_commonNbrFinset]
  cases w with
  | inr c =>
    exact iff_of_false (fun h ↦ exThree_not_adj_inr _ c (h (Sum.inr (exThreeClique 2)) (by simp)))
      (by simp)
  | inl v =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, forall_eq_or_imp,
      forall_eq, vertexCliqueIncidence_adj_inr_inl, exThreeClique_val]; fin_cases v <;> simp

private lemma exThree_maximalCandidates_one :
    maximalCandidates (weakFactorCandidates (vertexCliqueIncidence exThreeGraph)) =
      {exThreeX₁₂, exThreeX₂₃} := by
  classical
  let H₁ := (vertexCliqueIncidence exThreeGraph)
  have h12 : exThreeClique 1 ≠ exThreeClique 2 := exThreeClique_inj.ne (by decide)
  have h13 : exThreeClique 1 ≠ exThreeClique 3 := exThreeClique_inj.ne (by decide)
  have h23 : exThreeClique 2 ≠ exThreeClique 3 := exThreeClique_inj.ne (by decide)
  have hpart_pair : ∀ c₁ c₂ : { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset },
      (({Sum.inr c₁, Sum.inr c₂} : Finset (Fin 7 ⊕ _)) : Set _) ⊆ H₁.part ⟨2 - 1, by omega⟩ := by
    intro c₁ c₂ w hw; change w ∈ (vertexCliqueIncidence exThreeGraph).part 1
    rw [vertexCliqueIncidence_part_one]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  have hmem12 : exThreeX₁₂ ∈ weakFactorCandidates H₁ := by
    rw [mem_weakFactorCandidates_iff (by omega : 2 ≤ 2)]
    refine ⟨{Sum.inr (exThreeClique 1), Sum.inr (exThreeClique 2)}, hpart_pair _ _,
      le_of_eq (Finset.card_pair (Sum.inr_injective.ne h12)).symm, ?_, ?_⟩
    · rw [show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₁₂,
        Finset.card_pair (by decide)]
    · rw [show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₁₂]
      simp only [exThreeX₁₂, Finset.coe_union]
  have hmem23 : exThreeX₂₃ ∈ weakFactorCandidates H₁ := by
    rw [mem_weakFactorCandidates_iff (by omega : 2 ≤ 2)]
    refine ⟨{Sum.inr (exThreeClique 2), Sum.inr (exThreeClique 3)}, hpart_pair _ _,
      le_of_eq (Finset.card_pair (Sum.inr_injective.ne h23)).symm, ?_, ?_⟩
    · rw [show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₂₃]; decide
    · rw [show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₂₃]
      simp only [exThreeX₂₃, Finset.coe_union]
  have hweak : ∀ X ∈ weakFactorCandidates H₁, X = exThreeX₁₂ ∨ X = exThreeX₂₃ := fun X hX ↦ by
    obtain ⟨S, hSsub, hSc, hcom, hXeq⟩ :=
      (mem_weakFactorCandidates_iff (by omega : 2 ≤ 2)).mp hX
    have hS_inr : ∀ w ∈ S, ∃ i : Fin 4, w = Sum.inr (exThreeClique i) := fun w hw ↦ by
      have hwr : w ∈ H₁.part 1 := hSsub hw; rw [vertexCliqueIncidence_part_one] at hwr
      obtain ⟨c, rfl⟩ := hwr; obtain ⟨i, rfl⟩ := exThreeClique_surj c; exact ⟨i, rfl⟩
    have h0_not : Sum.inr (exThreeClique 0) ∉ S := fun h0S ↦ by
      have hcom_sub : H₁.commonNbrFinset S ⊆ {Sum.inl 1} := fun w hw ↦ by
        rw [H₁.mem_commonNbrFinset] at hw
        obtain ⟨u, huS, hu_ne⟩ := Finset.exists_mem_ne hSc (Sum.inr (exThreeClique 0))
        have hw0 := hw _ h0S; have hwu := hw _ huS
        cases w with
        | inr d => exact absurd hw0 (exThree_not_adj_inr _ d)
        | inl v =>
          obtain ⟨i, rfl⟩ := hS_inr u huS
          rw [vertexCliqueIncidence_adj_inr_inl, exThreeClique_val 0] at hw0
          rw [vertexCliqueIncidence_adj_inr_inl, exThreeClique_val i] at hwu
          have hi : i ≠ 0 := fun h ↦ hu_ne (congrArg (fun k ↦ Sum.inr (exThreeClique k)) h)
          fin_cases i
          exacts [(hi rfl).elim, by fin_cases v <;> simp at hw0 hwu ⊢,
            by fin_cases v <;> simp at hw0 hwu, by fin_cases v <;> simp at hw0 hwu]
      have hle := Finset.card_le_card hcom_sub; rw [Finset.card_singleton] at hle; omega
    have h13_not : ¬ (Sum.inr (exThreeClique 1) ∈ S ∧ Sum.inr (exThreeClique 3) ∈ S) := by
      rintro ⟨h1S, h3S⟩
      have hcom_sub : H₁.commonNbrFinset S ⊆ {Sum.inl 3} := fun w hw ↦ by
        rw [H₁.mem_commonNbrFinset] at hw
        have hw1 := hw _ h1S; have hw3 := hw _ h3S
        cases w with
        | inr d => exact absurd hw1 (exThree_not_adj_inr _ d)
        | inl v =>
          rw [vertexCliqueIncidence_adj_inr_inl, exThreeClique_val 1] at hw1
          rw [vertexCliqueIncidence_adj_inr_inl, exThreeClique_val 3] at hw3
          fin_cases v <;> simp at hw1 hw3 ⊢
      have hle := Finset.card_le_card hcom_sub; rw [Finset.card_singleton] at hle; omega
    by_cases h1S : Sum.inr (exThreeClique 1) ∈ S
    · have hS_sub : S ⊆ {Sum.inr (exThreeClique 1), Sum.inr (exThreeClique 2)} := fun w hw ↦ by
        obtain ⟨i, rfl⟩ := hS_inr w hw
        fin_cases i; exacts [(h0_not hw).elim, by simp, by simp, (h13_not ⟨h1S, hw⟩).elim]
      have hS_eq := Finset.eq_of_subset_of_card_le hS_sub
        (by rw [Finset.card_pair (Sum.inr_injective.ne h12)]; exact hSc)
      left; apply Finset.coe_injective
      rw [hXeq, hS_eq, show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₁₂]
      simp only [exThreeX₁₂, Finset.coe_union]
    · have hS_sub : S ⊆ {Sum.inr (exThreeClique 2), Sum.inr (exThreeClique 3)} := fun w hw ↦ by
        obtain ⟨i, rfl⟩ := hS_inr w hw
        fin_cases i; exacts [(h0_not hw).elim, (h1S hw).elim, by simp, by simp]
      have hS_eq := Finset.eq_of_subset_of_card_le hS_sub
        (by rw [Finset.card_pair (Sum.inr_injective.ne h23)]; exact hSc)
      right; apply Finset.coe_injective
      rw [hXeq, hS_eq, show H₁ = (vertexCliqueIncidence exThreeGraph) from rfl, exThree_commonNbr₂₃]
      simp only [exThreeX₂₃, Finset.coe_union]
  ext X; rw [mem_maximalCandidates_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hX, _⟩ ↦ hweak X hX, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · refine ⟨hmem12, fun Y hY hsub ↦ ?_⟩
    rcases hweak Y hY with rfl | rfl; · exact le_rfl
    · have hmem : Sum.inr (exThreeClique 1) ∈ exThreeX₂₃ := hsub (by simp [exThreeX₁₂])
      simp only [exThreeX₂₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, or_false] at hmem
      rcases hmem with h | h <;> [exact (h12 h).elim; exact (h13 h).elim]
  · refine ⟨hmem23, fun Y hY hsub ↦ ?_⟩
    rcases hweak Y hY with rfl | rfl
    · have hmem : Sum.inr (exThreeClique 3) ∈ exThreeX₁₂ := hsub (by simp [exThreeX₂₃])
      simp only [exThreeX₁₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, or_false] at hmem
      rcases hmem with h | h <;> [exact (h13 h.symm).elim; exact (h23 h.symm).elim]
    · exact le_rfl

private lemma factorSeries_exThreeGraph_steps :
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 1).isSome ∧
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 2).isSome ∧
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 3).isSome ∧
    factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 4 = none := by
  classical
  let H₁ := (vertexCliqueIncidence exThreeGraph)
  have hmax₁ := exThree_maximalCandidates_one
  have hne₁ : (maximalCandidates (weakFactorCandidates H₁)).Nonempty := by
    rw [hmax₁]; exact ⟨exThreeX₁₂, Finset.mem_insert_self _ _⟩
  have hstep1 : factorSeries weakFactorCandidates H₁ 1 = some ⟨_, H₁⟩ := factorSeries_one
  have hstep2 := factorSeries_succ_succ_of_nonempty hstep1 hne₁
  let H₂ := factorise H₁ (weakFactorCandidates H₁) hne₁
  let d₁ : { X // X ∈ maximalCandidates (weakFactorCandidates H₁) } :=
    ⟨exThreeX₁₂, by rw [hmax₁]; exact Finset.mem_insert_self _ _⟩
  let d₂ : { X // X ∈ maximalCandidates (weakFactorCandidates H₁) } :=
    ⟨exThreeX₂₃, by rw [hmax₁]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have h12 : exThreeClique 1 ≠ exThreeClique 2 := exThreeClique_inj.ne (by decide)
  have h13 : exThreeClique 1 ≠ exThreeClique 3 := exThreeClique_inj.ne (by decide)
  have hd12 : d₁ ≠ d₂ := fun h ↦ by
    have hd : exThreeX₁₂ = exThreeX₂₃ := congrArg Subtype.val h
    have hmem : Sum.inr (exThreeClique 1) ∈ exThreeX₂₃ := by
      rw [← hd]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    simp only [exThreeX₂₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, reduceCtorEq, or_false] at hmem
    rcases hmem with h1 | h1 <;> [exact h12 h1; exact h13 h1]
  have hd_all : ∀ d : { X // X ∈ maximalCandidates (weakFactorCandidates H₁) },
      d = d₁ ∨ d = d₂ := fun ⟨X, hX⟩ ↦ by
    rw [hmax₁, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcom_d : H₂.commonNbrFinset {Sum.inr d₁, Sum.inr d₂} =
      {Sum.inl (Sum.inr (exThreeClique 2)), Sum.inl (Sum.inl 3)} := by
    ext w; rw [H₂.mem_commonNbrFinset]
    cases w with
    | inr d =>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact fun h ↦ factorise_adj_inr_inr (hne := hne₁) d₁ d (h (Sum.inr d₁) (Or.inl rfl))
    | inl v =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, forall_eq_or_imp,
        forall_eq, H₂, factorise_adj_inr_inl]
      cases v with
      | inr c =>
        simp only [d₁, d₂, exThreeX₁₂, exThreeX₂₃, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, Or.inl h⟩⟩
        rcases h1 with rfl | rfl
        · rcases h2 with h2 | h2 <;> [exact absurd h2 h12; exact absurd h2 h13]
        · rfl
      | inl u =>
        simp only [d₁, d₂, exThreeX₁₂, exThreeX₂₃, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, false_or]
        fin_cases u <;> simp
  let X₃ : Finset ((Fin 7 ⊕ { C : Finset (Fin 7) // C ∈ exThreeGraph.maximalCliquesFinset }) ⊕
      { X // X ∈ maximalCandidates (weakFactorCandidates H₁) }) :=
    {Sum.inr d₁, Sum.inr d₂} ∪ {Sum.inl (Sum.inr (exThreeClique 2)), Sum.inl (Sum.inl 3)}
  have hX₃_mem : X₃ ∈ weakFactorCandidates H₂ := by
    rw [mem_weakFactorCandidates_iff (by omega : 2 ≤ 3)]
    refine ⟨{Sum.inr d₁, Sum.inr d₂}, ?_,
      le_of_eq (Finset.card_pair (Sum.inr_injective.ne hd12)).symm, ?_, ?_⟩
    · intro w hw; rw [show (⟨3 - 1, by omega⟩ : Fin 3) = Fin.last 2 from rfl, factorise_part_last]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [hcom_d, Finset.card_pair (fun h ↦ by cases Sum.inl_injective h)]
    · rw [hcom_d]; simp only [X₃, Finset.coe_union]
  have hweak₂ : ∀ X ∈ weakFactorCandidates H₂, X = X₃ := fun X hX ↦ by
    obtain ⟨S, hSsub, hSc, _, hXeq⟩ := (mem_weakFactorCandidates_iff (by omega : 2 ≤ 3)).mp hX
    have hS_sub : S ⊆ {Sum.inr d₁, Sum.inr d₂} := fun w hw ↦ by
      have hwr : w ∈ H₂.part (Fin.last 2) :=
        (show (⟨3 - 1, by omega⟩ : Fin 3) = Fin.last 2 from rfl) ▸ hSsub hw
      rw [factorise_part_last] at hwr; obtain ⟨d, rfl⟩ := hwr
      rcases hd_all d with rfl | rfl <;> simp
    have hS_eq := Finset.eq_of_subset_of_card_le hS_sub
      (by rw [Finset.card_pair (Sum.inr_injective.ne hd12)]; exact hSc)
    apply Finset.coe_injective; rw [hXeq, hS_eq, hcom_d]; simp only [X₃, Finset.coe_union]
  have hmax₂ : maximalCandidates (weakFactorCandidates H₂) = {X₃} := by
    ext X; rw [mem_maximalCandidates_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hX, _⟩ ↦ hweak₂ X hX, fun h ↦ h ▸ ⟨hX₃_mem, fun Y hY _ ↦ (hweak₂ Y hY).le⟩⟩
  have hne₂ : (maximalCandidates (weakFactorCandidates H₂)).Nonempty := by
    rw [hmax₂]; exact Finset.singleton_nonempty X₃
  have hstep3 := factorSeries_succ_succ_of_nonempty hstep2 hne₂
  let H₃ := factorise H₂ (weakFactorCandidates H₂) hne₂
  have hnot_ne₃ : ¬ (maximalCandidates (weakFactorCandidates H₃)).Nonempty := by
    rw [maximalCandidates_nonempty_iff]; rintro ⟨X, hX⟩
    obtain ⟨S, hSsub, hSc, _, _⟩ := (mem_weakFactorCandidates_iff (by omega : 2 ≤ 4)).mp hX
    have hS_sub : S ⊆ {Sum.inr ⟨X₃, by rw [hmax₂]; exact Finset.mem_singleton_self X₃⟩} := by
      intro w hw
      have hwr : w ∈ H₃.part (Fin.last 3) :=
        (show (⟨4 - 1, by omega⟩ : Fin 4) = Fin.last 3 from rfl) ▸ hSsub hw
      rw [factorise_part_last] at hwr; obtain ⟨⟨Y, hY⟩, rfl⟩ := hwr
      rw [hmax₂, Finset.mem_singleton] at hY; subst hY; exact Finset.mem_singleton_self _
    have hle := Finset.card_le_card hS_sub; rw [Finset.card_singleton] at hle; omega
  have hstep4 := factorSeries_succ_succ_of_not_nonempty hstep3 hnot_ne₃
  exact ⟨by rw [show (vertexCliqueIncidence exThreeGraph) = H₁ from rfl, hstep1]; rfl,
    by rw [show (vertexCliqueIncidence exThreeGraph) = H₁ from rfl,
      show (2 : ℕ) = 0 + 2 from rfl, hstep2]; rfl,
    by rw [show (vertexCliqueIncidence exThreeGraph) = H₁ from rfl,
      show (3 : ℕ) = 1 + 2 from rfl, hstep3]; rfl,
    hstep4⟩

/-- Step `1` of the weak-factor series of `exThreeGraph` is defined (`isSome`). -/
theorem factorSeries_weakFactorCandidates_exThreeGraph_one_isSome :
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 1).isSome :=
  factorSeries_exThreeGraph_steps.1

/-- Step `2` of the weak-factor series of `exThreeGraph` is defined (`isSome`). -/
theorem factorSeries_weakFactorCandidates_exThreeGraph_two_isSome :
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 2).isSome :=
  factorSeries_exThreeGraph_steps.2.1

/-- Step `3` of the weak-factor series of `exThreeGraph` is defined (`isSome`). -/
theorem factorSeries_weakFactorCandidates_exThreeGraph_three_isSome :
    (factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 3).isSome :=
  factorSeries_exThreeGraph_steps.2.2.1

/-- Step `4` of the weak-factor series of `exThreeGraph` is `none`. -/
theorem factorSeries_weakFactorCandidates_exThreeGraph_four :
    factorSeries weakFactorCandidates (vertexCliqueIncidence exThreeGraph) 4 = none :=
  factorSeries_exThreeGraph_steps.2.2.2

/-- The weak-factor series of `exThreeGraph` terminates at step `4` (Figure 1).
-/
theorem seriesTerminates_weakFactorCandidates_exThreeGraph :
    SeriesTerminates weakFactorCandidates (vertexCliqueIncidence exThreeGraph) :=
  seriesTerminates_iff.mpr ⟨3, by omega, factorSeries_weakFactorCandidates_exThreeGraph_four⟩

end ExThree

end Papers.arxiv_2103_04451
