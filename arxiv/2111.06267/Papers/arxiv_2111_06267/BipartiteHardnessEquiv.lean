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

public import Papers.arxiv_2111_06267.BipartiteHardness
public import Papers.arxiv_2111_06267.BipartiteHardnessEqs

/-!
# Threshold Validity and Combinatorial Equivalence for Section 5 (Part 3b)

This module proves threshold validity (`mrssToBHSMainRaw_validThresholds`) and bidirectional
decision equivalence (`mrssToBHSMainRaw_mem_iff`) for the main Section 5 reduction
`mrssToBHSMainRaw` from `MRSS` to bipartite `HarmlessSet`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

section MainEquivalence

lemma mrssColSum_eq_sum (vecs : List (List ℕ)) (i : ℕ) :
    mrssColSum vecs i = ∑ s : Fin vecs.length, (vecs.getD s.val []).getD i 0 := by
  rw [mrssColSum_def]
  rw [Fin.sum_univ_eq_sum_range (fun s => (vecs.getD s []).getD i 0) vecs.length]
  induction vecs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, Nat.add_comm]
    simp

private lemma bhs_sum_partition {k0 n M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h12 : ∀ a < 12, P a → False) :
    ((Finset.range (bhsNumVerts k0 n M)).filter P).card ≤
      ((Finset.range k0).filter (fun i => P (bhsIdxU i))).card +
      (∑ s : Fin n, ((Finset.range M).filter (fun j => P (bhsIdxA k0 M s.val j))).card) +
      (∑ s : Fin n, ((Finset.range M).filter (fun j => P (bhsIdxB k0 M s.val j))).card) +
      ((Finset.range n).filter (fun s => P (bhsIdxC k0 M s))).card := by
  let U : Finset ℕ := (Finset.range k0).image bhsIdxU
  let A : Finset ℕ := (Finset.univ : Finset (Fin n)).biUnion fun s =>
    (Finset.range M).image (bhsIdxA k0 M s.val)
  let B : Finset ℕ := (Finset.univ : Finset (Fin n)).biUnion fun s =>
    (Finset.range M).image (bhsIdxB k0 M s.val)
  let C : Finset ℕ := (Finset.range n).image (bhsIdxC k0 M)
  have hsub : (Finset.range (bhsNumVerts k0 n M)).filter P ⊆
      (U.filter P) ∪ (A.filter P) ∪ (B.filter P) ∪ (C.filter P) := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hv_lt, hvP⟩ := hv
    have hge12 : 12 ≤ v := by
      by_contra hlt
      exact h12 v (by omega) hvP
    by_cases hvk : v < 12 + k0
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v - 12, Finset.mem_range.mpr (by omega),
        ?_⟩, hvP⟩
      rw [bhsIdxU_def]; omega
    · have hsub_lt : v - (12 + k0) < n * (2 * M + 1) := by
        rw [bhsNumVerts_def] at hv_lt; omega
      let s := (v - (12 + k0)) / (2 * M + 1)
      let rem := (v - (12 + k0)) % (2 * M + 1)
      have hdiv : v - (12 + k0) = s * (2 * M + 1) + rem :=
        (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
      have hs_lt : s < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub_lt)
      have hrem_lt : rem < 2 * M + 1 := Nat.mod_lt _ (by omega)
      by_cases hrm : rem < M
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨⟨s, hs_lt⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨rem, Finset.mem_range.mpr hrm, ?_⟩⟩, hvP⟩
        simp only [bhsIdxA_def]; omega
      · by_cases hr2m : rem < 2 * M
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_biUnion.mpr ⟨⟨s, hs_lt⟩, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨rem - M, Finset.mem_range.mpr (by omega), ?_⟩⟩, hvP⟩
          simp only [bhsIdxB_def]; omega
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, ?_⟩, hvP⟩
          rw [bhsIdxC_def]; omega
  have hU : (U.filter P).card ≤ ((Finset.range k0).filter fun i => P (bhsIdxU i)).card := by
    rw [Finset.filter_image]; exact Finset.card_image_le
  have hA : (A.filter P).card ≤
      ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card := by
    calc (A.filter P).card
        ≤ ∑ s : Fin n, (((Finset.range M).image (bhsIdxA k0 M s.val)).filter P).card := by
          rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
      _ = ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.filter_image]
          exact Finset.card_image_of_injective _ fun j₁ j₂ heq => by
            simp only [bhsIdxA_def] at heq; omega
  have hB : (B.filter P).card ≤
      ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxB k0 M s.val j)).card := by
    calc (B.filter P).card
        ≤ ∑ s : Fin n, (((Finset.range M).image (bhsIdxB k0 M s.val)).filter P).card := by
          rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
      _ = ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxB k0 M s.val j)).card := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.filter_image]
          exact Finset.card_image_of_injective _ fun j₁ j₂ heq => by
            simp only [bhsIdxB_def] at heq; omega
  have hC : (C.filter P).card ≤ ((Finset.range n).filter fun s => P (bhsIdxC k0 M s)).card := by
    rw [Finset.filter_image]; exact Finset.card_image_le
  calc ((Finset.range (bhsNumVerts k0 n M)).filter P).card
      ≤ ((U.filter P) ∪ (A.filter P) ∪ (B.filter P) ∪ (C.filter P)).card :=
        Finset.card_le_card hsub
    _ ≤ ((U.filter P) ∪ (A.filter P) ∪ (B.filter P)).card + (C.filter P).card :=
        Finset.card_union_le _ _
    _ ≤ ((U.filter P) ∪ (A.filter P)).card + (B.filter P).card + (C.filter P).card := by
        have := Finset.card_union_le ((U.filter P) ∪ (A.filter P)) (B.filter P); omega
    _ ≤ (U.filter P).card + (A.filter P).card + (B.filter P).card + (C.filter P).card := by
        have := Finset.card_union_le (U.filter P) (A.filter P); omega
    _ ≤ ((Finset.range k0).filter fun i => P (bhsIdxU i)).card +
          (∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card) +
          (∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxB k0 M s.val j)).card) +
          ((Finset.range n).filter fun s => P (bhsIdxC k0 M s)).card := by
        omega

private lemma mrssToBHSMainRaw_vertex_mem {k0 k'' M v : ℕ} {vecs : List (List ℕ)}
    {target : List ℕ} (hv : v < bhsNumVerts k0 vecs.length M) :
    v ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices := by
  simpa [mrssToBHSMainRaw_def, List.mem_range] using hv

private lemma bhs_deg_U {k0 k'' M i : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hi : i < k0) (hbound : ∀ s < vecs.length, ∀ i' < k0, (vecs.getD s []).getD i' 0 ≤ M)
    (u : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices})
    (hu : u.val = bhsIdxU i) :
    let _ := Classical.decRel (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.degree u = mrssColSum vecs i := by
  intro _
  let x := mrssToBHSMainRaw k0 k'' M vecs target
  let G := x.toSimpleGraph
  let T := Σ s : Fin vecs.length, Fin ((vecs.getD s.val []).getD i 0)
  let emb : T → {w // w ∈ x.graph.vertices} := fun ⟨s, j⟩ =>
    have hjM : j.val < M := lt_of_lt_of_le j.isLt (hbound s.val s.isLt i hi)
    ⟨bhsIdxA k0 M s.val j.val, mrssToBHSMainRaw_vertex_mem (bhsIdxA_lt s.isLt hjM)⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h
    have h1 := lt_of_lt_of_le j₁.isLt (hbound s₁.val s₁.isLt i hi)
    have h2 := lt_of_lt_of_le j₂.isLt (hbound s₂.val s₂.isLt i hi)
    obtain ⟨hs, hj⟩ := bhsIdxA_inj h1 h2 (congrArg Subtype.val h)
    cases s₁; cases s₂; simp only at hs; subst hs
    congr 1; exact Fin.ext hj
  have hnf : G.neighborFinset u = Finset.univ.image emb := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [bhsAdj_U hi hbound hu]
    constructor
    · rintro ⟨s, hs, j, hj, hv⟩
      exact ⟨⟨⟨s, hs⟩, ⟨j, hj⟩⟩, Subtype.ext hv.symm⟩
    · rintro ⟨⟨⟨s, hs⟩, ⟨j, hj⟩⟩, rfl⟩
      exact ⟨s, hs, j, hj, rfl⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_image_of_injective _ hemb_inj,
    Finset.card_univ, Fintype.card_sigma, mrssColSum_eq_sum]
  simp

private lemma bhs_deg_A {k0 k'' M s j : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hs : s < vecs.length) (hj : j < M)
    (hbound : ∀ s' < vecs.length, ∀ i' < k0, (vecs.getD s' []).getD i' 0 ≤ M)
    (u : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices})
    (hu : u.val = bhsIdxA k0 M s j) :
    let _ := Classical.decRel (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.degree u =
      2 + ((List.range k0).filter fun i => decide (j < (vecs.getD s []).getD i 0)).length := by
  intro _
  let x := mrssToBHSMainRaw k0 k'' M vecs target
  let G := x.toSimpleGraph
  let P : ℕ → Prop := fun i => j < (vecs.getD s []).getD i 0
  let T := Fin 2 ⊕ {i : Fin k0 // P i.val}
  have hn0 : 0 < bhsNumVerts k0 vecs.length M := by rw [bhsNumVerts_def]; omega
  let emb : T → {w // w ∈ x.graph.vertices}
    | .inl ⟨0, _⟩ => ⟨0, mrssToBHSMainRaw_vertex_mem hn0⟩
    | .inl ⟨1, _⟩ => ⟨bhsIdxB k0 M s j, mrssToBHSMainRaw_vertex_mem (bhsIdxB_lt hs hj)⟩
    | .inr ⟨i, _⟩ => ⟨bhsIdxU i.val, mrssToBHSMainRaw_vertex_mem (bhsIdxU_lt i.isLt)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hval : (emb a).val = (emb b).val := congrArg Subtype.val hab
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · interval_cases a <;> interval_cases b
      · rfl
      · dsimp only [emb] at hval; simp only [bhsIdxB_def] at hval; omega
      · dsimp only [emb] at hval; simp only [bhsIdxB_def] at hval; omega
      · rfl
    · interval_cases a <;> dsimp only [emb] at hval
      · rw [bhsIdxU_def] at hval; omega
      · simp only [bhsIdxB_def, bhsIdxU_def] at hval; omega
    · interval_cases b <;> dsimp only [emb] at hval
      · rw [bhsIdxU_def] at hval; omega
      · simp only [bhsIdxB_def, bhsIdxU_def] at hval; omega
    · rcases a with ⟨a, haP⟩; rcases b with ⟨b, hbP⟩
      dsimp only [emb] at hval; simp only [bhsIdxU_def] at hval
      have : a = b := by omega
      subst this; rfl
  have hnf : G.neighborFinset u = Finset.univ.image emb := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [bhsAdj_A hs hj hbound hu]
    constructor
    · rintro (hv | hv | ⟨i, hi, hji, hv⟩)
      · exact ⟨.inl ⟨0, by decide⟩, Subtype.ext hv.symm⟩
      · exact ⟨.inl ⟨1, by decide⟩, Subtype.ext hv.symm⟩
      · exact ⟨.inr ⟨⟨i, hi⟩, hji⟩, Subtype.ext hv.symm⟩
    · rintro ⟨x, heq⟩
      have hv' := congrArg Subtype.val heq
      rcases x with ⟨a, ha⟩ | ⟨⟨i, hi⟩, hji⟩
      · dsimp only [emb] at hv'
        rw [← hv']
        interval_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · dsimp only [emb] at hv'
        rw [← hv']
        exact Or.inr (Or.inr ⟨i, hi, hji, rfl⟩)
  have hfilt_card : Fintype.card {i : Fin k0 // P i.val} =
      ((List.range k0).filter fun i => decide (j < (vecs.getD s []).getD i 0)).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    symm
    refine Finset.card_bij (fun i hi => ⟨⟨i, by
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; exact hi.1⟩, by
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg (fun z => z.1.1) h
    · rintro ⟨⟨i, hi⟩, hiP⟩ _
      refine ⟨i, ?_, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hi, hiP⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_image_of_injective _ hemb_inj,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, hfilt_card]

theorem mrssToBHSMainRaw_validThresholds {k0 k'' M : ℕ} {vecs : List (List ℕ)}
    {target : List ℕ} (hk0 : 1 ≤ k0) (_hn : 1 ≤ vecs.length) (hk'' : k'' ≤ vecs.length)
    (hM : 1 ≤ M) (hbound : ∀ s < vecs.length, ∀ i < k0, (vecs.getD s []).getD i 0 ≤ M)
    (htg_pos : ∀ i < k0, 1 ≤ target.getD i 0)
    (htg_le : ∀ i < k0, target.getD i 0 ≤ mrssColSum vecs i) :
    (mrssToBHSMainRaw k0 k'' M vecs target).ValidThresholds := by
  intro v
  rcases v with ⟨vv, hvv⟩
  have hv_lt : vv < bhsNumVerts k0 vecs.length M := by
    simpa [mrssToBHSMainRaw_def, List.mem_range] using hvv
  have ht_eq : (mrssToBHSMainRaw k0 k'' M vecs target).thresholdOf ⟨vv, hvv⟩ =
      (bhsThresholds k0 k'' M vecs target).getD vv 0 :=
    mrssToBHSMainRaw_thresholdOf ⟨vv, hvv⟩
  rw [ht_eq, bhsThresholds_getD_lt hv_lt]
  let G := (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph
  let _ := Classical.decRel G.Adj
  by_cases hv12 : vv < 12
  · simp only [hv12, ↓reduceIte]
    have hcyc : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 ∨ vv = 5 ∨
        vv = 6 ∨ vv = 7 ∨ vv = 8 ∨ vv = 9 ∨ vv = 10 ∨ vv = 11 := by omega
    rcases hcyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨Nat.succ_pos _, ?_⟩
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      let T := Fin 2 ⊕ (Fin vecs.length × Fin M)
      let emb : T → {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
        | .inl ⟨0, _⟩ => ⟨1, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inl ⟨1, _⟩ => ⟨3, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inr ⟨s, j⟩ => ⟨bhsIdxA k0 M s.val j.val,
            mrssToBHSMainRaw_vertex_mem (bhsIdxA_lt s.isLt j.isLt)⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have hval := congrArg Subtype.val hab
        rcases a with ⟨a, ha⟩ | ⟨s₁, j₁⟩ <;> rcases b with ⟨b, hb⟩ | ⟨s₂, j₂⟩
        · interval_cases a <;> interval_cases b <;> simp_all [emb]
        · interval_cases a <;> dsimp only [emb] at hval <;> rw [bhsIdxA_def] at hval <;> omega
        · interval_cases b <;> dsimp only [emb] at hval <;> rw [bhsIdxA_def] at hval <;> omega
        · obtain ⟨hs, hj⟩ := bhsIdxA_inj j₁.isLt j₂.isLt hval
          cases s₁; cases s₂; cases j₁; cases j₂
          simp only at hs hj; subst hs; subst hj; rfl
      have hadj : ∀ x : T, G.Adj ⟨0, hvv⟩ (emb x) := by
        intro x
        rw [bhsAdj_zero (vecs := vecs) (target := target) rfl]
        rcases x with ⟨a, ha⟩ | ⟨s, j⟩
        · interval_cases a <;> simp [emb]
        · exact Or.inr (Or.inr ⟨s.val, s.isLt, j.val, j.isLt, rfl⟩)
      have hle_deg : Fintype.card T ≤ G.degree ⟨0, hvv⟩ := by
        rw [← card_neighborFinset_eq_degree]
        calc Fintype.card T = (Finset.univ.image emb).card :=
              (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ (G.neighborFinset ⟨0, hvv⟩).card := Finset.card_le_card (by
              intro w hw
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
              rw [mem_neighborFinset]; exact hadj x)
      have hcardT : Fintype.card T = 2 + vecs.length * M := by
        simp [T, Fintype.card_sum, Fintype.card_prod]
      have hmul : (vecs.length - k'') * M ≤ vecs.length * M :=
        Nat.mul_le_mul_right M (Nat.sub_le _ _)
      dsimp only [G] at hle_deg
      omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨1, hvv⟩ (Or.inl rfl)
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨2, hvv⟩ (Or.inr (Or.inl rfl))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨3, hvv⟩ (Or.inr (Or.inr (Or.inl rfl)))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · refine ⟨Nat.succ_pos _, ?_⟩
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      let T := Fin 2 ⊕ (Fin vecs.length × Fin M)
      let emb : T → {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
        | .inl ⟨0, _⟩ => ⟨5, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inl ⟨1, _⟩ => ⟨7, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inr ⟨s, j⟩ => ⟨bhsIdxB k0 M s.val j.val,
            mrssToBHSMainRaw_vertex_mem (bhsIdxB_lt s.isLt j.isLt)⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have hval := congrArg Subtype.val hab
        rcases a with ⟨a, ha⟩ | ⟨s₁, j₁⟩ <;> rcases b with ⟨b, hb⟩ | ⟨s₂, j₂⟩
        · interval_cases a <;> interval_cases b <;> simp_all [emb]
        · interval_cases a <;> dsimp only [emb] at hval <;> rw [bhsIdxB_def] at hval <;> omega
        · interval_cases b <;> dsimp only [emb] at hval <;> rw [bhsIdxB_def] at hval <;> omega
        · obtain ⟨hs, hj⟩ := bhsIdxB_inj j₁.isLt j₂.isLt hval
          cases s₁; cases s₂; cases j₁; cases j₂
          simp only at hs hj; subst hs; subst hj; rfl
      have hadj : ∀ x : T, G.Adj ⟨4, hvv⟩ (emb x) := by
        intro x
        rw [bhsAdj_four (vecs := vecs) (target := target) rfl]
        rcases x with ⟨a, ha⟩ | ⟨s, j⟩
        · interval_cases a <;> simp [emb]
        · exact Or.inr (Or.inr ⟨s.val, s.isLt, j.val, j.isLt, rfl⟩)
      have hle_deg : Fintype.card T ≤ G.degree ⟨4, hvv⟩ := by
        rw [← card_neighborFinset_eq_degree]
        calc Fintype.card T = (Finset.univ.image emb).card :=
              (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ (G.neighborFinset ⟨4, hvv⟩).card := Finset.card_le_card (by
              intro w hw
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
              rw [mem_neighborFinset]; exact hadj x)
      have hcardT : Fintype.card T = 2 + vecs.length * M := by
        simp [T, Fintype.card_sum, Fintype.card_prod]
      dsimp only [G] at hle_deg
      omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨5, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨6, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨7, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · refine ⟨Nat.succ_pos _, ?_⟩
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      let T := Fin 2 ⊕ Fin vecs.length
      let emb : T → {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
        | .inl ⟨0, _⟩ => ⟨9, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inl ⟨1, _⟩ => ⟨11, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
        | .inr s => ⟨bhsIdxC k0 M s.val, mrssToBHSMainRaw_vertex_mem (bhsIdxC_lt s.isLt)⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have hval := congrArg Subtype.val hab
        rcases a with ⟨a, ha⟩ | s₁ <;> rcases b with ⟨b, hb⟩ | s₂
        · interval_cases a <;> interval_cases b <;> simp_all [emb]
        · interval_cases a <;> dsimp only [emb] at hval <;> rw [bhsIdxC_def] at hval <;> omega
        · interval_cases b <;> dsimp only [emb] at hval <;> rw [bhsIdxC_def] at hval <;> omega
        · exact congrArg Sum.inr (Fin.ext (bhsIdxC_inj hval))
      have hadj : ∀ x : T, G.Adj ⟨8, hvv⟩ (emb x) := by
        intro x
        rw [bhsAdj_eight (vecs := vecs) (target := target) rfl]
        rcases x with ⟨a, ha⟩ | s
        · interval_cases a <;> simp [emb]
        · exact Or.inr (Or.inr ⟨s.val, s.isLt, rfl⟩)
      have hle_deg : Fintype.card T ≤ G.degree ⟨8, hvv⟩ := by
        rw [← card_neighborFinset_eq_degree]
        calc Fintype.card T = (Finset.univ.image emb).card :=
              (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ (G.neighborFinset ⟨8, hvv⟩).card := Finset.card_le_card (by
              intro w hw
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
              rw [mem_neighborFinset]; exact hadj x)
      have hcardT : Fintype.card T = 2 + vecs.length := by simp [T, Fintype.card_sum]
      dsimp only [G] at hle_deg
      omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨9, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨10, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
    · have hd := bhsAdj_cycLeaf (k0 := k0) (k'' := k'') (M := M) (vecs := vecs) (target := target)
        ⟨11, hvv⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hd]; omega
  · simp only [hv12, ↓reduceIte]
    by_cases hvk : vv < 12 + k0
    · simp only [hvk, ↓reduceIte]
      have hi : vv - 12 < k0 := by omega
      have hu : (⟨vv, hvv⟩ : {w // w ∈ _}).val = bhsIdxU (vv - 12) := by
        change vv = bhsIdxU (vv - 12); rw [bhsIdxU_def]; omega
      have hd := bhs_deg_U (k'' := k'') (target := target) hi hbound ⟨vv, hvv⟩ hu
      have hpos := htg_pos (vv - 12) hi
      have hle := htg_le (vv - 12) hi
      rw [hd]
      omega
    · simp only [hvk, ↓reduceIte]
      have hsub_lt : vv - (12 + k0) < vecs.length * (2 * M + 1) := by
        rw [bhsNumVerts_def] at hv_lt; omega
      let s := (vv - (12 + k0)) / (2 * M + 1)
      let rem := (vv - (12 + k0)) % (2 * M + 1)
      have hdiv : vv - (12 + k0) = s * (2 * M + 1) + rem :=
        (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
      have hs_lt : s < vecs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub_lt)
      have hrem_lt : rem < 2 * M + 1 := Nat.mod_lt _ (by omega)
      by_cases hrm : rem < M
      · have hrm' : (vv - (12 + k0)) % (2 * M + 1) < M := hrm
        simp only [hrm', ↓reduceIte]
        have hu : (⟨vv, hvv⟩ : {w // w ∈ _}).val = bhsIdxA k0 M s rem := by
          change vv = bhsIdxA k0 M s rem; simp only [bhsIdxA_def]; omega
        have hd := bhs_deg_A (k'' := k'') (target := target) hs_lt hrm hbound ⟨vv, hvv⟩ hu
        rw [hd]
        exact ⟨by omega, le_rfl⟩
      · have hrm' : ¬ (vv - (12 + k0)) % (2 * M + 1) < M := hrm
        simp only [hrm', ↓reduceIte]
        by_cases hr2m : rem < 2 * M
        · have hr2m' : (vv - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
          simp only [hr2m', ↓reduceIte]
          let j := rem - M
          have hj_lt : j < M := by omega
          have hu : (⟨vv, hvv⟩ : {w // w ∈ _}).val = bhsIdxB k0 M s j := by
            change vv = bhsIdxB k0 M s j
            simp only [bhsIdxB_def]; dsimp only [j]; omega
          let T := Fin 3
          let emb : T → {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
            | ⟨0, _⟩ => ⟨4, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
            | ⟨1, _⟩ => ⟨bhsIdxA k0 M s j,
                mrssToBHSMainRaw_vertex_mem (bhsIdxA_lt hs_lt hj_lt)⟩
            | ⟨2, _⟩ => ⟨bhsIdxC k0 M s, mrssToBHSMainRaw_vertex_mem (bhsIdxC_lt hs_lt)⟩
          have hemb_inj : Function.Injective emb := by
            intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            have hval := congrArg Subtype.val hab
            interval_cases a <;> interval_cases b <;> dsimp only [emb] at hval
            · rfl
            · simp only [bhsIdxA_def] at hval; omega
            · simp only [bhsIdxC_def] at hval; omega
            · simp only [bhsIdxA_def] at hval; omega
            · rfl
            · exact absurd hval (bhsIdx_disjoint hj_lt hj_lt).2.1
            · simp only [bhsIdxC_def] at hval; omega
            · exact absurd hval.symm (bhsIdx_disjoint hj_lt hj_lt).2.1
            · rfl
          have hadj : ∀ x : T, G.Adj ⟨vv, hvv⟩ (emb x) := by
            intro ⟨a, ha⟩
            rw [bhsAdj_B hs_lt hj_lt hbound hu]
            interval_cases a <;> simp [emb]
          have hle_deg : Fintype.card T ≤ G.degree ⟨vv, hvv⟩ := by
            rw [← card_neighborFinset_eq_degree]
            calc Fintype.card T = (Finset.univ.image emb).card :=
                  (Finset.card_image_of_injective _ hemb_inj).symm
              _ ≤ (G.neighborFinset ⟨vv, hvv⟩).card := Finset.card_le_card (by
                  intro w hw
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
                  rw [mem_neighborFinset]; exact hadj x)
          have hcardT : Fintype.card T = 3 := Fintype.card_fin 3
          dsimp only [G] at hle_deg
          omega
        · have hr2m' : ¬ (vv - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
          simp only [hr2m', ↓reduceIte]
          have hu : (⟨vv, hvv⟩ : {w // w ∈ _}).val = bhsIdxC k0 M s := by
            change vv = bhsIdxC k0 M s
            have hrem2 : rem = 2 * M := by omega
            simp only [bhsIdxC_def]; omega
          let T := Unit ⊕ Fin M
          let emb : T → {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
            | .inl () => ⟨8, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩
            | .inr j => ⟨bhsIdxB k0 M s j.val,
                mrssToBHSMainRaw_vertex_mem (bhsIdxB_lt hs_lt j.isLt)⟩
          have hemb_inj : Function.Injective emb := by
            intro a b hab
            have hval := congrArg Subtype.val hab
            rcases a with ⟨⟩ | j₁ <;> rcases b with ⟨⟩ | j₂
            · rfl
            · dsimp only [emb] at hval; simp only [bhsIdxB_def] at hval; omega
            · dsimp only [emb] at hval; simp only [bhsIdxB_def] at hval; omega
            · obtain ⟨_, hj⟩ := bhsIdxB_inj j₁.isLt j₂.isLt hval
              exact congrArg Sum.inr (Fin.ext hj)
          have hadj : ∀ x : T, G.Adj ⟨vv, hvv⟩ (emb x) := by
            intro x
            rw [bhsAdj_C hs_lt hM hbound hu]
            rcases x with ⟨⟩ | j
            · exact Or.inl rfl
            · exact Or.inr ⟨j.val, j.isLt, rfl⟩
          have hle_deg : Fintype.card T ≤ G.degree ⟨vv, hvv⟩ := by
            rw [← card_neighborFinset_eq_degree]
            calc Fintype.card T = (Finset.univ.image emb).card :=
                  (Finset.card_image_of_injective _ hemb_inj).symm
              _ ≤ (G.neighborFinset ⟨vv, hvv⟩).card := Finset.card_le_card (by
                  intro w hw
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
                  rw [mem_neighborFinset]; exact hadj x)
          have hcardT : Fintype.card T = M + 1 := by simp [T, Fintype.card_sum]; omega
          dsimp only [G] at hle_deg
          omega

private lemma bhs_div_mod_A {k0 M s j : ℕ} (hj : j < M) :
    (bhsIdxA k0 M s j - (12 + k0)) / (2 * M + 1) = s ∧
    (bhsIdxA k0 M s j - (12 + k0)) % (2 * M + 1) = j := by
  simp only [bhsIdxA_def]
  have heq : 12 + k0 + s * (2 * M + 1) + j - (12 + k0) = j + s * (2 * M + 1) := by omega
  rw [heq, Nat.add_mul_div_right _ _ (show 0 < 2 * M + 1 by omega),
    Nat.div_eq_of_lt (by omega : j < 2 * M + 1), Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : j < 2 * M + 1)]
  exact ⟨rfl, rfl⟩

private lemma bhs_div_mod_B {k0 M s j : ℕ} (hj : j < M) :
    (bhsIdxB k0 M s j - (12 + k0)) / (2 * M + 1) = s ∧
    (bhsIdxB k0 M s j - (12 + k0)) % (2 * M + 1) = M + j := by
  simp only [bhsIdxB_def]
  have heq : 12 + k0 + s * (2 * M + 1) + M + j - (12 + k0) =
      (M + j) + s * (2 * M + 1) := by omega
  rw [heq, Nat.add_mul_div_right _ _ (show 0 < 2 * M + 1 by omega),
    Nat.div_eq_of_lt (by omega : M + j < 2 * M + 1), Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : M + j < 2 * M + 1)]
  exact ⟨rfl, rfl⟩

private lemma bhs_div_mod_C {k0 M s : ℕ} :
    (bhsIdxC k0 M s - (12 + k0)) / (2 * M + 1) = s ∧
    (bhsIdxC k0 M s - (12 + k0)) % (2 * M + 1) = 2 * M := by
  simp only [bhsIdxC_def]
  have heq : 12 + k0 + s * (2 * M + 1) + 2 * M - (12 + k0) =
      2 * M + s * (2 * M + 1) := by omega
  rw [heq, Nat.add_mul_div_right _ _ (show 0 < 2 * M + 1 by omega),
    Nat.div_eq_of_lt (by omega : 2 * M < 2 * M + 1), Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 * M < 2 * M + 1)]
  exact ⟨rfl, rfl⟩

private lemma bhsAdj_cycLeaf_lt12 {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    {u w : {v // v ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨
      u.val = 9 ∨ u.val = 10 ∨ u.val = 11)
    (hadj : (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u w) :
    w.val < 12 := by
  rw [mrssToBHSMainRaw_adj_symm] at hadj
  obtain ⟨_, hed | hed⟩ := hadj <;> rw [mem_bhsEdges_iff] at hed
  · rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨_, _, h1, _⟩ | ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨_, _, _, _, _, _, h1, _⟩ <;>
    first
    | omega
    | (simp only [bhsIdxA_def, bhsIdxB_def, bhsIdxU_def] at h1;
       rcases hu with h | h | h | h | h | h | h | h | h <;> omega)
  · rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
      ⟨_, _, _, _, _, _, _, h2⟩ <;>
    first
    | omega
    | (simp only [bhsIdxA_def, bhsIdxB_def, bhsIdxC_def] at h2;
       rcases hu with h | h | h | h | h | h | h | h | h <;> omega)

private lemma sum_eq_card_mul_iff {α : Type*} (S : Finset α) (f : α → ℕ) (M : ℕ)
    (hle : ∀ s ∈ S, f s ≤ M) (hsum : ∑ s ∈ S, f s = S.card * M) :
    ∀ s ∈ S, f s = M := by
  classical
  intro s hs
  by_contra hne
  have hlt : f s < M := lt_of_le_of_ne (hle s hs) hne
  have h1 : ∑ x ∈ S, f x = f s + ∑ x ∈ S.erase s, f x :=
    (Finset.add_sum_erase S f hs).symm
  have h2 : ∑ x ∈ S.erase s, f x ≤ (S.erase s).card * M := by
    calc ∑ x ∈ S.erase s, f x ≤ ∑ _x ∈ S.erase s, M :=
          Finset.sum_le_sum fun x hx => hle x (Finset.mem_of_mem_erase hx)
      _ = (S.erase s).card * M := Finset.sum_const M
  have h3 : (S.erase s).card + 1 = S.card := Finset.card_erase_add_one hs
  have h4 : (S.erase s).card * M + M = S.card * M := by
    rw [← h3, Nat.add_mul, Nat.one_mul]
  omega

/-- Bidirectional correctness of `mrssToBHSMainRaw` (`main.tex:1435–1458`). -/
theorem mrssToBHSMainRaw_mem_iff {x : MRSSInstance} {k'' M : ℕ}
    (hk0 : 1 ≤ x.target.length) (hn : 1 ≤ x.vecs.length)
    (hk''_eq : k'' = min x.k' x.vecs.length)
    (hM : 1 ≤ M) (hbound : ∀ s < x.vecs.length, ∀ i < x.target.length,
      (x.vecs.getD s []).getD i 0 ≤ M)
    (hunif : ∀ s ∈ x.vecs, s.length = x.target.length)
    (htg_pos : ∀ i < x.target.length, 1 ≤ x.target.getD i 0)
    (htg_le : ∀ i < x.target.length, x.target.getD i 0 ≤ mrssColSum x.vecs i) :
    x ∈ MRSS ↔
      mrssToBHSMainRaw x.target.length k'' M x.vecs x.target ∈ HarmlessSet := by
  classical
  let k0 := x.target.length
  let n := x.vecs.length
  let y := mrssToBHSMainRaw k0 k'' M x.vecs x.target
  let G := y.toSimpleGraph
  let V := {w : ℕ // w ∈ y.graph.vertices}
  have hk''_le : k'' ≤ n := by rw [hk''_eq]; exact min_le_right _ _
  have hvalid : y.ValidThresholds :=
    mrssToBHSMainRaw_validThresholds hk0 hn hk''_le hM hbound htg_pos htg_le
  have hmem_v : ∀ w, w < bhsNumVerts k0 n M ↔ w ∈ y.graph.vertices := fun w => by
    dsimp only [y, n]; simp [mrssToBHSMainRaw_def, List.mem_range]
  let _ := Classical.decRel G.Adj
  constructor
  · rintro ⟨_, I₀, hI₀_card, hI₀_cov⟩
    have hI₀_le_k'' : I₀.card ≤ k'' := by
      have hcard_n : I₀.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ I₀
      rw [hk''_eq]
      exact le_min hI₀_card hcard_n
    have hdiff_le : k'' - I₀.card ≤ (Finset.univ \ I₀).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hdiff_le
    let I : Finset (Fin n) := I₀ ∪ J
    have hdisj : Disjoint I₀ J :=
      Finset.disjoint_left.mpr fun a ha hJa => (Finset.mem_sdiff.mp (hJ_sub hJa)).2 ha
    have hI_card : I.card = k'' := by
      rw [Finset.card_union_of_disjoint hdisj, hJ_card]; omega
    have hI_cov : ∀ c < k0, x.target.getD c 0 ≤ ∑ s ∈ I, (x.vecs.getD s.val []).getD c 0 :=
      fun c hc => (hI₀_cov c hc).trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    let hinH : ℕ → Bool := fun v =>
      if v < 12 then false
      else if v < 12 + k0 then true
      else
        let s := (v - (12 + k0)) / (2 * M + 1)
        let rem := (v - (12 + k0)) % (2 * M + 1)
        if rem < M then decide (∀ hs : s < n, ⟨s, hs⟩ ∉ I)
        else if rem < 2 * M then true
        else decide (∃ hs : s < n, ⟨s, hs⟩ ∈ I)
    have hinH_12 : ∀ v, v < 12 → hinH v = false := fun v hv => by simp [hinH, hv]
    have hinH_U : ∀ i, i < k0 → hinH (bhsIdxU i) = true := fun i hi => by
      dsimp only [hinH]; rw [bhsIdxU_def]
      have h1 : ¬ 12 + i < 12 := by omega
      have h2 : 12 + i < 12 + k0 := by omega
      simp only [h1, h2, ↓reduceIte]
    have hinH_A : ∀ {s j} (hs : s < n), j < M →
        (hinH (bhsIdxA k0 M s j) = true ↔ (⟨s, hs⟩ : Fin n) ∉ I) := by
      intro s j hs hj
      obtain ⟨hdiv, hmod⟩ := bhs_div_mod_A (k0 := k0) (s := s) hj
      have h1 : ¬ bhsIdxA k0 M s j < 12 := by simp only [bhsIdxA_def]; omega
      have h2 : ¬ bhsIdxA k0 M s j < 12 + k0 := by simp only [bhsIdxA_def]; omega
      dsimp only [hinH]
      simp only [h1, h2, ↓reduceIte]
      rw [hdiv, hmod]
      simp only [hj, ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun h => h hs, fun h _ => h⟩
    have hinH_B : ∀ {s j}, j < M → hinH (bhsIdxB k0 M s j) = true := by
      intro s j hj
      obtain ⟨hdiv, hmod⟩ := bhs_div_mod_B (k0 := k0) (s := s) hj
      have h1 : ¬ bhsIdxB k0 M s j < 12 := by simp only [bhsIdxB_def]; omega
      have h2 : ¬ bhsIdxB k0 M s j < 12 + k0 := by simp only [bhsIdxB_def]; omega
      dsimp only [hinH]
      simp only [h1, h2, ↓reduceIte]
      rw [hdiv, hmod]
      have h1' : ¬ M + j < M := by omega
      have h2' : M + j < 2 * M := by omega
      simp only [h1', h2', ↓reduceIte]
    have hinH_C : ∀ {s} (hs : s < n),
        (hinH (bhsIdxC k0 M s) = true ↔ (⟨s, hs⟩ : Fin n) ∈ I) := by
      intro s hs
      obtain ⟨hdiv, hmod⟩ := bhs_div_mod_C (k0 := k0) (M := M) (s := s)
      have h1 : ¬ bhsIdxC k0 M s < 12 := by simp only [bhsIdxC_def]; omega
      have h2 : ¬ bhsIdxC k0 M s < 12 + k0 := by simp only [bhsIdxC_def]; omega
      dsimp only [hinH]
      simp only [h1, h2, ↓reduceIte]
      rw [hdiv, hmod]
      have h1' : ¬ 2 * M < M := by omega
      have h2' : ¬ 2 * M < 2 * M := by omega
      simp only [h1', h2', ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
    let H : Finset V := Finset.univ.filter fun v => hinH v.val
    have hcyc_empty : ∀ vv, ∀ hvv : vv ∈ y.graph.vertices,
        (vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 5 ∨ vv = 6 ∨ vv = 7 ∨
          vv = 9 ∨ vv = 10 ∨ vv = 11) →
        (H.filter (G.Adj ⟨vv, hvv⟩)).card = 0 := by
      intro vv hvv hcase
      have hemp : H.filter (G.Adj ⟨vv, hvv⟩) = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
        rw [Finset.mem_filter] at hw
        have hw12 := bhsAdj_cycLeaf_lt12 (k0 := k0) (k'' := k'') (M := M) hcase hw.2
        have hwH := (Finset.mem_filter.mp hw.1).2
        rw [hinH_12 w.val hw12] at hwH
        exact Bool.false_ne_true hwH
      rw [hemp, Finset.card_empty]
    refine ⟨hvalid, H, ?_, ?_⟩
    · intro ⟨vv, hvv⟩
      have hv_lt : vv < bhsNumVerts k0 n M := (hmem_v vv).mpr hvv
      rw [mrssToBHSMainRaw_thresholdOf ⟨vv, hvv⟩, bhsThresholds_getD_lt hv_lt,
        degIn_eq_card_filter]
      by_cases hv12 : vv < 12
      · simp only [hv12, ↓reduceIte]
        have hcyc : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 ∨ vv = 5 ∨
            vv = 6 ∨ vv = 7 ∨ vv = 8 ∨ vv = 9 ∨ vv = 10 ∨ vv = 11 := by omega
        rcases hcyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          let S_A : Finset (ℕ × ℕ) :=
            ((Finset.univ \ I).image fun s : Fin n => s.val) ×ˢ Finset.range M
          let g : V → ℕ × ℕ :=
            fun w => ((w.val - (12 + k0)) / (2 * M + 1), (w.val - (12 + k0)) % (2 * M + 1))
          have hcard_le : (H.filter (G.Adj ⟨0, hvv⟩)).card ≤ S_A.card := by
            refine Finset.card_le_card_of_injOn g ?_ ?_
            · intro w hw
              rw [Finset.mem_coe, Finset.mem_filter] at hw
              obtain ⟨hwH, hadj⟩ := hw
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
              rw [bhsAdj_zero (vecs := x.vecs) (target := x.target) rfl] at hadj
              rcases hadj with h1 | h3 | ⟨s, hs, j, hj, hw_eq⟩
              · rw [h1, hinH_12 1 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · rw [h3, hinH_12 3 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · have hnotI : (⟨s, hs⟩ : Fin n) ∉ I :=
                  (hinH_A hs hj).mp (by rw [← hw_eq]; exact hwH)
                obtain ⟨hd, hm⟩ := bhs_div_mod_A (k0 := k0) (s := s) hj
                simp only [S_A, g, Finset.mem_coe, Finset.mem_product, Finset.mem_image,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_range, hw_eq, hd, hm]
                exact ⟨⟨⟨s, hs⟩, hnotI, rfl⟩, hj⟩
            · intro w₁ hw₁ w₂ hw₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
              have h1 := (bhsAdj_zero (vecs := x.vecs) (target := x.target) rfl).mp hw₁.2
              have h2 := (bhsAdj_zero (vecs := x.vecs) (target := x.target) rfl).mp hw₂.2
              have hA1 : ∃ s < n, ∃ j < M, w₁.val = bhsIdxA k0 M s j := by
                rcases h1 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 1 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 3 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              have hA2 : ∃ s < n, ∃ j < M, w₂.val = bhsIdxA k0 M s j := by
                rcases h2 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 1 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 3 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              obtain ⟨s₁, _, j₁, hj₁, hw1⟩ := hA1
              obtain ⟨s₂, _, j₂, hj₂, hw2⟩ := hA2
              obtain ⟨hd1, hm1⟩ := bhs_div_mod_A (k0 := k0) (s := s₁) hj₁
              obtain ⟨hd2, hm2⟩ := bhs_div_mod_A (k0 := k0) (s := s₂) hj₂
              have hg1 : g w₁ = (s₁, j₁) := by dsimp only [g]; rw [hw1, hd1, hm1]
              have hg2 : g w₂ = (s₂, j₂) := by dsimp only [g]; rw [hw2, hd2, hm2]
              rw [hg1, hg2, Prod.mk.injEq] at heq
              exact Subtype.ext (by rw [hw1, hw2, heq.1, heq.2])
          have hSA_card : S_A.card = (n - k'') * M := by
            rw [Finset.card_product, Finset.card_image_of_injective _ Fin.val_injective,
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              hI_card, Finset.card_range]
          change (H.filter (G.Adj ⟨0, hvv⟩)).card < (n - k'') * M + 1
          omega
        · rw [hcyc_empty 1 hvv (Or.inl rfl)]; simp [List.getD]
        · rw [hcyc_empty 2 hvv (Or.inr (Or.inl rfl))]; simp [List.getD]
        · rw [hcyc_empty 3 hvv (Or.inr (Or.inr (Or.inl rfl)))]; simp [List.getD]
        · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          let S_B : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range M
          let g : V → ℕ × ℕ :=
            fun w => ((w.val - (12 + k0)) / (2 * M + 1), (w.val - (12 + k0)) % (2 * M + 1) - M)
          have hcard_le : (H.filter (G.Adj ⟨4, hvv⟩)).card ≤ S_B.card := by
            refine Finset.card_le_card_of_injOn g ?_ ?_
            · intro w hw
              rw [Finset.mem_coe, Finset.mem_filter] at hw
              obtain ⟨hwH, hadj⟩ := hw
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
              rw [bhsAdj_four (vecs := x.vecs) (target := x.target) rfl] at hadj
              rcases hadj with h5 | h7 | ⟨s, hs, j, hj, hw_eq⟩
              · rw [h5, hinH_12 5 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · rw [h7, hinH_12 7 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · obtain ⟨hd, hm⟩ := bhs_div_mod_B (k0 := k0) (s := s) hj
                simp only [S_B, g, Finset.mem_coe, Finset.mem_product, Finset.mem_range, hw_eq,
                  hd, hm]
                exact ⟨hs, by omega⟩
            · intro w₁ hw₁ w₂ hw₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
              have h1 := (bhsAdj_four (vecs := x.vecs) (target := x.target) rfl).mp hw₁.2
              have h2 := (bhsAdj_four (vecs := x.vecs) (target := x.target) rfl).mp hw₂.2
              have hB1 : ∃ s < n, ∃ j < M, w₁.val = bhsIdxB k0 M s j := by
                rcases h1 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 5 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 7 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              have hB2 : ∃ s < n, ∃ j < M, w₂.val = bhsIdxB k0 M s j := by
                rcases h2 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 5 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 7 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              obtain ⟨s₁, _, j₁, hj₁, hw1⟩ := hB1
              obtain ⟨s₂, _, j₂, hj₂, hw2⟩ := hB2
              obtain ⟨hd1, hm1⟩ := bhs_div_mod_B (k0 := k0) (s := s₁) hj₁
              obtain ⟨hd2, hm2⟩ := bhs_div_mod_B (k0 := k0) (s := s₂) hj₂
              have hg1 : g w₁ = (s₁, j₁) := by dsimp only [g]; rw [hw1, hd1, hm1]; congr 1; omega
              have hg2 : g w₂ = (s₂, j₂) := by dsimp only [g]; rw [hw2, hd2, hm2]; congr 1; omega
              rw [hg1, hg2, Prod.mk.injEq] at heq
              exact Subtype.ext (by rw [hw1, hw2, heq.1, heq.2])
          have hSB_card : S_B.card = n * M := by simp [S_B]
          change (H.filter (G.Adj ⟨4, hvv⟩)).card < n * M + 2
          omega
        · rw [hcyc_empty 5 hvv (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
          simp [List.getD]
        · rw [hcyc_empty 6 hvv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
          simp [List.getD]
        · rw [hcyc_empty 7 hvv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
          simp [List.getD]
        · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          let S_C : Finset ℕ := I.image fun s : Fin n => s.val
          let g : V → ℕ := fun w => (w.val - (12 + k0)) / (2 * M + 1)
          have hcard_le : (H.filter (G.Adj ⟨8, hvv⟩)).card ≤ S_C.card := by
            refine Finset.card_le_card_of_injOn g ?_ ?_
            · intro w hw
              rw [Finset.mem_coe, Finset.mem_filter] at hw
              obtain ⟨hwH, hadj⟩ := hw
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
              rw [bhsAdj_eight (vecs := x.vecs) (target := x.target) rfl] at hadj
              rcases hadj with h9 | h11 | ⟨s, hs, hw_eq⟩
              · rw [h9, hinH_12 9 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · rw [h11, hinH_12 11 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
              · have hsI : (⟨s, hs⟩ : Fin n) ∈ I :=
                  (hinH_C hs).mp (by rw [← hw_eq]; exact hwH)
                obtain ⟨hd, _⟩ := bhs_div_mod_C (k0 := k0) (M := M) (s := s)
                simp only [S_C, g, Finset.mem_coe, Finset.mem_image, hw_eq, hd]
                exact ⟨⟨s, hs⟩, hsI, rfl⟩
            · intro w₁ hw₁ w₂ hw₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
              have h1 := (bhsAdj_eight (vecs := x.vecs) (target := x.target) rfl).mp hw₁.2
              have h2 := (bhsAdj_eight (vecs := x.vecs) (target := x.target) rfl).mp hw₂.2
              have hC1 : ∃ s < n, w₁.val = bhsIdxC k0 M s := by
                rcases h1 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 9 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₁.1).2
                  rw [h, hinH_12 11 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              have hC2 : ∃ s < n, w₂.val = bhsIdxC k0 M s := by
                rcases h2 with h | h | h
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 9 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · have hwH := (Finset.mem_filter.mp hw₂.1).2
                  rw [h, hinH_12 11 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                · exact h
              obtain ⟨s₁, _, hw1⟩ := hC1
              obtain ⟨s₂, _, hw2⟩ := hC2
              obtain ⟨hd1, _⟩ := bhs_div_mod_C (k0 := k0) (M := M) (s := s₁)
              obtain ⟨hd2, _⟩ := bhs_div_mod_C (k0 := k0) (M := M) (s := s₂)
              have hg1 : g w₁ = s₁ := by dsimp only [g]; rw [hw1, hd1]
              have hg2 : g w₂ = s₂ := by dsimp only [g]; rw [hw2, hd2]
              rw [hg1, hg2] at heq
              exact Subtype.ext (by rw [hw1, hw2, heq])
          have hSC_card : S_C.card = k'' := by
            rw [Finset.card_image_of_injective _ Fin.val_injective, hI_card]
          change (H.filter (G.Adj ⟨8, hvv⟩)).card < k'' + 1
          omega
        · rw [hcyc_empty 9 hvv
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]
          simp [List.getD]
        · rw [hcyc_empty 10 hvv
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))]
          simp [List.getD]
        · rw [hcyc_empty 11 hvv
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))]
          simp [List.getD]
      · simp only [hv12, ↓reduceIte]
        by_cases hvk : vv < 12 + k0
        · simp only [hvk, ↓reduceIte]
          let i := vv - 12
          have hi : i < k0 := by omega
          have hu : (⟨vv, hvv⟩ : V).val = bhsIdxU i := by
            change vv = bhsIdxU i; rw [bhsIdxU_def]; omega
          let S_U : Finset (ℕ × ℕ) := (Finset.univ \ I).biUnion fun s : Fin n =>
            (Finset.range ((x.vecs.getD s.val []).getD i 0)).image fun j => (s.val, j)
          let g : V → ℕ × ℕ :=
            fun w => ((w.val - (12 + k0)) / (2 * M + 1), (w.val - (12 + k0)) % (2 * M + 1))
          have hcard_le : (H.filter (G.Adj ⟨vv, hvv⟩)).card ≤ S_U.card := by
            refine Finset.card_le_card_of_injOn g ?_ ?_
            · intro w hw
              rw [Finset.mem_coe, Finset.mem_filter] at hw
              obtain ⟨hwH, hadj⟩ := hw
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
              rw [bhsAdj_U hi hbound hu] at hadj
              obtain ⟨s, hs, j, hj, hw_eq⟩ := hadj
              have hjM : j < M := lt_of_lt_of_le hj (hbound s hs i hi)
              have hnotI : (⟨s, hs⟩ : Fin n) ∉ I :=
                (hinH_A hs hjM).mp (by rw [← hw_eq]; exact hwH)
              obtain ⟨hd, hm⟩ := bhs_div_mod_A (k0 := k0) (s := s) hjM
              simp only [S_U, g, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_sdiff,
                Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, hw_eq, hd, hm]
              exact ⟨⟨s, hs⟩, hnotI, j, hj, rfl⟩
            · intro w₁ hw₁ w₂ hw₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
              obtain ⟨s₁, hs₁, j₁, hj₁, hw1⟩ := (bhsAdj_U hi hbound hu).mp hw₁.2
              obtain ⟨s₂, hs₂, j₂, hj₂, hw2⟩ := (bhsAdj_U hi hbound hu).mp hw₂.2
              have hj1M : j₁ < M := lt_of_lt_of_le hj₁ (hbound s₁ hs₁ i hi)
              have hj2M : j₂ < M := lt_of_lt_of_le hj₂ (hbound s₂ hs₂ i hi)
              obtain ⟨hd1, hm1⟩ := bhs_div_mod_A (k0 := k0) (s := s₁) hj1M
              obtain ⟨hd2, hm2⟩ := bhs_div_mod_A (k0 := k0) (s := s₂) hj2M
              have hg1 : g w₁ = (s₁, j₁) := by dsimp only [g]; rw [hw1, hd1, hm1]
              have hg2 : g w₂ = (s₂, j₂) := by dsimp only [g]; rw [hw2, hd2, hm2]
              rw [hg1, hg2, Prod.mk.injEq] at heq
              exact Subtype.ext (by rw [hw1, hw2, heq.1, heq.2])
          have hSU_le : S_U.card ≤
              ∑ s ∈ Finset.univ \ I, (x.vecs.getD s.val []).getD i 0 := by
            calc S_U.card
                ≤ ∑ s ∈ Finset.univ \ I,
                    ((Finset.range ((x.vecs.getD s.val []).getD i 0)).image fun j =>
                      (s.val, j)).card := Finset.card_biUnion_le
              _ ≤ ∑ s ∈ Finset.univ \ I, (x.vecs.getD s.val []).getD i 0 := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  exact Finset.card_image_le.trans_eq (Finset.card_range _)
          have hsum_split :
              (∑ s ∈ Finset.univ \ I, (x.vecs.getD s.val []).getD i 0) +
                (∑ s ∈ I, (x.vecs.getD s.val []).getD i 0) = mrssColSum x.vecs i := by
            rw [Finset.sum_sdiff (Finset.subset_univ I), mrssColSum_eq_sum]
          have hcov_i := hI_cov i hi
          have hle_i := htg_le i hi
          change (H.filter (G.Adj ⟨vv, hvv⟩)).card <
            mrssColSum x.vecs i - x.target.getD i 0 + 1
          omega
        · simp only [hvk, ↓reduceIte]
          have hsub_lt : vv - (12 + k0) < n * (2 * M + 1) := by
            rw [bhsNumVerts_def] at hv_lt; exact Nat.sub_lt_left_of_lt_add (by omega) (by omega)
          let s := (vv - (12 + k0)) / (2 * M + 1)
          let rem := (vv - (12 + k0)) % (2 * M + 1)
          have hdiv : vv - (12 + k0) = s * (2 * M + 1) + rem :=
            (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
          have hs_lt : s < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub_lt)
          have hrem_lt : rem < 2 * M + 1 := Nat.mod_lt _ (by omega)
          by_cases hrm : rem < M
          · have hrm' : (vv - (12 + k0)) % (2 * M + 1) < M := hrm
            simp only [hrm', ↓reduceIte]
            have hu : (⟨vv, hvv⟩ : V).val = bhsIdxA k0 M s rem := by
              change vv = bhsIdxA k0 M s rem; simp only [bhsIdxA_def]; omega
            have h0_mem_v : (0 : ℕ) ∈ y.graph.vertices := by
              rw [← hmem_v]; rw [bhsNumVerts_def]; omega
            let v0' : V := ⟨0, h0_mem_v⟩
            have hsub_A : H.filter (G.Adj ⟨vv, hvv⟩) ⊆ (G.neighborFinset ⟨vv, hvv⟩).erase v0' := by
              intro w hw
              rw [Finset.mem_filter] at hw
              refine Finset.mem_erase.mpr ⟨?_, ?_⟩
              · intro h0
                have hwH := (Finset.mem_filter.mp hw.1).2
                rw [congrArg Subtype.val h0, hinH_12 0 (by decide)] at hwH
                exact Bool.false_ne_true hwH
              · rw [mem_neighborFinset]; exact hw.2
            have h0_mem : v0' ∈ G.neighborFinset ⟨vv, hvv⟩ := by
              rw [mem_neighborFinset, bhsAdj_A hs_lt hrm hbound hu]
              exact Or.inl rfl
            have hcard_lt : (H.filter (G.Adj ⟨vv, hvv⟩)).card < G.degree ⟨vv, hvv⟩ := by
              calc (H.filter (G.Adj ⟨vv, hvv⟩)).card
                  ≤ ((G.neighborFinset ⟨vv, hvv⟩).erase v0').card := Finset.card_le_card hsub_A
                _ < (G.neighborFinset ⟨vv, hvv⟩).card := Finset.card_erase_lt_of_mem h0_mem
                _ = G.degree ⟨vv, hvv⟩ := card_neighborFinset_eq_degree _ _
            have hdeg := bhs_deg_A (k'' := k'') (target := x.target) hs_lt hrm hbound ⟨vv, hvv⟩ hu
            dsimp only [G, y] at hcard_lt hdeg ⊢
            rw [hdeg] at hcard_lt
            exact hcard_lt
          · have hrm' : ¬ (vv - (12 + k0)) % (2 * M + 1) < M := hrm
            simp only [hrm', ↓reduceIte]
            by_cases hr2m : rem < 2 * M
            · have hr2m' : (vv - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
              simp only [hr2m', ↓reduceIte]
              let j := rem - M
              have hj_lt : j < M := by omega
              have hu : (⟨vv, hvv⟩ : V).val = bhsIdxB k0 M s j := by
                change vv = bhsIdxB k0 M s j
                simp only [bhsIdxB_def]; dsimp only [j]; omega
              have hcard_le1 : (H.filter (G.Adj ⟨vv, hvv⟩)).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro w₁ hw₁ w₂ hw₂
                rw [Finset.mem_filter] at hw₁ hw₂
                have h1 := (bhsAdj_B hs_lt hj_lt hbound hu).mp hw₁.2
                have h2 := (bhsAdj_B hs_lt hj_lt hbound hu).mp hw₂.2
                have hw1H := (Finset.mem_filter.mp hw₁.1).2
                have hw2H := (Finset.mem_filter.mp hw₂.1).2
                rcases h1 with h4 | hA | hC <;> rcases h2 with h4' | hA' | hC'
                · exact Subtype.ext (h4.trans h4'.symm)
                · rw [h4, hinH_12 4 (by decide)] at hw1H; exact absurd hw1H Bool.false_ne_true
                · rw [h4, hinH_12 4 (by decide)] at hw1H; exact absurd hw1H Bool.false_ne_true
                · rw [h4', hinH_12 4 (by decide)] at hw2H; exact absurd hw2H Bool.false_ne_true
                · exact Subtype.ext (hA.trans hA'.symm)
                · exfalso
                  have hnotI : (⟨s, hs_lt⟩ : Fin n) ∉ I :=
                    (hinH_A hs_lt hj_lt).mp (by rw [← hA]; exact hw1H)
                  have hinI : (⟨s, hs_lt⟩ : Fin n) ∈ I :=
                    (hinH_C hs_lt).mp (by rw [← hC']; exact hw2H)
                  exact hnotI hinI
                · rw [h4', hinH_12 4 (by decide)] at hw2H; exact absurd hw2H Bool.false_ne_true
                · exfalso
                  have hinI : (⟨s, hs_lt⟩ : Fin n) ∈ I :=
                    (hinH_C hs_lt).mp (by rw [← hC]; exact hw1H)
                  have hnotI : (⟨s, hs_lt⟩ : Fin n) ∉ I :=
                    (hinH_A hs_lt hj_lt).mp (by rw [← hA']; exact hw2H)
                  exact hnotI hinI
                · exact Subtype.ext (hC.trans hC'.symm)
              dsimp only [G, y, k0] at hcard_le1 ⊢
              omega
            · have hr2m' : ¬ (vv - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
              simp only [hr2m', ↓reduceIte]
              have hu : (⟨vv, hvv⟩ : V).val = bhsIdxC k0 M s := by
                change vv = bhsIdxC k0 M s
                have hrem2 : rem = 2 * M := by omega
                simp only [bhsIdxC_def]; omega
              let g : V → ℕ := fun w => (w.val - (12 + k0)) % (2 * M + 1) - M
              have hcard_le : (H.filter (G.Adj ⟨vv, hvv⟩)).card ≤ (Finset.range M).card := by
                refine Finset.card_le_card_of_injOn g ?_ ?_
                · intro w hw
                  rw [Finset.mem_coe, Finset.mem_filter] at hw
                  obtain ⟨hwH, hadj⟩ := hw
                  simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
                  rw [bhsAdj_C hs_lt hM hbound hu] at hadj
                  rcases hadj with h8 | ⟨j, hj, hw_eq⟩
                  · rw [h8, hinH_12 8 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                  · obtain ⟨_, hm⟩ := bhs_div_mod_B (k0 := k0) (s := s) hj
                    simp only [g, Finset.mem_coe, Finset.mem_range]
                    rw [hw_eq, hm]
                    omega
                · intro w₁ hw₁ w₂ hw₂ heq
                  rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
                  have h1 := (bhsAdj_C hs_lt hM hbound hu).mp hw₁.2
                  have h2 := (bhsAdj_C hs_lt hM hbound hu).mp hw₂.2
                  have hB1 : ∃ j < M, w₁.val = bhsIdxB k0 M s j := by
                    rcases h1 with h | h
                    · have hwH := (Finset.mem_filter.mp hw₁.1).2
                      rw [h, hinH_12 8 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                    · exact h
                  have hB2 : ∃ j < M, w₂.val = bhsIdxB k0 M s j := by
                    rcases h2 with h | h
                    · have hwH := (Finset.mem_filter.mp hw₂.1).2
                      rw [h, hinH_12 8 (by decide)] at hwH; exact absurd hwH Bool.false_ne_true
                    · exact h
                  obtain ⟨j₁, hj₁, hw1⟩ := hB1
                  obtain ⟨j₂, hj₂, hw2⟩ := hB2
                  obtain ⟨_, hm1⟩ := bhs_div_mod_B (k0 := k0) (s := s) hj₁
                  obtain ⟨_, hm2⟩ := bhs_div_mod_B (k0 := k0) (s := s) hj₂
                  have hg1 : g w₁ = j₁ := by dsimp only [g]; rw [hw1, hm1]; omega
                  have hg2 : g w₂ = j₂ := by dsimp only [g]; rw [hw2, hm2]; omega
                  rw [hg1, hg2] at heq
                  exact Subtype.ext (by rw [hw1, hw2, heq])
              rw [Finset.card_range] at hcard_le
              dsimp only [G, y, k0] at hcard_le ⊢
              omega
    · let S_tot := (Finset.range n ×ˢ Finset.range M) ⊕ Finset.range k0 ⊕
          ((Finset.univ \ I) ×ˢ Finset.range M) ⊕ I
      let embH : S_tot → V
        | .inl ⟨⟨s, j⟩, h⟩ =>
            ⟨bhsIdxB k0 M s j, by
              have hmem := Finset.mem_product.mp h
              exact mrssToBHSMainRaw_vertex_mem (bhsIdxB_lt (Finset.mem_range.mp hmem.1)
                (Finset.mem_range.mp hmem.2))⟩
        | .inr (.inl ⟨i, h⟩) =>
            ⟨bhsIdxU i, mrssToBHSMainRaw_vertex_mem (bhsIdxU_lt (Finset.mem_range.mp h))⟩
        | .inr (.inr (.inl ⟨⟨s, j⟩, h⟩)) =>
            ⟨bhsIdxA k0 M s.val j,
              mrssToBHSMainRaw_vertex_mem (bhsIdxA_lt s.isLt
                (Finset.mem_range.mp (Finset.mem_product.mp h).2))⟩
        | .inr (.inr (.inr ⟨s, _⟩)) =>
            ⟨bhsIdxC k0 M s.val, mrssToBHSMainRaw_vertex_mem (bhsIdxC_lt s.isLt)⟩
      have hembH_mem : ∀ z : S_tot, embH z ∈ H := by
        intro z
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases z with ⟨⟨s, j⟩, h⟩ | ⟨i, h⟩ | ⟨⟨s, j⟩, h⟩ | ⟨s, h⟩
        · exact hinH_B (Finset.mem_range.mp (Finset.mem_product.mp h).2)
        · exact hinH_U i (Finset.mem_range.mp h)
        · have hm := Finset.mem_product.mp h
          exact (hinH_A s.isLt (Finset.mem_range.mp hm.2)).mpr (Finset.mem_sdiff.mp hm.1).2
        · exact (hinH_C s.isLt).mpr h
      have hembH_inj : Function.Injective embH := by
        intro a b hab
        have hval := congrArg Subtype.val hab
        rcases a with ⟨⟨s1, j1⟩, h1⟩ | ⟨i1, h1⟩ | ⟨⟨s1, j1⟩, h1⟩ | ⟨s1, h1⟩ <;>
        rcases b with ⟨⟨s2, j2⟩, h2⟩ | ⟨i2, h2⟩ | ⟨⟨s2, j2⟩, h2⟩ | ⟨s2, h2⟩
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          obtain ⟨rfl, rfl⟩ := bhsIdxB_inj hj1 hj2 hval
          rfl
        · have hi2 := Finset.mem_range.mp h2
          dsimp only [embH] at hval; simp only [bhsIdxB_def, bhsIdxU_def] at hval; omega
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          exact False.elim ((bhsIdx_disjoint hj2 hj1).1 hval.symm)
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          exact False.elim ((bhsIdx_disjoint hj1 hj1).2.2 hval)
        · have hi1 := Finset.mem_range.mp h1
          dsimp only [embH] at hval; simp only [bhsIdxB_def, bhsIdxU_def] at hval; omega
        · dsimp only [embH] at hval; rw [bhsIdxU_def, bhsIdxU_def] at hval
          have : i1 = i2 := by omega
          subst this; rfl
        · have hi1 := Finset.mem_range.mp h1
          dsimp only [embH] at hval; simp only [bhsIdxA_def, bhsIdxU_def] at hval; omega
        · have hi1 := Finset.mem_range.mp h1
          dsimp only [embH] at hval; simp only [bhsIdxC_def, bhsIdxU_def] at hval; omega
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          exact False.elim ((bhsIdx_disjoint hj1 hj2).1 hval)
        · have hi2 := Finset.mem_range.mp h2
          dsimp only [embH] at hval; simp only [bhsIdxA_def, bhsIdxU_def] at hval; omega
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          obtain ⟨hs, rfl⟩ := bhsIdxA_inj hj1 hj2 hval
          have hs' : s1 = s2 := Fin.ext hs
          subst hs'; rfl
        · have hj1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
          exact False.elim ((bhsIdx_disjoint hj1 hj1).2.1 hval)
        · have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          exact False.elim ((bhsIdx_disjoint hj2 hj2).2.2 hval.symm)
        · have hi2 := Finset.mem_range.mp h2
          dsimp only [embH] at hval; simp only [bhsIdxC_def, bhsIdxU_def] at hval; omega
        · have hj2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
          exact False.elim ((bhsIdx_disjoint hj2 hj2).2.1 hval.symm)
        · have hs' : s1 = s2 := Fin.ext (bhsIdxC_inj hval)
          subst hs'; rfl
      have hcard_tot : Fintype.card S_tot = n * M + k0 + (n - k'') * M + k'' := by
        simp only [S_tot, Fintype.card_sum, Fintype.card_coe, Finset.card_product,
          Finset.card_range, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hI_card]
        omega
      have hle_H : Fintype.card S_tot ≤ H.card := by
        calc Fintype.card S_tot = (Finset.univ.image embH).card :=
              (Finset.card_image_of_injective _ hembH_inj).symm
          _ ≤ H.card := Finset.card_le_card fun w hw => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
              exact hembH_mem z
      change n * M + k0 + (n - k'') * M + k'' ≤ H.card
      omega
  · rintro ⟨_, H, hH_harm, hH_card⟩
    refine ⟨hunif, ?_⟩
    have hH12 : ∀ w : V, w.val < 12 → w ∉ H := by
      intro w hw12 hwH
      have hnb : ∃ p, ∃ _ : p < 12, (p = 1 ∨ p = 2 ∨ p = 5 ∨ p = 6 ∨ p = 9 ∨ p = 10) ∧
          G.Adj ⟨p, mrssToBHSMainRaw_vertex_mem (by rw [bhsNumVerts_def]; omega)⟩ w := by
        have hcyc : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5 ∨
            w.val = 6 ∨ w.val = 7 ∨ w.val = 8 ∨ w.val = 9 ∨ w.val = 10 ∨ w.val = 11 := by omega
        rcases hcyc with h | h | h | h | h | h | h | h | h | h | h | h
        · refine ⟨1, by decide, Or.inl rfl, mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨2, by decide, Or.inr (Or.inl rfl), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨1, by decide, Or.inl rfl, mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨2, by decide, Or.inr (Or.inl rfl), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨5, by decide, Or.inr (Or.inr (Or.inl rfl)), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨6, by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl))), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨5, by decide, Or.inr (Or.inr (Or.inl rfl)), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨6, by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl))), mrssToBHSMainRaw_adj_symm.mpr
            ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨9, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            mrssToBHSMainRaw_adj_symm.mpr
              ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨10, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
            mrssToBHSMainRaw_adj_symm.mpr
              ⟨by simp [h], Or.inr (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨9, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            mrssToBHSMainRaw_adj_symm.mpr
              ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
        · refine ⟨10, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
            mrssToBHSMainRaw_adj_symm.mpr
              ⟨by simp [h], Or.inl (mem_bhsEdges_iff.mpr (by simp [h]))⟩⟩
      obtain ⟨p, hp12, hp_cases, hadj⟩ := hnb
      have hp_lt : p < bhsNumVerts k0 n M := by rw [bhsNumVerts_def]; omega
      let vp : V := ⟨p, mrssToBHSMainRaw_vertex_mem hp_lt⟩
      have hlt := hH_harm vp
      have hvp_lt : vp.val < bhsNumVerts k0 x.vecs.length M := hp_lt
      rw [mrssToBHSMainRaw_thresholdOf vp,
        bhsThresholds_getD_lt hvp_lt, degIn_eq_card_filter] at hlt
      have hp12' : vp.val < 12 := hp12
      simp only [hp12', ↓reduceIte] at hlt
      have ht1 : ([(n - k'') * M + 1, 1, 1, 1, n * M + 2, 1, 1, 1,
          k'' + 1, 1, 1, 1] : List ℕ).getD vp.val 0 = 1 := by
        dsimp only [vp]
        rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      change (H.filter (G.Adj vp)).card < _ at hlt
      dsimp only [n] at ht1
      rw [ht1] at hlt
      have hpos : 0 < (H.filter (G.Adj vp)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwH, hadj⟩⟩
      omega
    let P : ℕ → Prop := fun v => ∃ hv : v ∈ y.graph.vertices, (⟨v, hv⟩ : V) ∈ H
    have hP12 : ∀ a < 12, P a → False := fun a ha ⟨hv, h⟩ => hH12 ⟨a, hv⟩ ha h
    have hcard_H_eq : H.card = ((Finset.range (bhsNumVerts k0 n M)).filter P).card := by
      refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨(hmem_v w.val).mpr w.2, w.2, hw⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_range] at hv
        obtain ⟨_, hv_mem, hvH⟩ := hv
        exact ⟨⟨v, hv_mem⟩, hvH, rfl⟩
    have hpart := bhs_sum_partition (k0 := k0) (n := n) (M := M) P hP12
    let nU := ((Finset.range k0).filter fun i => P (bhsIdxU i)).card
    let nA := ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card
    let nB := ∑ s : Fin n, ((Finset.range M).filter fun j => P (bhsIdxB k0 M s.val j)).card
    let nC := ((Finset.range n).filter fun s => P (bhsIdxC k0 M s)).card
    have hnU_le : nU ≤ k0 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range k0)
    have hnB_le : nB ≤ n * M := by
      calc nB ≤ ∑ _s : Fin n, M := Finset.sum_le_sum fun s _ =>
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
        _ = n * M := by simp
    have hnA_le : nA ≤ (n - k'') * M := by
      dsimp only [n]
      have hv0_lt : 0 < bhsNumVerts k0 n M := by rw [bhsNumVerts_def]; omega
      let v0 : V := ⟨0, mrssToBHSMainRaw_vertex_mem hv0_lt⟩
      have hlt0 := hH_harm v0
      rw [mrssToBHSMainRaw_thresholdOf v0, bhsThresholds_getD_lt hv0_lt,
        degIn_eq_card_filter] at hlt0
      have ht0 : ([(n - k'') * M + 1, 1, 1, 1, n * M + 2, 1, 1, 1,
          k'' + 1, 1, 1, 1] : List ℕ).getD 0 0 = (n - k'') * M + 1 := rfl
      simp only [show (0 : ℕ) < 12 by decide, ↓reduceIte] at hlt0
      change (H.filter (G.Adj v0)).card < _ at hlt0
      dsimp only [n] at ht0
      rw [ht0] at hlt0
      let S_A : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin n)).biUnion fun s =>
        ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).image fun j => (s.val, j)
      have hnA_eq : nA = S_A.card := by
        symm
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          exact Finset.card_image_of_injective _ fun j₁ j₂ h => (Prod.mk.injEq ..).mp h |>.2
        · intro s₁ _ s₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_image] at ha1 ha2
          obtain ⟨j₁, _, rfl⟩ := ha1
          obtain ⟨j₂, _, heq⟩ := ha2
          exact hne (Fin.ext ((Prod.mk.injEq ..).mp heq).1.symm)
      let f : ℕ × ℕ → V := fun p =>
        if hp : p.1 < n ∧ p.2 < M then
          ⟨bhsIdxA k0 M p.1 p.2, mrssToBHSMainRaw_vertex_mem (bhsIdxA_lt hp.1 hp.2)⟩
        else v0
      have hSA_le : S_A.card ≤ (H.filter (G.Adj v0)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro ⟨s, j⟩ hp
          simp only [S_A, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
          obtain ⟨s', j', ⟨hj', hPA⟩, heq⟩ := hp
          obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp heq
          have hcond : s'.val < n ∧ j' < M := ⟨s'.isLt, hj'⟩
          dsimp only [f]
          simp only [hcond, Finset.mem_coe, Finset.mem_filter]
          obtain ⟨hv_mem, hwH⟩ := hPA
          refine ⟨hwH, ?_⟩
          rw [bhsAdj_zero (vecs := x.vecs) (target := x.target) rfl]
          exact Or.inr (Or.inr ⟨s'.val, s'.isLt, j', hj', rfl⟩)
        · intro ⟨s₁, j₁⟩ h1 ⟨s₂, j₂⟩ h2 heq
          simp only [S_A, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1 h2
          obtain ⟨s₁', j₁', ⟨hj₁, _⟩, heq1⟩ := h1
          obtain ⟨s₂', j₂', ⟨hj₂, _⟩, heq2⟩ := h2
          obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp heq1
          obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp heq2
          have hc1 : s₁'.val < n ∧ j₁' < M := ⟨s₁'.isLt, hj₁⟩
          have hc2 : s₂'.val < n ∧ j₂' < M := ⟨s₂'.isLt, hj₂⟩
          dsimp only [f] at heq
          simp only [hc1, hc2] at heq
          obtain ⟨hs, hj⟩ := bhsIdxA_inj hj₁ hj₂ (congrArg Subtype.val heq)
          exact Prod.ext hs hj
      omega
    have hnC_le : nC ≤ k'' := by
      have hv8_lt : 8 < bhsNumVerts k0 n M := by rw [bhsNumVerts_def]; omega
      let v8 : V := ⟨8, mrssToBHSMainRaw_vertex_mem hv8_lt⟩
      have hlt8 := hH_harm v8
      rw [mrssToBHSMainRaw_thresholdOf v8, bhsThresholds_getD_lt hv8_lt,
        degIn_eq_card_filter] at hlt8
      have ht8 : ([(n - k'') * M + 1, 1, 1, 1, n * M + 2, 1, 1, 1,
          k'' + 1, 1, 1, 1] : List ℕ).getD 8 0 = k'' + 1 := rfl
      simp only [show (8 : ℕ) < 12 by decide, ↓reduceIte] at hlt8
      change (H.filter (G.Adj v8)).card < _ at hlt8
      dsimp only [n] at ht8
      rw [ht8] at hlt8
      let f : ℕ → V := fun s =>
        if hs : s < n then ⟨bhsIdxC k0 M s, mrssToBHSMainRaw_vertex_mem (bhsIdxC_lt hs)⟩ else v8
      have hnC_le' : nC ≤ (H.filter (G.Adj v8)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
          obtain ⟨hs_lt, hPC⟩ := hs
          dsimp only [f]
          simp only [hs_lt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter]
          obtain ⟨_, hwH⟩ := hPC
          refine ⟨hwH, ?_⟩
          rw [bhsAdj_eight (vecs := x.vecs) (target := x.target) rfl]
          exact Or.inr (Or.inr ⟨s, hs_lt, rfl⟩)
        · intro s₁ h1 s₂ h2 heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
          dsimp only [f] at heq
          simp only [h1.1, h2.1, ↓reduceDIte] at heq
          exact bhsIdxC_inj (congrArg Subtype.val heq)
      omega
    have hr_le : n * M + k0 + (n - k'') * M + k'' ≤ H.card := by
      simpa [y, mrssToBHSMainRaw_def] using hH_card
    have hnU_eq : nU = k0 := by omega
    have hnA_eq : nA = (n - k'') * M := by omega
    have hnB_eq : nB = n * M := by omega
    have hnC_eq : nC = k'' := by omega
    have hU_all : ∀ i < k0, P (bhsIdxU i) := by
      have hset : (Finset.range k0).filter (fun i => P (bhsIdxU i)) = Finset.range k0 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_range]; exact hnU_eq.ge)
      intro i hi
      have hmem : i ∈ (Finset.range k0).filter (fun i => P (bhsIdxU i)) := by
        rw [hset]; exact Finset.mem_range.mpr hi
      exact (Finset.mem_filter.mp hmem).2
    let I : Finset (Fin x.vecs.length) := Finset.univ.filter fun s => P (bhsIdxC k0 M s.val)
    have hI_card : I.card = k'' := by
      have hbij : I.card = nC := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.isLt, hs⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_range] at hs
          exact ⟨⟨s, hs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
      rw [hbij, hnC_eq]
    have hI_card_le : I.card ≤ x.k' := by rw [hI_card, hk''_eq]; exact min_le_left _ _
    have hA_zero_of_mem : ∀ s ∈ I, ∀ j < M, ¬ P (bhsIdxA k0 M s.val j) := by
      intro s hs j hj hPA
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      let vb : V := ⟨bhsIdxB k0 M s.val j, mrssToBHSMainRaw_vertex_mem (bhsIdxB_lt s.isLt hj)⟩
      have hltb := hH_harm vb
      rw [mrssToBHSMainRaw_thresholdOf vb,
        bhsThresholds_getD_lt (bhsIdxB_lt s.isLt hj), degIn_eq_card_filter] at hltb
      obtain ⟨hd, hm⟩ := bhs_div_mod_B (k0 := k0) (s := s.val) hj
      have h12 : ¬ bhsIdxB k0 M s.val j < 12 := by simp only [bhsIdxB_def]; omega
      have hk : ¬ bhsIdxB k0 M s.val j < 12 + k0 := by simp only [bhsIdxB_def]; omega
      have hr1 : ¬ M + j < M := by omega
      have hr2 : M + j < 2 * M := by omega
      simp only [h12, hk, ↓reduceIte] at hltb
      rw [hd, hm] at hltb
      simp only [hr1, hr2, ↓reduceIte] at hltb
      obtain ⟨ha_mem, ha_H⟩ := hPA
      obtain ⟨hc_mem, hc_H⟩ := hs
      let va : V := ⟨bhsIdxA k0 M s.val j, ha_mem⟩
      let vc : V := ⟨bhsIdxC k0 M s.val, hc_mem⟩
      have hne : va ≠ vc := fun h => (bhsIdx_disjoint hj hj).2.1 (congrArg Subtype.val h)
      have hadj_a : G.Adj vb va :=
        (bhsAdj_B s.isLt hj hbound rfl).mpr (Or.inr (Or.inl rfl))
      have hadj_c : G.Adj vb vc :=
        (bhsAdj_B s.isLt hj hbound rfl).mpr (Or.inr (Or.inr rfl))
      have h2 : 2 ≤ (H.filter (G.Adj vb)).card := by
        rw [← Finset.card_pair hne]
        refine Finset.card_le_card fun w hw => ?_
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨ha_H, hadj_a⟩
        · rw [Finset.mem_singleton.mp hw]
          exact Finset.mem_filter.mpr ⟨hc_H, hadj_c⟩
      dsimp only [G, y, k0, n] at h2
      omega
    have hsum_sdiff :
        ∑ s ∈ Finset.univ \ I, ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card =
          (n - k'') * M := by
      have hsplit : nA = ∑ s ∈ Finset.univ \ I,
          ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card := by
        dsimp only [nA, n]
        rw [← Finset.sum_sdiff (Finset.subset_univ I)]
        have hI0 : ∑ s ∈ I,
            ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card = 0 :=
          Finset.sum_eq_zero fun s hs => Finset.card_eq_zero.mpr
            (Finset.filter_eq_empty_iff.mpr fun j hj =>
              hA_zero_of_mem s hs j (Finset.mem_range.mp hj))
        rw [hI0, Nat.add_zero]
      rw [← hsplit, hnA_eq]
    have hdiff_card : (Finset.univ \ I).card = n - k'' := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI_card]
    have hA_all_sdiff : ∀ s ∈ Finset.univ \ I, ∀ j < M, P (bhsIdxA k0 M s.val j) := by
      have hfull := sum_eq_card_mul_iff (Finset.univ \ I)
        (fun s => ((Finset.range M).filter fun j => P (bhsIdxA k0 M s.val j)).card) M
        (fun s _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_range M))
        (by rw [hdiff_card]; exact hsum_sdiff)
      intro s hs j hj
      have hset : (Finset.range M).filter (fun j => P (bhsIdxA k0 M s.val j)) = Finset.range M :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_range]; exact (hfull s hs).ge)
      have hmem : j ∈ (Finset.range M).filter (fun j => P (bhsIdxA k0 M s.val j)) := by
        rw [hset]; exact Finset.mem_range.mpr hj
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨I, hI_card_le, fun c hc => ?_⟩
    obtain ⟨hc_mem, _⟩ := hU_all c hc
    let vu : V := ⟨bhsIdxU c, hc_mem⟩
    have hltu := hH_harm vu
    rw [mrssToBHSMainRaw_thresholdOf vu, bhsThresholds_getD_lt (bhsIdxU_lt hc),
      degIn_eq_card_filter] at hltu
    have h12 : ¬ bhsIdxU c < 12 := by rw [bhsIdxU_def]; omega
    have h12k : bhsIdxU c < 12 + x.target.length := by
      rw [bhsIdxU_def]; exact Nat.add_lt_add_left hc 12
    simp only [h12, h12k, ↓reduceIte] at hltu
    have hidx_c : bhsIdxU c - 12 = c := by rw [bhsIdxU_def]; omega
    rw [hidx_c] at hltu
    change (H.filter (G.Adj vu)).card < mrssColSum x.vecs c - x.target.getD c 0 + 1 at hltu
    let T := Σ s : {s : Fin n // s ∈ Finset.univ \ I}, Fin ((x.vecs.getD s.1.val []).getD c 0)
    let embU : T → V := fun ⟨s, j⟩ =>
      have hjM : j.val < M := lt_of_lt_of_le j.isLt (hbound s.1.val s.1.isLt c hc)
      ⟨bhsIdxA k0 M s.1.val j.val, (hA_all_sdiff s.1 s.2 j.val hjM).1⟩
    have hembU_inj : Function.Injective embU := by
      rintro ⟨⟨s₁, hs₁⟩, j₁⟩ ⟨⟨s₂, hs₂⟩, j₂⟩ h
      have h1 := lt_of_lt_of_le j₁.isLt (hbound s₁.val s₁.isLt c hc)
      have h2 := lt_of_lt_of_le j₂.isLt (hbound s₂.val s₂.isLt c hc)
      obtain ⟨hs, hj⟩ := bhsIdxA_inj h1 h2 (congrArg Subtype.val h)
      have hs' : s₁ = s₂ := Fin.ext hs
      subst hs'
      congr 1; exact Fin.ext hj
    have hcard_le : Fintype.card T ≤ (H.filter (G.Adj vu)).card := by
      calc Fintype.card T = (Finset.univ.image embU).card :=
            (Finset.card_image_of_injective _ hembU_inj).symm
        _ ≤ (H.filter (G.Adj vu)).card := Finset.card_le_card fun w hw => by
            obtain ⟨⟨s, j⟩, _, rfl⟩ := Finset.mem_image.mp hw
            have hjM : j.val < M := lt_of_lt_of_le j.isLt (hbound s.1.val s.1.isLt c hc)
            refine Finset.mem_filter.mpr ⟨(hA_all_sdiff s.1 s.2 j.val hjM).2, ?_⟩
            rw [bhsAdj_U hc hbound rfl]
            exact ⟨s.1.val, s.1.isLt, j.val, j.isLt, rfl⟩
    have hcardT : Fintype.card T = ∑ s ∈ Finset.univ \ I, (x.vecs.getD s.val []).getD c 0 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      change (∑ s ∈ (Finset.univ \ I).attach, (x.vecs.getD s.1.val []).getD c 0) = _
      exact Finset.sum_attach (Finset.univ \ I) fun s => (x.vecs.getD s.val []).getD c 0
    have hsum_split :
        (∑ s ∈ Finset.univ \ I, (x.vecs.getD s.val []).getD c 0) +
          (∑ s ∈ I, (x.vecs.getD s.val []).getD c 0) = mrssColSum x.vecs c := by
      rw [Finset.sum_sdiff (Finset.subset_univ I), mrssColSum_eq_sum]
    have hle_c := htg_le c hc
    omega

end MainEquivalence

end Papers.arxiv_2111_06267

