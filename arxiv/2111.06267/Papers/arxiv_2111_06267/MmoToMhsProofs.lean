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

public import Papers.arxiv_2111_06267.MmoToMhs

/-!
# Combinatorial Correctness of `MinMaxOutdegree → MajorityHarmlessSet`

This module proves vertex/edge properties, exact degrees and majority thresholds, and both
forward and backward correctness (`mmoToMHS_mem_iff`) for `mmoToMHS` (`main.tex:702–1223`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

section VerticesAndEdges

lemma mhsVTri_range {x : MinMaxOutdegreeInstance} {z tIdx : ℕ}
    (ht : tIdx < mhsTriCap x) :
    mhsOffTri x ≤ mhsVTriA x z tIdx ∧
    mhsVTriA x z tIdx < mhsVTriB x z tIdx ∧
    mhsVTriB x z tIdx < mhsVTriC x z tIdx := by
  have _ := ht
  rw [mhsVTriA_def, mhsVTriB_def, mhsVTriC_def]
  omega

lemma mhsVTri_inj {x : MinMaxOutdegreeInstance} {z₁ t₁ o₁ z₂ t₂ o₂ : ℕ}
    (ht₁ : t₁ < mhsTriCap x) (ht₂ : t₂ < mhsTriCap x) (ho₁ : o₁ < 3) (ho₂ : o₂ < 3)
    (heq : mhsOffTri x + 3 * (z₁ * mhsTriCap x + t₁) + o₁ =
           mhsOffTri x + 3 * (z₂ * mhsTriCap x + t₂) + o₂) :
    z₁ = z₂ ∧ t₁ = t₂ ∧ o₁ = o₂ := by
  have ho : o₁ = o₂ := by omega
  subst ho
  have hcode : z₁ * mhsTriCap x + t₁ = z₂ * mhsTriCap x + t₂ := by omega
  obtain ⟨hz, ht⟩ := pairCode_inj ht₁ ht₂ hcode
  exact ⟨hz, ht, rfl⟩

lemma mhsVTri_code_eq (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) :
    mhsVTriA x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 0 ∧
    mhsVTriB x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 1 ∧
    mhsVTriC x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 2 := by
  rw [mhsVTriA_def, mhsVTriB_def, mhsVTriC_def]
  omega

lemma mhsCore_mem_orig {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) :
    (mhsVOrig u,
      if decide (2 * (x.r + 1) < mhsDw x u) then x.r + 2
      else 2 * ((x.r + 1) - (mhsDw x u + 1) / 2)) ∈ mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))

lemma mhsCore_mem_pend {x : MinMaxOutdegreeInstance} {u j : ℕ}
    (hu : u < x.graph.distinctVertices.length)
    (h4 : 2 * (x.r + 1) < mhsDw x u) (hj : j < mhsDw x u - x.r) :
    (mhsVPend x u j, 2) ∈ mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inl (Or.inr ⟨u, hu, ?_⟩))
  simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

lemma mhsCore_mem_t1 {x : MinMaxOutdegreeInstance} {eIdx side i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    (mhsVT1 x eIdx side i, mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1) ∈
      mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inl (Or.inr ⟨eIdx, he, side, hs, ?_⟩)
  rw [mhsEdges_getD_eq he]
  exact ⟨i, hi, rfl⟩

lemma mhsCore_mem_t2_0 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    (mhsVT2 x eIdx 0 i, 1) ∈ mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inr ⟨eIdx, he, Or.inl (Or.inl ⟨i, ?_, rfl⟩)⟩
  rw [mhsEdges_getD_eq he]; exact hi

lemma mhsCore_mem_t2_1 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    (mhsVT2 x eIdx 1 i, 1) ∈ mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inr ⟨eIdx, he, Or.inl (Or.inr ⟨i, ?_, rfl⟩)⟩
  rw [mhsEdges_getD_eq he]; omega

lemma mhsCore_mem_t2_2 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    (mhsVT2 x eIdx 2 i, 1) ∈ mhsCoreWithTris x := by
  rw [mhsCoreWithTris_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inr ⟨eIdx, he, Or.inr ⟨i, ?_, rfl⟩⟩
  rw [mhsEdges_getD_eq he]; omega

lemma mhsCore_unique_tc {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {z tc₁ tc₂ : ℕ}
    (h1 : (z, tc₁) ∈ mhsCoreWithTris x) (h2 : (z, tc₂) ∈ mhsCoreWithTris x) :
    tc₁ = tc₂ := by
  have nd := mhsCoreWithTris_nodup hx
  obtain ⟨i₁, hi₁, heq₁⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, heq₂⟩ := List.mem_iff_getElem.mp h2
  have hi1m : i₁ < ((mhsCoreWithTris x).map (·.1)).length := by simpa using hi₁
  have hi2m : i₂ < ((mhsCoreWithTris x).map (·.1)).length := by simpa using hi₂
  have hfst : ((mhsCoreWithTris x).map (·.1))[i₁]'hi1m =
      ((mhsCoreWithTris x).map (·.1))[i₂]'hi2m := by
    rw [List.getElem_map, List.getElem_map, heq₁, heq₂]
  have hi := nd.getElem_inj_iff.mp hfst
  subst hi
  have := heq₁.symm.trans heq₂
  exact (Prod.ext_iff.mp this).2

lemma mhsMain_verts_nodup {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) :
    (mmoToMHSMain x).graph.vertices.Nodup := by
  rw [mmoToMHSMain_def]
  dsimp only
  have ndCore := mhsCoreWithTris_nodup hx
  have ndTri : ((mhsCoreWithTris x).flatMap fun zc =>
      (List.range zc.2).flatMap fun tIdx =>
        [mhsVTriA x zc.1 tIdx, mhsVTriB x zc.1 tIdx, mhsVTriC x zc.1 tIdx]).Nodup := by
    refine nodup_flatMap_of_inj (List.Nodup.of_map (·.1) ndCore) ?_ ?_
    · intro ⟨z, tc⟩ hzc
      have htc := (mhsCoreWithTris_props hx hzc).2.1
      refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
      · intro tIdx ht
        rw [List.mem_range] at ht
        have hrg := mhsVTri_range (z := z) (ht.trans htc)
        refine List.nodup_cons.mpr ⟨fun h => ?_,
          List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> omega
        · simp only [List.mem_singleton] at h
          omega
      · intro t₁ ht₁ t₂ ht₂ hne w hw₁ hw₂
        rw [List.mem_range] at ht₁ ht₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        have hc1 := mhsVTri_code_eq x z t₁
        have hc2 := mhsVTri_code_eq x z t₂
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h
        all_goals
          first
          | (rw [hc1.1, hc2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.1 hne)
          | (rw [hc1.1, hc2.2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.1, hc2.2.2] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.2.1, hc2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.2.1, hc2.2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.1 hne)
          | (rw [hc1.2.1, hc2.2.2] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.2.2, hc2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.2.2, hc2.2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.2 (by omega))
          | (rw [hc1.2.2, hc2.2.2] at h; exact absurd (mhsVTri_inj (ht₁.trans htc)
              (ht₂.trans htc) (by omega) (by omega) h).2.1 hne)
    · intro ⟨z₁, tc₁⟩ hz₁ ⟨z₂, tc₂⟩ hz₂ hne w hw₁ hw₂
      have htc1 := (mhsCoreWithTris_props hx hz₁).2.1
      have htc2 := (mhsCoreWithTris_props hx hz₂).2.1
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        at hw₁ hw₂
      obtain ⟨t₁, ht₁, h1⟩ := hw₁
      obtain ⟨t₂, ht₂, h2⟩ := hw₂
      have hzne : z₁ ≠ z₂ := fun hz => by
        subst hz; exact hne (Prod.ext rfl (mhsCore_unique_tc hx hz₁ hz₂))
      have hc1 := mhsVTri_code_eq x z₁ t₁
      have hc2 := mhsVTri_code_eq x z₂ t₂
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      all_goals
        first
        | (rw [hc1.1, hc2.1] at h; exact hzne (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).1)
        | (rw [hc1.1, hc2.2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.1, hc2.2.2] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.2.1, hc2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.2.1, hc2.2.1] at h; exact hzne (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).1)
        | (rw [hc1.2.1, hc2.2.2] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.2.2, hc2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.2.2, hc2.2.1] at h; exact absurd (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).2.2 (by omega))
        | (rw [hc1.2.2, hc2.2.2] at h; exact hzne (mhsVTri_inj (ht₁.trans htc1)
            (ht₂.trans htc2) (by omega) (by omega) h).1)
  refine List.Nodup.append ndCore ndTri fun w hw1 hw2 => ?_
  simp only [List.mem_map] at hw1
  obtain ⟨⟨z₁, tc₁⟩, hz1, rfl⟩ := hw1
  have hz1_lt := (mhsCoreWithTris_props hx hz1).1
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw2
  obtain ⟨⟨z₂, tc₂⟩, hz2, tIdx, ht, h3⟩ := hw2
  dsimp only at ht h3
  have htc2 := (mhsCoreWithTris_props hx hz2).2.1
  have hrg := mhsVTri_range (z := z₂) (ht.trans htc2)
  rcases h3 with heq | heq | heq <;> omega

lemma mhsCore_vert_mem {x : MinMaxOutdegreeInstance} {z tc : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) :
    z ∈ (mmoToMHSMain x).graph.vertices := by
  rw [mmoToMHSMain_def]
  simp only [List.mem_append, List.mem_map]
  exact Or.inl ⟨(z, tc), hzc, rfl⟩

lemma mhsTri_vert_mem {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    mhsVTriA x z tIdx ∈ (mmoToMHSMain x).graph.vertices ∧
    mhsVTriB x z tIdx ∈ (mmoToMHSMain x).graph.vertices ∧
    mhsVTriC x z tIdx ∈ (mmoToMHSMain x).graph.vertices := by
  rw [mmoToMHSMain_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨Or.inr ⟨(z, tc), hzc, tIdx, ht, Or.inl rfl⟩,
    Or.inr ⟨(z, tc), hzc, tIdx, ht, Or.inr (Or.inl rfl)⟩,
    Or.inr ⟨(z, tc), hzc, tIdx, ht, Or.inr (Or.inr rfl)⟩⟩

lemma mhsMainEdges_props {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {a b : ℕ} (hab : (a, b) ∈ mhsMainEdges x) :
    a < b ∧ a ∈ (mmoToMHSMain x).graph.vertices ∧
    b ∈ (mmoToMHSMain x).graph.vertices := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rw [mhsMainEdges_def] at hab
  dsimp only at hab
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hab
  rcases hab with ((⟨eIdx, he, i, hi, h2⟩ | ⟨u, hu, hpend⟩) | ⟨eIdx, he, hk⟩) |
      ⟨⟨z, tc⟩, hzc, tIdx, ht, h4⟩
  · rw [mhsEdges_getD_eq he] at hi h2
    have hp := mhsEdges_props hx he
    have hrg := mhsVT1_range he (by omega : 0 < 2) (hi.trans hp.2.2.2.2.2.1)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hp.2.2.2.2.2.1)
    rcases h2 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · refine ⟨by have := mhsVOrig_lt hp.1; omega,
        mhsCore_vert_mem (mhsCore_mem_orig hp.1),
        mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) hi)⟩
    · refine ⟨by have := mhsVOrig_lt hp.2.1; omega,
        mhsCore_vert_mem (mhsCore_mem_orig hp.2.1),
        mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) hi)⟩
  · by_cases h4 : 2 * (x.r + 1) < mhsDw x u
    · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range,
        Prod.mk.injEq] at hpend
      obtain ⟨j, hj, rfl, rfl⟩ := hpend
      have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      have hrg := mhsVPend_range hu hjm
      have hu' := mhsVOrig_lt hu
      exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_orig hu),
        mhsCore_vert_mem (mhsCore_mem_pend hu h4 hj)⟩
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hpend
  · rw [mhsEdges_getD_eq he] at hk
    have hp := mhsEdges_props hx he
    have hw := hp.2.2.2.2.2.1
    rcases hk with (⟨i, hi, h⟩ | ⟨i, hi, h⟩) | ⟨i, hi, h⟩
    · have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
      have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
      have hrg2 := mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)
      rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) hi),
          mhsCore_vert_mem (mhsCore_mem_t2_0 he hi)⟩
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) hi),
          mhsCore_vert_mem (mhsCore_mem_t2_0 he hi)⟩
    · have hrg0 := mhsVT1_range he (by omega : 0 < 2)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
      have hrg1 := mhsVT1_range he (by omega : 1 < 2)
        ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
      have hrg2 := mhsVT2_range he (by omega : 1 < 3)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
      rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) (by omega)),
          mhsCore_vert_mem (mhsCore_mem_t2_1 he (by omega))⟩
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) (by omega)),
          mhsCore_vert_mem (mhsCore_mem_t2_1 he (by omega))⟩
    · have hrg0 := mhsVT1_range he (by omega : 0 < 2)
        ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
      have hrg1 := mhsVT1_range he (by omega : 1 < 2)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
      have hrg2 := mhsVT2_range he (by omega : 2 < 3)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
      rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) (by omega)),
          mhsCore_vert_mem (mhsCore_mem_t2_2 he (by omega))⟩
      · exact ⟨by omega, mhsCore_vert_mem (mhsCore_mem_t1 he (by omega) (by omega)),
          mhsCore_vert_mem (mhsCore_mem_t2_2 he (by omega))⟩
  · dsimp only at ht h4
    have hcp := mhsCoreWithTris_props hx hzc
    have hrg := mhsVTri_range (z := z) (ht.trans hcp.2.1)
    have htm := mhsTri_vert_mem hzc ht
    rcases h4 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨by omega, mhsCore_vert_mem hzc, htm.1⟩
    · exact ⟨by omega, htm.1, htm.2.1⟩
    · exact ⟨by omega, htm.1, htm.2.2⟩
    · exact ⟨by omega, htm.2.1, htm.2.2⟩

lemma mhsMain_adj_iff {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (u v : {w // w ∈ (mmoToMHSMain x).graph.vertices}) :
    (mmoToMHSMain x).toSimpleGraph.Adj u v ↔
      (u.val, v.val) ∈ mhsMainEdges x ∨ (v.val, u.val) ∈ mhsMainEdges x := by
  rw [MajorityHarmlessSetInstance.toSimpleGraph_def, Cslib.Complexity.Graph.induced_adj,
    Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
  rintro (hval : u.val = v.val)
  rcases h with h | h
  · have := (mhsMainEdges_props hx h).1; omega
  · have := (mhsMainEdges_props hx h).1; omega

lemma mem_mhsMainEdges_iff {x : MinMaxOutdegreeInstance} {a b : ℕ} :
    (a, b) ∈ mhsMainEdges x ↔
      (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
          (_hi : i < ((mhsEdges x)[eIdx]'he).2),
        (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.1 ∧ b = mhsVT1 x eIdx 0 i) ∨
        (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.2 ∧ b = mhsVT1 x eIdx 1 i)) ∨
      (∃ u < x.graph.distinctVertices.length, 2 * (x.r + 1) < mhsDw x u ∧
        ∃ j < mhsDw x u - x.r, a = mhsVOrig u ∧ b = mhsVPend x u j) ∨
      (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
          (_hi : i < ((mhsEdges x)[eIdx]'he).2),
        (a = mhsVT1 x eIdx 0 i ∧ b = mhsVT2 x eIdx 0 i) ∨
        (a = mhsVT1 x eIdx 1 i ∧ b = mhsVT2 x eIdx 0 i)) ∨
      (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
          (_hi : i + 1 < ((mhsEdges x)[eIdx]'he).2),
        (a = mhsVT1 x eIdx 0 i ∧ b = mhsVT2 x eIdx 1 i) ∨
        (a = mhsVT1 x eIdx 1 (i + 1) ∧ b = mhsVT2 x eIdx 1 i)) ∨
      (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
          (_hi : i + 1 < ((mhsEdges x)[eIdx]'he).2),
        (a = mhsVT1 x eIdx 0 (i + 1) ∧ b = mhsVT2 x eIdx 2 i) ∨
        (a = mhsVT1 x eIdx 1 i ∧ b = mhsVT2 x eIdx 2 i)) ∨
      (∃ (z tc : ℕ), (z, tc) ∈ mhsCoreWithTris x ∧ ∃ tIdx < tc,
        (a = z ∧ b = mhsVTriA x z tIdx) ∨
        (a = mhsVTriA x z tIdx ∧ b = mhsVTriB x z tIdx) ∨
        (a = mhsVTriA x z tIdx ∧ b = mhsVTriC x z tIdx) ∨
        (a = mhsVTriB x z tIdx ∧ b = mhsVTriC x z tIdx)) := by
  rw [mhsMainEdges_def]
  dsimp only
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (((⟨eIdx, he, i, hi, h⟩ | ⟨u, hu, hpend⟩) | ⟨eIdx, he, hk⟩) |
        ⟨⟨z, tc⟩, hzc, tIdx, ht, h⟩)
    · rw [mhsEdges_getD_eq he] at hi h
      exact Or.inl ⟨eIdx, he, i, hi, h⟩
    · by_cases h4 : 2 * (x.r + 1) < mhsDw x u
      · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hpend
        obtain ⟨j, hj, ha, hb⟩ := hpend
        exact Or.inr (Or.inl ⟨u, hu, h4, j, hj, ha.symm, hb.symm⟩)
      · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hpend
    · rw [mhsEdges_getD_eq he] at hk
      rcases hk with (⟨i, hi, h⟩ | ⟨i, hi, h⟩) | ⟨i, hi, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, by omega, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, by omega, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, tc, hzc, tIdx, ht, h⟩))))
  · rintro (⟨eIdx, he, i, hi, h⟩ |
        ⟨u, hu, h4, j, hj, ha, hb⟩ |
        ⟨eIdx, he, i, hi, h⟩ |
        ⟨eIdx, he, i, hi, h⟩ |
        ⟨eIdx, he, i, hi, h⟩ |
        ⟨z, tc, hzc, tIdx, ht, h⟩)
    · refine Or.inl (Or.inl (Or.inl ⟨eIdx, he, ?_⟩))
      rw [mhsEdges_getD_eq he]
      exact ⟨i, hi, h⟩
    · refine Or.inl (Or.inl (Or.inr ⟨u, hu, ?_⟩))
      simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨j, hj, ha.symm, hb.symm⟩
    · refine Or.inl (Or.inr ⟨eIdx, he, Or.inl (Or.inl ?_)⟩)
      rw [mhsEdges_getD_eq he]; exact ⟨i, hi, h⟩
    · refine Or.inl (Or.inr ⟨eIdx, he, Or.inl (Or.inr ?_)⟩)
      rw [mhsEdges_getD_eq he]; exact ⟨i, by omega, h⟩
    · refine Or.inl (Or.inr ⟨eIdx, he, Or.inr ?_⟩)
      rw [mhsEdges_getD_eq he]; exact ⟨i, by omega, h⟩
    · exact Or.inr ⟨(z, tc), hzc, tIdx, ht, h⟩

end VerticesAndEdges

section NeighborsAndDegrees

/-- Declared vertex subtype of the reduced Majority Harmless Set instance `mmoToMHSMain x`. -/
abbrev MhsVert (x : MinMaxOutdegreeInstance) : Type :=
  {w // w ∈ (mmoToMHSMain x).graph.vertices}

/-- Lift original vertex index `u` into `MhsVert x`. -/
@[expose] def mhsMkOrig {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) : MhsVert x :=
  ⟨mhsVOrig u, mhsCore_vert_mem (mhsCore_mem_orig hu)⟩

/-- Lift pendant vertex `(u, j)` into `MhsVert x`. -/
@[expose] def mhsMkPend {x : MinMaxOutdegreeInstance} {u j : ℕ}
    (hu : u < x.graph.distinctVertices.length) (h4 : 2 * (x.r + 1) < mhsDw x u)
    (hj : j < mhsDw x u - x.r) : MhsVert x :=
  ⟨mhsVPend x u j, mhsCore_vert_mem (mhsCore_mem_pend hu h4 hj)⟩

/-- Lift orientation-choice vertex `t₁(eIdx, side, i)` into `MhsVert x`. -/
@[expose] def mhsMkT1 {x : MinMaxOutdegreeInstance} {eIdx side i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) : MhsVert x :=
  ⟨mhsVT1 x eIdx side i, mhsCore_vert_mem (mhsCore_mem_t1 he hs hi)⟩

/-- Lift `t₂` vertex `(eIdx, 0, i)` into `MhsVert x`. -/
@[expose] def mhsMkT2_0 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i < ((mhsEdges x)[eIdx]'he).2) : MhsVert x :=
  ⟨mhsVT2 x eIdx 0 i, mhsCore_vert_mem (mhsCore_mem_t2_0 he hi)⟩

/-- Lift `t₂` vertex `(eIdx, 1, i)` into `MhsVert x`. -/
@[expose] def mhsMkT2_1 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) : MhsVert x :=
  ⟨mhsVT2 x eIdx 1 i, mhsCore_vert_mem (mhsCore_mem_t2_1 he hi)⟩

/-- Lift `t₂` vertex `(eIdx, 2, i)` into `MhsVert x`. -/
@[expose] def mhsMkT2_2 {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) : MhsVert x :=
  ⟨mhsVT2 x eIdx 2 i, mhsCore_vert_mem (mhsCore_mem_t2_2 he hi)⟩

/-- Lift triangle `A`-vertex `(z, tIdx)` into `MhsVert x`. -/
@[expose] def mhsMkTriA {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) : MhsVert x :=
  ⟨mhsVTriA x z tIdx, (mhsTri_vert_mem hzc ht).1⟩

/-- Lift triangle `B`-vertex `(z, tIdx)` into `MhsVert x`. -/
@[expose] def mhsMkTriB {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) : MhsVert x :=
  ⟨mhsVTriB x z tIdx, (mhsTri_vert_mem hzc ht).2.1⟩

/-- Lift triangle `C`-vertex `(z, tIdx)` into `MhsVert x`. -/
@[expose] def mhsMkTriC {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) : MhsVert x :=
  ⟨mhsVTriC x z tIdx, (mhsTri_vert_mem hzc ht).2.2⟩

lemma mhsMainEdges_ge_offTri {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {a b : ℕ} (hab : (a, b) ∈ mhsMainEdges x)
    (hge : mhsOffTri x ≤ a ∨ mhsOffTri x ≤ b) :
    ∃ z tc, (z, tc) ∈ mhsCoreWithTris x ∧ ∃ tIdx < tc,
      (a = z ∧ b = mhsVTriA x z tIdx) ∨
      (a = mhsVTriA x z tIdx ∧ b = mhsVTriB x z tIdx) ∨
      (a = mhsVTriA x z tIdx ∧ b = mhsVTriC x z tIdx) ∨
      (a = mhsVTriB x z tIdx ∧ b = mhsVTriC x z tIdx) := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rcases mem_mhsMainEdges_iff.mp hab with
    ⟨eIdx, he, i, hi, h⟩ | ⟨u, hu, _, j, hj, ha, hb⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨z, tc, hzc, tIdx, ht, h⟩
  · have hp := mhsEdges_props hx he
    have hw := hp.2.2.2.2.2.1
    have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := mhsVOrig_lt hp.1; omega
    · have := mhsVOrig_lt hp.2.1; omega
  · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
    have hrg := mhsVPend_range hu hjm
    have hlt := mhsVOrig_lt hu
    rw [ha, hb] at hge
    simp only [mhsVOrig_def] at hlt hge
    omega
  · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
    have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
    have hrg2 := mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
    have hrg0 := mhsVT1_range he (by omega : 0 < 2) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2)
      ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
    have hrg2 := mhsVT2_range he (by omega : 1 < 3) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
    have hrg0 := mhsVT1_range he (by omega : 0 < 2)
      ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    have hrg2 := mhsVT2_range he (by omega : 2 < 3) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · exact ⟨z, tc, hzc, tIdx, ht, h⟩

lemma mhs_triB_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {z tc tIdx : ℕ} (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriB hzc ht) =
      {mhsMkTriA hzc ht, mhsMkTriC hzc ht} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriB hzc ht) = 2 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkTriB hzc ht) = 1 := by
  classical
  have hcp := mhsCoreWithTris_props hx hzc
  have htc := hcp.2.1
  have hrg := mhsVTri_range (z := z) (ht.trans htc)
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriB hzc ht) =
      {mhsMkTriA hzc ht, mhsMkTriC hzc ht} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inl (by change mhsOffTri x ≤ mhsVTriB x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hz_lt' := (mhsCoreWithTris_props hx hzc').1
        have hrg' := mhsVTri_range (z := z') (ht'.trans htc')
        have hcb := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩
        · change mhsVTriB x z tIdx = z' at ha; omega
        · change mhsVTriB x z tIdx = mhsVTriA x z' t' at ha
          rw [hcb.2.1, hc'.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
        · change mhsVTriB x z tIdx = mhsVTriA x z' t' at ha
          rw [hcb.2.1, hc'.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
        · change mhsVTriB x z tIdx = mhsVTriB x z' t' at ha
          rw [hcb.2.1, hc'.2.1] at ha
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha
          exact Or.inr hb
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inr (by change mhsOffTri x ≤ mhsVTriB x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hcb := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
        · change mhsVTriB x z tIdx = mhsVTriA x z' t' at hb
          rw [hcb.2.1, hc'.1] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriB x z tIdx = mhsVTriB x z' t' at hb
          rw [hcb.2.1, hc'.2.1] at hb
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb
          exact Or.inl ha
        · change mhsVTriB x z tIdx = mhsVTriC x z' t' at hb
          rw [hcb.2.1, hc'.2.2] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriB x z tIdx = mhsVTriC x z' t' at hb
          rw [hcb.2.1, hc'.2.2] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
    · rintro (hw | hw)
      · right; rw [hw]
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inl ⟨rfl,
            rfl⟩)⟩)))))
      · left; rw [hw]
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, tc, hzc, tIdx, ht,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)))))
  have hne : mhsMkTriA hzc ht ≠ mhsMkTriC hzc ht := fun h => by
    have := congrArg Subtype.val h
    change mhsVTriA x z tIdx = mhsVTriC x z tIdx at this
    omega
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriB hzc ht) = 2 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkTriB hzc ht)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst = 2 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']

lemma mhs_triC_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {z tc tIdx : ℕ} (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriC hzc ht) =
      {mhsMkTriA hzc ht, mhsMkTriB hzc ht} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriC hzc ht) = 2 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkTriC hzc ht) = 1 := by
  classical
  have hcp := mhsCoreWithTris_props hx hzc
  have htc := hcp.2.1
  have hrg := mhsVTri_range (z := z) (ht.trans htc)
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriC hzc ht) =
      {mhsMkTriA hzc ht, mhsMkTriB hzc ht} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inl (by change mhsOffTri x ≤ mhsVTriC x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hz_lt' := (mhsCoreWithTris_props hx hzc').1
        have hcb := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · change mhsVTriC x z tIdx = z' at ha; omega
        · change mhsVTriC x z tIdx = mhsVTriA x z' t' at ha
          rw [hcb.2.2, hc'.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
        · change mhsVTriC x z tIdx = mhsVTriA x z' t' at ha
          rw [hcb.2.2, hc'.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
        · change mhsVTriC x z tIdx = mhsVTriB x z' t' at ha
          rw [hcb.2.2, hc'.2.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inr (by change mhsOffTri x ≤ mhsVTriC x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hcb := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · change mhsVTriC x z tIdx = mhsVTriA x z' t' at hb
          rw [hcb.2.2, hc'.1] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriC x z tIdx = mhsVTriB x z' t' at hb
          rw [hcb.2.2, hc'.2.1] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriC x z tIdx = mhsVTriC x z' t' at hb
          rw [hcb.2.2, hc'.2.2] at hb
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb
          exact Or.inl ha
        · change mhsVTriC x z tIdx = mhsVTriC x z' t' at hb
          rw [hcb.2.2, hc'.2.2] at hb
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb
          exact Or.inr ha
    · rintro (hw | hw)
      · right; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))))
      · right; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)))))
  have hne : mhsMkTriA hzc ht ≠ mhsMkTriB hzc ht := fun h => by
    have := congrArg Subtype.val h
    change mhsVTriA x z tIdx = mhsVTriB x z tIdx at this
    omega
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriC hzc ht) = 2 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkTriC hzc ht)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst = 2 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']

lemma mhs_triA_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {z tc tIdx : ℕ} (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriA hzc ht) =
      {⟨z, mhsCore_vert_mem hzc⟩, mhsMkTriB hzc ht, mhsMkTriC hzc ht} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriA hzc ht) = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkTriA hzc ht) = 2 := by
  classical
  have hcp := mhsCoreWithTris_props hx hzc
  have hz_lt := hcp.1
  have htc := hcp.2.1
  have hrg := mhsVTri_range (z := z) (ht.trans htc)
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkTriA hzc ht) =
      {⟨z, mhsCore_vert_mem hzc⟩, mhsMkTriB hzc ht, mhsMkTriC hzc ht} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inl (by change mhsOffTri x ≤ mhsVTriA x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hz_lt' := (mhsCoreWithTris_props hx hzc').1
        have hca := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, _⟩
        · change mhsVTriA x z tIdx = z' at ha; omega
        · change mhsVTriA x z tIdx = mhsVTriA x z' t' at ha
          rw [hca.1, hc'.1] at ha
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha
          exact Or.inr (Or.inl hb)
        · change mhsVTriA x z tIdx = mhsVTriA x z' t' at ha
          rw [hca.1, hc'.1] at ha
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha
          exact Or.inr (Or.inr hb)
        · change mhsVTriA x z tIdx = mhsVTriB x z' t' at ha
          rw [hca.1, hc'.2.1] at ha
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) ha).2.2 (by omega)
      · obtain ⟨z', tc', hzc', t', ht', h⟩ :=
          mhsMainEdges_ge_offTri hx hab (Or.inr (by change mhsOffTri x ≤ mhsVTriA x z tIdx; omega))
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hca := mhsVTri_code_eq x z tIdx
        have hc' := mhsVTri_code_eq x z' t'
        rcases h with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
        · change mhsVTriA x z tIdx = mhsVTriA x z' t' at hb
          rw [hca.1, hc'.1] at hb
          obtain ⟨rfl, rfl, _⟩ := mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb
          exact Or.inl ha
        · change mhsVTriA x z tIdx = mhsVTriB x z' t' at hb
          rw [hca.1, hc'.2.1] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriA x z tIdx = mhsVTriC x z' t' at hb
          rw [hca.1, hc'.2.2] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
        · change mhsVTriA x z tIdx = mhsVTriC x z' t' at hb
          rw [hca.1, hc'.2.2] at hb
          exact absurd (mhsVTri_inj (ht.trans htc) (ht'.trans htc')
            (by omega) (by omega) hb).2.2 (by omega)
    · rintro (hw | hw | hw)
      · right; rw [hw]
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, tc, hzc, tIdx, ht, Or.inl ⟨rfl, rfl⟩⟩)))))
      · left; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))))
      · left; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))))
  have h1 : (⟨z, mhsCore_vert_mem hzc⟩ : MhsVert x) ∉
      ({mhsMkTriB hzc ht, mhsMkTriC hzc ht} : Finset (MhsVert x)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    dsimp only [mhsMkTriB, mhsMkTriC]
    rintro (h | h) <;> omega
  have h2 : mhsMkTriB hzc ht ≠ mhsMkTriC hzc ht := fun h => by
    have := congrArg Subtype.val h
    change mhsVTriB x z tIdx = mhsVTriC x z tIdx at this
    omega
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkTriA hzc ht) = 3 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem h1,
      Finset.card_pair h2]
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkTriA hzc ht)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst = 3 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']

lemma mhs_pend_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {u j : ℕ} (hu : u < x.graph.distinctVertices.length) (h4 : 2 * (x.r + 1) < mhsDw x u)
    (hj : j < mhsDw x u - x.r) :
    let hzc := mhsCore_mem_pend hu h4 hj
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkPend hu h4 hj) =
      {mhsMkOrig hu, mhsMkTriA hzc (by omega : 0 < 2),
       mhsMkTriA hzc (by omega : 1 < 2)} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkPend hu h4 hj) = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkPend hu h4 hj) = 2 := by
  classical
  intro hzc
  have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
  have hrg := mhsVPend_range hu hjm
  have hu' := mhsVOrig_lt hu
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkPend hu h4 hj) =
      {mhsMkOrig hu, mhsMkTriA hzc (by omega : 0 < 2),
       mhsMkTriA hzc (by omega : 1 < 2)} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · rcases mem_mhsMainEdges_iff.mp hab with
          ⟨eIdx, he, i, hi, h⟩ | ⟨u', hu', _, j', _, ha, _⟩ |
          ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
          ⟨eIdx, he, i, hi, h⟩ | ⟨z', tc', hzc', t', ht', h⟩
        · have hp := mhsEdges_props hx he
          have hw := hp.2.2.2.2.2.1
          have := mhsVOrig_lt hp.1
          have := mhsVOrig_lt hp.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> change mhsVPend x u j = _ at ha <;> omega
        · change mhsVPend x u j = mhsVOrig u' at ha
          have := mhsVOrig_lt hu'; omega
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> change mhsVPend x u j = _ at ha <;> omega
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2)
            ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2)
            ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> change mhsVPend x u j = _ at ha <;> omega
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2)
            ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2)
            ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> change mhsVPend x u j = _ at ha <;> omega
        · have htc' := (mhsCoreWithTris_props hx hzc').2.1
          have hrg' := mhsVTri_range (z := z') (ht'.trans htc')
          rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
          · change mhsVPend x u j = z' at ha
            subst ha
            have htc2 : tc' = 2 := mhsCore_unique_tc hx hzc' hzc
            subst htc2
            rcases (by omega : t' = 0 ∨ t' = 1) with rfl | rfl
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr hb)
          · change mhsVPend x u j = mhsVTriA x z' t' at ha; omega
          · change mhsVPend x u j = mhsVTriA x z' t' at ha; omega
          · change mhsVPend x u j = mhsVTriB x z' t' at ha; omega
      · rcases mem_mhsMainEdges_iff.mp hab with
          ⟨eIdx, he, i, hi, h⟩ | ⟨u', hu', _, j', hj', ha, hb⟩ |
          ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
          ⟨eIdx, he, i, hi, h⟩ | ⟨z', tc', hzc', t', ht', h⟩
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVPend x u j = _ at hb <;> omega
        · change mhsVPend x u j = mhsVPend x u' j' at hb
          have hjm' : j' < mhsDMax x := by have := mhsDw_lt_dMax x u'; omega
          obtain ⟨rfl, rfl⟩ := mhsVPend_inj hjm hjm' hb
          exact Or.inl ha
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg2 := mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVPend x u j = _ at hb <;> omega
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg2 := mhsVT2_range he (by omega : 1 < 3)
            ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVPend x u j = _ at hb <;> omega
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg2 := mhsVT2_range he (by omega : 2 < 3)
            ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVPend x u j = _ at hb <;> omega
        · have htc' := (mhsCoreWithTris_props hx hzc').2.1
          have hrg' := mhsVTri_range (z := z') (ht'.trans htc')
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            change mhsVPend x u j = _ at hb <;> omega
    · rintro (hw | hw | hw)
      · right; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inl ⟨u, hu, h4, j, hj, rfl, rfl⟩))
      · left; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVPend x u j, 2, hzc, 0, by omega, Or.inl ⟨rfl, rfl⟩⟩)))))
      · left; rw [hw]
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVPend x u j, 2, hzc, 1, by omega, Or.inl ⟨rfl, rfl⟩⟩)))))
  have hrg0 := mhsVTri_range (z := mhsVPend x u j) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
  have hrg1 := mhsVTri_range (z := mhsVPend x u j) (by rw [mhsTriCap_def]; omega : 1 < mhsTriCap x)
  have h1 : mhsMkOrig hu ∉ ({mhsMkTriA hzc (by omega : 0 < 2),
      mhsMkTriA hzc (by omega : 1 < 2)} : Finset (MhsVert x)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    dsimp only [mhsMkOrig, mhsMkTriA]
    rintro (h | h) <;> omega
  have h2 : mhsMkTriA hzc (by omega : 0 < 2) ≠ mhsMkTriA hzc (by omega : 1 < 2) := fun h => by
    have := congrArg Subtype.val h
    simp only [mhsMkTriA, mhsVTriA_def] at this
    omega
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkPend hu h4 hj) = 3 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem h1,
      Finset.card_pair h2]
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkPend hu h4 hj)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst = 3 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']

lemma mhsMainEdges_t2 {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {a b : ℕ} (hab : (a, b) ∈ mhsMainEdges x)
    (hin : (mhsOffT2 x ≤ a ∧ a < mhsOffPend x) ∨ (mhsOffT2 x ≤ b ∧ b < mhsOffPend x)) :
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (_hi : i < ((mhsEdges x)[eIdx]'he).2),
      (a = mhsVT1 x eIdx 0 i ∧ b = mhsVT2 x eIdx 0 i) ∨
      (a = mhsVT1 x eIdx 1 i ∧ b = mhsVT2 x eIdx 0 i)) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (_hi : i + 1 < ((mhsEdges x)[eIdx]'he).2),
      (a = mhsVT1 x eIdx 0 i ∧ b = mhsVT2 x eIdx 1 i) ∨
      (a = mhsVT1 x eIdx 1 (i + 1) ∧ b = mhsVT2 x eIdx 1 i)) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (_hi : i + 1 < ((mhsEdges x)[eIdx]'he).2),
      (a = mhsVT1 x eIdx 0 (i + 1) ∧ b = mhsVT2 x eIdx 2 i) ∨
      (a = mhsVT1 x eIdx 1 i ∧ b = mhsVT2 x eIdx 2 i)) ∨
    (∃ tc, (a, tc) ∈ mhsCoreWithTris x ∧ b = mhsVTriA x a 0 ∧ 1 = tc ∧
      mhsOffT2 x ≤ a ∧ a < mhsOffPend x) := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rcases mem_mhsMainEdges_iff.mp hab with
    ⟨eIdx, he, i, hi, h⟩ | ⟨u, hu, _, j, hj, ha, hb⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨z, tc, hzc, tIdx, ht, h⟩
  · have hp := mhsEdges_props hx he
    have hw := hp.2.2.2.2.2.1
    have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
    have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := mhsVOrig_lt hp.1; omega
    · have := mhsVOrig_lt hp.2.1; omega
  · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
    have hrg := mhsVPend_range hu hjm
    have := mhsVOrig_lt hu
    rw [ha, hb] at hin
    omega
  · exact Or.inl ⟨eIdx, he, i, hi, h⟩
  · exact Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩))
  · have hcp := mhsCoreWithTris_props hx hzc
    have hrg := mhsVTri_range (z := z) (ht.trans hcp.2.1)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha_t2 : mhsOffT2 x ≤ a ∧ a < mhsOffPend x := by omega
      have htc1 : tc = 1 := by
        rcases hcp.2.2 with ⟨u', hu', hza⟩ | ⟨u', hu', _, j, _, hza, _⟩ |
            ⟨e, he', s, _, i, hi', hza, _⟩ | ⟨e, _, k, _, i, hza, htc, _⟩
        · have := mhsVOrig_lt hu'; rw [hza] at ha_t2; omega
        · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u'; omega
          have := mhsVPend_range hu' hjm; rw [hza] at ha_t2; omega
        · have hrg1 := mhsVT1_range he' (by assumption)
            (hi'.trans (mhsEdges_props hx he').2.2.2.2.2.1)
          rw [hza] at ha_t2; omega
        · exact htc
      subst htc1
      have ht0 : tIdx = 0 := by omega
      subst ht0
      exact Or.inr (Or.inr (Or.inr ⟨1, hzc, rfl, rfl, ha_t2⟩))
    · omega
    · omega
    · omega

private lemma mhs_t2_card_three {x : MinMaxOutdegreeInstance}
    [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {v v1 v2 v3 : MhsVert x}
    (h12 : v1.val < v2.val) (h23 : v2.val < v3.val)
    (hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset v =
      ({v1, v2, v3} : Finset (MhsVert x))) :
    (mmoToMHSMain x).toSimpleGraph.degree v = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph v = 2 := by
  classical
  have h1 : v1 ∉ ({v2, v3} : Finset (MhsVert x)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    rintro (h | h) <;> omega
  have h2 : v2 ≠ v3 := fun h => by have := congrArg Subtype.val h; omega
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree v = 3 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem h1,
      Finset.card_pair h2]
  refine ⟨hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet v),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst = 3 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']

private lemma mhs_t2_left_tri {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {eIdx k i : ℕ} (he : eIdx < (mhsEdges x).length) (hk : k < 3) (hi : i < mhsWMax x)
    {w : ℕ} (hab : (mhsVT2 x eIdx k i, w) ∈ mhsMainEdges x)
    (_hzc : (mhsVT2 x eIdx k i, 1) ∈ mhsCoreWithTris x) :
    w = mhsVTriA x (mhsVT2 x eIdx k i) 0 := by
  have hrg2 := mhsVT2_range he hk hi
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rcases mhsMainEdges_t2 hx hab (Or.inl hrg2) with
    ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨_, _, hb, _⟩
  · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := mhsVT1_range he' (by omega : 0 < 2) (hi'.trans hw'); omega
    · have := mhsVT1_range he' (by omega : 1 < 2) (hi'.trans hw'); omega
  · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := mhsVT1_range he' (by omega : 0 < 2)
        ((by omega : i' < (mhsEdges x)[e'].2).trans hw'); omega
    · have := mhsVT1_range he' (by omega : 1 < 2)
        ((by omega : i' + 1 < (mhsEdges x)[e'].2).trans hw'); omega
  · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := mhsVT1_range he' (by omega : 0 < 2)
        ((by omega : i' + 1 < (mhsEdges x)[e'].2).trans hw'); omega
    · have := mhsVT1_range he' (by omega : 1 < 2)
        ((by omega : i' < (mhsEdges x)[e'].2).trans hw'); omega
  · exact hb

lemma mhs_t2_0_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {eIdx i : ℕ} (he : eIdx < (mhsEdges x).length) (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    let hzc := mhsCore_mem_t2_0 he hi
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_0 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) hi, mhsMkT1 he (by omega : 1 < 2) hi,
       mhsMkTriA hzc (by omega : 0 < 1)} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkT2_0 he hi) = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkT2_0 he hi) = 2 := by
  classical
  intro hzc
  have hw := (mhsEdges_props hx he).2.2.2.2.2.1
  have hrg2 := mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_0 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) hi, mhsMkT1 he (by omega : 1 < 2) hi,
       mhsMkTriA hzc (by omega : 0 < 1)} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · exact Or.inr (Or.inr (mhs_t2_left_tri hx he (by omega) (hi.trans hw) hab hzc))
      · rcases mhsMainEdges_t2 hx hab (Or.inr hrg2) with
          ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨_, _, hb, _⟩
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · change mhsVT2 x eIdx 0 i = mhsVT2 x e' 0 i' at hb
            obtain ⟨rfl, _, rfl⟩ :=
              mhsVT2_inj (by omega) (by omega) (hi.trans hw) (hi'.trans hw') hb
            exact Or.inl ha
          · change mhsVT2 x eIdx 0 i = mhsVT2 x e' 0 i' at hb
            obtain ⟨rfl, _, rfl⟩ :=
              mhsVT2_inj (by omega) (by omega) (hi.trans hw) (hi'.trans hw') hb
            exact Or.inr (Or.inl ha)
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 0 i = mhsVT2 x e' 1 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega) (hi.trans hw)
                ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
              omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 0 i = mhsVT2 x e' 2 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega) (hi.trans hw)
                ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
              omega
        · have hrgT := mhsVTri_range (z := w.val) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
          change mhsVT2 x eIdx 0 i = _ at hb; omega
    · rintro (hw' | hw' | hw')
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨rfl,
          rfl⟩⟩)))
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨rfl,
          rfl⟩⟩)))
      · left; rw [hw']
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVT2 x eIdx 0 i, 1, hzc, 0, by omega, Or.inl ⟨rfl, rfl⟩⟩)))))
  have h12 : (mhsMkT1 he (by omega : 0 < 2) hi).val < (mhsMkT1 he (by omega : 1 < 2) hi).val := by
    change mhsVT1 x eIdx 0 i < mhsVT1 x eIdx 1 i
    have hiw := hi.trans hw
    simp only [mhsVT1_def]; nlinarith
  have h23 : (mhsMkT1 he (by omega : 1 < 2) hi).val < (mhsMkTriA hzc (by omega : 0 < 1)).val := by
    have hrgT := mhsVTri_range (z :=
      mhsVT2 x eIdx 0 i) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
    have := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
    change mhsVT1 x eIdx 1 i < mhsVTriA x (mhsVT2 x eIdx 0 i) 0
    omega
  exact ⟨hnbr, mhs_t2_card_three h12 h23 hnbr⟩

lemma mhs_t2_1_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {eIdx i : ℕ} (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    let hzc := mhsCore_mem_t2_1 he hi
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_1 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) (i := i) (by omega),
       mhsMkT1 he (by omega : 1 < 2) (i := i + 1) (by omega),
       mhsMkTriA hzc (by omega : 0 < 1)} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkT2_1 he hi) = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkT2_1 he hi) = 2 := by
  classical
  intro hzc
  have hw := (mhsEdges_props hx he).2.2.2.2.2.1
  have hrg2 := mhsVT2_range he (by omega : 1 < 3) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_1 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) (i := i) (by omega),
       mhsMkT1 he (by omega : 1 < 2) (i := i + 1) (by omega),
       mhsMkTriA hzc (by omega : 0 < 1)} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · exact Or.inr (Or.inr (mhs_t2_left_tri hx he (by omega)
          ((by omega : i < (mhsEdges x)[eIdx].2).trans hw) hab hzc))
      · rcases mhsMainEdges_t2 hx hab (Or.inr hrg2) with
          ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨_, _, hb, _⟩
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 1 i = mhsVT2 x e' 0 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega)
                ((by omega : i < (mhsEdges x)[eIdx].2).trans hw) (hi'.trans hw') hb
              omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · change mhsVT2 x eIdx 1 i = mhsVT2 x e' 1 i' at hb
            obtain ⟨rfl, _, rfl⟩ := mhsVT2_inj (by omega) (by omega)
              ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
            exact Or.inl ha
          · change mhsVT2 x eIdx 1 i = mhsVT2 x e' 1 i' at hb
            obtain ⟨rfl, _, rfl⟩ := mhsVT2_inj (by omega) (by omega)
              ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
            exact Or.inr (Or.inl ha)
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 1 i = mhsVT2 x e' 2 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega)
                ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
                ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
              omega
        · have hrgT := mhsVTri_range (z := w.val) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
          change mhsVT2 x eIdx 1 i = _ at hb; omega
    · rintro (hw' | hw' | hw')
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨rfl, rfl⟩⟩))))
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨rfl, rfl⟩⟩))))
      · left; rw [hw']
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVT2 x eIdx 1 i, 1, hzc, 0, by omega, Or.inl ⟨rfl, rfl⟩⟩)))))
  have h12 : (mhsMkT1 he (by omega : 0 < 2) (i := i) (by omega)).val <
      (mhsMkT1 he (by omega : 1 < 2) (i := i + 1) (by omega)).val := by
    change mhsVT1 x eIdx 0 i < mhsVT1 x eIdx 1 (i + 1)
    have hiw : i + 1 < mhsWMax x := (by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw
    simp only [mhsVT1_def]; nlinarith
  have h23 : (mhsMkT1 he (by omega : 1 < 2) (i := i + 1) (by omega)).val <
      (mhsMkTriA hzc (by omega : 0 < 1)).val := by
    have hrgT := mhsVTri_range (z :=
      mhsVT2 x eIdx 1 i) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
    have := mhsVT1_range he (by omega : 1 < 2) ((by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw)
    change mhsVT1 x eIdx 1 (i + 1) < mhsVTriA x (mhsVT2 x eIdx 1 i) 0
    omega
  exact ⟨hnbr, mhs_t2_card_three h12 h23 hnbr⟩

lemma mhs_t2_2_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {eIdx i : ℕ} (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    let hzc := mhsCore_mem_t2_2 he hi
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_2 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) (i := i + 1) (by omega),
       mhsMkT1 he (by omega : 1 < 2) (i := i) (by omega),
       mhsMkTriA hzc (by omega : 0 < 1)} ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkT2_2 he hi) = 3 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkT2_2 he hi) = 2 := by
  classical
  intro hzc
  have hw := (mhsEdges_props hx he).2.2.2.2.2.1
  have hrg2 := mhsVT2_range he (by omega : 2 < 3) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT2_2 he hi) =
      {mhsMkT1 he (by omega : 0 < 2) (i := i + 1) (by omega),
       mhsMkT1 he (by omega : 1 < 2) (i := i) (by omega),
       mhsMkTriA hzc (by omega : 0 < 1)} := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    constructor
    · rintro (hab | hab)
      · exact Or.inr (Or.inr (mhs_t2_left_tri hx he (by omega)
          ((by omega : i < (mhsEdges x)[eIdx].2).trans hw) hab hzc))
      · rcases mhsMainEdges_t2 hx hab (Or.inr hrg2) with
          ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨_, _, hb, _⟩
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 2 i = mhsVT2 x e' 0 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega)
                ((by omega : i < (mhsEdges x)[eIdx].2).trans hw) (hi'.trans hw') hb
              omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            · change mhsVT2 x eIdx 2 i = mhsVT2 x e' 1 i' at hb
              have hinj := mhsVT2_inj (by omega) (by omega)
                ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
                ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
              omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · change mhsVT2 x eIdx 2 i = mhsVT2 x e' 2 i' at hb
            obtain ⟨rfl, _, rfl⟩ := mhsVT2_inj (by omega) (by omega)
              ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
            exact Or.inl ha
          · change mhsVT2 x eIdx 2 i = mhsVT2 x e' 2 i' at hb
            obtain ⟨rfl, _, rfl⟩ := mhsVT2_inj (by omega) (by omega)
              ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') hb
            exact Or.inr (Or.inl ha)
        · have hrgT := mhsVTri_range (z := w.val) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
          change mhsVT2 x eIdx 2 i = _ at hb; omega
    · rintro (hw' | hw' | hw')
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨rfl, rfl⟩⟩)))))
      · right; rw [hw']
        exact mem_mhsMainEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨rfl, rfl⟩⟩)))))
      · left; rw [hw']
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVT2 x eIdx 2 i, 1, hzc, 0, by omega, Or.inl ⟨rfl, rfl⟩⟩)))))
  have h12 : (mhsMkT1 he (by omega : 0 < 2) (i := i + 1) (by omega)).val <
      (mhsMkT1 he (by omega : 1 < 2) (i := i) (by omega)).val := by
    change mhsVT1 x eIdx 0 (i + 1) < mhsVT1 x eIdx 1 i
    have hiw : i + 1 < mhsWMax x := (by omega : i + 1 < (mhsEdges x)[eIdx].2).trans hw
    simp only [mhsVT1_def]; nlinarith
  have h23 : (mhsMkT1 he (by omega : 1 < 2) (i := i) (by omega)).val <
      (mhsMkTriA hzc (by omega : 0 < 1)).val := by
    have hrgT := mhsVTri_range (z :=
      mhsVT2 x eIdx 2 i) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
    have := mhsVT1_range he (by omega : 1 < 2) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    change mhsVT1 x eIdx 1 i < mhsVTriA x (mhsVT2 x eIdx 2 i) 0
    omega
  exact ⟨hnbr, mhs_t2_card_three h12 h23 hnbr⟩

end NeighborsAndDegrees

section EquationLemmas

/-- Equation lemma for `mhsMkOrig`. -/
theorem mhsMkOrig_def {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) :
    mhsMkOrig hu = ⟨mhsVOrig u, mhsCore_vert_mem (mhsCore_mem_orig hu)⟩ := rfl

/-- Equation lemma for `mhsMkPend`. -/
theorem mhsMkPend_def {x : MinMaxOutdegreeInstance} {u j : ℕ}
    (hu : u < x.graph.distinctVertices.length) (h4 : 2 * (x.r + 1) < mhsDw x u)
    (hj : j < mhsDw x u - x.r) :
    mhsMkPend hu h4 hj = ⟨mhsVPend x u j, mhsCore_vert_mem (mhsCore_mem_pend hu h4 hj)⟩ := rfl

/-- Equation lemma for `mhsMkT1`. -/
theorem mhsMkT1_def {x : MinMaxOutdegreeInstance} {eIdx side i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    mhsMkT1 he hs hi = ⟨mhsVT1 x eIdx side i, mhsCore_vert_mem (mhsCore_mem_t1 he hs hi)⟩ := rfl

/-- Equation lemma for `mhsMkT2_0`. -/
theorem mhsMkT2_0_def {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    mhsMkT2_0 he hi = ⟨mhsVT2 x eIdx 0 i, mhsCore_vert_mem (mhsCore_mem_t2_0 he hi)⟩ := rfl

/-- Equation lemma for `mhsMkT2_1`. -/
theorem mhsMkT2_1_def {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    mhsMkT2_1 he hi = ⟨mhsVT2 x eIdx 1 i, mhsCore_vert_mem (mhsCore_mem_t2_1 he hi)⟩ := rfl

/-- Equation lemma for `mhsMkT2_2`. -/
theorem mhsMkT2_2_def {x : MinMaxOutdegreeInstance} {eIdx i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2) :
    mhsMkT2_2 he hi = ⟨mhsVT2 x eIdx 2 i, mhsCore_vert_mem (mhsCore_mem_t2_2 he hi)⟩ := rfl

/-- Equation lemma for `mhsMkTriA`. -/
theorem mhsMkTriA_def {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    mhsMkTriA hzc ht = ⟨mhsVTriA x z tIdx, (mhsTri_vert_mem hzc ht).1⟩ := rfl

/-- Equation lemma for `mhsMkTriB`. -/
theorem mhsMkTriB_def {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    mhsMkTriB hzc ht = ⟨mhsVTriB x z tIdx, (mhsTri_vert_mem hzc ht).2.1⟩ := rfl

/-- Equation lemma for `mhsMkTriC`. -/
theorem mhsMkTriC_def {x : MinMaxOutdegreeInstance} {z tc tIdx : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    mhsMkTriC hzc ht = ⟨mhsVTriC x z tIdx, (mhsTri_vert_mem hzc ht).2.2⟩ := rfl

end EquationLemmas

end Papers.arxiv_2111_06267

