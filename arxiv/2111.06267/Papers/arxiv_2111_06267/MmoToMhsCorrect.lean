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

public import Papers.arxiv_2111_06267.MmoToMhsProofs

/-!
# Correctness of `MinMaxOutdegree → MajorityHarmlessSet` (`mmoToMHS_mem_iff`)

This module proves the exact neighbor sets, degrees, and majority thresholds of `T1` and
original vertices in `mmoToMHSMain x`, and establishes both directions of combinatorial correctness
(`mmoToMHS_mem_iff`) for `MinMaxOutdegree → MajorityHarmlessSet` (`main.tex:702–1223`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

section T1AndOrigNeighbors

lemma mhsMainEdges_t1 {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {a b : ℕ} (hab : (a, b) ∈ mhsMainEdges x)
    (hin : (mhsOffT1 x ≤ a ∧ a < mhsOffT2 x) ∨ (mhsOffT1 x ≤ b ∧ b < mhsOffT2 x)) :
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (_hi : i < ((mhsEdges x)[eIdx]'he).2),
      (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.1 ∧ b = mhsVT1 x eIdx 0 i) ∨
      (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.2 ∧ b = mhsVT1 x eIdx 1 i)) ∨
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
    (∃ tc tIdx, (a, tc) ∈ mhsCoreWithTris x ∧ tIdx < tc ∧ b = mhsVTriA x a tIdx ∧
      mhsOffT1 x ≤ a ∧ a < mhsOffT2 x) := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rcases mem_mhsMainEdges_iff.mp hab with
    ⟨eIdx, he, i, hi, h⟩ | ⟨u, hu, _, j, hj, ha, hb⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨z, tc, hzc, tIdx, ht, h⟩
  · exact Or.inl ⟨eIdx, he, i, hi, h⟩
  · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
    have hrg := mhsVPend_range hu hjm
    have := mhsVOrig_lt hu
    rw [ha, hb] at hin
    omega
  · exact Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, h⟩)))
  · have hcp := mhsCoreWithTris_props hx hzc
    have hrg := mhsVTri_range (z := z) (ht.trans hcp.2.1)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tc, tIdx, hzc, ht, rfl, by omega⟩)))
    · omega
    · omega
    · omega

/-- Non-triangle neighbor set of an orientation-choice vertex `t₁(eIdx, side, i)`. -/
@[expose] def mhsT1NonTriNbrs {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (_hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) : Finset (MhsVert x) :=
  let hp := mhsEdges_props hx he
  let w := ((mhsEdges x)[eIdx]'he).2
  let vOrigEp : MhsVert x := if side = 0 then mhsMkOrig hp.1 else mhsMkOrig hp.2.1
  let t2Mid : Finset (MhsVert x) := {mhsMkT2_0 he hi}
  let t2Hi : Finset (MhsVert x) :=
    if hhi : i + 1 < w then
      if side = 0 then {mhsMkT2_1 he hhi} else {mhsMkT2_2 he hhi}
    else ∅
  let t2Lo : Finset (MhsVert x) :=
    if hi0 : 0 < i then
      if side = 0 then {mhsMkT2_2 he (by omega : i - 1 + 1 < w)}
      else {mhsMkT2_1 he (by omega : i - 1 + 1 < w)}
    else ∅
  {vOrigEp} ∪ t2Mid ∪ t2Hi ∪ t2Lo

lemma mhsT1NonTriNbrs_lt {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2)
    {v : MhsVert x} (hv : v ∈ mhsT1NonTriNbrs hx he hs hi) : v.val < mhsOffPend x := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have hp := mhsEdges_props hx he
  have hw := hp.2.2.2.2.2.1
  unfold mhsT1NonTriNbrs at hv
  simp only [Finset.mem_union, Finset.mem_singleton] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · subst hv
    split_ifs <;> simp only [mhsMkOrig_def] <;>
      [have := mhsVOrig_lt hp.1; have := mhsVOrig_lt hp.2.1] <;> omega
  · subst hv
    have := mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)
    simp only [mhsMkT2_0_def]; omega
  · split_ifs at hv with hhi hside
    · simp only [Finset.mem_singleton] at hv; subst hv
      have := mhsVT2_range he (by omega : 1 < 3)
        ((by omega : i < ((mhsEdges x)[eIdx]'he).2).trans hw)
      simp only [mhsMkT2_1_def]; omega
    · simp only [Finset.mem_singleton] at hv; subst hv
      have := mhsVT2_range he (by omega : 2 < 3)
        ((by omega : i < ((mhsEdges x)[eIdx]'he).2).trans hw)
      simp only [mhsMkT2_2_def]; omega
    · simp at hv
  · split_ifs at hv with hi0 hside
    · simp only [Finset.mem_singleton] at hv; subst hv
      have := mhsVT2_range he (by omega : 2 < 3)
        ((by omega : i - 1 < ((mhsEdges x)[eIdx]'he).2).trans hw)
      simp only [mhsMkT2_2_def]; omega
    · simp only [Finset.mem_singleton] at hv; subst hv
      have := mhsVT2_range he (by omega : 1 < 3)
        ((by omega : i - 1 < ((mhsEdges x)[eIdx]'he).2).trans hw)
      simp only [mhsMkT2_1_def]; omega
    · simp at hv

lemma mhsT1NonTriNbrs_card {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    (mhsT1NonTriNbrs hx he hs hi).card = mhsNT1 ((mhsEdges x)[eIdx]'he).2 i := by
  have hp := mhsEdges_props hx he
  have hw := hp.2.2.2.2.2.1
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  set w := ((mhsEdges x)[eIdx]'he).2
  set vOrigEp : MhsVert x := if side = 0 then mhsMkOrig hp.1 else mhsMkOrig hp.2.1
  set t2Mid : Finset (MhsVert x) := {mhsMkT2_0 he hi}
  set t2Hi : Finset (MhsVert x) :=
    if hhi : i + 1 < w then
      if side = 0 then {mhsMkT2_1 he hhi} else {mhsMkT2_2 he hhi}
    else ∅
  set t2Lo : Finset (MhsVert x) :=
    if hi0 : 0 < i then
      if side = 0 then {mhsMkT2_2 he (by omega : i - 1 + 1 < w)}
      else {mhsMkT2_1 he (by omega : i - 1 + 1 < w)}
    else ∅
  have hv_lt : vOrigEp.val < mhsOffT2 x := by
    dsimp only [vOrigEp]
    split_ifs <;> simp only [mhsMkOrig_def] <;>
      [have := mhsVOrig_lt hp.1; have := mhsVOrig_lt hp.2.1] <;> omega
  have hmid_ge : mhsOffT2 x ≤ (mhsMkT2_0 he hi).val :=
    (mhsVT2_range he (by omega : 0 < 3) (hi.trans hw)).1
  have hd1 : Disjoint ({vOrigEp} : Finset (MhsVert x)) t2Mid := by
    rw [Finset.disjoint_singleton]
    intro h
    have hval := congrArg Subtype.val h
    change vOrigEp.val = (mhsMkT2_0 he hi).val at hval
    omega
  have hd2 : Disjoint ({vOrigEp} ∪ t2Mid : Finset (MhsVert x)) t2Hi := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hv1_eq : v = vOrigEp ∨ v = mhsMkT2_0 he hi := by
      simpa [t2Mid] using hv1
    dsimp only [t2Hi] at hv2
    split_ifs at hv2 with hhi hside
    · rw [Finset.mem_singleton] at hv2; subst hv2
      rcases hv1_eq with h | h
      · have hval := congrArg Subtype.val h
        have hrg := mhsVT2_range he (by omega : 1 < 3) (hi.trans hw)
        simp only [mhsMkT2_1_def] at hval; omega
      · have heq := congrArg Subtype.val h
        change mhsVT2 x eIdx 1 i = mhsVT2 x eIdx 0 i at heq
        have hinj := mhsVT2_inj (by omega) (by omega) (hi.trans hw) (hi.trans hw) heq
        omega
    · rw [Finset.mem_singleton] at hv2; subst hv2
      rcases hv1_eq with h | h
      · have hval := congrArg Subtype.val h
        have hrg := mhsVT2_range he (by omega : 2 < 3) (hi.trans hw)
        simp only [mhsMkT2_2_def] at hval; omega
      · have heq := congrArg Subtype.val h
        change mhsVT2 x eIdx 2 i = mhsVT2 x eIdx 0 i at heq
        have hinj := mhsVT2_inj (by omega) (by omega) (hi.trans hw) (hi.trans hw) heq
        omega
    · simp at hv2
  have hd3 : Disjoint ({vOrigEp} ∪ t2Mid ∪ t2Hi : Finset (MhsVert x)) t2Lo := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    dsimp only [t2Lo] at hv2
    split_ifs at hv2 with hi0 hside
    · rw [Finset.mem_singleton] at hv2; subst hv2
      dsimp only [t2Mid, t2Hi] at hv1
      simp only [hside, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv1
      rcases hv1 with (hv1 | hv1) | hv1
      · have hval := congrArg Subtype.val hv1
        have hrg := mhsVT2_range he (by omega : 2 < 3) ((by omega : i - 1 < w).trans hw)
        simp only [mhsMkT2_2_def] at hval; omega
      · have heq := congrArg Subtype.val hv1
        change mhsVT2 x eIdx 2 (i - 1) = mhsVT2 x eIdx 0 i at heq
        have hinj := mhsVT2_inj (by omega) (by omega) ((by omega : i - 1 < w).trans hw)
          (hi.trans hw) heq
        omega
      · split_ifs at hv1 with hhi
        · rw [Finset.mem_singleton] at hv1
          have heq := congrArg Subtype.val hv1
          change mhsVT2 x eIdx 2 (i - 1) = mhsVT2 x eIdx 1 i at heq
          have hinj := mhsVT2_inj (by omega) (by omega) ((by omega : i - 1 < w).trans hw)
            (hi.trans hw) heq
          omega
        · simp at hv1
    · rw [Finset.mem_singleton] at hv2; subst hv2
      dsimp only [t2Mid, t2Hi] at hv1
      simp only [hside, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv1
      rcases hv1 with (hv1 | hv1) | hv1
      · have hval := congrArg Subtype.val hv1
        have hrg := mhsVT2_range he (by omega : 1 < 3) ((by omega : i - 1 < w).trans hw)
        simp only [mhsMkT2_1_def] at hval; omega
      · have heq := congrArg Subtype.val hv1
        change mhsVT2 x eIdx 1 (i - 1) = mhsVT2 x eIdx 0 i at heq
        have hinj := mhsVT2_inj (by omega) (by omega) ((by omega : i - 1 < w).trans hw)
          (hi.trans hw) heq
        omega
      · split_ifs at hv1 with hhi
        · rw [Finset.mem_singleton] at hv1
          have heq := congrArg Subtype.val hv1
          change mhsVT2 x eIdx 1 (i - 1) = mhsVT2 x eIdx 2 i at heq
          have hinj := mhsVT2_inj (by omega) (by omega) ((by omega : i - 1 < w).trans hw)
            (hi.trans hw) heq
          omega
        · simp at hv1
    · simp at hv2
  change ({vOrigEp} ∪ t2Mid ∪ t2Hi ∪ t2Lo).card = mhsNT1 w i
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  have hc1 : ({vOrigEp} : Finset (MhsVert x)).card = 1 := Finset.card_singleton _
  have hc2 : t2Mid.card = 1 := Finset.card_singleton _
  have hc3 : t2Hi.card = if i + 1 < w then 1 else 0 := by
    dsimp only [t2Hi]
    split_ifs <;> simp
  have hc4 : t2Lo.card = if 0 < i then 1 else 0 := by
    dsimp only [t2Lo]
    split_ifs <;> simp
  rw [hc1, hc2, hc3, hc4]
  rw [mhsNT1_def]

lemma mhs_t1_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    let hzc := mhsCore_mem_t1 he hs hi
    let triNbrs : Finset (MhsVert x) :=
      Finset.univ.image fun t : Fin (mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1) =>
        mhsMkTriA hzc t.isLt
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT1 he hs hi) =
      mhsT1NonTriNbrs hx he hs hi ∪ triNbrs ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkT1 he hs hi) =
      2 * mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkT1 he hs hi) =
      mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 := by
  classical
  intro hzc triNbrs
  have hp := mhsEdges_props hx he
  have hw := hp.2.2.2.2.2.1
  have hrg1 := mhsVT1_range he hs (hi.trans hw)
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkT1 he hs hi) =
      mhsT1NonTriNbrs hx he hs hi ∪ triNbrs := by
    ext w
    dsimp only [triNbrs]
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hab | hab)
      · rcases mhsMainEdges_t1 hx hab (Or.inl hrg1) with
          ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ |
          ⟨e', he', i', hi', h⟩ | ⟨tc', tIdx, hzc', ht', hb, _⟩
        · have hp' := mhsEdges_props hx he'
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> change mhsVT1 x eIdx side i = _ at ha
          · have := mhsVOrig_lt hp'.1; omega
          · have := mhsVOrig_lt hp'.2.1; omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> change mhsVT1 x eIdx side i = _ at ha
          · obtain ⟨rfl, hs0, rfl⟩ := mhsVT1_inj hs (by omega) (hi.trans hw) (hi'.trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union, Finset.mem_singleton]
            left; left; right
            exact Subtype.ext hb
          · obtain ⟨rfl, hs1, rfl⟩ := mhsVT1_inj hs (by omega) (hi.trans hw) (hi'.trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union, Finset.mem_singleton]
            left; left; right
            exact Subtype.ext hb
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> change mhsVT1 x eIdx side i = _ at ha
          · obtain ⟨rfl, hs0, rfl⟩ := mhsVT1_inj hs (by omega) (hi.trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union]
            left; right
            simp only [hi', hs0, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
            exact Subtype.ext hb
          · obtain ⟨rfl, hs1, hieq⟩ := mhsVT1_inj hs (by omega) (hi.trans hw)
              ((by omega : i' + 1 < (mhsEdges x)[e'].2).trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union]
            right
            have hi0 : 0 < i := by omega
            have hne0 : side ≠ 0 := by omega
            have hi1 : i' = i - 1 := by omega
            subst hi1
            simp only [hi0, hne0, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
            exact Subtype.ext hb
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> change mhsVT1 x eIdx side i = _ at ha
          · obtain ⟨rfl, hs0, hieq⟩ := mhsVT1_inj hs (by omega) (hi.trans hw)
              ((by omega : i' + 1 < (mhsEdges x)[e'].2).trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union]
            right
            have hi0 : 0 < i := by omega
            have hi1 : i' = i - 1 := by omega
            subst hi1
            simp only [hi0, hs0, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
            exact Subtype.ext hb
          · obtain ⟨rfl, hs1, rfl⟩ := mhsVT1_inj hs (by omega) (hi.trans hw)
              ((by omega : i' < (mhsEdges x)[e'].2).trans hw') ha
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union]
            left; right
            have hne0 : side ≠ 0 := by omega
            simp only [hi', hne0, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
            exact Subtype.ext hb
        · have htc_eq : tc' = mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 :=
            mhsCore_unique_tc hx hzc' hzc
          subst htc_eq
          right
          exact ⟨⟨tIdx, ht'⟩, Subtype.ext hb.symm⟩
      · rcases mhsMainEdges_t1 hx hab (Or.inr hrg1) with
          ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ | ⟨e', he', i', hi', h⟩ |
          ⟨e', he', i', hi', h⟩ | ⟨tc', tIdx, hzc', ht', hb, _⟩
        · have hp' := mhsEdges_props hx he'
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> change mhsVT1 x eIdx side i = _ at hb
          · obtain ⟨rfl, hs0, rfl⟩ :=
            mhsVT1_inj hs (by omega) (hi.trans hw) (hi'.trans hp'.2.2.2.2.2.1) hb
            left
            unfold mhsT1NonTriNbrs
            simp only [Finset.mem_union, Finset.mem_singleton, hs0, ↓reduceIte]
            left; left; left
            exact Subtype.ext ha
          · obtain ⟨rfl, hs1, rfl⟩ :=
            mhsVT1_inj hs (by omega) (hi.trans hw) (hi'.trans hp'.2.2.2.2.2.1) hb
            left
            unfold mhsT1NonTriNbrs
            have hne0 : side ≠ 0 := by omega
            simp only [Finset.mem_union, Finset.mem_singleton, hne0, ↓reduceIte]
            left; left; left
            exact Subtype.ext ha
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          have hrg2 := mhsVT2_range he' (by omega : 0 < 3) (hi'.trans hw')
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVT1 x eIdx side i = _ at hb <;> omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          have hrg2 := mhsVT2_range he' (by omega : 1 < 3)
            ((by omega : i' < (mhsEdges x)[e'].2).trans hw')
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVT1 x eIdx side i = _ at hb <;> omega
        · have hw' := (mhsEdges_props hx he').2.2.2.2.2.1
          have hrg2 := mhsVT2_range he' (by omega : 2 < 3)
            ((by omega : i' < (mhsEdges x)[e'].2).trans hw')
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVT1 x eIdx side i = _ at hb <;> omega
        · have htc' := (mhsCoreWithTris_props hx hzc').2.1
          have := mhsVTri_range (z := w.val) (ht'.trans htc')
          change mhsVT1 x eIdx side i = _ at hb; omega
    · rintro (hwmem | ⟨t, rfl⟩)
      · unfold mhsT1NonTriNbrs at hwmem
        simp only [Finset.mem_union, Finset.mem_singleton] at hwmem
        rcases hwmem with ((hwmem | hwmem) | hwmem) | hwmem
        · right; rw [hwmem]
          by_cases hs0 : side = 0
          · subst hs0; simp only [↓reduceIte]
            exact mem_mhsMainEdges_iff.mpr (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨rfl, rfl⟩⟩)
          · have hs1 : side = 1 := by omega
            subst hs1; simp only [Nat.one_ne_zero, ↓reduceIte]
            exact mem_mhsMainEdges_iff.mpr (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨rfl, rfl⟩⟩)
        · left; rw [hwmem]
          by_cases hs0 : side = 0
          · subst hs0
            exact mem_mhsMainEdges_iff.mpr
              (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨rfl, rfl⟩⟩)))
          · have hs1 : side = 1 := by omega
            subst hs1
            exact mem_mhsMainEdges_iff.mpr
              (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨rfl, rfl⟩⟩)))
        · split_ifs at hwmem with hhi hs0
          · rw [Finset.mem_singleton] at hwmem; subst hwmem; subst hs0; left
            exact mem_mhsMainEdges_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hhi, Or.inl ⟨rfl, rfl⟩⟩))))
          · rw [Finset.mem_singleton] at hwmem; subst hwmem
            have hs1 : side = 1 := by omega
            subst hs1; left
            exact mem_mhsMainEdges_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, he, i, hhi, Or.inr ⟨rfl, rfl⟩⟩)))))
          · simp at hwmem
        · split_ifs at hwmem with hi0 hs0
          · rw [Finset.mem_singleton] at hwmem; subst hwmem; subst hs0; left
            have heq : mhsVT1 x eIdx 0 i = mhsVT1 x eIdx 0 ((i - 1) + 1) := by
              rw [Nat.sub_add_cancel hi0]
            exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨eIdx, he, i - 1, by omega, Or.inl ⟨heq, rfl⟩⟩)))))
          · rw [Finset.mem_singleton] at hwmem; subst hwmem
            have hs1 : side = 1 := by omega
            subst hs1; left
            have heq : mhsVT1 x eIdx 1 i = mhsVT1 x eIdx 1 ((i - 1) + 1) := by
              rw [Nat.sub_add_cancel hi0]
            exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨eIdx, he, i - 1, by omega, Or.inr ⟨heq, rfl⟩⟩))))
          · simp at hwmem
      · left
        exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVT1 x eIdx side i, mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1, hzc, t.val, t.isLt,
            Or.inl ⟨rfl, rfl⟩⟩)))))
  have hdisj : Disjoint (mhsT1NonTriNbrs hx he hs hi) triNbrs := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hlt := mhsT1NonTriNbrs_lt hx he hs hi hv1
    simp only [triNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    obtain ⟨t, rfl⟩ := hv2
    have hnt : mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 < mhsTriCap x := by
      rw [mhsNT1_def, mhsTriCap_def]; split_ifs <;> omega
    have hrgT := mhsVTri_range (z := mhsVT1 x eIdx side i) (t.isLt.trans hnt)
    change mhsVTriA x (mhsVT1 x eIdx side i) t.val < mhsOffPend x at hlt
    omega
  have htri_card : triNbrs.card = mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 := by
    dsimp only [triNbrs]
    rw [Finset.card_image_of_injective _ (fun t1 t2 heq => by
      have hnt : mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 < mhsTriCap x := by
        rw [mhsNT1_def, mhsTriCap_def]; split_ifs <;> omega
      have hv := congrArg Subtype.val heq
      simp only [mhsMkTriA_def] at hv
      have hc1 := mhsVTri_code_eq x (mhsVT1 x eIdx side i) t1.val
      have hc2 := mhsVTri_code_eq x (mhsVT1 x eIdx side i) t2.val
      rw [hc1.1, hc2.1] at hv
      exact Fin.ext (mhsVTri_inj (t1.isLt.trans hnt) (t2.isLt.trans hnt)
        (by omega) (by omega) hv).2.1)]
    exact Fintype.card_fin _
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkT1 he hs hi) =
      2 * mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
      mhsT1NonTriNbrs_card hx he hs hi, htri_card]
    omega
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkT1 he hs hi)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst =
        2 * mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1 := fun inst => by
    rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']
  omega

lemma mhsMainEdges_orig {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {a b : ℕ} (hab : (a, b) ∈ mhsMainEdges x)
    (hin : a < mhsOffT1 x ∨ b < mhsOffT1 x) :
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (_hi : i < ((mhsEdges x)[eIdx]'he).2),
      (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.1 ∧ b = mhsVT1 x eIdx 0 i) ∨
      (a = mhsVOrig ((mhsEdges x)[eIdx]'he).1.2 ∧ b = mhsVT1 x eIdx 1 i)) ∨
    (∃ u < x.graph.distinctVertices.length, 2 * (x.r + 1) < mhsDw x u ∧
      ∃ j < mhsDw x u - x.r, a = mhsVOrig u ∧ b = mhsVPend x u j) ∨
    (∃ tc tIdx, (a, tc) ∈ mhsCoreWithTris x ∧ tIdx < tc ∧ b = mhsVTriA x a tIdx ∧
      a < mhsOffT1 x) := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  rcases mem_mhsMainEdges_iff.mp hab with
    ⟨eIdx, he, i, hi, h⟩ | ⟨u, hu, h4, j, hj, ha, hb⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨eIdx, he, i, hi, h⟩ |
    ⟨eIdx, he, i, hi, h⟩ | ⟨z, tc, hzc, tIdx, ht, h⟩
  · exact Or.inl ⟨eIdx, he, i, hi, h⟩
  · exact Or.inr (Or.inl ⟨u, hu, h4, j, hj, ha, hb⟩)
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
  · have hcp := mhsCoreWithTris_props hx hzc
    have hrg := mhsVTri_range (z := z) (ht.trans hcp.2.1)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨tc, tIdx, hzc, ht, rfl, by omega⟩)
    · omega
    · omega
    · omega

/-- Original-vertex to `t₁`-vertex neighbors of `u` across incident edges. -/
@[expose] def mhsOrigT1Nbrs (x : MinMaxOutdegreeInstance) (u : ℕ) : Finset (MhsVert x) :=
  (Finset.univ : Finset (Fin (mhsEdges x).length)).biUnion fun eIdx =>
    let p := (mhsEdges x)[eIdx.val]'eIdx.isLt
    if p.1.1 = u then
      Finset.univ.image fun i : Fin p.2 => mhsMkT1 eIdx.isLt (by omega : 0 < 2) i.isLt
    else if p.1.2 = u then
      Finset.univ.image fun i : Fin p.2 => mhsMkT1 eIdx.isLt (by omega : 1 < 2) i.isLt
    else ∅

lemma mhsOrigT1Nbrs_card {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) (u : ℕ) :
    (mhsOrigT1Nbrs x u).card = mhsDw x u := by
  classical
  unfold mhsOrigT1Nbrs
  rw [Finset.card_biUnion]
  · rw [mhsDw_eq_list_sum, list_map_sum_eq_finset_sum List.nodup_range]
    have hbij : ∑ i ∈ (List.range (mhsEdges x).length).toFinset,
        (let p := (mhsEdges x).getD i ((0, 0), 0)
         if p.1.1 = u ∨ p.1.2 = u then p.2 else 0) =
        ∑ eIdx : Fin (mhsEdges x).length,
          (let p := (mhsEdges x)[eIdx.val]'eIdx.isLt
           if p.1.1 = u ∨ p.1.2 = u then p.2 else 0) := by
      refine Finset.sum_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_toFinset.mp hi)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => congrArg Fin.val h)
        (fun b _ => ⟨b.val, List.mem_toFinset.mpr (List.mem_range.mpr b.isLt), rfl⟩)
        (fun a ha => by
          have ha' := List.mem_range.mp (List.mem_toFinset.mp ha)
          simp only [mhsEdges_getD_eq ha'])
    rw [hbij]
    refine Finset.sum_congr rfl fun eIdx _ => ?_
    have hp := mhsEdges_props hx eIdx.isLt
    have hw := hp.2.2.2.2.2.1
    have hlt := hp.2.2.1
    dsimp only
    by_cases h1 : (mhsEdges x)[eIdx.val].1.1 = u
    · simp only [h1, ↓reduceIte, true_or]
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        have hv := congrArg Subtype.val hab
        simp only [mhsMkT1_def] at hv
        exact Fin.ext
          (mhsVT1_inj (by omega) (by omega) (a.isLt.trans hw) (b.isLt.trans hw) hv).2.2)]
      exact Fintype.card_fin _
    · by_cases h2 : (mhsEdges x)[eIdx.val].1.2 = u
      · simp only [h1, h2, ↓reduceIte, or_true]
        rw [Finset.card_image_of_injective _ (fun a b hab => by
          have hv := congrArg Subtype.val hab
          simp only [mhsMkT1_def] at hv
          exact Fin.ext
            (mhsVT1_inj (by omega) (by omega) (a.isLt.trans hw) (b.isLt.trans hw) hv).2.2)]
        exact Fintype.card_fin _
      · simp only [h1, h2, ↓reduceIte, or_self, Finset.card_empty]
  · intro e1 _ e2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have unpack : ∀ e : Fin (mhsEdges x).length,
        v ∈ (if (mhsEdges x)[e.val].1.1 = u then
            Finset.univ.image fun i : Fin (mhsEdges x)[e.val].2 =>
              mhsMkT1 e.isLt (by omega : 0 < 2) i.isLt
          else if (mhsEdges x)[e.val].1.2 = u then
            Finset.univ.image fun i : Fin (mhsEdges x)[e.val].2 =>
              mhsMkT1 e.isLt (by omega : 1 < 2) i.isLt
          else ∅) →
        ∃ s < 2, ∃ i < mhsWMax x, v.val = mhsVT1 x e.val s i := by
      intro e hv
      have hw := (mhsEdges_props hx e.isLt).2.2.2.2.2.1
      split_ifs at hv
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨i, rfl⟩ := hv; exact ⟨0, by omega, i.val, i.isLt.trans hw, rfl⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨i, rfl⟩ := hv; exact ⟨1, by omega, i.val, i.isLt.trans hw, rfl⟩
      · simp at hv
    obtain ⟨s1, hs1, i1, hi1, he1⟩ := unpack e1 hv1
    obtain ⟨s2, hs2, i2, hi2, he2⟩ := unpack e2 hv2
    rw [he1] at he2
    have := (mhsVT1_inj hs1 hs2 hi1 hi2 he2).1
    exact hne (Fin.ext this)

lemma mem_mhsOrigT1Nbrs_iff {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) (u : ℕ)
    (w : MhsVert x) :
    w ∈ mhsOrigT1Nbrs x u ↔
      ∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
        (hi : i < ((mhsEdges x)[eIdx]'he).2),
        ((((mhsEdges x)[eIdx]'he).1.1 = u ∧ w = mhsMkT1 he (by omega : 0 < 2) hi) ∨
         (((mhsEdges x)[eIdx]'he).1.2 = u ∧ w = mhsMkT1 he (by omega : 1 < 2) hi)) := by
  classical
  unfold mhsOrigT1Nbrs
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨eIdx, hw⟩
    have hlt := (mhsEdges_props hx eIdx.isLt).2.2.1
    split_ifs at hw with h1 h2
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨eIdx.val, eIdx.isLt, i.val, i.isLt, Or.inl ⟨h1, rfl⟩⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨eIdx.val, eIdx.isLt, i.val, i.isLt, Or.inr ⟨h2, rfl⟩⟩
    · simp at hw
  · rintro ⟨eIdx, he, i, hi, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
    · refine ⟨⟨eIdx, he⟩, ?_⟩
      simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, hi⟩, rfl⟩
    · have hlt := (mhsEdges_props hx he).2.2.1
      have hne : ((mhsEdges x)[eIdx]'he).1.1 ≠ u := by omega
      refine ⟨⟨eIdx, he⟩, ?_⟩
      simp only [hne, ↓reduceIte, h2, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, hi⟩, rfl⟩

/-- Pendant-vertex neighbors attached to high-degree original vertex `u`. -/
@[expose] def mhsOrigPendNbrs {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) : Finset (MhsVert x) :=
  if h4 : 2 * (x.r + 1) < mhsDw x u then
    Finset.univ.image fun j : Fin (mhsDw x u - x.r) => mhsMkPend hu h4 j.isLt
  else ∅

lemma mhsOrigPendNbrs_card {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) :
    (mhsOrigPendNbrs hu).card =
      if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0 := by
  classical
  unfold mhsOrigPendNbrs
  split_ifs with h4
  · rw [Finset.card_image_of_injective _ (fun a b hab => by
      have hv := congrArg Subtype.val hab
      simp only [mhsMkPend_def] at hv
      have hjm : a.val < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      have hjm2 : b.val < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      exact Fin.ext (mhsVPend_inj hjm hjm2 hv).2)]
    exact Fintype.card_fin _
  · simp

lemma mhs_orig_nbrs {x : MinMaxOutdegreeInstance}
    (hx : x.ValidWeights) [DecidableRel (mmoToMHSMain x).toSimpleGraph.Adj]
    {u : ℕ} (hu : u < x.graph.distinctVertices.length) :
    let hzc := mhsCore_mem_orig hu
    let tc := if decide (2 * (x.r + 1) < mhsDw x u) then x.r + 2
      else 2 * ((x.r + 1) - (mhsDw x u + 1) / 2)
    let triNbrs : Finset (MhsVert x) :=
      Finset.univ.image fun t : Fin tc => mhsMkTriA hzc t.isLt
    (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkOrig hu) =
      mhsOrigT1Nbrs x u ∪ mhsOrigPendNbrs hu ∪ triNbrs ∧
    (mmoToMHSMain x).toSimpleGraph.degree (mhsMkOrig hu) =
      mhsDw x u + (if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0) + tc ∧
    majorityThreshold (mmoToMHSMain x).toSimpleGraph (mhsMkOrig hu) =
      if 2 * (x.r + 1) < mhsDw x u then mhsDw x u + 1 else x.r + 1 := by
  classical
  intro hzc tc triNbrs
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hult := mhsVOrig_lt hu
  have htc_cap : tc < mhsTriCap x := (mhsCoreWithTris_props hx hzc).2.1
  have hnbr : (mmoToMHSMain x).toSimpleGraph.neighborFinset (mhsMkOrig hu) =
      mhsOrigT1Nbrs x u ∪ mhsOrigPendNbrs hu ∪ triNbrs := by
    ext w
    simp only [mem_neighborFinset, mhsMain_adj_iff hx, Finset.mem_union]
    constructor
    · rintro (hab | hab)
      · rcases mhsMainEdges_orig hx hab (Or.inl hult) with
          ⟨eIdx, he, i, hi, h⟩ | ⟨u', hu', h4, j, hj, ha, hb⟩ | ⟨tc', tIdx, hzc', ht', hb, _⟩
        · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> change mhsVOrig u = _ at ha
          · have hu_eq : ((mhsEdges x)[eIdx]'he).1.1 = u := by
              simp only [mhsVOrig_def] at ha; exact ha.symm
            left; left
            rw [mem_mhsOrigT1Nbrs_iff hx]
            exact ⟨eIdx, he, i, hi, Or.inl ⟨hu_eq, Subtype.ext hb⟩⟩
          · have hu_eq : ((mhsEdges x)[eIdx]'he).1.2 = u := by
              simp only [mhsVOrig_def] at ha; exact ha.symm
            left; left
            rw [mem_mhsOrigT1Nbrs_iff hx]
            exact ⟨eIdx, he, i, hi, Or.inr ⟨hu_eq, Subtype.ext hb⟩⟩
        · have hu_eq : u' = u := by
            change mhsVOrig u = mhsVOrig u' at ha
            simp only [mhsVOrig_def] at ha; exact ha.symm
          subst hu_eq
          left; right
          unfold mhsOrigPendNbrs
          simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨j, hj⟩, Subtype.ext hb.symm⟩
        · have htc_eq : tc' = tc := mhsCore_unique_tc hx hzc' hzc
          subst htc_eq
          right
          simp only [triNbrs, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨tIdx, ht'⟩, Subtype.ext hb.symm⟩
      · rcases mhsMainEdges_orig hx hab (Or.inr hult) with
          ⟨eIdx, he, i, hi, h⟩ | ⟨u', hu', _, j, hj, _, hb⟩ | ⟨tc', tIdx, hzc', ht', hb, _⟩
        · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
          have hrg0 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
          have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
          rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> change mhsVOrig u = _ at hb <;> omega
        · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u'; omega
          have := mhsVPend_range hu' hjm
          change mhsVOrig u = _ at hb; omega
        · have htc' := (mhsCoreWithTris_props hx hzc').2.1
          have := mhsVTri_range (z := w.val) (ht'.trans htc')
          change mhsVOrig u = _ at hb; omega
    · rintro ((hw1 | hw2) | hw3)
      · rw [mem_mhsOrigT1Nbrs_iff hx] at hw1
        obtain ⟨eIdx, he, i, hi, ⟨hu1, rfl⟩ | ⟨hu2, rfl⟩⟩ := hw1
        · left; exact mem_mhsMainEdges_iff.mpr
            (Or.inl ⟨eIdx, he, i, hi, Or.inl ⟨congrArg mhsVOrig hu1.symm, rfl⟩⟩)
        · left; exact mem_mhsMainEdges_iff.mpr
            (Or.inl ⟨eIdx, he, i, hi, Or.inr ⟨congrArg mhsVOrig hu2.symm, rfl⟩⟩)
      · unfold mhsOrigPendNbrs at hw2
        split_ifs at hw2 with h4
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw2
          obtain ⟨j, rfl⟩ := hw2
          left; exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inl ⟨u, hu, h4, j.val, j.isLt, rfl,
            rfl⟩))
        · simp at hw2
      · simp only [triNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hw3
        obtain ⟨t, rfl⟩ := hw3
        left; exact mem_mhsMainEdges_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mhsVOrig u, tc, hzc, t.val, t.isLt, Or.inl ⟨rfl, rfl⟩⟩)))))
  have hd12 : Disjoint (mhsOrigT1Nbrs x u) (mhsOrigPendNbrs hu) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_mhsOrigT1Nbrs_iff hx] at hv1
    unfold mhsOrigPendNbrs at hv2
    by_cases h4 : 2 * (x.r + 1) < mhsDw x u
    · simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv2
      obtain ⟨j, hj⟩ := hv2
      have hjm : j.val < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      have hrgp := mhsVPend_range hu hjm
      have heq := (congrArg Subtype.val hj).symm
      simp only [mhsMkPend_def] at heq
      obtain ⟨eIdx, he, i, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hv1
      · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
        have hrg1 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
        simp only [mhsMkT1_def] at heq; omega
      · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
        have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
        simp only [mhsMkT1_def] at heq; omega
    · simp only [h4, ↓reduceDIte, Finset.notMem_empty] at hv2
  have hd123 : Disjoint (mhsOrigT1Nbrs x u ∪ mhsOrigPendNbrs hu) triNbrs := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [triNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    obtain ⟨t, rfl⟩ := hv2
    have hrgT := mhsVTri_range (z := mhsVOrig u) (t.isLt.trans htc_cap)
    rcases Finset.mem_union.mp hv1 with hv1 | hv1
    · rw [mem_mhsOrigT1Nbrs_iff hx] at hv1
      obtain ⟨eIdx, he, i, hi, ⟨_, heq⟩ | ⟨_, heq⟩⟩ := hv1
      · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
        have hrg1 := mhsVT1_range he (by omega : 0 < 2) (hi.trans hw)
        have hveq := congrArg Subtype.val heq
        simp only [mhsMkTriA_def, mhsMkT1_def] at hveq; omega
      · have hw := (mhsEdges_props hx he).2.2.2.2.2.1
        have hrg1 := mhsVT1_range he (by omega : 1 < 2) (hi.trans hw)
        have hveq := congrArg Subtype.val heq
        simp only [mhsMkTriA_def, mhsMkT1_def] at hveq; omega
    · unfold mhsOrigPendNbrs at hv1
      by_cases h4 : 2 * (x.r + 1) < mhsDw x u
      · simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv1
        obtain ⟨j, hj⟩ := hv1
        have hveq := congrArg Subtype.val hj
        have hjm : j.val < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
        have hrgp := mhsVPend_range hu hjm
        simp only [mhsMkPend_def, mhsMkTriA_def] at hveq; omega
      · simp only [h4, ↓reduceDIte, Finset.notMem_empty] at hv1
  have htri_card : triNbrs.card = tc := by
    dsimp only [triNbrs]
    rw [Finset.card_image_of_injective _ (fun t1 t2 heq => by
      have hv := congrArg Subtype.val heq
      simp only [mhsMkTriA_def] at hv
      have hc1 := mhsVTri_code_eq x (mhsVOrig u) t1.val
      have hc2 := mhsVTri_code_eq x (mhsVOrig u) t2.val
      rw [hc1.1, hc2.1] at hv
      exact Fin.ext (mhsVTri_inj (t1.isLt.trans htc_cap) (t2.isLt.trans htc_cap)
        (by omega) (by omega) hv).2.1)]
    exact Fintype.card_fin _
  have hdeg : (mmoToMHSMain x).toSimpleGraph.degree (mhsMkOrig hu) =
      mhsDw x u + (if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0) + tc := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, mhsOrigT1Nbrs_card hx, mhsOrigPendNbrs_card hu, htri_card]
  refine ⟨hnbr, hdeg, ?_⟩
  rw [majorityThreshold_def]
  have hdeg' : ∀ inst : Fintype ((mmoToMHSMain x).toSimpleGraph.neighborSet (mhsMkOrig hu)),
      @SimpleGraph.degree _ (mmoToMHSMain x).toSimpleGraph _ inst =
        mhsDw x u + (if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0) + tc :=
    fun inst => by rw [Subsingleton.elim inst _]; exact hdeg
  rw [hdeg']
  dsimp only [tc]
  by_cases h4 : 2 * (x.r + 1) < mhsDw x u <;>
    simp only [h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  · omega
  · have hhalf : 2 * ((mhsDw x u + 1) / 2) = mhsDw x u ∨
        2 * ((mhsDw x u + 1) / 2) = mhsDw x u + 1 := by omega
    omega

end T1AndOrigNeighbors

section PartitionAndCorrectness

lemma mhsVert_cases {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) (v : MhsVert x) :
    (∃ (u : ℕ) (hu : u < x.graph.distinctVertices.length), v = mhsMkOrig hu) ∨
    (∃ (u : ℕ) (hu : u < x.graph.distinctVertices.length) (h4 : 2 * (x.r + 1) < mhsDw x u)
      (j : ℕ) (hj : j < mhsDw x u - x.r), v = mhsMkPend hu h4 hj) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (side : ℕ) (hs : side < 2)
      (i : ℕ) (hi : i < ((mhsEdges x)[eIdx]'he).2), v = mhsMkT1 he hs hi) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
      (hi : i < ((mhsEdges x)[eIdx]'he).2), v = mhsMkT2_0 he hi) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
      (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2), v = mhsMkT2_1 he hi) ∨
    (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (i : ℕ)
      (hi : i + 1 < ((mhsEdges x)[eIdx]'he).2), v = mhsMkT2_2 he hi) ∨
    (∃ (z tc : ℕ) (hzc : (z, tc) ∈ mhsCoreWithTris x) (tIdx : ℕ) (ht : tIdx < tc),
      v = mhsMkTriA hzc ht ∨ v = mhsMkTriB hzc ht ∨ v = mhsMkTriC hzc ht) := by
  have hv := v.2
  simp only [mmoToMHSMain_def] at hv
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨⟨z, tc⟩, hzc, hzv⟩ | ⟨⟨z, tc⟩, hzc, tIdx, ht, htv⟩
  · have hcp := (mhsCoreWithTris_props hx hzc).2.2
    dsimp only at hzv
    rcases hcp with ⟨u, hu, heq⟩ | ⟨u, hu, h4, j, hj, heq, _⟩ |
        ⟨eIdx, he, side, hs, i, hi, heq, _⟩ | ⟨eIdx, he, kind, hk, i, heq, _, hk0, hkne⟩
    · exact Or.inl ⟨u, hu, Subtype.ext (hzv.symm.trans heq)⟩
    · exact Or.inr (Or.inl ⟨u, hu, h4, j, hj, Subtype.ext (hzv.symm.trans heq)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨eIdx, he, side, hs, i, hi, Subtype.ext (hzv.symm.trans heq)⟩))
    · rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2) with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨eIdx, he, i, hk0 rfl, Subtype.ext (hzv.symm.trans heq)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨eIdx, he, i, hkne (by omega), Subtype.ext (hzv.symm.trans heq)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨eIdx, he, i, hkne (by omega), Subtype.ext (hzv.symm.trans heq)⟩)))))
  · dsimp only at ht htv
    rcases htv with heq | heq | heq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨z, tc, hzc, tIdx, ht, Or.inl (Subtype.ext heq)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inl (Subtype.ext heq))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨z, tc, hzc, tIdx, ht, Or.inr (Or.inr (Subtype.ext heq))⟩)))))

/-- Finset of all original vertices in `MhsVert x`. -/
@[expose] def mhsSetOrig (x : MinMaxOutdegreeInstance) : Finset (MhsVert x) :=
  Finset.univ.image fun u : Fin x.graph.distinctVertices.length => mhsMkOrig u.isLt

/-- Finset of all pendant vertices in `MhsVert x`. -/
@[expose] def mhsSetPend (x : MinMaxOutdegreeInstance) : Finset (MhsVert x) :=
  (Finset.univ : Finset (Fin x.graph.distinctVertices.length)).biUnion fun u =>
    mhsOrigPendNbrs u.isLt

/-- Finset of `t₂` gadget vertices associated with edge `eIdx`. -/
@[expose] def mhsSetT2Edge (x : MinMaxOutdegreeInstance)
    (eIdx : Fin (mhsEdges x).length) : Finset (MhsVert x) :=
  let w := ((mhsEdges x)[eIdx.val]'eIdx.isLt).2
  (Finset.univ.image fun i : Fin w => mhsMkT2_0 eIdx.isLt i.isLt) ∪
  (Finset.univ.image fun i : Fin (w - 1) =>
    mhsMkT2_1 eIdx.isLt (by omega : i.val + 1 < w)) ∪
  (Finset.univ.image fun i : Fin (w - 1) =>
    mhsMkT2_2 eIdx.isLt (by omega : i.val + 1 < w))

/-- Finset of all `t₂` gadget vertices in `MhsVert x`. -/
@[expose] def mhsSetT2 (x : MinMaxOutdegreeInstance) : Finset (MhsVert x) :=
  (Finset.univ : Finset (Fin (mhsEdges x).length)).biUnion (mhsSetT2Edge x)

/-- Finset of valid `(eIdx, i)` pairs indexing weight units of edges in `mhsEdges x`. -/
@[expose] def mhsT1IdxSet (x : MinMaxOutdegreeInstance) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin (mhsEdges x).length)).biUnion fun eIdx =>
    Finset.univ.image fun i : Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 => (eIdx.val, i.val)

lemma mhsSetOrig_card (x : MinMaxOutdegreeInstance) :
    (mhsSetOrig x).card = x.graph.distinctVertices.length := by
  classical
  unfold mhsSetOrig
  rw [Finset.card_image_of_injective _ fun a b hab => by
    have hv := congrArg Subtype.val hab
    simp only [mhsMkOrig_def, mhsVOrig_def] at hv
    exact Fin.ext hv]
  exact Fintype.card_fin _

private lemma list_map_sum_fin {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, ih]

lemma mhsSetPend_card (x : MinMaxOutdegreeInstance) :
    (mhsSetPend x).card =
      (List.range x.graph.distinctVertices.length).foldl (fun acc u =>
        let dw := mhsDw x u
        acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0 := by
  classical
  unfold mhsSetPend
  rw [Finset.card_biUnion]
  · have hfold : ∀ l : List ℕ, ∀ init : ℕ,
        l.foldl (fun acc u =>
          let dw := mhsDw x u
          acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) init =
        init + (l.map fun u =>
          if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        simp only [decide_eq_true_eq]
        omega
    rw [hfold, Nat.zero_add, list_map_sum_eq_finset_sum List.nodup_range]
    refine Finset.sum_bij
      (fun u _ => u.val)
      (fun u _ => List.mem_toFinset.mpr (List.mem_range.mpr u.isLt))
      (fun _ _ _ _ h => Fin.ext h)
      (fun u hu => ⟨⟨u, List.mem_range.mp (List.mem_toFinset.mp hu)⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ => mhsOrigPendNbrs_card u.isLt)
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    unfold mhsOrigPendNbrs at hv1 hv2
    by_cases h1 : 2 * (x.r + 1) < mhsDw x u1.val <;>
        by_cases h2 : 2 * (x.r + 1) < mhsDw x u2.val
    · simp only [h1, h2, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
      obtain ⟨j1, rfl⟩ := hv1
      obtain ⟨j2, hj2⟩ := hv2
      have hveq := (congrArg Subtype.val hj2).symm
      simp only [mhsMkPend_def] at hveq
      have hjm1 : j1.val < mhsDMax x := by have := mhsDw_lt_dMax x u1.val; omega
      have hjm2 : j2.val < mhsDMax x := by have := mhsDw_lt_dMax x u2.val; omega
      exact hne (Fin.ext (mhsVPend_inj hjm1 hjm2 hveq).1)
    · simp only [h2, ↓reduceDIte, Finset.notMem_empty] at hv2
    · simp only [h1, ↓reduceDIte, Finset.notMem_empty] at hv1
    · simp only [h1, ↓reduceDIte, Finset.notMem_empty] at hv1

lemma mhsSetT2Edge_card {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (eIdx : Fin (mhsEdges x).length) :
    (mhsSetT2Edge x eIdx).card = 3 * ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 - 2 := by
  classical
  have hp := mhsEdges_props hx eIdx.isLt
  have hw1 : 1 ≤ ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 := hp.2.2.2.2.1
  have hwm := hp.2.2.2.2.2.1
  set w := ((mhsEdges x)[eIdx.val]'eIdx.isLt).2
  let s0 : Finset (MhsVert x) := Finset.univ.image fun i : Fin w => mhsMkT2_0 eIdx.isLt i.isLt
  let s1 : Finset (MhsVert x) := Finset.univ.image fun i : Fin (w - 1) =>
    mhsMkT2_1 eIdx.isLt (by omega : i.val + 1 < w)
  let s2 : Finset (MhsVert x) := Finset.univ.image fun i : Fin (w - 1) =>
    mhsMkT2_2 eIdx.isLt (by omega : i.val + 1 < w)
  have hd01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [s0, Finset.mem_image, Finset.mem_univ, true_and] at hv0
    simp only [s1, Finset.mem_image, Finset.mem_univ, true_and] at hv1
    obtain ⟨i0, rfl⟩ := hv0
    obtain ⟨i1, hi1⟩ := hv1
    have hveq := (congrArg Subtype.val hi1).symm
    simp only [mhsMkT2_0_def, mhsMkT2_1_def] at hveq
    have hk := (mhsVT2_inj (by omega) (by omega) (i0.isLt.trans hwm)
      ((by omega : i1.val < w).trans hwm) hveq).2.1
    omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    simp only [s2, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    obtain ⟨i2, hi2⟩ := hv2
    rcases Finset.mem_union.mp hv01 with hv0 | hv1
    · simp only [s0, Finset.mem_image, Finset.mem_univ, true_and] at hv0
      obtain ⟨i0, rfl⟩ := hv0
      have hveq := (congrArg Subtype.val hi2).symm
      simp only [mhsMkT2_0_def, mhsMkT2_2_def] at hveq
      have hk := (mhsVT2_inj (by omega) (by omega) (i0.isLt.trans hwm)
        ((by omega : i2.val < w).trans hwm) hveq).2.1
      omega
    · simp only [s1, Finset.mem_image, Finset.mem_univ, true_and] at hv1
      obtain ⟨i1, rfl⟩ := hv1
      have hveq := (congrArg Subtype.val hi2).symm
      simp only [mhsMkT2_1_def, mhsMkT2_2_def] at hveq
      have hk := (mhsVT2_inj (by omega) (by omega) ((by omega : i1.val < w).trans hwm)
        ((by omega : i2.val < w).trans hwm) hveq).2.1
      omega
  have hc0 : s0.card = w := by
    dsimp only [s0]
    rw [Finset.card_image_of_injective _ fun a b hab => by
      have hveq := congrArg Subtype.val hab
      simp only [mhsMkT2_0_def] at hveq
      exact Fin.ext (mhsVT2_inj (by omega) (by omega) (a.isLt.trans hwm) (b.isLt.trans hwm)
        hveq).2.2]
    exact Fintype.card_fin _
  have hc1 : s1.card = w - 1 := by
    dsimp only [s1]
    rw [Finset.card_image_of_injective _ fun a b hab => by
      have hveq := congrArg Subtype.val hab
      simp only [mhsMkT2_1_def] at hveq
      exact Fin.ext (mhsVT2_inj (by omega) (by omega) ((by omega : a.val < w).trans hwm)
        ((by omega : b.val < w).trans hwm) hveq).2.2]
    exact Fintype.card_fin _
  have hc2 : s2.card = w - 1 := by
    dsimp only [s2]
    rw [Finset.card_image_of_injective _ fun a b hab => by
      have hveq := congrArg Subtype.val hab
      simp only [mhsMkT2_2_def] at hveq
      exact Fin.ext (mhsVT2_inj (by omega) (by omega) ((by omega : a.val < w).trans hwm)
        ((by omega : b.val < w).trans hwm) hveq).2.2]
    exact Fintype.card_fin _
  change (s0 ∪ s1 ∪ s2).card = 3 * w - 2
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
  omega

lemma mhsSetT2_card {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) :
    (mhsSetT2 x).card = (mhsEdges x).foldl (fun acc p => acc + (3 * p.2 - 2)) 0 := by
  classical
  unfold mhsSetT2
  rw [Finset.card_biUnion]
  · rw [foldl_sum_eq_sum_pairs, Nat.zero_add,
      list_map_sum_fin (mhsEdges x) (fun p => 3 * p.2 - 2)]
    exact Finset.sum_congr rfl fun eIdx _ => mhsSetT2Edge_card hx eIdx
  · intro e1 _ e2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have unpack : ∀ e : Fin (mhsEdges x).length, v ∈ mhsSetT2Edge x e →
        ∃ k < 3, ∃ i < mhsWMax x, v.val = mhsVT2 x e.val k i := by
      intro e hv
      have hwm := (mhsEdges_props hx e.isLt).2.2.2.2.2.1
      unfold mhsSetT2Edge at hv
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
      rcases hv with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨0, by omega, i.val, i.isLt.trans hwm, rfl⟩
      · exact ⟨1, by omega, i.val, (by omega : i.val < (mhsEdges x)[e.val].2).trans hwm, rfl⟩
      · exact ⟨2, by omega, i.val, (by omega : i.val < (mhsEdges x)[e.val].2).trans hwm, rfl⟩
    obtain ⟨k1, hk1, i1, hi1, he1⟩ := unpack e1 hv1
    obtain ⟨k2, hk2, i2, hi2, he2⟩ := unpack e2 hv2
    rw [he1] at he2
    exact hne (Fin.ext (mhsVT2_inj hk1 hk2 hi1 hi2 he2).1)

lemma mhsT1IdxSet_card (x : MinMaxOutdegreeInstance) :
    (mhsT1IdxSet x).card = (mhsEdges x).foldl (fun acc p => acc + p.2) 0 := by
  classical
  unfold mhsT1IdxSet
  rw [Finset.card_biUnion]
  · rw [foldl_sum_eq_sum_pairs, Nat.zero_add, list_map_sum_fin (mhsEdges x) (·.2)]
    refine Finset.sum_congr rfl fun eIdx _ => ?_
    rw [Finset.card_image_of_injective _ fun a b hab => by
      simp only [Prod.mk.injEq] at hab; exact Fin.ext hab.2]
    exact Fintype.card_fin _
  · intro e1 _ e2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨i1, rfl⟩ := hp1
    obtain ⟨i2, hi2⟩ := hp2
    simp only [Prod.mk.injEq] at hi2
    exact hne (Fin.ext hi2.1.symm)

lemma mhsSetT2_range {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) {v : MhsVert x}
    (hv : v ∈ mhsSetT2 x) : mhsOffT2 x ≤ v.val ∧ v.val < mhsOffPend x := by
  classical
  unfold mhsSetT2 mhsSetT2Edge at hv
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image] at hv
  obtain ⟨eIdx, hv⟩ := hv
  have hwm := (mhsEdges_props hx eIdx.isLt).2.2.2.2.2.1
  rcases hv with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact mhsVT2_range eIdx.isLt (by omega) (i.isLt.trans hwm)
  · exact mhsVT2_range eIdx.isLt (by omega)
      ((by omega : i.val < (mhsEdges x)[eIdx.val].2).trans hwm)
  · exact mhsVT2_range eIdx.isLt (by omega)
      ((by omega : i.val < (mhsEdges x)[eIdx.val].2).trans hwm)

lemma mhsSetPend_range {x : MinMaxOutdegreeInstance} {v : MhsVert x}
    (hv : v ∈ mhsSetPend x) : mhsOffPend x ≤ v.val ∧ v.val < mhsOffTri x := by
  classical
  unfold mhsSetPend mhsOrigPendNbrs at hv
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨u, hv⟩ := hv
  by_cases h4 : 2 * (x.r + 1) < mhsDw x u.val
  · simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    have hjm : j.val < mhsDMax x := by have := mhsDw_lt_dMax x u.val; omega
    exact mhsVPend_range u.isLt hjm
  · simp only [h4, ↓reduceDIte, Finset.notMem_empty] at hv

lemma mhsSetOrig_lt {x : MinMaxOutdegreeInstance} {v : MhsVert x}
    (hv : v ∈ mhsSetOrig x) : v.val < mhsOffT1 x := by
  unfold mhsSetOrig at hv
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨u, rfl⟩ := hv
  exact mhsVOrig_lt u.isLt

lemma mhsEdges_find_iff {x : MinMaxOutdegreeInstance} (_hx : x.ValidWeights)
    {e1 e2 : ℕ} (he1 : e1 < (mhsEdges x).length) (he2 : e2 < (mhsEdges x).length)
    (h1 : ((mhsEdges x)[e1]'he1).1 = ((mhsEdges x)[e2]'he2).1) : e1 = e2 := by
  have heq : ((mhsEdges x).map (·.1))[e1]'(by simpa using he1) =
      ((mhsEdges x).map (·.1))[e2]'(by simpa using he2) := by
    rw [List.getElem_map, List.getElem_map, h1]
  exact (mhsEdges_nodup_fst x).getElem_inj_iff.mp heq

/-- `t₁`-gadget vertex subset selected by an orientation `dir` on `x`. -/
@[expose] def mhsForwardT1 (x : MinMaxOutdegreeInstance) (hx : x.ValidWeights)
    (dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool) :
    Finset (MhsVert x) :=
  (Finset.univ : Finset (Σ eIdx : Fin (mhsEdges x).length,
      Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2)).image fun p =>
    let hp := mhsEdges_props hx p.1.isLt
    let u : Fin x.graph.distinctVertices.length := ⟨((mhsEdges x)[p.1.val]'p.1.isLt).1.1, hp.1⟩
    let v : Fin x.graph.distinctVertices.length := ⟨((mhsEdges x)[p.1.val]'p.1.isLt).1.2, hp.2.1⟩
    if dir (x.finGraphIso u) (x.finGraphIso v) then
      mhsMkT1 p.1.isLt (by omega : 0 < 2) p.2.isLt
    else
      mhsMkT1 p.1.isLt (by omega : 1 < 2) p.2.isLt

lemma mhsForwardT1_range {x : MinMaxOutdegreeInstance} {hx : x.ValidWeights}
    {dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool}
    {w : MhsVert x} (hw : w ∈ mhsForwardT1 x hx dir) :
    mhsOffT1 x ≤ w.val ∧ w.val < mhsOffT2 x := by
  classical
  unfold mhsForwardT1 at hw
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
  obtain ⟨p, rfl⟩ := hw
  have hwm := (mhsEdges_props hx p.1.isLt).2.2.2.2.2.1
  split_ifs
  · exact mhsVT1_range p.1.isLt (by omega) (p.2.isLt.trans hwm)
  · exact mhsVT1_range p.1.isLt (by omega) (p.2.isLt.trans hwm)

lemma mhsForwardT1_card {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool) :
    (mhsForwardT1 x hx dir).card = (mhsEdges x).foldl (fun acc p => acc + p.2) 0 := by
  classical
  unfold mhsForwardT1
  rw [Finset.card_image_of_injective _ fun a b hab => by
    have hveq := congrArg Subtype.val hab
    have hwma := (mhsEdges_props hx a.1.isLt).2.2.2.2.2.1
    have hwmb := (mhsEdges_props hx b.1.isLt).2.2.2.2.2.1
    dsimp only at hveq
    split_ifs at hveq <;> simp only [mhsMkT1_def] at hveq
    · obtain ⟨he, _, hi⟩ := mhsVT1_inj (by omega) (by omega)
        (a.2.isLt.trans hwma) (b.2.isLt.trans hwmb) hveq
      have h1 : a.1 = b.1 := Fin.ext he
      cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
      dsimp only at h1; subst h1; congr 1; exact Fin.ext hi
    · obtain ⟨_, hs, _⟩ := mhsVT1_inj (by omega) (by omega)
        (a.2.isLt.trans hwma) (b.2.isLt.trans hwmb) hveq
      omega
    · obtain ⟨_, hs, _⟩ := mhsVT1_inj (by omega) (by omega)
        (a.2.isLt.trans hwma) (b.2.isLt.trans hwmb) hveq
      omega
    · obtain ⟨he, _, hi⟩ := mhsVT1_inj (by omega) (by omega)
        (a.2.isLt.trans hwma) (b.2.isLt.trans hwmb) hveq
      have h1 : a.1 = b.1 := Fin.ext he
      cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
      dsimp only at h1; subst h1; congr 1; exact Fin.ext hi]
  rw [Finset.card_univ, Fintype.card_sigma]
  have hsum : ∑ eIdx : Fin (mhsEdges x).length,
      Fintype.card (Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2) =
      ∑ eIdx : Fin (mhsEdges x).length, ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 :=
    Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
  rw [hsum, foldl_sum_eq_sum_pairs, Nat.zero_add, list_map_sum_fin (mhsEdges x) (·.2)]

lemma mhsForwardT1_mem_iff {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool)
    {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
    (hi : i < ((mhsEdges x)[eIdx]'he).2) :
    mhsMkT1 he hs hi ∈ mhsForwardT1 x hx dir ↔
      (side = 0 ∧ dir (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.1, (mhsEdges_props hx he).1⟩)
        (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.2, (mhsEdges_props hx he).2.1⟩) = true) ∨
      (side = 1 ∧ dir (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.1, (mhsEdges_props hx he).1⟩)
        (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.2, (mhsEdges_props hx he).2.1⟩) = false) := by
  classical
  have hw := (mhsEdges_props hx he).2.2.2.2.2.1
  unfold mhsForwardT1
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨e', i'⟩, hveq⟩
    have hw' := (mhsEdges_props hx e'.isLt).2.2.2.2.2.1
    dsimp only at hveq
    split_ifs at hveq with hd
    · simp only [mhsMkT1_def] at hveq
      obtain ⟨rfl, hs0, rfl⟩ := mhsVT1_inj (by omega) hs (i'.isLt.trans hw') (hi.trans hw) hveq
      exact Or.inl ⟨hs0.symm, hd⟩
    · simp only [mhsMkT1_def] at hveq
      obtain ⟨rfl, hs1, rfl⟩ := mhsVT1_inj (by omega) hs (i'.isLt.trans hw') (hi.trans hw) hveq
      exact Or.inr ⟨hs1.symm, Bool.eq_false_iff.mpr hd⟩
  · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩)
    · refine ⟨⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩, ?_⟩
      dsimp only
      simp only [hd, ↓reduceIte]
    · refine ⟨⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩, ?_⟩
      dsimp only
      simp only [hd, Bool.false_eq_true, ↓reduceIte]

end PartitionAndCorrectness

section EquationLemmas

/-- Equation lemma for `mhsOrigPendNbrs`. -/
theorem mhsOrigPendNbrs_def {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) :
    mhsOrigPendNbrs hu =
      if h4 : 2 * (x.r + 1) < mhsDw x u then
        Finset.univ.image fun j : Fin (mhsDw x u - x.r) => mhsMkPend hu h4 j.isLt
      else ∅ := rfl

/-- Equation lemma for `mhsSetOrig`. -/
theorem mhsSetOrig_def (x : MinMaxOutdegreeInstance) :
    mhsSetOrig x =
      Finset.univ.image fun u : Fin x.graph.distinctVertices.length => mhsMkOrig u.isLt := rfl

/-- Equation lemma for `mhsSetPend`. -/
theorem mhsSetPend_def (x : MinMaxOutdegreeInstance) :
    mhsSetPend x =
      (Finset.univ : Finset (Fin x.graph.distinctVertices.length)).biUnion fun u =>
        mhsOrigPendNbrs u.isLt := rfl

/-- Equation lemma for `mhsSetT2Edge`. -/
theorem mhsSetT2Edge_def (x : MinMaxOutdegreeInstance)
    (eIdx : Fin (mhsEdges x).length) :
    mhsSetT2Edge x eIdx =
      let w := ((mhsEdges x)[eIdx.val]'eIdx.isLt).2
      (Finset.univ.image fun i : Fin w => mhsMkT2_0 eIdx.isLt i.isLt) ∪
      (Finset.univ.image fun i : Fin (w - 1) =>
        mhsMkT2_1 eIdx.isLt (by omega : i.val + 1 < w)) ∪
      (Finset.univ.image fun i : Fin (w - 1) =>
        mhsMkT2_2 eIdx.isLt (by omega : i.val + 1 < w)) := rfl

/-- Equation lemma for `mhsSetT2`. -/
theorem mhsSetT2_def (x : MinMaxOutdegreeInstance) :
    mhsSetT2 x =
      (Finset.univ : Finset (Fin (mhsEdges x).length)).biUnion (mhsSetT2Edge x) := rfl

/-- Equation lemma for `mhsT1IdxSet`. -/
theorem mhsT1IdxSet_def (x : MinMaxOutdegreeInstance) :
    mhsT1IdxSet x =
      (Finset.univ : Finset (Fin (mhsEdges x).length)).biUnion fun eIdx =>
        Finset.univ.image fun i : Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 =>
          (eIdx.val, i.val) := rfl

end EquationLemmas

end Papers.arxiv_2111_06267

