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

public import Papers.arxiv_2111_06267.PlanarDP

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (DP Size Bounds): Deduplication, Counter Invariants, and Subtree Weight Bounds

This module collects the combinatorial size bounds needed by `PlanarDPPoly` to prove polynomial
encoding bounds for `tdMergeChild`, `tdProcessNode`, and `solveTDHarmless`:

* `dpDedupRevStep` and `dpEraseDups_eq_foldl`: equivalence between `List.eraseDupsBy` and a
  single-pass `foldl` + `reverse`.
* `tdMergePair_bounds`, `tdMergeChild_bounds`: preservation of DP table length and entry bounds.
* `nodeSubWeight` and `nodeSubWeight_le_length`: linear bound `≤ nodes.length` on accumulated
  child forgotten-neighbor counters for arbitrary node lists.
-/

public section

namespace Papers.arxiv_2111_06267

section PlanarDPBounds

/-- Fold step implementing reverse-order deduplication matching `List.eraseDupsBy`. -/
@[expose] def dpDedupRevStep (bs : List DPState) (a : DPState) : List DPState :=
  if bs.any fun b ↦ decide (b = a) then bs else a :: bs

lemma dpEraseDups_eq_foldl (l : List DPState) :
    l.eraseDupsBy (fun a b ↦ decide (a = b)) = (l.foldl dpDedupRevStep []).reverse := by
  have hloop : ∀ (xs bs : List DPState),
      List.eraseDupsBy.loop (fun a b ↦ decide (a = b)) xs bs =
        (xs.foldl dpDedupRevStep bs).reverse := by
    intro xs
    induction xs with
    | nil => intro bs; rfl
    | cons a t ih =>
      intro bs
      simp only [List.eraseDupsBy.loop, List.foldl_cons, dpDedupRevStep]
      have hany : (bs.any fun b ↦ decide (a = b)) = (bs.any fun b ↦ decide (b = a)) := by
        congr 1; ext b; simp [eq_comm]
      rw [hany]
      cases bs.any fun b ↦ decide (b = a) <;> simp [ih]
  exact hloop l []

lemma mem_of_mem_dpEraseDups {l : List DPState} {x : DPState}
    (hx : x ∈ l.eraseDupsBy fun a b ↦ decide (a = b)) : x ∈ l := by
  rw [dpEraseDups_eq_foldl, List.mem_reverse] at hx
  have hgen : ∀ (xs bs : List DPState),
      x ∈ xs.foldl dpDedupRevStep bs → x ∈ bs ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro bs h; exact Or.inl h
    | cons a t ih =>
      intro bs h
      rw [List.foldl_cons] at h
      dsimp only [dpDedupRevStep] at h
      split_ifs at h with hany
      · rcases ih bs h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases ih (a :: bs) h with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | hb
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hb
        · exact Or.inr (List.mem_cons_of_mem _ h2)
  simpa using hgen l [] hx

lemma allAllowedMasks_length_le (allowed : List Bool) (bag : List ℕ) (dpBudget : ℕ) :
    (allAllowedMasks allowed bag dpBudget).length ≤ max dpBudget 1 := by
  rw [allAllowedMasks_def]
  have h : ∀ (l : List ℕ) (acc : List (List Bool)),
      acc.length ≤ max dpBudget 1 →
      (l.foldl (fun acc u ↦ if allowed.getD u false then
        (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
      else (acc.map fun s ↦ s ++ [false]).take dpBudget) acc).length ≤ max dpBudget 1 := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons u t ih =>
      intro acc _
      apply ih
      dsimp only
      split_ifs <;> exact (List.length_take_le ..).trans (le_max_left _ _)
  exact h bag [[]] (by simp)

lemma bagVerts_length_le (m : ℕ) (mask : List Bool) :
    (bagVerts m mask).length ≤ m :=
  (List.length_filter_le _ _).trans_eq List.length_range

lemma cntInBag_le_of_all {bag cnts : List ℕ} {u C : ℕ} (hC : ∀ x ∈ cnts, x ≤ C) :
    cntInBag bag cnts u ≤ C := by
  rw [cntInBag_def]
  have h : ∀ (l : List ℕ) (a : ℕ), a ≤ C →
      (l.foldl (fun a r ↦ if bag.getD r 0 = u then cnts.getD r 0 else a) a) ≤ C := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons r t ih =>
      intro a ha
      apply ih
      dsimp only
      split_ifs
      · by_cases hr : r < cnts.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact hC _ (List.getElem_mem hr)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr)]
      · exact ha
  exact h _ 0 (Nat.zero_le C)

lemma tdMergePair_bounds {k m CP CC : ℕ} {adj : List (List Bool)} {caps : List ℕ}
    {bagP bagC : List ℕ} (hbp : bagP.length ≤ m) (hbc : bagC.length ≤ m)
    {stP stC st' : DPState}
    (hP : stP.1.1 ≤ k ∧ stP.1.2.length ≤ m ∧ stP.2.length ≤ m ∧ ∀ x ∈ stP.2, x ≤ CP)
    (hC : ∀ x ∈ stC.2, x ≤ CC)
    (hm : tdMergePair k adj caps bagP bagC stP stC = some st') :
    st'.1.1 ≤ k ∧ st'.1.2.length ≤ m ∧ st'.2.length ≤ m ∧ ∀ x ∈ st'.2, x ≤ CP + CC + m := by
  rw [tdMergePair_def] at hm
  dsimp only at hm
  split_ifs at hm with hcond
  simp only [Option.some.injEq] at hm
  subst hm
  have hfc : stP.1.1 + stC.1.1 + ((List.range bagC.length).filter fun rc ↦
      !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length ≤ k := by
    have h1 := ((Bool.and_eq_true _ _).mp hcond).2
    exact decide_eq_true_eq.mp h1
  refine ⟨hfc, hP.2.1, by simpa using hbp, fun x hx ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨rp, _, rfl⟩ := hx
  have hspc : stP.2.getD rp 0 ≤ CP := by
    by_cases hr : rp < stP.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact hP.2.2.2 _ (List.getElem_mem hr)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr)]
  have hfrom : (if bagC.any fun v ↦ decide (v = bagP.getD rp 0) then
      cntInBag bagC stC.2 (bagP.getD rp 0) + ((List.range bagC.length).filter fun rc ↦
        !(bagP.any fun v ↦ decide (v = bagC.getD rc 0)) &&
          stC.1.2.getD rc false && adjAt adj (bagP.getD rp 0) (bagC.getD rc 0)).length
      else 0) ≤ CC + m := by
    split_ifs
    · have h1 := cntInBag_le_of_all hC (bag := bagC) (u := bagP.getD rp 0)
      have h2 := (List.length_filter_le (fun rc ↦
        !(bagP.any fun v ↦ decide (v = bagC.getD rc 0)) &&
          stC.1.2.getD rc false && adjAt adj (bagP.getD rp 0) (bagC.getD rc 0))
        (List.range bagC.length)).trans_eq List.length_range
      omega
    · exact Nat.zero_le _
  omega

lemma tdMergeChild_bounds {k m dpBudget CP CC : ℕ} {adj : List (List Bool)}
    {caps bagP bagC : List ℕ} (hbp : bagP.length ≤ m) (hbc : bagC.length ≤ m)
    {tblP tblC : List DPState}
    (hP : ∀ st ∈ tblP,
      st.1.1 ≤ k ∧ st.1.2.length ≤ m ∧ st.2.length ≤ m ∧ ∀ x ∈ st.2, x ≤ CP)
    (hC : ∀ st ∈ tblC, ∀ x ∈ st.2, x ≤ CC) :
    (tdMergeChild k adj caps bagP bagC dpBudget tblP tblC).length ≤ max dpBudget 1 ∧
    (tblC = [] → tdMergeChild k adj caps bagP bagC dpBudget tblP tblC = []) ∧
    ∀ st ∈ tdMergeChild k adj caps bagP bagC dpBudget tblP tblC,
      st.1.1 ≤ k ∧ st.1.2.length ≤ m ∧ st.2.length ≤ m ∧ ∀ x ∈ st.2, x ≤ CP + CC + m := by
  refine ⟨(List.length_take_le ..).trans (le_max_left _ _), fun hnil ↦ ?_, fun st hst ↦ ?_⟩
  · subst hnil
    simp only [tdMergeChild_def, List.flatMap_nil, dpEraseDups_eq_foldl]
    have hnil' : (tblP.flatMap fun _ ↦ ([] : List DPState)) = [] := by
      induction tblP <;> simp [*]
    rw [hnil']
    simp
  · have h1 := List.mem_of_mem_take hst
    have h2 := mem_of_mem_dpEraseDups h1
    rw [List.mem_flatMap] at h2
    obtain ⟨stP, hstP, h2⟩ := h2
    rw [List.mem_flatMap] at h2
    obtain ⟨stC, hstC, h2⟩ := h2
    cases hm : tdMergePair k adj caps bagP bagC stP stC with
    | none => rw [hm] at h2; simp at h2
    | some st0 =>
      rw [hm] at h2; simp only [List.mem_singleton] at h2; subst h2
      exact tdMergePair_bounds hbp hbc (hP stP hstP) (hC stC hstC) hm

private def reachesDown (nodes : List (List Bool × ℕ)) (j x : ℕ) : Bool :=
  if _h : j < x ∧ x < nodes.length then
    decide ((nodes.getD x ([], 0)).2 = j) ||
      if _hpx : j < (nodes.getD x ([], 0)).2 ∧ (nodes.getD x ([], 0)).2 < x then
        reachesDown nodes j (nodes.getD x ([], 0)).2
      else false
  else decide (j = x ∧ x < nodes.length)
termination_by x
decreasing_by exact _hpx.2

/-- Subtree weight along strictly increasing child indices for arbitrary `nodes`. -/
@[expose] def nodeSubWeight (nodes : List (List Bool × ℕ)) (j : ℕ) : ℕ :=
  if _hj : j < nodes.length then
    1 + (((List.range nodes.length).filter fun c ↦
      j < c && decide ((nodes.getD c ([], 0)).2 = j)).attach.map
        fun ⟨c, _⟩ ↦ nodeSubWeight nodes c).sum
  else 0
termination_by nodes.length - j
decreasing_by
  rename_i hc
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

private lemma reachesDown_lt {nodes : List (List Bool × ℕ)} {j x : ℕ}
    (h : reachesDown nodes j x = true) : j ≤ x ∧ x < nodes.length := by
  rw [reachesDown] at h
  split_ifs at h with hx hpx
  · exact ⟨Nat.le_of_lt hx.1, hx.2⟩
  · exact ⟨Nat.le_of_lt hx.1, hx.2⟩
  · rw [decide_eq_true_eq] at h
    exact ⟨Nat.le_of_eq h.1, h.2⟩

private lemma reachesDown_self {nodes : List (List Bool × ℕ)} {j : ℕ} (hj : j < nodes.length) :
    reachesDown nodes j j = true := by
  rw [reachesDown]
  split_ifs with h h2
  · exact absurd h.1 (Nat.lt_irrefl j)
  · exact absurd h.1 (Nat.lt_irrefl j)
  · simp [hj]

private lemma reachesDown_of_parent_eq {nodes : List (List Bool × ℕ)} {j c : ℕ}
    (hc_lt : j < c) (hc_len : c < nodes.length) (hc_par : (nodes.getD c ([], 0)).2 = j) :
    reachesDown nodes j c = true := by
  simp only [List.getD_eq_getElem?_getD] at hc_par
  rw [reachesDown]
  split_ifs with h1 h2
  · simp [hc_par]
  · simp [hc_par]
  · exact absurd ⟨hc_lt, hc_len⟩ h1

private lemma reachesDown_child_sub {nodes : List (List Bool × ℕ)} {j c x : ℕ}
    (hc_lt : j < c) (hc_par : (nodes.getD c ([], 0)).2 = j)
    (hx : reachesDown nodes c x = true) :
    reachesDown nodes j x = true ∧ x ≠ j := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hcx := reachesDown_lt hx
    refine ⟨?_, by omega⟩
    have hc_par' : (nodes[c]?.getD ([], 0)).2 = j := by
      simpa [List.getD_eq_getElem?_getD] using hc_par
    rw [reachesDown] at hx ⊢
    split_ifs at hx with hlt_x hpx
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      split_ifs with hlt_j hpx2
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hx with heq | hrec
        · right
          have heq' : (nodes.getD x ([], 0)).2 = c := by
            simpa [List.getD_eq_getElem?_getD] using heq
          rw [heq']
          exact reachesDown_of_parent_eq hc_lt (lt_trans hlt_x.1 hlt_x.2) hc_par
        · right
          simp only [List.getD_eq_getElem?_getD] at hpx
          exact (ih _ hpx.2 hrec).1
      · rcases hx with heq | hrec
        · exact absurd ⟨heq.symm ▸ hc_lt, heq.symm ▸ hlt_x.1⟩ hpx2
        · exact absurd ⟨lt_trans hc_lt hpx.1, hpx.2⟩ hpx2
      · exact absurd ⟨lt_trans hc_lt hlt_x.1, hlt_x.2⟩ hlt_j
    · simp only [Bool.or_false, decide_eq_true_eq] at hx
      split_ifs with hlt_j hpx2
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        have hx' : (nodes.getD x ([], 0)).2 = c := by
          simpa [List.getD_eq_getElem?_getD] using hx
        rw [hx']
        exact reachesDown_of_parent_eq hc_lt (lt_trans hlt_x.1 hlt_x.2) hc_par
      · exact absurd ⟨hx.symm ▸ hc_lt, hx.symm ▸ hlt_x.1⟩ hpx2
      · exact absurd ⟨lt_trans hc_lt hlt_x.1, hlt_x.2⟩ hlt_j
    · rw [decide_eq_true_eq] at hx
      obtain ⟨rfl, hxlen⟩ := hx
      split_ifs with hjc hjc_px
      · simp [hc_par']
      · simp [hc_par']
      · exact absurd ⟨hc_lt, hxlen⟩ hjc

private lemma reachesDown_child_disjoint {nodes : List (List Bool × ℕ)} {j c₁ c₂ x : ℕ}
    (hc1 : j < c₁) (hp1 : (nodes.getD c₁ ([], 0)).2 = j)
    (hc2 : j < c₂) (hp2 : (nodes.getD c₂ ([], 0)).2 = j) (hne : c₁ ≠ c₂) :
    reachesDown nodes c₁ x = true → reachesDown nodes c₂ x = true → False := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro h1 h2
    have hnot_c_self : ∀ {a b : ℕ}, j < a → (nodes.getD b ([], 0)).2 = j →
        a ≠ b → reachesDown nodes a b = false := by
      intro a b hja hpb hab
      simp only [List.getD_eq_getElem?_getD] at hpb
      by_cases hlt_ab : a < b
      · by_cases hblen : b < nodes.length
        · rw [reachesDown]
          split_ifs with hcond hcond2
          · simp only [List.getD_eq_getElem?_getD] at hcond2
            exfalso; omega
          · simp [hpb]; omega
          · exact absurd ⟨hlt_ab, hblen⟩ hcond
        · rw [reachesDown]
          split_ifs with hcond hcond2
          · exact absurd hcond.2 hblen
          · exact absurd hcond.2 hblen
          · simp [hblen]
      · by_contra htr
        have := reachesDown_lt (Bool.eq_true_of_not_eq_false htr)
        omega
    have hlt1 := reachesDown_lt h1
    have hlt2 := reachesDown_lt h2
    have hlt1_strict : c₁ < x := by
      by_contra hge
      have hxc1 : x = c₁ := by omega
      subst hxc1
      rw [hnot_c_self hc2 hp1 hne.symm] at h2; contradiction
    have hlt2_strict : c₂ < x := by
      by_contra hge
      have hxc2 : x = c₂ := by omega
      subst hxc2
      rw [hnot_c_self hc1 hp2 hne] at h1; contradiction
    rw [reachesDown] at h1 h2
    split_ifs at h1 with hc1x hp1x
    · split_ifs at h2 with hc2x hp2x
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2
        rcases h1 with hp_eq1 | hrec1 <;> rcases h2 with hp_eq2 | hrec2
        · exact hne (hp_eq1.symm.trans hp_eq2)
        · have hp_eq1' : (nodes.getD x ([], 0)).2 = c₁ := by
            simpa [List.getD_eq_getElem?_getD] using hp_eq1
          rw [hp_eq1'] at hrec2
          rw [hnot_c_self hc2 hp1 hne.symm] at hrec2; contradiction
        · have hp_eq2' : (nodes.getD x ([], 0)).2 = c₂ := by
            simpa [List.getD_eq_getElem?_getD] using hp_eq2
          rw [hp_eq2'] at hrec1
          rw [hnot_c_self hc1 hp2 hne] at hrec1; contradiction
        · simp only [List.getD_eq_getElem?_getD] at hp1x
          exact ih _ hp1x.2 hrec1 hrec2
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        simp only [Bool.or_false, decide_eq_true_eq] at h2
        rcases h1 with hp_eq1 | hrec1
        · exact hne (hp_eq1.symm.trans h2)
        · have h2' : (nodes.getD x ([], 0)).2 = c₂ := by
            simpa [List.getD_eq_getElem?_getD] using h2
          rw [h2'] at hrec1
          rw [hnot_c_self hc1 hp2 hne] at hrec1; contradiction
      · exact absurd ⟨hlt2_strict, hlt2.2⟩ hc2x
    · split_ifs at h2 with hc2x hp2x
      · simp only [Bool.or_false, decide_eq_true_eq] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with hp_eq2 | hrec2
        · exact hne (h1.symm.trans hp_eq2)
        · have h1' : (nodes.getD x ([], 0)).2 = c₁ := by
            simpa [List.getD_eq_getElem?_getD] using h1
          rw [h1'] at hrec2
          rw [hnot_c_self hc2 hp1 hne.symm] at hrec2; contradiction
      · simp only [Bool.or_false, decide_eq_true_eq] at h1 h2
        exact hne (h1.symm.trans h2)
      · exact absurd ⟨hlt2_strict, hlt2.2⟩ hc2x
    · exact absurd ⟨hlt1_strict, hlt1.2⟩ hc1x

lemma nodeSubWeight_unfold_gt {nodes : List (List Bool × ℕ)} {j : ℕ}
    (hj : j < nodes.length) :
    nodeSubWeight nodes j =
      1 + (((List.range nodes.length).filter fun c ↦
        j < c && decide ((nodes.getD c ([], 0)).2 = j)).map (nodeSubWeight nodes)).sum := by
  rw [nodeSubWeight]
  split_ifs
  congr 1; congr 1; simp

private lemma nodeSubWeight_le_card_desc (nodes : List (List Bool × ℕ)) (j : ℕ) :
    nodeSubWeight nodes j ≤
      ((Finset.range nodes.length).filter fun x ↦ reachesDown nodes j x).card := by
  have hind : ∀ d j : ℕ, nodes.length - j = d →
      nodeSubWeight nodes j ≤
        ((Finset.range nodes.length).filter fun x ↦ reachesDown nodes j x).card := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j _
      by_cases hj : j < nodes.length
      · rw [nodeSubWeight_unfold_gt hj]
        let kidsFin : Finset ℕ := (Finset.range nodes.length).filter fun c ↦
          j < c && decide ((nodes.getD c ([], 0)).2 = j)
        let desc (x : ℕ) : Finset ℕ :=
          (Finset.range nodes.length).filter fun y ↦ reachesDown nodes x y
        have hsum_eq : (((List.range nodes.length).filter fun c ↦
            j < c && decide ((nodes.getD c ([], 0)).2 = j)).map (nodeSubWeight nodes)).sum =
            ∑ c ∈ kidsFin, nodeSubWeight nodes c := by
          rw [← List.sum_toFinset _ (List.nodup_range.filter _)]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext c; simp [kidsFin]
        have hle_sum : ∑ c ∈ kidsFin, nodeSubWeight nodes c ≤ ∑ c ∈ kidsFin, (desc c).card := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          simp only [kidsFin, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hc
          exact ih (nodes.length - c) (by omega) c rfl
        have hbi : ∑ c ∈ kidsFin, (desc c).card = (kidsFin.biUnion desc).card := by
          symm
          refine Finset.card_biUnion fun c₁ hc1 c₂ hc2 hne ↦
            Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
          simp only [kidsFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hc1 hc2
          simp only [desc, Finset.mem_filter] at hy1 hy2
          exact reachesDown_child_disjoint hc1.2.1 hc1.2.2 hc2.2.1 hc2.2.2 hne hy1.2 hy2.2
        have hsub : kidsFin.biUnion desc ⊆ (desc j).erase j := by
          intro y hy
          rw [Finset.mem_biUnion] at hy
          obtain ⟨c, hc, hyc⟩ := hy
          simp only [kidsFin, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [desc, Finset.mem_filter, Finset.mem_range] at hyc
          have hrc := reachesDown_child_sub hc.2.1 hc.2.2 hyc.2
          exact Finset.mem_erase.mpr ⟨hrc.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyc.1,
            hrc.1⟩⟩
        have hj_mem : j ∈ desc j :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, reachesDown_self hj⟩
        have hcard_er : ((desc j).erase j).card + 1 = (desc j).card :=
          Finset.card_erase_add_one hj_mem
        have hcard_sub := Finset.card_le_card hsub
        rw [hsum_eq]
        change 1 + ∑ c ∈ kidsFin, nodeSubWeight nodes c ≤ (desc j).card
        omega
      · rw [nodeSubWeight]
        split_ifs
        exact Nat.zero_le _
  exact hind (nodes.length - j) j rfl

lemma nodeSubWeight_le_length (nodes : List (List Bool × ℕ)) (j : ℕ) :
    nodeSubWeight nodes j ≤ nodes.length :=
  (nodeSubWeight_le_card_desc nodes j).trans
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range nodes.length))

end PlanarDPBounds

/-- Equation lemma for `dpDedupRevStep`. -/
theorem dpDedupRevStep_def (bs : List DPState) (a : DPState) :
    dpDedupRevStep bs a =
      if bs.any fun b ↦ decide (b = a) then bs else a :: bs := rfl

end Papers.arxiv_2111_06267
