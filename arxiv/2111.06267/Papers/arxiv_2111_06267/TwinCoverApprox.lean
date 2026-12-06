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

public import Papers.arxiv_2111_06267.TwinCoverTheory
public import Papers.arxiv_2111_06267.NeighborhoodDiversity
public import Papers.arxiv_2111_06267.NeighborhoodDiversityEqs

/-!
# Section 3 (Approximation & Outside Classes): 2-Approx Twin Cover and Class Extraction

This helper module for Section 3 (`main.tex:542–660`) implements and verifies:
* The greedy maximal non-twin-edge matching `greedyTwinCover` (`|X| ≤ 2 * twc(G)`).
* Extraction of outside vertices `tcOutside`, maximal clique representatives `tcCliqueReps`,
  and twin-class representatives `tcClassReps` (`t ≤ 2 ^ |X|`).
* `tcDecomp : FinTwinCoverDecomp` bridging list-based computations in `TwinCover.lean` to
  `tc_ilp_characterization` in `TwinCoverTheory.lean` (via `list_getD_eq_getElem_tc`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

/-! ### Executable 2-approximate twin cover and outside twin-class extraction -/

section TCApprox

/-- All ordered index pairs `(u, v)` with `u, v < n`. -/
@[expose] def tcEdgePairs (x : HarmlessSetInstance) : List (ℕ × ℕ) :=
  let n := x.graph.distinctVertices.length
  (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)

/-- Single greedy matching step adding `{u, v}` whenever `u < v` is an uncovered non-twin edge. -/
@[expose] def greedyTCStep (x : HarmlessSetInstance) (acc : List ℕ) (uv : ℕ × ℕ) : List ℕ :=
  if decide (uv.1 < uv.2) && finAdjBool x uv.1 uv.2 && !twinEquivBool x uv.1 uv.2 &&
      !acc.any (fun a => decide (a = uv.1)) && !acc.any (fun a => decide (a = uv.2)) then
    acc ++ [uv.1, uv.2]
  else acc

/-- Polynomial-time 2-approximate twin cover via greedy maximal matching of non-twin edges. -/
@[expose] def greedyTwinCover (x : HarmlessSetInstance) : List ℕ :=
  (tcEdgePairs x).foldl (greedyTCStep x) []

/-- Vertices outside `greedyTwinCover x`. -/
@[expose] def tcOutside (x : HarmlessSetInstance) : List ℕ :=
  let X := greedyTwinCover x
  (List.range x.graph.distinctVertices.length).filter fun u => !X.any fun w => decide (w = u)

/-- Canonical smallest representative of each maximal clique component outside `X`. -/
@[expose] def tcCliqueReps (x : HarmlessSetInstance) : List ℕ :=
  let out := tcOutside x
  out.filter fun u => out.all fun v => decide (u ≤ v) || !finAdjBool x u v

/-- Vertices of the outside clique component with representative `r`. -/
@[expose] def tcCliqueOf (x : HarmlessSetInstance) (r : ℕ) : List ℕ :=
  (tcOutside x).filter fun u => decide (u = r) || finAdjBool x r u

/-- Test whether two vertices `u, v` have identical adjacency to `greedyTwinCover x`. -/
@[expose] def tcSameXNbBool (x : HarmlessSetInstance) (u v : ℕ) : Bool :=
  (greedyTwinCover x).all fun w => finAdjBool x u w == finAdjBool x v w

/-- Canonical representatives of the `t ≤ 2 ^ |X|` outside twin classes. -/
@[expose] def tcClassReps (x : HarmlessSetInstance) : List ℕ :=
  let creps := tcCliqueReps x
  creps.filter fun r => creps.all fun r' => decide (r ≤ r') || !tcSameXNbBool x r' r

/-- Subset `S_X ⊆ X` encoded by bitmask `maskCode`. -/
@[expose] def tcSX (x : HarmlessSetInstance) (maskCode : ℕ) : List ℕ :=
  let X := greedyTwinCover x
  ((List.range X.length).filter fun idx => decide (digit 2 maskCode idx = 1)).map
    fun idx => X.getD idx 0

/-- Check the feasibility guard `|N_{S_X}(C)| + 1 ≤ t(C)` for every outside clique `C`. -/
@[expose] def tcMaskValidBool (x : HarmlessSetInstance) (maskCode : ℕ) : Bool :=
  let sx := tcSX x maskCode
  (tcCliqueReps x).all fun q =>
    let C := tcCliqueOf x q
    let nsx := (sx.filter fun w => finAdjBool x q w).length
    decide (nsx + 1 ≤ classMinThrList x C)

/-- Total vertex capacity contributed by twin class with `X`-neighborhood representative `r`. -/
@[expose] def tcClassCapList (x : HarmlessSetInstance) (maskCode r : ℕ) : ℕ :=
  let sx := tcSX x maskCode
  ((tcCliqueReps x).filter (fun q => tcSameXNbBool x q r)).foldl
    (fun acc q =>
      let C := tcCliqueOf x q
      let thr := classMinThrList x C
      let alpha := classAlphaList x C
      let nsx := (sx.filter fun w => finAdjBool x q w).length
      acc + tcCliqueCap thr alpha nsx C.length)
    0

/-- Equation lemma for `tcEdgePairs`. -/
theorem tcEdgePairs_def :
    tcEdgePairs = fun x : HarmlessSetInstance =>
      let n := x.graph.distinctVertices.length
      (List.range n).flatMap fun u => (List.range n).map fun v => (u, v) := rfl

/-- Equation lemma for `greedyTCStep`. -/
theorem greedyTCStep_def (x : HarmlessSetInstance) (acc : List ℕ) (uv : ℕ × ℕ) :
    greedyTCStep x acc uv =
      if decide (uv.1 < uv.2) && finAdjBool x uv.1 uv.2 && !twinEquivBool x uv.1 uv.2 &&
          !acc.any (fun a => decide (a = uv.1)) && !acc.any (fun a => decide (a = uv.2)) then
        acc ++ [uv.1, uv.2]
      else acc := rfl

/-- Equation lemma for `greedyTwinCover`. -/
theorem greedyTwinCover_def :
    greedyTwinCover = fun x : HarmlessSetInstance =>
      (tcEdgePairs x).foldl (greedyTCStep x) [] := rfl

/-- Equation lemma for `tcOutside`. -/
theorem tcOutside_def :
    tcOutside = fun x : HarmlessSetInstance =>
      let X := greedyTwinCover x
      (List.range x.graph.distinctVertices.length).filter fun u =>
        !X.any fun w => decide (w = u) := rfl

/-- Equation lemma for `tcCliqueReps`. -/
theorem tcCliqueReps_def :
    tcCliqueReps = fun x : HarmlessSetInstance =>
      let out := tcOutside x
      out.filter fun u => out.all fun v => decide (u ≤ v) || !finAdjBool x u v := rfl

/-- Equation lemma for `tcCliqueOf`. -/
theorem tcCliqueOf_def (x : HarmlessSetInstance) (r : ℕ) :
    tcCliqueOf x r =
      (tcOutside x).filter fun u => decide (u = r) || finAdjBool x r u := rfl

/-- Equation lemma for `tcSameXNbBool`. -/
theorem tcSameXNbBool_def (x : HarmlessSetInstance) (u v : ℕ) :
    tcSameXNbBool x u v =
      (greedyTwinCover x).all fun w => finAdjBool x u w == finAdjBool x v w := rfl

/-- Equation lemma for `tcClassReps`. -/
theorem tcClassReps_def :
    tcClassReps = fun x : HarmlessSetInstance =>
      let creps := tcCliqueReps x
      creps.filter fun r =>
        creps.all fun r' => decide (r ≤ r') || !tcSameXNbBool x r' r := rfl

/-- Equation lemma for `tcSX`. -/
theorem tcSX_def (x : HarmlessSetInstance) (maskCode : ℕ) :
    tcSX x maskCode =
      let X := greedyTwinCover x
      ((List.range X.length).filter fun idx => decide (digit 2 maskCode idx = 1)).map
        fun idx => X.getD idx 0 := rfl

/-- Equation lemma for `tcMaskValidBool`. -/
theorem tcMaskValidBool_def (x : HarmlessSetInstance) (maskCode : ℕ) :
    tcMaskValidBool x maskCode =
      let sx := tcSX x maskCode
      (tcCliqueReps x).all fun q =>
        let C := tcCliqueOf x q
        let nsx := (sx.filter fun w => finAdjBool x q w).length
        decide (nsx + 1 ≤ classMinThrList x C) := rfl

/-- Equation lemma for `tcClassCapList`. -/
theorem tcClassCapList_def (x : HarmlessSetInstance) (maskCode r : ℕ) :
    tcClassCapList x maskCode r =
      let sx := tcSX x maskCode
      ((tcCliqueReps x).filter (fun q => tcSameXNbBool x q r)).foldl
        (fun acc q =>
          let C := tcCliqueOf x q
          let thr := classMinThrList x C
          let alpha := classAlphaList x C
          let nsx := (sx.filter fun w => finAdjBool x q w).length
          acc + tcCliqueCap thr alpha nsx C.length)
        0 := rfl

end TCApprox

/-! ### Structural properties of `greedyTwinCover`, `tcCliqueReps`, and `tcClassReps` -/

lemma list_getD_eq_getElem_tc {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

lemma mem_tcEdgePairs_iff (x : HarmlessSetInstance) (u v : ℕ) :
    (u, v) ∈ tcEdgePairs x ↔
      u < x.graph.distinctVertices.length ∧ v < x.graph.distinctVertices.length := by
  unfold tcEdgePairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    injection hab with h1 h2
    exact ⟨h1 ▸ ha, h2 ▸ hb⟩
  · rintro ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, rfl⟩

private def TCMatchedList (x : HarmlessSetInstance) (M : List (ℕ × ℕ)) : Prop :=
  M.Pairwise (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
  ∀ e ∈ M, ∃ u v : Fin x.graph.distinctVertices.length,
    e = (u.val, v.val) ∧ u < v ∧ x.finGraph.Adj u v ∧ ¬ x.finGraph.AreTwins u v

private lemma tcMatched_nodup_flatMap {x : HarmlessSetInstance} {M : List (ℕ × ℕ)}
    (hM : TCMatchedList x M) : (M.flatMap fun e => [e.1, e.2]).Nodup := by
  rcases hM with ⟨hpair, hmem⟩
  induction M with
  | nil => simp
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    obtain ⟨u, v, he, huv, _, _⟩ := hmem e List.mem_cons_self
    have he12 : e.1 ≠ e.2 := by rw [he]; exact Nat.ne_of_lt huv
    rw [List.pairwise_cons] at hpair
    refine ⟨?_, ?_, ih hpair.2 (fun e' he' => hmem e' (List.mem_cons_of_mem _ he'))⟩
    · simp only [List.mem_cons, List.mem_flatMap, not_or]
      refine ⟨he12, fun ⟨e', he', hu'⟩ => ?_⟩
      have hd := hpair.1 e' he'
      simp only [List.not_mem_nil, or_false] at hu'
      rcases hu' with h1 | h2
      · exact hd.1 h1
      · exact hd.2.1 h2
    · simp only [List.mem_flatMap, not_exists, not_and]
      intro e' he' hv'
      have hd := hpair.1 e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with h1 | h2
      · exact hd.2.2.1 h1
      · exact hd.2.2.2 h2

private lemma foldl_greedyTCStep_inv (x : HarmlessSetInstance) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p ∈ tcEdgePairs x) (M₀ : List (ℕ × ℕ)) (hM₀ : TCMatchedList x M₀) :
    ∃ M : List (ℕ × ℕ),
      l.foldl (greedyTCStep x) (M₀.flatMap fun e => [e.1, e.2]) =
        M.flatMap (fun e => [e.1, e.2]) ∧
      TCMatchedList x M ∧
      (∀ a ∈ M₀.flatMap (fun e => [e.1, e.2]),
        a ∈ l.foldl (greedyTCStep x) (M₀.flatMap fun e => [e.1, e.2])) ∧
      (∀ p ∈ l, p.1 < p.2 → finAdjBool x p.1 p.2 = true → twinEquivBool x p.1 p.2 = false →
        p.1 ∈ l.foldl (greedyTCStep x) (M₀.flatMap fun e => [e.1, e.2]) ∨
        p.2 ∈ l.foldl (greedyTCStep x) (M₀.flatMap fun e => [e.1, e.2])) := by
  induction l generalizing M₀ with
  | nil =>
    exact ⟨M₀, rfl, hM₀, fun _ h => h, fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p rest ih =>
    have hp_mem : p ∈ tcEdgePairs x := hl p List.mem_cons_self
    obtain ⟨hp1_lt, hp2_lt⟩ := (mem_tcEdgePairs_iff x p.1 p.2).mp hp_mem
    have hrest_in : ∀ q ∈ rest, q ∈ tcEdgePairs x := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    dsimp only [List.foldl_cons]
    by_cases hcond : (decide (p.1 < p.2) && finAdjBool x p.1 p.2 && !twinEquivBool x p.1 p.2 &&
        !(M₀.flatMap fun e => [e.1, e.2]).any (fun a => decide (a = p.1)) &&
        !(M₀.flatMap fun e => [e.1, e.2]).any (fun a => decide (a = p.2))) = true
    · have hstep_eq : greedyTCStep x (M₀.flatMap fun e => [e.1, e.2]) p =
          (M₀ ++ [p]).flatMap fun e => [e.1, e.2] := by
        unfold greedyTCStep
        simp only [hcond, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [hstep_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hcond
      rcases hcond with ⟨⟨⟨⟨hlt, hadj⟩, htw⟩, hnp1⟩, hnp2⟩
      have hM₁ : TCMatchedList x (M₀ ++ [p]) := by
        refine ⟨?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hM₀.1, List.pairwise_singleton _ _, fun e₁ he₁ e₂ he₂ => ?_⟩
          rw [List.mem_singleton.mp he₂]
          have h1 : e₁.1 ≠ p.1 ∧ e₁.2 ≠ p.1 :=
            ⟨hnp1 e₁.1 (List.mem_flatMap.mpr ⟨e₁, he₁, by simp⟩),
             hnp1 e₁.2 (List.mem_flatMap.mpr ⟨e₁, he₁, by simp⟩)⟩
          have h2 : e₁.1 ≠ p.2 ∧ e₁.2 ≠ p.2 :=
            ⟨hnp2 e₁.1 (List.mem_flatMap.mpr ⟨e₁, he₁, by simp⟩),
             hnp2 e₁.2 (List.mem_flatMap.mpr ⟨e₁, he₁, by simp⟩)⟩
          exact ⟨h1.1, h2.1, h1.2, h2.2⟩
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | he
          · exact hM₀.2 e he
          · let u : Fin x.graph.distinctVertices.length := ⟨p.1, hp1_lt⟩
            let v : Fin x.graph.distinctVertices.length := ⟨p.2, hp2_lt⟩
            refine ⟨u, v, he, hlt, (finAdjBool_eq_true_iff x u v).mp hadj, ?_⟩
            intro htw'
            have hte := (twinEquivBool_eq_true_iff x u v).mpr (Or.inr htw')
            rw [htw] at hte; exact Bool.false_ne_true hte
      obtain ⟨M, hfold_eq, hM, hmono, hcov⟩ := ih hrest_in (M₀ ++ [p]) hM₁
      refine ⟨M, hfold_eq, hM, fun a ha => ?_, fun q hq hqlt hqadj hqtw => ?_⟩
      · exact hmono a (by simp only [List.flatMap_append, List.mem_append]; exact Or.inl ha)
      · rcases List.mem_cons.mp hq with rfl | hqr
        · exact Or.inl (hmono q.1 (by simp))
        · exact hcov q hqr hqlt hqadj hqtw
    · have hcond_false : (decide (p.1 < p.2) && finAdjBool x p.1 p.2 && !twinEquivBool x p.1 p.2 &&
          !(M₀.flatMap fun e => [e.1, e.2]).any (fun a => decide (a = p.1)) &&
          !(M₀.flatMap fun e => [e.1, e.2]).any (fun a => decide (a = p.2))) = false :=
        Bool.eq_false_iff.mpr hcond
      have hstep_eq : greedyTCStep x (M₀.flatMap fun e => [e.1, e.2]) p =
          M₀.flatMap fun e => [e.1, e.2] := by
        unfold greedyTCStep; rw [ite_eq_right_iff]; intro h'; exact (hcond h').elim
      rw [hstep_eq]
      obtain ⟨M, hfold_eq, hM, hmono, hcov⟩ := ih hrest_in M₀ hM₀
      refine ⟨M, hfold_eq, hM, hmono, fun q hq hqlt hqadj hqtw => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · simp only [Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not,
          Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq] at hcond_false
        rcases hcond_false with (((h1 | h2) | h3) | ⟨a, ha, ha_eq⟩) | ⟨a, ha, ha_eq⟩
        · exact absurd hqlt h1
        · exact absurd hqadj (Bool.eq_false_iff.mp h2)
        · rw [h3] at hqtw; cases hqtw
        · exact Or.inl (ha_eq ▸ hmono a ha)
        · exact Or.inr (ha_eq ▸ hmono a ha)
      · exact hcov q hqr hqlt hqadj hqtw

theorem greedyTwinCover_spec (x : HarmlessSetInstance) :
    (greedyTwinCover x).Nodup ∧
    (∀ u ∈ greedyTwinCover x, u < x.graph.distinctVertices.length) ∧
    (∀ u v : Fin x.graph.distinctVertices.length,
      x.finGraph.Adj u v → ¬ x.finGraph.AreTwins u v →
      u.val ∈ greedyTwinCover x ∨ v.val ∈ greedyTwinCover x) ∧
    (∀ X : Finset (Fin x.graph.distinctVertices.length),
      IsTwinCover x.finGraph (X : Set _) → (greedyTwinCover x).length ≤ 2 * X.card) := by
  unfold greedyTwinCover
  have hM₀ : TCMatchedList x [] := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨M, hfold, hM, _, hcov⟩ :=
    foldl_greedyTCStep_inv x (tcEdgePairs x) (fun _ h => h) [] hM₀
  change (tcEdgePairs x).foldl (greedyTCStep x) ([] : List ℕ) =
    M.flatMap (fun e => [e.1, e.2]) at hfold
  rw [hfold]
  refine ⟨tcMatched_nodup_flatMap hM, fun w hw => ?_, fun u v hadj hntw => ?_, fun X htc => ?_⟩
  · obtain ⟨e, heM, hwe⟩ := List.mem_flatMap.mp hw
    obtain ⟨u, v, rfl, _, _, _⟩ := hM.2 e heM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe
    rcases hwe with rfl | rfl
    · exact u.isLt
    · exact v.isLt
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · have hadjb : finAdjBool x u.val v.val = true := (finAdjBool_eq_true_iff x u v).mpr hadj
      have htwb : twinEquivBool x u.val v.val = false :=
        Bool.eq_false_iff.mpr fun h =>
          hntw (((twinEquivBool_eq_true_iff x u v).mp h).resolve_left (Fin.ne_of_lt huv))
      have hin := hcov (u.val, v.val) ((mem_tcEdgePairs_iff x u.val v.val).mpr ⟨u.isLt, v.isLt⟩)
        huv hadjb htwb
      dsimp only at hin
      rw [List.flatMap_nil] at hin
      rwa [← hfold]
    · exact absurd hadj (x.finGraph.loopless.irrefl u)
    · have hadjb : finAdjBool x v.val u.val = true :=
        (finAdjBool_eq_true_iff x v u).mpr hadj.symm
      have htwb : twinEquivBool x v.val u.val = false :=
        Bool.eq_false_iff.mpr fun h =>
          hntw (((twinEquivBool_eq_true_iff x v u).mp h).resolve_left (Fin.ne_of_lt hvu)).symm
      have hin := hcov (v.val, u.val) ((mem_tcEdgePairs_iff x v.val u.val).mpr ⟨v.isLt, u.isLt⟩)
        hvu hadjb htwb
      dsimp only at hin
      rw [List.flatMap_nil, hfold] at hin
      exact hin.symm
  · have hflat_len : (M.flatMap fun e => [e.1, e.2]).length = 2 * M.length := by
      clear hfold hcov hM
      induction M with
      | nil => simp
      | cons e rest ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp only [List.length_cons, List.length_nil]
        omega
    rw [hflat_len]
    have hM_le : M.length ≤ X.card := by
      have hex : ∀ e ∈ M, ∃ w : Fin x.graph.distinctVertices.length,
          w ∈ X ∧ (w.val = e.1 ∨ w.val = e.2) := by
        intro e heM
        obtain ⟨u, v, rfl, _, hadj, hntw⟩ := hM.2 e heM
        rcases htc hadj with hu | hv | htw
        · exact ⟨u, hu, Or.inl rfl⟩
        · exact ⟨v, hv, Or.inr rfl⟩
        · exact absurd htw hntw
      classical
      let uOf : Fin M.length → Fin x.graph.distinctVertices.length := fun i =>
        (hM.2 M[i] (List.getElem_mem i.isLt)).choose
      let vOf : Fin M.length → Fin x.graph.distinctVertices.length := fun i =>
        (hM.2 M[i] (List.getElem_mem i.isLt)).choose_spec.choose
      have huv_eq : ∀ i : Fin M.length, M[i] = ((uOf i).val, (vOf i).val) := fun i =>
        (hM.2 M[i] (List.getElem_mem i.isLt)).choose_spec.choose_spec.1
      let pick : Fin M.length → Fin x.graph.distinctVertices.length := fun i =>
        if uOf i ∈ X then uOf i else vOf i
      have hpick_val : ∀ i : Fin M.length,
          (pick i).val = M[i].1 ∨ (pick i).val = M[i].2 := fun i => by
        dsimp only [pick]
        have heq := huv_eq i
        split_ifs
        · exact Or.inl (congrArg Prod.fst heq).symm
        · exact Or.inr (congrArg Prod.snd heq).symm
      have hpick_mem : ∀ i : Fin M.length, pick i ∈ X := fun i => by
        dsimp only [pick]
        have heq := huv_eq i
        split_ifs with huX
        · exact huX
        · obtain ⟨w, hwX, hwe⟩ := hex M[i] (List.getElem_mem i.isLt)
          rcases hwe with h1 | h2
          · exfalso; apply huX
            have hwu : w = uOf i := Fin.ext (h1.trans (congrArg Prod.fst heq))
            exact hwu ▸ hwX
          · have hwv : w = vOf i := Fin.ext (h2.trans (congrArg Prod.snd heq))
            exact hwv ▸ hwX
      have hpick_inj : Function.Injective pick := by
        intro i j hij
        by_contra hne
        have hi_lt : i.val ≠ j.val := fun h => hne (Fin.ext h)
        have hdisj := List.pairwise_iff_getElem.mp hM.1
        have hp_ij : M[i].1 ≠ M[j].1 ∧ M[i].1 ≠ M[j].2 ∧ M[i].2 ≠ M[j].1 ∧ M[i].2 ≠ M[j].2 := by
          rcases lt_or_gt_of_ne hi_lt with h | h
          · exact hdisj i.val j.val i.isLt j.isLt h
          · have hd := hdisj j.val i.val j.isLt i.isLt h
            exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
        have hval := congrArg Fin.val hij
        rcases hpick_val i with hi1 | hi2 <;> rcases hpick_val j with hj1 | hj2 <;> omega
      have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) pick
        (fun i _ => Finset.mem_coe.mpr (hpick_mem i)) (fun i _ j _ hij => hpick_inj hij)
      simpa using hcard
    omega

theorem greedyTwinCover_length_le (x : HarmlessSetInstance) :
    (greedyTwinCover x).length ≤ 2 * twinCoverNum x.finGraph := by
  classical
  obtain ⟨X_set, hfin, hcard, htc⟩ := hasTwinCoverLe_twinCoverNum x.finGraph
  let X : Finset (Fin x.graph.distinctVertices.length) := hfin.toFinset
  have hX_tc : IsTwinCover x.finGraph (X : Set _) := by
    simpa only [X, Set.Finite.coe_toFinset] using htc
  have hX_card : X.card = X_set.ncard := by
    rw [← Set.ncard_coe_finset X]
    simp [X]
  exact (greedyTwinCover_spec x).2.2.2 X hX_tc |>.trans (by omega)

lemma mem_tcOutside_iff (x : HarmlessSetInstance) (u : ℕ) :
    u ∈ tcOutside x ↔
      u < x.graph.distinctVertices.length ∧ u ∉ greedyTwinCover x := by
  unfold tcOutside
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h hmem => h u hmem rfl, fun h w hw heq => h (heq ▸ hw)⟩

lemma mem_tcCliqueReps_iff (x : HarmlessSetInstance)
    (r : Fin x.graph.distinctVertices.length) :
    r.val ∈ tcCliqueReps x ↔
      r.val ∉ greedyTwinCover x ∧
      ∀ v : Fin x.graph.distinctVertices.length,
        v.val ∉ greedyTwinCover x → x.finGraph.Adj r v → r.val ≤ v.val := by
  unfold tcCliqueReps
  simp only [List.mem_filter, mem_tcOutside_iff, r.isLt, true_and, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hrX, hall⟩
    refine ⟨hrX, fun v hvX hadj => ?_⟩
    rcases hall v.val ⟨v.isLt, hvX⟩ with hle | hfalse
    · exact hle
    · rw [(finAdjBool_eq_true_iff x r v).mpr hadj] at hfalse; cases hfalse
  · rintro ⟨hrX, hall⟩
    refine ⟨hrX, fun v ⟨hv_lt, hvX⟩ => ?_⟩
    by_cases hadj : x.finGraph.Adj r ⟨v, hv_lt⟩
    · exact Or.inl (hall ⟨v, hv_lt⟩ hvX hadj)
    · right
      exact Bool.eq_false_iff.mpr fun h => hadj ((finAdjBool_eq_true_iff x r ⟨v, hv_lt⟩).mp h)

lemma tcCliqueReps_nodup (x : HarmlessSetInstance) : (tcCliqueReps x).Nodup :=
  (List.nodup_range.filter _).filter _

lemma tcCliqueRep_lt (x : HarmlessSetInstance) (q : Fin (tcCliqueReps x).length) :
    (tcCliqueReps x)[q] < x.graph.distinctVertices.length := by
  have hmem : (tcCliqueReps x)[q] ∈ tcCliqueReps x := List.getElem_mem q.isLt
  unfold tcCliqueReps at hmem
  exact ((mem_tcOutside_iff x _).mp (List.mem_filter.mp hmem).1).1

lemma tcOutside_adj_trans {x : HarmlessSetInstance}
    {u v w : Fin x.graph.distinctVertices.length}
    (_hu : u.val ∉ greedyTwinCover x) (hv : v.val ∉ greedyTwinCover x)
    (hw : w.val ∉ greedyTwinCover x)
    (huv : u = v ∨ x.finGraph.Adj u v) (hvw : v = w ∨ x.finGraph.Adj v w) :
    u = w ∨ x.finGraph.Adj u w := by
  have htc : IsTwinCover x.finGraph ({z | z.val ∈ greedyTwinCover x} : Set _) := by
    intro a b hab
    by_cases ha : a.val ∈ greedyTwinCover x
    · exact Or.inl ha
    by_cases hb : b.val ∈ greedyTwinCover x
    · exact Or.inr (Or.inl hb)
    · refine Or.inr (Or.inr ?_)
      by_contra hntw
      rcases (greedyTwinCover_spec x).2.2.1 a b hab hntw with ha' | hb'
      · exact ha ha'
      · exact hb hb'
  rcases huv with rfl | huv
  · exact hvw
  rcases hvw with rfl | hvw
  · exact Or.inr huv
  rcases eq_or_ne u w with rfl | huw
  · exact Or.inl rfl
  right
  have htw : x.finGraph.AreTwins v w :=
    areTwins_of_outside_adj htc hv hw hvw
  have huv_ne : u ≠ v := fun h => x.finGraph.loopless.irrefl v (h ▸ huv)
  exact ((htw.adj_iff huv_ne huw).mp huv.symm).symm

lemma tcSameXNbBool_iff (x : HarmlessSetInstance)
    (u v : Fin x.graph.distinctVertices.length) :
    tcSameXNbBool x u.val v.val = true ↔
      ∀ w : Fin x.graph.distinctVertices.length, w.val ∈ greedyTwinCover x →
        (x.finGraph.Adj u w ↔ x.finGraph.Adj v w) := by
  unfold tcSameXNbBool
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro hall w hw
    have hlt := (greedyTwinCover_spec x).2.1 w.val hw
    have heq := hall w.val hw
    rw [← finAdjBool_eq_true_iff x u w, ← finAdjBool_eq_true_iff x v w, heq]
  · intro hall w hw
    have hlt := (greedyTwinCover_spec x).2.1 w hw
    apply Bool.eq_iff_iff.mpr
    rw [finAdjBool_eq_true_iff x u ⟨w, hlt⟩, finAdjBool_eq_true_iff x v ⟨w, hlt⟩]
    exact hall ⟨w, hlt⟩ hw

lemma tcClassReps_nodup (x : HarmlessSetInstance) : (tcClassReps x).Nodup :=
  (tcCliqueReps_nodup x).filter _

lemma mem_tcClassReps_iff (x : HarmlessSetInstance) (r : ℕ) :
    r ∈ tcClassReps x ↔
      r ∈ tcCliqueReps x ∧
      ∀ r' ∈ tcCliqueReps x, r ≤ r' ∨ tcSameXNbBool x r' r = false := by
  unfold tcClassReps
  simp only [List.mem_filter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']

lemma tcClassRep_mem_tcCliqueReps (x : HarmlessSetInstance) (j : Fin (tcClassReps x).length) :
    (tcClassReps x)[j] ∈ tcCliqueReps x :=
  ((mem_tcClassReps_iff x _).mp (List.getElem_mem j.isLt)).1

lemma tcClassRep_lt (x : HarmlessSetInstance) (j : Fin (tcClassReps x).length) :
    (tcClassReps x)[j] < x.graph.distinctVertices.length := by
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp (tcClassRep_mem_tcCliqueReps x j)
  rw [← hq_eq]
  exact tcCliqueRep_lt x ⟨q, hq_lt⟩

lemma tcClassRep_eq_false_of_lt {x : HarmlessSetInstance} {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ tcClassReps x) (hr₂ : r₂ ∈ tcClassReps x) (hlt : r₁ < r₂) :
    tcSameXNbBool x r₁ r₂ = false := by
  have h1 := ((mem_tcClassReps_iff x r₂).mp hr₂).2 r₁ ((mem_tcClassReps_iff x r₁).mp hr₁).1
  exact h1.resolve_left (by omega)

theorem tcClassReps_length_le (x : HarmlessSetInstance) :
    (tcClassReps x).length ≤ 2 ^ (greedyTwinCover x).length := by
  classical
  let X := greedyTwinCover x
  let treps := tcClassReps x
  let f : Fin treps.length → Fin X.length → Bool := fun j l =>
    finAdjBool x treps[j] X[l]
  have hinj : Function.Injective f := by
    intro j₁ j₂ hj
    by_contra hne
    have hne_val : treps[j₁] ≠ treps[j₂] :=
      fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff (tcClassReps_nodup x)).mp h))
    have hmem1 : treps[j₁] ∈ tcClassReps x := List.getElem_mem j₁.isLt
    have hmem2 : treps[j₂] ∈ tcClassReps x := List.getElem_mem j₂.isLt
    have hfalse : tcSameXNbBool x treps[j₁] treps[j₂] = false := by
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact tcClassRep_eq_false_of_lt hmem1 hmem2 h
      · have h' := tcClassRep_eq_false_of_lt hmem2 hmem1 h
        unfold tcSameXNbBool at h' ⊢
        simp only [List.all_eq_false, beq_iff_eq] at h' ⊢
        obtain ⟨w, hw, hneq⟩ := h'
        exact ⟨w, hw, Ne.symm hneq⟩
    unfold tcSameXNbBool at hfalse
    simp only [List.all_eq_false, beq_iff_eq] at hfalse
    obtain ⟨w, hw, hneq⟩ := hfalse
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hw
    exact hneq (congrFun hj ⟨l, hl⟩)
  simpa using Fintype.card_le_of_injective f hinj

/-! ### Exact correspondence between `tcDecomp`, `tcMaskValidBool`, and `tcClassCapList` -/

lemma tcClassRep_exists_cliqueIdx (x : HarmlessSetInstance) (j : Fin (tcClassReps x).length) :
    ∃ q : Fin (tcCliqueReps x).length, (tcCliqueReps x)[q] = (tcClassReps x)[j] := by
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp (tcClassRep_mem_tcCliqueReps x j)
  exact ⟨⟨q, hq_lt⟩, hq_eq⟩

lemma tcClassRep_exists_classIdx (x : HarmlessSetInstance) (q : Fin (tcCliqueReps x).length) :
    ∃ j : Fin (tcClassReps x).length,
      tcSameXNbBool x (tcCliqueReps x)[q] (tcClassReps x)[j] = true := by
  classical
  let S : Finset (Fin (tcCliqueReps x).length) :=
    Finset.univ.filter fun q' => tcSameXNbBool x (tcCliqueReps x)[q] (tcCliqueReps x)[q'] = true
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold tcSameXNbBool; simp⟩⟩
  obtain ⟨q₀, hq₀S, hq₀min⟩ := Finset.exists_min_image S (fun q' => (tcCliqueReps x)[q']) hSne
  have hq₀_rep : (tcCliqueReps x)[q₀] ∈ tcClassReps x := by
    rw [mem_tcClassReps_iff]
    refine ⟨List.getElem_mem q₀.isLt, fun r' hr' => ?_⟩
    obtain ⟨q', hq'_lt, rfl⟩ := List.mem_iff_getElem.mp hr'
    by_cases hle : (tcCliqueReps x)[q₀] ≤ (tcCliqueReps x)[q']
    · exact Or.inl hle
    · right
      apply Bool.eq_false_iff.mpr
      intro hsame
      have htrans : tcSameXNbBool x (tcCliqueReps x)[q] (tcCliqueReps x)[q'] = true := by
        rw [tcSameXNbBool_iff x ⟨(tcCliqueReps x)[q], tcCliqueRep_lt x q⟩
          ⟨(tcCliqueReps x)[q'], tcCliqueRep_lt x ⟨q', hq'_lt⟩⟩]
        intro w hw
        have h1 := (tcSameXNbBool_iff x ⟨(tcCliqueReps x)[q], tcCliqueRep_lt x q⟩
          ⟨(tcCliqueReps x)[q₀], tcCliqueRep_lt x q₀⟩).mp
          (Finset.mem_filter.mp hq₀S).2 w hw
        have h2 := (tcSameXNbBool_iff x ⟨(tcCliqueReps x)[q'], tcCliqueRep_lt x ⟨q', hq'_lt⟩⟩
          ⟨(tcCliqueReps x)[q₀], tcCliqueRep_lt x q₀⟩).mp hsame w hw
        exact h1.trans h2.symm
      have hle' := hq₀min ⟨q', hq'_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans⟩)
      exact hle hle'
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq₀_rep
  refine ⟨⟨j, hj_lt⟩, ?_⟩
  change tcSameXNbBool x (tcCliqueReps x)[q] (tcClassReps x)[j] = true
  rw [hj_eq]
  exact (Finset.mem_filter.mp hq₀S).2

/-- Concrete twin-cover decomposition `FinTwinCoverDecomp` built from `greedyTwinCover`,
`tcCliqueReps`, and `tcClassReps`. -/
noncomputable def tcDecomp (x : HarmlessSetInstance) :
    FinTwinCoverDecomp x.finGraph (tcCliqueReps x).length (tcClassReps x).length := by
  classical
  let Xfin : Finset (Fin x.graph.distinctVertices.length) :=
    Finset.univ.filter fun w => w.val ∈ greedyTwinCover x
  have htc : IsTwinCover x.finGraph (Xfin : Set _) := by
    intro a b hadj
    by_cases ha : a ∈ Xfin
    · exact Or.inl ha
    by_cases hb : b ∈ Xfin
    · exact Or.inr (Or.inl hb)
    · refine Or.inr (Or.inr ?_)
      by_contra hntw
      rcases (greedyTwinCover_spec x).2.2.1 a b hadj hntw with ha' | hb'
      · exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)
      · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩)
  let clqRep : Fin (tcCliqueReps x).length → Fin x.graph.distinctVertices.length :=
    fun q => ⟨(tcCliqueReps x)[q], tcCliqueRep_lt x q⟩
  let clq : Fin (tcCliqueReps x).length → Finset (Fin x.graph.distinctVertices.length) :=
    fun q => Finset.univ.filter fun u => u ∉ Xfin ∧ (clqRep q = u ∨ x.finGraph.Adj (clqRep q) u)
  have hclq_out : ∀ q : Fin (tcCliqueReps x).length,
      IsOutsideClique x.finGraph Xfin (clq q) := fun q => by
    have hq_mem : (clqRep q).val ∈ tcCliqueReps x := List.getElem_mem q.isLt
    have hq_prop := (mem_tcCliqueReps_iff x (clqRep q)).mp hq_mem
    have hq_nX : clqRep q ∉ Xfin := by simpa [Xfin] using hq_prop.1
    refine ⟨⟨clqRep q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nX, Or.inl rfl⟩⟩,
      fun u hu => (Finset.mem_filter.mp hu).2.1, fun u hu v hv huv => ?_, fun u hu v hvX hadj => ?_⟩
    · have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hur : u = clqRep q ∨ x.finGraph.Adj u (clqRep q) :=
        hu'.2.imp Eq.symm (fun h => h.symm)
      have hrv : clqRep q = v ∨ x.finGraph.Adj (clqRep q) v := hv'.2
      have hu_nX : u.val ∉ greedyTwinCover x := by simpa [Xfin] using hu'.1
      have hv_nX : v.val ∉ greedyTwinCover x := by simpa [Xfin] using hv'.1
      exact (tcOutside_adj_trans hu_nX hq_prop.1 hv_nX hur hrv).resolve_left huv
    · have hu' := (Finset.mem_filter.mp hu).2
      have hu_nX : u.val ∉ greedyTwinCover x := by simpa [Xfin] using hu'.1
      have hv_nX : v.val ∉ greedyTwinCover x := by simpa [Xfin] using hvX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX,
        tcOutside_adj_trans hq_prop.1 hu_nX hv_nX hu'.2 (Or.inr hadj)⟩
  have hdisj : Pairwise fun q₁ q₂ => Disjoint (clq q₁) (clq q₂) := by
    intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hr₁ := (mem_tcCliqueReps_iff x (clqRep q₁)).mp (List.getElem_mem q₁.isLt)
    have hr₂ := (mem_tcCliqueReps_iff x (clqRep q₂)).mp (List.getElem_mem q₂.isLt)
    have hu_nX : u.val ∉ greedyTwinCover x := by
      simpa [Xfin] using (Finset.mem_filter.mp hu₁).2.1
    have h12 : clqRep q₁ = clqRep q₂ ∨ x.finGraph.Adj (clqRep q₁) (clqRep q₂) :=
      tcOutside_adj_trans hr₁.1 hu_nX hr₂.1 (Finset.mem_filter.mp hu₁).2.2
        ((Finset.mem_filter.mp hu₂).2.2.imp Eq.symm (fun h => h.symm))
    rcases h12 with heq | hadj
    · exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (tcCliqueReps_nodup x)).mp
        (congrArg Fin.val heq)))
    · have hle12 : (clqRep q₁).val ≤ (clqRep q₂).val := hr₁.2 (clqRep q₂) hr₂.1 hadj
      have hle21 : (clqRep q₂).val ≤ (clqRep q₁).val := hr₂.2 (clqRep q₁) hr₁.1 hadj.symm
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (tcCliqueReps_nodup x)).mp
        (Nat.le_antisymm hle12 hle21)))
  have hcov : ∀ v : Fin x.graph.distinctVertices.length, v ∉ Xfin → ∃ q, v ∈ clq q := by
    intro v hvX
    have hv_nX : v.val ∉ greedyTwinCover x := by simpa [Xfin] using hvX
    let S : Finset (Fin x.graph.distinctVertices.length) :=
      Finset.univ.filter fun u => u ∉ Xfin ∧ (v = u ∨ x.finGraph.Adj v u)
    have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, Or.inl rfl⟩⟩
    obtain ⟨r, hrS, hrmin⟩ := Finset.exists_min_image S Fin.val hSne
    have hr_prop := (Finset.mem_filter.mp hrS).2
    have hr_nX : r.val ∉ greedyTwinCover x := by simpa [Xfin] using hr_prop.1
    have hr_rep : r.val ∈ tcCliqueReps x := by
      rw [mem_tcCliqueReps_iff]
      refine ⟨hr_nX, fun w hwX hadj => ?_⟩
      have hw_nX : w ∉ Xfin := by simpa [Xfin] using hwX
      have hvw := tcOutside_adj_trans hv_nX hr_nX hwX hr_prop.2 (Or.inr hadj)
      exact hrmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nX, hvw⟩)
    obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hr_rep
    refine ⟨⟨q, hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, ?_⟩⟩
    have hr_eq : clqRep ⟨q, hq_lt⟩ = r := Fin.ext hq_eq
    rw [hr_eq]
    exact hr_prop.2.imp Eq.symm (fun h => h.symm)
  let classOf : Fin (tcCliqueReps x).length → Fin (tcClassReps x).length := fun q =>
    Classical.choose (tcClassRep_exists_classIdx x q)
  let classRep : Fin (tcClassReps x).length → Fin (tcCliqueReps x).length := fun j =>
    Classical.choose (tcClassRep_exists_cliqueIdx x j)
  have hclassOf_classRep : ∀ j : Fin (tcClassReps x).length, classOf (classRep j) = j := fun j => by
    have h1 := Classical.choose_spec (tcClassRep_exists_classIdx x (classRep j))
    have h2 := Classical.choose_spec (tcClassRep_exists_cliqueIdx x j)
    have h1' : tcSameXNbBool x (tcClassReps x)[j] (tcClassReps x)[classOf (classRep j)] = true := by
      convert h1 using 2; exact h2.symm
    by_contra hne
    have hne_val : (tcClassReps x)[j] ≠ (tcClassReps x)[classOf (classRep j)] := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff (tcClassReps_nodup x)).mp h)).symm
    have hj_mem : (tcClassReps x)[j] ∈ tcClassReps x := List.getElem_mem j.isLt
    have hj'_mem : (tcClassReps x)[classOf (classRep j)] ∈ tcClassReps x :=
      List.getElem_mem (classOf (classRep j)).isLt
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hfalse := tcClassRep_eq_false_of_lt hj_mem hj'_mem hlt
      rw [h1'] at hfalse; cases hfalse
    · have hfalse := tcClassRep_eq_false_of_lt hj'_mem hj_mem hgt
      have h1'' :
          tcSameXNbBool x (tcClassReps x)[classOf (classRep j)] (tcClassReps x)[j] = true := by
        unfold tcSameXNbBool at h1' ⊢
        simp only [List.all_eq_true, beq_iff_eq] at h1' ⊢
        intro w hw; exact (h1' w hw).symm
      rw [h1''] at hfalse; cases hfalse
  refine
    { X := Xfin
      isTwinCover := htc
      clique := clq
      cliqueRep := clqRep
      cliqueRep_mem := fun q => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hclq_out q).notMem_X _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [Xfin] using ((mem_tcCliqueReps_iff x (clqRep q)).mp
            (List.getElem_mem q.isLt)).1, Or.inl rfl⟩), Or.inl rfl⟩
      isOutsideClique := hclq_out
      pairwiseDisjoint := hdisj
      cover_outside := hcov
      classOf := classOf
      classRep := classRep
      classOf_classRep := hclassOf_classRep
      same_X_nb := fun q w hwX => by
        have hspec := Classical.choose_spec (tcClassRep_exists_classIdx x q)
        have hrep := Classical.choose_spec (tcClassRep_exists_cliqueIdx x (classOf q))
        have hiff := (tcSameXNbBool_iff x (clqRep q)
          ⟨(tcClassReps x)[classOf q], tcClassRep_lt x (classOf q)⟩).mp hspec
          w (Finset.mem_filter.mp hwX).2
        have hrep_eq : clqRep (classRep (classOf q)) =
            ⟨(tcClassReps x)[classOf q], tcClassRep_lt x (classOf q)⟩ := Fin.ext hrep
        rwa [hrep_eq] }

lemma mem_tcDecomp_X_iff (x : HarmlessSetInstance)
    (w : Fin x.graph.distinctVertices.length) :
    w ∈ (tcDecomp x).X ↔ w.val ∈ greedyTwinCover x := by
  unfold tcDecomp; dsimp only; exact Finset.mem_filter.trans (by simp)

lemma tcDecomp_cliqueRep_val (x : HarmlessSetInstance)
    (q : Fin (tcCliqueReps x).length) :
    ((tcDecomp x).cliqueRep q).val = (tcCliqueReps x)[q] := by
  unfold tcDecomp; rfl

lemma tcDecomp_cliqueRep_classRep_val (x : HarmlessSetInstance)
    (j : Fin (tcClassReps x).length) :
    ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)).val = (tcClassReps x)[j] := by
  unfold tcDecomp; dsimp only
  exact Classical.choose_spec (tcClassRep_exists_cliqueIdx x j)

lemma tcDecomp_clique_eq_tcCliqueOf (x : HarmlessSetInstance)
    (q : Fin (tcCliqueReps x).length) (u : Fin x.graph.distinctVertices.length) :
    u ∈ (tcDecomp x).clique q ↔ u.val ∈ tcCliqueOf x (tcCliqueReps x)[q] := by
  unfold tcDecomp tcCliqueOf
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter, mem_tcOutside_iff,
    u.isLt, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨huX, heq | hadj⟩
    · exact ⟨huX, Or.inl (congrArg Fin.val heq).symm⟩
    · exact ⟨huX, Or.inr ((finAdjBool_eq_true_iff x ⟨(tcCliqueReps x)[q],
        tcCliqueRep_lt x q⟩ u).mpr hadj)⟩
  · rintro ⟨huX, heq | hadj⟩
    · exact ⟨huX, Or.inl (Fin.ext heq.symm)⟩
    · exact ⟨huX, Or.inr ((finAdjBool_eq_true_iff x ⟨(tcCliqueReps x)[q],
        tcCliqueRep_lt x q⟩ u).mp hadj)⟩

lemma tcCliqueOf_nodup (x : HarmlessSetInstance) (r : ℕ) : (tcCliqueOf x r).Nodup :=
  (List.nodup_range.filter _).filter _

lemma tcCliqueOf_lt (x : HarmlessSetInstance) (r u : ℕ) (hu : u ∈ tcCliqueOf x r) :
    u < x.graph.distinctVertices.length := by
  unfold tcCliqueOf at hu
  exact ((mem_tcOutside_iff x u).mp (List.mem_filter.mp hu).1).1

private lemma card_toFinset_eq_length {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → l.toFinset.card = l.length
  | [], _ => rfl
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.card_insert_of_notMem (List.mem_toFinset.not.mpr h.1),
      card_toFinset_eq_length h.2, List.length_cons]

lemma tcCliqueOf_classMinThr_eq (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (q : Fin (tcCliqueReps x).length) :
    classMinThrList x (tcCliqueOf x (tcCliqueReps x)[q]) =
      classThreshold x.finThreshold ((tcDecomp x).clique q)
        ((tcDecomp x).isOutsideClique q).nonempty := by
  set C := tcCliqueOf x (tcCliqueReps x)[q]
  set Cfin := (tcDecomp x).clique q
  have hmem_iff : ∀ u : Fin x.graph.distinctVertices.length, u ∈ Cfin ↔ u.val ∈ C :=
    tcDecomp_clique_eq_tcCliqueOf x q
  set thr := classThreshold x.finThreshold Cfin ((tcDecomp x).isOutsideClique q).nonempty
  obtain ⟨u₀, hu₀C, htu₀⟩ := exists_mem_classThreshold x.finThreshold Cfin
    ((tcDecomp x).isOutsideClique q).nonempty
  have hthr_le : thr ≤ x.graph.distinctVertices.length := by
    have := (hvalid u₀).2
    have hdeg := x.finGraph.degree_lt_card_verts u₀
    simp only [Fintype.card_fin] at hdeg
    omega
  have hnone_lt : ∀ k < thr, (C.any fun u => decide (tCap x u = k)) = false := by
    intro k hk
    rw [List.any_eq_false]
    intro u hu
    rw [decide_eq_true_eq]
    intro heq
    have hu_lt := tcCliqueOf_lt x _ u hu
    have huC : (⟨u, hu_lt⟩ : Fin x.graph.distinctVertices.length) ∈ Cfin :=
      (hmem_iff ⟨u, hu_lt⟩).mpr hu
    have hle := classThreshold_le x.finThreshold Cfin ((tcDecomp x).isOutsideClique q).nonempty huC
    have htu := (tCap_eq_finThreshold x hvalid ⟨u, hu_lt⟩).symm.trans heq
    omega
  have hfind : (List.range (x.graph.distinctVertices.length + 1)).find?
      (fun thr' => C.any fun u => decide (tCap x u = thr')) = some thr := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨List.any_eq_true.mpr ⟨u₀.val, (hmem_iff u₀).mp hu₀C,
        decide_eq_true_eq.mpr ((tCap_eq_finThreshold x hvalid u₀).trans htu₀)⟩,
      List.range thr,
      (List.range (x.graph.distinctVertices.length + 1 - (thr + 1))).map (fun j => thr + 1 + j),
      ?_, fun k hk => ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.length_range] at h1
        by_cases hlt' : idx < thr
        · rw [List.getElem_range, List.getElem_append_left (by simp [hlt']), List.getElem_range]
        · by_cases heq : idx = thr
          · subst heq
            rw [List.getElem_range, List.getElem_append_right (by simp)]
            simp
          · have hgt : thr + 1 ≤ idx := by omega
            rw [List.getElem_range, List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            rw [List.getElem_cons]
            split_ifs
            · omega
            · simp only [List.getElem_map, List.getElem_range]; omega
    · simp [hnone_lt k (List.mem_range.mp hk)]
  rw [classMinThrList_def]
  rw [hfind]
  rfl

lemma tcCliqueOf_classAlpha_eq (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (q : Fin (tcCliqueReps x).length) :
    classAlphaList x (tcCliqueOf x (tcCliqueReps x)[q]) =
      classMinCount x.finThreshold ((tcDecomp x).clique q)
        ((tcDecomp x).isOutsideClique q).nonempty := by
  set C := tcCliqueOf x (tcCliqueReps x)[q]
  set Cfin := (tcDecomp x).clique q
  rw [classAlphaList_def, classMinCount_def]
  rw [tcCliqueOf_classMinThr_eq x hvalid q]
  let filt := C.filter fun u =>
    decide (tCap x u = classThreshold x.finThreshold Cfin ((tcDecomp x).isOutsideClique q).nonempty)
  have hnodup : filt.Nodup := (tcCliqueOf_nodup x _).filter _
  rw [← card_toFinset_eq_length hnodup]
  refine Finset.card_bij (fun a ha => ⟨a, tcCliqueOf_lt x _ a
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩)
    (fun a ha => ?_) (fun a₁ _ a₂ _ h => congrArg Fin.val h) (fun b hb => ?_)
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp ha)
    have hlt := tcCliqueOf_lt x _ a hmem.1
    rw [Finset.mem_filter]
    refine ⟨(tcDecomp_clique_eq_tcCliqueOf x q ⟨a, hlt⟩).mpr hmem.1, ?_⟩
    rw [← tCap_eq_finThreshold x hvalid ⟨a, hlt⟩]
    exact decide_eq_true_eq.mp hmem.2
  · obtain ⟨hbC, hbt⟩ := Finset.mem_filter.mp hb
    refine ⟨b.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(tcDecomp_clique_eq_tcCliqueOf x q b).mp hbC, ?_⟩), Fin.ext rfl⟩
    rw [tCap_eq_finThreshold x hvalid b, hbt]
    exact decide_eq_true rfl

lemma tcCliqueOf_length_eq (x : HarmlessSetInstance) (q : Fin (tcCliqueReps x).length) :
    (tcCliqueOf x (tcCliqueReps x)[q]).length = ((tcDecomp x).clique q).card := by
  rw [← card_toFinset_eq_length (tcCliqueOf_nodup x (tcCliqueReps x)[q])]
  refine Finset.card_bij (fun a ha => ⟨a, tcCliqueOf_lt x _ a (List.mem_toFinset.mp ha)⟩)
    (fun a ha => (tcDecomp_clique_eq_tcCliqueOf x q _).mpr (List.mem_toFinset.mp ha))
    (fun a₁ _ a₂ _ h => congrArg Fin.val h)
    (fun b hb => ⟨b.val, List.mem_toFinset.mpr ((tcDecomp_clique_eq_tcCliqueOf x q b).mp hb),
      Fin.ext rfl⟩)

/-- Subset of `greedyTwinCover x` selected by `maskCode` as a `Finset`. -/
noncomputable def tcSXFinset (x : HarmlessSetInstance) (maskCode : ℕ) :
    Finset (Fin x.graph.distinctVertices.length) :=
  (tcDecomp x).X.filter fun w =>
    ∃ idx : Fin (greedyTwinCover x).length,
      (greedyTwinCover x)[idx] = w.val ∧ digit 2 maskCode idx.val = 1

lemma tcSXFinset_subset (x : HarmlessSetInstance) (maskCode : ℕ) :
    tcSXFinset x maskCode ⊆ (tcDecomp x).X :=
  Finset.filter_subset _ _

lemma tcSX_nodup (x : HarmlessSetInstance) (maskCode : ℕ) :
    (tcSX x maskCode).Nodup := by
  unfold tcSX
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro idx₁ h₁ idx₂ h₂ heq
  have h1 := List.mem_range.mp (List.mem_filter.mp h₁).1
  have h2 := List.mem_range.mp (List.mem_filter.mp h₂).1
  rw [list_getD_eq_getElem_tc _ _ _ h1, list_getD_eq_getElem_tc _ _ _ h2] at heq
  exact (List.Nodup.getElem_inj_iff (greedyTwinCover_spec x).1).mp heq

lemma mem_tcSX_iff (x : HarmlessSetInstance) (maskCode : ℕ)
    (w : Fin x.graph.distinctVertices.length) :
    w ∈ tcSXFinset x maskCode ↔ w.val ∈ tcSX x maskCode := by
  unfold tcSXFinset tcSX
  simp only [Finset.mem_filter, mem_tcDecomp_X_iff, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, idx, hidx_eq, hdig⟩
    refine ⟨idx.val, ⟨idx.isLt, hdig⟩, ?_⟩
    rw [list_getD_eq_getElem_tc _ _ _ idx.isLt]
    exact hidx_eq
  · rintro ⟨idx, ⟨hidx_lt, hdig⟩, hget_eq⟩
    rw [list_getD_eq_getElem_tc _ _ _ hidx_lt] at hget_eq
    refine ⟨hget_eq ▸ List.getElem_mem hidx_lt, ⟨idx, hidx_lt⟩, hget_eq, hdig⟩

lemma tcSX_length_eq (x : HarmlessSetInstance) (maskCode : ℕ) :
    (tcSX x maskCode).length = (tcSXFinset x maskCode).card := by
  rw [← card_toFinset_eq_length (tcSX_nodup x maskCode)]
  have hlt : ∀ u ∈ tcSX x maskCode, u < x.graph.distinctVertices.length := by
    intro u hu
    unfold tcSX at hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
    have hidx_lt := List.mem_range.mp (List.mem_filter.mp hidx).1
    rw [list_getD_eq_getElem_tc _ _ _ hidx_lt]
    exact (greedyTwinCover_spec x).2.1 _ (List.getElem_mem hidx_lt)
  refine Finset.card_bij (fun a ha => ⟨a, hlt a (List.mem_toFinset.mp ha)⟩)
    (fun a ha => (mem_tcSX_iff x maskCode _).mpr (List.mem_toFinset.mp ha))
    (fun a₁ _ a₂ _ h => congrArg Fin.val h)
    (fun b hb => ⟨b.val, List.mem_toFinset.mpr ((mem_tcSX_iff x maskCode b).mp hb), Fin.ext rfl⟩)

lemma tcSX_filter_adj_card (x : HarmlessSetInstance) (maskCode : ℕ)
    (u : Fin x.graph.distinctVertices.length) :
    ((tcSX x maskCode).filter fun w => finAdjBool x u.val w).length =
      ((tcSXFinset x maskCode).filter fun w => x.finGraph.Adj u w).card := by
  have hnodup : ((tcSX x maskCode).filter fun w => finAdjBool x u.val w).Nodup :=
    (tcSX_nodup x maskCode).filter _
  rw [← card_toFinset_eq_length hnodup]
  have hlt : ∀ w ∈ (tcSX x maskCode).filter fun w => finAdjBool x u.val w,
      w < x.graph.distinctVertices.length := fun w hw => by
    have hmem := (List.mem_filter.mp hw).1
    unfold tcSX at hmem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmem
    have hidx_lt := List.mem_range.mp (List.mem_filter.mp hidx).1
    rw [list_getD_eq_getElem_tc _ _ _ hidx_lt]
    exact (greedyTwinCover_spec x).2.1 _ (List.getElem_mem hidx_lt)
  refine Finset.card_bij (fun a ha => ⟨a, hlt a (List.mem_toFinset.mp ha)⟩)
    (fun a ha => ?_) (fun a₁ _ a₂ _ h => congrArg Fin.val h) (fun b hb => ?_)
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_filter.mpr ⟨(mem_tcSX_iff x maskCode _).mpr hmem.1,
      (finAdjBool_eq_true_iff x u _).mp hmem.2⟩
  · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    exact ⟨b.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_tcSX_iff x maskCode b).mp hb1, (finAdjBool_eq_true_iff x u b).mpr hb2⟩), Fin.ext rfl⟩

lemma exists_maskCode_of_subset (x : HarmlessSetInstance)
    (S_X : Finset (Fin x.graph.distinctVertices.length)) (hSX : S_X ⊆ (tcDecomp x).X) :
    ∃ maskCode < 2 ^ (greedyTwinCover x).length, tcSXFinset x maskCode = S_X := by
  classical
  let ds : List ℕ :=
    (List.range (greedyTwinCover x).length).map fun idx =>
      if ∃ h : idx < (greedyTwinCover x).length,
          (⟨(greedyTwinCover x)[idx], (greedyTwinCover_spec x).2.1 _
            (List.getElem_mem h)⟩ : Fin _) ∈ S_X then 1 else 0
  have hds_lt : ∀ d ∈ ds, d < 2 := by
    intro d hd
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hd
    split_ifs <;> omega
  refine ⟨encodeDigitsList 2 ds, ?_, ?_⟩
  · have hlen : ds.length = (greedyTwinCover x).length := by simp [ds]
    rw [← hlen]
    exact encodeDigitsList_lt 2 ds hds_lt
  · ext w
    unfold tcSXFinset
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hwX, idx, hidx_eq, hdig⟩
      rw [digit_encodeDigitsList 2 ds hds_lt idx.val (by simp [ds, idx.isLt])] at hdig
      dsimp only [ds] at hdig
      rw [list_getD_eq_getElem_tc _ _ _ (by simp [idx.isLt]), List.getElem_map,
        List.getElem_range] at hdig
      split_ifs at hdig with hmem
      · have hweq : (⟨(greedyTwinCover x)[idx.val], (greedyTwinCover_spec x).2.1 _
            (List.getElem_mem hmem.1)⟩ : Fin _) = w := Fin.ext hidx_eq
        exact hweq ▸ hmem.2
    · intro hwS
      have hwX : w ∈ (tcDecomp x).X := hSX hwS
      have hw_tc : w.val ∈ greedyTwinCover x := (mem_tcDecomp_X_iff x w).mp hwX
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hw_tc
      refine ⟨hwX, ⟨idx, hidx_lt⟩, hidx_eq, ?_⟩
      rw [digit_encodeDigitsList 2 ds hds_lt idx (by simp [ds, hidx_lt])]
      dsimp only [ds]
      rw [list_getD_eq_getElem_tc _ _ _ (by simp [hidx_lt]), List.getElem_map, List.getElem_range]
      have hex : ∃ h : idx < (greedyTwinCover x).length,
          (⟨(greedyTwinCover x)[idx], (greedyTwinCover_spec x).2.1 _
            (List.getElem_mem h)⟩ : Fin _) ∈ S_X :=
        ⟨hidx_lt, (Fin.ext hidx_eq : (⟨(greedyTwinCover x)[idx], _⟩ : Fin _) = w) ▸ hwS⟩
      simp [hex]

lemma tcMaskValidBool_eq_true_iff (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (maskCode : ℕ) :
    tcMaskValidBool x maskCode = true ↔
      ∀ q : Fin (tcCliqueReps x).length,
        ((tcSXFinset x maskCode).filter fun w =>
          x.finGraph.Adj ((tcDecomp x).cliqueRep q) w).card + 1 ≤
          classThreshold x.finThreshold ((tcDecomp x).clique q)
            ((tcDecomp x).isOutsideClique q).nonempty := by
  unfold tcMaskValidBool
  rw [List.all_eq_true]
  constructor
  · intro hall q
    have hq := decide_eq_true_eq.mp (hall _ (List.getElem_mem q.isLt))
    have h1 := tcCliqueOf_classMinThr_eq x hvalid q
    have h2 := tcSX_filter_adj_card x maskCode ((tcDecomp x).cliqueRep q)
    rw [tcDecomp_cliqueRep_val] at h2
    have hq' : ((tcSX x maskCode).filter fun w => finAdjBool x (tcCliqueReps x)[q] w).length + 1 ≤
        classMinThrList x (tcCliqueOf x (tcCliqueReps x)[q]) := hq
    rw [h2, h1] at hq'
    exact hq'
  · intro hall q_val hq_mem
    obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hq_mem
    let qf : Fin (tcCliqueReps x).length := ⟨q, hq_lt⟩
    have hq := hall qf
    have h1 := tcCliqueOf_classMinThr_eq x hvalid qf
    have h2 := tcSX_filter_adj_card x maskCode ((tcDecomp x).cliqueRep qf)
    rw [tcDecomp_cliqueRep_val] at h2
    rw [← hq_eq]
    have hq' : ((tcSX x maskCode).filter fun w => finAdjBool x (tcCliqueReps x)[qf] w).length + 1 ≤
        classMinThrList x (tcCliqueOf x (tcCliqueReps x)[qf]) := by
      rw [h2, h1]; exact hq
    exact decide_eq_true_eq.mpr hq'

lemma tcClassCapList_eq (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (maskCode : ℕ) (j : Fin (tcClassReps x).length) :
    tcClassCapList x maskCode (tcClassReps x)[j] =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (tcCliqueReps x).length =>
          (tcDecomp x).classOf q = j),
        tcCliqueCap
          (classThreshold x.finThreshold ((tcDecomp x).clique q)
            ((tcDecomp x).isOutsideClique q).nonempty)
          (classMinCount x.finThreshold ((tcDecomp x).clique q)
            ((tcDecomp x).isOutsideClique q).nonempty)
          ((tcSXFinset x maskCode).filter fun w =>
            x.finGraph.Adj ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)) w).card
          ((tcDecomp x).clique q).card := by
  classical
  let D := tcDecomp x
  let f : ℕ → ℕ := fun q_val =>
    let C := tcCliqueOf x q_val
    let thr := classMinThrList x C
    let alpha := classAlphaList x C
    let nsx := ((tcSX x maskCode).filter fun w => finAdjBool x q_val w).length
    tcCliqueCap thr alpha nsx C.length
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a q_val => a + f q_val) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih => intro acc; simp [List.foldl_cons, ih, List.sum_cons]; omega
  unfold tcClassCapList
  change (((tcCliqueReps x).filter fun q => tcSameXNbBool x q (tcClassReps x)[j]).foldl
    (fun a q => a + f q) 0) = _
  rw [hfold, Nat.zero_add]
  let flt := (tcCliqueReps x).filter fun q => tcSameXNbBool x q (tcClassReps x)[j]
  have hnodup : flt.Nodup := (tcCliqueReps_nodup x).filter _
  have hsum_aux : ∀ (l : List ℕ), l.Nodup → (l.map f).sum = ∑ q ∈ l.toFinset, f q := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]
  rw [hsum_aux flt hnodup]
  have hclass_of_mem : ∀ (q_val : ℕ) (hq : q_val ∈ flt.toFinset),
      D.classOf ⟨(tcCliqueReps x).idxOf q_val, List.idxOf_lt_length_of_mem
        (List.mem_filter.mp (List.mem_toFinset.mp hq)).1⟩ = j := by
    intro q_val hq
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hidx_lt : (tcCliqueReps x).idxOf q_val < (tcCliqueReps x).length :=
      List.idxOf_lt_length_of_mem hmem.1
    set q : Fin (tcCliqueReps x).length := ⟨(tcCliqueReps x).idxOf q_val, hidx_lt⟩
    have hq_val_eq : (tcCliqueReps x)[q] = q_val := List.getElem_idxOf hidx_lt
    have hD_same : ∀ w ∈ D.X, (x.finGraph.Adj (D.cliqueRep q) w ↔
        x.finGraph.Adj (D.cliqueRep (D.classRep (D.classOf q))) w) := D.same_X_nb q
    have hsame_j : ∀ w ∈ greedyTwinCover x,
        finAdjBool x q_val w = finAdjBool x (tcClassReps x)[j] w := fun w hw =>
      beq_iff_eq.mp (List.all_eq_true.mp hmem.2 w hw)
    by_contra hne
    have hne_val : (tcClassReps x)[D.classOf q] ≠ (tcClassReps x)[j] := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff (tcClassReps_nodup x)).mp h))
    have hsame_cls : tcSameXNbBool x (tcClassReps x)[D.classOf q] (tcClassReps x)[j] = true := by
      unfold tcSameXNbBool
      rw [List.all_eq_true]
      intro w hw
      have hw_lt := (greedyTwinCover_spec x).2.1 w hw
      have hwX : (⟨w, hw_lt⟩ : Fin x.graph.distinctVertices.length) ∈ D.X :=
        (mem_tcDecomp_X_iff x ⟨w, hw_lt⟩).mpr hw
      have hadj_iff := hD_same ⟨w, hw_lt⟩ hwX
      apply beq_iff_eq.mpr
      have h1 : finAdjBool x (tcClassReps x)[D.classOf q] w = finAdjBool x q_val w := by
        apply Bool.eq_iff_iff.mpr
        have hlt1 := tcClassRep_lt x (D.classOf q)
        have hlt2 : q_val < x.graph.distinctVertices.length := hq_val_eq ▸ tcCliqueRep_lt x q
        rw [finAdjBool_eq_true_iff x ⟨(tcClassReps x)[D.classOf q], hlt1⟩ ⟨w, hw_lt⟩,
          finAdjBool_eq_true_iff x ⟨q_val, hlt2⟩ ⟨w, hw_lt⟩]
        have hval1 : D.cliqueRep (D.classRep (D.classOf q)) =
            ⟨(tcClassReps x)[D.classOf q], hlt1⟩ :=
          Fin.ext (tcDecomp_cliqueRep_classRep_val x (D.classOf q))
        have hqrep : D.cliqueRep q = ⟨q_val, hlt2⟩ :=
          Fin.ext ((tcDecomp_cliqueRep_val x q).trans hq_val_eq)
        rw [← hval1, ← hqrep]
        exact hadj_iff.symm
      exact h1.trans (hsame_j w hw)
    have hj1 : (tcClassReps x)[D.classOf q] ∈ tcClassReps x := List.getElem_mem (D.classOf q).isLt
    have hj2 : (tcClassReps x)[j] ∈ tcClassReps x := List.getElem_mem j.isLt
    rcases lt_or_gt_of_ne hne_val with hlt1 | hlt2
    · have hfalse := tcClassRep_eq_false_of_lt hj1 hj2 hlt1
      change tcSameXNbBool x (tcClassReps x)[D.classOf q] (tcClassReps x)[j] = false at hfalse
      rw [hsame_cls] at hfalse; cases hfalse
    · have hfalse := tcClassRep_eq_false_of_lt hj2 hj1 hlt2
      change tcSameXNbBool x (tcClassReps x)[j] (tcClassReps x)[D.classOf q] = false at hfalse
      have hsym : tcSameXNbBool x (tcClassReps x)[j] (tcClassReps x)[D.classOf q] = true := by
        unfold tcSameXNbBool at hsame_cls ⊢
        simp only [List.all_eq_true, beq_iff_eq] at hsame_cls ⊢
        intro w hw; exact (hsame_cls w hw).symm
      rw [hsym] at hfalse; cases hfalse
  refine Finset.sum_bij'
    (fun q_val hq => ⟨(tcCliqueReps x).idxOf q_val, List.idxOf_lt_length_of_mem
      (List.mem_filter.mp (List.mem_toFinset.mp hq)).1⟩)
    (fun q _ => (tcCliqueReps x)[q])
    (fun q_val hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclass_of_mem q_val hq⟩)
    (fun q hq => ?_) (fun q_val hq => ?_) (fun q _ => ?_) (fun q_val hq => ?_)
  · have hqj : D.classOf q = j := (Finset.mem_filter.mp hq).2
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.getElem_mem q.isLt, ?_⟩)
    unfold tcSameXNbBool
    rw [List.all_eq_true]
    intro w hw
    have hw_lt := (greedyTwinCover_spec x).2.1 w hw
    have hwX : (⟨w, hw_lt⟩ : Fin x.graph.distinctVertices.length) ∈ D.X :=
      (mem_tcDecomp_X_iff x ⟨w, hw_lt⟩).mpr hw
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    have h1 := D.same_X_nb q ⟨w, hw_lt⟩ hwX
    rw [hqj] at h1
    have hlt_q := tcCliqueRep_lt x q
    have hlt_j := tcClassRep_lt x j
    rw [finAdjBool_eq_true_iff x ⟨(tcCliqueReps x)[q], hlt_q⟩ ⟨w, hw_lt⟩,
      finAdjBool_eq_true_iff x ⟨(tcClassReps x)[j], hlt_j⟩ ⟨w, hw_lt⟩]
    have hval1 : D.cliqueRep q = ⟨(tcCliqueReps x)[q], hlt_q⟩ :=
      Fin.ext (tcDecomp_cliqueRep_val x q)
    have hval2 : D.cliqueRep (D.classRep j) = ⟨(tcClassReps x)[j], hlt_j⟩ :=
      Fin.ext (tcDecomp_cliqueRep_classRep_val x j)
    rwa [← hval1, ← hval2]
  · exact List.getElem_idxOf (List.idxOf_lt_length_of_mem
      (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)
  · exact Fin.ext ((List.Nodup.getElem_inj_iff (tcCliqueReps_nodup x)).mp
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem q.isLt))))
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hidx_lt : (tcCliqueReps x).idxOf q_val < (tcCliqueReps x).length :=
      List.idxOf_lt_length_of_mem hmem.1
    set q : Fin (tcCliqueReps x).length := ⟨(tcCliqueReps x).idxOf q_val, hidx_lt⟩
    have hq_val_eq : (tcCliqueReps x)[q] = q_val := List.getElem_idxOf hidx_lt
    have hqj := hclass_of_mem q_val hq
    dsimp only [f]
    have hq_rep_val : finAdjBool x q_val = finAdjBool x ((tcDecomp x).cliqueRep q).val := by
      rw [tcDecomp_cliqueRep_val, hq_val_eq]
    rw [← hq_val_eq, tcCliqueOf_classMinThr_eq x hvalid q, tcCliqueOf_classAlpha_eq x hvalid q,
      tcCliqueOf_length_eq x q]
    congr 1
    have hfilt_eq : ((tcSX x maskCode).filter fun w => finAdjBool x (tcCliqueReps x)[q] w).length =
        ((tcSXFinset x maskCode).filter fun w => x.finGraph.Adj (D.cliqueRep q) w).card := by
      have h1 := tcSX_filter_adj_card x maskCode (D.cliqueRep q)
      rw [tcDecomp_cliqueRep_val] at h1
      exact h1
    rw [hfilt_eq]
    congr 1
    ext w
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hw
    have hwX : w ∈ D.X := tcSXFinset_subset x maskCode hw
    have hnb := D.same_X_nb q w hwX
    rwa [hqj] at hnb

end Papers.arxiv_2111_06267
