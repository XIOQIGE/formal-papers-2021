module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.AlgorithmAnalysis
public import Papers.arxiv_2107_07841.HardInstance
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimality of the Two-Pass Meta-Algorithm Analysis (Section 4.2)

This module proves Theorem `thm:opt_analysis` (`opt_analysis_upper_bound` and
`opt_analysis_asymptotic_tight`, main.tex:583–626) on the hard input instance
`hardInstanceGraph N` / `hardInstanceStream N` from `HardInstance.lean`, establishing exact
deterministic characterizations of `S_L` and `S_R` and showing that Algorithm 3 finds at most
`((1 / (d + p) - 1 / (2 * d)) * p) * μ(G) + 9 * √(N * ln N) + 4` vertex-disjoint 3-augmenting
paths with high probability.
-/

namespace Papers.arxiv_2107_07841

public section

/-! ### 3. Deterministic Analysis of `S_L` and `S_R` on `(G, π, M)` -/

section DeterministicHardInstance

/-- The block of edges in `π_{G_L}` corresponding to a single left vertex `a_in^i`. -/
private def slBlock (N : ℕ) (bit : Fin N → Bool) (i : Fin N) : List (HardVert N × HardVert N) :=
  if bit i = true then
    ((List.finRange N).filter fun j => decide (j ≤ i)).map fun j => (Sum.inl i, Sum.inr j)
  else []

/-- The block of edges in `π_{G_R}^{swap}` corresponding to a single `a_out^i`. -/
private def srSwapBlock (N : ℕ) (bit : Fin N → Bool) (i : Fin N) :
    List (HardVert N × HardVert N) :=
  ((List.finRange N).filter fun j => decide (j ≤ i ∧ bit j = true)).map
    fun j => (Sum.inl j, Sum.inr i)

private theorem substream_SL_eq {N : ℕ}
    (mask : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool) :
    let M := hardInstanceM N
    let M' := subsampleEdges M mask
    let bit : Fin N → Bool := fun i => mask (hardMEquiv N i)
    substream (hardInstanceStream N) (BipartiteGraph.leftVerts M')
      (Finset.univ \ BipartiteGraph.rightVerts M) =
    (List.finRange N).reverse.flatMap (slBlock N bit) := by
  intro M M' bit
  have hmemA' : ∀ i : Fin N, Sum.inl i ∈ BipartiteGraph.leftVerts M' ↔ bit i = true := by
    intro i
    rw [BipartiteGraph.mem_leftVerts_iff]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨heM, hmask⟩ := mem_subsampleEdges_iff.mp hb
      rcases Finset.mem_image.mp heM with ⟨i', _, heEq⟩
      have h1 : i' = i := Sum.inl.inj (congrArg Prod.fst heEq)
      subst h1
      have hsub : (⟨(Sum.inl i', b), heM⟩ : {x // x ∈ M}) = hardMEquiv N i' :=
        Subtype.ext heEq.symm
      dsimp only [bit]
      rwa [← hsub]
    · intro hbi
      exact ⟨Sum.inl i, mem_subsampleEdges_iff.mpr ⟨(hardMEquiv N i).2, hbi⟩⟩
  have hnotB : ∀ j : Fin N, Sum.inl j ∉ (Finset.univ \ BipartiteGraph.rightVerts M) := fun j h =>
    (Finset.mem_sdiff.mp h).2 (mem_rightVerts_hardInstanceM.mpr ⟨j, rfl⟩)
  have hmemB : ∀ j : Fin N, Sum.inr j ∈ (Finset.univ \ BipartiteGraph.rightVerts M) := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases mem_rightVerts_hardInstanceM.mp h with ⟨k, hk⟩
      exact Sum.inr_ne_inl hk⟩
  have hMnil : substream (hardInstanceStreamM N) (BipartiteGraph.leftVerts M')
      (Finset.univ \ BipartiteGraph.rightVerts M) = [] := by
    rw [substream_eq_filter, List.filter_eq_nil_iff]
    intro e he
    rcases Finset.mem_image.mp (mem_hardInstanceStreamM.mp he) with ⟨i, _, rfl⟩
    simp [hnotB i]
  have hERnil : substream (hardInstanceStreamER N) (BipartiteGraph.leftVerts M')
      (Finset.univ \ BipartiteGraph.rightVerts M) = [] := by
    rw [substream_eq_filter, List.filter_eq_nil_iff]
    intro e he
    rcases Finset.mem_image.mp (mem_hardInstanceStreamER.mp he) with ⟨⟨i, j⟩, _, rfl⟩
    simp [hnotB j]
  rw [hardInstanceStream_eq, substream_append, substream_append, hMnil, hERnil, List.nil_append,
    List.append_nil, substream_eq_filter, hardInstanceStreamEL_eq, List.filter_flatMap]
  congr 1
  funext i
  dsimp only [slBlock]
  by_cases hbi : bit i = true
  · simp only [hbi, ↓reduceIte]
    rw [List.filter_eq_self]
    intro e he
    rcases List.mem_map.mp he with ⟨j, _, rfl⟩
    simp [hmemA' i, hbi, hmemB j]
  · have hbi' : bit i = false := Bool.eq_false_iff.mpr hbi
    simp only [hbi', Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨j, _, rfl⟩
    simp [hmemA' i, hbi]

private theorem substream_SR_swap_eq {N : ℕ}
    (mask : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool) :
    let M := hardInstanceM N
    let M' := subsampleEdges M mask
    let bit : Fin N → Bool := fun i => mask (hardMEquiv N i)
    (substream (hardInstanceStream N) (Finset.univ \ BipartiteGraph.leftVerts M)
      (BipartiteGraph.rightVerts M')).map Prod.swap =
    (List.finRange N).reverse.flatMap (srSwapBlock N bit) := by
  intro M M' bit
  have hmemB' : ∀ j : Fin N, Sum.inl j ∈ BipartiteGraph.rightVerts M' ↔ bit j = true := by
    intro j
    rw [BipartiteGraph.mem_rightVerts_iff]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨heM, hmask⟩ := mem_subsampleEdges_iff.mp ha
      rcases Finset.mem_image.mp heM with ⟨j', _, heEq⟩
      have h1 : j' = j := Sum.inl.inj (congrArg Prod.snd heEq)
      subst h1
      have hsub : (⟨(a, Sum.inl j'), heM⟩ : {x // x ∈ M}) = hardMEquiv N j' :=
        Subtype.ext heEq.symm
      dsimp only [bit]
      rwa [← hsub]
    · intro hbj
      exact ⟨Sum.inl j, mem_subsampleEdges_iff.mpr ⟨(hardMEquiv N j).2, hbj⟩⟩
  have hnotA : ∀ i : Fin N, Sum.inl i ∉ (Finset.univ \ BipartiteGraph.leftVerts M) := fun i h =>
    (Finset.mem_sdiff.mp h).2 (mem_leftVerts_hardInstanceM.mpr ⟨i, rfl⟩)
  have hmemA : ∀ i : Fin N, Sum.inr i ∈ (Finset.univ \ BipartiteGraph.leftVerts M) := fun i =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases mem_leftVerts_hardInstanceM.mp h with ⟨k, hk⟩
      exact Sum.inr_ne_inl hk⟩
  have hMnil : substream (hardInstanceStreamM N) (Finset.univ \ BipartiteGraph.leftVerts M)
      (BipartiteGraph.rightVerts M') = [] := by
    rw [substream_eq_filter, List.filter_eq_nil_iff]
    intro e he
    rcases Finset.mem_image.mp (mem_hardInstanceStreamM.mp he) with ⟨i, _, rfl⟩
    simp [hnotA i]
  have hELnil : substream (hardInstanceStreamEL N) (Finset.univ \ BipartiteGraph.leftVerts M)
      (BipartiteGraph.rightVerts M') = [] := by
    rw [substream_eq_filter, List.filter_eq_nil_iff]
    intro e he
    rcases Finset.mem_image.mp (mem_hardInstanceStreamEL.mp he) with ⟨⟨i, j⟩, _, rfl⟩
    simp [hnotA i]
  rw [hardInstanceStream_eq, substream_append, substream_append, hMnil, hELnil, List.nil_append,
    List.nil_append, substream_eq_filter, hardInstanceStreamER_eq, List.filter_flatMap,
    List.map_flatMap]
  congr 1
  funext i
  dsimp only [srSwapBlock]
  rw [List.filter_map, List.map_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [Function.comp_apply]
  simp only [hmemA i, hmemB' j, true_and]
  by_cases h1 : j ≤ i <;> by_cases h2 : bit j = true <;> simp [h1, h2]

/-- Exact closed-form block update for `S_L`: processing `slBlock N bit i` adds the single edge
`(Sum.inl i, Sum.inr ⟨S.card / d, _⟩)` if `bit i = true` and `S.card / d ≤ i.val`, and otherwise
leaves `S` unchanged. -/
private theorem foldl_slBlock_eq {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool) (i : Fin N)
    (S : Finset (HardVert N × HardVert N))
    (hdegA0 : BipartiteGraph.degA S (Sum.inl i) = 0)
    (hprofile : ∀ j : Fin N, BipartiteGraph.degB S (Sum.inr j) =
      if j.val < S.card / d then d else if j.val = S.card / d then S.card % d else 0) :
    (slBlock N bit i).foldl (greedySemiStep d) S =
      if h : bit i = true ∧ S.card / d ≤ i.val then
        insert (Sum.inl i, Sum.inr ⟨S.card / d, lt_of_le_of_lt h.2 i.isLt⟩) S
      else S := by
  have hnoop : ∀ (js : List (Fin N)) (T : Finset (HardVert N × HardVert N)),
      (∀ j ∈ js, BipartiteGraph.degA T (Sum.inl i) ≠ 0 ∨ d ≤ BipartiteGraph.degB T (Sum.inr j)) →
      (js.map fun j => (Sum.inl i, Sum.inr j)).foldl (greedySemiStep d) T = T := by
    intro js T hrej
    induction js with
    | nil => rfl
    | cons j rest ih =>
      rw [List.map_cons, List.foldl_cons]
      have hstep : greedySemiStep d T (Sum.inl i, Sum.inr j) = T := by
        apply greedySemiStep_of_reject
        rintro ⟨hA, hB⟩
        rcases hrej j List.mem_cons_self with hA' | hB'
        · exact hA' hA
        · dsimp only at hB; omega
      rw [hstep]
      exact ih fun j' hj' => hrej j' (List.mem_cons_of_mem j hj')
  dsimp only [slBlock]
  by_cases hbi : bit i = true
  · simp only [hbi, ↓reduceIte, true_and]
    by_cases hle : S.card / d ≤ i.val
    · simp only [hle, ↓reduceDIte]
      set j₀ : Fin N := ⟨S.card / d, lt_of_le_of_lt hle i.isLt⟩
      let full := (List.finRange N).filter fun j => decide (j ≤ i)
      have hsplit : full =
          (full.filter fun j => decide (j < j₀)) ++
          j₀ :: (full.filter fun j => decide (j₀ < j)) := by
        have hsorted : full.Pairwise (· < ·) :=
          (List.pairwise_lt_finRange N).filter _
        have hlt_eq : (full.filter fun j => decide (j < j₀)) ++
            (full.filter fun j => decide (j = j₀)) ++
            (full.filter fun j => decide (j₀ < j)) = full := by
          generalize full = L at hsorted ⊢
          induction L with
          | nil => simp
          | cons x xs ih =>
            rw [List.pairwise_cons] at hsorted
            have ih' := ih hsorted.2
            simp only [List.filter_cons]
            rcases lt_trichotomy x j₀ with hlt | rfl | hgt
            · have hne : x ≠ j₀ := ne_of_lt hlt
              have hng : ¬ j₀ < x := not_lt.mpr hlt.le
              simp only [hlt, hne, hng, decide_true, decide_false, ↓reduceIte,
                Bool.false_eq_true, List.cons_append]
              congr 1
            · have h1 : xs.filter (fun j => decide (j < j₀)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; simp [not_lt.mpr (hsorted.1 y hy).le]
              have h2 : xs.filter (fun j => decide (j = j₀)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; simp [(ne_of_lt (hsorted.1 y hy)).symm]
              have h3 : xs.filter (fun j => decide (j₀ < j)) = xs := by
                rw [List.filter_eq_self]
                intro y hy; simp [hsorted.1 y hy]
              simp [h1, h2, h3]
            · have hnl : ¬ x < j₀ := not_lt.mpr hgt.le
              have hne : x ≠ j₀ := ne_of_gt hgt
              have h1 : xs.filter (fun j => decide (j < j₀)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; simp [not_lt.mpr (lt_trans hgt (hsorted.1 y hy)).le]
              have h2 : xs.filter (fun j => decide (j = j₀)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; simp [(ne_of_lt (lt_trans hgt (hsorted.1 y hy))).symm]
              have h3 : xs.filter (fun j => decide (j₀ < j)) = xs := by
                rw [List.filter_eq_self]
                intro y hy; simp [lt_trans hgt (hsorted.1 y hy)]
              simp [hnl, hne, hgt, h1, h2, h3]
        have hmid : full.filter (fun j => decide (j = j₀)) = [j₀] := by
          have hj0_mem : j₀ ∈ full := by
            simp only [full, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact hle
          have hnod : (full.filter fun j => decide (j = j₀)).Nodup :=
            ((List.nodup_finRange N).filter _).filter _
          cases hL : full.filter (fun j => decide (j = j₀)) with
          | nil =>
            exfalso
            have : j₀ ∈ ([] : List (Fin N)) := hL ▸ List.mem_filter.mpr ⟨hj0_mem, by simp⟩
            simp at this
          | cons a rest =>
            have ha : a = j₀ := by
              have : a ∈ full.filter (fun j => decide (j = j₀)) := hL ▸ List.mem_cons_self
              simpa using (List.mem_filter.mp this).2
            subst ha
            cases rest with
            | nil => rfl
            | cons b bs =>
              exfalso
              rw [hL, List.nodup_cons] at hnod
              have hb : b = j₀ := by
                have : b ∈ full.filter (fun j => decide (j = j₀)) :=
                  hL ▸ List.mem_cons_of_mem j₀ List.mem_cons_self
                simpa using (List.mem_filter.mp this).2
              exact hnod.1 (hb ▸ List.mem_cons_self)
        rw [hmid, List.append_assoc, List.singleton_append] at hlt_eq
        exact hlt_eq.symm
      change (full.map fun j => (Sum.inl i, Sum.inr j)).foldl (greedySemiStep d) S = _
      rw [hsplit, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons]
      have hpre : ((full.filter fun j => decide (j < j₀)).map
          fun j => (Sum.inl i, Sum.inr j)).foldl (greedySemiStep d) S = S := by
        refine hnoop _ S fun j hj => Or.inr ?_
        have hlt' : j < j₀ := by simpa using (List.mem_filter.mp hj).2
        have hlt : j.val < S.card / d := hlt'
        rw [hprofile j]
        simp [hlt]
      rw [hpre]
      have hdegB_j0 : BipartiteGraph.degB S (Sum.inr j₀) = S.card % d := by
        rw [hprofile j₀]
        simp [j₀]
      have hlt_mod : BipartiteGraph.degB S (Sum.inr j₀) < d := by
        rw [hdegB_j0]
        exact Nat.mod_lt _ hd
      have hacc : greedySemiStep d S (Sum.inl i, Sum.inr j₀) =
          insert (Sum.inl i, Sum.inr j₀) S :=
        greedySemiStep_of_accept hdegA0 hlt_mod
      rw [hacc]
      refine hnoop _ (insert (Sum.inl i, Sum.inr j₀) S) fun j _ => Or.inl ?_
      have hnotS : (Sum.inl i, Sum.inr j₀) ∉ S := fun hmem => by
        have hpos := BipartiteGraph.degA_pos_iff.mpr
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨Sum.inr j₀, hmem⟩)
        omega
      rw [BipartiteGraph.degA_insert hnotS]
      simp [hdegA0]
    · simp only [hle, ↓reduceDIte]
      refine hnoop _ S fun j hj => Or.inr ?_
      have hj_le : j.val ≤ i.val := by
        simpa using (List.mem_filter.mp hj).2
      have hlt : j.val < S.card / d := by omega
      rw [hprofile j]
      simp [hlt]
  · simp [hbi]

/-- Helper updating the `B_out` degree profile after inserting
`(Sum.inl i, Sum.inr ⟨S.card / d, _⟩)`. -/
private theorem slProfile_insert {N d : ℕ} (hd : 1 ≤ d) {i : Fin N}
    {S : Finset (HardVert N × HardVert N)} (hle : S.card / d ≤ i.val)
    (hnotS : (Sum.inl i, Sum.inr ⟨S.card / d, lt_of_le_of_lt hle i.isLt⟩) ∉ S)
    (hprofile : ∀ j : Fin N, BipartiteGraph.degB S (Sum.inr j) =
      if j.val < S.card / d then d else if j.val = S.card / d then S.card % d else 0) :
    let e := (Sum.inl i, Sum.inr (⟨S.card / d, lt_of_le_of_lt hle i.isLt⟩ : Fin N))
    ∀ j : Fin N, BipartiteGraph.degB (insert e S) (Sum.inr j) =
      if j.val < (insert e S).card / d then d
      else if j.val = (insert e S).card / d then (insert e S).card % d else 0 := by
  intro e j
  rw [BipartiteGraph.degB_insert hnotS, Finset.card_insert_of_notMem hnotS, hprofile j]
  have hmod_lt : S.card % d < d := Nat.mod_lt _ hd
  have hdiv_eq := Nat.div_add_mod S.card d
  dsimp only [e]
  simp only [Sum.inr.injEq, Fin.ext_iff]
  by_cases hwrap : S.card % d + 1 < d
  · have hq : (S.card + 1) / d = S.card / d := by
      have h1 : S.card + 1 = d * (S.card / d) + (S.card % d + 1) := by omega
      rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hwrap, add_zero]
    have hr : (S.card + 1) % d = S.card % d + 1 := by
      have h1 : S.card + 1 = d * (S.card / d) + (S.card % d + 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    rw [hq, hr]
    split_ifs <;> omega
  · have hrem : S.card % d + 1 = d := by omega
    have hq : (S.card + 1) / d = S.card / d + 1 := by
      have h1 : S.card + 1 = d * (S.card / d + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_div_cancel_left _ hd]
    have hr : (S.card + 1) % d = 0 := by
      have h1 : S.card + 1 = d * (S.card / d + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
    rw [hq, hr]
    split_ifs <;> omega

/-- Decreasing list of indices `{i : Fin N | m ≤ i.val}`, defined directly on `k = N - m`. -/
private def decIndices (N : ℕ) : (k : ℕ) → k ≤ N → List (Fin N)
  | 0, _ => []
  | k + 1, hk => decIndices N k (by omega) ++ [⟨N - 1 - k, by omega⟩]

private theorem decIndices_full (N : ℕ) : decIndices N N le_rfl = (List.finRange N).reverse := by
  have hgen : ∀ k (hk : k ≤ N),
      decIndices N k hk = ((List.finRange N).reverse).take k := by
    intro k
    induction k with
    | zero => intro _; simp [decIndices]
    | succ k ih =>
      intro hk
      rw [decIndices, ih (by omega), List.take_succ_eq_append_getElem
        (by simp; omega)]
      congr 1
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange]
      congr 1
  rw [hgen N le_rfl, List.take_of_length_le (by simp)]

/-- State of `S_L` after processing the top `k` indices `N - 1, ..., N - k`. -/
private def slPrefixState (N d : ℕ) (bit : Fin N → Bool) (k : ℕ) (hk : k ≤ N) :
    Finset (HardVert N × HardVert N) :=
  ((decIndices N k hk).flatMap (slBlock N bit)).foldl (greedySemiStep d) ∅

private theorem slPrefixState_full {N d : ℕ} (bit : Fin N → Bool) :
    slPrefixState N d bit N le_rfl =
      greedySemiMatching d ((List.finRange N).reverse.flatMap (slBlock N bit)) := by
  simp [slPrefixState, decIndices_full, greedySemiMatching_eq_foldl]

private theorem slPrefixState_inv {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool) :
    ∀ k (hk : k ≤ N),
      (∀ e ∈ slPrefixState N d bit k hk,
        ∃ i j : Fin N, e = (Sum.inl i, Sum.inr j) ∧ N - k ≤ i.val ∧ bit i = true) ∧
      (∀ j : Fin N, BipartiteGraph.degB (slPrefixState N d bit k hk) (Sum.inr j) =
        if j.val < (slPrefixState N d bit k hk).card / d then d
        else if j.val = (slPrefixState N d bit k hk).card / d
        then (slPrefixState N d bit k hk).card % d else 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun e he => by simp [slPrefixState, decIndices] at he, fun j => ?_⟩
    simp [slPrefixState, decIndices, BipartiteGraph.degB_empty]
  | succ k ih =>
    intro hk
    have ⟨hdom, hprof⟩ := ih (by omega)
    set i : Fin N := ⟨N - 1 - k, by omega⟩
    have hstep_eq : slPrefixState N d bit (k + 1) hk =
        (slBlock N bit i).foldl (greedySemiStep d) (slPrefixState N d bit k (by omega)) := by
      simp [slPrefixState, decIndices, List.flatMap_append, List.foldl_append, i]
    have hdegA0 : BipartiteGraph.degA (slPrefixState N d bit k (by omega)) (Sum.inl i) = 0 := by
      rw [BipartiteGraph.degA_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hEq
      obtain ⟨i', j', rfl, hi', _⟩ := hdom e he
      have : i' = i := Sum.inl.inj hEq
      simp only [i, Fin.ext_iff] at this
      omega
    rw [hstep_eq, foldl_slBlock_eq hd bit i _ hdegA0 hprof]
    split_ifs with hacc
    · have hnotS : (Sum.inl i,
          Sum.inr ⟨(slPrefixState N d bit k (by omega)).card / d,
            lt_of_le_of_lt hacc.2 i.isLt⟩) ∉ slPrefixState N d bit k (by omega) := fun hmem => by
        obtain ⟨i', _, hEq, hi', _⟩ := hdom _ hmem
        have : i = i' := Sum.inl.inj (congrArg Prod.fst hEq)
        simp only [i, Fin.ext_iff] at this
        omega
      refine ⟨fun e he => ?_, slProfile_insert hd hacc.2 hnotS hprof⟩
      rcases Finset.mem_insert.mp he with rfl | hOld
      · exact ⟨i, ⟨_, _⟩, rfl, by dsimp only [i]; omega, hacc.1⟩
      · obtain ⟨i', j', rfl, hi', hbi'⟩ := hdom e hOld
        exact ⟨i', j', rfl, by omega, hbi'⟩
    · refine ⟨fun e he => ?_, hprof⟩
      obtain ⟨i', j', rfl, hi', hbi'⟩ := hdom e he
      exact ⟨i', j', rfl, by omega, hbi'⟩

private theorem slPrefixState_step {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool)
    {k : ℕ} (hk : k + 1 ≤ N) :
    let i : Fin N := ⟨N - 1 - k, by omega⟩
    let S := slPrefixState N d bit k (by omega)
    slPrefixState N d bit (k + 1) hk =
      if h : bit i = true ∧ S.card / d ≤ i.val then
        insert (Sum.inl i, Sum.inr ⟨S.card / d, lt_of_le_of_lt h.2 i.isLt⟩) S
      else S := by
  intro i S
  have ⟨hdom, hprof⟩ := slPrefixState_inv hd bit k (by omega)
  have hstep_eq : slPrefixState N d bit (k + 1) hk =
      (slBlock N bit i).foldl (greedySemiStep d) S := by
    simp [slPrefixState, decIndices, List.flatMap_append, List.foldl_append, i, S]
  have hdegA0 : BipartiteGraph.degA S (Sum.inl i) = 0 := by
    rw [BipartiteGraph.degA_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hEq
    obtain ⟨i', j', rfl, hi', _⟩ := hdom e he
    have : i' = i := Sum.inl.inj hEq
    simp only [i, Fin.ext_iff] at this
    omega
  rw [hstep_eq, foldl_slBlock_eq hd bit i S hdegA0 hprof]

private theorem slPrefixState_mono {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    slPrefixState N d bit k₁ (h12.trans hk₂) ⊆ slPrefixState N d bit k₂ hk₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact Finset.Subset.rfl
  | succ k₂ ih =>
    by_cases hEq : k₁ = k₂ + 1
    · subst hEq; exact Finset.Subset.rfl
    · have hle : k₁ ≤ k₂ := by omega
      refine (ih hle (by omega)).trans ?_
      rw [slPrefixState_step hd bit hk₂]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl

private theorem slPrefixState_exact_partner {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool)
    {i j : Fin N}
    (hmem : (Sum.inl i, Sum.inr j) ∈ slPrefixState N d bit N le_rfl) :
    let k := N - 1 - i.val
    let Sprev := slPrefixState N d bit k (by omega)
    bit i = true ∧ Sprev.card / d ≤ i.val ∧ j.val = Sprev.card / d := by
  intro k Sprev
  have hrec : ∀ m (hm : m ≤ N),
      (Sum.inl i, Sum.inr j) ∈ slPrefixState N d bit m hm →
      k + 1 ≤ m ∧ bit i = true ∧ Sprev.card / d ≤ i.val ∧ j.val = Sprev.card / d := by
    intro m
    induction m with
    | zero => intro hm h; simp [slPrefixState, decIndices] at h
    | succ m ih =>
      intro hm h
      rw [slPrefixState_step hd bit hm] at h
      split_ifs at h with hacc
      · rcases Finset.mem_insert.mp h with hEq | hOld
        · have hiEq : i = ⟨N - 1 - m, by omega⟩ := Sum.inl.inj (congrArg Prod.fst hEq)
          have hmEq : m = k := by
            have := congrArg Fin.val hiEq
            dsimp only [k] at this ⊢
            omega
          subst hmEq
          have hjEq := Sum.inr.inj (congrArg Prod.snd hEq)
          have hjval : j.val = Sprev.card / d := by
            simpa [Fin.ext_iff, Sprev] using hjEq
          refine ⟨le_rfl, ?_, ?_, hjval⟩
          · simpa [← hiEq] using hacc.1
          · have hval : (⟨N - 1 - k, by omega⟩ : Fin N).val = i.val := congrArg Fin.val hiEq.symm
            rw [← hval]
            exact hacc.2
        · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hOld
          exact ⟨by omega, h2, h3, h4⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) h
        exact ⟨by omega, h2, h3, h4⟩
  exact (hrec N le_rfl hmem).2

private theorem sl_iMin_bound {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool)
    {i_min j_min : Fin N}
    (hmem : (Sum.inl i_min, Sum.inr j_min) ∈ slPrefixState N d bit N le_rfl) :
    (Finset.univ.filter fun k : Fin N => i_min ≤ k ∧ bit k = true).card ≤
      d * (i_min.val + 1) := by
  have ⟨_, hdiv_le, _⟩ := slPrefixState_exact_partner hd bit hmem
  set k₀ := N - 1 - i_min.val
  have hcard_le : (slPrefixState N d bit (k₀ + 1) (by omega)).card ≤ d * (i_min.val + 1) := by
    rw [slPrefixState_step hd bit (by omega)]
    split_ifs with hacc
    · have h1 : (slPrefixState N d bit k₀ (by omega)).card < d * (i_min.val + 1) := by
        have hlt := Nat.lt_div_mul_add (a := (slPrefixState N d bit k₀ (by omega)).card) hd
        have : ((slPrefixState N d bit k₀ (by omega)).card / d + 1) * d ≤ (i_min.val + 1) * d :=
          Nat.mul_le_mul_right d (Nat.succ_le_succ hdiv_le)
        nlinarith
      exact (Finset.card_insert_le _ _).trans (by omega)
    · have hlt := Nat.lt_div_mul_add (a := (slPrefixState N d bit k₀ (by omega)).card) hd
      have : ((slPrefixState N d bit k₀ (by omega)).card / d + 1) * d ≤ (i_min.val + 1) * d :=
        Nat.mul_le_mul_right d (Nat.succ_le_succ hdiv_le)
      nlinarith
  -- Every k ≥ i_min with bit k = true is matched in slPrefixState (k₀ + 1)
  have hsub : (Finset.univ.filter fun k : Fin N => i_min ≤ k ∧ bit k = true) ⊆
      (slPrefixState N d bit (k₀ + 1) (by omega)).image
        (fun e => match e.1 with | Sum.inl i => i | Sum.inr i => i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    set mk := N - 1 - k.val
    have hmk_le : mk ≤ k₀ := by dsimp only [mk, k₀]; have : i_min.val ≤ k.val := hk.1; omega
    have hmono : slPrefixState N d bit mk (by omega) ⊆ slPrefixState N d bit k₀ (by omega) :=
      slPrefixState_mono hd bit hmk_le (by omega)
    have hcard_mono := Finset.card_le_card hmono
    have hdiv_k : (slPrefixState N d bit mk (by omega)).card / d ≤ k.val :=
      (Nat.div_le_div_right hcard_mono).trans (hdiv_le.trans hk.1)
    have hki : (⟨N - 1 - mk, by omega⟩ : Fin N) = k := Fin.ext (by dsimp only [mk]; omega)
    have hacc_k : bit (⟨N - 1 - mk, by omega⟩ : Fin N) = true ∧
        (slPrefixState N d bit mk (by omega)).card / d ≤ (⟨N - 1 - mk, by omega⟩ : Fin N).val := by
      rw [hki]; exact ⟨hk.2, hdiv_k⟩
    have hin_mk1 : (Sum.inl k,
        Sum.inr ⟨(slPrefixState N d bit mk (by omega)).card / d,
          lt_of_le_of_lt hdiv_k k.isLt⟩) ∈ slPrefixState N d bit (mk + 1) (by omega) := by
      rw [slPrefixState_step hd bit (by omega)]
      dsimp only
      simp only [hacc_k, and_self, ↓reduceDIte]
      have heq : ((Sum.inl (⟨N - 1 - mk, by omega⟩ : Fin N),
          Sum.inr (⟨(slPrefixState N d bit mk (by omega)).card / d,
            lt_of_le_of_lt hacc_k.2 (by dsimp only; omega)⟩ : Fin N)) :
            HardVert N × HardVert N) =
          (Sum.inl k, Sum.inr ⟨(slPrefixState N d bit mk (by omega)).card / d,
            lt_of_le_of_lt hdiv_k k.isLt⟩) := by
        congr 1
        exact congrArg Sum.inl hki
      rw [heq]
      exact Finset.mem_insert_self _ _
    have hin_k01 := slPrefixState_mono hd bit (by omega : mk + 1 ≤ k₀ + 1) (by omega) hin_mk1
    exact Finset.mem_image.mpr ⟨_, hin_k01, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcard_le

private theorem sl_card_diff_le_interval {N d : ℕ} (hd : 1 ≤ d) (bit : Fin N → Bool)
    {i_min i_max : Fin N} (hle : i_min ≤ i_max) :
    (slPrefixState N d bit (N - i_min.val) (by omega)).card -
      (slPrefixState N d bit (N - 1 - i_max.val) (by omega)).card ≤
    (Finset.univ.filter fun k : Fin N => i_min ≤ k ∧ k ≤ i_max ∧ bit k = true).card := by
  have hgen : ∀ (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N),
      (slPrefixState N d bit k₂ hk₂).card - (slPrefixState N d bit k₁ (h12.trans hk₂)).card ≤
      (Finset.univ.filter fun k : Fin N =>
        N - k₂ ≤ k.val ∧ k.val < N - k₁ ∧ bit k = true).card := by
    intro k₁ k₂ h12 hk₂
    induction k₂ with
    | zero =>
      have : k₁ = 0 := by omega
      subst this; simp
    | succ k₂ ih =>
      by_cases hEq : k₁ = k₂ + 1
      · subst hEq; simp
      · have h12' : k₁ ≤ k₂ := by omega
        have hih := ih h12' (by omega)
        set idx : Fin N := ⟨N - 1 - k₂, by omega⟩
        have hmono := Finset.card_le_card (slPrefixState_mono hd bit h12' (by omega))
        rw [slPrefixState_step hd bit hk₂]
        split_ifs with hacc
        · have hstep_le : (insert ((Sum.inl idx,
              Sum.inr (⟨(slPrefixState N d bit k₂ (by omega)).card / d,
                lt_of_le_of_lt hacc.2 idx.isLt⟩ : Fin N)) : HardVert N × HardVert N)
              (slPrefixState N d bit k₂ (by omega))).card ≤
              (slPrefixState N d bit k₂ (by omega)).card + 1 := Finset.card_insert_le _ _
          have hmem_idx : idx ∈ Finset.univ.filter
              (fun k : Fin N => N - (k₂ + 1) ≤ k.val ∧ k.val < N - k₁ ∧ bit k = true) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
            exact ⟨by omega, by omega, hacc.1⟩
          have hnot_old : idx ∉ Finset.univ.filter
              (fun k : Fin N => N - k₂ ≤ k.val ∧ k.val < N - k₁ ∧ bit k = true) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
            omega
          have hsub : insert idx (Finset.univ.filter
              fun k : Fin N => N - k₂ ≤ k.val ∧ k.val < N - k₁ ∧ bit k = true) ⊆
              Finset.univ.filter
                fun k : Fin N => N - (k₂ + 1) ≤ k.val ∧ k.val < N - k₁ ∧ bit k = true := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hOld
            · exact hmem_idx
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOld ⊢
              exact ⟨by omega, hOld.2.1, hOld.2.2⟩
          have hcard_inc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_old] at hcard_inc
          dsimp only [idx] at hstep_le
          omega
        · refine hih.trans (Finset.card_le_card fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨by omega, hx.2.1, hx.2.2⟩
  have h1 := hgen (N - 1 - i_max.val) (N - i_min.val)
    (by have : i_min.val ≤ i_max.val := hle; omega) (by omega)
  refine h1.trans_eq ?_
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt1 := i_min.isLt
  have hlt2 := i_max.isLt
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by change i_min.val ≤ k.val; omega,
      by change k.val ≤ i_max.val; omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : i_min.val ≤ k.val := h1
    have h2' : k.val ≤ i_max.val := h2
    exact ⟨by omega, by omega, h3⟩

/-- Downward-closure helper for a single `i`-block of `S_R^{swap}`. -/
private theorem sr_block_downward {N d : ℕ} (bit : Fin N → Bool) (i : Fin N)
    (js : List (Fin N)) (S : Finset (HardVert N × HardVert N))
    (hsorted : js.Pairwise (· < ·))
    (hjs_bit : ∀ j ∈ js, bit j = true)
    (hjs_down : ∀ j₂ ∈ js, ∀ j₁ : Fin N, j₁ < j₂ → bit j₁ = true →
      Sum.inl j₁ ∈ BipartiteGraph.leftVerts S ∨ j₁ ∈ js)
    (hS_down : ∀ j₁ j₂ : Fin N, j₁ < j₂ → bit j₁ = true →
      Sum.inl j₂ ∈ BipartiteGraph.leftVerts S → Sum.inl j₁ ∈ BipartiteGraph.leftVerts S) :
    ∀ j₁ j₂ : Fin N, j₁ < j₂ → bit j₁ = true →
      Sum.inl j₂ ∈ BipartiteGraph.leftVerts
        ((js.map fun j => (Sum.inl j, Sum.inr i)).foldl (greedySemiStep d) S) →
      Sum.inl j₁ ∈ BipartiteGraph.leftVerts
        ((js.map fun j => (Sum.inl j, Sum.inr i)).foldl (greedySemiStep d) S) := by
  induction js generalizing S with
  | nil => exact hS_down
  | cons j₀ rest ih =>
    rw [List.pairwise_cons] at hsorted
    rw [List.map_cons, List.foldl_cons]
    have hj0_prev : ∀ j₁ : Fin N, j₁ < j₀ → bit j₁ = true →
        Sum.inl j₁ ∈ BipartiteGraph.leftVerts S := by
      intro j₁ hlt hb1
      rcases hjs_down j₀ List.mem_cons_self j₁ hlt hb1 with hIn | hMem
      · exact hIn
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (hsorted.1 j₁ hRest)) (lt_irrefl _)
    rw [greedySemiStep_eq_ite]
    split_ifs with hacc
    · apply ih (insert (Sum.inl j₀, Sum.inr i) S) hsorted.2
        (fun j hj => hjs_bit j (List.mem_cons_of_mem j₀ hj))
      · intro j₂ hj₂ j₁ hlt hb1
        rcases hjs_down j₂ (List.mem_cons_of_mem j₀ hj₂) j₁ hlt hb1 with hIn | hMem
        · left
          obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp hIn
          exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, Finset.mem_insert_of_mem hb⟩
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · left
            exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨Sum.inr i, Finset.mem_insert_self _ _⟩
          · exact Or.inr hRest
      · intro j₁ j₂ hlt hb1 hj₂
        obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp hj₂
        rcases Finset.mem_insert.mp hb with hEq | hOld
        · have hj2_eq : j₂ = j₀ := Sum.inl.inj (congrArg Prod.fst hEq)
          subst hj2_eq
          obtain ⟨b', hb'⟩ := BipartiteGraph.mem_leftVerts_iff.mp (hj0_prev j₁ hlt hb1)
          exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨b', Finset.mem_insert_of_mem hb'⟩
        · obtain ⟨b', hb'⟩ := BipartiteGraph.mem_leftVerts_iff.mp
            (hS_down j₁ j₂ hlt hb1 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, hOld⟩))
          exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨b', Finset.mem_insert_of_mem hb'⟩
    · by_cases hdegA : BipartiteGraph.degA S (Sum.inl j₀) = 0
      · -- Rejected because degB S (Sum.inr i) ≥ d, so all remaining edges in rest are rejected!
        have hBge : ¬ BipartiteGraph.degB S (Sum.inr i) < d := fun h => hacc ⟨hdegA, h⟩
        have hnoop : ∀ (L : List (Fin N)),
            (L.map fun j => (Sum.inl j, Sum.inr i)).foldl (greedySemiStep d) S = S := by
          intro L
          induction L with
          | nil => rfl
          | cons j' rs ihL =>
            rw [List.map_cons, List.foldl_cons]
            have hstep : greedySemiStep d S (Sum.inl j', Sum.inr i) = S :=
              greedySemiStep_of_reject fun h => hBge h.2
            rw [hstep, ihL]
        rw [hnoop rest]
        exact hS_down
      · -- j₀ is already in leftVerts S!
        have hj0_in : Sum.inl j₀ ∈ BipartiteGraph.leftVerts S :=
          BipartiteGraph.degA_pos_iff.mp (Nat.pos_of_ne_zero hdegA)
        apply ih S hsorted.2 (fun j hj => hjs_bit j (List.mem_cons_of_mem j₀ hj)) _ hS_down
        intro j₂ hj₂ j₁ hlt hb1
        rcases hjs_down j₂ (List.mem_cons_of_mem j₀ hj₂) j₁ hlt hb1 with hIn | hMem
        · exact Or.inl hIn
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · exact Or.inl hj0_in
          · exact Or.inr hRest

/-- State of `S_R^{swap}` after processing the top `k` indices `N - 1, ..., N - k`. -/
private def srPrefixState (N d : ℕ) (bit : Fin N → Bool) (k : ℕ) (hk : k ≤ N) :
    Finset (HardVert N × HardVert N) :=
  ((decIndices N k hk).flatMap (srSwapBlock N bit)).foldl (greedySemiStep d) ∅

private theorem srPrefixState_inv {N d : ℕ} (bit : Fin N → Bool) :
    ∀ k (hk : k ≤ N),
      (∀ e ∈ srPrefixState N d bit k hk,
        ∃ j i : Fin N, e = (Sum.inl j, Sum.inr i) ∧ N - k ≤ i.val ∧ j ≤ i ∧ bit j = true) ∧
      (∀ b, BipartiteGraph.degB (srPrefixState N d bit k hk) b ≤ d) ∧
      (∀ j₁ j₂ : Fin N, j₁ < j₂ → bit j₁ = true →
        Sum.inl j₂ ∈ BipartiteGraph.leftVerts (srPrefixState N d bit k hk) →
        Sum.inl j₁ ∈ BipartiteGraph.leftVerts (srPrefixState N d bit k hk)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun e he => by simp [srPrefixState, decIndices] at he,
      fun b => by simp [srPrefixState, decIndices, BipartiteGraph.degB_empty],
      fun _ _ _ _ h => by simp [srPrefixState, decIndices, BipartiteGraph.leftVerts_empty] at h⟩
  | succ k ih =>
    intro hk
    obtain ⟨hdom, hdegB, hdown⟩ := ih (by omega)
    set i : Fin N := ⟨N - 1 - k, by omega⟩
    let js := (List.finRange N).filter fun j => decide (j ≤ i ∧ bit j = true)
    have hstep_eq : srPrefixState N d bit (k + 1) hk =
        (js.map fun j => (Sum.inl j, Sum.inr i)).foldl (greedySemiStep d)
          (srPrefixState N d bit k (by omega)) := by
      simp [srPrefixState, decIndices, List.flatMap_append, List.foldl_append, srSwapBlock, i, js]
    rw [hstep_eq]
    have hfold_inv : ∀ (L : List (HardVert N × HardVert N)) (S : Finset (HardVert N × HardVert N)),
        (∀ e ∈ S, ∃ j i' : Fin N, e = (Sum.inl j, Sum.inr i') ∧
          N - (k + 1) ≤ i'.val ∧ j ≤ i' ∧ bit j = true) →
        (∀ e ∈ L, ∃ j i' : Fin N, e = (Sum.inl j, Sum.inr i') ∧
          N - (k + 1) ≤ i'.val ∧ j ≤ i' ∧ bit j = true) →
        (∀ b, BipartiteGraph.degB S b ≤ d) →
        (∀ e ∈ L.foldl (greedySemiStep d) S, ∃ j i' : Fin N, e = (Sum.inl j, Sum.inr i') ∧
          N - (k + 1) ≤ i'.val ∧ j ≤ i' ∧ bit j = true) ∧
        (∀ b, BipartiteGraph.degB (L.foldl (greedySemiStep d) S) b ≤ d) := by
      intro L
      induction L with
      | nil => intro S hS _ hB; exact ⟨hS, hB⟩
      | cons e rest ihL =>
        intro S hS hL hB
        rw [List.foldl_cons]
        apply ihL (greedySemiStep d S e)
        · intro x hx
          rw [greedySemiStep_eq_ite] at hx
          split_ifs at hx with hacc
          · rcases Finset.mem_insert.mp hx with rfl | hOld
            · exact hL x List.mem_cons_self
            · exact hS x hOld
          · exact hS x hx
        · intro x hx; exact hL x (List.mem_cons_of_mem e hx)
        · intro b
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · have hnotS : e ∉ S := fun hm => by
              have hpos := BipartiteGraph.degA_pos_iff.mpr
                (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, hm⟩)
              omega
            rw [BipartiteGraph.degB_insert hnotS]
            split_ifs with hb
            · subst hb; omega
            · simpa using hB b
          · exact hB b
    have hfold := hfold_inv (js.map fun j => (Sum.inl j, Sum.inr i))
      (srPrefixState N d bit k (by omega))
      (fun e he => by
        obtain ⟨j, i', rfl, hi', hji, hbj⟩ := hdom e he
        exact ⟨j, i', rfl, by omega, hji, hbj⟩)
      (fun e he => by
        rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
        have hj' := List.mem_filter.mp hj
        simp only [decide_eq_true_eq] at hj'
        exact ⟨j, i, rfl, by dsimp only [i]; omega, hj'.2.1, hj'.2.2⟩)
      hdegB
    refine ⟨hfold.1, hfold.2, sr_block_downward bit i js _ ((List.pairwise_lt_finRange N).filter _)
      (fun j hj => (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).2)
      (fun j₂ hj₂ j₁ hlt hb1 => ?_) hdown⟩
    right
    have hj₂_le : j₂ ≤ i := (decide_eq_true_eq.mp (List.mem_filter.mp hj₂).2).1
    exact List.mem_filter.mpr ⟨List.mem_finRange j₁, by simp [le_trans hlt.le hj₂_le, hb1]⟩

private theorem sr_iMax_bound {N d : ℕ} (bit : Fin N → Bool) {i_max : Fin N}
    (hmem : Sum.inl i_max ∈ BipartiteGraph.leftVerts (srPrefixState N d bit N le_rfl)) :
    (Finset.univ.filter fun j : Fin N => j ≤ i_max ∧ bit j = true).card ≤
      d * (N - i_max.val) := by
  set k₀ := N - i_max.val
  -- No step after k₀ (i.e. i < i_max) can ever touch Sum.inl i_max
  have hstill_in : ∀ m (hm : m ≤ N), k₀ ≤ m →
      Sum.inl i_max ∈ BipartiteGraph.leftVerts (srPrefixState N d bit m hm) →
      Sum.inl i_max ∈ BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega)) := by
    intro m
    induction m with
    | zero =>
      intro hm hk0 hIn
      have hS : srPrefixState N d bit 0 hm = srPrefixState N d bit k₀ (by omega) := by
        congr 1; omega
      rwa [hS] at hIn
    | succ m ih =>
      intro hm hk0 hIn
      by_cases hEq : k₀ = m + 1
      · have hS : srPrefixState N d bit (m + 1) hm = srPrefixState N d bit k₀ (by omega) := by
          congr 1; omega
        rwa [hS] at hIn
      · have hle : k₀ ≤ m := by omega
        apply ih (by omega) hle
        set i : Fin N := ⟨N - 1 - m, by omega⟩
        have hi_lt : i < i_max := by
          change i.val < i_max.val; dsimp only [i, k₀] at *; omega
        have hstep_eq : srPrefixState N d bit (m + 1) hm =
            (srSwapBlock N bit i).foldl (greedySemiStep d)
              (srPrefixState N d bit m (by omega)) := by
          simp [srPrefixState, decIndices, List.flatMap_append, List.foldl_append, i]
        rw [hstep_eq] at hIn
        have hpres : ∀ (L : List (HardVert N × HardVert N))
            (S : Finset (HardVert N × HardVert N)),
            (∀ e ∈ L, e.1 ≠ Sum.inl i_max) →
            Sum.inl i_max ∈ BipartiteGraph.leftVerts (L.foldl (greedySemiStep d) S) →
            Sum.inl i_max ∈ BipartiteGraph.leftVerts S := by
          intro L
          induction L with
          | nil => intro S _ h; exact h
          | cons e rest ihL =>
            intro S hne h
            rw [List.foldl_cons] at h
            have h1 := ihL (greedySemiStep d S e) (fun x hx => hne x (List.mem_cons_of_mem e hx)) h
            rw [greedySemiStep_eq_ite] at h1
            split_ifs at h1 with hacc
            · obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp h1
              rcases Finset.mem_insert.mp hb with hEq' | hOld
              · exact absurd (congrArg Prod.fst hEq').symm (hne e List.mem_cons_self)
              · exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, hOld⟩
            · exact h1
        refine hpres (srSwapBlock N bit i) _ (fun e he => ?_) hIn
        rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
        have hj_le : j ≤ i := (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).1
        intro hEq'
        have : j = i_max := Sum.inl.inj hEq'
        subst this
        exact not_le.mpr hi_lt hj_le
  have hin_k0 : Sum.inl i_max ∈ BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega)) :=
    hstill_in N le_rfl (by dsimp only [k₀]; omega) hmem
  obtain ⟨hdom, hdegB, hdown⟩ := srPrefixState_inv (d := d) bit k₀ (by omega)
  have hsub_left : (Finset.univ.filter fun j : Fin N => j ≤ i_max ∧ bit j = true) ⊆
      (BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega))).image
        (fun a => match a with | Sum.inl j => j | Sum.inr j => j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjIn : Sum.inl j ∈ BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega)) := by
      rcases eq_or_lt_of_le hj.1 with rfl | hlt
      · exact hin_k0
      · exact hdown j i_max hlt hj.2 hin_k0
    exact Finset.mem_image.mpr ⟨Sum.inl j, hjIn, rfl⟩
  have hcard1 : (Finset.univ.filter fun j : Fin N => j ≤ i_max ∧ bit j = true).card ≤
      (srPrefixState N d bit k₀ (by omega)).card := by
    calc (Finset.univ.filter fun j : Fin N => j ≤ i_max ∧ bit j = true).card
        ≤ ((BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega))).image
            (fun a => match a with | Sum.inl j => j | Sum.inr j => j)).card :=
          Finset.card_le_card hsub_left
      _ ≤ (BipartiteGraph.leftVerts (srPrefixState N d bit k₀ (by omega))).card :=
          Finset.card_image_le
      _ ≤ (srPrefixState N d bit k₀ (by omega)).card := Finset.card_image_le
  have hsub_right : BipartiteGraph.rightVerts (srPrefixState N d bit k₀ (by omega)) ⊆
      (Finset.univ.filter fun i : Fin N => i_max ≤ i).image Sum.inr := by
    intro b hb
    obtain ⟨a, hab⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
    obtain ⟨j, i, hEq, hi_ge, _, _⟩ := hdom _ hab
    have hb_eq : b = Sum.inr i := congrArg Prod.snd hEq
    subst hb_eq
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change i_max.val ≤ i.val
    dsimp only [k₀] at hi_ge
    omega
  have hright_card : (BipartiteGraph.rightVerts (srPrefixState N d bit k₀ (by omega))).card ≤
      N - i_max.val := by
    refine (Finset.card_le_card hsub_right).trans (Finset.card_image_le.trans ?_)
    have hbij : (Finset.univ.filter fun i : Fin N => i_max ≤ i).card =
        (Finset.Ico i_max.val N).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
        exact ⟨hi, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hn.1
    rw [hbij, Nat.card_Ico]
  have hcard2 : (srPrefixState N d bit k₀ (by omega)).card ≤ d * (N - i_max.val) := by
    calc (srPrefixState N d bit k₀ (by omega)).card
        = ∑ b ∈ BipartiteGraph.rightVerts (srPrefixState N d bit k₀ (by omega)),
            BipartiteGraph.degB (srPrefixState N d bit k₀ (by omega)) b :=
          (BipartiteGraph.sum_degB_rightVerts _).symm
      _ ≤ ∑ _b ∈ BipartiteGraph.rightVerts (srPrefixState N d bit k₀ (by omega)), d :=
          Finset.sum_le_sum fun b _ => hdegB b
      _ = (BipartiteGraph.rightVerts (srPrefixState N d bit k₀ (by omega))).card * d := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N - i_max.val) * d := Nat.mul_le_mul_right d hright_card
      _ = d * (N - i_max.val) := Nat.mul_comm _ _
  exact hcard1.trans hcard2

/-- Deterministic upper bound on `mainAlgoMaxDisjointCount SL SR M'` on `(hardInstanceGraph N,
hardInstanceStream N, hardInstanceM N)` whenever all interval counts lie within `δ` of their
expectation `p * (j - i + 1)`. -/
private theorem hardInstance_deterministic_bound {N d : ℕ} (hd : 1 ≤ d) {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ)
    (mask : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool)
    (hconc : ∀ i j : Fin N, i ≤ j →
      |(hardIntervalCount (subsampleEdges (hardInstanceM N) mask) i j : ℝ) -
        p * ((j.val - i.val + 1 : ℕ) : ℝ)| ≤ δ) :
    let M := hardInstanceM N
    let M' := subsampleEdges M mask
    let SL := mainAlgoSL (hardInstanceStream N) M' M d
    let SR := mainAlgoSR (hardInstanceStream N) M' M d
    (mainAlgoMaxDisjointCount SL SR M' : ℝ) ≤
      ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) * ((hardInstanceGraph N).matchingNumber : ℝ) +
        3 * δ + 4 := by
  intro M M' SL SR
  let bit : Fin N → Bool := fun i => mask (hardMEquiv N i)
  obtain ⟨Q, hQsub, hQdisj, hQcard⟩ := exists_mainAlgoMaxDisjointPaths SL SR M'
  rw [← hQcard, matchingNumber_hardInstance]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp_pos : (0 : ℝ) < (d : ℝ) + p := by linarith
  have hcoeff_nn : 0 ≤ (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p := by
    have hdiff : 1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ)) =
        ((d : ℝ) - p) / (2 * (d : ℝ) * ((d : ℝ) + p)) := by
      field_simp [hd_pos.ne', hdp_pos.ne']; ring
    rw [hdiff]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hp0.le
  by_cases hQempty : Q = ∅
  · subst hQempty
    simp only [Finset.card_empty, Nat.cast_zero]
    have hterm_nn : 0 ≤ ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) * ((2 * N : ℕ) : ℝ) :=
      mul_nonneg hcoeff_nn (Nat.cast_nonneg _)
    linarith
  · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQempty
    have hSL_eq : SL = slPrefixState N d bit N le_rfl := by
      dsimp only [SL]
      rw [mainAlgoSL_eq, substream_SL_eq mask, ← slPrefixState_full bit]
    have hSR_swap_eq :
        greedySemiMatching d ((substream (hardInstanceStream N)
          (Finset.univ \ BipartiteGraph.leftVerts M)
            (BipartiteGraph.rightVerts M')).map Prod.swap) =
        srPrefixState N d bit N le_rfl := by
      rw [substream_SR_swap_eq mask]
      simp [srPrefixState, decIndices_full, greedySemiMatching_eq_foldl]
      rfl
    have hbit_count : ∀ i j : Fin N,
        (Finset.univ.filter fun k : Fin N => i ≤ k ∧ k ≤ j ∧ bit k = true).card =
          hardIntervalCount M' i j := by
      intro i j
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : (Sum.inl k, Sum.inl k) ∈ M' ↔ bit k = true := by
        dsimp only [M', bit]
        rw [mem_subsampleEdges_iff]
        exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨(hardMEquiv N k).2, hm⟩⟩
      rw [hmem]
    -- Every path q ∈ Q has middle edge in M', left wing in SL, right wing in SR
    have hpath_info : ∀ q ∈ Q, ∃ i j : Fin N,
        q.a = Sum.inl i ∧ q.b = Sum.inl i ∧ q.b' = Sum.inr j ∧
        (Sum.inl i, Sum.inr j) ∈ slPrefixState N d bit N le_rfl ∧
        Sum.inl i ∈ BipartiteGraph.leftVerts (srPrefixState N d bit N le_rfl) := by
      intro q hq
      have ⟨hL, hMp, hR⟩ := mem_mainAlgoCandidatePaths_iff.mp (hQsub hq)
      have hM_mem : (q.a, q.b) ∈ M := subsampleEdges_subset M mask hMp
      rcases Finset.mem_image.mp hM_mem with ⟨i, _, hEq⟩
      have hqa : q.a = Sum.inl i := (congrArg Prod.fst hEq).symm
      have hqb : q.b = Sum.inl i := (congrArg Prod.snd hEq).symm
      rw [hSL_eq, hqa] at hL
      obtain ⟨i', j, hLeq, _, _⟩ := (slPrefixState_inv hd bit N le_rfl).1 _ hL
      have hi' : i' = i := (Sum.inl.inj (congrArg Prod.fst hLeq)).symm
      have hqb' : q.b' = Sum.inr j := congrArg Prod.snd hLeq
      rw [hi', ← hqb'] at hLeq
      have hSR_mem : (q.b, q.a') ∈ srPrefixState N d bit N le_rfl := by
        dsimp only [SR] at hR
        rw [mainAlgoSR_eq, hSR_swap_eq] at hR
        rcases Finset.mem_map.mp hR with ⟨⟨u, v⟩, huv, hswap⟩
        have hu : u = q.b := congrArg Prod.snd hswap
        have hv : v = q.a' := congrArg Prod.fst hswap
        rwa [hu, hv] at huv
      refine ⟨i, j, hqa, hqb, hqb', hqb' ▸ hL, ?_⟩
      exact BipartiteGraph.mem_leftVerts_iff.mpr ⟨q.a', hqb ▸ hSR_mem⟩
    let idxOf : ThreeAugPath (HardVert N) (HardVert N) → Fin N := fun q =>
      match q.a with | Sum.inl i => i | Sum.inr i => i
    have hidx_val : ∀ q ∈ Q, q.a = Sum.inl (idxOf q) := fun q hq => by
      obtain ⟨i, _, hqa, _⟩ := hpath_info q hq
      simp [idxOf, hqa]
    have hN_pos_nat : 0 < N := by
      obtain ⟨q, hq⟩ := hQne
      exact (idxOf q).pos
    let idxs := Q.image idxOf
    have hidxs_ne : idxs.Nonempty := hQne.image idxOf
    let i_min : Fin N := idxs.min' hidxs_ne
    let i_max : Fin N := idxs.max' hidxs_ne
    have hmin_le_max : i_min ≤ i_max := Finset.min'_le idxs i_max (Finset.max'_mem idxs hidxs_ne)
    obtain ⟨q_min, hq_min, hq_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem idxs hidxs_ne)
    obtain ⟨q_max, hq_max, hq_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem idxs hidxs_ne)
    -- Bound 1: i_min lower bound from S_L
    have hiMin_nat : (hardIntervalCount M' i_min ⟨N - 1, by omega⟩) ≤ d * (i_min.val + 1) := by
      obtain ⟨i, j, hqa, _, _, hSLm, _⟩ := hpath_info q_min hq_min
      have hi_eq : i = i_min := by dsimp only [i_min]; rw [← hq_min_eq]; simp [idxOf, hqa]
      subst hi_eq
      have h1 := sl_iMin_bound hd bit hSLm
      rw [← hbit_count i_min ⟨N - 1, by omega⟩]
      refine le_trans ?_ h1
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    have hconc_min := hconc i_min ⟨N - 1, by omega⟩ (by change i_min.val ≤ N - 1; omega)
    have hiMin_real : p * ((N : ℝ) - (i_min.val : ℝ)) - δ ≤
        (d : ℝ) * ((i_min.val : ℝ) + 1) := by
      have h1 : (hardIntervalCount M' i_min ⟨N - 1, by omega⟩ : ℝ) ≤
          (d : ℝ) * ((i_min.val : ℝ) + 1) := by exact_mod_cast hiMin_nat
      have h2 : (((N - 1 - i_min.val + 1 : ℕ) : ℝ)) = (N : ℝ) - (i_min.val : ℝ) := by
        have hlt := i_min.isLt
        have : N - 1 - i_min.val + 1 = N - i_min.val := by omega
        rw [this, Nat.cast_sub hlt.le]
      rw [h2] at hconc_min
      linarith [(abs_le.mp hconc_min).1]
    -- Bound 2: i_max upper bound from S_R
    have hiMax_nat : (hardIntervalCount M' ⟨0, hN_pos_nat⟩ i_max) ≤ d * (N - i_max.val) := by
      obtain ⟨i, _, hqa, _, _, _, hSRm⟩ := hpath_info q_max hq_max
      have hi_eq : i = i_max := by dsimp only [i_max]; rw [← hq_max_eq]; simp [idxOf, hqa]
      subst hi_eq
      have h1 := sr_iMax_bound bit hSRm
      rw [← hbit_count ⟨0, hN_pos_nat⟩ i_max]
      refine le_trans ?_ h1
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.2.1, hk.2.2⟩
    have hconc_max := hconc ⟨0, hN_pos_nat⟩ i_max (by change 0 ≤ i_max.val; omega)
    have hiMax_real : p * ((i_max.val : ℝ) + 1) - δ ≤
        (d : ℝ) * ((N : ℝ) - (i_max.val : ℝ)) := by
      have h1 : (hardIntervalCount M' ⟨0, hN_pos_nat⟩ i_max : ℝ) ≤
          (d : ℝ) * ((N : ℝ) - (i_max.val : ℝ)) := by
        have hcast : (hardIntervalCount M' ⟨0, hN_pos_nat⟩ i_max : ℝ) ≤
            ((d * (N - i_max.val) : ℕ) : ℝ) := by exact_mod_cast hiMax_nat
        rw [Nat.cast_mul, Nat.cast_sub i_max.isLt.le] at hcast
        exact hcast
      have h2 : (((i_max.val - 0 + 1 : ℕ) : ℝ)) = (i_max.val : ℝ) + 1 := by
        simp
      rw [h2] at hconc_max
      linarith [(abs_le.mp hconc_max).1]
    -- Bound 3: |Q| ≤ hardIntervalCount M' i_min i_max / d + 2 via distinct right endpoints q.b'
    set c_start := (slPrefixState N d bit (N - 1 - i_max.val) (by omega)).card
    set c_end := (slPrefixState N d bit (N - i_min.val) (by omega)).card
    have hQ_card_le : Q.card * d ≤ hardIntervalCount M' i_min i_max + 2 * d := by
      have hdiff_le : c_end - c_start ≤ hardIntervalCount M' i_min i_max := by
        rw [← hbit_count i_min i_max]
        exact sl_card_diff_le_interval hd bit hmin_le_max
      have hstart_le_end : c_start ≤ c_end :=
        Finset.card_le_card (slPrefixState_mono hd bit
          (by have : i_min.val ≤ i_max.val := hmin_le_max; omega) (by omega))
      -- Every q ∈ Q maps injectively via q ↦ j_q into Finset.Icc (c_start / d) ((c_end - 1) / d)
      let jOf : ThreeAugPath (HardVert N) (HardVert N) → ℕ := fun q =>
        match q.b' with | Sum.inl j => j.val | Sum.inr j => j.val
      have hj_inj : Set.InjOn jOf (Q : Set _) := by
        intro q₁ hq₁ q₂ hq₂ hEq
        by_contra hne
        obtain ⟨_, j₁, _, _, hqb₁, _, _⟩ := hpath_info q₁ hq₁
        obtain ⟨_, j₂, _, _, hqb₂, _, _⟩ := hpath_info q₂ hq₂
        have hjEq : j₁ = j₂ := Fin.ext (by simpa [jOf, hqb₁, hqb₂] using hEq)
        have hbpEq : q₁.b' = q₂.b' := by rw [hqb₁, hqb₂, hjEq]
        exact (ThreeAugPath.vertexDisjoint_iff.mp
          ((isVertexDisjointPathSet_iff.mp hQdisj) q₁ hq₁ q₂ hq₂ hne)).2.2.2.2.2.2.2 hbpEq
      have hj_mem : ∀ q ∈ Q, jOf q ∈ Finset.Icc (c_start / d) ((c_end - 1) / d) := by
        intro q hq
        obtain ⟨i, j, hqa, _, hqb', hSLm, _⟩ := hpath_info q hq
        have hi_eq : i = idxOf q := by simp [idxOf, hqa]
        have hi_ge : i_min ≤ i := hi_eq ▸ Finset.min'_le idxs _ (Finset.mem_image_of_mem idxOf hq)
        have hi_le : i ≤ i_max := hi_eq ▸ Finset.le_max' idxs _ (Finset.mem_image_of_mem idxOf hq)
        have ⟨_, hdiv, hj_eq⟩ := slPrefixState_exact_partner hd bit hSLm
        have hlow : c_start ≤ (slPrefixState N d bit (N - 1 - i.val) (by omega)).card :=
          Finset.card_le_card (slPrefixState_mono hd bit
            (by have : i.val ≤ i_max.val := hi_le; omega) (by omega))
        have hstep_inc : (slPrefixState N d bit (N - 1 - i.val) (by omega)).card + 1 ≤
            (slPrefixState N d bit (N - i.val) (by omega)).card := by
          have hkEq : N - i.val = (N - 1 - i.val) + 1 := by have := i.isLt; omega
          have h1 : (slPrefixState N d bit ((N - 1 - i.val) + 1) (by omega)).card =
              (slPrefixState N d bit (N - 1 - i.val) (by omega)).card + 1 := by
            rw [slPrefixState_step hd bit (by omega)]
            have hidx_eq : (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N) = i :=
              Fin.ext (by dsimp only; have := i.isLt; omega)
            have hbi := (slPrefixState_exact_partner hd bit hSLm).1
            have hacc : bit (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N) = true ∧
                (slPrefixState N d bit (N - 1 - i.val) (by omega)).card / d ≤
                  (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N).val := by
              rw [hidx_eq]; exact ⟨hbi, hdiv⟩
            dsimp only
            simp only [hacc, and_self, ↓reduceDIte]
            have hnotIn : (Sum.inl (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N),
                Sum.inr (⟨(slPrefixState N d bit (N - 1 - i.val) (by omega)).card / d,
                  lt_of_le_of_lt hacc.2 (by dsimp only; omega)⟩ : Fin N)) ∉
                slPrefixState N d bit (N - 1 - i.val) (by omega) := fun hm => by
              obtain ⟨i', _, hEq', hi', _⟩ := (slPrefixState_inv hd bit _ _).1 _ hm
              have : i' = i := by
                rw [← hidx_eq]
                exact (Sum.inl.inj (congrArg Prod.fst hEq')).symm
              subst this; omega
            exact Finset.card_insert_of_notMem hnotIn
          have h2 : slPrefixState N d bit (N - i.val) (by omega) =
              slPrefixState N d bit ((N - 1 - i.val) + 1) (by omega) := by
            congr 1
          rw [h2, h1]
        have hhi : (slPrefixState N d bit (N - 1 - i.val) (by omega)).card ≤ c_end - 1 := by
          have h3 : (slPrefixState N d bit (N - i.val) (by omega)).card ≤ c_end :=
            Finset.card_le_card (slPrefixState_mono hd bit
              (by have : i_min.val ≤ i.val := hi_ge; omega) (by omega))
          omega
        simp only [Finset.mem_Icc, jOf, hqb', hj_eq]
        exact ⟨Nat.div_le_div_right hlow, Nat.div_le_div_right hhi⟩
      have hQ_le_icc : Q.card ≤ (Finset.Icc (c_start / d) ((c_end - 1) / d)).card := by
        rw [← Finset.card_image_of_injOn hj_inj]
        exact Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
          exact hj_mem q hq
      rw [Nat.card_Icc] at hQ_le_icc
      have hq2 : ((c_end - 1) / d) * d ≤ c_end - 1 := Nat.div_mul_le_self _ d
      have hq1 : c_start < (c_start / d + 1) * d := by
        have h := Nat.lt_div_mul_add (a := c_start) hd
        nlinarith
      have hQ_mul : Q.card * d ≤ ((c_end - 1) / d + 1 - c_start / d) * d :=
        Nat.mul_le_mul_right d hQ_le_icc
      have hspan : ((c_end - 1) / d + 1 - c_start / d) * d ≤ (c_end - c_start) + 2 * d := by
        by_cases hle_q : c_start / d ≤ (c_end - 1) / d
        · rw [Nat.sub_mul, Nat.add_mul, one_mul]
          have hsub_mul : (c_start / d) * d + d = (c_start / d + 1) * d := by ring
          omega
        · have : (c_end - 1) / d + 1 - c_start / d = 0 := by omega
          rw [this, zero_mul]; omega
      omega
    -- Combine bounds 1, 2, 3 algebraically!
    have hconc_mid := hconc i_min i_max hmin_le_max
    have hmid_real : (hardIntervalCount M' i_min i_max : ℝ) ≤
        p * ((i_max.val : ℝ) - (i_min.val : ℝ) + 1) + δ := by
      have h1 : (((i_max.val - i_min.val + 1 : ℕ) : ℝ)) =
          (i_max.val : ℝ) - (i_min.val : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le_max]
      rw [h1] at hconc_mid
      linarith [(abs_le.mp hconc_mid).2]
    have hgap : ((d : ℝ) + p) * ((i_max.val : ℝ) - (i_min.val : ℝ)) ≤
        ((d : ℝ) - p) * (N : ℝ) + (d : ℝ) + 2 * δ := by
      linarith
    have hgap_div : (i_max.val : ℝ) - (i_min.val : ℝ) ≤
        ((d : ℝ) - p) / ((d : ℝ) + p) * (N : ℝ) + ((d : ℝ) + 2 * δ) / ((d : ℝ) + p) := by
      have h1 : (i_max.val : ℝ) - (i_min.val : ℝ) ≤
          (((d : ℝ) - p) * (N : ℝ) + (d : ℝ) + 2 * δ) / ((d : ℝ) + p) :=
        (le_div_iff₀ hdp_pos).mpr (by linarith [hgap])
      refine h1.trans_eq ?_
      field_simp [hdp_pos.ne']
      ring
    have hQ_div : (Q.card : ℝ) ≤ (hardIntervalCount M' i_min i_max : ℝ) / (d : ℝ) + 2 := by
      have hcast : (Q.card : ℝ) * (d : ℝ) ≤
          (hardIntervalCount M' i_min i_max : ℝ) + 2 * (d : ℝ) := by
        exact_mod_cast hQ_card_le
      have h1 := (le_div_iff₀ hd_pos).mpr hcast
      refine h1.trans_eq ?_
      field_simp [hd_pos.ne']
    have hp_gap : p * ((i_max.val : ℝ) - (i_min.val : ℝ) + 1) + δ ≤
        (p * ((d : ℝ) - p) / ((d : ℝ) + p)) * (N : ℝ) + (3 * δ + 2) := by
      have h1 := mul_le_mul_of_nonneg_left hgap_div hp0.le
      have hp_frac : p / ((d : ℝ) + p) ≤ 1 := by
        rw [div_le_one hdp_pos]; linarith
      have hp_d_frac : p * ((d : ℝ) + 2 * δ) / ((d : ℝ) + p) ≤ 1 + 2 * δ := by
        rw [div_le_iff₀ hdp_pos]
        nlinarith
      have hrewrite : p * (((d : ℝ) - p) / ((d : ℝ) + p) * (N : ℝ) +
            ((d : ℝ) + 2 * δ) / ((d : ℝ) + p)) =
          (p * ((d : ℝ) - p) / ((d : ℝ) + p)) * (N : ℝ) +
            p * ((d : ℝ) + 2 * δ) / ((d : ℝ) + p) := by ring
      linarith
    have herr_div : (3 * δ + 2) / (d : ℝ) ≤ 3 * δ + 2 := by
      rw [div_le_iff₀ hd_pos]
      nlinarith
    have hmain_id : (p * ((d : ℝ) - p) / ((d : ℝ) + p)) * (N : ℝ) / (d : ℝ) =
        ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) * ((2 * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_pos.ne', hdp_pos.ne']
      ring
    have hcomb : (hardIntervalCount M' i_min i_max : ℝ) / (d : ℝ) ≤
        ((p * ((d : ℝ) - p) / ((d : ℝ) + p)) * (N : ℝ) + (3 * δ + 2)) / (d : ℝ) :=
      div_le_div_of_nonneg_right (hmid_real.trans hp_gap) hd_pos.le
    rw [add_div, hmain_id] at hcomb
    linarith

end DeterministicHardInstance

/-! ### 4. Theorem `thm:opt_analysis`: Optimality of the Analysis (main.tex:583–626) -/

section OptimalityTheorem

/-- **Theorem (`thm:opt_analysis`, main.tex:583–626) — Quantitative High-Probability Bound**:
For every integer `N ≥ 1`, integer `d ≥ 1`, and `p ∈ (0, 1]`, on the hard input instance
`(hardInstanceGraph N, hardInstanceStream N)` with first-pass greedy matching
`M = hardInstanceM N`, Algorithm 3 finds at most
`((1 / (d + p) - 1 / (2 * d)) * p) * μ(G) + 9 * √(N * ln N) + 4`
vertex-disjoint 3-augmenting paths with probability at least `1 - 2 * N ^ (-16)`. -/
theorem opt_analysis_upper_bound {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let G := hardInstanceGraph N
    let π := hardInstanceStream N
    let M := hardInstanceM N
    1 - 2 * ((N : ℝ) ^ (16 : ℕ))⁻¹ ≤
      ((subsamplePMF {e : HardVert N × HardVert N // e ∈ M} p hp0.le hp1).toOuterMeasure
        {mask |
          let M' := subsampleEdges M mask
          let SL := mainAlgoSL π M' M d
          let SR := mainAlgoSR π M' M d
          (mainAlgoMaxDisjointCount SL SR M' : ℝ) ≤
            ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) * (G.matchingNumber : ℝ) +
              9 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) + 4}).toReal := by
  intro G π M
  have hconc := hard_instance_interval_concentration hN hp0.le hp1
  refine hconc.trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun mask hmask => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hmask ⊢
  have hdet := hardInstance_deterministic_bound hd hp0 hp1
    (by positivity : 0 ≤ 3 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) mask hmask.1
  dsimp only at hdet ⊢
  exact hdet.trans_eq (by ring)

/-- **Theorem (`thm:opt_analysis`, main.tex:583–587) — Asymptotic `o(1)` Tightness**:
For every `d ≥ 1`, `p ∈ (0, 1]`, additive tolerance `ε > 0`, and failure probability `δ > 0`,
for all sufficiently large `N`, with probability at least `1 - δ` over the random subsampling
`M' ⊆ M` on `(hardInstanceGraph N, hardInstanceStream N)`:
1. Algorithm 3 finds at most `(((1 / (d + p) - 1 / (2 * d)) * p) + ε) * μ(G)` vertex-disjoint
   3-augmenting paths;
2. When `p ≤ d * (√2 - 1)`, the resulting matching has size at most
   `(twoPassApproxRatio d p + ε) * μ(G)`, matching Theorem 2 up to `o(1)`. -/
theorem opt_analysis_asymptotic_tight {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let G := hardInstanceGraph N
      let π := hardInstanceStream N
      let M := hardInstanceM N
      1 - δ ≤
        ((subsamplePMF {e : HardVert N × HardVert N // e ∈ M} p hp0.le hp1).toOuterMeasure
          {mask |
            let M' := subsampleEdges M mask
            let SL := mainAlgoSL π M' M d
            let SR := mainAlgoSR π M' M d
            let q := mainAlgoMaxDisjointCount SL SR M'
            (q : ℝ) ≤
              ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p + ε) * (G.matchingNumber : ℝ) ∧
            (p ≤ (d : ℝ) * (Real.sqrt 2 - 1) →
              ((M.card + q : ℕ) : ℝ) ≤
                (twoPassApproxRatio d p + ε) * (G.matchingNumber : ℝ))}).toReal := by
  let N₀ : ℕ := max 2 (max (Nat.ceil (2 / δ) + 1) (Nat.ceil ((12 / ε) ^ (4 : ℕ)) + 1))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  intro G π M
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hprob := opt_analysis_upper_bound hN1 hd hp0 hp1
  have hfail_le : 2 * ((N : ℝ) ^ (16 : ℕ))⁻¹ ≤ δ := by
    have hN_δ : 2 / δ ≤ (N : ℝ) := by
      have hle : Nat.ceil (2 / δ) ≤ N :=
        le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hN16 : (N : ℝ) ≤ (N : ℝ) ^ (16 : ℕ) := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (N : ℝ) ^ (16 : ℕ) := pow_le_pow_right₀ h1 (by omega)
    have hinv : ((N : ℝ) ^ (16 : ℕ))⁻¹ ≤ (N : ℝ)⁻¹ :=
      inv_anti₀ hN_pos hN16
    have h2N : 2 * (N : ℝ)⁻¹ ≤ δ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hN_pos]
      have := (div_le_iff₀ hδ).mp hN_δ
      linarith
    linarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)]
  have herr_le : 9 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) + 4 ≤ ε * (2 * (N : ℝ)) := by
    have hN_ε : (12 / ε) ^ (4 : ℕ) ≤ (N : ℝ) := by
      have hle : Nat.ceil ((12 / ε) ^ (4 : ℕ)) ≤ N :=
        le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    set q : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    have hq_pow4 : q ^ (4 : ℕ) = (N : ℝ) := by
      calc q ^ (4 : ℕ) = (q ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hq_ge1 : 1 ≤ q := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h1)
    have hq_ge : 12 / ε ≤ q := by
      by_contra hlt
      push Not at hlt
      have hpow : q ^ (4 : ℕ) < (12 / ε) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hlt hq_pos.le (by omega)
      linarith
    have hεq : 12 ≤ ε * q := by linarith [(div_le_iff₀ hε).mp hq_ge]
    have hlog_le : Real.log (N : ℝ) ≤ 4 * q := by
      have h1 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
      have hlog4 : Real.log (N : ℝ) = 4 * Real.log q := by
        rw [← hq_pow4, Real.log_pow]; norm_num
      linarith
    have hsqrt_le : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ 2 * q ^ (3 : ℕ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hq5_le6 : q ^ (5 : ℕ) ≤ q ^ (6 : ℕ) := by
        calc q ^ (5 : ℕ) = q ^ (5 : ℕ) * 1 := (mul_one _).symm
          _ ≤ q ^ (5 : ℕ) * q := mul_le_mul_of_nonneg_left hq_ge1 (by positivity)
          _ = q ^ (6 : ℕ) := by ring
      calc (N : ℝ) * Real.log (N : ℝ)
          ≤ q ^ (4 : ℕ) * (4 * q) := by
            rw [hq_pow4]; exact mul_le_mul_of_nonneg_left hlog_le hN_pos.le
        _ = 4 * q ^ (5 : ℕ) := by ring
        _ ≤ 4 * q ^ (6 : ℕ) := by linarith
        _ = (2 * q ^ (3 : ℕ)) ^ 2 := by ring
    have hq3_ge1 : 1 ≤ q ^ (3 : ℕ) := one_le_pow₀ hq_ge1
    have h2εN : 24 * q ^ (3 : ℕ) ≤ ε * (2 * (N : ℝ)) := by
      have h1 : 24 * q ^ (3 : ℕ) ≤ 2 * (ε * q) * q ^ (3 : ℕ) := by nlinarith
      calc 24 * q ^ (3 : ℕ) ≤ 2 * (ε * q) * q ^ (3 : ℕ) := h1
        _ = ε * (2 * q ^ (4 : ℕ)) := by ring
        _ = ε * (2 * (N : ℝ)) := by rw [hq_pow4]
    linarith
  refine le_trans (by linarith) (hprob.trans ?_)
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun mask hmask => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hmask ⊢
  have hmu : ((G.matchingNumber : ℕ) : ℝ) = 2 * (N : ℝ) := by
    rw [matchingNumber_hardInstance]; push_cast; ring
  have hq_le : (mainAlgoMaxDisjointCount (mainAlgoSL π (subsampleEdges M mask) M d)
      (mainAlgoSR π (subsampleEdges M mask) M d) (subsampleEdges M mask) : ℝ) ≤
      ((1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p + ε) * (G.matchingNumber : ℝ) := by
    rw [hmu] at hmask ⊢
    linarith [hmask.1]
  refine ⟨hq_le, fun hple => ?_⟩
  have hMcard : (M.card : ℝ) = (1 / 2 : ℝ) * (G.matchingNumber : ℝ) := by
    rw [card_hardInstanceM, hmu]; ring
  rw [Nat.cast_add, hMcard, twoPassApproxRatio_of_le hple]
  linarith

end OptimalityTheorem

end

end Papers.arxiv_2107_07841
