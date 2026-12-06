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

/-!
# Equation Lemmas for Bipartite Hardness Reduction Helpers

Public equation lemmas for `mrss*` and `bhs*` definitions exported outside
`BipartiteHardness.lean`.
-/

public section

namespace Papers.arxiv_2111_06267

/-- Equation lemma for `mrssPosCols`. -/
theorem mrssPosCols_def :
    mrssPosCols = fun x : MRSSInstance =>
      (List.range x.target.length).filter fun i => decide (0 < x.target.getD i 0) := rfl

/-- Equation lemma for `mrssNormTarget`. -/
theorem mrssNormTarget_def :
    mrssNormTarget = fun x : MRSSInstance =>
      (mrssPosCols x).map fun i => x.target.getD i 0 := rfl

/-- Equation lemma for `mrssNormVecs`. -/
theorem mrssNormVecs_def :
    mrssNormVecs = fun x : MRSSInstance =>
      x.vecs.map fun s => (mrssPosCols x).map fun i => s.getD i 0 := rfl

/-- Equation lemma for `mrssMaxEntry`. -/
theorem mrssMaxEntry_def (vecs : List (List ℕ)) :
    mrssMaxEntry vecs = vecs.foldl (fun acc s => s.foldl max acc) 1 := rfl

/-- Equation lemma for `mrssColSum`. -/
theorem mrssColSum_def (vecs : List (List ℕ)) (i : ℕ) :
    mrssColSum vecs i = (vecs.map fun s => s.getD i 0).sum := rfl

/-- Equation lemma for `bhsNumVerts`. -/
theorem bhsNumVerts_def (k0 n M : ℕ) :
    bhsNumVerts k0 n M = 12 + k0 + n * (2 * M + 1) := rfl

/-- Equation lemma for `bhsIdxU`. -/
theorem bhsIdxU_def (i : ℕ) : bhsIdxU i = 12 + i := rfl

/-- Equation lemma for `bhsIdxA`. -/
theorem bhsIdxA_def (k0 M s j : ℕ) :
    bhsIdxA k0 M s j = 12 + k0 + s * (2 * M + 1) + j := rfl

/-- Equation lemma for `bhsIdxB`. -/
theorem bhsIdxB_def (k0 M s j : ℕ) :
    bhsIdxB k0 M s j = 12 + k0 + s * (2 * M + 1) + M + j := rfl

/-- Equation lemma for `bhsIdxC`. -/
theorem bhsIdxC_def (k0 M s : ℕ) :
    bhsIdxC k0 M s = 12 + k0 + s * (2 * M + 1) + 2 * M := rfl

/-- Equation lemma for `bhsEdges`. -/
theorem bhsEdges_def (k0 M : ℕ) (vecs : List (List ℕ)) :
    bhsEdges k0 M vecs =
      let n := vecs.length
      let cyc : List (ℕ × ℕ) :=
        [(0, 1), (1, 2), (2, 3), (3, 0),
         (4, 5), (5, 6), (6, 7), (7, 4),
         (8, 9), (9, 10), (10, 11), (11, 8)]
      let cEdges : List (ℕ × ℕ) :=
        (List.range n).map fun s => (8, bhsIdxC k0 M s)
      let abEdges : List (ℕ × ℕ) :=
        (List.range n).flatMap fun s =>
          (List.range M).flatMap fun j =>
            [(0, bhsIdxA k0 M s j), (4, bhsIdxB k0 M s j),
             (bhsIdxA k0 M s j, bhsIdxB k0 M s j), (bhsIdxB k0 M s j, bhsIdxC k0 M s)]
      let uEdges : List (ℕ × ℕ) :=
        (List.range k0).flatMap fun i =>
          (List.range n).flatMap fun s =>
            (List.range ((vecs.getD s []).getD i 0)).map fun j =>
              (bhsIdxU i, bhsIdxA k0 M s j)
      cyc ++ cEdges ++ abEdges ++ uEdges := rfl

/-- Equation lemma for `bhsThresholds`. -/
theorem bhsThresholds_def (k0 k'' M : ℕ) (vecs : List (List ℕ)) (target : List ℕ) :
    bhsThresholds k0 k'' M vecs target =
      let n := vecs.length
      let cycT : List ℕ :=
        [(n - k'') * M + 1, 1, 1, 1,
         n * M + 2, 1, 1, 1,
         k'' + 1, 1, 1, 1]
      let uT : List ℕ :=
        (List.range k0).map fun i => mrssColSum vecs i - target.getD i 0 + 1
      let treeT : List ℕ :=
        (List.range n).flatMap fun s =>
          let aT := (List.range M).map fun j =>
            2 + ((List.range k0).filter fun i => decide (j < (vecs.getD s []).getD i 0)).length
          let bT := (List.range M).map fun _ => 2
          aT ++ bT ++ [M + 1]
      cycT ++ uT ++ treeT := rfl

/-- Equation lemma for `mrssToBHSMainRaw`. -/
theorem mrssToBHSMainRaw_def (k0 k'' M : ℕ) (vecs : List (List ℕ)) (target : List ℕ) :
    mrssToBHSMainRaw k0 k'' M vecs target =
      let n := vecs.length
      let verts := List.range (bhsNumVerts k0 n M)
      let edges := bhsEdges k0 M vecs
      let thrs := bhsThresholds k0 k'' M vecs target
      let r := n * M + k0 + (n - k'') * M + k''
      ⟨⟨verts, edges⟩, thrs, r⟩ := rfl

end Papers.arxiv_2111_06267
