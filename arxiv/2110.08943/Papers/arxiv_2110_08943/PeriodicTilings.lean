module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Periodic Path-Tiling and Cyclic-Splicing Engines for `2`-Limited Broadcasts

Decidable point-list broadcast evaluation, periodic path-tiling with boundary caps, and periodic
cyclic-splicing engines on `rowGraph isCycle m □ pathGraph n` and
`rowGraph isCycle m □ cycleGraph n` for `arXiv:2110.08943`,
proved under standard Lean axioms inside `namespace Papers.arxiv_2110_08943`.

## Main declarations

- **Row factor graph and emitter lists**:
  `Papers.arxiv_2110_08943.rowGraph`, `Papers.arxiv_2110_08943.BPt`,
  `Papers.arxiv_2110_08943.bPtCost`.
- **Fixed-size coverage checkers and upper-bound bridges**:
  `Papers.arxiv_2110_08943.coversPathFixedB`,
  `Papers.arxiv_2110_08943.coversCycleFixedB`,
  `Papers.arxiv_2110_08943.domNum_le_of_coversPathFixedB`,
  `Papers.arxiv_2110_08943.domNum_le_of_coversCycleFixedB`.
- **Periodic path-tiling and cyclic-splicing seam checkers and bounds**:
  `Papers.arxiv_2110_08943.pathTileSeamOK`,
  `Papers.arxiv_2110_08943.cycleSpliceSeamOK`,
  `Papers.arxiv_2110_08943.path_tile_bound`,
  `Papers.arxiv_2110_08943.cycle_splice_bound`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``: periodic tiling and cyclic splicing
  machinery underlying the constructive broadcast upper bounds across all twelve graph families.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Row Factor Graph and Point-List Broadcast Infrastructure -/

private def natDist (a b : ℕ) : ℕ := max a b - min a b

private def circDist (n a b : ℕ) : ℕ :=
  let d := natDist a b
  min d (n - d)

private lemma natDist_eq_natAbs {a b : ℕ} :
    natDist a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  dsimp [natDist]; omega

private lemma cycleDist_eq_circDist {n : ℕ} (u v : Fin n) :
    cycleDist n u v = circDist n u.val v.val := by
  rw [cycleDist_def]
  dsimp [circDist, natDist]
  rcases eq_or_ne u v with rfl | hne
  · have : NeZero n := u.neZero
    simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt
      omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt
      omega

private lemma circDist_le_of_add_eq {n u v d : ℕ} (hn : 3 ≤ n) (hu : u < n) (hv : v < n)
    (hd : d ≤ 2) (heq : (u + d) % n = v ∨ (v + d) % n = u) :
    circDist n u v ≤ d := by
  dsimp [circDist, natDist]
  rcases heq with h | h
  · have hmod : u + d < n ∨ (n ≤ u + d ∧ u + d < 2 * n) := by omega
    rcases hmod with hlt | ⟨hge, hlt2⟩
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hmod2 : (u + d) % n = u + d - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at h; omega
  · have hmod : v + d < n ∨ (n ≤ v + d ∧ v + d < 2 * n) := by omega
    rcases hmod with hlt | ⟨hge, hlt2⟩
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hmod2 : (v + d) % n = v + d - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at h; omega

private lemma circDist_le_natDist {n u v : ℕ} : circDist n u v ≤ natDist u v :=
  Nat.min_le_left _ _

private def rowDist (isCycle : Bool) (m a b : ℕ) : ℕ :=
  if isCycle then circDist m a b else natDist a b

/-- Row factor graph on `Fin m`: `cycleGraph m` when `isCycle = true`, and `pathGraph m` when
`isCycle = false`. -/
@[expose] def rowGraph (isCycle : Bool) (m : ℕ) : SimpleGraph (Fin m) :=
  if isCycle then cycleGraph m else pathGraph m

lemma rowGraph_def (isCycle : Bool) (m : ℕ) :
    rowGraph isCycle m = if isCycle then cycleGraph m else pathGraph m := rfl

@[simp, grind =] lemma rowGraph_true (m : ℕ) : rowGraph true m = cycleGraph m := rfl

@[simp, grind =] lemma rowGraph_false (m : ℕ) : rowGraph false m = pathGraph m := rfl

private lemma edist_rowGraph (isCycle : Bool) {m : ℕ} (u v : Fin m) :
    (rowGraph isCycle m).edist u v = rowDist isCycle m u.val v.val := by
  cases isCycle
  · simp [rowGraph, rowDist, edist_pathGraph, natDist_eq_natAbs]
  · simp [rowGraph, rowDist, edist_cycleGraph, cycleDist_eq_circDist]

/-- Emitter triple `(row, col, strength)` encoding a broadcast source at grid coordinates
`(row, col)` with positive integer strength `strength`. -/
abbrev BPt : Type := ℕ × ℕ × ℕ

/-- Sum of broadcast strengths across a list of emitter triples. -/
@[expose] def bPtCost (pts : List BPt) : ℕ :=
  pts.foldr (fun p acc ↦ p.2.2 + acc) 0

lemma bPtCost_def (pts : List BPt) :
    bPtCost pts = pts.foldr (fun p acc ↦ p.2.2 + acc) 0 := rfl

@[simp, grind =] lemma bPtCost_nil : bPtCost [] = 0 := rfl

@[simp, grind =] lemma bPtCost_cons (p : BPt) (pts : List BPt) :
    bPtCost (p :: pts) = p.2.2 + bPtCost pts := rfl

private lemma bPtCost_append (l₁ l₂ : List BPt) :
    bPtCost (l₁ ++ l₂) = bPtCost l₁ + bPtCost l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih => simp [ih, Nat.add_assoc]

private def shiftPts (off : ℕ) (pts : List BPt) : List BPt :=
  pts.map fun p ↦ (p.1, p.2.1 + off, p.2.2)

private lemma mem_shiftPts {off : ℕ} {pts : List BPt} {q : BPt} :
    q ∈ shiftPts off pts ↔ ∃ p ∈ pts, (p.1, p.2.1 + off, p.2.2) = q := List.mem_map

private lemma bPtCost_shiftPts (off : ℕ) (pts : List BPt) :
    bPtCost (shiftPts off pts) = bPtCost pts := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    change p.2.2 + bPtCost (shiftPts off pts) = p.2.2 + bPtCost pts
    rw [ih]

private def tilePts (P : ℕ) (T : List BPt) : ℕ → List BPt
  | 0 => []
  | q + 1 => tilePts P T q ++ shiftPts (P * q) T

private lemma bPtCost_tilePts (P : ℕ) (T : List BPt) (q : ℕ) :
    bPtCost (tilePts P T q) = q * bPtCost T := by
  induction q with
  | zero => simp [tilePts]
  | succ q ih =>
    rw [tilePts, bPtCost_append, ih, bPtCost_shiftPts, Nat.succ_mul]

private lemma mem_tilePts {P : ℕ} {T : List BPt} {q : ℕ} {x : BPt} :
    x ∈ tilePts P T q ↔ ∃ k < q, x ∈ shiftPts (P * k) T := by
  induction q with
  | zero => simp [tilePts]
  | succ q ih =>
    rw [tilePts, List.mem_append, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
      · exact ⟨q, Nat.lt_succ_self q, hx⟩
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hx⟩
      · exact Or.inr hx

private def evalPts {m n : ℕ} (pts : List BPt) (v : Fin m × Fin n) : ℕ :=
  pts.foldr (fun p acc ↦ if p.1 = v.1.val ∧ p.2.1 = v.2.val then max p.2.2 acc else acc) 0

@[simp] private lemma evalPts_nil {m n : ℕ} (v : Fin m × Fin n) :
    evalPts ([] : List BPt) v = 0 := rfl

@[simp] private lemma evalPts_cons {m n : ℕ} (p : BPt) (pts : List BPt) (v : Fin m × Fin n) :
    evalPts (p :: pts) v =
      if p.1 = v.1.val ∧ p.2.1 = v.2.val then max p.2.2 (evalPts pts v) else evalPts pts v := rfl

private lemma le_evalPts_of_mem {m n : ℕ} {pts : List BPt} {p : BPt} (hp : p ∈ pts)
    {v : Fin m × Fin n} (hr : p.1 = v.1.val) (hc : p.2.1 = v.2.val) :
    p.2.2 ≤ evalPts pts v := by
  induction pts with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [hr, hc]
    · simp only [evalPts_cons]
      split_ifs
      · exact (ih hmem).trans (le_max_right _ _)
      · exact ih hmem

private lemma isLimitedBroadcast_evalPts {m n k : ℕ} {pts : List BPt}
    (hlim : ∀ p ∈ pts, p.2.2 ≤ k) :
    IsLimitedBroadcast k (evalPts (m := m) (n := n) pts) := by
  intro v
  induction pts with
  | nil => simp
  | cons p qs ih =>
    simp only [evalPts_cons]
    have hp := hlim p List.mem_cons_self
    have hqs := ih (fun q hq ↦ hlim q (List.mem_cons_of_mem p hq))
    split_ifs
    · exact max_le hp hqs
    · exact hqs

private lemma broadcastCost_evalPts_le {m n : ℕ} (pts : List BPt) :
    broadcastCost (evalPts (m := m) (n := n) pts) ≤ bPtCost pts := by
  induction pts with
  | nil =>
    have h0 : evalPts (m := m) (n := n) [] = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0, broadcastCost_zero, bPtCost_nil]
  | cons p qs ih =>
    let g : Fin m × Fin n → ℕ := fun v ↦ if p.1 = v.1.val ∧ p.2.1 = v.2.val then p.2.2 else 0
    have hle_pt : ∀ v, evalPts (p :: qs) v ≤ g v + evalPts qs v := fun v ↦ by
      simp only [evalPts_cons, g]
      split_ifs <;> omega
    have hg_sum : broadcastCost g ≤ p.2.2 := by
      by_cases hbound : p.1 < m ∧ p.2.1 < n
      · let v₀ : Fin m × Fin n := (⟨p.1, hbound.1⟩, ⟨p.2.1, hbound.2⟩)
        rw [broadcastCost_def, Finset.sum_eq_single v₀]
        · simp [g, v₀]
        · intro v _ hne
          have hnot : ¬ (p.1 = v.1.val ∧ p.2.1 = v.2.val) := by
            rintro ⟨h1, h2⟩
            exact hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
          simp [g, hnot]
        · intro hv₀; exact absurd (Finset.mem_univ v₀) hv₀
      · have hg0 : broadcastCost g = 0 := by
          rw [broadcastCost_def]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hnot : ¬ (p.1 = v.1.val ∧ p.2.1 = v.2.val) := by
            rintro ⟨h1, h2⟩
            exact hbound ⟨h1 ▸ v.1.isLt, h2 ▸ v.2.isLt⟩
          simp [g, hnot]
        omega
    calc broadcastCost (evalPts (p :: qs))
        ≤ broadcastCost (fun v ↦ g v + evalPts qs v) := broadcastCost_mono hle_pt
      _ = broadcastCost g + broadcastCost (evalPts qs) := broadcastCost_add g (evalPts qs)
      _ ≤ p.2.2 + bPtCost qs := Nat.add_le_add hg_sum ih
      _ = bPtCost (p :: qs) := rfl

private def validPtsB (m w : ℕ) (pts : List BPt) : Bool :=
  pts.all fun p ↦ decide (p.1 < m ∧ p.2.1 < w ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2)

private lemma validPtsB_iff {m w : ℕ} {pts : List BPt} :
    validPtsB m w pts = true ↔
      ∀ p ∈ pts, p.1 < m ∧ p.2.1 < w ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2 := by
  simp [validPtsB]

private def coversPathSeamB (isCycle : Bool) (m lo width : ℕ) (pts : List BPt) : Bool :=
  (List.range m).all fun r ↦
    (List.range width).all fun dc ↦
      let c := lo + dc
      pts.any fun p ↦ decide (rowDist isCycle m p.1 r + natDist p.2.1 c ≤ p.2.2)

private lemma coversPathSeamB_spec {isCycle : Bool} {m lo width : ℕ} {pts : List BPt}
    (hcov : coversPathSeamB isCycle m lo width pts = true)
    {r c : ℕ} (hr : r < m) (hlo : lo ≤ c) (hhi : c < lo + width) :
    ∃ p ∈ pts, rowDist isCycle m p.1 r + natDist p.2.1 c ≤ p.2.2 := by
  simp only [coversPathSeamB, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hcov
  have hdc : c - lo < width := by omega
  have hsub : lo + (c - lo) = c := by omega
  simpa [hsub] using hcov r hr (c - lo) hdc

/-! ### 2. Fixed-Size Coverage Checkers -/

/-- Decidable checker testing whether `pts` encodes a valid `2`-limited dominating broadcast on
`rowGraph isCycle m □ pathGraph n`. -/
@[expose] def coversPathFixedB (isCycle : Bool) (m n : ℕ) (pts : List BPt) : Bool :=
  let rDist (a b : ℕ) : ℕ :=
    if isCycle then
      let d := max a b - min a b
      min d (m - d)
    else max a b - min a b
  pts.all (fun p ↦ decide (p.1 < m ∧ p.2.1 < n ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2)) &&
    (List.range m).all fun r ↦
      (List.range n).all fun c ↦
        pts.any fun p ↦ decide (rDist p.1 r + (max p.2.1 c - min p.2.1 c) ≤ p.2.2)

private lemma coversPathFixedB_eq (isCycle : Bool) (m n : ℕ) (pts : List BPt) :
    coversPathFixedB isCycle m n pts =
      (validPtsB m n pts &&
        (List.range m).all fun r ↦
          (List.range n).all fun c ↦
            pts.any fun p ↦ decide (rowDist isCycle m p.1 r + natDist p.2.1 c ≤ p.2.2)) :=
  rfl

/-- Decidable checker testing whether `pts` encodes a valid `2`-limited dominating broadcast on
`rowGraph isCycle m □ cycleGraph n`. -/
@[expose] def coversCycleFixedB (isCycle : Bool) (m n : ℕ) (pts : List BPt) : Bool :=
  let rDist (a b : ℕ) : ℕ :=
    if isCycle then
      let d := max a b - min a b
      min d (m - d)
    else max a b - min a b
  pts.all (fun p ↦ decide (p.1 < m ∧ p.2.1 < n ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2)) &&
    (List.range m).all fun r ↦
      (List.range n).all fun c ↦
        pts.any fun p ↦
          let d := max p.2.1 c - min p.2.1 c
          decide (rDist p.1 r + min d (n - d) ≤ p.2.2)

private lemma coversCycleFixedB_eq (isCycle : Bool) (m n : ℕ) (pts : List BPt) :
    coversCycleFixedB isCycle m n pts =
      (validPtsB m n pts &&
        (List.range m).all fun r ↦
          (List.range n).all fun c ↦
            pts.any fun p ↦ decide (rowDist isCycle m p.1 r + circDist n p.2.1 c ≤ p.2.2)) :=
  rfl

/-- If `coversPathFixedB isCycle m n pts = true`, then the `2`-limited broadcast domination number
of `rowGraph isCycle m □ pathGraph n` is at most `bPtCost pts`. -/
theorem domNum_le_of_coversPathFixedB {isCycle : Bool} {m n : ℕ} {pts : List BPt}
    (h : coversPathFixedB isCycle m n pts = true) :
    (rowGraph isCycle m □ pathGraph n).limitedBroadcastDomNum 2 ≤ bPtCost pts := by
  rw [coversPathFixedB_eq, Bool.and_eq_true] at h
  obtain ⟨hval, hcov⟩ := h
  have hpts := validPtsB_iff.mp hval
  have hlim : IsLimitedBroadcast 2 (evalPts (m := m) (n := n) pts) :=
    isLimitedBroadcast_evalPts fun p hp ↦ (hpts p hp).2.2.2
  have hdom : (rowGraph isCycle m □ pathGraph n).IsDominatingBroadcast (evalPts pts) := by
    rw [isDominatingBroadcast_iff]
    rintro ⟨r, c⟩
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨p, hp, hdist⟩ := hcov r.val r.isLt c.val c.isLt
    obtain ⟨hpr, hpc, hps1, _⟩ := hpts p hp
    let u : Fin m × Fin n := (⟨p.1, hpr⟩, ⟨p.2.1, hpc⟩)
    have hle_f : p.2.2 ≤ evalPts pts u := le_evalPts_of_mem hp rfl rfl
    refine ⟨u, broadcastHears_iff.mpr ⟨Nat.lt_of_lt_of_le hps1 hle_f, ?_⟩⟩
    rw [edist_boxProd, edist_rowGraph, edist_pathGraph, ← natDist_eq_natAbs]
    exact_mod_cast hdist.trans hle_f
  exact
    ((rowGraph isCycle m □ pathGraph n).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hlim, hdom⟩)).trans (broadcastCost_evalPts_le pts)

/-- If `coversCycleFixedB isCycle m n pts = true`, then the `2`-limited broadcast domination
number of `rowGraph isCycle m □ cycleGraph n` is at most `bPtCost pts`. -/
theorem domNum_le_of_coversCycleFixedB {isCycle : Bool} {m n : ℕ} {pts : List BPt}
    (h : coversCycleFixedB isCycle m n pts = true) :
    (rowGraph isCycle m □ cycleGraph n).limitedBroadcastDomNum 2 ≤ bPtCost pts := by
  rw [coversCycleFixedB_eq, Bool.and_eq_true] at h
  obtain ⟨hval, hcov⟩ := h
  have hpts := validPtsB_iff.mp hval
  have hlim : IsLimitedBroadcast 2 (evalPts (m := m) (n := n) pts) :=
    isLimitedBroadcast_evalPts fun p hp ↦ (hpts p hp).2.2.2
  have hdom : (rowGraph isCycle m □ cycleGraph n).IsDominatingBroadcast (evalPts pts) := by
    rw [isDominatingBroadcast_iff]
    rintro ⟨r, c⟩
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨p, hp, hdist⟩ := hcov r.val r.isLt c.val c.isLt
    obtain ⟨hpr, hpc, hps1, _⟩ := hpts p hp
    let u : Fin m × Fin n := (⟨p.1, hpr⟩, ⟨p.2.1, hpc⟩)
    have hle_f : p.2.2 ≤ evalPts pts u := le_evalPts_of_mem hp rfl rfl
    refine ⟨u, broadcastHears_iff.mpr ⟨Nat.lt_of_lt_of_le hps1 hle_f, ?_⟩⟩
    rw [edist_boxProd, edist_rowGraph, edist_cycleGraph, cycleDist_eq_circDist]
    exact_mod_cast hdist.trans hle_f
  exact
    ((rowGraph isCycle m □ cycleGraph n).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hlim, hdom⟩)).trans (broadcastCost_evalPts_le pts)

/-! ### 3. Periodic Path-Tiling and Cyclic-Splicing Engines -/

/-- Decidable seam-coverage checker verifying that left cap `L` (width `L_len`), repeated tile `T`
(period `P`), and right cap `R` (width `R_len`) form a valid `2`-limited dominating broadcast on
`rowGraph isCycle m □ pathGraph (L_len + P * q + R_len)` for every `q : ℕ`. -/
@[expose] def pathTileSeamOK (isCycle : Bool) (m L_len P R_len : ℕ)
    (L T R : List BPt) : Bool :=
  let valid (w : ℕ) (pts : List BPt) : Bool :=
    pts.all fun p ↦ decide (p.1 < m ∧ p.2.1 < w ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2)
  let shift (off : ℕ) (pts : List BPt) : List BPt :=
    pts.map fun p ↦ (p.1, p.2.1 + off, p.2.2)
  let rDist (a b : ℕ) : ℕ :=
    if isCycle then
      let d := max a b - min a b
      min d (m - d)
    else max a b - min a b
  let seam (lo width : ℕ) (pts : List BPt) : Bool :=
    (List.range m).all fun r ↦
      (List.range width).all fun dc ↦
        let c := lo + dc
        pts.any fun p ↦ decide (rDist p.1 r + (max p.2.1 c - min p.2.1 c) ≤ p.2.2)
  decide (2 ≤ P) &&
    valid L_len L &&
    valid P T &&
    valid R_len R &&
    seam 0 (L_len + R_len) (L ++ shift L_len R) &&
    seam 0 (L_len + 2) (L ++ shift L_len T) &&
    seam 2 P (T ++ shift P T) &&
    seam 2 (P + R_len - 2) (T ++ shift P R)

private lemma pathTileSeamOK_eq (isCycle : Bool) (m L_len P R_len : ℕ) (L T R : List BPt) :
    pathTileSeamOK isCycle m L_len P R_len L T R =
      (decide (2 ≤ P) &&
        validPtsB m L_len L &&
        validPtsB m P T &&
        validPtsB m R_len R &&
        coversPathSeamB isCycle m 0 (L_len + R_len) (L ++ shiftPts L_len R) &&
        coversPathSeamB isCycle m 0 (L_len + 2) (L ++ shiftPts L_len T) &&
        coversPathSeamB isCycle m 2 P (T ++ shiftPts P T) &&
        coversPathSeamB isCycle m 2 (P + R_len - 2) (T ++ shiftPts P R)) :=
  rfl

private lemma natDist_add_left (off a b : ℕ) :
    natDist (off + a) (off + b) = natDist a b := by
  dsimp [natDist]; omega

private lemma bPt_ext {a b : BPt} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) :
    a = b :=
  Prod.ext h1 (Prod.ext h2 h3)

private lemma domNum_path_of_tileSeamOK {isCycle : Bool} {m L_len P R_len : ℕ}
    {L T R : List BPt} (hok : pathTileSeamOK isCycle m L_len P R_len L T R = true) (q : ℕ) :
    (rowGraph isCycle m □ pathGraph (L_len + P * q + R_len)).limitedBroadcastDomNum 2 ≤
      bPtCost L + q * bPtCost T + bPtCost R := by
  rw [pathTileSeamOK_eq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, hvL⟩, hvT⟩, hvR⟩, hcLR⟩, hcLT⟩, hcTT⟩, hcTR⟩ := hok
  have hpL := validPtsB_iff.mp hvL
  have hpT := validPtsB_iff.mp hvT
  have hpR := validPtsB_iff.mp hvR
  set n := L_len + P * q + R_len
  let pts : List BPt := L ++ shiftPts L_len (tilePts P T q) ++ shiftPts (L_len + P * q) R
  have hpts_bound : ∀ p ∈ pts, p.1 < m ∧ p.2.1 < n ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hpR_mem
    · rcases List.mem_append.mp hp1 with hpL_mem | hpT_mem
      · obtain ⟨h1, h2, h3, h4⟩ := hpL p hpL_mem
        exact ⟨h1, by omega, h3, h4⟩
      · obtain ⟨x, hx, rfl⟩ := mem_shiftPts.mp hpT_mem
        obtain ⟨k, hk, hxk⟩ := mem_tilePts.mp hx
        obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hxk
        obtain ⟨h1, h2, h3, h4⟩ := hpT t ht
        have hmul : P * (k + 1) ≤ P * q := Nat.mul_le_mul_left P hk
        exact ⟨h1, by dsimp [n]; linarith, h3, h4⟩
    · obtain ⟨r0, hr0, rfl⟩ := mem_shiftPts.mp hpR_mem
      obtain ⟨h1, h2, h3, h4⟩ := hpR r0 hr0
      exact ⟨h1, by dsimp [n]; omega, h3, h4⟩
  have hlim : IsLimitedBroadcast 2 (evalPts (m := m) (n := n) pts) :=
    isLimitedBroadcast_evalPts fun p hp ↦ (hpts_bound p hp).2.2.2
  have hdom : (rowGraph isCycle m □ pathGraph n).IsDominatingBroadcast (evalPts pts) := by
    rw [isDominatingBroadcast_iff]
    rintro ⟨r, c⟩
    suffices hex : ∃ p ∈ pts, rowDist isCycle m p.1 r.val + natDist p.2.1 c.val ≤ p.2.2 by
      obtain ⟨p, hp, hdist⟩ := hex
      obtain ⟨hpr, hpc, hps1, _⟩ := hpts_bound p hp
      let u : Fin m × Fin n := (⟨p.1, hpr⟩, ⟨p.2.1, hpc⟩)
      have hle_f : p.2.2 ≤ evalPts pts u := le_evalPts_of_mem hp rfl rfl
      refine ⟨u, broadcastHears_iff.mpr ⟨Nat.lt_of_lt_of_le hps1 hle_f, ?_⟩⟩
      rw [edist_boxProd, edist_rowGraph, edist_pathGraph, ← natDist_eq_natAbs]
      exact_mod_cast hdist.trans hle_f
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · have hc_lt : c.val < 0 + (L_len + R_len) := by have := c.isLt; dsimp [n] at this; omega
      obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcLR r.isLt (Nat.zero_le c.val) hc_lt
      refine ⟨p, ?_, hdist⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact List.mem_append_left _ (List.mem_append_left _ hp1)
      · exact List.mem_append_right _ (by simpa using hp2)
    · by_cases hc1 : c.val < L_len + 2
      · have hc1' : c.val < 0 + (L_len + 2) := by omega
        obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcLT r.isLt (Nat.zero_le c.val) hc1'
        refine ⟨p, ?_, hdist⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_append_left _ (List.mem_append_left _ hp1)
        · refine List.mem_append_left _ (List.mem_append_right _ ?_)
          obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hp2
          refine mem_shiftPts.mpr ⟨(t.1, t.2.1 + P * 0, t.2.2), ?_, bPt_ext rfl rfl rfl⟩
          exact mem_tilePts.mpr ⟨0, hqpos, mem_shiftPts.mpr ⟨t, ht, rfl⟩⟩
      · by_cases hc2 : c.val < L_len + P * (q - 1) + 2
        · let k := (c.val - L_len - 2) / P
          have hk_lt : k < q - 1 := by
            have hlt : c.val - L_len - 2 < (q - 1) * P := by
              rw [Nat.mul_comm]
              omega
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
          let c' := c.val - (L_len + P * k)
          have hdiv := Nat.div_add_mod (c.val - L_len - 2) P
          have hmod := Nat.mod_lt (c.val - L_len - 2) (by omega : 0 < P)
          have hc'_lo : 2 ≤ c' := by dsimp [c', k]; omega
          have hc'_hi : c' < 2 + P := by dsimp [c', k]; omega
          have hc_eq : L_len + P * k + c' = c.val := by dsimp [c', k]; omega
          obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcTT r.isLt hc'_lo hc'_hi
          refine ⟨(p.1, L_len + P * k + p.2.1, p.2.2), ?_, ?_⟩
          · refine List.mem_append_left _ (List.mem_append_right _ ?_)
            rcases List.mem_append.mp hp with hp1 | hp2
            · refine mem_shiftPts.mpr ⟨(p.1, p.2.1 + P * k, p.2.2), ?_,
                bPt_ext rfl (by dsimp; omega) rfl⟩
              exact mem_tilePts.mpr ⟨k, by omega, mem_shiftPts.mpr ⟨p, hp1, rfl⟩⟩
            · obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hp2
              refine mem_shiftPts.mpr ⟨(t.1, t.2.1 + P * (k + 1), t.2.2), ?_,
                bPt_ext rfl (by dsimp; ring) rfl⟩
              exact mem_tilePts.mpr ⟨k + 1, by omega, mem_shiftPts.mpr ⟨t, ht, rfl⟩⟩
          · rw [← hc_eq, natDist_add_left]
            exact hdist
        · let off := L_len + P * (q - 1)
          let c' := c.val - off
          have hPq : P * (q - 1) + P = P * q := by
            simpa [Nat.mul_comm] using (Nat.mul_succ P (q - 1)).symm.trans (by congr 1; omega)
          have hc_lt : c.val < n := c.isLt
          have hc'_lo : 2 ≤ c' := by dsimp [c', off]; omega
          have hc'_hi : c' < 2 + (P + R_len - 2) := by dsimp [c', off, n] at *; omega
          have hc_eq : off + c' = c.val := by dsimp [c', off]; omega
          obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcTR r.isLt hc'_lo hc'_hi
          refine ⟨(p.1, off + p.2.1, p.2.2), ?_, ?_⟩
          · rcases List.mem_append.mp hp with hp1 | hp2
            · refine List.mem_append_left _ (List.mem_append_right _ ?_)
              refine mem_shiftPts.mpr ⟨(p.1, p.2.1 + P * (q - 1), p.2.2), ?_,
                bPt_ext rfl (by dsimp [off]; omega) rfl⟩
              exact mem_tilePts.mpr ⟨q - 1, by omega, mem_shiftPts.mpr ⟨p, hp1, rfl⟩⟩
            · obtain ⟨r0, hr0, rfl⟩ := mem_shiftPts.mp hp2
              refine List.mem_append_right _ ?_
              exact mem_shiftPts.mpr ⟨r0, hr0, bPt_ext rfl (by dsimp [off]; omega) rfl⟩
          · rw [← hc_eq, natDist_add_left]
            exact hdist
  have hcost : bPtCost pts = bPtCost L + q * bPtCost T + bPtCost R := by
    simp only [pts, bPtCost_append, bPtCost_shiftPts, bPtCost_tilePts]
  exact
    ((rowGraph isCycle m □ pathGraph n).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hlim, hdom⟩)).trans
      ((broadcastCost_evalPts_le pts).trans_eq hcost)

/-- Decidable seam-coverage checker verifying that splice block `S` (width `S_len`) followed by
`q` copies of period-`P` tile `T` forms a valid `2`-limited dominating broadcast on
`rowGraph isCycle m □ cycleGraph (S_len + P * q)` for every `q : ℕ`. -/
@[expose] def cycleSpliceSeamOK (isCycle : Bool) (m S_len P : ℕ) (S T : List BPt) : Bool :=
  let valid (w : ℕ) (pts : List BPt) : Bool :=
    pts.all fun p ↦ decide (p.1 < m ∧ p.2.1 < w ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2)
  let shift (off : ℕ) (pts : List BPt) : List BPt :=
    pts.map fun p ↦ (p.1, p.2.1 + off, p.2.2)
  let rDist (a b : ℕ) : ℕ :=
    if isCycle then
      let d := max a b - min a b
      min d (m - d)
    else max a b - min a b
  let seam (lo width : ℕ) (pts : List BPt) : Bool :=
    (List.range m).all fun r ↦
      (List.range width).all fun dc ↦
        let c := lo + dc
        pts.any fun p ↦ decide (rDist p.1 r + (max p.2.1 c - min p.2.1 c) ≤ p.2.2)
  decide (3 ≤ S_len ∧ 2 ≤ P) &&
    valid S_len S &&
    valid P T &&
    seam 2 S_len (S ++ shift S_len S) &&
    seam 2 S_len (S ++ shift S_len T) &&
    seam 2 P (T ++ shift P S) &&
    seam 2 P (T ++ shift P T)

private lemma cycleSpliceSeamOK_eq (isCycle : Bool) (m S_len P : ℕ) (S T : List BPt) :
    cycleSpliceSeamOK isCycle m S_len P S T =
      (decide (3 ≤ S_len ∧ 2 ≤ P) &&
        validPtsB m S_len S &&
        validPtsB m P T &&
        coversPathSeamB isCycle m 2 S_len (S ++ shiftPts S_len S) &&
        coversPathSeamB isCycle m 2 S_len (S ++ shiftPts S_len T) &&
        coversPathSeamB isCycle m 2 P (T ++ shiftPts P S) &&
        coversPathSeamB isCycle m 2 P (T ++ shiftPts P T)) :=
  rfl

private lemma circDist_wrap_le_two {n a b pcol c' : ℕ} (hn : 3 ≤ n)
    (ha_lt : a < n) (hb_lt : b < n)
    (ha_eq : a = pcol % n) (hb_eq : b = c' % n)
    (hdist : natDist pcol c' ≤ 2) :
    circDist n a b ≤ natDist pcol c' := by
  set d := natDist pcol c'
  have hd2 : d ≤ 2 := hdist
  have hmod_eq : (a + d) % n = b ∨ (b + d) % n = a := by
    rcases le_total pcol c' with hle | hle
    · left
      have hpcd : pcol + d = c' := by dsimp [d, natDist]; omega
      rw [ha_eq, hb_eq, Nat.mod_add_mod, hpcd]
    · right
      have hcpd : c' + d = pcol := by dsimp [d, natDist]; omega
      rw [ha_eq, hb_eq, Nat.mod_add_mod, hcpd]
  exact circDist_le_of_add_eq hn ha_lt hb_lt hd2 hmod_eq

private lemma domNum_cycle_of_spliceSeamOK {isCycle : Bool} {m S_len P : ℕ} {S T : List BPt}
    (hok : cycleSpliceSeamOK isCycle m S_len P S T = true) (q : ℕ) :
    (rowGraph isCycle m □ cycleGraph (S_len + P * q)).limitedBroadcastDomNum 2 ≤
      bPtCost S + q * bPtCost T := by
  rw [cycleSpliceSeamOK_eq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hSP, hvS⟩, hvT⟩, hcSS⟩, hcST⟩, hcTS⟩, hcTT⟩ := hok
  obtain ⟨hS_len, hP⟩ := hSP
  have hpS := validPtsB_iff.mp hvS
  have hpT := validPtsB_iff.mp hvT
  set n := S_len + P * q
  have hn3 : 3 ≤ n := by omega
  let pts : List BPt := S ++ shiftPts S_len (tilePts P T q)
  have hpts_bound : ∀ p ∈ pts, p.1 < m ∧ p.2.1 < n ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 2 := by
    intro p hp
    rcases List.mem_append.mp hp with hpS_mem | hpT_mem
    · obtain ⟨h1, h2, h3, h4⟩ := hpS p hpS_mem
      exact ⟨h1, by omega, h3, h4⟩
    · obtain ⟨x, hx, rfl⟩ := mem_shiftPts.mp hpT_mem
      obtain ⟨k, hk, hxk⟩ := mem_tilePts.mp hx
      obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hxk
      obtain ⟨h1, h2, h3, h4⟩ := hpT t ht
      have hmul : P * (k + 1) ≤ P * q := Nat.mul_le_mul_left P hk
      exact ⟨h1, by dsimp [n]; linarith, h3, h4⟩
  have hlim : IsLimitedBroadcast 2 (evalPts (m := m) (n := n) pts) :=
    isLimitedBroadcast_evalPts fun p hp ↦ (hpts_bound p hp).2.2.2
  have hdom : (rowGraph isCycle m □ cycleGraph n).IsDominatingBroadcast (evalPts pts) := by
    rw [isDominatingBroadcast_iff]
    rintro ⟨r, c⟩
    suffices hex : ∃ p ∈ pts, rowDist isCycle m p.1 r.val + circDist n p.2.1 c.val ≤ p.2.2 by
      obtain ⟨p, hp, hdist⟩ := hex
      obtain ⟨hpr, hpc, hps1, _⟩ := hpts_bound p hp
      let u : Fin m × Fin n := (⟨p.1, hpr⟩, ⟨p.2.1, hpc⟩)
      have hle_f : p.2.2 ≤ evalPts pts u := le_evalPts_of_mem hp rfl rfl
      refine ⟨u, broadcastHears_iff.mpr ⟨Nat.lt_of_lt_of_le hps1 hle_f, ?_⟩⟩
      rw [edist_boxProd, edist_rowGraph, edist_cycleGraph, cycleDist_eq_circDist]
      exact_mod_cast hdist.trans hle_f
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · let c' := if c.val < 2 then c.val + S_len else c.val
      have hc_lt : c.val < S_len := by have := c.isLt; dsimp [n] at this; omega
      have hc'_lo : 2 ≤ c' := by dsimp [c']; split_ifs <;> omega
      have hc'_hi : c' < 2 + S_len := by dsimp [c']; split_ifs <;> omega
      have hc'_mod : c.val = c' % n := by
        dsimp [c', n]
        split_ifs with hlt
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
        · exact (Nat.mod_eq_of_lt hc_lt).symm
      obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcSS r.isLt hc'_lo hc'_hi
      have hp_orig : ∃ q0 ∈ S, q0.1 = p.1 ∧ q0.2.2 = p.2.2 ∧ q0.2.1 = p.2.1 % n := by
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hlt_p : p.2.1 < S_len := (hpS p hp1).2.1
          exact ⟨p, hp1, rfl, rfl, (Nat.mod_eq_of_lt (by dsimp [n]; omega)).symm⟩
        · obtain ⟨s0, hs0, rfl⟩ := mem_shiftPts.mp hp2
          have hlt_s : s0.2.1 < S_len := (hpS s0 hs0).2.1
          exact ⟨s0, hs0, rfl, rfl,
            by dsimp [n]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]⟩
      obtain ⟨q0, hq0, hr_eq, hs_eq, hcol_mod⟩ := hp_orig
      have hps_le2 : p.2.2 ≤ 2 := by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact (hpS p hp1).2.2.2
        · obtain ⟨s0, hs0, rfl⟩ := mem_shiftPts.mp hp2
          exact (hpS s0 hs0).2.2.2
      have hcirc := circDist_wrap_le_two hn3
        (by dsimp [n]; have := (hpS q0 hq0).2.1; omega) c.isLt hcol_mod hc'_mod (by omega)
      exact ⟨q0, List.mem_append_left _ hq0, by rw [hr_eq, hs_eq]; omega⟩
    · have hPq : P * (q - 1) + P = P * q := by
        simpa [Nat.mul_comm] using (Nat.mul_succ P (q - 1)).symm.trans (by congr 1; omega)
      have hTS_case : ∀ c' : ℕ, 2 ≤ c' → c' < 2 + P → c.val = (S_len + P * (q - 1) + c') % n →
          ∃ p ∈ pts, rowDist isCycle m p.1 r.val + circDist n p.2.1 c.val ≤ p.2.2 := by
        intro c' hc'_lo hc'_hi hc_mod
        let off := S_len + P * (q - 1)
        obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec hcTS r.isLt hc'_lo hc'_hi
        have h_lift : ∃ q0 ∈ pts, q0.1 = p.1 ∧ q0.2.2 = p.2.2 ∧
            q0.2.1 = (off + p.2.1) % n ∧ p.2.2 ≤ 2 := by
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨_, _, _, h4⟩ := hpT p hp1
            refine ⟨(p.1, off + p.2.1, p.2.2), List.mem_append_right _ ?_, rfl, rfl,
              (Nat.mod_eq_of_lt (by dsimp [off, n]; omega)).symm, h4⟩
            refine mem_shiftPts.mpr ⟨(p.1, p.2.1 + P * (q - 1), p.2.2), ?_,
              bPt_ext rfl (by dsimp [off]; omega) rfl⟩
            exact mem_tilePts.mpr ⟨q - 1, by omega, mem_shiftPts.mpr ⟨p, hp1, rfl⟩⟩
          · obtain ⟨s0, hs0, rfl⟩ := mem_shiftPts.mp hp2
            obtain ⟨_, _, _, h4⟩ := hpS s0 hs0
            have heq_n : off + (s0.2.1 + P) = s0.2.1 + n := by dsimp [off, n]; omega
            refine ⟨s0, List.mem_append_left _ hs0, rfl, rfl, ?_, h4⟩
            dsimp; rw [heq_n, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [n]; omega)]
        obtain ⟨q0, hq0, hr_eq, hs_eq, hcol_mod, _⟩ := h_lift
        have hnd : natDist (off + p.2.1) (off + c') = natDist p.2.1 c' := natDist_add_left _ _ _
        have hcirc := circDist_wrap_le_two hn3 (hpts_bound q0 hq0).2.1 c.isLt hcol_mod hc_mod
          (by rw [hnd]; omega)
        exact ⟨q0, hq0, by rw [hr_eq, hs_eq]; rw [hnd] at hcirc; omega⟩
      by_cases hc0 : c.val < 2
      · refine hTS_case (c.val + P) (by omega) (by omega) ?_
        have heq_c : S_len + P * (q - 1) + (c.val + P) = c.val + n := by dsimp [n]; omega
        rw [heq_c, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
      · by_cases hc1 : c.val < S_len + 2
        · obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec (c := c.val) hcST r.isLt
            (by omega) (by omega)
          refine ⟨p, ?_, (Nat.add_le_add_left circDist_le_natDist _).trans hdist⟩
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_append_left _ hp1
          · obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hp2
            exact List.mem_append_right _ (mem_shiftPts.mpr ⟨(t.1, t.2.1 + P * 0, t.2.2),
              mem_tilePts.mpr ⟨0, hqpos, mem_shiftPts.mpr ⟨t, ht, rfl⟩⟩, bPt_ext rfl rfl rfl⟩)
        · by_cases hc2 : c.val < S_len + P * (q - 1) + 2
          · let k := (c.val - S_len - 2) / P
            have hk_lt : k < q - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
              (by rw [Nat.mul_comm]; omega)
            let c' := c.val - (S_len + P * k)
            have hdiv := Nat.div_add_mod (c.val - S_len - 2) P
            have hmod := Nat.mod_lt (c.val - S_len - 2) (by omega : 0 < P)
            have hc_eq : S_len + P * k + c' = c.val := by dsimp [c', k]; omega
            obtain ⟨p, hp, hdist⟩ := coversPathSeamB_spec (c := c') hcTT r.isLt
              (by dsimp [c', k]; omega) (by dsimp [c', k]; omega)
            refine ⟨(p.1, S_len + P * k + p.2.1, p.2.2), List.mem_append_right _ ?_, ?_⟩
            · rcases List.mem_append.mp hp with hp1 | hp2
              · exact mem_shiftPts.mpr ⟨(p.1, p.2.1 + P * k, p.2.2),
                  mem_tilePts.mpr ⟨k, by omega, mem_shiftPts.mpr ⟨p, hp1, rfl⟩⟩,
                  bPt_ext rfl (by dsimp; omega) rfl⟩
              · obtain ⟨t, ht, rfl⟩ := mem_shiftPts.mp hp2
                exact mem_shiftPts.mpr ⟨(t.1, t.2.1 + P * (k + 1), t.2.2),
                  mem_tilePts.mpr ⟨k + 1, by omega, mem_shiftPts.mpr ⟨t, ht, rfl⟩⟩,
                  bPt_ext rfl (by dsimp; ring) rfl⟩
            · have hnd : natDist (S_len + P * k + p.2.1) c.val = natDist p.2.1 c' := by
                rw [← hc_eq, natDist_add_left]
              exact (Nat.add_le_add_left circDist_le_natDist _).trans (by rw [hnd]; exact hdist)
          · have hc_lt : c.val < n := c.isLt
            refine hTS_case (c.val - (S_len + P * (q - 1))) (by omega)
              (by dsimp [n] at hc_lt; omega) ?_
            have hc_eq : S_len + P * (q - 1) + (c.val - (S_len + P * (q - 1))) = c.val := by omega
            rw [hc_eq, Nat.mod_eq_of_lt c.isLt]
  have hcost : bPtCost pts = bPtCost S + q * bPtCost T := by
    simp only [pts, bPtCost_append, bPtCost_shiftPts, bPtCost_tilePts]
  exact
    ((rowGraph isCycle m □ cycleGraph n).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hlim, hdom⟩)).trans
      ((broadcastCost_evalPts_le pts).trans_eq hcost)

private lemma cast_domNum_path {isCycle : Bool} {m n₁ n₂ b : ℕ} (hn : n₁ = n₂)
    (hle : (rowGraph isCycle m □ pathGraph n₁).limitedBroadcastDomNum 2 ≤ b) :
    (rowGraph isCycle m □ pathGraph n₂).limitedBroadcastDomNum 2 ≤ b := by
  subst hn; exact hle

private lemma cast_domNum_cycle {isCycle : Bool} {m n₁ n₂ b : ℕ} (hn : n₁ = n₂)
    (hle : (rowGraph isCycle m □ cycleGraph n₁).limitedBroadcastDomNum 2 ≤ b) :
    (rowGraph isCycle m □ cycleGraph n₂).limitedBroadcastDomNum 2 ≤ b := by
  subst hn; exact hle

/-- Periodic path-tiling upper-bound theorem: if `pathTileSeamOK` succeeds on `(L, T, R)` and
`L_len + P * q + R_len = n`, then `(rowGraph isCycle m □ pathGraph n).limitedBroadcastDomNum 2`
is bounded above by any `b` with `bPtCost L + q * bPtCost T + bPtCost R ≤ b`. -/
theorem path_tile_bound {isCycle : Bool} {m L_len P R_len q n b : ℕ} {L T R : List BPt}
    (hok : pathTileSeamOK isCycle m L_len P R_len L T R = true)
    (hn : L_len + P * q + R_len = n) (hb : bPtCost L + q * bPtCost T + bPtCost R ≤ b) :
    (rowGraph isCycle m □ pathGraph n).limitedBroadcastDomNum 2 ≤ b :=
  (cast_domNum_path hn (domNum_path_of_tileSeamOK hok q)).trans hb

/-- Periodic cyclic-splicing upper-bound theorem: if `cycleSpliceSeamOK` succeeds on `(S, T)` and
`S_len + P * q = n`, then `(rowGraph isCycle m □ cycleGraph n).limitedBroadcastDomNum 2` is
bounded above by any `b` with `bPtCost S + q * bPtCost T ≤ b`. -/
theorem cycle_splice_bound {isCycle : Bool} {m S_len P q n b : ℕ} {S T : List BPt}
    (hok : cycleSpliceSeamOK isCycle m S_len P S T = true)
    (hn : S_len + P * q = n) (hb : bPtCost S + q * bPtCost T ≤ b) :
    (rowGraph isCycle m □ cycleGraph n).limitedBroadcastDomNum 2 ≤ b :=
  (cast_domNum_cycle hn (domNum_cycle_of_spliceSeamOK hok q)).trans hb

end Papers.arxiv_2110_08943
