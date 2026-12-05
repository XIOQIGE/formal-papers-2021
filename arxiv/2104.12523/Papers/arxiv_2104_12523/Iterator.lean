module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2104_12523.FarApart

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Chain

/-!
# Far-Apart Pair Iterator by Decreasing Distance (`arXiv:2104.12523`, §3 & §4.4)

Formalization of the lazy data structure and iterator for enumerating all far-apart pairs of a
finite connected simple graph in non-increasing order of distance without precomputing the
all-pairs distance matrix (Section 3, `sec:iterator`, `main.tex:222-269`), together with
Improvement 1 (`main.tex:259-261`) and the `mates(F, v, d)` invariant used in Algorithm 2
(`main.tex:395-405`).

## Main definitions

* `Papers.arxiv_2104_12523.farApartAtDist`: finite set `{w | IsFarApart G x w ∧ G.dist x w = k}`.
* `Papers.arxiv_2104_12523.FarApartTable`: distance-indexed table $F^d[u]$ storing lazy
  empty-set eccentricity indicators (`some ∅`), filled far-vertex sets $F_u^d$, and completed
  mutual far-apart mate sets, together with the set of vertices expanded so far.
* `Papers.arxiv_2104_12523.initTable`, `Papers.arxiv_2104_12523.fillVertex`,
  `Papers.arxiv_2104_12523.processLevel`, `Papers.arxiv_2104_12523.enumerateFarApartDownTo`,
  `Papers.arxiv_2104_12523.enumerateFarApartPairs`: initialization, lazy BFS filling, level-`d`
  iteration with Improvement 1, and full decreasing-distance enumeration.
* `Papers.arxiv_2104_12523.LevelInvariant`, `Papers.arxiv_2104_12523.matesAt`:
  table invariants and the `mates(F, v, d)` accessor for Algorithm 2.

## Main results

* `Papers.arxiv_2104_12523.processLevel_spec`: single-level correctness, Improvement 1
  compaction, and lazy eccentricity preservation.
* `Papers.arxiv_2104_12523.enumerateFarApartDownTo_spec`: exact soundness, completeness,
  uniqueness (`Nodup`), non-increasing distance ordering, and lazy eccentricity bound (only
  vertices with `ecc(x) ≥ d₀` are ever expanded).
* `Papers.arxiv_2104_12523.enumerateFarApartPairs_spec`: full enumeration of all unordered
  far-apart pairs `(u, v)` with `u < v` in non-increasing distance order.
* `Papers.arxiv_2104_12523.matesAt_spec`: exact correctness of `mates(F, v, d)` for distances
  `d' > d` (from `F_v^{d'}`) and `d' = d` (from the current-level map `T_v`).
* `Papers.arxiv_2104_12523.sum_card_farVerticesAtDist_le`: per-vertex query-work bound
  `∑_{d=1}^{ecc(u)} |F_u^d| ≤ |F_u| ≤ |V|` (`main.tex:268`).
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

section IteratorModel

variable {V : Type*}

/-- The finite set of vertices forming a far-apart pair with `x` at exact distance `k`. -/
noncomputable def farApartAtDist [Fintype V] (G : SimpleGraph V) (x : V) (k : ℕ) : Finset V := by
  classical
  exact (farVerticesAtDist G x k).filter (fun w ↦ IsFar G w x)

/-- Membership characterization of `farApartAtDist`. -/
theorem mem_farApartAtDist [Fintype V] {G : SimpleGraph V} {x w : V} {k : ℕ} :
    w ∈ farApartAtDist G x k ↔ IsFarApart G x w ∧ G.dist x w = k := by
  classical
  simp only [farApartAtDist, Finset.mem_filter, mem_farVerticesAtDist, isFarApart_iff]
  tauto

/-- State of the distance-indexed far-apart pair data structure `F` (`main.tex:228-265`).
For each distance `d` and vertex `u`:
* `cell d u = none` means `u` has no entry in `F^d`;
* `cell d u = some ∅` is the initialization indicator at `d = ecc(u)` triggering lazy filling;
* `cell d u = some s` (`s.Nonempty`) stores `F_u^d` for uncompleted distances `d` or the filtered
  far-apart mates `{w | IsFarApart G u w ∧ G.dist u w = d}` for completed distances. -/
@[ext]
structure FarApartTable (V : Type*) where
  /-- Distance-indexed map `F^d[u]`. -/
  cell : ℕ → V → Option (Finset V)
  /-- Set of vertices whose BFS distances and far-vertex sets have been computed. -/
  expanded : Finset V

/-- Initialization step (`main.tex:234-236`): for each vertex `u`, insert an empty-set indicator
`some ∅` at distance `ecc G u`, with no vertices expanded yet. -/
noncomputable def initTable (G : SimpleGraph V) : FarApartTable V where
  cell d u := if d = ecc G u then some ∅ else none
  expanded := ∅

/-- Filling step (`main.tex:239-240`): compute all `x`-far vertices at distances `1 ≤ k ≤ ecc G x`
and insert each nonempty `F_x^k` into `F^k[x]`, leaving completed levels `k > ecc G x` and all
other vertices untouched. If `x` was already expanded, the table is unchanged. -/
noncomputable def fillVertex (G : SimpleGraph V) [Fintype V] (st : FarApartTable V) (x : V) :
    FarApartTable V := by
  classical
  exact if x ∈ st.expanded then st else
    { cell := fun k u ↦
        if u = x ∧ 1 ≤ k ∧ k ≤ ecc G x then
          let s := farVerticesAtDist G x k
          if s.Nonempty then some s else none
        else
          st.cell k u
      expanded := insert x st.expanded }

/-- Trigger filling of `x` when encountering the empty-set indicator `some ∅` at `(d, x)`
(`main.tex:253`). -/
noncomputable def ensureFilledAt (G : SimpleGraph V) [Fintype V] (st : FarApartTable V)
    (d : ℕ) (x : V) : FarApartTable V := by
  classical
  exact match st.cell d x with
  | some s => if s = ∅ then fillVertex G st x else st
  | none => st

/-- Table invariant at the start of processing distance `d` (so every distance `d' ≥ d + 1` has
already been completed and compacted by Improvement 1, while distances `≤ d` are pending). -/
def LevelInvariant (G : SimpleGraph V) [Fintype V] (d : ℕ) (st : FarApartTable V) : Prop :=
  (∀ x : V, x ∈ st.expanded → d ≤ ecc G x) ∧
  (∀ x : V, d < ecc G x → x ∈ st.expanded) ∧
  (∀ k : ℕ, ∀ x : V, 1 ≤ k → k ≤ d → x ∈ st.expanded →
    st.cell k x =
      if (farVerticesAtDist G x k).Nonempty then some (farVerticesAtDist G x k) else none) ∧
  (∀ k : ℕ, ∀ x : V, 1 ≤ k → k ≤ d → x ∉ st.expanded →
    st.cell k x = if k = ecc G x then some ∅ else none) ∧
  (∀ k : ℕ, ∀ x : V, d < k →
    st.cell k x =
      if (farApartAtDist G x k).Nonempty then some (farApartAtDist G x k) else none)

/-- Logical characterization of `LevelInvariant`. -/
theorem levelInvariant_iff [Fintype V] {G : SimpleGraph V} {d : ℕ} {st : FarApartTable V} :
    LevelInvariant G d st ↔
      (∀ x : V, x ∈ st.expanded → d ≤ ecc G x) ∧
      (∀ x : V, d < ecc G x → x ∈ st.expanded) ∧
      (∀ k : ℕ, ∀ x : V, 1 ≤ k → k ≤ d → x ∈ st.expanded →
        st.cell k x =
          if (farVerticesAtDist G x k).Nonempty then some (farVerticesAtDist G x k) else none) ∧
      (∀ k : ℕ, ∀ x : V, 1 ≤ k → k ≤ d → x ∉ st.expanded →
        st.cell k x = if k = ecc G x then some ∅ else none) ∧
      (∀ k : ℕ, ∀ x : V, d < k →
        st.cell k x =
          if (farApartAtDist G x k).Nonempty then some (farApartAtDist G x k) else none) :=
  Iff.rfl

/-- `initTable G` satisfies `LevelInvariant G G.diam`. -/
theorem levelInvariant_initTable [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    LevelInvariant G G.diam (initTable G) := by
  refine ⟨fun x hx ↦ absurd hx (Finset.notMem_empty x), fun x hx ↦ ?_,
    fun _ x _ _ hx ↦ absurd hx (Finset.notMem_empty x), fun k x _ _ _ ↦ rfl, fun k x hk ↦ ?_⟩
  · exfalso
    have hle := ecc_le_diam hconn x
    omega
  · have hne : k ≠ ecc G x := by
      have hle := ecc_le_diam hconn x
      omega
    have hemp : ¬ (farApartAtDist G x k).Nonempty := by
      rintro ⟨w, hw⟩
      rw [mem_farApartAtDist] at hw
      have hle := dist_le_diam_of_connected hconn x w
      omega
    simp [initTable, hne, hemp]

/-- `fillVertex` is monotone on `expanded`. -/
private lemma expanded_subset_fillVertex [Fintype V] {G : SimpleGraph V} {st : FarApartTable V}
    {x : V} : st.expanded ⊆ (fillVertex G st x).expanded := by
  classical
  unfold fillVertex
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert x st.expanded

/-- `ensureFilledAt` is monotone on `expanded`. -/
private lemma expanded_subset_ensureFilledAt [Fintype V] {G : SimpleGraph V}
    {st : FarApartTable V} {d : ℕ} {x : V} :
    st.expanded ⊆ (ensureFilledAt G st d x).expanded := by
  classical
  unfold ensureFilledAt
  cases h : st.cell d x with
  | none => exact Finset.Subset.refl _
  | some s =>
    dsimp only
    split_ifs
    · exact expanded_subset_fillVertex
    · exact Finset.Subset.refl _

/-- Filling an unexpanded vertex `x` with `ecc G x = d` preserves `LevelInvariant G d` and
populates `cell d x` with the nonempty set `farVerticesAtDist G x d`. -/
theorem fillVertex_preserves_levelInvariant [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} (hd : 1 ≤ d) {st : FarApartTable V} (hinv : LevelInvariant G d st)
    {x : V} (hecc : ecc G x = d) :
    LevelInvariant G d (fillVertex G st x) ∧
      x ∈ (fillVertex G st x).expanded ∧
      (fillVertex G st x).cell d x = some (farVerticesAtDist G x d) := by
  classical
  obtain ⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩ := hinv
  have hne_d : (farVerticesAtDist G x d).Nonempty := hecc ▸ farVerticesAtDist_ecc_nonempty hconn x
  by_cases hx : x ∈ st.expanded
  · have hfill : fillVertex G st x = st := by simp [fillVertex, hx]
    rw [hfill]
    have hcell := hle_exp d x hd le_rfl hx
    simp only [hne_d, ↓reduceIte] at hcell
    exact ⟨⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩, hx, hcell⟩
  · have hcell_eq : (fillVertex G st x).cell = fun k u ↦
        if u = x ∧ 1 ≤ k ∧ k ≤ ecc G x then
          let s := farVerticesAtDist G x k
          if s.Nonempty then some s else none
        else
          st.cell k u := by
      simp [fillVertex, hx]
    have hexp_eq : (fillVertex G st x).expanded = insert x st.expanded := by
      simp [fillVertex, hx]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      rw [hexp_eq, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · omega
      · exact hexp_le y hy
    · intro y hy
      rw [hexp_eq]
      exact Finset.mem_insert_of_mem (hgt_exp y hy)
    · intro k y hk1 hkd hy
      rw [hcell_eq]
      rw [hexp_eq, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · have hkecc : k ≤ ecc G y := by omega
        simp [hk1, hkecc]
      · have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp only [hyx, false_and, ↓reduceIte]
        exact hle_exp k y hk1 hkd hy
    · intro k y hk1 hkd hy
      rw [hcell_eq]
      rw [hexp_eq, Finset.mem_insert, not_or] at hy
      simp only [hy.1, false_and, ↓reduceIte]
      exact hle_nexp k y hk1 hkd hy.2
    · intro k y hk
      rw [hcell_eq]
      have hnot : ¬ (y = x ∧ 1 ≤ k ∧ k ≤ ecc G x) := by
        rintro ⟨rfl, -, hke⟩
        omega
      simp only [hnot, ↓reduceIte]
      exact hgt_cell k y hk
    · rw [hexp_eq]
      exact Finset.mem_insert_self x _
    · rw [hcell_eq]
      simp [hd, hecc, hne_d]

/-- Under `LevelInvariant G d st`, `ensureFilledAt G st d x` preserves `LevelInvariant G d`,
and whenever `d ≤ ecc G x`, it guarantees `x ∈ expanded` and `cell d x` holds the exact
`farVerticesAtDist G x d` (or `none` if empty). -/
theorem ensureFilledAt_spec [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} (hd : 1 ≤ d) {st : FarApartTable V} (hinv : LevelInvariant G d st) (x : V) :
    LevelInvariant G d (ensureFilledAt G st d x) ∧
      (d ≤ ecc G x →
        x ∈ (ensureFilledAt G st d x).expanded ∧
        (ensureFilledAt G st d x).cell d x =
          if (farVerticesAtDist G x d).Nonempty then some (farVerticesAtDist G x d) else none) := by
  classical
  obtain ⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩ := hinv
  by_cases hx : x ∈ st.expanded
  · have hcell_d := hle_exp d x hd le_rfl hx
    have hno_change : ensureFilledAt G st d x = st := by
      unfold ensureFilledAt
      rw [hcell_d]
      split_ifs with hne
      · simp [Finset.nonempty_iff_ne_empty.mp hne]
      · rfl
    rw [hno_change]
    exact ⟨⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩, fun _ ↦ ⟨hx, hcell_d⟩⟩
  · have hcell_d := hle_nexp d x hd le_rfl hx
    by_cases hecc : d = ecc G x
    · have hcell_d' : st.cell d x = some ∅ := by
        simpa [hecc] using hcell_d
      have hens : ensureFilledAt G st d x = fillVertex G st x := by
        unfold ensureFilledAt
        rw [hcell_d']
        simp
      rw [hens]
      have hres := fillVertex_preserves_levelInvariant hconn hd
        ⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩ hecc.symm
      have hne_d : (farVerticesAtDist G x d).Nonempty :=
        hecc ▸ farVerticesAtDist_ecc_nonempty hconn x
      exact ⟨hres.1, fun _ ↦ ⟨hres.2.1, by simp [hne_d, hres.2.2]⟩⟩
    · have hcell_d' : st.cell d x = none := by
        simpa [hecc] using hcell_d
      have hens : ensureFilledAt G st d x = st := by
        unfold ensureFilledAt
        rw [hcell_d']
      rw [hens]
      refine ⟨⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩, fun hle ↦ ?_⟩
      exfalso
      have hlt : d < ecc G x := lt_of_le_of_ne hle hecc
      exact hx (hgt_exp x hlt)

/-- Step over one candidate neighbor `w` for source `u` at distance `d`: ensures `w` is filled
when its empty-set indicator is encountered, checks `u ∈ F_w^d` (and `u < w`), and appends
`(u, w)` if so (`main.tex:249-253`). -/
noncomputable def checkCandidate [Fintype V] [LinearOrder V] (G : SimpleGraph V) (d : ℕ) (u : V)
    (acc : FarApartTable V × List (V × V)) (w : V) : FarApartTable V × List (V × V) := by
  classical
  exact
    let st := acc.1
    let out := acc.2
    if u < w then
      let st' := ensureFilledAt G st d w
      let isMutual : Bool :=
        match st'.cell d w with
        | some sw => decide (u ∈ sw)
        | none => false
      if isMutual then (st', out ++ [(u, w)]) else (st', out)
    else
      (st, out)

/-- Process one vertex `u` present in `F^d` at distance `d`: ensure `u` is filled, then check all
candidates `w ∈ F_u^d` in increasing order (`main.tex:246-253`). -/
noncomputable def processVertex [Fintype V] [LinearOrder V] (G : SimpleGraph V) (d : ℕ)
    (acc : FarApartTable V × List (V × V)) (u : V) : FarApartTable V × List (V × V) :=
  let st₁ := ensureFilledAt G acc.1 d u
  let candidates : List V := ((st₁.cell d u).getD ∅).sort (· ≤ ·)
  candidates.foldl (checkCandidate G d u) (st₁, acc.2)

/-- Replace `F^d` by the mutual far-apart mate map `T` built from the pairs yielded at distance
`d` (Improvement 1, `main.tex:259-261`, `main.tex:401-404`). -/
noncomputable def compactLevel [Fintype V] (st : FarApartTable V) (d : ℕ)
    (yielded : List (V × V)) : FarApartTable V := by
  classical
  exact
    { cell := fun k x ↦
        if k = d then
          let s := Finset.univ.filter fun w ↦ (x, w) ∈ yielded ∨ (w, x) ∈ yielded
          if s.Nonempty then some s else none
        else
          st.cell k x
      expanded := st.expanded }

/-- Process distance level `d` (`1 ≤ d`): iterate over all vertices present in `F^d` in sorted
order, yielding all far-apart pairs `(u, w)` with `u < w` at distance `d`, and compact `F^d` via
Improvement 1 (`main.tex:242-261`). -/
noncomputable def processLevel [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (st : FarApartTable V) (d : ℕ) : FarApartTable V × List (V × V) := by
  classical
  let active : List V := (Finset.univ.filter fun u ↦ (st.cell d u).isSome).sort (· ≤ ·)
  let res := active.foldl (processVertex G d) (st, [])
  exact (compactLevel res.1 d res.2, res.2)

private lemma foldl_checkCandidate_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d) {u : V} (l : List V)
    (hl_far : ∀ w ∈ l, IsFar G u w ∧ G.dist u w = d) (hl_nodup : l.Nodup) :
    ∀ {st : FarApartTable V} {out : List (V × V)},
      LevelInvariant G d st →
      (∀ w ∈ l, (u, w) ∉ out) →
      out.Nodup →
      let res := l.foldl (checkCandidate G d u) (st, out)
      LevelInvariant G d res.1 ∧
      st.expanded ⊆ res.1.expanded ∧
      res.2.Nodup ∧
      (∀ p : V × V, p ∈ res.2 ↔
        p ∈ out ∨ (p.1 = u ∧ p.2 ∈ l ∧ u < p.2 ∧ IsFarApart G u p.2)) := by
  induction l with
  | nil =>
    intro st out hinv _ hnodup
    exact ⟨hinv, Finset.Subset.refl _, hnodup, by simp⟩
  | cons w ws ih =>
    intro st out hinv hdisj hnodup
    classical
    simp only [List.foldl_cons]
    have hw_info : IsFar G u w ∧ G.dist u w = d := hl_far w (List.mem_cons_self ..)
    have hws_far : ∀ w' ∈ ws, IsFar G u w' ∧ G.dist u w' = d :=
      fun w' hw' ↦ hl_far w' (List.mem_cons_of_mem w hw')
    rw [List.nodup_cons] at hl_nodup
    obtain ⟨hw_not_ws, hws_nodup⟩ := hl_nodup
    have hstep := ensureFilledAt_spec hconn hd hinv w
    have hwecc : d ≤ ecc G w := by
      have hle := dist_le_ecc hconn w u
      rw [SimpleGraph.dist_comm] at hle
      omega
    obtain ⟨_, hw_cell⟩ := hstep.2 hwecc
    have hsub_step : st.expanded ⊆ (ensureFilledAt G st d w).expanded :=
      expanded_subset_ensureFilledAt
    dsimp only [checkCandidate]
    by_cases hlt : u < w
    · simp only [hlt, ↓reduceIte]
      have hmut_iff : (match (ensureFilledAt G st d w).cell d w with
          | some sw => decide (u ∈ sw)
          | none => false) = true ↔ IsFar G w u := by
        rw [hw_cell]
        split_ifs with hne
        · simp only [decide_eq_true_eq, mem_farVerticesAtDist]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [SimpleGraph.dist_comm]; exact hw_info.2⟩⟩
        · simp only [false_iff]
          intro hfw
          exact hne ⟨u, mem_farVerticesAtDist.mpr
            ⟨hfw, by rw [SimpleGraph.dist_comm]; exact hw_info.2⟩⟩
      by_cases hmut : (match (ensureFilledAt G st d w).cell d w with
          | some sw => decide (u ∈ sw)
          | none => false) = true
      · simp only [hmut, ↓reduceIte]
        have hfw : IsFar G w u := hmut_iff.mp hmut
        have hnot_in : (u, w) ∉ out := hdisj w (List.mem_cons_self ..)
        have hnodup' : (out ++ [(u, w)]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton _, fun a ha b hb hab ↦ by
            rw [List.mem_singleton.mp hb] at hab
            exact hnot_in (hab ▸ ha)⟩
        have hdisj' : ∀ w' ∈ ws, (u, w') ∉ out ++ [(u, w)] := fun w' hw' hmem ↦ by
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | heq
          · exact hdisj w' (List.mem_cons_of_mem w hw') hmem
          · exact hw_not_ws ((Prod.mk.inj heq).2 ▸ hw')
        obtain ⟨hinv_r, hsub_r, hnod_r, hmem_r⟩ := ih hws_far hws_nodup hstep.1 hdisj' hnodup'
        refine ⟨hinv_r, hsub_step.trans hsub_r, hnod_r, fun p ↦ ?_⟩
        rw [hmem_r p]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((hp | rfl) | ⟨hp1, hp2, hplt, hfa⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨rfl, Or.inl rfl, hlt, isFarApart_iff.mpr ⟨hfw, hw_info.1⟩⟩
          · exact Or.inr ⟨hp1, Or.inr hp2, hplt, hfa⟩
        · rintro (hp | ⟨hp1, rfl | hp2, hplt, hfa⟩)
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr (Prod.ext hp1 rfl))
          · exact Or.inr ⟨hp1, hp2, hplt, hfa⟩
      · simp only [Bool.eq_false_iff.mpr hmut, Bool.false_eq_true, ↓reduceIte]
        have hnot_fw : ¬ IsFar G w u := fun hfw ↦ hmut (hmut_iff.mpr hfw)
        have hdisj' : ∀ w' ∈ ws, (u, w') ∉ out := fun w' hw' ↦ hdisj w' (List.mem_cons_of_mem w hw')
        obtain ⟨hinv_r, hsub_r, hnod_r, hmem_r⟩ := ih hws_far hws_nodup hstep.1 hdisj' hnodup
        refine ⟨hinv_r, hsub_step.trans hsub_r, hnod_r, fun p ↦ ?_⟩
        rw [hmem_r p]
        simp only [List.mem_cons]
        constructor
        · rintro (hp | ⟨hp1, hp2, hplt, hfa⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨hp1, Or.inr hp2, hplt, hfa⟩
        · rintro (hp | ⟨hp1, rfl | hp2, hplt, hfa⟩)
          · exact Or.inl hp
          · exact absurd (isFarApart_iff.mp hfa).1 hnot_fw
          · exact Or.inr ⟨hp1, hp2, hplt, hfa⟩
    · simp only [hlt, ↓reduceIte]
      have hdisj' : ∀ w' ∈ ws, (u, w') ∉ out := fun w' hw' ↦ hdisj w' (List.mem_cons_of_mem w hw')
      obtain ⟨hinv_r, hsub_r, hnod_r, hmem_r⟩ := ih hws_far hws_nodup hinv hdisj' hnodup
      refine ⟨hinv_r, hsub_r, hnod_r, fun p ↦ ?_⟩
      rw [hmem_r p]
      simp only [List.mem_cons]
      constructor
      · rintro (hp | ⟨hp1, hp2, hplt, hfa⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨hp1, Or.inr hp2, hplt, hfa⟩
      · rintro (hp | ⟨hp1, rfl | hp2, hplt, hfa⟩)
        · exact Or.inl hp
        · exact absurd hplt hlt
        · exact Or.inr ⟨hp1, hp2, hplt, hfa⟩

private lemma foldl_processVertex_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d) (l : List V)
    (hl_ecc : ∀ u ∈ l, d ≤ ecc G u) (hl_nodup : l.Nodup) :
    ∀ {st : FarApartTable V} {out : List (V × V)},
      LevelInvariant G d st →
      (∀ u ∈ l, ∀ p ∈ out, p.1 ≠ u) →
      out.Nodup →
      let res := l.foldl (processVertex G d) (st, out)
      LevelInvariant G d res.1 ∧
      (∀ u ∈ l, u ∈ res.1.expanded) ∧
      st.expanded ⊆ res.1.expanded ∧
      res.2.Nodup ∧
      (∀ p : V × V, p ∈ res.2 ↔
        p ∈ out ∨ (p.1 ∈ l ∧ p.1 < p.2 ∧ IsFarApart G p.1 p.2 ∧ G.dist p.1 p.2 = d)) := by
  induction l with
  | nil =>
    intro st out hinv _ hnodup
    exact ⟨hinv, by simp, Finset.Subset.refl _, hnodup, by simp⟩
  | cons u us ih =>
    intro st out hinv hdisj hnodup
    simp only [List.foldl_cons]
    have hu_ecc : d ≤ ecc G u := hl_ecc u (List.mem_cons_self ..)
    have hus_ecc : ∀ u' ∈ us, d ≤ ecc G u' := fun u' hu' ↦ hl_ecc u' (List.mem_cons_of_mem u hu')
    rw [List.nodup_cons] at hl_nodup
    obtain ⟨hu_not_us, hus_nodup⟩ := hl_nodup
    have hens := ensureFilledAt_spec hconn hd hinv u
    obtain ⟨hu_exp, hu_cell⟩ := hens.2 hu_ecc
    let st₁ := ensureFilledAt G st d u
    let cands : List V := ((st₁.cell d u).getD ∅).sort (· ≤ ·)
    have hcands_mem : ∀ w : V, w ∈ cands ↔ IsFar G u w ∧ G.dist u w = d := fun w ↦ by
      dsimp only [cands, st₁]
      rw [Finset.mem_sort, hu_cell]
      split_ifs with hne
      · simp only [Option.getD_some, mem_farVerticesAtDist]
      · simp only [Option.getD_none, Finset.notMem_empty, false_iff]
        intro h
        exact hne ⟨w, mem_farVerticesAtDist.mpr h⟩
    have hcands_far : ∀ w ∈ cands, IsFar G u w ∧ G.dist u w = d := fun w hw ↦ (hcands_mem w).mp hw
    have hcands_nodup : cands.Nodup := Finset.sort_nodup _ (· ≤ ·)
    have hdisj_u : ∀ w ∈ cands, (u, w) ∉ out := fun w _ hmem ↦
      hdisj u (List.mem_cons_self ..) (u, w) hmem rfl
    obtain ⟨hinv₁, hsub₁, hnod₁, hmem₁⟩ :=
      foldl_checkCandidate_spec hconn hd cands hcands_far hcands_nodup hens.1 hdisj_u hnodup
    let res₁ := cands.foldl (checkCandidate G d u) (st₁, out)
    have hpv_eq : processVertex G d (st, out) u = (res₁.1, res₁.2) := rfl
    rw [hpv_eq]
    have hdisj_us : ∀ u' ∈ us, ∀ p ∈ res₁.2, p.1 ≠ u' := fun u' hu' p hp hp1 ↦ by
      rw [hmem₁ p] at hp
      rcases hp with hp | ⟨hpu, -, -, -⟩
      · exact hdisj u' (List.mem_cons_of_mem u hu') p hp hp1
      · exact hu_not_us (hpu ▸ hp1 ▸ hu')
    obtain ⟨hinv₂, hexp_us, hsub₂, hnod₂, hmem₂⟩ :=
      ih hus_ecc hus_nodup hinv₁ hdisj_us hnod₁
    refine ⟨hinv₂, ?_, (expanded_subset_ensureFilledAt.trans hsub₁).trans hsub₂, hnod₂, fun p ↦ ?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hsub₂ (hsub₁ hu_exp)
      · exact hexp_us x hx
    · rw [hmem₂ p, hmem₁ p]
      simp only [List.mem_cons]
      constructor
      · rintro ((hp | ⟨hp1, hp2, hplt, hfa⟩) | ⟨hpus, hplt, hfa, hdist⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨Or.inl hp1, hp1 ▸ hplt, hp1 ▸ hfa, hp1 ▸ (hcands_mem p.2).mp hp2 |>.2⟩
        · exact Or.inr ⟨Or.inr hpus, hplt, hfa, hdist⟩
      · rintro (hp | ⟨rfl | hpus, hplt, hfa, hdist⟩)
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr ⟨rfl, (hcands_mem p.2).mpr ⟨(isFarApart_iff.mp hfa).2, hdist⟩,
            hplt, hfa⟩)
        · exact Or.inr ⟨hpus, hplt, hfa, hdist⟩

/-- **Single-level correctness of `processLevel`** (`main.tex:242-261`): starting from a table
satisfying `LevelInvariant G d st` (`1 ≤ d`), `processLevel G st d` returns `(st', pairs)` where:
1. `st'` satisfies `LevelInvariant G (d - 1) st'` (including Improvement 1 compaction of `F^d`);
2. `pairs` is duplicate-free (`Nodup`) and contains precisely the far-apart pairs `(u, w)` with
   `u < w` and `G.dist u w = d`;
3. every expanded vertex in `st'` satisfies `d ≤ ecc G x` (lazy expansion invariant). -/
theorem processLevel_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} (hd : 1 ≤ d) {st : FarApartTable V} (hinv : LevelInvariant G d st) :
    let res := processLevel G st d
    LevelInvariant G (d - 1) res.1 ∧
    (∀ x ∈ res.1.expanded, d ≤ ecc G x) ∧
    res.2.Nodup ∧
    (∀ p : V × V, p ∈ res.2 ↔ p.1 < p.2 ∧ IsFarApart G p.1 p.2 ∧ G.dist p.1 p.2 = d) := by
  classical
  let activeFinset : Finset V := Finset.univ.filter fun u ↦ (st.cell d u).isSome
  let active : List V := activeFinset.sort (· ≤ ·)
  have hmem_active : ∀ u : V, u ∈ active ↔ (st.cell d u).isSome := fun u ↦ by
    simp [active, activeFinset]
  obtain ⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩ := hinv
  have hact_ecc : ∀ u ∈ active, d ≤ ecc G u := fun u hu ↦ by
    rw [hmem_active] at hu
    by_cases hexp : u ∈ st.expanded
    · exact hexp_le u hexp
    · have hc := hle_nexp d u hd le_rfl hexp
      rw [hc] at hu
      split_ifs at hu with heq
      · omega
      · simp at hu
  have hact_of_ecc_eq : ∀ u : V, ecc G u = d → u ∈ active := fun u hecc ↦ by
    rw [hmem_active]
    by_cases hexp : u ∈ st.expanded
    · have hc := hle_exp d u hd le_rfl hexp
      have hne : (farVerticesAtDist G u d).Nonempty := hecc ▸ farVerticesAtDist_ecc_nonempty hconn u
      simp [hc, hne]
    · have hc := hle_nexp d u hd le_rfl hexp
      simp [hc, hecc]
  have hact_of_far : ∀ u w : V, IsFar G u w → G.dist u w = d → u ∈ active := fun u w hfw hdist ↦ by
    have hle : d ≤ ecc G u := hdist ▸ dist_le_ecc hconn u w
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [hmem_active]
      have hexp : u ∈ st.expanded := hgt_exp u hlt
      have hc := hle_exp d u hd le_rfl hexp
      have hne : (farVerticesAtDist G u d).Nonempty :=
        ⟨w, mem_farVerticesAtDist.mpr ⟨hfw, hdist⟩⟩
      simp [hc, hne]
    · exact hact_of_ecc_eq u heq.symm
  have hact_nodup : active.Nodup := Finset.sort_nodup _ (· ≤ ·)
  obtain ⟨hinv₁, hexp_act, _, hnod, hmem⟩ :=
    foldl_processVertex_spec hconn hd active hact_ecc hact_nodup
      ⟨hexp_le, hgt_exp, hle_exp, hle_nexp, hgt_cell⟩ (by simp) List.nodup_nil
  let mid := active.foldl (processVertex G d) (st, [])
  have hmem_pairs : ∀ p : V × V,
      p ∈ mid.2 ↔ p.1 < p.2 ∧ IsFarApart G p.1 p.2 ∧ G.dist p.1 p.2 = d := fun p ↦ by
    rw [hmem p]
    simp only [List.not_mem_nil, false_or]
    exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨hact_of_far p.1 p.2 (isFarApart_iff.mp h2).2 h3, h1, h2, h3⟩⟩
  obtain ⟨hexp_le₁, hgt_exp₁, hle_exp₁, hle_nexp₁, hgt_cell₁⟩ := hinv₁
  have hres_eq : processLevel G st d = (compactLevel mid.1 d mid.2, mid.2) := by
    unfold processLevel
    rfl
  rw [hres_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hexp_le₁, hnod, hmem_pairs⟩
  · intro x hx
    exact (Nat.sub_le d 1).trans (hexp_le₁ x hx)
  · intro x hx
    by_cases heq : ecc G x = d
    · exact hexp_act x (hact_of_ecc_eq x heq)
    · exact hgt_exp₁ x (by omega)
  · intro k x hk1 hkd hx
    have hne : k ≠ d := by omega
    have hkd' : k ≤ d := by omega
    simp only [compactLevel, hne, ↓reduceIte]
    exact hle_exp₁ k x hk1 hkd' hx
  · intro k x hk1 hkd hx
    have hne : k ≠ d := by omega
    have hkd' : k ≤ d := by omega
    simp only [compactLevel, hne, ↓reduceIte]
    exact hle_nexp₁ k x hk1 hkd' hx
  · intro k x hk
    by_cases hkd : k = d
    · subst hkd
      simp only [compactLevel, ↓reduceIte]
      have hset_eq :
          ∀ [DecidablePred fun w : V ↦ (x, w) ∈ mid.2 ∨ (w, x) ∈ mid.2],
            (Finset.univ.filter fun w ↦ (x, w) ∈ mid.2 ∨ (w, x) ∈ mid.2) =
              farApartAtDist G x k := fun {_} ↦ by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_farApartAtDist, hmem_pairs]
        constructor
        · rintro (⟨_, hfa, hdist⟩ | ⟨_, hfa, hdist⟩)
          · exact ⟨hfa, hdist⟩
          · exact ⟨hfa.symm, by rw [SimpleGraph.dist_comm]; exact hdist⟩
        · rintro ⟨hfa, hdist⟩
          have hne_xw : x ≠ w := by
            rintro rfl
            rw [SimpleGraph.dist_self] at hdist
            omega
          rcases lt_or_gt_of_ne hne_xw with hlt | hgt
          · exact Or.inl ⟨hlt, hfa, hdist⟩
          · exact Or.inr ⟨hgt, hfa.symm, by rw [SimpleGraph.dist_comm]; exact hdist⟩
      simp only [hset_eq]
    · have hgt : d < k := by omega
      simp only [compactLevel, hkd, ↓reduceIte]
      exact hgt_cell₁ k x hgt

/-- Auxiliary descending loop running `processLevel` from distance `d` down to `d_min`
(executing `steps` levels: `d, d - 1, ..., d - steps + 1`). -/
noncomputable def iterateLevels [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    ℕ → ℕ → FarApartTable V → FarApartTable V × List (V × V)
  | 0, _, st => (st, [])
  | steps + 1, d, st =>
    let (st₁, ps₁) := processLevel G st d
    let (st₂, ps₂) := iterateLevels G steps (d - 1) st₁
    (st₂, ps₁ ++ ps₂)

/-- Enumerate all far-apart pairs `(u, v)` (`u < v`) of distance at least `max 1 d_min` in
non-increasing order of distance, initializing `F` via `initTable G` and processing levels
`G.diam` down to `max 1 d_min` (`main.tex:228-266`). -/
noncomputable def enumerateFarApartDownTo [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (d_min : ℕ) : FarApartTable V × List (V × V) :=
  let low := max 1 d_min
  if G.diam < low then
    (initTable G, [])
  else
    iterateLevels G (G.diam + 1 - low) G.diam (initTable G)

/-- Full far-apart pair iterator enumerating all far-apart pairs `(u, v)` with `u < v` in
non-increasing order of distance (`main.tex:242-254`). -/
noncomputable def enumerateFarApartPairs [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    List (V × V) :=
  (enumerateFarApartDownTo G 1).2

private lemma isChain_append_of_le {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hmid : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b) : (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b bs =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨hmid a (List.mem_cons_self ..) b (List.mem_cons_self ..), h₂⟩
    | cons a' t' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at h₁
      refine ⟨h₁.1, ih h₁.2 fun x hx y hy ↦ hmid x (List.mem_cons_of_mem a hx) y hy⟩

private lemma isChain_of_const_dist {G : SimpleGraph V} {d : ℕ} {l : List (V × V)}
    (hl : ∀ p ∈ l, G.dist p.1 p.2 = d) :
    l.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      rw [List.isChain_cons_cons]
      have ha := hl a (List.mem_cons_self ..)
      have hb := hl b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      exact ⟨by omega, ih fun p hp ↦ hl p (List.mem_cons_of_mem a hp)⟩

private lemma iterateLevels_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∀ (steps d : ℕ), steps ≤ d → ∀ {st : FarApartTable V},
      LevelInvariant G d st →
      (∀ x ∈ st.expanded, d + 1 ≤ ecc G x) →
      let res := iterateLevels G steps d st
      LevelInvariant G (d - steps) res.1 ∧
      (∀ x ∈ res.1.expanded, d + 1 - steps ≤ ecc G x) ∧
      res.2.Nodup ∧
      res.2.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) ∧
      (∀ p : V × V, p ∈ res.2 ↔
        p.1 < p.2 ∧ IsFarApart G p.1 p.2 ∧ d + 1 - steps ≤ G.dist p.1 p.2 ∧
          G.dist p.1 p.2 ≤ d) := by
  intro steps
  induction steps with
  | zero =>
    intro d _ st hinv hpre
    refine ⟨by simpa [iterateLevels] using hinv, ?_, List.nodup_nil, List.isChain_nil, fun p ↦ ?_⟩
    · intro x hx
      simpa [iterateLevels] using hpre x hx
    · simp only [iterateLevels, List.not_mem_nil, false_iff]
      rintro ⟨_, _, h1, h2⟩
      omega
  | succ s ih =>
    intro d hstep st hinv _
    have hd1 : 1 ≤ d := by omega
    obtain ⟨hinv₁, hexp₁, hnod₁, hmem₁⟩ := processLevel_spec hconn hd1 hinv
    have hpre₁ : ∀ x ∈ (processLevel G st d).1.expanded, (d - 1) + 1 ≤ ecc G x := fun x hx ↦ by
      have := hexp₁ x hx
      omega
    obtain ⟨hinv₂, hexp₂, hnod₂, hchain₂, hmem₂⟩ := ih (d - 1) (by omega) hinv₁ hpre₁
    set res₁ := processLevel G st d
    set res₂ := iterateLevels G s (d - 1) res₁.1
    have hres : iterateLevels G (s + 1) d st = (res₂.1, res₁.2 ++ res₂.2) := rfl
    rw [hres]
    have hsub_eq : d - 1 - s = d - (s + 1) := by omega
    refine ⟨hsub_eq ▸ hinv₂, ?_, ?_, ?_, fun p ↦ ?_⟩
    · intro x hx
      have := hexp₂ x hx
      omega
    · rw [List.nodup_append]
      refine ⟨hnod₁, hnod₂, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have hda := ((hmem₁ a).mp ha).2.2
      have hdb := ((hmem₂ a).mp hb).2.2.2
      omega
    · refine isChain_append_of_le (isChain_of_const_dist fun p hp ↦ ((hmem₁ p).mp hp).2.2)
        hchain₂ fun a ha b hb ↦ ?_
      have hda := ((hmem₁ a).mp ha).2.2
      have hdb := ((hmem₂ b).mp hb).2.2.2
      omega
    · rw [List.mem_append, hmem₁ p, hmem₂ p]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
        · exact ⟨h1, h2, by omega, by omega⟩
        · exact ⟨h1, h2, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases heq : G.dist p.1 p.2 = d
        · exact Or.inl ⟨h1, h2, heq⟩
        · exact Or.inr ⟨h1, h2, by omega, by omega⟩

/-- **Main Iterator Theorem (thresholded)** (`sec:iterator`, `main.tex:222-266`):
running `enumerateFarApartDownTo G d_min` (for `1 ≤ d_min`):
1. produces a duplicate-free list (`Nodup`) sorted in non-increasing order of distance;
2. yields precisely all far-apart pairs `(u, v)` with `u < v` and `d_min ≤ G.dist u v`;
3. never expands any vertex with `ecc G x < d_min` (lazy eccentricity invariant). -/
theorem enumerateFarApartDownTo_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) {d_min : ℕ} (hd : 1 ≤ d_min) :
    let res := enumerateFarApartDownTo G d_min
    res.2.Nodup ∧
    res.2.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) ∧
    (∀ p : V × V, p ∈ res.2 ↔ p.1 < p.2 ∧ IsFarApart G p.1 p.2 ∧ d_min ≤ G.dist p.1 p.2) ∧
    (∀ x ∈ res.1.expanded, d_min ≤ ecc G x) := by
  have hlow : max 1 d_min = d_min := max_eq_right hd
  unfold enumerateFarApartDownTo
  rw [hlow]
  dsimp only
  split_ifs with hlt
  · refine ⟨List.nodup_nil, List.isChain_nil, fun p ↦ ?_,
      fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨_, _, hdist⟩
    have hdiam := dist_le_diam_of_connected hconn p.1 p.2
    omega
  · push Not at hlt
    have hspec := iterateLevels_spec hconn (G.diam + 1 - d_min) G.diam (by omega)
      (levelInvariant_initTable hconn) (fun x hx ↦ absurd hx (Finset.notMem_empty x))
    refine ⟨hspec.2.2.1, hspec.2.2.2.1, fun p ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hspec.2.2.2.2 p]
      have hdiam := dist_le_diam_of_connected hconn p.1 p.2
      constructor
      · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega, hdiam⟩
    · have := hspec.2.1 x hx
      omega

/-- **Full Far-Apart Pair Iterator Correctness** (`sec:iterator`, `main.tex:242-254`):
`enumerateFarApartPairs G` enumerates every far-apart pair `(u, v)` with `u < v` exactly once,
in non-increasing order of distance. -/
theorem enumerateFarApartPairs_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (enumerateFarApartPairs G).Nodup ∧
    (enumerateFarApartPairs G).IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) ∧
    (∀ p : V × V, p ∈ enumerateFarApartPairs G ↔ p.1 < p.2 ∧ IsFarApart G p.1 p.2) := by
  have hspec := enumerateFarApartDownTo_spec hconn (d_min := 1) le_rfl
  refine ⟨hspec.1, hspec.2.1, fun p ↦ ?_⟩
  rw [enumerateFarApartPairs, hspec.2.2.1 p]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, hconn.pos_dist_of_ne (ne_of_lt h1)⟩

/-- The `mates(F, v, d')` accessor from Section 4.4 (`main.tex:395-405`): given table `st` at the
start of processing distance `d` (so levels `d' > d` are already compacted by Improvement 1) and
the current-level map `T` storing mates from pairs already reported at distance `d`, return `T v`
when `d' = d` and `F_v^{d'}` when `d' > d`. -/
def matesAt (st : FarApartTable V) (T : V → Finset V) (d : ℕ) (v : V) (d' : ℕ) : Finset V :=
  if d' = d then T v else (st.cell d' v).getD ∅

/-- **Correctness of `mates(F, v, d')`** (`main.tex:395-405`): under `LevelInvariant G d st`,
if `T` records all pairs yielded so far at distance `d`, then:
* for every `d' > d`, `w ∈ matesAt st T d v d'` iff `(v, w)` is a far-apart pair at distance `d'`;
* for `d' = d`, `w ∈ matesAt st T d v d` iff `w ∈ T v`;
* taking the union over `d' ∈ [d, G.diam]` yields precisely the mates of `v` from all far-apart
  pairs of distance `> d` plus all pairs in `T`. -/
theorem matesAt_spec [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ}
    {st : FarApartTable V} (hinv : LevelInvariant G d st) (T : V → Finset V)
    (hT : ∀ v w : V, w ∈ T v → IsFarApart G v w ∧ G.dist v w = d) (v : V) :
    (∀ d' : ℕ, d < d' → ∀ w : V,
      w ∈ matesAt st T d v d' ↔ IsFarApart G v w ∧ G.dist v w = d') ∧
    (∀ w : V, w ∈ matesAt st T d v d ↔ w ∈ T v) ∧
    (∀ w : V, (∃ d' ∈ Finset.Icc d G.diam, w ∈ matesAt st T d v d') ↔
      (IsFarApart G v w ∧ d < G.dist v w) ∨ w ∈ T v) := by
  have hgt : ∀ d' : ℕ, d < d' → ∀ w : V,
      w ∈ matesAt st T d v d' ↔ IsFarApart G v w ∧ G.dist v w = d' := by
    intro d' hd' w
    have hne : d' ≠ d := by omega
    simp only [matesAt, hne, ↓reduceIte]
    rw [hinv.2.2.2.2 d' v hd']
    split_ifs with hnonempty
    · simp only [Option.getD_some, mem_farApartAtDist]
    · simp only [Option.getD_none, Finset.notMem_empty, false_iff]
      rintro ⟨hfa, hdist⟩
      exact hnonempty ⟨w, mem_farApartAtDist.mpr ⟨hfa, hdist⟩⟩
  refine ⟨hgt, fun w ↦ by simp [matesAt], fun w ↦ ?_⟩
  constructor
  · rintro ⟨d', hd', hw⟩
    rw [Finset.mem_Icc] at hd'
    by_cases heq : d' = d
    · subst heq
      exact Or.inr (by simpa [matesAt] using hw)
    · have hlt : d < d' := by omega
      obtain ⟨hfa, hdist⟩ := (hgt d' hlt w).mp hw
      exact Or.inl ⟨hfa, hdist ▸ hlt⟩
  · rintro (⟨hfa, hdist⟩ | hwT)
    · exact ⟨G.dist v w, Finset.mem_Icc.mpr ⟨by omega, dist_le_diam_of_connected hconn v w⟩,
        (hgt (G.dist v w) hdist w).mpr ⟨hfa, rfl⟩⟩
    · have hle : d ≤ G.diam := by
        have := (hT v w hwT).2
        have hdiam := dist_le_diam_of_connected hconn v w
        omega
      exact ⟨d, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩, by simpa [matesAt] using hwT⟩

/-- **Iterator Query Work Bound** (`main.tex:268`): for every vertex `u`, the sets
`F_u^d` (`1 ≤ d ≤ ecc G u`) are pairwise disjoint subsets of `F_u`, so
`∑_{d=1}^{ecc(u)} |F_u^d| ≤ |F_u| ≤ |V|`. -/
theorem sum_card_farVerticesAtDist_le [Fintype V] {G : SimpleGraph V} (u : V) :
    ∑ d ∈ Finset.Icc 1 (ecc G u), (farVerticesAtDist G u d).card ≤ (farVertices G u).card ∧
      (farVertices G u).card ≤ Fintype.card V := by
  classical
  constructor
  · rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_biUnion] at hw
      obtain ⟨d, _, hwd⟩ := hw
      exact mem_farVertices.mpr (mem_farVerticesAtDist.mp hwd).1
    · intro d₁ _ d₂ _ hne
      change Disjoint (farVerticesAtDist G u d₁) (farVerticesAtDist G u d₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((mem_farVerticesAtDist.mp hw₁).2.symm.trans (mem_farVerticesAtDist.mp hw₂).2)
  · exact Finset.card_le_univ (farVertices G u)

end IteratorModel

end Papers.arxiv_2104_12523
