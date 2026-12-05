module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Feng, Xuanlong Ma, Huiling Xu,
   "Completeness-resolvable graphs", arXiv:2101.02838, https://arxiv.org/abs/2101.02838, DOI:
   https://doi.org/10.1007/s00373-021-02447-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Completeness-Resolving Sets, Metric Bases, and Metric Dimension Bounds

Foundational definitions and structural characterizations for completeness-resolving sets,
metric bases, and perfectness-resolvable graphs, together with direct proofs of the
Chartrand–Eroh–Johnson–Oellermann metric dimension theorems (`card_le_metricDim_add_diam_pow`,
`metricDim_pathGraph`, `metricDim_eq_one_iff_iso_pathGraph`, and
`metricDim_eq_card_sub_one_iff_eq_top`).

## Main declarations

* `distRadius`, `distRadius_def`, `distRadius_le_iff`, `dist_le_distRadius`,
  `pos_distRadius`, `distRadius_le_diam`, `exists_mem_dist_eq_distRadius`, `iso_distRadius_eq`.
* `distVector`, `distVector_def`, `distVector_apply`, `distCodeVec`, `distCodeVec_apply_val`.
* `IsCompletenessResolvingSet`, `isCompletenessResolvingSet_def`,
  `connected_isCompletenessResolvingSet_iff`, `IsKMCompletenessResolvingSet`,
  `isKMCompletenessResolvingSet_def`, `IsCompletenessResolvable`, `isCompletenessResolvable_def`,
  `IsKMCompletenessResolvable`, `isKMCompletenessResolvable_def`, `IsMetricBasis`,
  `isMetricBasis_def`, `IsPerfectMetricBasis`, `isPerfectMetricBasis_def`,
  `IsPerfectnessResolvable`, `isPerfectnessResolvable_def`.
* `IsCompletenessResolvingSet.connected`, `IsCompletenessResolvingSet.nonempty`,
  `IsCompletenessResolvingSet.ne_univ`, `IsCompletenessResolvingSet.nontrivial`,
  `IsCompletenessResolvingSet.isMetricGenerator`,
  `IsKMCompletenessResolvingSet.card_compl`, `IsKMCompletenessResolvingSet.card_verts`,
  `IsKMCompletenessResolvingSet.pos_k`, `IsKMCompletenessResolvingSet.pos_m`,
  `IsKMCompletenessResolvingSet.existsUnique_dist`, `isCompletenessResolvingSet_iff_exists_km`,
  `isCompletenessResolvable_iff_exists_km`, `iso_isCompletenessResolvingSet_iff`,
  `iso_isKMCompletenessResolvingSet_iff`, `iso_isCompletenessResolvable_iff`,
  `iso_isKMCompletenessResolvable_iff`, `iso_isMetricBasis_iff`,
  `iso_isPerfectMetricBasis_iff`, `iso_isPerfectnessResolvable_iff`,
  `IsPerfectnessResolvable.isCompletenessResolvable`.
* `card_le_metricDim_add_diam_pow`, `isMetricGenerator_pathGraph_zero`,
  `metricDim_pathGraph`, `metricDim_eq_one_iff_iso_pathGraph`,
  `exists_isMetricGenerator_card_le_sub_two_of_isUniversal_ne_top`,
  `metricDim_eq_card_sub_one_iff_eq_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.02838`):

* Section 1 (`\begin{abstract}` and Introduction): `distRadius`, `distVector`, `distCodeVec`,
  `IsCompletenessResolvingSet`, `IsCompletenessResolvable`.
* Section 3 (opening paragraph and `\label{k=1}`, `\label{m=1}`):
  `IsKMCompletenessResolvingSet`, `IsKMCompletenessResolvable`,
  `metricDim_eq_one_iff_iso_pathGraph`.
* Section 5 (metric bases, perfectness-resolvable graphs, and the diameter/dimension bound):
  `IsMetricBasis`, `IsPerfectMetricBasis`, `IsPerfectnessResolvable`,
  `IsPerfectnessResolvable.isCompletenessResolvable`,
  `card_le_metricDim_add_diam_pow`, `metricDim_eq_card_sub_one_iff_eq_top`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02838

open SimpleGraph

/-! ### Distance radius and distance code vectors -/

section DistRadius

variable {V W : Type*}

/-- The maximum shortest-path distance `m(W)` from vertices in `W` to vertices outside `W`
(equal to `0` when `W = ∅` or `W = Finset.univ`). -/
noncomputable def distRadius [Fintype V] (G : SimpleGraph V) (W : Finset V) : ℕ := by
  classical exact (W ×ˢ (Finset.univ \ W)).sup fun p ↦ G.dist p.1 p.2

/-- Explicit `Finset.sup` expansion of `distRadius`. -/
theorem distRadius_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V) :
    distRadius G W = (W ×ˢ (Finset.univ \ W)).sup fun p ↦ G.dist p.1 p.2 := by
  classical
  refine Finset.sup_congr ?_ fun _ _ ↦ rfl
  ext ⟨a, b⟩
  simp

/-- Upper bound characterizing `distRadius G W ≤ m` in terms of `w ∈ W` and `u ∉ W`. -/
theorem distRadius_le_iff [Fintype V] {G : SimpleGraph V} {W : Finset V} {m : ℕ} :
    distRadius G W ≤ m ↔ ∀ w ∈ W, ∀ u ∉ W, G.dist w u ≤ m := by
  classical
  rw [distRadius_def, Finset.sup_le_iff]
  simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun h w hw u hu ↦ h (w, u) ⟨hw, hu⟩, fun h p ⟨hp1, hp2⟩ ↦ h p.1 hp1 p.2 hp2⟩

/-- Every vertex pair `(w, u)` with `w ∈ W` and `u ∉ W` satisfies
`G.dist w u ≤ distRadius G W`. -/
theorem dist_le_distRadius [Fintype V] {G : SimpleGraph V} {W : Finset V}
    {w u : V} (hw : w ∈ W) (hu : u ∉ W) : G.dist w u ≤ distRadius G W :=
  distRadius_le_iff.mp le_rfl w hw u hu

/-- On a connected graph, any nonempty proper subset `W` has positive `distRadius`. -/
theorem pos_distRadius [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {W : Finset V} (hW : W.Nonempty) (hWne : W ≠ Finset.univ) : 0 < distRadius G W := by
  obtain ⟨w, hw⟩ := hW
  have hnot : ∃ u : V, u ∉ W := by
    by_contra! hall
    exact hWne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨u, hu⟩ := hnot
  have hne : w ≠ u := fun h ↦ hu (h ▸ hw)
  exact lt_of_lt_of_le (hconn.pos_dist_of_ne hne) (dist_le_distRadius hw hu)

/-- On a connected finite graph, `distRadius G W` is bounded above by the graph diameter
`G.diam`. -/
theorem distRadius_le_diam [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (W : Finset V) : distRadius G W ≤ G.diam := by
  refine distRadius_le_iff.mpr fun w _ u _ ↦ ?_
  have : Nonempty V := ⟨w⟩
  exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

/-- Any nonempty proper subset `W` attains `G.dist w u = distRadius G W` for some `w ∈ W` and
`u ∉ W`. -/
theorem exists_mem_dist_eq_distRadius [Fintype V] (G : SimpleGraph V)
    {W : Finset V} (hW : W.Nonempty) (hWne : W ≠ Finset.univ) :
    ∃ w ∈ W, ∃ u ∉ W, G.dist w u = distRadius G W := by
  classical
  have hcompl : (Finset.univ \ W).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hWne (Finset.Subset.antisymm (Finset.subset_univ W) hempty)
  obtain ⟨⟨w, u⟩, hmem, hsup⟩ :=
    Finset.exists_mem_eq_sup (W ×ˢ (Finset.univ \ W)) (hW.product hcompl)
      fun p : V × V ↦ G.dist p.1 p.2
  rw [Finset.mem_product, Finset.mem_sdiff] at hmem
  exact ⟨w, hmem.1, u, hmem.2.2, hsup.symm.trans (distRadius_def G W).symm⟩

/-- Graph isomorphisms preserve `distRadius` under `Finset.map`. -/
@[simp]
theorem iso_distRadius_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) :
    distRadius H (S.map f.toEquiv.toEmbedding) = distRadius G S := by
  refine le_antisymm ?_ ?_
  · refine distRadius_le_iff.mpr fun w' hw' u' hu' ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
    have hu : f.symm u' ∉ S :=
      fun h ↦ hu' (Finset.mem_map.mpr ⟨f.symm u', h, f.apply_symm_apply u'⟩)
    calc
      H.dist (f w) u' = H.dist (f w) (f (f.symm u')) := by rw [f.apply_symm_apply]
      _ = G.dist w (f.symm u') := f.dist_eq w (f.symm u')
      _ ≤ distRadius G S := dist_le_distRadius hw hu
  · refine distRadius_le_iff.mpr fun w hw u hu ↦ ?_
    have hw' : f w ∈ S.map f.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨w, hw, rfl⟩
    have hu' : f u ∉ S.map f.toEquiv.toEmbedding := by
      intro hmem
      obtain ⟨v, hv, hfv⟩ := Finset.mem_map.mp hmem
      exact hu (f.injective hfv ▸ hv)
    calc
      G.dist w u = H.dist (f w) (f u) := (f.dist_eq w u).symm
      _ ≤ distRadius H (S.map f.toEquiv.toEmbedding) := dist_le_distRadius hw' hu'

end DistRadius

section DistVectors

variable {V : Type*}

/-- The raw `ℕ`-valued distance vector `(G.dist w u)_{w ∈ W}` of a vertex `u ∉ W`. -/
noncomputable def distVector (G : SimpleGraph V) (W : Finset V)
    (u : {u : V // u ∉ W}) (w : W) : ℕ :=
  G.dist w.1 u.1

/-- Definitional expansion of `distVector`. -/
theorem distVector_def (G : SimpleGraph V) (W : Finset V) :
    distVector G W = fun u w ↦ G.dist w.1 u.1 := rfl

/-- Evaluation of `distVector` at `u` and `w`. -/
@[simp, grind =]
theorem distVector_apply (G : SimpleGraph V) (W : Finset V)
    (u : {u : V // u ∉ W}) (w : W) :
    distVector G W u w = G.dist w.1 u.1 := rfl

/-- On a connected finite graph, the bounded distance code vector
`Ψ_W(u) : W → [1, m(W)]` sending `u ∉ W` to `(G.dist w u)_{w ∈ W}`. -/
noncomputable def distCodeVec [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (W : Finset V) (u : {u : V // u ∉ W}) (w : W) : Set.Icc 1 (distRadius G W) :=
  ⟨G.dist w.1 u.1,
    Nat.succ_le_of_lt (hconn.pos_dist_of_ne (fun h ↦ u.2 (h ▸ w.2))),
    dist_le_distRadius w.2 u.2⟩

/-- Evaluation of the underlying distance value of `distCodeVec`. -/
@[simp, grind =]
theorem distCodeVec_apply_val [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (W : Finset V) (u : {u : V // u ∉ W}) (w : W) :
    (distCodeVec G hconn W u w).1 = G.dist w.1 u.1 := rfl

end DistVectors

/-! ### Completeness-resolving sets, metric bases, and perfectness-resolvable graphs -/

section CompletenessResolving

variable {V W : Type*}

/-- A subset `W` of vertices of `G` is a *completeness-resolving set* if `G` is connected,
`W` is a nonempty proper subset of `V`, and `distCodeVec G hconn W` is a bijection. -/
def IsCompletenessResolvingSet [Fintype V] (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ hconn : G.Connected, W.Nonempty ∧ W ≠ Finset.univ ∧
    Function.Bijective (distCodeVec G hconn W)

/-- Definitional expansion of `IsCompletenessResolvingSet`. -/
theorem isCompletenessResolvingSet_def [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    IsCompletenessResolvingSet G W ↔
      ∃ hconn : G.Connected, W.Nonempty ∧ W ≠ Finset.univ ∧
        Function.Bijective (distCodeVec G hconn W) := Iff.rfl

/-- On a connected graph, `IsCompletenessResolvingSet` reduces directly to nonemptiness,
properness, and bijectivity of `distCodeVec G hconn W`. -/
theorem connected_isCompletenessResolvingSet_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {W : Finset V} :
    IsCompletenessResolvingSet G W ↔
      W.Nonempty ∧ W ≠ Finset.univ ∧ Function.Bijective (distCodeVec G hconn W) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hconn, h⟩⟩

/-- Any graph admitting a completeness-resolving set is connected. -/
theorem IsCompletenessResolvingSet.connected [Fintype V] {G : SimpleGraph V} {W : Finset V}
    (hW : IsCompletenessResolvingSet G W) : G.Connected :=
  hW.1

/-- Any completeness-resolving set is nonempty. -/
theorem IsCompletenessResolvingSet.nonempty [Fintype V] {G : SimpleGraph V} {W : Finset V}
    (hW : IsCompletenessResolvingSet G W) : W.Nonempty :=
  hW.2.1

/-- Any completeness-resolving set is a proper subset of `Finset.univ`. -/
theorem IsCompletenessResolvingSet.ne_univ [Fintype V] {G : SimpleGraph V} {W : Finset V}
    (hW : IsCompletenessResolvingSet G W) : W ≠ Finset.univ :=
  hW.2.2.1

/-- Any vertex type admitting a completeness-resolving set is nontrivial. -/
theorem IsCompletenessResolvingSet.nontrivial [Fintype V] {G : SimpleGraph V} {W : Finset V}
    (hW : IsCompletenessResolvingSet G W) : Nontrivial V := by
  obtain ⟨w, hw⟩ := hW.nonempty
  have hnot : ∃ u : V, u ∉ W := by
    by_contra! hall
    exact hW.ne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨u, hu⟩ := hnot
  exact ⟨⟨w, u, fun h ↦ hu (h ▸ hw)⟩⟩

/-- Every completeness-resolving set is a metric generator (resolving set) of `G`. -/
theorem IsCompletenessResolvingSet.isMetricGenerator [Fintype V] {G : SimpleGraph V}
    {W : Finset V} (hW : IsCompletenessResolvingSet G W) :
    G.IsMetricGenerator (W : Set V) := by
  obtain ⟨hconn, _, _, hbij⟩ := hW
  rw [hconn.isMetricGenerator_iff_dist]
  intro x y hxy
  by_cases hx : x ∈ W
  · exact ⟨x, hx, by simp [(hconn.pos_dist_of_ne hxy).ne]⟩
  · by_cases hy : y ∈ W
    · exact ⟨y, hy, by simp [(hconn.pos_dist_of_ne hxy.symm).ne']⟩
    · have hne : (⟨x, hx⟩ : {u : V // u ∉ W}) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hvec := hbij.injective.ne hne
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hvec
      exact ⟨w.1, w.2, fun hdist ↦ hw (Subtype.ext hdist)⟩

/-- A subset `W` is a *`(k, m)`-completeness-resolving set* (`(k, m)`-CRS) if it is a
completeness-resolving set with `W.card = k` and `distRadius G W = m`. -/
def IsKMCompletenessResolvingSet [Fintype V] (G : SimpleGraph V) (k m : ℕ)
    (W : Finset V) : Prop :=
  IsCompletenessResolvingSet G W ∧ W.card = k ∧ distRadius G W = m

/-- Definitional expansion of `IsKMCompletenessResolvingSet`. -/
theorem isKMCompletenessResolvingSet_def [Fintype V] (G : SimpleGraph V) (k m : ℕ)
    (W : Finset V) :
    IsKMCompletenessResolvingSet G k m W ↔
      IsCompletenessResolvingSet G W ∧ W.card = k ∧ distRadius G W = m := Iff.rfl

/-- A graph is *completeness-resolvable* if it admits a completeness-resolving set. -/
def IsCompletenessResolvable [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ W : Finset V, IsCompletenessResolvingSet G W

/-- Definitional expansion of `IsCompletenessResolvable`. -/
theorem isCompletenessResolvable_def [Fintype V] (G : SimpleGraph V) :
    IsCompletenessResolvable G ↔ ∃ W : Finset V, IsCompletenessResolvingSet G W := Iff.rfl

/-- A graph is *`(k, m)`-completeness-resolvable* (`(k, m)`-CRG) if it admits a
`(k, m)`-completeness-resolving set. -/
def IsKMCompletenessResolvable [Fintype V] (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ W : Finset V, IsKMCompletenessResolvingSet G k m W

/-- Definitional expansion of `IsKMCompletenessResolvable`. -/
theorem isKMCompletenessResolvable_def [Fintype V] (G : SimpleGraph V) (k m : ℕ) :
    IsKMCompletenessResolvable G k m ↔ ∃ W : Finset V, IsKMCompletenessResolvingSet G k m W :=
  Iff.rfl

/-- A finite vertex subset `W` is a *metric basis* of `G` if `W` is a metric generator of
cardinality `G.metricDim`. -/
def IsMetricBasis (G : SimpleGraph V) (W : Finset V) : Prop :=
  G.IsMetricGenerator (W : Set V) ∧ W.card = G.metricDim

/-- Definitional expansion of `IsMetricBasis`. -/
theorem isMetricBasis_def (G : SimpleGraph V) (W : Finset V) :
    IsMetricBasis G W ↔ G.IsMetricGenerator (W : Set V) ∧ W.card = G.metricDim := Iff.rfl

/-- A finite vertex subset `W` is a *perfect metric basis* of `G` if `W` is both a metric
basis and a completeness-resolving set. -/
def IsPerfectMetricBasis [Fintype V] (G : SimpleGraph V) (W : Finset V) : Prop :=
  IsMetricBasis G W ∧ IsCompletenessResolvingSet G W

/-- Definitional expansion of `IsPerfectMetricBasis`. -/
theorem isPerfectMetricBasis_def [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    IsPerfectMetricBasis G W ↔ IsMetricBasis G W ∧ IsCompletenessResolvingSet G W := Iff.rfl

/-- A graph is *perfectness-resolvable* if it admits a perfect metric basis. -/
def IsPerfectnessResolvable [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ W : Finset V, IsPerfectMetricBasis G W

/-- Definitional expansion of `IsPerfectnessResolvable`. -/
theorem isPerfectnessResolvable_def [Fintype V] (G : SimpleGraph V) :
    IsPerfectnessResolvable G ↔ ∃ W : Finset V, IsPerfectMetricBasis G W := Iff.rfl

private lemma card_setIcc_one (m : ℕ) : Fintype.card (Set.Icc (1 : ℕ) m) = m := by
  have hmem : ∀ x : ℕ, x ∈ Finset.Icc 1 m ↔ x ∈ Set.Icc (1 : ℕ) m := fun x ↦ by
    simp
  rw [Fintype.card_of_subtype (Finset.Icc 1 m) hmem, Nat.card_Icc]
  omega

/-- For any `(k, m)`-CRS `W`, the complement `Finset.univ \ W` has cardinality `m ^ k`. -/
theorem IsKMCompletenessResolvingSet.card_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k m : ℕ} {W : Finset V}
    (hW : IsKMCompletenessResolvingSet G k m W) :
    (Finset.univ \ W).card = m ^ k := by
  obtain ⟨⟨hconn, _, _, hbij⟩, rfl, rfl⟩ := hW
  have hmem : ∀ u : V, u ∈ Finset.univ \ W ↔ u ∈ {u : V | u ∉ W} := fun u ↦ by simp
  rw [← Fintype.card_of_subtype (Finset.univ \ W) hmem]
  calc
    Fintype.card {u : V // u ∉ W}
      = Fintype.card (W → Set.Icc 1 (distRadius G W)) := Fintype.card_of_bijective hbij
    _ = Fintype.card (Set.Icc 1 (distRadius G W)) ^ Fintype.card W := Fintype.card_fun
    _ = (distRadius G W) ^ W.card := by rw [card_setIcc_one, Fintype.card_coe]

/-- For any `(k, m)`-CRS `W`, the graph order equals `k + m ^ k`. -/
theorem IsKMCompletenessResolvingSet.card_verts [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    {W : Finset V} (hW : IsKMCompletenessResolvingSet G k m W) :
    Fintype.card V = k + m ^ k := by
  classical
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  rw [Finset.card_univ, hW.card_compl, hW.2.1, add_comm] at hsplit
  exact hsplit.symm

/-- Any `(k, m)`-CRS satisfies `0 < k`. -/
theorem IsKMCompletenessResolvingSet.pos_k [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    {W : Finset V} (hW : IsKMCompletenessResolvingSet G k m W) : 0 < k :=
  hW.2.1 ▸ Finset.card_pos.mpr hW.1.nonempty

/-- Any `(k, m)`-CRS satisfies `0 < m`. -/
theorem IsKMCompletenessResolvingSet.pos_m [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    {W : Finset V} (hW : IsKMCompletenessResolvingSet G k m W) : 0 < m :=
  hW.2.2 ▸ pos_distRadius hW.1.connected hW.1.nonempty hW.1.ne_univ

/-- For any `(k, m)`-CRS `W` and any code vector `x : W → Set.Icc 1 m`, there exists a unique
vertex `u ∉ W` realizing `G.dist w.1 u = (x w).1` for all `w : W`. -/
theorem IsKMCompletenessResolvingSet.existsUnique_dist [Fintype V] {G : SimpleGraph V}
    {k m : ℕ} {W : Finset V} (hW : IsKMCompletenessResolvingSet G k m W)
    (x : W → Set.Icc 1 m) :
    ∃! u : V, u ∉ W ∧ ∀ w : W, G.dist w.1 u = (x w).1 := by
  obtain ⟨⟨hconn, _, _, hbij⟩, _, hm⟩ := hW
  let x' : W → Set.Icc 1 (distRadius G W) := fun w ↦ ⟨(x w).1, hm ▸ (x w).2⟩
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique x'
  refine ⟨u.1, ⟨u.2, fun w ↦ ?_⟩, ?_⟩
  · have hw := congrFun hu w
    exact (congrArg Subtype.val hw : (distCodeVec G hconn W u w).1 = (x' w).1)
  · rintro v ⟨hv, hvdist⟩
    have hv' : distCodeVec G hconn W ⟨v, hv⟩ = x' := by
      ext w
      exact hvdist w
    exact congrArg Subtype.val (huniq ⟨v, hv⟩ hv')

/-- A subset `W` is a completeness-resolving set iff it is a `(k, m)`-CRS for some `k, m`. -/
theorem isCompletenessResolvingSet_iff_exists_km [Fintype V] {G : SimpleGraph V}
    {W : Finset V} :
    IsCompletenessResolvingSet G W ↔ ∃ k m : ℕ, IsKMCompletenessResolvingSet G k m W :=
  ⟨fun h ↦ ⟨W.card, distRadius G W, h, rfl, rfl⟩, fun ⟨_, _, h⟩ ↦ h.1⟩

/-- A graph is completeness-resolvable iff it is `(k, m)`-completeness-resolvable for some
`k, m`. -/
theorem isCompletenessResolvable_iff_exists_km [Fintype V] {G : SimpleGraph V} :
    IsCompletenessResolvable G ↔ ∃ k m : ℕ, IsKMCompletenessResolvable G k m :=
  ⟨fun ⟨W, hW⟩ ↦ ⟨W.card, distRadius G W, W, hW, rfl, rfl⟩, fun ⟨_, _, W, hW⟩ ↦ ⟨W, hW.1⟩⟩

private lemma isCompletenessResolvingSet_map_of [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {S : Finset V}
    (hS : IsCompletenessResolvingSet G S) :
    IsCompletenessResolvingSet H (S.map f.toEquiv.toEmbedding) := by
  obtain ⟨hconnG, hne, hne_univ, hbij⟩ := hS
  have hconnH : H.Connected := f.connected_iff.mp hconnG
  refine ⟨hconnH, hne.map (f := f.toEquiv.toEmbedding), ?_, ?_⟩
  · intro heq
    have hall : ∀ v : V, v ∈ S := fun v ↦ by
      have hv : f v ∈ S.map f.toEquiv.toEmbedding := by rw [heq]; exact Finset.mem_univ _
      obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hv
      exact f.injective hfu ▸ hu
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  · constructor
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hvec
      have hu₁ : f.symm v₁ ∉ S := fun h ↦
        hv₁ (Finset.mem_map.mpr ⟨f.symm v₁, h, f.apply_symm_apply v₁⟩)
      have hu₂ : f.symm v₂ ∉ S := fun h ↦
        hv₂ (Finset.mem_map.mpr ⟨f.symm v₂, h, f.apply_symm_apply v₂⟩)
      have heqG : distCodeVec G hconnG S ⟨f.symm v₁, hu₁⟩ =
          distCodeVec G hconnG S ⟨f.symm v₂, hu₂⟩ := by
        ext ⟨w, hw⟩
        have hstep := congrArg Subtype.val (congrFun hvec ⟨f w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩)
        simp only [distCodeVec_apply_val] at hstep ⊢
        calc
          G.dist w (f.symm v₁) = H.dist (f w) (f (f.symm v₁)) := (f.dist_eq w (f.symm v₁)).symm
          _ = H.dist (f w) v₁ := by rw [f.apply_symm_apply]
          _ = H.dist (f w) v₂ := hstep
          _ = H.dist (f w) (f (f.symm v₂)) := by rw [f.apply_symm_apply]
          _ = G.dist w (f.symm v₂) := f.dist_eq w (f.symm v₂)
      have hsub := congrArg Subtype.val (hbij.injective heqG)
      exact Subtype.ext (f.symm.injective hsub)
    · intro y
      let x : S → Set.Icc 1 (distRadius G S) := fun w ↦
        ⟨(y ⟨f w.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩).1,
          (iso_distRadius_eq f S) ▸ (y ⟨f w.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩).2⟩
      obtain ⟨⟨u, hu⟩, hux⟩ := hbij.surjective x
      have hfu : f u ∉ S.map f.toEquiv.toEmbedding := by
        intro hmem
        obtain ⟨v, hv, hfv⟩ := Finset.mem_map.mp hmem
        exact hu (f.injective hfv ▸ hv)
      refine ⟨⟨f u, hfu⟩, ?_⟩
      ext ⟨w', hw'⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
      have hstep := congrArg Subtype.val (congrFun hux ⟨w, hw⟩)
      simp only [distCodeVec_apply_val] at hstep ⊢
      change H.dist (f w) (f u) = (y ⟨f w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩).1
      rw [f.dist_eq w u]
      exact hstep

private lemma map_map_symm_eq {V W : Type*} (f : V ≃ W) (S : Finset V) :
    (S.map f.toEmbedding).map f.symm.toEmbedding = S := by
  ext v
  simp

/-- Graph isomorphisms preserve and reflect completeness-resolving sets. -/
theorem iso_isCompletenessResolvingSet_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (S : Finset V) :
    IsCompletenessResolvingSet H (S.map f.toEquiv.toEmbedding) ↔
      IsCompletenessResolvingSet G S := by
  refine ⟨fun h ↦ ?_, isCompletenessResolvingSet_map_of f⟩
  have h' := isCompletenessResolvingSet_map_of f.symm h
  rwa [show ((S.map f.toEquiv.toEmbedding).map f.symm.toEquiv.toEmbedding) = S from
    map_map_symm_eq f.toEquiv S] at h'

/-- Graph isomorphisms preserve and reflect `(k, m)`-completeness-resolving sets. -/
theorem iso_isKMCompletenessResolvingSet_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {k m : ℕ} (S : Finset V) :
    IsKMCompletenessResolvingSet H k m (S.map f.toEquiv.toEmbedding) ↔
      IsKMCompletenessResolvingSet G k m S := by
  simp only [isKMCompletenessResolvingSet_def, iso_isCompletenessResolvingSet_iff f,
    Finset.card_map, iso_distRadius_eq f]

/-- Graph isomorphisms preserve completeness-resolvability. -/
theorem iso_isCompletenessResolvable_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsCompletenessResolvable H ↔ IsCompletenessResolvable G := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨T.map f.symm.toEquiv.toEmbedding, ?_⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.map f.toEquiv.toEmbedding, ?_⟩⟩
  · exact (iso_isCompletenessResolvingSet_iff f.symm T).mpr hT
  · exact (iso_isCompletenessResolvingSet_iff f S).mpr hS

/-- Graph isomorphisms preserve `(k, m)`-completeness-resolvability. -/
theorem iso_isKMCompletenessResolvable_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {k m : ℕ} :
    IsKMCompletenessResolvable H k m ↔ IsKMCompletenessResolvable G k m := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨T.map f.symm.toEquiv.toEmbedding, ?_⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.map f.toEquiv.toEmbedding, ?_⟩⟩
  · exact (iso_isKMCompletenessResolvingSet_iff f.symm T).mpr hT
  · exact (iso_isKMCompletenessResolvingSet_iff f S).mpr hS

/-- Graph isomorphisms preserve and reflect metric bases. -/
theorem iso_isMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (S : Finset V) :
    IsMetricBasis H (S.map f.toEquiv.toEmbedding) ↔ IsMetricBasis G S := by
  have hcoe : ((S.map f.toEquiv.toEmbedding : Finset W) : Set W) = f '' (S : Set V) := by
    ext w
    simp
  simp only [isMetricBasis_def, hcoe, f.isMetricGenerator_iff, Finset.card_map, f.metricDim_eq]

/-- Graph isomorphisms preserve and reflect perfect metric bases. -/
theorem iso_isPerfectMetricBasis_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (S : Finset V) :
    IsPerfectMetricBasis H (S.map f.toEquiv.toEmbedding) ↔ IsPerfectMetricBasis G S := by
  simp only [isPerfectMetricBasis_def, iso_isMetricBasis_iff f,
    iso_isCompletenessResolvingSet_iff f]

/-- Graph isomorphisms preserve perfectness-resolvability. -/
theorem iso_isPerfectnessResolvable_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsPerfectnessResolvable H ↔ IsPerfectnessResolvable G := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨T.map f.symm.toEquiv.toEmbedding, ?_⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.map f.toEquiv.toEmbedding, ?_⟩⟩
  · exact (iso_isPerfectMetricBasis_iff f.symm T).mpr hT
  · exact (iso_isPerfectMetricBasis_iff f S).mpr hS

/-- Every perfectness-resolvable graph is completeness-resolvable. -/
theorem IsPerfectnessResolvable.isCompletenessResolvable [Fintype V] {G : SimpleGraph V}
    (h : IsPerfectnessResolvable G) : IsCompletenessResolvable G :=
  let ⟨W, hW⟩ := h
  ⟨W, hW.2⟩

end CompletenessResolving

/-! ### Metric dimension bounds and extremal characterizations -/

section MetricDimensionBounds

variable {V : Type*}

/-- Chartrand–Eroh–Johnson–Oellermann cardinality bound: for any connected finite nontrivial
simple graph `G`, `Fintype.card V ≤ G.metricDim + G.diam ^ G.metricDim`. -/
theorem card_le_metricDim_add_diam_pow [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    Fintype.card V ≤ G.metricDim + G.diam ^ G.metricDim := by
  classical
  obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_metricDim
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  let code : {u : V // u ∉ W} → W → Set.Icc 1 G.diam := fun u w ↦
    ⟨G.dist w.1 u.1,
      Nat.succ_le_of_lt (hconn.pos_dist_of_ne fun h ↦ u.2 (h ▸ w.2)),
      dist_le_diam hediam⟩
  have hinj : Function.Injective code := by
    intro u₁ u₂ heq
    by_contra hne
    have hval : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨w, hw, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (W : Set V)).mp hW hval
    have hc := congrArg Subtype.val (congrFun heq ⟨w, hw⟩)
    exact hdiff hc
  have hle : Fintype.card {u : V // u ∉ W} ≤ G.diam ^ G.metricDim := by
    calc
      Fintype.card {u : V // u ∉ W}
        ≤ Fintype.card (W → Set.Icc 1 G.diam) := Fintype.card_le_of_injective code hinj
      _ = Fintype.card (Set.Icc 1 G.diam) ^ Fintype.card W := Fintype.card_fun
      _ = G.diam ^ G.metricDim := by rw [card_setIcc_one, Fintype.card_coe, hcard]
  have hcard_compl : Fintype.card {u : V // u ∉ W} = (Finset.univ \ W).card := by
    rw [← Fintype.card_coe (Finset.univ \ W)]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
    simp
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  rw [Finset.card_univ, hcard, ← hcard_compl] at hsplit
  omega

/-- The endpoint `{0}` is a metric generator of `pathGraph n` for `2 ≤ n`. -/
theorem isMetricGenerator_pathGraph_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (pathGraph n).IsMetricGenerator ({(0 : Fin n)} : Set (Fin n)) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [hconn.isMetricGenerator_iff_dist]
  intro x y hxy
  refine ⟨0, Set.mem_singleton 0, ?_⟩
  rw [dist_pathGraph, dist_pathGraph]
  intro hdist
  apply hxy
  ext
  simp only [Fin.val_zero] at hdist
  omega

/-- For `2 ≤ n`, the metric dimension of `pathGraph n` equals `1`. -/
theorem metricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).metricDim = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ (one_le_metricDim_of_nontrivial (pathGraph n))
  have hgen : (pathGraph n).IsMetricGenerator (({(0 : Fin n)} : Finset (Fin n)) : Set (Fin n)) := by
    simpa using isMetricGenerator_pathGraph_zero hn
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (Finset.card_singleton 0)

private lemma exists_adj_dist_eq_sub_one {G : SimpleGraph V} (hconn : G.Connected)
    {w₀ v : V} (hv : 0 < G.dist w₀ v) :
    ∃ v' : V, G.Adj v' v ∧ G.dist w₀ v' = G.dist w₀ v - 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w₀
  rw [dist_comm] at hp
  cases p with
  | nil => simp at hv
  | @cons _ v' _ hadj p' =>
    rw [Walk.length_cons] at hp
    have hle : G.dist w₀ v' ≤ p'.length := by
      rw [dist_comm]
      exact dist_le p'
    have htri : G.dist w₀ v ≤ G.dist w₀ v' + G.dist v' v := hconn.dist_triangle
    have hadj1 : G.dist v' v = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    exact ⟨v', hadj.symm, by omega⟩

private lemma exists_dist_eq_of_le {G : SimpleGraph V} (hconn : G.Connected) (w₀ : V) :
    ∀ d : ℕ, ∀ v : V, G.dist w₀ v = d → ∀ i ≤ d, ∃ u : V, G.dist w₀ u = i
  | 0, v, hv, i, hi => ⟨v, by omega⟩
  | d + 1, v, hv, i, hi => by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨v, hv⟩
    · obtain ⟨v', _, hv'⟩ := exists_adj_dist_eq_sub_one hconn (by omega : 0 < G.dist w₀ v)
      exact exists_dist_eq_of_le hconn w₀ d v' (by omega) i (by omega)

/-- Chartrand–Eroh–Johnson–Oellermann path characterization: a connected finite nontrivial graph
`G` has metric dimension `1` iff it is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem metricDim_eq_one_iff_iso_pathGraph [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.metricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun hdim ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_metricDim
    rw [hdim] at hcard
    obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hinj : Function.Injective (fun v : V ↦ G.dist w₀ v) := by
      intro x y hxy
      by_contra hne
      obtain ⟨w, hw, hdiff⟩ :=
        (hconn.isMetricGenerator_iff_dist ({w₀} : Set V)).mp (by simpa using hW) hne
      rw [Set.mem_singleton_iff.mp hw] at hdiff
      exact hdiff hxy
    have hlt : ∀ v : V, G.dist w₀ v < Fintype.card V := by
      intro v
      have hsub :
          Finset.range (G.dist w₀ v + 1) ⊆ Finset.univ.image (fun u : V ↦ G.dist w₀ u) := by
        intro i hi
        rw [Finset.mem_range] at hi
        obtain ⟨u, hu⟩ := exists_dist_eq_of_le hconn w₀ (G.dist w₀ v) v rfl i (by omega)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, Finset.card_image_of_injective _ hinj, Finset.card_univ] at hle
      omega
    let g : V → Fin (Fintype.card V) := fun v ↦ ⟨G.dist w₀ v, hlt v⟩
    have hginj : Function.Injective g := fun x y hxy ↦
      hinj (congrArg Fin.val hxy)
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by rw [Fintype.card_fin]⟩
    let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective g hgbij
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    change (pathGraph (Fintype.card V)).Adj (g u) (g v) ↔ G.Adj u v
    rw [pathGraph_adj]
    refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
    · rcases h with h | h
      · simp only [g] at h
        obtain ⟨u', hu', hdist⟩ := exists_adj_dist_eq_sub_one hconn (by omega : 0 < G.dist w₀ v)
        have hu'_eq : u' = u := hinj (show G.dist w₀ u' = G.dist w₀ u by omega)
        exact hu'_eq ▸ hu'
      · simp only [g] at h
        obtain ⟨v', hv', hdist⟩ := exists_adj_dist_eq_sub_one hconn (by omega : 0 < G.dist w₀ u)
        have hv'_eq : v' = v := hinj (show G.dist w₀ v' = G.dist w₀ v by omega)
        exact (hv'_eq ▸ hv').symm
    · have hne : G.dist w₀ u ≠ G.dist w₀ v := fun h ↦ hadj.ne (hinj h)
      have h1 : G.dist w₀ u ≤ G.dist w₀ v + 1 :=
        (hconn.dist_triangle (v := v)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
      have h2 : G.dist w₀ v ≤ G.dist w₀ u + 1 :=
        (hconn.dist_triangle (v := u)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
      dsimp [g]
      omega
  · rw [f.metricDim_eq]
    exact metricDim_pathGraph Fintype.one_lt_card

private lemma exists_isMetricGenerator_card_le_sub_two_of_ne_top [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ W : Finset V, W.card ≤ Fintype.card V - 2 ∧ G.IsMetricGenerator (W : Set V) := by
  classical
  have hdiam0 : G.diam ≠ 0 := (connected_iff_diam_ne_zero (G := G)).mp hconn
  have hdiam1 : G.diam ≠ 1 := diam_eq_one.not.mpr hne
  have hdiam : 1 < G.diam := by omega
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  obtain ⟨x, y, z, hxy, hyz, hnxz, hxz⟩ := p.exists_adj_adj_not_adj_ne hp (hab ▸ hdiam)
  let W : Finset V := (Finset.univ.erase y).erase z
  refine ⟨W, ?_, ?_⟩
  · have hyz_ne : y ≠ z := hyz.ne
    have hz_mem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyz_ne.symm, Finset.mem_univ z⟩
    rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ]
    omega
  · rw [hconn.isMetricGenerator_iff_dist]
    intro u v huv
    by_cases hu : u ∈ W
    · exact ⟨u, hu, by simp [(hconn.pos_dist_of_ne huv).ne]⟩
    · by_cases hv : v ∈ W
      · exact ⟨v, hv, by simp [(hconn.pos_dist_of_ne huv.symm).ne']⟩
      · have hxW : x ∈ W := by
          simp only [W, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨hxz, hxy.ne⟩
        have hxu : u = y ∨ u = z := by
          simp only [W, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hu
          tauto
        have hxv : v = y ∨ v = z := by
          simp only [W, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hv
          tauto
        refine ⟨x, hxW, ?_⟩
        have h1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
        have h2 : 1 < G.dist x z := hconn.one_lt_dist_of_ne_of_not_adj hxz hnxz
        rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl
        · exact (huv rfl).elim
        · omega
        · omega
        · exact (huv rfl).elim

/-- If a finite graph `G ≠ ⊤` has a universal vertex `u`, then `G` admits a metric generator of
cardinality at most `Fintype.card V - 2`. -/
theorem exists_isMetricGenerator_card_le_sub_two_of_isUniversal_ne_top [Fintype V]
    {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) (hne : G ≠ ⊤) :
    ∃ W : Finset V, W.card ≤ Fintype.card V - 2 ∧ G.IsMetricGenerator (W : Set V) := by
  have : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (Subsingleton.elim G ⊤)
  exact exists_isMetricGenerator_card_le_sub_two_of_ne_top (Connected.of_isUniversal hu) hne

/-- Chartrand–Eroh–Johnson–Oellermann complete-graph characterization: a connected finite nontrivial
simple graph `G` has metric dimension `Fintype.card V - 1` iff `G = ⊤`. -/
theorem metricDim_eq_card_sub_one_iff_eq_top [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.metricDim = Fintype.card V - 1 ↔ G = ⊤ := by
  classical
  refine ⟨fun hdim ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    obtain ⟨W, hcard, hW⟩ := exists_isMetricGenerator_card_le_sub_two_of_ne_top hconn hne
    have hle := (metricDim_le_of_isMetricGenerator hW).trans hcard
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega
  · subst htop
    refine le_antisymm ?_ ?_
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      have hgen : (⊤ : SimpleGraph V).IsMetricGenerator
          ((Finset.univ.erase v₀ : Finset V) : Set V) := by
        intro x y hxy
        by_cases hx : x = v₀
        · refine ⟨y, Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨by rw [← hx]; exact hxy.symm, Finset.mem_univ y⟩), ?_⟩
          rw [edist_top_of_ne hxy.symm, edist_self]
          simp
        · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩), ?_⟩
          rw [edist_self, edist_top_of_ne hxy]
          simp
      simpa [Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
        metricDim_le_of_isMetricGenerator hgen
    · obtain ⟨W, hcard, hW⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_metricDim
      rw [← hcard]
      by_contra hlt
      have hsub : 2 ≤ (Finset.univ \ W).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ W).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
      obtain ⟨w, hw, hdiff⟩ := hW hxy
      have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
      have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
      exact hdiff (by simp [edist_top_of_ne hwx, edist_top_of_ne hwy])

end MetricDimensionBounds

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma dist_starGraph_le_two {V : Type*} {r u v : V} :
    (starGraph r).dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hur : u = r
    · subst hur
      have h : (starGraph u).dist u v = 1 := dist_eq_one_iff_adj.mpr (starGraph_center_adj huv)
      omega
    · by_cases hvr : v = r
      · subst hvr
        have h : (starGraph v).dist u v = 1 :=
          dist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hur))
        omega
      · exact dist_le (Walk.cons (starGraph_center_adj' (Ne.symm hur))
          (Walk.cons (starGraph_center_adj (Ne.symm hvr)) .nil))

/-- Positive `[Nontrivial]` witness: `{0}` is a `(1, 2)`-completeness-resolving set of
`pathGraph 3`. -/
theorem isKMCompletenessResolvingSet_pathGraph_three_zero :
    IsKMCompletenessResolvingSet (pathGraph 3) 1 2 {(0 : Fin 3)} := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hrad : distRadius (pathGraph 3) {(0 : Fin 3)} = 2 := by
    refine le_antisymm ?_ ?_
    · refine distRadius_le_iff.mpr fun w hw u hu ↦ ?_
      rw [Finset.mem_singleton] at hw
      subst hw
      fin_cases u <;> simp_all [dist_pathGraph]
    · exact (by simp [dist_pathGraph] : 2 ≤ (pathGraph 3).dist 0 (2 : Fin 3)).trans
        (dist_le_distRadius (Finset.mem_singleton_self 0) (by decide))
  refine ⟨(connected_isCompletenessResolvingSet_iff hconn).mpr
    ⟨Finset.singleton_nonempty 0, ?_, ?_⟩, Finset.card_singleton 0, hrad⟩
  · intro heq
    have hmem : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Finset (Fin 3)) := by
      rw [heq]; exact Finset.mem_univ 1
    simp at hmem
  · constructor
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ hvec
      have h0 := congrArg Subtype.val (congrFun hvec ⟨0, Finset.mem_singleton_self 0⟩)
      simp only [distCodeVec_apply_val, dist_pathGraph] at h0
      rw [Finset.mem_singleton] at hu hv
      fin_cases u <;> fin_cases v <;> simp_all
    · intro y
      let d := (y ⟨0, Finset.mem_singleton_self 0⟩).1
      have hd1 : 1 ≤ d := (y ⟨0, Finset.mem_singleton_self 0⟩).2.1
      have hd2 : d ≤ 2 := le_trans (y ⟨0, Finset.mem_singleton_self 0⟩).2.2 hrad.le
      rcases (by omega : d = 1 ∨ d = 2) with h1 | h2
      · refine ⟨⟨1, by decide⟩, ?_⟩
        ext ⟨w, hw⟩
        obtain rfl : w = 0 := Finset.mem_singleton.mp hw
        simp only [distCodeVec_apply_val, dist_pathGraph]
        exact h1.symm
      · refine ⟨⟨2, by decide⟩, ?_⟩
        ext ⟨w, hw⟩
        obtain rfl : w = 0 := Finset.mem_singleton.mp hw
        simp only [distCodeVec_apply_val, dist_pathGraph]
        exact h2.symm

/-- Positive `[Nontrivial]` witness: `pathGraph 3` is perfectness-resolvable. -/
theorem isPerfectnessResolvable_pathGraph_three :
    IsPerfectnessResolvable (pathGraph 3) := by
  refine ⟨{(0 : Fin 3)}, ⟨?_, ?_⟩, isKMCompletenessResolvingSet_pathGraph_three_zero.1⟩
  · simpa using isMetricGenerator_pathGraph_zero (n := 3) (by decide)
  · rw [Finset.card_singleton, metricDim_pathGraph (by decide)]

/-- Positive `[Nontrivial]` witness: `{(0 : Fin 3), 1}` is a `(2, 1)`-completeness-resolving
set and perfect metric basis of `⊤ : SimpleGraph (Fin 3)`. -/
theorem isPerfectnessResolvable_top_fin_three :
    IsPerfectnessResolvable (⊤ : SimpleGraph (Fin 3)) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  let W : Finset (Fin 3) := {0, 1}
  have hrad : distRadius (⊤ : SimpleGraph (Fin 3)) W = 1 := by
    refine le_antisymm ?_ ?_
    · refine distRadius_le_iff.mpr fun w hw u hu ↦ ?_
      have hne : w ≠ u := fun h ↦ hu (h ▸ hw)
      simp [dist_top_of_ne hne]
    · have hw0 : (0 : Fin 3) ∈ W := by simp [W]
      have hu2 : (2 : Fin 3) ∉ W := by decide
      have hle := dist_le_distRadius (G := (⊤ : SimpleGraph (Fin 3))) hw0 hu2
      rwa [dist_top_of_ne (by decide : (0 : Fin 3) ≠ 2)] at hle
  have hcrs : IsCompletenessResolvingSet (⊤ : SimpleGraph (Fin 3)) W := by
    refine (connected_isCompletenessResolvingSet_iff hconn).mpr ⟨⟨0, by simp [W]⟩, ?_, ?_⟩
    · intro heq
      have h2 : (2 : Fin 3) ∈ W := by rw [heq]; exact Finset.mem_univ 2
      revert h2; decide
    · constructor
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ _
        have hu2 : u = 2 := by
          simp only [W, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu ⊢
          omega
        have hv2 : v = 2 := by
          simp only [W, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv ⊢
          omega
        subst hu2 hv2
        rfl
      · intro y
        refine ⟨⟨2, by decide⟩, ?_⟩
        ext ⟨w, hw⟩
        have h1 : 1 ≤ (y ⟨w, hw⟩).1 := (y ⟨w, hw⟩).2.1
        have h2 : (y ⟨w, hw⟩).1 ≤ 1 := le_trans (y ⟨w, hw⟩).2.2 hrad.le
        have hne : w ≠ 2 := fun h ↦ by
          have h2W : (2 : Fin 3) ∈ W := h ▸ hw
          revert h2W; dsimp [W]; decide
        simp only [distCodeVec_apply_val, dist_top_of_ne hne]
        omega
  refine ⟨W, ⟨hcrs.isMetricGenerator, ?_⟩, hcrs⟩
  have hdim : (⊤ : SimpleGraph (Fin 3)).metricDim = 2 := by
    simpa [Fintype.card_fin] using
      (metricDim_eq_card_sub_one_iff_eq_top hconn).mpr rfl
  rw [hdim]
  decide

/-- Negative `[Nontrivial]` witness: `{(0 : Fin 3)}` is not a completeness-resolving set of
`⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isCompletenessResolvingSet_top_fin_three_zero :
    ¬ IsCompletenessResolvingSet (⊤ : SimpleGraph (Fin 3)) {(0 : Fin 3)} := by
  intro hcrs
  obtain ⟨v, hv, hdiff⟩ := hcrs.isMetricGenerator (by decide : (1 : Fin 3) ≠ 2)
  rw [Finset.mem_coe, Finset.mem_singleton] at hv
  rw [hv] at hdiff
  exact hdiff (by simp [edist_top_of_ne (by decide : (0 : Fin 3) ≠ 1),
    edist_top_of_ne (by decide : (0 : Fin 3) ≠ 2)])

/-- Separation witness on `[Nontrivial]`: `starGraph (0 : Fin 4)` is completeness-resolvable
(via `{1, 2, 3}`), yet not perfectness-resolvable (`metricDim ≤ 2 < 3`). -/
theorem isCompletenessResolvable_and_not_isPerfectnessResolvable_starGraph_fin_four :
    IsCompletenessResolvable (starGraph (0 : Fin 4)) ∧
      ¬ IsPerfectnessResolvable (starGraph (0 : Fin 4)) := by
  refine ⟨?_, ?_⟩
  · let W : Finset (Fin 4) := {1, 2, 3}
    have hconn : (starGraph (0 : Fin 4)).Connected := connected_starGraph 0
    have hrad : distRadius (starGraph (0 : Fin 4)) W = 1 := by
      refine le_antisymm ?_ ?_
      · refine distRadius_le_iff.mpr fun w hw u hu ↦ ?_
        have hu0 : u = 0 := by fin_cases u <;> simp_all [W]
        have hw0 : w ≠ 0 := by fin_cases w <;> simp_all [W]
        subst hu0
        exact dist_le (starGraph_center_adj' hw0.symm).toWalk
      · have h1 : (starGraph (0 : Fin 4)).dist 1 0 = 1 :=
          dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by decide))
        exact h1 ▸ dist_le_distRadius (by simp [W]) (by simp [W])
    refine ⟨W, (connected_isCompletenessResolvingSet_iff hconn).mpr
      ⟨⟨1, by simp [W]⟩, ?_, ?_⟩⟩
    · intro heq
      have h0 : (0 : Fin 4) ∈ W := by rw [heq]; exact Finset.mem_univ 0
      revert h0; decide
    · constructor
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ _
        have hu0 : u = 0 := by
          simp only [W, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu ⊢
          omega
        have hv0 : v = 0 := by
          simp only [W, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv ⊢
          omega
        subst hu0 hv0
        rfl
      · intro y
        refine ⟨⟨0, by simp [W]⟩, ?_⟩
        ext ⟨w, hw⟩
        have h1y : 1 ≤ (y ⟨w, hw⟩).1 := (y ⟨w, hw⟩).2.1
        have h2y : (y ⟨w, hw⟩).1 ≤ 1 := le_trans (y ⟨w, hw⟩).2.2 hrad.le
        have hw0 : w ≠ 0 := fun h ↦ by
          have h0W : (0 : Fin 4) ∈ W := h ▸ hw
          revert h0W; dsimp [W]; decide
        have h1 : (starGraph (0 : Fin 4)).dist w 0 = 1 :=
          dist_eq_one_iff_adj.mpr (starGraph_center_adj' hw0.symm)
        simp only [distCodeVec_apply_val, h1]
        omega
  · rintro ⟨W, ⟨_, hcard⟩, hcrs⟩
    have hne_top : starGraph (0 : Fin 4) ≠ ⊤ := fun h ↦ by
      have hadj : (starGraph (0 : Fin 4)).Adj 1 2 := by rw [h]; decide
      revert hadj; decide
    obtain ⟨B, hBcard, hBgen⟩ := exists_isMetricGenerator_card_le_sub_two_of_isUniversal_ne_top
      (isUniversal_starGraph_self (r := (0 : Fin 4))) hne_top
    have hdim_le : (starGraph (0 : Fin 4)).metricDim ≤ 2 :=
      (metricDim_le_of_isMetricGenerator hBgen).trans (by simpa [Fintype.card_fin] using hBcard)
    obtain ⟨k, m, hkm⟩ := isCompletenessResolvingSet_iff_exists_km.mp hcrs
    have hverts := hkm.card_verts
    rw [Fintype.card_fin] at hverts
    have hk_pos := hkm.pos_k
    have hm_pos := hkm.pos_m
    have hk_le : k ≤ 2 := by rw [← hkm.2.1, hcard]; exact hdim_le
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [pow_one] at hverts
      have hm3 : m = 3 := by omega
      obtain ⟨w, _, u, _, hdist⟩ := exists_mem_dist_eq_distRadius (starGraph (0 : Fin 4))
        hkm.1.nonempty hkm.1.ne_univ
      have hle : (starGraph (0 : Fin 4)).dist w u ≤ 2 := dist_starGraph_le_two
      rw [hkm.2.2, hm3] at hdist
      omega
    · have hm2 : m ^ 2 = 2 := by omega
      have hm1 : m = 1 := by nlinarith
      subst hm1
      simp at hm2

end Witnesses

end Papers.arxiv_2101_02838
