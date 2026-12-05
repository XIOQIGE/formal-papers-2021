module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Breen-McKay, Brian Lavallee, Blair
   D. Sullivan, "Hardness of the Generalized Coloring Numbers", arXiv:2112.10562,
   https://arxiv.org/abs/2112.10562, DOI: https://doi.org/10.1016/j.ejc.2023.103709. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10562.Preliminaries
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Section 4: Approximating the Generalized Coloring Numbers

This module formalizes Section 4 of Breen-McKay, Lavallee, and Sullivan, *Hardness of the
Generalized Coloring Numbers* (`arXiv:2112.10562`):

- **Definition 4.1 (`def:adm`)**: $r$-backconnectivity `backconnectivity`, ordered admissibility
  `orderedAdm`, $r$-admissibility `adm`, and the hierarchy
  `adm_r(G_σ) ≤ col_r(G_σ) ≤ wcol_r(G_σ)` (`orderedAdm_le_orderedCol`,
  `orderedCol_le_orderedWcol`, `adm_le_col`, `col_le_wcol`).
- **Lemma 4.2 (`lem:adm_col`)**: Dvořák's bounds `col_r(G_σ) ≤ k * (k - 1) ^ (r - 1)` and
  `wcol_r(G_σ) ≤ (k ^ (r + 1) - 1) / (k - 1)` for `k ≥ 2` and `r ≥ 1` (`dvorak_adm_col_wcol`),
  the unified bound for all `k : ℕ` (`dvorak_adm_col_wcol_all`), and the `k = 1, r ≥ 2`
  counterexample on `K_2` (`exists_counterexample_lem_adm_col_k_eq_one`).
- **Definition 4.3 (`def:estimate`)**: shortest qualifying paths (`IsShortestQualifyingPath`),
  estimated $r$-backconnectivity (`est`), `est_le_backconnectivity`, and reach distance
  (`reachDist`).
- **Algorithm 1 (`alg:main`, `BoundedColoring(G, r)`)**: explicit greedy state machine with
  initialization `S ← {u : deg(u) | u ∈ V}`, `arg min S` selection, prefix appending, and
  selective score update exclusively on `v ∈ R_r(u, G_σ)` (`BoundedColoringState`,
  `boundedColoringInit`, `boundedColoringStep`, `boundedColoringRun`, `boundedColoringOrder`),
  together with full loop-invariant verification (`boundedColoringOrder_est_le_adm`).
- **Lemma 4.4 (`lem:bc_noninc`)**: existence of an unordered vertex with
  `B_r(u, G_σ) ≤ adm_r(G)` under any prefix order (`exists_unordered_backconnectivity_le_adm`),
  plus the 5-vertex tree counterexample under the literal four-axiom predicate of Definition 2.1
  (`exists_counterexample_lem_bc_noninc_literal`).
- **Lemma 4.5 (`lem:col_bound`)**: shortest-path tree weighted strong-reach bound
  (`sum_pow_reachSet_le`).
- **Observation 4.6 (`obs:wreach`)**: exact recursive decomposition of weak $r$-reachability
  (`weakReachSet_eq_biUnion`).
- **Lemma 4.7 (`lem:wcol_bound`)**: Dvořák's weak $r$-reachability bound for `k ≥ 2`
  (`ncard_weakReachSet_le`), plus the `k = 1, r = 2` counterexample on `K_4`
  (`exists_counterexample_lem_wcol_bound_k_eq_one`).
- **Theorem 4.8 (`thm:alg_main`)**: full correctness and approximation-ratio guarantees of
  Algorithm 1 (`boundedColoring_correct`, `boundedColoring_correct_all`,
  `boundedColoring_approx_factors`), together with a non-degenerate graph witness
  (`boundedColoring_witness`).
-/

public section

namespace Papers.arxiv_2112_10562

open _root_.SimpleGraph PaperLib.SimpleGraph
open scoped Finset

/-! ### Definition 4.1: Backconnectivity, admissibility, and hierarchy -/

/-- The $r$-backconnectivity `B_r(u, G_σ)` of `u` in `G` under `lt` (Definition 4.1). -/
noncomputable abbrev backconnectivity {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ)
    (u : V) : ℕ :=
  PaperLib.SimpleGraph.prefixBackconnectivity G lt r u

/-- Ordered $r$-admissibility `adm_r(G_σ) = max_{u ∈ V} B_r(u, G_σ)` (Definition 4.1). -/
noncomputable abbrev orderedAdm {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    (r : ℕ) : ℕ :=
  PaperLib.SimpleGraph.prefixAdm G lt r

/-- The $r$-admissibility `adm_r(G)` of a finite simple graph `G` (Definition 4.1). -/
noncomputable abbrev adm {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  G.admissibility r

/-- Exact agreement of `adm G r` with Definition 4.1 (`min_{σ ∈ Π} max_{u ∈ V} B_r(u, G_σ)`). -/
theorem adm_eq_sInf_orderedAdm {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    adm G r = sInf {k : ℕ | ∃ σ : LinearOrder V, orderedAdm G σ.lt r ≤ k} :=
  admissibility_eq_sInf_prefixAdm G r

/-- Ordered hierarchy `adm_r(G_σ) ≤ col_r(G_σ)` (`sections/algorithm.tex:16`). -/
theorem orderedAdm_le_orderedCol {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    (r : ℕ) : orderedAdm G lt r ≤ orderedCol G lt r :=
  prefixAdm_le_prefixCol G lt r

/-- Ordered hierarchy `col_r(G_σ) ≤ wcol_r(G_σ)` for any prefix order `lt`
(`sections/algorithm.tex:16`). -/
theorem orderedCol_le_orderedWcol {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] (r : ℕ) : orderedCol G lt r ≤ orderedWcol G lt r :=
  prefixCol_le_prefixWcol G lt r

/-- Graph-level hierarchy `adm_r(G) ≤ col_r(G) ≤ wcol_r(G)`. -/
theorem adm_le_col_and_col_le_wcol {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    adm G r ≤ col G r ∧ col G r ≤ wcol G r :=
  ⟨G.admissibility_le_strongColoringNumber r, G.strongColoringNumber_le_weakColoringNumber r⟩

/-! ### Lemma 4.2: Dvořák's bounds and `k = 1` boundary counterexample -/

/-- **Lemma 4.2 (`lem:adm_col`, `sections/algorithm.tex:19-21`)**: for any prefix order `lt`
(in particular, any total order), `1 ≤ r`, and `2 ≤ k`, if `orderedAdm G lt r ≤ k`, then
`orderedCol G lt r ≤ k * (k - 1) ^ (r - 1)` and `orderedWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1)`
(both in exact `ℕ` division and in `ℝ`, in fact `≤ (k ^ (r + 1) - 1) / (k - 1) - 1`). -/
theorem dvorak_adm_col_wcol {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hadm : orderedAdm G lt r ≤ k) :
    orderedCol G lt r ≤ k * (k - 1) ^ (r - 1) ∧
      orderedWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 ∧
      orderedWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) ∧
      (orderedWcol G lt r : ℝ) ≤ ((k : ℝ) ^ (r + 1) - 1) / ((k : ℝ) - 1) := by
  have hcol := prefixCol_le_of_prefixAdm_le G lt hr hk hadm
  have hw1 := prefixWcol_le_of_prefixAdm_le G lt hr hk hadm
  have hw2 : orderedWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) := hw1.trans (Nat.sub_le _ 1)
  have hwR : (orderedWcol G lt r : ℝ) ≤ ((k : ℝ) ^ (r + 1) - 1) / ((k : ℝ) - 1) := by
    rw [← cast_pow_sub_one_div_eq (F := ℝ) hk r]
    exact_mod_cast hw2
  exact ⟨hcol, hw1, hw2, hwR⟩

/-- Unified form of Lemma 4.2 valid across all `k : ℕ` (including `k = 0` and `k = 1`) for
`1 ≤ r`. -/
theorem dvorak_adm_col_wcol_all {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hadm : orderedAdm G lt r ≤ k) :
    orderedCol G lt r ≤ (if k = 1 then 1 else k * (k - 1) ^ (r - 1)) ∧
      orderedWcol G lt r ≤ ∑ j ∈ Finset.Icc 1 r, k ^ j :=
  ⟨prefixCol_le_all_of_prefixAdm_le G lt hr k hadm,
    prefixWcol_le_geom_of_prefixAdm_le G lt hr k hadm⟩

/-- Boundary counterexample to Lemma 4.2 (`sections/algorithm.tex:19-21`) and Theorem 4.8
(`sections/algorithm.tex:151-153`) at `k = 1` for every `r ≥ 2`: on `K_2 = ⊤` over `Fin 2`,
`adm_r(K_2) = 1` and every total order `σ` satisfies `adm_r((K_2)_σ) = 1 ≤ 1`, yet
`col_r((K_2)_σ) = 1 > 0 = 1 * (1 - 1) ^ (r - 1)`. -/
theorem exists_counterexample_lem_adm_col_k_eq_one {r : ℕ} (hr : 2 ≤ r) :
    ∃ G : SimpleGraph (Fin 2),
      adm G r = 1 ∧
      (∀ σ : LinearOrder (Fin 2), orderedAdm G σ.lt r = 1 ∧
        orderedCol G σ.lt r > 1 * (1 - 1) ^ (r - 1)) := by
  refine ⟨⊤, by simp [admissibility_top (show 1 ≤ r by omega)], fun σ ↦ ?_⟩
  have hcol_ge : 1 ≤ orderedCol (⊤ : SimpleGraph (Fin 2)) σ.lt r := by
    have := strongColoringNumber_le_iff_exists_linearOrder
      (G := (⊤ : SimpleGraph (Fin 2))) (r := r).mpr ⟨σ, le_rfl⟩
    simpa [strongColoringNumber_top (show 1 ≤ r by omega)] using this
  have hcol_le : orderedCol (⊤ : SimpleGraph (Fin 2)) σ.lt r ≤ 1 := by
    refine prefixCol_le_iff.mpr fun u ↦ ?_
    have hsub : reachSet (⊤ : SimpleGraph (Fin 2)) σ.lt r u ⊆ ({u}ᶜ : Set (Fin 2)) :=
      fun v hv hvu ↦ notMem_prefixReachSet_self _ _ _ u (Set.mem_singleton_iff.mp hvu ▸ hv)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    simp [Set.ncard_compl]
  have hadm_ge : 1 ≤ orderedAdm (⊤ : SimpleGraph (Fin 2)) σ.lt r := by
    have := (admissibility_le_iff_exists_linearOrder
      (G := (⊤ : SimpleGraph (Fin 2))) (r := r)).mpr ⟨σ, le_rfl⟩
    simpa [admissibility_top (show 1 ≤ r by omega)] using this
  have hadm_le := (orderedAdm_le_orderedCol (⊤ : SimpleGraph (Fin 2)) σ.lt r).trans hcol_le
  have hzero : 1 * (1 - 1) ^ (r - 1) = 0 := by
    simp [Nat.zero_pow (show 0 < r - 1 by omega)]
  exact ⟨le_antisymm hadm_le hadm_ge, by omega⟩

/-! ### Definition 4.3: Shortest qualifying paths and estimated backconnectivity -/

/-- Shortest $r$-qualifying path in `G` under `lt` (Definition 4.3). -/
abbrev IsShortestQualifyingPath {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ)
    {u v : V} (p : G.Walk u v) : Prop :=
  PaperLib.SimpleGraph.IsShortestQualifyingPath G lt r p

/-- Estimated $r$-backconnectivity `est_r(u, G_σ)` (Definition 4.3). -/
noncomputable abbrev est {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) : ℕ :=
  PaperLib.SimpleGraph.estBackconnectivity G lt r u

/-- Reach distance `d_v(u, G_σ)` (`sections/algorithm.tex:84`). -/
noncomputable abbrev reachDist {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (u v : V) : ℕ :=
  PaperLib.SimpleGraph.reachDist G lt u v

/-- For every vertex `u`, `est_r(u, G_σ) ≤ B_r(u, G_σ)` (`sections/algorithm.tex:33`). -/
theorem est_le_backconnectivity {V : Type*} [Finite V] (G : SimpleGraph V) (lt : V → V → Prop)
    (r : ℕ) (u : V) : est G lt r u ≤ backconnectivity G lt r u :=
  estBackconnectivity_le_prefixBackconnectivity G lt r u

/-! ### Lemma 4.4: Unordered vertex bound and literal prefix-order counterexample -/

/-- **Lemma 4.4 (`lem:bc_noninc`, `sections/algorithm.tex:67-69`)**: for any nonempty finite simple
graph `G` and prefix order `lt`, there exists an unordered vertex `u` with
`B_r(u, G_lt) ≤ adm_r(G)`. -/
theorem exists_unordered_backconnectivity_le_adm {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (lt : V → V → Prop) [IsPrefixOrder lt] (r : ℕ) :
    ∃ u : V, IsUnordered lt u ∧ backconnectivity G lt r u ≤ adm G r :=
  exists_unordered_prefixBackconnectivity_le_admissibility G lt r

/-- Counterexample to Lemma 4.4 (`sections/algorithm.tex:67-69`) under the literal four-axiom
predicate `IsLiteralPrefixOrder` (`sections/preliminaries.tex:7-28`): on the 5-vertex tree `T` with
edges `{0, 1}, {0, 2}, {0, 3}, {2, 4}` (`adm_1(T) = 1`) and the downward-total strict partial order
`lt` consisting of `1 < 2` and `3 < 4 < 0` (`3 < 0`), the unordered vertices are `{0, 2}`, and both
satisfy `B_1(u, T_lt) = 2 > 1 = adm_1(T)`. -/
theorem exists_counterexample_lem_bc_noninc_literal :
    ∃ (T : SimpleGraph (Fin 5)) (lt : Fin 5 → Fin 5 → Prop),
      IsLiteralPrefixOrder lt ∧ adm T 1 = 1 ∧
      (∃ u : Fin 5, IsUnordered lt u) ∧
      ∀ u : Fin 5, IsUnordered lt u → backconnectivity T lt 1 u > adm T 1 := by
  classical
  let eRel (a b : Fin 5) : Prop :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 4)
  let T : SimpleGraph (Fin 5) := SimpleGraph.fromRel eRel
  let lt (a b : Fin 5) : Prop :=
    (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 3 ∧ b = 0)
  have hadj_iff (a b : Fin 5) : T.Adj a b ↔ eRel a b ∨ eRel b a := by
    simp only [T, SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; fin_cases a <;> simp [eRel] at h, h⟩⟩
  have hlit : IsLiteralPrefixOrder lt :=
    ⟨by intro a; fin_cases a <;> simp [lt],
     by intro a b; fin_cases a <;> fin_cases b <;> simp [lt],
     by intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [lt],
     by intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [lt]⟩
  -- Tree elimination order `0 < 2 < 1 < 3 < 4` reversed: `1, 3, 4, 2, 0` gives `col_1(T) ≤ 1`
  have hadm1 : adm T 1 = 1 := by
    apply le_antisymm
    · let f : Fin 5 → Fin 5 := ![4, 0, 3, 1, 2]
      have hfinj : Function.Injective f := by
        intro a b h; fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
      let σ : LinearOrder (Fin 5) := LinearOrder.lift' f hfinj
      refine (T.admissibility_le_strongColoringNumber 1).trans
        (strongColoringNumber_le_iff_exists_linearOrder.mpr ⟨σ, prefixCol_le_iff.mpr fun u ↦ ?_⟩)
      rw [prefixReachSet_one_eq]
      change ({v : Fin 5 | T.Adj u v ∧ ¬ f v < f u}).ncard ≤ 1
      fin_cases u
      · have hs : {v : Fin 5 | T.Adj 0 v ∧ ¬ f v < f 0} = ∅ := by
          ext v; fin_cases v <;> simp [hadj_iff, eRel, f]
        change {v : Fin 5 | T.Adj 0 v ∧ ¬ f v < f 0}.ncard ≤ 1
        rw [hs]; exact Set.ncard_empty (Fin 5) ▸ Nat.zero_le 1
      · have hs : {v : Fin 5 | T.Adj 1 v ∧ ¬ f v < f 1} = {0} := by
          ext v; fin_cases v <;> simp [hadj_iff, eRel, f]
        change {v : Fin 5 | T.Adj 1 v ∧ ¬ f v < f 1}.ncard ≤ 1
        rw [hs]; exact (Set.ncard_singleton (0 : Fin 5)).le
      · have hs : {v : Fin 5 | T.Adj 2 v ∧ ¬ f v < f 2} = {0} := by
          ext v; fin_cases v <;> simp [hadj_iff, eRel, f]
        change {v : Fin 5 | T.Adj 2 v ∧ ¬ f v < f 2}.ncard ≤ 1
        rw [hs]; exact (Set.ncard_singleton (0 : Fin 5)).le
      · have hs : {v : Fin 5 | T.Adj 3 v ∧ ¬ f v < f 3} = {0} := by
          ext v; fin_cases v <;> simp [hadj_iff, eRel, f]
        change {v : Fin 5 | T.Adj 3 v ∧ ¬ f v < f 3}.ncard ≤ 1
        rw [hs]; exact (Set.ncard_singleton (0 : Fin 5)).le
      · have hs : {v : Fin 5 | T.Adj 4 v ∧ ¬ f v < f 4} = {2} := by
          ext v; fin_cases v <;> simp [hadj_iff, eRel, f]
        change {v : Fin 5 | T.Adj 4 v ∧ ¬ f v < f 4}.ncard ≤ 1
        rw [hs]; exact (Set.ncard_singleton (2 : Fin 5)).le
    · by_contra h0
      have hc0 : T.strongColoringNumber 1 ≤ 0 := by
        rw [strongColoringNumber_one_eq_degeneracy, ← admissibility_one_eq_degeneracy]
        exact Nat.le_zero.mpr (by change adm T 1 = 0; omega)
      obtain ⟨σ, hσ⟩ := strongColoringNumber_le_iff_exists_linearOrder.mp hc0
      have h01 : T.Adj 0 1 := (hadj_iff 0 1).mpr (Or.inl (by simp [eRel]))
      by_cases hlt : σ.lt 1 0
      · have hm : (0 : Fin 5) ∈ reachSet T σ.lt 1 1 :=
          mem_prefixReachSet_of_adj le_rfl h01.symm (@IsPrefixOrder.asym _ σ.lt _ 1 0 hlt)
        have hpos : 0 < (reachSet T σ.lt 1 1).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hm⟩
        exact Nat.not_le_of_gt hpos (prefixCol_le_iff.mp hσ 1)
      · have hm : (1 : Fin 5) ∈ reachSet T σ.lt 1 0 :=
          mem_prefixReachSet_of_adj le_rfl h01 hlt
        have hpos : 0 < (reachSet T σ.lt 1 0).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, hm⟩
        exact Nat.not_le_of_gt hpos (prefixCol_le_iff.mp hσ 0)
  have htwo_edges : ∀ (u v₁ v₂ : Fin 5), v₁ ≠ v₂ → T.Adj u v₁ → T.Adj u v₂ →
      ¬ lt v₁ u → ¬ lt v₂ u → 2 ≤ backconnectivity T lt 1 u := by
    intro u v₁ v₂ hne ha₁ ha₂ hn₁ hn₂
    let rw₁ : T.RootedWalk u := ⟨v₁, Walk.cons ha₁ Walk.nil⟩
    let rw₂ : T.RootedWalk u := ⟨v₂, Walk.cons ha₂ Walk.nil⟩
    have hpack : T.IsPathPacking 1 {v | ¬ lt v u} u {rw₁, rw₂} := by
      rw [isPathPacking_compl_lt_iff]
      refine ⟨fun q hq ↦ ?_, fun a ha b hb hab x hxa hxb ↦ ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ⟨ha₁.ne, Walk.IsPath.cons Walk.IsPath.nil (by simp [rw₁, ha₁.ne]), by simp [rw₁],
            hn₁, fun x hx h1 h2 ↦ by
              simp only [rw₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              exact hx.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)⟩
        · obtain rfl := Finset.mem_singleton.mp hq'
          exact ⟨ha₂.ne, Walk.IsPath.cons Walk.IsPath.nil (by simp [rw₂, ha₂.ne]), by simp [rw₂],
            hn₂, fun x hx h1 h2 ↦ by
              simp only [rw₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              exact hx.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · simp only [rw₁, rw₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hxa hxb
          exact hxa.elim id fun h1 ↦ hxb.elim id fun h2 ↦ (hne (h1.symm.trans h2)).elim
        · simp only [rw₁, rw₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hxa hxb
          exact hxa.elim id fun h1 ↦ hxb.elim id fun h2 ↦ (hne (h2.symm.trans h1)).elim
        · exact (hab rfl).elim
    have hcard : #({rw₁, rw₂} : Finset (T.RootedWalk u)) = 2 :=
      Finset.card_pair fun h ↦ hne (congrArg RootedWalk.target h)
    rw [backconnectivity, prefixBackconnectivity_eq_sSup]
    refine le_csSup ⟨T.pathPackingNumber 1 {v | ¬ lt v u} u, fun _ ⟨P, hP, hm⟩ ↦
      hm ▸ T.le_pathPackingNumber (Set.toFinite _) (isPathPacking_compl_lt_iff.mpr hP)⟩
      ⟨{rw₁, rw₂}, isPathPacking_compl_lt_iff.mp hpack, hcard⟩
  have hunord0 : IsUnordered lt 0 := isUnorderedRel_iff.mpr fun b hb ↦ by
    fin_cases b <;> simp [lt] at hb
  refine ⟨T, lt, hlit, hadm1, ⟨0, hunord0⟩, fun u hu ↦ ?_⟩
  have hu' := isUnorderedRel_iff.mp hu
  rw [hadm1]
  fin_cases u
  · exact htwo_edges 0 1 2 (by decide) ((hadj_iff 0 1).mpr (by simp [eRel]))
      ((hadj_iff 0 2).mpr (by simp [eRel])) (by simp [lt]) (by simp [lt])
  · exact (hu' 2 (by simp [lt])).elim
  · exact htwo_edges 2 0 4 (by decide) ((hadj_iff 2 0).mpr (by simp [eRel]))
      ((hadj_iff 2 4).mpr (by simp [eRel])) (by simp [lt]) (by simp [lt])
  · exact (hu' 4 (by simp [lt])).elim
  · exact (hu' 0 (by simp [lt])).elim

/-! ### Lemma 4.5, Observation 4.6, and Lemma 4.7 (with `k = 1` counterexample) -/

/-- **Lemma 4.5 (`lem:col_bound`, `sections/algorithm.tex:87-91`)**: for any finite simple graph
`G`, `1 ≤ r`, `k = adm_r(G)`, and total order `σ` on `V` such that `est_r(x, G_σ) ≤ k` for all
`x : V`, every vertex `u : V` satisfies
`∑ v ∈ R_r(u, G_σ), (k - 1) ^ (r - d_v) ≤ k * (k - 1) ^ (r - 1)`. -/
theorem sum_pow_reachSet_le {V : Type*} [Finite V] (G : SimpleGraph V) (σ : LinearOrder V)
    {r : ℕ} (hr : 1 ≤ r) (hest : ∀ x : V, est G σ.lt r x ≤ adm G r) (u : V) :
    ∑ v ∈ (Set.toFinite (reachSet G σ.lt r u)).toFinset,
      (adm G r - 1) ^ (r - reachDist G σ.lt u v) ≤ adm G r * (adm G r - 1) ^ (r - 1) :=
  sum_pow_prefixReachSet_le G σ.lt hr (adm G r) hest u

/-- **Observation 4.6 (`obs:wreach`, `sections/algorithm.tex:118-121`)**: for every graph `G`, total
order `σ` on `V`, `r : ℕ`, and `u : V`,
`W_r(u, G_σ) = ⋃ v ∈ R_r(u, G_σ), ({v} ∪ W_{r - d_v}(v, G_σ))`. -/
theorem weakReachSet_eq_biUnion {V : Type*} (G : SimpleGraph V) (σ : LinearOrder V) (r : ℕ)
    (u : V) :
    weakReachSet G σ.lt r u =
      ⋃ v ∈ reachSet G σ.lt r u, ({v} ∪ weakReachSet G σ.lt (r - reachDist G σ.lt u v) v) := by
  ext w
  change w ∈ prefixWeakReachSet G σ.lt r u ↔ _
  rw [prefixWeakReachSet_eq_biUnion σ G r u]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hw ↦ ⟨w, hw, Or.inl rfl⟩)
      fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, Or.inr hvw⟩,
    fun ⟨v, hv, h⟩ ↦ h.elim (fun heq ↦ Or.inl (heq ▸ hv))
      fun hvw ↦ Or.inr ⟨v, hv, hvw⟩⟩

/-- **Lemma 4.7 (`lem:wcol_bound`, `sections/algorithm.tex:127-130`)**: let `G` be a finite simple
graph, `σ` a total order on `V`, `r : ℕ`, and `2 ≤ k`. If
`∑ v ∈ R_r(u, G_σ), (k - 1) ^ (r - d_v) ≤ k * (k - 1) ^ (r - 1)` for all `u : V`, then
`|W_r(u, G_σ)| ≤ (k ^ (r + 1) - 1) / (k - 1) - 1` for all `u : V`. -/
theorem ncard_weakReachSet_le {V : Type*} [Finite V] (G : SimpleGraph V) (σ : LinearOrder V)
    (r : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hsum : ∀ u : V, ∑ v ∈ (Set.toFinite (reachSet G σ.lt r u)).toFinset,
      (k - 1) ^ (r - reachDist G σ.lt u v) ≤ k * (k - 1) ^ (r - 1)) (u : V) :
    (weakReachSet G σ.lt r u).ncard ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 :=
  ncard_prefixWeakReachSet_le_of_sum_pow_le G σ.lt r hk hsum u

/-- Boundary counterexample to Lemma 4.7 (`sections/algorithm.tex:127-130`) at `k = 1, r = 2`: on
`K_4 = ⊤` over `Fin 4` with the standard total order, every vertex `v ∈ R_2(u)` has `d_v = 1`, so
`∑ v ∈ R_2(u), (1 - 1) ^ (2 - d_v) = 0 ≤ 0 = 1 * (1 - 1) ^ (2 - 1)` holds vacuously for all `u`,
yet `|W_2(0)| = 3 > 2 = ∑_{j=1}^2 1 ^ j` (the `k → 1` limit of `(k ^ 3 - 1) / (k - 1) - 1`). -/
theorem exists_counterexample_lem_wcol_bound_k_eq_one :
    ∃ (G : SimpleGraph (Fin 4)) (σ : LinearOrder (Fin 4)),
      (∀ u : Fin 4, ∑ v ∈ (Set.toFinite (reachSet G σ.lt 2 u)).toFinset,
        (1 - 1) ^ (2 - reachDist G σ.lt u v) ≤ 1 * (1 - 1) ^ (2 - 1)) ∧
      (weakReachSet G σ.lt 2 0).ncard > ∑ j ∈ Finset.Icc 1 2, (1 : ℕ) ^ j := by
  classical
  refine ⟨⊤, inferInstance, fun u ↦ ?_, ?_⟩
  · have hzero : ∀ v ∈ (Set.toFinite (reachSet (⊤ : SimpleGraph (Fin 4)) (· < ·) 2 u)).toFinset,
        (1 - 1) ^ (2 - reachDist (⊤ : SimpleGraph (Fin 4)) (· < ·) u v) = 0 := by
      intro v hv
      have hmem : v ∈ reachSet (⊤ : SimpleGraph (Fin 4)) (· < ·) 2 u :=
        (Set.Finite.mem_toFinset _).mp hv
      obtain ⟨_, hne, _, _, hnv, _⟩ := hmem
      have h1 : v ∈ reachSet (⊤ : SimpleGraph (Fin 4)) (· < ·) 1 u :=
        mem_prefixReachSet_of_adj le_rfl ((top_adj u v).mpr hne) hnv
      have hd1 : reachDist (⊤ : SimpleGraph (Fin 4)) (· < ·) u v = 1 :=
        le_antisymm (Nat.sInf_le h1) (reachDist_spec ((Set.Finite.mem_toFinset _).mp hv)).2.1
      rw [hd1]
      rfl
    rw [Finset.sum_eq_zero hzero]
    simp
  · have hW : weakReachSet (⊤ : SimpleGraph (Fin 4)) (· < ·) 2 0 =
        (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext v
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hne, _, _, _, _⟩ ↦ ?_, fun hv ↦ ?_⟩
      · fin_cases v
        · exact (hne rfl).elim
        all_goals simp
      · rcases hv with rfl | rfl | rfl <;>
          exact mem_prefixWeakReachSet_of_adj (by omega) (by simp [top_adj]) (by decide)
    rw [hW, Set.ncard_coe_finset]
    have hcard : #({1, 2, 3} : Finset (Fin 4)) = 3 := by decide
    have hrhs : ∑ j ∈ Finset.Icc 1 2, (1 : ℕ) ^ j = 2 := by decide
    omega

/-! ### Algorithm 1 (`BoundedColoring(G, r)`) and Theorem 4.8 -/

/-- State of Algorithm 1 (`BoundedColoring(G, r)`, `sections/algorithm.tex:38-59`): the set `S` of
remaining unordered vertices, their cached scores `S[v]`, and the constructed prefix `σ`. -/
structure BoundedColoringState (V : Type*) where
  /-- Domain of the map `S` (currently unordered vertices). -/
  remaining : Finset V
  /-- Cached score `S[v]` (maintained equal to `est_r(v, G_σ)` for all `v ∈ remaining`). -/
  score : V → ℕ
  /-- Constructed prefix list `σ`. -/
  sigma : List V

/-- Initialization of Algorithm 1 (`sections/algorithm.tex:44-45`): `S ← {u : deg(u) | u ∈ V}`,
`σ ← []`. -/
noncomputable def boundedColoringInit {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BoundedColoringState V := by
  classical
  exact { remaining := Finset.univ, score := fun v ↦ G.degree v, sigma := [] }

/-- Choose `u ← arg min S` minimizing `st.score u` over `u ∈ st.remaining`
(`sections/algorithm.tex:48`). -/
noncomputable def boundedColoringArgMin {V : Type*} (st : BoundedColoringState V)
    (hS : st.remaining.Nonempty) : V :=
  (Finset.exists_min_image st.remaining st.score hS).choose

private lemma boundedColoringArgMin_spec {V : Type*} (st : BoundedColoringState V)
    (hS : st.remaining.Nonempty) :
    boundedColoringArgMin st hS ∈ st.remaining ∧
      ∀ w ∈ st.remaining, st.score (boundedColoringArgMin st hS) ≤ st.score w :=
  (Finset.exists_min_image st.remaining st.score hS).choose_spec

/-- One `while`-loop iteration of Algorithm 1 (`sections/algorithm.tex:46-55`): pick
`u ← arg min S`, append `u` to `σ`, remove `u` from `S`, and selectively update
`S[v] = est_r(v, G_σ)` strictly for `v ∈ R_r(u, G_σ)`. -/
noncomputable def boundedColoringStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (st : BoundedColoringState V) : BoundedColoringState V := by
  classical
  exact if hS : st.remaining.Nonempty then
    let u := boundedColoringArgMin st hS
    let sigma' := st.sigma ++ [u]
    { remaining := st.remaining.erase u
      score := fun v ↦
        if v ∈ reachSet G (prefixListRel sigma') r u then
          est G (prefixListRel sigma') r v
        else
          st.score v
      sigma := sigma' }
  else
    st

/-- Full execution of Algorithm 1 (`BoundedColoring(G, r)`, `sections/algorithm.tex:38-59`),
running `Fintype.card V` iterations until `S = ∅`. -/
noncomputable def boundedColoringRun {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) : BoundedColoringState V :=
  (boundedColoringStep G r)^[Fintype.card V] (boundedColoringInit G)

/-- Loop invariant of Algorithm 1: `σ` is duplicate-free, `remaining` is `V \ σ`, every cached
score `S[v]` for `v ∈ remaining` equals the exact current `est_r(v, G_σ)` despite only updating
`v ∈ R_r(u, G_σ)`, and every ordered vertex `x ∈ σ` satisfies `est_r(x, G_σ) ≤ adm_r(G)`. -/
def BoundedColoringInvariant {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (st : BoundedColoringState V) : Prop :=
  st.sigma.Nodup ∧
    st.remaining = Finset.univ \ st.sigma.toFinset ∧
    (∀ v ∈ st.remaining, st.score v = est G (prefixListRel st.sigma) r v) ∧
    (∀ x ∈ st.sigma, est G (prefixListRel st.sigma) r x ≤ adm G r)

private lemma boundedColoringInit_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    BoundedColoringInvariant G r (boundedColoringInit G) := by
  classical
  refine ⟨List.nodup_nil, by simp [boundedColoringInit], fun v _ ↦ ?_,
    fun _ h ↦ (List.not_mem_nil h).elim⟩
  simp only [boundedColoringInit, est, prefixListRel_nil]
  convert (estBackconnectivity_false_eq_degree G hr v).symm

private lemma boundedColoringStep_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {st : BoundedColoringState V}
    (hinv : BoundedColoringInvariant G r st) :
    BoundedColoringInvariant G r (boundedColoringStep G r st) := by
  classical
  obtain ⟨hnd, hrem, hscore, hest_ord⟩ := hinv
  by_cases hS : st.remaining.Nonempty
  · have : Nonempty V := ⟨hS.choose⟩
    let u := boundedColoringArgMin st hS
    obtain ⟨hu_rem, hu_min⟩ := boundedColoringArgMin_spec st hS
    have hu_not_sig : u ∉ st.sigma := by
      rw [hrem, Finset.mem_sdiff, List.mem_toFinset] at hu_rem
      exact hu_rem.2
    let sigma' := st.sigma ++ [u]
    have hnd' : sigma'.Nodup := List.nodup_append.mpr
      ⟨hnd, List.nodup_singleton u, fun a ha b hb heq ↦ by
        obtain rfl := List.mem_singleton.mp hb
        exact hu_not_sig (heq ▸ ha)⟩
    have hstep_eq : boundedColoringStep G r st =
        { remaining := st.remaining.erase u
          score := fun v ↦ if v ∈ reachSet G (prefixListRel sigma') r u then
            est G (prefixListRel sigma') r v else st.score v
          sigma := sigma' } := by
      simp only [boundedColoringStep, hS, ↓reduceDIte, u, sigma']
    rw [hstep_eq]
    have : IsPrefixOrder (prefixListRel st.sigma) := isPrefixOrder_prefixListRel hnd
    have : IsPrefixOrder (prefixListRel sigma') := isPrefixOrder_prefixListRel hnd'
    have hrem' : st.remaining.erase u = Finset.univ \ sigma'.toFinset := by
      ext v
      simp [hrem, sigma', and_comm]
    have hrel_append : prefixListRel sigma' = appendUnorderedRel (prefixListRel st.sigma) u :=
      prefixListRel_append_singleton hu_not_sig
    -- Selective-update invariant for remaining vertices
    have hscore' : ∀ v ∈ st.remaining.erase u,
        (if v ∈ reachSet G (prefixListRel sigma') r u then
          est G (prefixListRel sigma') r v else st.score v) =
        est G (prefixListRel sigma') r v := by
      intro v hv
      by_cases hreach : v ∈ reachSet G (prefixListRel sigma') r u
      · simp [hreach]
      · simp only [hreach, ↓reduceIte]
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hv_rem : v ∈ st.remaining := (Finset.mem_erase.mp hv).2
        have hv_not : v ∉ st.sigma := by
          rw [hrem, Finset.mem_sdiff, List.mem_toFinset] at hv_rem; exact hv_rem.2
        have hu_unord : IsUnordered (prefixListRel st.sigma) u :=
          (isUnorderedRel_prefixListRel_iff ⟨u, hu_not_sig⟩ u).mpr hu_not_sig
        have hv_unord : IsUnordered (prefixListRel st.sigma) v :=
          (isUnorderedRel_prefixListRel_iff ⟨u, hu_not_sig⟩ v).mpr hv_not
        rw [hscore v hv_rem, hrel_append]
        rw [hrel_append] at hreach
        exact (estBackconnectivity_append_eq_of_notMem_prefixReachSet
          hu_unord hv_unord hvu hreach).symm
    -- Bound `est_r(u, G_{sigma'}) ≤ adm_r(G)` using Lemma 4.4 and `arg min S`
    have hu_est : est G (prefixListRel sigma') r u ≤ adm G r := by
      obtain ⟨w, hw_unord, hw_bc⟩ :=
        exists_unordered_backconnectivity_le_adm G (prefixListRel st.sigma) r
      have hw_not : w ∉ st.sigma :=
        (isUnorderedRel_prefixListRel_iff ⟨u, hu_not_sig⟩ w).mp hw_unord
      have hw_rem : w ∈ st.remaining := by
        rw [hrem, Finset.mem_sdiff, List.mem_toFinset]
        exact ⟨Finset.mem_univ w, hw_not⟩
      have hu_lt_same : ∀ z, prefixListRel sigma' z u ↔ prefixListRel st.sigma z u := by
        intro z
        rw [hrel_append, appendUnorderedRel_lt_self_iff]
      calc est G (prefixListRel sigma') r u
          = est G (prefixListRel st.sigma) r u := estBackconnectivity_congr_lt G r u hu_lt_same
        _ = st.score u := (hscore u hu_rem).symm
        _ ≤ st.score w := hu_min w hw_rem
        _ = est G (prefixListRel st.sigma) r w := hscore w hw_rem
        _ ≤ backconnectivity G (prefixListRel st.sigma) r w :=
            est_le_backconnectivity G _ r w
        _ ≤ adm G r := hw_bc
    -- Already-ordered vertices keep the exact same predecessor set and hence the same `est`
    have hord' : ∀ x ∈ sigma', est G (prefixListRel sigma') r x ≤ adm G r := by
      intro x hx
      simp only [sigma', List.mem_append, List.mem_singleton] at hx
      rcases hx with hxs | rfl
      · have hsame : ∀ z, prefixListRel sigma' z x ↔ prefixListRel st.sigma z x :=
          prefixListRel_append_lt_left_iff hnd' hxs
        rw [est, estBackconnectivity_congr_lt G r x hsame]
        exact hest_ord x hxs
      · exact hu_est
    exact ⟨hnd', hrem', hscore', hord'⟩
  · simpa [boundedColoringStep, hS] using ⟨hnd, hrem, hscore, hest_ord⟩

private lemma boundedColoringRun_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} (hr : 0 < r) :
    let st := boundedColoringRun G r
    st.sigma.Nodup ∧ (∀ v : V, v ∈ st.sigma) ∧ st.remaining = ∅ ∧
      (∀ u : V, est G (prefixListRel st.sigma) r u ≤ adm G r) := by
  have hstep : ∀ n : ℕ,
      let st := (boundedColoringStep G r)^[n] (boundedColoringInit G)
      BoundedColoringInvariant G r st ∧ #st.remaining = Fintype.card V - n := by
    intro n
    induction n with
    | zero =>
      exact ⟨boundedColoringInit_invariant G hr, by simp [boundedColoringInit]⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set st := (boundedColoringStep G r)^[n] (boundedColoringInit G)
      refine ⟨boundedColoringStep_invariant G r ih.1, ?_⟩
      by_cases hS : st.remaining.Nonempty
      · have hcard_rem : #(boundedColoringStep G r st).remaining = #st.remaining - 1 := by
          simp only [boundedColoringStep, hS, ↓reduceDIte]
          exact Finset.card_erase_of_mem (boundedColoringArgMin_spec st hS).1
        rw [hcard_rem, ih.2]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have h0 : Fintype.card V - n = 0 := by simpa [hS] using ih.2.symm
        simp [boundedColoringStep, hS, show Fintype.card V - (n + 1) = 0 by omega]
  obtain ⟨⟨hnd, hrem, _, hord⟩, hcard⟩ := hstep (Fintype.card V)
  have hemp : (boundedColoringRun G r).remaining = ∅ :=
    Finset.card_eq_zero.mp (by simpa [boundedColoringRun] using hcard)
  have hall : ∀ v : V, v ∈ (boundedColoringRun G r).sigma := by
    intro v
    by_contra hnv
    have hvm : v ∈ (boundedColoringRun G r).remaining := by
      rw [boundedColoringRun, hrem, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨Finset.mem_univ v, hnv⟩
    rw [hemp] at hvm
    exact Finset.notMem_empty v hvm
  exact ⟨hnd, hall, hemp, fun u ↦ hord u (hall u)⟩

/-- The total vertex ordering `σ : LinearOrder V` returned by Algorithm 1 (`BoundedColoring(G, r)`,
`sections/algorithm.tex:38-59`). -/
@[instance_reducible]
noncomputable def boundedColoringOrder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) : LinearOrder V :=
  prefixListLinearOrder (boundedColoringRun G r).sigma (boundedColoringRun_spec G hr).1
    (boundedColoringRun_spec G hr).2.1

/-- The strict comparison of `boundedColoringOrder G hr` coincides with `prefixListRel` of the
returned permutation `(boundedColoringRun G r).sigma`. -/
theorem boundedColoringOrder_lt_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} (hr : 0 < r) :
    (boundedColoringOrder G hr).lt = prefixListRel (boundedColoringRun G r).sigma :=
  funext fun a ↦ funext fun b ↦ propext
    (prefixListLinearOrder_lt_iff (boundedColoringRun_spec G hr).1
      (boundedColoringRun_spec G hr).2.1 a b)

/-- Every vertex has estimated $r$-backconnectivity at most `adm_r(G)` under the total order
returned by Algorithm 1. -/
theorem boundedColoringOrder_est_le_adm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) (u : V) :
    est G (boundedColoringOrder G hr).lt r u ≤ adm G r := by
  rw [boundedColoringOrder_lt_eq G hr]
  exact (boundedColoringRun_spec G hr).2.2.2 u

/-- **Theorem 4.8 (`thm:alg_main`, `sections/algorithm.tex:151-153`)**: given a finite simple graph
`G` with `adm_r(G) = k ≥ 2` and an integer `r > 0`, Algorithm 1 (`boundedColoringOrder G hr`)
produces a total order `σ` on `V` such that
`col_r(G_σ) ≤ k * (k - 1) ^ (r - 1)` and `wcol_r(G_σ) ≤ (k ^ (r + 1) - 1) / (k - 1)` (in fact
`wcol_r(G_σ) ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`, matching both `ℕ` and `ℝ` division). -/
theorem boundedColoring_correct {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 0 < r) (hadm : adm G r = k) (hk : 2 ≤ k) :
    let σ := boundedColoringOrder G hr
    orderedCol G σ.lt r ≤ k * (k - 1) ^ (r - 1) ∧
      orderedWcol G σ.lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 ∧
      orderedWcol G σ.lt r ≤ (k ^ (r + 1) - 1) / (k - 1) ∧
      (orderedWcol G σ.lt r : ℝ) ≤ ((k : ℝ) ^ (r + 1) - 1) / ((k : ℝ) - 1) := by
  intro σ
  have hest : ∀ u : V, est G σ.lt r u ≤ k := fun u ↦ hadm ▸ boundedColoringOrder_est_le_adm G hr u
  have hcol := prefixCol_le_of_estBackconnectivity_le G σ.lt hr hk hest
  have hw1 := prefixWcol_le_of_estBackconnectivity_le G σ.lt hr hk hest
  have hw2 : orderedWcol G σ.lt r ≤ (k ^ (r + 1) - 1) / (k - 1) := hw1.trans (Nat.sub_le _ 1)
  have hwR : (orderedWcol G σ.lt r : ℝ) ≤ ((k : ℝ) ^ (r + 1) - 1) / ((k : ℝ) - 1) := by
    rw [← cast_pow_sub_one_div_eq (F := ℝ) hk r]
    exact_mod_cast hw2
  exact ⟨hcol, hw1, hw2, hwR⟩

/-- Unified correctness of Algorithm 1 valid across all `k = adm_r(G) : ℕ` (including `k = 0` and
`k = 1`) for any `r > 0`: `col_r(G_σ) ≤ if k = 1 then 1 else k * (k - 1) ^ (r - 1)` and
`wcol_r(G_σ) ≤ ∑ j ∈ Icc 1 r, k ^ j` (`0` for `k = 0`, `r` for `k = 1`, and
`(k ^ (r + 1) - 1) / (k - 1) - 1` for `k ≥ 2`). -/
theorem boundedColoring_correct_all {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 0 < r) (hadm : adm G r = k) :
    let σ := boundedColoringOrder G hr
    orderedCol G σ.lt r ≤ (if k = 1 then 1 else k * (k - 1) ^ (r - 1)) ∧
      orderedWcol G σ.lt r ≤ ∑ j ∈ Finset.Icc 1 r, k ^ j := by
  intro σ
  have hest : ∀ u : V, est G σ.lt r u ≤ k := fun u ↦ hadm ▸ boundedColoringOrder_est_le_adm G hr u
  exact ⟨prefixCol_le_all_of_estBackconnectivity_le G σ.lt hr k hest,
    prefixWcol_le_geom_of_estBackconnectivity_le G σ.lt hr k hest⟩

/-- Multiplicative approximation ratios of Algorithm 1 (`sections/introduction.tex`,
`sections/algorithm.tex:4-5`): on any graph `G` with `adm_r(G) = k ≥ 2` and `r > 0`, Algorithm 1
achieves a `(k - 1) ^ (r - 1)`-approximation to `col_r(G)` and an `O(k ^ (r - 1))`-approximation
(with explicit factor `2 * k ^ (r - 1)`) to `wcol_r(G)`. -/
theorem boundedColoring_approx_factors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 0 < r) (hadm : adm G r = k) (hk : 2 ≤ k) :
    let σ := boundedColoringOrder G hr
    orderedCol G σ.lt r ≤ (k - 1) ^ (r - 1) * col G r ∧
      orderedWcol G σ.lt r ≤ 2 * k ^ (r - 1) * wcol G r := by
  intro σ
  obtain ⟨hcol, _, hwcol, _⟩ := boundedColoring_correct G hr hadm hk
  have hk_le_col : k ≤ col G r := hadm ▸ G.admissibility_le_strongColoringNumber r
  have hk_le_wcol : k ≤ wcol G r := hk_le_col.trans (G.strongColoringNumber_le_weakColoringNumber r)
  have hdiv_le : (k ^ (r + 1) - 1) / (k - 1) ≤ 2 * k ^ r := by
    refine Nat.div_le_of_le_mul ?_
    have hk_pow : k ^ (r + 1) = k * k ^ r := pow_succ' k r
    have h2 : 2 * k ^ r ≤ k * k ^ r := Nat.mul_le_mul_right _ hk
    have hmul : (k - 1) * (2 * k ^ r) = 2 * (k * k ^ r) - 2 * k ^ r := by
      rw [Nat.sub_mul, one_mul, ← mul_assoc, mul_comm k 2, mul_assoc]
    omega
  refine ⟨?_, ?_⟩
  · calc orderedCol G σ.lt r ≤ k * (k - 1) ^ (r - 1) := hcol
      _ = (k - 1) ^ (r - 1) * k := mul_comm _ _
      _ ≤ (k - 1) ^ (r - 1) * col G r := Nat.mul_le_mul_left _ hk_le_col
  · calc orderedWcol G σ.lt r ≤ 2 * k ^ r := hwcol.trans hdiv_le
      _ = 2 * k ^ (r - 1) * k := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          rw [mul_assoc]
      _ ≤ 2 * k ^ (r - 1) * wcol G r := Nat.mul_le_mul_left _ hk_le_wcol

/-- Unconditional non-degenerate witness for Theorem 4.8 (`G = K_4`, `r = 2`, `k = adm_2(K_4) = 3`):
all hypotheses `r > 0` and `k ≥ 2` are jointly satisfied and Algorithm 1 outputs an ordering with
`col_2 ≤ 6` and `wcol_2 ≤ 12`. -/
theorem boundedColoring_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let σ := boundedColoringOrder G (show 0 < 2 by decide)
    adm G 2 = 3 ∧ orderedCol G σ.lt 2 ≤ 3 * (3 - 1) ^ (2 - 1) ∧
      orderedWcol G σ.lt 2 ≤ (3 ^ (2 + 1) - 1) / (3 - 1) - 1 := by
  have hadm : adm (⊤ : SimpleGraph (Fin 4)) 2 = 3 := by simp [admissibility_top]
  obtain ⟨hc, hw, _, _⟩ := boundedColoring_correct (⊤ : SimpleGraph (Fin 4))
    (show 0 < 2 by decide) hadm (by decide)
  exact ⟨hadm, hc, hw⟩

end Papers.arxiv_2112_10562
