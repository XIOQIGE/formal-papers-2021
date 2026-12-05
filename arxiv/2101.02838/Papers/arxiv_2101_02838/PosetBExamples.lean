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

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Papers.arxiv_2101_02838.PosetB

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Extremal Examples of $K_{[k]}$-Minimal and $\overline{K}_{[k]}$-Minimal Graphs

This module formalizes the explicit applications and extremal characterizations from Subsection 4.1
of Min Feng, Xuanlong Ma, and Huiling Xu, *Completeness-resolvable graphs* (`arXiv:2101.02838`),
analyzing $K_{[k]}$-minimal graphs ($\mathbb{U}_k$ and $\mathbb{V}_k$) and
$\overline{K}_{[k]}$-minimal graphs ($\mathbb{R}_k$ and $P_2^{\Box k}$), together with the
counterexample showing that $H_1$-minimality of $H_2$ does not imply minimality of $H_1 \circ H_2$
in $\mathcal{B}_k$.

## Main declarations

* **$K_{[k]}$-minimal graphs**:
  `graphU`, `graphU_def`, `graphU_adj`, `instDecidableRelGraphUAdj`,
  `isBMinimalFor_top_graphU`, `card_edgeFinset_graphU`,
  `graphV`, `graphV_def`, `graphV_adj`, `instDecidableRelGraphVAdj`,
  `isBMinimalFor_top_graphV`, `card_edgeFinset_graphV`,
  `card_edgeFinset_bounds_of_isBMinimalFor_top`,
  `isBMinimalFor_top_card_edgeFinset_eq_one_iff`,
  `isBMinimalFor_top_card_edgeFinset_eq_card_iff`.
* **$\overline{K}_{[k]}$-minimal graphs and non-minimality remark**:
  `graphR`, `graphR_def`, `graphR_adj_iff`, `graphR_adj`, `instDecidableRelGraphRAdj`,
  `isBMinimalFor_graphR_of_exists_degree_eq_zero`, `isBMinimalFor_bot_graphR`,
  `card_edgeFinset_graphR`, `not_minimal_familyB_circGraph_graphR_of_bot_lt`,
  `exists_isBMinimalFor_not_minimal_familyB`,
  `isBMinimalFor_bot_boxPower_pathGraph_two`, `card_edgeFinset_boxPower_pathGraph_two`,
  `card_edgeFinset_bounds_of_isBMinimalFor_bot`,
  `isBMinimalFor_bot_card_edgeFinset_eq_pow_iff`,
  `isBMinimalFor_bot_card_edgeFinset_eq_mul_pow_iff`.

## Source correspondence

Corresponds to `main.tex`, Subsection 4.1
(`lines 468–470, 591–686`):
* `\label{uv}` (`lines 597–609`): `graphU`, `isBMinimalFor_top_graphU`,
  `card_edgeFinset_graphU`, `graphV`, `isBMinimalFor_top_graphV`, `card_edgeFinset_graphV`.
* `lines 611–625`: `card_edgeFinset_bounds_of_isBMinimalFor_top`,
  `isBMinimalFor_top_card_edgeFinset_eq_one_iff`,
  `isBMinimalFor_top_card_edgeFinset_eq_card_iff`.
* `\label{rk}` (`lines 636–646`): `graphR`, `isBMinimalFor_bot_graphR`,
  `card_edgeFinset_graphR`.
* `\label{remark1}` (`lines 468–470`) and `lines 648–650`:
  `isBMinimalFor_graphR_of_exists_degree_eq_zero`,
  `not_minimal_familyB_circGraph_graphR_of_bot_lt`,
  `exists_isBMinimalFor_not_minimal_familyB`.
* `\label{p2k}` (`lines 658–665`): `isBMinimalFor_bot_boxPower_pathGraph_two`,
  `card_edgeFinset_boxPower_pathGraph_two`.
* `lines 667–686`: `card_edgeFinset_bounds_of_isBMinimalFor_bot`,
  `isBMinimalFor_bot_card_edgeFinset_eq_pow_iff`,
  `isBMinimalFor_bot_card_edgeFinset_eq_mul_pow_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_02838

open Finset SimpleGraph

private lemma edgeSet_fromEdgeSet_of_disjoint {V : Type*} {E : Set (Sym2 V)}
    (h : Disjoint E Sym2.diagSet) : (fromEdgeSet E).edgeSet = E := by
  rw [edgeSet_fromEdgeSet, h.sdiff_eq_left]

private lemma fin2_ne_one_iff {a : Fin 2} : a ≠ 1 ↔ a = 0 := by fin_cases a <;> decide

private lemma fin2_ne_zero_iff {a : Fin 2} : a ≠ 0 ↔ a = 1 := by fin_cases a <;> decide

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-! ### 1. $K_{[k]}$-Minimal Graphs ($\mathbb{U}_k$ and $\mathbb{V}_k$) -/

section KMinimal

/-- The single-edge graph $\mathbb{U}_k$ on `Fin k → Fin 2` joining `fun _ ↦ 0` and
`fun _ ↦ 1`. -/
def graphU (k : ℕ) : SimpleGraph (Fin k → Fin 2) :=
  fromEdgeSet {s(fun _ ↦ 0, fun _ ↦ 1)}

theorem graphU_def (k : ℕ) :
    graphU k = fromEdgeSet {s(fun _ ↦ 0, fun _ ↦ 1)} := by
  rw [graphU]

@[simp, grind =]
theorem graphU_adj {k : ℕ} {x y : Fin k → Fin 2} :
    (graphU k).Adj x y ↔
      ((x = (fun _ ↦ 0) ∧ y = (fun _ ↦ 1)) ∨ (x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 0))) ∧ x ≠ y := by
  rw [graphU_def, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

/-- Decidable adjacency instance for `graphU`. -/
instance instDecidableRelGraphUAdj (k : ℕ) : DecidableRel (graphU k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphU_adj

private lemma graphU_edgeSet {k : ℕ} (hk : 1 ≤ k) :
    (graphU k).edgeSet = {s(fun _ ↦ 0, fun _ ↦ 1)} := by
  refine edgeSet_fromEdgeSet_of_disjoint (Set.disjoint_singleton_left.mpr fun hdiag ↦ ?_)
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact absurd (congrFun hdiag ⟨0, hk⟩) (by decide)

/-- `graphU k` is `⊤`-minimal for every `k : ℕ`. -/
theorem isBMinimalFor_top_graphU (k : ℕ) :
    IsBMinimalFor (⊤ : SimpleGraph (Fin k)) (graphU k) := by
  rw [isBMinimalFor_iff_edgeCovering]
  by_cases hk : 1 ≤ k
  · have hedge := graphU_edgeSet hk
    refine ⟨fun i ↦ ⟨edgeSubsetL_subset_bipartiteB _ i, fun x hx ↦ ?_⟩, fun e he ↦ ?_⟩
    · have hxeq : x = fun _ ↦ 1 := funext fun j ↦ by simpa using hx j (by simp)
      rw [hxeq]
      exact ⟨s(fun _ ↦ 0, fun _ ↦ 1), ⟨hedge ▸ rfl, by simp⟩, Sym2.mem_mk_right _ _⟩
    · rw [hedge, Set.mem_singleton_iff] at he
      rw [he]
      refine ⟨⟨0, hk⟩, fun hc ↦ ?_⟩
      obtain ⟨f, hf, _⟩ := hc.exists_mem (fun j _ ↦ rfl)
      have hf' := edgeSubsetL_subset_edgeSet _ ⟨0, hk⟩ hf.1
      rw [hedge, Set.mem_singleton_iff] at hf'
      exact hf.2 hf'
  · have hle : k = 0 := by omega
    subst hle
    exact ⟨fun i ↦ Fin.elim0 i, fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet, graphU_adj] at he
        exact absurd (Subsingleton.elim x y) he.2⟩

/-- For `1 ≤ k`, `graphU k` has `1` edge. -/
theorem card_edgeFinset_graphU {k : ℕ} (hk : 1 ≤ k) [Fintype (graphU k).edgeSet] :
    #(graphU k).edgeFinset = 1 := by
  have hfin : (graphU k).edgeFinset = {s(fun _ ↦ 0, fun _ ↦ 1)} := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, graphU_edgeSet hk, Finset.coe_singleton]
  rw [hfin, Finset.card_singleton]

/-- The `k`-edge star graph $\mathbb{V}_k$ on `Fin k → Fin 2` centered at `fun _ ↦ 1`. -/
def graphV (k : ℕ) : SimpleGraph (Fin k → Fin 2) :=
  fromEdgeSet (Set.range fun i : Fin k ↦ s(Function.update (fun _ ↦ 1) i 0, fun _ ↦ 1))

theorem graphV_def (k : ℕ) :
    graphV k =
      fromEdgeSet (Set.range fun i : Fin k ↦ s(Function.update (fun _ ↦ 1) i 0, fun _ ↦ 1)) := by
  rw [graphV]

@[simp, grind =]
theorem graphV_adj {k : ℕ} {x y : Fin k → Fin 2} :
    (graphV k).Adj x y ↔
      ∃ i : Fin k, (x = Function.update (fun _ ↦ 1) i 0 ∧ y = (fun _ ↦ 1)) ∨
        (x = (fun _ ↦ 1) ∧ y = Function.update (fun _ ↦ 1) i 0) := by
  rw [graphV_def, fromEdgeSet_adj, Set.mem_range]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨⟨i, rfl⟩, fun h ↦ by simpa using congrFun h i⟩
    · exact ⟨⟨i, Sym2.eq_swap⟩, fun h ↦ by simpa using congrFun h i⟩

/-- Decidable adjacency instance for `graphV`. -/
instance instDecidableRelGraphVAdj (k : ℕ) : DecidableRel (graphV k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphV_adj

private lemma graphV_edgeSet (k : ℕ) :
    (graphV k).edgeSet =
      Set.range fun i : Fin k ↦ s(Function.update (fun _ ↦ 1) i 0, fun _ ↦ 1) := by
  refine edgeSet_fromEdgeSet_of_disjoint (Set.disjoint_iff.mpr fun e ⟨⟨i, hi⟩, hdiag⟩ ↦ ?_)
  rw [← hi, Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  simpa using congrFun hdiag i

/-- `graphV k` is `⊤`-minimal for every `k : ℕ`. -/
theorem isBMinimalFor_top_graphV (k : ℕ) :
    IsBMinimalFor (⊤ : SimpleGraph (Fin k)) (graphV k) := by
  rw [isBMinimalFor_iff_edgeCovering]
  refine ⟨fun i ↦ ⟨edgeSubsetL_subset_bipartiteB _ i, fun x hx ↦ ?_⟩, fun e he ↦ ?_⟩
  · have hxeq : x = fun _ ↦ 1 := funext fun j ↦ by simpa using hx j (by simp)
    rw [hxeq]
    exact ⟨s(Function.update (fun _ ↦ 1) i 0, fun _ ↦ 1),
      ⟨graphV_edgeSet k ▸ ⟨i, rfl⟩, by simp [bipartiteB_adj]⟩, Sym2.mem_mk_right _ _⟩
  · rw [graphV_edgeSet, Set.mem_range] at he
    obtain ⟨i, rfl⟩ := he
    refine ⟨i, fun hc ↦ ?_⟩
    obtain ⟨f, ⟨hfL, hne⟩, _⟩ := hc.exists_mem (fun j _ ↦ rfl)
    have hf := edgeSubsetL_subset_edgeSet (graphV k) i hfL
    rw [graphV_edgeSet, Set.mem_range] at hf
    obtain ⟨j, rfl⟩ := hf
    by_cases hij : j = i
    · rw [hij] at hne; exact hne rfl
    · have hB := edgeSubsetL_subset_bipartiteB (graphV k) i hfL
      rw [mem_edgeSet, bipartiteB_adj] at hB
      simp [Ne.symm hij] at hB

/-- `graphV k` has `k` edges. -/
theorem card_edgeFinset_graphV (k : ℕ) [Fintype (graphV k).edgeSet] :
    #(graphV k).edgeFinset = k := by
  classical
  let f : Fin k → Sym2 (Fin k → Fin 2) := fun i ↦ s(Function.update (fun _ ↦ 1) i 0, fun _ ↦ 1)
  have hinj : Function.Injective f := fun i j hij ↦ by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · by_contra hne; have := congrFun h1 i; simp [hne] at this
    · have := congrFun h1 i; simp at this
  have hfin : (graphV k).edgeFinset = Finset.univ.image f := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, graphV_edgeSet, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hfin, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Edge-count bounds for `⊤`-minimal graphs (`1 ≤ k`). -/
theorem card_edgeFinset_bounds_of_isBMinimalFor_top {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊤ : SimpleGraph (Fin k)) H₂) :
    1 ≤ #H₂.edgeFinset ∧ #H₂.edgeFinset ≤ k := by
  have hb := card_edgeFinset_bounds_of_isBMinimalFor hk hmin
  simp only [minDegree_top, complete_graph_degree, Fintype.card_fin] at hb
  have hzero : k - (k - 1) - 1 = 0 := by omega
  simpa [hzero] using hb

/-- A `⊤`-minimal graph has `1` edge if and only if it equals `graphU k` (`1 ≤ k`). -/
theorem isBMinimalFor_top_card_edgeFinset_eq_one_iff {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊤ : SimpleGraph (Fin k)) H₂) :
    #H₂.edgeFinset = 1 ↔ H₂ = graphU k := by
  constructor
  · intro hcard
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    have hset : H₂.edgeSet = {e} := by rw [← coe_edgeFinset, he, Finset.coe_singleton]
    have hall := (isBMinimalFor_iff_allCoverIdxSet.mp hmin).1 (fun _ ↦ 1)
    have hcov_all : ∀ i : Fin k, e ∈ edgeSubsetL H₂ i ∧ (fun _ : Fin k ↦ (1 : Fin 2)) ∈ e := by
      intro i
      have hi : i ∈ allCoverIdxSet (⊤ : SimpleGraph (Fin k)) H₂ (fun _ ↦ 1) := by
        rw [hall]; simp
      obtain ⟨f, hf, hfi⟩ := mem_allCoverIdxSet.mp hi
      have hfe : f = e := by simpa [hset] using hf
      rw [hfe, mem_coverIdxSet] at hfi
      exact ⟨hfi.2.1, hfi.2.2⟩
    have he' : e = s(fun _ ↦ 0, fun _ ↦ 1) := by
      induction e using Sym2.ind with | _ a b =>
        have hmem := (hcov_all ⟨0, hk⟩).2
        rw [Sym2.mem_iff] at hmem
        suffices ∀ u v : Fin k → Fin 2, u = (fun _ ↦ 1) →
            (∀ i : Fin k, s(u, v) ∈ edgeSubsetL H₂ i) → s(u, v) = s(fun _ ↦ 0, fun _ ↦ 1) by
          rcases hmem with h1 | h2
          · exact this a b h1.symm fun i ↦ (hcov_all i).1
          · exact Sym2.eq_swap.trans (this b a h2.symm fun i ↦ Sym2.eq_swap ▸ (hcov_all i).1)
        intro u v hu huv
        have hv : v = fun _ ↦ 0 := funext fun i ↦ by
          have hB := ((mem_edgeSubsetL _ _ _).mp (huv i)).2
          rw [mem_edgeSet, bipartiteB_adj, hu] at hB
          exact fin2_ne_one_iff.mp hB.symm
        rw [hu, hv, Sym2.eq_swap]
    apply edgeSet_inj.mp
    rw [hset, he', graphU_edgeSet hk]
  · rintro rfl; exact card_edgeFinset_graphU hk

/-- A `⊤`-minimal graph has `k` edges if and only if it equals `graphV k` (`1 ≤ k`). -/
theorem isBMinimalFor_top_card_edgeFinset_eq_card_iff {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊤ : SimpleGraph (Fin k)) H₂) :
    #H₂.edgeFinset = k ↔ H₂ = graphV k := by
  constructor
  · intro hcard
    have hup : #H₂.edgeFinset = ∑ i : Fin k, 2 ^ (k - (⊤ : SimpleGraph (Fin k)).degree i - 1) := by
      simp only [complete_graph_degree, Fintype.card_fin]
      have hzero : k - (k - 1) - 1 = 0 := by omega
      simp [hzero, hcard]
    obtain ⟨ha, _, _⟩ := (isBMinimalFor_card_edgeFinset_eq_upper_iff hmin).mp hup
    have huniq := (isBMinimalFor_iff_allCoverIdxSet.mp hmin).2
    let y : Fin k → Fin 2 := fun _ ↦ 1
    have hsub : H₂.edgeFinset ⊆ (graphV k).edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he ⊢
      obtain ⟨z, i, hzi⟩ := huniq e he
      rw [mem_uniqueCoverIdxSet, mem_coverIdxSet] at hzi
      have hzy : z = y := funext fun t ↦ by simpa [y] using hzi.1.1 t (by simp)
      rw [hzy] at hzi
      induction e using Sym2.ind with | _ a b =>
        have hye : y ∈ s(a, b) := hzi.1.2.2
        rw [Sym2.mem_iff] at hye
        suffices ∀ u v : Fin k → Fin 2, u = y → s(u, v) ∈ H₂.edgeSet →
            i ∈ coverIdxSet (⊤ : SimpleGraph (Fin k)) H₂ y s(u, v) →
            s(u, v) ∈ (graphV k).edgeSet by
          rcases hye with h1 | h2
          · exact this a b h1.symm he (mem_coverIdxSet.mpr hzi.1)
          · exact Sym2.eq_swap ▸ this b a h2.symm (Sym2.eq_swap ▸ he)
              (Sym2.eq_swap ▸ mem_coverIdxSet.mpr hzi.1)
        intro u v hu huv hcov_i
        have hvi : v i = 0 := by
          have hB := ((mem_edgeSubsetL _ _ _).mp (mem_coverIdxSet.mp hcov_i).2.1).2
          rw [mem_edgeSet, bipartiteB_adj, hu] at hB
          exact fin2_ne_one_iff.mp hB.symm
        have hvt : ∀ t ≠ i, v t = 1 := fun t hti ↦ by
          by_contra hne
          have hB : s(u, v) ∈ (bipartiteB k t).edgeSet := by
            rw [mem_edgeSet, bipartiteB_adj, hu]; exact fun h ↦ hne (by simpa [y] using h.symm)
          have ht_mem : t ∈ coverIdxSet (⊤ : SimpleGraph (Fin k)) H₂ y s(u, v) :=
            mem_coverIdxSet.mpr ⟨fun _ _ ↦ rfl, ⟨huv, hB⟩, hu ▸ Sym2.mem_mk_left _ _⟩
          have hsub_s := Set.ncard_le_one_iff_subsingleton.mp (ha y _ huv)
          exact hti (hsub_s ht_mem hcov_i)
        have hv : v = Function.update (fun _ ↦ 1) i 0 := funext fun t ↦ by
          by_cases hti : t = i
          · rw [hti]; simp [hvi]
          · simp [hti, hvt t hti]
        rw [graphV_edgeSet]
        exact ⟨i, by rw [hu, hv, Sym2.eq_swap]⟩
    exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_edgeFinset_graphV k, hcard]))
  · rintro rfl; exact card_edgeFinset_graphV k

end KMinimal

/-! ### 2. $\overline{K}_{[k]}$-Minimal Graphs ($\mathbb{R}_k$ and $P_2^{\Box k}$) -/

section BotMinimal

/-- The complementary matching graph $\mathbb{R}_k$ on `Fin k → Fin 2`, where `x` and `y` are
adjacent iff `x ≠ y` and `x i ≠ y i` for all `i : Fin k`. -/
def graphR (k : ℕ) : SimpleGraph (Fin k → Fin 2) where
  Adj x y := x ≠ y ∧ ∀ i : Fin k, x i ≠ y i
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ (h i).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem graphR_def (k : ℕ) :
    graphR k =
      { Adj := fun x y ↦ x ≠ y ∧ ∀ i : Fin k, x i ≠ y i
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ (h i).symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rw [graphR]

@[simp, grind =]
theorem graphR_adj_iff {k : ℕ} {x y : Fin k → Fin 2} :
    (graphR k).Adj x y ↔ x ≠ y ∧ ∀ i : Fin k, x i ≠ y i := Iff.rfl

/-- For `1 ≤ k`, `x` and `y` are adjacent in `graphR k` iff `x i ≠ y i` for every `i : Fin k`. -/
theorem graphR_adj {k : ℕ} (hk : 1 ≤ k) {x y : Fin k → Fin 2} :
    (graphR k).Adj x y ↔ ∀ i : Fin k, x i ≠ y i :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h ⟨0, hk⟩ (congrFun heq ⟨0, hk⟩), h⟩⟩

/-- Decidable adjacency instance for `graphR`. -/
instance instDecidableRelGraphRAdj (k : ℕ) : DecidableRel (graphR k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ∀ i : Fin k, x i ≠ y i))

private lemma graphR_adj_iff_flip {k : ℕ} (hk : 1 ≤ k) {x y : Fin k → Fin 2} :
    (graphR k).Adj x y ↔ y = fun i ↦ x i + 1 := by
  rw [graphR_adj hk, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rcases fin2_eq_zero_or_one (x i) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (y i) with h2 | h2 <;> simp [h1, h2]

/-- If `H₁` has a vertex of degree `0`, then `graphR k` is `H₁`-minimal (`1 ≤ k`). -/
theorem isBMinimalFor_graphR_of_exists_degree_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {H₁ : SimpleGraph (Fin k)} [DecidableRel H₁.Adj] (hdeg : ∃ i : Fin k, H₁.degree i = 0) :
    IsBMinimalFor H₁ (graphR k) := by
  rw [isBMinimalFor_iff_edgeCovering]
  have hsub_all : ∀ i : Fin k, edgeSubsetL (graphR k) i = (graphR k).edgeSet := fun i ↦ by
    refine Set.Subset.antisymm (edgeSubsetL_subset_edgeSet _ i) fun e he ↦ ⟨he, ?_⟩
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he ⊢
      exact (graphR_adj hk).mp he i
  refine ⟨fun i ↦ ⟨edgeSubsetL_subset_bipartiteB _ i, fun x _ ↦ ?_⟩, fun e he ↦ ?_⟩
  · refine ⟨s(x, fun j ↦ x j + 1), ?_, Sym2.mem_mk_left _ _⟩
    rw [hsub_all i, mem_edgeSet, graphR_adj_iff_flip hk]
  · obtain ⟨i₀, hi₀⟩ := hdeg
    have hcl : closedNbr H₁ i₀ = {i₀} := by
      simp [closedNbr_def, H₁.degree_eq_zero i₀ |>.mp hi₀]
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he
      have hne_i : x i₀ ≠ y i₀ := (graphR_adj hk).mp he i₀
      have hcases : x i₀ = 1 ∨ y i₀ = 1 := by
        rcases fin2_eq_zero_or_one (x i₀) with hx | hx
        · exact Or.inr (fin2_ne_zero_iff.mp (hx ▸ hne_i.symm))
        · exact Or.inl hx
      suffices ∀ z w : Fin k → Fin 2, (graphR k).Adj z w → z i₀ = 1 →
          ¬ IsEdgeCovering (bipartiteB k i₀) (coordSlice (closedNbr H₁ i₀) {1})
            (edgeSubsetL (graphR k) i₀ \ {s(z, w)}) by
        rcases hcases with hx1 | hy1
        · exact ⟨i₀, this x y he hx1⟩
        · exact ⟨i₀, Sym2.eq_swap ▸ this y x he.symm hy1⟩
      intro z w hzw hz1 hc
      have hzS : z ∈ coordSlice (closedNbr H₁ i₀) {1} := by
        rw [hcl, mem_coordSlice]; intro j hj
        rw [Set.mem_singleton_iff.mp hj]; exact hz1
      obtain ⟨f, ⟨hfL, hfne⟩, hzf⟩ := hc.exists_mem hzS
      have hf : f ∈ (graphR k).edgeSet := edgeSubsetL_subset_edgeSet _ i₀ hfL
      induction f using Sym2.ind with | _ u v =>
        rw [Sym2.mem_iff] at hzf
        rw [mem_edgeSet] at hf
        rcases hzf with rfl | rfl
        · exact hfne (((graphR_adj_iff_flip hk).mp hf).trans
            ((graphR_adj_iff_flip hk).mp hzw).symm ▸ rfl)
        · exact hfne (((graphR_adj_iff_flip hk).mp hf.symm).trans
            ((graphR_adj_iff_flip hk).mp hzw).symm ▸ Sym2.eq_swap)

/-- `graphR k` is `⊥`-minimal for every `k : ℕ`. -/
theorem isBMinimalFor_bot_graphR (k : ℕ) :
    IsBMinimalFor (⊥ : SimpleGraph (Fin k)) (graphR k) := by
  by_cases hk : 1 ≤ k
  · exact isBMinimalFor_graphR_of_exists_degree_eq_zero hk ⟨⟨0, hk⟩, bot_degree _⟩
  · have hle : k = 0 := by omega
    subst hle
    rw [isBMinimalFor_iff_edgeCovering]
    exact ⟨fun i ↦ Fin.elim0 i, fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet, graphR_adj_iff] at he
        exact absurd (Subsingleton.elim x y) he.1⟩

/-- For `1 ≤ k`, `graphR k` has `2 ^ (k - 1)` edges. -/
theorem card_edgeFinset_graphR {k : ℕ} (hk : 1 ≤ k) [Fintype (graphR k).edgeSet] :
    #(graphR k).edgeFinset = 2 ^ (k - 1) := by
  have hdeg : ∀ x : Fin k → Fin 2, (graphR k).degree x = 1 := fun x ↦ by
    rw [degree_eq_one_iff_existsUnique_adj]
    exact ⟨fun i ↦ x i + 1, (graphR_adj_iff_flip hk).mpr rfl,
      fun y hy ↦ (graphR_adj_iff_flip hk).mp hy⟩
  have hsum := (graphR k).sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have h2pow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have hsplit : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
  rw [h2pow, mul_comm _ 2] at hsum
  convert Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hsum.symm

/-- If `⊥ < H₁`, then `circGraph H₁ (graphR k)` is not minimal in `familyB k`. -/
theorem not_minimal_familyB_circGraph_graphR_of_bot_lt {k : ℕ}
    {H₁ : SimpleGraph (Fin k)} (hbot : ⊥ < H₁) :
    ¬ Minimal (· ∈ familyB k) (circGraph H₁ (graphR k)) := by
  intro hmin
  have hlt : circGraph (⊥ : SimpleGraph (Fin k)) (graphR k) < circGraph H₁ (graphR k) := by
    rw [lt_iff_le_not_ge]
    exact ⟨circGraph_mono bot_le le_rfl, fun hle ↦ hbot.not_ge (circGraph_le_iff.mp hle).1⟩
  exact hmin.not_prop_of_lt hlt ((isBMinimalFor_iff _ _).mp (isBMinimalFor_bot_graphR k)).1

/-- Concrete counterexample to the converse of `IsBMinimalFor.of_minimal_familyB`:
on `k = 3`, with `H₁ = fromEdgeSet {s((0 : Fin 3), 1)}`, `graphR 3` is `H₁`-minimal, yet
`circGraph H₁ (graphR 3)` is not minimal in `familyB 3`. -/
theorem exists_isBMinimalFor_not_minimal_familyB :
    ∃ H₁ : SimpleGraph (Fin 3),
      IsBMinimalFor H₁ (graphR 3) ∧ ¬ Minimal (· ∈ familyB 3) (circGraph H₁ (graphR 3)) := by
  let H₁ : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), 1)}
  refine ⟨H₁, ?_, not_minimal_familyB_circGraph_graphR_of_bot_lt ?_⟩
  · refine isBMinimalFor_graphR_of_exists_degree_eq_zero (by decide) ⟨2, ?_⟩
    rw [degree_eq_zero, IsIsolated]
    intro j hadj
    rw [fromEdgeSet_adj] at hadj
    simp at hadj
  · rw [bot_lt_iff_ne_bot]
    intro heq
    have hadj : H₁.Adj 0 1 := by simp [H₁, fromEdgeSet_adj]
    rw [heq] at hadj
    exact hadj

/-- The hypercube `boxPower k (pathGraph 2)` is `⊥`-minimal for every `k : ℕ`. -/
theorem isBMinimalFor_bot_boxPower_pathGraph_two (k : ℕ) :
    IsBMinimalFor (⊥ : SimpleGraph (Fin k)) (boxPower k (pathGraph 2)) := by
  rw [isBMinimalFor_iff_allCoverIdxSet]
  have hp2 : ∀ a b : Fin 2, (pathGraph 2).Adj a b ↔ a ≠ b := fun a b ↦ by
    rw [pathGraph_two_eq_top, top_adj]
  constructor
  · intro x; ext i
    simp only [mem_allCoverIdxSet, mem_coverIdxSet, mem_sliceIdxSet]
    refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    have hxi : x i = 1 := by simpa using hx i (self_mem_closedNbr ⊥ i)
    let y : Fin k → Fin 2 := Function.update x i 0
    have hadj : (boxPower k (pathGraph 2)).Adj x y :=
      boxPower_adj.mpr ⟨i, (hp2 _ _).mpr (by simp [y, hxi]), fun j hj ↦ by simp [y, hj]⟩
    refine ⟨s(x, y), ?_, hx, ⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
    · rw [mem_edgeSet]; exact hadj
    · rw [mem_edgeSet]; exact hadj
    · rw [mem_edgeSet, bipartiteB_adj]; simp [y, hxi]
  · intro e he
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, boxPower_adj] at he
      obtain ⟨i, hi, hrest⟩ := he
      rw [hp2] at hi
      have hcases : (x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1) := by
        rcases fin2_eq_zero_or_one (x i) with hx | hx
        · exact Or.inl ⟨hx, fin2_ne_zero_iff.mp (hx ▸ hi.symm)⟩
        · exact Or.inr ⟨fin2_ne_one_iff.mp (hx ▸ hi.symm), hx⟩
      suffices ∀ u v : Fin k → Fin 2, u i = 0 → v i = 1 → (∀ j ≠ i, u j = v j) →
          (uniqueCoverIdxSet (⊥ : SimpleGraph (Fin k)) (boxPower k (pathGraph 2)) v
            s(u, v)).Nonempty by
        rcases hcases with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
        · exact ⟨y, this x y hx0 hy1 hrest⟩
        · exact ⟨x, Sym2.eq_swap ▸ this y x hy0 hx1 fun j hj ↦ (hrest j hj).symm⟩
      intro u v hu0 hv1 hrest'
      have hadj : (boxPower k (pathGraph 2)).Adj u v :=
        boxPower_adj.mpr ⟨i, (hp2 _ _).mpr (by rw [hu0, hv1]; decide), hrest'⟩
      refine ⟨i, mem_uniqueCoverIdxSet.mpr ⟨mem_coverIdxSet.mpr ⟨fun j hj ↦ ?_, ⟨?_, ?_⟩,
        Sym2.mem_mk_right _ _⟩, fun f hf hne hfi ↦ ?_⟩⟩
      · rw [closedNbr_bot, Set.mem_singleton_iff] at hj; rw [hj]; exact hv1
      · rw [mem_edgeSet]; exact hadj
      · rw [mem_edgeSet, bipartiteB_adj, hu0, hv1]; decide
      · rw [mem_coverIdxSet] at hfi
        induction f using Sym2.ind with | _ a b =>
        have hvf : v ∈ s(a, b) := hfi.2.2
        have hfB : s(a, b) ∈ (bipartiteB k i).edgeSet := ((mem_edgeSubsetL _ _ _).mp hfi.2.1).2
        rw [mem_edgeSet, boxPower_adj] at hf
        obtain ⟨j, hj_adj, hj_rest⟩ := hf
        rw [mem_edgeSet, bipartiteB_adj] at hfB
        have hji : j = i := by
          by_contra hne_ji; exact hfB (hj_rest i (Ne.symm hne_ji))
        rw [hji] at hj_adj hj_rest
        have h_eq : ∀ w : Fin k → Fin 2, w i ≠ v i → (∀ t ≠ i, v t = w t) → w = u :=
          fun w hwi hwt ↦ funext fun t ↦ by
            by_cases hti : t = i
            · subst hti; rw [hv1] at hwi; rw [hu0]; exact fin2_ne_one_iff.mp hwi
            · exact (hwt t hti).symm.trans (hrest' t hti).symm
        rw [Sym2.mem_iff] at hvf
        rcases hvf with h1 | h2
        · exact hne ((h_eq b (fun h ↦ hfB (h1.symm ▸ h).symm)
            (fun t ht ↦ h1.symm ▸ hj_rest t ht)) ▸ (h1 ▸ Sym2.eq_swap))
        · exact hne ((h_eq a (h2.symm ▸ hfB)
            (fun t ht ↦ h2.symm ▸ (hj_rest t ht).symm)) ▸ (h2 ▸ rfl))

/-- For `1 ≤ k`, `boxPower k (pathGraph 2)` has `k * 2 ^ (k - 1)` edges. -/
theorem card_edgeFinset_boxPower_pathGraph_two {k : ℕ} (hk : 1 ≤ k)
    [Fintype (boxPower k (pathGraph 2)).edgeSet] :
    #(boxPower k (pathGraph 2)).edgeFinset = k * 2 ^ (k - 1) := by
  classical
  let G := boxPower k (pathGraph 2)
  have hp2 : ∀ a b : Fin 2, (pathGraph 2).Adj a b ↔ a ≠ b := fun a b ↦ by
    rw [pathGraph_two_eq_top, top_adj]
  have hdeg : ∀ x : Fin k → Fin 2, G.degree x = k := fun x ↦ by
    let g : Fin k → Fin k → Fin 2 := fun i ↦ Function.update x i (x i + 1)
    have hinj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      have := congrFun hij j
      simp only [g, Function.update_of_ne (Ne.symm hne), Function.update_self] at this
      rcases fin2_eq_zero_or_one (x j) with h | h <;> simp [h] at this
    have hnbr : G.neighborFinset x = Finset.univ.image g := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, G, boxPower_adj,
        hp2]
      constructor
      · rintro ⟨i, hi, hrest⟩
        refine ⟨i, funext fun j ↦ ?_⟩
        by_cases hji : j = i
        · rw [hji]; simp only [g, Function.update_self]
          rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
            rcases fin2_eq_zero_or_one (y i) with hy | hy <;> simp_all
        · simp [g, hji, hrest j hji]
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_, fun j hj ↦ by simp [g, hj]⟩
        simp only [g, Function.update_self]
        rcases fin2_eq_zero_or_one (x i) with h | h <;> simp [h]
    rw [degree, hnbr, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul] at hsum
  have h2pow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have hsplit : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
  rw [h2pow] at hsum
  have hcancel : 2 * #G.edgeFinset = 2 * (k * 2 ^ (k - 1)) := by
    calc 2 * #G.edgeFinset = 2 ^ (k - 1) * 2 * k := by convert hsum.symm
      _ = 2 * (k * 2 ^ (k - 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcancel

/-- Edge-count bounds for `⊥`-minimal graphs (`1 ≤ k`). -/
theorem card_edgeFinset_bounds_of_isBMinimalFor_bot {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊥ : SimpleGraph (Fin k)) H₂) :
    2 ^ (k - 1) ≤ #H₂.edgeFinset ∧ #H₂.edgeFinset ≤ k * 2 ^ (k - 1) := by
  have hb := card_edgeFinset_bounds_of_isBMinimalFor hk hmin
  simpa [minDegree_bot_eq_zero, bot_degree] using hb

/-- A `⊥`-minimal graph has `2 ^ (k - 1)` edges if and only if it equals `graphR k` (`1 ≤ k`). -/
theorem isBMinimalFor_bot_card_edgeFinset_eq_pow_iff {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊥ : SimpleGraph (Fin k)) H₂) :
    #H₂.edgeFinset = 2 ^ (k - 1) ↔ H₂ = graphR k := by
  constructor
  · intro hcard
    have hcov := (isBMinimalFor_iff_edgeCovering.mp hmin).1
    have hallL : ∀ i : Fin k, edgeFinsetL H₂ i = H₂.edgeFinset := fun i ↦ by
      have hlb : 2 ^ (k - 1) ≤ (edgeFinsetL H₂ i).card := by
        simpa [bot_degree] using card_coordSlice_le_of_isEdgeCovering ⊥ i (edgeFinsetL H₂ i)
          (by simpa using hcov i)
      have hsub : edgeFinsetL H₂ i ⊆ H₂.edgeFinset := fun e he ↦
        mem_edgeFinset.mpr (edgeSubsetL_subset_edgeSet H₂ i (mem_edgeFinsetL.mp he))
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsub : H₂.edgeFinset ⊆ (graphR k).edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet, graphR_adj hk]
        intro i
        have heL : s(x, y) ∈ edgeFinsetL H₂ i := hallL i ▸ he
        have hB := edgeSubsetL_subset_bipartiteB H₂ i (mem_edgeFinsetL.mp heL)
        rw [mem_edgeSet, bipartiteB_adj] at hB
        exact hB
    exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_edgeFinset_graphR hk, hcard]))
  · rintro rfl; exact card_edgeFinset_graphR hk

/-- A `⊥`-minimal graph has `k * 2 ^ (k - 1)` edges if and only if it equals
`boxPower k (pathGraph 2)` (`1 ≤ k`). -/
theorem isBMinimalFor_bot_card_edgeFinset_eq_mul_pow_iff {k : ℕ} (hk : 1 ≤ k)
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor (⊥ : SimpleGraph (Fin k)) H₂) :
    #H₂.edgeFinset = k * 2 ^ (k - 1) ↔ H₂ = boxPower k (pathGraph 2) := by
  constructor
  · intro hcard
    have hup : #H₂.edgeFinset = ∑ i : Fin k, 2 ^ (k - (⊥ : SimpleGraph (Fin k)).degree i - 1) := by
      simp [hcard]
    obtain ⟨ha, hb, _⟩ := (isBMinimalFor_card_edgeFinset_eq_upper_iff hmin).mp hup
    have huniq := (isBMinimalFor_iff_allCoverIdxSet.mp hmin).2
    have hsub : H₂.edgeFinset ⊆ (boxPower k (pathGraph 2)).edgeFinset := fun e he ↦ by
      rw [mem_edgeFinset] at he
      obtain ⟨x, i, hi⟩ := huniq e he
      rw [mem_uniqueCoverIdxSet] at hi
      induction e using Sym2.ind with | _ a b =>
        have hxe : x ∈ s(a, b) := (mem_coverIdxSet.mp hi.1).2.2
        rw [Sym2.mem_iff] at hxe
        suffices ∀ u v : Fin k → Fin 2, s(u, v) ∈ H₂.edgeSet →
            i ∈ coverIdxSet (⊥ : SimpleGraph (Fin k)) H₂ u s(u, v) →
            s(u, v) ∈ (boxPower k (pathGraph 2)).edgeSet by
          rw [mem_edgeFinset]
          rcases hxe with h1 | h2
          · exact this a b he (h1 ▸ hi.1)
          · exact Sym2.eq_swap ▸ this b a (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ h2 ▸ hi.1)
        intro u v huv hcov_i
        have huv_adj : H₂.Adj u v := by rw [← mem_edgeSet]; exact huv
        have hne : u ≠ v := huv_adj.ne
        have hvb : coverIdxSet (⊥ : SimpleGraph (Fin k)) H₂ v s(u, v) = ∅ :=
          (hb u v hne _ huv).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨i, hcov_i⟩)
        have hui : u i = 1 := by
          simpa using (mem_coverIdxSet.mp hcov_i).1 i (self_mem_closedNbr ⊥ i)
        have hvi : v i = 0 := by
          have hB := edgeSubsetL_subset_bipartiteB H₂ i (mem_coverIdxSet.mp hcov_i).2.1
          rw [mem_edgeSet, bipartiteB_adj, hui] at hB
          exact fin2_ne_one_iff.mp hB.symm
        have hrest : ∀ t ≠ i, u t = v t := fun t hti ↦ by
          by_cases hut : u t = 1
          · by_contra hne_t
            have ht_mem : t ∈ coverIdxSet (⊥ : SimpleGraph (Fin k)) H₂ u s(u, v) :=
              mem_coverIdxSet.mpr ⟨fun j hj ↦ ?_, ⟨huv, ?_⟩, Sym2.mem_mk_left _ _⟩
            · exact hti (Set.ncard_le_one_iff_subsingleton.mp (ha u _ huv) ht_mem hcov_i)
            · rw [closedNbr_bot, Set.mem_singleton_iff] at hj; rw [hj]; exact hut
            · rw [mem_edgeSet, bipartiteB_adj]; exact hne_t
          · have hu0 : u t = 0 := fin2_ne_one_iff.mp hut
            by_contra hne_t
            have hv1 : v t = 1 := fin2_ne_zero_iff.mp (hu0 ▸ Ne.symm hne_t)
            have ht_mem : t ∈ coverIdxSet (⊥ : SimpleGraph (Fin k)) H₂ v s(u, v) :=
              mem_coverIdxSet.mpr ⟨fun j hj ↦ ?_, ⟨huv, ?_⟩, Sym2.mem_mk_right _ _⟩
            · rw [hvb] at ht_mem
              exact ht_mem
            · rw [closedNbr_bot, Set.mem_singleton_iff] at hj; rw [hj]; exact hv1
            · rw [mem_edgeSet, bipartiteB_adj]; exact hne_t
        rw [mem_edgeSet, boxPower_adj]
        refine ⟨i, ?_, hrest⟩
        rw [pathGraph_two_eq_top, top_adj, hui, hvi]; decide
    exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_edgeFinset_boxPower_pathGraph_two hk, hcard]))
  · rintro rfl; exact card_edgeFinset_boxPower_pathGraph_two hk

end BotMinimal

end Papers.arxiv_2101_02838
