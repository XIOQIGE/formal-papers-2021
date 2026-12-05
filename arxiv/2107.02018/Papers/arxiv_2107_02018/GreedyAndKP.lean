module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2107_02018.ConnectivityBounds
public import Papers.arxiv_2107_02018.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative

/-!
# Greedy Spanner (`ADDJS`) and Kortsarz–Peleg (`KP`) Implementation Properties

This module formalizes the mathematical claims for `ADDJS` (Althöfer et al.) and `KP`
(Kortsarz and Peleg) from Sections 2–4 (`main.tex:122, 145, 181-187, 354`) of Chimani and
Stutzenstein, *"Spanner Approximations in Practice"* (`arXiv:2107.02018`):

## Main definitions

* `boundedSearchExceeds`: bounded shortest-path threshold test (`main.tex:182`).
* `addjsChain`, `addjsEdgeFinset`, `addjsSpanner`: the `ADDJS` greedy spanner construction for
  arbitrary real stretch `α ≥ 1` (`main.tex:122, 181-182`).
* `IsCoveredEdge`: triangle-covered edge relation for `KP` (`main.tex:145`).
* `starGraph`, `inducedEdgeSubgraph`, `KPInvariant`: `KP` star-addition and on-the-fly
  graph-shrinking state invariant (`main.tex:187`).

## Main results

* `boundedSearchExceeds_iff_unreachable_or_lt_vertexDist` (`main.tex:182`): bounding the
  shortest-path search at `α · w(e)` is logically equivalent to the unbounded distance test
  `d_H(u, v) > α · w(e)` (including unreachability).
* `isWeightedMultSpanner_addjsSpanner` (`main.tex:122, 182`): for any real stretch `α ≥ 1`,
  nonnegative weights, and edge ordering `σ`, `addjsSpanner` outputs a weighted `α`-spanner.
* `egirth_ge_of_addjsSpanner` and `card_edgeFinset_addjsSpanner_le` (`main.tex:122, 182`):
  under positive weights in nondecreasing weight order and any real `α ≥ 2k - 1` (`k ≥ 1`),
  `addjsSpanner` has extended girth at least `2k + 1` and at most `n · (n^{1/k} + 1)` edges.
* `isUnweightedMultSpanner_two_of_forall_mem_or_covered` (`main.tex:145`),
  `kpStar_covers_inducedEdges`, `kpInvariant_step`, and
  `isUnweightedMultSpanner_two_of_kpInvariant` (`main.tex:187`): maintaining only `(H^s, H^u)`
  by removing both star edges and `E(U_w)` preserves `2`-spanner correctness without storing `H^c`.
* `isSparsestSpanner_star_completeGraph` (`main.tex:354`): on complete graphs, a star is a
  sparsest unweighted `2`-spanner of size `n - 1`.
-/

public section

namespace Papers.arxiv_2107_02018

open SimpleGraph

/-! ### `ADDJS` bounded search and arbitrary-`α` greedy spanner (`main.tex:122, 181-182`) -/

section ADDJS

variable {V : Type*} {m : ℕ}

/-- Bounded shortest-path test (`main.tex:182`): holds when `H` contains no `u`-to-`v` walk of
total weight at most `B`. -/
def boundedSearchExceeds (H : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) (B : ℝ) : Prop :=
  ¬ ∃ p : H.Walk u v, H.walkLength w p ≤ B

/-- **Bounded-search equivalence (`main.tex:182`)**: on a finite graph with nonnegative edge
weights, finding no `u`-`v` path of weight at most `B` is equivalent to `u` and `v` being
unreachable or having `B < d_H(u, v)`. -/
theorem boundedSearchExceeds_iff_unreachable_or_lt_vertexDist [Finite V]
    {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w s(a, b)) {u v : V} {B : ℝ} :
    boundedSearchExceeds H w u v B ↔ ¬ H.Reachable u v ∨ B < H.vertexDist w u v := by
  unfold boundedSearchExceeds
  constructor
  · intro hno
    by_cases hr : H.Reachable u v
    · right
      obtain ⟨p, -, hp⟩ := H.exists_isPath_walkLength_eq_vertexDist hw hr
      rw [← hp]
      by_contra hle
      exact hno ⟨p, not_lt.mp hle⟩
    · exact Or.inl hr
  · rintro (hnr | hlt) ⟨p, hp⟩
    · exact hnr p.reachable
    · exact not_le_of_gt hlt ((H.vertexDist_le hw p).trans hp)

/-- Edge-selection chain of the `ADDJS` greedy spanner algorithm (`main.tex:122, 182`) along an
enumeration `σ : Fin m ≃ ↥G.edgeFinset` for arbitrary real stretch `α`, using the bounded
shortest-path search test `boundedSearchExceeds` with threshold `α · w(e)`. -/
noncomputable def addjsChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    Fin (m + 1) → Finset (Sym2 V) := by
  classical
  exact Fin.induction ∅ fun i F ↦
    if boundedSearchExceeds (fromEdgeSet (F : Set (Sym2 V))) w
        (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)
    then insert (σ i).val F else F

@[simp]
theorem addjsChain_zero (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    addjsChain G w α σ 0 = ∅ := by
  classical exact Fin.induction_zero _ _

private lemma addjsChain_succ_of_cond [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} {α : ℝ} {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (hc : boundedSearchExceeds (fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V)))
      w (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)) :
    addjsChain G w α σ i.succ = insert (σ i).val (addjsChain G w α σ i.castSucc) := by
  dsimp only [addjsChain]
  rw [Fin.induction_succ]
  split_ifs with h
  · ext x; simp
  · exact (h hc).elim

private lemma addjsChain_succ_of_not_cond {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} {α : ℝ} {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (hnc : ¬ boundedSearchExceeds (fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V)))
      w (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)) :
    addjsChain G w α σ i.succ = addjsChain G w α σ i.castSucc := by
  dsimp only [addjsChain]
  rw [Fin.induction_succ]
  split_ifs with h
  · exact (hnc h).elim
  · rfl

/-- The `ADDJS` edge-selection chain is monotone in the step index. -/
theorem addjsChain_mono (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    Monotone (addjsChain G w α σ) := by
  classical
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  by_cases hc : boundedSearchExceeds
      (fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V))) w
      (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)
  · rw [addjsChain_succ_of_cond hc]
    exact Finset.subset_insert _ _
  · rw [addjsChain_succ_of_not_cond hc]

private lemma addjsChain_subset_prefix (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    ∀ e ∈ addjsChain G w α σ k, ∃ j : Fin m, j.castSucc < k ∧ (σ j).val = e := by
  classical
  induction k using Fin.induction with
  | zero =>
    intro e he
    simp at he
  | succ i ih =>
    intro e he
    by_cases hc : boundedSearchExceeds
        (fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V))) w
        (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)
    · rw [addjsChain_succ_of_cond hc, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact ⟨i, Fin.castSucc_lt_succ, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih e he'
        exact ⟨j, hj.trans Fin.castSucc_lt_succ, rfl⟩
    · rw [addjsChain_succ_of_not_cond hc] at he
      obtain ⟨j, hj, rfl⟩ := ih e he
      exact ⟨j, hj.trans Fin.castSucc_lt_succ, rfl⟩

/-- Every stage of `addjsChain` is a subset of `G.edgeFinset`. -/
theorem addjsChain_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    addjsChain G w α σ k ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨j, -, rfl⟩ := addjsChain_subset_prefix G w α σ k e he
  exact (σ j).prop

private lemma notMem_addjsChain_castSucc (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) :
    (σ i).val ∉ addjsChain G w α σ i.castSucc := by
  intro hmem
  obtain ⟨j, hj, hval⟩ := addjsChain_subset_prefix G w α σ i.castSucc _ hmem
  have hji : j = i := σ.injective (Subtype.ext hval)
  subst hji
  exact lt_irrefl _ hj

private lemma boundedSearchExceeds_symm {H : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} {B : ℝ} :
    boundedSearchExceeds H w u v B ↔ boundedSearchExceeds H w v u B := by
  unfold boundedSearchExceeds
  constructor <;> intro h ⟨p, hp⟩ <;> exact h ⟨p.reverse, by rwa [SimpleGraph.walkLength_reverse]⟩

/-- Coordinate-free insertion criterion at step `i.succ` of `addjsChain`. -/
theorem mem_addjsChain_succ_iff (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m)
    {u v : V} (huv : (σ i).val = s(u, v)) :
    (σ i).val ∈ addjsChain G w α σ i.succ ↔
      boundedSearchExceeds (fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V)))
        w u v (α * w s(u, v)) := by
  classical
  let H := fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V))
  have hout : s((σ i).val.out.1, (σ i).val.out.2) = s(u, v) :=
    (Sym2.mk_fst_out_snd_out (σ i).val).trans huv
  have hcond : boundedSearchExceeds H w (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val) ↔
      boundedSearchExceeds H w u v (α * w s(u, v)) := by
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, huv]
    · rw [h1, h2, huv, boundedSearchExceeds_symm]
  by_cases hc : boundedSearchExceeds H w (σ i).val.out.1 (σ i).val.out.2 (α * w (σ i).val)
  · rw [addjsChain_succ_of_cond hc]
    exact ⟨fun _ ↦ hcond.mp hc, fun _ ↦ Finset.mem_insert_self _ _⟩
  · rw [addjsChain_succ_of_not_cond hc]
    exact ⟨fun hm ↦ (notMem_addjsChain_castSucc G w α σ i hm).elim,
      fun h ↦ (hc (hcond.mpr h)).elim⟩

/-- Final edge set selected by `ADDJS` along enumeration `σ`. -/
noncomputable def addjsEdgeFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : Finset (Sym2 V) :=
  addjsChain G w α σ (Fin.last m)

/-- Output subgraph of the `ADDJS` greedy spanner algorithm (`main.tex:122, 181-182`). -/
noncomputable def addjsSpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : SimpleGraph V :=
  fromEdgeSet (addjsEdgeFinset G w α σ : Set (Sym2 V))

/-- `addjsSpanner` is a spanning subgraph of `G`. -/
theorem addjsSpanner_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    addjsSpanner G w α σ ≤ G := by
  rw [addjsSpanner, addjsEdgeFinset, fromEdgeSet_le]
  refine Set.sdiff_subset.trans fun e he ↦ ?_
  exact SimpleGraph.mem_edgeFinset.mp
    (addjsChain_subset_edgeFinset G w α σ (Fin.last m) (Finset.mem_coe.mp he))

private lemma edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ he hdiag ↦ G.not_isDiag_of_mem_edgeSet (hs he) hdiag

/-- The edge set of `addjsSpanner` equals `addjsEdgeFinset`. -/
theorem edgeSet_addjsSpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    (addjsSpanner G w α σ).edgeSet = (addjsEdgeFinset G w α σ : Set (Sym2 V)) := by
  rw [addjsSpanner]
  refine edgeSet_fromEdgeSet_of_subset (G := G) fun e he ↦ ?_
  exact SimpleGraph.mem_edgeFinset.mp
    (addjsChain_subset_edgeFinset G w α σ (Fin.last m) (Finset.mem_coe.mp he))

private lemma mem_addjsEdgeFinset_iff_mem_succ (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (α : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (j : Fin m) :
    (σ j).val ∈ addjsEdgeFinset G w α σ ↔ (σ j).val ∈ addjsChain G w α σ j.succ := by
  classical
  suffices h : ∀ k : Fin (m + 1), j.succ ≤ k →
      ((σ j).val ∈ addjsChain G w α σ k ↔ (σ j).val ∈ addjsChain G w α σ j.succ) from
    h (Fin.last m) (Fin.le_last _)
  intro k
  induction k using Fin.induction with
  | zero => intro hk; simp at hk
  | succ l ih =>
    intro hjl
    rcases eq_or_lt_of_le hjl with heq | hlt
    · rw [heq]
    · have hjle : j.succ ≤ l.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hne : (σ j).val ≠ (σ l).val := fun hv ↦
        (Fin.succ_le_castSucc_iff.mp hjle).ne (σ.injective (Subtype.ext hv))
      rw [← ih hjle]
      by_cases hc : boundedSearchExceeds
          (fromEdgeSet (addjsChain G w α σ l.castSucc : Set (Sym2 V))) w
          (σ l).val.out.1 (σ l).val.out.2 (α * w (σ l).val)
      · rw [addjsChain_succ_of_cond hc]; simp [hne]
      · rw [addjsChain_succ_of_not_cond hc]

/-- **`ADDJS` correctness for arbitrary real stretch `α ≥ 1` (`main.tex:122, 182`)**:
for any finite graph `G`, nonnegative edge weights `w`, real stretch `α ≥ 1`, and edge ordering
`σ`, `addjsSpanner G w α σ` is a weighted multiplicative `α`-spanner of `G`. -/
theorem isWeightedMultSpanner_addjsSpanner [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {α : ℝ} (hα : 1 ≤ α) (σ : Fin m ≃ ↥G.edgeFinset) :
    IsWeightedMultSpanner G w α (addjsSpanner G w α σ) := by
  let H := addjsSpanner G w α σ
  have hHG : H ≤ G := addjsSpanner_le G w α σ
  refine isWeightedMultSpanner_of_forall_adj hw hHG fun u v hadj ↦ ?_
  let i : Fin m := σ.symm ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  have hi : (σ i).val = s(u, v) := congrArg Subtype.val (σ.apply_symm_apply _)
  let Hpre := fromEdgeSet (addjsChain G w α σ i.castSucc : Set (Sym2 V))
  have hpreH : Hpre ≤ H :=
    fromEdgeSet_mono (Finset.coe_subset.mpr (addjsChain_mono G w α σ (Fin.le_last _)))
  by_cases hmem : (σ i).val ∈ addjsChain G w α σ i.succ
  · have hadjH : H.Adj u v := H.mem_edgeSet.mp <| by
      rw [edgeSet_addjsSpanner, Finset.mem_coe, ← hi, mem_addjsEdgeFinset_iff_mem_succ]
      exact hmem
    refine ⟨hadjH.reachable, ?_⟩
    have h1 := H.vertexDist_adj_le (fun _ _ h ↦ hw (hHG h)) hadjH
    have hnn := hw hadj
    nlinarith
  · rw [mem_addjsChain_succ_iff G w α σ i hi] at hmem
    have hnot : ∃ p : Hpre.Walk u v, Hpre.walkLength w p ≤ α * w s(u, v) := by
      unfold boundedSearchExceeds at hmem
      push Not at hmem
      exact hmem
    obtain ⟨p, hp⟩ := hnot
    refine ⟨(p.mapLe hpreH).reachable, ?_⟩
    calc H.vertexDist w u v
        ≤ H.walkLength w (p.mapLe hpreH) := H.vertexDist_le (fun _ _ h ↦ hw (hHG h)) _
      _ = Hpre.walkLength w p := walkLength_mapLe hpreH w p
      _ ≤ α * w s(u, v) := hp

private lemma split_walk_at_edge {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v), p.edges.Nodup → ∀ {e : Sym2 V}, e ∈ p.edges →
      ∃ (x y : V) (p₁ : H.Walk u x) (p₂ : H.Walk y v),
        H.Adj x y ∧ s(x, y) = e ∧
        p₁.length + 1 + p₂.length = p.length ∧
        (∀ f ∈ p₁.edges, f ∈ p.edges ∧ f ≠ e) ∧
        (∀ f ∈ p₂.edges, f ∈ p.edges ∧ f ≠ e)
  | _, _, .nil, _, _, he => by simp at he
  | u, _, .cons (v := z) huz q, hnd, e, he => by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · refine ⟨u, z, .nil, q, huz, rfl, by simp [add_comm], by simp, fun f hf ↦ ?_⟩
      refine ⟨List.mem_cons_of_mem _ hf, fun hfeq ↦ hnd.1 (hfeq ▸ hf)⟩
    · obtain ⟨x, y, q₁, q₂, hxy, hxy_eq, hlen, h1, h2⟩ := split_walk_at_edge q hnd.2 heq
      have hne : s(u, z) ≠ e := fun h ↦ hnd.1 (h ▸ heq)
      refine ⟨x, y, .cons huz q₁, q₂, hxy, hxy_eq, by simp [← hlen]; omega, ?_, ?_⟩
      · intro f hf
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact ⟨List.mem_cons_self, hne⟩
        · exact ⟨List.mem_cons_of_mem _ (h1 f hf').1, (h1 f hf').2⟩
      · intro f hf
        exact ⟨List.mem_cons_of_mem _ (h2 f hf).1, (h2 f hf).2⟩

private lemma transfer_walk_of_edges_subset {H₁ H₂ : SimpleGraph V} :
    ∀ {a b : V} (p : H₂.Walk a b), (∀ e ∈ p.edges, e ∈ H₁.edgeSet) →
      ∃ q : H₁.Walk a b, q.length = p.length ∧
        ∀ w : Sym2 V → ℝ, H₁.walkLength w q = H₂.walkLength w p
  | _, _, .nil, _ => ⟨.nil, rfl, fun _ ↦ rfl⟩
  | a, _, .cons (v := z) _ q, hsub => by
    obtain ⟨q', hlen, hwt⟩ := transfer_walk_of_edges_subset q
      (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
    have hadj : H₁.Adj a z := H₁.mem_edgeSet.mp (hsub s(a, z) List.mem_cons_self)
    refine ⟨.cons hadj q', by simp [hlen], fun w ↦ by simp [hwt w]⟩

private lemma walkLength_le_length_mul_max {H : SimpleGraph V} {w : Sym2 V → ℝ} {M : ℝ}
    {u v : V} (p : H.Walk u v) (hM : ∀ e ∈ p.edges, w e ≤ M) :
    H.walkLength w p ≤ (p.length : ℝ) * M := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have hhead : w s(_, _) ≤ M := hM _ List.mem_cons_self
    have htail : H.walkLength w q ≤ (q.length : ℝ) * M :=
      ih fun e he ↦ hM e (List.mem_cons_of_mem _ he)
    simp only [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith

/-- **Girth lower bound for `ADDJS` with weight-sorted edges (`main.tex:122, 182`)**:
for positive edge weights `w`, a weight-nondecreasing edge ordering `σ`, and any real stretch
`α ≥ 2k - 1` (`k ≥ 1`), `addjsSpanner G w α σ` has extended girth at least `2k + 1`. -/
theorem egirth_ge_of_addjsSpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {k : ℕ} {α : ℝ} (hα : 2 * (k : ℝ) - 1 ≤ α)
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Monotone (fun i ↦ w (σ i).val)) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (addjsSpanner G w α σ).egirth := by
  classical
  let H := addjsSpanner G w α σ
  rw [SimpleGraph.le_egirth]
  intro u₀ c hc
  have hcedges_G : ∀ e ∈ c.edges, e ∈ G.edgeFinset := fun e he ↦ by
    have hm := c.edges_subset_edgeSet he
    rw [edgeSet_addjsSpanner] at hm
    exact addjsChain_subset_edgeFinset G w α σ (Fin.last m) (Finset.mem_coe.mp hm)
  let idxSet : Finset (Fin m) := Finset.univ.filter fun i ↦ (σ i).val ∈ c.edges
  have hidx_ne : idxSet.Nonempty := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ z _ _ q =>
      have he₀ : s(u₀, z) ∈ (Walk.cons ‹_› q).edges := List.mem_cons_self
      exact ⟨σ.symm ⟨s(u₀, z), hcedges_G _ he₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨i_max, hi_mem, hi_max⟩ := Finset.exists_max_image idxSet id hidx_ne
  have he_max_c : (σ i_max).val ∈ c.edges := (Finset.mem_filter.mp hi_mem).2
  obtain ⟨x, y, p₁, p₂, hxy_adj, hxy_eq, hlen, hp₁, hp₂⟩ :=
    split_walk_at_edge c hc.isTrail.edges_nodup he_max_c
  let Hpre := fromEdgeSet (addjsChain G w α σ i_max.castSucc : Set (Sym2 V))
  have hrem_pre : ∀ f ∈ (p₂.append p₁).edges, f ∈ Hpre.edgeSet := fun f hf ↦ by
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hf
    have ⟨hf_c, hf_ne⟩ : f ∈ c.edges ∧ f ≠ (σ i_max).val :=
      hf.elim (hp₂ f) (hp₁ f)
    let j : Fin m := σ.symm ⟨f, hcedges_G f hf_c⟩
    have hj_val : (σ j).val = f := congrArg Subtype.val (σ.apply_symm_apply _)
    have hj_lt : j < i_max := lt_of_le_of_ne
      (hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj_val]⟩))
      (fun h ↦ hf_ne (hj_val ▸ h ▸ rfl))
    have hm : f ∈ H.edgeSet := c.edges_subset_edgeSet hf_c
    rw [edgeSet_addjsSpanner, Finset.mem_coe, ← hj_val, mem_addjsEdgeFinset_iff_mem_succ] at hm
    rw [edgeSet_fromEdgeSet_of_subset (G := G) (by
      simpa only [← coe_edgeFinset] using
        Finset.coe_subset.mpr (addjsChain_subset_edgeFinset G w α σ i_max.castSucc))]
    exact hj_val ▸ addjsChain_mono G w α σ (Fin.succ_le_castSucc_iff.mpr hj_lt) hm
  obtain ⟨r, hr_len, hr_wt⟩ := transfer_walk_of_edges_subset (p₂.append p₁) hrem_pre
  have hr_bound : Hpre.walkLength w r.reverse ≤ (r.length : ℝ) * w s(x, y) := by
    rw [SimpleGraph.walkLength_reverse, hr_wt]
    have hle_wt : ∀ f ∈ (p₂.append p₁).edges, w f ≤ w s(x, y) := fun f hf ↦ by
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at hf
      have hf_c : f ∈ c.edges := hf.elim (fun h ↦ (hp₂ f h).1) (fun h ↦ (hp₁ f h).1)
      let j : Fin m := σ.symm ⟨f, hcedges_G f hf_c⟩
      have hj_val : (σ j).val = f := congrArg Subtype.val (σ.apply_symm_apply _)
      have hj_le : j ≤ i_max :=
        hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj_val]⟩)
      simpa [hj_val, hxy_eq] using hwσ hj_le
    simpa [hr_len] using walkLength_le_length_mul_max (p₂.append p₁) hle_wt
  have he_max_succ : (σ i_max).val ∈ addjsChain G w α σ i_max.succ := by
    have hm := c.edges_subset_edgeSet he_max_c
    rwa [edgeSet_addjsSpanner, Finset.mem_coe, mem_addjsEdgeFinset_iff_mem_succ] at hm
  have hcond : boundedSearchExceeds Hpre w x y (α * w s(x, y)) :=
    (mem_addjsChain_succ_iff G w α σ i_max hxy_eq.symm).mp he_max_succ
  have hgt : α * w s(x, y) < Hpre.walkLength w r.reverse := by
    by_contra hle
    exact hcond ⟨r.reverse, not_lt.mp hle⟩
  have hwpos : 0 < w s(x, y) := hw (addjsSpanner_le G w α σ hxy_adj)
  have hα_lt : α < (r.length : ℝ) := by
    have hmul : α * w s(x, y) < (r.length : ℝ) * w s(x, y) := lt_of_lt_of_le hgt hr_bound
    exact lt_of_mul_lt_mul_right hmul hwpos.le
  have hr_eq : r.length + 1 = c.length := by
    rw [hr_len, SimpleGraph.Walk.length_append]
    omega
  have hc_real : (2 * (k : ℝ)) < (c.length : ℝ) := by
    have : (r.length : ℝ) + 1 = (c.length : ℝ) := by exact_mod_cast hr_eq
    linarith
  have hc_nat : 2 * k < c.length := by exact_mod_cast hc_real
  exact_mod_cast Nat.succ_le_of_lt hc_nat

/-- **Althöfer et al. edge bound for `ADDJS` (`main.tex:122, 182`)**:
on a finite graph with positive weights in nondecreasing weight order, for any `k ≥ 1` and
any real stretch `α ≥ 2k - 1`, `addjsSpanner` has at most `n · (n^{1/k} + 1)` edges. -/
theorem card_edgeFinset_addjsSpanner_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 2 * (k : ℝ) - 1 ≤ α)
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Monotone (fun i ↦ w (σ i).val))
    [Fintype (addjsSpanner G w α σ).edgeSet] :
    ((addjsSpanner G w α σ).edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + 1) :=
  SimpleGraph.card_edgeFinset_le_of_egirth_ge (addjsSpanner G w α σ) hk
    (egirth_ge_of_addjsSpanner G hw hα hwσ)

end ADDJS

/-! ### Kortsarz–Peleg (`KP`) covering and shrinking (`main.tex:145, 184-187, 354`) -/

section KP

variable {V : Type*}

/-- An edge `{u, v}` of `G` is *covered* by `H` (`main.tex:145`) if it is not in `H` but forms
a triangle in `G` with some vertex `w` whose other two edges `{u, w}` and `{w, v}` lie in `H`. -/
def IsCoveredEdge (G H : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ H.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v ∧ H.Adj u w ∧ H.Adj w v

/-- Characterization of `IsCoveredEdge`. -/
theorem isCoveredEdge_iff {G H : SimpleGraph V} {u v : V} :
    IsCoveredEdge G H u v ↔
      G.Adj u v ∧ ¬ H.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v ∧ H.Adj u w ∧ H.Adj w v :=
  Iff.rfl

/-- Every covered edge has `H`-distance at most `2` (`main.tex:145`). -/
theorem dist_le_two_of_isCoveredEdge {G H : SimpleGraph V} {u v : V}
    (h : IsCoveredEdge G H u v) :
    H.Reachable u v ∧ H.dist u v ≤ 2 := by
  obtain ⟨_, _, w, _, _, huw, hwv⟩ := h
  let p : H.Walk u v := .cons huw (.cons hwv .nil)
  exact ⟨p.reachable, (H.dist_le p).trans_eq rfl⟩

/-- Adding edges to `H` preserves the disjunction "in `H` or covered by `H`". -/
theorem adj_or_isCoveredEdge_mono {G H₁ H₂ : SimpleGraph V} (h12 : H₁ ≤ H₂) {u v : V}
    (h : H₁.Adj u v ∨ IsCoveredEdge G H₁ u v) :
    H₂.Adj u v ∨ IsCoveredEdge G H₂ u v := by
  by_cases h2 : H₂.Adj u v
  · exact Or.inl h2
  · rcases h with h1 | ⟨hG, _, w, hGuw, hGwv, hHuw, hHwv⟩
    · exact absurd (h12 h1) h2
    · exact Or.inr ⟨hG, h2, w, hGuw, hGwv, h12 hHuw, h12 hHwv⟩

/-- **Triangle-covering sufficiency for `2`-spanners (`main.tex:145`)**: if `H ≤ G` and every
edge of `G` is either in `H` or covered by `H`, then `H` is an unweighted `2`-spanner of `G`. -/
theorem isUnweightedMultSpanner_two_of_forall_mem_or_covered [Finite V] {G H : SimpleGraph V}
    (hHG : H ≤ G) (hcov : ∀ u v : V, G.Adj u v → H.Adj u v ∨ IsCoveredEdge G H u v) :
    IsUnweightedMultSpanner G 2 H := by
  rw [← isWeightedMultSpanner_const_one_iff]
  refine isWeightedMultSpanner_of_forall_adj (fun _ _ _ ↦ zero_le_one) hHG fun u v hab ↦ ?_
  rcases hcov u v hab with hH | hC
  · refine ⟨hH.reachable, ?_⟩
    have := H.vertexDist_adj_le (w := fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) hH
    linarith
  · obtain ⟨hrH, hdH⟩ := dist_le_two_of_isCoveredEdge hC
    refine ⟨hrH, ?_⟩
    rw [vertexDist_const_one_eq_dist hrH]
    simpa using (Nat.cast_le.mpr hdH : (H.dist u v : ℝ) ≤ 2)

/-- The star graph centered at `w` with leaf set `U` (`{{u, w} | u ∈ U}`, `main.tex:145, 187`). -/
def starGraph (w : V) (U : Set V) : SimpleGraph V where
  Adj x y := (x = w ∧ y ∈ U ∧ y ≠ w) ∨ (y = w ∧ x ∈ U ∧ x ≠ w)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩ <;> exact hne rfl⟩

/-- Adjacency characterization of `starGraph`. -/
theorem starGraph_adj {w : V} {U : Set V} {x y : V} :
    (starGraph w U).Adj x y ↔ (x = w ∧ y ∈ U ∧ y ≠ w) ∨ (y = w ∧ x ∈ U ∧ x ≠ w) :=
  Iff.rfl

/-- If `U ⊆ G.neighborSet w`, then `starGraph w U` is a subgraph of `G`. -/
theorem starGraph_le_of_subset_neighborSet {G : SimpleGraph V} {w : V} {U : Set V}
    (hU : U ⊆ G.neighborSet w) : starGraph w U ≤ G := by
  intro x y hxy
  rcases hxy with ⟨rfl, hy, _⟩ | ⟨rfl, hx, _⟩
  · exact hU hy
  · exact (hU hx).symm

/-- The subgraph `E(U) = {{u, v} ∈ E(G) | u, v ∈ U}` of edges of `G` induced by `U`
(`main.tex:187`). -/
def inducedEdgeSubgraph (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization of `inducedEdgeSubgraph`. -/
theorem inducedEdgeSubgraph_adj {G : SimpleGraph V} {U : Set V} {x y : V} :
    (inducedEdgeSubgraph G U).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U :=
  Iff.rfl

/-- **`KP` star-covering lemma (`main.tex:145, 187`)**: when `U ⊆ N_G(w)`, adding `starGraph w U`
to `Hs` covers every edge in `E(U)` (or puts it in `Hs ⊔ starGraph w U`). -/
theorem kpStar_covers_inducedEdges {G Hs : SimpleGraph V} {w : V} {U : Set V}
    (hU : U ⊆ G.neighborSet w) {u v : V} (huv : (inducedEdgeSubgraph G U).Adj u v) :
    (Hs ⊔ starGraph w U).Adj u v ∨ IsCoveredEdge G (Hs ⊔ starGraph w U) u v := by
  obtain ⟨hGuv, huU, hvU⟩ := huv
  by_cases hH : (Hs ⊔ starGraph w U).Adj u v
  · exact Or.inl hH
  · refine Or.inr ⟨hGuv, hH, w, (hU huU).symm, hU hvU, ?_, ?_⟩
    · refine (SimpleGraph.sup_adj ..).mpr (Or.inr ?_)
      exact Or.inr ⟨rfl, huU, (hU huU).ne'⟩
    · refine (SimpleGraph.sup_adj ..).mpr (Or.inr ?_)
      exact Or.inl ⟨rfl, hvU, (hU hvU).ne'⟩

/-- **`KP` on-the-fly shrinking invariant (`main.tex:187`)**: maintaining only the spanner edges
`Hs` and remaining uncovered edges `Hu` suffices without storing `Hc`, because every edge of `G`
outside `Hs ⊔ Hu` is already triangle-covered by `Hs`. -/
def KPInvariant (G Hs Hu : SimpleGraph V) : Prop :=
  Hs ≤ G ∧ Hu ≤ G ∧ ∀ u v : V, G.Adj u v →
    Hs.Adj u v ∨ Hu.Adj u v ∨ IsCoveredEdge G Hs u v

/-- A `KP` state satisfying `KPInvariant G Hs Hu` keeps `Hs ≤ G`. -/
theorem KPInvariant.hs_le {G Hs Hu : SimpleGraph V} (h : KPInvariant G Hs Hu) : Hs ≤ G :=
  h.1

/-- The initial `KP` state `(H^s, H^u) = (⊥, G)` satisfies `KPInvariant`. -/
theorem kpInvariant_init (G : SimpleGraph V) : KPInvariant G ⊥ G :=
  ⟨bot_le, le_rfl, fun _ _ h ↦ Or.inr (Or.inl h)⟩

/-- **`KP` shrinking step preserves `KPInvariant` (`main.tex:187`)**: adding the star
`starGraph w U` (`U ⊆ N_G(w)`) to `Hs` and deleting both the star edges and `E(U)` from `Hu`
preserves the invariant without explicitly tracking covered edges `H^c`. -/
theorem kpInvariant_step {G Hs Hu : SimpleGraph V} (hInv : KPInvariant G Hs Hu)
    {w : V} {U : Set V} (hU : U ⊆ G.neighborSet w) :
    KPInvariant G (Hs ⊔ starGraph w U) (Hu \ (starGraph w U ⊔ inducedEdgeSubgraph G U)) := by
  obtain ⟨hHsG, hHuG, hcov⟩ := hInv
  refine ⟨sup_le hHsG (starGraph_le_of_subset_neighborSet hU), sdiff_le.trans hHuG,
    fun u v hGuv ↦ ?_⟩
  rcases hcov u v hGuv with hHs | hHu | hC
  · exact Or.inl ((SimpleGraph.sup_adj ..).mpr (Or.inl hHs))
  · by_cases hrem : (starGraph w U ⊔ inducedEdgeSubgraph G U).Adj u v
    · rcases (SimpleGraph.sup_adj ..).mp hrem with hstar | hind
      · exact Or.inl ((SimpleGraph.sup_adj ..).mpr (Or.inr hstar))
      · rcases kpStar_covers_inducedEdges (Hs := Hs) hU hind with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl ⟨hHu, hrem⟩)
  · rcases adj_or_isCoveredEdge_mono (le_sup_left : Hs ≤ Hs ⊔ starGraph w U) (Or.inr hC) with
      h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

/-- From any state `(Hs, Hu)` satisfying `KPInvariant G`, adding the remaining uncovered edges
`Hu` to `Hs` yields an unweighted multiplicative `2`-spanner of `G` (`main.tex:145, 187`). -/
theorem isUnweightedMultSpanner_two_of_kpInvariant [Finite V] {G Hs Hu : SimpleGraph V}
    (hInv : KPInvariant G Hs Hu) :
    IsUnweightedMultSpanner G 2 (Hs ⊔ Hu) := by
  obtain ⟨hHsG, hHuG, hcov⟩ := hInv
  refine isUnweightedMultSpanner_two_of_forall_mem_or_covered (sup_le hHsG hHuG) fun u v hGuv ↦ ?_
  rcases hcov u v hGuv with hHs | hHu | hC
  · exact Or.inl ((SimpleGraph.sup_adj ..).mpr (Or.inl hHs))
  · exact Or.inl ((SimpleGraph.sup_adj ..).mpr (Or.inr hHu))
  · exact adj_or_isCoveredEdge_mono (le_sup_left : Hs ≤ Hs ⊔ Hu) (Or.inr hC)

/-- **Complete-graph optimality of a star (`main.tex:354`)**: on the complete graph `⊤` on
`n ≥ 2` vertices, the star centered at any vertex `w` is a sparsest unweighted `2`-spanner with
size `n - 1`. -/
theorem isSparsestSpanner_star_completeGraph [Fintype V] (w : V) (hV : 2 ≤ Fintype.card V) :
    let S := starGraph w { u : V | u ≠ w }
    IsSparsestSpanner (⊤ : SimpleGraph V) (fun _ ↦ 1) 2 S ∧
      spannerSize S = Fintype.card V - 1 := by
  classical
  let S := starGraph w { u : V | u ≠ w }
  have hS_span : IsWeightedMultSpanner (⊤ : SimpleGraph V) (fun _ ↦ 1) 2 S := by
    rw [isWeightedMultSpanner_const_one_iff]
    refine isUnweightedMultSpanner_two_of_forall_mem_or_covered le_top fun u v huv ↦ ?_
    by_cases hu : u = w
    · subst hu
      exact Or.inl (Or.inl ⟨rfl, huv.symm, huv.symm⟩)
    · by_cases hv : v = w
      · subst hv
        exact Or.inl (Or.inr ⟨rfl, hu, hu⟩)
      · have hnotS : ¬ S.Adj u v := by
          rintro (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩)
          · exact hu rfl
          · exact hv rfl
        refine Or.inr ⟨huv, hnotS, w, hu, Ne.symm hv, ?_, ?_⟩
        · exact Or.inr ⟨rfl, hu, hu⟩
        · exact Or.inl ⟨rfl, hv, hv⟩
  have hS_size : spannerSize S = Fintype.card V - 1 := by
    rw [spannerSize_eq_card_edgeFinset]
    have hbij : S.edgeFinset = (Finset.univ.erase w).image (fun u ↦ s(w, u)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [S, SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Sym2.eq_iff]
        rw [SimpleGraph.mem_edgeSet, starGraph_adj]
        constructor
        · rintro (⟨rfl, hy, _⟩ | ⟨rfl, hx, _⟩)
          · exact ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, hu, hu⟩
          · exact Or.inr ⟨rfl, hu, hu⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    · intro a _ b _ hab
      rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  have htop_conn : (⊤ : SimpleGraph V).Connected := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact SimpleGraph.connected_top
  have htop_ne : (⊤ : SimpleGraph V).edgeSet.Nonempty := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    exact ⟨s(u, v), huv⟩
  refine ⟨isSparsestSpanner_iff.mpr ⟨hS_span, fun H' hH' ↦ ?_⟩, hS_size⟩
  rw [spannerSparseness_le_iff htop_ne, hS_size]
  exact card_sub_one_le_spannerSize_of_connected htop_conn hH'

end KP

end Papers.arxiv_2107_02018
