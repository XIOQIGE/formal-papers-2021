module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2106_14169.ReductionRules
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD

/-!
# CSR Word-RAM Representation of Undirected Blue-Red Graphs

This module provides the compressed-sparse-row (CSR) word-RAM encoding of undirected simple
graphs equipped with a blue-red vertex bipartition `(V_b, V_r)`, shared by both the linear-time
isolated/pendant reduction algorithm (Lemma 3.3, `main.tex:766-769`) and the `O(n log n + m)`
greedy `2`-approximate reduction algorithm (Lemma 3.5, `main.tex:823-851`).

## Main definitions

* `Papers.arxiv_2106_14169.CSRBlueRedGraph`: undirected simple graph on `Fin n` given by
  duplicate-free, loopless, symmetric adjacency lists and a boolean blue-vertex indicator.
* `Papers.arxiv_2106_14169.CSRBlueRedGraph.toSimpleGraph`,
  `Papers.arxiv_2106_14169.CSRBlueRedGraph.toBlueRedGraph`: canonical bridge to Mathlib
  `SimpleGraph (Fin n)` and `BlueRedGraph (Fin n)`.
* `Papers.arxiv_2106_14169.CSRBlueRedGraph.encodeCSR`: word-list encoding
  `[n, 2m, off 0, …, off n] ++ edges ++ blueFlags`.

## Main results

* `Papers.arxiv_2106_14169.CSRBlueRedGraph.degree_toSimpleGraph_eq_length`,
  `Papers.arxiv_2106_14169.CSRBlueRedGraph.twoM_eq_two_mul_m`: exact correspondence between
  CSR degree/arc counts and Mathlib `SimpleGraph` degree/edge counts.
* `Papers.arxiv_2106_14169.CSRBlueRedGraph.csrAt_init`,
  `Papers.arxiv_2106_14169.CSRBlueRedGraph.init_blue`,
  `Papers.arxiv_2106_14169.CSRBlueRedGraph.init_zero_past`: initial memory readback lemmas for
  `Cslib.WordRAM.Data.init G.encodeCSR`.
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-- An undirected simple graph on `Fin n` represented by CSR adjacency lists together with a
boolean blue-vertex indicator (`true` for `V_b`, `false` for `V_r`). -/
structure CSRBlueRedGraph where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Adjacency lists `adj u` for each vertex `u : Fin n`. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list has no duplicate entries. -/
  nodup : ∀ u, (adj u).Nodup
  /-- No self-loops. -/
  loopless : ∀ u, u ∉ adj u
  /-- Undirected symmetry: `v ∈ adj u ↔ u ∈ adj v`. -/
  symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v
  /-- Blue-red bipartition indicator: `blue u = true` iff `u ∈ V_b`. -/
  blue : Fin n → Bool

namespace CSRBlueRedGraph

/-- Underlying Mathlib `SimpleGraph (Fin G.n)`. -/
@[expose] def toSimpleGraph (G : CSRBlueRedGraph) : SimpleGraph (Fin G.n) where
  Adj u v := v ∈ G.adj u
  symm := ⟨fun u v h => (G.symm u v).mp h⟩
  loopless := ⟨fun u h => G.loopless u h⟩

instance instDecidableRelAdj (G : CSRBlueRedGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ G.adj u))

/-- Underlying `BlueRedGraph (Fin G.n)` with `V_b = {v | G.blue v = true}`. -/
@[expose] def toBlueRedGraph (G : CSRBlueRedGraph) : BlueRedGraph (Fin G.n) :=
  BlueRedGraph.ofBlue G.toSimpleGraph (Finset.univ.filter fun v => G.blue v = true)

instance instDecidableRelToBlueRedAdj (G : CSRBlueRedGraph) :
    DecidableRel G.toBlueRedGraph.graph.Adj :=
  G.instDecidableRelAdj

theorem toSimpleGraph_adj (G : CSRBlueRedGraph) {u v : Fin G.n} :
    G.toSimpleGraph.Adj u v ↔ v ∈ G.adj u := Iff.rfl

@[simp]
theorem toBlueRedGraph_graph (G : CSRBlueRedGraph) :
    G.toBlueRedGraph.graph = G.toSimpleGraph := rfl

theorem toBlueRedGraph_blue (G : CSRBlueRedGraph) :
    G.toBlueRedGraph.blue = Finset.univ.filter fun v => G.blue v = true := rfl

theorem toBlueRedGraph_red (G : CSRBlueRedGraph) :
    G.toBlueRedGraph.red = Finset.univ \ (Finset.univ.filter fun v => G.blue v = true) := rfl

theorem mem_toBlueRedGraph_blue (G : CSRBlueRedGraph) (v : Fin G.n) :
    v ∈ G.toBlueRedGraph.blue ↔ G.blue v = true := by
  simp [toBlueRedGraph_blue]

theorem neighborFinset_toSimpleGraph (G : CSRBlueRedGraph) (u : Fin G.n) :
    G.toSimpleGraph.neighborFinset u = (G.adj u).toFinset := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  rfl

theorem degree_toSimpleGraph_eq_length (G : CSRBlueRedGraph) (u : Fin G.n) :
    G.toSimpleGraph.degree u = (G.adj u).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_toSimpleGraph,
    List.toFinset_card_of_nodup (G.nodup u)]

/-- Total directed arc count `∑ u, (G.adj u).length = 2 * |E(G)|`. -/
@[expose] def twoM (G : CSRBlueRedGraph) : ℕ := csrOffset G.adj G.n

theorem twoM_eq_csrOffset (G : CSRBlueRedGraph) : G.twoM = csrOffset G.adj G.n := rfl

/-- Undirected edge count `m = |E(G)|`. -/
@[expose] def m (G : CSRBlueRedGraph) : ℕ := G.toSimpleGraph.edgeFinset.card

theorem twoM_eq_sum_lengths (G : CSRBlueRedGraph) :
    G.twoM = ∑ u : Fin G.n, (G.adj u).length := by
  rw [twoM, csrOffset_eq_outDegreeSum]
  unfold Cslib.Algorithms.Lean.DFS.outDegreeSum
  rw [← Fin.sum_univ_def]

/-- Exact handshaking identity: `twoM = 2 * m = 2 * |E(G)|`. -/
theorem twoM_eq_two_mul_m (G : CSRBlueRedGraph) : G.twoM = 2 * G.m := by
  rw [twoM_eq_sum_lengths, m, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (G.degree_toSimpleGraph_eq_length u).symm

theorem isIsolated_iff (G : CSRBlueRedGraph) (u : Fin G.n) :
    G.toSimpleGraph.IsIsolated u ↔ (G.adj u).length = 0 := by
  rw [← G.degree_toSimpleGraph_eq_length, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [SimpleGraph.IsIsolated]

theorem isPendant_iff (G : CSRBlueRedGraph) (u : Fin G.n) :
    IsPendant G.toSimpleGraph u ↔ (G.adj u).length = 1 := by
  rw [Papers.arxiv_2106_14169.isPendant_iff, G.degree_toSimpleGraph_eq_length]

theorem secondNeighborhoodSum_eq_list_sum (G : CSRBlueRedGraph) (v : Fin G.n) :
    secondNeighborhoodSum G.toSimpleGraph v =
      ((G.adj v).map fun u => (G.adj u).length).sum := by
  rw [secondNeighborhoodSum_eq_sum, G.neighborFinset_toSimpleGraph,
    List.sum_toFinset _ (G.nodup v)]
  congr 1
  exact List.map_congr_left fun u _ => G.degree_toSimpleGraph_eq_length u

/-- **CSR word-list encoding** of `G(V_b, V_r)`:
`[n, 2m, off 0, …, off n] ++ arcs ++ blueFlags`, of total length `2 * n + 2 * m + 3`. -/
@[expose] def encodeCSR (G : CSRBlueRedGraph) : List ℕ :=
  G.n :: G.twoM ::
    ((List.range (G.n + 1)).map (csrOffset G.adj) ++
      ((List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val) ++
      (List.finRange G.n).map fun u => (G.blue u).toNat)

/-- Offset array base address in `Data.init G.encodeCSR`. -/
abbrev offBase : ℕ := 3

/-- Edge array base address in `Data.init G.encodeCSR`. -/
abbrev edgeBase (n : ℕ) : ℕ := 4 + n

/-- Blue-flag array base address in `Data.init G.encodeCSR`. -/
abbrev blueBase (n twoM : ℕ) : ℕ := 4 + n + twoM

/-- First zero-initialized scratch address past `Data.init G.encodeCSR`. -/
abbrev workBase (n twoM : ℕ) : ℕ := 4 + n + twoM + n

theorem workBase_eq (n twoM : ℕ) : workBase n twoM = 4 + n + twoM + n := rfl

/-- Replace the blue-vertex indicator of a `CSRBlueRedGraph`, keeping `n` and `adj` unchanged. -/
@[expose] def withBlue (G : CSRBlueRedGraph) (b : Fin G.n → Bool) : CSRBlueRedGraph where
  n := G.n
  adj := G.adj
  blue := b
  nodup := G.nodup
  loopless := G.loopless
  symm := G.symm

theorem toBlueRedGraph_withBlue (G : CSRBlueRedGraph) (b : Fin G.n → Bool) :
    (G.withBlue b).toBlueRedGraph =
      BlueRedGraph.ofBlue G.toSimpleGraph (Finset.univ.filter fun v => b v = true) := rfl

theorem csrOffset_succ_eq (G : CSRBlueRedGraph) (u : Fin G.n) :
    csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
  simpa using csrOffset_succ G.adj u.isLt

theorem csrOffset_succ_le_twoM (G : CSRBlueRedGraph) (u : Fin G.n) :
    csrOffset G.adj (u.val + 1) ≤ G.twoM :=
  csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)

theorem csrOffset_add_lt_twoM (G : CSRBlueRedGraph) (u : Fin G.n) {k : ℕ}
    (hk : k < (G.adj u).length) :
    csrOffset G.adj u.val + k < G.twoM := by
  have h1 := G.csrOffset_succ_eq u
  have h2 := G.csrOffset_succ_le_twoM u
  omega

private theorem length_flatMap_take {N : ℕ} (adj : Fin N → List (Fin N)) (u : ℕ) :
    (((List.finRange N).take u).flatMap fun v => (adj v).map Fin.val).length =
      csrOffset adj u := by
  simp [csrOffset, List.length_flatMap]

private theorem length_arcs (G : CSRBlueRedGraph) :
    ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val).length = G.twoM := by
  have h := length_flatMap_take G.adj G.n
  rwa [List.take_of_length_le (by simp)] at h

private theorem getElem?_arcs {N : ℕ} (adj : Fin N → List (Fin N)) (u : Fin N) (k : ℕ)
    (hk : k < (adj u).length) :
    ((List.finRange N).flatMap fun v => (adj v).map Fin.val)[csrOffset adj u.val + k]? =
      some ((adj u)[k]).val := by
  have hsplit : List.finRange N =
      (List.finRange N).take u.val ++ u :: (List.finRange N).drop (u.val + 1) := by
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [length_flatMap_take]; omega), length_flatMap_take,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hk)]
  simp [hk]

theorem length_encodeCSR (G : CSRBlueRedGraph) :
    G.encodeCSR.length = 2 * G.n + G.twoM + 3 := by
  simp only [encodeCSR, List.length_cons, List.length_append, List.length_map,
    List.length_range, List.length_finRange, length_arcs]
  omega

theorem encodeCSR_withBlue (G : CSRBlueRedGraph) (b : Fin G.n → Bool) :
    (G.withBlue b).encodeCSR =
      G.encodeCSR.take (G.encodeCSR.length - G.n) ++
        (List.finRange G.n).map (fun v => (b v).toNat) := by
  have hlen : G.encodeCSR.length = 2 * G.n + G.twoM + 3 := G.length_encodeCSR
  let pref := G.n :: G.twoM ::
    ((List.range (G.n + 1)).map (csrOffset G.adj) ++
      (List.finRange G.n).flatMap (fun v => (G.adj v).map Fin.val))
  have hpref_len : pref.length = G.n + G.twoM + 3 := by
    simp only [pref, List.length_cons, List.length_append, List.length_map,
      List.length_range, G.length_arcs]
    omega
  have hG : G.encodeCSR = pref ++ (List.finRange G.n).map (fun v => (G.blue v).toNat) := by
    simp only [encodeCSR, pref, List.cons_append, List.append_assoc]
  have hGb : (G.withBlue b).encodeCSR = pref ++ (List.finRange G.n).map (fun v => (b v).toNat) := by
    simp only [encodeCSR, withBlue, twoM, pref, List.cons_append, List.append_assoc]
  rw [hGb, hlen, show 2 * G.n + G.twoM + 3 - G.n = pref.length by omega, hG, List.take_left]

theorem init_n (G : CSRBlueRedGraph) {r : ℕ} :
    (Data.init G.encodeCSR : Data r).mem 1 = G.n := by
  simp [Data.init_mem_succ, encodeCSR]

theorem init_twoM (G : CSRBlueRedGraph) {r : ℕ} :
    (Data.init G.encodeCSR : Data r).mem 2 = G.twoM := by
  simp [Data.init_mem_succ, encodeCSR]

/-- The CSR input installs `G.adj` at `offBase = 3` and `edgeBase G.n = 4 + G.n`. -/
theorem csrAt_init (G : CSRBlueRedGraph) {r : ℕ} :
    CSRAt G.adj offBase (edgeBase G.n) (Data.init G.encodeCSR : Data r).mem := by
  have hoffs : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
  have harcs : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val).length = G.twoM :=
    G.length_arcs
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · have hadr : offBase + u = (u + 2) + 1 := by simp [offBase]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeCSR, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [hoffs, harcs]; omega),
      List.getElem?_append_left (by rw [hoffs]; omega)]
    simp [Nat.lt_succ_of_le hu]
  · have hlt : csrOffset G.adj u.val + k < G.twoM := by
      have h1 : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
        simpa using csrOffset_succ G.adj u.isLt
      have h2 := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
      unfold twoM; omega
    have hadr : edgeBase G.n + csrOffset G.adj u.val + k =
        (G.n + 1 + (csrOffset G.adj u.val + k) + 2) + 1 := by simp [edgeBase]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeCSR, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_append, hoffs, harcs]; omega),
      List.getElem?_append_right (by rw [hoffs]; omega), hoffs, Nat.add_sub_cancel_left,
      getElem?_arcs G.adj u k hk]
    rfl

theorem init_blue (G : CSRBlueRedGraph) {r : ℕ} (u : Fin G.n) :
    (Data.init G.encodeCSR : Data r).mem (blueBase G.n G.twoM + u.val) = (G.blue u).toNat := by
  have hoffs : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
  have harcs : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val).length = G.twoM :=
    G.length_arcs
  have hadr : blueBase G.n G.twoM + u.val = (G.n + 1 + G.twoM + u.val + 2) + 1 := by
    simp [blueBase]; omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [encodeCSR, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_append, hoffs, harcs]; omega),
    List.length_append, hoffs, harcs]
  have hidx : G.n + 1 + G.twoM + u.val - (G.n + 1 + G.twoM) = u.val := by omega
  rw [hidx]
  simp [u.isLt]

/-- All memory addresses at or past `workBase G.n G.twoM` start at `0`. -/
theorem init_zero_past (G : CSRBlueRedGraph) {r : ℕ} {a : ℕ}
    (ha : workBase G.n G.twoM ≤ a) :
    (Data.init G.encodeCSR : Data r).mem a = 0 := by
  dsimp only [workBase] at ha
  cases a with
  | zero => omega
  | succ k =>
    rw [Data.init_mem_succ]
    exact List.getD_eq_default G.encodeCSR 0 (by rw [G.length_encodeCSR]; omega)

/-- Any word width admitting `workBase G.n G.twoM` fits the entire CSR input encoding. -/
theorem inputFits_encodeCSR (G : CSRBlueRedGraph) {w B : ℕ}
    (hB : workBase G.n G.twoM ≤ B) (hfit : Fits w B) :
    InputFits w G.encodeCSR := by
  dsimp only [workBase] at hB
  refine ⟨hfit.of_le (by rw [G.length_encodeCSR]; omega), fun v hv => ?_⟩
  simp only [encodeCSR, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap] at hv
  rcases hv with rfl | rfl | ((⟨a, ha, rfl⟩ | ⟨u, -, e, -, rfl⟩) | ⟨u, -, rfl⟩)
  · exact hfit.of_le (by omega)
  · exact hfit.of_le (by omega)
  · have := csrOffset_mono G.adj (by omega : a ≤ G.n)
    exact hfit.of_le (by unfold twoM at hB; omega)
  · have := e.isLt
    exact hfit.of_le (by omega)
  · cases G.blue u
    · exact hfit.of_le (Nat.zero_le _)
    · exact hfit.of_le (by simp; omega)

end CSRBlueRedGraph

/-- Potential-function loop execution rule for amortized Word-RAM bounds: if each iteration
satisfying `cond` executes `body` in `t` instructions while decreasing the potential `Φ` by at
least `t + 2`, then the entire loop terminates within `Φ x + 2` instructions. -/
theorem execWithin_loop_potential {B : Basis} {r w : ℕ}
    {cond : Cond r} {body : Code B r}
    (I : Data r → Prop) (Φ : Data r → ℕ)
    (hstep : ∀ x, I x → cond.Holds x →
      ∃ y t, ExecWithin w body x y t ∧ I y ∧ Φ y + (t + 2) ≤ Φ x) :
    ∀ x, I x → ∃ y, ExecWithin w (.loop cond body) x y (Φ x + 2) ∧ I y ∧ ¬ cond.Holds y := by
  intro x hx
  suffices ∀ n x, Φ x = n → I x →
      ∃ y, ExecWithin w (.loop cond body) x y (Φ x + 2) ∧ I y ∧ ¬ cond.Holds y from
    this (Φ x) x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hΦ hI
    by_cases hc : cond.Holds x
    · obtain ⟨y, t, hbody, hIy, hdrop⟩ := hstep x hI hc
      have hlt : Φ y < n := by omega
      obtain ⟨z, hloop, hIz, hstop⟩ := ih (Φ y) hlt y rfl hIy
      refine ⟨z, ?_, hIz, hstop⟩
      exact (ExecWithin.loop_iter hc hbody hloop).mono (by omega)
    · exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hI, hc⟩

end Papers.arxiv_2106_14169
