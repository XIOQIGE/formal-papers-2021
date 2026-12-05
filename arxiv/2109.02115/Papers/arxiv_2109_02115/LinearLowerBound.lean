module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Query Lower Bounds for Connectivity (Section 6)

This module formalizes Section 6 of Arinta Auza and Troy Lee,
*"On the query complexity of connectivity with global queries"* (`arXiv:2109.02115`):

1. **Linear query model and certificate complexity (Section 6.1)**:
   Defines `conProblem`, `minCutProblem`, `linearOracle`, `detLinearComplexity`
   ($D_{\mathrm{lin}}$), `zeroErrorLinearComplexity` ($R_{0,\mathrm{lin}}$), `minCutCert`,
   `conCert`, `atLeastCert`, `universalCutIncidenceMatrix` ($M_n$), and `cutRank`.
2. **Certificate lower bound and LP duality characterization**:
   * **Lemma 18 (`lem_R0`)**: $R_{0,\mathrm{lin}}(\mathrm{MINCUT}) \ge \mathrm{mincut\text{-}cert}$
     and $R_{0,\mathrm{lin}}(\mathrm{CON}) \ge \mathrm{con\text{-}cert}(G)$.
   * **Lemma 20 (`lem_gencert`)**: Sandwich inequality between `atLeastCert G G.minCut` and
     `minCutCert G`, plus `conCert G = ⨅ τ, atLeastCert G τ` for connected $G$
     (via LP attainment `Matrix.exists_isLeast_of_bddBelow`).
   * **Remark (`cutRank_eq_restricted`)**: Equivalence between full-edge and support-edge cut rank.
   * **Theorem 23 (`thm_rkequiv`)**: `atLeastCert G τ = cutRank G τ` for $0 \le \tau \le \lambda(G)$
     (via affine Farkas `Matrix.exists_dual_le_of_forall_le` and rank factorization
     `Matrix.rank_le_iff_exists_eq_mul`).
   * **Corollary 24 (`cor_rk`)**: Cut-rank characterization of `minCutCert` and `conCert`.
3. **Application to connectivity (Section 6.2)**:
   * **Theorem 25 (`thm_cycle_cert`)**: For every even $n \ge 2$, the unit-weight cycle $C_n$
     satisfies $\mathrm{con\text{-}cert}(C_n) \ge n / 4$ (in fact $\ge n / 2$ via strict row
     diagonal dominance).
   * **Corollary 26 (`cor_lin_low`)**: $R_{0,\mathrm{lin}}(\mathrm{CON}) \ge n / 4$ for every
     $n \ge 2$ (and via $C_n$ for every even $n \ge 2$).

## Main definitions

* `Papers.arxiv_2109_02115.conProblem`, `Papers.arxiv_2109_02115.minCutProblem`
* `Papers.arxiv_2109_02115.linearOracle`
* `Papers.arxiv_2109_02115.detLinearComplexity`
* `Papers.arxiv_2109_02115.zeroErrorLinearComplexity`
* `Papers.arxiv_2109_02115.minCutCert`, `Papers.arxiv_2109_02115.conCert`,
  `Papers.arxiv_2109_02115.atLeastCert`
* `Papers.arxiv_2109_02115.universalCutIncidenceMatrix`, `Papers.arxiv_2109_02115.cutRank`
* `Papers.arxiv_2109_02115.cycleGraph`

## Main results

* `Papers.arxiv_2109_02115.lem_R0` — Lemma 18 (`lem:R0`)
* `Papers.arxiv_2109_02115.lem_gencert` — Lemma 20 (`lem:gencert`)
* `Papers.arxiv_2109_02115.cutRank_eq_restricted` — Section 6.1 Remark
* `Papers.arxiv_2109_02115.thm_rkequiv` — Theorem 23 (`thm:rkequiv`)
* `Papers.arxiv_2109_02115.cor_rk` — Corollary 24 (`cor:rk`)
* `Papers.arxiv_2109_02115.thm_cycle_cert` — Theorem 25 (`thm:cycle_cert`)
* `Papers.arxiv_2109_02115.cor_lin_low` — Corollary 26 (`cor:lin_low`)
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Matrix WeightedGraph
open scoped ENNReal

/-! ### Section 6.1: Linear query problems, complexities, and certificates -/

/-- **Definition 16 (`CON`, `main.tex:681-684`)**: Given an $n$-vertex weighted undirected graph
$G = (V, w)$, decide whether $\lambda(G) > 0$. -/
noncomputable def conProblem {n : ℕ} (G : WeightedGraph (Fin n)) : Bool :=
  @decide (0 < G.minCut) (Classical.propDecidable _)

theorem conProblem_eq_true_iff {n : ℕ} (G : WeightedGraph (Fin n)) :
    conProblem G = true ↔ 0 < G.minCut := by
  classical
  simp [conProblem]

/-- **Definition 16 (`MINCUT`, `main.tex:681-684`)**: Given an $n$-vertex weighted undirected graph
$G = (V, w)$, output its minimum cut weight $\lambda(G)$. -/
noncomputable def minCutProblem {n : ℕ} (G : WeightedGraph (Fin n)) : ℝ :=
  G.minCut

/-- Linear query oracle for an $n$-vertex weighted graph $G$: given
$x \in \mathbb{R}^{\binom{n}{2}}$, returns the inner product $\langle x, w \rangle$. -/
def linearOracle {n : ℕ} (G : WeightedGraph (Fin n)) (x : EdgeSlot (Fin n) → ℝ) : ℝ :=
  x ⬝ᵥ G.weight

theorem linearOracle_apply {n : ℕ} (G : WeightedGraph (Fin n)) (x : EdgeSlot (Fin n) → ℝ) :
    linearOracle G x = x ⬝ᵥ G.weight := by
  rfl

/-- A deterministic linear query tree `t` correctly solves `f` on all $n$-vertex weighted graphs. -/
def SolvesDetLinear {n : ℕ} {O : Type*} (f : WeightedGraph (Fin n) → O)
    (t : QueryTree (EdgeSlot (Fin n) → ℝ) ℝ O) : Prop :=
  ∀ G : WeightedGraph (Fin n), t.eval (linearOracle G) = f G

/-- Worst-case query cost of a deterministic linear query tree over all $n$-vertex graphs. -/
noncomputable def detLinearWorstCost {n : ℕ} {O : Type*}
    (t : QueryTree (EdgeSlot (Fin n) → ℝ) ℝ O) : ℝ≥0∞ :=
  ⨆ G : WeightedGraph (Fin n), (t.cost (linearOracle G) : ℝ≥0∞)

/-- Deterministic linear query complexity $D_{\mathrm{lin}}(f)$ (`main.tex:686-689`). -/
noncomputable def detLinearComplexity {n : ℕ} {O : Type*}
    (f : WeightedGraph (Fin n) → O) : ℝ≥0∞ :=
  ⨅ (t : QueryTree (EdgeSlot (Fin n) → ℝ) ℝ O) (_ : SolvesDetLinear f t), detLinearWorstCost t

/-- A zero-error randomized linear query algorithm for `f` is a probability distribution over
deterministic linear query trees that each correctly solve `f` (`main.tex:691-695`). -/
def SolvesZeroErrorLinear {n : ℕ} {O : Type*} (f : WeightedGraph (Fin n) → O)
    (alg : RandQueryAlg (EdgeSlot (Fin n) → ℝ) ℝ O) : Prop :=
  ∀ t ∈ alg.support, SolvesDetLinear f t

/-- Worst-case expected query cost of a zero-error randomized linear query algorithm. -/
noncomputable def zeroErrorLinearWorstCost {n : ℕ} {O : Type*}
    (alg : RandQueryAlg (EdgeSlot (Fin n) → ℝ) ℝ O) : ℝ≥0∞ :=
  ⨆ G : WeightedGraph (Fin n), alg.expectedCost (linearOracle G)

/-- Zero-error randomized linear query complexity $R_{0,\mathrm{lin}}(f)$ (`main.tex:691-695`). -/
noncomputable def zeroErrorLinearComplexity {n : ℕ} {O : Type*}
    (f : WeightedGraph (Fin n) → O) : ℝ≥0∞ :=
  ⨅ (alg : RandQueryAlg (EdgeSlot (Fin n) → ℝ) ℝ O) (_ : SolvesZeroErrorLinear f alg),
    zeroErrorLinearWorstCost alg

theorem zeroErrorLinearComplexity_le_detLinearComplexity {n : ℕ} {O : Type*}
    (f : WeightedGraph (Fin n) → O) :
    zeroErrorLinearComplexity f ≤ detLinearComplexity f := by
  refine le_iInf₂ fun t ht => ?_
  have hsol : SolvesZeroErrorLinear f (PMF.pure t) := by
    intro t' ht'
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht'
    exact ht' ▸ ht
  refine le_trans (iInf₂_le (PMF.pure t) hsol) ?_
  refine iSup_le fun G => ?_
  have hcost : RandQueryAlg.expectedCost (PMF.pure t) (linearOracle G) =
      (t.cost (linearOracle G) : ℝ≥0∞) := by
    rw [RandQueryAlg.expectedCost_eq_tsum, tsum_eq_single t]
    · simp
    · intro t' ht'
      simp [PMF.pure_apply, ht']
  rw [hcost]
  exact le_iSup (fun G' : WeightedGraph (Fin n) => (t.cost (linearOracle G') : ℝ≥0∞)) G

/-- **Trivial full-recovery upper bound**: querying all $\binom{n}{2}$ standard basis edge vectors
recovers any $n$-vertex weighted graph, witnessing non-vacuity and finiteness of
`detLinearComplexity` and `zeroErrorLinearComplexity`. -/
theorem detLinearComplexity_le_card_edgeSlot {n : ℕ} {O : Type*} [Nonempty O]
    (f : WeightedGraph (Fin n) → O) :
    detLinearComplexity f ≤ (Fintype.card (EdgeSlot (Fin n)) : ℝ≥0∞) := by
  classical
  let slots : List (EdgeSlot (Fin n)) := (Finset.univ : Finset (EdgeSlot (Fin n))).toList
  have hnodup : slots.Nodup := Finset.nodup_toList _
  have hlen : slots.length = Fintype.card (EdgeSlot (Fin n)) := Finset.length_toList _
  let decode (ans : List ℝ) : O :=
    if h : ∃ G : WeightedGraph (Fin n), slots.map (fun e => G.weight e) = ans then
      f h.choose
    else Classical.arbitrary O
  let tree : QueryTree (EdgeSlot (Fin n) → ℝ) ℝ O :=
    QueryTree.nonAdaptive (slots.map fun e => Pi.single e (1 : ℝ)) decode
  have hsingle : ∀ (G : WeightedGraph (Fin n)) (e : EdgeSlot (Fin n)),
      linearOracle G (Pi.single e (1 : ℝ)) = G.weight e := by
    intro G e
    simp [linearOracle, dotProduct, Pi.single_apply]
  have hsol : SolvesDetLinear f tree := by
    intro G
    rw [QueryTree.eval_nonAdaptive]
    have hmap : (slots.map fun e => Pi.single e (1 : ℝ)).map (linearOracle G) =
        slots.map (fun e => G.weight e) := by
      rw [List.map_map]
      refine List.map_congr_left fun e _ => hsingle G e
    rw [hmap]
    have hex : ∃ G' : WeightedGraph (Fin n),
        slots.map (fun e => G'.weight e) = slots.map (fun e => G.weight e) := ⟨G, rfl⟩
    simp only [decode, hex, ↓reduceDIte]
    have hEq : hex.choose = G := by
      ext e
      have hmem : e ∈ slots := Finset.mem_toList.mpr (Finset.mem_univ e)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hspec := congrArg (fun l => l[i]?) hex.choose_spec
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.some.injEq] at hspec
      exact hspec
    rw [hEq]
  refine le_trans (iInf₂_le tree hsol) (iSup_le fun G => ?_)
  have hcost := QueryTree.cost_le_of_costLe
    (QueryTree.costLe_nonAdaptive (slots.map fun e => Pi.single e (1 : ℝ)) decode) (linearOracle G)
  rw [List.length_map, hlen] at hcost
  exact_mod_cast hcost

/-! ### Certificate complexity (Definitions 17 & 19) and Lemma 18 -/

/-- A $k \times \binom{n}{2}$ matrix $A$ is a *minimum-cut certificate* for $G$ if
$A w = A w' \implies \lambda(G) = \lambda(G')$ (`main.tex:698-702`). -/
def IsMinCutCert {n k : ℕ} (G : WeightedGraph (Fin n))
    (A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ) : Prop :=
  ∀ G' : WeightedGraph (Fin n), A *ᵥ G.weight = A *ᵥ G'.weight → G.minCut = G'.minCut

/-- A $k \times \binom{n}{2}$ matrix $A$ is a *connectivity certificate* for $G$ if
$A w = A w' \implies (\lambda(G') > 0 \iff \lambda(G) > 0)$ (`main.tex:704-707`). -/
def IsConCert {n k : ℕ} (G : WeightedGraph (Fin n))
    (A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ) : Prop :=
  ∀ G' : WeightedGraph (Fin n), A *ᵥ G.weight = A *ᵥ G'.weight → (0 < G'.minCut ↔ 0 < G.minCut)

/-- A $k \times \binom{n}{2}$ matrix $A$ is an *at-least-$\tau$ certificate* for $G$ if
$A w = A w' \implies \lambda(G') \ge \tau$ (`main.tex:743-746`). -/
def IsAtLeastCert {n k : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ)
    (A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ) : Prop :=
  ∀ G' : WeightedGraph (Fin n), A *ᵥ G.weight = A *ᵥ G'.weight → τ ≤ G'.minCut

/-- Every graph has an identity certificate of size $\binom{n}{2}$ determining $w$ uniquely. -/
private theorem exists_id_cert (n : ℕ) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ),
      ∀ G G' : WeightedGraph (Fin n), A *ᵥ G.weight = A *ᵥ G'.weight → G = G' := by
  classical
  let eFin := Fintype.equivFin (EdgeSlot (Fin n))
  let A : Matrix (Fin (Fintype.card (EdgeSlot (Fin n)))) (EdgeSlot (Fin n)) ℝ :=
    fun i e => if eFin e = i then 1 else 0
  refine ⟨Fintype.card (EdgeSlot (Fin n)), A, fun G G' hEq => ?_⟩
  ext e
  have hi := congrFun hEq (eFin e)
  simp only [Matrix.mulVec, dotProduct, A] at hi
  rw [Finset.sum_eq_single e, Finset.sum_eq_single e] at hi
  · simpa using hi
  · intro e' _ he'
    have hne : eFin e' ≠ eFin e := fun h => he' (eFin.injective h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ e))
  · intro e' _ he'
    have hne : eFin e' ≠ eFin e := fun h => he' (eFin.injective h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ e))

theorem exists_isMinCutCert {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ k : ℕ, ∃ A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ, IsMinCutCert G A := by
  obtain ⟨k, A, hA⟩ := exists_id_cert n
  exact ⟨k, A, fun G' h => by rw [hA G G' h]⟩

theorem exists_isConCert {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ k : ℕ, ∃ A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ, IsConCert G A := by
  obtain ⟨k, A, hA⟩ := exists_id_cert n
  exact ⟨k, A, fun G' h => by rw [hA G G' h]⟩

theorem exists_isAtLeastCert {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    ∃ k : ℕ, ∃ A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ, IsAtLeastCert G τ A := by
  obtain ⟨k, A, hA⟩ := exists_id_cert n
  exact ⟨k, A, fun G' h => by rw [← hA G G' h]; exact hτ⟩

/-- **Definition 17 (`mincut-cert`, `main.tex:698-702`)**: Minimum-cut linear-query certificate
complexity $\mathrm{mincut\text{-}cert}(G)$. -/
noncomputable def minCutCert {n : ℕ} (G : WeightedGraph (Fin n)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isMinCutCert G)

theorem minCutCert_spec {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ A : Matrix (Fin (minCutCert G)) (EdgeSlot (Fin n)) ℝ, IsMinCutCert G A := by
  classical
  exact Nat.find_spec (exists_isMinCutCert G)

theorem minCutCert_le {n k : ℕ} {G : WeightedGraph (Fin n)}
    {A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ} (hA : IsMinCutCert G A) :
    minCutCert G ≤ k := by
  classical
  exact Nat.find_min' (exists_isMinCutCert G) ⟨A, hA⟩

/-- **Definition 17 (`con-cert`, `main.tex:704-707`)**: Connectivity linear-query certificate
complexity $\mathrm{con\text{-}cert}(G)$. -/
noncomputable def conCert {n : ℕ} (G : WeightedGraph (Fin n)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isConCert G)

theorem conCert_spec {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ A : Matrix (Fin (conCert G)) (EdgeSlot (Fin n)) ℝ, IsConCert G A := by
  classical
  exact Nat.find_spec (exists_isConCert G)

theorem conCert_le {n k : ℕ} {G : WeightedGraph (Fin n)}
    {A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ} (hA : IsConCert G A) :
    conCert G ≤ k := by
  classical
  exact Nat.find_min' (exists_isConCert G) ⟨A, hA⟩

/-- **Definition 19 (`at-least-τ-cert`, `main.tex:743-746`)**: Least $k$ admitting a
$k \times \binom{n}{2}$ at-least-$\tau$ certificate for $G$ (totalized to `0` when infeasible). -/
noncomputable def atLeastCert {n : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ) : ℕ :=
  let : Decidable (∃ k : ℕ, ∃ A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ, IsAtLeastCert G τ A) :=
    Classical.propDecidable _
  if h : ∃ k : ℕ, ∃ A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ, IsAtLeastCert G τ A then
    @Nat.find _ (Classical.decPred _) h
  else 0

theorem atLeastCert_spec {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    ∃ A : Matrix (Fin (atLeastCert G τ)) (EdgeSlot (Fin n)) ℝ, IsAtLeastCert G τ A := by
  classical
  have hex := exists_isAtLeastCert G hτ
  have hdef : atLeastCert G τ = Nat.find hex := by
    unfold atLeastCert
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_spec hex

theorem atLeastCert_le {n k : ℕ} {G : WeightedGraph (Fin n)} {τ : ℝ}
    {A : Matrix (Fin k) (EdgeSlot (Fin n)) ℝ} (hA : IsAtLeastCert G τ A) :
    atLeastCert G τ ≤ k := by
  classical
  have hex : ∃ m : ℕ, ∃ B : Matrix (Fin m) (EdgeSlot (Fin n)) ℝ, IsAtLeastCert G τ B :=
    ⟨k, A, hA⟩
  have hdef : atLeastCert G τ = Nat.find hex := by
    unfold atLeastCert
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_min' hex ⟨A, hA⟩

/-- Helper: any deterministic linear query tree solving `f` makes at least as many queries on `G`
as the size of the query matrix induced by its execution path on `G`. -/
private theorem queryPath_matrix {n : ℕ} {O : Type*} (f : WeightedGraph (Fin n) → O)
    (t : QueryTree (EdgeSlot (Fin n) → ℝ) ℝ O) (ht : SolvesDetLinear f t)
    (G : WeightedGraph (Fin n)) :
    ∃ A : Matrix (Fin (t.cost (linearOracle G))) (EdgeSlot (Fin n)) ℝ,
      ∀ G' : WeightedGraph (Fin n), A *ᵥ G.weight = A *ᵥ G'.weight → f G = f G' := by
  let qs := t.queriesOn (linearOracle G)
  have hlen : qs.length = t.cost (linearOracle G) := t.length_queriesOn (linearOracle G)
  let A : Matrix (Fin (t.cost (linearOracle G))) (EdgeSlot (Fin n)) ℝ :=
    fun i => qs.get (Fin.cast hlen.symm i)
  refine ⟨A, fun G' hEq => ?_⟩
  have hag : ∀ q ∈ qs, linearOracle G' q = linearOracle G q := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    have hi := congrFun hEq (Fin.cast hlen i)
    have hidx : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
    simp only [Matrix.mulVec, A, hidx] at hi
    exact hi.symm
  rw [← ht G, ← ht G', t.eval_eq_of_agrees hag]

/-- **Lemma 18 (`lem:R0`, per-algorithm form, `main.tex:711-731`)**: Every zero-error randomized
linear query algorithm for `MINCUT` (resp. `CON`) has expected query count on $G$ at least
`minCutCert G` (resp. `conCert G`). -/
theorem lem_R0_alg {n : ℕ} (G : WeightedGraph (Fin n)) :
    (∀ alg, SolvesZeroErrorLinear (minCutProblem (n := n)) alg →
      (minCutCert G : ℝ≥0∞) ≤ alg.expectedCost (linearOracle G)) ∧
    (∀ alg, SolvesZeroErrorLinear (conProblem (n := n)) alg →
      (conCert G : ℝ≥0∞) ≤ alg.expectedCost (linearOracle G)) := by
  constructor
  · intro alg halg
    rw [RandQueryAlg.expectedCost_eq_tsum]
    calc (minCutCert G : ℝ≥0∞)
        = (∑' t, alg t) * (minCutCert G : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]
      _ = ∑' t, alg t * (minCutCert G : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' t, alg t * (t.cost (linearOracle G) : ℝ≥0∞) := by
          refine tsum_le_tsum (fun t => ?_)
          by_cases hsupp : t ∈ alg.support
          · obtain ⟨A, hA⟩ := queryPath_matrix minCutProblem t (halg t hsupp) G
            have hle : minCutCert G ≤ t.cost (linearOracle G) := minCutCert_le hA
            gcongr
          · have h0 : alg t = 0 := by simpa [PMF.mem_support_iff] using hsupp
            simp [h0]
  · intro alg halg
    rw [RandQueryAlg.expectedCost_eq_tsum]
    calc (conCert G : ℝ≥0∞)
        = (∑' t, alg t) * (conCert G : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]
      _ = ∑' t, alg t * (conCert G : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' t, alg t * (t.cost (linearOracle G) : ℝ≥0∞) := by
          refine tsum_le_tsum (fun t => ?_)
          by_cases hsupp : t ∈ alg.support
          · obtain ⟨A, hA⟩ := queryPath_matrix conProblem t (halg t hsupp) G
            have hcert : IsConCert G A := fun G' hEq => by
              have hbool := hA G' hEq
              rw [← conProblem_eq_true_iff G', ← conProblem_eq_true_iff G, hbool]
            have hle : conCert G ≤ t.cost (linearOracle G) := conCert_le hcert
            gcongr
          · have h0 : alg t = 0 := by simpa [PMF.mem_support_iff] using hsupp
            simp [h0]

/-- **Lemma 18 (`lem:R0`, `main.tex:711-731`)**: For any $n$-vertex weighted graph $G = (V, w)$,
$R_{0,\mathrm{lin}}(\mathrm{MINCUT}) \ge \mathrm{mincut\text{-}cert}(G)$ and
$R_{0,\mathrm{lin}}(\mathrm{CON}) \ge \mathrm{con\text{-}cert}(G)$. -/
theorem lem_R0 {n : ℕ} (G : WeightedGraph (Fin n)) :
    (minCutCert G : ℝ≥0∞) ≤ zeroErrorLinearComplexity (minCutProblem (n := n)) ∧
    (conCert G : ℝ≥0∞) ≤ zeroErrorLinearComplexity (conProblem (n := n)) := by
  have h := lem_R0_alg G
  refine ⟨le_iInf₂ fun alg halg => ?_, le_iInf₂ fun alg halg => ?_⟩
  · exact le_trans (h.1 alg halg) (le_iSup (fun G' => alg.expectedCost (linearOracle G')) G)
  · exact le_trans (h.2 alg halg) (le_iSup (fun G' => alg.expectedCost (linearOracle G')) G)

/-! ### Lemma 20 (`lem:gencert`) via LP attainment -/

private theorem nontrivial_of_minCut_pos {n : ℕ} {G : WeightedGraph (Fin n)}
    (hpos : 0 < G.minCut) : Nontrivial (Fin n) := by
  by_contra hnot
  rw [G.minCut_eq_zero_of_not_nontrivial hnot] at hpos
  exact lt_irrefl 0 hpos

/-- **Lemma 20 (`lem:gencert`, `main.tex:748-781`)**:
1. `atLeastCert G G.minCut ≤ minCutCert G ≤ atLeastCert G G.minCut + 1`.
2. If $G$ is connected ($\lambda(G) > 0$), then
   `conCert G = ⨅ (τ : {t : ℝ // 0 < t ∧ t ≤ G.minCut}), atLeastCert G τ.1`
   (and the infimum is attained by some $0 < \tau \le \lambda(G)$). -/
theorem lem_gencert {n : ℕ} (G : WeightedGraph (Fin n)) :
    atLeastCert G G.minCut ≤ minCutCert G ∧
    minCutCert G ≤ atLeastCert G G.minCut + 1 ∧
    (0 < G.minCut →
      conCert G = ⨅ (τ : {t : ℝ // 0 < t ∧ t ≤ G.minCut}), atLeastCert G τ.1 ∧
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ G.minCut ∧ conCert G = atLeastCert G τ) := by
  refine ⟨?_, ?_, fun hpos => ?_⟩
  · obtain ⟨A, hA⟩ := minCutCert_spec G
    exact atLeastCert_le (A := A) fun G' hEq => le_of_eq (hA G' hEq)
  · by_cases hnt : Nontrivial (Fin n)
    · obtain ⟨A, hA⟩ := atLeastCert_spec G le_rfl
      obtain ⟨S, hS, hSmin⟩ := G.exists_minCut_shore
      let A' : Matrix (Fin (atLeastCert G G.minCut + 1)) (EdgeSlot (Fin n)) ℝ :=
        Fin.cons (cutIndicator S) A
      have hcert : IsMinCutCert G A' := by
        intro G' hEq
        have hrow0 : (A' *ᵥ G.weight) 0 = (A' *ᵥ G'.weight) 0 := congrFun hEq 0
        have hcut : G.cutWeight S = G'.cutWeight S := by
          rw [WeightedGraph.cutWeight_eq_dotProduct, WeightedGraph.cutWeight_eq_dotProduct]
          exact hrow0
        have hrest : A *ᵥ G.weight = A *ᵥ G'.weight := by
          ext i
          exact congrFun hEq i.succ
        have hge : G.minCut ≤ G'.minCut := hA G' hrest
        have hle : G'.minCut ≤ G.minCut := by
          rw [← hSmin, hcut]
          exact G'.minCut_le_cutWeight hS
        linarith
      exact minCutCert_le hcert
    · let A0 : Matrix (Fin 0) (EdgeSlot (Fin n)) ℝ := fun i => Fin.elim0 i
      have hcert0 : IsMinCutCert G A0 := fun G' _ => by
        rw [G.minCut_eq_zero_of_not_nontrivial hnt, G'.minCut_eq_zero_of_not_nontrivial hnt]
      exact le_trans (minCutCert_le hcert0) (Nat.zero_le _)
  · have : Nontrivial (Fin n) := nontrivial_of_minCut_pos hpos
    have hle_all : ∀ τ : {t : ℝ // 0 < t ∧ t ≤ G.minCut}, conCert G ≤ atLeastCert G τ.1 := by
      rintro ⟨τ, hτ0, hτle⟩
      obtain ⟨A, hA⟩ := atLeastCert_spec G hτle
      refine conCert_le (A := A) fun G' hEq => ?_
      have hG'pos : 0 < G'.minCut := lt_of_lt_of_le hτ0 (hA G' hEq)
      exact ⟨fun _ => hpos, fun _ => hG'pos⟩
    obtain ⟨A, hA⟩ := conCert_spec G
    -- For each shore `S`, the LP `min {⟨χ_S, w'⟩ | A w' = A w, w' ≥ 0}` attains a strictly
    -- positive minimum `v_S > 0`.
    have hshore_lp : ∀ S ∈ shores (Fin n),
        ∃ v : ℝ, 0 < v ∧ ∀ G' : WeightedGraph (Fin n),
          A *ᵥ G.weight = A *ᵥ G'.weight → v ≤ G'.cutWeight S := by
      intro S hS
      have hD : ∃ y : EdgeSlot (Fin n) → ℝ, 0 ≤ y ∧ y ᵥ* Aᵀ = A *ᵥ G.weight :=
        ⟨G.weight, fun e => G.weight_nonneg e, by rw [Matrix.vecMul_transpose]⟩
      have hbdd : BddBelow ((· ⬝ᵥ cutIndicator S) ''
          {y : EdgeSlot (Fin n) → ℝ | 0 ≤ y ∧ y ᵥ* Aᵀ = A *ᵥ G.weight}) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨y, ⟨hy0, _⟩, rfl⟩
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hy0 e) (cutIndicator_nonneg S e)
      obtain ⟨v, hv_mem, hv_min⟩ :=
        Matrix.exists_isLeast_of_bddBelow Aᵀ (cutIndicator S) (A *ᵥ G.weight) hD hbdd
      obtain ⟨yStar, ⟨hy0, hyEq⟩, rfl⟩ := hv_mem
      let GStar : WeightedGraph (Fin n) := ⟨yStar, hy0⟩
      have hAGStar : A *ᵥ G.weight = A *ᵥ GStar.weight := by
        simpa [GStar, Matrix.vecMul_transpose] using hyEq.symm
      have hGStar_pos : 0 < GStar.minCut := (hA GStar hAGStar).mpr hpos
      have hv_pos : 0 < yStar ⬝ᵥ cutIndicator S := by
        have hcut : GStar.cutWeight S = yStar ⬝ᵥ cutIndicator S := by
          rw [WeightedGraph.cutWeight_eq_dotProduct, dotProduct_comm]
        rw [← hcut]
        exact lt_of_lt_of_le hGStar_pos
          (GStar.minCut_le_cutWeight (WeightedGraph.mem_shores_iff.mp hS))
      refine ⟨yStar ⬝ᵥ cutIndicator S, hv_pos, fun G' hEq => ?_⟩
      have hG'_feas : G'.weight ∈ {y : EdgeSlot (Fin n) → ℝ | 0 ≤ y ∧ y ᵥ* Aᵀ = A *ᵥ G.weight} :=
        ⟨fun e => G'.weight_nonneg e, by rw [Matrix.vecMul_transpose]; exact hEq.symm⟩
      have hle := hv_min ⟨G'.weight, hG'_feas, rfl⟩
      rw [WeightedGraph.cutWeight_eq_dotProduct, dotProduct_comm (cutIndicator S) G'.weight]
      exact hle
    choose vFun hv_pos hv_le using hshore_lp
    have hshores_ne : (shores (Fin n)).Nonempty := WeightedGraph.shores_nonempty
    let vMin : ℝ :=
      ((shores (Fin n)).attach.image fun S => vFun S.1 S.2).min' (hshores_ne.attach.image _)
    have hvMin_pos : 0 < vMin := by
      rw [Finset.lt_min'_iff]
      rintro _ hmem
      obtain ⟨⟨S, hS⟩, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hv_pos S hS
    let τ : ℝ := min G.minCut vMin
    have hτ0 : 0 < τ := lt_min hpos hvMin_pos
    have hτle : τ ≤ G.minCut := min_le_left _ _
    have hcert_τ : IsAtLeastCert G τ A := by
      intro G' hEq
      rw [WeightedGraph.le_minCut_iff]
      intro S hS
      have hSm : S ∈ shores (Fin n) := WeightedGraph.mem_shores_iff.mpr hS
      have hle1 : τ ≤ vMin := min_le_right _ _
      have hle2 : vMin ≤ vFun S hSm :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨S, hSm⟩, Finset.mem_attach _ _, rfl⟩)
      exact le_trans (le_trans hle1 hle2) (hv_le S hSm G' hEq)
    have hτ_ge : atLeastCert G τ ≤ conCert G := atLeastCert_le hcert_τ
    have hτ_eq : conCert G = atLeastCert G τ :=
      le_antisymm (hle_all ⟨τ, hτ0, hτle⟩) hτ_ge
    refine ⟨?_, τ, hτ0, hτle, hτ_eq⟩
    have : Nonempty {t : ℝ // 0 < t ∧ t ≤ G.minCut} := ⟨⟨τ, hτ0, hτle⟩⟩
    exact le_antisymm (le_ciInf hle_all)
      (le_trans (ciInf_le (OrderBot.bddBelow _) ⟨τ, hτ0, hτle⟩) hτ_ge)

/-! ### Universal cut-edge incidence matrix $M_n$, cut rank (Defs. 21 & 22), and Remark -/

/-- Canonical shores on `Fin n`: non-empty subsets $S \subseteq \mathrm{Fin}\ n$ not containing
the distinguished vertex `0` (`main.tex:786-789`). There are $2^{n-1} - 1$ such shores for
$n \ge 1$ and $0$ for $n = 0$. -/
def canonicalShores (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ ∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∉ S

/-- Subtype of canonical shores indexing the rows of $M_n$. -/
abbrev CanonicalShore (n : ℕ) : Type :=
  {S : Finset (Fin n) // S ∈ canonicalShores n}

theorem canonicalShore_isShore {n : ℕ} (S : CanonicalShore n) : IsShore S.1 := by
  have hmem := (Finset.mem_filter.mp S.2).2
  rw [WeightedGraph.isShore_iff]
  refine ⟨hmem.1, ?_⟩
  intro huniv
  obtain ⟨u, _⟩ := hmem.1
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  exact hmem.2 hn (huniv ▸ Finset.mem_univ (⟨0, hn⟩ : Fin n))

theorem exists_canonicalShore_of_isShore {n : ℕ} {S : Finset (Fin n)} (hS : IsShore S) :
    ∃ S₀ : CanonicalShore n, cutIndicator S₀.1 = cutIndicator S := by
  rw [WeightedGraph.isShore_iff] at hS
  obtain ⟨u, _⟩ := hS.1
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
  · have hne : Sᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
      exact hS.2 hempty
    have hmem : Sᶜ ∈ canonicalShores n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun _ => by simp [h0]⟩
    exact ⟨⟨Sᶜ, hmem⟩, cutIndicator_compl S⟩
  · have hmem : S ∈ canonicalShores n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1, fun _ => h0⟩
    exact ⟨⟨S, hmem⟩, rfl⟩

/-- **Definition 21 (`main.tex:786-789`)**: Universal cut-edge incidence matrix
$M_n \in \{0, 1\}^{(2^{n-1} - 1) \times \binom{n}{2}}$ with $M_n(S, e) = 1$ iff
$e \in \Delta_{K_n}(S)$. -/
def universalCutIncidenceMatrix (n : ℕ) :
    Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ :=
  fun S e => cutIndicator S.1 e

/-- Feasibility condition for Definition 22 (`def:cutrank`, `main.tex:791-804`):
$X \le M_n$ entrywise and $X w \ge \tau$ entrywise. -/
def IsCutRankMatrix {n : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ)
    (X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ) : Prop :=
  (∀ S e, X S e ≤ universalCutIncidenceMatrix n S e) ∧ (∀ S, τ ≤ (X *ᵥ G.weight) S)

theorem exists_isCutRankMatrix {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    ∃ k : ℕ, ∃ X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ,
      IsCutRankMatrix G τ X ∧ X.rank = k := by
  refine ⟨(universalCutIncidenceMatrix n).rank, universalCutIncidenceMatrix n, ⟨?_, ?_⟩, rfl⟩
  · intro S e; exact le_rfl
  · intro S
    have hrow : ((universalCutIncidenceMatrix n) *ᵥ G.weight) S = G.cutWeight S.1 := by
      rw [WeightedGraph.cutWeight_eq_dotProduct]
      rfl
    rw [hrow]
    exact le_trans hτ (G.minCut_le_cutWeight (canonicalShore_isShore S))

/-- **Definition 22 (`def:cutrank`, `main.tex:791-804`)**: The $\tau$-cut-rank
$\tau\text{-cutrk}(G) = \min \{\mathrm{rank}(X) : X \le M_n,\ X w \ge \tau\}$
(totalized to `0` when infeasible). -/
noncomputable def cutRank {n : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ) : ℕ :=
  let : Decidable (∃ k : ℕ, ∃ X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ,
      IsCutRankMatrix G τ X ∧ X.rank = k) := Classical.propDecidable _
  if h : ∃ k : ℕ, ∃ X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ,
      IsCutRankMatrix G τ X ∧ X.rank = k then
    @Nat.find _ (Classical.decPred _) h
  else 0

theorem cutRank_spec {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    ∃ X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ,
      IsCutRankMatrix G τ X ∧ X.rank = cutRank G τ := by
  classical
  have hex := exists_isCutRankMatrix G hτ
  have hdef : cutRank G τ = Nat.find hex := by
    unfold cutRank
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_spec hex

theorem cutRank_le {n : ℕ} {G : WeightedGraph (Fin n)} {τ : ℝ}
    {X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ} (hX : IsCutRankMatrix G τ X) :
    cutRank G τ ≤ X.rank := by
  classical
  have hex : ∃ k : ℕ, ∃ Y : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ,
      IsCutRankMatrix G τ Y ∧ Y.rank = k := ⟨X.rank, X, hX, rfl⟩
  have hdef : cutRank G τ = Nat.find hex := by
    unfold cutRank
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_min' hex ⟨X, hX, rfl⟩

/-- Support edge set of $G$: edge slots $e$ with $w(e) > 0$. -/
noncomputable def supportEdges {n : ℕ} (G : WeightedGraph (Fin n)) : Finset (EdgeSlot (Fin n)) :=
  @Finset.filter _ (fun e => 0 < G.weight e) (Classical.decPred _) Finset.univ

/-- Subtype of support edges of $G$. -/
abbrev SupportEdge {n : ℕ} (G : WeightedGraph (Fin n)) : Type :=
  {e : EdgeSlot (Fin n) // e ∈ supportEdges G}

/-- Column-restricted incidence matrix $\widehat{M}_n$ (`main.tex:815-826`). -/
noncomputable def restrictedCutIncidenceMatrix {n : ℕ} (G : WeightedGraph (Fin n)) :
    Matrix (CanonicalShore n) (SupportEdge G) ℝ :=
  fun S e => universalCutIncidenceMatrix n S e.1

/-- Weight vector $\hat{w}$ restricted to the support edges of $G$. -/
noncomputable def supportWeight {n : ℕ} (G : WeightedGraph (Fin n)) : SupportEdge G → ℝ :=
  fun e => G.weight e.1

/-- Feasibility condition for the column-restricted cut-rank program (`main.tex:818-826`). -/
def IsRestrictedCutRankMatrix {n : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ)
    (Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ) : Prop :=
  (∀ S e, Y S e ≤ restrictedCutIncidenceMatrix G S e) ∧ (∀ S, τ ≤ (Y *ᵥ supportWeight G) S)

theorem exists_isRestrictedCutRankMatrix {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ}
    (hτ : τ ≤ G.minCut) :
    ∃ k : ℕ, ∃ Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ,
      IsRestrictedCutRankMatrix G τ Y ∧ Y.rank = k := by
  refine ⟨(restrictedCutIncidenceMatrix G).rank, restrictedCutIncidenceMatrix G, ⟨?_, ?_⟩, rfl⟩
  · intro S e; exact le_rfl
  · intro S
    have hmul : (restrictedCutIncidenceMatrix G *ᵥ supportWeight G) S = G.cutWeight S.1 := by
      classical
      rw [WeightedGraph.cutWeight_eq_dotProduct]
      change ∑ e : SupportEdge G, cutIndicator S.1 e.1 * G.weight e.1 =
        ∑ e : EdgeSlot (Fin n), cutIndicator S.1 e * G.weight e
      rw [Finset.sum_coe_sort (supportEdges G) (fun e => cutIndicator S.1 e * G.weight e)]
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      have h0 : G.weight e = 0 := by
        have hnot : ¬ 0 < G.weight e := by simpa [supportEdges] using he
        linarith [G.weight_nonneg e]
      simp [h0]
    rw [hmul]
    exact le_trans hτ (G.minCut_le_cutWeight (canonicalShore_isShore S))

/-- Value of the support-edge-restricted cut-rank program (`main.tex:818-826`). -/
noncomputable def restrictedCutRank {n : ℕ} (G : WeightedGraph (Fin n)) (τ : ℝ) : ℕ :=
  let : Decidable (∃ k : ℕ, ∃ Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ,
      IsRestrictedCutRankMatrix G τ Y ∧ Y.rank = k) := Classical.propDecidable _
  if h : ∃ k : ℕ, ∃ Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ,
      IsRestrictedCutRankMatrix G τ Y ∧ Y.rank = k then
    @Nat.find _ (Classical.decPred _) h
  else 0

theorem restrictedCutRank_spec {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    ∃ Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ,
      IsRestrictedCutRankMatrix G τ Y ∧ Y.rank = restrictedCutRank G τ := by
  classical
  have hex := exists_isRestrictedCutRankMatrix G hτ
  have hdef : restrictedCutRank G τ = Nat.find hex := by
    unfold restrictedCutRank
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_spec hex

theorem restrictedCutRank_le {n : ℕ} {G : WeightedGraph (Fin n)} {τ : ℝ}
    {Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ} (hY : IsRestrictedCutRankMatrix G τ Y) :
    restrictedCutRank G τ ≤ Y.rank := by
  classical
  have hex : ∃ k : ℕ, ∃ Z : Matrix (CanonicalShore n) (SupportEdge G) ℝ,
      IsRestrictedCutRankMatrix G τ Z ∧ Z.rank = k := ⟨Y.rank, Y, hY, rfl⟩
  have hdef : restrictedCutRank G τ = Nat.find hex := by
    unfold restrictedCutRank
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_min' hex ⟨Y, hY, rfl⟩

/-- **Section 6.1 Remark (`main.tex:806-833`)**: Restricting the columns of $M_n$ and $X$ to the
support edges of $G$ does not change the $\tau$-cut-rank. -/
theorem cutRank_eq_restricted {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ} (hτ : τ ≤ G.minCut) :
    cutRank G τ = restrictedCutRank G τ := by
  classical
  apply le_antisymm
  · obtain ⟨Y, hY, hYrk⟩ := restrictedCutRank_spec G hτ
    let P : Matrix (SupportEdge G) (EdgeSlot (Fin n)) ℝ :=
      fun e₁ e₂ => if e₁.1 = e₂ then 1 else 0
    let X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ := Y * P
    have hX_entry : ∀ S e, X S e = if h : e ∈ supportEdges G then Y S ⟨e, h⟩ else 0 := by
      intro S e
      rw [show X = Y * P from rfl, Matrix.mul_apply]
      by_cases h : e ∈ supportEdges G
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨e, h⟩ : SupportEdge G)]
        · simp [P]
        · intro e' _ he'
          have hne : e'.1 ≠ e := fun hEq => he' (Subtype.ext hEq)
          simp [P, hne]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun e' _ => ?_
        have hne : e'.1 ≠ e := fun hEq => h (hEq ▸ e'.2)
        simp [P, hne]
    have hX : IsCutRankMatrix G τ X := by
      refine ⟨fun S e => ?_, fun S => ?_⟩
      · rw [hX_entry]
        split_ifs with h
        · exact hY.1 S ⟨e, h⟩
        · exact cutIndicator_nonneg S.1 e
      · have hmul' : (X *ᵥ G.weight) S = (Y *ᵥ supportWeight G) S := by
          change ∑ e : EdgeSlot (Fin n), X S e * G.weight e =
            ∑ e : SupportEdge G, Y S e * G.weight e.1
          rw [← Finset.sum_subset (Finset.subset_univ (supportEdges G))]
          · rw [← Finset.sum_coe_sort (supportEdges G) (fun e => X S e * G.weight e)]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hX_entry]; simp [e.2]
          · intro e _ he; rw [hX_entry]; simp [he]
        rw [hmul']
        exact hY.2 S
    calc cutRank G τ ≤ X.rank := cutRank_le hX
      _ = (Y * P).rank := rfl
      _ ≤ Y.rank := Matrix.rank_mul_le_left Y P
      _ = restrictedCutRank G τ := hYrk
  · obtain ⟨X, hX, hXrk⟩ := cutRank_spec G hτ
    let Q : Matrix (EdgeSlot (Fin n)) (SupportEdge G) ℝ :=
      fun e₁ e₂ => if e₁ = e₂.1 then 1 else 0
    let Y : Matrix (CanonicalShore n) (SupportEdge G) ℝ := X * Q
    have hY_entry : ∀ S e, Y S e = X S e.1 := by
      intro S e
      rw [show Y = X * Q from rfl, Matrix.mul_apply]
      rw [Finset.sum_eq_single e.1]
      · simp [Q]
      · intro e' _ he'; simp [Q, he']
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hY : IsRestrictedCutRankMatrix G τ Y := by
      refine ⟨fun S e => by rw [hY_entry]; exact hX.1 S e.1, fun S => ?_⟩
      have hmul : (Y *ᵥ supportWeight G) S = (X *ᵥ G.weight) S := by
        change ∑ e : SupportEdge G, Y S e * G.weight e.1 =
          ∑ e : EdgeSlot (Fin n), X S e * G.weight e
        simp_rw [hY_entry]
        rw [Finset.sum_coe_sort (supportEdges G) (fun e => X S e * G.weight e)]
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
        have h0 : G.weight e = 0 := by
          have hnot : ¬ 0 < G.weight e := by simpa [supportEdges] using he
          linarith [G.weight_nonneg e]
        simp [h0]
      rw [hmul]
      exact hX.2 S
    calc restrictedCutRank G τ ≤ Y.rank := restrictedCutRank_le hY
      _ = (X * Q).rank := rfl
      _ ≤ X.rank := Matrix.rank_mul_le_left X Q
      _ = cutRank G τ := hXrk

/-! ### Theorem 23 (`thm:rkequiv`) and Corollary 24 (`cor:rk`) -/

/-- **Theorem 23 (`thm:rkequiv`, `main.tex:835-887`)**: For any $n$-vertex weighted graph
$G = (V, w)$ and any $\tau \le \lambda(G)$ (in particular any $0 \le \tau \le \lambda(G)$),
$\mathrm{at\text{-}least\text{-}}\tau\mathrm{\text{-}cert}(G) = \tau\text{-cutrk}(G)$. -/
theorem thm_rkequiv {n : ℕ} (G : WeightedGraph (Fin n)) {τ : ℝ}
    (hτle : τ ≤ G.minCut) :
    atLeastCert G τ = cutRank G τ := by
  classical
  apply le_antisymm
  · -- Direction 1: `atLeastCert G τ ≤ cutRank G τ` via rank factorization `X = L * A`.
    obtain ⟨X, hX, hXrk⟩ := cutRank_spec G hτle
    obtain ⟨L, A, hLA⟩ := (Matrix.rank_le_iff_exists_eq_mul X (cutRank G τ)).mp (le_of_eq hXrk)
    have hcert : IsAtLeastCert G τ A := by
      intro G' hEq
      by_cases hnt : Nontrivial (Fin n)
      · rw [WeightedGraph.le_minCut_iff]
        intro S hS
        obtain ⟨S₀, hS₀⟩ := exists_canonicalShore_of_isShore hS
        have hmul_eq : (X *ᵥ G'.weight) S₀ = (X *ᵥ G.weight) S₀ := by
          rw [hLA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEq]
        have hle_cut : (X *ᵥ G'.weight) S₀ ≤ G'.cutWeight S := by
          rw [WeightedGraph.cutWeight_eq_dotProduct, ← hS₀, Matrix.mulVec, dotProduct, dotProduct]
          refine Finset.sum_le_sum fun e _ => ?_
          exact mul_le_mul_of_nonneg_right (hX.1 S₀ e) (G'.weight_nonneg e)
        exact le_trans (hX.2 S₀) (hmul_eq ▸ hle_cut)
      · rw [G.minCut_eq_zero_of_not_nontrivial hnt] at hτle
        rw [G'.minCut_eq_zero_of_not_nontrivial hnt]
        linarith
    exact atLeastCert_le hcert
  · -- Direction 2: `cutRank G τ ≤ atLeastCert G τ` via affine Farkas / strong LP duality.
    set k := atLeastCert G τ
    obtain ⟨A, hA⟩ := atLeastCert_spec G hτle
    -- Build block matrix `M = [A; -A; I]` for constraints `A z = 0, z ≤ w`.
    let M : Matrix ((Fin k ⊕ Fin k) ⊕ EdgeSlot (Fin n)) (EdgeSlot (Fin n)) ℝ :=
      fun r e => match r with
        | Sum.inl (Sum.inl i) => A i e
        | Sum.inl (Sum.inr i) => -(A i e)
        | Sum.inr e' => if e' = e then 1 else 0
    let b : ((Fin k ⊕ Fin k) ⊕ EdgeSlot (Fin n)) → ℝ :=
      fun r => match r with
        | Sum.inl _ => 0
        | Sum.inr e => G.weight e
    have hM_iff : ∀ z : EdgeSlot (Fin n) → ℝ,
        M *ᵥ z ≤ b ↔ A *ᵥ z = 0 ∧ ∀ e, z e ≤ G.weight e := by
      intro z
      constructor
      · intro hle
        refine ⟨?_, fun e => ?_⟩
        · ext i
          have h1 : (M *ᵥ z) (Sum.inl (Sum.inl i)) ≤ 0 := hle (Sum.inl (Sum.inl i))
          have h2 : (M *ᵥ z) (Sum.inl (Sum.inr i)) ≤ 0 := hle (Sum.inl (Sum.inr i))
          have h1' : (A *ᵥ z) i ≤ 0 := by simpa [M, Matrix.mulVec, dotProduct] using h1
          have h2' : -((A *ᵥ z) i) ≤ 0 := by
            simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using h2
          simp only [Pi.zero_apply]
          linarith
        · have h3 := hle (Sum.inr e)
          simpa [M, b, Matrix.mulVec, dotProduct] using h3
      · rintro ⟨hAz, hzw⟩ r
        rcases r with (i | i) | e
        · have hi := congrFun hAz i
          simpa [M, b, Matrix.mulVec, dotProduct] using le_of_eq hi
        · have hi := congrFun hAz i
          simpa [M, b, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using
            le_of_eq (neg_eq_zero.mpr hi)
        · simpa [M, b, Matrix.mulVec, dotProduct] using hzw e
    have hP : ∃ z : EdgeSlot (Fin n) → ℝ, M *ᵥ z ≤ b := by
      refine ⟨0, (hM_iff 0).mpr ⟨Matrix.mulVec_zero A, fun e => G.weight_nonneg e⟩⟩
    have hdual_row : ∀ S : CanonicalShore n,
        ∃ v : Fin k → ℝ,
          (∀ e, (v ᵥ* A) e ≤ universalCutIncidenceMatrix n S e) ∧
          τ ≤ (v ᵥ* A) ⬝ᵥ G.weight := by
      intro S
      have hprimal_ub : ∀ z : EdgeSlot (Fin n) → ℝ,
          M *ᵥ z ≤ b → cutIndicator S.1 ⬝ᵥ z ≤ G.cutWeight S.1 - τ := by
        intro z hz
        obtain ⟨hAz, hzw⟩ := (hM_iff z).mp hz
        let G' : WeightedGraph (Fin n) := ⟨G.weight - z, fun e => sub_nonneg.mpr (hzw e)⟩
        have hAG' : A *ᵥ G.weight = A *ᵥ G'.weight := by
          change A *ᵥ G.weight = A *ᵥ (G.weight - z)
          rw [Matrix.mulVec_sub, hAz, sub_zero]
        have hle_min : τ ≤ G'.minCut := hA G' hAG'
        have hle_cut : τ ≤ G'.cutWeight S.1 :=
          le_trans hle_min (G'.minCut_le_cutWeight (canonicalShore_isShore S))
        have hcut_sub : G'.cutWeight S.1 = G.cutWeight S.1 - cutIndicator S.1 ⬝ᵥ z := by
          rw [WeightedGraph.cutWeight_eq_dotProduct, WeightedGraph.cutWeight_eq_dotProduct]
          exact dotProduct_sub _ _ _
        linarith
      obtain ⟨y, hy0, hyM, hyb⟩ := Matrix.exists_dual_le_of_forall_le
        M b (cutIndicator S.1) (G.cutWeight S.1 - τ) hP hprimal_ub
      let v : Fin k → ℝ := fun i => y (Sum.inl (Sum.inl i)) - y (Sum.inl (Sum.inr i))
      have hv_add : ∀ e, (v ᵥ* A) e + y (Sum.inr e) = cutIndicator S.1 e := by
        intro e
        have he := congrFun hyM e
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, M, v] at he ⊢
        have hsum_e : ∑ e' : EdgeSlot (Fin n), y (Sum.inr e') * (if e' = e then (1 : ℝ) else 0) =
            y (Sum.inr e) := by
          rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ he'; simp [he']
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        rw [hsum_e] at he
        have hsub_sum : ∑ i : Fin k, (y (Sum.inl (Sum.inl i)) - y (Sum.inl (Sum.inr i))) * A i e =
            (∑ i : Fin k, y (Sum.inl (Sum.inl i)) * A i e) +
              (∑ i : Fin k, y (Sum.inl (Sum.inr i)) * -(A i e)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsub_sum]
        exact he
      have hyb_eq : y ⬝ᵥ b = (fun e => y (Sum.inr e)) ⬝ᵥ G.weight := by
        simp [dotProduct, Fintype.sum_sum_type, b]
      refine ⟨v, fun e => ?_, ?_⟩
      · have hle : (v ᵥ* A) e ≤ (v ᵥ* A) e + y (Sum.inr e) :=
          le_add_of_nonneg_right (hy0 (Sum.inr e))
        simpa [universalCutIncidenceMatrix, hv_add e] using hle
      · have hdot : (v ᵥ* A) ⬝ᵥ G.weight + (fun e => y (Sum.inr e)) ⬝ᵥ G.weight =
            G.cutWeight S.1 := by
          rw [WeightedGraph.cutWeight_eq_dotProduct, ← add_dotProduct]
          congr 1
          ext e
          exact hv_add e
        rw [hyb_eq] at hyb
        linarith
    choose V hV_le hV_ge using hdual_row
    let Vm : Matrix (CanonicalShore n) (Fin k) ℝ := V
    let X : Matrix (CanonicalShore n) (EdgeSlot (Fin n)) ℝ := Vm * A
    have hX_entry : ∀ S e, X S e = (V S ᵥ* A) e := by
      intro S e
      rw [show X = Vm * A from rfl, Matrix.mul_apply]
      rfl
    have hX : IsCutRankMatrix G τ X := by
      refine ⟨fun S e => ?_, fun S => ?_⟩
      · rw [hX_entry S e]
        exact hV_le S e
      · have hrow : (X *ᵥ G.weight) S = (V S ᵥ* A) ⬝ᵥ G.weight := by
          simp only [Matrix.mulVec, dotProduct, hX_entry]
        rw [hrow]
        exact hV_ge S
    calc cutRank G τ ≤ X.rank := cutRank_le hX
      _ = (Vm * A).rank := rfl
      _ ≤ A.rank := Matrix.rank_mul_le_right Vm A
      _ ≤ Fintype.card (Fin k) := Matrix.rank_le_card_height A
      _ = k := Fintype.card_fin k

/-- **Corollary 24 (`cor:rk`, `main.tex:889-896`)**: For any $n$-vertex weighted graph $G$:
1. `cutRank G G.minCut ≤ minCutCert G ≤ cutRank G G.minCut + 1`.
2. If $G$ is connected ($\lambda(G) > 0$), then
   $\mathrm{con\text{-}cert}(G) = \inf_{0 < \tau \le \lambda(G)} \tau\text{-cutrk}(G)$. -/
theorem cor_rk {n : ℕ} (G : WeightedGraph (Fin n)) :
    cutRank G G.minCut ≤ minCutCert G ∧
    minCutCert G ≤ cutRank G G.minCut + 1 ∧
    (0 < G.minCut →
      conCert G = ⨅ (τ : {t : ℝ // 0 < t ∧ t ≤ G.minCut}), cutRank G τ.1) := by
  have hgen := lem_gencert G
  have hrk_min : atLeastCert G G.minCut = cutRank G G.minCut :=
    thm_rkequiv G le_rfl
  refine ⟨hrk_min ▸ hgen.1, hrk_min ▸ hgen.2.1, fun hpos => ?_⟩
  rw [(hgen.2.2 hpos).1]
  refine congrArg iInf (funext fun τ => ?_)
  exact thm_rkequiv G τ.2.2

/-! ### Section 6.2: Strict diagonal dominance, Theorem 25 (`thm:cycle_cert`), and Corollary 26 -/

/-- **Levy–Desplanques strict row diagonal dominance**: any real square matrix whose diagonal
entries strictly dominate the $\ell_1$-sum of off-diagonal entries in every row has full rank. -/
private theorem rank_eq_card_of_strict_diag_dom {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.rank = m := by
  have hinj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    have hsub : M *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    by_contra hne
    have hnz : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have hex : ∃ k : Fin m, (v₁ - v₂) k ≠ 0 := by
      by_contra hall; push Not at hall; exact hnz (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j => |(v₁ - v₂) j|) hne_univ
    have hi_pos : 0 < |(v₁ - v₂) i| :=
      lt_of_lt_of_le (abs_pos.mpr hk₀) (himax k₀ (Finset.mem_univ k₀))
    have hrow0 : M i i * (v₁ - v₂) i +
        ∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j = 0 := by
      have h0 := congrFun hsub i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [← Finset.add_sum_erase Finset.univ (fun j => M i j * (v₁ - v₂) j)
        (Finset.mem_univ i)] at h0
      exact h0
    have hMii_pos : 0 < M i i :=
      lt_of_le_of_lt (Finset.sum_nonneg fun j _ => abs_nonneg _) (hdom i)
    have heq_abs : M i i * |(v₁ - v₂) i| =
        |∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j| := by
      have hneg : M i i * (v₁ - v₂) i = -(∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j) := by
        linarith
      calc M i i * |(v₁ - v₂) i|
          = |M i i| * |(v₁ - v₂) i| := by rw [abs_of_pos hMii_pos]
        _ = |M i i * (v₁ - v₂) i| := (abs_mul _ _).symm
        _ = |-(∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j)| := by rw [hneg]
        _ = |∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j| := abs_neg _
    have hle_sum : |∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j| ≤
        (∑ j ∈ Finset.univ.erase i, |M i j|) * |(v₁ - v₂) i| := by
      calc |∑ j ∈ Finset.univ.erase i, M i j * (v₁ - v₂) j|
          ≤ ∑ j ∈ Finset.univ.erase i, |M i j * (v₁ - v₂) j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, |M i j| * |(v₁ - v₂) j| := by
              refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j| * |(v₁ - v₂) i| :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, |M i j|) * |(v₁ - v₂) i| := (Finset.sum_mul _ _ _).symm
    have hlt : (∑ j ∈ Finset.univ.erase i, |M i j|) * |(v₁ - v₂) i| < M i i * |(v₁ - v₂) i| :=
      mul_lt_mul_of_pos_right (hdom i) hi_pos
    linarith
  calc M.rank = Fintype.card (Fin m) := (Matrix.rank_eq_card_iff_mulVec_injective M).mpr hinj
    _ = m := Fintype.card_fin m

/-- Unweighted $n$-vertex cycle simple graph $C_n$ (for $n = 2$, $K_2$ with edge $\{0, 1\}$; for
$n \ge 3$, edges $\{i, (i + 1) \bmod n\}$). -/
def cycleSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Unit-weight cycle graph $C_n = ([n], w)$ with all cycle edge weights equal to $1$. -/
noncomputable def cycleGraph (n : ℕ) : WeightedGraph (Fin n) :=
  WeightedGraph.ofSimpleGraph (cycleSimpleGraph n)

theorem cycleGraph_connected {n : ℕ} (hn : 2 ≤ n) : (cycleGraph n).supportGraph.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [cycleGraph, WeightedGraph.ofSimpleGraph_supportGraph]
  have hreach0 : ∀ k : ℕ, ∀ hk : k < n,
      (cycleSimpleGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      refine (ih hk').trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
      exact Nat.mod_eq_of_lt hk
  refine ⟨fun u v => (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)⟩

theorem cycleGraph_minCut_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (cycleGraph n).minCut := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (WeightedGraph.minCut_pos_iff_connected (cycleGraph n)).mpr (cycleGraph_connected hn)

/-- Strong integer-valued lower bound `n / 2 ≤ cutRank (cycleGraph n) τ` for even `n ≥ 2` and
any `0 < τ ≤ (cycleGraph n).minCut`. -/
private theorem cycleGraph_cutRank_ge_half {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {τ : ℝ} (hτ0 : 0 < τ) (hτle : τ ≤ (cycleGraph n).minCut) :
    n / 2 ≤ cutRank (cycleGraph n) τ := by
  classical
  obtain ⟨X, hX, hXrk⟩ := cutRank_spec (cycleGraph n) hτle
  rw [← hXrk]
  rcases heven with ⟨m, rfl⟩
  have hm_ge : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  by_cases hm1 : m = 1
  · subst hm1
    have hS0_mem : ({⟨1, by omega⟩} : Finset (Fin 2)) ∈ canonicalShores 2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun _ => ?_⟩
      simp
    let S0 : CanonicalShore 2 := ⟨{⟨1, by omega⟩}, hS0_mem⟩
    have hXpos : 0 < (X *ᵥ (cycleGraph 2).weight) S0 := lt_of_lt_of_le hτ0 (hX.2 S0)
    have hne0 : X ≠ 0 := by
      intro h0
      rw [h0, Matrix.zero_mulVec] at hXpos
      exact lt_irrefl 0 hXpos
    have hrk_pos : 0 < X.rank := by
      by_contra h0
      have hrk0 : X.rank = 0 := by omega
      have hX0 : X = 0 := by
        have := (Matrix.rank_le_iff_exists_eq_mul X 0).mp (le_of_eq hrk0)
        obtain ⟨L, R, hLR⟩ := this
        ext a b
        simp [hLR]
      exact hne0 hX0
    omega
  · have hm2 : 2 ≤ m := by omega
    -- Define the `m` odd-vertex singleton shores `{2*i + 1}` and the `2*m` cycle edge slots.
    let shoreOf (i : Fin m) : CanonicalShore (m + m) :=
      ⟨{⟨2 * i.1 + 1, by omega⟩},
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun _ => by
          simp [Fin.ext_iff]⟩⟩
    let edgeOf (r : Fin (m + m)) : EdgeSlot (Fin (m + m)) :=
      mkEdgeSlot (u := r) (v := ⟨(r.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩) (by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        by_cases hlt : r.1 + 1 < m + m
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hEq : r.1 + 1 = m + m := by omega
          rw [hEq, Nat.mod_self] at hv; omega)
    have hedge_inj : Function.Injective edgeOf := by
      intro r₁ r₂ hEq
      have hsym : s(r₁, (⟨(r₁.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m))) =
          s(r₂, ⟨(r₂.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩) :=
        congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp only at hv1 hv2
        have hmod : (r₂.1 + 2) % (m + m) = r₂.1 := by
          have : (r₂.1 + 2) % (m + m) = ((r₂.1 + 1) % (m + m) + 1) % (m + m) := by
            rw [Nat.add_mod ((r₂.1 + 1) % (m + m)), Nat.mod_mod, ← Nat.add_mod]
          rw [this, ← hv1, hv2]
        by_cases hlt : r₂.1 + 2 < m + m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : (r₂.1 + 2) % (m + m) = r₂.1 + 2 - (m + m) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
    have hweight_eq : ∀ e : EdgeSlot (Fin (m + m)),
        (cycleGraph (m + m)).weight e = if e ∈ Finset.univ.image edgeOf then 1 else 0 := by
      intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        change (cycleGraph (m + m)).weight (mkEdgeSlot huv) = _
        rw [cycleGraph, WeightedGraph.ofSimpleGraph_weight_mkEdgeSlot]
        have hiff : (cycleSimpleGraph (m + m)).Adj u v ↔
            (⟨s(u, v), he⟩ : EdgeSlot (Fin (m + m))) ∈ Finset.univ.image edgeOf := by
          simp only [cycleSimpleGraph]
          constructor
          · rintro ⟨_, h1 | h2⟩
            · refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Subtype.ext ?_⟩
              have hv : (⟨(u.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) = v :=
                Fin.ext h1
              simp [edgeOf, mkEdgeSlot_val, hv]
            · refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, Subtype.ext ?_⟩
              have hu : (⟨(v.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) = u :=
                Fin.ext h2
              simp [edgeOf, mkEdgeSlot_val, hu, Sym2.eq_swap]
          · intro hmem
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
            have hsym : s(r, (⟨(r.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m))) =
                s(u, v) := congrArg Subtype.val hr
            rw [Sym2.eq_iff] at hsym
            refine ⟨huv, ?_⟩
            rcases hsym with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
            · exact Or.inl (congrArg Fin.val hv)
            · exact Or.inr (congrArg Fin.val hu)
        by_cases h : (cycleSimpleGraph (m + m)).Adj u v
        · simp [h, hiff.mp h]
        · have hnot : (⟨s(u, v), he⟩ : EdgeSlot (Fin (m + m))) ∉ Finset.univ.image edgeOf :=
            fun hm' => h (hiff.mpr hm')
          simp [h, hnot]
    -- Build selection/merge matrices `R` and `C` so `Y' = R * X * C` merges each odd vertex's
    -- two incident cycle edges into one column.
    let eLeft (j : Fin m) : EdgeSlot (Fin (m + m)) := edgeOf ⟨2 * j.1, by omega⟩
    let eRight (j : Fin m) : EdgeSlot (Fin (m + m)) := edgeOf ⟨2 * j.1 + 1, by omega⟩
    let R : Matrix (Fin m) (CanonicalShore (m + m)) ℝ :=
      fun i S => if S = shoreOf i then 1 else 0
    let C : Matrix (EdgeSlot (Fin (m + m))) (Fin m) ℝ :=
      fun e j => (if e = eLeft j then 1 else 0) + (if e = eRight j then 1 else 0)
    let Y' : Matrix (Fin m) (Fin m) ℝ := (R * X) * C
    have hY'_entry : ∀ i j : Fin m,
        Y' i j = X (shoreOf i) (eLeft j) + X (shoreOf i) (eRight j) := by
      intro i j
      have hRX : ∀ e, (R * X) i e = X (shoreOf i) e := by
        intro e
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (shoreOf i)]
        · simp [R]
        · intro S _ hS; simp [R, hS]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [show Y' = (R * X) * C from rfl, Matrix.mul_apply]
      simp_rw [hRX, C, mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single (eLeft j), Finset.sum_eq_single (eRight j)]
      · simp
      · intro e _ he; simp [he]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro e _ he; simp [he]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    -- Row sum of `Y'` equals `(X *ᵥ w) (shoreOf i) ≥ τ > 0`.
    have hY'_rowsum : ∀ i : Fin m,
        ∑ j : Fin m, Y' i j = (X *ᵥ (cycleGraph (m + m)).weight) (shoreOf i) := by
      intro i
      simp only [hY'_entry, Matrix.mulVec, dotProduct, hweight_eq]
      rw [Finset.sum_add_distrib]
      have hsum_img : (∑ e : EdgeSlot (Fin (m + m)),
            X (shoreOf i) e * (if e ∈ Finset.univ.image edgeOf then 1 else 0)) =
          ∑ r : Fin (m + m), X (shoreOf i) (edgeOf r) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image edgeOf))]
        · rw [Finset.sum_image (fun a _ b _ h => hedge_inj h)]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hmem : edgeOf r ∈ Finset.univ.image edgeOf :=
            Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          simp [hmem]
        · intro e _ he; simp [he]
      rw [hsum_img]
      let splitMap (p : Fin m × Bool) : Fin (m + m) :=
        ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
      have hsplit_bij : ∑ r : Fin (m + m), X (shoreOf i) (edgeOf r) =
          ∑ p : Fin m × Bool, X (shoreOf i) (edgeOf (splitMap p)) := by
        refine (Finset.sum_bij (fun p _ => splitMap p) ?_ ?_ ?_ ?_).symm
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨j₁, b₁⟩ _ ⟨j₂, b₂⟩ _ hEq
          have hv := congrArg Fin.val hEq
          dsimp only [splitMap] at hv
          cases b₁ <;> cases b₂ <;> simp at hv
          · exact Prod.ext (Fin.ext (by omega)) rfl
          · omega
          · omega
          · exact Prod.ext (Fin.ext (by omega)) rfl
        · intro r _
          refine ⟨(⟨r.1 / 2, by omega⟩, decide (r.1 % 2 = 1)), Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only [splitMap]
          by_cases hpar : r.1 % 2 = 1
          · simp [hpar]; omega
          · simp [hpar]; omega
        · intro _ _; rfl
      rw [hsplit_bij, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, splitMap, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [Finset.sum_add_distrib, add_comm]
    -- Off-diagonal entries of `Y'` are non-positive.
    have hY'_off_le : ∀ i j : Fin m, i ≠ j → Y' i j ≤ 0 := by
      intro i j hij
      rw [hY'_entry]
      have hncL : crossesCut (shoreOf i).1 (eLeft j) = false := by
        dsimp only [eLeft, edgeOf]
        rw [crossesCut_mkEdgeSlot]
        have h1 : (⟨2 * j.1, by omega⟩ : Fin (m + m)) ∉ (shoreOf i).1 := by
          simp [shoreOf, Fin.ext_iff]; omega
        have h2 : (⟨(2 * j.1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) ∉
            (shoreOf i).1 := by
          simp only [shoreOf, Finset.mem_singleton, Fin.ext_iff]
          rw [Nat.mod_eq_of_lt (by omega)]
          intro h; apply hij; exact Fin.ext (by omega)
        simp [h1, h2]
      have hncR : crossesCut (shoreOf i).1 (eRight j) = false := by
        dsimp only [eRight, edgeOf]
        rw [crossesCut_mkEdgeSlot]
        have h1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (m + m)) ∉ (shoreOf i).1 := by
          simp only [shoreOf, Finset.mem_singleton, Fin.ext_iff]
          intro h; apply hij; exact Fin.ext (by omega)
        have h2 : (⟨(2 * j.1 + 1 + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) ∉
            (shoreOf i).1 := by
          simp only [shoreOf, Finset.mem_singleton, Fin.ext_iff]
          by_cases hlt : 2 * j.1 + 2 < m + m
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hEq : 2 * j.1 + 1 + 1 = m + m := by omega
            rw [hEq, Nat.mod_self]; omega
        simp [h1, h2]
      have hL : X (shoreOf i) (eLeft j) ≤ 0 := by
        have := hX.1 (shoreOf i) (eLeft j)
        simpa [universalCutIncidenceMatrix, cutIndicator_apply, hncL] using this
      have hR : X (shoreOf i) (eRight j) ≤ 0 := by
        have := hX.1 (shoreOf i) (eRight j)
        simpa [universalCutIncidenceMatrix, cutIndicator_apply, hncR] using this
      linarith
    have hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Y' i j| < Y' i i := by
      intro i
      have hsum_pos : 0 < ∑ j : Fin m, Y' i j := by
        rw [hY'_rowsum i]
        exact lt_of_lt_of_le hτ0 (hX.2 (shoreOf i))
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => Y' i j) (Finset.mem_univ i)
      have habs : ∑ j ∈ Finset.univ.erase i, |Y' i j| =
          -(∑ j ∈ Finset.univ.erase i, Y' i j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        exact abs_of_nonpos (hY'_off_le i j (Finset.ne_of_mem_erase hj).symm)
      linarith
    have hY'_rk : Y'.rank = m := rank_eq_card_of_strict_diag_dom Y' hdom
    calc m = Y'.rank := hY'_rk.symm
      _ ≤ (R * X).rank := Matrix.rank_mul_le_left (R * X) C
      _ ≤ X.rank := Matrix.rank_mul_le_right R X

/-- **Theorem 25 (`thm:cycle_cert`, `main.tex:900-923`)**: For every even $n \ge 2$, the
unit-weight cycle graph $C_n$ satisfies $\mathrm{con\text{-}cert}(C_n) \ge n / 4$
(in fact $\mathrm{con\text{-}cert}(C_n) \ge n / 2$). -/
theorem thm_cycle_cert {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    n / 2 ≤ conCert (cycleGraph n) ∧ ((n : ℝ) / 4) ≤ (conCert (cycleGraph n) : ℝ) := by
  have hpos : 0 < (cycleGraph n).minCut := cycleGraph_minCut_pos hn
  have hrk := (cor_rk (cycleGraph n)).2.2 hpos
  have : Nonempty {t : ℝ // 0 < t ∧ t ≤ (cycleGraph n).minCut} :=
    ⟨⟨(cycleGraph n).minCut, hpos, le_rfl⟩⟩
  have hhalf : n / 2 ≤ conCert (cycleGraph n) := by
    rw [hrk]
    exact le_ciInf fun τ => cycleGraph_cutRank_ge_half hn heven τ.2.1 τ.2.2
  refine ⟨hhalf, ?_⟩
  rcases heven with ⟨m, rfl⟩
  have hhalf_r : (m : ℝ) ≤ (conCert (cycleGraph (m + m)) : ℝ) := by
    have : m ≤ conCert (cycleGraph (m + m)) := by omega
    exact_mod_cast this
  push_cast
  linarith

/-- Unweighted $n$-vertex star simple graph centered at vertex `0` (edges `{0, i}` for `i ≠ 0`). -/
def starSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Unit-weight star graph $S_n$ on `Fin n`, used to extend Corollary 26 unconditionally to all
$n \ge 2$ (both even and odd). -/
noncomputable def starGraph (n : ℕ) : WeightedGraph (Fin n) :=
  WeightedGraph.ofSimpleGraph (starSimpleGraph n)

private theorem starGraph_minCut_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (starGraph n).minCut := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  rw [WeightedGraph.minCut_pos_iff_connected, starGraph, WeightedGraph.ofSimpleGraph_supportGraph]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (starSimpleGraph n).Reachable ⟨0, by omega⟩ v := fun v => by
    by_cases hv : v.1 = 0
    · have : v = ⟨0, by omega⟩ := Fin.ext hv
      rw [this]
    · exact SimpleGraph.Adj.reachable ⟨by intro h; exact hv (congrArg Fin.val h).symm, Or.inl rfl⟩
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private theorem starGraph_conCert_ge {n : ℕ} (hn : 2 ≤ n) :
    n - 1 ≤ conCert (starGraph n) := by
  classical
  have hpos : 0 < (starGraph n).minCut := starGraph_minCut_pos hn
  have hrk := (cor_rk (starGraph n)).2.2 hpos
  have : Nonempty {t : ℝ // 0 < t ∧ t ≤ (starGraph n).minCut} :=
    ⟨⟨(starGraph n).minCut, hpos, le_rfl⟩⟩
  rw [hrk]
  refine le_ciInf fun ⟨τ, hτ0, hτle⟩ => ?_
  obtain ⟨X, hX, hXrk⟩ := cutRank_spec (starGraph n) hτle
  rw [← hXrk]
  let m := n - 1
  let shoreOf (i : Fin m) : CanonicalShore n :=
    ⟨{⟨i.1 + 1, by omega⟩},
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun _ => by
        simp [Fin.ext_iff]⟩⟩
  let edgeOf (j : Fin m) : EdgeSlot (Fin n) :=
    mkEdgeSlot (u := ⟨0, by omega⟩) (v := ⟨j.1 + 1, by omega⟩) (by simp [Fin.ext_iff])
  have hedge_inj : Function.Injective edgeOf := by
    intro j₁ j₂ hEq
    have hsym : s((⟨0, by omega⟩ : Fin n), ⟨j₁.1 + 1, by omega⟩) =
        s(⟨0, by omega⟩, ⟨j₂.1 + 1, by omega⟩) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
    · have := congrArg Fin.val h1; dsimp only at this; omega
  have hweight_eq : ∀ e : EdgeSlot (Fin n),
      (starGraph n).weight e = if e ∈ Finset.univ.image edgeOf then 1 else 0 := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      change (starGraph n).weight (mkEdgeSlot huv) = _
      rw [starGraph, WeightedGraph.ofSimpleGraph_weight_mkEdgeSlot]
      have hiff : (starSimpleGraph n).Adj u v ↔
          (⟨s(u, v), he⟩ : EdgeSlot (Fin n)) ∈ Finset.univ.image edgeOf := by
        simp only [starSimpleGraph]
        constructor
        · rintro ⟨_, hu0 | hv0⟩
          · have hv_pos : 0 < v.1 := by
              by_contra h0; exact huv (Fin.ext (by omega))
            refine Finset.mem_image.mpr ⟨⟨v.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
            have hu' : (⟨0, by omega⟩ : Fin n) = u := Fin.ext hu0.symm
            have hv' : (⟨v.1 - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
            simp [edgeOf, mkEdgeSlot_val, hu', hv']
          · have hu_pos : 0 < u.1 := by
              by_contra h0; exact huv (Fin.ext (by omega))
            refine Finset.mem_image.mpr ⟨⟨u.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
            have hv' : (⟨0, by omega⟩ : Fin n) = v := Fin.ext hv0.symm
            have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin n) = u := Fin.ext (by dsimp only; omega)
            simp [edgeOf, mkEdgeSlot_val, hu', hv', Sym2.eq_swap]
        · intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          have hsym : s((⟨0, by omega⟩ : Fin n), ⟨j.1 + 1, by omega⟩) = s(u, v) :=
            congrArg Subtype.val hj
          rw [Sym2.eq_iff] at hsym
          refine ⟨huv, ?_⟩
          rcases hsym with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact Or.inl (congrArg Fin.val hu).symm
          · exact Or.inr (congrArg Fin.val hv).symm
      by_cases h : (starSimpleGraph n).Adj u v
      · simp [h, hiff.mp h]
      · have hnot : (⟨s(u, v), he⟩ : EdgeSlot (Fin n)) ∉ Finset.univ.image edgeOf :=
          fun hm' => h (hiff.mpr hm')
        simp [h, hnot]
  let R : Matrix (Fin m) (CanonicalShore n) ℝ := fun i S => if S = shoreOf i then 1 else 0
  let C : Matrix (EdgeSlot (Fin n)) (Fin m) ℝ := fun e j => if e = edgeOf j then 1 else 0
  let Y' : Matrix (Fin m) (Fin m) ℝ := (R * X) * C
  have hY'_entry : ∀ i j : Fin m, Y' i j = X (shoreOf i) (edgeOf j) := by
    intro i j
    have hRX : ∀ e, (R * X) i e = X (shoreOf i) e := by
      intro e
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (shoreOf i)]
      · simp [R]
      · intro S _ hS; simp [R, hS]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [show Y' = (R * X) * C from rfl, Matrix.mul_apply]
    simp_rw [hRX, C]
    rw [Finset.sum_eq_single (edgeOf j)]
    · simp
    · intro e _ he; simp [he]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hY'_rowsum : ∀ i : Fin m, ∑ j : Fin m, Y' i j = (X *ᵥ (starGraph n).weight) (shoreOf i) := by
    intro i
    simp only [hY'_entry, Matrix.mulVec, dotProduct, hweight_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image edgeOf))]
    · rw [Finset.sum_image (fun a _ b _ h => hedge_inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmem : edgeOf j ∈ Finset.univ.image edgeOf :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [hmem]
    · intro e _ he; simp [he]
  have hY'_off_le : ∀ i j : Fin m, i ≠ j → Y' i j ≤ 0 := by
    intro i j hij
    rw [hY'_entry]
    have hnc : crossesCut (shoreOf i).1 (edgeOf j) = false := by
      dsimp only [edgeOf]
      rw [crossesCut_mkEdgeSlot]
      have h1 : (⟨0, by omega⟩ : Fin n) ∉ (shoreOf i).1 := by simp [shoreOf, Fin.ext_iff]
      have h2 : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ (shoreOf i).1 := by
        simp only [shoreOf, Finset.mem_singleton, Fin.ext_iff]
        intro h; apply hij; exact Fin.ext (by omega)
      simp [h1, h2]
    have := hX.1 (shoreOf i) (edgeOf j)
    simpa [universalCutIncidenceMatrix, cutIndicator_apply, hnc] using this
  have hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Y' i j| < Y' i i := by
    intro i
    have hsum_pos : 0 < ∑ j : Fin m, Y' i j := by
      rw [hY'_rowsum i]
      exact lt_of_lt_of_le hτ0 (hX.2 (shoreOf i))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => Y' i j) (Finset.mem_univ i)
    have habs : ∑ j ∈ Finset.univ.erase i, |Y' i j| =
        -(∑ j ∈ Finset.univ.erase i, Y' i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact abs_of_nonpos (hY'_off_le i j (Finset.ne_of_mem_erase hj).symm)
    linarith
  have hY'_rk : Y'.rank = m := rank_eq_card_of_strict_diag_dom Y' hdom
  calc m = Y'.rank := hY'_rk.symm
    _ ≤ (R * X).rank := Matrix.rank_mul_le_left (R * X) C
    _ ≤ X.rank := Matrix.rank_mul_le_right R X

/-- **Corollary 26 (`cor:lin_low`, `main.tex:925-932`)**: For every $n \ge 2$, the zero-error
randomized (and hence deterministic) linear query complexity of connectivity satisfies
$R_{0,\mathrm{lin}}(\mathrm{CON}) \ge n / 4$. -/
theorem cor_lin_low {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal ((n : ℝ) / 4) ≤ zeroErrorLinearComplexity (conProblem (n := n)) ∧
    ENNReal.ofReal ((n : ℝ) / 4) ≤ detLinearComplexity (conProblem (n := n)) := by
  have hcert_r : ((n : ℝ) / 4) ≤ (conCert (starGraph n) : ℝ) := by
    have hstar : n - 1 ≤ conCert (starGraph n) := starGraph_conCert_ge hn
    have hstar_r : ((n - 1 : ℕ) : ℝ) ≤ (conCert (starGraph n) : ℝ) := by exact_mod_cast hstar
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hR0 : ENNReal.ofReal ((n : ℝ) / 4) ≤ zeroErrorLinearComplexity (conProblem (n := n)) := by
    calc ENNReal.ofReal ((n : ℝ) / 4)
        ≤ ENNReal.ofReal (conCert (starGraph n) : ℝ) := ENNReal.ofReal_le_ofReal hcert_r
      _ = (conCert (starGraph n) : ℝ≥0∞) := ENNReal.ofReal_natCast _
      _ ≤ zeroErrorLinearComplexity (conProblem (n := n)) := (lem_R0 (starGraph n)).2
  exact ⟨hR0, le_trans hR0 (zeroErrorLinearComplexity_le_detLinearComplexity _)⟩

/-- Direct even-$n$ form of Corollary 26 via `lem_R0` and `thm_cycle_cert` (`main.tex:931`). -/
theorem cor_lin_low_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ENNReal.ofReal ((n : ℝ) / 4) ≤ zeroErrorLinearComplexity (conProblem (n := n)) := by
  have hcyc := (thm_cycle_cert hn heven).2
  calc ENNReal.ofReal ((n : ℝ) / 4)
      ≤ ENNReal.ofReal (conCert (cycleGraph n) : ℝ) := ENNReal.ofReal_le_ofReal hcyc
    _ = (conCert (cycleGraph n) : ℝ≥0∞) := ENNReal.ofReal_natCast _
    _ ≤ zeroErrorLinearComplexity (conProblem (n := n)) := (lem_R0 (cycleGraph n)).2

/-! ### Non-degenerate concrete witnesses on $C_4$ -/

/-- Non-degenerate concrete witness on the $4$-vertex unit-weight cycle $C_4$: connected,
$\{0, 1\}$-integer-weighted, strictly positive minimum cut, and `2 ≤ conCert (cycleGraph 4)`. -/
theorem witness_cycle4 :
    (cycleGraph 4).HasBoundedNatWeights 2 ∧
    (cycleGraph 4).supportGraph.Connected ∧
    0 < (cycleGraph 4).minCut ∧
    2 ≤ conCert (cycleGraph 4) ∧
    (1 : ℝ) ≤ (conCert (cycleGraph 4) : ℝ) := by
  have h2 : (2 : ℕ) ≤ 4 := by omega
  have hev : Even (4 : ℕ) := ⟨2, rfl⟩
  have hcyc := thm_cycle_cert h2 hev
  exact ⟨WeightedGraph.ofSimpleGraph_hasBoundedNatWeights _,
    cycleGraph_connected h2, cycleGraph_minCut_pos h2, hcyc.1, by linarith [hcyc.2]⟩

end Papers.arxiv_2109_02115
