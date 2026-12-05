module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jafar Jafarov, Sanchit Kalhan, Konstantin
   Makarychev, Yury Makarychev, "Correlation Clustering with Asymmetric Classification Errors",
   arXiv:2108.05696, https://arxiv.org/abs/2108.05696. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Setoid.Basic

import CslibFrontier.Foundations.Algebra.BigOperators.Sym
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation Clustering with Asymmetric Classification Errors: Core Definitions

Core definitions and foundational properties for Jafarov, Kalhan, Makarychev, and Makarychev,
*Correlation Clustering with Asymmetric Classification Errors* (`arXiv:2108.05696`), covering:
- Section 1 (`main.tex:237-255`): weighted correlation clustering instances (`CCInstance`),
  asymmetric classification error weight conditions on complete graphs (`IsAsymmetric`) and
  complete bipartite graphs (`IsAsymmetricBipartite`), and the MinDisagree objective.
- Section 1.1 (`sec:LML`, `main.tex:293-372`): the noisy-classifier ground truth model, its
  log-likelihood equivalence with weighted MinDisagree, and the weight-ordering comparison in
  asymmetric error regimes.
- Section 2.1 (`sec:LP`, `fig:LP`, `main.tex:424-461`): the standard metric LP relaxation,
  correspondence between integral LP solutions and clusterings (`Setoid V`), existence of optimal
  clusterings and optimal LP solutions, and the relaxation bound `lpOpt ≤ optCost`.

## Main definitions

- `Papers.arxiv_2108_05696.CCInstance`: weighted signed graph `(V, E⁺, E⁻, w)`.
- `Papers.arxiv_2108_05696.CCInstance.IsAsymmetric`: Definition (`main.tex:237-243`).
- `Papers.arxiv_2108_05696.CCInstance.IsAsymmetricBipartite`: complete bipartite model
  (`main.tex:254-255`).
- `Papers.arxiv_2108_05696.CCInstance.clusteringCost`, `optCost`: MinDisagree cost and optimum.
- `Papers.arxiv_2108_05696.IsFeasibleLP`, `CCInstance.lpCost`, `lpOpt`: LP relaxation
  (`fig:LP`, `main.tex:447-461`).
- `Papers.arxiv_2108_05696.CCInstance.logLikelihood`: ground truth log-likelihood
  (`sec:LML`, `main.tex:335-351`).

## Main results

- `Papers.arxiv_2108_05696.CCInstance.exists_optimal_clustering`, `exists_optimal_lp`,
  `lpOpt_le_optCost`.
- `Papers.arxiv_2108_05696.CCInstance.logLikelihood_eq_const_sub_clusteringCost`,
  `posWeight_gt_negWeight_of_lt_half`, `negWeight_gt_posWeight_of_lt_half`.
-/

public section

namespace Papers.arxiv_2108_05696

open Finset
open scoped BigOperators

/-- A weighted Correlation Clustering instance `G = (V, E⁺, E⁻, w)` on vertex set `V`.
The Boolean `sign u v` is `true` for a positive (similar) edge and `false` for a negative
(dissimilar) edge; `weight u v ≥ 0` is the edge weight (with `0` encoding a missing edge). -/
@[ext]
structure CCInstance (V : Type*) where
  /-- Edge sign (`true` for `+`, `false` for `-`). -/
  sign : V → V → Bool
  /-- Symmetry of edge signs. -/
  sign_symm : ∀ u v, sign u v = sign v u
  /-- Non-negative edge weight `w_e` (`0` for missing edges). -/
  weight : V → V → ℝ
  /-- Symmetry of edge weights. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Non-negativity of edge weights. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v

namespace CCInstance

section Basic

variable {V : Type*} (G : CCInstance V)

/-- Correlation Clustering with Asymmetric Classification Errors (Definition, `main.tex:237-243`):
on a complete graph, every positive edge has weight in `[α * w, w]` and every negative edge has
weight in `[α * w, ∞)`, where `α ∈ (0, 1]` and `w > 0`. -/
structure IsAsymmetric (α w : ℝ) : Prop where
  /-- Asymmetry parameter `α > 0`. -/
  alpha_pos : 0 < α
  /-- Asymmetry parameter `α ≤ 1`. -/
  alpha_le_one : α ≤ 1
  /-- Positive scaling parameter `w > 0`. -/
  scale_pos : 0 < w
  /-- Every positive edge has weight at least `α * w`. -/
  pos_weight_ge : ∀ {u v : V}, u ≠ v → G.sign u v = true → α * w ≤ G.weight u v
  /-- Every positive edge has weight at most `w`. -/
  pos_weight_le : ∀ {u v : V}, u ≠ v → G.sign u v = true → G.weight u v ≤ w
  /-- Every negative edge has weight at least `α * w`. -/
  neg_weight_ge : ∀ {u v : V}, u ≠ v → G.sign u v = false → α * w ≤ G.weight u v

/-- Correlation Clustering with Asymmetric Classification Errors on complete bipartite graphs
(`main.tex:254-255`, Section 5 `main.tex:1116-1130`): edges within each part have weight `0`
(missing), positive edges across the bipartition have weight in `[α * w, w]`, and negative edges
across the bipartition have weight at least `α * w`. -/
structure IsAsymmetricBipartite {L R : Type*} (G : CCInstance (L ⊕ R)) (α w : ℝ) : Prop where
  /-- Asymmetry parameter `α > 0`. -/
  alpha_pos : 0 < α
  /-- Asymmetry parameter `α ≤ 1`. -/
  alpha_le_one : α ≤ 1
  /-- Positive scaling parameter `w > 0`. -/
  scale_pos : 0 < w
  /-- Edges inside the left part are missing (weight `0`). -/
  same_left_zero : ∀ u v : L, G.weight (.inl u) (.inl v) = 0
  /-- Edges inside the right part are missing (weight `0`). -/
  same_right_zero : ∀ u v : R, G.weight (.inr u) (.inr v) = 0
  /-- Positive edges across the bipartition have weight at least `α * w`. -/
  cross_pos_ge : ∀ (u : L) (v : R), G.sign (.inl u) (.inr v) = true →
    α * w ≤ G.weight (.inl u) (.inr v)
  /-- Positive edges across the bipartition have weight at most `w`. -/
  cross_pos_le : ∀ (u : L) (v : R), G.sign (.inl u) (.inr v) = true →
    G.weight (.inl u) (.inr v) ≤ w
  /-- Negative edges across the bipartition have weight at least `α * w`. -/
  cross_neg_ge : ∀ (u : L) (v : R), G.sign (.inl u) (.inr v) = false →
    α * w ≤ G.weight (.inl u) (.inr v)

/-- Scale all edge weights of a Correlation Clustering instance by a non-negative factor `c`. -/
def scale (c : ℝ) (hc : 0 ≤ c) : CCInstance V where
  sign := G.sign
  sign_symm := G.sign_symm
  weight u v := c * G.weight u v
  weight_symm u v := by rw [G.weight_symm u v]
  weight_nonneg u v := mul_nonneg hc (G.weight_nonneg u v)

/-- Scaling preserves edge signs. -/
@[simp]
theorem scale_sign (c : ℝ) (hc : 0 ≤ c) (u v : V) : (G.scale c hc).sign u v = G.sign u v := by
  rfl

/-- Scaling multiplies edge weights by `c`. -/
@[simp]
theorem scale_weight (c : ℝ) (hc : 0 ≤ c) (u v : V) :
    (G.scale c hc).weight u v = c * G.weight u v := by
  rfl

/-- Dividing weights by `w > 0` normalizes an asymmetric instance to scaling parameter `1`. -/
theorem IsAsymmetric.scale_inv {α w : ℝ} (hG : G.IsAsymmetric α w) :
    (G.scale w⁻¹ (inv_nonneg.mpr hG.scale_pos.le)).IsAsymmetric α 1 where
  alpha_pos := hG.alpha_pos
  alpha_le_one := hG.alpha_le_one
  scale_pos := one_pos
  pos_weight_ge huv hpos := by
    have h := mul_le_mul_of_nonneg_left (hG.pos_weight_ge huv hpos) (inv_nonneg.mpr hG.scale_pos.le)
    simpa [mul_comm, mul_left_comm, mul_assoc, hG.scale_pos.ne'] using h
  pos_weight_le huv hpos := by
    have h := mul_le_mul_of_nonneg_left (hG.pos_weight_le huv hpos) (inv_nonneg.mpr hG.scale_pos.le)
    simpa [hG.scale_pos.ne'] using h
  neg_weight_ge huv hneg := by
    have h := mul_le_mul_of_nonneg_left (hG.neg_weight_ge huv hneg) (inv_nonneg.mpr hG.scale_pos.le)
    simpa [mul_comm, mul_left_comm, mul_assoc, hG.scale_pos.ne'] using h

/-- Dividing weights by `w > 0` normalizes an asymmetric bipartite instance to scaling
parameter `1`. -/
theorem IsAsymmetricBipartite.scale_inv {L R : Type*} {G : CCInstance (L ⊕ R)} {α w : ℝ}
    (hG : G.IsAsymmetricBipartite α w) :
    (G.scale w⁻¹ (inv_nonneg.mpr hG.scale_pos.le)).IsAsymmetricBipartite α 1 where
  alpha_pos := hG.alpha_pos
  alpha_le_one := hG.alpha_le_one
  scale_pos := one_pos
  same_left_zero u v := by simp [hG.same_left_zero u v]
  same_right_zero u v := by simp [hG.same_right_zero u v]
  cross_pos_ge u v hpos := by
    have h := mul_le_mul_of_nonneg_left (hG.cross_pos_ge u v hpos)
      (inv_nonneg.mpr hG.scale_pos.le)
    simpa [mul_comm, mul_left_comm, mul_assoc, hG.scale_pos.ne'] using h
  cross_pos_le u v hpos := by
    have h := mul_le_mul_of_nonneg_left (hG.cross_pos_le u v hpos)
      (inv_nonneg.mpr hG.scale_pos.le)
    simpa [hG.scale_pos.ne'] using h
  cross_neg_ge u v hneg := by
    have h := mul_le_mul_of_nonneg_left (hG.cross_neg_ge u v hneg)
      (inv_nonneg.mpr hG.scale_pos.le)
    simpa [mul_comm, mul_left_comm, mul_assoc, hG.scale_pos.ne'] using h

/-- A positive edge is in disagreement with clustering `C` if its endpoints lie in distinct
clusters, and a negative edge is in disagreement if its endpoints lie in the same cluster. -/
def edgeDisagrees (C : Setoid V) (u v : V) : Prop :=
  (G.sign u v = true ∧ ¬ C.r u v) ∨ (G.sign u v = false ∧ C.r u v)

/-- Characterization of edge disagreement with a clustering `C`. -/
theorem edgeDisagrees_iff (C : Setoid V) (u v : V) :
    G.edgeDisagrees C u v ↔ (G.sign u v = true ∧ ¬ C.r u v) ∨ (G.sign u v = false ∧ C.r u v) :=
  Iff.rfl

/-- Induced MinDisagree cost of a clustering `C` restricted to an active vertex subset `V_t`. -/
noncomputable def clusteringCostOn (V_t : Finset V) (C : Setoid V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
    if u ≠ v ∧ G.edgeDisagrees C u v then G.weight u v else 0

/-- Disagreement of an edge with a clustering is symmetric in its endpoints. -/
theorem edgeDisagrees_symm (C : Setoid V) {u v : V} :
    G.edgeDisagrees C u v ↔ G.edgeDisagrees C v u := by
  simp only [edgeDisagrees, G.sign_symm u v]
  exact ⟨fun h ↦ h.imp (fun ⟨hs, hr⟩ ↦ ⟨hs, fun hvu ↦ hr (C.symm hvu)⟩)
    (fun ⟨hs, hr⟩ ↦ ⟨hs, C.symm hr⟩),
    fun h ↦ h.imp (fun ⟨hs, hr⟩ ↦ ⟨hs, fun huv ↦ hr (C.symm huv)⟩)
    (fun ⟨hs, hr⟩ ↦ ⟨hs, C.symm hr⟩)⟩

/-- MinDisagree objective of a clustering `C : Setoid V` (`main.tex:133-135`, `438-441`):
sum of weights of disagreeing unordered pairs `{u, v}` (`u ≠ v`). -/
noncomputable def clusteringCost [Fintype V] (C : Setoid V) : ℝ :=
  G.clusteringCostOn Finset.univ C

/-- Induced clustering cost on `Finset.univ` equals `clusteringCost`. -/
theorem clusteringCostOn_univ [Fintype V] (C : Setoid V) :
    G.clusteringCostOn Finset.univ C = G.clusteringCost C := by
  rfl

/-- Explicit double-sum formula for `clusteringCostOn`. -/
theorem clusteringCostOn_eq [DecidableEq V] (V_t : Finset V) (C : Setoid V)
    [DecidableRel C.r] :
    G.clusteringCostOn V_t C = (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
      if u ≠ v then
        if G.sign u v then (if ¬ C.r u v then G.weight u v else 0)
        else (if C.r u v then G.weight u v else 0)
      else 0 := by
  classical
  unfold clusteringCostOn
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≠ v
  · by_cases hs : G.sign u v = true
    · by_cases hr : C.r u v <;> simp [huv, hs, hr, edgeDisagrees]
    · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
      by_cases hr : C.r u v <;> simp [huv, hsf, hr, edgeDisagrees]
  · simp [huv]

/-- The MinDisagree objective is always non-negative. -/
theorem clusteringCost_nonneg [Fintype V] (C : Setoid V) : 0 ≤ G.clusteringCost C := by
  classical
  unfold clusteringCost clusteringCostOn
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact G.weight_nonneg u v
  · exact le_rfl

/-- Scaling edge weights by `c ≥ 0` scales the clustering cost by `c`. -/
theorem clusteringCost_scale [Fintype V] (c : ℝ) (hc : 0 ≤ c) (C : Setoid V) :
    (G.scale c hc).clusteringCost C = c * G.clusteringCost C := by
  classical
  unfold clusteringCost clusteringCostOn
  have hsum :
      (∑ u : V, ∑ v : V,
        if u ≠ v ∧ (G.scale c hc).edgeDisagrees C u v then (G.scale c hc).weight u v else 0) =
      c * ∑ u : V, ∑ v : V,
        if u ≠ v ∧ G.edgeDisagrees C u v then G.weight u v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdis : (G.scale c hc).edgeDisagrees C u v ↔ G.edgeDisagrees C u v := by
      simp [edgeDisagrees]
    by_cases h : u ≠ v ∧ G.edgeDisagrees C u v
    · have h' : u ≠ v ∧ (G.scale c hc).edgeDisagrees C u v := ⟨h.1, hdis.mpr h.2⟩
      simp [h, h']
    · have h' : ¬ (u ≠ v ∧ (G.scale c hc).edgeDisagrees C u v) := fun ⟨h1, h2⟩ ↦ h ⟨h1, hdis.mp h2⟩
      simp [h, h']
  rw [hsum]
  ring

/-- Every unordered edge `{u, v}` (`¬ e.IsDiag`) is counted once in `clusteringCost`:
`clusteringCost` equals the sum over off-diagonal `Sym2 V` elements. -/
theorem clusteringCost_eq_sum_sym2 [Fintype V] [DecidableEq V] (C : Setoid V) :
    G.clusteringCost C =
      ∑ e : Sym2 V with ¬ e.IsDiag,
        Sym2.lift ⟨fun u v ↦ by
            classical
            exact if G.edgeDisagrees C u v then G.weight u v else 0,
          fun u v ↦ by
            classical
            simp only [G.edgeDisagrees_symm C, G.weight_symm u v]⟩ e := by
  classical
  let f : V → V → ℝ := fun u v ↦ if G.edgeDisagrees C u v then G.weight u v else 0
  have hf_symm : ∀ u v, f u v = f v u := fun u v ↦ by
    simp only [f, G.edgeDisagrees_symm C, G.weight_symm u v]
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hf_symm⟩
  have hdouble :
      ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else g s(u, v)) =
        2 • ∑ e : Sym2 V, if e.IsDiag then (0 : ℝ) else g e :=
    Fintype.sum_sum_ite_eq_two_nsmul_sum_sym2 g
  have hfilter :
      ∑ e : Sym2 V with ¬ e.IsDiag, g e =
        ∑ e : Sym2 V, if e.IsDiag then (0 : ℝ) else g e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.IsDiag <;> simp [h]
  have hlhs : G.clusteringCost C =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else g s(u, v) := by
    unfold clusteringCost clusteringCostOn
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : u = v
    · simp [h1]
    · by_cases h2 : G.edgeDisagrees C u v <;> simp [g, f, h1, h2]
  rw [hlhs, hdouble, ← hfilter, two_smul]
  ring

/-- Optimal MinDisagree cost `OPT(G)` over all clusterings (`Setoid V`) of `V`. -/
noncomputable def optCost [Fintype V] : ℝ :=
  sInf (Set.range G.clusteringCost)

/-- Every finite Correlation Clustering instance attains its optimal clustering cost `OPT(G)`. -/
theorem exists_optimal_clustering [Fintype V] :
    ∃ C : Setoid V, G.clusteringCost C = G.optCost ∧
      ∀ C' : Setoid V, G.clusteringCost C ≤ G.clusteringCost C' := by
  have : Finite (Setoid V) := Cslib.SetPartition.instFiniteSetoid
  have hne : (Set.range G.clusteringCost).Nonempty := ⟨G.clusteringCost ⊥, ⊥, rfl⟩
  have hfin : (Set.range G.clusteringCost).Finite := Set.finite_range G.clusteringCost
  obtain ⟨v, hv_mem, hv_le⟩ := hfin.exists_minimalFor id (Set.range G.clusteringCost) hne
  obtain ⟨C, rfl⟩ := hv_mem
  have hmin : ∀ C' : Setoid V, G.clusteringCost C ≤ G.clusteringCost C' := by
    intro C'
    by_contra hlt
    push Not at hlt
    have hle := hv_le (Set.mem_range_self C') hlt.le
    dsimp only [id_eq] at hle
    linarith
  refine ⟨C, ?_, hmin⟩
  apply le_antisymm
  · exact le_csInf hne (by rintro _ ⟨C', rfl⟩; exact hmin C')
  · exact csInf_le ⟨G.clusteringCost C, by rintro _ ⟨C', rfl⟩; exact hmin C'⟩
      (Set.mem_range_self C)

/-- `OPT(G)` is at most the cost of any clustering `C`. -/
theorem optCost_le_clusteringCost [Fintype V] (C : Setoid V) :
    G.optCost ≤ G.clusteringCost C := by
  obtain ⟨C₀, hC₀, hmin⟩ := G.exists_optimal_clustering
  rw [← hC₀]
  exact hmin C

/-- `OPT(G)` is non-negative. -/
theorem optCost_nonneg [Fintype V] : 0 ≤ G.optCost := by
  obtain ⟨C₀, hC₀, _⟩ := G.exists_optimal_clustering
  rw [← hC₀]
  exact G.clusteringCost_nonneg C₀

/-- Scaling edge weights by `c ≥ 0` scales `OPT(G)` by `c`. -/
theorem optCost_scale [Fintype V] (c : ℝ) (hc : 0 ≤ c) :
    (G.scale c hc).optCost = c * G.optCost := by
  obtain ⟨C₁, hC₁, hmin₁⟩ := (G.scale c hc).exists_optimal_clustering
  obtain ⟨C₂, hC₂, hmin₂⟩ := G.exists_optimal_clustering
  apply le_antisymm
  · rw [← hC₁]
    calc (G.scale c hc).clusteringCost C₁
        ≤ (G.scale c hc).clusteringCost C₂ := hmin₁ C₂
      _ = c * G.clusteringCost C₂ := G.clusteringCost_scale c hc C₂
      _ = c * G.optCost := by rw [hC₂]
  · rw [← hC₂, ← hC₁, G.clusteringCost_scale c hc C₁]
    exact mul_le_mul_of_nonneg_left (hmin₂ C₁) hc

end Basic

end CCInstance

/-! ### Linear Programming Relaxation (Section 2.1, Figure 1) -/

section LP

variable {V : Type*}

/-- Feasibility for the standard Correlation Clustering LP relaxation
(`fig:LP`, `main.tex:447-461`): a pseudo-metric `x : V → V → ℝ` bounded in `[0, 1]`. -/
structure IsFeasibleLP (x : V → V → ℝ) : Prop where
  /-- Triangle inequality `x_{uw} ≤ x_{uv} + x_{vw}`. -/
  triangle : ∀ u v w, x u w ≤ x u v + x v w
  /-- Symmetry `x_{uv} = x_{vu}`. -/
  symm : ∀ u v, x u v = x v u
  /-- Zero diagonal `x_{uu} = 0`. -/
  diag : ∀ u, x u u = 0
  /-- Non-negativity `0 ≤ x_{uv}`. -/
  nonneg : ∀ u v, 0 ≤ x u v
  /-- Upper bound `x_{uv} ≤ 1`. -/
  le_one : ∀ u v, x u v ≤ 1

/-- The LP relaxation has `n²` variables on `n` vertices. -/
@[expose]
def lpNumVars (n : ℕ) : ℕ := n ^ 2

/-- Number of explicit linear constraints in Figure 1 (`n³` triangle inequalities, `n²` symmetry
equalities, `n` zero-diagonal equalities, and `2n²` box bounds `0 ≤ x_{uv} ≤ 1`). -/
@[expose]
def lpNumConstraints (n : ℕ) : ℕ := n ^ 3 + 3 * n ^ 2 + n

/-- The `0-1` metric associated with a clustering `C : Setoid V` (`main.tex:428-438`). -/
noncomputable def clusteringMetric (C : Setoid V) (u v : V) : ℝ := by
  classical
  exact if C.r u v then 0 else 1

/-- Every clustering defines a feasible `0-1` LP solution. -/
theorem isFeasibleLP_clusteringMetric (C : Setoid V) :
    IsFeasibleLP (clusteringMetric C) where
  triangle u v w := by
    classical
    simp only [clusteringMetric]
    by_cases huw : C.r u w
    · simp only [huw, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [huw, ↓reduceIte]
      by_cases huv : C.r u v
      · have hvw : ¬ C.r v w := fun h ↦ huw (C.trans huv h)
        simp [huv, hvw]
      · simp only [huv, ↓reduceIte]
        split_ifs <;> norm_num
  symm u v := by
    classical
    simp only [clusteringMetric]
    by_cases h : C.r u v
    · simp [h, C.symm h]
    · have h' : ¬ C.r v u := fun hvu ↦ h (C.symm hvu)
      simp [h, h']
  diag u := by
    classical
    simp [clusteringMetric]
  nonneg u v := by
    classical
    simp only [clusteringMetric]
    split_ifs <;> norm_num
  le_one u v := by
    classical
    simp only [clusteringMetric]
    split_ifs <;> norm_num

/-- Every integral feasible LP solution (`x u v ∈ {0, 1}`) defines a clustering `Setoid V`
in which `u ≈ v ↔ x u v = 0` (`main.tex:436-438`). -/
def setoidOfIntegralLP {x : V → V → ℝ} (hx : IsFeasibleLP x) : Setoid V where
  r u v := x u v = 0
  iseqv :=
    { refl := hx.diag
      symm := fun h ↦ by rw [hx.symm]; exact h
      trans := fun huv hvw ↦ le_antisymm
        (by calc x _ _ ≤ x _ _ + x _ _ := hx.triangle _ _ _
              _ = 0 := by rw [huv, hvw, add_zero])
        (hx.nonneg _ _) }

/-- Membership in `setoidOfIntegralLP` is characterized by `x u v = 0`. -/
theorem setoidOfIntegralLP_iff {x : V → V → ℝ} (hx : IsFeasibleLP x) (u v : V) :
    (setoidOfIntegralLP hx).r u v ↔ x u v = 0 := by
  rfl

/-- Recovering the metric of `setoidOfIntegralLP` yields the original integral LP solution `x`. -/
theorem clusteringMetric_setoidOfIntegralLP {x : V → V → ℝ} (hx : IsFeasibleLP x)
    (hint : ∀ u v, x u v = 0 ∨ x u v = 1) (u v : V) :
    clusteringMetric (setoidOfIntegralLP hx) u v = x u v := by
  classical
  simp only [clusteringMetric, setoidOfIntegralLP_iff]
  rcases hint u v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Induced LP objective value restricted to an active vertex subset `V_t`. -/
noncomputable def CCInstance.lpCostOn (G : CCInstance V) (V_t : Finset V) (x : V → V → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
    if u ≠ v then
      if G.sign u v then G.weight u v * x u v
      else G.weight u v * (1 - x u v)
    else 0

/-- LP objective value `LP(G, x)` (`main.tex:441`, `450`). -/
noncomputable def CCInstance.lpCost [Fintype V] (G : CCInstance V) (x : V → V → ℝ) : ℝ :=
  G.lpCostOn Finset.univ x

/-- Induced LP cost on `Finset.univ` equals `lpCost`. -/
theorem CCInstance.lpCostOn_univ [Fintype V] (G : CCInstance V) (x : V → V → ℝ) :
    G.lpCostOn Finset.univ x = G.lpCost x := by
  rfl

/-- Explicit double-sum formula for `lpCostOn`. -/
theorem CCInstance.lpCostOn_eq [DecidableEq V] (G : CCInstance V) (V_t : Finset V)
    (x : V → V → ℝ) :
    G.lpCostOn V_t x = (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
      if u ≠ v then
        if G.sign u v then G.weight u v * x u v
        else G.weight u v * (1 - x u v)
      else 0 := by
  classical
  unfold CCInstance.lpCostOn
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≠ v <;> simp [huv]

/-- The LP objective is non-negative on every feasible LP solution. -/
theorem CCInstance.lpCost_nonneg [Fintype V] (G : CCInstance V) {x : V → V → ℝ}
    (hx : IsFeasibleLP x) : 0 ≤ G.lpCost x := by
  classical
  unfold CCInstance.lpCost CCInstance.lpCostOn
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact mul_nonneg (G.weight_nonneg u v) (hx.nonneg u v)
  · exact mul_nonneg (G.weight_nonneg u v) (sub_nonneg.mpr (hx.le_one u v))
  · exact le_rfl

/-- Scaling edge weights by `c ≥ 0` scales the LP objective by `c`. -/
theorem CCInstance.lpCost_scale [Fintype V] (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c)
    (x : V → V → ℝ) : (G.scale c hc).lpCost x = c * G.lpCost x := by
  classical
  unfold CCInstance.lpCost CCInstance.lpCostOn
  have hsum :
      (∑ u : V, ∑ v : V,
        if u ≠ v then
          if (G.scale c hc).sign u v then (G.scale c hc).weight u v * x u v
          else (G.scale c hc).weight u v * (1 - x u v)
        else 0) =
      c * ∑ u : V, ∑ v : V,
        if u ≠ v then
          if G.sign u v then G.weight u v * x u v
          else G.weight u v * (1 - x u v)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [CCInstance.scale_sign, CCInstance.scale_weight]
    split_ifs <;> ring
  rw [hsum]
  ring

/-- On the `0-1` metric of a clustering `C`, the LP objective equals `clusteringCost`. -/
theorem CCInstance.lpCost_clusteringMetric [Fintype V] (G : CCInstance V) (C : Setoid V) :
    G.lpCost (clusteringMetric C) = G.clusteringCost C := by
  classical
  unfold CCInstance.lpCost CCInstance.lpCostOn CCInstance.clusteringCost CCInstance.clusteringCostOn
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≠ v
  · by_cases hs : G.sign u v = true
    · by_cases hr : C.r u v <;>
        simp [huv, hs, hr, CCInstance.edgeDisagrees, clusteringMetric]
    · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
      by_cases hr : C.r u v <;>
        simp [huv, hsf, hr, CCInstance.edgeDisagrees, clusteringMetric]
  · simp [huv]

/-- Optimal LP value `LP*(G)` over all feasible LP solutions. -/
noncomputable def CCInstance.lpOpt [Fintype V] (G : CCInstance V) : ℝ :=
  sInf (G.lpCost '' {x : V → V → ℝ | IsFeasibleLP x})

/-- The LP feasible polytope is compact and nonempty, so `lpOpt` is attained by an optimal feasible
LP solution `x₀`. -/
theorem CCInstance.exists_optimal_lp [Fintype V] (G : CCInstance V) :
    ∃ x : V → V → ℝ, IsFeasibleLP x ∧ G.lpCost x = G.lpOpt ∧
      ∀ y : V → V → ℝ, IsFeasibleLP y → G.lpCost x ≤ G.lpCost y := by
  classical
  let S : Set (V → V → ℝ) := {x | IsFeasibleLP x}
  let B : Set (V → V → ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ B := fun x hx u _ v _ ↦ ⟨hx.nonneg u v, hx.le_one u v⟩
  have hS_closed : IsClosed S := by
    have h1 : S = (⋂ u, ⋂ v, ⋂ w, {x : V → V → ℝ | x u w ≤ x u v + x v w}) ∩
        (⋂ u, ⋂ v, {x : V → V → ℝ | x u v = x v u}) ∩
        (⋂ u, {x : V → V → ℝ | x u u = 0}) ∩
        (⋂ u, ⋂ v, {x : V → V → ℝ | 0 ≤ x u v}) ∩
        (⋂ u, ⋂ v, {x : V → V → ℝ | x u v ≤ 1}) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨⟨⟨h.triangle, h.symm⟩, h.diag⟩, h.nonneg⟩, h.le_one⟩,
        fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    rw [h1]
    have heval : ∀ u v : V, Continuous (fun x : V → V → ℝ ↦ x u v) := fun u v ↦
      (continuous_apply v).comp (continuous_apply u)
    refine ((((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
        isClosed_le (heval u w) ((heval u v).add (heval v w))).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_eq (heval u v) (heval v u))).inter
      (isClosed_iInter fun u ↦ isClosed_eq (heval u u) continuous_const)).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_le continuous_const (heval u v))).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_le (heval u v) continuous_const)
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨clusteringMetric ⊥, isFeasibleLP_clusteringMetric ⊥⟩
  have hcont : Continuous G.lpCost := by
    have hsum_cont : ∀ (s : Finset V) (f : V → (V → V → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
          ext x; exact Finset.sum_insert ha
        rw [h1]
        exact (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heval : ∀ u v : V, Continuous (fun x : V → V → ℝ ↦ x u v) := fun u v ↦
      (continuous_apply v).comp (continuous_apply u)
    unfold CCInstance.lpCost CCInstance.lpCostOn
    refine continuous_const.mul (hsum_cont _ _ fun u _ ↦ hsum_cont _ _ fun v _ ↦ ?_)
    by_cases huv : u ≠ v
    · by_cases hs : G.sign u v = true
      · convert (continuous_const (y := G.weight u v)).mul (heval u v) using 1
        ext x; simp [huv, hs]
      · convert (continuous_const (y := G.weight u v)).mul
            ((continuous_const (y := (1 : ℝ))).sub (heval u v)) using 1
        ext x; simp [huv, hs]
    · convert continuous_const (y := (0 : ℝ)) using 1
      ext x; simp [huv]
  obtain ⟨x, hxS, hxmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨x, hxS, ?_, fun y hy ↦ hxmin hy⟩
  apply le_antisymm
  · refine le_csInf (hS_ne.image G.lpCost) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hxmin hy
  · refine csInf_le ⟨G.lpCost x, ?_⟩ ⟨x, hxS, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxmin hy

/-- `LP*(G)` is at most `LP(G, x)` for every feasible LP solution `x`. -/
theorem CCInstance.lpOpt_le_lpCost [Fintype V] (G : CCInstance V) {x : V → V → ℝ}
    (hx : IsFeasibleLP x) : G.lpOpt ≤ G.lpCost x := by
  obtain ⟨x₀, _, hx₀, hmin⟩ := G.exists_optimal_lp
  rw [← hx₀]
  exact hmin x hx

/-- `LP*(G)` is non-negative. -/
theorem CCInstance.lpOpt_nonneg [Fintype V] (G : CCInstance V) : 0 ≤ G.lpOpt := by
  obtain ⟨x₀, hx₀, hval, _⟩ := G.exists_optimal_lp
  rw [← hval]
  exact G.lpCost_nonneg hx₀

/-- The LP optimum lower-bounds the optimal integral clustering cost: `LP*(G) ≤ OPT(G)`. -/
theorem CCInstance.lpOpt_le_optCost [Fintype V] (G : CCInstance V) : G.lpOpt ≤ G.optCost := by
  obtain ⟨C₀, hC₀, _⟩ := G.exists_optimal_clustering
  rw [← hC₀, ← G.lpCost_clusteringMetric C₀]
  exact G.lpOpt_le_lpCost (isFeasibleLP_clusteringMetric C₀)

/-- Scaling edge weights by `c ≥ 0` scales `LP*(G)` by `c`. -/
theorem CCInstance.lpOpt_scale [Fintype V] (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c) :
    (G.scale c hc).lpOpt = c * G.lpOpt := by
  obtain ⟨x₁, hx₁, hv₁, hmin₁⟩ := (G.scale c hc).exists_optimal_lp
  obtain ⟨x₂, hx₂, hv₂, hmin₂⟩ := G.exists_optimal_lp
  apply le_antisymm
  · rw [← hv₁]
    calc (G.scale c hc).lpCost x₁
        ≤ (G.scale c hc).lpCost x₂ := hmin₁ x₂ hx₂
      _ = c * G.lpCost x₂ := G.lpCost_scale c hc x₂
      _ = c * G.lpOpt := by rw [hv₂]
  · rw [← hv₂, ← hv₁, G.lpCost_scale c hc x₁]
    exact mul_le_mul_of_nonneg_left (hmin₂ x₁ hx₁) hc

end LP

/-! ### Ground Truth Model (Section 1.1, `sec:LML`, `main.tex:293-372`) -/

section GroundTruth

variable {V : Type*} [Fintype V]

/-- Number of unordered positive edges inside the same cluster (`|In⁺(C)|`). -/
noncomputable def CCInstance.inPosCount (G : CCInstance V) (C : Setoid V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u ≠ v ∧ G.sign u v = true ∧ C.r u v then (1 : ℝ) else 0

/-- Number of unordered negative edges inside the same cluster (`|In⁻(C)|`). -/
noncomputable def CCInstance.inNegCount (G : CCInstance V) (C : Setoid V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u ≠ v ∧ G.sign u v = false ∧ C.r u v then (1 : ℝ) else 0

/-- Number of unordered positive edges across distinct clusters (`|Out⁺(C)|`). -/
noncomputable def CCInstance.outPosCount (G : CCInstance V) (C : Setoid V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u ≠ v ∧ G.sign u v = true ∧ ¬ C.r u v then (1 : ℝ) else 0

/-- Number of unordered negative edges across distinct clusters (`|Out⁻(C)|`). -/
noncomputable def CCInstance.outNegCount (G : CCInstance V) (C : Setoid V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u ≠ v ∧ G.sign u v = false ∧ ¬ C.r u v then (1 : ℝ) else 0

/-- Total number of unordered positive edges (`|E⁺|`). -/
noncomputable def CCInstance.posEdgeCount (G : CCInstance V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if u ≠ v ∧ G.sign u v = true then (1 : ℝ) else 0

/-- Total number of unordered negative edges (`|E⁻|`). -/
noncomputable def CCInstance.negEdgeCount (G : CCInstance V) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if u ≠ v ∧ G.sign u v = false then (1 : ℝ) else 0

/-- Log-likelihood `ℓ(G; C)` of a clustering `C` under the noisy-classifier model with
within-cluster `+` probability `p⁺` and between-cluster `-` probability `q⁻`
(`main.tex:335-346`). -/
noncomputable def CCInstance.logLikelihood (G : CCInstance V) (pPos qNeg : ℝ) (C : Setoid V) : ℝ :=
  G.inPosCount C * Real.log pPos + G.inNegCount C * Real.log (1 - pPos) +
    G.outPosCount C * Real.log (1 - qNeg) + G.outNegCount C * Real.log qNeg

/-- Uniformly weighted Correlation Clustering instance derived from `G`'s signs with positive
weight `wPos` and negative weight `wNeg`. -/
def CCInstance.withUniformWeights (G : CCInstance V) {wPos wNeg : ℝ}
    (hwPos : 0 ≤ wPos) (hwNeg : 0 ≤ wNeg) : CCInstance V where
  sign := G.sign
  sign_symm := G.sign_symm
  weight u v := if G.sign u v then wPos else wNeg
  weight_symm u v := by simp only [G.sign_symm u v]
  weight_nonneg u v := by split_ifs <;> assumption

/-- Section 1.1 (`main.tex:335-366`): maximizing the log-likelihood `ℓ(G; C)` is equivalent to
minimizing the weighted MinDisagree objective with `w⁺ = log (p⁺ / (1 - q⁻))` and
`w⁻ = log (q⁻ / (1 - p⁺))`, because their sum equals the `C`-independent constant
`|E⁺| log p⁺ + |E⁻| log q⁻`. -/
theorem CCInstance.logLikelihood_eq_const_sub_clusteringCost (G : CCInstance V)
    {pPos qNeg : ℝ} (hp0 : 0 < pPos) (hp1 : pPos < 1) (hq0 : 0 < qNeg) (hq1 : qNeg < 1)
    (hpq : 1 < pPos + qNeg) (C : Setoid V) :
    let wPos := Real.log (pPos / (1 - qNeg))
    let wNeg := Real.log (qNeg / (1 - pPos))
    have hwPos : 0 ≤ wPos := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    have hwNeg : 0 ≤ wNeg := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    G.logLikelihood pPos qNeg C =
      (G.posEdgeCount * Real.log pPos + G.negEdgeCount * Real.log qNeg) -
        (G.withUniformWeights hwPos hwNeg).clusteringCost C := by
  classical
  intro wPos wNeg hwPos hwNeg
  have hpos_split : G.inPosCount C + G.outPosCount C = G.posEdgeCount := by
    simp only [CCInstance.inPosCount, CCInstance.outPosCount, CCInstance.posEdgeCount,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : u ≠ v <;> by_cases h2 : G.sign u v = true <;> by_cases h3 : C.r u v <;>
      simp [h1, h2, h3]
  have hneg_split : G.inNegCount C + G.outNegCount C = G.negEdgeCount := by
    simp only [CCInstance.inNegCount, CCInstance.outNegCount, CCInstance.negEdgeCount,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : u ≠ v <;> by_cases h2 : G.sign u v = false <;> by_cases h3 : C.r u v <;>
      simp [h1, h2, h3]
  have hcost : (G.withUniformWeights hwPos hwNeg).clusteringCost C =
      G.outPosCount C * wPos + G.inNegCount C * wNeg := by
    simp only [CCInstance.clusteringCost, CCInstance.clusteringCostOn, CCInstance.outPosCount,
      CCInstance.inNegCount, CCInstance.withUniformWeights, CCInstance.edgeDisagrees]
    have hmul : ∀ (a : ℝ) (f : V → V → ℝ),
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v) * a =
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v * a := by
      intro a f
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _
    rw [hmul, hmul, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u ≠ v
      · by_cases hs : G.sign u v = true
        · by_cases hr : C.r u v <;> simp [huv, hs, hr]
        · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
          by_cases hr : C.r u v <;> simp [huv, hsf, hr]
      · simp [huv]
  have hwPos_eq : wPos = Real.log pPos - Real.log (1 - qNeg) :=
    Real.log_div hp0.ne' (by linarith)
  have hwNeg_eq : wNeg = Real.log qNeg - Real.log (1 - pPos) :=
    Real.log_div hq0.ne' (by linarith)
  rw [hcost, hwPos_eq, hwNeg_eq, ← hpos_split, ← hneg_split]
  unfold CCInstance.logLikelihood
  ring

/-- Section 1.1, case (i) (`main.tex:367-369`): when `p⁺ < 1/2 < q⁻` and `p⁺ + q⁻ > 1`,
positive edges carry strictly higher log-likelihood weight than negative edges (`w⁺ > w⁻`). -/
theorem posWeight_gt_negWeight_of_lt_half {pPos qNeg : ℝ}
    (hp_half : pPos < 1 / 2) (hq_half : 1 / 2 < qNeg) (hq1 : qNeg < 1)
    (hpq : 1 < pPos + qNeg) :
    Real.log (qNeg / (1 - pPos)) < Real.log (pPos / (1 - qNeg)) := by
  apply Real.log_lt_log (div_pos (by linarith) (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have h1 : 0 < pPos + qNeg - 1 := by linarith
  have h2 : 0 < qNeg - pPos := by linarith
  nlinarith

/-- Section 1.1, case (ii) (`main.tex:369-371`): when `q⁻ < 1/2 < p⁺` and `p⁺ + q⁻ > 1`,
negative edges carry strictly higher log-likelihood weight than positive edges (`w⁻ > w⁺`). -/
theorem negWeight_gt_posWeight_of_lt_half {pPos qNeg : ℝ}
    (hq_half : qNeg < 1 / 2) (hp_half : 1 / 2 < pPos) (hp1 : pPos < 1)
    (hpq : 1 < pPos + qNeg) :
    Real.log (pPos / (1 - qNeg)) < Real.log (qNeg / (1 - pPos)) :=
  posWeight_gt_negWeight_of_lt_half hq_half hp_half hp1 (by linarith)

end GroundTruth

end Papers.arxiv_2108_05696
