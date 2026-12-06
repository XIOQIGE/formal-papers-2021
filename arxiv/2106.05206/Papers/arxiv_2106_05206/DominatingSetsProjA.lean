module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2106_05206.DominatingSets

/-!
# Three-Step Discrete Nearest-Point Projection $P_A$ for Dominating Sets

Formalization of Section 4 (`Experiments with dominating sets`, lines 270–280) of Sean Deyo and
Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`), developing the exact
three-step discrete nearest-point projection `domProjA` onto `domSetA G η k`:

1. Base rounding `domBaseState` (`domBaseEdge`, `domBaseVert`);
2. Per-vertex incoming-edge maximization (`maxInEdgeVal`, `bestInEdge`), increment costs
   `domDelta1` and `domDelta0`, candidate states `domCandidateForSet`, and exact squared-distance
   decomposition (`dist_sq_domCandidateForSet`, `dist_sq_ge_of_mem_domSetA`);
3. Vertex ranking by $d_0(i) - d_1(i)$ (`domScoreDiff`, `IsDomRankedSet`, `domOptVertSet`) and the
   exactness theorem `isMetricProj_domProjA`.

## Main declarations

- **Step 1 (base state & increments)**: `Papers.arxiv_2106_05206.domBaseEdge`,
  `Papers.arxiv_2106_05206.domBaseVert`, `Papers.arxiv_2106_05206.domBaseState`,
  `Papers.arxiv_2106_05206.domBaseEdge_sq_le`,
  `Papers.arxiv_2106_05206.sq_sub_one_sub_sq_domBaseEdge`,
  `Papers.arxiv_2106_05206.sq_sub_eta_sub_sq_zero`, `Papers.arxiv_2106_05206.domDelta1`.
- **Step 2 (incoming-edge maximization & decomposition)**:
  `Papers.arxiv_2106_05206.maxInEdgeVal`, `Papers.arxiv_2106_05206.bestInEdge`,
  `Papers.arxiv_2106_05206.domDelta0`, `Papers.arxiv_2106_05206.domCandidateForSet`,
  `Papers.arxiv_2106_05206.domCandidateForSet_mem_domSetA_iff`,
  `Papers.arxiv_2106_05206.dist_sq_domBaseState_add_eq_sub`,
  `Papers.arxiv_2106_05206.dist_sq_domCandidateForSet`,
  `Papers.arxiv_2106_05206.dist_sq_ge_of_mem_domSetA`.
- **Step 3 (ranking & exact projection $P_A$)**: `Papers.arxiv_2106_05206.domScoreDiff`,
  `Papers.arxiv_2106_05206.IsDomRankedSet`,
  `Papers.arxiv_2106_05206.sum_sub_le_of_isDomRankedSet`,
  `Papers.arxiv_2106_05206.domOptVertSet`,
  `Papers.arxiv_2106_05206.isDomRankedSet_domOptVertSet`, `Papers.arxiv_2106_05206.domProjA`,
  `Papers.arxiv_2106_05206.domProjA_mem_domSetA`,
  `Papers.arxiv_2106_05206.isMetricProj_domProjA`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`):

- Section 4, lines 270–280 (three-step discrete projection $P_A$): `domBaseEdge`, `domBaseVert`,
  `domBaseState`, `domBaseEdge_sq_le`, `bestInEdge`, `domDelta1`, `domDelta0`,
  `domCandidateForSet`, `dist_sq_domCandidateForSet`, `dist_sq_ge_of_mem_domSetA`,
  `IsDomRankedSet`, `sum_sub_le_of_isDomRankedSet`, `domOptVertSet`, `domProjA`,
  `isMetricProj_domProjA`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Set SimpleGraph

private lemma sum_ite_eta_div {V : Type*} [Fintype V] [DecidableEq V] {η : ℝ} (hη : η ≠ 0)
    (S : Finset V) :
    (∑ i : V, (if i ∈ S then η else 0) / η) = (S.card : ℝ) := by
  have hdiv : ∀ i : V, (if i ∈ S then η else 0) / η = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, div_self hη]
  simp only [hdiv, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### Exact 3-Step Discrete Nearest-Point Projection $P_A$ onto `domSetA` -/

section ProjA

variable {V : Type*}

section Step1BaseState

variable {G : SimpleGraph V}

/-- Step 1 base edge rounding: $0$ if $x_e < 1 / 2$, and $1$ otherwise. -/
def domBaseEdge (z : DomStateSpace G) (e : DomDirectedEdge G) : ℝ :=
  if domEdgeCoord z e < 1 / 2 then 0 else 1
theorem domBaseEdge_def (z : DomStateSpace G) :
    domBaseEdge z = fun e ↦ if domEdgeCoord z e < 1 / 2 then 0 else 1 := by rfl
@[grind =] theorem domBaseEdge_apply (z : DomStateSpace G) (e : DomDirectedEdge G) :
    domBaseEdge z e = if domEdgeCoord z e < 1 / 2 then 0 else 1 := by rfl

/-- Step 1 base vertex setting: `domBaseVert z i = 0` for all $i \in V$. -/
def domBaseVert : DomStateSpace G → V → ℝ := fun _ _ ↦ 0
theorem domBaseVert_def : (domBaseVert (G := G)) = fun _ _ ↦ 0 := by rfl
@[simp, grind =] theorem domBaseVert_apply (z : DomStateSpace G) (i : V) :
    domBaseVert z i = 0 := by rfl

/-- Step 1 base state $(P_A^{\mathrm{base}}(x), 0)$ in `DomStateSpace G`. -/
def domBaseState (z : DomStateSpace G) : DomStateSpace G :=
  domMkState (WithLp.toLp 2 (domBaseEdge z)) (WithLp.toLp 2 (domBaseVert z))
theorem domBaseState_def (z : DomStateSpace G) :
    domBaseState z =
      domMkState (WithLp.toLp 2 (domBaseEdge z)) (WithLp.toLp 2 (domBaseVert z)) := by rfl
@[simp, grind =] theorem domEdgeCoord_domBaseState (z : DomStateSpace G) (e : DomDirectedEdge G) :
    domEdgeCoord (domBaseState z) e = domBaseEdge z e := by rfl
@[simp, grind =] theorem domVertCoord_domBaseState (z : DomStateSpace G) (i : V) :
    domVertCoord (domBaseState z) i = 0 := by rfl

/-- Every coordinate of `domBaseEdge z` takes values in $\{0, 1\}$. -/
theorem domBaseEdge_eq_zero_or_one (z : DomStateSpace G) (e : DomDirectedEdge G) :
    domBaseEdge z e = 0 ∨ domBaseEdge z e = 1 := by rw [domBaseEdge_apply]; split_ifs <;> simp

/-- `domBaseState z` satisfies the binary edge constraint `(A1)`. -/
theorem domEdgeCoord_domBaseState_eq_zero_or_one (z : DomStateSpace G) (e : DomDirectedEdge G) :
    domEdgeCoord (domBaseState z) e = 0 ∨ domEdgeCoord (domBaseState z) e = 1 :=
  domBaseEdge_eq_zero_or_one z e

/-- Nonnegativity of `domBaseEdge z e`. -/
theorem domBaseEdge_nonneg (z : DomStateSpace G) (e : DomDirectedEdge G) :
    0 ≤ domBaseEdge z e := by rcases domBaseEdge_eq_zero_or_one z e with h | h <;> linarith

/-- `domBaseEdge z e` minimizes `(domEdgeCoord z e - x') ^ 2` over $x' \in \{0, 1\}$. -/
theorem domBaseEdge_sq_le (z : DomStateSpace G) (e : DomDirectedEdge G) {x' : ℝ}
    (hx' : x' ∈ ({0, 1} : Set ℝ)) :
    (domEdgeCoord z e - domBaseEdge z e) ^ 2 ≤ (domEdgeCoord z e - x') ^ 2 := by
  rw [domBaseEdge_apply]
  rcases Set.mem_insert_iff.mp hx' with rfl | hx1
  · split_ifs with h <;> nlinarith
  · rw [Set.mem_singleton_iff.mp hx1]; split_ifs with h <;> nlinarith

/-- Squared-distance increment for setting $x_e = 1$ relative to `domBaseEdge`:
$(x_e - 1)^2 - (x_e - \mathrm{domBaseEdge}(z)_e)^2 = \max(0, 1 - 2 x_e)$. -/
theorem sq_sub_one_sub_sq_domBaseEdge (z : DomStateSpace G) (e : DomDirectedEdge G) :
    (domEdgeCoord z e - 1) ^ 2 - (domEdgeCoord z e - domBaseEdge z e) ^ 2 =
      max 0 (1 - 2 * domEdgeCoord z e) := by
  rw [domBaseEdge_apply]; split_ifs with h
  · rw [sub_zero, max_eq_right (by linarith)]; ring
  · rw [sub_self, max_eq_left (by linarith)]

/-- Squared-distance increment for setting $y_i = \eta$ relative to $y_i = 0$. -/
theorem sq_sub_eta_sub_sq_zero (η : ℝ) (z : DomStateSpace G) (i : V) :
    (domVertCoord z i - η) ^ 2 - (domVertCoord z i - 0) ^ 2 =
      η ^ 2 - 2 * η * domVertCoord z i := by ring

/-- Step 2 squared-distance increment $d_1(i) = \eta^2 - 2 \eta y_i$ for $y_i = \eta$. -/
def domDelta1 (η : ℝ) (z : DomStateSpace G) (i : V) : ℝ := η ^ 2 - 2 * η * domVertCoord z i
theorem domDelta1_def (η : ℝ) (z : DomStateSpace G) :
    domDelta1 η z = fun i ↦ η ^ 2 - 2 * η * domVertCoord z i := by rfl
@[grind =] theorem domDelta1_apply (η : ℝ) (z : DomStateSpace G) (i : V) :
    domDelta1 η z i = η ^ 2 - 2 * η * domVertCoord z i := by rfl

end Step1BaseState

section Step2Decomposition

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Maximum incoming edge value $\max_{j \to i} x_{j \to i}$ at vertex $i$. -/
def maxInEdgeVal (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) (i : V) : ℝ :=
  (inEdges G i).sup' (inEdges_nonempty G hIso i) (fun e ↦ domEdgeCoord z e)
theorem maxInEdgeVal_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) (i : V) :
    maxInEdgeVal G hIso z i =
      (inEdges G i).sup' (inEdges_nonempty G hIso i) (fun e ↦ domEdgeCoord z e) := by rfl

/-- Canonical incoming edge $j_{\max}(i) \to i$ achieving `maxInEdgeVal G hIso z i`. -/
def bestInEdge (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) (i : V) :
    DomDirectedEdge G :=
  (Finset.exists_mem_eq_sup' (inEdges_nonempty G hIso i) (fun e ↦ domEdgeCoord z e)).choose

/-- `bestInEdge G hIso z i` belongs to `inEdges G i`. -/
theorem bestInEdge_mem_inEdges (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (z : DomStateSpace G) (i : V) : bestInEdge G hIso z i ∈ inEdges G i :=
  (Finset.exists_mem_eq_sup' (inEdges_nonempty G hIso i) (fun e ↦ domEdgeCoord z e)).choose_spec.1

@[simp, grind =] theorem bestInEdge_head (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (z : DomStateSpace G) (i : V) : (bestInEdge G hIso z i).1.2 = i :=
  (mem_inEdges_iff G).mp (bestInEdge_mem_inEdges G hIso z i)

/-- `bestInEdge G hIso z i` attains `maxInEdgeVal G hIso z i`. -/
@[simp, grind =] theorem domEdgeCoord_bestInEdge (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (z : DomStateSpace G) (i : V) :
    domEdgeCoord z (bestInEdge G hIso z i) = maxInEdgeVal G hIso z i :=
  (Finset.exists_mem_eq_sup' (inEdges_nonempty G hIso i)
    (fun e ↦ domEdgeCoord z e)).choose_spec.2.symm

/-- Every incoming edge $e \in \mathrm{inEdges}\;G\;i$ has coordinate at most
`domEdgeCoord z (bestInEdge G hIso z i)`. -/
theorem le_domEdgeCoord_bestInEdge (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (z : DomStateSpace G) {i : V} {e : DomDirectedEdge G} (he : e ∈ inEdges G i) :
    domEdgeCoord z e ≤ domEdgeCoord z (bestInEdge G hIso z i) := by
  rw [domEdgeCoord_bestInEdge, maxInEdgeVal_def]
  exact Finset.le_sup' (fun e' ↦ domEdgeCoord z e') he

/-- Step 2 squared-distance increment $d_0(i) = \max(0, 1 - 2 x_{j_{\max}(i) \to i})$. -/
def domDelta0 (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) (i : V) : ℝ :=
  max 0 (1 - 2 * domEdgeCoord z (bestInEdge G hIso z i))
theorem domDelta0_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) :
    domDelta0 G hIso z =
      fun i ↦ max 0 (1 - 2 * domEdgeCoord z (bestInEdge G hIso z i)) := by rfl
@[grind =] theorem domDelta0_apply (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G)
    (i : V) :
    domDelta0 G hIso z i = max 0 (1 - 2 * domEdgeCoord z (bestInEdge G hIso z i)) := by rfl

/-- Nonnegativity of `domDelta0 G hIso z i`. -/
theorem domDelta0_nonneg (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (z : DomStateSpace G) (i : V) :
    0 ≤ domDelta0 G hIso z i := le_max_left 0 _

/-- Minimality of `domDelta0 G hIso z i` among all incoming edges $e \in \mathrm{inEdges}\;G\;i$. -/
theorem domDelta0_le_max_of_mem_inEdges (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (z : DomStateSpace G) {i : V} {e : DomDirectedEdge G} (he : e ∈ inEdges G i) :
    domDelta0 G hIso z i ≤ max 0 (1 - 2 * domEdgeCoord z e) := by
  have hle := le_domEdgeCoord_bestInEdge G hIso z he
  rw [domDelta0_apply]; exact max_le_max_left 0 (by linarith)

/-- Optimal candidate state for a prescribed dominating-vertex subset $S \subseteq V$: sets
$y_i = \eta$ and keeps `domBaseEdge z` on `inEdges G i` for $i \in S$, and sets $y_i = 0$ with
`bestInEdge G hIso z i` set to $1$ for $i \notin S$. -/
def domCandidateForSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ)
    (z : DomStateSpace G) (S : Finset V) : DomStateSpace G :=
  domMkState
    (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦
      if e.1.2 ∉ S ∧ e = bestInEdge G hIso z e.1.2 then 1 else domBaseEdge z e))
    (WithLp.toLp 2 (fun i : V ↦ if i ∈ S then η else 0))
theorem domCandidateForSet_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ)
    (z : DomStateSpace G) (S : Finset V) :
    domCandidateForSet G hIso η z S = domMkState
      (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦
        if e.1.2 ∉ S ∧ e = bestInEdge G hIso z e.1.2 then 1 else domBaseEdge z e))
      (WithLp.toLp 2 (fun i : V ↦ if i ∈ S then η else 0)) := by rfl
@[simp, grind =] theorem domEdgeCoord_domCandidateForSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (η : ℝ) (z : DomStateSpace G) (S : Finset V) (e : DomDirectedEdge G) :
    domEdgeCoord (domCandidateForSet G hIso η z S) e =
      if e.1.2 ∉ S ∧ e = bestInEdge G hIso z e.1.2 then 1 else domBaseEdge z e := by rfl
@[simp, grind =] theorem domVertCoord_domCandidateForSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    (η : ℝ) (z : DomStateSpace G) (S : Finset V) (i : V) :
    domVertCoord (domCandidateForSet G hIso η z S) i = if i ∈ S then η else 0 := by rfl

/-- For $\eta \ne 0$, decoding `domCandidateForSet G hIso η z S` recovers $S$. -/
@[simp, grind =] theorem domDecodeSet_domCandidateForSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i)
    {η : ℝ} (hη : η ≠ 0) (z : DomStateSpace G) (S : Finset V) :
    domDecodeSet η (domCandidateForSet G hIso η z S) = S := by
  ext i; by_cases hi : i ∈ S <;> simp [hi, hη.symm]

/-- For $0 < \eta$, `domCandidateForSet G hIso η z S ∈ domSetA G η k` iff $S.\mathrm{card} \le k$.
-/
theorem domCandidateForSet_mem_domSetA_iff (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ}
    (hη : 0 < η) (k : ℕ) (z : DomStateSpace G) (S : Finset V) :
    domCandidateForSet G hIso η z S ∈ domSetA G η k ↔ S.card ≤ k := by
  have hη_ne : η ≠ 0 := hη.ne'
  have hdiv : ∀ i : V,
      domVertCoord (domCandidateForSet G hIso η z S) i / η = if i ∈ S then 1 else 0 := fun i ↦ by
    rw [domVertCoord_domCandidateForSet]; by_cases hi : i ∈ S <;> simp [hi, div_self hη_ne]
  rw [mem_domSetA_iff, show (∑ i : V, domVertCoord (domCandidateForSet G hIso η z S) i / η) =
    (S.card : ℝ) from sum_ite_eta_div hη_ne S, Nat.cast_le]
  refine ⟨fun h ↦ h.2.2, fun hcard ↦ ⟨?_, ?_, hcard⟩⟩
  · intro e; rw [domEdgeCoord_domCandidateForSet]
    split_ifs; · exact Or.inr rfl
    · exact domBaseEdge_eq_zero_or_one z e
  · intro i
    refine ⟨by rw [domVertCoord_domCandidateForSet]; by_cases hi : i ∈ S <;> simp [hi], ?_⟩
    rw [hdiv i, ← inEdges_def G i]
    have hnonneg :
        ∀ e ∈ inEdges G i, 0 ≤ domEdgeCoord (domCandidateForSet G hIso η z S) e := fun e _ ↦ by
      rw [domEdgeCoord_domCandidateForSet]; split_ifs
      · norm_num
      · exact domBaseEdge_nonneg z e
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; linarith [Finset.sum_nonneg hnonneg]
    · let eStar := bestInEdge G hIso z i
      have he_val : domEdgeCoord (domCandidateForSet G hIso η z S) eStar = 1 := by
        rw [domEdgeCoord_domCandidateForSet, ite_eq_left_iff]
        intro hnot; exfalso; apply hnot; rw [bestInEdge_head G hIso z i]; exact ⟨hi, rfl⟩
      simp only [hi, ↓reduceIte, zero_add]
      exact he_val.symm.trans_le (Finset.single_le_sum hnonneg (bestInEdge_mem_inEdges G hIso z i))

private lemma dist_sq_per_vertex (z w : DomStateSpace G) :
    dist z w ^ 2 = ∑ i : V, ((domVertCoord z i - domVertCoord w i) ^ 2 +
      ∑ e ∈ inEdges G i, (domEdgeCoord z e - domEdgeCoord w e) ^ 2) := by
  rw [dist_domStateSpace_sq, sum_domDirectedEdge_eq_sum_inEdges G, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_ite_mem_compl (S : Finset V) (f g : V → ℝ) :
    (∑ i : V, if i ∈ S then f i else g i) = (∑ i ∈ S, f i) + (∑ i ∈ Sᶜ, g i) := by
  rw [← Finset.union_compl S, Finset.sum_union disjoint_compl_right]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]

/-- Algebraic rewriting of the per-vertex squared-distance decomposition into a constant base term
minus $\sum_{i \in S} (d_0(i) - d_1(i))$. -/
theorem dist_sq_domBaseState_add_eq_sub (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ)
    (z : DomStateSpace G) (S : Finset V) :
    dist z (domBaseState z) ^ 2 + (∑ i ∈ S, domDelta1 η z i) +
        (∑ i ∈ Sᶜ, domDelta0 G hIso z i) =
      dist z (domBaseState z) ^ 2 + (∑ i : V, domDelta0 G hIso z i) -
        ∑ i ∈ S, (domDelta0 G hIso z i - domDelta1 η z i) := by
  have hpart : (∑ i : V, domDelta0 G hIso z i) =
      (∑ i ∈ S, domDelta0 G hIso z i) + (∑ i ∈ Sᶜ, domDelta0 G hIso z i) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  linarith [Finset.sum_sub_distrib (s := S) (domDelta0 G hIso z) (domDelta1 η z)]

/-- Exact squared-distance attainment by `domCandidateForSet`:
$\mathrm{dist}(z, \mathrm{domCandidateForSet}(z, S))^2 =
\mathrm{dist}(z, \mathrm{domBaseState}(z))^2 + \sum_{i \in S} d_1(i) + \sum_{i \in S^c} d_0(i)$. -/
theorem dist_sq_domCandidateForSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ)
    (z : DomStateSpace G) (S : Finset V) :
    dist z (domCandidateForSet G hIso η z S) ^ 2 =
      dist z (domBaseState z) ^ 2 + (∑ i ∈ S, domDelta1 η z i) +
        (∑ i ∈ Sᶜ, domDelta0 G hIso z i) := by
  rw [add_assoc, ← sum_ite_mem_compl S (domDelta1 η z) (domDelta0 G hIso z),
    dist_sq_per_vertex G z, dist_sq_per_vertex G z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · have hedges :
        ∑ e ∈ inEdges G i,
            (domEdgeCoord z e - domEdgeCoord (domCandidateForSet G hIso η z S) e) ^ 2 =
          ∑ e ∈ inEdges G i, (domEdgeCoord z e - domBaseEdge z e) ^ 2 :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [domEdgeCoord_domCandidateForSet, (mem_inEdges_iff G).mp he]; simp [hi]
    rw [hedges, domVertCoord_domCandidateForSet, domVertCoord_domBaseState]
    simp only [hi, ↓reduceIte, domEdgeCoord_domBaseState]
    linarith [sq_sub_eta_sub_sq_zero η z i, domDelta1_apply η z i]
  · let eStar := bestInEdge G hIso z i
    have he_mem : eStar ∈ inEdges G i := bestInEdge_mem_inEdges G hIso z i
    have hedges :
        (∑ e ∈ inEdges G i,
            (domEdgeCoord z e - domEdgeCoord (domCandidateForSet G hIso η z S) e) ^ 2) =
          (∑ e ∈ inEdges G i, (domEdgeCoord z e - domBaseEdge z e) ^ 2) +
            domDelta0 G hIso z i := by
      have h1 := Finset.add_sum_erase (inEdges G i)
        (fun e ↦ (domEdgeCoord z e - domEdgeCoord (domCandidateForSet G hIso η z S) e) ^ 2) he_mem
      have h2 := Finset.add_sum_erase (inEdges G i)
        (fun e ↦ (domEdgeCoord z e - domBaseEdge z e) ^ 2) he_mem
      rw [← h1, ← h2]
      have herase :
          ∑ e ∈ (inEdges G i).erase eStar,
              (domEdgeCoord z e - domEdgeCoord (domCandidateForSet G hIso η z S) e) ^ 2 =
            ∑ e ∈ (inEdges G i).erase eStar, (domEdgeCoord z e - domBaseEdge z e) ^ 2 :=
        Finset.sum_congr rfl fun e he ↦ by
          obtain ⟨hne, he_in⟩ := Finset.mem_erase.mp he
          rw [domEdgeCoord_domCandidateForSet, (mem_inEdges_iff G).mp he_in]; simp [eStar, hne]
      have he_star : domEdgeCoord (domCandidateForSet G hIso η z S) eStar = 1 := by
        rw [domEdgeCoord_domCandidateForSet, ite_eq_left_iff]
        intro hnot; exfalso; apply hnot; rw [bestInEdge_head G hIso z i]; exact ⟨hi, rfl⟩
      rw [herase, he_star]
      linarith [sq_sub_one_sub_sq_domBaseEdge z eStar, domDelta0_apply G hIso z i]
    rw [hedges, domVertCoord_domCandidateForSet, domVertCoord_domBaseState]
    simp only [hi, ↓reduceIte, domEdgeCoord_domBaseState]; ring

/-- Per-vertex cost lower bound on `domSetA`: for $0 < \eta$ and every
$z' \in \mathrm{domSetA}\;G\;\eta\;k$ with active set $S = \mathrm{domDecodeSet}\;\eta\;z'$,
$S.\mathrm{card} \le k$ and $\mathrm{dist}(z, z')^2 \ge \mathrm{dist}(z, \mathrm{domBaseState}(z))^2
+ \sum_{i \in S} d_1(i) + \sum_{i \in S^c} d_0(i)$. -/
theorem dist_sq_ge_of_mem_domSetA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ} (hη : 0 < η)
    {k : ℕ} (z : DomStateSpace G) {z' : DomStateSpace G} (hz' : z' ∈ domSetA G η k) :
    let S := domDecodeSet η z'
    S.card ≤ k ∧ dist z (domBaseState z) ^ 2 + (∑ i ∈ S, domDelta1 η z i) +
      (∑ i ∈ Sᶜ, domDelta0 G hIso z i) ≤ dist z z' ^ 2 := by
  intro S
  refine ⟨card_domDecodeSet_le_of_mem_domSetA G hη.ne' hz', ?_⟩
  obtain ⟨hA1, hA2, _⟩ := (mem_domSetA_iff G).mp hz'
  have hmem01 : ∀ e : DomDirectedEdge G, domEdgeCoord z' e ∈ ({0, 1} : Set ℝ) := fun e ↦ by
    rcases hA1 e with h0 | h1; · simp [h0]
    · simp [h1]
  rw [add_assoc, ← sum_ite_mem_compl S (domDelta1 η z) (domDelta0 G hIso z),
    dist_sq_per_vertex G z, dist_sq_per_vertex G z, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [domVertCoord_domBaseState, domEdgeCoord_domBaseState]
  by_cases hi : i ∈ S
  · have hyi : domVertCoord z' i = η := mem_domDecodeSet_iff.mp hi
    have hedges : ∑ e ∈ inEdges G i, (domEdgeCoord z e - domBaseEdge z e) ^ 2 ≤
        ∑ e ∈ inEdges G i, (domEdgeCoord z e - domEdgeCoord z' e) ^ 2 :=
      Finset.sum_le_sum fun e _ ↦ domBaseEdge_sq_le z e (hmem01 e)
    simp only [hi, ↓reduceIte, hyi]
    linarith [sq_sub_eta_sub_sq_zero η z i, domDelta1_apply η z i]
  · have hyi : domVertCoord z' i = 0 :=
      ((hA2 i).1).resolve_right fun hηi ↦ hi (mem_domDecodeSet_iff.mpr hηi)
    have hineq := (hA2 i).2
    rw [hyi, zero_div, zero_add, ← inEdges_def G i] at hineq
    have hex_one : ∃ e₀ ∈ inEdges G i, domEdgeCoord z' e₀ = 1 := by
      by_contra! hall
      linarith [Finset.sum_eq_zero fun e he ↦ (hA1 e).resolve_right (hall e he)]
    obtain ⟨e₀, he₀_mem, he₀_val⟩ := hex_one
    have herase_le : ∑ e ∈ (inEdges G i).erase e₀, (domEdgeCoord z e - domBaseEdge z e) ^ 2 ≤
        ∑ e ∈ (inEdges G i).erase e₀, (domEdgeCoord z e - domEdgeCoord z' e) ^ 2 :=
      Finset.sum_le_sum fun e _ ↦ domBaseEdge_sq_le z e (hmem01 e)
    have he₀_le : (domEdgeCoord z e₀ - domBaseEdge z e₀) ^ 2 + domDelta0 G hIso z i ≤
        (domEdgeCoord z e₀ - domEdgeCoord z' e₀) ^ 2 := by
      rw [he₀_val]
      linarith [sq_sub_one_sub_sq_domBaseEdge z e₀,
        domDelta0_le_max_of_mem_inEdges G hIso z he₀_mem]
    have hsum_base :=
      Finset.add_sum_erase (inEdges G i) (fun e ↦ (domEdgeCoord z e - domBaseEdge z e) ^ 2) he₀_mem
    have hsum_z' := Finset.add_sum_erase (inEdges G i)
      (fun e ↦ (domEdgeCoord z e - domEdgeCoord z' e) ^ 2) he₀_mem
    simp only [hi, ↓reduceIte, hyi]; linarith

end Step2Decomposition

section Step3RankingAndProjA

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Per-vertex score difference $d_0(i) - d_1(i)$ governing the Step 3 vertex ranking in $P_A$. -/
def domScoreDiff (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (z : DomStateSpace G) (i : V) : ℝ :=
  domDelta0 G hIso z i - domDelta1 η z i
theorem domScoreDiff_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (z : DomStateSpace G) :
    domScoreDiff G hIso η z = fun i ↦ domDelta0 G hIso z i - domDelta1 η z i := by rfl
@[simp, grind =] theorem domScoreDiff_apply (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ)
    (z : DomStateSpace G) (i : V) :
    domScoreDiff G hIso η z i = domDelta0 G hIso z i - domDelta1 η z i := by rfl

/-- Step 3 vertex-ranking optimality criterion under budget $k = |D|$:
$S^*.\mathrm{card} \le k$, $d_1(i) \le d_0(i)$ on $S^*$, $\{i \mid d_1(i) < d_0(i)\} \subseteq S^*$
when $|\{i \mid d_1(i) < d_0(i)\}| \le k$, and otherwise $S^*.\mathrm{card} = k$ with
$d_0(j) - d_1(j) \le d_0(i) - d_1(i)$ for all $i \in S^*$ and $j \notin S^*$. -/
def IsDomRankedSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ) (z : DomStateSpace G)
    (Sstar : Finset V) : Prop :=
  let posVerts := Finset.univ.filter (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)
  Sstar.card ≤ k ∧ (∀ i ∈ Sstar, domDelta1 η z i ≤ domDelta0 G hIso z i) ∧
    (posVerts.card ≤ k → posVerts ⊆ Sstar) ∧
    (k < posVerts.card → Sstar.card = k ∧ ∀ i ∈ Sstar, ∀ j ∉ Sstar,
      domDelta0 G hIso z j - domDelta1 η z j ≤ domDelta0 G hIso z i - domDelta1 η z i)
theorem isDomRankedSet_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) (Sstar : Finset V) :
    IsDomRankedSet G hIso η k z Sstar ↔
      let posVerts := Finset.univ.filter (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)
      Sstar.card ≤ k ∧ (∀ i ∈ Sstar, domDelta1 η z i ≤ domDelta0 G hIso z i) ∧
        (posVerts.card ≤ k → posVerts ⊆ Sstar) ∧
        (k < posVerts.card → Sstar.card = k ∧ ∀ i ∈ Sstar, ∀ j ∉ Sstar,
          domDelta0 G hIso z j - domDelta1 η z j ≤
            domDelta0 G hIso z i - domDelta1 η z i) := by exact Iff.rfl

/-- Any subset $S^* \subseteq V$ satisfying `IsDomRankedSet` maximizes $\sum_{i \in S} (d_0 - d_1)$
over all subsets $S \subseteq V$ with $S.\mathrm{card} \le k$. -/
theorem sum_sub_le_of_isDomRankedSet {hIso : ∀ i : V, ∃ j : V, G.Adj j i} {η : ℝ} {k : ℕ}
    {z : DomStateSpace G} {Sstar : Finset V} (hSstar : IsDomRankedSet G hIso η k z Sstar)
    {S : Finset V} (hS : S.card ≤ k) :
    ∑ i ∈ S, (domDelta0 G hIso z i - domDelta1 η z i) ≤
      ∑ i ∈ Sstar, (domDelta0 G hIso z i - domDelta1 η z i) := by
  let w : V → ℝ := fun i ↦ domDelta0 G hIso z i - domDelta1 η z i
  let posVerts := Finset.univ.filter (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)
  obtain ⟨_, hnonneg, hsmall, hlarge⟩ := hSstar
  have hw_nonneg : ∀ i ∈ Sstar, 0 ≤ w i := fun i hi ↦ sub_nonneg.mpr (hnonneg i hi)
  have hsplit_S : (∑ i ∈ S, w i) = (∑ j ∈ S \ Sstar, w j) + (∑ i ∈ S ∩ Sstar, w i) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S Sstar), Finset.sdiff_union_inter]
  have hsplit_Sstar : (∑ i ∈ Sstar, w i) = (∑ i ∈ Sstar \ S, w i) + (∑ i ∈ S ∩ Sstar, w i) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Sstar S),
      Finset.sdiff_union_inter]
  suffices hdiff : (∑ j ∈ S \ Sstar, w j) ≤ ∑ i ∈ Sstar \ S, w i by
    linarith [hsplit_S, hsplit_Sstar]
  rcases le_or_gt posVerts.card k with hle | hgt
  · have hsub : posVerts ⊆ Sstar := hsmall hle
    have hle0 : ∑ j ∈ S \ Sstar, w j ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
      have hj_npos : j ∉ posVerts := fun hp ↦ (Finset.mem_sdiff.mp hj).2 (hsub hp)
      have hnot_lt : ¬ domDelta1 η z j < domDelta0 G hIso z j := by simpa [posVerts] using hj_npos
      dsimp only [w]; linarith
    have hge0 : 0 ≤ ∑ i ∈ Sstar \ S, w i :=
      Finset.sum_nonneg fun i hi ↦ hw_nonneg i (Finset.mem_sdiff.mp hi).1
    linarith
  · obtain ⟨hcard_eq, hrank⟩ := hlarge hgt
    have hcard_diff : (S \ Sstar).card ≤ (Sstar \ S).card := by
      have h1 := Finset.card_inter_add_card_sdiff S Sstar
      have h2 := Finset.card_inter_add_card_sdiff Sstar S
      rw [Finset.inter_comm] at h2; omega
    rcases (S \ Sstar).eq_empty_or_nonempty with hemp | hne_S
    · rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun i hi ↦ hw_nonneg i (Finset.mem_sdiff.mp hi).1
    · have hpos_card : 0 < (Sstar \ S).card :=
        lt_of_lt_of_le (Finset.card_pos.mpr hne_S) hcard_diff
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        Finset.exists_min_image (Sstar \ S) w (Finset.card_pos.mp hpos_card)
      have hi₀_Sstar : i₀ ∈ Sstar := (Finset.mem_sdiff.mp hi₀_mem).1
      have hleft : (∑ j ∈ S \ Sstar, w j) ≤ ((S \ Sstar).card : ℝ) * w i₀ := by
        calc (∑ j ∈ S \ Sstar, w j)
            ≤ ∑ _j ∈ S \ Sstar, w i₀ :=
              Finset.sum_le_sum fun j hj ↦ hrank i₀ hi₀_Sstar j (Finset.mem_sdiff.mp hj).2
          _ = ((S \ Sstar).card : ℝ) * w i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmid : ((S \ Sstar).card : ℝ) * w i₀ ≤ ((Sstar \ S).card : ℝ) * w i₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) (hw_nonneg i₀ hi₀_Sstar)
      have hright : ((Sstar \ S).card : ℝ) * w i₀ ≤ ∑ i ∈ Sstar \ S, w i := by
        calc ((Sstar \ S).card : ℝ) * w i₀
            = ∑ _i ∈ Sstar \ S, w i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Sstar \ S, w i := Finset.sum_le_sum fun i hi ↦ hi₀_min i hi
      linarith

/-- Canonical Step 3 optimal dominating-vertex subset `domOptVertSet G hIso η k z`: sorts
$\{i \in V \mid d_1(i) < d_0(i)\}$ by non-increasing $d_0(i) - d_1(i)$ and takes up to $k$
vertices. -/
def domOptVertSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) : Finset V :=
  ((((Finset.univ.filter (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)).toList).mergeSort
    (fun i j ↦ decide (domScoreDiff G hIso η z j ≤ domScoreDiff G hIso η z i))).take k).toFinset
theorem domOptVertSet_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) :
    domOptVertSet G hIso η k z =
      ((((Finset.univ.filter
          (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)).toList).mergeSort
        (fun i j ↦ decide (domScoreDiff G hIso η z j ≤
          domScoreDiff G hIso η z i))).take k).toFinset := by rfl

/-- `domOptVertSet G hIso η k z` satisfies `IsDomRankedSet G hIso η k z`. -/
theorem isDomRankedSet_domOptVertSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) : IsDomRankedSet G hIso η k z (domOptVertSet G hIso η k z) := by
  let posVerts := Finset.univ.filter (fun i : V ↦ domDelta1 η z i < domDelta0 G hIso z i)
  let leRel : V → V → Bool :=
    fun i j ↦ decide (domScoreDiff G hIso η z j ≤ domScoreDiff G hIso η z i)
  let L : List V := posVerts.toList.mergeSort leRel
  have hdef : domOptVertSet G hIso η k z = (L.take k).toFinset := rfl
  have hperm : L.Perm posVerts.toList := List.mergeSort_perm posVerts.toList leRel
  have hnodup : L.Nodup := (Finset.nodup_toList posVerts).perm hperm.symm
  have hlen : L.length = posVerts.card := hperm.length_eq.trans (Finset.length_toList posVerts)
  have hmem_L : ∀ v : V, v ∈ L ↔ v ∈ posVerts := fun _ ↦ hperm.mem_iff.trans Finset.mem_toList
  have hcard_S : (domOptVertSet G hIso η k z).card = (L.take k).length := by
    rw [hdef]; exact List.toFinset_card_of_nodup hnodup.take
  have hmem_S : ∀ v : V, v ∈ domOptVertSet G hIso η k z ↔ v ∈ L.take k := fun _ ↦ by
    rw [hdef, List.mem_toFinset]
  have hsub_pos : domOptVertSet G hIso η k z ⊆ posVerts := fun i hi ↦
    (hmem_L i).mp (List.mem_of_mem_take ((hmem_S i).mp hi))
  have hpair : L.Pairwise (fun i j ↦ leRel i j = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [leRel, decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun a b ↦ by simp only [leRel, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      posVerts.toList
  refine ⟨hcard_S.trans_le (List.length_take_le k L),
    fun i hi ↦ ((Finset.mem_filter.mp (hsub_pos hi)).2).le, ?_, ?_⟩
  · intro hle i hi
    rw [hmem_S, List.take_of_length_le (hlen.trans_le hle)]; exact (hmem_L i).mpr hi
  · intro hgt
    refine ⟨by rw [hcard_S, List.length_take, hlen]; exact Nat.min_eq_left hgt.le,
      fun i hi j hj ↦ ?_⟩
    have hi_lt : domDelta1 η z i < domDelta0 G hIso z i := (Finset.mem_filter.mp (hsub_pos hi)).2
    by_cases hjpos : j ∈ posVerts
    · have hj_L : j ∈ L := (hmem_L j).mpr hjpos
      rw [← L.take_append_drop k] at hj_L
      have hj_drop : j ∈ L.drop k :=
        (List.mem_append.mp hj_L).resolve_left fun htake ↦ hj ((hmem_S j).mpr htake)
      have hpair_split := hpair
      rw [← L.take_append_drop k, List.pairwise_append] at hpair_split
      have hrel := of_decide_eq_true (hpair_split.2.2 i ((hmem_S i).mp hi) j hj_drop)
      rwa [domScoreDiff_apply, domScoreDiff_apply] at hrel
    · have hj_nlt : ¬ domDelta1 η z j < domDelta0 G hIso z j := by simpa [posVerts] using hjpos
      linarith

/-- Cardinality bound `(domOptVertSet G hIso η k z).card ≤ k`. -/
theorem card_domOptVertSet_le (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) : (domOptVertSet G hIso η k z).card ≤ k :=
  (isDomRankedSet_domOptVertSet G hIso η k z).1

/-- `domOptVertSet G hIso η k z` maximizes $\sum_{i \in S} (d_0(i) - d_1(i))$ over $|S| \le k$. -/
theorem sum_sub_le_domOptVertSet (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) {k : ℕ}
    (z : DomStateSpace G) {S : Finset V} (hS : S.card ≤ k) :
    ∑ i ∈ S, (domDelta0 G hIso z i - domDelta1 η z i) ≤
      ∑ i ∈ domOptVertSet G hIso η k z, (domDelta0 G hIso z i - domDelta1 η z i) :=
  sum_sub_le_of_isDomRankedSet G (isDomRankedSet_domOptVertSet G hIso η k z) hS

/-- Exact three-step discrete nearest-point projection $P_A$ onto `domSetA G η k`. -/
def domProjA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) : DomStateSpace G :=
  domCandidateForSet G hIso η z (domOptVertSet G hIso η k z)
theorem domProjA_def (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ)
    (z : DomStateSpace G) :
    domProjA G hIso η k z =
      domCandidateForSet G hIso η z (domOptVertSet G hIso η k z) := by rfl

/-- For $\eta \ne 0$, decoding `domProjA G hIso η k z` recovers `domOptVertSet G hIso η k z`. -/
@[simp, grind =] theorem domDecodeSet_domProjA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ}
    (hη : η ≠ 0) (k : ℕ) (z : DomStateSpace G) :
    domDecodeSet η (domProjA G hIso η k z) = domOptVertSet G hIso η k z :=
  domDecodeSet_domCandidateForSet G hIso hη z _

/-- For $0 < \eta$, `domProjA G hIso η k z` belongs to `domSetA G η k`. -/
theorem domProjA_mem_domSetA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ} (hη : 0 < η)
    (k : ℕ) (z : DomStateSpace G) : domProjA G hIso η k z ∈ domSetA G η k :=
  (domCandidateForSet_mem_domSetA_iff G hIso hη k z _).mpr (card_domOptVertSet_le G hIso η k z)

/-- **Exactness of the three-step discrete projection $P_A$**: for $0 < \eta$ and any graph $G$
with no isolated vertices, `domProjA G hIso η k` is an exact metric projection selector onto
`domSetA G η k`. -/
theorem isMetricProj_domProjA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) {η : ℝ} (hη : 0 < η)
    (k : ℕ) : VariationalAnalysis.IsMetricProj (domSetA G η k) (domProjA G hIso η k) := by
  rw [VariationalAnalysis.isMetricProj_iff]
  intro z
  rw [VariationalAnalysis.mem_nearestPts_iff]
  refine ⟨domProjA_mem_domSetA G hIso hη k z, fun z' hz' ↦ ?_⟩
  obtain ⟨hScard, hge⟩ := dist_sq_ge_of_mem_domSetA G hIso hη z hz'
  have hopt := sum_sub_le_domOptVertSet G hIso η z hScard
  have heq_proj : dist z (domProjA G hIso η k z) ^ 2 =
      dist z (domBaseState z) ^ 2 + (∑ i : V, domDelta0 G hIso z i) -
        ∑ i ∈ domOptVertSet G hIso η k z, (domDelta0 G hIso z i - domDelta1 η z i) := by
    rw [domProjA_def, dist_sq_domCandidateForSet, dist_sq_domBaseState_add_eq_sub]
  have heq_z' := dist_sq_domBaseState_add_eq_sub G hIso η z (domDecodeSet η z')
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith [hge, hopt, heq_proj, heq_z'])

end Step3RankingAndProjA

end ProjA

end Papers.arxiv_2106_05206

end
