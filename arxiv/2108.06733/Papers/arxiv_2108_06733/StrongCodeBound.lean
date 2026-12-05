module

/- Source paper attribution (adapted work):
   Adapted from: Ghurumuruhan Ganesan, "Strong Identification Codes for Graphs",
   arXiv:2108.06733 (v1), https://arxiv.org/abs/2108.06733
   (Discrete Mathematics, DOI: https://doi.org/10.1016/j.disc.2021.112475).
   Copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source preprint; no endorsement by the original author is
   implied.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2108_06733.Basic

/-!
# Probabilistic Upper and Lower Bounds on Minimum Strong Identification Codes

Two-sided extremal bounds on the minimum fraction $\theta_n(G, r) / n$ of vertices in an
identification code with index $r$ for finite graphs satisfying the $(r + d + 1)$-strong
neighborhood property, proved via probabilistic alteration over `ProbabilityTheory.setBernoulli` in
standard Lean axioms.

Given a finite graph $G = (V, E)$ of maximum degree $\Delta \geq 2$ satisfying
`Papers.arxiv_2108_06733.HasStrongNeighborhood G (r + d + 1)` with $r, d \geq 1$, sampling a random
vertex set $Z \sim \mathrm{setBer}(V, q)$ and adjoining the closed neighborhoods of all vertices $v$
that fail the index-$r$ identification condition produces an identification code
$Y = Z \cup \bigcup_{v \in Y_b} N[v]$ for every realization $Z$. Bounding the number of non-disjoint
closed neighborhoods $N[w]$ ($w \neq v$, $N[v] \cap N[w] \neq \emptyset$) by $\Delta^2$, controlling
the binomial lower tails on $N[v]$ and $N[v] \setminus N[w]$, and optimizing the sampling
probability at $q_0 = 1 - (2 r (\Delta + 1)^{r + 2} (d + 1))^{-1 / d} \in (0, 1)$ yields
$$\frac{1}{\Delta + 1} \leq \frac{\theta_n(G, r)}{|V|} \leq
  1 - \frac{c(d, r)}{(\Delta + 1)^{(r + 2) / d}},$$
where $c(d, r) = d (d + 1)^{-1 - 1 / d} (2 r)^{-1 / d} > 0$.

## Main declarations

- **Exponent constant**: `Papers.arxiv_2108_06733.strongCodeConst`,
  `Papers.arxiv_2108_06733.strongCodeConst_def`, `Papers.arxiv_2108_06733.strongCodeConst_pos`.
- **Alteration construction and deterministic repair**:
  `Papers.arxiv_2108_06733.IsBadStrongCodeVertex`,
  `Papers.arxiv_2108_06733.isBadStrongCodeVertex_def`,
  `Papers.arxiv_2108_06733.badStrongCodeSet`,
  `Papers.arxiv_2108_06733.badStrongCodeSet_def`,
  `Papers.arxiv_2108_06733.mem_badStrongCodeSet`,
  `Papers.arxiv_2108_06733.repairedStrongCode`,
  `Papers.arxiv_2108_06733.repairedStrongCode_def`,
  `Papers.arxiv_2108_06733.subset_repairedStrongCode_left`,
  `Papers.arxiv_2108_06733.IsBadStrongCodeVertex.closedNeighborSet_subset_repairedStrongCode`,
  `Papers.arxiv_2108_06733.IsBadStrongCodeVertex.le_ncard_sdiff_inter_repairedStrongCode`,
  `Papers.arxiv_2108_06733.isStrongIdentifyingCode_repairedStrongCode`.
- **Overlap degree bound, binomial lower tails, and expectation estimate**:
  `Papers.arxiv_2108_06733.card_filter_closedNeighborFinset_inter_nonempty_le`,
  `Papers.arxiv_2108_06733.setBernoulli_real_ncard_inter_lt_eq`,
  `Papers.arxiv_2108_06733.setBernoulli_real_ncard_inter_lt_le`,
  `Papers.arxiv_2108_06733.setBernoulli_real_ncard_closedNeighborSet_inter_lt_le`,
  `Papers.arxiv_2108_06733.setBernoulli_real_ncard_closedNeighborSet_sdiff_inter_lt_le`,
  `Papers.arxiv_2108_06733.integral_ncard_repairedStrongCode_le`.
- **Main bounds and hypercube specialization**:
  `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_div_le`,
  `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_bounds`,
  `Papers.arxiv_2108_06733.hypercubeGraph_strongIdentifyingCodeNumber_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2108.06733v1`), Section 2:
  - Line 361: `Papers.arxiv_2108_06733.strongCodeConst`,
    `Papers.arxiv_2108_06733.strongCodeConst_pos`.
  - Lines 371–385 (Eq. (2.4)): `Papers.arxiv_2108_06733.IsBadStrongCodeVertex`,
    `Papers.arxiv_2108_06733.badStrongCodeSet`,
    `Papers.arxiv_2108_06733.repairedStrongCode`,
    `Papers.arxiv_2108_06733.IsBadStrongCodeVertex.le_ncard_sdiff_inter_repairedStrongCode`,
    `Papers.arxiv_2108_06733.isStrongIdentifyingCode_repairedStrongCode`.
  - Lines 393–426 (Eqs. (2.5)–(2.9)):
    `Papers.arxiv_2108_06733.card_filter_closedNeighborFinset_inter_nonempty_le`,
    `Papers.arxiv_2108_06733.setBernoulli_real_ncard_inter_lt_eq`,
    `Papers.arxiv_2108_06733.setBernoulli_real_ncard_closedNeighborSet_inter_lt_le`,
    `Papers.arxiv_2108_06733.setBernoulli_real_ncard_closedNeighborSet_sdiff_inter_lt_le`,
    `Papers.arxiv_2108_06733.integral_ncard_repairedStrongCode_le`.
  - Theorem 1 (Eq. (2.3), lines 357–362 & 428–430):
    `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_div_le`,
    `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_bounds`,
    `Papers.arxiv_2108_06733.hypercubeGraph_strongIdentifyingCodeNumber_bounds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Papers.arxiv_2108_06733

open SimpleGraph

/-! ### 1. The Constant $c(d, r)$ -/

section Constant

/-- The positive constant $c(d, r) = d (d + 1)^{-1 - 1 / d} (2 r)^{-1 / d}$ governing the
probabilistic upper bound on strong identification codes. -/
noncomputable def strongCodeConst (d r : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) + 1) ^ (-(1 : ℝ) - 1 / (d : ℝ)) * (2 * (r : ℝ)) ^ (-(1 : ℝ) / (d : ℝ))

/-- Definitional expansion of `SimpleGraph.strongCodeConst`. -/
theorem strongCodeConst_def (d r : ℕ) :
    strongCodeConst d r =
      (d : ℝ) * ((d : ℝ) + 1) ^ (-(1 : ℝ) - 1 / (d : ℝ)) *
        (2 * (r : ℝ)) ^ (-(1 : ℝ) / (d : ℝ)) :=
  rfl

/-- For `1 ≤ d` and `1 ≤ r`, `SimpleGraph.strongCodeConst d r` is strictly positive. -/
theorem strongCodeConst_pos {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    0 < strongCodeConst d r := by
  rw [strongCodeConst_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  positivity

end Constant

/-! ### 2. Probabilistic Alteration Construction and Deterministic Repair -/

section Alteration

/-- Relative to a candidate vertex set `Z` and index `r`, a vertex `v` is bad if either
`G.closedNeighborSet v ∩ Z` has fewer than `r` vertices, or `G.closedNeighborSet v ∩ Z` has at
least `r` vertices while some vertex `w ≠ v` satisfies
`((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r`. -/
def IsBadStrongCodeVertex {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) (v : V) : Prop :=
  (G.closedNeighborSet v ∩ Z).ncard < r ∨
    (r ≤ (G.closedNeighborSet v ∩ Z).ncard ∧
      ∃ w : V, w ≠ v ∧ ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r)

/-- Definitional expansion of `IsBadStrongCodeVertex`. -/
theorem isBadStrongCodeVertex_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) (v : V) :
    IsBadStrongCodeVertex G r Z v ↔
      (G.closedNeighborSet v ∩ Z).ncard < r ∨
        (r ≤ (G.closedNeighborSet v ∩ Z).ncard ∧
          ∃ w : V, w ≠ v ∧ ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r) :=
  Iff.rfl

/-- The set $Y_b$ of all bad vertices of `G` with respect to `Z` and index `r`. -/
def badStrongCodeSet {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) : Set V :=
  {v : V | IsBadStrongCodeVertex G r Z v}

/-- Definitional expansion of `badStrongCodeSet`. -/
theorem badStrongCodeSet_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) :
    badStrongCodeSet G r Z = {v : V | IsBadStrongCodeVertex G r Z v} :=
  rfl

/-- Membership in `badStrongCodeSet` is `IsBadStrongCodeVertex`. -/
@[simp, grind =]
theorem mem_badStrongCodeSet {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) (v : V) :
    v ∈ badStrongCodeSet G r Z ↔ IsBadStrongCodeVertex G r Z v :=
  Iff.rfl

/-- The altered vertex set $Y = Z \cup \bigcup_{v \in Y_b} N[v]$ obtained by adjoining to `Z` the
closed neighborhoods of all bad vertices. -/
def repairedStrongCode {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) : Set V :=
  Z ∪ G.setClosedNeighborSet (badStrongCodeSet G r Z)

/-- Definitional expansion of `repairedStrongCode`. -/
theorem repairedStrongCode_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) :
    repairedStrongCode G r Z = Z ∪ G.setClosedNeighborSet (badStrongCodeSet G r Z) :=
  rfl

/-- The initial sample `Z` is contained in `repairedStrongCode G r Z`. -/
theorem subset_repairedStrongCode_left {V : Type*} (G : SimpleGraph V) (r : ℕ) (Z : Set V) :
    Z ⊆ repairedStrongCode G r Z :=
  Set.subset_union_left

/-- Whenever `v` is bad with respect to `Z`, its entire closed neighborhood `G.closedNeighborSet v`
is contained in `repairedStrongCode G r Z`. -/
theorem IsBadStrongCodeVertex.closedNeighborSet_subset_repairedStrongCode {V : Type*}
    {G : SimpleGraph V} {r : ℕ} {Z : Set V} {v : V} (hv : IsBadStrongCodeVertex G r Z v) :
    G.closedNeighborSet v ⊆ repairedStrongCode G r Z := by
  intro x hx
  refine Or.inr ?_
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
  exact Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩

/-- If `G` satisfies `HasStrongNeighborhood G k` and `v` is bad for `(r, Z)`, then for every
`u ≠ v` the set `(G.closedNeighborSet v \ G.closedNeighborSet u) ∩ repairedStrongCode G r Z`
equals `G.closedNeighborSet v \ G.closedNeighborSet u` and therefore has cardinality at least `k`.
-/
theorem IsBadStrongCodeVertex.le_ncard_sdiff_inter_repairedStrongCode {V : Type*}
    {G : SimpleGraph V} {r k : ℕ} {Z : Set V} {v u : V}
    (hstrong : HasStrongNeighborhood G k) (hv : IsBadStrongCodeVertex G r Z v) (hvu : v ≠ u) :
    k ≤ ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ repairedStrongCode G r Z).ncard := by
  have heq :
      (G.closedNeighborSet v \ G.closedNeighborSet u) ∩ repairedStrongCode G r Z =
        G.closedNeighborSet v \ G.closedNeighborSet u :=
    Set.inter_eq_left.mpr (Set.sdiff_subset.trans hv.closedNeighborSet_subset_repairedStrongCode)
  rw [heq]
  exact hstrong hvu

/-- **Deterministic alteration repair**: on any finite vertex type, if `G` satisfies the `r`-strong
neighborhood property, then `repairedStrongCode G r Z` is an identification code with index `r` for
every subset `Z : Set V`. -/
theorem isStrongIdentifyingCode_repairedStrongCode {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hstrong : HasStrongNeighborhood G r) (Z : Set V) :
    IsStrongIdentifyingCode G r (repairedStrongCode G r Z) := by
  rw [isStrongIdentifyingCode_def]
  intro v u hvu
  by_cases hv : IsBadStrongCodeVertex G r Z v
  · exact hv.le_ncard_sdiff_inter_repairedStrongCode hstrong hvu
  · rw [isBadStrongCodeVertex_def] at hv
    push Not at hv
    have hZ : r ≤ ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ Z).ncard :=
      hv.2 hv.1 u hvu.symm
    exact hZ.trans (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (subset_repairedStrongCode_left G r Z)) (Set.toFinite _))

end Alteration

/-! ### 3. Closed-Neighborhood Overlap Bound, Binomial Tails, and Expectation Bound -/

section ExpectationBound

/-- For any vertex `v` in a finite decidable graph `G`, at most `G.maxDegree ^ 2` vertices `w ≠ v`
have closed neighborhoods intersecting `G.closedNeighborFinset v`: every such `w` is either a
direct neighbor of `v` (at most `G.maxDegree` vertices) or shares a neighbor `x ∈ N(v)` with
`w ∈ N(x) \ {v}` (at most `G.maxDegree * (G.maxDegree - 1)` vertices). -/
theorem card_filter_closedNeighborFinset_inter_nonempty_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(Finset.univ.filter fun w ↦
        w ≠ v ∧ (G.closedNeighborFinset v ∩ G.closedNeighborFinset w).Nonempty) ≤
      G.maxDegree ^ 2 := by
  let S₁ : Finset V := G.neighborFinset v
  let S₂ : Finset V := (G.neighborFinset v).biUnion fun x ↦ (G.neighborFinset x).erase v
  have hsub :
      (Finset.univ.filter fun w ↦
          w ≠ v ∧ (G.closedNeighborFinset v ∩ G.closedNeighborFinset w).Nonempty) ⊆
        S₁ ∪ S₂ := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hwv, x, hx⟩ := hw
    rw [Finset.mem_inter, mem_closedNeighborFinset, mem_closedNeighborFinset] at hx
    by_cases hadj : G.Adj v w
    · exact Finset.mem_union_left _ (by simpa [S₁] using hadj)
    · refine Finset.mem_union_right _ ?_
      rcases hx.1 with hxv | hvx
      · rcases hx.2 with hxw | hwx
        · exact (hwv (hxw.symm.trans hxv)).elim
        · exact (hadj (hxv ▸ hwx.symm)).elim
      · rcases hx.2 with hxw | hwx
        · exact (hadj (hxw ▸ hvx)).elim
        · simp only [S₂, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset]
          exact ⟨x, hvx, hwv, hwx.symm⟩
  have hcard₁ : #S₁ = G.degree v := G.card_neighborFinset_eq_degree v
  have hcard₂ : #S₂ ≤ G.degree v * (G.maxDegree - 1) := by
    calc
      #S₂ ≤ ∑ x ∈ G.neighborFinset v, #((G.neighborFinset x).erase v) := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ G.neighborFinset v, (G.maxDegree - 1) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hv_mem : v ∈ G.neighborFinset x := by
          rw [mem_neighborFinset] at hx ⊢
          exact hx.symm
        rw [Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree]
        have hdx := G.degree_le_maxDegree x
        omega
      _ = G.degree v * (G.maxDegree - 1) := by
        simp [card_neighborFinset_eq_degree]
  have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  calc
    #(Finset.univ.filter fun w ↦
        w ≠ v ∧ (G.closedNeighborFinset v ∩ G.closedNeighborFinset w).Nonempty)
      ≤ #(S₁ ∪ S₂) := Finset.card_le_card hsub
    _ ≤ #S₁ + #S₂ := Finset.card_union_le S₁ S₂
    _ ≤ G.degree v + G.degree v * (G.maxDegree - 1) := by omega
    _ ≤ G.maxDegree ^ 2 := by
      rcases hmax : G.maxDegree with _ | m
      · rw [hmax] at hdeg
        rw [Nat.le_zero.mp hdeg]
        simp
      · rw [hmax] at hdeg
        calc
          G.degree v + G.degree v * m = G.degree v * (m + 1) := by ring
          _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) hdeg
          _ = (m + 1) ^ 2 := (sq (m + 1)).symm

private lemma choose_le_pow (n l : ℕ) : n.choose l ≤ n ^ l := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n l)

/-- Exact binomial lower-tail formula for `(U ∩ Z).ncard < r` under
`ProbabilityTheory.setBernoulli Set.univ q` for any finite subset `U : Set V` of a countable type.
-/
theorem setBernoulli_real_ncard_inter_lt_eq {V : Type*} [Countable V] {U : Set V}
    (hU : U.Finite) (q : unitInterval) (r : ℕ) :
    (setBer((Set.univ : Set V), q)).real {Z : Set V | (U ∩ Z).ncard < r} =
      ∑ l ∈ Finset.range r,
        (U.ncard.choose l : ℝ) * (q : ℝ) ^ l * (1 - (q : ℝ)) ^ (U.ncard - l) := by
  have hpre :
      {Z : Set V | (U ∩ Z).ncard < r} =
        (Set.ncard ∘ fun Z : Set V ↦ Z ∩ U) ⁻¹' (Finset.range r : Set ℕ) := by
    ext Z
    simp [Set.inter_comm]
  have hmeas_ncard : Measurable (Set.ncard : Set V → ℕ) :=
    Measurable.of_discrete.comp <| ENat.measurable_iff.2 fun _ ↦
      Set.Countable.measurableSet <| Set.Countable.ofPred_finite.mono fun _ hs ↦
        Set.finite_of_encard_eq_coe hs
  have hmeas_inter : Measurable (fun Z : Set V ↦ Z ∩ U) := measurable_inter_const U
  have hmap :
      (setBer((Set.univ : Set V), q)).map (Set.ncard ∘ fun Z : Set V ↦ Z ∩ U) =
        (setBer(U, q)).map Set.ncard := by
    rw [← Measure.map_map hmeas_ncard hmeas_inter, map_inter_setBernoulli, Set.univ_inter]
  have hreal :
      (setBer((Set.univ : Set V), q)).real {Z : Set V | (U ∩ Z).ncard < r} =
        ((setBer(U, q)).map Set.ncard).real (Finset.range r : Set ℕ) := by
    rw [hpre, measureReal_def,
      ← Measure.map_apply (hmeas_ncard.comp hmeas_inter) MeasurableSet.of_discrete,
      hmap, ← measureReal_def]
  rw [hreal]
  have hrange : ((Finset.range r : Finset ℕ) : Set ℕ) = ⋃ l ∈ Finset.range r, ({l} : Set ℕ) := by
    ext l; simp
  rw [hrange, measureReal_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij) (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact map_ncard_setBernoulli_real_singleton hU q l

/-- General binomial lower-tail bound under `ProbabilityTheory.setBernoulli Set.univ q`: if a
subset `U : Set V` satisfies `r + k ≤ U.ncard` and `U.ncard ≤ M` with `1 ≤ M`, then the probability
that `(U ∩ Z).ncard < r` is at most `r * M ^ (r - 1) * (1 - q) ^ (k + 1)`. -/
theorem setBernoulli_real_ncard_inter_lt_le {V : Type*} [Finite V] {U : Set V}
    (q : unitInterval) {r k M : ℕ} (hlow : r + k ≤ U.ncard) (hhigh : U.ncard ≤ M)
    (hM : 1 ≤ M) :
    (setBer((Set.univ : Set V), q)).real {Z : Set V | (U ∩ Z).ncard < r} ≤
      (r : ℝ) * (M : ℝ) ^ (r - 1) * (1 - (q : ℝ)) ^ (k + 1) := by
  rw [setBernoulli_real_ncard_inter_lt_eq (Set.toFinite U) q r]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have h1q0 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr hq1
  have h1q1 : 1 - (q : ℝ) ≤ 1 := by linarith
  calc
    ∑ l ∈ Finset.range r,
        (U.ncard.choose l : ℝ) * (q : ℝ) ^ l * (1 - (q : ℝ)) ^ (U.ncard - l)
      ≤ ∑ _l ∈ Finset.range r, (M : ℝ) ^ (r - 1) * (1 - (q : ℝ)) ^ (k + 1) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [Finset.mem_range] at hl
        have hchoose_nat : U.ncard.choose l ≤ M ^ (r - 1) := calc
          U.ncard.choose l ≤ U.ncard ^ l := choose_le_pow U.ncard l
          _ ≤ M ^ l := Nat.pow_le_pow_left hhigh l
          _ ≤ M ^ (r - 1) := Nat.pow_le_pow_right hM (by omega)
        have hchoose : (U.ncard.choose l : ℝ) ≤ (M : ℝ) ^ (r - 1) := by
          exact_mod_cast hchoose_nat
        have hql : (q : ℝ) ^ l ≤ 1 := pow_le_one₀ hq0 hq1
        have h1ql : (1 - (q : ℝ)) ^ (U.ncard - l) ≤ (1 - (q : ℝ)) ^ (k + 1) :=
          pow_le_pow_of_le_one h1q0 h1q1 (by omega)
        calc
          (U.ncard.choose l : ℝ) * (q : ℝ) ^ l * (1 - (q : ℝ)) ^ (U.ncard - l)
            ≤ (M : ℝ) ^ (r - 1) * 1 * (1 - (q : ℝ)) ^ (k + 1) := by
              gcongr
          _ = (M : ℝ) ^ (r - 1) * (1 - (q : ℝ)) ^ (k + 1) := by ring
    _ = (r : ℝ) * (M : ℝ) ^ (r - 1) * (1 - (q : ℝ)) ^ (k + 1) := by
      simp [mul_assoc]

/-- Binomial lower-tail bound for `(G.closedNeighborSet v ∩ Z).ncard < r` in a finite nontrivial
graph satisfying `G.HasStrongNeighborhood (r + d + 1)`. -/
theorem setBernoulli_real_ncard_closedNeighborSet_inter_lt_le {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hstrong : HasStrongNeighborhood G (r + d + 1)) (q : unitInterval) (v : V) :
    (setBer((Set.univ : Set V), q)).real {Z : Set V | (G.closedNeighborSet v ∩ Z).ncard < r} ≤
      (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1) := by
  have hlow : r + d ≤ (G.closedNeighborSet v).ncard := by
    have h := hstrong.le_ncard_closedNeighborSet v
    omega
  have hhigh : (G.closedNeighborSet v).ncard ≤ G.maxDegree + 1 := by
    have hnotMem : v ∉ G.neighborSet v := G.notMem_neighborSet_self
    rw [closedNeighborSet_def, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      ncard_neighborSet]
    exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
  have hbound := setBernoulli_real_ncard_inter_lt_le q hlow hhigh (Nat.le_add_left 1 G.maxDegree)
  simpa using hbound

/-- Binomial lower-tail bound for `((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r`
for distinct vertices `v ≠ w` in a finite graph satisfying `HasStrongNeighborhood G (r + d + 1)`. -/
theorem setBernoulli_real_ncard_closedNeighborSet_sdiff_inter_lt_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hstrong : HasStrongNeighborhood G (r + d + 1)) (q : unitInterval) {v w : V} (hvw : v ≠ w) :
    (setBer((Set.univ : Set V), q)).real
        {Z : Set V | ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r} ≤
      (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2) := by
  have hlow : r + (d + 1) ≤ (G.closedNeighborSet v \ G.closedNeighborSet w).ncard := by
    have h := hstrong hvw
    omega
  have hhigh : (G.closedNeighborSet v \ G.closedNeighborSet w).ncard ≤ G.maxDegree + 1 := by
    have hsub : (G.closedNeighborSet v \ G.closedNeighborSet w).ncard ≤
        (G.closedNeighborSet v).ncard :=
      Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    have hnotMem : v ∉ G.neighborSet v := G.notMem_neighborSet_self
    have hclosed : (G.closedNeighborSet v).ncard = G.degree v + 1 := by
      rw [closedNeighborSet_def, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
        ncard_neighborSet]
    exact hsub.trans (hclosed ▸ Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
  have hbound := setBernoulli_real_ncard_inter_lt_le q hlow hhigh (Nat.le_add_left 1 G.maxDegree)
  simpa using hbound

private lemma integral_ncard_setBernoulli_univ {V : Type*} [Fintype V] (q : unitInterval) :
    ∫ Z : Set V, (Z.ncard : ℝ) ∂setBer((Set.univ : Set V), q) =
      (Fintype.card V : ℝ) * (q : ℝ) := by
  classical
  have hpoint (Z : Set V) :
      (Z.ncard : ℝ) = ∑ v : V, ({Z' : Set V | v ∈ Z'}).indicator (fun _ ↦ (1 : ℝ)) Z := by
    have hfin : Z = ((Finset.univ.filter (· ∈ Z) : Finset V) : Set V) := by
      ext v; simp
    conv_lhs => rw [hfin]
    rw [Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ Z <;> simp [hv]
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm (v : V) :
      ∫ Z : Set V, ({Z' : Set V | v ∈ Z'}).indicator (fun _ ↦ (1 : ℝ)) Z
          ∂setBer((Set.univ : Set V), q) = (q : ℝ) := by
    rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    have hcyl : {Z' : Set V | v ∈ Z'} = {Z' : Set V | (({v} : Finset V) : Set V) ⊆ Z'} := by
      ext Z'; simp
    rw [hcyl, setBernoulli_real_subset_finset q (Set.subset_univ _)]
    simp
  simp [hterm]

private lemma ncard_repairedStrongCode_cast_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (Z : Set V) :
    ((repairedStrongCode G r Z).ncard : ℝ) ≤
      (Z.ncard : ℝ) +
        ∑ v : V, ((G.closedNeighborSet v).ncard : ℝ) *
          ({Z' : Set V | IsBadStrongCodeVertex G r Z' v}).indicator (fun _ ↦ (1 : ℝ)) Z := by
  classical
  let B : Finset V := Finset.univ.filter fun v ↦ IsBadStrongCodeVertex G r Z v
  have hB : (B : Set V) = badStrongCodeSet G r Z := by
    ext v; simp [B]
  have hbad_le :
      (G.setClosedNeighborSet (badStrongCodeSet G r Z)).ncard ≤
        ∑ v ∈ B, (G.closedNeighborSet v).ncard := by
    rw [← hB, ← G.coe_finsetClosedNeighborFinset B, Set.ncard_coe_finset,
      G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [← Set.ncard_coe_finset, G.coe_closedNeighborFinset]
  have hunion :
      (repairedStrongCode G r Z).ncard ≤
        Z.ncard + ∑ v ∈ B, (G.closedNeighborSet v).ncard := by
    rw [repairedStrongCode_def]
    exact (Set.ncard_union_le Z _).trans (Nat.add_le_add_left hbad_le Z.ncard)
  have hcast :
      ((repairedStrongCode G r Z).ncard : ℝ) ≤
        (Z.ncard : ℝ) + ∑ v ∈ B, ((G.closedNeighborSet v).ncard : ℝ) := by
    exact_mod_cast hunion
  refine hcast.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : IsBadStrongCodeVertex G r Z v <;> simp [hv]

private lemma nontrivial_of_two_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 2 ≤ G.maxDegree) : Nontrivial V := by
  by_contra hnot
  let _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
  have hzero : G.maxDegree = 0 := G.maxDegree_of_subsingleton
  omega

private lemma setBernoulli_real_isBadStrongCodeVertex_le {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hstrong : HasStrongNeighborhood G (r + d + 1)) (q : unitInterval) (v : V) :
    (setBer((Set.univ : Set V), q)).real {Z : Set V | IsBadStrongCodeVertex G r Z v} ≤
      (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1) +
        (G.maxDegree : ℝ) ^ 2 *
          ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)) := by
  classical
  set μ : Measure (Set V) := setBer((Set.univ : Set V), q)
  let W : Finset V := Finset.univ.filter fun w ↦
    w ≠ v ∧ (G.closedNeighborFinset v ∩ G.closedNeighborFinset w).Nonempty
  have hbad_sub :
      {Z : Set V | IsBadStrongCodeVertex G r Z v} ⊆
        {Z : Set V | (G.closedNeighborSet v ∩ Z).ncard < r} ∪
          ⋃ w ∈ W,
            {Z : Set V | ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r} := by
    intro Z hZ
    rw [Set.mem_ofPred_eq, isBadStrongCodeVertex_def] at hZ
    rcases hZ with ha | ⟨hrZ, w, hwv, hbw⟩
    · exact Or.inl ha
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨w, ?_, hbw⟩)
      have hne : (G.closedNeighborFinset v ∩ G.closedNeighborFinset w).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint (G.closedNeighborSet v) (G.closedNeighborSet w) := by
          rw [← G.coe_closedNeighborFinset v, ← G.coe_closedNeighborFinset w,
            Finset.disjoint_coe, Finset.disjoint_iff_inter_eq_empty]
          exact hempty
        rw [hdisj.sdiff_eq_left] at hbw
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv, hne⟩
  have h1 := setBernoulli_real_ncard_closedNeighborSet_inter_lt_le G hstrong q v
  have hW_card : (#W : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 := by
    exact_mod_cast card_filter_closedNeighborFinset_inter_nonempty_le G v
  have hsumW :
      ∑ w ∈ W,
          μ.real {Z : Set V |
            ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r} ≤
        (#W : ℝ) *
          ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)) := by
    calc
      ∑ w ∈ W,
          μ.real {Z : Set V |
            ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r}
        ≤ ∑ _w ∈ W,
            (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hwv : w ≠ v := (Finset.mem_filter.mp hw).2.1
          exact setBernoulli_real_ncard_closedNeighborSet_sdiff_inter_lt_le G
            hstrong q hwv.symm
      _ = (#W : ℝ) *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)) := by
          simp
  have h1q0 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have hnonneg :
      (0 : ℝ) ≤ (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2) := by
    positivity
  calc
    μ.real {Z : Set V | IsBadStrongCodeVertex G r Z v}
      ≤ μ.real ({Z : Set V | (G.closedNeighborSet v ∩ Z).ncard < r} ∪
          ⋃ w ∈ W,
            {Z : Set V |
              ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r}) :=
        measureReal_mono hbad_sub
    _ ≤ μ.real {Z : Set V | (G.closedNeighborSet v ∩ Z).ncard < r} +
          μ.real (⋃ w ∈ W,
            {Z : Set V |
              ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r}) :=
        measureReal_union_le _ _
    _ ≤ μ.real {Z : Set V | (G.closedNeighborSet v ∩ Z).ncard < r} +
          ∑ w ∈ W, μ.real {Z : Set V |
            ((G.closedNeighborSet v \ G.closedNeighborSet w) ∩ Z).ncard < r} := by
        gcongr
        exact measureReal_biUnion_finset_le W _
    _ ≤ (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1) +
          (#W : ℝ) *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)) := by
        gcongr
    _ ≤ (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1) +
          (G.maxDegree : ℝ) ^ 2 *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)) := by
        gcongr

private lemma integral_closedNeighborSet_mul_indicator_bad_le {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hstrong : HasStrongNeighborhood G (r + d + 1)) (q : unitInterval) (v : V) :
    ∫ Z, ((G.closedNeighborSet v).ncard : ℝ) *
        ({Z' : Set V | IsBadStrongCodeVertex G r Z' v}).indicator (fun _ ↦ (1 : ℝ)) Z
        ∂setBer((Set.univ : Set V), q) ≤
      2 * (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by
  set μ : Measure (Set V) := setBer((Set.univ : Set V), q)
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete,
    smul_eq_mul, mul_one]
  have hprob_bad := setBernoulli_real_isBadStrongCodeVertex_le G hstrong q v
  have hncard_le : ((G.closedNeighborSet v).ncard : ℝ) ≤ (G.maxDegree : ℝ) + 1 := by
    have hnotMem : v ∉ G.neighborSet v := G.notMem_neighborSet_self
    have hnat : (G.closedNeighborSet v).ncard ≤ G.maxDegree + 1 := by
      rw [closedNeighborSet_def, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
        ncard_neighborSet]
      exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hempty : {Z : Set V | IsBadStrongCodeVertex G 0 Z v} = ∅ := by
      ext Z; simp [isBadStrongCodeVertex_def]
    simp [hempty]
  · have h1q0 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    have h1q1 : 1 - (q : ℝ) ≤ 1 := by linarith [q.2.1]
    have hΔ1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow_r1 :
        ((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) =
          ((G.maxDegree : ℝ) + 1) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr_pos]
    have hpow_le : ((G.maxDegree : ℝ) + 1) ^ r ≤ ((G.maxDegree : ℝ) + 1) ^ (r + 2) :=
      pow_le_pow_right₀ hΔ1 (by omega)
    have hsq_le : (G.maxDegree : ℝ) ^ 2 ≤ ((G.maxDegree : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have hpow_d : (1 - (q : ℝ)) ^ (d + 2) ≤ (1 - (q : ℝ)) ^ (d + 1) :=
      pow_le_pow_of_le_one h1q0 h1q1 (by omega)
    have hterm1 :
        ((G.maxDegree : ℝ) + 1) *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1)) ≤
          (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by
      have heq :
          ((G.maxDegree : ℝ) + 1) *
              ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1)) =
            (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ r * (1 - (q : ℝ)) ^ (d + 1) := by
        calc
          ((G.maxDegree : ℝ) + 1) *
              ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1))
            = (r : ℝ) * (((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) + 1) ^ (r - 1)) *
                (1 - (q : ℝ)) ^ (d + 1) := by ring
          _ = (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ r * (1 - (q : ℝ)) ^ (d + 1) := by
              rw [hpow_r1]
      rw [heq]
      gcongr
    have hterm2 :
        ((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) ^ 2 *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2))) ≤
          (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by
      calc
        ((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) ^ 2 *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2)))
          ≤ ((G.maxDegree : ℝ) + 1) * (((G.maxDegree : ℝ) + 1) ^ 2 *
              ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1))) := by
            gcongr
        _ = (r : ℝ) * (((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) + 1) ^ (r - 1)) *
              ((G.maxDegree : ℝ) + 1) ^ 2 * (1 - (q : ℝ)) ^ (d + 1) := by ring
        _ = (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by
            rw [hpow_r1]; ring
    calc
      ((G.closedNeighborSet v).ncard : ℝ) * μ.real {Z : Set V | IsBadStrongCodeVertex G r Z v}
        ≤ ((G.maxDegree : ℝ) + 1) *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1) +
              (G.maxDegree : ℝ) ^ 2 *
                ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2))) := by
          gcongr
      _ = ((G.maxDegree : ℝ) + 1) *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 1)) +
          ((G.maxDegree : ℝ) + 1) * ((G.maxDegree : ℝ) ^ 2 *
            ((r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r - 1) * (1 - (q : ℝ)) ^ (d + 2))) := by ring
      _ ≤ (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) +
            (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) :=
          add_le_add hterm1 hterm2
      _ = 2 * (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by ring

/-- Expected size upper bound for the altered identification code `G.repairedStrongCode r Z` under
`Z ~ setBer(Set.univ, q)` when `2 ≤ G.maxDegree` and `G.HasStrongNeighborhood (r + d + 1)`. -/
theorem integral_ncard_repairedStrongCode_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ} (hΔ : 2 ≤ G.maxDegree)
    (hstrong : HasStrongNeighborhood G (r + d + 1)) (q : unitInterval) :
    ∫ Z, ((repairedStrongCode G r Z).ncard : ℝ) ∂setBer((Set.univ : Set V), q) ≤
      (Fintype.card V : ℝ) *
        ((q : ℝ) + 2 * (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) *
          (1 - (q : ℝ)) ^ (d + 1)) := by
  classical
  let _ : Nontrivial V := nontrivial_of_two_le_maxDegree G hΔ
  let μ : Measure (Set V) := setBer((Set.univ : Set V), q)
  have hmono :
      ∫ Z, ((repairedStrongCode G r Z).ncard : ℝ) ∂μ ≤
        ∫ Z, ((Z.ncard : ℝ) +
          ∑ v : V, ((G.closedNeighborSet v).ncard : ℝ) *
            ({Z' : Set V | IsBadStrongCodeVertex G r Z' v}).indicator (fun _ ↦ (1 : ℝ)) Z) ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite (ncard_repairedStrongCode_cast_le G r)
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_ncard_setBernoulli_univ q,
    integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite] at hmono
  refine hmono.trans ?_
  calc
    (Fintype.card V : ℝ) * (q : ℝ) +
        ∑ v : V, ∫ Z, ((G.closedNeighborSet v).ncard : ℝ) *
          ({Z' : Set V | IsBadStrongCodeVertex G r Z' v}).indicator (fun _ ↦ (1 : ℝ)) Z ∂μ
      ≤ (Fintype.card V : ℝ) * (q : ℝ) +
          ∑ _v : V,
            2 * (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) * (1 - (q : ℝ)) ^ (d + 1) := by
        gcongr with v
        exact integral_closedNeighborSet_mul_indicator_bad_le G hstrong q v
    _ = (Fintype.card V : ℝ) *
          ((q : ℝ) + 2 * (r : ℝ) * ((G.maxDegree : ℝ) + 1) ^ (r + 2) *
            (1 - (q : ℝ)) ^ (d + 1)) := by
      simp [mul_add]

end ExpectationBound

/-! ### 4. Optimal Parameter Selection, Main Bounds, and Hypercube Realization -/

section MainBounds

/-- Probabilistic upper bound on the minimum fraction of vertices in an identification code with
index `r` when `1 ≤ r`, `1 ≤ d`, `2 ≤ G.maxDegree`, and `G.HasStrongNeighborhood (r + d + 1)`. -/
theorem strongIdentifyingCodeNumber_div_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hΔ : 2 ≤ G.maxDegree)
    (hstrong : HasStrongNeighborhood G (r + d + 1)) :
    (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ≤
      1 - strongCodeConst d r / ((G.maxDegree : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) := by
  classical
  let _ : Nontrivial V := nontrivial_of_two_le_maxDegree G hΔ
  let M : ℝ := (G.maxDegree : ℝ) + 1
  have hM_ge : (3 : ℝ) ≤ M := by
    dsimp [M]
    have : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
    linarith
  have hM_pos : 0 < M := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let A : ℝ := 2 * (r : ℝ) * M ^ (r + 2) * ((d : ℝ) + 1)
  have hA_gt_one : 1 < A := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hd1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hMpow : (1 : ℝ) ≤ M ^ (r + 2) := one_le_pow₀ (by linarith)
    have h2rM : (2 : ℝ) ≤ 2 * (r : ℝ) * M ^ (r + 2) := by nlinarith
    have hprod : (4 : ℝ) ≤ (2 * (r : ℝ) * M ^ (r + 2)) * ((d : ℝ) + 1) := by nlinarith
    dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  let t₀ : ℝ := A ^ (-(1 : ℝ) / (d : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hA_pos _
  have ht₀_lt_one : t₀ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg hA_gt_one ?_
    exact div_neg_of_neg_of_pos (by norm_num) hd_pos
  let q₀ : unitInterval := ⟨1 - t₀, ⟨by linarith, by linarith⟩⟩
  have h1q₀ : 1 - (q₀ : ℝ) = t₀ := by simp [q₀]
  have hexp := integral_ncard_repairedStrongCode_le G (r := r) (d := d) hΔ hstrong q₀
  obtain ⟨Z, hZ⟩ := exists_le_integral
    (μ := setBer((Set.univ : Set V), q₀))
    (f := fun Z : Set V ↦ ((repairedStrongCode G r Z).ncard : ℝ))
    Integrable.of_finite
  have hstrong_r : HasStrongNeighborhood G r := hstrong.anti (by omega)
  have hcode : IsStrongIdentifyingCode G r (repairedStrongCode G r Z) :=
    isStrongIdentifyingCode_repairedStrongCode hstrong_r Z
  let C : Finset V := (repairedStrongCode G r Z).toFinset
  have hC_code : IsStrongIdentifyingCode G r (C : Set V) := by
    simpa [C] using hcode
  have htheta_nat : strongIdentifyingCodeNumber G r ≤ #C :=
    strongIdentifyingCodeNumber_le_of_isStrongIdentifyingCode hC_code
  have hcardC : (#C : ℝ) = ((repairedStrongCode G r Z).ncard : ℝ) := by
    have hncard : (repairedStrongCode G r Z).ncard = #C := by
      simpa [C] using Set.ncard_coe_finset C
    exact_mod_cast hncard.symm
  have htheta_le :
      (strongIdentifyingCodeNumber G r : ℝ) ≤
        (Fintype.card V : ℝ) *
          ((q₀ : ℝ) + 2 * (r : ℝ) * M ^ (r + 2) * (1 - (q₀ : ℝ)) ^ (d + 1)) := by
    have h1 : (strongIdentifyingCodeNumber G r : ℝ) ≤ (#C : ℝ) := by exact_mod_cast htheta_nat
    exact (h1.trans_eq hcardC).trans (hZ.trans hexp)
  have ht₀_pow_d : t₀ ^ d = A⁻¹ := by
    dsimp [t₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
    have hexp_eq : (-(1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by
      field_simp [hd_pos.ne']
    rw [hexp_eq, Real.rpow_neg_one]
  have hgamma :
      (q₀ : ℝ) + 2 * (r : ℝ) * M ^ (r + 2) * (1 - (q₀ : ℝ)) ^ (d + 1) =
        1 - strongCodeConst d r / M ^ (((r : ℝ) + 2) / (d : ℝ)) := by
    rw [h1q₀, pow_succ t₀ d, ht₀_pow_d]
    have hcancel : 2 * (r : ℝ) * M ^ (r + 2) * (A⁻¹ * t₀) = t₀ / ((d : ℝ) + 1) := by
      dsimp [A]
      have h2r_ne : 2 * (r : ℝ) ≠ 0 := by positivity
      have hMpow_ne : M ^ (r + 2) ≠ 0 := by positivity
      field_simp [h2r_ne, hMpow_ne, hd1_pos.ne']
    rw [hcancel]
    have hq_simp : (q₀ : ℝ) + t₀ / ((d : ℝ) + 1) = 1 - (d : ℝ) * ((d : ℝ) + 1)⁻¹ * t₀ := by
      change (1 - t₀) + t₀ / ((d : ℝ) + 1) = 1 - (d : ℝ) * ((d : ℝ) + 1)⁻¹ * t₀
      field_simp [hd1_pos.ne']
      ring
    rw [hq_simp]
    congr 1
    have ht₀_fact :
        t₀ = (2 * (r : ℝ)) ^ (-(1 : ℝ) / (d : ℝ)) *
          (M ^ (r + 2)) ^ (-(1 : ℝ) / (d : ℝ)) *
          ((d : ℝ) + 1) ^ (-(1 : ℝ) / (d : ℝ)) := by
      dsimp [t₀, A]
      rw [Real.mul_rpow (by positivity) hd1_pos.le,
        Real.mul_rpow (by positivity) (by positivity)]
    have hM_rpow :
        (M ^ (r + 2)) ^ (-(1 : ℝ) / (d : ℝ)) = (M ^ (((r : ℝ) + 2) / (d : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast M (r + 2), ← Real.rpow_mul hM_pos.le]
      push_cast
      have hexp_M : ((r : ℝ) + 2) * (-(1 : ℝ) / (d : ℝ)) = -(((r : ℝ) + 2) / (d : ℝ)) := by ring
      rw [hexp_M, Real.rpow_neg hM_pos.le]
    have hd1_rpow :
        ((d : ℝ) + 1) ^ (-(1 : ℝ) - 1 / (d : ℝ)) =
          ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1) ^ (-(1 : ℝ) / (d : ℝ)) := by
      have hexp_d : -(1 : ℝ) - 1 / (d : ℝ) = (-1 : ℝ) + (-(1 : ℝ) / (d : ℝ)) := by ring
      rw [hexp_d, Real.rpow_add hd1_pos, Real.rpow_neg_one]
    rw [ht₀_fact, hM_rpow, strongCodeConst_def, hd1_rpow, div_eq_mul_inv]
    ring
  rw [hgamma] at htheta_le
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hcard_pos).mpr (by linarith)

/-- Two-sided bounds on the minimum fraction of vertices in an identification code with index `r`
for any finite graph `G` of maximum degree `G.maxDegree ≥ 2` satisfying the
`(r + d + 1)`-strong neighborhood property with `1 ≤ r` and `1 ≤ d`:
$$
  \frac{1}{\Delta + 1}
    \leq \frac{\theta_n(G, r)}{|V|}
    \leq 1 - \frac{c(d, r)}{(\Delta + 1)^{(r + 2) / d}}.
$$ -/
theorem strongIdentifyingCodeNumber_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hΔ : 2 ≤ G.maxDegree)
    (hstrong : HasStrongNeighborhood G (r + d + 1)) :
    1 / ((G.maxDegree : ℝ) + 1) ≤
        (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ∧
      (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ≤
        1 - strongCodeConst d r / ((G.maxDegree : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) := by
  let _ : Nontrivial V := nontrivial_of_two_le_maxDegree G hΔ
  exact ⟨one_div_maxDegree_add_one_le_strongIdentifyingCodeNumber_div G hr
      (hstrong.anti (by omega)),
    strongIdentifyingCodeNumber_div_le G hr hd hΔ hstrong⟩

/-- Concrete instantiation of `strongIdentifyingCodeNumber_bounds` on the hypercube
graph `SimpleGraph.hypercubeGraph (r + d + 2)` for every `1 ≤ r` and `1 ≤ d`, establishing both the
two-sided density bounds and strict nontriviality
`(strongIdentifyingCodeNumber (SimpleGraph.hypercubeGraph (r + d + 2)) r : ℝ) < 2 ^ (r + d + 2)`.
-/
theorem hypercubeGraph_strongIdentifyingCodeNumber_bounds {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    1 / (((r + d + 2 : ℕ) : ℝ) + 1) ≤
        (strongIdentifyingCodeNumber (SimpleGraph.hypercubeGraph (r + d + 2)) r : ℝ) /
          2 ^ (r + d + 2) ∧
      (strongIdentifyingCodeNumber (SimpleGraph.hypercubeGraph (r + d + 2)) r : ℝ) /
          2 ^ (r + d + 2) ≤
        1 - strongCodeConst d r /
          (((r + d + 2 : ℕ) : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) ∧
      (strongIdentifyingCodeNumber (SimpleGraph.hypercubeGraph (r + d + 2)) r : ℝ) <
        2 ^ (r + d + 2) := by
  have hΔ : 2 ≤ (hypercubeGraph (r + d + 2)).maxDegree := by
    rw [maxDegree_hypercubeGraph]
    omega
  have hstrong : HasStrongNeighborhood (hypercubeGraph (r + d + 2)) (r + d + 1) :=
    hypercubeGraph_hasStrongNeighborhood (r + d + 1)
  obtain ⟨hlow, hhigh⟩ :=
    strongIdentifyingCodeNumber_bounds (hypercubeGraph (r + d + 2)) hr hd hΔ hstrong
  have hcard : (Fintype.card (Fin (r + d + 2) → Bool) : ℝ) = 2 ^ (r + d + 2) := by
    simp
  rw [maxDegree_hypercubeGraph, hcard] at hlow hhigh
  refine ⟨hlow, hhigh, ?_⟩
  have hc_pos : 0 < strongCodeConst d r := strongCodeConst_pos hd hr
  have hden_pos : 0 < (((r + d + 2 : ℕ) : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) := by
    positivity
  have hquot_pos : 0 < strongCodeConst d r /
      (((r + d + 2 : ℕ) : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) :=
    div_pos hc_pos hden_pos
  have hdiv_lt_one :
      (strongIdentifyingCodeNumber (hypercubeGraph (r + d + 2)) r : ℝ) / 2 ^ (r + d + 2) < 1 :=
    by linarith
  have hpow_pos : (0 : ℝ) < 2 ^ (r + d + 2) := by positivity
  exact (div_lt_one hpow_pos).mp hdiv_lt_one

end MainBounds

end Papers.arxiv_2108_06733
