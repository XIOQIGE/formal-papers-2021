module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.KroneckerAndJoin

/-!
# Constructions of Hypoenergetic Graphs

Formalization of Section 4 of Jahfar T K and Chithra A V (`arXiv:2104.12082`): constructions of
hypoenergetic graphs via Kronecker products, `m`-shadow graphs, `m`-splitting graphs, and
`K_{1,m} × G` operations, together with Section 1 complete bipartite spectra and regular-graph
non-hypoenergeticity, and Remark 4.2 boundary counterexamples at `(m, p) = (1, 2)` and `(9, 6)`.

## Main declarations

- **Complete bipartite and complete graph energies**: `energy_completeBipartiteGraph`,
  `charpoly_adjMatrix_completeBipartiteGraph_self`, `isOrderenergetic_completeBipartiteGraph_self`,
  `isHypoenergetic_completeBipartiteGraph_of_ne`, `not_isHypoenergetic_top_fin`,
  `not_isHypoenergetic_of_isRegularOfDegree`.
- **Kronecker product hypoenergeticity**: `isHypoenergetic_tensorProd`,
  `IsOrderenergetic.tensorProd_hypoenergetic`,
  `energy_completeBipartiteGraph_tensorProd_star_three`,
  `isHypoenergetic_completeBipartite_tensorProd_star_three`.
- **Shadow and splitting graph hypoenergeticity**: `isHypoenergetic_shadowGraph`,
  `energy_shadowGraph_completeBipartiteGraph`, `isHypoenergetic_shadowGraph_completeBipartite`,
  `isHypoenergetic_shadowGraph_bipartiteDoubleCover`, `isHypoenergetic_multiSplittingGraph`.
- **Operations `G_1^m = K_{1,m} × G` on complete and non-hyperenergetic graphs**:
  `isHypoenergetic_completeBipartite_one_tensorProd_top`,
  `isHypoenergetic_completeBipartite_one_tensorProd_top_of_lt`,
  `energy_le_card_completeBipartite_one_tensorProd_top_of_le_floor`,
  `not_isHypoenergetic_completeBipartite_one_tensorProd_top_one_two`,
  `not_isHypoenergetic_completeBipartite_one_tensorProd_top_nine_six`,
  `isHypoenergetic_completeBipartite_one_tensorProd_of_not_isHyperenergetic`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 1 and
Section 4 (Hypoenergetic graphs):
- Section 1 (`K_{p,p}` spectrum & Gutman 2007 remark):
  `charpoly_adjMatrix_completeBipartiteGraph_self`, `isOrderenergetic_completeBipartiteGraph_self`,
  `not_isHypoenergetic_of_isRegularOfDegree`.
- Proposition 4.1: `isHypoenergetic_tensorProd`.
- Proposition 4.2: `IsOrderenergetic.tensorProd_hypoenergetic`.
- Example 4.1: `energy_completeBipartiteGraph_tensorProd_star_three`,
  `isHypoenergetic_completeBipartite_tensorProd_star_three`.
- Proposition 4.3: `isHypoenergetic_shadowGraph`.
- Example 4.2: `energy_shadowGraph_completeBipartiteGraph`,
  `isHypoenergetic_shadowGraph_completeBipartite`.
- Remark 4.1: `isHypoenergetic_shadowGraph_bipartiteDoubleCover`.
- Proposition 4.4: `isHypoenergetic_multiSplittingGraph`.
- Theorem 4.1: `isHypoenergetic_completeBipartite_one_tensorProd_top`.
- Remark 4.2: `not_isHypoenergetic_top_fin`,
  `isHypoenergetic_completeBipartite_one_tensorProd_top_of_lt`,
  `energy_le_card_completeBipartite_one_tensorProd_top_of_le_floor`,
  `not_isHypoenergetic_completeBipartite_one_tensorProd_top_one_two`,
  `not_isHypoenergetic_completeBipartite_one_tensorProd_top_nine_six`.
- Corollary 4.2: `isHypoenergetic_completeBipartite_one_tensorProd_of_not_isHyperenergetic`.

## Formalization Notes

See `README.md#formalization-notes` regarding the boundary equality case
`p = 4√m / (4√m - (m + 1))` (at `(m, p) = (1, 2)` and `(9, 6)`) in Remark 4.2.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Polynomial Papers.arxiv_2104_12082

/-! ### 1. Exact Energies of Complete Bipartite and Complete Graphs -/

section CanonicalGraphEnergies

private def completeBipartiteGraphEquivJoin (V W : Type*) :
    completeBipartiteGraph V W ≃g (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> simp

/-- For `1 ≤ r` and `1 ≤ s`, the complete bipartite graph `K_{r,s}` has energy `2 * √(r * s)`. -/
theorem energy_completeBipartiteGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).energy = 2 * Real.sqrt ((r : ℝ) * (s : ℝ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [(completeBipartiteGraphEquivJoin (Fin r) (Fin s)).energy_eq,
    SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def,
    SimpleGraph.charpoly_adjMatrix_join_bot_bot]
  simp only [Fintype.card_fin]
  set d : ℝ := Real.sqrt ((r : ℝ) * (s : ℝ))
  have hd_sq : d ^ 2 = (r : ℝ) * (s : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff :
      Polynomial.X ^ 2 - ((r : ℝ[X]) * (s : ℝ[X])) =
        (Polynomial.X - Polynomial.C d) * (Polynomial.X - Polynomial.C (-d)) := by
    calc
      Polynomial.X ^ 2 - ((r : ℝ[X]) * (s : ℝ[X]))
          = Polynomial.X ^ 2 - Polynomial.C (d ^ 2) := by
        rw [hd_sq, map_mul, map_natCast, map_natCast]
      _ = (Polynomial.X - Polynomial.C d) * (Polynomial.X - Polynomial.C (-d)) := by
        rw [map_pow, map_neg]
        ring
  rw [hdiff,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_singleton, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton,
    nsmul_eq_mul, abs_zero, mul_zero, zero_add, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), d]
  ring

/-- For `1 ≤ p`, the adjacency characteristic polynomial of `K_{p,p}` is
`X^(2p - 2) * (X - p) * (X + p)`. -/
theorem charpoly_adjMatrix_completeBipartiteGraph_self {p : ℕ} (hp : 1 ≤ p) (R : Type*)
    [CommRing R] :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix R).charpoly =
      Polynomial.X ^ (2 * p - 2) * (Polynomial.X - (p : R[X])) * (Polynomial.X + (p : R[X])) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [(completeBipartiteGraphEquivJoin (Fin p) (Fin p)).charpoly_adjMatrix_eq R,
    SimpleGraph.charpoly_adjMatrix_join_bot_bot]
  simp only [Fintype.card_fin]
  have h2p : p + p - 2 = 2 * p - 2 := by omega
  rw [h2p]
  ring

/-- For every `1 ≤ p`, the balanced complete bipartite graph `K_{p,p}` is orderenergetic
(`ε(K_{p,p}) = 2p`). -/
theorem isOrderenergetic_completeBipartiteGraph_self {p : ℕ} (hp : 1 ≤ p) :
    IsOrderenergetic (completeBipartiteGraph (Fin p) (Fin p)) := by
  rw [isOrderenergetic_def, energy_completeBipartiteGraph hp hp]
  have hsq : Real.sqrt ((p : ℝ) * (p : ℝ)) = (p : ℝ) := by
    rw [← sq]
    exact Real.sqrt_sq (Nat.cast_nonneg p)
  rw [hsq]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring

/-- For `1 ≤ r`, `1 ≤ s`, and `r ≠ s`, the unbalanced complete bipartite graph `K_{r,s}` is
hypoenergetic (`2 * √(r * s) < r + s`). -/
theorem isHypoenergetic_completeBipartiteGraph_of_ne {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hne : r ≠ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_completeBipartiteGraph hr hs]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hr' : (r : ℝ) ≠ (s : ℝ) := by exact_mod_cast hne
  have hsq : (2 * Real.sqrt ((r : ℝ) * (s : ℝ))) ^ 2 < ((r : ℝ) + (s : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr')]
  nlinarith [Real.sqrt_nonneg ((r : ℝ) * (s : ℝ))]

/-- For every `2 ≤ p`, the complete graph `K_p` on `Fin p` is non-hypoenergetic. -/
theorem not_isHypoenergetic_top_fin {p : ℕ} (hp : 2 ≤ p) :
    ¬ (⊤ : SimpleGraph (Fin p)).IsHypoenergetic := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isHypoenergetic_def, SimpleGraph.energy_top_of_nonempty, Fintype.card_fin,
    not_lt]
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

/-- Every finite `r`-regular graph with `1 ≤ r` is non-hypoenergetic (`|V| ≤ ε(G)`). -/
theorem not_isHypoenergetic_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 1 ≤ r) :
    ¬ G.IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, not_lt, SimpleGraph.energy_def]
  have hsq : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 =
      (Fintype.card V : ℝ) * (r : ℝ) := by
    rw [G.sum_adjEigenvalues_sq_eq_sum_degrees]
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbound : ∀ i : Fin (Fintype.card V), |G.adjEigenvalues i| ≤ (r : ℝ) := by
    intro i
    have h1 := G.adjEigenvalues_sq_le_maxNeighborDegreeSum i
    have hmax : G.maxNeighborDegreeSum ≤ r * r := by
      rw [SimpleGraph.maxNeighborDegreeSum_def]
      refine Finset.sup_le fun v _ ↦ ?_
      rw [SimpleGraph.neighborDegreeSum_def]
      have : ∑ u ∈ G.neighborFinset v, G.degree u = r * r := by
        simp_rw [hreg.degree_eq, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
          hreg.degree_eq, smul_eq_mul]
      omega
    have hmaxR : (G.maxNeighborDegreeSum : ℝ) ≤ (r : ℝ) ^ 2 := by
      exact_mod_cast (show G.maxNeighborDegreeSum ≤ r * r from hmax).trans_eq (by ring)
    nlinarith [abs_nonneg (G.adjEigenvalues i), sq_abs (G.adjEigenvalues i)]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsum_le : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 ≤
      (r : ℝ) * ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg _)
  nlinarith

end CanonicalGraphEnergies

/-! ### 2. Hypoenergetic Graph Constructions -/

section HypoenergeticConstructions

/-- The Kronecker product `G₁.tensorProd G₂` of two hypoenergetic graphs is hypoenergetic. -/
theorem isHypoenergetic_tensorProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : G₁.IsHypoenergetic) (h₂ : G₂.IsHypoenergetic) :
    (G₁.tensorProd G₂).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_tensorProd, Fintype.card_prod, Nat.cast_mul]
  rw [SimpleGraph.isHypoenergetic_def] at h₁ h₂
  have he₁ := G₁.energy_nonneg
  have he₂ := G₂.energy_nonneg
  nlinarith

/-- The Kronecker product `G₁.tensorProd G₂` of a nonempty orderenergetic graph `G₁` and a
hypoenergetic graph `G₂` is hypoenergetic. -/
theorem IsOrderenergetic.tensorProd_hypoenergetic {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : IsOrderenergetic G₁) (h₂ : G₂.IsHypoenergetic) :
    (G₁.tensorProd G₂).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_tensorProd, Fintype.card_prod, Nat.cast_mul]
  rw [isOrderenergetic_def] at h₁
  rw [SimpleGraph.isHypoenergetic_def] at h₂
  have hcard₁ : (0 : ℝ) < (Fintype.card V₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [h₁]
  exact mul_lt_mul_of_pos_left h₂ hcard₁

/-- For `1 ≤ p`, `(completeBipartiteGraph (Fin p) (Fin p)).tensorProd
(completeBipartiteGraph (Fin 1) (Fin 3))` has energy `4 * √3 * p`. -/
theorem energy_completeBipartiteGraph_tensorProd_star_three {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).tensorProd
        (completeBipartiteGraph (Fin 1) (Fin 3))).energy =
      4 * Real.sqrt 3 * (p : ℝ) := by
  rw [energy_tensorProd, energy_completeBipartiteGraph hp hp,
    energy_completeBipartiteGraph le_rfl (by decide)]
  have hsq : Real.sqrt ((p : ℝ) * (p : ℝ)) = (p : ℝ) := by
    rw [← sq]
    exact Real.sqrt_sq (Nat.cast_nonneg p)
  rw [hsq]
  norm_num
  ring

/-- For every `1 ≤ p`, `K_{p,p} × K_{1,3}` is hypoenergetic (`|V| = 8p`, `ε = 4√3 p < 8p`). -/
theorem isHypoenergetic_completeBipartite_tensorProd_star_three {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).tensorProd
      (completeBipartiteGraph (Fin 1) (Fin 3))).IsHypoenergetic := by
  have : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0, hp⟩⟩
  exact (isOrderenergetic_completeBipartiteGraph_self hp).tensorProd_hypoenergetic
    (isHypoenergetic_completeBipartiteGraph_of_ne le_rfl (by decide) (by decide))

/-- If `G` is hypoenergetic and `1 ≤ m`, then the `m`-shadow graph `G.shadowGraph m` is
hypoenergetic. -/
theorem isHypoenergetic_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsHypoenergetic) {m : ℕ} (hm : 1 ≤ m) :
    (G.shadowGraph m).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_shadowGraph, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]
  rw [SimpleGraph.isHypoenergetic_def] at hG
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact mul_lt_mul_of_pos_left hG hm'

/-- For `1 ≤ r` and `1 ≤ s`, `D_m(K_{r,s})` has energy `2 * m * √(r * s)`. -/
theorem energy_shadowGraph_completeBipartiteGraph {r s m : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((completeBipartiteGraph (Fin r) (Fin s)).shadowGraph m).energy =
      2 * (m : ℝ) * Real.sqrt ((r : ℝ) * (s : ℝ)) := by
  rw [energy_shadowGraph, energy_completeBipartiteGraph hr hs]
  ring

/-- For `1 ≤ r`, `1 ≤ s`, `r ≠ s`, and `1 ≤ m`, `D_m(K_{r,s})` is hypoenergetic. -/
theorem isHypoenergetic_shadowGraph_completeBipartite {r s m : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hne : r ≠ s) (hm : 1 ≤ m) :
    ((completeBipartiteGraph (Fin r) (Fin s)).shadowGraph m).IsHypoenergetic :=
  isHypoenergetic_shadowGraph (isHypoenergetic_completeBipartiteGraph_of_ne hr hs hne) hm

/-- If `G` is hypoenergetic and `1 ≤ m`, then `D_m(D(G))` is hypoenergetic. -/
theorem isHypoenergetic_shadowGraph_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsHypoenergetic) {m : ℕ} (hm : 1 ≤ m) :
    (G.bipartiteDoubleCover.shadowGraph m).IsHypoenergetic := by
  have hdup : G.bipartiteDoubleCover.IsHypoenergetic := by
    rw [SimpleGraph.isHypoenergetic_def, energy_bipartiteDoubleCover, Fintype.card_sum,
      Nat.cast_add]
    rw [SimpleGraph.isHypoenergetic_def] at hG
    linarith
  exact isHypoenergetic_shadowGraph hdup hm

/-- If `G` is hypoenergetic and `2 < m`, then the `m`-splitting graph `G.multiSplittingGraph m`
is hypoenergetic. -/
theorem isHypoenergetic_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsHypoenergetic) {m : ℕ} (hm : 2 < m) :
    (G.multiSplittingGraph m).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_multiSplittingGraph, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
  rw [SimpleGraph.isHypoenergetic_def] at hG
  have hm' : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_lt : Real.sqrt (1 + 4 * (m : ℝ)) < (m : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have he_nn := G.energy_nonneg
  have hp_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hcard_eq : (Fintype.card V : ℝ) + (m : ℝ) * (Fintype.card V : ℝ) =
      ((m : ℝ) + 1) * (Fintype.card V : ℝ) := by ring
  rw [hcard_eq]
  nlinarith

/-- For `1 ≤ p` and `14 ≤ m`, the graph `(K_p)_1^m = K_{1,m} × K_p` is hypoenergetic. -/
theorem isHypoenergetic_completeBipartite_one_tensorProd_top {p m : ℕ} (hp : 1 ≤ p)
    (hm : 14 ≤ m) :
    ((completeBipartiteGraph (Fin 1) (Fin m)).tensorProd
      (⊤ : SimpleGraph (Fin p))).IsHypoenergetic := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [SimpleGraph.isHypoenergetic_def, energy_tensorProd,
    energy_completeBipartiteGraph le_rfl (by omega), SimpleGraph.energy_top_of_nonempty]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, one_mul]
  have hm' : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h4sqrt : 4 * Real.sqrt (m : ℝ) < (m : ℝ) + 1 := by
    have hsq : (4 * Real.sqrt (m : ℝ)) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  nlinarith

/-- When `1 ≤ m < 14` and `1 ≤ p`, the graph `(K_p)_1^m = K_{1,m} × K_p` is hypoenergetic
whenever `p < 4√m / (4√m - (m + 1))`. -/
theorem isHypoenergetic_completeBipartite_one_tensorProd_top_of_lt {p m : ℕ} (hp : 1 ≤ p)
    (hm1 : 1 ≤ m) (hm14 : m < 14)
    (hplt : (p : ℝ) < 4 * Real.sqrt (m : ℝ) / (4 * Real.sqrt (m : ℝ) - ((m : ℝ) + 1))) :
    ((completeBipartiteGraph (Fin 1) (Fin m)).tensorProd
      (⊤ : SimpleGraph (Fin p))).IsHypoenergetic := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [SimpleGraph.isHypoenergetic_def, energy_tensorProd, energy_completeBipartiteGraph le_rfl hm1,
    SimpleGraph.energy_top_of_nonempty]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, one_mul]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ 13 := by exact_mod_cast (show m ≤ 13 by omega)
  have hdenom_pos : 0 < 4 * Real.sqrt (m : ℝ) - ((m : ℝ) + 1) := by
    have hsq : ((m : ℝ) + 1) ^ 2 < (4 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hp_mul := (lt_div_iff₀ hdenom_pos).mp hplt
  nlinarith

/-- For `1 ≤ m < 14` and `1 ≤ p`, every `p ≤ ⌊4√m / (4√m - (m + 1))⌋` satisfies
`ε((K_p)_1^m) ≤ |V((K_p)_1^m)|` (with equality at `(m, p) = (1, 2)` and `(9, 6)`). -/
theorem energy_le_card_completeBipartite_one_tensorProd_top_of_le_floor {p m : ℕ} (hp : 1 ≤ p)
    (hm1 : 1 ≤ m) (hm14 : m < 14)
    (hple : p ≤ Nat.floor (4 * Real.sqrt (m : ℝ) / (4 * Real.sqrt (m : ℝ) - ((m : ℝ) + 1)))) :
    ((completeBipartiteGraph (Fin 1) (Fin m)).tensorProd (⊤ : SimpleGraph (Fin p))).energy ≤
      Fintype.card ((Fin 1 ⊕ Fin m) × Fin p) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [energy_tensorProd, energy_completeBipartiteGraph le_rfl hm1,
    SimpleGraph.energy_top_of_nonempty]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, one_mul]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ 13 := by exact_mod_cast (show m ≤ 13 by omega)
  have hdenom_pos : 0 < 4 * Real.sqrt (m : ℝ) - ((m : ℝ) + 1) := by
    have hsq : ((m : ℝ) + 1) ^ 2 < (4 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hp_real : (p : ℝ) ≤ 4 * Real.sqrt (m : ℝ) / (4 * Real.sqrt (m : ℝ) - ((m : ℝ) + 1)) :=
    (Nat.le_floor_iff (by positivity)).mp hple
  have hp_mul := (le_div_iff₀ hdenom_pos).mp hp_real
  nlinarith

/-- Boundary witness at `(m, p) = (1, 2)`: `2 ≤ ⌊4√1 / (4√1 - 2)⌋ = 2`, yet
`(K_2)_1^1 = K_{1,1} × K_2` has energy `4 = |V|` and is orderenergetic, not hypoenergetic. -/
theorem not_isHypoenergetic_completeBipartite_one_tensorProd_top_one_two :
    2 ≤ Nat.floor (4 * Real.sqrt (1 : ℝ) / (4 * Real.sqrt (1 : ℝ) - ((1 : ℝ) + 1))) ∧
      IsOrderenergetic
        ((completeBipartiteGraph (Fin 1) (Fin 1)).tensorProd (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ ((completeBipartiteGraph (Fin 1) (Fin 1)).tensorProd
          (⊤ : SimpleGraph (Fin 2))).IsHypoenergetic := by
  have hfloor :
      2 ≤ Nat.floor (4 * Real.sqrt (1 : ℝ) / (4 * Real.sqrt (1 : ℝ) - ((1 : ℝ) + 1))) := by
    rw [Real.sqrt_one]
    norm_num
  have hord : IsOrderenergetic
      ((completeBipartiteGraph (Fin 1) (Fin 1)).tensorProd (⊤ : SimpleGraph (Fin 2))) := by
    rw [isOrderenergetic_def, energy_tensorProd, energy_completeBipartiteGraph le_rfl le_rfl,
      SimpleGraph.energy_top_of_nonempty]
    simp only [Nat.cast_one, one_mul, Real.sqrt_one, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  refine ⟨hfloor, hord, fun hhyp ↦ ?_⟩
  rw [SimpleGraph.isHypoenergetic_def] at hhyp
  rw [isOrderenergetic_def] at hord
  linarith

/-- Boundary witness at `(m, p) = (9, 6)`: `6 ≤ ⌊4√9 / (4√9 - 10)⌋ = 6`, yet
`(K_6)_1^9 = K_{1,9} × K_6` has energy `60 = |V|` and is orderenergetic, not hypoenergetic. -/
theorem not_isHypoenergetic_completeBipartite_one_tensorProd_top_nine_six :
    6 ≤ Nat.floor (4 * Real.sqrt (9 : ℝ) / (4 * Real.sqrt (9 : ℝ) - ((9 : ℝ) + 1))) ∧
      IsOrderenergetic
        ((completeBipartiteGraph (Fin 1) (Fin 9)).tensorProd (⊤ : SimpleGraph (Fin 6))) ∧
      ¬ ((completeBipartiteGraph (Fin 1) (Fin 9)).tensorProd
          (⊤ : SimpleGraph (Fin 6))).IsHypoenergetic := by
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfloor :
      6 ≤ Nat.floor (4 * Real.sqrt (9 : ℝ) / (4 * Real.sqrt (9 : ℝ) - ((9 : ℝ) + 1))) := by
    rw [hsqrt9]
    norm_num
  have hord : IsOrderenergetic
      ((completeBipartiteGraph (Fin 1) (Fin 9)).tensorProd (⊤ : SimpleGraph (Fin 6))) := by
    rw [isOrderenergetic_def, energy_tensorProd, energy_completeBipartiteGraph le_rfl (by decide),
      SimpleGraph.energy_top_of_nonempty]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, hsqrt9, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin]
    norm_num
  refine ⟨hfloor, hord, fun hhyp ↦ ?_⟩
  rw [SimpleGraph.isHypoenergetic_def] at hhyp
  rw [isOrderenergetic_def] at hord
  linarith

/-- For any nonempty non-hyperenergetic graph `G` and any `14 ≤ m`, the graph `G_1^m = K_{1,m} × G`
is hypoenergetic. -/
theorem isHypoenergetic_completeBipartite_one_tensorProd_of_not_isHyperenergetic {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ¬ G.IsHyperenergetic) {m : ℕ} (hm : 14 ≤ m) :
    ((completeBipartiteGraph (Fin 1) (Fin m)).tensorProd G).IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_def, energy_tensorProd,
    energy_completeBipartiteGraph le_rfl (by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, one_mul]
  rw [SimpleGraph.isHyperenergetic_iff_of_nonempty, not_lt] at hG
  have hm' : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp' : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have h4sqrt : 4 * Real.sqrt (m : ℝ) < (m : ℝ) + 1 := by
    have hsq : (4 * Real.sqrt (m : ℝ)) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  nlinarith [Real.sqrt_nonneg (m : ℝ)]

end HypoenergeticConstructions

end Papers.arxiv_2104_12082
