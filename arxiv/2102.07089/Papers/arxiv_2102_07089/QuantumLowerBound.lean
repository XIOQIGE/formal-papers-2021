module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
import Mathlib.Algebra.Order.Chebyshev

/-!
# Quantum Adjacency-Matrix Query Lower Bound (§5, Theorem 12)

This module formalizes Section 5 (Theorem 12, `main.tex:619–623`): `Ω(n)` quantum adjacency-matrix
queries (`runAdjQuantum`) are required to color single-edge graphs (`Δ = 1`) with `2Δ = 2` colors
at bounded error `≥ 2/3`, or with `cΔ = c` colors (`c ≥ 2`) at success probability `≥ 1 - 1/(2c)`
(in particular with high probability `1 - 1/n^k`). We also prove a zero-query sharpness witness
showing that `3`-coloring single-edge graphs at success probability `2/3` requires `0` queries.

## Main definitions

* `Papers.arxiv_2102_07089.orderedPairEquiv`: canonical bijection
  `Fin (n.choose 2) ≃ {p : Fin n × Fin n // p.1 < p.2}`.
* `Papers.arxiv_2102_07089.singleEdgeGraph`: the simple graph on `Fin n` whose sole edge is
  `orderedPairEquiv n e` (maximum degree `1`).

## Main results

* `Papers.arxiv_2102_07089.sum_sq_norm_runAdjQuantum_singleEdge_le`: BBBV hybrid bound
  `∑ e : Fin (n.choose 2), ‖ψ_T^{G_e} - ψ_T^⊥‖² ≤ 4 T²` in the adjacency-matrix model, proved via
  `Cslib.Quantum.sum_sq_norm_run_sub_le`.
* `Papers.arxiv_2102_07089.theorem12_twoDelta_quantum_lower_bound`: for `n ≥ 8`, any `T`-query
  quantum adjacency-matrix algorithm producing a valid `2`-coloring (`2Δ` at `Δ = 1`) with
  probability at least `2/3` on every single-edge graph satisfies `(n : ℝ) / 84 ≤ T`.
* `Papers.arxiv_2102_07089.theorem12_cDelta_quantum_lower_bound`: for `c ≥ 2` and `n ≥ 4 * c`,
  any `T`-query quantum adjacency-matrix algorithm producing a valid `c`-coloring (`cΔ` at `Δ = 1`)
  with probability at least `1 - 1 / (2 * c)` on every single-edge graph satisfies
  `(n : ℝ) / (32 * c) ≤ T` (covering `O(Δ)`-coloring with high probability).
* `Papers.arxiv_2102_07089.singleEdge_threeColor_zeroQuery_sharpness`: sharpness showing that a
  `0`-query quantum algorithm achieves success probability `2/3` for `3`-coloring every single-edge
  graph.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset Cslib.Quantum

/-! ### Part A: Single-Edge Graphs on `Fin n` -/

/-- The number of strictly ordered pairs `(u, v) : Fin n × Fin n` with `u < v` is `n.choose 2`. -/
private theorem card_orderedPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Fintype.card_subtype] at ih ⊢
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    let sLT := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      fun p => p.1 < p.2 ∧ p.2.val < m
    let sLast := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      fun p => p.1 < p.2 ∧ p.2.val = m
    have hunion : ((univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p => p.1 < p.2) =
        sLT ∪ sLast := by
      ext ⟨a, b⟩
      simp only [sLT, sLast, mem_union, mem_filter, mem_univ, true_and]
      have hb : b.val < m + 1 := b.isLt
      constructor
      · intro h; by_cases hbm : b.val < m
        · exact Or.inl ⟨h, hbm⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint sLT sLast := disjoint_left.mpr fun p h1 h2 => by
      have hm1 := (mem_filter.mp h1).2.2
      have hm2 := (mem_filter.mp h2).2.2
      omega
    have hcardLT : sLT.card = (univ.filter fun p : Fin m × Fin m => p.1 < p.2).card := by
      refine Finset.card_bij
        (fun p hp => (⟨p.1.val, by
            have h1 := (mem_filter.mp hp).2.1
            have h2 := (mem_filter.mp hp).2.2
            exact lt_trans h1 h2⟩,
          ⟨p.2.val, (mem_filter.mp hp).2.2⟩))
        (fun p hp => by
          simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
          exact (mem_filter.mp hp).2.1)
        (fun a _ b _ h => by
          have h1 := congrArg (fun x : Fin m × Fin m => x.1.val) h
          have h2 := congrArg (fun x : Fin m × Fin m => x.2.val) h
          exact Prod.ext (Fin.ext h1) (Fin.ext h2))
        (fun q hq => ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, rfl⟩)
      simp only [sLT, mem_filter, mem_univ, true_and, Fin.lt_def] at hq ⊢
      exact ⟨hq, q.2.isLt⟩
    have hcardLast : sLast.card = m := by
      have hbij : sLast.card = (univ : Finset (Fin m)).card := by
        refine Finset.card_bij
          (fun p hp => ⟨p.1.val, by
            have h1 := (mem_filter.mp hp).2.1
            have h2 := (mem_filter.mp hp).2.2
            exact lt_of_lt_of_eq h1 h2⟩)
          (fun _ _ => mem_univ _)
          (fun a ha b hb h => by
            have ha2 := (mem_filter.mp ha).2.2
            have hb2 := (mem_filter.mp hb).2.2
            exact Prod.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              (Fin.ext (ha2.trans hb2.symm)))
          (fun q _ => ⟨(⟨q.val, by omega⟩, ⟨m, Nat.lt_succ_self m⟩), ?_, rfl⟩)
        simp only [sLast, mem_filter, mem_univ, true_and, Fin.lt_def]
        exact ⟨q.isLt, trivial⟩
      rw [hbij, card_univ, Fintype.card_fin]
    rw [hunion, card_union_of_disjoint hdisj, hcardLT, hcardLast, ih, Nat.add_comm]

/-- Canonical bijection between `Fin (n.choose 2)` and strictly ordered vertex pairs
`{p : Fin n × Fin n // p.1 < p.2}`. -/
noncomputable def orderedPairEquiv (n : ℕ) :
    Fin (n.choose 2) ≃ {p : Fin n × Fin n // p.1 < p.2} :=
  (Fintype.equivFinOfCardEq (card_orderedPairs n)).symm

/-- The simple graph on `Fin n` containing exactly the single unordered edge
`orderedPairEquiv n e`. -/
noncomputable def singleEdgeGraph {n : ℕ} (e : Fin (n.choose 2)) : SimpleGraph (Fin n) where
  Adj u v :=
    let p := (orderedPairEquiv n e).val
    (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun u h => by
    have hne : (orderedPairEquiv n e).val.1 ≠ (orderedPairEquiv n e).val.2 :=
      ne_of_lt (orderedPairEquiv n e).2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)⟩

/-- Adjacency characterization of `singleEdgeGraph`. -/
theorem singleEdgeGraph_adj_iff {n : ℕ} (e : Fin (n.choose 2)) (u v : Fin n) :
    (singleEdgeGraph e).Adj u v ↔
      let p := (orderedPairEquiv n e).val
      (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1) := Iff.rfl

/-- Every `singleEdgeGraph e` has maximum degree `1`. -/
theorem maxDegree_singleEdgeGraph {n : ℕ} (e : Fin (n.choose 2))
    [DecidableRel (singleEdgeGraph e).Adj] :
    (singleEdgeGraph e).maxDegree = 1 := by
  let p := (orderedPairEquiv n e).val
  have hne : p.1 ≠ p.2 := ne_of_lt (orderedPairEquiv n e).2
  have hdeg_le : ∀ v : Fin n, (singleEdgeGraph e).degree v ≤ 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h1 : v = p.1
    · have hsub : (singleEdgeGraph e).neighborFinset v ⊆ {p.2} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp only [mem_singleton]
        rcases hw with ⟨_, rfl⟩ | ⟨hvp2, _⟩
        · rfl
        · exact False.elim (hne (h1.symm.trans hvp2))
      exact (card_le_card hsub).trans (by simp)
    · by_cases h2 : v = p.2
      · have hsub : (singleEdgeGraph e).neighborFinset v ⊆ {p.1} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          simp only [mem_singleton]
          rcases hw with ⟨hvp1, _⟩ | ⟨_, rfl⟩
          · exact False.elim (h1 hvp1)
          · rfl
        exact (card_le_card hsub).trans (by simp)
      · have hemp : (singleEdgeGraph e).neighborFinset v = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hw with ⟨hvp1, _⟩ | ⟨hvp2, _⟩
          · exact h1 hvp1
          · exact h2 hvp2
        rw [hemp]; simp
  have hdeg_p1 : 1 ≤ (singleEdgeGraph e).degree p.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨p.2, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (Or.inl ⟨rfl, rfl⟩)⟩
  exact le_antisymm ((singleEdgeGraph e).maxDegree_le_of_forall_degree_le 1 hdeg_le)
    (hdeg_p1.trans ((singleEdgeGraph e).degree_le_maxDegree p.1))

/-! ### Part B: BBBV Hybrid Bound in the Quantum Adjacency-Matrix Model -/

/-- Basis embedding from `AdjState n W` into `Cslib.Quantum.State (n.choose 2) (Fin n × Fin n × W)`
for `0 < n.choose 2`: off-diagonal pairs `(u, v)` map to their unordered edge index with control
bit `true`, while diagonal pairs `(u, u)` map to control bit `false`. -/
noncomputable def adjToSearchBasis {n : ℕ} {W : Type*} (hpos : 0 < n.choose 2) :
    ((Fin n × Fin n) × W) ↪ (Fin (n.choose 2) × Bool × (Fin n × Fin n × W)) where
  toFun p :=
    if hlt : p.1.1 < p.1.2 then
      ((orderedPairEquiv n).symm ⟨(p.1.1, p.1.2), hlt⟩, true, (p.1.1, p.1.2, p.2))
    else if hgt : p.1.2 < p.1.1 then
      ((orderedPairEquiv n).symm ⟨(p.1.2, p.1.1), hgt⟩, true, (p.1.1, p.1.2, p.2))
    else
      (⟨0, hpos⟩, false, (p.1.1, p.1.2, p.2))
  inj' a b h := by
    have h2 : (a.1.1, a.1.2, a.2) = (b.1.1, b.1.2, b.2) := by
      have hsnd := congrArg (fun q : Fin (n.choose 2) × Bool × (Fin n × Fin n × W) => q.2.2) h
      dsimp only at hsnd
      split_ifs at hsnd <;> exact hsnd
    rcases a with ⟨⟨a1, a2⟩, aw⟩
    rcases b with ⟨⟨b1, b2⟩, bw⟩
    simp only [Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    rfl

/-- Helper computing the edge index and control bit assigned by `adjToSearchBasis` to `(u, v)`. -/
private noncomputable def edgeKey {n : ℕ} (hpos : 0 < n.choose 2) (u v : Fin n) :
    Fin (n.choose 2) × Bool :=
  if hlt : u < v then ((orderedPairEquiv n).symm ⟨(u, v), hlt⟩, true)
  else if hgt : v < u then ((orderedPairEquiv n).symm ⟨(v, u), hgt⟩, true)
  else (⟨0, hpos⟩, false)

/-- Isometric state embedding from `AdjState n W` into
`Cslib.Quantum.State (n.choose 2) (Fin n × Fin n × W)`. -/
private noncomputable def embedToSearch {n : ℕ} {W : Type*} (hpos : 0 < n.choose 2)
    (ψ : AdjState n W) : State (n.choose 2) (Fin n × Fin n × W) :=
  WithLp.toLp 2 fun q =>
    if (q.1, q.2.1) = edgeKey hpos q.2.2.1 q.2.2.2.1 then
      ψ.ofLp ((q.2.2.1, q.2.2.2.1), q.2.2.2.2)
    else 0

/-- Left-inverse projection from `State (n.choose 2) (Fin n × Fin n × W)` back to `AdjState n W`. -/
private noncomputable def projFromSearch {n : ℕ} {W : Type*} (hpos : 0 < n.choose 2)
    (φ : State (n.choose 2) (Fin n × Fin n × W)) : AdjState n W :=
  WithLp.toLp 2 fun p =>
    let k := edgeKey hpos p.1.1 p.1.2
    φ.ofLp (k.1, k.2, (p.1.1, p.1.2, p.2))

private theorem projFromSearch_embedToSearch {n : ℕ} {W : Type*} (hpos : 0 < n.choose 2)
    (ψ : AdjState n W) : projFromSearch hpos (embedToSearch hpos ψ) = ψ := by
  ext ⟨⟨u, v⟩, w⟩
  simp [projFromSearch, embedToSearch]

private theorem norm_embedToSearch {n : ℕ} {W : Type*} [Fintype W] (hpos : 0 < n.choose 2)
    (ψ : AdjState n W) : ‖embedToSearch hpos ψ‖ = ‖ψ‖ := by
  have h : ‖embedToSearch hpos ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin (n.choose 2) × Bool × (Fin n × Fin n × W)) ≃
        ((Fin (n.choose 2) × Bool) × ((Fin n × Fin n) × W)) :=
      { toFun := fun (i, b, u, v, w) => ((i, b), ((u, v), w))
        invFun := fun ((i, b), ((u, v), w)) => (i, b, u, v, w)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun x => ‖(embedToSearch hpos ψ).ofLp (e.symm x)‖ ^ 2)
      (fun _ => by simp), Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ⟨⟨u, v⟩, w⟩ _ => ?_
    rw [Finset.sum_eq_single (edgeKey hpos u v)]
    · simp [e, embedToSearch]
    · intro k _ hk; simp [e, embedToSearch, hk]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem embedToSearch_sub {n : ℕ} {W : Type*} (hpos : 0 < n.choose 2)
    (ψ φ : AdjState n W) :
    embedToSearch hpos (ψ - φ) = embedToSearch hpos ψ - embedToSearch hpos φ := by
  ext ⟨i, b, u, v, w⟩
  simp only [embedToSearch, PiLp.toLp_apply, PiLp.sub_apply]
  split_ifs <;> simp

/-- Lift a linear isometry on `AdjState n W` to `State (n.choose 2) (Fin n × Fin n × W)`. -/
private noncomputable def liftToSearchUnitary {n : ℕ} {W : Type*} [Fintype W]
    (hpos : 0 < n.choose 2) (U : AdjState n W →ₗᵢ[ℂ] AdjState n W) :
    State (n.choose 2) (Fin n × Fin n × W) →ₗᵢ[ℂ] State (n.choose 2) (Fin n × Fin n × W) where
  toFun φ := WithLp.toLp 2 fun q =>
    if (q.1, q.2.1) = edgeKey hpos q.2.2.1 q.2.2.2.1 then
      (U (projFromSearch hpos φ)).ofLp ((q.2.2.1, q.2.2.2.1), q.2.2.2.2)
    else φ.ofLp q
  map_add' φ₁ φ₂ := by
    ext q
    have hproj : projFromSearch hpos (φ₁ + φ₂) =
        projFromSearch hpos φ₁ + projFromSearch hpos φ₂ := rfl
    simp only [PiLp.add_apply, hproj, map_add]
    split_ifs <;> rfl
  map_smul' c φ := by
    ext q
    have hproj : projFromSearch hpos (c • φ) = c • projFromSearch hpos φ := rfl
    simp only [PiLp.smul_apply, hproj, map_smul, RingHom.id_apply]
    split_ifs <;> rfl
  norm_map' φ := by
    let e : (Fin (n.choose 2) × Bool × (Fin n × Fin n × W)) ≃
        ((Fin (n.choose 2) × Bool) × ((Fin n × Fin n) × W)) :=
      { toFun := fun (i, b, u, v, w) => ((i, b), ((u, v), w))
        invFun := fun ((i, b), ((u, v), w)) => (i, b, u, v, w)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    have h : ‖(WithLp.toLp 2 fun q : Fin (n.choose 2) × Bool × (Fin n × Fin n × W) =>
        if (q.1, q.2.1) = edgeKey hpos q.2.2.1 q.2.2.2.1 then
          (U (projFromSearch hpos φ)).ofLp ((q.2.2.1, q.2.2.2.1), q.2.2.2.2)
        else φ.ofLp q : State (n.choose 2) (Fin n × Fin n × W))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _ (fun x =>
          ‖(if x.1 = edgeKey hpos x.2.1.1 x.2.1.2 then
            (U (projFromSearch hpos φ)).ofLp x.2 else φ.ofLp (e.symm x))‖ ^ 2)
        (fun ⟨i, b, u, v, w⟩ => rfl)]
      rw [Fintype.sum_equiv e _ (fun x => ‖φ.ofLp (e.symm x)‖ ^ 2)
        (fun ⟨i, b, u, v, w⟩ => rfl)]
      have hsplit (f : (Fin (n.choose 2) × Bool) × ((Fin n × Fin n) × W) → ℝ) :
          ∑ x, f x =
            (∑ p, f (edgeKey hpos p.1.1 p.1.2, p)) +
            ∑ p, ∑ k ∈ univ.erase (edgeKey hpos p.1.1 p.1.2), f (k, p) := by
        rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => (Finset.add_sum_erase univ (fun k => f (k, p))
          (mem_univ (edgeKey hpos p.1.1 p.1.2))).symm
      rw [hsplit (f := fun x => ‖(if x.1 = edgeKey hpos x.2.1.1 x.2.1.2 then
            (U (projFromSearch hpos φ)).ofLp x.2 else φ.ofLp (e.symm x))‖ ^ 2),
        hsplit (f := fun x => ‖φ.ofLp (e.symm x)‖ ^ 2)]
      have h1 : (∑ p : (Fin n × Fin n) × W,
          ‖(if edgeKey hpos p.1.1 p.1.2 = edgeKey hpos p.1.1 p.1.2 then
            (U (projFromSearch hpos φ)).ofLp p
          else φ.ofLp (e.symm (edgeKey hpos p.1.1 p.1.2, p)))‖ ^ 2) =
          ∑ p : (Fin n × Fin n) × W, ‖φ.ofLp (e.symm (edgeKey hpos p.1.1 p.1.2, p))‖ ^ 2 := by
        simp only [↓reduceIte]
        have hsq : ‖U (projFromSearch hpos φ)‖ ^ 2 = ‖projFromSearch hpos φ‖ ^ 2 := by
          rw [U.norm_map]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
        exact hsq
      have h2 : (∑ p : (Fin n × Fin n) × W, ∑ k ∈ univ.erase (edgeKey hpos p.1.1 p.1.2),
          ‖(if k = edgeKey hpos p.1.1 p.1.2 then
            (U (projFromSearch hpos φ)).ofLp p else φ.ofLp (e.symm (k, p)))‖ ^ 2) =
          ∑ p : (Fin n × Fin n) × W, ∑ k ∈ univ.erase (edgeKey hpos p.1.1 p.1.2),
            ‖φ.ofLp (e.symm (k, p))‖ ^ 2 := by
        refine sum_congr rfl fun p _ => sum_congr rfl fun k hk => ?_
        have hne : k ≠ edgeKey hpos p.1.1 p.1.2 := (mem_erase.mp hk).1
        simp only [hne, ↓reduceIte]
      rw [h1, h2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem liftToSearchUnitary_embed {n : ℕ} {W : Type*} [Fintype W] (hpos : 0 < n.choose 2)
    (U : AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ : AdjState n W) :
    liftToSearchUnitary hpos U (embedToSearch hpos ψ) = embedToSearch hpos (U ψ) := by
  ext q
  simp only [liftToSearchUnitary, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    projFromSearch_embedToSearch]
  simp only [embedToSearch]
  split_ifs <;> rfl

private theorem phaseOracle_marked_embed {n : ℕ} {W : Type*} [Fintype W] (hpos : 0 < n.choose 2)
    (e : Fin (n.choose 2)) (ψ : AdjState n W) :
    phaseOracle (marked e) (embedToSearch hpos ψ) =
      embedToSearch hpos (adjPhaseOracle (singleEdgeGraph e) ψ) := by
  classical
  ext ⟨i, b, u, v, w⟩
  rw [phaseOracle_apply, embedToSearch, embedToSearch]
  by_cases hk : (i, b) = edgeKey hpos u v
  · simp only [hk, ↓reduceIte, adjPhaseOracle_apply]
    congr 1
    unfold edgeKey at hk
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceDIte, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp only [Bool.true_and, marked, singleEdgeGraph]
      have hiff : ((orderedPairEquiv n).symm ⟨(u, v), hlt⟩ = e) ↔
          ((u = (orderedPairEquiv n e).val.1 ∧ v = (orderedPairEquiv n e).val.2) ∨
            (u = (orderedPairEquiv n e).val.2 ∧ v = (orderedPairEquiv n e).val.1)) := by
        rw [Equiv.symm_apply_eq]
        constructor
        · intro h
          have hv : (u, v) = (orderedPairEquiv n e).val := congrArg Subtype.val h
          exact Or.inl ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Subtype.ext (Prod.ext h1 h2)
          · have hlt2 := (orderedPairEquiv n e).2
            rw [h1, h2] at hlt
            exact False.elim (lt_asymm hlt hlt2)
      by_cases he : (orderedPairEquiv n).symm ⟨(u, v), hlt⟩ = e
      · simp [he, hiff.mp he]
      · have hnot : ¬ ((u = (orderedPairEquiv n e).val.1 ∧ v = (orderedPairEquiv n e).val.2) ∨
            (u = (orderedPairEquiv n e).val.2 ∧ v = (orderedPairEquiv n e).val.1)) :=
          fun h => he (hiff.mpr h)
        simp [he, hnot]
    · simp only [hlt, ↓reduceDIte] at hk
      by_cases hgt : v < u
      · simp only [hgt, ↓reduceDIte, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        simp only [Bool.true_and, marked, singleEdgeGraph]
        have hiff : ((orderedPairEquiv n).symm ⟨(v, u), hgt⟩ = e) ↔
            ((u = (orderedPairEquiv n e).val.1 ∧ v = (orderedPairEquiv n e).val.2) ∨
              (u = (orderedPairEquiv n e).val.2 ∧ v = (orderedPairEquiv n e).val.1)) := by
          rw [Equiv.symm_apply_eq]
          constructor
          · intro h
            have hv : (v, u) = (orderedPairEquiv n e).val := congrArg Subtype.val h
            exact Or.inr ⟨congrArg Prod.snd hv, congrArg Prod.fst hv⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hlt2 := (orderedPairEquiv n e).2
              rw [h1, h2] at hgt
              exact False.elim (lt_asymm hgt hlt2)
            · exact Subtype.ext (Prod.ext h2 h1)
        by_cases he : (orderedPairEquiv n).symm ⟨(v, u), hgt⟩ = e
        · simp [he, hiff.mp he]
        · have hnot : ¬ ((u = (orderedPairEquiv n e).val.1 ∧ v = (orderedPairEquiv n e).val.2) ∨
              (u = (orderedPairEquiv n e).val.2 ∧ v = (orderedPairEquiv n e).val.1)) :=
            fun h => he (hiff.mpr h)
          simp [he, hnot]
      · simp only [hgt, ↓reduceDIte, Prod.mk.injEq] at hk
        rcases hk with ⟨_, rfl⟩
        have huv : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst huv
        simp
  · simp [hk]

private theorem run_liftToSearch_singleEdge {n : ℕ} {W : Type*} [Fintype W] (hpos : 0 < n.choose 2)
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W)
    (e : Fin (n.choose 2)) (t : ℕ) :
    run (fun s => liftToSearchUnitary hpos (U s)) (embedToSearch hpos ψ₀) (marked e) t =
      embedToSearch hpos (runAdjQuantum U ψ₀ (singleEdgeGraph e) t) := by
  induction t with
  | zero => rw [run, runAdjQuantum_zero, liftToSearchUnitary_embed]
  | succ t ih =>
    rw [run, runAdjQuantum_succ, ih, phaseOracle_marked_embed, liftToSearchUnitary_embed]

private theorem run_liftToSearch_bot {n : ℕ} {W : Type*} [Fintype W] (hpos : 0 < n.choose 2)
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W) (t : ℕ) :
    run (fun s => liftToSearchUnitary hpos (U s)) (embedToSearch hpos ψ₀) (fun _ => false) t =
      embedToSearch hpos (runAdjQuantum U ψ₀ ⊥ t) := by
  induction t with
  | zero => rw [run, runAdjQuantum_zero, liftToSearchUnitary_embed]
  | succ t ih =>
    rw [run, runAdjQuantum_succ, ih, phaseOracle_zero, adjPhaseOracle_bot,
      liftToSearchUnitary_embed]

/-- **BBBV hybrid bound in the quantum adjacency-matrix model**: for any `T`-query quantum
adjacency-matrix algorithm `(U, ψ₀)` with unit initial state,
`∑ e : Fin (n.choose 2), ‖ψ_T^{G_e} - ψ_T^⊥‖² ≤ 4 T²`. -/
theorem sum_sq_norm_runAdjQuantum_singleEdge_le {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) {ψ₀ : AdjState n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    ∑ e : Fin (n.choose 2),
        ‖runAdjQuantum U ψ₀ (singleEdgeGraph e) T - runAdjQuantum U ψ₀ ⊥ T‖ ^ 2 ≤
      4 * (T : ℝ) ^ 2 := by
  by_cases hpos : 0 < n.choose 2
  · have hnorm0 : ‖embedToSearch hpos ψ₀‖ = 1 := by rw [norm_embedToSearch, hψ₀]
    have hbbbv := sum_sq_norm_run_sub_le (fun s => liftToSearchUnitary hpos (U s)) hnorm0 T
    refine (le_of_eq ?_).trans hbbbv
    refine sum_congr rfl fun e _ => ?_
    rw [run_liftToSearch_singleEdge, run_liftToSearch_bot, ← embedToSearch_sub,
      norm_embedToSearch]
  · have h0 : n.choose 2 = 0 := Nat.eq_zero_of_not_pos hpos
    have : IsEmpty (Fin (n.choose 2)) := h0 ▸ inferInstance
    simp

/-! ### Part C: Measurement Perturbation & Monochromatic-Pair Counting -/

/-- Measurement probability difference for any event `S` between two unit states is at most twice
their Euclidean distance: `|measureProb ψ S - measureProb φ S| ≤ 2 ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖ := by
  classical
  let projS (χ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun x => if x ∈ S then χ.ofLp x else 0
  have hnorm_sq (χ : EuclideanSpace ℂ ι) : ‖projS χ‖ ^ 2 = measureProb χ S := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hterm (x : ι) : ‖(projS χ).ofLp x‖ ^ 2 = if x ∈ S then ‖χ.ofLp x‖ ^ 2 else 0 := by
      simp only [projS]
      split_ifs <;> simp
    simp_rw [hterm, ← sum_filter]
    have hflt : univ.filter (fun x => x ∈ S) = S := by ext x; simp
    rw [hflt]
  have hnorm_le (χ : EuclideanSpace ℂ ι) : ‖projS χ‖ ≤ ‖χ‖ := by
    have hsq : ‖projS χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
      rw [hnorm_sq, ← measureProb_univ]
      exact measureProb_le_measureProb_univ χ S
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsub : projS (ψ - φ) = projS ψ - projS φ := by
    ext x
    simp only [projS, PiLp.sub_apply]
    split_ifs <;> simp
  have hdiff : |‖projS ψ‖ - ‖projS φ‖| ≤ ‖ψ - φ‖ :=
    (abs_norm_sub_norm_le (projS ψ) (projS φ)).trans
      (by rw [← hsub]; exact hnorm_le (ψ - φ))
  have hsum : ‖projS ψ‖ + ‖projS φ‖ ≤ 2 := by
    linarith [hnorm_le ψ, hnorm_le φ]
  rw [← hnorm_sq ψ, ← hnorm_sq φ,
    show ‖projS ψ‖ ^ 2 - ‖projS φ‖ ^ 2 = (‖projS ψ‖ + ‖projS φ‖) * (‖projS ψ‖ - ‖projS φ‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc (‖projS ψ‖ + ‖projS φ‖) * |‖projS ψ‖ - ‖projS φ‖|
      ≤ (‖projS ψ‖ + ‖projS φ‖) * ‖ψ - φ‖ := by gcongr
    _ ≤ 2 * ‖ψ - φ‖ := by gcongr

/-- Number of unordered vertex pairs `e : Fin (n.choose 2)` that are monochromatic under `col`. -/
noncomputable def monoEdgeCount {n L : ℕ} (col : Fin n → Fin L) : ℕ :=
  (univ.filter fun e : Fin (n.choose 2) =>
    col (orderedPairEquiv n e).val.1 = col (orderedPairEquiv n e).val.2).card

/-- Every `L`-coloring of `Fin n` (`L ≥ 1`) creates at least `n (n - L) / (2 L)` monochromatic
unordered vertex pairs. -/
theorem monoEdgeCount_ge {n L : ℕ} (hL : 0 < L) (col : Fin n → Fin L) :
    (n : ℝ) * ((n : ℝ) - (L : ℝ)) / (2 * (L : ℝ)) ≤ (monoEdgeCount col : ℝ) := by
  let cls (γ : Fin L) : Finset (Fin n) := univ.filter fun v : Fin n => col v = γ
  have hsum_cls : ∑ γ : Fin L, (cls γ).card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := col) (s := (univ : Finset (Fin n)))
      (t := (univ : Finset (Fin L))) (fun _ _ => mem_univ _)
    simpa only [card_univ, Fintype.card_fin] using hfib.symm
  have hmono_eq : 2 * monoEdgeCount col + n = ∑ γ : Fin L, (cls γ).card ^ 2 := by
    let diag : Finset (Fin n × Fin n) := univ.filter fun p => p.1 = p.2
    let upper : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 ∧ col p.1 = col p.2
    let lower : Finset (Fin n × Fin n) := univ.filter fun p => p.2 < p.1 ∧ col p.1 = col p.2
    let same : Finset (Fin n × Fin n) := univ.filter fun p => col p.1 = col p.2
    have hupper : upper.card = monoEdgeCount col := by
      unfold monoEdgeCount
      refine Finset.card_bij
        (fun p hp => (orderedPairEquiv n).symm ⟨p, (mem_filter.mp hp).2.1⟩)
        (fun p hp => by
          simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
          exact (mem_filter.mp hp).2.2)
        (fun a ha b hb h => by
          have := (orderedPairEquiv n).symm.injective h
          exact congrArg Subtype.val this)
        (fun e he => ⟨(orderedPairEquiv n e).val, ?_, by simp⟩)
      simp only [upper, mem_filter, mem_univ, true_and] at he ⊢
      exact ⟨(orderedPairEquiv n e).2, he⟩
    have hlower : lower.card = upper.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          simp only [lower, upper, mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.symm⟩)
        (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
      simp only [lower, upper, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, hq.2.symm⟩
    have hdiag : diag.card = n := by
      have hbij : diag.card = (univ : Finset (Fin n)).card :=
        Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
          (fun a ha b hb h => by
            have ha' := (mem_filter.mp ha).2
            have hb' := (mem_filter.mp hb).2
            exact Prod.ext h (ha'.symm.trans (h.trans hb')))
          (fun v _ => ⟨(v, v), by simp [diag], rfl⟩)
      rw [hbij, card_univ, Fintype.card_fin]
    have hsame_split : same = upper ∪ lower ∪ diag := by
      ext ⟨u, v⟩
      simp only [same, upper, lower, diag, mem_union, mem_filter, mem_univ, true_and]
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · constructor
        · intro h; exact Or.inl (Or.inl ⟨hlt, h⟩)
        · rintro ((⟨_, h⟩ | ⟨hgt, _⟩) | rfl)
          · exact h
          · exact False.elim (lt_asymm hlt hgt)
          · exact False.elim (lt_irrefl _ hlt)
      · simp
      · constructor
        · intro h; exact Or.inl (Or.inr ⟨hgt, h⟩)
        · rintro ((⟨hlt, _⟩ | ⟨_, h⟩) | rfl)
          · exact False.elim (lt_asymm hgt hlt)
          · exact h
          · exact False.elim (lt_irrefl _ hgt)
    have hd1 : Disjoint upper lower := disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hd2 : Disjoint (upper ∪ lower) diag := disjoint_left.mpr fun p h1 h2 => by
      have heq : p.1 = p.2 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hu | hl
      · exact ne_of_lt (mem_filter.mp hu).2.1 heq
      · exact ne_of_gt (mem_filter.mp hl).2.1 heq
    have hsame_card : same.card = 2 * monoEdgeCount col + n := by
      rw [hsame_split, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hlower, hupper,
        hdiag]
      omega
    have hsame_sum : same.card = ∑ γ : Fin L, (cls γ).card ^ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => col p.1)
        (s := same) (t := (univ : Finset (Fin L))) (fun _ _ => mem_univ _)
      rw [hfib]
      refine sum_congr rfl fun γ _ => ?_
      have hprod : (same.filter fun p => col p.1 = γ) = cls γ ×ˢ cls γ := by
        ext ⟨u, v⟩
        simp only [same, cls, mem_filter, mem_univ, true_and, mem_product]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
      rw [hprod, card_product, sq]
    rw [← hsame_card, hsame_sum]
  have hcs : ((n : ℝ)) ^ 2 ≤ (L : ℝ) * ∑ γ : Fin L, ((cls γ).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin L)))
      (f := fun γ => ((cls γ).card : ℝ))
    have hsumR : ∑ γ : Fin L, ((cls γ).card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_cls
    simpa only [hsumR, card_univ, Fintype.card_fin] using h
  have hmonoR : 2 * (monoEdgeCount col : ℝ) + (n : ℝ) = ∑ γ : Fin L, ((cls γ).card : ℝ) ^ 2 := by
    exact_mod_cast hmono_eq
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Part D: Theorem 12 (`main.tex:619–623`) -/

/-- Master reduction from single-edge coloring to the BBBV hybrid bound: if every `L`-coloring of
`Fin n` creates at least `α * n.choose 2` monochromatic pairs and a `T`-query quantum
adjacency-matrix algorithm produces a valid `L`-coloring with probability at least `1 - β` on
every single-edge graph (`α > β`), then `(α - β) * √(n.choose 2) / 4 ≤ T`. -/
private theorem singleEdge_coloring_query_lb_core {n L : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) {ψ₀ : AdjState n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (decode : (Fin n × Fin n) × W → (Fin n → Fin L))
    (α β : ℝ) (hgap : 0 ≤ α - β) (hn : 2 ≤ n)
    (hmono : ∀ col : Fin n → Fin L, α * (n.choose 2 : ℝ) ≤ (monoEdgeCount col : ℝ))
    (hsucc : ∀ e : Fin (n.choose 2),
      ENNReal.ofReal (1 - β) ≤
        (Cslib.Quantum.measure (runAdjQuantum U ψ₀ (singleEdgeGraph e) T)
          (by rw [norm_runAdjQuantum, hψ₀])).toOuterMeasure
          {p | IsValidColoring (singleEdgeGraph e) (decode p)}) :
    (α - β) * Real.sqrt (n.choose 2 : ℝ) / 4 ≤ (T : ℝ) := by
  classical
  let ψe (e : Fin (n.choose 2)) : AdjState n W := runAdjQuantum U ψ₀ (singleEdgeGraph e) T
  let ψbot : AdjState n W := runAdjQuantum U ψ₀ ⊥ T
  have hnorm_e (e : Fin (n.choose 2)) : ‖ψe e‖ = 1 := by rw [norm_runAdjQuantum, hψ₀]
  have hnorm_bot : ‖ψbot‖ = 1 := by rw [norm_runAdjQuantum, hψ₀]
  let bad (e : Fin (n.choose 2)) : Finset ((Fin n × Fin n) × W) :=
    univ.filter fun p => ¬ IsValidColoring (singleEdgeGraph e) (decode p)
  have hsuccR (e : Fin (n.choose 2)) :
      1 - β ≤ measureProb (ψe e)
        (univ.filter fun p => IsValidColoring (singleEdgeGraph e) (decode p)) := by
    have hs := hsucc e
    have hset : ({p : (Fin n × Fin n) × W | IsValidColoring (singleEdgeGraph e) (decode p)} :
        Set ((Fin n × Fin n) × W)) =
        ((univ.filter fun p => IsValidColoring (singleEdgeGraph e) (decode p) :
          Finset ((Fin n × Fin n) × W)) : Set ((Fin n × Fin n) × W)) := by
      ext p; simp
    rw [hset, Cslib.Quantum.measure_toOuterMeasure_apply] at hs
    exact (ENNReal.ofReal_le_ofReal_iff (measureProb_nonneg _ _)).mp hs
  have hbad_iff (e : Fin (n.choose 2)) (col : Fin n → Fin L) :
      ¬ IsValidColoring (singleEdgeGraph e) col ↔
        col (orderedPairEquiv n e).val.1 = col (orderedPairEquiv n e).val.2 := by
    rw [isValidColoring_iff]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      intro u v hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact Ne.symm hne
    · intro heq hval
      exact hval (orderedPairEquiv n e).val.1 (orderedPairEquiv n e).val.2 (Or.inl ⟨rfl, rfl⟩) heq
  have hbad_e (e : Fin (n.choose 2)) : measureProb (ψe e) (bad e) ≤ β := by
    have hcompl : bad e = (univ.filter fun p =>
        IsValidColoring (singleEdgeGraph e) (decode p))ᶜ := by
      ext p; simp [bad]
    rw [hcompl, measureProb_compl, hnorm_e e, one_pow]
    linarith [hsuccR e]
  have hsum_bot : α * (n.choose 2 : ℝ) ≤ ∑ e : Fin (n.choose 2), measureProb ψbot (bad e) := by
    simp only [measureProb, bad, sum_filter]
    rw [sum_comm]
    have hinner : ∀ p : (Fin n × Fin n) × W,
        ∑ e : Fin (n.choose 2),
          (if ¬ IsValidColoring (singleEdgeGraph e) (decode p) then ‖ψbot.ofLp p‖ ^ 2 else 0) =
        (monoEdgeCount (decode p) : ℝ) * ‖ψbot.ofLp p‖ ^ 2 := by
      intro p
      simp_rw [hbad_iff, ← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    simp_rw [hinner]
    calc α * (n.choose 2 : ℝ)
        = (α * (n.choose 2 : ℝ)) * ∑ p : (Fin n × Fin n) × W, ‖ψbot.ofLp p‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq, hnorm_bot, one_pow, mul_one]
      _ = ∑ p : (Fin n × Fin n) × W, (α * (n.choose 2 : ℝ)) * ‖ψbot.ofLp p‖ ^ 2 := by
          rw [mul_sum]
      _ ≤ ∑ p : (Fin n × Fin n) × W, (monoEdgeCount (decode p) : ℝ) * ‖ψbot.ofLp p‖ ^ 2 := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hmono (decode p)) (sq_nonneg _)
  have hsum_diff : (α - β) * (n.choose 2 : ℝ) ≤
      ∑ e : Fin (n.choose 2), 2 * ‖ψe e - ψbot‖ := by
    have h1 : (α - β) * (n.choose 2 : ℝ) ≤
        ∑ e : Fin (n.choose 2), (measureProb ψbot (bad e) - measureProb (ψe e) (bad e)) := by
      rw [sum_sub_distrib]
      have h2 : ∑ e : Fin (n.choose 2), measureProb (ψe e) (bad e) ≤ β * (n.choose 2 : ℝ) := by
        calc ∑ e : Fin (n.choose 2), measureProb (ψe e) (bad e)
            ≤ ∑ _e : Fin (n.choose 2), β := sum_le_sum fun e _ => hbad_e e
          _ = (n.choose 2 : ℝ) * β := by simp [sum_const, nsmul_eq_mul]
          _ = β * (n.choose 2 : ℝ) := mul_comm _ _
      linarith
    refine h1.trans (sum_le_sum fun e _ => ?_)
    have habs := abs_measureProb_sub_le (hnorm_e e) hnorm_bot (bad e)
    linarith [(abs_le.mp habs).1]
  have hNpos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := by
      rw [Nat.choose_two_right]
      exact Nat.div_pos (Nat.mul_le_mul hn (by omega : 1 ≤ n - 1)) (by omega)
    exact_mod_cast this
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (n.choose 2))))
    (f := fun e => ‖ψe e - ψbot‖)
  simp only [card_univ, Fintype.card_fin] at hcs
  have hbbbv := sum_sq_norm_runAdjQuantum_singleEdge_le U hψ₀ T
  have hsum_norm : (α - β) * (n.choose 2 : ℝ) ≤ 2 * ∑ e : Fin (n.choose 2), ‖ψe e - ψbot‖ := by
    simpa only [← mul_sum] using hsum_diff
  have hsq : ((α - β) * (n.choose 2 : ℝ)) ^ 2 ≤ 16 * (n.choose 2 : ℝ) * (T : ℝ) ^ 2 := by
    calc ((α - β) * (n.choose 2 : ℝ)) ^ 2
        ≤ (2 * ∑ e : Fin (n.choose 2), ‖ψe e - ψbot‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hgap hNpos.le) hsum_norm 2
      _ = 4 * (∑ e : Fin (n.choose 2), ‖ψe e - ψbot‖) ^ 2 := by ring
      _ ≤ 4 * ((n.choose 2 : ℝ) * ∑ e : Fin (n.choose 2), ‖ψe e - ψbot‖ ^ 2) := by gcongr
      _ ≤ 4 * ((n.choose 2 : ℝ) * (4 * (T : ℝ) ^ 2)) := by gcongr
      _ = 16 * (n.choose 2 : ℝ) * (T : ℝ) ^ 2 := by ring
  have hsq_div : ((α - β) * Real.sqrt (n.choose 2 : ℝ) / 4) ^ 2 ≤ (T : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hNpos.le]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 2)]
    have hmul : (n.choose 2 : ℝ) * ((α - β) ^ 2 * (n.choose 2 : ℝ)) ≤
        (n.choose 2 : ℝ) * ((T : ℝ) ^ 2 * 4 ^ 2) := by
      linarith [show ((α - β) * (n.choose 2 : ℝ)) ^ 2 =
          (n.choose 2 : ℝ) * ((α - β) ^ 2 * (n.choose 2 : ℝ)) by ring,
        show 16 * (n.choose 2 : ℝ) * (T : ℝ) ^ 2 =
          (n.choose 2 : ℝ) * ((T : ℝ) ^ 2 * 4 ^ 2) by ring]
    exact le_of_mul_le_mul_left hmul hNpos
  exact (sq_le_sq₀ (by positivity) (Nat.cast_nonneg T)).mp hsq_div

/-- Helper: `n / 2 ≤ √(n.choose 2)` for all `n ≥ 2`. -/
private theorem half_le_sqrt_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 2 ≤ Real.sqrt (n.choose 2 : ℝ) := by
  have hnat : n * n ≤ 4 * n.choose 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
    have h4 : 4 * (n * (n - 1) / 2) = 2 * (n * (n - 1)) := by omega
    rw [h4]
    have hge : n ≤ 2 * (n - 1) := by omega
    calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n hge
      _ = 2 * (n * (n - 1)) := by ring
  have hreal : ((n : ℝ) / 2) ^ 2 ≤ (n.choose 2 : ℝ) := by
    have hcast : (n : ℝ) * (n : ℝ) ≤ 4 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
    linarith
  exact Real.le_sqrt_of_sq_le hreal

/-- **Theorem 12 (`main.tex:619–623`, `2Δ`-coloring at bounded error `2/3`)**: for every `n ≥ 8`,
any `T`-query quantum adjacency-matrix algorithm producing a valid `2`-coloring (`2Δ` at `Δ = 1`)
with probability at least `2/3` on every single-edge graph makes at least `√(n.choose 2) / 42`
queries, hence at least `n / 84 = Ω(n)` queries. -/
theorem theorem12_twoDelta_quantum_lower_bound {n : ℕ} (hn : 8 ≤ n) {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) {ψ₀ : AdjState n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (decode : (Fin n × Fin n) × W → (Fin n → Fin 2))
    (hsucc : ∀ e : Fin (n.choose 2),
      ENNReal.ofReal (2 / 3) ≤
        (Cslib.Quantum.measure (runAdjQuantum U ψ₀ (singleEdgeGraph e) T)
          (by rw [norm_runAdjQuantum, hψ₀])).toOuterMeasure
          {p | IsValidColoring (singleEdgeGraph e) (decode p)}) :
    Real.sqrt (n.choose 2 : ℝ) / 42 ≤ (T : ℝ) ∧ (n : ℝ) / 84 ≤ (T : ℝ) := by
  have hmono : ∀ col : Fin n → Fin 2, (3 / 7 : ℝ) * (n.choose 2 : ℝ) ≤ (monoEdgeCount col : ℝ) := by
    intro col
    have hbase := monoEdgeCount_ge (by omega : 0 < 2) col
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      rw [Nat.cast_mul, hsub] at hcast
      linarith
    have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgap : (3 / 7 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        (n : ℝ) * ((n : ℝ) - (2 : ℕ)) / (2 * (2 : ℕ)) := by
      push_cast; nlinarith
    rw [hchoose]
    exact hgap.trans hbase
  have hlb := singleEdge_coloring_query_lb_core U hψ₀ T decode (3 / 7) (1 / 3) (by norm_num)
    (by omega) hmono (fun e => by
      have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
      rw [h23]; exact hsucc e)
  have h1 : Real.sqrt (n.choose 2 : ℝ) / 42 ≤ (T : ℝ) := by linarith
  have h2 : (n : ℝ) / 84 ≤ (T : ℝ) := by
    linarith [half_le_sqrt_choose_two (by omega : 2 ≤ n)]
  exact ⟨h1, h2⟩

/-- **Theorem 12 (`main.tex:619–623`, general `cΔ`-coloring at success probability `1 - 1/(2c)`)**:
for every `c ≥ 2` and `n ≥ 4 * c`, any `T`-query quantum adjacency-matrix algorithm producing a
valid `c`-coloring (`cΔ` at `Δ = 1`) with probability at least `1 - 1 / (2 * c)` on every
single-edge graph makes at least `√(n.choose 2) / (16 * c)` queries, hence at least
`n / (32 * c) = Ω(n)` queries for fixed `c`. In particular, this applies to every `O(Δ)`-coloring
algorithm succeeding with high probability `1 - 1 / n^k` (`k ≥ 1`). -/
theorem theorem12_cDelta_quantum_lower_bound {n c : ℕ} (hc : 2 ≤ c) (hn : 4 * c ≤ n)
    {W : Type*} [Fintype W] (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W)
    {ψ₀ : AdjState n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (decode : (Fin n × Fin n) × W → (Fin n → Fin c))
    (hsucc : ∀ e : Fin (n.choose 2),
      ENNReal.ofReal (1 - 1 / (2 * (c : ℝ))) ≤
        (Cslib.Quantum.measure (runAdjQuantum U ψ₀ (singleEdgeGraph e) T)
          (by rw [norm_runAdjQuantum, hψ₀])).toOuterMeasure
          {p | IsValidColoring (singleEdgeGraph e) (decode p)}) :
    Real.sqrt (n.choose 2 : ℝ) / (16 * (c : ℝ)) ≤ (T : ℝ) ∧
    (n : ℝ) / (32 * (c : ℝ)) ≤ (T : ℝ) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hmono : ∀ col : Fin n → Fin c,
      (3 / (4 * (c : ℝ))) * (n.choose 2 : ℝ) ≤ (monoEdgeCount col : ℝ) := by
    intro col
    have hbase := monoEdgeCount_ge (by omega : 0 < c) col
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      rw [Nat.cast_mul, hsub] at hcast
      linarith
    have hnR : 4 * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgap : (3 / (4 * (c : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        (n : ℝ) * ((n : ℝ) - (c : ℝ)) / (2 * (c : ℝ)) := by
      have hnum : (3 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 * ((n : ℝ) * ((n : ℝ) - (c : ℝ))) := by
        nlinarith
      have h1 : (3 / (4 * (c : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
          3 * ((n : ℝ) * ((n : ℝ) - 1)) / (8 * (c : ℝ)) := by ring
      have h2 : (n : ℝ) * ((n : ℝ) - (c : ℝ)) / (2 * (c : ℝ)) =
          4 * ((n : ℝ) * ((n : ℝ) - (c : ℝ))) / (8 * (c : ℝ)) := by field_simp; ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    rw [hchoose]
    exact hgap.trans hbase
  have hsub_eq : (3 / (4 * (c : ℝ))) - 1 / (2 * (c : ℝ)) = 1 / (4 * (c : ℝ)) := by
    field_simp; ring
  have hlb := singleEdge_coloring_query_lb_core U hψ₀ T decode (3 / (4 * (c : ℝ)))
    (1 / (2 * (c : ℝ))) (by rw [hsub_eq]; positivity) (by omega) hmono hsucc
  rw [hsub_eq] at hlb
  have h1 : Real.sqrt (n.choose 2 : ℝ) / (16 * (c : ℝ)) ≤ (T : ℝ) := by
    have heq : 1 / (4 * (c : ℝ)) * Real.sqrt (n.choose 2 : ℝ) / 4 =
        Real.sqrt (n.choose 2 : ℝ) / (16 * (c : ℝ)) := by ring
    linarith
  have h2 : (n : ℝ) / (32 * (c : ℝ)) ≤ (T : ℝ) := by
    have hhalf := half_le_sqrt_choose_two (by omega : 2 ≤ n)
    have hdiv : ((n : ℝ) / 2) / (16 * (c : ℝ)) ≤ Real.sqrt (n.choose 2 : ℝ) / (16 * (c : ℝ)) :=
      div_le_div_of_nonneg_right hhalf (by positivity)
    have heq : ((n : ℝ) / 2) / (16 * (c : ℝ)) = (n : ℝ) / (32 * (c : ℝ)) := by ring
    linarith
  exact ⟨h1, h2⟩

/-- **Corollary (w.h.p. `cΔ`-coloring lower bound)**: for every `c ≥ 2`, `k ≥ 1`, and `n ≥ 4 * c`,
any `T`-query quantum adjacency-matrix algorithm producing a valid `c`-coloring with probability at
least `1 - 1 / n^k` on every single-edge graph makes at least `n / (32 * c)` queries. -/
theorem theorem12_cDelta_whp_quantum_lower_bound {n c k : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (hn : 4 * c ≤ n) {W : Type*} [Fintype W] (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W)
    {ψ₀ : AdjState n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (decode : (Fin n × Fin n) × W → (Fin n → Fin c))
    (hsucc : ∀ e : Fin (n.choose 2),
      ENNReal.ofReal (1 - 1 / ((n : ℝ) ^ k)) ≤
        (Cslib.Quantum.measure (runAdjQuantum U ψ₀ (singleEdgeGraph e) T)
          (by rw [norm_runAdjQuantum, hψ₀])).toOuterMeasure
          {p | IsValidColoring (singleEdgeGraph e) (decode p)}) :
    (n : ℝ) / (32 * (c : ℝ)) ≤ (T : ℝ) := by
  refine (theorem12_cDelta_quantum_lower_bound hc hn U hψ₀ T decode fun e => ?_).2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnk : (n : ℝ) ≤ (n : ℝ) ^ k := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn1 hk
  have h2c_le : 2 * (c : ℝ) ≤ (n : ℝ) ^ k := by
    have h4c : 4 * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv : 1 / ((n : ℝ) ^ k) ≤ 1 / (2 * (c : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) h2c_le
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hsucc e)

/-! ### Part E: Zero-Query Sharpness Witness for `3`-Coloring at Success Probability `2/3` -/

/-- **Sharpness of the bounded-error threshold for `c ≥ 3`**: for every `n ≥ 2`, there exists a
`0`-query quantum adjacency-matrix algorithm (uniform superposition over all `3`-colorings) that
produces a valid `3`-coloring of every single-edge graph with probability exactly `2/3`. This
explains why `O(Δ)`-coloring lower bounds at `c ≥ 3` require high-probability (or `< 1/(2c)` error)
guarantees rather than constant `2/3` success probability. -/
theorem singleEdge_threeColor_zeroQuery_sharpness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (U : ℕ → AdjState n (Fin n → Fin 3) →ₗᵢ[ℂ] AdjState n (Fin n → Fin 3))
      (ψ₀ : AdjState n (Fin n → Fin 3)) (hψ₀ : ‖ψ₀‖ = 1),
      ∀ e : Fin (n.choose 2),
        (Cslib.Quantum.measure (runAdjQuantum U ψ₀ (singleEdgeGraph e) 0)
          (by rw [norm_runAdjQuantum, hψ₀])).toOuterMeasure
          {p | IsValidColoring (singleEdgeGraph e) p.2} = ENNReal.ofReal (2 / 3) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let ψ₀ : AdjState n (Fin n → Fin 3) :=
    WithLp.toLp 2 fun p =>
      if p.1 = (v0, v0) then (((Real.sqrt ((3 : ℕ) ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0
  have hcard3 : Fintype.card (Fin n → Fin 3) = 3 ^ n := by simp
  have hpos3 : (0 : ℝ) < ((3 : ℕ) ^ n : ℝ) := by positivity
  have hnorm0 : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (v0, v0)]
      · simp only [ψ₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt hpos3.le, sum_const, card_univ, hcard3, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ (by positivity)
      · intro x _ hx; simp [ψ₀, hx]
      · intro hnot; exact False.elim (hnot (mem_univ _))
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨fun _ => LinearIsometry.id, ψ₀, hnorm0, fun e => ?_⟩
  have hset : ({p : (Fin n × Fin n) × (Fin n → Fin 3) |
      IsValidColoring (singleEdgeGraph e) p.2} : Set _) =
      ((univ.filter fun p : (Fin n × Fin n) × (Fin n → Fin 3) =>
        IsValidColoring (singleEdgeGraph e) p.2 : Finset _) : Set _) := by
    ext p; simp
  rw [hset, Cslib.Quantum.measure_toOuterMeasure_apply]
  congr 1
  rw [runAdjQuantum_zero, LinearIsometry.id_apply, measureProb, sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (v0, v0)]
  · simp only [ψ₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt hpos3.le, ← sum_filter, sum_const, nsmul_eq_mul]
    let p := (orderedPairEquiv n e).val
    have hne : p.1 ≠ p.2 := ne_of_lt (orderedPairEquiv n e).2
    have hval_iff : ∀ col : Fin n → Fin 3,
        IsValidColoring (singleEdgeGraph e) col ↔ col p.1 ≠ col p.2 := by
      intro col
      rw [isValidColoring_iff]
      constructor
      · intro h; exact h p.1 p.2 (Or.inl ⟨rfl, rfl⟩)
      · intro h u v hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact Ne.symm h
    have hcard_eq : (univ.filter fun col : Fin n → Fin 3 => col p.1 = col p.2).card =
        3 ^ (n - 1) := by
      let rest : Finset (Fin n) := univ.erase p.2
      have hcard_rest : rest.card = n - 1 := by
        simp [rest, card_erase_of_mem]
      have hbij : (univ.filter fun col : Fin n → Fin 3 => col p.1 = col p.2).card =
          (univ : Finset (rest → Fin 3)).card := by
        refine Finset.card_bij
          (fun col _ x => col x.val) (fun _ _ => mem_univ _)
          (fun a ha b hb h => by
            funext v
            by_cases hv : v = p.2
            · subst hv
              have h1 := (mem_filter.mp ha).2
              have h2 := (mem_filter.mp hb).2
              have hp1 : p.1 ∈ rest := mem_erase.mpr ⟨hne, mem_univ _⟩
              exact h1.symm.trans ((congrFun h ⟨p.1, hp1⟩).trans h2)
            · exact congrFun h ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩⟩)
          (fun f _ => ⟨fun v => if hv : v = p.2 then f ⟨p.1, mem_erase.mpr ⟨hne, mem_univ _⟩⟩
            else f ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩⟩, ?_, ?_⟩)
        · simp only [mem_filter, mem_univ, true_and, hne, ↓reduceDIte]
        · funext ⟨v, hv⟩
          have hvne : v ≠ p.2 := (mem_erase.mp hv).1
          simp [hvne]
      rw [hbij, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcard_rest]
    have hcard_valid : (univ.filter fun col : Fin n → Fin 3 =>
        IsValidColoring (singleEdgeGraph e) col).card = 2 * 3 ^ (n - 1) := by
      have hdisj : Disjoint (univ.filter fun col : Fin n → Fin 3 => col p.1 ≠ col p.2)
          (univ.filter fun col : Fin n → Fin 3 => col p.1 = col p.2) :=
        disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hsum : (univ.filter fun col : Fin n → Fin 3 => col p.1 ≠ col p.2).card +
          (univ.filter fun col : Fin n → Fin 3 => col p.1 = col p.2).card = 3 ^ n := by
        rw [← card_union_of_disjoint hdisj]
        have hun : (univ.filter fun col : Fin n → Fin 3 => col p.1 ≠ col p.2) ∪
            (univ.filter fun col : Fin n → Fin 3 => col p.1 = col p.2) = univ := by
          ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
        rw [hun, card_univ, hcard3]
      have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hflt_eq : (univ.filter fun col : Fin n → Fin 3 =>
          IsValidColoring (singleEdgeGraph e) col) =
          univ.filter fun col : Fin n → Fin 3 => col p.1 ≠ col p.2 := by
        ext col; simp [hval_iff]
      rw [hflt_eq]
      omega
    rw [hcard_valid]
    have hpowR : ((3 : ℕ) ^ n : ℝ) = 3 * ((3 : ℕ) ^ (n - 1) : ℝ) := by
      exact_mod_cast (show 3 ^ n = 3 * 3 ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ'])
    rw [hpowR]
    push_cast
    have hne0 : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun col _ => ?_
    split_ifs <;> simp [ψ₀, hx]
  · intro hnot; exact False.elim (hnot (mem_univ _))

end Papers.arxiv_2102_07089
