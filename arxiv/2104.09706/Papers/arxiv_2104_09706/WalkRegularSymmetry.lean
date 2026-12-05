module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, José Palacios, "Several
   consequences of adding or removing an edge from an electric network", arXiv:2104.09706,
   https://arxiv.org/abs/2104.09706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic

import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime

/-!
# Walk-Regular Graphs, Hitting-Time Symmetry, and Laplacian Pseudoinverse

Formalizes the walk-regularity prerequisites and Section 3 hitting-time symmetry results in
Markowsky–Palacios (`arXiv:2104.09706`), including:
- equivalence of `SimpleGraph.IsWalkRegular` with closed-walk constancy for lengths `ℓ ≥ 2`;
- walk-regularity of vertex-transitive, distance-regular, and regular edge-transitive
  finite simple graphs;
- explicit Laplacian Moore–Penrose pseudoinverse formulas for hitting times `E_a T_b` and
  pairwise asymmetries `E_a T_b - E_b T_a` on connected finite simple graphs;
- spectral diagonal constancy `(L_G^+)_{aa} = (L_G^+)_{bb}` for walk-regular graphs, yielding a
  self-contained proof of Georgakopoulos's hitting-time symmetry `E_a T_b = E_b T_a`;
- Chandra et al.'s commute-time identity `E_a T_b + E_b T_a = 2 |E| R_{ab}` (``)
  and the walk-regular specialization `E_a T_b = |E| R_{ab}` (``).

## Main declarations

- `isWalkRegular_iff_forall_two_le`: walk-regularity via closed walks of length `ℓ ≥ 2`.
- `isWalkRegular_of_isVertexTransitive`, `isWalkRegular_of_isDistanceRegular`,
  `isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive`: classical symmetric families are
  walk-regular.
- `toReal_meanHittingTime_eq_hermitianPseudoInverse`, `toReal_meanHittingTime_sub_symm`:
  Laplacian pseudoinverse formulas for `E_a T_b` and `E_a T_b - E_b T_a`.
- `IsWalkRegular.laplacianMatrix_hermitianPseudoInverse_diag_eq`:
  `(L_G^+)_{aa} = (L_G^+)_{bb}` on walk-regular simple graphs.
- `IsWalkRegular.meanHittingTime_comm`, `IsWalkRegular.toReal_meanHittingTime_comm`:
  `E_a T_b = E_b T_a` on connected walk-regular graphs.
- `commuteTime_eq_two_mul_card_edges_mul_effectiveResistance` (``):
  `E_a T_b + E_b T_a = 2 * |E| * R_{ab}`.
- `IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance` (``):
  `E_a T_b = |E| * R_{ab}`.

## Source correspondence

- `main.tex`:
  - Section 3 (L343): `isWalkRegular_iff_forall_two_le`,
    `isWalkRegular_of_isVertexTransitive`, `isWalkRegular_of_isDistanceRegular`,
    `isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive`.
  - Section 3 (L344--L347): `IsWalkRegular.meanHittingTime_comm`,
    `IsWalkRegular.toReal_meanHittingTime_comm`.
  - Section 3, `` (L349--L352):
    `commuteTime_eq_two_mul_card_edges_mul_effectiveResistance`.
  - Section 3, `` (L354--L357):
    `IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance`.

## Formalization notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2104_09706

open ElectricalNetwork Matrix MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Walk-Regular Equivalence and Symmetric Graph Families -/

section WalkRegularFamilies

variable {V : Type*} [Fintype V]

/-- **Walk-regular equivalence (`main.tex:343`)**: a finite simple graph `G` is walk-regular if
and only if for every `ℓ ≥ 2`, the number of closed walks of length `ℓ` starting at `u` does not
depend on `u`. -/
theorem isWalkRegular_iff_forall_two_le (G : SimpleGraph V) :
    G.IsWalkRegular ↔ ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ u v : V,
      {p : G.Walk u u | p.length = ℓ}.ncard = {p : G.Walk v v | p.length = ℓ}.ncard := by
  rw [G.isWalkRegular_iff_forall_one_le]
  refine ⟨fun h ℓ hℓ u v ↦ h ℓ (by omega) u v, fun h ℓ hℓ u v ↦ ?_⟩
  rcases eq_or_lt_of_le hℓ with rfl | h2
  · have hemp : ∀ x : V, {p : G.Walk x x | p.length = 1} = ∅ := fun x ↦ by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      cases p with
      | nil => simp at hp
      | cons hadj q =>
        simp only [Walk.length_cons, Nat.add_eq_right] at hp
        cases q with
        | nil => exact G.loopless.irrefl _ hadj
        | cons _ _ => simp at hp
    simp [hemp]
  · exact h ℓ h2 u v

/-- Every vertex-transitive finite simple graph is walk-regular. -/
theorem isWalkRegular_of_isVertexTransitive {G : SimpleGraph V} (hvt : G.IsVertexTransitive) :
    G.IsWalkRegular :=
  G.isWalkRegular_of_forall_exists_aut hvt

omit [Fintype V] in
private lemma dist_le_one_of_adj_right {G : SimpleGraph V} (hG : G.Connected) {v u w : V}
    (huw : G.Adj u w) : G.dist v u - 1 ≤ G.dist v w ∧ G.dist v w ≤ G.dist v u + 1 := by
  have h1 : G.dist v w ≤ G.dist v u + G.dist u w := hG.dist_triangle
  have h2 : G.dist v u ≤ G.dist v w + G.dist w u := hG.dist_triangle
  have hduw : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
  have hdwu : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw.symm
  omega

/-- Every distance-regular finite simple graph is walk-regular. -/
theorem isWalkRegular_of_isDistanceRegular {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    G.IsWalkRegular := by
  classical
  have hpow : ∀ t : ℕ, ∃ f : ℕ → ℝ, ∀ u v : V, (G.adjMatrix ℝ ^ t) u v = f (G.dist u v) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun l ↦ if l = 0 then 1 else 0, fun u v ↦ ?_⟩
      simp only [pow_zero, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : G.dist u v ≠ 0 := fun h0 ↦ huv (hG.connected.dist_eq_zero_iff.mp h0)
        simp [huv, hne]
    | succ t ih =>
      obtain ⟨f, hf⟩ := ih
      let g : ℕ → ℝ := fun l ↦
        ∑ j ∈ Finset.range (ρ + 1),
          ((if 1 ≤ l ∧ j = l - 1 then (arr.cVal l : ℝ)
            else if j = l then (arr.aVal k l : ℝ)
            else if j = l + 1 then (arr.bVal l : ℝ)
            else 0) * f j)
      refine ⟨g, fun u v ↦ ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      have hsum_adj : ∑ w : V, G.adjMatrix ℝ u w * (G.adjMatrix ℝ ^ t) w v =
          ∑ w ∈ G.neighborFinset u, f (G.dist v w) := by
        rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)) fun w _ hw ↦ by
            simp only [mem_neighborFinset] at hw
            simp [adjMatrix_apply, hw]]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [mem_neighborFinset] at hw
        rw [adjMatrix_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot, one_mul, hf w v,
          SimpleGraph.dist_comm]
      rw [hsum_adj]
      have hpart : ∀ w ∈ G.neighborFinset u, G.dist v w ∈ Finset.range (ρ + 1) := fun w _ ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff, ← hG.diam_eq]
        exact dist_le_diam (hG.ediam_eq ▸ ENat.natCast_ne_top ρ)
      rw [← Finset.sum_fiberwise_of_maps_to hpart]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfib : (G.neighborFinset u).filter (fun w ↦ G.dist v w = j) =
          G.neighborSphereFinset v u j := by
        ext w
        rw [Finset.mem_filter, mem_neighborFinset, hG.connected.mem_neighborSphereFinset_iff]
      have hconst : ∑ w ∈ G.neighborSphereFinset v u j, f (G.dist v w) =
          ∑ _w ∈ G.neighborSphereFinset v u j, f j :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [(hG.connected.mem_neighborSphereFinset_iff.mp hw).2]
      rw [hfib, hconst, Finset.sum_const, nsmul_eq_mul,
        ← G.neighborSphereCount_eq_card_neighborSphereFinset]
      refine congrArg (· * f j) ?_
      have hcount : (G.neighborSphereCount v u j : ℝ) =
          if 1 ≤ G.dist u v ∧ j = G.dist u v - 1 then (arr.cVal (G.dist u v) : ℝ)
          else if j = G.dist u v then (arr.aVal k (G.dist u v) : ℝ)
          else if j = G.dist u v + 1 then (arr.bVal (G.dist u v) : ℝ)
          else 0 := by
        rw [SimpleGraph.dist_comm (u := u) (v := v)]
        split_ifs with hc ha hb
        · rw [hc.2, hG.cVal_spec hc.1 rfl]
        · rw [ha, hG.aVal_spec rfl]
        · rw [hb, hG.bVal_spec rfl]
        · have hemp : G.neighborSphereFinset v u j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [hG.connected.mem_neighborSphereFinset_iff] at hw
            obtain ⟨hl1, hl2⟩ := dist_le_one_of_adj_right hG.connected hw.1
            rw [hw.2] at hl1 hl2
            rcases eq_or_ne (G.dist v u) 0 with h0 | hpos
            · rw [h0] at hl2
              have : j = 0 ∨ j = 1 := by omega
              rcases this with rfl | rfl
              · exact ha h0.symm
              · exact hb (by omega)
            · have hge1 : 1 ≤ G.dist v u := Nat.one_le_iff_ne_zero.mpr hpos
              have : j = G.dist v u - 1 ∨ j = G.dist v u ∨ j = G.dist v u + 1 := by omega
              rcases this with hj | hj | hj
              · exact hc ⟨hge1, hj⟩
              · exact ha hj
              · exact hb hj
          rw [G.neighborSphereCount_eq_card_neighborSphereFinset, hemp, Finset.card_empty,
            Nat.cast_zero]
      exact hcount
  rw [G.isWalkRegular_iff_adjMatrix_real_pow_diag_eq]
  intro ℓ u v
  obtain ⟨f, hf⟩ := hpow ℓ
  rw [hf u u, hf v v, SimpleGraph.dist_self, SimpleGraph.dist_self]

private lemma adjMatrix_pow_diag_eq_of_isIso {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (σ : G ≃g G) (a : V) (ℓ : ℕ) :
    ((G.adjMatrix ℕ) ^ ℓ) (σ a) (σ a) = ((G.adjMatrix ℕ) ^ ℓ) a a := by
  classical
  have hnc : {p : G.Walk a a | p.length = ℓ}.ncard =
      {p : G.Walk (σ a) (σ a) | p.length = ℓ}.ncard := by
    have heq : Fintype.card {p : G.Walk a a | p.length = ℓ} =
        Fintype.card {p : G.Walk (σ a) (σ a) | p.length = ℓ} :=
      Fintype.card_congr
        ⟨fun ⟨p, hp⟩ ↦ ⟨p.map σ.toHom, by simpa using hp⟩,
         fun ⟨q, hq⟩ ↦
           ⟨(q.map σ.symm.toHom).copy (σ.symm_apply_apply a) (σ.symm_apply_apply a),
            by simpa using hq⟩,
         fun ⟨p, hp⟩ ↦ by
           apply Subtype.ext
           apply Walk.ext_support
           rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
           simp,
         fun ⟨q, hq⟩ ↦ by
           apply Subtype.ext
           apply Walk.ext_support
           dsimp only
           rw [Walk.support_map, Walk.support_copy, Walk.support_map, List.map_map]
           simp⟩
    simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using heq
  simp [G.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, hnc]

private lemma isWalkRegular_of_bipartite_partition {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {U W : Finset V} {a b : V}
    (hdisj : Disjoint U W) (hcover : ∀ x : V, x ∈ U ∨ x ∈ W)
    (hadj_part : ∀ {u v : V}, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U))
    (haU : a ∈ U) (hbW : b ∈ W) (hUW_card : U.card = W.card)
    (hconstU : ∀ ℓ : ℕ, ∀ u ∈ U, ((G.adjMatrix ℕ) ^ ℓ) u u = ((G.adjMatrix ℕ) ^ ℓ) a a)
    (hconstW : ∀ ℓ : ℕ, ∀ w ∈ W, ((G.adjMatrix ℕ) ^ ℓ) w w = ((G.adjMatrix ℕ) ^ ℓ) b b) :
    G.IsWalkRegular := by
  classical
  have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨a, haU⟩
  let A : Matrix V V ℕ := G.adjMatrix ℕ
  let DU : Matrix V V ℕ := Matrix.diagonal fun x ↦ if x ∈ U then 1 else 0
  let DW : Matrix V V ℕ := Matrix.diagonal fun x ↦ if x ∈ W then 1 else 0
  have hDU_A : DU * A = A * DW := by
    ext i j
    simp only [DU, DW, A, Matrix.diagonal_mul, Matrix.mul_diagonal, adjMatrix_apply]
    by_cases hij : G.Adj i j
    · rcases hadj_part hij with ⟨hiU, hjW⟩ | ⟨hiW, hjU⟩
      · simp [hij, hiU, hjW]
      · simp [hij, Finset.disjoint_right.mp hdisj hiW, Finset.disjoint_left.mp hdisj hjU]
    · simp [hij]
  have hDW_A : DW * A = A * DU := by
    ext i j
    simp only [DU, DW, A, Matrix.diagonal_mul, Matrix.mul_diagonal, adjMatrix_apply]
    by_cases hij : G.Adj i j
    · rcases hadj_part hij with ⟨hiU, hjW⟩ | ⟨hiW, hjU⟩
      · simp [hij, Finset.disjoint_left.mp hdisj hiU, Finset.disjoint_right.mp hdisj hjW]
      · simp [hij, hiW, hjU]
    · simp [hij]
  have hpow_even_odd : ∀ r : ℕ,
      DU * A ^ (2 * r) = A ^ (2 * r) * DU ∧ DU * A ^ (2 * r + 1) = A ^ (2 * r + 1) * DW ∧
      DW * A ^ (2 * r) = A ^ (2 * r) * DW ∧ DW * A ^ (2 * r + 1) = A ^ (2 * r + 1) * DU := by
    intro r
    induction r with
    | zero => simp [hDU_A, hDW_A]
    | succ r ih =>
      obtain ⟨_, ihUo, _, ihWo⟩ := ih
      have hUe : DU * A ^ (2 * (r + 1)) = A ^ (2 * (r + 1)) * DU := by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ, ← Matrix.mul_assoc,
          ihUo, Matrix.mul_assoc, hDW_A, ← Matrix.mul_assoc]
      have hWe : DW * A ^ (2 * (r + 1)) = A ^ (2 * (r + 1)) * DW := by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ, ← Matrix.mul_assoc,
          ihWo, Matrix.mul_assoc, hDU_A, ← Matrix.mul_assoc]
      refine ⟨hUe, ?_, hWe, ?_⟩
      · rw [pow_succ, ← Matrix.mul_assoc, hUe, Matrix.mul_assoc, hDU_A, ← Matrix.mul_assoc]
      · rw [pow_succ, ← Matrix.mul_assoc, hWe, Matrix.mul_assoc, hDW_A, ← Matrix.mul_assoc]
  rw [G.isWalkRegular_iff_adjMatrix_pow_diag_eq]
  intro ℓ u v
  have hab_eq : (A ^ ℓ) a a = (A ^ ℓ) b b := by
    rcases Nat.even_or_odd ℓ with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show ℓ = 2 * r by omega]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have htrU : (DU * A ^ (2 * (r' + 1))).trace = U.card * (A ^ (2 * (r' + 1))) a a := by
          rw [Matrix.trace]
          have hterm : ∀ x : V, (DU * A ^ (2 * (r' + 1))) x x =
              if x ∈ U then (A ^ (2 * (r' + 1))) a a else 0 := fun x ↦ by
            simp only [DU, Matrix.diagonal_mul]
            split_ifs with hx
            · rw [one_mul]; exact hconstU (2 * (r' + 1)) x hx
            · rw [zero_mul]
          simp only [Matrix.diag_apply, hterm, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
        have htrW : (DW * A ^ (2 * (r' + 1))).trace = W.card * (A ^ (2 * (r' + 1))) b b := by
          rw [Matrix.trace]
          have hterm : ∀ x : V, (DW * A ^ (2 * (r' + 1))) x x =
              if x ∈ W then (A ^ (2 * (r' + 1))) b b else 0 := fun x ↦ by
            simp only [DW, Matrix.diagonal_mul]
            split_ifs with hx
            · rw [one_mul]; exact hconstW (2 * (r' + 1)) x hx
            · rw [zero_mul]
          simp only [Matrix.diag_apply, hterm, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
        have htr_eq : (DU * A ^ (2 * (r' + 1))).trace = (DW * A ^ (2 * (r' + 1))).trace := by
          calc (DU * A ^ (2 * (r' + 1))).trace
              = (DU * (A * A ^ (2 * r' + 1))).trace := by
                rw [show 2 * (r' + 1) = 1 + (2 * r' + 1) by omega, pow_add, pow_one]
            _ = ((A * DW) * A ^ (2 * r' + 1)).trace := by rw [← Matrix.mul_assoc, hDU_A]
            _ = (DW * (A ^ (2 * r' + 1) * A)).trace := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
            _ = (DW * A ^ (2 * (r' + 1))).trace := by
                rw [← pow_succ, show 2 * r' + 1 + 1 = 2 * (r' + 1) by omega]
        rw [htrU, htrW, hUW_card] at htr_eq
        exact Nat.eq_of_mul_eq_mul_left (hUW_card ▸ hU_pos) htr_eq
    · rw [hr]
      have ha0 : (A ^ (2 * r + 1)) a a = 0 := by
        have haW : a ∉ W := Finset.disjoint_left.mp hdisj haU
        simpa [DU, DW, haU, haW] using
          congrArg (fun M : Matrix V V ℕ ↦ M a a) (hpow_even_odd r).2.1
      have hb0 : (A ^ (2 * r + 1)) b b = 0 := by
        have hbU : b ∉ U := Finset.disjoint_right.mp hdisj hbW
        simpa [DU, DW, hbU, hbW] using
          congrArg (fun M : Matrix V V ℕ ↦ M b b) (hpow_even_odd r).2.2.2
      rw [ha0, hb0]
  have hdiag : ∀ x : V, (A ^ ℓ) x x = (A ^ ℓ) a a := fun x ↦ by
    rcases hcover x with hxU | hxW
    · exact hconstU ℓ x hxU
    · exact (hconstW ℓ x hxW).trans hab_eq.symm
  exact (hdiag u).trans (hdiag v).symm

private lemma isWalkRegular_of_bipartite_aut_orbits {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd_pos : 0 < d)
    (hreg : G.IsRegularOfDegree d) (het : G.IsEdgeTransitive) {a b : V} (hab : G.Adj a b)
    (htrans : ¬ ∃ τ : G ≃g G, τ a = b) : G.IsWalkRegular := by
  classical
  let U : Finset V := Finset.univ.filter fun u ↦ ∃ σ : G ≃g G, σ a = u
  let W : Finset V := Finset.univ.filter fun w ↦ ∃ σ : G ≃g G, σ b = w
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    obtain ⟨σ₁, h1⟩ := (Finset.mem_filter.mp hxU).2
    obtain ⟨σ₂, h2⟩ := (Finset.mem_filter.mp hxW).2
    exact htrans ⟨σ₁.trans σ₂.symm, by simp [h1, ← h2]⟩
  have hcover : ∀ x : V, x ∈ U ∨ x ∈ W := fun x ↦ by
    have hx_pos : 0 < G.degree x := by rw [hreg x]; exact hd_pos
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hx_pos
    obtain ⟨y, hy_mem⟩ := hx_pos
    obtain ⟨σ, hσ⟩ := het hab ((G.mem_neighborFinset x y).mp hy_mem)
    rcases Sym2.eq_iff.mp hσ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, σ, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, σ, h2⟩)
  have hadj_part : ∀ {u v : V}, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) := by
    intro u v huv
    obtain ⟨σ, hσ⟩ := het hab huv
    rcases Sym2.eq_iff.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, σ, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, σ, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, σ, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, σ, h1⟩⟩
  have haU : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Iso.refl, rfl⟩
  have hbW : b ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ b, Iso.refl, rfl⟩
  have hUW_edges : U.card * d = W.card * d := by
    let E_UW := (U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2
    have hL : E_UW.card = U.card * d := by
      have hsum : E_UW.card = ∑ u ∈ U, (W.filter (G.Adj u)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter]
      rw [hsum]
      have hdeg_u : ∀ u ∈ U, (W.filter (G.Adj u)).card = d := fun u hu ↦ by
        have hsub : W.filter (G.Adj u) = G.neighborFinset u := by
          ext v
          rw [Finset.mem_filter, G.mem_neighborFinset]
          refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
          rcases hadj_part hv with ⟨_, hvW⟩ | ⟨huW, _⟩
          · exact hvW
          · exact absurd hu (Finset.disjoint_right.mp hdisj huW)
        rw [hsub, G.card_neighborFinset_eq_degree, hreg u]
      rw [Finset.sum_congr rfl hdeg_u, Finset.sum_const, smul_eq_mul]
    have hR : E_UW.card = W.card * d := by
      have hsum : E_UW.card = ∑ w ∈ W, (U.filter (fun u ↦ G.Adj u w)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.card_filter]
      rw [hsum]
      have hdeg_w : ∀ w ∈ W, (U.filter (fun u ↦ G.Adj u w)).card = d := fun w hw ↦ by
        have hsub : U.filter (fun u ↦ G.Adj u w) = G.neighborFinset w := by
          ext u
          rw [Finset.mem_filter, G.mem_neighborFinset]
          refine ⟨fun h ↦ h.2.symm, fun hu ↦ ⟨?_, hu.symm⟩⟩
          rcases hadj_part hu with ⟨hwU, _⟩ | ⟨_, huU⟩
          · exact absurd hw (Finset.disjoint_left.mp hdisj hwU)
          · exact huU
        rw [hsub, G.card_neighborFinset_eq_degree, hreg w]
      rw [Finset.sum_congr rfl hdeg_w, Finset.sum_const, smul_eq_mul]
    linarith
  have hUW_card : U.card = W.card := Nat.eq_of_mul_eq_mul_right hd_pos hUW_edges
  have hconstU : ∀ ℓ : ℕ, ∀ u ∈ U, ((G.adjMatrix ℕ) ^ ℓ) u u = ((G.adjMatrix ℕ) ^ ℓ) a a :=
    fun ℓ u hu ↦ by
      obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hu).2
      exact adjMatrix_pow_diag_eq_of_isIso σ a ℓ
  have hconstW : ∀ ℓ : ℕ, ∀ w ∈ W, ((G.adjMatrix ℕ) ^ ℓ) w w = ((G.adjMatrix ℕ) ^ ℓ) b b :=
    fun ℓ w hw ↦ by
      obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hw).2
      exact adjMatrix_pow_diag_eq_of_isIso σ b ℓ
  exact isWalkRegular_of_bipartite_partition hdisj hcover hadj_part haU hbW hUW_card hconstU hconstW

/-- Every regular edge-transitive finite simple graph is walk-regular. -/
theorem isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (het : G.IsEdgeTransitive) :
    G.IsWalkRegular := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hne
  · rw [G.isWalkRegular_iff_forall_one_le]
    intro ℓ _ u
    exact IsEmpty.elim hEmpty u
  · have a : V := Classical.arbitrary V
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [G.isWalkRegular_iff_forall_one_le]
      intro ℓ hℓ u v
      have hemp : ∀ x : V, {p : G.Walk x x | p.length = ℓ} = ∅ := fun x ↦ by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp
        cases p with
        | nil => simp at hp; omega
        | cons hadj _ =>
          have hpos : 0 < G.degree x := by
            rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨_, (G.mem_neighborFinset x _).mpr hadj⟩
          rw [hreg x] at hpos
          exact Nat.not_lt_zero 0 hpos
      simp [hemp]
    · have ha_pos : 0 < G.degree a := by rw [hreg a]; exact hd_pos
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at ha_pos
      obtain ⟨b, hb_mem⟩ := ha_pos
      have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb_mem
      by_cases htrans : ∃ τ : G ≃g G, τ a = b
      · obtain ⟨τ, hτ⟩ := htrans
        refine G.isWalkRegular_of_forall_exists_aut fun u v ↦ ?_
        have horb : ∀ x : V, ∃ σ : G ≃g G, σ a = x := fun x ↦ by
          have hx_pos : 0 < G.degree x := by rw [hreg x]; exact hd_pos
          rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hx_pos
          obtain ⟨y, hy_mem⟩ := hx_pos
          obtain ⟨σ, hσ⟩ := het hab ((G.mem_neighborFinset x y).mp hy_mem)
          rcases Sym2.eq_iff.mp hσ with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨σ, h1⟩
          · exact ⟨τ.trans σ, by simp [hτ, h2]⟩
        obtain ⟨σ₁, h1⟩ := horb u
        obtain ⟨σ₂, h2⟩ := horb v
        exact ⟨σ₁.symm.trans σ₂, by simp [← h1, h2]⟩
      · exact isWalkRegular_of_bipartite_aut_orbits hd_pos hreg het hab htrans

end WalkRegularFamilies

/-! ### 2. Laplacian Pseudoinverse Hitting-Time Formula -/

section LaplacianHittingFormula

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Laplacian pseudoinverse hitting-time formula on connected finite simple graphs.**
For any connected finite simple graph `H : SimpleGraph V` on a nontrivial vertex type `V`,
`E_a T_b^H = (L_H^+ d_H)_a - (L_H^+ d_H)_b + 2 |E(H)| ((L_H^+)_{bb} - (L_H^+)_{ab})`,
where `L_H = (H.resistorNetwork 1).laplacianMatrix` and `d_H(x) = deg_H(x)`. -/
theorem toReal_meanHittingTime_eq_hermitianPseudoInverse [Nontrivial V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) (a b : V) :
    (H.randomWalkKernel.meanHittingTime a b).toReal =
      ((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
          fun x ↦ ((H.neighborSet x).ncard : ℝ)) a -
        ((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
          fun x ↦ ((H.neighborSet x).ncard : ℝ)) b +
        2 * (H.edgeSet.ncard : ℝ) *
          ((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse b b -
            (H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse a b) := by
  classical
  let L := (H.resistorNetwork 1).laplacianMatrix
  let Lpinv := L.hermitianPseudoInverse
  let d : V → ℝ := fun x ↦ ((H.neighborSet x).ncard : ℝ)
  change (H.randomWalkKernel.meanHittingTime a b).toReal =
    (Lpinv *ᵥ d) a - (Lpinv *ᵥ d) b + 2 * (H.edgeSet.ncard : ℝ) * (Lpinv b b - Lpinv a b)
  let _ : Kernel.IsIrreducible Measure.count H.randomWalkKernel := isIrreducible_randomWalkKernel hH
  have hfin : ∀ x : V, H.randomWalkKernel.meanHittingTime x b ≠ ⊤ :=
    fun x ↦ H.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible x b
  let v : V → ℝ := fun x ↦ (H.randomWalkKernel.meanHittingTime x b).toReal
  have hvb : v b = 0 := by simp [v]
  have hv_step : ∀ x : V, x ≠ b →
      v x = 1 + ∑ y : V, (H.randomWalkKernel x).real {y} * v y := by
    intro x hxb
    have hstep := H.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral
      (measurableSet_singleton b) (Set.mem_singleton_iff.not.mpr hxb)
    rw [← H.randomWalkKernel.meanHittingTime_def x b] at hstep
    simp_rw [← H.randomWalkKernel.meanHittingTime_def _ b] at hstep
    rw [lintegral_fintype] at hstep
    have hsum_ne : (∑ y : V, H.randomWalkKernel.meanHittingTime y b *
        H.randomWalkKernel x {y}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun y _ ↦ ENNReal.mul_ne_top (hfin y) (measure_ne_top _ _)
    dsimp only [v]
    rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (hfin y) (measure_ne_top _ _))]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  have hd_eq : ∀ x : V, vertexConductance H.unitConductance x = d x :=
    fun x ↦ vertexConductance_unitConductance H x
  have hd_pos : ∀ x : V, 0 < d x := fun x ↦ by
    dsimp only [d]
    rw [H.ncard_neighborSet]
    exact Nat.cast_pos.mpr (hH.preconnected.degree_pos_of_nontrivial x)
  have hN_cond : ∀ x y : V, (H.resistorNetwork 1).conductance x y = (H.unitConductance x y : ℝ) :=
    fun x y ↦ by
      by_cases hadj : H.Adj x y
      · simp [resistorNetwork_conductance_of_adj one_pos hadj, unitConductance_of_adj hadj]
      · simp [resistorNetwork_conductance_of_not_adj 1 hadj, unitConductance_of_not_adj hadj]
  have hLv_ne : ∀ x : V, x ≠ b → (L *ᵥ v) x = d x := fun x hxb ↦ by
    rw [ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent, ResistorNetwork.netCurrent_apply]
    simp_rw [hN_cond, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← vertexConductance_def, hd_eq]
    have hsum_v : ∑ y : V, (H.unitConductance x y : ℝ) * v y = d x * (v x - 1) := by
      have hprob_v := congrArg (d x * ·) (hv_step x hxb)
      rw [mul_add, mul_one, Finset.mul_sum] at hprob_v
      have hterm : ∑ y : V, d x * ((H.randomWalkKernel x).real {y} * v y) =
          ∑ y : V, (H.unitConductance x y : ℝ) * v y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hvc : 0 < vertexConductance H.unitConductance x := by rw [hd_eq]; exact hd_pos x
        rw [SimpleGraph.randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hvc, hd_eq]
        have hdx : d x ≠ 0 := (hd_pos x).ne'
        field_simp [hdx]
      rw [hterm] at hprob_v
      linarith
    rw [hsum_v]
    ring
  let rhs : V → ℝ := fun x ↦ d x - (2 * (H.edgeSet.ncard : ℝ)) * (if x = b then 1 else 0)
  have hsum_d : ∑ x : V, d x = 2 * (H.edgeSet.ncard : ℝ) := by
    simp_rw [← hd_eq]
    rw [← totalConductance_def]
    exact totalConductance_unitConductance H
  have hsum_rhs : ∑ x : V, rhs x = 0 := by
    simp only [rhs, Finset.sum_sub_distrib, hsum_d, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_one, sub_self]
  have hLv_eq : L *ᵥ v = rhs := by
    ext x
    by_cases hxb : x = b
    · subst hxb
      have hsumL : ∑ y : V, (L *ᵥ v) y = 0 :=
        (H.resistorNetwork 1).sum_laplacianMatrix_mulVec_eq_zero v
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ (L *ᵥ v) y) (Finset.mem_univ x)] at hsumL
      rw [← Finset.add_sum_erase Finset.univ rhs (Finset.mem_univ x)] at hsum_rhs
      have hrest : ∑ y ∈ Finset.univ.erase x, (L *ᵥ v) y = ∑ y ∈ Finset.univ.erase x, rhs y :=
        Finset.sum_congr rfl fun y hy ↦ by
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [rhs, hyx, hLv_ne y hyx]
      linarith
    · simp [rhs, hxb, hLv_ne x hxb]
  have hN_conn : (H.resistorNetwork 1).Connected :=
    (H.resistorNetwork_connected_iff_of_pos one_pos).mpr hH
  have hproj := (H.resistorNetwork 1).hermitianRangeProj_laplacianMatrix_add_allOnes hN_conn
  have hL_range : Lpinv * L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V = 1 := by
    have hcomm : Lpinv * L = L * Lpinv := (L.commute_hermitianPseudoInverse).symm
    rw [hcomm, ← Matrix.hermitianRangeProj_def]
    exact hproj
  have hv_id : (Lpinv * L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *ᵥ v = v := by
    rw [hL_range, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hLv_eq] at hv_id
  let c : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ y : V, v y
  have hv_all : ∀ x : V, v x = (Lpinv *ᵥ rhs) x + c := fun x ↦ by
    have hx := congrFun hv_id x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnesMatrix_mulVec] at hx
    exact hx.symm
  have hc : c = -(Lpinv *ᵥ rhs) b := by
    have h0 := hv_all b
    rw [hvb] at h0
    linarith
  have hval : v a = (Lpinv *ᵥ rhs) a - (Lpinv *ᵥ rhs) b := by
    rw [hv_all a, hc]
    ring
  have hrhs_vec : rhs = d - (2 * (H.edgeSet.ncard : ℝ)) • Pi.single b 1 := by
    ext x
    simp [rhs, Pi.single_apply, eq_comm]
  rw [hrhs_vec, Matrix.mulVec_sub, Matrix.mulVec_smul] at hval
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
    Matrix.col_apply] at hval
  change v a = _
  rw [hval]
  ring

/-- **Pairwise hitting-time asymmetry formula on connected finite simple graphs.**
For any connected finite simple graph `H : SimpleGraph V` on a nontrivial vertex type `V`,
`E_a T_b^H - E_b T_a^H = 2 ((L_H^+ d_H)_a - (L_H^+ d_H)_b) +`
`2 |E(H)| ((L_H^+)_{bb} - (L_H^+)_{aa})`. -/
theorem toReal_meanHittingTime_sub_symm [Nontrivial V] [DecidableEq V] {H : SimpleGraph V}
    (hH : H.Connected) (a b : V) :
    (H.randomWalkKernel.meanHittingTime a b).toReal -
        (H.randomWalkKernel.meanHittingTime b a).toReal =
      2 * (((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
            fun x ↦ ((H.neighborSet x).ncard : ℝ)) a -
          ((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
            fun x ↦ ((H.neighborSet x).ncard : ℝ)) b) +
        2 * (H.edgeSet.ncard : ℝ) *
          ((H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse b b -
            (H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse a a) := by
  have h1 := toReal_meanHittingTime_eq_hermitianPseudoInverse hH a b
  have h2 := toReal_meanHittingTime_eq_hermitianPseudoInverse hH b a
  have hsym : (H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse b a =
      (H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse a b := by
    have hh : (H.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.IsHermitian :=
      Matrix.isHermitian_hermitianPseudoInverse (H.resistorNetwork 1).laplacianMatrix
    exact Eq.symm (by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix V V ℝ ↦ M b a) hh.eq)
  rw [h1, h2, hsym]
  ring

end LaplacianHittingFormula

/-! ### 3. Walk-Regular Symmetry, Chandra et al., and `E_a T_b = |E| R_{ab}` -/

section WalkRegularSymmetry

variable {V : Type*} [Fintype V]

/-- For a `d`-regular graph `G`, `(G.resistorNetwork 1).laplacianMatrix` equals
`(d : ℝ) • 1 - G.adjMatrix ℝ`. -/
lemma laplacianMatrix_eq_smul_one_sub_adjMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (G.resistorNetwork 1).laplacianMatrix = (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  classical
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, adjMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, G.loopless.irrefl, sub_zero]
    have hsum : ∑ k : V, (G.resistorNetwork 1).conductance i k = (G.degree i : ℝ) := by
      have hterm : ∀ k : V, (G.resistorNetwork 1).conductance i k =
          if G.Adj i k then (1 : ℝ) else 0 := fun k ↦ by
        by_cases hadj : G.Adj i k
        · simp [hadj]
        · simp [hadj]
      simp_rw [hterm]
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hsum, hreg i]
  · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj]

/-- **Spectral expansion of the Laplacian Moore–Penrose pseudoinverse on `d`-regular graphs:**
`L_G^+ = ∑ θ ∈ roots(χ_{A_G}), (d - θ)⁻¹ • E_θ`. -/
theorem laplacianMatrix_hermitianPseudoInverse_eq_sum_spectralProj [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse =
      ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, ((d : ℝ) - θ)⁻¹ • G.spectralProj θ := by
  let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  let L := (G.resistorNetwork 1).laplacianMatrix
  let D : Matrix V V ℝ := ∑ θ ∈ S, ((d : ℝ) - θ)⁻¹ • G.spectralProj θ
  have hL_sum : L = ∑ θ ∈ S, ((d : ℝ) - θ) • G.spectralProj θ := by
    have h1 : (d : ℝ) • (1 : Matrix V V ℝ) = ∑ θ ∈ S, (d : ℝ) • G.spectralProj θ := by
      rw [← G.sum_spectralProj_eq_one, Finset.smul_sum]
    have hA : G.adjMatrix ℝ = ∑ θ ∈ S, θ • G.spectralProj θ :=
      G.sum_smul_spectralProj_eq_adjMatrix.symm
    dsimp only [L]
    rw [laplacianMatrix_eq_smul_one_sub_adjMatrix hreg, h1, hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← sub_smul]
  have hmul_sum : ∀ f g : ℝ → ℝ,
      (∑ θ ∈ S, f θ • G.spectralProj θ) * (∑ μ ∈ S, g μ • G.spectralProj μ) =
        ∑ θ ∈ S, (f θ * g θ) • G.spectralProj θ := fun f g ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single θ]
    · rw [Matrix.smul_mul, Matrix.mul_smul, G.spectralProj_mul_self, smul_smul]
    · intro μ _ hne
      rw [Matrix.smul_mul, Matrix.mul_smul, G.spectralProj_mul_spectralProj_of_ne hne.symm,
        smul_zero, smul_zero]
    · intro hnot
      simp [G.spectralProj_eq_zero_of_notMem hnot]
  have hL_herm : L.IsHermitian := (G.resistorNetwork 1).isHermitian_laplacianMatrix
  have h1 : L * D * L = L := by
    rw [hL_sum, hmul_sum, hmul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases h0 : (d : ℝ) - θ = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ h0, one_mul]
  have h2 : D * L * D = D := by
    rw [hL_sum, hmul_sum, hmul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases h0 : (d : ℝ) - θ = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]
  have hLD_herm : (L * D).IsHermitian := by
    rw [hL_sum, hmul_sum]
    refine Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.IsHermitian)
      (fun _ _ ↦ Matrix.IsHermitian.add) Matrix.isHermitian_zero fun θ _ ↦ ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (G.spectralProj_isHermitian θ).eq]
  have hDL_herm : (D * L).IsHermitian := by
    rw [hL_sum, hmul_sum]
    refine Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.IsHermitian)
      (fun _ _ ↦ Matrix.IsHermitian.add) Matrix.isHermitian_zero fun θ _ ↦ ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (G.spectralProj_isHermitian θ).eq]
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hL_herm h1 h2 hLD_herm hDL_herm).symm

/-- On any walk-regular finite simple graph `G`, all diagonal entries of `L_G^+` are equal:
`(L_G^+)_{aa} = (L_G^+)_{bb}`. -/
theorem IsWalkRegular.laplacianMatrix_hermitianPseudoInverse_diag_eq [DecidableEq V]
    {G : SimpleGraph V} (hwr : G.IsWalkRegular) (a b : V) :
    (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse a a =
      (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse b b := by
  classical
  have : Nonempty V := ⟨a⟩
  obtain ⟨d, hreg⟩ := hwr.exists_isRegularOfDegree
  rw [laplacianMatrix_hermitianPseudoInverse_eq_sum_spectralProj hreg]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [(G.isWalkRegular_iff_spectralProj_diag_eq.mp hwr) θ a b]

section HittingAndCommute

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Georgakopoulos's hitting-time symmetry (`main.tex:346`):**
On a connected walk-regular finite simple graph `G`, the real expected hitting time is symmetric:
`E_a T_b = E_b T_a`. -/
theorem IsWalkRegular.toReal_meanHittingTime_comm {G : SimpleGraph V} (hconn : G.Connected)
    (hwr : G.IsWalkRegular) (a b : V) :
    (G.randomWalkKernel.meanHittingTime a b).toReal =
      (G.randomWalkKernel.meanHittingTime b a).toReal := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [Subsingleton.elim a b]
  · obtain ⟨d, hreg⟩ := hwr.exists_isRegularOfDegree
    have hsub_eq := toReal_meanHittingTime_sub_symm hconn a b
    have hdiag : (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse b b -
        (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse a a = 0 := by
      rw [IsWalkRegular.laplacianMatrix_hermitianPseudoInverse_diag_eq hwr b a, sub_self]
    have hd_const : (fun x : V ↦ ((G.neighborSet x).ncard : ℝ)) = fun _ ↦ (d : ℝ) := by
      ext x
      rw [G.ncard_neighborSet, hreg x]
    have hJ : (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
        (fun _ : V ↦ (d : ℝ)) = 0 := by
      ext x
      have hmulJ := congrArg (fun M : Matrix V V ℝ ↦ M x a)
        (G.resistorNetwork 1).hermitianPseudoInverse_laplacianMatrix_mul_allOnes
      have hcol : (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
          (fun _ : V ↦ (d : ℝ)) =
          (d : ℝ) • ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
            fun _ : V ↦ (1 : ℝ)) := by
        rw [← Matrix.mulVec_smul]; congr 1; ext; simp
      rw [hcol, Pi.smul_apply, smul_eq_mul]
      have hrow : ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ
          fun _ : V ↦ (1 : ℝ)) x =
          ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse * allOnesMatrix V) x a := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix_apply]
      rw [hrow, hmulJ]
      simp
    rw [hd_const, hJ] at hsub_eq
    simp only [Pi.zero_apply, sub_zero, mul_zero, hdiag, zero_add] at hsub_eq
    linarith

/-- **Georgakopoulos's hitting-time symmetry (`ENNReal` form, `main.tex:346`):**
On a connected walk-regular finite simple graph `G`,
`G.randomWalkKernel.meanHittingTime a b = G.randomWalkKernel.meanHittingTime b a`. -/
theorem IsWalkRegular.meanHittingTime_comm {G : SimpleGraph V} (hconn : G.Connected)
    (hwr : G.IsWalkRegular) (a b : V) :
    G.randomWalkKernel.meanHittingTime a b = G.randomWalkKernel.meanHittingTime b a := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel :=
    isIrreducible_randomWalkKernel hconn
  have h1 : G.randomWalkKernel.meanHittingTime a b ≠ ⊤ :=
    G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible a b
  have h2 : G.randomWalkKernel.meanHittingTime b a ≠ ⊤ :=
    G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible b a
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
    IsWalkRegular.toReal_meanHittingTime_comm hconn hwr a b]

/-- **Chandra–Raghavan–Ruzzo–Smolensky commute-time identity (``, `main.tex:350`):**
On any connected finite simple graph `G` and any vertices `a, b : V`,
`E_a T_b + E_b T_a = 2 * |E| * R_{ab}`. -/
theorem commuteTime_eq_two_mul_card_edges_mul_effectiveResistance {G : SimpleGraph V}
    (hconn : G.Connected) (a b : V) :
    (G.randomWalkKernel.meanHittingTime a b).toReal +
        (G.randomWalkKernel.meanHittingTime b a).toReal =
      2 * (G.edgeSet.ncard : ℝ) * G.effectiveResistance 1 a b := by
  by_cases hab : a = b
  · subst hab
    simp [SimpleGraph.effectiveResistance_def,
      ElectricalNetwork.ResistorNetwork.effectiveResistance_self]
  · let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel :=
      isIrreducible_randomWalkKernel hconn
    have hfin1 : G.randomWalkKernel.meanHittingTime a b ≠ ⊤ :=
      G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible a b
    have hfin2 : G.randomWalkKernel.meanHittingTime b a ≠ ⊤ :=
      G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible b a
    have hcomm := G.commuteTime_randomWalkKernel_toReal hconn hab
    rw [Kernel.commuteTime_def, ENNReal.toReal_add hfin1 hfin2,
      G.effectiveResistance_unitConductance hab (hconn.preconnected a b)] at hcomm
    exact hcomm

/-- **Walk-regular hitting-time formula (``, `main.tex:356`):**
On a connected walk-regular finite simple graph `G` and any vertices `a, b : V`,
`E_a T_b = |E| * R_{ab}`. -/
theorem IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance
    {G : SimpleGraph V} (hconn : G.Connected) (hwr : G.IsWalkRegular) (a b : V) :
    (G.randomWalkKernel.meanHittingTime a b).toReal =
      (G.edgeSet.ncard : ℝ) * G.effectiveResistance 1 a b := by
  have hcomm := commuteTime_eq_two_mul_card_edges_mul_effectiveResistance hconn a b
  rw [IsWalkRegular.toReal_meanHittingTime_comm hconn hwr b a] at hcomm
  linarith

end HittingAndCommute

end WalkRegularSymmetry

end Papers.arxiv_2104_09706

end
