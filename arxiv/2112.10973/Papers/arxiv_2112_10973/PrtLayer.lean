module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.MinCostFlowBNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorems `thm:runtime-bnp` & `thm:prt-layer-analysis`: `Prt-Layer` Algorithm

Formalizes Theorems `thm:runtime-bnp` (`main.tex:769-775`) and `thm:prt-layer-analysis`
(`main.tex:890-914`) of *Minimizing Congestion for Balanced Dominators* (`arXiv:2112.10973`)
unconditionally under standard Lean axioms:

1. **Algorithm `prtLayer`**: sweeps distance layers `V_1, V_2, …, V_D` in order and invokes the
   convex min-cost flow `SBA` solver `solveSBA` on each layer.
2. **Validity (`prtLayer_isNeighborhoodPartition`)**: `prtLayer` always produces a valid
   neighborhood partitioning.
3. **Running time (`prtLayer_steps_le`)**: `prtLayer` executes in at most `8 * |L| * |V|^3`
   elementary steps (`O(|L| n^3)`).
4. **Exactness when `max_{v ∈ V} d(v, L) ≤ 1` (`prtLayer_optimal_of_dist_le_one`,
   `prtLayer_optimal_of_isDominatingSet`, `thm:runtime-bnp`, `thm:prt-layer-analysis`)**: whenever
   `L` is a `1`-dominating set (`maxDistToLandmarks G L ≤ 1`), `prtLayer` produces a globally
   optimal `IsOptimalBNP` solution.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

section PrtLayer

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Vertices in distance layer `d`: `V_d = {v ∈ V | d_G(v, L) = d}`. -/
noncomputable def distanceLayer (G : SimpleGraph V) (L : Finset V) (d : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ natDistToLandmarks G L v = d

/-- The `SBAInstance` solved by `Prt-Layer` on distance layer `d ≥ 1`, given the current partial
assignment `cur` on layers `< d` (`main.tex:883-914`). -/
noncomputable def layerSBAInstance (G : SimpleGraph V) (L : Finset V) (hL : IsLandmarkSet G L)
    (d : ℕ) (hd : 1 ≤ d) (cur : V → {u : V // u ∈ L}) :
    SBAInstance {v : V // natDistToLandmarks G L v = d} {u : V // u ∈ L} where
  initSize u :=
    (Finset.univ.filter fun w : V ↦ natDistToLandmarks G L w < d ∧ cur w = u).card
  allowed v := by
    classical
    exact Finset.univ.filter fun u : {x : V // x ∈ L} ↦
      ∃ w : V, neighborhoodKernelAdj G L w v.1 ∧ cur w = u
  allowed_nonempty v := by
    classical
    have hv_notL : v.1 ∉ L := by
      intro hvL
      have h0 : natDistToLandmarks G L v.1 = 0 := (natDistToLandmarks_eq_zero_iff hL).mpr hvL
      have hv := v.2
      omega
    obtain ⟨w, hkw⟩ := exists_neighborhoodKernelAdj_of_notMem hL hv_notL
    exact ⟨cur w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hkw, rfl⟩⟩

/-- Sweep layers `1, 2, …, k` in order, invoking `solveSBA` on each distance layer. -/
private noncomputable def prtLayerLoop (G : SimpleGraph V) (L : Finset V)
    (hL : IsLandmarkSet G L) : ℕ → (V → {u : V // u ∈ L}) → Costed (V → {u : V // u ∈ L})
  | 0, cur => Costed.pure cur
  | k + 1, cur =>
    (prtLayerLoop G L hL k cur).bind fun cur' ↦
      let inst := layerSBAInstance G L hL (k + 1) (Nat.succ_pos k) cur'
      (solveSBA inst).bind fun f ↦
        Costed.tick (Fintype.card V) fun v ↦
          if hv : natDistToLandmarks G L v = k + 1 then f ⟨v, hv⟩ else cur' v

/-- **Algorithm `Prt-Layer`** (`main.tex:883-914`): initializes every landmark to itself and
iteratively solves `SBA` on each distance layer `V_1, …, V_D` via `solveSBA`. -/
noncomputable def prtLayer (G : SimpleGraph V) (L : Finset V) (hL : IsLandmarkSet G L) :
    Costed (V → V) :=
  if hne : L.Nonempty then
    let l0 : {u : V // u ∈ L} := ⟨L.min' hne, Finset.min'_mem L hne⟩
    let cur0 : V → {u : V // u ∈ L} := fun v ↦ if hv : v ∈ L then ⟨v, hv⟩ else l0
    (Costed.tick (Fintype.card V) cur0).bind fun c0 ↦
      (prtLayerLoop G L hL (maxDistToLandmarks G L) c0).bind fun cFinal ↦
        Costed.pure fun v ↦ (cFinal v).1
  else
    Costed.pure id

/-! #### Superadditivity of Cubes and Distance Bound -/

private theorem sum_pow_three_le_pow_three_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 3 ≤ (∑ i ∈ s, f i) ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcube : (f a) ^ 3 + (∑ i ∈ s, f i) ^ 3 ≤ (f a + ∑ i ∈ s, f i) ^ 3 := by
      have : (f a + ∑ i ∈ s, f i) ^ 3 =
          (f a) ^ 3 + (∑ i ∈ s, f i) ^ 3 +
            3 * (f a) ^ 2 * (∑ i ∈ s, f i) + 3 * f a * (∑ i ∈ s, f i) ^ 2 := by ring
      omega
    exact (Nat.add_le_add_left ih _).trans hcube

private theorem natDistToLandmarks_lt_card {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (v : V) :
    natDistToLandmarks G L v < Fintype.card V := by
  obtain ⟨u, hu, hreach⟩ := isLandmarkSet_iff.mp hL v
  obtain ⟨p⟩ := hreach
  let q := p.bypass
  have hle : distToLandmarks G L v ≤ (q.length : ℕ∞) :=
    (distToLandmarks_le_edist hu).trans (SimpleGraph.edist_le q)
  have hlen_lt : q.length < Fintype.card V := by
    have hnd : q.support.Nodup := p.bypass_isPath.support_nodup
    have hcard : q.support.length ≤ Fintype.card V := by
      classical
      calc q.support.length = q.support.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
        _ = Fintype.card V := Finset.card_univ
    have hlen : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
    omega
  have hnat : natDistToLandmarks G L v ≤ q.length := by
    rw [← coe_natDistToLandmarks hL v] at hle
    exact Nat.cast_le.mp hle
  omega

private theorem maxDistToLandmarks_le_card {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) : maxDistToLandmarks G L ≤ Fintype.card V := by
  rw [maxDistToLandmarks_le_iff_isRDominatingSet hL (Fintype.card V)]
  rw [isRDominatingSet_iff]
  intro v
  have hne : L.Nonempty := by
    obtain ⟨u, hu, _⟩ := isLandmarkSet_iff.mp hL v
    exact ⟨u, hu⟩
  obtain ⟨u, hu, heq⟩ := exists_mem_distToLandmarks_eq hne v
  refine ⟨u, hu, ?_⟩
  rw [mem_closedBall, heq, ← coe_natDistToLandmarks hL v]
  exact Nat.cast_le.mpr (natDistToLandmarks_lt_card hL v).le

/-! #### Validity and Running-Time Analysis of `Prt-Layer` -/

private def LayerLoopInv (G : SimpleGraph V) (L : Finset V) (k : ℕ)
    (cur : V → {u : V // u ∈ L}) : Prop :=
  (∀ u ∈ L, (cur u).1 = u) ∧
  (∀ v, 0 < natDistToLandmarks G L v → natDistToLandmarks G L v ≤ k →
    ∃ w, neighborhoodKernelAdj G L w v ∧ cur w = cur v)

private theorem prtLayerLoop_inv {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (cur0 : V → {u : V // u ∈ L}) (hfix0 : ∀ u ∈ L, (cur0 u).1 = u) :
    ∀ k : ℕ, LayerLoopInv G L k (prtLayerLoop G L hL k cur0).val ∧
      (∀ v, natDistToLandmarks G L v = 0 ∨ k < natDistToLandmarks G L v →
        (prtLayerLoop G L hL k cur0).val v = cur0 v)
  | 0 => by
    refine ⟨⟨fun u hu ↦ hfix0 u hu, fun v hpos hle ↦ by omega⟩, fun _ _ ↦ rfl⟩
  | k + 1 => by
    classical
    obtain ⟨hinv_k, _⟩ := prtLayerLoop_inv hL cur0 hfix0 k
    set cur' := (prtLayerLoop G L hL k cur0).val
    set inst := layerSBAInstance G L hL (k + 1) (Nat.succ_pos k) cur'
    set f := (solveSBA inst).val
    have hf_valid : IsValidSBAAssign inst f := solveSBA_valid inst
    have hval_eq : ∀ v, (prtLayerLoop G L hL (k + 1) cur0).val v =
        if hv : natDistToLandmarks G L v = k + 1 then f ⟨v, hv⟩ else cur' v := by
      intro v; simp [prtLayerLoop, cur', inst, f]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu
      have hd0 : natDistToLandmarks G L u = 0 := (natDistToLandmarks_eq_zero_iff hL).mpr hu
      rw [hval_eq u, dite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact hinv_k.1 u hu
    · intro v hpos hle
      by_cases hvk : natDistToLandmarks G L v = k + 1
      · have hmem : f ⟨v, hvk⟩ ∈ inst.allowed ⟨v, hvk⟩ :=
          isValidSBAAssign_iff.mp hf_valid ⟨v, hvk⟩
        simp only [inst, layerSBAInstance, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨w, hkw, hcw⟩ := hmem
        have hdw : natDistToLandmarks G L w = k := by
          have := neighborhoodKernelAdj_natDist hL hkw; omega
        refine ⟨w, hkw, ?_⟩
        rw [hval_eq w, dite_eq_right_iff.mpr (fun h ↦ by omega),
          hval_eq v, dite_eq_left_of_eq_true (eq_true hvk), hcw]
      · obtain ⟨w, hkw, hcw⟩ := hinv_k.2 v hpos (by omega)
        have hdw : natDistToLandmarks G L w < k := by
          have := neighborhoodKernelAdj_natDist hL hkw; omega
        refine ⟨w, hkw, ?_⟩
        rw [hval_eq w, dite_eq_right_iff.mpr (fun h ↦ by omega),
          hval_eq v, dite_eq_right_iff.mpr (fun h ↦ absurd h hvk), hcw]
    · intro v hv
      rw [hval_eq v, dite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact (prtLayerLoop_inv hL cur0 hfix0 k).2 v (by omega)

/-- **Validity of `Prt-Layer`** (`main.tex:890-902`): `prtLayer` always produces a valid
neighborhood partitioning. -/
theorem prtLayer_isNeighborhoodPartition {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) :
    IsNeighborhoodPartition G L (prtLayer G L hL).val := by
  by_cases hne : L.Nonempty
  · let l0 : {u : V // u ∈ L} := ⟨L.min' hne, Finset.min'_mem L hne⟩
    let cur0 : V → {u : V // u ∈ L} := fun v ↦ if hv : v ∈ L then ⟨v, hv⟩ else l0
    have hfix0 : ∀ u ∈ L, (cur0 u).1 = u := fun u hu ↦ by simp [cur0, hu]
    have hinv := (prtLayerLoop_inv hL cur0 hfix0 (maxDistToLandmarks G L)).1
    have hval_eq : ∀ v, (prtLayer G L hL).val v =
        ((prtLayerLoop G L hL (maxDistToLandmarks G L) cur0).val v).1 := fun v ↦ by
      simp [prtLayer, hne, l0, cur0]
    rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
    refine ⟨fun v ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hval_eq v]; exact ((prtLayerLoop G L hL (maxDistToLandmarks G L) cur0).val v).2
    · rw [hval_eq u]; exact hinv.1 u hu
    · have hpos : 0 < natDistToLandmarks G L v := by
        by_contra h0
        exact hv ((natDistToLandmarks_eq_zero_iff hL).mp (by omega))
      obtain ⟨w, hkw, heq⟩ := hinv.2 v hpos (natDistToLandmarks_le_maxDist G L v)
      exact ⟨w, hkw, by rw [hval_eq w, hval_eq v, heq]⟩
  · have hemp : IsEmpty V := by
      refine ⟨fun v ↦ ?_⟩
      obtain ⟨u, hu, _⟩ := isLandmarkSet_iff.mp hL v
      exact hne ⟨u, hu⟩
    rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
    exact ⟨fun v ↦ hemp.elim v, fun u _ ↦ hemp.elim u, fun v _ ↦ hemp.elim v⟩

private theorem prtLayerLoop_steps_le {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (cur0 : V → {u : V // u ∈ L}) :
    ∀ k : ℕ, (prtLayerLoop G L hL k cur0).steps ≤
      ∑ d ∈ Finset.Icc 1 k, (5 * L.card * (distanceLayer G L d).card ^ 3 + Fintype.card V)
  | 0 => by simp [prtLayerLoop]
  | k + 1 => by
    classical
    have ih := prtLayerLoop_steps_le hL cur0 k
    have hstep_eq : (prtLayerLoop G L hL (k + 1) cur0).steps =
        (prtLayerLoop G L hL k cur0).steps +
          (solveSBA (layerSBAInstance G L hL (k + 1) (Nat.succ_pos k)
            (prtLayerLoop G L hL k cur0).val)).steps + Fintype.card V := by
      simp [prtLayerLoop, add_assoc]
    have hsba := solveSBA_steps_le (layerSBAInstance G L hL (k + 1) (Nat.succ_pos k)
      (prtLayerLoop G L hL k cur0).val)
    have hcardL : Fintype.card {u : V // u ∈ L} = L.card := Fintype.card_coe L
    have hcardU : Fintype.card {v : V // natDistToLandmarks G L v = k + 1} =
        (distanceLayer G L (k + 1)).card := by
      unfold distanceLayer
      simpa using Fintype.card_subtype (fun v : V ↦ natDistToLandmarks G L v = k + 1)
    rw [hcardL, hcardU] at hsba
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hstep_eq, hIcc, Finset.sum_insert hnot]
    omega

/-- **Running time of `Prt-Layer`** (`main.tex:770`, `891`, `906-914`): `prtLayer` executes in at
most `7 * |L| * |V|^3` elementary steps (`O(|L| n^3)`). -/
theorem prtLayer_steps_le {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L) :
    (prtLayer G L hL).steps ≤ 7 * L.card * (Fintype.card V) ^ 3 := by
  classical
  by_cases hne : L.Nonempty
  · have hLpos : 1 ≤ L.card := Finset.card_pos.mpr hne
    have hVpos : 1 ≤ Fintype.card V := by
      obtain ⟨u, _⟩ := hne
      exact Fintype.card_pos_iff.mpr ⟨u⟩
    let l0 : {u : V // u ∈ L} := ⟨L.min' hne, Finset.min'_mem L hne⟩
    let cur0 : V → {u : V // u ∈ L} := fun v ↦ if hv : v ∈ L then ⟨v, hv⟩ else l0
    have hsteps : (prtLayer G L hL).steps =
        Fintype.card V + (prtLayerLoop G L hL (maxDistToLandmarks G L) cur0).steps := by
      simp [prtLayer, hne, l0, cur0]
    rw [hsteps]
    have hloop := prtLayerLoop_steps_le hL cur0 (maxDistToLandmarks G L)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloop
    have hsum_card : ∑ d ∈ Finset.Icc 1 (maxDistToLandmarks G L),
        (distanceLayer G L d).card ≤ Fintype.card V := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (maxDistToLandmarks G L) : Set ℕ)
          (distanceLayer G L) := by
        intro d₁ _ d₂ _ hne_d
        change Disjoint (distanceLayer G L d₁) (distanceLayer G L d₂)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [distanceLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        exact hne_d (hv1.symm.trans hv2)
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hcubes : ∑ d ∈ Finset.Icc 1 (maxDistToLandmarks G L),
        (distanceLayer G L d).card ^ 3 ≤ (Fintype.card V) ^ 3 :=
      (sum_pow_three_le_pow_three_sum _ _).trans (Nat.pow_le_pow_left hsum_card 3)
    have hterm1 : 5 * L.card *
        (∑ d ∈ Finset.Icc 1 (maxDistToLandmarks G L), (distanceLayer G L d).card ^ 3) ≤
        5 * L.card * (Fintype.card V) ^ 3 := Nat.mul_le_mul_left _ hcubes
    have hD_le : maxDistToLandmarks G L ≤ Fintype.card V := maxDistToLandmarks_le_card hL
    have hterm2 : ∑ _d ∈ Finset.Icc 1 (maxDistToLandmarks G L), Fintype.card V ≤
        L.card * (Fintype.card V) ^ 3 := by
      rw [Finset.sum_const, Nat.card_Icc]
      simp only [smul_eq_mul]
      have h1 : maxDistToLandmarks G L + 1 - 1 ≤ Fintype.card V := by omega
      have h2 : (maxDistToLandmarks G L + 1 - 1) * Fintype.card V ≤ (Fintype.card V) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ h1
      have h3 : (Fintype.card V) ^ 2 ≤ (Fintype.card V) ^ 3 := by
        calc (Fintype.card V) ^ 2 = (Fintype.card V) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Fintype.card V) ^ 2 * Fintype.card V := Nat.mul_le_mul_left _ hVpos
          _ = (Fintype.card V) ^ 3 := by ring
      have h4 : (Fintype.card V) ^ 3 ≤ L.card * (Fintype.card V) ^ 3 := by
        simpa using Nat.mul_le_mul_right ((Fintype.card V) ^ 3) hLpos
      exact h2.trans (h3.trans h4)
    have hterm0 : Fintype.card V ≤ L.card * (Fintype.card V) ^ 3 := by
      have h1 : Fintype.card V ≤ (Fintype.card V) ^ 3 := by
        have hV2 : 1 ≤ (Fintype.card V) ^ 2 := by nlinarith
        calc Fintype.card V = Fintype.card V * 1 := (mul_one _).symm
          _ ≤ Fintype.card V * (Fintype.card V) ^ 2 := Nat.mul_le_mul_left _ hV2
          _ = (Fintype.card V) ^ 3 := by ring
      have h2 : (Fintype.card V) ^ 3 ≤ L.card * (Fintype.card V) ^ 3 := by
        simpa using Nat.mul_le_mul_right ((Fintype.card V) ^ 3) hLpos
      exact h1.trans h2
    linarith
  · simp [prtLayer, hne]

/-! #### Exactness When `max_{v ∈ V} d(v, L) ≤ 1` (`thm:runtime-bnp` & `thm:prt-layer-analysis`) -/

/-- **Exactness of `Prt-Layer` when `maxDistToLandmarks G L ≤ 1`** (`thm:runtime-bnp`,
`main.tex:769-775`; `thm:prt-layer-analysis`, `main.tex:890-905`): whenever every vertex lies at
distance at most `1` from `L`, `prtLayer` returns a globally optimal balanced neighborhood
partitioning. -/
theorem prtLayer_optimal_of_dist_le_one {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (hmax : maxDistToLandmarks G L ≤ 1) :
    IsOptimalBNP G L (prtLayer G L hL).val := by
  classical
  have hvalid : IsNeighborhoodPartition G L (prtLayer G L hL).val :=
    prtLayer_isNeighborhoodPartition hL
  by_cases hne : L.Nonempty
  · rw [isOptimalBNP_iff_min_pieceSquareSum hne]
    refine ⟨hvalid, fun assign' hvalid' ↦ ?_⟩
    by_cases hD0 : maxDistToLandmarks G L = 0
    · -- Every vertex is a landmark, so `assign' = id = (prtLayer G L hL).val`.
      have hEq : (prtLayer G L hL).val = assign' := by
        funext v
        have hv0 : natDistToLandmarks G L v = 0 := by
          have := natDistToLandmarks_le_maxDist G L v; omega
        have hvL : v ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp hv0
        rw [hvalid.assign_self hvL, hvalid'.assign_self hvL]
      rw [hEq]
    · have hD1 : maxDistToLandmarks G L = 1 := by omega
      let l0 : {u : V // u ∈ L} := ⟨L.min' hne, Finset.min'_mem L hne⟩
      let cur0 : V → {u : V // u ∈ L} := fun v ↦ if hv : v ∈ L then ⟨v, hv⟩ else l0
      let inst := layerSBAInstance G L hL 1 le_rfl cur0
      have hprt_eq : ∀ v, (prtLayer G L hL).val v =
          if hv : natDistToLandmarks G L v = 1 then ((solveSBA inst).val ⟨v, hv⟩).1
          else (cur0 v).1 := by
        intro v
        simp only [prtLayer, hne, ↓reduceDIte, hD1, prtLayerLoop, Costed.val_bind, Costed.val_tick,
          Costed.val_pure, l0, cur0, inst]
        split_ifs <;> rfl
      -- For any valid assignment `a`, its restriction to layer `1` has exact SBA square sum.
      have hinit_one : ∀ u : {x : V // x ∈ L}, inst.initSize u = 1 := by
        intro u
        have hEq : (Finset.univ.filter fun w : V ↦
            natDistToLandmarks G L w < 1 ∧ cur0 w = u) = {u.1} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hwlt, hcw⟩
            have hwL : w ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp (by omega)
            simp only [cur0, hwL, ↓reduceDIte] at hcw
            exact congrArg Subtype.val hcw
          · rintro rfl
            exact ⟨by rw [(natDistToLandmarks_eq_zero_iff hL).mpr u.2]; omega,
              by simp [cur0, u.2]⟩
        simp only [inst, layerSBAInstance]
        rw [hEq, Finset.card_singleton]
      have hsum_eq : ∀ (a : V → V), IsNeighborhoodPartition G L a →
          ∀ g : {v : V // natDistToLandmarks G L v = 1} → {u : V // u ∈ L},
            (∀ x, (g x).1 = a x.1) →
            pieceSquareSum L a = sbaSquareSum inst g := by
        intro a ha g hg
        rw [pieceSquareSum_eq_sum, sbaSquareSum_eq_sum]
        rw [← Finset.sum_coe_sort L (fun u ↦ (piece a u).card ^ 2)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sbaBinLoad_eq_add, hinit_one u]
        congr 1
        have hpiece : piece a u.1 = insert u.1
            ((Finset.univ.filter fun x : {v : V // natDistToLandmarks G L v = 1} ↦
              g x = u).image Subtype.val) := by
          ext v
          simp only [mem_piece, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Subtype.exists]
          constructor
          · intro hav
            by_cases hvL : v ∈ L
            · have : v = u.1 := (ha.assign_self hvL).symm.trans hav
              exact Or.inl this
            · have hv1 : natDistToLandmarks G L v = 1 := by
                have hle := natDistToLandmarks_le_maxDist G L v
                have hne0 : natDistToLandmarks G L v ≠ 0 := fun h0 ↦
                  hvL ((natDistToLandmarks_eq_zero_iff hL).mp h0)
                omega
              refine Or.inr ⟨v, hv1, ?_, rfl⟩
              exact Subtype.ext ((hg ⟨v, hv1⟩).trans hav)
          · rintro (rfl | ⟨v, hv1, hgv, rfl⟩)
            · exact ha.assign_self u.2
            · rw [← hg ⟨v, hv1⟩, hgv]
        have hu_not : u.1 ∉ (Finset.univ.filter fun x : {v : V // natDistToLandmarks G L v = 1} ↦
            g x = u).image Subtype.val := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists, not_exists, not_and]
          intro v hv1 _ hvu
          have hu0 : natDistToLandmarks G L u.1 = 0 :=
            (natDistToLandmarks_eq_zero_iff hL).mpr u.2
          rw [hvu] at hv1; omega
        rw [hpiece, Finset.card_insert_of_notMem hu_not,
          Finset.card_image_of_injective _ Subtype.val_injective, sbaBinCount_eq_card]
        omega
      let g' : {v : V // natDistToLandmarks G L v = 1} → {u : V // u ∈ L} :=
        fun x ↦ ⟨assign' x.1, hvalid'.assign_mem x.1⟩
      have hg'_valid : IsValidSBAAssign inst g' := by
        rw [isValidSBAAssign_iff]
        intro x
        have hx_notL : x.1 ∉ L := fun hxL ↦ by
          have := (natDistToLandmarks_eq_zero_iff hL).mpr hxL
          have := x.2; omega
        obtain ⟨w, hkw, hwa⟩ :=
          ((isNeighborhoodPartition_iff_kernelInNeighbor hL).mp hvalid').2.2 x.1 hx_notL
        have hw0 : natDistToLandmarks G L w = 0 := by
          have := neighborhoodKernelAdj_natDist hL hkw; have := x.2; omega
        have hwL : w ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp hw0
        have hwa_self : assign' w = w := hvalid'.assign_self hwL
        have hcw : cur0 w = g' x := by
          apply Subtype.ext
          simp only [cur0, hwL, ↓reduceDIte, g', ← hwa, hwa_self]
        simp only [inst, layerSBAInstance, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hkw, hcw⟩
      have hsq_prt : pieceSquareSum L (prtLayer G L hL).val =
          sbaSquareSum inst (solveSBA inst).val :=
        hsum_eq (prtLayer G L hL).val hvalid (solveSBA inst).val fun x ↦ by
          rw [hprt_eq x.1, dite_eq_left_of_eq_true (eq_true x.2)]
      have hsq_a' : pieceSquareSum L assign' = sbaSquareSum inst g' :=
        hsum_eq assign' hvalid' g' (fun _ ↦ rfl)
      rw [hsq_prt, hsq_a']
      have hopt := (@isOptimalSBA_iff _ _ _ _ LinearOrder.toDecidableEq inst _).mp
        (solveSBA_optimal inst)
      convert hopt.2 g' hg'_valid using 1 <;> congr! 1
  · rw [isOptimalBNP_iff]
    refine ⟨hvalid, fun assign' _ ↦ ?_⟩
    have hemp : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [pieceVariance_eq_div, hemp]

/-- **Theorem `thm:prt-layer-analysis` (exactness for `1`-dominating sets)** (`main.tex:890-893`):
whenever `L` is a `1`-dominating set of `G`, `L` is a landmark set and `prtLayer` produces a
globally optimal balanced neighborhood partitioning in at most `7 * |L| * |V|^3` steps. -/
theorem prtLayer_analysis_of_isDominatingSet {G : SimpleGraph V} {L : Finset V}
    (hdom : IsRDominatingSet G 1 L) :
    ∃ hL : IsLandmarkSet G L,
      IsOptimalBNP G L (prtLayer G L hL).val ∧
        (prtLayer G L hL).steps ≤ 7 * L.card * (Fintype.card V) ^ 3 := by
  have hL : IsLandmarkSet G L := isLandmarkSet_iff.mpr fun v ↦ by
    rcases SimpleGraph.isDominatingSet_iff.mp
        (isRDominatingSet_one_iff_isDominatingSet.mp hdom) v with hv | ⟨u, hu, hadj⟩
    · exact ⟨v, hv, SimpleGraph.Reachable.refl v⟩
    · exact ⟨u, hu, hadj.reachable⟩
  have hmax : maxDistToLandmarks G L ≤ 1 :=
    (maxDistToLandmarks_le_iff_isRDominatingSet hL 1).mpr hdom
  exact ⟨hL, prtLayer_optimal_of_dist_le_one hL hmax, prtLayer_steps_le hL⟩

/-- **Theorem `thm:runtime-bnp`** (`main.tex:769-771`): when `max_{v ∈ V} d(v, L) ≤ 1`,
`BNP` is solved optimally in `O(|L| n^3)` elementary steps (explicitly `≤ 7 * |L| * |V|^3`). -/
theorem bnp_polytime_of_dist_le_one {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (hmax : maxDistToLandmarks G L ≤ 1) :
    IsOptimalBNP G L (prtLayer G L hL).val ∧
      (prtLayer G L hL).steps ≤ 7 * L.card * (Fintype.card V) ^ 3 :=
  ⟨prtLayer_optimal_of_dist_le_one hL hmax, prtLayer_steps_le hL⟩

end PrtLayer

end Papers.arxiv_2112_10973
