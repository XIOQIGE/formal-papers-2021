module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanDP
public import Papers.arxiv_2107_10454.Reduction
public import Papers.arxiv_2107_10454.TreePTAS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Plane Segmented-TSP Solver & Unconditional $L_p$-TSP PTAS (`main.tex:501-510`)

This module proves `Lemma \ref{segTSP}` and `Corollary \ref{thm:PTAS}` of Farhadi–Toriello–Tetali
(`arXiv:2107.10454`) on finite subsets of the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):

* **Cluster & full Segmented-TSP solvers**: `euclideanClusterSolver` (combining
  `arora_structure_theorem` with `euclidDPValid_sound`/`euclidDPValid_complete`) lifted via
  `segmentedTSPSolver_of_clusterSolver` to the unconditional `(1 + ε)`-approximate
  `euclideanSegmentedTSPSolver` for arbitrary deadline aspect ratios.
* **Headline PTAS (`corollary_PTAS_euclideanPlane`)**: unconditional `(1 + ε)`-approximation for
  $L_p$-TSP on every finite planar point set `P : Finset (EuclideanSpace ℝ (Fin 2))`, every origin
  `s : ↥P`, every `1 ≤ p ≤ ∞`, and every `ε > 0`.
* **Non-vacuity witnesses**: concrete 4-point planar and 4-vertex weighted-tree instantiations.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Parameterized Euclidean Cluster DP Completeness, Soundness & Solver -/

section EuclideanClusterPTAS

private def euclidInBox {V : Type*} (ι : V → EuclideanSpace ℝ (Fin 2)) (s : V) (Tmax : ℝ)
    (v : V) : Prop :=
  |ptX (ι v) - ptX (ι s)| ≤ Tmax ∧ |ptY (ι v) - ptY (ι s)| ≤ Tmax

private noncomputable def euclidCellPts {V : Type*} [Fintype V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (s : V) (Tmax g : ℝ) {D : ℕ}
    (a b : Fin (2 ^ (D - 1))) (lx ly : Fin (2 ^ D)) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    euclidInBox ι s Tmax v ∧
    gxCoord g (ptX (ι s) - Tmax) (ι v) + a.val = lx.val ∧
    gyCoord g (ptY (ι s) - Tmax) (ι v) + b.val = ly.val

private def EuclidRootSpec {V : Type*} [Fintype V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (s : V) {k : ℕ}
    (inst : SegmentedTSPInstance V s k) (ε₀ Tmax g Δ : ℝ) (D R m B : ℕ)
    (ep : Fin k → V) (a b : Fin (2 ^ (D - 1)))
    (st : EuclidDPState k m (12 * R + 49) (Fintype.card V) B) : Prop :=
  (∀ q, euclidInBox ι s Tmax (ep q)) ∧
  (∀ q, tagListOf (st.tags q) = [(.segStart, .segEnd)]) ∧
  (∀ q, inst.counts q ≤ ∑ j ∈ Finset.univ.filter (· ≤ q), (st.firstCnt j).val) ∧
  (∀ q, ∑ j ∈ Finset.univ.filter (· ≤ q), ((st.budget j).val : ℝ) * (g * Δ) ≤
    (1 + 5 * ε₀ / 16) * inst.deadlines q) ∧
  euclidDPValid D k m (12 * R + 49) (Fintype.card V) B
    (fun q ↦ mkPt ((gxCoord g (ptX (ι s) - Tmax) (ι (euclidSegPrev s ep q)) + a.val : ℕ) : ℝ)
                  ((gyCoord g (ptY (ι s) - Tmax) (ι (euclidSegPrev s ep q)) + b.val : ℕ) : ℝ))
    (fun q ↦ mkPt ((gxCoord g (ptX (ι s) - Tmax) (ι (ep q)) + a.val : ℕ) : ℝ)
                  ((gyCoord g (ptY (ι s) - Tmax) (ι (ep q)) + b.val : ℕ) : ℝ))
    Δ (fun lx ly ↦ (euclidCellPts ι s Tmax g a b lx ly).card) D 0 0 st

private theorem euclidCellPts_disj {V : Type*} [Fintype V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (s : V) (Tmax g : ℝ) {D : ℕ}
    (a b : Fin (2 ^ (D - 1))) (p₁ p₂ : Fin (2 ^ D) × Fin (2 ^ D)) (hne : p₁ ≠ p₂) :
    Disjoint (euclidCellPts ι s Tmax g a b p₁.1 p₁.2) (euclidCellPts ι s Tmax g a b p₂.1 p₂.2) := by
  classical
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [euclidCellPts, Finset.mem_filter] at h1 h2
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private theorem euclidCellPts_sum_le {V : Type*} [Fintype V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (s : V) (Tmax g : ℝ) {D : ℕ}
    (a b : Fin (2 ^ (D - 1))) :
    ∑ p : Fin (2 ^ D) × Fin (2 ^ D), (euclidCellPts ι s Tmax g a b p.1 p.2).card ≤
      Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ euclidCellPts_disj ι s Tmax g a b p₁ p₂ hne)]
  exact Finset.card_le_univ _

/-- Parameterized completeness of `EuclidRootSpec`: abstracting `D, R, m, B` as parameters
avoids kernel `whnf` expansion of `Nat.clog` / `Nat.ceil`. -/
private theorem euclideanCluster_complete {V : Type*} [Fintype V] [MetricSpace V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (hiso : ∀ u v : V, dist (ι u) (ι v) = dist u v)
    (s : V) {k : ℕ} (hk_pos : 0 < k) (inst : SegmentedTSPInstance V s k)
    {ε₀ Tmin Tmax g Δ : ℝ} {D R m B : ℕ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2)
    (hTmin_pos : 0 < Tmin) (hTmin_le : ∀ r : Fin k, Tmin ≤ inst.deadlines r)
    (hTmax_ge : ∀ r : Fin k, inst.deadlines r ≤ Tmax)
    (hg_pos : 0 < g) (hg_eq : 4 * (Fintype.card V : ℝ) * g = ε₀ * Tmin / (16 * (k : ℝ)))
    (hD1 : 1 ≤ D)
    (hgx_lt : ∀ v : V, euclidInBox ι s Tmax v → gxCoord g (ptX (ι s) - Tmax) (ι v) < 2 ^ (D - 1))
    (hgy_lt : ∀ v : V, euclidInBox ι s Tmax v → gyCoord g (ptY (ι s) - Tmax) (ι v) < 2 ^ (D - 1))
    (hR2 : 2 ≤ R) (hm1 : 1 ≤ m)
    (harora_fac : 2 * (k : ℝ) * (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) ≤ ε₀ / 8)
    (hΔ_pos : 0 < Δ) (hgΔ_eq : g * (((4 ^ D : ℕ) : ℝ) * Δ) = ε₀ * Tmin / (16 * (k : ℝ)))
    (hB_ge : 2 * Tmax / (g * Δ) ≤ (B : ℝ))
    (hfeas : inst.IsFeasible) :
    ∃ ep a b st, EuclidRootSpec ι s inst ε₀ Tmax g Δ D R m B ep a b st := by
  classical
  obtain ⟨σ, hσ⟩ := hfeas
  set n := Fintype.card V
  set x₀ := ptX (ι s) - Tmax
  set y₀ := ptY (ι s) - Tmax
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hTmax_pos : 0 < Tmax :=
    lt_of_lt_of_le hTmin_pos ((hTmin_le ⟨0, hk_pos⟩).trans (hTmax_ge ⟨0, hk_pos⟩))
  have h2pow : 2 ^ (D - 1) + 2 ^ (D - 1) = 2 ^ D := by
    have : 2 ^ D = 2 * 2 ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD1]
    omega
  have hgΔ_pos : 0 < g * Δ := mul_pos hg_pos hΔ_pos
  have hR_cap1 : 1 ≤ 12 * R + 49 := by omega
  have hinBox_of_dist : ∀ v : V, dist s v ≤ Tmax → euclidInBox ι s Tmax v := fun v hv ↦ by
    have hdist : dist (ι s) (ι v) ≤ Tmax := by rwa [hiso]
    exact ⟨by rw [abs_sub_comm]; exact (abs_sub_ptX_le_dist (ι s) (ι v)).trans hdist,
      by rw [abs_sub_comm]; exact (abs_sub_ptY_le_dist (ι s) (ι v)).trans hdist⟩
  let cnt (q : Fin k) : ℕ := max 1 (inst.counts q)
  have hcnt_pos : ∀ q, 0 < cnt q := fun q ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcnt_le_n : ∀ q, cnt q ≤ n := fun q ↦ max_le hn_pos (inst.counts_le q)
  have hcnt_mono : Monotone cnt := fun a b hab ↦ max_le_max_left 1 (inst.counts_mono hab)
  let endIdx (q : Fin k) : ℕ := cnt q - 1
  let startIdx (q : Fin k) : ℕ := if h : q.val = 0 then 0 else endIdx ⟨q.val - 1, by omega⟩
  have hse_le : ∀ q, startIdx q ≤ endIdx q := fun q ↦ by
    dsimp only [startIdx, endIdx]
    split_ifs with h
    · exact Nat.zero_le _
    · have hle : (⟨q.val - 1, by omega⟩ : Fin k) ≤ q := Fin.le_def.mpr (by dsimp; omega)
      have := hcnt_mono hle
      omega
  have hend_lt : ∀ q, endIdx q < n := fun q ↦ by
    have := hcnt_pos q; have := hcnt_le_n q; dsimp [endIdx]; omega
  have hstep_le : ∀ q : Fin k, stepTime σ ⟨endIdx q, hend_lt q⟩ ≤ inst.deadlines q := fun q ↦ by
    by_cases h0 : inst.counts q = 0
    · have he0 : (⟨endIdx q, hend_lt q⟩ : Fin n) = ⟨0, hn_pos⟩ :=
        Fin.ext (by simp [endIdx, cnt, h0])
      rw [he0, stepTime_zero]; exact inst.deadlines_nonneg q
    · have hpos_q : 0 < inst.counts q := Nat.pos_of_ne_zero h0
      have heq : endIdx q = inst.counts q - 1 := by simp [endIdx, cnt, Nat.max_eq_right hpos_q]
      have hsat := hσ q hpos_q
      rw [one_mul] at hsat
      simpa only [heq] using hsat
  let ep (q : Fin k) : V := σ.order ⟨endIdx q, hend_lt q⟩
  have hep_box : ∀ q, euclidInBox ι s Tmax (ep q) := fun q ↦ hinBox_of_dist (ep q) <| by
    calc dist s (ep q) ≤ visitTime σ (ep q) := dist_start_le_visitTime σ _
      _ = stepTime σ ⟨endIdx q, hend_lt q⟩ := visitTime_order σ _
      _ ≤ inst.deadlines q := hstep_le q
      _ ≤ Tmax := hTmax_ge q
  let segVerts (q : Fin k) : List V :=
    (List.range (endIdx q - startIdx q + 1)).map fun i ↦
      σ.order ⟨min (startIdx q + i) (n - 1), by omega⟩
  have hseg_ne : ∀ q, segVerts q ≠ [] := fun q ↦ by simp [segVerts]
  have hseg_len_le : ∀ q, (segVerts q).length ≤ n := fun q ↦ by
    dsimp only [segVerts]; rw [List.length_map, List.length_range]
    have := hend_lt q; omega
  have hseg_hd : ∀ q, (segVerts q).head (hseg_ne q) = euclidSegPrev s ep q := fun q ↦ by
    rw [List.head_eq_getElem]
    dsimp only [segVerts]
    simp only [List.getElem_map, List.getElem_range, add_zero]
    have hst_lt : startIdx q ≤ n - 1 := by have := hse_le q; have := hend_lt q; omega
    have hidx : (⟨min (startIdx q) (n - 1), by omega⟩ : Fin n) = ⟨startIdx q, by omega⟩ :=
      Fin.ext (Nat.min_eq_left hst_lt)
    rw [hidx, euclidSegPrev_eq_ite]
    unfold startIdx
    split_ifs with h0
    · exact σ.start_eq
    · rfl
  have hseg_gl : ∀ q, (segVerts q).getLast (hseg_ne q) = ep q := fun q ↦ by
    rw [List.getLast_eq_getElem]
    dsimp only [segVerts]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_range]
    have h1 : startIdx q + (endIdx q - startIdx q) = endIdx q := Nat.add_sub_of_le (hse_le q)
    have h2 : endIdx q ≤ n - 1 := by have := hend_lt q; omega
    exact congrArg σ.order (Fin.ext (by dsimp only; rw [h1, Nat.min_eq_left h2]))
  have hseg_box : ∀ q, ∀ v ∈ segVerts q, euclidInBox ι s Tmax v := fun q v hv ↦ by
    dsimp only [segVerts] at hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at hi
    have hle : min (startIdx q + i) (n - 1) ≤ endIdx q := by
      have := hse_le q; have := hend_lt q; omega
    refine hinBox_of_dist _ ?_
    calc dist s _ ≤ stepTime σ ⟨min (startIdx q + i) (n - 1), by omega⟩ :=
          dist_start_le_stepTime σ _
      _ ≤ stepTime σ ⟨endIdx q, hend_lt q⟩ := stepTime_mono σ (Fin.le_def.mpr hle)
      _ ≤ inst.deadlines q := hstep_le q
      _ ≤ Tmax := hTmax_ge q
  have hseg_wlen : ∀ q, walkLen (segVerts q) =
      stepTime σ ⟨endIdx q, hend_lt q⟩ -
        stepTime σ ⟨startIdx q, by have := hse_le q; have := hend_lt q; omega⟩ := fun q ↦ by
    have hgen : ∀ (a d : ℕ) (hbd : a + d < n),
        walkLen ((List.range (d + 1)).map fun i ↦ σ.order ⟨min (a + i) (n - 1), by omega⟩) =
          stepTime σ ⟨a + d, hbd⟩ - stepTime σ ⟨a, by omega⟩ := by
      intro a d; induction d with
      | zero => intro hbd; simp [walkLen_singleton]
      | succ d' ih =>
        intro hbd
        rw [List.range_succ, List.map_append, List.map_singleton]
        have hidx1 : (⟨min (a + d') (n - 1), by omega⟩ : Fin n) = ⟨a + d', by omega⟩ :=
          Fin.ext (Nat.min_eq_left (by omega))
        have hidx2 : (⟨min (a + (d' + 1)) (n - 1), by omega⟩ : Fin n) = ⟨a + (d' + 1), hbd⟩ :=
          Fin.ext (Nat.min_eq_left (by omega))
        have hlast_eq : (List.range (d' + 1)).map
            (fun i ↦ σ.order ⟨min (a + i) (n - 1), by omega⟩) =
            ((List.range d').map fun i ↦ σ.order ⟨min (a + i) (n - 1), by omega⟩) ++
              [σ.order ⟨a + d', by omega⟩] := by
          rw [List.range_succ, List.map_append, List.map_singleton, hidx1]
        have hwalk_app : walkLen (((List.range (d' + 1)).map
            fun i ↦ σ.order ⟨min (a + i) (n - 1), by omega⟩) ++
            [σ.order ⟨min (a + (d' + 1)) (n - 1), by omega⟩]) =
            walkLen ((List.range (d' + 1)).map
              fun i ↦ σ.order ⟨min (a + i) (n - 1), by omega⟩) +
            dist (σ.order ⟨a + d', by omega⟩) (σ.order ⟨a + (d' + 1), hbd⟩) := by
          conv_lhs => rw [hlast_eq, List.append_assoc, List.singleton_append]
          rw [walkLen_append_cons, ← hlast_eq, hidx2, walkLen_cons_cons, walkLen_singleton,
            add_zero]
        rw [hwalk_app, ih (by omega)]
        have hsucc := stepTime_succ σ (i := a + d') (by omega)
        have hfeq : (⟨a + d' + 1, by omega⟩ : Fin n) = ⟨a + (d' + 1), hbd⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq] at hsucc
        linarith
    have hbd_q : startIdx q + (endIdx q - startIdx q) < n := by
      have := hse_le q; have := hend_lt q; omega
    have h1 := hgen (startIdx q) (endIdx q - startIdx q) hbd_q
    have heq : (⟨startIdx q + (endIdx q - startIdx q), hbd_q⟩ : Fin n) =
        ⟨endIdx q, hend_lt q⟩ := Fin.ext (Nat.add_sub_of_le (hse_le q))
    simpa only [segVerts, heq] using h1
  have htele : ∀ q : Fin k,
      ∑ j ∈ Finset.univ.filter (· ≤ q), walkLen (segVerts j) =
        stepTime σ ⟨endIdx q, hend_lt q⟩ := by
    have hind : ∀ (r : ℕ) (hr : r < k),
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val ≤ r), walkLen (segVerts j) =
          stepTime σ ⟨endIdx ⟨r, hr⟩, hend_lt ⟨r, hr⟩⟩ := by
      intro r; induction r with
      | zero =>
        intro hr
        have hf : (Finset.univ.filter fun j : Fin k ↦ j.val ≤ 0) = {⟨0, hr⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hf, Finset.sum_singleton, hseg_wlen ⟨0, hr⟩]
        have h0 : (⟨startIdx ⟨0, hr⟩, by have := hse_le ⟨0, hr⟩; have := hend_lt ⟨0, hr⟩; omega⟩ :
            Fin n) = ⟨0, hn_pos⟩ := Fin.ext (by simp [startIdx])
        rw [h0, stepTime_zero, sub_zero]
      | succ r ih =>
        intro hr
        have hf : (Finset.univ.filter fun j : Fin k ↦ j.val ≤ r + 1) =
            insert ⟨r + 1, hr⟩ (Finset.univ.filter fun j : Fin k ↦ j.val ≤ r) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨r + 1, hr⟩ : Fin k) ∉ Finset.univ.filter fun j : Fin k ↦ j.val ≤ r := by
          simp
        rw [hf, Finset.sum_insert hnot, ih (by omega), hseg_wlen ⟨r + 1, hr⟩]
        have hst_eq : (⟨startIdx ⟨r + 1, hr⟩, by
            have := hse_le ⟨r + 1, hr⟩; have := hend_lt ⟨r + 1, hr⟩; omega⟩ : Fin n) =
            ⟨endIdx ⟨r, by omega⟩, hend_lt ⟨r, by omega⟩⟩ := Fin.ext (by simp [startIdx])
        rw [hst_eq]; ring
    intro q; exact hind q.val q.isLt
  let gridWalks (q : Fin k) : List (ℕ × ℕ) :=
    (segVerts q).map fun v ↦ (gxCoord g x₀ (ι v), gyCoord g y₀ (ι v))
  have hgw_ne : ∀ q, gridWalks q ≠ [] := fun q ↦ by simp [gridWalks, hseg_ne q]
  have hgw_bds : ∀ q, ∀ p ∈ gridWalks q, p.1 < 2 ^ (D - 1) ∧ p.2 < 2 ^ (D - 1) := by
    intro q p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨hgx_lt v (hseg_box q v hv), hgy_lt v (hseg_box q v hv)⟩
  obtain ⟨a, b, decomp, hdec⟩ := arora_structure_theorem hD1 hR2 hm1 gridWalks hgw_ne hgw_bds
  have hgw_len_le : ∀ q : Fin k,
      g * walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)) ≤
        walkLen (segVerts q) + ε₀ * Tmin / (16 * (k : ℝ)) := by
    intro q
    have haff_eq : ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)).map
        (affineMap g x₀ y₀ 0 0) =
        (segVerts q).map fun v ↦ affineMap g x₀ y₀ 0 0
          (mkPt ((gxCoord g x₀ (ι v) + 0 : ℕ) : ℝ) ((gyCoord g y₀ (ι v) + 0 : ℕ) : ℝ)) := by
      dsimp only [gridWalks]; rw [List.map_map, List.map_map]; rfl
    have h1 : g * walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)) =
        walkLen ((segVerts q).map fun v ↦ affineMap g x₀ y₀ 0 0
          (mkPt ((gxCoord g x₀ (ι v) + 0 : ℕ) : ℝ) ((gyCoord g y₀ (ι v) + 0 : ℕ) : ℝ))) := by
      rw [← walkLen_map_affineMap hg_pos.le x₀ y₀ 0 0, haff_eq]
    have hsnap_v : ∀ v ∈ segVerts q,
        dist (affineMap g x₀ y₀ 0 0 (mkPt ((gxCoord g x₀ (ι v) + 0 : ℕ) : ℝ)
          ((gyCoord g y₀ (ι v) + 0 : ℕ) : ℝ))) (ι v) ≤ 2 * g := fun v hv ↦ by
      rw [dist_comm]
      exact dist_snap_grid_le hg_pos (hseg_box q v hv).1 (hseg_box q v hv).2 0 0
    have h2 := walkLen_map_dist_le (X := V) (Y := EuclideanSpace ℝ (Fin 2))
      (f := fun v ↦ affineMap g x₀ y₀ 0 0
        (mkPt ((gxCoord g x₀ (ι v) + 0 : ℕ) : ℝ) ((gyCoord g y₀ (ι v) + 0 : ℕ) : ℝ)))
      (g := ι) (δ := 2 * g) (by positivity) (segVerts q) hsnap_v
    have hiso_w : ∀ l : List V, walkLen (l.map ι) = walkLen l := by
      intro l; induction l with
      | nil => simp
      | cons u tl ih =>
        cases tl with
        | nil => simp
        | cons v tl' => simp only [List.map_cons, walkLen_cons_cons] at ih ⊢; rw [hiso, ih]
    rw [hiso_w] at h2
    have hlenR : ((segVerts q).length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hseg_len_le q
    rw [h1]
    nlinarith
  let bLeaf (q : Fin k) (lx ly : Fin (2 ^ D)) : ℕ :=
    Nat.ceil ((decomp q).len D lx.val ly.val / Δ)
  have hb_leaf : ∀ q lx ly, (decomp q).len D lx.val ly.val ≤ (bLeaf q lx ly : ℝ) * Δ :=
    fun q lx ly ↦ (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil _)
  have hb_leaf_lt : ∀ q lx ly,
      ((bLeaf q lx ly : ℝ)) * Δ ≤ (decomp q).len D lx.val ly.val + Δ := fun q lx ly ↦ by
    have hnn : 0 ≤ (decomp q).len D lx.val ly.val / Δ :=
      div_nonneg ((decomp q).len_nonneg D lx.val ly.val) hΔ_pos.le
    have hlt := Nat.ceil_lt_add_one hnn
    have := (lt_div_iff₀ hΔ_pos).mp (by
      have h1 : (bLeaf q lx ly : ℝ) - 1 < (decomp q).len D lx.val ly.val / Δ := by linarith
      exact h1)
    linarith
  have hseg_bud_le : ∀ q : Fin k,
      (∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ)) * (g * Δ) ≤
        (1 + ε₀ / 8) * walkLen (segVerts q) + 3 * ε₀ * Tmin / (16 * (k : ℝ)) := by
    intro q
    have hsum_leaf : ∑ p : Fin (2 ^ D) × Fin (2 ^ D), (decomp q).len D p.1.val p.2.val =
        (decomp q).len 0 0 0 := by
      have h1 := sum_leaves_decomp_len (decomp q) D le_rfl 0 0 (by simp) (by simp)
      simpa only [cellLeafFinset_root, Nat.sub_self] using h1
    have hcard_4D : (Finset.univ : Finset (Fin (2 ^ D) × Fin (2 ^ D))).card = 4 ^ D := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      calc 2 ^ D * 2 ^ D = (2 * 2) ^ D := (mul_pow 2 2 D).symm
        _ = 4 ^ D := by norm_num
    have h1 : (∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ)) * Δ ≤
        (decomp q).len 0 0 0 + ((4 ^ D : ℕ) : ℝ) * Δ := by
      rw [Finset.sum_mul]
      calc ∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ) * Δ
          ≤ ∑ p : Fin (2 ^ D) × Fin (2 ^ D), ((decomp q).len D p.1.val p.2.val + Δ) :=
            Finset.sum_le_sum fun p _ ↦ hb_leaf_lt q p.1 p.2
        _ = (decomp q).len 0 0 0 + ((4 ^ D : ℕ) : ℝ) * Δ := by
            rw [Finset.sum_add_distrib, hsum_leaf, Finset.sum_const, hcard_4D, nsmul_eq_mul]
    have h2 : (∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ)) * (g * Δ) ≤
        g * (decomp q).len 0 0 0 + ε₀ * Tmin / (16 * (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hg_pos.le
      have hassoc : g * ((∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ)) * Δ) =
          (∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf q p.1 p.2 : ℝ)) * (g * Δ) := by ring
      linarith
    have h3 : g * (decomp q).len 0 0 0 ≤
        (1 + ε₀ / 8) * (walkLen (segVerts q) + ε₀ * Tmin / (16 * (k : ℝ))) := by
      have hd_le := (hdec q).1
      have hwnn : 0 ≤ walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)) :=
        walkLen_nonneg _
      have h4 : (decomp q).len 0 0 0 ≤
          (1 + ε₀ / 8) * walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)) :=
        hd_le.trans (mul_le_mul_of_nonneg_right (by linarith) hwnn)
      have h5 := mul_le_mul_of_nonneg_left h4 hg_pos.le
      have h6 := mul_le_mul_of_nonneg_left (hgw_len_le q) (by positivity : 0 ≤ 1 + ε₀ / 8)
      have hassoc : g * ((1 + ε₀ / 8) *
          walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))) =
          (1 + ε₀ / 8) * (g *
          walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))) := by ring
      linarith
    have hsmall : (1 + ε₀ / 8) * (ε₀ * Tmin / (16 * (k : ℝ))) ≤
        2 * (ε₀ * Tmin / (16 * (k : ℝ))) := by
      have : 0 ≤ ε₀ * Tmin / (16 * (k : ℝ)) := by positivity
      nlinarith
    have h3term : 2 * (ε₀ * Tmin / (16 * (k : ℝ))) + ε₀ * Tmin / (16 * (k : ℝ)) =
        3 * ε₀ * Tmin / (16 * (k : ℝ)) := by ring
    linarith
  have hb_tot : ∀ q : Fin k, ∑ p : Fin (2 ^ D) × Fin (2 ^ D), bLeaf q p.1 p.2 ≤ B := by
    intro q
    have hreal : ((∑ p : Fin (2 ^ D) × Fin (2 ^ D), bLeaf q p.1 p.2 : ℕ) : ℝ) * (g * Δ) ≤
        2 * Tmax := by
      rw [Nat.cast_sum]
      have hw_le : walkLen (segVerts q) ≤ Tmax := by
        have h1 : walkLen (segVerts q) ≤ ∑ j ∈ Finset.univ.filter (· ≤ q), walkLen (segVerts j) :=
          Finset.single_le_sum (fun j _ ↦ walkLen_nonneg _) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_rfl⟩)
        rw [htele q] at h1
        exact h1.trans ((hstep_le q).trans (hTmax_ge q))
      have hTmin_Tmax : Tmin ≤ Tmax := (hTmin_le ⟨0, hk_pos⟩).trans (hTmax_ge ⟨0, hk_pos⟩)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hdiv : ε₀ * Tmin / (16 * (k : ℝ)) ≤ ε₀ * Tmax / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : ε₀ * Tmin ≤ ε₀ * Tmax := mul_le_mul_of_nonneg_left hTmin_Tmax hε₀_pos.le
        have h2 : ε₀ * Tmax * 16 ≤ ε₀ * Tmax * (16 * (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ ε₀ * Tmax * 16)
          linarith
        linarith
      have h3eq : 3 * ε₀ * Tmin / (16 * (k : ℝ)) = 3 * (ε₀ * Tmin / (16 * (k : ℝ))) := by ring
      nlinarith [hseg_bud_le q]
    have hdiv : ((∑ p : Fin (2 ^ D) × Fin (2 ^ D), bLeaf q p.1 p.2 : ℕ) : ℝ) ≤ (B : ℝ) :=
      ((le_div_iff₀ hgΔ_pos).mpr hreal).trans hB_ge
    exact_mod_cast hdiv
  have hpS_eq : ∀ q, leafCenter (D := D)
      ⟨((gridWalks q).head (hgw_ne q)).1 + a.val,
        by have := (hgw_bds q _ (List.head_mem (hgw_ne q))).1; have := a.isLt; omega⟩
      ⟨((gridWalks q).head (hgw_ne q)).2 + b.val,
        by have := (hgw_bds q _ (List.head_mem (hgw_ne q))).2; have := b.isLt; omega⟩ =
      mkPt ((gxCoord g x₀ (ι (euclidSegPrev s ep q)) + a.val : ℕ) : ℝ)
           ((gyCoord g y₀ (ι (euclidSegPrev s ep q)) + b.val : ℕ) : ℝ) := fun q ↦ by
    rw [leafCenter_eq]
    have hhd_gw : (gridWalks q).head (hgw_ne q) =
        (gxCoord g x₀ (ι (euclidSegPrev s ep q)), gyCoord g y₀ (ι (euclidSegPrev s ep q))) := by
      dsimp only [gridWalks]; rw [List.head_map, hseg_hd q]
    simp [hhd_gw]
  have hpE_eq : ∀ q, leafCenter (D := D)
      ⟨((gridWalks q).getLast (hgw_ne q)).1 + a.val,
        by have := (hgw_bds q _ (List.getLast_mem (hgw_ne q))).1; have := a.isLt; omega⟩
      ⟨((gridWalks q).getLast (hgw_ne q)).2 + b.val,
        by have := (hgw_bds q _ (List.getLast_mem (hgw_ne q))).2; have := b.isLt; omega⟩ =
      mkPt ((gxCoord g x₀ (ι (ep q)) + a.val : ℕ) : ℝ)
           ((gyCoord g y₀ (ι (ep q)) + b.val : ℕ) : ℝ) := fun q ↦ by
    rw [leafCenter_eq]
    have hgl_gw : (gridWalks q).getLast (hgw_ne q) =
        (gxCoord g x₀ (ι (ep q)), gyCoord g y₀ (ι (ep q))) := by
      dsimp only [gridWalks]; rw [List.getLast_map, hseg_gl q]
    simp [hgl_gw]
  have hcast : ∀ q : Fin k,
      ∃ d' : AroraCellDecomp D m (12 * R + 49)
        (mkPt ((gxCoord g x₀ (ι (euclidSegPrev s ep q)) + a.val : ℕ) : ℝ)
              ((gyCoord g y₀ (ι (euclidSegPrev s ep q)) + b.val : ℕ) : ℝ))
        (mkPt ((gxCoord g x₀ (ι (ep q)) + a.val : ℕ) : ℝ)
              ((gyCoord g y₀ (ι (ep q)) + b.val : ℕ) : ℝ)),
        d'.len = (decomp q).len ∧ d'.visitsLeaf = (decomp q).visitsLeaf := fun q ↦ by
    have h1 : ∀ {p₁ p₁' p₂ p₂' : EuclideanSpace ℝ (Fin 2)} (hS : p₁ = p₁') (hE : p₂ = p₂')
        (d : AroraCellDecomp D m (12 * R + 49) p₁ p₂),
        ∃ d' : AroraCellDecomp D m (12 * R + 49) p₁' p₂',
          d'.len = d.len ∧ d'.visitsLeaf = d.visitsLeaf := by
      intro p₁ p₁' p₂ p₂' hS hE d; subst hS; subst hE; exact ⟨d, rfl, rfl⟩
    exact h1 (hpS_eq q) (hpE_eq q) (decomp q)
  let decomp' (q : Fin k) := Classical.choose (hcast q)
  have hdec'_len : ∀ q, (decomp' q).len = (decomp q).len :=
    fun q ↦ (Classical.choose_spec (hcast q)).1
  have hdec'_vis : ∀ q, (decomp' q).visitsLeaf = (decomp q).visitsLeaf :=
    fun q ↦ (Classical.choose_spec (hcast q)).2
  obtain ⟨st, hst_val, hst_tags, hst_bud, hst_fc⟩ :=
    euclidDPValid_complete (n := Fintype.card V)
      (leafCount := fun lx ly ↦ (euclidCellPts ι s Tmax g a b lx ly).card)
      hR_cap1 decomp' bLeaf
      (fun q lx ly ↦ by rw [hdec'_len q]; exact hb_leaf q lx ly)
      hb_tot (euclidCellPts_sum_le ι s Tmax g a b) D le_rfl 0 0 (by simp) (by simp)
  refine ⟨ep, a, b, st, hep_box, ?_, ?_, ?_, hst_val⟩
  · intro q
    have h1 := hst_tags q
    rw [Nat.sub_self, (decomp' q).root_tags] at h1
    exact h1
  · intro q
    let S_vis : Finset (Fin (2 ^ D) × Fin (2 ^ D)) :=
      Finset.univ.filter fun p ↦ ∃ j : Fin k, j ≤ q ∧ (decomp j).visitsLeaf p.1 p.2 = true
    have hsum_fc : ∑ j ∈ Finset.univ.filter (· ≤ q), (st.firstCnt j).val =
        ∑ p ∈ S_vis, (euclidCellPts ι s Tmax g a b p.1 p.2).card := by
      have h1 : ∀ j : Fin k, (st.firstCnt j).val =
          ∑ p : Fin (2 ^ D) × Fin (2 ^ D),
            if (decomp j).visitsLeaf p.1 p.2 = true ∧
                ∀ j' : Fin k, j' < j → (decomp j').visitsLeaf p.1 p.2 = false then
              (euclidCellPts ι s Tmax g a b p.1 p.2).card else 0 := fun j ↦ by
        rw [hst_fc j, cellLeafFinset_root]
        refine Finset.sum_congr rfl fun p _ ↦ by simp only [hdec'_vis]
      simp_rw [h1]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ S_vis)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨j0, hj0_le, hj0_v⟩ := (Finset.mem_filter.mp hp).2
        let S_p : Finset (Fin k) :=
          Finset.univ.filter fun j ↦ (decomp j).visitsLeaf p.1 p.2 = true
        have hSp_ne : S_p.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_v⟩⟩
        let jMin := S_p.min' hSp_ne
        have hjMin_mem : jMin ∈ S_p := Finset.min'_mem S_p hSp_ne
        have hjMin_v : (decomp jMin).visitsLeaf p.1 p.2 = true :=
          (Finset.mem_filter.mp hjMin_mem).2
        have hjMin_le : jMin ≤ q :=
          (Finset.min'_le S_p j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_v⟩)).trans hj0_le
        have hjMin_first : ∀ j' : Fin k, j' < jMin → (decomp j').visitsLeaf p.1 p.2 = false := by
          intro j' hlt
          cases hbv : (decomp j').visitsLeaf p.1 p.2 with
          | false => rfl
          | true =>
            have := Finset.min'_le S_p j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩)
            exact absurd hlt (not_lt.mpr this)
        rw [Finset.sum_eq_single jMin]
        · split_ifs with h
          · rfl
          · exact absurd ⟨hjMin_v, hjMin_first⟩ h
        · intro j _ hjne
          split_ifs with h
          · exfalso
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · exact Bool.false_ne_true ((hjMin_first j hlt).symm.trans h.1)
            · exact Bool.false_ne_true ((h.2 jMin hgt).symm.trans hjMin_v)
          · rfl
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ jMin, hjMin_le⟩) hnot
      · intro p _ hpnot
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        split_ifs with h
        · exfalso
          exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
            (Finset.mem_filter.mp hj).2, h.1⟩)
        · rfl
    rw [hsum_fc, ← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦
      euclidCellPts_disj ι s Tmax g a b p₁ p₂ hne)]
    let prefV : Finset V := Finset.univ.image fun i : Fin (cnt q) ↦
      σ.order ⟨i.val, lt_of_lt_of_le i.isLt (hcnt_le_n q)⟩
    have hcard_pref : prefV.card = cnt q := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext
        (by simpa using congrArg Fin.val (σ.order.injective h))), Finset.card_fin]
    have hsub_pref : prefV ⊆ S_vis.biUnion (fun p ↦ euclidCellPts ι s Tmax g a b p.1 p.2) := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      let Sj : Finset (Fin k) := Finset.univ.filter fun j ↦ i.val ≤ endIdx j
      have hSj_ne : Sj.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [endIdx]; have := hcnt_pos q; omega⟩⟩
      let j := Sj.min' hSj_ne
      have hj_le_q : j ≤ q := Finset.min'_le Sj q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [endIdx]; have := hcnt_pos q; omega⟩)
      have hi_le_end : i.val ≤ endIdx j := (Finset.mem_filter.mp (Finset.min'_mem Sj hSj_ne)).2
      have hst_le_i : startIdx j ≤ i.val := by
        dsimp only [startIdx]
        split_ifs with h0
        · exact Nat.zero_le _
        · by_contra hgt
          push Not at hgt
          have hmem : (⟨j.val - 1, by omega⟩ : Fin k) ∈ Sj :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have hle_min := Finset.min'_le Sj ⟨j.val - 1, by omega⟩ hmem
          have : j.val ≤ j.val - 1 := hle_min
          omega
      have hv_mem_seg : σ.order ⟨i.val, lt_of_lt_of_le i.isLt (hcnt_le_n q)⟩ ∈ segVerts j := by
        dsimp only [segVerts]
        refine List.mem_map.mpr ⟨i.val - startIdx j,
          List.mem_range.mpr (by omega), ?_⟩
        congr 1; apply Fin.ext
        have h1 : startIdx j + (i.val - startIdx j) = i.val := Nat.add_sub_of_le hst_le_i
        have h2 : i.val ≤ n - 1 := by have := hcnt_le_n q; omega
        simp [h1, Nat.min_eq_left h2]
      have hv_box := hseg_box j _ hv_mem_seg
      let px : Fin (2 ^ D) := ⟨gxCoord g x₀ (ι (σ.order ⟨i.val, _⟩)) + a.val,
        by have := hgx_lt _ hv_box; have := a.isLt; omega⟩
      let py : Fin (2 ^ D) := ⟨gyCoord g y₀ (ι (σ.order ⟨i.val, _⟩)) + b.val,
        by have := hgy_lt _ hv_box; have := b.isLt; omega⟩
      refine Finset.mem_biUnion.mpr ⟨(px, py), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj_le_q, ?_⟩
        exact (hdec j).2 _ (List.mem_map.mpr ⟨_, hv_mem_seg, rfl⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_box, rfl, rfl⟩
    exact (le_max_right 1 (inst.counts q)).trans
      (by change cnt q ≤ _; rw [← hcard_pref]; exact Finset.card_le_card hsub_pref)
  · intro q
    have hcard_q : (Finset.univ.filter (· ≤ q : Fin k → Prop)).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hcard_qR : ((Finset.univ.filter (· ≤ q : Fin k → Prop)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hcard_q
    calc ∑ j ∈ Finset.univ.filter (· ≤ q), ((st.budget j).val : ℝ) * (g * Δ)
        = ∑ j ∈ Finset.univ.filter (· ≤ q),
            (∑ p : Fin (2 ^ D) × Fin (2 ^ D), (bLeaf j p.1 p.2 : ℝ)) * (g * Δ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hst_bud j, cellLeafFinset_root, Nat.cast_sum]
      _ ≤ ∑ j ∈ Finset.univ.filter (· ≤ q),
            ((1 + ε₀ / 8) * walkLen (segVerts j) + 3 * ε₀ * Tmin / (16 * (k : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦ hseg_bud_le j
      _ = (1 + ε₀ / 8) * (∑ j ∈ Finset.univ.filter (· ≤ q), walkLen (segVerts j)) +
            ((Finset.univ.filter (· ≤ q : Fin k → Prop)).card : ℝ) *
              (3 * ε₀ * Tmin / (16 * (k : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + ε₀ / 8) * inst.deadlines q + (k : ℝ) * (3 * ε₀ * Tmin / (16 * (k : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left ((htele q).le.trans (hstep_le q))
            (by positivity : 0 ≤ 1 + ε₀ / 8)
          have h2 := mul_le_mul_of_nonneg_right hcard_qR
            (by positivity : 0 ≤ 3 * ε₀ * Tmin / (16 * (k : ℝ)))
          linarith
      _ = (1 + ε₀ / 8) * inst.deadlines q + (3 * ε₀ / 16) * Tmin := by
          have hkR : (k : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (1 + 5 * ε₀ / 16) * inst.deadlines q := by
          have := hTmin_le q
          nlinarith

/-- Parameterized soundness of `EuclidRootSpec`: reconstructs a valid route `σ : Route V s`
achieving `SatisfiesDeadlines σ inst (1 + ε₀)`. -/
private theorem euclideanCluster_sound {V : Type*} [Fintype V] [MetricSpace V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (hinj : Function.Injective ι)
    (hiso : ∀ u v : V, dist (ι u) (ι v) = dist u v)
    (s : V) {k : ℕ} (hk_pos : 0 < k) (inst : SegmentedTSPInstance V s k)
    {ε₀ Tmin Tmax g Δ : ℝ} {D R m B : ℕ}
    (hε₀_pos : 0 < ε₀) (hTmin_le : ∀ r : Fin k, Tmin ≤ inst.deadlines r)
    (hTmax_nn : 0 ≤ Tmax)
    (hg_pos : 0 < g) (hg_eq : 8 * (k : ℝ) * (Fintype.card V : ℝ) * g = ε₀ * Tmin / 8)
    (hroot : ∃ ep a b st, EuclidRootSpec ι s inst ε₀ Tmax g Δ D R m B ep a b st) :
    ∃ σ : Route V s, SatisfiesDeadlines σ inst (1 + ε₀) := by
  classical
  obtain ⟨ep, a, b, st, hep_box, htags, hcnt_ge, hbud_le, hst_val⟩ := hroot
  let n := Fintype.card V
  let x₀ := ptX (ι s) - Tmax
  let y₀ := ptY (ι s) - Tmax
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hinBox_s : euclidInBox ι s Tmax s := ⟨by simp [hTmax_nn], by simp [hTmax_nn]⟩
  obtain ⟨ws, claimed, hmat, hlen, _, hdisj, hvis, hfc_sum⟩ :=
    euclidDPValid_sound D le_rfl 0 0 st hst_val
  let A (q : Fin k) : Finset V := (claimed q).biUnion fun p ↦ euclidCellPts ι s Tmax g a b p.1 p.2
  have hA_card : ∀ q : Fin k, (A q).card = (st.firstCnt q).val := fun q ↦ by
    dsimp only [A]
    rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ euclidCellPts_disj ι s Tmax g a b p₁ p₂ hne),
      hfc_sum q]
  have hA_disj : Pairwise fun q₁ q₂ : Fin k ↦ Disjoint (A q₁) (A q₂) := by
    intro q₁ q₂ hne
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨p₁, hp₁, hv₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨p₂, hp₂, hv₂⟩ := Finset.mem_biUnion.mp h2
    have hpeq : p₁ = p₂ := by
      by_contra hne_p
      exact Finset.disjoint_left.mp (euclidCellPts_disj ι s Tmax g a b p₁ p₂ hne_p) hv₁ hv₂
    subst hpeq
    exact Finset.disjoint_left.mp (hdisj hne) hp₁ hp₂
  have hu_ex : ∀ q : Fin k,
      ∃ u : List V, u.head? = some (euclidSegPrev s ep q) ∧ u.getLast? = some (ep q) ∧
        (∀ v ∈ A q, v ∈ u) ∧
        walkLen u ≤ ((st.budget q).val : ℝ) * (g * Δ) + 4 * (((A q).card : ℝ) + 1) * g := by
    intro q
    set pS_q := mkPt ((gxCoord g x₀ (ι (euclidSegPrev s ep q)) + a.val : ℕ) : ℝ)
                     ((gyCoord g y₀ (ι (euclidSegPrev s ep q)) + b.val : ℕ) : ℝ)
    set pE_q := mkPt ((gxCoord g x₀ (ι (ep q)) + a.val : ℕ) : ℝ)
                     ((gyCoord g y₀ (ι (ep q)) + b.val : ℕ) : ℝ)
    have hpts_q : cellTagPts D (D - D) 0 0 m (12 * R + 49) pS_q pE_q (st.tags q) =
        [(pS_q, pE_q)] :=
      cellTagPts_singleton_seg (htags q)
    obtain ⟨hws_len, hws_mat⟩ := hmat q
    have hpts_q' :
        cellTagPts D (D - D) 0 0 m (12 * R + 49)
          (mkPt ((gxCoord g (ptX (ι s) - Tmax) (ι (euclidSegPrev s ep q)) + a.val : ℕ) : ℝ)
                ((gyCoord g (ptY (ι s) - Tmax) (ι (euclidSegPrev s ep q)) + b.val : ℕ) : ℝ))
          (mkPt ((gxCoord g (ptX (ι s) - Tmax) (ι (ep q)) + a.val : ℕ) : ℝ)
                ((gyCoord g (ptY (ι s) - Tmax) (ι (ep q)) + b.val : ℕ) : ℝ))
          (st.tags q) = [(pS_q, pE_q)] := hpts_q
    rw [hpts_q', List.length_singleton] at hws_len
    cases hw_eq : ws q with
    | nil => rw [hw_eq] at hws_len; simp at hws_len
    | cons w₀ rest =>
      have hrest : rest = [] := by
        rw [hw_eq, List.length_cons] at hws_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      have hw0_mat : WalkMatches w₀ (pS_q, pE_q) := by
        have h1 := hws_mat 0 (by rw [hpts_q']; simp)
        simpa only [hw_eq, hpts_q', List.getElem_cons_zero] using h1
      have hw0_len : walkLen w₀ ≤ ((st.budget q).val : ℝ) * Δ := by
        have h1 := hlen q
        simpa only [hw_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero] using h1
      let w_real := w₀.map (affineMap g x₀ y₀ a.val b.val)
      have hwr_hd : w_real.head? = some (affineMap g x₀ y₀ a.val b.val pS_q) := by
        dsimp only [w_real]; rw [List.head?_map, hw0_mat.1]; rfl
      have hwr_gl : w_real.getLast? = some (affineMap g x₀ y₀ a.val b.val pE_q) := by
        dsimp only [w_real]; rw [List.getLast?_map, hw0_mat.2]; rfl
      have hwr_len : walkLen w_real = g * walkLen w₀ :=
        walkLen_map_affineMap hg_pos.le _ _ _ _ w₀
      have hnear : ∀ x ∈ (A q).toList.map ι, ∃ y ∈ w_real, dist x y ≤ 2 * g := by
        intro x hx
        obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp_cl, hv_cell⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp hvL)
        obtain ⟨w', hw', hlc_mem⟩ := hvis q p hp_cl
        rw [hw_eq, List.mem_singleton] at hw'; subst hw'
        obtain ⟨hv_box, hgx_eq, hgy_eq⟩ := (Finset.mem_filter.mp hv_cell).2
        refine ⟨affineMap g x₀ y₀ a.val b.val (leafCenter p.1 p.2),
          List.mem_map.mpr ⟨leafCenter p.1 p.2, hlc_mem, rfl⟩, ?_⟩
        have hlc_eq : leafCenter p.1 p.2 =
            mkPt ((gxCoord g x₀ (ι v) + a.val : ℕ) : ℝ)
                 ((gyCoord g y₀ (ι v) + b.val : ℕ) : ℝ) := by
          rw [leafCenter_eq, hgx_eq, hgy_eq]
        rw [hlc_eq]
        exact dist_snap_grid_le hg_pos hv_box.1 hv_box.2 a.val b.val
      obtain ⟨w_det, hdet_hd, hdet_gl, _, hdet_cov, hdet_len⟩ :=
        exists_detour_walk (by positivity : (0 : ℝ) ≤ 2 * g) w_real hwr_hd hwr_gl
          ((A q).toList.map ι) hnear
      let vS := euclidSegPrev s ep q
      have hvS_box : euclidInBox ι s Tmax vS := by
        dsimp only [vS]; rw [euclidSegPrev_eq_ite]; split_ifs
        · exact hinBox_s
        · exact hep_box _
      let w_end := ι vS :: (w_det ++ [ι (ep q)])
      have hend_hd : w_end.head? = some (ι vS) := rfl
      have hend_gl : w_end.getLast? = some (ι (ep q)) := by
        dsimp only [w_end]; rw [List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hend_cov : ∀ v ∈ A q, ι v ∈ w_end := fun v hv ↦
        List.mem_cons_of_mem _ (List.mem_append_left _
          (hdet_cov (ι v) (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)))
      have hend_len : walkLen w_end ≤ walkLen w_det + 4 * g := by
        have hne_det : w_det ≠ [] := fun h ↦ by rw [h] at hdet_hd; simp at hdet_hd
        have hdet_sp : w_det = w_det.dropLast ++ [affineMap g x₀ y₀ a.val b.val pE_q] := by
          have h1 := (List.dropLast_append_getLast hne_det).symm
          rw [List.getLast?_eq_some_getLast hne_det] at hdet_gl
          rwa [Option.some.inj hdet_gl] at h1
        have hlen_app : walkLen (w_det ++ [ι (ep q)]) =
            walkLen w_det + dist (affineMap g x₀ y₀ a.val b.val pE_q) (ι (ep q)) := by
          conv_lhs => rw [hdet_sp, List.append_assoc, List.singleton_append]
          rw [walkLen_append_cons, ← hdet_sp, walkLen_cons_cons, walkLen_singleton, add_zero]
        have hlen_cons : walkLen w_end =
            dist (ι vS) (affineMap g x₀ y₀ a.val b.val pS_q) + walkLen (w_det ++ [ι (ep q)]) := by
          cases hde : w_det with
          | nil => exact absurd hde hne_det
          | cons d₀ dt =>
            have hd0 : d₀ = affineMap g x₀ y₀ a.val b.val pS_q := by
              rw [hde, List.head?_cons] at hdet_hd; exact Option.some.inj hdet_hd
            subst d₀
            simp only [w_end, hde, List.cons_append, walkLen_cons_cons]
        have hdS : dist (ι vS) (affineMap g x₀ y₀ a.val b.val pS_q) ≤ 2 * g :=
          dist_snap_grid_le hg_pos hvS_box.1 hvS_box.2 a.val b.val
        have hdE : dist (affineMap g x₀ y₀ a.val b.val pE_q) (ι (ep q)) ≤ 2 * g := by
          rw [dist_comm]; exact dist_snap_grid_le hg_pos (hep_box q).1 (hep_box q).2 a.val b.val
        linarith
      obtain ⟨u, hu_hd, hu_gl, hu_cov, hu_len⟩ :=
        exists_filtered_walk ι hinj hiso w_end hend_hd hend_gl hend_cov
      refine ⟨u, hu_hd, hu_gl, hu_cov, ?_⟩
      have hlen_map : (((A q).toList.map ι).length : ℝ) = ((A q).card : ℝ) := by
        rw [List.length_map, Finset.length_toList]
      rw [hwr_len, hlen_map] at hdet_len
      have h1 : g * walkLen w₀ ≤ ((st.budget q).val : ℝ) * (g * Δ) := by
        have := mul_le_mul_of_nonneg_left hw0_len hg_pos.le
        linarith
      linarith
  let u (q : Fin k) : List V := Classical.choose (hu_ex q)
  have hu_hd : ∀ q, (u q).head? = some (euclidSegPrev s ep q) :=
    fun q ↦ (Classical.choose_spec (hu_ex q)).1
  have hu_gl : ∀ q, (u q).getLast? = some (ep q) :=
    fun q ↦ (Classical.choose_spec (hu_ex q)).2.1
  have hu_cov : ∀ q, ∀ v ∈ A q, v ∈ u q :=
    fun q ↦ (Classical.choose_spec (hu_ex q)).2.2.1
  have hu_len : ∀ q, walkLen (u q) ≤
      ((st.budget q).val : ℝ) * (g * Δ) + 4 * (((A q).card : ℝ) + 1) * g :=
    fun q ↦ (Classical.choose_spec (hu_ex q)).2.2.2
  let W_all : List V := joinOpenPrefix s u k le_rfl
  have hW_hd : W_all.head? = some s := (joinOpenPrefix_spec s ep u hu_hd hu_gl k le_rfl).1
  let σ : Route V s := shortcutWalk W_all hW_hd
  refine ⟨σ, (satisfiesDeadlines_iff_card_le σ inst (1 + ε₀)).mpr fun q ↦ ?_⟩
  set pre := joinOpenPrefix s u (q.val + 1) q.isLt
  obtain ⟨_, _, hpre_mem, hpre_len⟩ := joinOpenPrefix_spec s ep u hu_hd hu_gl (q.val + 1) q.isLt
  obtain ⟨suf, hsplit⟩ := joinOpenPrefix_prefix s ep u hu_hd hu_gl q.isLt le_rfl
  have hfilt_eq : (Finset.univ.filter fun j : Fin k ↦ j.val < q.val + 1) =
      Finset.univ.filter (· ≤ q) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  have hpre_len_le : walkLen pre ≤ (1 + ε₀) * inst.deadlines q := by
    rw [hpre_len, hfilt_eq]
    have hsum_A : (∑ j ∈ Finset.univ.filter (· ≤ q), (A j).card) ≤ n := by
      rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hA_disj hne)]
      exact Finset.card_le_univ _
    have hsum_AR : (∑ j ∈ Finset.univ.filter (· ≤ q), ((A j).card : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast hsum_A
    have hcard_qR : ((Finset.univ.filter (· ≤ q : Fin k → Prop)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have h4sum : ∑ j ∈ Finset.univ.filter (· ≤ q), 4 * (((A j).card : ℝ) + 1) * g ≤
        ε₀ * Tmin / 8 := by
      have h1 : ∑ j ∈ Finset.univ.filter (· ≤ q), 4 * (((A j).card : ℝ) + 1) * g =
          4 * (∑ j ∈ Finset.univ.filter (· ≤ q), ((A j).card : ℝ)) * g +
          4 * ((Finset.univ.filter (· ≤ q : Fin k → Prop)).card : ℝ) * g := by
        have : ∀ j : Fin k, 4 * (((A j).card : ℝ) + 1) * g =
            (4 * g) * ((A j).card : ℝ) + 4 * g := fun _ ↦ by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h1]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hnk : (n : ℝ) + (k : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) := by nlinarith
      nlinarith
    calc ∑ j ∈ Finset.univ.filter (· ≤ q), walkLen (u j)
        ≤ ∑ j ∈ Finset.univ.filter (· ≤ q),
            (((st.budget j).val : ℝ) * (g * Δ) + 4 * (((A j).card : ℝ) + 1) * g) :=
          Finset.sum_le_sum fun j _ ↦ hu_len j
      _ = (∑ j ∈ Finset.univ.filter (· ≤ q), ((st.budget j).val : ℝ) * (g * Δ)) +
            (∑ j ∈ Finset.univ.filter (· ≤ q), 4 * (((A j).card : ℝ) + 1) * g) :=
          Finset.sum_add_distrib
      _ ≤ (1 + 5 * ε₀ / 16) * inst.deadlines q + ε₀ * Tmin / 8 :=
          add_le_add (hbud_le q) h4sum
      _ ≤ (1 + ε₀) * inst.deadlines q := by
          have hdl := hTmin_le q
          have hd0 := inst.deadlines_nonneg q
          nlinarith
  have hsub : (Finset.univ.filter (· ≤ q)).biUnion A ⊆
      Finset.univ.filter fun v : V ↦ visitTime σ v ≤ (1 + ε₀) * inst.deadlines q := by
    intro v hv
    obtain ⟨j, hj, hvA⟩ := Finset.mem_biUnion.mp hv
    have hj_lt : j.val < q.val + 1 := by
      have : j.val ≤ q.val := (Finset.mem_filter.mp hj).2; omega
    have hv_pre : v ∈ pre := hpre_mem j hj_lt v (hu_cov j v hvA)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (visitTime_shortcutWalk_le_of_split hW_hd hsplit hv_pre).trans hpre_len_le
  calc inst.counts q
      ≤ ∑ j ∈ Finset.univ.filter (· ≤ q), (st.firstCnt j).val := hcnt_ge q
    _ = ∑ j ∈ Finset.univ.filter (· ≤ q), (A j).card := by
        refine Finset.sum_congr rfl fun j _ ↦ (hA_card j).symm
    _ = ((Finset.univ.filter (· ≤ q)).biUnion A).card :=
        (Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hA_disj hne)).symm
    _ ≤ (Finset.univ.filter fun v : V ↦ visitTime σ v ≤ (1 + ε₀) * inst.deadlines q).card :=
        Finset.card_le_card hsub

/-- Instantiate `euclideanCluster_complete` and `euclideanCluster_sound` with concrete polynomial
grid and portal parameters `(D, R, m, Δ, B)`. -/
private theorem euclideanClusterCore {V : Type*} [Fintype V] [MetricSpace V]
    (ι : V → EuclideanSpace ℝ (Fin 2)) (hinj : Function.Injective ι)
    (hiso : ∀ u v : V, dist (ι u) (ι v) = dist u v)
    (s : V) {k : ℕ} (hk_pos : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (inst : SegmentedTSPInstance V s k) (hpos : ∀ r : Fin k, 0 < inst.deadlines r) :
    ∃ f : Option (Route V s),
      (inst.IsFeasible → f.isSome) ∧
      (∀ σ : Route V s, f = some σ → SatisfiesDeadlines σ inst (1 + min ε 1 / 2)) := by
  classical
  let ε₀ : ℝ := min ε 1 / 2
  let n : ℕ := Fintype.card V
  let Tmin : ℝ := inst.deadlines ⟨0, hk_pos⟩
  let Tmax : ℝ := inst.deadlines ⟨k - 1, by omega⟩
  let g : ℝ := ε₀ * Tmin / (64 * (k : ℝ) * (n : ℝ))
  let D : ℕ := Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2) + 1
  let R : ℕ := Nat.ceil (192 * (k : ℝ) / ε₀) + 2
  let m : ℕ := Nat.ceil (32 * (k : ℝ) * (D : ℝ) / ε₀) + 1
  let Δ : ℝ := ε₀ * Tmin / (16 * (k : ℝ) * ((4 ^ D : ℕ) : ℝ) * g)
  let B : ℕ := Nat.ceil (2 * Tmax / (g * Δ)) + 1
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_le : ε₀ ≤ 1 / 2 := by
    have : min ε 1 ≤ 1 := min_le_right ε 1
    dsimp [ε₀]; linarith
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hTmin_pos : 0 < Tmin := hpos ⟨0, hk_pos⟩
  have hTmin_le : ∀ r : Fin k, Tmin ≤ inst.deadlines r := fun r ↦
    inst.deadlines_mono (Fin.le_def.mpr (Nat.zero_le _))
  have hTmax_ge : ∀ r : Fin k, inst.deadlines r ≤ Tmax := fun r ↦ by
    dsimp only [Tmax]
    exact inst.deadlines_mono (Fin.le_def.mpr (by dsimp only; have := r.isLt; omega))
  have hTmax_pos : 0 < Tmax :=
    lt_of_lt_of_le hTmin_pos ((hTmin_le ⟨0, hk_pos⟩).trans (hTmax_ge ⟨0, hk_pos⟩))
  have hg_pos : 0 < g := by dsimp [g]; positivity
  have hD1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hD_sub : D - 1 = Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2) := Nat.add_sub_cancel _ 1
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have harora_fac : 2 * (k : ℝ) * (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) ≤ ε₀ / 8 := by
    have hR_ge : 192 * (k : ℝ) / ε₀ ≤ ((R - 1 : ℕ) : ℝ) := by
      have h1 : (Nat.ceil (192 * (k : ℝ) / ε₀) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (192 * (k : ℝ) / ε₀) ≤ R - 1 by dsimp [R]; omega)
      exact (Nat.le_ceil _).trans h1
    have hm_ge : 32 * (k : ℝ) * (D : ℝ) / ε₀ ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (32 * (k : ℝ) * (D : ℝ) / ε₀) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (32 * (k : ℝ) * (D : ℝ) / ε₀) ≤ m by dsimp [m]; omega)
      exact (Nat.le_ceil _).trans h1
    have hR_pos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by
      have : 0 < R - 1 := by omega
      positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hterm1 : 6 / ((R - 1 : ℕ) : ℝ) ≤ ε₀ / (32 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hR_pos (by positivity)]
      have := (div_le_iff₀ hε₀_pos).mp hR_ge
      nlinarith
    have hterm2 : (D : ℝ) / (m : ℝ) ≤ ε₀ / (32 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have := (div_le_iff₀ hε₀_pos).mp hm_ge
      nlinarith
    have hsum : 6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ) ≤ ε₀ / (16 * (k : ℝ)) := by
      have : ε₀ / (32 * (k : ℝ)) + ε₀ / (32 * (k : ℝ)) = ε₀ / (16 * (k : ℝ)) := by ring
      linarith
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have heq : 2 * (k : ℝ) * (ε₀ / (16 * (k : ℝ))) = ε₀ / 8 := by field_simp; ring
    linarith
  have hg4_eq : 4 * (Fintype.card V : ℝ) * g = ε₀ * Tmin / (16 * (k : ℝ)) := by
    have hnR : (Fintype.card V : ℝ) ≠ 0 := by positivity
    have hkR : (k : ℝ) ≠ 0 := by positivity
    dsimp only [g, n]; field_simp; ring
  have hg8_eq : 8 * (k : ℝ) * (Fintype.card V : ℝ) * g = ε₀ * Tmin / 8 := by
    have hnR : (Fintype.card V : ℝ) ≠ 0 := by positivity
    have hkR : (k : ℝ) ≠ 0 := by positivity
    dsimp only [g, n]; field_simp; ring
  have hgΔ_eq : g * (((4 ^ D : ℕ) : ℝ) * Δ) = ε₀ * Tmin / (16 * (k : ℝ)) := by
    dsimp only [Δ]; field_simp
  have hB_ge : 2 * Tmax / (g * Δ) ≤ (B : ℝ) := by
    have h1 : (Nat.ceil (2 * Tmax / (g * Δ)) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * Tmax / (g * Δ)) ≤ B by dsimp [B]; omega)
    exact (Nat.le_ceil _).trans h1
  have hcomp := euclideanCluster_complete ι hiso s hk_pos inst hε₀_pos hε₀_le hTmin_pos hTmin_le
    hTmax_ge hg_pos hg4_eq hD1 (fun v hv ↦ hD_sub ▸ gxCoord_lt hg_pos hv.1)
    (fun v hv ↦ hD_sub ▸ gyCoord_lt hg_pos hv.2) hR2 hm1 harora_fac hΔ_pos hgΔ_eq hB_ge
  have hsound := euclideanCluster_sound ι hinj hiso s hk_pos inst (D := D) (R := R) (m := m)
    (Δ := Δ) (B := B) hε₀_pos hTmin_le hTmax_pos.le hg_pos hg8_eq
  refine ⟨if h : ∃ ep a b st, EuclidRootSpec ι s inst ε₀ Tmax g Δ D R m B ep a b st then
      some (Classical.choose (hsound h)) else none,
    fun hfeas ↦ by simp [hcomp hfeas], fun σ hsol ↦ ?_⟩
  split_ifs at hsol with hex
  injection hsol with hσ; subst hσ
  exact Classical.choose_spec (hsound hex)

/-- **Bounded-Ratio Euclidean Cluster Solver (`main.tex:507-510`)**:
Solves every positive-deadline cluster instance on any subset `S ⊆ P` containing `s0` within
factor `1 + min ε 1 / 2` via shifted quadtree dynamic programming. -/
noncomputable def euclideanClusterSolver (P : Finset (EuclideanSpace ℝ (Fin 2))) (s0 : ↥P)
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) : BoundedClusterSolver ↥P s0 M ε where
  solve S hs k _ inst := by
    classical
    exact if hk0 : k = 0 then some (shortcutWalk [⟨s0, hs⟩] rfl)
    else if hpos : ∀ r : Fin k, 0 < inst.deadlines r then
      Classical.choose (euclideanClusterCore (V := ↥S) (fun v ↦ v.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (fun _ _ ↦ rfl)
        ⟨s0, hs⟩ (Nat.pos_of_ne_zero hk0) hε inst hpos)
    else none
  complete S hs k _ inst hpos _ hfeas := by
    classical
    split_ifs with hk0
    · simp
    · exact (Classical.choose_spec (euclideanClusterCore (V := ↥S) (fun v ↦ v.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (fun _ _ ↦ rfl)
        ⟨s0, hs⟩ (Nat.pos_of_ne_zero hk0) hε inst hpos)).1 hfeas
  sound S hs k _ inst σ hpos _ hsol := by
    classical
    split_ifs at hsol with hk0
    · intro i; exact Fin.elim0 (hk0 ▸ i)
    · exact (Classical.choose_spec (euclideanClusterCore (V := ↥S) (fun v ↦ v.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (fun _ _ ↦ rfl)
        ⟨s0, hs⟩ (Nat.pos_of_ne_zero hk0) hε inst hpos)).2 σ hsol

/-- **Lemma `segTSP` on the Euclidean Plane (`main.tex:501-510`)**:
Unconditional `(1 + ε)`-approximate `SegmentedTSPSolver` on any finite planar point set
`P : Finset (EuclideanSpace ℝ (Fin 2))` with arbitrary deadline aspect ratios, obtained by
composing `euclideanClusterSolver` with `segmentedTSPSolver_of_clusterSolver`. -/
noncomputable def euclideanSegmentedTSPSolver (P : Finset (EuclideanSpace ℝ (Fin 2))) (s0 : ↥P)
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) : SegmentedTSPSolver ↥P s0 M (1 + ε) :=
  segmentedTSPSolver_of_clusterSolver hε (euclideanClusterSolver P s0 M hε)

/-- **Corollary `thm:PTAS` on the Euclidean Plane (`main.tex:407-410, 501-510`)**:
For every finite planar point set `P : Finset (EuclideanSpace ℝ (Fin 2))`, origin `s : ↥P`,
every `1 ≤ p ≤ ∞`, and every `ε > 0`, there is a route `σ` on `↥P` achieving
`lpCost p σ ≤ (1 + ε) * optLp p s`. -/
theorem corollary_PTAS_euclideanPlane (P : Finset (EuclideanSpace ℝ (Fin 2))) (s : ↥P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Route ↥P s, lpCost p σ ≤ (1 + ε) * optLp p s := by
  classical
  let ε' := reductionEps ε
  have hε' : 0 < ε' := reductionEps_pos hε
  let solver := euclideanSegmentedTSPSolver P s (reductionNumSegments p ε') hε'
  obtain ⟨σ, hσ⟩ := theorem_reduction_approx hε' (by linarith : 0 < 1 + ε') solver
  refine ⟨σ, hσ.trans ?_⟩
  have hsq : (1 + ε') * (1 + ε') ≤ 1 + ε := by
    rw [← sq]; exact one_add_reductionEps_sq_le hε
  exact mul_le_mul_of_nonneg_right hsq (optLp_nonneg p s)

end EuclideanClusterPTAS

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate 4-point unit-square witness for `corollary_PTAS_euclideanPlane` (`p = 2`,
`ε = 1/2`, `|P| = 4`). -/
theorem witness_PTAS_euclideanPlane_fourPoints :
    let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {mkPt 0 0, mkPt 1 0, mkPt 1 1, mkPt 0 1}
    P.card = 4 ∧
    ∃ σ : Route ↥P ⟨mkPt 0 0, by simp [P]⟩,
      lpCost 2 σ ≤ (1 + (1 / 2 : ℝ)) * optLp 2 (⟨mkPt 0 0, by simp [P]⟩ : ↥P) := by
  intro P
  have h01 : mkPt 0 0 ≠ mkPt 1 0 := fun h ↦ by
    have := congrArg ptX h; norm_num at this
  have h02 : mkPt 0 0 ≠ mkPt 1 1 := fun h ↦ by
    have := congrArg ptX h; norm_num at this
  have h03 : mkPt 0 0 ≠ mkPt 0 1 := fun h ↦ by
    have := congrArg ptY h; norm_num at this
  have h12 : mkPt 1 0 ≠ mkPt 1 1 := fun h ↦ by
    have := congrArg ptY h; norm_num at this
  have h13 : mkPt 1 0 ≠ mkPt 0 1 := fun h ↦ by
    have := congrArg ptX h; norm_num at this
  have h23 : mkPt 1 1 ≠ mkPt 0 1 := fun h ↦ by
    have := congrArg ptX h; norm_num at this
  have hcard : P.card = 4 := by
    dsimp only [P]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ⟨hcard, corollary_PTAS_euclideanPlane P ⟨mkPt 0 0, by simp [P]⟩ (p := 2) (ε := 1 / 2)
    (by norm_num)⟩

/-- Non-degenerate 4-vertex weighted-tree witness for `corollary_PTAS_weightedTrees` (`p = 2`,
`ε = 1/2`, `|V| = 4`). -/
theorem witness_PTAS_weightedTrees_pathFour :
    let hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
    let w : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let hw : ∀ e, 0 ≤ w e := fun _ ↦ zero_le_one
    Fintype.card (TreePt (SimpleGraph.pathGraph 4) hT w hw) = 4 ∧
    ∃ σ : Route (TreePt (SimpleGraph.pathGraph 4) hT w hw) ⟨0⟩,
      lpCost 2 σ ≤ (1 + (1 / 2 : ℝ)) *
        optLp 2 (⟨0⟩ : TreePt (SimpleGraph.pathGraph 4) hT w hw) := by
  intro hT w hw
  have hcard : Fintype.card (TreePt (SimpleGraph.pathGraph 4) hT w hw) = 4 := by
    have heq : TreePt (SimpleGraph.pathGraph 4) hT w hw ≃ Fin 4 :=
      { toFun := TreePt.val
        invFun := TreePt.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ⟨hcard, corollary_PTAS_weightedTrees (hT := hT) (w := w) (hw := hw) ⟨0⟩ (p := 2)
    (ε := 1 / 2) (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2107_10454

end
