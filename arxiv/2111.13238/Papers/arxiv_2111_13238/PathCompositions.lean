module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13238.CenterShift
public import Papers.arxiv_2111_13238.PartitionGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Integer-Composition Partition-Paths and Center-Shift Formulas

This module formalizes the integer-composition path-partition results in Section 6 of
Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz, *Quasi-Isometric Graph Simplifications*
(`arXiv:2111.13238`).

## Main definitions

- `compCenterIndices`, `compCenterSum`, `compLeftSum`, `compRightSum`: center-indices, center-sum
  `σ`, left-sum `λ`, and right-sum `ρ` of an integer composition (Definition 6.7).
- `compPrefix`, `compBlock`, `pathPartitionOfComp`, `pathPartitionOfCompIso`: the partition-path
  of `SimpleGraph.pathGraph (∑ i, w i)` represented by a positive integer composition
  `w : Fin k → ℕ`, together with its graph isomorphism to `SimpleGraph.pathGraph k`.

## Main results

- `mem_center_pathGraph_iff`: exact characterization of the center of `SimpleGraph.pathGraph n`.
- `centerShift_pathPartitionOfComp`: exact center-shift formula for integer-composition
  partition-paths (Lemma 6.8).
- `example_comp_332231`: concrete verification of the composition `w = 332231` on `P_14`
  (Section 6 Example, lines 791–795).
- `exists_tree_partition_centerShift_eq`: for every `k : ℕ`, there exists a finite tree and
  partition with center-shift `k` (Example 6.1).
-/

public section

namespace Papers.arxiv_2111_13238

section IntegerCompositions

/-- Exact characterization of the center of `SimpleGraph.pathGraph n` for `n > 0`:
`x ∈ (pathGraph n).center ↔ x.val = (n - 1) / 2 ∨ x.val = n / 2`. -/
theorem mem_center_pathGraph_iff {n : ℕ} (hn : 0 < n) (x : Fin n) :
    x ∈ (SimpleGraph.pathGraph n).center ↔ x.val = (n - 1) / 2 ∨ x.val = n / 2 := by
  let G := SimpleGraph.pathGraph n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hT : G.IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  let h0 : Fin n := ⟨0, hn⟩
  let hlast : Fin n := ⟨n - 1, by omega⟩
  have hdiam : G.diam = n - 1 := by
    have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
    apply le_antisymm
    · rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne,
        SimpleGraph.ediam_le_iff]
      intro u v
      rw [← (hG u v).coe_dist_eq_edist, Nat.cast_le, dist_pathGraph_eq]
      omega
    · have hd : G.dist h0 hlast = n - 1 := by
        rw [dist_pathGraph_eq]
        dsimp only [h0, hlast]
        omega
      rw [← hd]
      exact SimpleGraph.dist_le_diam hne
  have hecc : ∀ v : Fin n, (G.eccent v).toNat = max v.val (n - 1 - v.val) := by
    intro v
    have h0last : G.dist h0 hlast = G.diam := by
      rw [hdiam, dist_pathGraph_eq]
      dsimp only [h0, hlast]
      omega
    rw [tree_toNat_eccent_eq_max_dist_diam hT h0last v, dist_pathGraph_eq, dist_pathGraph_eq]
    dsimp only [h0, hlast]
    omega
  rw [tree_mem_center_iff_two_mul_eccent_le hT x, hecc x, hdiam]
  omega

/-- **Definition 6.7** (Center-indices): the `0`-indexed center-indices of an integer composition
of length `k` (`{(k-1)/2}` for odd `k`, `{(k-1)/2, k/2}` for even `k`, corresponding to `1`-indexed
`{(k+1)/2}` and `{k/2, k/2+1}`). -/
def compCenterIndices (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ i.val = (k - 1) / 2 ∨ i.val = k / 2

/-- **Definition 6.7** (Center-sum `σ`): sum of parts over the center-indices of `w`. -/
def compCenterSum {k : ℕ} (w : Fin k → ℕ) : ℕ :=
  ∑ i ∈ compCenterIndices k, w i

/-- **Definition 6.7** (Left-sum `λ`): sum of parts strictly to the left of all center-indices. -/
def compLeftSum {k : ℕ} (w : Fin k → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < (k - 1) / 2), w i

/-- **Definition 6.7** (Right-sum `ρ`): sum of parts strictly to the right of all center-indices. -/
def compRightSum {k : ℕ} (w : Fin k → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k / 2 < i.val), w i

/-- Prefix sum `compPrefix w j = ∑_{i < j} w i` of an integer composition `w : Fin k → ℕ`. -/
def compPrefix {k : ℕ} (w : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j), w i

private theorem compPrefix_zero {k : ℕ} (w : Fin k → ℕ) : compPrefix w 0 = 0 := by
  simp [compPrefix]

private theorem compPrefix_end {k : ℕ} (w : Fin k → ℕ) : compPrefix w k = ∑ i : Fin k, w i := by
  unfold compPrefix
  congr 1
  ext i
  simp

private theorem compPrefix_succ {k : ℕ} (w : Fin k → ℕ) {j : ℕ} (hj : j < k) :
    compPrefix w (j + 1) = compPrefix w j + w ⟨j, hj⟩ := by
  unfold compPrefix
  have hset : Finset.univ.filter (fun i : Fin k ↦ i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin k ↦ i.val < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  omega

private theorem compPrefix_mono {k : ℕ} (w : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) :
    compPrefix w a ≤ compPrefix w b := by
  unfold compPrefix
  exact Finset.sum_le_sum_of_subset fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

private theorem compPrefix_lt_of_lt {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i)
    {a b : ℕ} (hab : a < b) (hb : b ≤ k) :
    compPrefix w a < compPrefix w b := by
  have h1 : compPrefix w (a + 1) = compPrefix w a + w ⟨a, by omega⟩ :=
    compPrefix_succ w (by omega)
  have h2 : compPrefix w (a + 1) ≤ compPrefix w b := compPrefix_mono w (by omega)
  have hpos := hw ⟨a, by omega⟩
  omega

private theorem compSums_add_eq {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) :
    compLeftSum w + compCenterSum w + compRightSum w = ∑ i : Fin k, w i := by
  unfold compLeftSum compCenterSum compRightSum compCenterIndices
  let L := Finset.univ.filter (fun i : Fin k ↦ i.val < (k - 1) / 2)
  let C := Finset.univ.filter (fun i : Fin k ↦ i.val = (k - 1) / 2 ∨ i.val = k / 2)
  let R := Finset.univ.filter (fun i : Fin k ↦ k / 2 < i.val)
  have hLC : Disjoint L C := by
    rw [Finset.disjoint_left]
    intro i hiL hiC
    simp only [L, C, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiC
    omega
  have hLCR : Disjoint (L ∪ C) R := by
    rw [Finset.disjoint_left]
    intro i hiLC hiR
    simp only [L, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hiLC hiR
    omega
  have hunion : (L ∪ C) ∪ R = Finset.univ := by
    ext i
    simp only [L, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  change ∑ i ∈ L, w i + ∑ i ∈ C, w i + ∑ i ∈ R, w i = _
  rw [← Finset.sum_union hLC, ← Finset.sum_union hLCR, hunion]

private theorem compLeftSum_add_compCenterSum {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) :
    compLeftSum w + compCenterSum w = compPrefix w (k / 2 + 1) := by
  unfold compLeftSum compCenterSum compCenterIndices compPrefix
  let L := Finset.univ.filter (fun i : Fin k ↦ i.val < (k - 1) / 2)
  let C := Finset.univ.filter (fun i : Fin k ↦ i.val = (k - 1) / 2 ∨ i.val = k / 2)
  have hLC : Disjoint L C := by
    rw [Finset.disjoint_left]
    intro i hiL hiC
    simp only [L, C, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiC
    omega
  have hunion : L ∪ C = Finset.univ.filter (fun i : Fin k ↦ i.val < k / 2 + 1) := by
    ext i
    simp only [L, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  change ∑ i ∈ L, w i + ∑ i ∈ C, w i = _
  rw [← Finset.sum_union hLC, hunion]

/-- Helper: every vertex `x : Fin (∑ i, w i)` belongs to a unique block `j : Fin k` with
`compPrefix w j ≤ x.val < compPrefix w (j + 1)`. -/
private theorem existsUnique_compBlock {k : ℕ} (w : Fin k → ℕ)
    (x : Fin (∑ i : Fin k, w i)) :
    ∃! j : Fin k, compPrefix w j.val ≤ x.val ∧ x.val < compPrefix w (j.val + 1) := by
  have hex : ∃ j : Fin k, compPrefix w j.val ≤ x.val ∧ x.val < compPrefix w (j.val + 1) := by
    suffices h : ∀ m ≤ k, x.val < compPrefix w m →
        ∃ j : Fin k, j.val < m ∧ compPrefix w j.val ≤ x.val ∧ x.val < compPrefix w (j.val + 1) by
      obtain ⟨j, -, hj⟩ := h k le_rfl (by rw [compPrefix_end]; exact x.isLt)
      exact ⟨j, hj⟩
    intro m
    induction m with
    | zero =>
      intro _ hlt
      rw [compPrefix_zero] at hlt
      omega
    | succ t ih =>
      intro ht hlt
      by_cases hle : compPrefix w t ≤ x.val
      · exact ⟨⟨t, by omega⟩, by dsimp only; omega, hle, hlt⟩
      · obtain ⟨j, hjt, hj⟩ := ih (by omega) (by omega)
        exact ⟨j, by omega, hj⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmono : compPrefix w (j'.val + 1) ≤ compPrefix w j.val := compPrefix_mono w (by omega)
    omega
  · have hmono : compPrefix w (j.val + 1) ≤ compPrefix w j'.val := compPrefix_mono w (by omega)
    omega

/-- Block index `compBlock hw x : Fin k` of a vertex `x` in the composition partition of
`pathGraph (∑ i, w i)`. -/
noncomputable def compBlock {k : ℕ} {w : Fin k → ℕ} (_hw : ∀ i, 0 < w i)
    (x : Fin (∑ i : Fin k, w i)) : Fin k :=
  (existsUnique_compBlock w x).choose

/-- Specification of `compBlock hw x`. -/
theorem compBlock_spec {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i)
    (x : Fin (∑ i : Fin k, w i)) :
    compPrefix w (compBlock hw x).val ≤ x.val ∧
    x.val < compPrefix w ((compBlock hw x).val + 1) :=
  (existsUnique_compBlock w x).choose_spec.1

/-- Equality characterization for `compBlock hw x`. -/
theorem compBlock_eq_iff {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i)
    (x : Fin (∑ i : Fin k, w i)) (j : Fin k) :
    compBlock hw x = j ↔ compPrefix w j.val ≤ x.val ∧ x.val < compPrefix w (j.val + 1) := by
  constructor
  · rintro rfl
    exact compBlock_spec hw x
  · intro h
    exact ((existsUnique_compBlock w x).choose_spec.2 j h).symm

/-- **Definition 6.7**: the partition-path of `SimpleGraph.pathGraph (∑ i, w i)` represented by a
positive integer composition `w : Fin k → ℕ`. -/
noncomputable def pathPartitionOfComp {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    GraphPartition (SimpleGraph.pathGraph (∑ i : Fin k, w i)) where
  toSetoid := Setoid.ker (compBlock hw)
  connected_classes := by
    intro v
    have hv_in : v ∈ {x | (Setoid.ker (compBlock hw)).r x v} := rfl
    have : Nonempty {x // x ∈ {x | (Setoid.ker (compBlock hw)).r x v}} := ⟨⟨v, hv_in⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    set j := compBlock hw v
    have hstep : ∀ (x y : {z // z ∈ {z | (Setoid.ker (compBlock hw)).r z v}}),
        x.1.val ≤ y.1.val →
        ((SimpleGraph.pathGraph (∑ i : Fin k, w i)).induce
          {z | (Setoid.ker (compBlock hw)).r z v}).Reachable x y := by
      intro x y hle
      suffices h : ∀ (d : ℕ)
          (x y : {z // z ∈ {z | (Setoid.ker (compBlock hw)).r z v}}),
          y.1.val - x.1.val = d → x.1.val ≤ y.1.val →
          ((SimpleGraph.pathGraph (∑ i : Fin k, w i)).induce
            {z | (Setoid.ker (compBlock hw)).r z v}).Reachable x y by
        exact h (y.1.val - x.1.val) x y rfl hle
      intro d
      induction d with
      | zero =>
        intro x y hd hle'
        have heq : x = y := Subtype.ext (Fin.ext (by omega))
        rw [heq]
      | succ m ih =>
        intro x y hd hle'
        have hx_spec := (compBlock_eq_iff hw x.1 j).mp x.2
        have hy_spec := (compBlock_eq_iff hw y.1 j).mp y.2
        let next : Fin (∑ i : Fin k, w i) := ⟨x.1.val + 1, by omega⟩
        have hnext_mem : next ∈ {z | (Setoid.ker (compBlock hw)).r z v} :=
          (compBlock_eq_iff hw next j).mpr ⟨by dsimp [next]; omega, by dsimp [next]; omega⟩
        have hadj : ((SimpleGraph.pathGraph (∑ i : Fin k, w i)).induce
            {z | (Setoid.ker (compBlock hw)).r z v}).Adj x ⟨next, hnext_mem⟩ := by
          change (SimpleGraph.pathGraph (∑ i : Fin k, w i)).Adj x.1 next
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl rfl
        exact hadj.reachable.trans
          (ih ⟨next, hnext_mem⟩ y (by dsimp [next]; omega) (by dsimp [next]; omega))
    rcases le_total a.1.val b.1.val with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

/-- Equality of projections in `pathPartitionOfComp hw` is equality of `compBlock`. -/
theorem pathPartitionOfComp_proj_eq_iff {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i)
    (x y : Fin (∑ i : Fin k, w i)) :
    (pathPartitionOfComp hw).proj x = (pathPartitionOfComp hw).proj y ↔
      compBlock hw x = compBlock hw y :=
  (pathPartitionOfComp hw).proj_eq_iff

/-- The partition-graph of `pathPartitionOfComp hw` is graph-isomorphic to `pathGraph k`. -/
noncomputable def pathPartitionOfCompIso {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    (pathPartitionOfComp hw).partitionGraph ≃g SimpleGraph.pathGraph k := by
  let P := pathPartitionOfComp hw
  have hsurj : Function.Surjective (compBlock hw) := by
    intro j
    have hpos := hw j
    have hlt : compPrefix w j.val < ∑ i : Fin k, w i := by
      have h1 : compPrefix w (j.val + 1) = compPrefix w j.val + w j := compPrefix_succ w j.isLt
      have h2 : compPrefix w (j.val + 1) ≤ compPrefix w k := compPrefix_mono w (by omega)
      rw [compPrefix_end] at h2
      omega
    refine ⟨⟨compPrefix w j.val, hlt⟩, (compBlock_eq_iff hw _ j).mpr ⟨le_rfl, ?_⟩⟩
    rw [compPrefix_succ w j.isLt]
    simp only [Fin.eta]
    omega
  let toFun : Quotient P.toSetoid → Fin k := Quotient.lift (compBlock hw) fun _ _ h ↦ h
  have htoFun_proj : ∀ x : Fin (∑ i : Fin k, w i), toFun (P.proj x) = compBlock hw x := by
    intro x
    rw [P.proj_eq_mk]
    rfl
  have hinj : Function.Injective toFun := by
    intro X Y hXY
    obtain ⟨x, rfl⟩ := P.proj_surjective X
    obtain ⟨y, rfl⟩ := P.proj_surjective Y
    rw [htoFun_proj, htoFun_proj] at hXY
    exact (pathPartitionOfComp_proj_eq_iff hw x y).mpr hXY
  have htoSurj : Function.Surjective toFun := by
    intro j
    obtain ⟨x, hx⟩ := hsurj j
    exact ⟨P.proj x, (htoFun_proj x).trans hx⟩
  refine
    { toEquiv := Equiv.ofBijective toFun ⟨hinj, htoSurj⟩
      map_rel_iff' := by
        intro X Y
        obtain ⟨x, rfl⟩ := P.proj_surjective X
        obtain ⟨y, rfl⟩ := P.proj_surjective Y
        change (SimpleGraph.pathGraph k).Adj (toFun (P.proj x)) (toFun (P.proj y)) ↔
          P.partitionGraph.Adj (P.proj x) (P.proj y)
        rw [htoFun_proj, htoFun_proj, SimpleGraph.pathGraph_adj, P.partitionGraph_adj_iff]
        constructor
        · intro hadj
          have hne : P.proj x ≠ P.proj y := by
            intro heq
            have hblk := (pathPartitionOfComp_proj_eq_iff hw x y).mp heq
            rw [hblk] at hadj
            omega
          refine ⟨hne, ?_⟩
          rcases hadj with hlt | hgt
          · set a := compBlock hw x
            set b := compBlock hw y
            have ha1 : compPrefix w (a.val + 1) = compPrefix w a.val + w a :=
              compPrefix_succ w a.isLt
            have hba : compPrefix w b.val = compPrefix w (a.val + 1) := by rw [← hlt]
            have hpos_a := hw a
            have hpos_b := hw b
            have hb_end : compPrefix w (b.val + 1) ≤ ∑ i : Fin k, w i := by
              rw [← compPrefix_end]
              exact compPrefix_mono w (by omega)
            have hb_succ : compPrefix w (b.val + 1) = compPrefix w b.val + w b :=
              compPrefix_succ w b.isLt
            let u : Fin (∑ i : Fin k, w i) := ⟨compPrefix w (a.val + 1) - 1, by omega⟩
            let v : Fin (∑ i : Fin k, w i) := ⟨compPrefix w (a.val + 1), by omega⟩
            refine ⟨u, ?_, v, ?_, ?_⟩
            · rw [P.mem_superVertex_iff, pathPartitionOfComp_proj_eq_iff]
              exact (compBlock_eq_iff hw u a).mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩
            · rw [P.mem_superVertex_iff, pathPartitionOfComp_proj_eq_iff]
              exact (compBlock_eq_iff hw v b).mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
            · rw [SimpleGraph.pathGraph_adj]
              left
              dsimp [u, v]
              omega
          · set a := compBlock hw x
            set b := compBlock hw y
            have hb1 : compPrefix w (b.val + 1) = compPrefix w b.val + w b :=
              compPrefix_succ w b.isLt
            have hab : compPrefix w a.val = compPrefix w (b.val + 1) := by rw [← hgt]
            have hpos_a := hw a
            have hpos_b := hw b
            have ha_end : compPrefix w (a.val + 1) ≤ ∑ i : Fin k, w i := by
              rw [← compPrefix_end]
              exact compPrefix_mono w (by omega)
            have ha_succ : compPrefix w (a.val + 1) = compPrefix w a.val + w a :=
              compPrefix_succ w a.isLt
            let u : Fin (∑ i : Fin k, w i) := ⟨compPrefix w (b.val + 1), by omega⟩
            let v : Fin (∑ i : Fin k, w i) := ⟨compPrefix w (b.val + 1) - 1, by omega⟩
            refine ⟨u, ?_, v, ?_, ?_⟩
            · rw [P.mem_superVertex_iff, pathPartitionOfComp_proj_eq_iff]
              exact (compBlock_eq_iff hw u a).mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩
            · rw [P.mem_superVertex_iff, pathPartitionOfComp_proj_eq_iff]
              exact (compBlock_eq_iff hw v b).mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
            · rw [SimpleGraph.pathGraph_adj]
              right
              dsimp [u, v]
              omega
        · rintro ⟨hne, u, hu, v, hv, huv⟩
          have hux : compBlock hw u = compBlock hw x :=
            (pathPartitionOfComp_proj_eq_iff hw u x).mp (P.mem_superVertex_iff.mp hu)
          have hvy : compBlock hw v = compBlock hw y :=
            (pathPartitionOfComp_proj_eq_iff hw v y).mp (P.mem_superVertex_iff.mp hv)
          rw [← hux, ← hvy]
          have hne_blk : compBlock hw u ≠ compBlock hw v := by
            intro heq
            exact hne ((pathPartitionOfComp_proj_eq_iff hw x y).mpr
              (hux.symm.trans (heq.trans hvy)))
          have hu_s := compBlock_spec hw u
          have hv_s := compBlock_spec hw v
          rw [SimpleGraph.pathGraph_adj] at huv
          rcases huv with hlt | hgt
          · left
            have hle : (compBlock hw u).val < (compBlock hw v).val := by
              by_contra hge
              have hge' : (compBlock hw v).val + 1 ≤ (compBlock hw u).val := by
                have := Fin.val_ne_of_ne hne_blk
                omega
              have hmono := compPrefix_mono w hge'
              omega
            by_contra hne_succ
            have hlt2 : (compBlock hw u).val + 1 < (compBlock hw v).val := by omega
            have hstrict := compPrefix_lt_of_lt hw hlt2 (compBlock hw v).isLt.le
            omega
          · right
            have hle : (compBlock hw v).val < (compBlock hw u).val := by
              by_contra hge
              have hge' : (compBlock hw u).val + 1 ≤ (compBlock hw v).val := by
                have := Fin.val_ne_of_ne hne_blk
                omega
              have hmono := compPrefix_mono w hge'
              omega
            by_contra hne_succ
            have hlt2 : (compBlock hw v).val + 1 < (compBlock hw u).val := by omega
            have hstrict := compPrefix_lt_of_lt hw hlt2 (compBlock hw u).isLt.le
            omega }

/-- Evaluation of `pathPartitionOfCompIso hw` on projected vertices. -/
theorem pathPartitionOfCompIso_proj {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i)
    (x : Fin (∑ i : Fin k, w i)) :
    pathPartitionOfCompIso hw ((pathPartitionOfComp hw).proj x) = compBlock hw x := by
  rw [(pathPartitionOfComp hw).proj_eq_mk]
  rfl

/-- Helper: graph isomorphisms preserve `SimpleGraph.center`. -/
private theorem mem_center_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    v ∈ G.center ↔ e v ∈ H.center := by
  have hedist : ∀ a b : V, H.edist (e a) (e b) = G.edist a b := by
    intro a b
    have h1 : H.edist (e a) (e b) ≤ G.edist a b :=
      SimpleGraph.Hom.edist_le e.toHom (u := a) (v := b)
    have h2 : G.edist (e.symm (e a)) (e.symm (e b)) ≤ H.edist (e a) (e b) :=
      SimpleGraph.Hom.edist_le e.symm.toHom (u := e a) (v := e b)
    rw [e.symm_apply_apply, e.symm_apply_apply] at h2
    exact le_antisymm h1 h2
  have hecc : ∀ a : V, H.eccent (e a) = G.eccent a := by
    intro a
    simp only [SimpleGraph.eccent]
    rw [← e.toEquiv.iSup_comp]
    refine iSup_congr fun b ↦ hedist a b
  have hrad : H.radius = G.radius := by
    simp only [SimpleGraph.radius]
    rw [← e.toEquiv.iInf_comp]
    refine iInf_congr fun a ↦ hecc a
  simp only [SimpleGraph.mem_center_iff, hecc, hrad]

/-- **Lemma 6.8**: for any positive integer composition
`w : Fin k → ℕ` (`0 < k`) representing the partition-path `P = pathPartitionOfComp hw` of
`P_n` (`n = ∑ i, w i`), letting `σ = compCenterSum w`, `λ = compLeftSum w`, and
`ρ = compRightSum w`, the center-shift is `0` if `|λ - ρ| ≤ σ` and
`(|λ - ρ| - σ + 1) / 2` (i.e., `⌈(|λ - ρ| - σ) / 2⌉`) otherwise. -/
theorem centerShift_pathPartitionOfComp {k : ℕ} (hk : 0 < k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) :
    let n := ∑ i : Fin k, w i
    let P := pathPartitionOfComp hw
    let σ := compCenterSum w
    let lam := compLeftSum w
    let rho := compRightSum w
    let δ := Int.natAbs ((lam : ℤ) - (rho : ℤ))
    centerShift (SimpleGraph.pathGraph n) P.partitionGraph P.proj =
      if δ ≤ σ then 0 else (δ - σ + 1) / 2 := by
  intro n P σ lam rho δ
  have hsum : lam + σ + rho = n := compSums_add_eq hk w
  have hσ_pos : 0 < σ := by
    have hk_mem : ⟨k / 2, by omega⟩ ∈ compCenterIndices k := by
      simp [compCenterIndices]
    have hle : w ⟨k / 2, by omega⟩ ≤ σ :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_mem
    have hpos := hw ⟨k / 2, by omega⟩
    omega
  have hn_pos : 0 < n := by omega
  have hG : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hpre : P.proj ⁻¹' P.partitionGraph.center =
      {x : Fin n | lam ≤ x.val ∧ x.val < lam + σ} := by
    ext x
    rw [Set.mem_preimage, mem_center_iff_of_iso (pathPartitionOfCompIso hw),
      mem_center_pathGraph_iff hk, pathPartitionOfCompIso_proj hw x, Set.mem_ofPred_eq]
    have hspec := compBlock_spec hw x
    have hlam : compPrefix w ((k - 1) / 2) = lam := rfl
    have hlamσ : compPrefix w (k / 2 + 1) = lam + σ :=
      (compLeftSum_add_compCenterSum hk w).symm
    constructor
    · intro hblk
      have hlo : compPrefix w ((k - 1) / 2) ≤ compPrefix w (compBlock hw x).val :=
        compPrefix_mono w (by omega)
      have hhi : compPrefix w ((compBlock hw x).val + 1) ≤ compPrefix w (k / 2 + 1) :=
        compPrefix_mono w (by omega)
      omega
    · intro hx
      by_contra hnot
      rcases lt_or_gt_of_ne (show (compBlock hw x).val ≠ (k - 1) / 2 by omega) with hlt | hgt
      · have hhi : compPrefix w ((compBlock hw x).val + 1) ≤ compPrefix w ((k - 1) / 2) :=
          compPrefix_mono w (by omega)
        omega
      · have hlo : compPrefix w (k / 2 + 1) ≤ compPrefix w (compBlock hw x).val :=
          compPrefix_mono w (by omega)
        omega
  have hpre_ne : (P.proj ⁻¹' P.partitionGraph.center).Nonempty := by
    rw [hpre]
    refine ⟨⟨lam, by omega⟩, ?_⟩
    rw [Set.mem_ofPred_eq]
    dsimp only
    omega
  have hC_ne : (SimpleGraph.pathGraph n).center.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    exact (SimpleGraph.pathGraph n).center_nonempty
  rw [centerShift_eq]
  split_ifs with hle
  · rw [setDist_eq_zero_iff_nonempty_inter hG hC_ne hpre_ne, hpre]
    rcases le_total lam rho with hlr | hrl
    · refine ⟨⟨(n - 1) / 2, by omega⟩, (mem_center_pathGraph_iff hn_pos _).mpr (Or.inl rfl), ?_⟩
      rw [Set.mem_ofPred_eq]
      dsimp only
      omega
    · refine ⟨⟨n / 2, by omega⟩, (mem_center_pathGraph_iff hn_pos _).mpr (Or.inr rfl), ?_⟩
      rw [Set.mem_ofPred_eq]
      dsimp only
      omega
  · apply le_antisymm
    · rcases le_total lam rho with hlr | hrl
      · have hc : (⟨(n - 1) / 2, by omega⟩ : Fin n) ∈ (SimpleGraph.pathGraph n).center :=
          (mem_center_pathGraph_iff hn_pos _).mpr (Or.inl rfl)
        have hx : (⟨lam + σ - 1, by omega⟩ : Fin n) ∈ P.proj ⁻¹' P.partitionGraph.center := by
          rw [hpre, Set.mem_ofPred_eq]
          dsimp only
          omega
        have hdist := setDist_le_dist_of_connected hG hc hx
        rw [dist_pathGraph_eq] at hdist
        dsimp only at hdist
        omega
      · have hc : (⟨n / 2, by omega⟩ : Fin n) ∈ (SimpleGraph.pathGraph n).center :=
          (mem_center_pathGraph_iff hn_pos _).mpr (Or.inr rfl)
        have hx : (⟨lam, by omega⟩ : Fin n) ∈ P.proj ⁻¹' P.partitionGraph.center := by
          rw [hpre, Set.mem_ofPred_eq]
          dsimp only
          omega
        have hdist := setDist_le_dist_of_connected hG hc hx
        rw [dist_pathGraph_eq] at hdist
        dsimp only at hdist
        omega
    · obtain ⟨c, hc, x, hx, hdist⟩ := exists_dist_eq_setDist_of_connected hG hC_ne hpre_ne
      rw [mem_center_pathGraph_iff hn_pos] at hc
      rw [hpre, Set.mem_ofPred_eq] at hx
      rw [← hdist, dist_pathGraph_eq]
      omega

/-- **Section 6 Example** (lines 791–795): the integer composition `w = 332231` on `P_14` has
center-sum `σ = 4`, left-sum `λ = 6`, right-sum `ρ = 4`, and center-shift `0`. -/
theorem example_comp_332231 :
    let w : Fin 6 → ℕ := ![3, 3, 2, 2, 3, 1]
    have hw : ∀ i, 0 < w i := by decide
    (∑ i : Fin 6, w i) = 14 ∧
    compCenterSum w = 4 ∧ compLeftSum w = 6 ∧ compRightSum w = 4 ∧
    centerShift (SimpleGraph.pathGraph (∑ i : Fin 6, w i))
      (pathPartitionOfComp hw).partitionGraph (pathPartitionOfComp hw).proj = 0 := by
  intro w hw
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [centerShift_pathPartitionOfComp (by omega) hw]
  have hσ : compCenterSum w = 4 := by decide
  have hlam : compLeftSum w = 6 := by decide
  have hrho : compRightSum w = 4 := by decide
  rw [hσ, hlam, hrho]
  decide

/-- **Example 6.1**: for every non-negative integer `k`, there exists a finite
tree `T` and a partition `P` of `T` whose center-shift equals `k`. -/
theorem exists_tree_partition_centerShift_eq (k : ℕ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (P : GraphPartition T),
      T.IsTree ∧ centerShift T P.partitionGraph P.proj = k := by
  let w : Fin (2 * k + 1) → ℕ := fun i ↦ if i.val < k then 3 else 1
  have hw : ∀ i : Fin (2 * k + 1), 0 < w i := fun i ↦ by
    dsimp only [w]
    split_ifs <;> omega
  let n := ∑ i : Fin (2 * k + 1), w i
  have hσ : compCenterSum w = 1 := by
    unfold compCenterSum compCenterIndices
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
        i.val = (2 * k + 1 - 1) / 2 ∨ i.val = (2 * k + 1) / 2) = {⟨k, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    simp [w]
  have hlam : compLeftSum w = 3 * k := by
    unfold compLeftSum
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ i.val < (2 * k + 1 - 1) / 2) =
        Finset.univ.filter fun i : Fin (2 * k + 1) ↦ i.val < k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilt]
    have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ i.val < k), w i =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ i.val < k), 3 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [w, hi]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ i.val < k)).card = k := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ i.val < k)).card =
          (Finset.univ : Finset (Fin k)).card :=
        Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by
            have hv : _ = _ := congrArg Fin.val h
            exact Fin.ext hv)
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    rw [hcard]
    ring
  have hrho : compRightSum w = k := by
    unfold compRightSum
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ (2 * k + 1) / 2 < i.val) =
        Finset.univ.filter fun i : Fin (2 * k + 1) ↦ k < i.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilt]
    have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ k < i.val), w i =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ k < i.val), 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hnot : ¬ i.val < k := by omega
        simp [w, hnot]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ k < i.val)).card =
        (Finset.univ : Finset (Fin k)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.val - (k + 1), by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - (k + 1) = b.val - (k + 1) := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨k + 1 + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    rw [hbij, Finset.card_fin]
  have hn_pos : 0 < n := by
    have hsum := compSums_add_eq (k := 2 * k + 1) (by omega) w
    change compLeftSum w + compCenterSum w + compRightSum w = n at hsum
    omega
  refine ⟨n, SimpleGraph.pathGraph n, pathPartitionOfComp hw,
    SimpleGraph.isTree_pathGraph.mpr (by omega), ?_⟩
  rw [centerShift_pathPartitionOfComp (by omega) hw]
  rw [hσ, hlam, hrho]
  split_ifs <;> omega

end IntegerCompositions

end Papers.arxiv_2111_13238
