module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.SparseConditioning

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Conditioning Families (`psdness.tex` §6.4)

Instantiates equivariant recursive conditioning from `SparseConditioning.lean` on the three
permissible augmented ribbon families:

- Left ribbons (`KeepLeft`, `s_res = 2`, `9`-sparse): `augLeftSumMatrix_eq_sparse`,
  `leftCondWeight_sub_abs_le`, `leftCondWeight_mapPerm`.
- Middle-intersection pieces (`KeepMidInt I_L`, `s_res = 3`, `10`-sparse):
  `midIntCondWeight_sub_abs_le`, `midIntCondWeight_mapPerm`.
- Middle ribbons (`KeepMiddle`, `s_res = 3`, `10`-sparse): `middle_validRes_nonempty`,
  `middleCondWeight_sub_abs_le`, `middleCondWeight_mapPerm`, `middleCondWeight_trivial`.
- `sparseAugDecompF`, `augDecompF_eq_sparse`, `sparseAugDecompF_zero_split`, and
  `sparse_ribbon_decomposition` (`lem:ribbon-decomposition-sparse`, `psdness.tex:830-852`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Common weight and vertex-boundary skeleton helpers -/

/-- Standard permissible augmented-ribbon weight `m(R) * λ(R)`. -/
@[expose] noncomputable def stdWeight {n : ℕ} (k p : ℝ) (R : AugRibbon n) : ℝ :=
  AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon

/-- Formula for `stdWeight`. -/
theorem stdWeight_eq {n : ℕ} (k p : ℝ) (R : AugRibbon n) :
    stdWeight k p R = AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon := rfl

/-- `stdWeight` is invariant under `AugRibbon.mapPerm`. -/
theorem stdWeight_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ) (R : AugRibbon n) :
    stdWeight k p (R.mapPerm σ) = stdWeight k p R := by
  unfold stdWeight
  rw [AugRibbon.mapPerm_toRibbon, (Ribbon.mapPerm_weights σ k p R.toRibbon).1,
    (Ribbon.mapPerm_weights σ k p R.toRibbon).2]

/-- Vertex-boundary triple `(V, A, B)` of a ribbon. -/
abbrev VAB (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

/-- Extract `(R.V, R.A, R.B)` from a ribbon. -/
@[expose]
def Ribbon.vab {n : ℕ} (R : Ribbon n) : VAB n := (R.V, R.A, R.B)

/-- Formula for `Ribbon.vab`. -/
theorem Ribbon.vab_eq {n : ℕ} (R : Ribbon n) : R.vab = (R.V, R.A, R.B) := rfl

/-- Extract `(R.V, R.A, R.B)` from an augmented ribbon. -/
@[expose]
def AugRibbon.vab {n : ℕ} (R : AugRibbon n) : VAB n := (R.V, R.A, R.B)

/-- Formula for `AugRibbon.vab`. -/
theorem AugRibbon.vab_eq {n : ℕ} (R : AugRibbon n) : R.vab = (R.V, R.A, R.B) := rfl

/-- Vertex-boundary skeleton of a middle-intersection chain `(pairs₀, T₀)`. -/
@[expose]
def chainVAB {n : ℕ} (pairs₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    List (VAB n × VAB n) × VAB n :=
  (pairs₀.map fun q ↦ (q.1.vab, q.2.vab), T₀.vab)

/-- Formula for `chainVAB`. -/
theorem chainVAB_eq {n : ℕ} (pairs₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    chainVAB pairs₀ T₀ = (pairs₀.map fun q ↦ (q.1.vab, q.2.vab), T₀.vab) := rfl

/-- `condWeight` on a `(V, A, B)`-fiber equals `condWeight` on the full set `𝒮` whenever every
element of `𝒮` is proper. -/
theorem condWeight_filter_vab {n : ℕ} (s_base s_res : ℕ)
    (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop) (p : ℝ)
    (𝒮 : Finset (AugRibbon n)) (w : AugRibbon n → ℝ)
    (hprop : ∀ R ∈ 𝒮, R.toRibbon.IsProper)
    {U : AugRibbon n} (v : VAB n) (hv : U.vab = v) :
    condWeight s_base s_res Keep p (𝒮.filter fun R ↦ R.vab = v) w U =
      condWeight s_base s_res Keep p 𝒮 w U := by
  classical
  rw [condWeight_eq_sum, condWeight_eq_sum]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun R hR hnot ↦ ?_
  have hnotSub : ¬ U.IsSubRibbon R := fun hsub ↦ by
    apply hnot
    refine Finset.mem_filter.mpr ⟨hR, ?_⟩
    rw [← hv]
    exact Prod.ext hsub.1.symm (Prod.ext hsub.2.1.symm hsub.2.2.1.symm)
  rw [avgCondCoeff_eq_zero_of_not_sub s_base s_res Keep p (hprop R hR) hnotSub, zero_mul]

/-- Keeping any subset `E' ⊆ R.edgeSupport` of a mid-skeleton `R` preserves `IsMidSkeleton`. -/
theorem withEdges_isMidSkeleton {n : ℕ} {R : Ribbon n} (hsk : R.IsMidSkeleton)
    (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.edgeSupport) :
    (R.withEdges E' hE').IsMidSkeleton := by
  have hsupp : (R.withEdges E' hE').edgeSupport = E' := by
    ext e; simp [Ribbon.edgeSupport_eq]
  refine ⟨Ribbon.isProper_iff.mpr E'.nodup, ?_⟩
  rw [hsupp]
  ext e
  simp only [Ribbon.midEdges_eq, hsupp, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  have heM : e ∈ R.midEdges := hsk.2 ▸ hE' h
  exact (Finset.mem_filter.mp heM).2

/-- `augLeftOfMid` commutes with `withEdges`. -/
theorem augLeftOfMid_withEdges {n : ℕ} (L₀ : Ribbon n) (E' : Finset (NonDiagEdge n))
    (hE' : E' ⊆ L₀.edgeSupport) :
    augLeftOfMid (L₀.withEdges E' hE') = (augLeftOfMid L₀).withEdges E' hE' := by
  apply AugRibbon.ext <;> rfl

/-- `Ribbon.mapPerm` commutes with `Ribbon.withEdges`. -/
theorem Ribbon.mapPerm_withEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.edgeSupport) :
    (R.withEdges E' hE').mapPerm σ =
      (R.mapPerm σ).withEdges (E'.map (permEdgeEmb σ))
        (by rw [Ribbon.mapPerm_edgeSupport]; exact Finset.map_subset_map.mpr hE') := by
  apply Ribbon.ext <;> simp

/-- `Ribbon.mapPerm σ` and `Ribbon.mapPerm σ⁻¹` are mutual inverses. -/
theorem Ribbon.mapPerm_inv_cancel {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ⁻¹).mapPerm σ = R := by
  have h := congrArg AugRibbon.toRibbon (AugRibbon.mapPerm_mul σ σ⁻¹ (augLeftOfMid R))
  rw [mul_inv_cancel, AugRibbon.mapPerm_one] at h
  exact h.symm

/-- `Ribbon.mapPerm σ⁻¹` cancels `Ribbon.mapPerm σ`. -/
theorem Ribbon.mapPerm_cancel_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).mapPerm σ⁻¹ = R := by
  have h := congrArg AugRibbon.toRibbon (AugRibbon.mapPerm_mul σ⁻¹ σ (augLeftOfMid R))
  rw [inv_mul_cancel, AugRibbon.mapPerm_one] at h
  exact h.symm

/-- Helper: transport `withEdges` across `AugRibbon.mapPerm`. -/
private lemma toRibbon_withEdges_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n)
    (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport)
    (hE'σ : E'.map (permEdgeEmb σ) ⊆ (R.mapPerm σ).toRibbon.edgeSupport) :
    (R.mapPerm σ).toRibbon.withEdges (E'.map (permEdgeEmb σ)) hE'σ =
      (R.toRibbon.withEdges E' hE').mapPerm σ := by
  apply Ribbon.ext <;>
    simp

/-- Helper: transport `withEdges` backwards across `AugRibbon.mapPerm`. -/
private lemma toRibbon_withEdges_mapPerm_back {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n)
    (E'' : Finset (NonDiagEdge n)) (hE'' : E'' ⊆ (R.mapPerm σ).toRibbon.edgeSupport) :
    ∃ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
      E'.map (permEdgeEmb σ) = E'' ∧
      (R.mapPerm σ).toRibbon.withEdges E'' hE'' =
        (R.toRibbon.withEdges E' hE').mapPerm σ := by
  let E' := E''.map (permEdgeEmb σ⁻¹)
  have hE'map : E'.map (permEdgeEmb σ) = E'' := by
    ext e; simp only [E', Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; exact he₀
    · intro he; exact ⟨permEdgeEmb σ⁻¹ e, ⟨e, he, rfl⟩,
        by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
  have hE'sub : E' ⊆ R.toRibbon.edgeSupport := by
    rw [← Finset.map_subset_map (f := permEdgeEmb σ), hE'map]
    simpa [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport] using hE''
  refine ⟨E', hE'sub, hE'map, ?_⟩
  apply Ribbon.ext
  · rfl
  · change E''.val = E'.val.map (permEdgeEmb σ)
    rw [← hE'map]; rfl
  · rfl
  · rfl

/-! ### Drop-`A ∩ B` helper for sharp `|V \ (A ∩ B)|` reservation bounds -/

/-- Restrict a ribbon `G` whose edges avoid `G.A ∩ G.B` to `G.V \ (G.A ∩ G.B)`. -/
private def ribbonDropAB {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B) : Ribbon n where
  V := G.V \ (G.A ∩ G.B)
  A := G.A \ (G.A ∩ G.B)
  B := G.B \ (G.A ∩ G.B)
  E := G.E
  hA := Finset.sdiff_subset_sdiff G.hA (Finset.Subset.refl _)
  hB := Finset.sdiff_subset_sdiff G.hB (Finset.Subset.refl _)
  hE := fun e he u hu ↦ Finset.mem_sdiff.mpr
    ⟨G.hE e he u hu, hnoAB e (Multiset.mem_toFinset.mpr he) u hu⟩

private lemma walk_avoids_AB {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B)
    {u v : Fin n} (w : G.simpleGraph.Walk u v) (hu : u ∉ G.A ∩ G.B) :
    ∀ x ∈ w.support, x ∉ G.A ∩ G.B := by
  induction w with
  | @nil a => intro x hx; exact (show x = a by simpa using hx) ▸ hu
  | @cons u₁ v₁ _ huv _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · obtain ⟨hne, he⟩ := Ribbon.simpleGraph_adj.mp huv.symm
      exact ih (hnoAB ⟨s(v₁, u₁), Sym2.mk_isDiag_iff.not.mpr hne⟩
        (Multiset.mem_toFinset.mpr he) v₁ (Sym2.mem_mk_left _ _)) x hx'

private lemma sep_iff_dropAB {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B)
    {T : Finset (Fin n)} (hABT : G.A ∩ G.B ⊆ T) (S : Finset (Fin n)) :
    IsVertexSep G.simpleGraph G.A T S ↔
      G.A ∩ G.B ⊆ S ∧
      IsVertexSep G.simpleGraph (G.A \ (G.A ∩ G.B)) (T \ (G.A ∩ G.B)) (S \ (G.A ∩ G.B)) := by
  constructor
  · intro hS
    refine ⟨fun x hx ↦ ?_, fun a ha b hb p ↦ ?_⟩
    · obtain ⟨z, hz, hzS⟩ := hS x (Finset.mem_inter.mp hx).1 x (hABT hx) SimpleGraph.Walk.nil
      exact (show z = x by simpa using hz) ▸ hzS
    · obtain ⟨z, hz, hzS⟩ := hS a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 p
      exact ⟨z, hz, Finset.mem_sdiff.mpr
        ⟨hzS, walk_avoids_AB G hnoAB p (Finset.mem_sdiff.mp ha).2 z hz⟩⟩
  · rintro ⟨hABS, hS'⟩ a ha b hb p
    by_cases haAB : a ∈ G.A ∩ G.B
    · exact ⟨a, SimpleGraph.Walk.start_mem_support p, hABS haAB⟩
    · by_cases hbAB : b ∈ G.A ∩ G.B
      · exact ⟨b, SimpleGraph.Walk.end_mem_support p, hABS hbAB⟩
      · obtain ⟨z, hz, hzS⟩ := hS' a (Finset.mem_sdiff.mpr ⟨ha, haAB⟩)
          b (Finset.mem_sdiff.mpr ⟨hb, hbAB⟩) p
        exact ⟨z, hz, (Finset.mem_sdiff.mp hzS).1⟩

private lemma mvs_iff_dropAB {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B)
    {T : Finset (Fin n)} (hABT : G.A ∩ G.B ⊆ T) (S : Finset (Fin n)) :
    IsMinVertexSep G.simpleGraph G.A T S ↔
      G.A ∩ G.B ⊆ S ∧
      IsMinVertexSep G.simpleGraph (G.A \ (G.A ∩ G.B)) (T \ (G.A ∩ G.B)) (S \ (G.A ∩ G.B)) := by
  have hmvs_eq : mvsCard G.simpleGraph G.A T =
      (G.A ∩ G.B).card + mvsCard G.simpleGraph (G.A \ (G.A ∩ G.B)) (T \ (G.A ∩ G.B)) := by
    apply le_antisymm
    · obtain ⟨W, hWsep, hWcard⟩ := exists_mvs G.simpleGraph (G.A \ (G.A ∩ G.B)) (T \ (G.A ∩ G.B))
      have hsep : IsVertexSep G.simpleGraph G.A T ((G.A ∩ G.B) ∪ W) :=
        (sep_iff_dropAB G hnoAB hABT _).mpr ⟨Finset.subset_union_left, fun a ha b hb p ↦ by
          obtain ⟨z, hz, hzW⟩ := hWsep a ha b hb p
          exact ⟨z, hz, Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ hzW,
              walk_avoids_AB G hnoAB p (Finset.mem_sdiff.mp ha).2 z hz⟩⟩⟩
      calc mvsCard G.simpleGraph G.A T ≤ ((G.A ∩ G.B) ∪ W).card := mvsCard_le_card hsep
        _ ≤ (G.A ∩ G.B).card + W.card := Finset.card_union_le _ _
        _ = (G.A ∩ G.B).card + mvsCard G.simpleGraph _ _ := by rw [hWcard]
    · obtain ⟨W, hWsep, hWcard⟩ := exists_mvs G.simpleGraph G.A T
      obtain ⟨hABW, hWsep'⟩ := (sep_iff_dropAB G hnoAB hABT W).mp hWsep
      have hle := mvsCard_le_card hWsep'
      have hcard := Finset.card_sdiff_add_card_eq_card hABW
      omega
  constructor
  · intro ⟨hSsep, hScard⟩
    obtain ⟨hABS, hSsep'⟩ := (sep_iff_dropAB G hnoAB hABT S).mp hSsep
    have hcard := Finset.card_sdiff_add_card_eq_card hABS
    exact ⟨hABS, hSsep', by omega⟩
  · rintro ⟨hABS, hSsep', hScard'⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hABS
    exact ⟨(sep_iff_dropAB G hnoAB hABT S).mpr ⟨hABS, hSsep'⟩, by omega⟩

private lemma ribbonDropAB_simpleGraph {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B) :
    (ribbonDropAB G hnoAB).simpleGraph = G.simpleGraph := by
  ext x y; simp [Ribbon.simpleGraph_adj, ribbonDropAB]

private lemma isLeft_iff_dropAB {n : ℕ} (G : Ribbon n)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B) :
    G.IsLeft ↔ (ribbonDropAB G hnoAB).IsLeft := by
  have h1 : ∀ S, IsMinVertexSep G.simpleGraph G.A G.B S ↔
      G.A ∩ G.B ⊆ S ∧ IsMinVertexSep (ribbonDropAB G hnoAB).simpleGraph
        (ribbonDropAB G hnoAB).A (ribbonDropAB G hnoAB).B (S \ (G.A ∩ G.B)) := fun S ↦ by
    rw [ribbonDropAB_simpleGraph]
    exact mvs_iff_dropAB G hnoAB Finset.inter_subset_right S
  have hreach_iff : ∀ x, x ∈ reachableAvoiding G.simpleGraph G.A G.B ↔
      x ∈ reachableAvoiding (ribbonDropAB G hnoAB).simpleGraph
        (ribbonDropAB G hnoAB).A (ribbonDropAB G hnoAB).B := fun x ↦ by
    rw [ribbonDropAB_simpleGraph, mem_reachableAvoiding, mem_reachableAvoiding]
    constructor
    · rintro ⟨a, haA, w, hnoB⟩
      have ha_notB : a ∉ G.B := hnoB a w.start_mem_support
      have haAB : a ∉ G.A ∩ G.B := fun h ↦ ha_notB (Finset.mem_inter.mp h).2
      exact ⟨a, Finset.mem_sdiff.mpr ⟨haA, haAB⟩, w,
        fun v hv hvB ↦ hnoB v hv (Finset.mem_sdiff.mp hvB).1⟩
    · rintro ⟨a, haA, w, hnoB⟩
      obtain ⟨ha, haAB⟩ := Finset.mem_sdiff.mp haA
      exact ⟨a, ha, w, fun v hv hvB ↦
        hnoB v hv (Finset.mem_sdiff.mpr ⟨hvB, walk_avoids_AB G hnoAB w haAB v hv⟩)⟩
  simp only [Ribbon.isLeft_iff]
  refine and_congr (by simp [Ribbon.isProper_iff, ribbonDropAB])
    (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro huniq S' hS'V
      have hdisj : Disjoint (G.A ∩ G.B) S' :=
        Finset.disjoint_of_subset_right hS'V Finset.disjoint_sdiff
      have hsubV : (G.A ∩ G.B) ∪ S' ⊆ G.V :=
        Finset.union_subset (Finset.inter_subset_left.trans G.hA) (hS'V.trans Finset.sdiff_subset)
      have hiff := huniq ((G.A ∩ G.B) ∪ S') hsubV
      rw [h1, Finset.union_sdiff_cancel_left hdisj] at hiff
      constructor
      · intro hM
        have hEq := hiff.mp ⟨Finset.subset_union_left, hM⟩
        have := congrArg (fun X ↦ X \ (G.A ∩ G.B)) hEq
        simpa [ribbonDropAB, Finset.union_sdiff_cancel_left hdisj] using this
      · rintro rfl
        have hEq : (G.A ∩ G.B) ∪ (G.B \ (G.A ∩ G.B)) = G.B :=
          Finset.union_sdiff_of_subset Finset.inter_subset_right
        exact (hiff.mpr hEq).2
    · intro huniq S hSV
      constructor
      · intro hM
        obtain ⟨hABS, hM'⟩ := (h1 S).mp hM
        have hEq := (huniq (S \ (G.A ∩ G.B))
          (Finset.sdiff_subset_sdiff hSV (Finset.Subset.refl _))).mp hM'
        calc S = (G.A ∩ G.B) ∪ (S \ (G.A ∩ G.B)) := (Finset.union_sdiff_of_subset hABS).symm
          _ = (G.A ∩ G.B) ∪ (G.B \ (G.A ∩ G.B)) := by rw [hEq]; rfl
          _ = G.B := Finset.union_sdiff_of_subset Finset.inter_subset_right
      · rintro rfl
        exact (h1 G.B).mpr ⟨Finset.inter_subset_right,
          (huniq (ribbonDropAB G hnoAB).B (ribbonDropAB G hnoAB).hB).mpr rfl⟩
  · refine forall₂_congr fun e he ↦ not_congr (forall₂_congr fun x hx ↦ ?_)
    have hxAB : x ∉ G.A ∩ G.B := hnoAB e (Multiset.mem_toFinset.mpr he) x hx
    exact ⟨fun h ↦ Finset.mem_sdiff.mpr ⟨h, hxAB⟩, fun h ↦ (Finset.mem_sdiff.mp h).1⟩
  · constructor
    · intro h x hxV hxB
      exact (hreach_iff x).mp (h x (Finset.mem_sdiff.mp hxV).1 fun hxG ↦
        hxB (Finset.mem_sdiff.mpr ⟨hxG, (Finset.mem_sdiff.mp hxV).2⟩))
    · intro h x hxV hxB
      have hxAB : x ∉ G.A ∩ G.B := fun h' ↦ hxB (Finset.mem_inter.mp h').2
      exact (hreach_iff x).mpr (h x (Finset.mem_sdiff.mpr ⟨hxV, hxAB⟩)
        fun h' ↦ hxB (Finset.mem_sdiff.mp h').1)

private lemma left_reservation_nonAB {n : ℕ} (G : Ribbon n) (hL : G.IsLeft)
    (hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B) :
    ∃ F : Finset (NonDiagEdge n), F ⊆ G.edgeSupport ∧ F.card ≤ 2 * (G.V \ (G.A ∩ G.B)).card ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ G.edgeSupport), F ⊆ E' →
        (G.withEdges E' hE').IsLeft := by
  let GW := ribbonDropAB G hnoAB
  obtain ⟨F, hFsub, hFcard, hFpres⟩ :=
    left_reservation_exists GW ((isLeft_iff_dropAB G hnoAB).mp hL)
  refine ⟨F, hFsub, hFcard, fun E' hE' hFE' ↦ ?_⟩
  have hnoAB' : ∀ e ∈ (G.withEdges E' hE').edgeSupport,
      ∀ u ∈ e.1, u ∉ (G.withEdges E' hE').A ∩ (G.withEdges E' hE').B := fun e he ↦
    hnoAB e (hE' (by simpa [Ribbon.edgeSupport_eq] using he))
  have hEq : ribbonDropAB (G.withEdges E' hE') hnoAB' = GW.withEdges E' hE' := by
    apply Ribbon.ext <;> rfl
  exact (isLeft_iff_dropAB (G.withEdges E' hE') hnoAB').mpr (hEq ▸ hFpres E' hE' hFE')

/-! ### Family 1: Permissible left ribbons (`s_res = 2`, `9`-sparse) -/

/-- Valid reservation predicate for a permissible left ribbon (`s_res = 2`). -/
@[expose]
def KeepLeft {n : ℕ} (R : AugRibbon n) (F : Finset (NonDiagEdge n)) : Prop :=
  F.card ≤ 2 * R.nonABVerts.card ∧
    ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport), F ⊆ E' →
      (R.toRibbon.withEdges E' hE').IsLeft

/-- `KeepLeft` is `Equiv.Perm (Fin n)`-equivariant. -/
theorem KeepLeft_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n)
    (F : Finset (NonDiagEdge n)) :
    KeepLeft (R.mapPerm σ) (F.map (permEdgeEmb σ)) ↔ KeepLeft R F := by
  unfold KeepLeft
  have hcard : (F.map (permEdgeEmb σ)).card ≤ 2 * (R.mapPerm σ).nonABVerts.card ↔
      F.card ≤ 2 * R.nonABVerts.card := by
    rw [Finset.card_map, AugRibbon.mapPerm_nonABVerts, Finset.card_map]
  rw [hcard]
  refine and_congr_right fun _ ↦ ⟨fun h E' hE' hFE' ↦ ?_, fun h E'' hE'' hFE'' ↦ ?_⟩
  · have hsub : E'.map (permEdgeEmb σ) ⊆ (R.mapPerm σ).toRibbon.edgeSupport := by
      rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport]
      exact Finset.map_subset_map.mpr hE'
    have hL := h (E'.map (permEdgeEmb σ)) hsub (Finset.map_subset_map.mpr hFE')
    rw [toRibbon_withEdges_mapPerm σ R E' hE' hsub, Ribbon.mapPerm_isLeft] at hL
    exact hL
  · obtain ⟨E', hE'sub, hE'map, hEq⟩ := toRibbon_withEdges_mapPerm_back σ R E'' hE''
    have hFE' : F ⊆ E' := by
      rw [← Finset.map_subset_map (f := permEdgeEmb σ), hE'map]; exact hFE''
    rw [hEq, Ribbon.mapPerm_isLeft]
    exact h E' hE'sub hFE'

/-- Finite set of all permissible augmented left ribbons. -/
@[expose] noncomputable def augLeftSet (n d D_V : ℕ) : Finset (AugRibbon n) := by
  classical
  exact (validLeftMidSkeletons n d D_V).image augLeftOfMid

/-- Image formula for `augLeftSet`. -/
theorem augLeftSet_eq (n d D_V : ℕ) :
    augLeftSet n d D_V =
      @Finset.image _ _ (Classical.decEq _) augLeftOfMid (validLeftMidSkeletons n d D_V) := by
  classical ext R; simp [augLeftSet]

/-- Membership characterization for `augLeftSet`. -/
theorem mem_augLeftSet {n d D_V : ℕ} {R : AugRibbon n} :
    R ∈ augLeftSet n d D_V ↔ ∃ L₀ ∈ validLeftMidSkeletons n d D_V, augLeftOfMid L₀ = R := by
  classical simp [augLeftSet]

/-- `augLeftSet` is invariant under `AugRibbon.mapPerm`. -/
theorem mem_augLeftSet_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    R.mapPerm σ ∈ augLeftSet n d D_V ↔ R ∈ augLeftSet n d D_V := by
  classical
  have hmem : ∀ L₀ : Ribbon n,
      L₀.mapPerm σ ∈ validLeftMidSkeletons n d D_V ↔ L₀ ∈ validLeftMidSkeletons n d D_V := by
    intro L₀
    simp only [mem_validLeftMidSkeletons, mem_validLeftRibbons,
      mem_properRibbonsLe,
      Ribbon.mapPerm_isProper, Ribbon.mapPerm_isLeft, Ribbon.mapPerm_isMidSkeleton]
    simp
  unfold augLeftSet
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨L₁, hL₁, hEq⟩
    refine ⟨L₁.mapPerm σ⁻¹, (hmem (L₁.mapPerm σ⁻¹)).mp
      (by rw [Ribbon.mapPerm_inv_cancel]; exact hL₁), ?_⟩
    apply AugRibbon.mapPerm_injective σ
    rw [← augLeftOfMid_mapPerm, Ribbon.mapPerm_inv_cancel, hEq]
  · rintro ⟨L₀, hL₀, rfl⟩
    exact ⟨L₀.mapPerm σ, (hmem L₀).mpr hL₀, augLeftOfMid_mapPerm σ L₀⟩

/-- Every ribbon in `augLeftSet` has a valid `KeepLeft` reservation and closure under
`withEdges`. -/
theorem augLeftSet_valid {n d D_V : ℕ} {R : AugRibbon n} (hR : R ∈ augLeftSet n d D_V) :
    R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧ (validResFinset KeepLeft R).Nonempty ∧
      ∀ F ∈ validResFinset KeepLeft R,
        (F.card ≤ 2 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ augLeftSet n d D_V := by
  classical
  obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
  obtain ⟨hL₀p, hL₀L⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨hprop, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hL₀p
  have hnoAB : ∀ e ∈ L₀.edgeSupport, ∀ u ∈ e.1, u ∉ L₀.A ∩ L₀.B := fun e he ↦
    (Finset.mem_filter.mp (hL₀sk.2.symm ▸ he)).2.2.2
  have hsubW : (augLeftOfMid L₀).toRibbon.edgeSupport ⊆ edgesInside (augLeftOfMid L₀).nonABVerts :=
    fun e he ↦ mem_edgesInside.mpr fun u hu ↦
      Finset.mem_sdiff.mpr ⟨L₀.hE e (Multiset.mem_toFinset.mp he) u hu, hnoAB e he u hu⟩
  obtain ⟨F₀, hF₀sub, hF₀card, hF₀pres⟩ := left_reservation_nonAB L₀ hL₀L hnoAB
  refine ⟨hprop, hDV, ⟨F₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hF₀sub, hF₀card, hF₀pres⟩⟩, fun F hF ↦ ?_⟩
  obtain ⟨_, hFcard, hFpres⟩ := Finset.mem_filter.mp hF
  refine ⟨⟨hFcard, Finset.sdiff_subset.trans hsubW⟩, fun E' hE' hFE' ↦ ?_⟩
  rw [← augLeftOfMid_withEdges L₀ E' hE']
  refine Finset.mem_image.mpr ⟨L₀.withEdges E' hE', ?_, rfl⟩
  have hsk' := withEdges_isMidSkeleton hL₀sk E' hE'
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_properRibbonsLe.mpr ⟨hsk'.1, hAd, hBd, hDV⟩, hFpres E' hE' hFE'⟩, hsk'⟩

/-- Conditioned weight `λ'_L(U)` for `9`-sparse permissible left ribbons. -/
@[expose] noncomputable def leftCondWeight (n d D_V : ℕ) (k p : ℝ) (U : AugRibbon n) : ℝ :=
  condWeight 7 2 KeepLeft p (augLeftSet n d D_V) (stdWeight k p) U

/-- Sparse left-ribbon sum matrix `L^{sparse}` (`psdness.tex:832`). -/
@[expose] noncomputable def sparseAugLeftSumMatrix (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ U ∈ (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9),
    leftCondWeight n d D_V k p U • U.subMatrix d p ω

/-- Sum formula for `sparseAugLeftSumMatrix`. -/
theorem sparseAugLeftSumMatrix_eq (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    sparseAugLeftSumMatrix n d D_V k p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse 9) (Classical.decPred _) (augLeftSet n d D_V),
        leftCondWeight n d D_V k p U • U.subMatrix d p ω := by
  classical unfold sparseAugLeftSumMatrix; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Left conditioning identity**: on any locally `7`-sparse graph `ω`,
`augLeftSumMatrix = sparseAugLeftSumMatrix`. -/
theorem augLeftSumMatrix_eq_sparse {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    augLeftSumMatrix n d D_V k p ω = sparseAugLeftSumMatrix n d D_V k p ω := by
  classical
  unfold sparseAugLeftSumMatrix leftCondWeight; simp only [augLeftSumMatrix_eq_sum]
  have hsum_img : ∑ L₀ ∈ validLeftMidSkeletons n d D_V,
        (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω =
      ∑ R ∈ augLeftSet n d D_V, stdWeight k p R • R.subMatrix d p ω := by
    unfold augLeftSet
    symm
    rw [Finset.sum_image (g := augLeftOfMid)
      (fun L₁ _ L₂ _ hEq ↦ congrArg AugRibbon.toRibbon hEq)]
    rfl
  rw [hsum_img]
  exact condition_family_eq (d := d) (s_base := 7) (s_res := 2) (Keep := KeepLeft)
    (𝒮 := augLeftSet n d D_V) hp0 hp1 hsparse (stdWeight k p) (fun _ hR ↦ augLeftSet_valid hR)

/-! ### Family 2: Middle-intersection pieces (`s_res = 3`, `10`-sparse, `I_L`-parameterized) -/

/-- Valid reservation predicate for a middle-intersection left piece with intersection set `I_L`. -/
@[expose]
def KeepMidInt {n : ℕ} (I_L : Finset (Fin n)) (R : AugRibbon n)
    (F : Finset (NonDiagEdge n)) : Prop :=
  F.card ≤ 3 * R.nonABVerts.card ∧
    ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport), F ⊆ E' →
      let G₁ := R.toRibbon.withEdges E' hE'
      G₁.IsLeft ∧ IsMinVertexSep G₁.simpleGraph G₁.A (G₁.B ∪ I_L) G₁.A

/-- `KeepMidInt` is `Equiv.Perm (Fin n)`-equivariant jointly in `(I_L, R, F)`. -/
theorem KeepMidInt_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (I_L : Finset (Fin n))
    (R : AugRibbon n) (F : Finset (NonDiagEdge n)) :
    KeepMidInt (I_L.map σ.toEmbedding) (R.mapPerm σ) (F.map (permEdgeEmb σ)) ↔
      KeepMidInt I_L R F := by
  unfold KeepMidInt
  have hcard : (F.map (permEdgeEmb σ)).card ≤ 3 * (R.mapPerm σ).nonABVerts.card ↔
      F.card ≤ 3 * R.nonABVerts.card := by
    rw [Finset.card_map, AugRibbon.mapPerm_nonABVerts, Finset.card_map]
  rw [hcard]
  refine and_congr_right fun _ ↦ ⟨fun h E' hE' hFE' ↦ ?_, fun h E'' hE'' hFE'' ↦ ?_⟩
  · have hsub : E'.map (permEdgeEmb σ) ⊆ (R.mapPerm σ).toRibbon.edgeSupport := by
      rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport]
      exact Finset.map_subset_map.mpr hE'
    obtain ⟨hL, hM⟩ := h (E'.map (permEdgeEmb σ)) hsub (Finset.map_subset_map.mpr hFE')
    rw [toRibbon_withEdges_mapPerm σ R E' hE' hsub] at hL hM
    set G₁ := R.toRibbon.withEdges E' hE'
    refine ⟨(Ribbon.mapPerm_isLeft σ G₁).mp hL, ?_⟩
    rw [show (G₁.mapPerm σ).A = G₁.A.map σ.toEmbedding from rfl,
      show (G₁.mapPerm σ).B ∪ I_L.map σ.toEmbedding = (G₁.B ∪ I_L).map σ.toEmbedding from
        (Finset.map_union _ _).symm,
      Ribbon.mapPerm_isMinVertexSep] at hM
    exact hM
  · obtain ⟨E', hE'sub, hE'map, hEq⟩ := toRibbon_withEdges_mapPerm_back σ R E'' hE''
    have hFE' : F ⊆ E' := by
      rw [← Finset.map_subset_map (f := permEdgeEmb σ), hE'map]; exact hFE''
    obtain ⟨hL, hM⟩ := h E' hE'sub hFE'
    set G₁ := R.toRibbon.withEdges E' hE'sub
    dsimp only
    rw [hEq, Ribbon.mapPerm_isLeft]
    refine ⟨hL, ?_⟩
    rw [show (G₁.mapPerm σ).A = G₁.A.map σ.toEmbedding from rfl,
      show (G₁.mapPerm σ).B ∪ I_L.map σ.toEmbedding = (G₁.B ∪ I_L).map σ.toEmbedding from
        (Finset.map_union _ _).symm,
      Ribbon.mapPerm_isMinVertexSep]
    exact hM

/-- Helper: general reservation preserving `mvsCard G.simpleGraph G.A (G.B ∪ I_L)` with at most
`|G.V|` edges (directly mirroring `middleIntersection_reservation_exists` for any target `I_L`). -/
theorem mvs_target_reservation_exists {n : ℕ} (G : Ribbon n) (I_L : Finset (Fin n))
    (hmvs : IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A) :
    ∃ E_res : Finset (NonDiagEdge n), E_res ⊆ G.edgeSupport ∧ E_res.card ≤ G.V.card ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ G.edgeSupport), E_res ⊆ E' →
        IsMinVertexSep (G.withEdges E' hE').simpleGraph G.A (G.B ∪ I_L) G.A := by
  classical
  set Target := G.B ∪ I_L
  set k := mvsCard G.simpleGraph G.A Target
  obtain ⟨a₀, b₀, P₀, ha₀, hb₀, hpath₀, _, hdisj₀⟩ := mvsCard_eq_menger G.simpleGraph G.A Target
  let E_res : Finset (NonDiagEdge n) := Finset.univ.biUnion fun i : Fin k ↦ walkEdges G (P₀ i)
  refine ⟨E_res, Finset.biUnion_subset.mpr fun i _ ↦ walkEdges_subset G (P₀ i), ?_, ?_⟩
  · calc E_res.card ≤ ∑ i : Fin k, (walkEdges G (P₀ i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, (P₀ i).support.toFinset.card := Finset.sum_le_sum fun i _ ↦ by
            have h1 := walkEdges_card_le G (P₀ i)
            have h2 := List.toFinset_card_of_nodup (hpath₀ i).support_nodup
            omega
      _ = (Finset.univ.biUnion fun i : Fin k ↦ (P₀ i).support.toFinset).card := by
            symm
            refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            exact List.disjoint_left.mp (hdisj₀ hij)
              (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
      _ ≤ G.V.card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
            exact Ribbon.walk_mem_V G (G.hA (ha₀ i)) (P₀ i) x (List.mem_toFinset.mp hxi)
  · intro E' hE' hsub
    set G₁ := G.withEdges E' hE'
    refine ⟨isVertexSep_left _ _ _, le_antisymm ?_ (mvsCard_le_left _ _ _)⟩
    obtain ⟨S, hSsep, hScard⟩ := exists_mvs G₁.simpleGraph G.A Target
    have hP_lift : ∀ i, ∃ q : G₁.simpleGraph.Walk (a₀ i) (b₀ i), q.support = (P₀ i).support :=
      fun i ↦ walk_lift_withEdges G hE' (P₀ i)
        ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)).trans hsub)
    let Q : ∀ i : Fin k, G₁.simpleGraph.Walk (a₀ i) (b₀ i) := fun i ↦ Classical.choose (hP_lift i)
    have hQ_supp : ∀ i, (Q i).support = (P₀ i).support := fun i ↦ Classical.choose_spec (hP_lift i)
    have hQ_disj : Pairwise fun i j ↦ (Q i).support.Disjoint (Q j).support := fun i j hij ↦ by
      dsimp only; rw [hQ_supp i, hQ_supp j]; exact hdisj₀ hij
    have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support ha₀ hb₀ hQ_disj hSsep
    rw [hmvs.2, ← hScard]; simpa [Fintype.card_fin] using hle

/-- Finite set of all permissible augmented middle-intersection pieces with fixed intersection set
`I_L` and edge cap `|E| ≤ |V| + C d`. -/
@[expose] noncomputable def augMidIntSet (n d D_V C : ℕ) (I_L : Finset (Fin n)) :
    Finset (AugRibbon n) := by
  classical
  exact ((validLeftMidSkeletons n d D_V).filter fun G ↦
    IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A ∧ G.midEdges.card ≤ G.V.card + C * d).image
    augLeftOfMid

/-- Membership characterization for `augMidIntSet`. -/
theorem mem_augMidIntSet {n d D_V C : ℕ} {I_L : Finset (Fin n)} {R : AugRibbon n} :
    R ∈ augMidIntSet n d D_V C I_L ↔ ∃ G ∈ validLeftMidSkeletons n d D_V,
      (IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A ∧ G.midEdges.card ≤ G.V.card + C * d) ∧
      augLeftOfMid G = R := by
  classical
  simp only [augMidIntSet, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨G, ⟨h1, h2⟩, h3⟩ ↦ ⟨G, h1, h2, h3⟩, fun ⟨G, h1, h2, h3⟩ ↦ ⟨G, ⟨h1, h2⟩, h3⟩⟩

/-- `augMidIntSet` is `Equiv.Perm (Fin n)`-equivariant in `I_L`. -/
theorem mem_augMidIntSet_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (I_L : Finset (Fin n))
    (R : AugRibbon n) :
    R.mapPerm σ ∈ augMidIntSet n d D_V C (I_L.map σ.toEmbedding) ↔
      R ∈ augMidIntSet n d D_V C I_L := by
  classical
  have hmem : ∀ G : Ribbon n,
      (G.mapPerm σ ∈ validLeftMidSkeletons n d D_V ∧
        IsMinVertexSep (G.mapPerm σ).simpleGraph (G.mapPerm σ).A
          ((G.mapPerm σ).B ∪ I_L.map σ.toEmbedding) (G.mapPerm σ).A ∧
        (G.mapPerm σ).midEdges.card ≤ (G.mapPerm σ).V.card + C * d) ↔
      (G ∈ validLeftMidSkeletons n d D_V ∧
        IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A ∧
        G.midEdges.card ≤ G.V.card + C * d) := by
    intro G
    have h1 : G.mapPerm σ ∈ validLeftMidSkeletons n d D_V ↔ G ∈ validLeftMidSkeletons n d D_V := by
      simp only [mem_validLeftMidSkeletons, mem_validLeftRibbons,
        mem_properRibbonsLe,
        Ribbon.mapPerm_isProper, Ribbon.mapPerm_isLeft, Ribbon.mapPerm_isMidSkeleton]
      simp
    have h2 : IsMinVertexSep (G.mapPerm σ).simpleGraph (G.mapPerm σ).A
          ((G.mapPerm σ).B ∪ I_L.map σ.toEmbedding) (G.mapPerm σ).A ↔
        IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A := by
      rw [show (G.mapPerm σ).A = G.A.map σ.toEmbedding from rfl,
        show (G.mapPerm σ).B ∪ I_L.map σ.toEmbedding = (G.B ∪ I_L).map σ.toEmbedding from
          (Finset.map_union _ _).symm,
        Ribbon.mapPerm_isMinVertexSep]
    have h3 : (G.mapPerm σ).midEdges.card ≤ (G.mapPerm σ).V.card + C * d ↔
        G.midEdges.card ≤ G.V.card + C * d := by
      rw [Ribbon.mapPerm_midEdges, Finset.card_map]; simp
    exact and_congr h1 (and_congr h2 h3)
  unfold augMidIntSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨G₁, hG₁, hEq⟩
    have hinv := Ribbon.mapPerm_inv_cancel σ G₁
    have hG₁' : G₁.mapPerm σ⁻¹ ∈ validLeftMidSkeletons n d D_V ∧
        IsMinVertexSep (G₁.mapPerm σ⁻¹).simpleGraph (G₁.mapPerm σ⁻¹).A
          ((G₁.mapPerm σ⁻¹).B ∪ I_L) (G₁.mapPerm σ⁻¹).A ∧
        (G₁.mapPerm σ⁻¹).midEdges.card ≤ (G₁.mapPerm σ⁻¹).V.card + C * d := by
      apply (hmem (G₁.mapPerm σ⁻¹)).mp
      rw [hinv]; exact ⟨hG₁.1, hG₁.2.1, hG₁.2.2⟩
    refine ⟨G₁.mapPerm σ⁻¹, ⟨hG₁'.1, hG₁'.2.1, hG₁'.2.2⟩, ?_⟩
    apply AugRibbon.mapPerm_injective σ
    rw [← augLeftOfMid_mapPerm, hinv, hEq]
  · rintro ⟨G, hG, rfl⟩
    have hG' := (hmem G).mpr ⟨hG.1, hG.2.1, hG.2.2⟩
    exact ⟨G.mapPerm σ, ⟨hG'.1, hG'.2.1, hG'.2.2⟩, augLeftOfMid_mapPerm σ G⟩

/-- Every ribbon in `augMidIntSet` has a valid `KeepMidInt` reservation (`s_res = 3`) and closure
under `withEdges`. -/
theorem augMidIntSet_valid {n d D_V C : ℕ} {I_L : Finset (Fin n)} {R : AugRibbon n}
    (hR : R ∈ augMidIntSet n d D_V C I_L) :
    R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧ (validResFinset (KeepMidInt I_L) R).Nonempty ∧
      ∀ F ∈ validResFinset (KeepMidInt I_L) R,
        (F.card ≤ 3 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ augMidIntSet n d D_V C I_L := by
  classical
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hGv, hGmvs, hGcap⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGLv, hGsk⟩ := Finset.mem_filter.mp hGv
  obtain ⟨hGp, hGL⟩ := Finset.mem_filter.mp hGLv
  obtain ⟨hprop, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hGp
  have hnoAB : ∀ e ∈ G.edgeSupport, ∀ u ∈ e.1, u ∉ G.A ∩ G.B := fun e he ↦
    (Finset.mem_filter.mp (hGsk.2.symm ▸ he)).2.2.2
  have hsubW : (augLeftOfMid G).toRibbon.edgeSupport ⊆ edgesInside (augLeftOfMid G).nonABVerts :=
    fun e he ↦ mem_edgesInside.mpr fun u hu ↦
      Finset.mem_sdiff.mpr ⟨G.hE e (Multiset.mem_toFinset.mp he) u hu, hnoAB e he u hu⟩
  obtain ⟨F₁, hF₁sub, hF₁card, hF₁pres⟩ := left_reservation_nonAB G hGL hnoAB
  let GW := ribbonDropAB G hnoAB
  have hABT : G.A ∩ G.B ⊆ G.B ∪ I_L := Finset.inter_subset_right.trans Finset.subset_union_left
  have hGWmvs : IsMinVertexSep GW.simpleGraph GW.A (GW.B ∪ (I_L \ (G.A ∩ G.B))) GW.A := by
    have h := ((mvs_iff_dropAB G hnoAB hABT G.A).mp hGmvs).2
    rw [ribbonDropAB_simpleGraph]
    simpa [GW, ribbonDropAB, Finset.union_sdiff_distrib] using h
  obtain ⟨F₂, hF₂sub, hF₂card, hF₂pres⟩ :=
    mvs_target_reservation_exists GW (I_L \ (G.A ∩ G.B)) hGWmvs
  refine ⟨hprop, hDV, ⟨F₁ ∪ F₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.union_subset hF₁sub hF₂sub), ?_, fun E' hE' hFE' ↦ ?_⟩⟩, fun F hF ↦ ?_⟩
  · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
      _ ≤ 2 * (G.V \ (G.A ∩ G.B)).card + (G.V \ (G.A ∩ G.B)).card := Nat.add_le_add hF₁card hF₂card
      _ = 3 * (augLeftOfMid G).nonABVerts.card := by
            change _ = 3 * (G.V \ (G.A ∩ G.B)).card; omega
  · refine ⟨hF₁pres E' hE' (Finset.subset_union_left.trans hFE'), ?_⟩
    have hnoAB' : ∀ e ∈ (G.withEdges E' hE').edgeSupport,
        ∀ u ∈ e.1, u ∉ (G.withEdges E' hE').A ∩ (G.withEdges E' hE').B := fun e he ↦
      hnoAB e (hE' (show e ∈ E' from Multiset.mem_toFinset.mp he))
    refine (mvs_iff_dropAB (G.withEdges E' hE') hnoAB' hABT G.A).mpr
      ⟨Finset.inter_subset_left, ?_⟩
    have hm := hF₂pres E' hE' (Finset.subset_union_right.trans hFE')
    have hsg : (GW.withEdges E' hE').simpleGraph = (G.withEdges E' hE').simpleGraph := by
      ext x y; rw [Ribbon.simpleGraph_adj, Ribbon.simpleGraph_adj]; rfl
    rw [hsg] at hm
    change IsMinVertexSep (G.withEdges E' hE').simpleGraph (G.A \ (G.A ∩ G.B))
      ((G.B ∪ I_L) \ (G.A ∩ G.B)) (G.A \ (G.A ∩ G.B))
    simpa [GW, ribbonDropAB, Finset.union_sdiff_distrib] using hm
  · obtain ⟨_, hFcard, hFpres⟩ := Finset.mem_filter.mp hF
    refine ⟨⟨hFcard, Finset.sdiff_subset.trans hsubW⟩, fun E' hE' hFE' ↦ ?_⟩
    rw [← augLeftOfMid_withEdges G E' hE']
    refine Finset.mem_image.mpr ⟨G.withEdges E' hE', ?_, rfl⟩
    have hsk' := withEdges_isMidSkeleton hGsk E' hE'
    obtain ⟨hL', hM'⟩ := hFpres E' hE' hFE'
    have hE'le : (G.withEdges E' hE').midEdges.card ≤ G.V.card + C * d := by
      have h1 : (G.withEdges E' hE').midEdges = E' := by
        rw [← hsk'.2]; ext e; exact Multiset.mem_toFinset
      rw [h1]
      exact (Finset.card_le_card hE').trans (hGsk.2.symm ▸ hGcap)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨hsk'.1, hAd, hBd, hDV⟩, hL'⟩, hsk'⟩, hM', hE'le⟩

/-! ### Family 3: Permissible middle ribbons (`s_res = 3`, `10`-sparse) -/

/-- Valid reservation predicate for a permissible middle ribbon (`s_res = 3`): preserves `IsMiddle`,
`connFromOuter`, `disconnComps`, and retains all non-mid connecting edges. -/
@[expose]
def KeepMiddle {n : ℕ} (R : AugRibbon n) (F : Finset (NonDiagEdge n)) : Prop :=
  F.card ≤ 3 * R.nonABVerts.card ∧
    R.toRibbon.edgeSupport \ R.toRibbon.midEdges ⊆ F ∧
    ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport), F ⊆ E' →
      let T' := R.toRibbon.withEdges E' hE'
      T'.midSkeleton.IsMiddle ∧
      T'.connFromOuter = R.toRibbon.connFromOuter ∧
      T'.disconnComps = R.toRibbon.disconnComps

/-- `KeepMiddle` is `Equiv.Perm (Fin n)`-equivariant. -/
theorem KeepMiddle_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n)
    (F : Finset (NonDiagEdge n)) :
    KeepMiddle (R.mapPerm σ) (F.map (permEdgeEmb σ)) ↔ KeepMiddle R F := by
  unfold KeepMiddle
  have hcard : (F.map (permEdgeEmb σ)).card ≤ 3 * (R.mapPerm σ).nonABVerts.card ↔
      F.card ≤ 3 * R.nonABVerts.card := by
    rw [Finset.card_map, AugRibbon.mapPerm_nonABVerts, Finset.card_map]
  have hextra : (R.mapPerm σ).toRibbon.edgeSupport \ (R.mapPerm σ).toRibbon.midEdges ⊆
        F.map (permEdgeEmb σ) ↔
      R.toRibbon.edgeSupport \ R.toRibbon.midEdges ⊆ F := by
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport, Ribbon.mapPerm_midEdges,
      ← Finset.map_sdiff, Finset.map_subset_map]
  have hcomp_inj : ∀ S₁ S₂ : Finset (Finset (Fin n)),
      S₁.image (fun C ↦ C.map σ.toEmbedding) = S₂.image (fun C ↦ C.map σ.toEmbedding) ↔
        S₁ = S₂ := fun S₁ S₂ ↦ by
    have hinj : Function.Injective (fun C : Finset (Fin n) ↦ C.map σ.toEmbedding) :=
      fun C₁ C₂ h ↦ by ext x; have := Finset.ext_iff.mp h (σ x); simpa using this
    exact ⟨fun h ↦ by
      ext C; have := Finset.ext_iff.mp h (C.map σ.toEmbedding)
      simpa [Finset.mem_image, hinj.eq_iff] using this, fun h ↦ h ▸ rfl⟩
  rw [hcard, hextra]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h E' hE' hFE' ↦ ?_, fun h E'' hE'' hFE'' ↦ ?_⟩
  · have hsub : E'.map (permEdgeEmb σ) ⊆ (R.mapPerm σ).toRibbon.edgeSupport := by
      rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport]
      exact Finset.map_subset_map.mpr hE'
    obtain ⟨hM, hC, hD⟩ := h (E'.map (permEdgeEmb σ)) hsub (Finset.map_subset_map.mpr hFE')
    rw [toRibbon_withEdges_mapPerm σ R E' hE' hsub] at hM hC hD
    rw [Ribbon.mapPerm_midSkeleton, Ribbon.mapPerm_isMiddle] at hM
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_connFromOuter,
      Ribbon.mapPerm_connFromOuter, Finset.map_inj] at hC
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_disconnComps,
      Ribbon.mapPerm_disconnComps, hcomp_inj] at hD
    exact ⟨hM, hC, hD⟩
  · obtain ⟨E', hE'sub, hE'map, hEq⟩ := toRibbon_withEdges_mapPerm_back σ R E'' hE''
    have hFE' : F ⊆ E' := by
      rw [← Finset.map_subset_map (f := permEdgeEmb σ), hE'map]; exact hFE''
    obtain ⟨hM, hC, hD⟩ := h E' hE'sub hFE'
    dsimp only
    rw [hEq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_midSkeleton, Ribbon.mapPerm_isMiddle,
      Ribbon.mapPerm_connFromOuter, Ribbon.mapPerm_connFromOuter,
      Ribbon.mapPerm_disconnComps, Ribbon.mapPerm_disconnComps, hC, hD]
    exact ⟨hM, rfl, rfl⟩

/-- Helper: every `R ∈ permMiddleOfMidSet T₀` satisfies `R.toRibbon.midSkeleton = T₀` and is
proper. -/
theorem mem_permMiddleOfMidSet_props {n : ℕ} {T₀ : Ribbon n} (hsk : T₀.IsMidSkeleton)
    {R : AugRibbon n} (hR : R ∈ permMiddleOfMidSet T₀) :
    R.toRibbon.IsProper ∧ R.toRibbon.midSkeleton = T₀ ∧
      (R.toRibbon.edgeSupport \ R.toRibbon.midEdges).card ≤ T₀.disconnVerts.card := by
  classical
  simp only [permMiddleOfMidSet_eq] at hR
  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hR
  set R := augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩)
    (fun C hC ↦ Fintype.mem_piFinset.mp hf ⟨C, hC⟩)
  have hRp : R.toRibbon.IsProper := by
    rw [Ribbon.isProper_iff]
    change (T₀.midEdges ∪ T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f ⟨C, hC⟩).val.Nodup
    exact Finset.nodup _
  have hmid : R.toRibbon.midEdges = T₀.midEdges := by
    ext e
    simp only [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq,
      AugRibbon.toRibbon_E, AugRibbon.toRibbon_A, AugRibbon.toRibbon_B, R,
      augMiddleOfMid_A, augMiddleOfMid_B, augMiddleOfMid_E,
      Multiset.mem_toFinset, Finset.mem_val, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hM | hEx, h1, h2, h3⟩
      · exact hM
      · obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hEx
        obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (Fintype.mem_piFinset.mp hf ⟨C, hC⟩)
        exact (h3 u hue hu).elim
    · intro hM; exact ⟨Or.inl hM, hM.2⟩
  have hsk_eq : R.toRibbon.midSkeleton = T₀ := by
    apply Ribbon.ext
    · rfl
    · simp only [Ribbon.midSkeleton_E,
      hmid]
      rw [← hsk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
      exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsk.1)
    · rfl
    · rfl
  refine ⟨hRp, hsk_eq, ?_⟩
  have hextra_sub : R.toRibbon.edgeSupport \ R.toRibbon.midEdges ⊆
      T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f ⟨C, hC⟩ := by
    intro e he
    obtain ⟨heS, henotM⟩ := Finset.mem_sdiff.mp he
    rw [hmid] at henotM
    simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
      R,
      augMiddleOfMid_E,
      Multiset.mem_toFinset,
      Finset.mem_val, Finset.mem_union] at heS
    exact heS.resolve_left henotM
  calc (R.toRibbon.edgeSupport \ R.toRibbon.midEdges).card
      ≤ (T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f ⟨C, hC⟩).card :=
        Finset.card_le_card hextra_sub
    _ ≤ T₀.disconnComps.attach.card := Finset.card_image_le
    _ = T₀.disconnComps.card := Finset.card_attach
    _ ≤ T₀.disconnVerts.card := by
        rw [Ribbon.disconnComps_eq]; exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)

/-- Helper: `permMiddleOfMidSet` commutes with `mapPerm`. -/
theorem mem_permMiddleOfMidSet_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (T₀ : Ribbon n)
    (R : AugRibbon n) :
    R.mapPerm σ ∈ permMiddleOfMidSet (T₀.mapPerm σ) ↔ R ∈ permMiddleOfMidSet T₀ := by
  classical
  have hcross : ∀ X Y : Finset (Fin n),
      crossEdges (X.map σ.toEmbedding) (Y.map σ.toEmbedding) =
        (crossEdges X Y).map (permEdgeEmb σ) := fun X Y ↦ by
    ext e'
    simp only [Finset.mem_map, mem_crossEdges]
    constructor
    · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hu'e⟩, ⟨_, ⟨v, hv, rfl⟩, hv'e⟩⟩
      refine ⟨permEdgeEmb σ⁻¹ e', ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩,
        by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
      · exact (mem_permEdgeEmb_iff σ⁻¹ e' u).mpr (by simpa [Equiv.Perm.inv_def] using hu'e)
      · exact (mem_permEdgeEmb_iff σ⁻¹ e' v).mpr (by simpa [Equiv.Perm.inv_def] using hv'e)
    · rintro ⟨e, ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩, rfl⟩
      exact ⟨⟨σ u, ⟨u, hu, rfl⟩, (mem_permEdgeEmb_iff σ e (σ u)).mpr (by simpa using hue)⟩,
        ⟨σ v, ⟨v, hv, rfl⟩, (mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hve)⟩⟩
  have hedges : ∀ S : Finset (Fin n),
      edgesInside (S.map σ.toEmbedding) = (edgesInside S).map (permEdgeEmb σ) := fun S ↦ by
    ext e'
    simp only [Finset.mem_map, mem_edgesInside]
    constructor
    · intro h
      refine ⟨permEdgeEmb σ⁻¹ e', fun v hv ↦ ?_,
        by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
      have hv' : σ v ∈ e'.1 := by
        simpa [Equiv.Perm.inv_def] using (mem_permEdgeEmb_iff σ⁻¹ e' v).mp hv
      obtain ⟨x, hx, hEq⟩ := h (σ v) hv'
      exact (σ.injective hEq) ▸ hx
    · rintro ⟨e, he, rfl⟩ v hv
      exact ⟨σ.symm v, he _ ((mem_permEdgeEmb_iff σ e v).mp hv), by simp⟩
  have hbd : (T₀.mapPerm σ).bdEdges = T₀.bdEdges.map (permEdgeEmb σ) := by
    simp [Ribbon.bdEdges_eq, hedges, Finset.map_union]
  have hfwd : ∀ (T : Ribbon n) (τ : Equiv.Perm (Fin n)) (R' : AugRibbon n),
      R' ∈ permMiddleOfMidSet T → R'.mapPerm τ ∈ permMiddleOfMidSet (T.mapPerm τ) := by
    intro T τ R' hR'
    have hcrossτ : ∀ X Y : Finset (Fin n),
        crossEdges (X.map τ.toEmbedding) (Y.map τ.toEmbedding) =
          (crossEdges X Y).map (permEdgeEmb τ) := fun X Y ↦ by
      ext e'
      simp only [Finset.mem_map, mem_crossEdges]
      constructor
      · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hu'e⟩, ⟨_, ⟨v, hv, rfl⟩, hv'e⟩⟩
        refine ⟨permEdgeEmb τ⁻¹ e', ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩,
          by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
        · exact (mem_permEdgeEmb_iff τ⁻¹ e' u).mpr (by simpa [Equiv.Perm.inv_def] using hu'e)
        · exact (mem_permEdgeEmb_iff τ⁻¹ e' v).mpr (by simpa [Equiv.Perm.inv_def] using hv'e)
      · rintro ⟨e, ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩, rfl⟩
        exact ⟨⟨τ u, ⟨u, hu, rfl⟩, (mem_permEdgeEmb_iff τ e (τ u)).mpr (by simpa using hue)⟩,
          ⟨τ v, ⟨v, hv, rfl⟩, (mem_permEdgeEmb_iff τ e (τ v)).mpr (by simpa using hve)⟩⟩
    have hedgesτ : ∀ S : Finset (Fin n),
        edgesInside (S.map τ.toEmbedding) = (edgesInside S).map (permEdgeEmb τ) := fun S ↦ by
      ext e'
      simp only [Finset.mem_map, mem_edgesInside]
      constructor
      · intro h
        refine ⟨permEdgeEmb τ⁻¹ e', fun v hv ↦ ?_,
          by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
        have hv' : τ v ∈ e'.1 := by
          simpa [Equiv.Perm.inv_def] using (mem_permEdgeEmb_iff τ⁻¹ e' v).mp hv
        obtain ⟨x, hx, hEq⟩ := h (τ v) hv'
        exact (τ.injective hEq) ▸ hx
      · rintro ⟨e, he, rfl⟩ v hv
        exact ⟨τ.symm v, he _ ((mem_permEdgeEmb_iff τ e v).mp hv), by simp⟩
    simp only [permMiddleOfMidSet_eq] at hR' ⊢
    obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hR'
    have hpre : ∀ C' : {C' // C' ∈ (T.mapPerm τ).disconnComps},
        C'.1.map τ.symm.toEmbedding ∈ T.disconnComps := fun ⟨C', hC'⟩ ↦ by
      rw [Ribbon.mapPerm_disconnComps] at hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      have : (C.map τ.toEmbedding).map τ.symm.toEmbedding = C := by ext x; simp
      rw [this]; exact hC
    let f' : ∀ C' : {C' // C' ∈ (T.mapPerm τ).disconnComps}, NonDiagEdge n :=
      fun C' ↦ permEdgeEmb τ (f ⟨C'.1.map τ.symm.toEmbedding, hpre C'⟩)
    have hf' : f' ∈ Fintype.piFinset fun C' : {C' // C' ∈ (T.mapPerm τ).disconnComps} ↦
        crossEdges ((T.mapPerm τ).A ∩ (T.mapPerm τ).B) C'.1 := by
      rw [Fintype.mem_piFinset]
      intro C'
      have hmapC' : (C'.1.map τ.symm.toEmbedding).map τ.toEmbedding = C'.1 := by ext x; simp
      rw [show (T.mapPerm τ).A ∩ (T.mapPerm τ).B = (T.A ∩ T.B).map τ.toEmbedding from
        (Finset.map_inter _ _).symm, ← hmapC', hcrossτ]
      exact Finset.mem_map_of_mem _
        (Fintype.mem_piFinset.mp hf ⟨C'.1.map τ.symm.toEmbedding, hpre C'⟩)
    refine Finset.mem_image.mpr ⟨⟨f', hf'⟩, Finset.mem_attach _ _, ?_⟩
    apply AugRibbon.ext
    · rfl
    · rfl
    · rfl
    · change ((T.mapPerm τ).midEdges ∪ _).val =
        ((T.midEdges ∪ _).val).map (permEdgeEmb τ)
      rw [← Finset.map_val, Finset.map_union, Ribbon.mapPerm_midEdges]
      apply congrArg Finset.val
      congr 1
      ext e'
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_map, f']
      constructor
      · rintro ⟨⟨C', hC'⟩, rfl⟩
        exact ⟨f ⟨C'.map τ.symm.toEmbedding, hpre ⟨C', hC'⟩⟩,
          ⟨⟨C'.map τ.symm.toEmbedding, hpre ⟨C', hC'⟩⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨C, hC⟩, rfl⟩, rfl⟩
        have hC' : C.map τ.toEmbedding ∈ (T.mapPerm τ).disconnComps := by
          rw [Ribbon.mapPerm_disconnComps]; exact Finset.mem_image_of_mem _ hC
        have hback : (C.map τ.toEmbedding).map τ.symm.toEmbedding = C := by ext x; simp
        have hsub : (⟨(C.map τ.toEmbedding).map τ.symm.toEmbedding,
            hpre ⟨C.map τ.toEmbedding, hC'⟩⟩ : {S // S ∈ T.disconnComps}) = ⟨C, hC⟩ :=
          Subtype.ext hback
        refine ⟨⟨C.map τ.toEmbedding, hC'⟩, ?_⟩
        rw [hsub]
    · change (T.mapPerm τ).bdEdges ∪
          crossEdges ((T.mapPerm τ).A ∩ (T.mapPerm τ).B) (T.mapPerm τ).connFromOuter =
        (T.bdEdges ∪ crossEdges (T.A ∩ T.B) T.connFromOuter).map (permEdgeEmb τ)
      rw [Finset.map_union, Ribbon.mapPerm_connFromOuter,
        show (T.mapPerm τ).A ∩ (T.mapPerm τ).B = (T.A ∩ T.B).map τ.toEmbedding from
          (Finset.map_inter _ _).symm, hcrossτ]
      simp [Ribbon.bdEdges_eq, hedgesτ, Finset.map_union]
    · -- `Q_quasi` equality via bijection `C ↦ C.map τ.toEmbedding`
      change ((T.mapPerm τ).disconnComps.attach.val.map _) =
        (T.disconnComps.attach.val.map _).map
          (fun S : Finset (NonDiagEdge n) ↦ S.map (permEdgeEmb τ))
      rw [Multiset.map_map]
      have hbij : (T.mapPerm τ).disconnComps.attach =
          T.disconnComps.attach.image fun ⟨C, hC⟩ ↦
            ⟨C.map τ.toEmbedding, by
              rw [Ribbon.mapPerm_disconnComps]; exact Finset.mem_image_of_mem _ hC⟩ := by
        ext ⟨C', hC'⟩
        simp only [Finset.mem_attach, Finset.mem_image, true_iff, Subtype.mk.injEq, true_and]
        rw [Ribbon.mapPerm_disconnComps] at hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
        exact ⟨⟨C, hC⟩, rfl⟩
      have hinj : Function.Injective (fun x : {C // C ∈ T.disconnComps} ↦
          (⟨x.1.map τ.toEmbedding, by
            rw [Ribbon.mapPerm_disconnComps]; exact Finset.mem_image_of_mem _ x.2⟩ :
            {C' // C' ∈ (T.mapPerm τ).disconnComps})) := fun ⟨C₁, _⟩ ⟨C₂, _⟩ h ↦ by
        apply Subtype.ext; ext x
        have := Finset.ext_iff.mp (congrArg Subtype.val h) (τ x); simpa using this
      rw [hbij, Finset.image_val_of_injOn (fun a _ b _ h ↦ hinj h), Multiset.map_map]
      refine Multiset.map_congr rfl fun ⟨C, hC⟩ _ ↦ ?_
      dsimp only [Function.comp_def, f']
      have hback : (C.map τ.toEmbedding).map τ.symm.toEmbedding = C := by ext x; simp
      have hC' : C.map τ.toEmbedding ∈ (T.mapPerm τ).disconnComps := by
        rw [Ribbon.mapPerm_disconnComps]; exact Finset.mem_image_of_mem _ hC
      have hfeq : f ⟨(C.map τ.toEmbedding).map τ.symm.toEmbedding,
          hpre ⟨C.map τ.toEmbedding, hC'⟩⟩ = f ⟨C, hC⟩ := by
        congr 1; exact Subtype.ext hback
      rw [hfeq, show (T.mapPerm τ).A ∩ (T.mapPerm τ).B = (T.A ∩ T.B).map τ.toEmbedding from
        (Finset.map_inter _ _).symm, hcrossτ, Finset.map_erase]
  constructor
  · intro h
    have h1 := hfwd (T₀.mapPerm σ) σ⁻¹ (R.mapPerm σ) h
    have hR1 : (R.mapPerm σ).mapPerm σ⁻¹ = R := by
      rw [← AugRibbon.mapPerm_mul, inv_mul_cancel, AugRibbon.mapPerm_one]
    rw [hR1, Ribbon.mapPerm_cancel_inv] at h1; exact h1
  · exact hfwd T₀ σ R

/-- Finite set of all permissible augmented middle ribbons with mid-edge cap `|E_mid| ≤ |V| + C d`.
-/
@[expose] noncomputable def augMiddleSet (n d D_V C : ℕ) : Finset (AugRibbon n) := by
  classical
  exact ((validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
    T₀.midEdges.card ≤ T₀.V.card + C * d).biUnion permMiddleOfMidSet

/-- BiUnion formula for `augMiddleSet`. -/
theorem augMiddleSet_eq (n d D_V C : ℕ) :
    augMiddleSet n d D_V C =
      @Finset.biUnion _ _ (Classical.decEq _)
        ((validMiddleMidSkeletons n d D_V).filter fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d)
        permMiddleOfMidSet := by
  classical ext R; simp [augMiddleSet]

/-- Membership characterization for `augMiddleSet`. -/
theorem mem_augMiddleSet {n d D_V C : ℕ} {R : AugRibbon n} :
    R ∈ augMiddleSet n d D_V C ↔ ∃ T₀ ∈ validMiddleMidSkeletons n d D_V,
      T₀.midEdges.card ≤ T₀.V.card + C * d ∧ R ∈ permMiddleOfMidSet T₀ := by
  classical simp [augMiddleSet, and_assoc]

/-- `augMiddleSet` is `Equiv.Perm (Fin n)`-invariant. -/
theorem mem_augMiddleSet_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    R.mapPerm σ ∈ augMiddleSet n d D_V C ↔ R ∈ augMiddleSet n d D_V C := by
  classical
  have hbase : ∀ T₀ : Ribbon n,
      (T₀.mapPerm σ ∈ validMiddleMidSkeletons n d D_V ∧
        (T₀.mapPerm σ).midEdges.card ≤ (T₀.mapPerm σ).V.card + C * d) ↔
      (T₀ ∈ validMiddleMidSkeletons n d D_V ∧ T₀.midEdges.card ≤ T₀.V.card + C * d) := by
    intro T₀
    have h1 : T₀.mapPerm σ ∈ validMiddleMidSkeletons n d D_V ↔
        T₀ ∈ validMiddleMidSkeletons n d D_V := by
      simp only [mem_validMiddleMidSkeletons, mem_properRibbonsLe,
        Ribbon.mapPerm_isProper, Ribbon.mapPerm_isMiddle, Ribbon.mapPerm_isMidSkeleton]
      simp
    have h2 : (T₀.mapPerm σ).midEdges.card ≤ (T₀.mapPerm σ).V.card + C * d ↔
        T₀.midEdges.card ≤ T₀.V.card + C * d := by
      rw [Ribbon.mapPerm_midEdges, Finset.card_map]; simp
    exact and_congr h1 h2
  unfold augMiddleSet
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨T₁, hT₁, hR₁⟩
    have hinv := Ribbon.mapPerm_inv_cancel σ T₁
    refine ⟨T₁.mapPerm σ⁻¹, (hbase (T₁.mapPerm σ⁻¹)).mp (by rw [hinv]; exact hT₁),
      (mem_permMiddleOfMidSet_mapPerm σ (T₁.mapPerm σ⁻¹) R).mp (by rw [hinv]; exact hR₁)⟩
  · rintro ⟨T₀, hT₀, hR₀⟩
    exact ⟨T₀.mapPerm σ, (hbase T₀).mpr hT₀, (mem_permMiddleOfMidSet_mapPerm σ T₀ R).mpr hR₀⟩

/-- Reservation existence for permissible middle ribbons (`s_res = 3`): reserves MVS paths
(`≤ |V|`), BFS spanning forest for `connFromOuter` + each `C ∈ disconnComps` (`≤ |V|`), and the
connecting `extraEdges` (`≤ |V|`). -/
theorem augMiddleSet_valid {n d D_V C : ℕ} {R : AugRibbon n} (hR : R ∈ augMiddleSet n d D_V C) :
    R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧ (validResFinset KeepMiddle R).Nonempty ∧
      ∀ F ∈ validResFinset KeepMiddle R,
        (F.card ≤ 3 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ augMiddleSet n d D_V C := by
  classical
  obtain ⟨T₀, hT₀, hRperm⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨hT₀v, hT₀cap⟩ := Finset.mem_filter.mp hT₀
  obtain ⟨hT₀p, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
  obtain ⟨_, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hT₀p
  obtain ⟨hRp, hsk_eq, hextra_card⟩ := mem_permMiddleOfMidSet_props hT₀sk hRperm
  have hperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hRperm
  have hR_mid : R.toRibbon.IsMiddle :=
    (Ribbon.isMiddle_iff_midSkeleton R.toRibbon).mpr (hsk_eq ▸ hT₀mid)
  have hRV : R.V = T₀.V := congrArg Ribbon.V hsk_eq
  have hRA : R.A = T₀.A := congrArg Ribbon.A hsk_eq
  have hRB : R.B = T₀.B := congrArg Ribbon.B hsk_eq
  have hsk_idem : ∀ (S : Ribbon n), S.IsMidSkeleton → S.midSkeleton = S := fun S hS ↦ by
    apply Ribbon.ext <;> try rfl
    simp only [Ribbon.midSkeleton_E]
    rw [← hS.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
    exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hS.1)
  have hT₀_idem : T₀.midSkeleton = T₀ := hsk_idem T₀ hT₀sk
  -- 1. Reserve MVS edges `F₁` via `middle_reservation_exists` on `R.toRibbon` (`≤ |V|`)
  obtain ⟨F₁, hF₁sub, hF₁card, hF₁pres⟩ := middle_reservation_exists R.toRibbon hperm.1
  -- 2. Reserve BFS edges `F₂` on `T₀.simpleGraph` for `T₀.connFromOuter` (`≤ |connFromOuter|`)
  set Outer := (T₀.A ∪ T₀.B) \ (T₀.A ∩ T₀.B)
  have hreach_conn : ∀ v ∈ Outer ∪ T₀.connFromOuter,
      ∃ r ∈ Outer, ∃ p : T₀.simpleGraph.Walk v r,
        ∀ x ∈ p.support, x ∈ Outer ∪ T₀.connFromOuter := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvO | hvC
    · exact ⟨v, hvO, SimpleGraph.Walk.nil, fun x hx ↦ by
        rw [show x = v by simpa using hx]; exact Finset.mem_union_left _ hvO⟩
    · obtain ⟨_, u, huO, ⟨p⟩⟩ := Finset.mem_filter.mp hvC
      let p' : T₀.simpleGraph.Walk v u := p.map ⟨id, fun h ↦ hT₀_idem ▸ h⟩
      refine ⟨u, huO, p', fun x hx ↦ ?_⟩
      by_cases hxO : x ∈ Outer
      · exact Finset.mem_union_left _ hxO
      · by_cases hxAB : x ∈ T₀.A ∩ T₀.B
        · have hvnotAB : v ∉ T₀.A ∩ T₀.B := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvC).1).2
              (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
          have hnoAB : ∀ {a b : Fin n} (q : T₀.simpleGraph.Walk a b),
              a ∉ T₀.A ∩ T₀.B → ∀ z ∈ q.support, z ∉ T₀.A ∩ T₀.B := by
            intro a b q
            induction q with
            | @nil a => intro ha z hz; rw [show z = a by simpa using hz]; exact ha
            | @cons a₁ b₁ c₁ hab₁ q' ih =>
              intro ha₁ z hz
              have hmid : (⟨s(a₁, b₁), Sym2.mk_isDiag_iff.not.mpr hab₁.ne⟩ : NonDiagEdge n) ∈
                  T₀.midEdges := by
                rw [← hT₀sk.2]; exact Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hab₁).2
              have hb₁ : b₁ ∉ T₀.A ∩ T₀.B :=
                (Finset.mem_filter.mp hmid).2.2.2 b₁ (Sym2.mem_mk_right _ _)
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ha₁
              · exact ih hb₁ z hz'
          exact (hnoAB p' hvnotAB x hx hxAB).elim
        · have hxnotU : x ∉ T₀.A ∪ T₀.B := fun hxU ↦ hxO (Finset.mem_sdiff.mpr ⟨hxU, hxAB⟩)
          have hxV : x ∈ T₀.V :=
            Ribbon.walk_mem_V T₀ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvC).1).1 p' x hx
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxV, hxnotU⟩, u, huO, hT₀_idem.symm ▸ ⟨p'.dropUntil x hx⟩⟩)
  obtain ⟨F₂raw, hF₂prop, hF₂card, hF₂reach⟩ := exists_bfs_forest_edges T₀.simpleGraph
    (Outer ∪ T₀.connFromOuter) Outer Finset.subset_union_left hreach_conn
  let F₂ : Finset (NonDiagEdge n) := R.toRibbon.midEdges.filter fun e ↦ e.1 ∈ F₂raw
  have hF₂_sub : F₂ ⊆ R.toRibbon.edgeSupport :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hF₂_card : F₂.card ≤ T₀.connFromOuter.card :=
    (Finset.card_le_card_of_injOn Subtype.val (fun _ he ↦ (Finset.mem_filter.mp he).2)
      fun _ _ _ _ h ↦ Subtype.ext h).trans (hF₂card.trans (Finset.card_le_card fun _ hx ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2))
  -- 3. Reserve spanning-tree edges `F_C` for each `C ∈ T₀.disconnComps` (`≤ |disconnVerts|`)
  have hcomp_tree : ∀ C ∈ T₀.disconnComps,
      ∃ F_C : Finset (NonDiagEdge n), F_C ⊆ R.toRibbon.midEdges ∧ F_C.card ≤ C.card ∧
        ∃ r ∈ C, ∀ v ∈ C,
          (SimpleGraph.fromEdgeSet
            ((F_C.image Subtype.val : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Reachable
            v r := by
    intro C hC
    obtain ⟨⟨r, hrC⟩, hCsub⟩ := Ribbon.disconnComps_nonempty_and_subset T₀ hC
    have hreachC : ∀ v ∈ C, ∃ u ∈ ({r} : Finset (Fin n)), ∃ p : T₀.simpleGraph.Walk v u,
        ∀ x ∈ p.support, x ∈ C := by
      intro v hvC
      have hv_r : T₀.simpleGraph.Reachable v r := by
        rw [Ribbon.disconnComps_eq] at hC
        obtain ⟨z, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hC
        have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvC).2
        have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hrC).2
        rw [hT₀_idem] at h1 h2; exact h1.symm.trans h2
      obtain ⟨p⟩ := hv_r
      refine ⟨r, Finset.mem_singleton_self r, p, fun x hx ↦ ?_⟩
      have hstay : ∀ {a b : Fin n} (q : T₀.simpleGraph.Walk a b),
          a ∈ C → ∀ z ∈ q.support, z ∈ C := by
        intro a b q
        induction q with
        | @nil a => intro ha z hz; rw [show z = a by simpa using hz]; exact ha
        | @cons a₁ b₁ c₁ hab₁ q' ih =>
          intro ha₁ z hz
          have ha₁D := hCsub ha₁
          have hmem := (Ribbon.simpleGraph_adj.mp hab₁).2
          have hmid : (⟨s(a₁, b₁), Sym2.mk_isDiag_iff.not.mpr hab₁.ne⟩ : NonDiagEdge n) ∈
              T₀.midEdges := by rw [← hT₀sk.2]; exact Multiset.mem_toFinset.mpr hmem
          have hb₁V : b₁ ∈ T₀.V := T₀.hE _ hmem b₁ (Sym2.mem_mk_right _ _)
          have hb₁notAB : b₁ ∉ T₀.A ∩ T₀.B :=
            (Finset.mem_filter.mp hmid).2.2.2 b₁ (Sym2.mem_mk_right _ _)
          have hb₁notU : b₁ ∉ T₀.A ∪ T₀.B := fun hb₁U ↦ (Finset.mem_sdiff.mp ha₁D).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha₁D).1, b₁,
              Finset.mem_sdiff.mpr ⟨hb₁U, hb₁notAB⟩, hT₀_idem.symm ▸ hab₁.reachable⟩)
          have hb₁notC : b₁ ∉ T₀.connFromOuter := fun hb₁c ↦ by
            obtain ⟨_, u₀, hu₀, hru⟩ := Finset.mem_filter.mp hb₁c
            exact (Finset.mem_sdiff.mp ha₁D).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp ha₁D).1, u₀, hu₀, (hT₀_idem.symm ▸ hab₁.reachable).trans hru⟩)
          have hb₁D : b₁ ∈ T₀.disconnVerts :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb₁V, hb₁notU⟩, hb₁notC⟩
          have hb₁C : b₁ ∈ C := by
            rw [Ribbon.disconnComps_eq] at hC
            obtain ⟨z₀, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hC
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb₁D,
              ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha₁).2.trans
                (hT₀_idem.symm ▸ hab₁.reachable)⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha₁
          · exact ih hb₁C z hz'
      exact hstay p hvC x hx
    obtain ⟨FCraw, hFCprop, hFCcard, hFCreach⟩ := exists_bfs_forest_edges T₀.simpleGraph
      C {r} (Finset.singleton_subset_iff.mpr hrC) hreachC
    let F_C : Finset (NonDiagEdge n) := R.toRibbon.midEdges.filter fun e ↦ e.1 ∈ FCraw
    have hRmid_eq : R.toRibbon.midEdges = T₀.edgeSupport := by
      have := congrArg Ribbon.edgeSupport hsk_eq
      simpa [Ribbon.edgeSupport_eq] using this
    refine ⟨F_C, Finset.filter_subset _ _, ?_, r, hrC, fun v hvC ↦ ?_⟩
    · have hinj : F_C.card ≤ FCraw.card :=
        Finset.card_le_card_of_injOn Subtype.val (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      exact hinj.trans (hFCcard.trans (Finset.card_le_card Finset.sdiff_subset))
    · obtain ⟨u, hu, p, _⟩ := hFCreach v hvC
      have hur : u = r := Finset.mem_singleton.mp hu
      subst hur
      refine ⟨p.map ⟨id, fun {x y} hxy ↦ ?_⟩⟩
      obtain ⟨hmem, hne⟩ := hxy
      refine ⟨?_, hne⟩
      have hadj : T₀.simpleGraph.Adj x y := (hFCprop s(x, y) hmem).1
      have heT₀ : (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : NonDiagEdge n) ∈ T₀.edgeSupport :=
        Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadj).2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩,
         Finset.mem_filter.mpr ⟨hRmid_eq.symm ▸ heT₀, hmem⟩, rfl⟩)
  let F₃ : Finset (NonDiagEdge n) :=
    T₀.disconnComps.attach.biUnion fun ⟨C, hC⟩ ↦ Classical.choose (hcomp_tree C hC)
  let F_ex : Finset (NonDiagEdge n) := R.toRibbon.edgeSupport \ R.toRibbon.midEdges
  let F₀ : Finset (NonDiagEdge n) := F₁ ∪ F₂ ∪ F₃ ∪ F_ex
  have hF₃_sub : F₃ ⊆ R.toRibbon.edgeSupport := Finset.biUnion_subset.mpr fun ⟨C, hC⟩ _ ↦
    (Classical.choose_spec (hcomp_tree C hC)).1.trans (Finset.filter_subset _ _)
  have hF₀_sub : F₀ ⊆ R.toRibbon.edgeSupport :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hF₁sub hF₂_sub) hF₃_sub)
      Finset.sdiff_subset
  have hF₃_card : F₃.card ≤ T₀.disconnVerts.card := by
    have hpart := Ribbon.disconnComps_partition T₀
    calc F₃.card ≤ ∑ x ∈ T₀.disconnComps.attach, (Classical.choose (hcomp_tree x.1 x.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ T₀.disconnComps.attach, x.1.card :=
          Finset.sum_le_sum fun x _ ↦ (Classical.choose_spec (hcomp_tree x.1 x.2)).2.1
      _ = ∑ C ∈ T₀.disconnComps, C.card := Finset.sum_attach T₀.disconnComps Finset.card
      _ = (T₀.disconnComps.biUnion id).card := (Finset.card_biUnion hpart.1).symm
      _ = T₀.disconnVerts.card := by rw [hpart.2]
  have hdisj_cd : Disjoint T₀.connFromOuter T₀.disconnVerts := Finset.disjoint_sdiff
  have hF₂₃_card : F₂.card + F₃.card ≤ R.nonABVerts.card := by
    have hWsub : T₀.connFromOuter ∪ T₀.disconnVerts ⊆ T₀.V \ (T₀.A ∩ T₀.B) :=
      Finset.union_subset
        ((Finset.filter_subset _ _).trans
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
            (Finset.inter_subset_left.trans Finset.subset_union_left)))
        (Finset.sdiff_subset.trans
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
            (Finset.inter_subset_left.trans Finset.subset_union_left)))
    calc F₂.card + F₃.card
        ≤ T₀.connFromOuter.card + T₀.disconnVerts.card := Nat.add_le_add hF₂_card hF₃_card
      _ = (T₀.connFromOuter ∪ T₀.disconnVerts).card := (Finset.card_union_of_disjoint hdisj_cd).symm
      _ ≤ (T₀.V \ (T₀.A ∩ T₀.B)).card := Finset.card_le_card hWsub
      _ = R.nonABVerts.card := by simp only [AugRibbon.nonABVerts_eq, hRV, hRA, hRB]
  have hF₀_card : F₀.card ≤ 3 * R.nonABVerts.card := by
    have h1 : F₁.card ≤ R.nonABVerts.card := hF₁card
    have h4 : F_ex.card ≤ R.nonABVerts.card :=
      hextra_card.trans ((Finset.card_le_card (Finset.sdiff_subset.trans
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
          ((Finset.inter_subset_left (s₂ := T₀.B)).trans Finset.subset_union_left)))).trans_eq
        (by simp only [AugRibbon.nonABVerts_eq, hRV, hRA, hRB]))
    have hu1 := Finset.card_union_le (F₁ ∪ F₂ ∪ F₃) F_ex
    have hu2 := Finset.card_union_le (F₁ ∪ F₂) F₃
    have hu3 := Finset.card_union_le F₁ F₂
    change (F₁ ∪ F₂ ∪ F₃ ∪ F_ex).card ≤ 3 * R.nonABVerts.card
    omega
  have hF₀_keep : KeepMiddle R F₀ := by
    refine ⟨hF₀_card, Finset.subset_union_right, fun E' hE' hFE' ↦ ?_⟩
    set T' := R.toRibbon.withEdges E' hE'
    have hF₁E' : F₁ ⊆ E' := ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left).trans hFE'
    have hF₂E' : F₂ ⊆ E' := ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left).trans hFE'
    have hF₃E' : F₃ ⊆ E' := (Finset.subset_union_right.trans Finset.subset_union_left).trans hFE'
    have hT'_mid : T'.midSkeleton.IsMiddle :=
      (Ribbon.isMiddle_iff_midSkeleton T').mp ((hF₁pres E' hE' hF₁E').2.2 hR_mid)
    have hsk_le : ∀ {x y : Fin n}, T'.midSkeleton.simpleGraph.Adj x y →
        R.toRibbon.midSkeleton.simpleGraph.Adj x y := by
      intro x y h
      rw [Ribbon.simpleGraph_adj] at h ⊢
      refine ⟨h.1, ?_⟩
      simp only [Ribbon.midSkeleton_E,
        Finset.mem_val, Ribbon.midEdges_eq,
        Ribbon.edgeSupport_eq, Finset.mem_filter, Multiset.mem_toFinset] at h ⊢
      exact ⟨Multiset.mem_toFinset.mp (hE' h.2.1), h.2.2⟩
    have hRmid_eq : R.toRibbon.midEdges = T₀.edgeSupport := by
      have := congrArg Ribbon.edgeSupport hsk_eq
      simpa [Ribbon.edgeSupport_eq] using this
    have hT'V : T'.V = T₀.V := hRV
    have hT'A : T'.A = T₀.A := hRA
    have hT'B : T'.B = T₀.B := hRB
    have hconn_eq : T'.connFromOuter = R.toRibbon.connFromOuter := by
      have hRC : R.toRibbon.connFromOuter = T₀.connFromOuter := by
        ext v
        have hp_sk : T₀.midSkeleton = T₀ := by
          apply Ribbon.ext
          · rfl
          · simp only [Ribbon.midSkeleton_E
            ]
            rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
            exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)
          · rfl
          · rfl
        simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, hsk_eq, hp_sk,
          show R.toRibbon.V = T₀.V from hT'V, show R.toRibbon.A = T₀.A from hT'A,
          show R.toRibbon.B = T₀.B from hT'B]
      ext v
      constructor
      · intro hv
        obtain ⟨hvW, u, huO, hru⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvW, u, huO,
          SimpleGraph.Reachable.mono (fun _ _ h ↦ hsk_le h) hru⟩
      · intro hv
        have hvT₀ : v ∈ T₀.connFromOuter := hRC ▸ hv
        obtain ⟨r, hrO, p, _⟩ := hF₂reach v (Finset.mem_union_right _ hvT₀)
        have hlift : T'.midSkeleton.simpleGraph.Reachable v r := by
          refine ⟨p.map ⟨id, fun {x y} hxy ↦ ?_⟩⟩
          obtain ⟨hmem, hne⟩ := hxy
          have hadj : T₀.simpleGraph.Adj x y := (hF₂prop s(x, y) hmem).1
          have heT₀ : (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : NonDiagEdge n) ∈
              T₀.edgeSupport := Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadj).2
          have heM : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ R.toRibbon.midEdges :=
            hRmid_eq.symm ▸ heT₀
          have heE' : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E' :=
            hF₂E' (Finset.mem_filter.mpr ⟨heM, hmem⟩)
          rw [Ribbon.simpleGraph_adj]
          refine ⟨hne, ?_⟩
          simp only [Ribbon.midSkeleton_E,
            Finset.mem_val, Ribbon.midEdges_eq,
            Ribbon.edgeSupport_eq, Finset.mem_filter, Multiset.mem_toFinset]
          exact ⟨heE', (Finset.mem_filter.mp heM).2⟩
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, r, ?_, hlift⟩
        simpa only [hT'A, hT'B] using hrO
    have hdisconn_eq : T'.disconnComps = R.toRibbon.disconnComps := by
      have hdv_eq : T'.disconnVerts = R.toRibbon.disconnVerts := by
        simp only [Ribbon.disconnVerts_eq, hconn_eq]; rfl
      have hRD : R.toRibbon.disconnComps = T₀.disconnComps := by
        have hp_sk : T₀.midSkeleton = T₀ := by
          apply Ribbon.ext
          · rfl
          · simp only [Ribbon.midSkeleton_E
            ]
            rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
            exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)
          · rfl
          · rfl
        have hdv0 : R.toRibbon.disconnVerts = T₀.disconnVerts := by
          have hRC : R.toRibbon.connFromOuter = T₀.connFromOuter := by
            ext v
            simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, hsk_eq, hp_sk,
              show R.toRibbon.V = T₀.V from hT'V, show R.toRibbon.A = T₀.A from hT'A,
              show R.toRibbon.B = T₀.B from hT'B]
          simp only [Ribbon.disconnVerts_eq, hRC, show R.toRibbon.V = T₀.V from hT'V,
            show R.toRibbon.A = T₀.A from hT'A, show R.toRibbon.B = T₀.B from hT'B]
        ext C
        simp only [Ribbon.disconnComps_eq, Finset.mem_image, hdv0, hsk_eq, hp_sk]
      -- Each `v ∈ T'.disconnVerts` has the EXACT SAME reachable component in `T'.midSkeleton` as
      -- in `R.toRibbon.midSkeleton`!
      have hreach_iff : ∀ v ∈ R.toRibbon.disconnVerts, ∀ w ∈ R.toRibbon.disconnVerts,
          T'.midSkeleton.simpleGraph.Reachable v w ↔
            R.toRibbon.midSkeleton.simpleGraph.Reachable v w := by
        intro v hv w hw
        constructor
        · exact SimpleGraph.Reachable.mono fun _ _ h ↦ hsk_le h
        · intro hvw
          have hCv : R.toRibbon.disconnVerts.filter
              (fun x ↦ R.toRibbon.midSkeleton.simpleGraph.Reachable v x) ∈ T₀.disconnComps := by
            rw [← hRD]; exact Finset.mem_image_of_mem _ hv
          set C := R.toRibbon.disconnVerts.filter
            (fun x ↦ R.toRibbon.midSkeleton.simpleGraph.Reachable v x)
          have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
          have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hw, hvw⟩
          obtain ⟨hFCsub, _, r, _, hFCr⟩ := Classical.choose_spec (hcomp_tree C hCv)
          have hFC_in_T' : ∀ {x y : Fin n},
              (SimpleGraph.fromEdgeSet (((Classical.choose (hcomp_tree C hCv)).image Subtype.val :
                Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Adj x y →
                T'.midSkeleton.simpleGraph.Adj x y := by
            intro x y ⟨hmem, hne⟩
            obtain ⟨e, heFC, heval⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
            have heEq : (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : NonDiagEdge n) = e :=
              Subtype.ext heval.symm
            have heM : e ∈ R.toRibbon.midEdges := hFCsub heFC
            have heE' : e ∈ E' :=
              hF₃E' (Finset.mem_biUnion.mpr ⟨⟨C, hCv⟩, Finset.mem_attach _ _, heFC⟩)
            rw [← heEq] at heE' heM
            rw [Ribbon.simpleGraph_adj]
            refine ⟨hne, ?_⟩
            simp only [Ribbon.midSkeleton_E,
              Finset.mem_val, Ribbon.midEdges_eq,
              Ribbon.edgeSupport_eq, Finset.mem_filter, Multiset.mem_toFinset]
            exact ⟨heE', (Finset.mem_filter.mp heM).2⟩
          exact (SimpleGraph.Reachable.mono (fun _ _ h ↦ hFC_in_T' h) (hFCr v hvC)).trans
            (SimpleGraph.Reachable.mono (fun _ _ h ↦ hFC_in_T' h) (hFCr w hwC)).symm
      ext C
      simp only [Ribbon.disconnComps_eq, hdv_eq, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, by
          ext w; simp only [Finset.mem_filter]
          exact and_congr_right fun hw ↦ (hreach_iff v hv w hw).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, by
          ext w; simp only [Finset.mem_filter]
          exact and_congr_right (hreach_iff v hv w)⟩
    exact ⟨hT'_mid, hconn_eq, hdisconn_eq⟩
  refine ⟨hRp, hRV ▸ hDV, ⟨F₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hF₀_sub, hF₀_keep⟩⟩, fun F hF ↦ ?_⟩
  · obtain ⟨_, hFcard, hFex, hFpres⟩ := Finset.mem_filter.mp hF
    have hFunres : R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts := fun e he ↦ by
      obtain ⟨heE, henotF⟩ := Finset.mem_sdiff.mp he
      have heM : e ∈ R.toRibbon.midEdges := by
        by_contra hnotM
        exact henotF (hFex (Finset.mem_sdiff.mpr ⟨heE, hnotM⟩))
      exact mem_edgesInside.mpr fun u hu ↦ Finset.mem_sdiff.mpr
        ⟨R.hE e (Multiset.mem_toFinset.mp heE) u hu, (Finset.mem_filter.mp heM).2.2.2 u hu⟩
    refine ⟨⟨hFcard, hFunres⟩, fun E' hE' hFE' ↦ ?_⟩
    set R' := R.withEdges E' hE'
    set T' := R'.toRibbon.midSkeleton
    obtain ⟨hT'mid, hT'conn, hT'disc⟩ := hFpres E' hE' hFE'
    have hT'V : T'.V = T₀.V := hRV
    have hT'A : T'.A = T₀.A := hRA
    have hT'B : T'.B = T₀.B := hRB
    have hT'sk : T'.IsMidSkeleton := R'.toRibbon.midSkeleton_isMidSkeleton
    have hT'cap : T'.midEdges.card ≤ T'.V.card + C * d := by
      have h1 : T'.midEdges = R'.toRibbon.midEdges := by
        rw [← hT'sk.2]; ext e; simp [T', Ribbon.edgeSupport_eq]
      have hsubM : R'.toRibbon.midEdges ⊆ T₀.midEdges := by
        intro e he
        have heS : e ∈ E' := by
          simpa [R', Ribbon.edgeSupport_eq] using
            (Finset.mem_filter.mp he).1
        have heRM : e ∈ R.toRibbon.midEdges :=
          Finset.mem_filter.mpr ⟨hE' heS, (Finset.mem_filter.mp he).2⟩
        have hRM : R.toRibbon.midEdges = T₀.midEdges := by
          have := congrArg Ribbon.edgeSupport hsk_eq
          rw [hT₀sk.2] at this
          simpa [Ribbon.edgeSupport_eq] using this
        exact hRM ▸ heRM
      rw [h1, hT'V]
      exact (Finset.card_le_card hsubM).trans hT₀cap
    have hT'mem : T' ∈ (validMiddleMidSkeletons n d D_V).filter fun T ↦
        T.midEdges.card ≤ T.V.card + C * d :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hT'sk.1, hT'A ▸ hAd, hT'B ▸ hBd, hT'V ▸ hDV⟩, hT'mid, hT'sk⟩,
        hT'cap⟩
    refine Finset.mem_biUnion.mpr ⟨T', hT'mem, ?_⟩
    -- Prove `R' ∈ permMiddleOfMidSet T'` using the SAME connecting-edge choice `f`!
    simp only [permMiddleOfMidSet_eq] at hRperm ⊢
    obtain ⟨⟨f, hf⟩, _, hReq⟩ := Finset.mem_image.mp hRperm
    have hsk1 : T'.midSkeleton = T' := hsk_idem T' hT'sk
    have hc1 : T'.connFromOuter = R'.toRibbon.connFromOuter := by
      ext v; simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, hsk1]; rfl
    have hc0 : R.toRibbon.connFromOuter = T₀.connFromOuter := by
      ext v; simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, hsk_eq, hT₀_idem,
        show R.toRibbon.V = T₀.V from hT'V, show R.toRibbon.A = T₀.A from hT'A,
        show R.toRibbon.B = T₀.B from hT'B]
    have hT'conn0 : T'.connFromOuter = T₀.connFromOuter := hc1.trans (hT'conn.trans hc0)
    have hT'disc0 : T'.disconnComps = T₀.disconnComps := by
      have hd1 : T'.disconnVerts = R'.toRibbon.disconnVerts := by
        simp only [Ribbon.disconnVerts_eq, hc1]; rfl
      have h1 : T'.disconnComps = R'.toRibbon.disconnComps := by
        ext C; simp only [Ribbon.disconnComps_eq, Finset.mem_image, hd1, hsk1, T']
      have hd0 : R.toRibbon.disconnVerts = T₀.disconnVerts := by
        simp only [Ribbon.disconnVerts_eq, hc0, show R.toRibbon.V = T₀.V from hT'V,
          show R.toRibbon.A = T₀.A from hT'A, show R.toRibbon.B = T₀.B from hT'B]
      have h2 : R.toRibbon.disconnComps = T₀.disconnComps := by
        ext C; simp only [Ribbon.disconnComps_eq, Finset.mem_image, hd0, hsk_eq, hT₀_idem]
      exact h1.trans (hT'disc.trans h2)
    let f' : ∀ C : {C // C ∈ T'.disconnComps}, NonDiagEdge n :=
      fun C ↦ f ⟨C.1, hT'disc0 ▸ C.2⟩
    have hf' : f' ∈ Fintype.piFinset fun C : {C // C ∈ T'.disconnComps} ↦
        crossEdges (T'.A ∩ T'.B) C.1 := by
      rw [Fintype.mem_piFinset]; intro C
      rw [hT'A, hT'B]; exact Fintype.mem_piFinset.mp hf ⟨C.1, hT'disc0 ▸ C.2⟩
    refine Finset.mem_image.mpr ⟨⟨f', hf'⟩, Finset.mem_attach _ _, ?_⟩
    apply AugRibbon.ext <;> try rfl
    · -- `E`: `T'.midEdges ∪ extraEdges = E'`
      change (T'.midEdges ∪ _).val = E'.val
      congr 1; ext e
      have hT'mid_eq : T'.midEdges = R'.toRibbon.midEdges := by
        rw [← hT'sk.2]; ext x; simp [T', Ribbon.edgeSupport_eq]
      have hR'mid_iff : e ∈ R'.toRibbon.midEdges ↔ e ∈ E' ∧ e ∈ R.toRibbon.midEdges := by
        simp only [Ribbon.midEdges_eq, Finset.mem_filter]
        have h1 : e ∈ R'.toRibbon.edgeSupport ↔ e ∈ E' := by simp [R', Ribbon.edgeSupport_eq]
        rw [h1]; exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, ⟨hE' h, h'⟩⟩, fun ⟨h, ⟨_, h'⟩⟩ ↦ ⟨h, h'⟩⟩
      have hex_eq : (T'.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f' ⟨C, hC⟩) =
          R.toRibbon.edgeSupport \ R.toRibbon.midEdges := by
        have hRM : R.toRibbon.midEdges = T₀.midEdges := by
          have := congrArg Ribbon.edgeSupport hsk_eq; rw [hT₀sk.2] at this
          simpa [Ribbon.edgeSupport_eq] using this
        have hRE : R.toRibbon.edgeSupport =
            T₀.midEdges ∪ (T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f ⟨C, hC⟩) := by
          rw [← hReq]; ext x
          simp only [augMiddleOfMid_E, Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
            Multiset.mem_toFinset, Finset.mem_val]
        have hdisj : Disjoint T₀.midEdges
            (T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ f ⟨C, hC⟩) := by
          rw [Finset.disjoint_left]; intro x hxM hxEx
          obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hxEx
          obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (Fintype.mem_piFinset.mp hf ⟨C, hC⟩)
          exact (Finset.mem_filter.mp hxM).2.2.2 u hue hu
        rw [hRE, hRM, Finset.union_sdiff_cancel_left hdisj]
        ext x; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, f']
        exact ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hT'disc0 ▸ hC, h⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hT'disc0.symm ▸ hC, h⟩⟩
      rw [Finset.mem_union, hT'mid_eq, hR'mid_iff, hex_eq]
      exact ⟨fun h ↦ h.elim And.left fun heEx ↦ hFE' (hFex heEx),
        fun heE' ↦ if heM : e ∈ R.toRibbon.midEdges then Or.inl ⟨heE', heM⟩
          else Or.inr (Finset.mem_sdiff.mpr ⟨hE' heE', heM⟩)⟩
    · -- `F_miss`
      change T'.bdEdges ∪ crossEdges (T'.A ∩ T'.B) T'.connFromOuter = R.F_miss
      rw [← hReq]
      change T'.bdEdges ∪ crossEdges (T'.A ∩ T'.B) T'.connFromOuter =
        T₀.bdEdges ∪ crossEdges (T₀.A ∩ T₀.B) T₀.connFromOuter
      rw [hT'conn0]; simp only [Ribbon.bdEdges_eq, hT'A, hT'B]
    · -- `Q_quasi`
      change (T'.disconnComps.attach.val.map _) = R.Q_quasi; rw [← hReq]
      change (T'.disconnComps.attach.val.map fun ⟨C, hC⟩ ↦
          (crossEdges (T'.A ∩ T'.B) C).erase (f' ⟨C, hC⟩)) =
        T₀.disconnComps.attach.val.map fun ⟨C, hC⟩ ↦
          (crossEdges (T₀.A ∩ T₀.B) C).erase (f ⟨C, hC⟩)
      have hT'AB : T'.A ∩ T'.B = T₀.A ∩ T₀.B := by rw [hT'A, hT'B]
      have hcast : ∀ (S₁ S₂ : Finset (Finset (Fin n))) (_ : S₁ = S₂)
          (g₁ : ∀ C ∈ S₁, Finset (NonDiagEdge n)) (g₂ : ∀ C ∈ S₂, Finset (NonDiagEdge n)),
          (∀ C (h1 : C ∈ S₁) (h2 : C ∈ S₂), g₁ C h1 = g₂ C h2) →
          S₁.attach.val.map (fun ⟨C, hC⟩ ↦ g₁ C hC) =
            S₂.attach.val.map (fun ⟨C, hC⟩ ↦ g₂ C hC) := by
        rintro S _ rfl g₁ g₂ hEq; exact Multiset.map_congr rfl fun ⟨C, hC⟩ _ ↦ hEq C hC hC
      exact hcast T'.disconnComps T₀.disconnComps hT'disc0
        (fun C hC ↦ (crossEdges (T'.A ∩ T'.B) C).erase (f' ⟨C, hC⟩))
        (fun C hC ↦ (crossEdges (T₀.A ∩ T₀.B) C).erase (f ⟨C, hC⟩))
        fun C h1 h2 ↦ by dsimp only [f']; rw [hT'AB]

end Papers.arxiv_2111_09250
