module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.OuterHomeoRat
public import Papers.arxiv_2104_03999.ShadowingEngine
public import Papers.arxiv_2104_03999.SpecialMaps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Perturbation Lift Infrastructure and Circle Arc Covering Helpers (`arXiv:2104.03999`)

Supporting lemmas for Section 3.3 perturbations (`g ↦ σ ↦ θ`) and Theorem 2:
- `MarkedPartitionInQPi`: cutpoints of a `MarkedCirclePartition` lying in `qPiSet`, and
  disjointness of their circle projections from `((↑) '' ℚ)`.
- `IsNicePALift`: piecewise affine lifts whose non-differentiability points lie in `qPiSet` and
  which map `qPiSet` into `ℚ`, verified for `hCompLift F` (`F ∈ InTildeF0`) and global shifted
  affine-piece extraction off `nonDiffSet`.
- `shiftedPeriodicLift` and `glueOnSubdivision`: 1-equivariant extensions from `[p₀, p₀ + 1]` and
  continuous piecewise gluing across strict subdivisions.
- Circle arc inclusion and covering-count criteria (`C1`–`C3`, `Eq. e:9`).

## Main declarations

- `Papers.«arxiv-2104.03999».MarkedPartitionInQPi`: `qPiSet` invariant for `MarkedCirclePartition`.
- `Papers.«arxiv-2104.03999».IsNicePALift`, `Papers.«arxiv-2104.03999».InTildeF0.isNicePALift`:
  rationality and kink invariant used uniformly in Theorem 1 and Theorem 2.
- `Papers.«arxiv-2104.03999».affine_on_Icc_of_isPiecewiseAffineLift_disjoint`,
  `Papers.«arxiv-2104.03999».nonDiffFinsetInIcc`: global shifted affinity and finite kink capture.
- `Papers.«arxiv-2104.03999».shiftedPeriodicLift`, `Papers.«arxiv-2104.03999».glueOnSubdivision`:
  1-equivariant periodic extensions and piecewise gluing builders.
- `Papers.«arxiv-2104.03999».circleIcc_subset_of_inter_of_endpoints_notMem`,
  `Papers.«arxiv-2104.03999».exists_arc_subset_circleIcc`,
  `Papers.«arxiv-2104.03999».three_le_card_arc_inter_circleIcc`: circle arc covering tools.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{sec:PartitionsSpecialPerturbations}`, `\label{e:7}`, `\label{e:9}`,
    `\label{e:6}`, `(C1)–(C5)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter Set
open scoped Topology

section QPiPartitionsAndNiceLifts

/-- Partition invariant asserting that all partition endpoints `q i` and all interior subarc
cutpoints `a i, b i, c i, d i` lie in `qPiSet`. -/
def MarkedPartitionInQPi (P : MarkedCirclePartition) : Prop :=
  (∀ i : Fin (P.size + 1), P.q i ∈ qPiSet) ∧
    ∀ i : Fin P.size, P.a i ∈ qPiSet ∧ P.b i ∈ qPiSet ∧ P.c i ∈ qPiSet ∧ P.d i ∈ qPiSet

/-- Characterization of `MarkedPartitionInQPi`. -/
@[simp, grind =]
lemma markedPartitionInQPi_iff {P : MarkedCirclePartition} :
    MarkedPartitionInQPi P ↔
      (∀ i : Fin (P.size + 1), P.q i ∈ qPiSet) ∧
        ∀ i : Fin P.size, P.a i ∈ qPiSet ∧ P.b i ∈ qPiSet ∧ P.c i ∈ qPiSet ∧ P.d i ∈ qPiSet :=
  Iff.rfl

/-- Definitional equality for `MarkedPartitionInQPi`. -/
lemma markedPartitionInQPi_def (P : MarkedCirclePartition) :
    MarkedPartitionInQPi P =
      ((∀ i : Fin (P.size + 1), P.q i ∈ qPiSet) ∧
        ∀ i : Fin P.size, P.a i ∈ qPiSet ∧ P.b i ∈ qPiSet ∧ P.c i ∈ qPiSet ∧ P.d i ∈ qPiSet) :=
  propext markedPartitionInQPi_iff

/-- Every circle cutpoint of a `MarkedPartitionInQPi` partition lies in the image of `qPiSet`. -/
theorem MarkedPartitionInQPi.cutpoints_subset_coe_qPiSet {P : MarkedCirclePartition}
    (hP : MarkedPartitionInQPi P) : P.cutpoints ⊆ ((↑) : ℝ → UnitAddCircle) '' qPiSet := by
  intro z hz
  simp only [P.mem_cutpoints_iff, P.mem_vertices_iff] at hz
  rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨P.q i.castSucc, hP.1 i.castSucc, rfl⟩
  · exact ⟨P.a i, (hP.2 i).1, rfl⟩
  · exact ⟨P.b i, (hP.2 i).2.1, rfl⟩
  · exact ⟨P.c i, (hP.2 i).2.2.1, rfl⟩
  · exact ⟨P.d i, (hP.2 i).2.2.2, rfl⟩

/-- No cutpoint of a `MarkedPartitionInQPi` partition equals the circle projection of a rational. -/
theorem MarkedPartitionInQPi.cutpoints_disjoint_coe_rat {P : MarkedCirclePartition}
    (hP : MarkedPartitionInQPi P) (q : ℚ) : ((q : ℝ) : UnitAddCircle) ∉ P.cutpoints := fun h ↦ by
  obtain ⟨x, hx, hxq⟩ := hP.cutpoints_subset_coe_qPiSet h
  exact disjoint_coe_qPiSet_rat hx q hxq

/-- A piecewise affine circle lift `G` satisfies `IsNicePALift` if all of its derivative
discontinuities lie in `qPiSet` and `G` maps `qPiSet` into `ℚ`. -/
def IsNicePALift (G : ℝ → ℝ) : Prop :=
  IsPiecewiseAffineLift G ∧ nonDiffSet G ⊆ qPiSet ∧ ∀ x ∈ qPiSet, ∃ q : ℚ, G x = (q : ℝ)

/-- Characterization of `IsNicePALift`. -/
@[simp, grind =]
lemma isNicePALift_iff {G : ℝ → ℝ} :
    IsNicePALift G ↔
      IsPiecewiseAffineLift G ∧ nonDiffSet G ⊆ qPiSet ∧ ∀ x ∈ qPiSet, ∃ q : ℚ, G x = (q : ℝ) :=
  Iff.rfl

/-- Definitional equality for `IsNicePALift`. -/
lemma isNicePALift_def (G : ℝ → ℝ) :
    IsNicePALift G =
      (IsPiecewiseAffineLift G ∧ nonDiffSet G ⊆ qPiSet ∧ ∀ x ∈ qPiSet, ∃ q : ℚ, G x = (q : ℝ)) :=
  propext isNicePALift_iff

/-- Every `hCompLift F` with `F ∈ InTildeF0` satisfies `IsNicePALift` (`Lemma l:31`). -/
theorem InTildeF0.isNicePALift_hCompLift {F : ℝ → ℝ} (hF : InTildeF0 F) :
    IsNicePALift (hCompLift F) :=
  ⟨hF.isPiecewiseAffineLift_hCompLift,
    hF.nonDiffSet_hCompLift_subset.1.trans hF.nonDiffSet_hCompLift_subset.2,
    fun _ hx ↦ hF.hCompLift_rat_of_mem_qPiSet hx⟩

/-- Every `IsPiecewiseAffineLift G` has the same global degree translation law
`G (x + k) = G x + k * d`. -/
theorem IsPiecewiseAffineLift.map_add_int {G : ℝ → ℝ} (hG : IsPiecewiseAffineLift G) :
    ∃ d : ℤ, ∀ (k : ℤ) (x : ℝ), G (x + k) = G x + (k : ℝ) * (d : ℝ) := by
  obtain ⟨hcont, ⟨d, hdeg⟩, _⟩ := isPiecewiseAffineLift_iff.mp hG
  refine ⟨d, fun k x ↦ ?_⟩
  have h := (isCircleMapLift_liftToCircle hcont hdeg).map_add_int_eq_add_mul_degree x k
  rwa [← eq_circleLiftDegree_of_map_add_one hdeg] at h

private lemma isPiecewiseAffineLift_shift_cell {G : ℝ → ℝ} {d : ℤ} {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hmap_int : ∀ (k : ℤ) (x : ℝ), G (x + k) = G x + (k : ℝ) * (d : ℝ))
    (haff : ∀ j : Fin (N + 1), m j ≠ 0 ∧
      ∀ t ∈ Set.Icc (s j.castSucc) (s j.succ), G t = G (s j.castSucc) + m j * (t - s j.castSucc))
    (k : ℤ) (j : Fin (N + 1)) {x : ℝ} (hx : x ∈ Set.Icc (s j.castSucc + k) (s j.succ + k)) :
    G x = G (s j.castSucc + k) + m j * (x - (s j.castSucc + k)) := by
  have hsub : x - k ∈ Set.Icc (s j.castSucc) (s j.succ) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hGx : G x = G (x - k) + (k : ℝ) * (d : ℝ) := by
    have h := hmap_int k (x - k); rwa [sub_add_cancel] at h
  have hGs : G (s j.castSucc + k) = G (s j.castSucc) + (k : ℝ) * (d : ℝ) :=
    hmap_int k (s j.castSucc)
  rw [hGx, hGs, (haff j).2 (x - k) hsub]
  ring

/-- Global finite capture of `nonDiffSet G ∩ [p₀, p₀ + 1]` for any `IsPiecewiseAffineLift G`. -/
theorem nonDiffFinsetInIcc {G : ℝ → ℝ} (hG : IsPiecewiseAffineLift G) (p₀ : ℝ) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ nonDiffSet G ∧
      nonDiffSet G ∩ Set.Icc p₀ (p₀ + 1) ⊆ (↑S : Set ℝ) := by
  classical
  obtain ⟨hcont, ⟨d, hdeg⟩, N, s, m, hs, haff⟩ := isPiecewiseAffineLift_iff.mp hG
  have hmap_int : ∀ (k : ℤ) (x : ℝ), G (x + k) = G x + (k : ℝ) * (d : ℝ) := by
    intro k x
    have h := (isCircleMapLift_liftToCircle hcont hdeg).map_add_int_eq_add_mul_degree x k
    rwa [← eq_circleLiftDegree_of_map_add_one hdeg] at h
  let ks : Finset ℤ := Finset.Icc (⌊p₀⌋ - 1) (⌊p₀⌋ + 2)
  let cand : Finset ℝ :=
    (ks.product Finset.univ).image fun p : ℤ × Fin (N + 2) ↦ s p.2 + (p.1 : ℝ)
  let S : Finset ℝ := cand.filter fun x ↦ ¬ DifferentiableAt ℝ G x
  refine ⟨S, fun x hx ↦ mem_nonDiffSet_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
    fun x ⟨hxnd, hxIcc⟩ ↦ ?_⟩
  refine Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, mem_nonDiffSet_iff.mp hxnd⟩)
  let k : ℤ := ⌊x⌋
  have hk_mem : k ∈ ks := Finset.mem_Icc.mpr ⟨by linarith [Int.floor_mono hxIcc.1], by
    have hfl : ⌊p₀ + 1⌋ = ⌊p₀⌋ + 1 := Int.floor_add_one p₀
    linarith [Int.floor_mono hxIcc.2, hfl]⟩
  have hxk_Ico : x - k ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  obtain ⟨j, hj, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico hxk_Ico
  by_cases hxeq : x - k = s j.castSucc
  · exact ⟨(k, j.castSucc), Finset.mem_product.mpr ⟨hk_mem, Finset.mem_univ _⟩,
      by dsimp only; linarith⟩
  · exfalso
    have hxIoo : x ∈ Set.Ioo (s j.castSucc + k) (s j.succ + k) :=
      ⟨by linarith [lt_of_le_of_ne hj.1 (Ne.symm hxeq)], by linarith [hj.2]⟩
    refine (mem_nonDiffSet_iff.mp hxnd) (differentiableAt_and_deriv_of_affine_Ioo hxIoo
      (fun t ht ↦ isPiecewiseAffineLift_shift_cell hmap_int haff k j (Ioo_subset_Icc_self ht))).1

/-- On any open interval `(u, v)` disjoint from `nonDiffSet G`, a piecewise affine circle lift `G`
is globally affine on `[u, v]` with nonzero slope. -/
theorem affine_on_Icc_of_isPiecewiseAffineLift_disjoint {G : ℝ → ℝ}
    (hG : IsPiecewiseAffineLift G) {u v : ℝ} (huv : u < v)
    (hdisj : Disjoint (nonDiffSet G) (Set.Ioo u v)) :
    ∃ M : ℝ, M ≠ 0 ∧ ∀ x ∈ Set.Icc u v, G x = G u + M * (x - u) := by
  obtain ⟨hcont, ⟨d, hdeg⟩, N, s, m, hs, haff⟩ := isPiecewiseAffineLift_iff.mp hG
  have hmap_int : ∀ (k : ℤ) (x : ℝ), G (x + k) = G x + (k : ℝ) * (d : ℝ) := by
    intro k x
    have h := (isCircleMapLift_liftToCircle hcont hdeg).map_add_int_eq_add_mul_degree x k
    rwa [← eq_circleLiftDegree_of_map_add_one hdeg] at h
  have hdiff_open : ∀ t ∈ Set.Ioo u v, DifferentiableAt ℝ G t := fun t ht ↦ by
    by_contra hnd
    exact Set.disjoint_left.mp hdisj (mem_nonDiffSet_iff.mpr hnd) ht
  have hderiv_nz_and_nbhd : ∀ (t : ℝ) (ht : t ∈ Set.Ioo u v), deriv G t ≠ 0 ∧
      ∃ s₀ ∈ 𝓝 (⟨t, ht⟩ : Set.Ioo u v), ∀ y ∈ s₀, deriv G y.1 = deriv G t := by
    intro t ht
    let k : ℤ := ⌊t⌋
    have htk : t - k ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
    obtain ⟨j, hj, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico htk
    by_cases hteq : t - k = s j.castSucc
    · have ht_eq : t = s j.castSucc + k := by linarith
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hj_zero : j = 0 := Fin.ext hj0
        have ht_k : t = k := by
          rw [ht_eq, hj_zero, Fin.castSucc_zero, hs.isIntervalSubdivision.apply_zero, zero_add]
        let p : Fin (N + 1) := Fin.last N
        have hp_succ : s p.succ + (k - 1 : ℤ) = t := by
          rw [show p.succ = Fin.last (N + 1) from Fin.succ_last N,
            hs.isIntervalSubdivision.apply_last, ht_k]
          push_cast; ring
        have hltL : s p.castSucc + (k - 1 : ℤ) < t := by
          rw [← hp_succ]; linarith [hs.apply_castSucc_lt_succ p]
        have hltR : t < s j.succ + k := by
          rw [ht_eq]; linarith [hs.apply_castSucc_lt_succ j]
        have hL : ∀ z ∈ Set.Icc (s p.castSucc + (k - 1 : ℤ)) t,
            G z = G (s p.castSucc + (k - 1 : ℤ)) + m p * (z - (s p.castSucc + (k - 1 : ℤ))) :=
          fun z hz ↦ isPiecewiseAffineLift_shift_cell hmap_int haff (k - 1) p
            ⟨hz.1, hp_succ.symm ▸ hz.2⟩
        have hR : ∀ z ∈ Set.Icc t (s j.succ + k), G z = G t + m j * (z - t) := fun z hz ↦ by
          have := isPiecewiseAffineLift_shift_cell hmap_int haff k j ⟨ht_eq.symm ▸ hz.1, hz.2⟩
          rwa [ht_eq]
        have hd := deriv_at_subdivision_node_local hltL hltR hL hR (hdiff_open t ht)
        refine ⟨hd.2 ▸ (haff j).1,
          Subtype.val ⁻¹' Set.Ioo (s p.castSucc + (k - 1 : ℤ)) (s j.succ + k),
          (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨hltL, hltR⟩, fun y hy ↦ ?_⟩
        rcases lt_trichotomy y.1 t with hyt | hyt | hyt
        · exact (differentiableAt_and_deriv_of_affine_Ioo ⟨hy.1, hyt⟩
            (fun z hz ↦ hL z (Ioo_subset_Icc_self hz))).2.trans hd.1
        · rw [hyt]
        · exact (differentiableAt_and_deriv_of_affine_Ioo ⟨hyt, hy.2⟩
            (fun z hz ↦ hR z (Ioo_subset_Icc_self hz))).2.trans hd.2
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        let p : Fin (N + 1) := ⟨j.val - 1, by omega⟩
        have hps : p.succ = j.castSucc := Fin.ext (by simp [p]; omega)
        have hltL : s p.castSucc + k < t := by
          rw [ht_eq, ← hps]; linarith [hs.apply_castSucc_lt_succ p]
        have hltR : t < s j.succ + k := by
          rw [ht_eq]; linarith [hs.apply_castSucc_lt_succ j]
        have hL : ∀ z ∈ Set.Icc (s p.castSucc + k) t,
            G z = G (s p.castSucc + k) + m p * (z - (s p.castSucc + k)) := fun z hz ↦
          isPiecewiseAffineLift_shift_cell hmap_int haff k p
            ⟨hz.1, by linarith [hz.2, ht_eq, congrArg s hps]⟩
        have hR : ∀ z ∈ Set.Icc t (s j.succ + k), G z = G t + m j * (z - t) := fun z hz ↦ by
          have := isPiecewiseAffineLift_shift_cell hmap_int haff k j ⟨ht_eq.symm ▸ hz.1, hz.2⟩
          rwa [ht_eq]
        have hd := deriv_at_subdivision_node_local hltL hltR hL hR (hdiff_open t ht)
        refine ⟨hd.2 ▸ (haff j).1,
          Subtype.val ⁻¹' Set.Ioo (s p.castSucc + k) (s j.succ + k),
          (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨hltL, hltR⟩, fun y hy ↦ ?_⟩
        rcases lt_trichotomy y.1 t with hyt | hyt | hyt
        · exact (differentiableAt_and_deriv_of_affine_Ioo ⟨hy.1, hyt⟩
            (fun z hz ↦ hL z (Ioo_subset_Icc_self hz))).2.trans hd.1
        · rw [hyt]
        · exact (differentiableAt_and_deriv_of_affine_Ioo ⟨hyt, hy.2⟩
            (fun z hz ↦ hR z (Ioo_subset_Icc_self hz))).2.trans hd.2
    · have htIoo : t ∈ Set.Ioo (s j.castSucc + k) (s j.succ + k) :=
        ⟨by linarith [lt_of_le_of_ne hj.1 (Ne.symm hteq)], by linarith [hj.2]⟩
      have hd := (differentiableAt_and_deriv_of_affine_Ioo htIoo
        (fun z hz ↦ isPiecewiseAffineLift_shift_cell hmap_int haff k j
          (Ioo_subset_Icc_self hz))).2
      refine ⟨hd ▸ (haff j).1,
        Subtype.val ⁻¹' Set.Ioo (s j.castSucc + k) (s j.succ + k),
        (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds htIoo, fun y hy ↦ ?_⟩
      exact (differentiableAt_and_deriv_of_affine_Ioo hy
        (fun z hz ↦ isPiecewiseAffineLift_shift_cell hmap_int haff k j
          (Ioo_subset_Icc_self hz))).2.trans hd.symm
  let xm : ℝ := (u + v) / 2
  have hxm : xm ∈ Set.Ioo u v := ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
  let M : ℝ := deriv G xm
  have hM_ne : M ≠ 0 := (hderiv_nz_and_nbhd xm hxm).1
  have hloc : IsLocallyConstant (fun x : Set.Ioo u v ↦ deriv G x.1) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨U, hU_nhds, hU_eq⟩ := (hderiv_nz_and_nbhd x.1 x.2).2
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
    exact ⟨V, hV_open, hxV, fun y hy ↦ hU_eq y (hV_sub hy)⟩
  have hderiv_const : ∀ x ∈ Set.Ioo u v, deriv G x = M := fun x hx ↦
    have : PreconnectedSpace (Set.Ioo u v) := Subtype.preconnectedSpace isPreconnected_Ioo
    hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨xm, hxm⟩
  let g : ℝ → ℝ := fun x ↦ G xm + M * (x - xm)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have heq_Ioo : Set.EqOn G g (Set.Ioo u v) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx ↦ (hdiff_open x hx).differentiableWithinAt)
    (fun x _ ↦ ((hasDerivAt_affine_local (G xm) M xm x).differentiableAt).differentiableWithinAt)
    (fun x hx ↦ (hderiv_const x hx).trans (hasDerivAt_affine_local (G xm) M xm x).deriv.symm)
    hxm (by simp [g])
  have heq_Icc : Set.EqOn G g (Set.Icc u v) := by
    have hcl := (isClosed_eq hcont hg_cont).closure_subset_iff.mpr (heq_Ioo : Set.Ioo u v ⊆ _)
    rwa [closure_Ioo huv.ne] at hcl
  have hGu : G u = G xm + M * (u - xm) := heq_Icc ⟨le_rfl, huv.le⟩
  refine ⟨M, hM_ne, fun x hx ↦ ?_⟩
  rw [heq_Icc hx, hGu]
  dsimp only [g]
  ring

end QPiPartitionsAndNiceLifts

section ShiftedPeriodicAndGluing

/-- `1`-equivariant periodic extension of a function defined on `[p₀, p₀ + 1]`. -/
noncomputable def shiftedPeriodicLift (p₀ : ℝ) (d : ℤ) (g₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  periodicLiftExt (fun t ↦ g₀ (t + p₀)) d (x - p₀)

/-- Definitional equality for `shiftedPeriodicLift`. -/
lemma shiftedPeriodicLift_def (p₀ : ℝ) (d : ℤ) (g₀ : ℝ → ℝ) (x : ℝ) :
    shiftedPeriodicLift p₀ d g₀ x = periodicLiftExt (fun t ↦ g₀ (t + p₀)) d (x - p₀) := by
  rfl

/-- Translation by `1` shifts `shiftedPeriodicLift p₀ d g₀` by `d`. -/
@[simp]
lemma shiftedPeriodicLift_add_one (p₀ : ℝ) (d : ℤ) (g₀ : ℝ → ℝ) (x : ℝ) :
    shiftedPeriodicLift p₀ d g₀ (x + 1) = shiftedPeriodicLift p₀ d g₀ x + (d : ℝ) := by
  rw [shiftedPeriodicLift_def, shiftedPeriodicLift_def,
    show x + 1 - p₀ = (x - p₀) + 1 by ring, periodicLiftExt_add_one]

/-- On `[p₀, p₀ + 1]`, `shiftedPeriodicLift p₀ d g₀` agrees with `g₀` when
`g₀ (p₀ + 1) = g₀ p₀ + d`. -/
theorem shiftedPeriodicLift_eq_of_mem_Icc {p₀ : ℝ} {d : ℤ} {g₀ : ℝ → ℝ}
    (hdeg : g₀ (p₀ + 1) = g₀ p₀ + (d : ℝ)) {x : ℝ} (hx : x ∈ Set.Icc p₀ (p₀ + 1)) :
    shiftedPeriodicLift p₀ d g₀ x = g₀ x := by
  rw [shiftedPeriodicLift_def, periodicLiftExt_eq_of_mem_Icc
    (by simpa [zero_add, add_comm] using hdeg) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  simp only [sub_add_cancel]

/-- Continuity of `shiftedPeriodicLift p₀ d g₀` when `g₀` is continuous on `[p₀, p₀ + 1]` and
`g₀ (p₀ + 1) = g₀ p₀ + d`. -/
theorem continuous_shiftedPeriodicLift {p₀ : ℝ} {d : ℤ} {g₀ : ℝ → ℝ}
    (hg : ContinuousOn g₀ (Set.Icc p₀ (p₀ + 1))) (hdeg : g₀ (p₀ + 1) = g₀ p₀ + (d : ℝ)) :
    Continuous (shiftedPeriodicLift p₀ d g₀) := by
  have hcont01 : ContinuousOn (fun t : ℝ ↦ g₀ (t + p₀)) (Set.Icc (0 : ℝ) 1) :=
    hg.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hper := continuous_periodicLiftExt hcont01 (by simpa [zero_add, add_comm] using hdeg)
  exact hper.comp (continuous_id.sub continuous_const)

/-- Piecewise gluing of functions `piece j` along the cells `[s j.castSucc, s j.succ]` of a
subdivision `s : Fin (M + 1) → ℝ`. -/
noncomputable def glueOnSubdivision {M : ℕ} (s : Fin (M + 1) → ℝ)
    (piece : Fin M → ℝ → ℝ) (x : ℝ) : ℝ :=
  if hx : ∃ j : Fin M, x ∈ Set.Icc (s j.castSucc) (s j.succ) then
    piece (Classical.choose hx) x
  else 0

/-- On each cell `[s j.castSucc, s j.succ]`, `glueOnSubdivision s piece` agrees with `piece j`
whenever adjacent pieces match at the interior nodes. -/
theorem glueOnSubdivision_eq_piece {M : ℕ} {s : Fin (M + 1) → ℝ} (hs : StrictMono s)
    {piece : Fin M → ℝ → ℝ}
    (hmatch : ∀ i : Fin M, ∀ hi : i.val + 1 < M,
      piece i (s i.succ) = piece ⟨i.val + 1, hi⟩ (s (⟨i.val + 1, hi⟩ : Fin M).castSucc))
    (j : Fin M) {x : ℝ} (hx : x ∈ Set.Icc (s j.castSucc) (s j.succ)) :
    glueOnSubdivision s piece x = piece j x := by
  classical
  have hex : ∃ i : Fin M, x ∈ Set.Icc (s i.castSucc) (s i.succ) := ⟨j, hx⟩
  dsimp only [glueOnSubdivision]
  split_ifs
  let i : Fin M := Classical.choose hex
  have hi : x ∈ Set.Icc (s i.castSucc) (s i.succ) := Classical.choose_spec hex
  change piece i x = piece j x
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have hle : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hsle : s i.succ ≤ s j.castSucc := hs.monotone hle
    have hxeq : x = s i.succ := le_antisymm hi.2 (hsle.trans hx.1)
    have hseq : s i.succ = s j.castSucc := le_antisymm hsle (hx.1.trans (hxeq ▸ hi.2))
    have hidx := hs.injective hseq
    have hj_val : i.val + 1 = j.val := by simpa using congrArg Fin.val hidx
    have hj_lt : i.val + 1 < M := hj_val ▸ j.isLt
    have hj_eq : (⟨i.val + 1, hj_lt⟩ : Fin M) = j := Fin.ext hj_val
    rw [hxeq, hmatch i hj_lt, hj_eq]
    congr 1
    exact hseq.symm
  · exact congrArg (fun k ↦ piece k x) (Fin.ext hij)
  · have hle : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hsle : s j.succ ≤ s i.castSucc := hs.monotone hle
    have hxeq : x = s j.succ := le_antisymm hx.2 (hsle.trans hi.1)
    have hseq : s j.succ = s i.castSucc := le_antisymm hsle (hi.1.trans (hxeq ▸ hx.2))
    have hidx := hs.injective hseq
    have hi_val : j.val + 1 = i.val := by simpa using congrArg Fin.val hidx
    have hi_lt : j.val + 1 < M := hi_val ▸ i.isLt
    have hi_eq : (⟨j.val + 1, hi_lt⟩ : Fin M) = i := Fin.ext hi_val
    rw [hxeq]
    symm
    calc piece j (s j.succ)
        = piece ⟨j.val + 1, hi_lt⟩ (s (⟨j.val + 1, hi_lt⟩ : Fin M).castSucc) :=
            hmatch j hi_lt
      _ = piece i (s j.succ) := by
            rw [hi_eq]; congr 1; exact hseq.symm

/-- Continuity of `glueOnSubdivision s piece` on `[a, b]` when each `piece j` is continuous on its
closed cell `[s j.castSucc, s j.succ]` and adjacent pieces agree at interior nodes. -/
theorem continuousOn_glueOnSubdivision {M : ℕ} (hM : 0 < M) {s : Fin (M + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) {piece : Fin M → ℝ → ℝ}
    (hmatch : ∀ i : Fin M, ∀ hi : i.val + 1 < M,
      piece i (s i.succ) = piece ⟨i.val + 1, hi⟩ (s (⟨i.val + 1, hi⟩ : Fin M).castSucc))
    (hcont : ∀ j : Fin M, ContinuousOn (piece j) (Set.Icc (s j.castSucc) (s j.succ))) :
    ContinuousOn (glueOnSubdivision s piece) (Set.Icc a b) := by
  have hcell : ∀ j : Fin M,
      ContinuousOn (glueOnSubdivision s piece) (Set.Icc (s j.castSucc) (s j.succ)) := fun j ↦
    (hcont j).congr fun x hx ↦ glueOnSubdivision_eq_piece hs.strictMono hmatch j hx
  have hpref : ∀ (k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M),
      ContinuousOn (glueOnSubdivision s piece) (Set.Icc (s 0) (s ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkM
      let j : Fin M := ⟨k, hkM⟩
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · have h0 : (⟨0, hkM⟩ : Fin M).castSucc = 0 := Fin.ext rfl
        have h1 : (⟨0, hkM⟩ : Fin M).succ = ⟨0 + 1, by omega⟩ := Fin.ext rfl
        have hc := hcell ⟨0, hkM⟩
        rwa [h0, h1] at hc
      · have ih' := ih hkpos (by omega)
        have h1 : s 0 ≤ s ⟨k, by omega⟩ := hs.strictMono.monotone (Fin.zero_le _)
        have h2 : s ⟨k, by omega⟩ ≤ s ⟨k + 1, by omega⟩ :=
          hs.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
        have hu : Set.Icc (s 0) (s ⟨k + 1, by omega⟩) =
            Set.Icc (s 0) (s ⟨k, by omega⟩) ∪ Set.Icc (s ⟨k, by omega⟩) (s ⟨k + 1, by omega⟩) :=
          (Set.Icc_union_Icc_eq_Icc h1 h2).symm
        rw [hu]
        exact ih'.union_of_isClosed (hcell j) isClosed_Icc isClosed_Icc
  have hM' := hpref M hM le_rfl
  rwa [hs.isIntervalSubdivision.apply_zero,
    show (⟨M, by omega⟩ : Fin (M + 1)) = Fin.last M from rfl,
    hs.isIntervalSubdivision.apply_last] at hM'

end ShiftedPeriodicAndGluing

section CircleArcCoverAndEndpoints

/-- If `circleIcc u₀ v₀` (`u₀ < v₀`, `v₀ - u₀ < 1`) meets `circleIcc u₁ v₁` and neither endpoint
`(u₀ : UnitAddCircle)`, `(v₀ : UnitAddCircle)` lies in `circleIcc u₁ v₁`, then
`circleIcc u₁ v₁ ⊆ circleIcc u₀ v₀`. -/
theorem circleIcc_subset_of_inter_of_endpoints_notMem {u₀ v₀ u₁ v₁ : ℝ}
    (hu₀v₀ : u₀ < v₀) (hlen : v₀ - u₀ < 1)
    (hne : (circleIcc u₀ v₀ ∩ circleIcc u₁ v₁).Nonempty)
    (hu₀_not : (u₀ : UnitAddCircle) ∉ circleIcc u₁ v₁)
    (hv₀_not : (v₀ : UnitAddCircle) ∉ circleIcc u₁ v₁) :
    circleIcc u₁ v₁ ⊆ circleIcc u₀ v₀ := by
  have hpre : IsPreconnected (circleIcc u₁ v₁) := by
    rw [circleIcc_def]
    exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
  have hdisj : Disjoint (circleIoo u₀ v₀) (circleIoo v₀ (u₀ + 1)) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := (mem_circleIoo_iff u₀ v₀ z).mp hz1
    obtain ⟨y, hy, hyx⟩ := (mem_circleIoo_iff v₀ (u₀ + 1) _).mp hz2
    have hxI : x ∈ Set.Ico u₀ (u₀ + 1) := ⟨hx.1.le, hx.2.trans (by linarith)⟩
    have hyI : y ∈ Set.Ico u₀ (u₀ + 1) := ⟨hu₀v₀.le.trans hy.1.le, hy.2⟩
    have heq := UnitAddCircle.injOn_coe_Ico u₀ hxI hyI hyx.symm
    linarith [hx.2, hy.1]
  have hsub : circleIcc u₁ v₁ ⊆ circleIoo u₀ v₀ ∪ circleIoo v₀ (u₀ + 1) := by
    intro z hz
    let t : ℝ := (AddCircle.equivIco (1 : ℝ) u₀ z : ℝ)
    have ht_Ico : t ∈ Set.Ico u₀ (u₀ + 1) := (AddCircle.equivIco (1 : ℝ) u₀ z).2
    have ht_coe : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
    have ht_neu : t ≠ u₀ := fun h ↦ hu₀_not (h ▸ ht_coe ▸ hz)
    have ht_nev : t ≠ v₀ := fun h ↦ hv₀_not (h ▸ ht_coe ▸ hz)
    rcases lt_or_gt_of_ne ht_nev with hlt | hgt
    · refine Or.inl ((mem_circleIoo_iff u₀ v₀ z).mpr ⟨t, ⟨?_, hlt⟩, ht_coe⟩)
      exact lt_of_le_of_ne ht_Ico.1 ht_neu.symm
    · exact Or.inr ((mem_circleIoo_iff v₀ (u₀ + 1) z).mpr ⟨t, ⟨hgt, ht_Ico.2⟩, ht_coe⟩)
  obtain ⟨w, hw0, hw1⟩ := hne
  have hw_oo : w ∈ circleIoo u₀ v₀ := by
    rcases hsub hw1 with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx, rfl⟩ := (mem_circleIcc_iff u₀ v₀ w).mp hw0
      obtain ⟨y, hy, hyx⟩ := (mem_circleIoo_iff v₀ (u₀ + 1) _).mp h
      rcases eq_or_lt_of_le hx.2 with rfl | hxv
      · exact hv₀_not hw1
      · have hxI : x ∈ Set.Ico u₀ (u₀ + 1) := ⟨hx.1, hxv.trans (by linarith)⟩
        have hyI : y ∈ Set.Ico u₀ (u₀ + 1) := ⟨hu₀v₀.le.trans hy.1.le, hy.2⟩
        have heq := UnitAddCircle.injOn_coe_Ico u₀ hxI hyI hyx.symm
        linarith [hxv, hy.1]
  exact (hpre.subset_left_of_subset_union (isOpen_circleIoo u₀ v₀) (isOpen_circleIoo v₀ (u₀ + 1))
    hdisj hsub ⟨w, hw1, hw_oo⟩).trans (circleIoo_subset_circleIcc u₀ v₀)

private lemma circleArc_shift_step (P : MarkedCirclePartition) (i : Fin P.size) :
    ∃ (k : ℤ), P.q (P.next i).castSucc + (k : ℝ) = P.q i.succ ∧
      P.arc (P.next i) = circleIcc (P.q (P.next i).castSucc + k) (P.q (P.next i).succ + k) := by
  let k : ℤ := if i.val + 1 = P.size then 1 else 0
  refine ⟨k, ?_, by rw [P.arc_def, circleIcc_add_int]⟩
  rw [P.q_succ_eq_next]
  dsimp only [k]
  split_ifs <;> simp

/-- If `2 * P.mesh < v - u`, then `circleIcc u v` contains at least one partition arc `P.arc j`
(`C1`). -/
theorem exists_arc_subset_circleIcc (P : MarkedCirclePartition) {u v : ℝ}
    (huv : 2 * P.mesh < v - u) : ∃ j : Fin P.size, P.arc j ⊆ circleIcc u v := by
  let r := AddCircle.equivIco (1 : ℝ) (P.q 0) (u : UnitAddCircle)
  have hr_Ico : (r : ℝ) ∈ Set.Ico (P.q 0) (P.q 0 + 1) := r.2
  have hr_coe : ((r : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (r : ℝ) u).mp hr_coe
  have hshift : circleIcc (r : ℝ) ((r : ℝ) + (v - u)) = circleIcc u v := by
    have heq : (r : ℝ) = u + m := by linarith
    rw [heq, show u + m + (v - u) = v + m by ring, circleIcc_add_int]
  have hsub : Order.IsIntervalSubdivision P.q (P.q 0) (P.q 0 + 1) :=
    Order.isIntervalSubdivision_iff.mpr ⟨P.strictMono_q.monotone, rfl, P.span_one⟩
  obtain ⟨i, hi, _⟩ := hsub.existsUnique_mem_Ico hr_Ico
  obtain ⟨k, hk_eq, hk_arc⟩ := circleArc_shift_step P i
  refine ⟨P.next i, ?_⟩
  rw [hk_arc, ← hshift, circleIcc_def, circleIcc_def]
  refine Set.image_mono (Set.Icc_subset_Icc (by linarith [hi.2, hk_eq]) ?_)
  have hm₁ : P.q i.succ - (r : ℝ) ≤ P.mesh := by linarith [hi.1, P.sub_le_mesh i]
  have hm₂ : P.q (P.next i).succ - P.q (P.next i).castSucc ≤ P.mesh := P.sub_le_mesh (P.next i)
  linarith [hm₁, hm₂, hk_eq, huv]

/-- If `3 * P.mesh < v - u`, then `circleIcc u v` intersects at least `3` distinct partition arcs
of `P` (`Eq. e:9`). -/
theorem three_le_card_arc_inter_circleIcc (P : MarkedCirclePartition) {u v : ℝ}
    (huv : 3 * P.mesh < v - u) :
    3 ≤ Nat.card {j : Fin P.size | (circleIcc u v ∩ P.arc j).Nonempty} := by
  let r := AddCircle.equivIco (1 : ℝ) (P.q 0) (u : UnitAddCircle)
  have hr_Ico : (r : ℝ) ∈ Set.Ico (P.q 0) (P.q 0 + 1) := r.2
  have hr_coe : ((r : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (r : ℝ) u).mp hr_coe
  have hshift : circleIcc (r : ℝ) ((r : ℝ) + (v - u)) = circleIcc u v := by
    have heq : (r : ℝ) = u + m := by linarith
    rw [heq, show u + m + (v - u) = v + m by ring, circleIcc_add_int]
  have hsub : Order.IsIntervalSubdivision P.q (P.q 0) (P.q 0 + 1) :=
    Order.isIntervalSubdivision_iff.mpr ⟨P.strictMono_q.monotone, rfl, P.span_one⟩
  obtain ⟨i₀, hi₀, _⟩ := hsub.existsUnique_mem_Ico hr_Ico
  let i₁ := P.next i₀
  let i₂ := P.next i₁
  obtain ⟨k₁, hk₁_eq, hk₁_arc⟩ := circleArc_shift_step P i₀
  obtain ⟨k₂, hk₂_eq, hk₂_arc⟩ := circleArc_shift_step P i₁
  have hmesh := P.mesh_pos
  have hi₀_hit : (circleIcc u v ∩ P.arc i₀).Nonempty := ⟨(u : UnitAddCircle),
    (mem_circleIcc_iff u v _).mpr ⟨u, ⟨le_rfl, by linarith [huv, hmesh]⟩, rfl⟩,
    hr_coe ▸ (P.arc_def i₀ ▸ mem_circleIcc_iff _ _ _).mpr
      ⟨(r : ℝ), Set.Ico_subset_Icc_self hi₀, rfl⟩⟩
  have hi₁_sub : P.arc i₁ ⊆ circleIcc u v := by
    rw [hk₁_arc, ← hshift, circleIcc_def, circleIcc_def]
    refine Set.image_mono (Set.Icc_subset_Icc (by linarith [hi₀.2, hk₁_eq]) ?_)
    linarith [hi₀.1, P.sub_le_mesh i₀, P.sub_le_mesh i₁, hk₁_eq, huv, hmesh]
  have hi₂_sub : P.arc i₂ ⊆ circleIcc u v := by
    rw [P.arc_def i₂, ← circleIcc_add_int (P.q i₂.castSucc) (P.q i₂.succ) (k₁ + k₂),
      ← hshift, circleIcc_def, circleIcc_def]
    have hk₂' : P.q i₂.castSucc + ((k₁ + k₂ : ℤ) : ℝ) = P.q i₁.succ + (k₁ : ℝ) := by
      push_cast; linarith [hk₂_eq]
    have hq1 := P.q_castSucc_lt_succ i₁
    refine Set.image_mono (Set.Icc_subset_Icc (by linarith [hk₂', hk₁_eq, hi₀.2, hq1]) ?_)
    have hq2 : P.q i₂.succ + ((k₁ + k₂ : ℤ) : ℝ) - (r : ℝ) ≤ 3 * P.mesh := by
      have hm0 : P.q i₀.succ - (r : ℝ) ≤ P.mesh := by linarith [hi₀.1, P.sub_le_mesh i₀]
      have hm1 := P.sub_le_mesh i₁
      have hm2 := P.sub_le_mesh i₂
      linarith [hm0, hm1, hm2, hk₁_eq, hk₂']
    linarith [hq2, huv]
  have hi₁_hit : (circleIcc u v ∩ P.arc i₁).Nonempty :=
    let ⟨z, hz⟩ := P.arc_nonempty i₁; ⟨z, hi₁_sub hz, hz⟩
  have hi₂_hit : (circleIcc u v ∩ P.arc i₂).Nonempty :=
    let ⟨z, hz⟩ := P.arc_nonempty i₂; ⟨z, hi₂_sub hz, hz⟩
  have hne01 : i₀ ≠ i₁ := (P.next_ne i₀).symm
  have hne12 : i₁ ≠ i₂ := (P.next_ne i₁).symm
  have hne02 : i₀ ≠ i₂ := by
    intro heq
    apply P.prev_ne_next i₀
    calc P.prev i₀ = P.prev i₂ := congrArg P.prev heq
      _ = P.next i₀ := P.prev_next (P.next i₀)
  let S : Finset (Fin P.size) := {i₀, i₁, i₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  have hsubS : (↑S : Set (Fin P.size)) ⊆ {j : Fin P.size | (circleIcc u v ∩ P.arc j).Nonempty} := by
    intro j hj
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  calc 3 = S.card := hScard.symm
    _ = Nat.card (↑S : Set (Fin P.size)) := by simp
    _ ≤ Nat.card {j : Fin P.size | (circleIcc u v ∩ P.arc j).Nonempty} :=
        Nat.card_le_card_of_injective (Set.inclusion hsubS) (Set.inclusion_injective hsubS)

/-- `orientAffineMap pos 0 1 c d` maps `[0, 1]` onto `[c, d]` when `c ≤ d`. -/
theorem orientAffineMap_image_Icc {c d : ℝ} (hcd : c ≤ d) (pos : Bool) :
    orientAffineMap pos 0 1 c d '' Set.Icc (0 : ℝ) 1 = Set.Icc c d := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  cases pos
  · simp only [orientAffineMap_false, negAffineMap_def, sub_zero, div_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
      · refine ⟨(d - y) / (d - c), ⟨div_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hcd),
          (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.1])⟩, ?_⟩
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        ring
  · simp only [orientAffineMap_true, posAffineMap_def, sub_zero, div_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
      · refine ⟨(y - c) / (d - c), ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hcd),
          (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2])⟩, ?_⟩
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        ring

/-- For `c ≤ d` and `y ∈ [0, 1]`, `orientAffineMap pos 0 1 c d y ∈ [c, d]`. -/
theorem orientAffineMap_mem_Icc {c d y : ℝ} (hcd : c ≤ d) (pos : Bool)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : orientAffineMap pos 0 1 c d y ∈ Set.Icc c d :=
  orientAffineMap_image_Icc hcd pos ▸ Set.mem_image_of_mem _ hy

/-- Distance between two points in `[c, d]` is at most `d - c`. -/
theorem abs_sub_le_of_mem_Icc {c d x y : ℝ} (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc c d) :
    |x - y| ≤ d - c :=
  abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩

end CircleArcCoverAndEndpoints

end Papers.arxiv_2104_03999
