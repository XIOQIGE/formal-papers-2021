module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13791.CantorSetProperties
public import Papers.arxiv_2108_13791.TernaryCharacterization
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import PaperLib.Topology.BorsukUlam.InvarianceDomain
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.TietzeExtension

/-!
# Netto's Theorem and Hausdorff's Theorem on Compact Images of the Cantor Set

This module formalizes Netto's theorem on the nonexistence of continuous bijections between spaces
of different dimensions and Hausdorff's theorem characterizing nonempty compact subsets as
continuous images of the Cantor ternary set `cantorSet`.

## Main declarations

- Netto's theorem on manifolds and unit cubes:
  `netto_manifold_not_continuous_bijective`, `netto_manifold_not_continuous_bijective_of_gt`,
  `netto_manifold_not_continuous_bijective_of_secondCountable`,
  `closedUnitCube`, `closedUnitCube_def`, `mem_closedUnitCube`, `convex_closedUnitCube`,
  `isPathConnected_closedUnitCube_sdiff_singleton`, `isConnected_closedUnitCube_sdiff_singleton`,
  `not_isConnected_unitInterval_sdiff_half`, `netto_unitInterval_closedUnitCube`,
  `netto_unitInterval_unitSquare`, `netto_unitInterval_unitCube3`,
  `closedUnitCubeHomeomorphPiUnitInterval`, `netto_unitInterval_pi_unitInterval`.
- Hausdorff's theorem (constructive dyadic-block cover in $\mathbb{R}^n$, Tietze extension to
  $\mathbb{R}$, space-filling curve onto $[0, 1]^d$, and general compact metric spaces):
  `hausdorff_compact_euclidean_constructive`, `hausdorff_compact_euclidean_extension`,
  `exists_spaceFillingCurve_closedUnitCube`, `hausdorff_compactMetricSpace`,
  `hausdorff_isCompact_metricSpace`.

## Source correspondence

- `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`,
  Section 3, lines 527–592).
-/

@[expose] public section

namespace Papers.arxiv_2108_13791

open Filter Metric Real Set
open scoped Topology

/-! ### Netto's Theorem -/

section NettoTheorem

/-- **Netto's theorem for topological manifolds**: if $M$ is a nonempty compact topological
$m$-manifold and $N$ is a Hausdorff topological $n$-manifold with $m \neq n$, then no bijective map
$f : M \to N$ is continuous. -/
theorem netto_manifold_not_continuous_bijective {m n : ℕ} (hmn : m ≠ n) {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [Nonempty M] [CompactSpace M] [T2Space N]
    {f : M → N} (hf_bij : Function.Bijective f) : ¬ Continuous f := by
  intro hf_cont
  let h : M ≃ₜ N := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  exact hmn (ChartedSpace.eq_of_homeomorph m n h)

/-- **Netto's theorem without compactness or Hausdorffness when $n < m$**: if $M$ is a nonempty
topological $m$-manifold and $N$ is a topological $n$-manifold with $n < m$, then no bijective map
$f : M \to N$ is continuous. -/
theorem netto_manifold_not_continuous_bijective_of_gt {m n : ℕ} (hnm : n < m) {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [Nonempty M] {f : M → N} (hf_bij : Function.Bijective f) : ¬ Continuous f := by
  intro hf_cont
  exact ChartedSpace.not_injOn_of_continuousOn_of_lt hnm isOpen_univ Set.univ_nonempty
    hf_cont.continuousOn hf_bij.1.injOn

/-- **Netto's theorem for second-countable topological manifolds**: if $M$ is a nonempty
second-countable topological $m$-manifold and $N$ is a Hausdorff topological $n$-manifold with
$m \neq n$, then no bijective map $f : M \to N$ is continuous. -/
theorem netto_manifold_not_continuous_bijective_of_secondCountable {m n : ℕ} (hmn : m ≠ n)
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [Nonempty M] [SecondCountableTopology M] [T2Space N]
    {f : M → N} (hf_bij : Function.Bijective f) : ¬ Continuous f := by
  classical
  intro hf_cont
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hex_rad : ∀ x : M, ∃ r > (0 : ℝ),
        Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin m)) x x) r ⊆
          (chartAt (EuclideanSpace ℝ (Fin m)) x).target := by
      intro x
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      exact Metric.nhds_basis_closedBall.mem_iff.mp
        (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))
    choose rad hrad_pos hrad_sub using hex_rad
    let U : M → Set M := fun x ↦
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      e.source ∩ e ⁻¹' Metric.ball (e x) (rad x)
    have hU_open : ∀ x : M, IsOpen (U x) := by
      intro x
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hU_cov : Set.univ ⊆ ⋃ x : M, U x := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, ?_⟩
      rw [Set.mem_preimage]
      exact Metric.mem_ball_self (hrad_pos x)
    obtain ⟨s, hs_count, hs_cov⟩ := isLindelof_univ.elim_countable_subcover U hU_open hU_cov
    let K : M → Set M := fun x ↦
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      e.symm '' Metric.closedBall (e x) (rad x)
    have hK_comp : ∀ x : M, IsCompact (K x) := by
      intro x
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      exact (isCompact_closedBall (e x) (rad x)).image_of_continuousOn
        (e.continuousOn_symm.mono (hrad_sub x))
    have hK_cov : Set.univ ⊆ ⋃ x ∈ s, K x := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (hs_cov hy) with ⟨x, hx_s, hy_src, hy_ball⟩
      refine Set.mem_iUnion₂.mpr ⟨x, hx_s, ?_⟩
      let e := chartAt (EuclideanSpace ℝ (Fin m)) x
      exact ⟨e y, Metric.ball_subset_closedBall hy_ball, e.left_inv hy_src⟩
    let y₀ : N := f (Classical.arbitrary M)
    let eN := chartAt (EuclideanSpace ℝ (Fin n)) y₀
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (eN.open_target.mem_nhds (eN.map_source (mem_chart_source _ y₀)))
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall (eN y₀) ρ
    have : CompleteSpace ↥B := Metric.isClosed_closedBall.completeSpace_coe
    have : Nonempty ↥B := ⟨⟨eN y₀, Metric.mem_closedBall_self hρ_pos.le⟩⟩
    have : Countable ↥s := hs_count.to_subtype
    let g : ↥B → N := fun u ↦ eN.symm u.1
    have hg_cont : Continuous g :=
      eN.continuousOn_symm.comp_continuous continuous_subtype_val fun u ↦ hρ_sub u.2
    let F : ↥s → Set ↥B := fun z ↦ g ⁻¹' (f '' K z.1)
    have hF_closed : ∀ z : ↥s, IsClosed (F z) := fun z ↦
      ((hK_comp z.1).image hf_cont).isClosed.preimage hg_cont
    have hF_cov : (⋃ z : ↥s, F z) = Set.univ := by
      refine Set.eq_univ_of_forall fun u ↦ ?_
      obtain ⟨x, hx⟩ := hf_bij.2 (g u)
      rcases Set.mem_iUnion₂.mp (hK_cov (Set.mem_univ x)) with ⟨z, hz_s, hx_K⟩
      exact Set.mem_iUnion.mpr ⟨⟨z, hz_s⟩, x, hx_K, hx⟩
    obtain ⟨⟨z, hz_s⟩, hFz_ne⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
    obtain ⟨O₀, hO₀_open, hO₀_eq⟩ :=
      isOpen_induced_iff.mp (isOpen_interior (s := F ⟨z, hz_s⟩))
    let O : Set (EuclideanSpace ℝ (Fin n)) := O₀ ∩ Metric.ball (eN y₀) ρ
    have hO_open : IsOpen O := hO₀_open.inter Metric.isOpen_ball
    have hO_sub_B : O ⊆ B := Set.inter_subset_right.trans Metric.ball_subset_closedBall
    have hO_sub_tgt : O ⊆ eN.target := hO_sub_B.trans hρ_sub
    have hO_ne : O.Nonempty := by
      obtain ⟨u, hu⟩ := hFz_ne
      rw [← hO₀_eq, Set.mem_preimage] at hu
      have hu_clos : u.1 ∈ closure (Metric.ball (eN y₀) ρ) :=
        (closure_ball (eN y₀) hρ_pos.ne').symm ▸ u.2
      exact mem_closure_iff_nhds.mp hu_clos O₀ (hO₀_open.mem_nhds hu)
    let V : Set N := eN.source ∩ eN ⁻¹' O
    have hV_open : IsOpen V := eN.continuousOn.isOpen_inter_preimage eN.open_source hO_open
    have hV_ne : V.Nonempty := by
      obtain ⟨w, hw_O⟩ := hO_ne
      have hw_tgt : w ∈ eN.target := hO_sub_tgt hw_O
      refine ⟨eN.symm w, eN.map_target hw_tgt, ?_⟩
      rw [Set.mem_preimage, eN.right_inv hw_tgt]
      exact hw_O
    have hV_sub : V ⊆ f '' K z := by
      rintro y ⟨hy_src, hy_O⟩
      have hu_int : (⟨eN y, hO_sub_B hy_O⟩ : ↥B) ∈ interior (F ⟨z, hz_s⟩) :=
        hO₀_eq ▸ hy_O.1
      have hu_F : (⟨eN y, hO_sub_B hy_O⟩ : ↥B) ∈ F ⟨z, hz_s⟩ := interior_subset hu_int
      change eN.symm (eN y) ∈ f '' K z at hu_F
      rwa [eN.left_inv hy_src] at hu_F
    let invF : N → M := Function.invFun f
    have h_inv_injOn : Set.InjOn invF V :=
      (Function.rightInverse_invFun hf_bij.2).injective.injOn
    have h_inv_contOn : ContinuousOn invF V := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
      intro C hC
      let fK : ↥(K z) → N := fun x ↦ f x.1
      have hfK_cont : Continuous fK := hf_cont.comp continuous_subtype_val
      have : CompactSpace ↥(K z) := isCompact_iff_compactSpace.mp (hK_comp z)
      have hfK_closed : IsClosedMap fK := hfK_cont.isClosedMap
      let CK : Set ↥(K z) := (Subtype.val : ↥(K z) → M) ⁻¹' C
      have hCK_closed : IsClosed CK := hC.preimage continuous_subtype_val
      refine isClosed_induced_iff.mpr ⟨fK '' CK, hfK_closed CK hCK_closed, ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image, Subtype.exists, CK, fK]
      constructor
      · rintro ⟨x, hx_K, hx_C, hfx⟩
        have hinv : invF y.1 = x := hfx ▸ Function.leftInverse_invFun hf_bij.1 x
        exact hinv ▸ hx_C
      · intro hy_C
        rcases hV_sub y.2 with ⟨x, hx_K, hfx⟩
        have hinv : invF y.1 = x := hfx ▸ Function.leftInverse_invFun hf_bij.1 x
        exact ⟨x, hx_K, hinv ▸ hy_C, hfx⟩
    exact ChartedSpace.not_injOn_of_continuousOn_of_lt hlt hV_open hV_ne h_inv_contOn h_inv_injOn
  · exact hmn rfl
  · exact netto_manifold_not_continuous_bijective_of_gt hgt hf_bij hf_cont

/-- The closed $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `closedUnitCube`. -/
theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_closedUnitCube {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ closedUnitCube d ↔ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The closed unit cube $[0, 1]^d$ is convex in $\mathbb{R}^d$. -/
theorem convex_closedUnitCube (d : ℕ) : Convex ℝ (closedUnitCube d) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

private lemma joinedIn_closedUnitCube_sdiff_of_notMem_segment {d : ℕ}
    {y₀ p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closedUnitCube d)
    (hq : q ∈ closedUnitCube d) (hy₀ : y₀ ∉ segment ℝ p q) :
    JoinedIn (closedUnitCube d \ {y₀}) p q := by
  have hsub : segment ℝ p q ⊆ closedUnitCube d \ {y₀} := by
    intro z hz
    refine ⟨(convex_closedUnitCube d).segment_subset hp hq hz, ?_⟩
    rintro rfl
    exact hy₀ hz
  have hpath : JoinedIn (segment ℝ p q) p q :=
    ((convex_segment p q).isPathConnected ⟨p, left_mem_segment ℝ p q⟩).joinedIn p
      (left_mem_segment ℝ p q) q (right_mem_segment ℝ p q)
  exact hpath.mono hsub

private lemma exists_intermediate_avoiding_point {d : ℕ} (hd : 2 ≤ d)
    {y₀ p q : EuclideanSpace ℝ (Fin d)} (hp_cube : p ∈ closedUnitCube d)
    (hp_ne : p ≠ y₀) (hq_ne : q ≠ y₀) (hy₀_seg : y₀ ∈ segment ℝ p q) :
    ∃ r ∈ closedUnitCube d, y₀ ∉ segment ℝ p r ∧ y₀ ∉ segment ℝ r q := by
  rw [segment_eq_image] at hy₀_seg
  obtain ⟨t, ht, hy₀_eq⟩ := hy₀_seg
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hy₀_eq
    exact hp_ne hy₀_eq
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp only [sub_self, zero_smul, one_smul, zero_add] at hy₀_eq
    exact hq_ne hy₀_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hpq : p ≠ q := by
    rintro rfl
    have hsum : (1 - t) • p + t • p = p := by rw [← add_smul]; simp
    exact hp_ne (hsum ▸ hy₀_eq)
  have hcoord : ∃ i₀ : Fin d, p i₀ ≠ q i₀ := by
    by_contra! hall
    exact hpq (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hcoord
  let i₁ : Fin d := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₁] at hv
    split_ifs at hv <;> omega
  let c : ℝ := if p i₁ = 0 then 1 else 0
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [c]
    split_ifs <;> constructor <;> norm_num
  have hc_ne : c ≠ p i₁ := by
    dsimp [c]
    split_ifs with h
    · simp [h]
    · exact Ne.symm h
  let r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update p i₁ c)
  have hr_cube : r ∈ closedUnitCube d := by
    intro j
    change Function.update p i₁ c j ∈ Set.Icc (0 : ℝ) 1
    rw [Function.update_apply]
    split_ifs with hj
    · exact hc_mem
    · exact hp_cube j
  refine ⟨r, hr_cube, ?_, ?_⟩
  · rw [segment_eq_image]
    rintro ⟨s, _, hsr⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hsr
    have hy0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hy₀_eq
    change (1 - s) * p i₀ + s * Function.update p i₁ c i₀ = y₀ i₀ at h0
    change (1 - t) * p i₀ + t * q i₀ = y₀ i₀ at hy0
    rw [Function.update_of_ne hi₁_ne.symm] at h0
    have hp_eq : p i₀ = y₀ i₀ := by
      calc p i₀ = (1 - s) * p i₀ + s * p i₀ := by ring
        _ = y₀ i₀ := h0
    have hmul : t * (q i₀ - p i₀) = 0 := by
      calc t * (q i₀ - p i₀) = ((1 - t) * p i₀ + t * q i₀) - p i₀ := by ring
        _ = y₀ i₀ - p i₀ := by rw [hy0]
        _ = 0 := sub_eq_zero.mpr hp_eq.symm
    rcases mul_eq_zero.mp hmul with htz | hqp
    · exact ht_pos.ne' htz
    · exact hi₀ (sub_eq_zero.mp hqp).symm
  · rw [segment_eq_image]
    rintro ⟨s, _, hsq⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hsq
    have hy0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hy₀_eq
    change (1 - s) * Function.update p i₁ c i₀ + s * q i₀ = y₀ i₀ at h0
    change (1 - t) * p i₀ + t * q i₀ = y₀ i₀ at hy0
    rw [Function.update_of_ne hi₁_ne.symm] at h0
    have hmul0 : (t - s) * (q i₀ - p i₀) = 0 := by
      calc (t - s) * (q i₀ - p i₀)
          = ((1 - t) * p i₀ + t * q i₀) - ((1 - s) * p i₀ + s * q i₀) := by ring
        _ = y₀ i₀ - y₀ i₀ := by rw [hy0, h0]
        _ = 0 := sub_self _
    have hst : s = t := by
      rcases mul_eq_zero.mp hmul0 with hts | hqp
      · exact (sub_eq_zero.mp hts).symm
      · exact False.elim (hi₀ (sub_eq_zero.mp hqp).symm)
    subst hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) hsq
    have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) hy₀_eq
    change (1 - s) * Function.update p i₁ c i₁ + s * q i₁ = y₀ i₁ at h1
    change (1 - s) * p i₁ + s * q i₁ = y₀ i₁ at hy1
    rw [Function.update_self] at h1
    have hmul1 : (1 - s) * (c - p i₁) = 0 := by
      calc (1 - s) * (c - p i₁)
          = ((1 - s) * c + s * q i₁) - ((1 - s) * p i₁ + s * q i₁) := by ring
        _ = y₀ i₁ - y₀ i₁ := by rw [h1, hy1]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul1 with hs1 | hcp
    · linarith
    · exact hc_ne (sub_eq_zero.mp hcp)

/-- For $d \ge 2$ and any point $y_0 \in \mathbb{R}^d$, the punctured closed unit cube
$[0, 1]^d \setminus \{y_0\}$ is path-connected. -/
theorem isPathConnected_closedUnitCube_sdiff_singleton {d : ℕ} (hd : 2 ≤ d)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsPathConnected (closedUnitCube d \ {y₀}) := by
  have hne : (closedUnitCube d \ {y₀}).Nonempty := by
    let p₀ : EuclideanSpace ℝ (Fin d) := 0
    let p₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    have hp₀ : p₀ ∈ closedUnitCube d := fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hp₁ : p₁ ∈ closedUnitCube d := fun _ ↦ ⟨zero_le_one, le_rfl⟩
    by_cases h0 : p₀ = y₀
    · refine ⟨p₁, hp₁, fun h1 ↦ ?_⟩
      have h01 : p₀ = p₁ := h0.trans h1.symm
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h01
      change (0 : ℝ) = 1 at hc
      norm_num at hc
    · exact ⟨p₀, hp₀, h0⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_cases hseg : y₀ ∈ segment ℝ x₀ y
  · obtain ⟨r, hr_cube, hpr, hrq⟩ :=
      exists_intermediate_avoiding_point hd hx₀.1 hx₀.2 hy.2 hseg
    exact (joinedIn_closedUnitCube_sdiff_of_notMem_segment hx₀.1 hr_cube hpr).trans
      (joinedIn_closedUnitCube_sdiff_of_notMem_segment hr_cube hy.1 hrq)
  · exact joinedIn_closedUnitCube_sdiff_of_notMem_segment hx₀.1 hy.1 hseg

/-- For $d \ge 2$ and any point $y_0 \in \mathbb{R}^d$, the punctured closed unit cube
$[0, 1]^d \setminus \{y_0\}$ is connected. -/
theorem isConnected_closedUnitCube_sdiff_singleton {d : ℕ} (hd : 2 ≤ d)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsConnected (closedUnitCube d \ {y₀}) :=
  (isPathConnected_closedUnitCube_sdiff_singleton hd y₀).isConnected

private lemma not_isConnected_unitInterval_sdiff_singleton {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsConnected (Set.Icc (0 : ℝ) 1 \ {t₀}) := by
  intro hconn
  have hsub : Set.Icc (0 : ℝ) 1 \ {t₀} ⊆ Set.Iio t₀ ∪ Set.Ioi t₀ := by
    rintro x ⟨_, hx⟩
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have h0 : ((Set.Icc (0 : ℝ) 1 \ {t₀}) ∩ Set.Iio t₀).Nonempty :=
    ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ht₀.1.ne⟩, ht₀.1⟩
  have h1 : ((Set.Icc (0 : ℝ) 1 \ {t₀}) ∩ Set.Ioi t₀).Nonempty :=
    ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ht₀.2.ne'⟩, ht₀.2⟩
  obtain ⟨x, _, hx_lt, hx_gt⟩ :=
    hconn.isPreconnected (Set.Iio t₀) (Set.Ioi t₀) isOpen_Iio isOpen_Ioi hsub h0 h1
  linarith [Set.mem_Iio.mp hx_lt, Set.mem_Ioi.mp hx_gt]

/-- Removing $1 / 2$ disconnects the closed unit interval $[0, 1]$. -/
theorem not_isConnected_unitInterval_sdiff_half :
    ¬ IsConnected (Set.Icc (0 : ℝ) 1 \ {1 / 2}) :=
  not_isConnected_unitInterval_sdiff_singleton (by norm_num)

private lemma isConnected_subtype_sdiff_singleton {X : Type*} [TopologicalSpace X]
    {S : Set X} (x₀ : ↥S) (hconn : IsConnected (S \ {x₀.1})) :
    IsConnected (({x₀}ᶜ : Set ↥S)) := by
  have himg : (Subtype.val : ↥S → X) '' ({x₀}ᶜ : Set ↥S) = S \ {x₀.1} := by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Subtype.exists]
    constructor
    · rintro ⟨x, hx, hne, rfl⟩
      exact ⟨hx, fun h ↦ hne (Subtype.ext h)⟩
    · rintro ⟨hy, hne⟩
      exact ⟨y, hy, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  rw [← himg] at hconn
  exact ⟨Set.image_nonempty.mp hconn.nonempty,
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp hconn.isPreconnected⟩

/-- **Netto's theorem for $[0, 1]$ and $[0, 1]^d$ ($d \ge 2$)**: there exists no continuous
bijection from $[0, 1]$ onto $[0, 1]^d$. -/
theorem netto_unitInterval_closedUnitCube {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ f : Set.Icc (0 : ℝ) 1 → closedUnitCube d, Continuous f ∧ Function.Bijective f := by
  rintro ⟨f, hf_cont, hf_bij⟩
  have hcomp : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : ↥(Set.Icc (0 : ℝ) 1) ≃ₜ ↥(closedUnitCube d) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  let t₀ : ↥(Set.Icc (0 : ℝ) 1) := ⟨1 / 2, by norm_num⟩
  let V : Set ↥(closedUnitCube d) := {f t₀}ᶜ
  let U : Set ↥(Set.Icc (0 : ℝ) 1) := {t₀}ᶜ
  have hV_conn : IsConnected V :=
    isConnected_subtype_sdiff_singleton (f t₀)
      (isConnected_closedUnitCube_sdiff_singleton hd (f t₀).1)
  have he_img : e.symm '' V = U := by
    ext x
    simp only [V, U, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ hxt
      exact hy (e.symm_apply_eq.mp hxt)
    · intro hxt
      refine ⟨e x, fun hfx ↦ hxt (e.injective hfx), e.symm_apply_apply x⟩
  have hU_conn : IsConnected U := by
    rw [← he_img]
    exact hV_conn.image e.symm e.symm.continuous.continuousOn
  have hval_img : (Subtype.val : ↥(Set.Icc (0 : ℝ) 1) → ℝ) '' U =
      Set.Icc (0 : ℝ) 1 \ {1 / 2} := by
    ext x
    simp only [U, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Subtype.exists]
    constructor
    · rintro ⟨y, hy, hne, rfl⟩
      exact ⟨hy, fun h ↦ hne (Subtype.ext h)⟩
    · rintro ⟨hx, hne⟩
      exact ⟨x, hx, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  have hIcc_conn : IsConnected (Set.Icc (0 : ℝ) 1 \ {1 / 2}) := by
    rw [← hval_img]
    exact hU_conn.image Subtype.val continuous_subtype_val.continuousOn
  exact not_isConnected_unitInterval_sdiff_half hIcc_conn

/-- **Netto's theorem for $[0, 1]$ and $[0, 1]^2$**: there exists no continuous bijection from
$[0, 1]$ onto the unit square $[0, 1]^2$. -/
theorem netto_unitInterval_unitSquare :
    ¬ ∃ f : Set.Icc (0 : ℝ) 1 → closedUnitCube 2, Continuous f ∧ Function.Bijective f :=
  netto_unitInterval_closedUnitCube (by norm_num)

/-- **Netto's theorem for $[0, 1]$ and $[0, 1]^3$**: there exists no continuous bijection from
$[0, 1]$ onto the unit cube $[0, 1]^3$. -/
theorem netto_unitInterval_unitCube3 :
    ¬ ∃ f : Set.Icc (0 : ℝ) 1 → closedUnitCube 3, Continuous f ∧ Function.Bijective f :=
  netto_unitInterval_closedUnitCube (by norm_num)

/-- Canonical homeomorphism between the closed unit cube `closedUnitCube d` and the product space
`Fin d → Set.Icc (0 : ℝ) 1`. -/
def closedUnitCubeHomeomorphPiUnitInterval (d : ℕ) :
    ↥(closedUnitCube d) ≃ₜ (Fin d → Set.Icc (0 : ℝ) 1) where
  toFun y i := ⟨y.1 i, y.2 i⟩
  invFun z := ⟨WithLp.toLp 2 (fun i ↦ (z i).1), fun i ↦ (z i).2⟩
  left_inv _ := Subtype.ext (PiLp.ext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ rfl
  continuous_toFun := continuous_pi fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _

/-- **Netto's theorem for $[0, 1]$ and the product cube $(\mathrm{Fin}\ d \to [0, 1])$
($d \ge 2$)**: there exists no continuous bijection from $[0, 1]$ onto
$\mathrm{Fin}\ d \to [0, 1]$. -/
theorem netto_unitInterval_pi_unitInterval {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ f : Set.Icc (0 : ℝ) 1 → (Fin d → Set.Icc (0 : ℝ) 1),
      Continuous f ∧ Function.Bijective f := by
  rintro ⟨f, hf_cont, hf_bij⟩
  let e := closedUnitCubeHomeomorphPiUnitInterval d
  exact netto_unitInterval_closedUnitCube hd
    ⟨e.symm ∘ f, e.symm.continuous.comp hf_cont, e.symm.bijective.comp hf_bij⟩

end NettoTheorem

/-! ### Hausdorff's Theorem -/

section HausdorffTheorem

private def bitsToFin : ∀ {L : ℕ}, (Fin L → Bool) → Fin (2 ^ L)
  | 0, _ => ⟨0, by norm_num⟩
  | L + 1, w =>
    let rest := bitsToFin (fun r : Fin L ↦ w r.castSucc)
    let bit := if w (Fin.last L) then 1 else 0
    ⟨2 * rest.1 + bit, by
      have hrest := rest.2
      have hbit : bit ≤ 1 := by dsimp [bit]; split_ifs <;> omega
      rw [pow_succ']
      omega⟩

private lemma bitsToFin_surjective (L : ℕ) :
    Function.Surjective (bitsToFin (L := L)) := by
  induction L with
  | zero =>
    intro m
    refine ⟨Fin.elim0, Fin.ext ?_⟩
    have hm := m.2
    simp only [pow_zero] at hm
    omega
  | succ L ih =>
    intro m
    have hm : m.1 < 2 * 2 ^ L := by simpa [pow_succ'] using m.2
    obtain ⟨w', hw'⟩ := ih ⟨m.1 / 2, by omega⟩
    let w : Fin (L + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) w' (decide (m.1 % 2 = 1))
    refine ⟨w, Fin.ext ?_⟩
    have hrest : (fun r : Fin L ↦ w r.castSucc) = w' :=
      funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) (decide (m.1 % 2 = 1)) w' r
    have hlast : w (Fin.last L) = decide (m.1 % 2 = 1) :=
      Fin.snoc_last (α := fun _ ↦ Bool) (decide (m.1 % 2 = 1)) w'
    have hw'_val : (bitsToFin w').1 = m.1 / 2 := congrArg Fin.val hw'
    simp only [bitsToFin, hrest, hw'_val, hlast, decide_eq_true_eq]
    split_ifs with hmod <;> omega

private noncomputable def ternaryBit (x : ℝ) (m : ℕ) : Bool :=
  decide (cantorTernarySeq x m = 2)

private lemma ternaryBit_ofDigits (β : ℕ → Bool) (m : ℕ) :
    ternaryBit (Real.ofDigits (fun k ↦ cond (β k) (2 : Fin 3) 0)) m = β m := by
  have hseq : cantorTernarySeq (Real.ofDigits (fun k ↦ cond (β k) (2 : Fin 3) 0)) =
      fun k ↦ cond (β k) (2 : Fin 3) 0 := by
    refine cantorTernarySeq_eq_of_ofDigits (fun k ↦ ?_) rfl
    cases β k <;> simp
  simp only [ternaryBit, hseq]
  cases β m <;> decide

private lemma ternaryBit_eq_cantorSetEquivNatToBool (x : cantorSet) (m : ℕ) :
    ternaryBit x.1 m = (cantorSetEquivNatToBool x) m := by
  let β : ℕ → Bool := cantorSetEquivNatToBool x
  have hx_eq : x.1 = Real.ofDigits (fun k ↦ cond (β k) (2 : Fin 3) 0) :=
    congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply x).symm
  rw [hx_eq]
  exact ternaryBit_ofDigits β m

private lemma abs_sub_ge_inv_three_pow_of_first_diff {u v : ℝ}
    (hu : u ∈ cantorSet) (hv : v ∈ cantorSet) (k : ℕ)
    (hmin : ∀ i < k, cantorTernarySeq u i = cantorTernarySeq v i)
    (hu0 : cantorTernarySeq u k = 0) (hv2 : cantorTernarySeq v k = 2) :
    ((3 : ℝ) ^ (k + 1))⁻¹ ≤ |u - v| := by
  set ε := cantorTernarySeq u
  set τ := cantorTernarySeq v
  have hsum : ∑ i ∈ Finset.range k, Real.ofDigitsTerm ε i =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm τ i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Real.ofDigitsTerm, Real.ofDigitsTerm, hmin i (Finset.mem_range.mp hi)]
  have hu_le : u ≤ (∑ i ∈ Finset.range k, Real.ofDigitsTerm ε i) + ((3 : ℝ) ^ (k + 1))⁻¹ := by
    have hs := Real.ofDigits_le_sum_ofDigitsTerm_add ε (k + 1)
    rw [Finset.sum_range_succ, ofDigits_cantorTernarySeq hu] at hs
    have hterm : Real.ofDigitsTerm ε k = 0 := by rw [Real.ofDigitsTerm, hu0]; simp
    linarith
  have hv_ge : (∑ i ∈ Finset.range k, Real.ofDigitsTerm ε i) + 2 * ((3 : ℝ) ^ (k + 1))⁻¹ ≤ v := by
    have hs := Real.sum_ofDigitsTerm_le_ofDigits τ (k + 1)
    rw [Finset.sum_range_succ, ← hsum, ofDigits_cantorTernarySeq hv] at hs
    have hterm : Real.ofDigitsTerm τ k = 2 * ((3 : ℝ) ^ (k + 1))⁻¹ := by
      rw [Real.ofDigitsTerm, hv2]
      simp
    linarith
  have hsub : ((3 : ℝ) ^ (k + 1))⁻¹ ≤ v - u := by linarith
  exact hsub.trans (abs_sub_comm u v ▸ le_abs_self (v - u))

private lemma cantorTernarySeq_eq_of_abs_sub_lt {x y : ℝ}
    (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) {N : ℕ} (hxy : |x - y| < ((3 : ℝ) ^ N)⁻¹) :
    ∀ m < N, cantorTernarySeq x m = cantorTernarySeq y m := by
  classical
  intro m hm
  by_contra hne
  have hex : ∃ k : ℕ, cantorTernarySeq x k ≠ cantorTernarySeq y k := ⟨m, hne⟩
  set k := Nat.find hex
  have hk_ne : cantorTernarySeq x k ≠ cantorTernarySeq y k := Nat.find_spec hex
  have hk_lt : k < N := by
    by_contra! hNk
    exact Nat.find_min hex (hm.trans_le hNk) hne
  have hk_min : ∀ i < k, cantorTernarySeq x i = cantorTernarySeq y i :=
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hge : ((3 : ℝ) ^ (k + 1))⁻¹ ≤ |x - y| := by
    rcases cantorTernarySeq_zero_or_two x k with hx0 | hx2 <;>
      rcases cantorTernarySeq_zero_or_two y k with hy0 | hy2
    · exact absurd (hx0.trans hy0.symm) hk_ne
    · exact abs_sub_ge_inv_three_pow_of_first_diff hx hy k hk_min hx0 hy2
    · rw [abs_sub_comm]
      exact abs_sub_ge_inv_three_pow_of_first_diff hy hx k
        (fun i hi ↦ (hk_min i hi).symm) hy0 hx2
    · exact absurd (hx2.trans hy2.symm) hk_ne
  have hpow : ((3 : ℝ) ^ N)⁻¹ ≤ ((3 : ℝ) ^ (k + 1))⁻¹ := by
    gcongr
    · norm_num
    · omega
  linarith

private structure DyadicCoverStage (E : Type*) [TopologicalSpace E] where
  Index : Type
  [fintypeIndex : Fintype Index]
  [nonemptyIndex : Nonempty Index]
  cell : Index → Set E
  isCompact_cell : ∀ i, IsCompact (cell i)
  nonempty_cell : ∀ i, (cell i).Nonempty

attribute [local instance] DyadicCoverStage.fintypeIndex DyadicCoverStage.nonemptyIndex

private structure DyadicCoverStep {E : Type*} [MetricSpace E]
    (S : DyadicCoverStage E) (r : ℝ) where
  bits : ℕ
  bits_pos : 0 < bits
  center : S.Index → Fin (2 ^ bits) → E
  cell : S.Index × Fin (2 ^ bits) → Set E
  cell_eq : ∀ i b, cell (i, b) = Metric.closedBall (center i b) r ∩ S.cell i
  isCompact_cell : ∀ p, IsCompact (cell p)
  nonempty_cell : ∀ p, (cell p).Nonempty
  iUnion_cell : ∀ i, (⋃ b : Fin (2 ^ bits), cell (i, b)) = S.cell i

private def DyadicCoverStep.toStage {E : Type*} [MetricSpace E]
    {S : DyadicCoverStage E} {r : ℝ} (step : DyadicCoverStep S r) : DyadicCoverStage E where
  Index := S.Index × Fin (2 ^ step.bits)
  cell := step.cell
  isCompact_cell := step.isCompact_cell
  nonempty_cell := step.nonempty_cell

private noncomputable def buildDyadicStep {E : Type*} [MetricSpace E] [ProperSpace E]
    (S : DyadicCoverStage E) (r : ℝ) (hr : 0 < r) : DyadicCoverStep S r := by
  classical
  have hcov : ∀ i : S.Index,
      ∃ t : Finset E, (↑t : Set E) ⊆ S.cell i ∧
        (S.cell i ⊆ ⋃ x ∈ t, Metric.ball x r) ∧ t.Nonempty := by
    intro i
    have hsub : S.cell i ⊆ ⋃ x ∈ S.cell i, Metric.ball x r :=
      fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hr)
    obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ :=
      (S.isCompact_cell i).elim_finite_subcover_image
        (fun x _ ↦ Metric.isOpen_ball) hsub
    refine ⟨hb'_fin.toFinset, ?_, ?_, ?_⟩
    · simpa [hb'_fin.coe_toFinset] using hb'_sub
    · intro y hy
      have hy_mem := hb'_cov hy
      simp only [Set.mem_iUnion, exists_prop] at hy_mem ⊢
      obtain ⟨x, hx, hyx⟩ := hy_mem
      exact ⟨x, hb'_fin.mem_toFinset.mpr hx, hyx⟩
    · obtain ⟨y, hy⟩ := S.nonempty_cell i
      have hy_mem := hb'_cov hy
      simp only [Set.mem_iUnion, exists_prop] at hy_mem
      obtain ⟨x, hx, _⟩ := hy_mem
      exact ⟨x, hb'_fin.mem_toFinset.mpr hx⟩
  choose t ht_sub ht_cov ht_ne using hcov
  let M : ℕ := Finset.univ.sup (fun i : S.Index ↦ (t i).card)
  let bits : ℕ := M + 1
  have hcard_lt : ∀ i : S.Index, (t i).card < 2 ^ bits := fun i ↦ by
    have hle : (t i).card ≤ M := Finset.le_sup (f := fun j : S.Index ↦ (t j).card)
      (Finset.mem_univ i)
    have hpow : M < 2 ^ bits := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))
    exact hle.trans_lt hpow
  let center : S.Index → Fin (2 ^ bits) → E := fun i b ↦
    ((t i).equivFin.symm ⟨min b.1 ((t i).card - 1),
      by have := (ht_ne i).card_pos; omega⟩).1
  have hcenter_mem : ∀ i b, center i b ∈ t i := fun i b ↦
    ((t i).equivFin.symm ⟨min b.1 ((t i).card - 1),
      by have := (ht_ne i).card_pos; omega⟩).2
  have hcenter_surj : ∀ i, ∀ x ∈ t i, ∃ b : Fin (2 ^ bits), center i b = x := by
    intro i x hx
    let j : Fin (t i).card := (t i).equivFin ⟨x, hx⟩
    have hj_lt : j.1 < 2 ^ bits := j.2.trans (hcard_lt i)
    refine ⟨⟨j.1, hj_lt⟩, ?_⟩
    have hmin : min j.1 ((t i).card - 1) = j.1 := by have := j.2; omega
    have hfin : (⟨min j.1 ((t i).card - 1),
        by have := (ht_ne i).card_pos; omega⟩ : Fin (t i).card) = j := Fin.ext hmin
    simp only [center, hfin, Equiv.symm_apply_apply, j]
  let cell : S.Index × Fin (2 ^ bits) → Set E :=
    fun p ↦ Metric.closedBall (center p.1 p.2) r ∩ S.cell p.1
  refine ⟨bits, Nat.succ_pos M, center, cell, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro p
    exact Metric.isCompact_of_isClosed_isBounded
      (Metric.isClosed_closedBall.inter (S.isCompact_cell p.1).isClosed)
      (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  · intro p
    exact ⟨center p.1 p.2, Metric.mem_closedBall_self hr.le,
      ht_sub p.1 (hcenter_mem p.1 p.2)⟩
  · intro i
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_right) ?_
    intro y hy
    have hy_mem := ht_cov i hy
    simp only [Set.mem_iUnion, exists_prop] at hy_mem
    obtain ⟨x, hx_mem, hy_ball⟩ := hy_mem
    obtain ⟨b, rfl⟩ := hcenter_surj i x hx_mem
    exact Set.mem_iUnion.mpr ⟨b, Metric.ball_subset_closedBall hy_ball, hy⟩

private def offsetSeq (bits : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => offsetSeq bits k + bits k

private lemma offsetSeq_strictMono {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k) :
    StrictMono (offsetSeq bits) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (hbits k)

private lemma le_offsetSeq {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k) (k : ℕ) :
    k ≤ offsetSeq bits k := by
  induction k with
  | zero => simp [offsetSeq]
  | succ k ih =>
    have := hbits k
    simp only [offsetSeq]
    omega

private lemma exists_block_of_nat {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k) (m : ℕ) :
    ∃ k : ℕ, offsetSeq bits k ≤ m ∧ m < offsetSeq bits (k + 1) := by
  classical
  have hex : ∃ j : ℕ, m < offsetSeq bits j :=
    ⟨m + 1, Nat.lt_of_succ_le (le_offsetSeq hbits (m + 1))⟩
  set j := Nat.find hex
  have hj_ne : j ≠ 0 := by
    rintro h0
    have := Nat.find_spec hex
    change m < offsetSeq bits j at this
    rw [h0, offsetSeq] at this
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
  refine ⟨k, ?_, ?_⟩
  · have hlt : k < Nat.find hex := by change k < j; rw [hk]; exact Nat.lt_succ_self k
    exact not_lt.mp (Nat.find_min hex hlt)
  · have hspec := Nat.find_spec hex
    change m < offsetSeq bits j at hspec
    rwa [hk] at hspec

private noncomputable def blockOfNat {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k) (m : ℕ) : ℕ :=
  Classical.choose (exists_block_of_nat hbits m)

private lemma blockOfNat_offset_add {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k)
    (k : ℕ) (r : Fin (bits k)) :
    blockOfNat hbits (offsetSeq bits k + r.1) = k := by
  have hspec := Classical.choose_spec (exists_block_of_nat hbits (offsetSeq bits k + r.1))
  change offsetSeq bits (blockOfNat hbits (offsetSeq bits k + r.1)) ≤
      offsetSeq bits k + r.1 ∧
    offsetSeq bits k + r.1 <
      offsetSeq bits (blockOfNat hbits (offsetSeq bits k + r.1) + 1) at hspec
  set k' := blockOfNat hbits (offsetSeq bits k + r.1)
  have hmono := offsetSeq_strictMono hbits
  have hlt1 : offsetSeq bits k' < offsetSeq bits (k + 1) := by
    have hr := r.2
    simp only [offsetSeq]
    omega
  have hlt2 : offsetSeq bits k < offsetSeq bits (k' + 1) := by omega
  have hk'1 : k' < k + 1 := hmono.lt_iff_lt.mp hlt1
  have hk2 : k < k' + 1 := hmono.lt_iff_lt.mp hlt2
  omega

private noncomputable def assembleBits {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k)
    (w : ∀ k : ℕ, Fin (bits k) → Bool) (m : ℕ) : Bool :=
  let k := blockOfNat hbits m
  if h : m - offsetSeq bits k < bits k then w k ⟨m - offsetSeq bits k, h⟩ else false

private lemma assembleBits_eq_of_block {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k)
    (w : ∀ k : ℕ, Fin (bits k) → Bool) {m k : ℕ} (hbk : blockOfNat hbits m = k)
    (hr : m - offsetSeq bits k < bits k) :
    assembleBits hbits w m = w k ⟨m - offsetSeq bits k, hr⟩ := by
  dsimp [assembleBits]
  subst hbk
  exact dite_eq_left hr

private lemma assembleBits_offset_add {bits : ℕ → ℕ} (hbits : ∀ k, 0 < bits k)
    (w : ∀ k : ℕ, Fin (bits k) → Bool) (k : ℕ) (r : Fin (bits k)) :
    assembleBits hbits w (offsetSeq bits k + r.1) = w k r := by
  have hr : (offsetSeq bits k + r.1) - offsetSeq bits k < bits k := by
    rw [Nat.add_sub_cancel_left]
    exact r.2
  rw [assembleBits_eq_of_block hbits w (blockOfNat_offset_add hbits k r) hr]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

private noncomputable def dyadicTree {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : ℕ → DyadicCoverStage E
  | 0 => ⟨Unit, fun _ ↦ K, fun _ ↦ hK_comp, fun _ ↦ hK_ne⟩
  | k + 1 =>
    (buildDyadicStep (dyadicTree K hK_comp hK_ne k) (1 / (2 : ℝ) ^ k) (by positivity)).toStage

private noncomputable def dyadicStep {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (k : ℕ) :
    DyadicCoverStep (dyadicTree K hK_comp hK_ne k) (1 / (2 : ℝ) ^ k) :=
  buildDyadicStep (dyadicTree K hK_comp hK_ne k) (1 / (2 : ℝ) ^ k) (by positivity)

private noncomputable def branchOfBlocks {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (blk : ∀ k : ℕ, Fin (2 ^ (dyadicStep K hK_comp hK_ne k).bits)) :
    ∀ k : ℕ, (dyadicTree K hK_comp hK_ne k).Index
  | 0 => ()
  | k + 1 => (branchOfBlocks K hK_comp hK_ne blk k, blk k)

private noncomputable def chooseBranchToPoint {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {y : E} (hy : y ∈ K) :
    ∀ k : ℕ, { i : (dyadicTree K hK_comp hK_ne k).Index //
      y ∈ (dyadicTree K hK_comp hK_ne k).cell i }
  | 0 => ⟨(), hy⟩
  | k + 1 =>
    let ih := chooseBranchToPoint K hK_comp hK_ne hy k
    let step := dyadicStep K hK_comp hK_ne k
    have hmem : y ∈ ⋃ b : Fin (2 ^ step.bits), step.cell (ih.1, b) := by
      rw [step.iUnion_cell]
      exact ih.2
    let b := Classical.choose (Set.mem_iUnion.mp hmem)
    have hb := Classical.choose_spec (Set.mem_iUnion.mp hmem)
    ⟨(ih.1, b), hb⟩

private lemma branchOfBlocks_chooseBranchToPoint {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {y : E} (hy : y ∈ K) (k : ℕ) :
    branchOfBlocks K hK_comp hK_ne
        (fun j ↦ (chooseBranchToPoint K hK_comp hK_ne hy (j + 1)).1.2) k =
      (chooseBranchToPoint K hK_comp hK_ne hy k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [branchOfBlocks, ih]
    rfl

private lemma existsUnique_mem_iInter_dyadicBranch {E : Type*} [MetricSpace E] [ProperSpace E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (blk : ∀ k : ℕ, Fin (2 ^ (dyadicStep K hK_comp hK_ne k).bits)) :
    ∃! y : E, ∀ k : ℕ,
      y ∈ (dyadicTree K hK_comp hK_ne k).cell (branchOfBlocks K hK_comp hK_ne blk k) := by
  let tree := dyadicTree K hK_comp hK_ne
  let step := dyadicStep K hK_comp hK_ne
  let br := branchOfBlocks K hK_comp hK_ne blk
  let C : ℕ → Set E := fun k ↦ (tree k).cell (br k)
  have hC_sub : ∀ k, C (k + 1) ⊆ C k := fun k ↦ by
    change (step k).cell (br k, blk k) ⊆ (tree k).cell (br k)
    rw [(step k).cell_eq]
    exact Set.inter_subset_right
  have hC_ne : ∀ k, (C k).Nonempty := fun k ↦ (tree k).nonempty_cell (br k)
  have hC_comp : ∀ k, IsCompact (C k) := fun k ↦ (tree k).isCompact_cell (br k)
  have hC_closed : ∀ k, IsClosed (C k) := fun k ↦ (hC_comp k).isClosed
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hC_sub hC_ne (hC_comp 0) hC_closed
  rw [Set.mem_iInter] at hy
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  have hdist_le : ∀ k : ℕ, dist z y ≤ 2 * (1 / (2 : ℝ) ^ k) := fun k ↦ by
    have hz' : z ∈ (step k).cell (br k, blk k) := hz (k + 1)
    have hy' : y ∈ (step k).cell (br k, blk k) := hy (k + 1)
    rw [(step k).cell_eq] at hz' hy'
    have hdz : dist z ((step k).center (br k) (blk k)) ≤ 1 / (2 : ℝ) ^ k :=
      Metric.mem_closedBall.mp hz'.1
    have hdy : dist y ((step k).center (br k) (blk k)) ≤ 1 / (2 : ℝ) ^ k :=
      Metric.mem_closedBall.mp hy'.1
    calc dist z y
        ≤ dist z ((step k).center (br k) (blk k)) +
            dist y ((step k).center (br k) (blk k)) := dist_triangle_right _ _ _
      _ ≤ 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := add_le_add hdz hdy
      _ = 2 * (1 / (2 : ℝ) ^ k) := by ring
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
    have h12 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [one_div, inv_pow] using tendsto_const_nhds.mul h12
  have hle0 : dist z y ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist_le
  exact dist_le_zero.mp hle0

/-- **Hausdorff's theorem in $\mathbb{R}^n$ (constructive dyadic-block cover proof)**: every
nonempty compact subset $K \subseteq \mathbb{R}^n$ is a continuous image of the Cantor ternary set
`cantorSet`. -/
theorem hausdorff_compact_euclidean_constructive {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ f : cantorSet → EuclideanSpace ℝ (Fin n), Continuous f ∧ Set.range f = K := by
  classical
  let tree := dyadicTree K hK_comp hK_ne
  let step := dyadicStep K hK_comp hK_ne
  let bits : ℕ → ℕ := fun k ↦ (step k).bits
  have hbits : ∀ k, 0 < bits k := fun k ↦ (step k).bits_pos
  let off : ℕ → ℕ := offsetSeq bits
  let xBlocks : cantorSet → ∀ k : ℕ, Fin (2 ^ bits k) := fun x k ↦
    bitsToFin (fun r : Fin (bits k) ↦ (cantorSetEquivNatToBool x) (off k + r.1))
  have hex : ∀ x : cantorSet, ∃! y : EuclideanSpace ℝ (Fin n),
      ∀ k : ℕ, y ∈ (tree k).cell (branchOfBlocks K hK_comp hK_ne (xBlocks x) k) :=
    fun x ↦ existsUnique_mem_iInter_dyadicBranch K hK_comp hK_ne (xBlocks x)
  let f : cantorSet → EuclideanSpace ℝ (Fin n) := fun x ↦ (hex x).choose
  have hf_mem : ∀ (x : cantorSet) (k : ℕ),
      f x ∈ (tree k).cell (branchOfBlocks K hK_comp hK_ne (xBlocks x) k) :=
    fun x ↦ (hex x).choose_spec.1
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) * (1 / (2 : ℝ) ^ j)) atTop (𝓝 0) := by
      have h12 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [one_div, inv_pow] using tendsto_const_nhds.mul h12
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    let N : ℕ := off (j + 1)
    refine ⟨((3 : ℝ) ^ N)⁻¹, by positivity, fun x hx_dist ↦ ?_⟩
    have hdigits : ∀ m < N, (cantorSetEquivNatToBool x) m = (cantorSetEquivNatToBool x₀) m := by
      intro m hm
      rw [← ternaryBit_eq_cantorSetEquivNatToBool, ← ternaryBit_eq_cantorSetEquivNatToBool]
      have habs : |x.1 - x₀.1| < ((3 : ℝ) ^ N)⁻¹ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hx_dist
      simp only [ternaryBit, cantorTernarySeq_eq_of_abs_sub_lt x.2 x₀.2 habs m hm]
    have hblocks : ∀ k ≤ j, xBlocks x k = xBlocks x₀ k := by
      intro k hkj
      dsimp [xBlocks]
      congr 1
      ext r
      refine hdigits (off k + r.1) ?_
      have hk1 : off (k + 1) ≤ off (j + 1) :=
        (offsetSeq_strictMono hbits).monotone (Nat.succ_le_succ hkj)
      have hr : r.1 < bits k := r.2
      have hk_step : off (k + 1) = off k + bits k := rfl
      omega
    have hbranch : ∀ k ≤ j + 1,
        branchOfBlocks K hK_comp hK_ne (xBlocks x) k =
          branchOfBlocks K hK_comp hK_ne (xBlocks x₀) k := by
      intro k
      induction k with
      | zero =>
        intro _
        rfl
      | succ k ih =>
        intro hk
        simp only [branchOfBlocks, ih (Nat.le_of_succ_le hk), hblocks k (Nat.lt_succ_iff.mp hk)]
        rfl
    have hmem_x : f x ∈ (step j).cell
        (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j, xBlocks x₀ j) := by
      have hx_succ := hf_mem x (j + 1)
      change f x ∈ (step j).cell (branchOfBlocks K hK_comp hK_ne (xBlocks x) j, xBlocks x j)
        at hx_succ
      rwa [hbranch j (Nat.le_succ j), hblocks j le_rfl] at hx_succ
    have hmem_x₀ : f x₀ ∈ (step j).cell
        (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j, xBlocks x₀ j) :=
      hf_mem x₀ (j + 1)
    rw [(step j).cell_eq] at hmem_x hmem_x₀
    have hdx : dist (f x) ((step j).center
        (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j) (xBlocks x₀ j)) ≤ 1 / (2 : ℝ) ^ j :=
      Metric.mem_closedBall.mp hmem_x.1
    have hdx₀ : dist (f x₀) ((step j).center
        (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j) (xBlocks x₀ j)) ≤ 1 / (2 : ℝ) ^ j :=
      Metric.mem_closedBall.mp hmem_x₀.1
    have hle : dist (f x) (f x₀) ≤ 2 * (1 / (2 : ℝ) ^ j) := by
      calc dist (f x) (f x₀)
          ≤ dist (f x) ((step j).center
              (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j) (xBlocks x₀ j)) +
            dist (f x₀) ((step j).center
              (branchOfBlocks K hK_comp hK_ne (xBlocks x₀) j) (xBlocks x₀ j)) :=
            dist_triangle_right _ _ _
        _ ≤ 1 / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ j := add_le_add hdx hdx₀
        _ = 2 * (1 / (2 : ℝ) ^ j) := by ring
    exact hle.trans_lt hj
  have hf_range : Set.range f = K := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      exact hf_mem x 0
    · let path := chooseBranchToPoint K hK_comp hK_ne hy
      let blkY : ∀ k : ℕ, Fin (2 ^ bits k) := fun k ↦ (path (k + 1)).1.2
      have hw : ∀ k : ℕ, ∃ w : Fin (bits k) → Bool, bitsToFin w = blkY k :=
        fun k ↦ bitsToFin_surjective (bits k) (blkY k)
      choose w hw_eq using hw
      let β : ℕ → Bool := assembleBits hbits w
      let x : cantorSet := cantorSetEquivNatToBool.symm β
      have hxb : xBlocks x = blkY := by
        ext k
        dsimp [xBlocks, x]
        rw [cantorSetEquivNatToBool.apply_symm_apply β]
        have hword : (fun r : Fin (bits k) ↦ β (off k + r.1)) = w k :=
          funext fun r ↦ assembleBits_offset_add hbits w k r
        rw [hword, hw_eq k]
      have hbr : ∀ k : ℕ,
          branchOfBlocks K hK_comp hK_ne (xBlocks x) k = (path k).1 := by
        intro k
        rw [hxb]
        exact branchOfBlocks_chooseBranchToPoint K hK_comp hK_ne hy k
      have hy_all : ∀ k : ℕ,
          y ∈ (tree k).cell (branchOfBlocks K hK_comp hK_ne (xBlocks x) k) := by
        intro k
        rw [hbr k]
        exact (path k).2
      exact ⟨x, (hex x).unique (hf_mem x) hy_all⟩
  exact ⟨f, hf_cont, hf_range⟩

/-- **Continuous extension of Hausdorff's surjection to $\mathbb{R}$**: for every $n \in \mathbb{N}$
and every nonempty compact set $K \subseteq \mathbb{R}^n$, there exists a continuous map
$F : \mathbb{R} \to \mathbb{R}^n$ such that $F(\mathcal{C}) = K$. -/
theorem hausdorff_compact_euclidean_extension {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin n), Continuous F ∧ F '' cantorSet = K := by
  classical
  obtain ⟨f, hf_cont, hf_range⟩ := hausdorff_compact_euclidean_constructive hK_comp hK_ne
  have hex : ∀ i : Fin n, ∃ Gi : C(ℝ, ℝ), ∀ x : cantorSet, Gi x.1 = f x i := by
    intro i
    let fi : C(cantorSet, ℝ) := ⟨fun x ↦ f x i, (EuclideanSpace.proj i).continuous.comp hf_cont⟩
    obtain ⟨Gi, hGi⟩ := fi.exists_extension' cantorSet_isClosed.isClosedEmbedding_subtypeVal
    exact ⟨Gi, fun x ↦ congrFun hGi x⟩
  choose G hG using hex
  let F : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (fun i ↦ G i t)
  have hF_cont : Continuous F :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (G i).continuous)
  have hFx : ∀ x : cantorSet, F x.1 = f x := fun x ↦ PiLp.ext fun i ↦ hG i x
  have himg : F '' cantorSet = Set.range f := by
    ext y
    simp only [Set.mem_image, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hFx ⟨x, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hFx ⟨x, hx⟩⟩
  exact ⟨F, hF_cont, himg.trans hf_range⟩

/-- **Space-filling curve onto $[0, 1]^d$**: for every $d \in \mathbb{N}$, there exists a continuous
curve $F : \mathbb{R} \to \mathbb{R}^d$ mapping $[0, 1]$ surjectively onto $[0, 1]^d$. -/
theorem exists_spaceFillingCurve_closedUnitCube (d : ℕ) :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin d),
      Continuous F ∧ F '' Set.Icc (0 : ℝ) 1 = closedUnitCube d := by
  classical
  have hcomp_pi : CompactSpace (Fin d → Set.Icc (0 : ℝ) 1) := by
    have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    infer_instance
  have hcomp_cube : IsCompact (closedUnitCube d) := by
    have : CompactSpace ↥(closedUnitCube d) :=
      (closedUnitCubeHomeomorphPiUnitInterval d).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hne_cube : (closedUnitCube d).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨f, hf_cont, hf_range⟩ :=
    hausdorff_compact_euclidean_constructive hcomp_cube hne_cube
  have hf_mem : ∀ (i : Fin d) (x : cantorSet), f x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i x
    have hx_cube : f x ∈ closedUnitCube d := hf_range ▸ Set.mem_range_self x
    exact hx_cube i
  have hex : ∀ i : Fin d,
      ∃ Gi : C(ℝ, ℝ), (∀ t : ℝ, Gi t ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x : cantorSet, Gi x.1 = f x i := by
    intro i
    let fi : C(cantorSet, ℝ) := ⟨fun x ↦ f x i, (EuclideanSpace.proj i).continuous.comp hf_cont⟩
    obtain ⟨Gi, hGi_mem, hGi_res⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      fi (hf_mem i) ⟨0, by norm_num⟩ cantorSet_isClosed
    exact ⟨Gi, hGi_mem, fun x ↦ DFunLike.congr_fun hGi_res x⟩
  choose G hG_mem hG_res using hex
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (fun i ↦ G i t)
  have hF_cont : Continuous F :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (G i).continuous)
  refine ⟨F, hF_cont, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, _, rfl⟩ i
    exact hG_mem i t
  · intro y hy
    have hy_range : y ∈ Set.range f := hf_range ▸ hy
    obtain ⟨x, rfl⟩ := hy_range
    refine ⟨x.1, cantorSet_subset_unitInterval x.2, PiLp.ext fun i ↦ hG_res i x⟩

/-- **Hausdorff's theorem for compact metric spaces**: every nonempty compact metric space $X$ is
a continuous image of the Cantor ternary set `cantorSet`. -/
theorem hausdorff_compactMetricSpace {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : cantorSet → X, Continuous f ∧ Function.Surjective f := by
  obtain ⟨g, hg_cont, hg_surj⟩ := exists_nat_bool_continuous_surjective_of_compact X
  exact ⟨g ∘ cantorSetHomeomorphNatToBool, hg_cont.comp cantorSetHomeomorphNatToBool.continuous,
    hg_surj.comp cantorSetHomeomorphNatToBool.surjective⟩

/-- **Hausdorff's theorem for compact subsets of metric spaces**: every nonempty compact subset
$K$ of a metric space $X$ is a continuous image of the Cantor ternary set `cantorSet`. -/
theorem hausdorff_isCompact_metricSpace {X : Type*} [MetricSpace X] {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ f : cantorSet → X, Continuous f ∧ Set.range f = K := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty ↥K := hK_ne.to_subtype
  obtain ⟨g, hg_cont, hg_surj⟩ := hausdorff_compactMetricSpace (X := ↥K)
  refine ⟨Subtype.val ∘ g, continuous_subtype_val.comp hg_cont, ?_⟩
  rw [Set.range_comp, hg_surj.range_eq, Set.image_univ, Subtype.range_coe]

end HausdorffTheorem

end Papers.arxiv_2108_13791
