module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.IsotropicDyadicTree

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Smooth-Curve Separator $\tau$-Sparsity on the 2D Isotropic Dyadic Tree

This module proves Lemma 3.1 (``) of Ben-Shaul and Dekel
(`arXiv:2105.06849v1`): for every compact smooth-boundary domain $\Omega \subseteq [0, 1]^2$, the
indicator $f = \mathbf{1}_{\Omega}$ satisfies $N_\tau(f, \mathcal{T}_I) < \infty$ for all
$1 < \tau < 2$ (and all $\tau > 1$).

## Main declarations

* `Papers.arxiv_2105_06849.boundaryIntersectingNodes`,
  `Papers.arxiv_2105_06849.activeBoundaryNodes`: level-$k$ node sets $B_k$ and $A_k$, with
  `exists_card_boundaryIntersectingNodes_even_le`, `exists_card_boundaryIntersectingNodes_le`, and
  `exists_card_activeBoundaryNodes_le`.
* `Papers.arxiv_2105_06849.waveletL2Norm_indicator_eq_zero_of_disjoint_frontier`,
  `Papers.arxiv_2105_06849.waveletL2Norm_indicator_le`,
  `Papers.arxiv_2105_06849.tauSparsity_smoothCompactDomain_lt_top_of_one_lt`,
  `Papers.arxiv_2105_06849.tauSparsity_smoothCompactDomain_lt_top`, and
  `Papers.arxiv_2105_06849.tauSparsity_closedBall_in_unitCube_lt_top`.

## Source correspondence

* `SIMODS_main.tex`, Section 3.2.1, lines 313–318: `` (Lemma 3.1).
* `SIMODS_main.tex`, Appendix A, lines 611–675: proof of ``, estimates
  `\eqref{amount_of_domains_estimate}` and `\eqref{B_k_estimate}`, and series bound for $\tau > 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Boundary-Intersection Estimates -/

private lemma cellRegion_cons_subset (T : BinaryPartitionTree 2) (b : Bool) (u : List Bool) :
    T.cellRegion (b :: u) ⊆ T.cellRegion u := by
  cases b <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
    BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left

private lemma mem_Icc_floor_grid {m : ℕ} {y z : ℝ} {i : ℕ}
    (hdist : |z - y| ≤ 1 / (2 : ℝ) ^ m)
    (hbox : (i : ℝ) / (2 : ℝ) ^ m ≤ z ∧ z ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ m) :
    (i : ℤ) ∈ Finset.Icc (⌊y * (2 : ℝ) ^ m⌋ - 2) (⌊y * (2 : ℝ) ^ m⌋ + 1) := by
  set P : ℝ := (2 : ℝ) ^ m
  have hP : 0 < P := by positivity
  have hdistP : |z * P - y * P| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos hP]
    exact (mul_le_mul_of_nonneg_right hdist hP.le).trans_eq (one_div_mul_cancel hP.ne')
  have hi_lo : (i : ℝ) ≤ z * P := (div_le_iff₀ hP).mp hbox.1
  have hi_hi : z * P ≤ (i : ℝ) + 1 := by linarith [(le_div_iff₀ hP).mp hbox.2]
  rw [Finset.mem_Icc]; refine ⟨?_, ?_⟩
  · have h : ((⌊y * P⌋ - 1 : ℤ) : ℝ) ≤ (((i : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.floor_le (y * P), (abs_le.mp hdistP).1]
    have := Int.cast_le.mp h; omega
  · have h : ((i : ℤ) : ℝ) < ((⌊y * P⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [Int.lt_floor_add_one (y * P), (abs_le.mp hdistP).2]
    have := Int.cast_lt.mp h; omega

private noncomputable def setIntersectingNodes
    (A : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Finset (List Bool) :=
  by classical exact
    (levelNodes k).filter fun u ↦ (isotropicDyadicTree.cellRegion u ∩ A).Nonempty

private lemma mem_setIntersectingNodes {A : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} {u : List Bool} :
    u ∈ setIntersectingNodes A k ↔
      u ∈ levelNodes k ∧ (isotropicDyadicTree.cellRegion u ∩ A).Nonempty := by
  classical simp [setIntersectingNodes]

/-- Finite set $B_k$ of level-$k$ nodes of `isotropicDyadicTree` intersecting `frontier Ω`. -/
noncomputable def boundaryIntersectingNodes
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Finset (List Bool) :=
  setIntersectingNodes (frontier Ω) k

@[simp] theorem mem_boundaryIntersectingNodes {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} {u : List Bool} :
    u ∈ boundaryIntersectingNodes Ω k ↔
      u ∈ levelNodes k ∧ (isotropicDyadicTree.cellRegion u ∩ frontier Ω).Nonempty :=
  mem_setIntersectingNodes

/-- Finite set $A_k$ of level-$k$ nodes of `isotropicDyadicTree` whose cell or parent cell
intersects `frontier Ω`. -/
noncomputable def activeBoundaryNodes
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Finset (List Bool) :=
  by classical exact (levelNodes k).filter fun w ↦ match w with
    | [] => (isotropicDyadicTree.cellRegion [] ∩ frontier Ω).Nonempty
    | b :: u => (isotropicDyadicTree.cellRegion (b :: u) ∩ frontier Ω).Nonempty ∨
        (isotropicDyadicTree.cellRegion u ∩ frontier Ω).Nonempty

private lemma card_dyadicCells_inter_lipschitzCurve_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {b : ℝ} {K : ℝ≥0}
    (hb : 0 < b) (hLip : LipschitzOnWith K γ (Icc (-b) b)) :
    ∃ C₀ : ℕ, ∀ m : ℕ,
      (setIntersectingNodes (γ '' Icc (-b) b) (2 * m)).card ≤ C₀ * 2 ^ m := by
  classical
  let N : ℕ := ⌈2 * b * (K : ℝ)⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  refine ⟨32 * N, fun m ↦ ?_⟩
  let M : ℕ := N * 2 ^ m
  have hM_pos : 0 < M := Nat.mul_pos hN_pos (by positivity)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let pts : ℕ → ℝ := fun r ↦ -b + (2 * b / (M : ℝ)) * (r : ℝ)
  let box : ℕ → Finset (ℤ × ℤ) := fun r ↦
    Finset.Icc (⌊γ (pts r) 0 * (2 : ℝ) ^ m⌋ - 2) (⌊γ (pts r) 0 * (2 : ℝ) ^ m⌋ + 1) ×ˢ
      Finset.Icc (⌊γ (pts r) 1 * (2 : ℝ) ^ m⌋ - 2) (⌊γ (pts r) 1 * (2 : ℝ) ^ m⌋ + 1)
  let S := setIntersectingNodes (γ '' Icc (-b) b) (2 * m)
  let idx : List Bool → ℤ × ℤ := fun u ↦ ((dyadicGridCoord u 0 : ℤ), (dyadicGridCoord u 1 : ℤ))
  have hinj : (S : Set (List Bool)).InjOn idx := fun u hu v hv huv ↦ by
    refine dyadicGridCoord_inj_of_length_eq
      ((mem_levelNodes.mp (mem_setIntersectingNodes.mp hu).1).trans
        (mem_levelNodes.mp (mem_setIntersectingNodes.mp hv).1).symm) ?_
    ext i; fin_cases i <;> dsimp
    · exact Int.ofNat.inj (Prod.mk.inj huv).1
    · exact Int.ofNat.inj (Prod.mk.inj huv).2
  have hmaps : MapsTo idx (S : Set (List Bool))
      (((Finset.range (M + 1)).biUnion box : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro u hu
    rcases mem_setIntersectingNodes.mp hu with ⟨hu_mem, x, hxu, t, ht, rfl⟩
    set α : ℝ := ((t + b) / (2 * b)) * (M : ℝ)
    have h2b : 0 < 2 * b := by linarith
    have hα0 : 0 ≤ α := mul_nonneg (div_nonneg (by linarith [ht.1]) h2b.le) hM_real.le
    have hαM : α ≤ (M : ℝ) :=
      mul_le_of_le_one_left hM_real.le ((div_le_one h2b).mpr (by linarith [ht.2]))
    let r : ℕ := ⌊α⌋.toNat
    have hr_cast : (r : ℝ) = (⌊α⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hα0)
    have hr_le_M : r ≤ M := by
      have : ⌊α⌋ ≤ (M : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
      omega
    have hstep : 0 ≤ 2 * b / (M : ℝ) := by positivity
    have hpts_mem : pts r ∈ Icc (-b) b := by
      have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_le_M
      have hmax : (2 * b / (M : ℝ)) * (M : ℝ) = 2 * b := div_mul_cancel₀ (2 * b) hM_real.ne'
      exact ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_left hrM hstep]⟩
    have htdist : |t - pts r| ≤ 2 * b / (M : ℝ) := by
      have h1 : (r : ℝ) ≤ α := hr_cast ▸ Int.floor_le α
      have h2 : α ≤ (r : ℝ) + 1 := hr_cast ▸ (Int.lt_floor_add_one α).le
      have ht_eq : t = -b + (2 * b / (M : ℝ)) * α := by
        dsimp only [α]; field_simp [h2b.ne', hM_real.ne']; ring
      rw [ht_eq, abs_le]; dsimp only [pts]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 hstep],
        by nlinarith [mul_le_mul_of_nonneg_left h2 hstep]⟩
    have hγ_norm : ‖γ t - γ (pts r)‖ ≤ 1 / (2 : ℝ) ^ m := by
      have hlip := lipschitzOnWith_iff_dist_le_mul.mp hLip t ht (pts r) hpts_mem
      rw [dist_eq_norm, Real.dist_eq] at hlip
      have h2Kb : 2 * b * (K : ℝ) ≤ (N : ℝ) := by
        have : (N : ℝ) = (⌈2 * b * (K : ℝ)⌉₊ : ℝ) + 1 := by simp [N]
        linarith [Nat.le_ceil (2 * b * (K : ℝ))]
      calc
        ‖γ t - γ (pts r)‖ ≤ (K : ℝ) * (2 * b / (M : ℝ)) :=
          hlip.trans (mul_le_mul_of_nonneg_left htdist K.2)
        _ = (2 * b * (K : ℝ) / (N : ℝ)) * (1 / (2 : ℝ) ^ m) := by simp [M]; ring
        _ ≤ 1 * (1 / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr h2Kb)
            (by positivity)
        _ = 1 / (2 : ℝ) ^ m := one_mul _
    have hcoord : ∀ c : Fin 2, (dyadicGridCoord u c : ℤ) ∈
        Finset.Icc (⌊γ (pts r) c * (2 : ℝ) ^ m⌋ - 2) (⌊γ (pts r) c * (2 : ℝ) ^ m⌋ + 1) := fun c ↦ by
      have hc_dist : |γ t c - γ (pts r) c| ≤ 1 / (2 : ℝ) ^ m := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (γ t - γ (pts r)) c).trans hγ_norm
      rcases dyadicGridCoord_even hu_mem c with ⟨hcl, hcu⟩
      have hc_box := isotropicDyadicTree_cellRegion_subset_Icc u hxu c
      rw [hcl, hcu] at hc_box; exact mem_Icc_floor_grid hc_dist hc_box
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le_M),
        Finset.mem_product.mpr ⟨hcoord 0, hcoord 1⟩⟩)
  have hbox_card : ∀ r : ℕ, (box r).card = 16 := fun r ↦ by
    dsimp only [box]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h0 : ⌊γ (pts r) 0 * (2 : ℝ) ^ m⌋ + 1 + 1 - (⌊γ (pts r) 0 * (2 : ℝ) ^ m⌋ - 2) = 4 := by
      ring
    have h1 : ⌊γ (pts r) 1 * (2 : ℝ) ^ m⌋ + 1 + 1 - (⌊γ (pts r) 1 * (2 : ℝ) ^ m⌋ - 2) = 4 := by
      ring
    rw [h0, h1]; rfl
  have hM1 : (M + 1) * 16 ≤ 32 * N * 2 ^ m :=
    (Nat.mul_le_mul_right 16 (Nat.add_le_add_left hM_pos M)).trans_eq (by dsimp only [M]; ring)
  exact ((Finset.card_le_card_of_injOn idx hmaps hinj).trans Finset.card_biUnion_le).trans
    (by simpa [hbox_card] using hM1)

private lemma exists_local_smooth_boundary_curve_chart
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2))) (C₀ : ℕ), IsOpen W ∧ x₀ ∈ W ∧
      ∀ m : ℕ, (setIntersectingNodes (frontier Ω ∩ W) (2 * m)).card ≤ C₀ * 2 ^ m := by
  classical
  have hx₀_int : x₀ ∈ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
  rcases TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior with
    ⟨hUopen, _, hcharts⟩
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hcharts x₀ hx₀_int
  obtain ⟨e, g, a, b, he0, _, ha, hb, hg_cd, _, _, _, _, _, _, hfr, _⟩ :=
    TauCeti.PDE.exists_smoothGraphChart_of_definingFunction (by decide : 2 ≤ 2)
      hUopen hV hx₀V hφ hφ0 hgrad hchart
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ e.symm (WithLp.toLp 2 (g (s • e₀), s • e₀))
  have hγ_eq : ∀ s : ℝ, γ s =
      g (s • e₀) • e.symm.linearIsometryEquiv (WithLp.toLp 2 (1, 0)) +
        s • e.symm.linearIsometryEquiv (WithLp.toLp 2 (0, e₀)) + e.symm 0 := fun s ↦ by
    have hv := e.symm.map_vadd 0 (WithLp.toLp 2 (g (s • e₀), s • e₀))
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    have hz : (WithLp.toLp 2 (g (s • e₀), s • e₀) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) =
        g (s • e₀) • WithLp.toLp 2 (1, 0) + s • WithLp.toLp 2 (0, e₀) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by ext i; simp [e₀]))
    change e.symm (WithLp.toLp 2 (g (s • e₀), s • e₀)) = _; rw [hv, hz, map_add, map_smul, map_smul]
  have hγ_cd : ContDiff ℝ ∞ γ := by
    rw [funext hγ_eq]
    exact (((hg_cd.comp (contDiff_id.smul contDiff_const)).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).add contDiff_const
  obtain ⟨s_max, _, hs_max⟩ := (isCompact_Icc (a := -b) (b := b)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) (hγ_cd.continuous_fderiv (by simp)).nnNorm.continuousOn
  have hLip : LipschitzOnWith ‖fderiv ℝ γ s_max‖₊ γ (Icc (-b) b) :=
    (convex_Icc (-b) b).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun s _ ↦ hγ_cd.differentiable (by simp) s) fun s hs ↦ hs_max hs
  obtain ⟨C₀, hC₀⟩ := card_dyadicCells_inter_lipschitzCurve_le hb hLip
  let W : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' TauCeti.normalCylinder a b
  have hx₀W : x₀ ∈ W := by
    change e x₀ ∈ TauCeti.normalCylinder a b; rw [he0]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hsub_curve : frontier Ω ∩ W ⊆ γ '' Icc (-b) b := by
    rintro x ⟨hx_fr, hx_W⟩
    have hx_fr_int : x ∈ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
    have hfst := (hfr (e x) hx_W).mp (by simpa using hx_fr_int)
    set t : ℝ := (WithLp.ofLp (e x)).2 0
    have hsnd : (WithLp.ofLp (e x)).2 = t • e₀ := by ext i; fin_cases i; simp [t, e₀]
    have habs : |t| ≤ ‖(e x).snd‖ := by
      simpa [t, Real.norm_eq_abs] using PiLp.norm_apply_le (e x).snd 0
    refine ⟨t, abs_le.mp (habs.trans (TauCeti.mem_normalCylinder.mp hx_W).2.2.le), ?_⟩
    have hex : e x = WithLp.toLp 2 (g (t • e₀), t • e₀) :=
      WithLp.ofLp_injective 2 (Prod.ext (by rw [hfst, hsnd]) hsnd)
    change e.symm (WithLp.toLp 2 (g (t • e₀), t • e₀)) = x; rw [← hex, e.symm_apply_apply]
  refine ⟨W, C₀, (TauCeti.isOpen_normalCylinder a b).preimage e.continuous, hx₀W, fun m ↦ ?_⟩
  refine (Finset.card_le_card fun u hu ↦ ?_).trans (hC₀ m)
  rw [mem_setIntersectingNodes] at hu ⊢
  exact ⟨hu.1, hu.2.mono (inter_subset_inter_right _ hsub_curve)⟩

/-- Even-level boundary-intersection estimate `# B_{2m} ≤ C * 2 ^ m` for compact smooth-boundary
domains `Ω ⊆ unitCube 2`. -/
theorem exists_card_boundaryIntersectingNodes_even_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : Ω ⊆ unitCube 2) (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ((boundaryIntersectingNodes Ω (2 * m)).card : ℝ) ≤ C * (2 : ℝ) ^ m := by
  classical
  have hfr_compact : IsCompact (frontier Ω) :=
    isCompact_unitCube_two.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hsub isClosed_unitCube_two))
  let chartW : frontier Ω → Set (EuclideanSpace ℝ (Fin 2)) := fun p ↦
    (exists_local_smooth_boundary_curve_chart hΩ p.2).choose
  let chartC : frontier Ω → ℕ := fun p ↦
    (exists_local_smooth_boundary_curve_chart hΩ p.2).choose_spec.choose
  have hspec : ∀ p : frontier Ω, IsOpen (chartW p) ∧ (p : EuclideanSpace ℝ (Fin 2)) ∈ chartW p ∧
      ∀ m : ℕ, (setIntersectingNodes (frontier Ω ∩ chartW p) (2 * m)).card ≤ chartC p * 2 ^ m :=
    fun p ↦ (exists_local_smooth_boundary_curve_chart hΩ p.2).choose_spec.choose_spec
  obtain ⟨S, hS_cover⟩ := hfr_compact.elim_finite_subcover chartW (fun p ↦ (hspec p).1)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (hspec ⟨x, hx⟩).2.1⟩
  refine ⟨(∑ p ∈ S, chartC p : ℕ), Nat.cast_nonneg _, fun m ↦ ?_⟩
  have hsub_fin : boundaryIntersectingNodes Ω (2 * m) ⊆
      S.biUnion fun p ↦ setIntersectingNodes (frontier Ω ∩ chartW p) (2 * m) := fun u hu ↦ by
    rcases mem_boundaryIntersectingNodes.mp hu with ⟨hu_lvl, x, hxu, hx_fr⟩
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp (hS_cover hx_fr)
    exact Finset.mem_biUnion.mpr ⟨p, hpS, mem_setIntersectingNodes.mpr ⟨hu_lvl, x, hxu, hx_fr, hxp⟩⟩
  have hnat : (boundaryIntersectingNodes Ω (2 * m)).card ≤ (∑ p ∈ S, chartC p) * 2 ^ m :=
    (((Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun p _ ↦ (hspec p).2.2 m)).trans_eq (Finset.sum_mul _ _ _).symm
  exact_mod_cast hnat

private lemma card_subset_children_le {A B : Finset (List Bool)}
    (h : A ⊆ B.biUnion fun u ↦ {false :: u, true :: u}) : A.card ≤ 2 * B.card :=
  ((Finset.card_le_card h).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum fun _ _ ↦ Finset.card_insert_le _ _).trans_eq (by simp [mul_comm]))

/-- All-level boundary-intersection estimate `# B_k ≤ C * 2 ^ ((k + 1) / 2)` for compact
smooth-boundary domains `Ω ⊆ unitCube 2`. -/
theorem exists_card_boundaryIntersectingNodes_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : Ω ⊆ unitCube 2) (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ((boundaryIntersectingNodes Ω k).card : ℝ) ≤ C * (2 : ℝ) ^ ((k + 1) / 2) := by
  obtain ⟨C, hC_nn, hC_even⟩ := exists_card_boundaryIntersectingNodes_even_le hsub hΩ
  refine ⟨C, hC_nn, fun k ↦ ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega]; exact hC_even m
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ]
    have hsucc : (boundaryIntersectingNodes Ω (2 * m + 1)).card ≤
        2 * (boundaryIntersectingNodes Ω (2 * m)).card := card_subset_children_le fun w hw ↦ by
      rw [mem_boundaryIntersectingNodes, levelNodes_succ, Finset.mem_biUnion] at hw
      rcases hw with ⟨⟨u, hu_lvl, hw_c⟩, x, hxw, hx_fr⟩
      refine Finset.mem_biUnion.mpr ⟨u, mem_boundaryIntersectingNodes.mpr ⟨hu_lvl, ?_⟩, hw_c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c
      rcases hw_c with rfl | rfl <;>
        exact ⟨x, cellRegion_cons_subset isotropicDyadicTree _ u hxw, hx_fr⟩
    have hreal : ((boundaryIntersectingNodes Ω (2 * m + 1)).card : ℝ) ≤
        2 * ((boundaryIntersectingNodes Ω (2 * m)).card : ℝ) := by exact_mod_cast hsucc
    linarith [hC_even m]

/-- Active wavelet node estimate `# A_k ≤ C * 2 ^ ((k + 1) / 2)` for all positive levels `k ≥ 1`
on a compact smooth-boundary domain `Ω ⊆ unitCube 2`. -/
theorem exists_card_activeBoundaryNodes_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : Ω ⊆ unitCube 2) (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ,
      ((activeBoundaryNodes Ω (d + 1)).card : ℝ) ≤ C * (2 : ℝ) ^ ((d + 2) / 2) := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_card_boundaryIntersectingNodes_le hsub hΩ
  refine ⟨2 * C₀, by positivity, fun d ↦ ?_⟩
  have hcard_nat : (activeBoundaryNodes Ω (d + 1)).card ≤
      2 * (boundaryIntersectingNodes Ω d).card := card_subset_children_le fun w hw ↦ by
    simp only [activeBoundaryNodes, Finset.mem_filter] at hw
    rcases hw with ⟨hw_lvl, hw_cond⟩
    rw [levelNodes_succ, Finset.mem_biUnion] at hw_lvl
    rcases hw_lvl with ⟨u, hu_lvl, hw_c⟩
    refine Finset.mem_biUnion.mpr ⟨u, mem_boundaryIntersectingNodes.mpr ⟨hu_lvl, ?_⟩, hw_c⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c
    rcases hw_c with rfl | rfl <;> exact hw_cond.elim
      (fun ⟨x, hxw, hx⟩ ↦ ⟨x, cellRegion_cons_subset isotropicDyadicTree _ u hxw, hx⟩) id
  have hcard_real : ((activeBoundaryNodes Ω (d + 1)).card : ℝ) ≤
      2 * ((boundaryIntersectingNodes Ω d).card : ℝ) := by exact_mod_cast hcard_nat
  have hpow : (2 : ℝ) ^ ((d + 1) / 2) ≤ (2 : ℝ) ^ ((d + 2) / 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [hC₀ d]

/-! ### 2. Indicator Wavelet Estimates and Smooth-Separator $\tau$-Sparsity Bound -/

private lemma volume_isotropicDyadicTree_ne_zero (u : List Bool) :
    volume (isotropicDyadicTree.cellRegion u) ≠ 0 := by
  rw [volume_isotropicDyadicTree_cellRegion]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma volume_isotropicDyadicTree_ne_top (u : List Bool) :
    volume (isotropicDyadicTree.cellRegion u) ≠ ⊤ := by
  rw [volume_isotropicDyadicTree_cellRegion]; exact ENNReal.ofReal_ne_top

private lemma cellMean_eq_of_eqOn {f : EuclideanSpace ℝ (Fin 2) → ℝ} {v : List Bool} {c : ℝ}
    (h : ∀ x ∈ isotropicDyadicTree.cellRegion v, f x = c) :
    cellMean f (isotropicDyadicTree.cellRegion v) = c := by
  rw [cellMean_def, setAverage_congr_fun (measurableSet_isotropicDyadicTree_cellRegion v)
    (Eventually.of_forall h), setAverage_const (volume_isotropicDyadicTree_ne_zero v)
    (volume_isotropicDyadicTree_ne_top v)]

/-- For any subset `Ω ⊆ ℝ^2`, the cell average of `1_Ω` over any cell of `isotropicDyadicTree`
lies in `[0, 1]`. -/
theorem cellMean_indicator_mem_Icc (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : List Bool) :
    cellMean (Ω.indicator fun _ ↦ (1 : ℝ)) (isotropicDyadicTree.cellRegion u) ∈ Icc (0 : ℝ) 1 := by
  set S := isotropicDyadicTree.cellRegion u
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := Ω.indicator fun _ ↦ 1
  rw [cellMean_def, setAverage_eq, smul_eq_mul]
  have hvol_pos : 0 < volume.real S := by
    rw [volume_real_isotropicDyadicTree_cellRegion]; positivity
  have hint_nn : 0 ≤ ∫ x in S, f x :=
    integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hint_le : ∫ x in S, f x ≤ volume.real S := by
    by_cases hf_int : IntegrableOn f S volume
    · exact (setIntegral_mono hf_int
        (integrableOn_const (hs := volume_isotropicDyadicTree_ne_top u))
        fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans_eq (by simp)
    · rw [integral_undef hf_int]; exact hvol_pos.le
  exact ⟨mul_nonneg (inv_nonneg.mpr hvol_pos.le) hint_nn,
    (inv_mul_le_iff₀ hvol_pos).mpr (by linarith)⟩

/-- If `isotropicDyadicTree.cellRegion u` is disjoint from `frontier Ω`, then `1_Ω` is constant on
`cellRegion u` and its child `cellRegion (b :: u)`, so `waveletL2Norm` at `b :: u` vanishes. -/
theorem waveletL2Norm_indicator_eq_zero_of_disjoint_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {b : Bool} {u : List Bool}
    (hdisj : Disjoint (isotropicDyadicTree.cellRegion u) (frontier Ω)) :
    waveletL2Norm (Ω.indicator fun _ ↦ (1 : ℝ)) isotropicDyadicTree (b :: u) = 0 := by
  set S := isotropicDyadicTree.cellRegion u
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := Ω.indicator fun _ ↦ 1
  have hconn : IsConnected S := isConnected_isotropicDyadicTree_cellRegion u
  have hS_sub : S ⊆ interior Ω ∪ (closure Ω)ᶜ := fun x hxS ↦
    em (x ∈ interior Ω) |>.imp_right fun hx_int hx_cl ↦ disjoint_left.mp hdisj hxS ⟨hx_cl, hx_int⟩
  have hdisj_open : Disjoint (interior Ω) (closure Ω)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  obtain ⟨x₀, hx₀S⟩ := hconn.nonempty
  have hsub_c := cellRegion_cons_subset isotropicDyadicTree b u
  have hmean_eq : cellMean f (isotropicDyadicTree.cellRegion (b :: u)) = cellMean f S := by
    rcases hS_sub hx₀S with hx₀_int | hx₀_ext
    · have hS_in : S ⊆ Ω := (hconn.isPreconnected.subset_left_of_subset_union isOpen_interior
        isClosed_closure.isOpen_compl hdisj_open hS_sub ⟨x₀, hx₀S, hx₀_int⟩).trans interior_subset
      rw [cellMean_eq_of_eqOn fun x hx ↦ indicator_of_mem (hS_in (hsub_c hx)) _,
        cellMean_eq_of_eqOn fun x hx ↦ indicator_of_mem (hS_in hx) _]
    · have hS_out : S ⊆ (closure Ω)ᶜ := hconn.isPreconnected.subset_left_of_subset_union
        isClosed_closure.isOpen_compl isOpen_interior hdisj_open.symm
        (by simpa [union_comm] using hS_sub) ⟨x₀, hx₀S, hx₀_ext⟩
      rw [cellMean_eq_of_eqOn fun x hx ↦
          indicator_of_notMem (fun hxΩ ↦ hS_out (hsub_c hx) (subset_closure hxΩ)) _,
        cellMean_eq_of_eqOn fun x hx ↦
          indicator_of_notMem (fun hxΩ ↦ hS_out hx (subset_closure hxΩ)) _]
  rw [waveletL2Norm_cons, hmean_eq, sub_self, norm_zero, zero_mul]

/-- Uniform dyadic decay bound `‖ψ_{b :: u}‖_2 ≤ √((1 / 2) ^ (b :: u).length)` for `1_Ω`. -/
theorem waveletL2Norm_indicator_le (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (b : Bool) (u : List Bool) :
    waveletL2Norm (Ω.indicator fun _ ↦ (1 : ℝ)) isotropicDyadicTree (b :: u) ≤
      Real.sqrt ((1 / 2 : ℝ) ^ (b :: u).length) := by
  rw [waveletL2Norm_cons, volume_real_isotropicDyadicTree_cellRegion]
  have hc := cellMean_indicator_mem_Icc Ω (b :: u)
  have hp := cellMean_indicator_mem_Icc Ω u
  have hdiff : ‖cellMean (Ω.indicator fun _ ↦ (1 : ℝ)) (isotropicDyadicTree.cellRegion (b :: u)) -
      cellMean (Ω.indicator fun _ ↦ (1 : ℝ)) (isotropicDyadicTree.cellRegion u)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith [hc.2, hp.1], by linarith [hp.2, hc.1]⟩
  exact (mul_le_mul_of_nonneg_right hdiff (Real.sqrt_nonneg _)).trans (one_mul _).le

private lemma waveletL2Norm_nonneg (f : EuclideanSpace ℝ (Fin 2) → ℝ) (w : List Bool) :
    0 ≤ waveletL2Norm f isotropicDyadicTree w := by
  cases w with
  | nil => simp
  | cons b u => rw [waveletL2Norm_cons]; exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

private def nonRootNodesEquivSigma :
    {u : List Bool // u ≠ []} ≃ Σ d : ℕ, {u : List Bool // u ∈ levelNodes (d + 1)} where
  toFun u := ⟨u.1.length - 1,
    ⟨u.1, mem_levelNodes.mpr (Nat.sub_add_cancel (List.length_pos_iff.mpr u.2)).symm⟩⟩
  invFun p := ⟨p.2.1, by intro h; have := mem_levelNodes.mp p.2.2; simp [h] at this⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨d, ⟨u, hu⟩⟩; dsimp only
    have hlen : u.length = d + 1 := mem_levelNodes.mp hu
    have hd : u.length - 1 = d := by omega
    refine Sigma.ext hd ?_; subst hd; exact heq_of_eq (Subtype.ext rfl)

/-- For every compact smooth-boundary domain `Ω ⊆ unitCube 2` and every exponent `τ > 1`, the
indicator function `1_Ω` has finite tree $\tau$-sparsity on `isotropicDyadicTree`. -/
theorem tauSparsity_smoothCompactDomain_lt_top_of_one_lt
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : Ω ⊆ unitCube 2) (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {τ : ℝ} (hτ : 1 < τ) :
    treeTauSparsity (Ω.indicator fun _ ↦ (1 : ℝ)) isotropicDyadicTree τ < ⊤ := by
  classical
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := Ω.indicator fun _ ↦ 1
  have hτ_pos : 0 < τ := by linarith
  rw [treeTauSparsity_def, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hτ_pos)]
  obtain ⟨C, hC_nn, hA⟩ := exists_card_activeBoundaryNodes_le hsub hΩ
  let term : List Bool → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (waveletL2Norm f isotropicDyadicTree w) ^ τ
  have htsum_eq : (∑' u : {u : List Bool // u ≠ []}, term u.1) =
      ∑' d : ℕ, ∑ w ∈ levelNodes (d + 1), term w :=
    (nonRootNodesEquivSigma.tsum_eq fun p ↦ term p.2.1).trans <|
      (tsum_sigma' _).trans (tsum_congr fun _ ↦ by rw [tsum_fintype, Finset.sum_coe_sort])
  rw [htsum_eq]
  set r : ℝ := (2 : ℝ) ^ ((1 - τ) / 2)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let bound : ℕ → ℝ := fun d ↦ C * (2 : ℝ) ^ (1 / 2 : ℝ) * r ^ (d + 1)
  have hbound_sum : Summable bound := by
    have hgeom : Summable fun d : ℕ ↦ r ^ (d + 1) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hr_nn hr_lt).mul_left r
    exact hgeom.mul_left (C * (2 : ℝ) ^ (1 / 2 : ℝ))
  have hlevel_le : ∀ d : ℕ,
      (∑ w ∈ levelNodes (d + 1), term w) ≤ ENNReal.ofReal (bound d) := fun d ↦ by
    set k : ℕ := d + 1
    have hsum_active : ∑ w ∈ levelNodes k, term w = ∑ w ∈ activeBoundaryNodes Ω k, term w := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_).symm
      cases w with
      | nil => simp [k] at hw
      | cons b u =>
        have hdisj : Disjoint (isotropicDyadicTree.cellRegion u) (frontier Ω) :=
          Set.disjoint_iff_inter_eq_empty.mpr <| Set.not_nonempty_iff_eq_empty.mp fun hne ↦
            hnot (Finset.mem_filter.mpr ⟨hw, Or.inr hne⟩)
        dsimp only [term]
        rw [waveletL2Norm_indicator_eq_zero_of_disjoint_frontier hdisj, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hτ_pos]
    have hamp : (Real.sqrt ((1 / 2 : ℝ) ^ k)) ^ τ = (2 : ℝ) ^ (-τ * (k : ℝ) / 2) := by
      rw [show (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)],
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hterm_le : ∀ w ∈ activeBoundaryNodes Ω k,
        term w ≤ ENNReal.ofReal ((2 : ℝ) ^ (-τ * (k : ℝ) / 2)) := fun w hw ↦ by
      have hw_lvl : w ∈ levelNodes k := Finset.mem_of_mem_filter w hw
      cases w with
      | nil => simp [k] at hw_lvl
      | cons b u =>
        dsimp only [term]
        rw [ENNReal.ofReal_rpow_of_nonneg (waveletL2Norm_nonneg f (b :: u)) hτ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_; rw [← hamp, ← mem_levelNodes.mp hw_lvl]
        exact Real.rpow_le_rpow (waveletL2Norm_nonneg f (b :: u))
          (waveletL2Norm_indicator_le Ω b u) hτ_pos.le
    rw [hsum_active]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : (((d + 2) / 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) / 2 := by
      have hreal : (2 : ℝ) * (((d + 2) / 2 : ℕ) : ℝ) ≤ (d : ℝ) + 2 := by
        exact_mod_cast Nat.mul_div_le (d + 2) 2
      have hk : (k : ℝ) = (d : ℝ) + 1 := by simp [k]
      linarith
    have hpow_le : (2 : ℝ) ^ ((d + 2) / 2) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hprod_eq : (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (-τ * (k : ℝ) / 2) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * r ^ k := by
      have hexp : ((k : ℝ) + 1) / 2 + -τ * (k : ℝ) / 2 =
          (1 / 2 : ℝ) + ((1 - τ) / 2) * (k : ℝ) := by ring
      rw [← Real.rpow_add (by positivity), hexp, Real.rpow_add (by positivity),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc
      ((activeBoundaryNodes Ω k).card : ℝ) * (2 : ℝ) ^ (-τ * (k : ℝ) / 2)
        ≤ (C * (2 : ℝ) ^ (((k : ℝ) + 1) / 2)) * (2 : ℝ) ^ (-τ * (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right ((hA d).trans (mul_le_mul_of_nonneg_left hpow_le hC_nn))
            (by positivity)
      _ = bound d := by dsimp only [bound]; rw [mul_assoc, hprod_eq, ← mul_assoc]
  exact ((tsum_le_tsum hlevel_le).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hbound_sum).symm).trans_lt
    ENNReal.ofReal_lt_top

/-- For every compact smooth-boundary domain `Ω ⊆ unitCube 2` and every `τ ∈ (1, 2)`, the
indicator function `1_Ω` has finite tree $\tau$-sparsity on `isotropicDyadicTree`. -/
theorem tauSparsity_smoothCompactDomain_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Ω ⊆ unitCube 2)
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) {τ : ℝ} (hτ : τ ∈ Ioo (1 : ℝ) 2) :
    treeTauSparsity (Ω.indicator fun _ ↦ (1 : ℝ)) isotropicDyadicTree τ < ⊤ :=
  tauSparsity_smoothCompactDomain_lt_top_of_one_lt hsub hΩ hτ.1

/-- Non-vacuity witness: the closed Euclidean disk of radius `1 / 4` centered at `(1 / 2, 1 / 2)`
is a nonempty compact smooth-boundary domain strictly contained in `unitCube 2` whose indicator has
finite $\tau$-sparsity on `isotropicDyadicTree` for every `τ ∈ (1, 2)`. -/
theorem tauSparsity_closedBall_in_unitCube_lt_top {τ : ℝ} (hτ : τ ∈ Ioo (1 : ℝ) 2) :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    Metric.closedBall c (1 / 4) ⊆ unitCube 2 ∧
      TauCeti.PDE.IsCompactSmoothDomain (Metric.closedBall c (1 / 4)) ∧
      treeTauSparsity ((Metric.closedBall c (1 / 4)).indicator fun _ ↦ (1 : ℝ))
        isotropicDyadicTree τ < ⊤ := by
  intro c
  have hsub : Metric.closedBall c (1 / 4) ⊆ unitCube 2 := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_unitCube]; intro i
    have hi : |x i - 1 / 2| ≤ 1 / 4 := by
      simpa [c, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) i).trans hx
    exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
  have hsm : TauCeti.PDE.IsCompactSmoothDomain (Metric.closedBall c (1 / 4)) :=
    TauCeti.PDE.isCompactSmoothDomain_closedBall c (by norm_num)
  exact ⟨hsub, hsm, tauSparsity_smoothCompactDomain_lt_top hsub hsm hτ⟩

end Papers.arxiv_2105_06849
