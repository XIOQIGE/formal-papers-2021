module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.ImmersionOpenness
public import Papers.arxiv_2108_05024.AutoContraction
public import Papers.arxiv_2108_05024.PeriodicImmersion
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Step 2 Machinery for Generic Immersivity of Linear Generalized Synchronizations

This file provides the local perturbation, openness, and submersion-Sard machinery used in Step 2
of Theorem 3.1 (`Theorem immersion`, `RC21.tex:444-575`) of Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`) under standard Lean
axioms:

1. **Uniform `C^1`-bounded coordinate bump families and orbit disjointness**:
   - `exists_uniform_c1_coord_bumps`: localized `C^2` coordinate bumps along backward orbits
     `\phi^{-\tau}` with a uniform `finiteAtlasSeminorm c K 1` bound independent of bump radius.
   - `exists_uniform_orbit_disjoint_radius`: uniform separation radius on a compact chart subset
     disjoint from `periodicPoints \phi`.
2. **Weak-Whitney openness on compact subsets**:
   - `isOpen_setOf_chart_linearIndependent_on_compact`: openness of chart partial linear
     independence on a compact subset of a chart target.
   - `exists_uniform_li_and_norm_bounds_open`: uniform lower linear-independence constant and
     upper basis-derivative bound on a weak-Whitney neighborhood.
3. **Single-ball submersion + Sard rank increment**:
   - `exists_single_ball_rank_increment`: increases the number of linearly independent chart
     directional derivatives from `k` to `k + 1` (`k < q`, `2q \le N`) on a compact subball via
     the regular-value manifold theorem and low-dimensional Sard theorem.

## Main declarations

* `exists_uniform_c1_coord_bumps`
* `exists_uniform_orbit_disjoint_radius`
* `isOpen_setOf_chart_linearIndependent_on_compact`
* `exists_uniform_li_and_norm_bounds_open`
* `exists_single_ball_rank_increment`

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 3 (`RC21.tex:444-568`, Step 2 of `linear GS is an immersion`):
    `exists_uniform_c1_coord_bumps`, `exists_uniform_orbit_disjoint_radius`,
    `exists_single_ball_rank_increment`.
-/

public section

namespace Papers.arxiv_2108_05024

open Filter Function Manifold Metric Set Topology
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

/-! ### 1. Uniform `C^1` Coordinate Bump Families and Orbit Disjointness -/

section BumpAndOrbitHelpers

private theorem continuous_affine_finset_sum_weakWhitney_imm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {ι : Type*} [Fintype ι]
    (ω₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (ψ : ι → C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) :
    Continuous (fun α : ι → ℝ ↦ ω₀ + ∑ i : ι, α i • ψ i) := by
  classical
  let J := ContMDiffMap.compactChartJet (I := I) (M := M) (F := ℝ) (n := (2 : WithTop ℕ∞))
  refine ContMDiffMap.isInducing_compactChartJet.continuous_iff.mpr ?_
  have heq : (J ∘ fun α : ι → ℝ ↦ ω₀ + ∑ i : ι, α i • ψ i) =
      fun α : ι → ℝ ↦ J ω₀ + ∑ i : ι, α i • J (ψ i) := by
    funext α
    exact (J.map_add _ _).trans (congrArg (J ω₀ + ·)
      ((map_sum J _ _).trans (Finset.sum_congr rfl fun i _ ↦ J.map_smul (α i) (ψ i))))
  rw [heq]
  have hsum : ∀ s : Finset ι, Continuous (fun α : ι → ℝ ↦ ∑ i ∈ s, α i • J (ψ i)) :=
    fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).smul continuous_const).add ih
  exact continuous_const.add (hsum Finset.univ)

private theorem contMDiff_iterate_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (φ : M ≃ₘ^r⟮I, I⟯ M) (k : ℕ) :
    ContMDiff I I r (φ^[k]) := by
  induction k with
  | zero => exact contMDiff_id
  | succ l ihl =>
    rw [Function.iterate_succ']
    exact φ.contMDiff.comp ihl

private theorem iterate_symm_comp_iterate_eq_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (φ : M ≃ₘ^r⟮I, I⟯ M) (k : ℕ) (x : M) :
    (φ.symm^[k]) ((φ^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', φ.symm_apply_apply]
    exact ih x

private theorem iterate_comp_iterate_symm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (φ : M ≃ₘ^r⟮I, I⟯ M) (k : ℕ) (x : M) :
    (φ^[k]) ((φ.symm^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', φ.apply_symm_apply]
    exact ih x

/-- Uniform `C^1`-bounded family of localized `C^2` coordinate bump functions pushed forward along
`\phi^{-\tau}` (`\tau < N`). The finite-atlas `C^1` seminorm bound `\kappa` is independent of the
center `u_c`, radius `r \in (0, r_0]`, time shift `\tau`, and coordinate index `s`. -/
theorem exists_uniform_c1_coord_bumps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    {N_cov : ℕ} (c : Fin N_cov → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    {N : ℕ} (m₀ : M) {K_big : Set E} (hK_big_comp : IsCompact K_big)
    (hK_big_sub : K_big ⊆ (extChartAt I m₀).target) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    ∃ κ > 0, ∀ (u_c : E) (r : ℝ), 0 < r → r ≤ r₀ → closedBall u_c r ⊆ K_big →
      ∀ (τ : Fin N) (s : Fin (Module.finrank ℝ E)),
      ∃ ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
        tsupport (ψ : M → ℝ) ⊆ (φ.symm^[τ.1]) '' ((extChartAt I m₀).symm '' ball u_c r) ∧
        (∀ y ∈ ball u_c (r / 2),
          fderiv ℝ (((ψ : M → ℝ) ∘ (φ.symm^[τ.1])) ∘ (extChartAt I m₀).symm) y =
            (b.coord s).toContinuousLinearMap) ∧
        ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ψ ≤ κ := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  set φ_c := extChartAt I m₀
  let χ₀ : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hχ₀_cd : ContDiff ℝ (2 : WithTop ℕ∞) χ₀ := by
    simpa using (χ₀.contDiff (n := (2 : ℕ∞)))
  obtain ⟨B₁_raw, hB₁_raw⟩ := (isCompact_closedBall (0 : E) χ₀.rOut).exists_bound_of_continuousOn
    (hχ₀_cd.continuous_fderiv (by norm_num)).continuousOn
  let B₁ : ℝ := max B₁_raw 0 + 1
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₁_all : ∀ z : E, ‖fderiv ℝ χ₀ z‖ ≤ B₁ := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E) χ₀.rOut
    · exact (hB₁_raw z hz).trans ((le_max_left _ _).trans (by dsimp [B₁]; linarith))
    · have hev : (χ₀ : E → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds
          (by rwa [χ₀.tsupport_eq])] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact hB₁_pos.le
  let M_b : ℝ := 1 + ∑ s : Fin (Module.finrank ℝ E), ‖(b.coord s).toContinuousLinearMap‖
  have hMb_pos : 0 < M_b := by
    have : 0 ≤ ∑ s : Fin (Module.finrank ℝ E), ‖(b.coord s).toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [M_b]; linarith
  have hMb_le : ∀ s : Fin (Module.finrank ℝ E), ‖(b.coord s).toContinuousLinearMap‖ ≤ M_b :=
    fun s ↦ by
      have h1 : ‖(b.coord s).toContinuousLinearMap‖ ≤
          ∑ s' : Fin (Module.finrank ℝ E), ‖(b.coord s').toContinuousLinearMap‖ :=
        Finset.single_le_sum (f := fun s' ↦ ‖(b.coord s').toContinuousLinearMap‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s)
      dsimp [M_b]; linarith
  let S_big : Set M := φ_c.symm '' K_big
  have hS_big_comp : IsCompact S_big :=
    hK_big_comp.image_of_continuousOn ((continuousOn_extChartAt_symm m₀).mono hK_big_sub)
  have hS_big_closed : IsClosed S_big := hS_big_comp.isClosed
  have htrans_bd : ∀ (i : Fin N_cov) (τ : Fin N), ∃ M_T > 0,
      ∀ z ∈ K i, (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∈ S_big →
        ‖fderiv ℝ (φ_c ∘ (φ^[τ.1]) ∘ (extChartAt I (c i)).symm) z.1‖ ≤ M_T := by
    intro i τ
    have hcont_map : Continuous (fun z : (extChartAt I (c i)).target ↦
        (φ^[τ.1]) ((extChartAt I (c i)).symm z.1)) :=
      (contMDiff_iterate_diffeomorph φ τ.1).continuous.comp
        ((continuousOn_extChartAt_symm (c i)).comp_continuous continuous_subtype_val (fun z ↦ z.2))
    let L_sub : Set (extChartAt I (c i)).target :=
      (K i : Set (extChartAt I (c i)).target) ∩
        (fun z : (extChartAt I (c i)).target ↦
          (φ^[τ.1]) ((extChartAt I (c i)).symm z.1)) ⁻¹' S_big
    have hL_comp : IsCompact (Subtype.val '' L_sub) :=
      ((K i).isCompact.inter_right (hS_big_closed.preimage hcont_map)).image continuous_subtype_val
    have hT_cont : ContinuousOn
        (fun w : E ↦ fderiv ℝ (φ_c ∘ (φ^[τ.1]) ∘ (extChartAt I (c i)).symm) w)
        (Subtype.val '' L_sub) := by
      rintro _ ⟨z, hzL, rfl⟩
      have hsrc : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∈ φ_c.source := by
        obtain ⟨y, hyK, hy_eq⟩ := hzL.2
        dsimp only at hy_eq
        rw [← hy_eq]
        exact φ_c.map_target (hK_big_sub hyK)
      have h1 : ContMDiffAt I 𝓘(ℝ, E) (2 : WithTop ℕ∞) (φ_c ∘ (φ^[τ.1]))
          ((extChartAt I (c i)).symm z.1) :=
        (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsrc)).comp _
          (contMDiff_iterate_diffeomorph φ τ.1).contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, E) I (2 : WithTop ℕ∞) (extChartAt I (c i)).symm z.1 :=
        (contMDiffOn_extChartAt_symm (c i)).contMDiffAt
          ((isOpen_extChartAt_target (c i)).mem_nhds z.2)
      exact ((h1.comp z.1 h2).contDiffAt.continuousAt_fderiv (by norm_num)).continuousWithinAt
    obtain ⟨M_raw, hM_raw⟩ := hL_comp.exists_bound_of_continuousOn hT_cont
    refine ⟨max M_raw 0 + 1, by positivity, fun z hzK hzS ↦ ?_⟩
    exact (hM_raw z.1 ⟨z, ⟨hzK, hzS⟩, rfl⟩).trans ((le_max_left _ _).trans (by linarith))
  choose M_T hMT_pos hMT_bd using htrans_bd
  let M_trans : ℝ := 1 + ∑ i : Fin N_cov, ∑ τ : Fin N, M_T i τ
  have hMtrans_pos : 0 < M_trans := by
    have : 0 ≤ ∑ i : Fin N_cov, ∑ τ : Fin N, M_T i τ :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun τ _ ↦ (hMT_pos i τ).le
    dsimp [M_trans]; linarith
  have hMtrans_ge : ∀ (i : Fin N_cov) (τ : Fin N), M_T i τ ≤ M_trans := fun i τ ↦ by
    have h1 : M_T i τ ≤ ∑ τ' : Fin N, M_T i τ' :=
      Finset.single_le_sum (fun τ' _ ↦ (hMT_pos i τ').le) (Finset.mem_univ τ)
    have h2 : ∑ τ' : Fin N, M_T i τ' ≤ ∑ i' : Fin N_cov, ∑ τ' : Fin N, M_T i' τ' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun τ' _ ↦ (hMT_pos i' τ').le)
        (Finset.mem_univ i)
    dsimp [M_trans]; linarith
  let κ : ℝ := max (M_b * r₀) ((B₁ + 1) * M_b * M_trans) + 1
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, fun u_c r hr_pos hr_le hcb_sub τ s ↦ ?_⟩
  let ℓ : E →L[ℝ] ℝ := (b.coord s).toContinuousLinearMap
  have hℓ_le : ‖ℓ‖ ≤ M_b := hMb_le s
  let f_χ : E → ℝ := fun z ↦ χ₀ (r⁻¹ • (z - u_c))
  let f_ℓ : E → ℝ := fun z ↦ ℓ (z - u_c)
  let w : E → ℝ := fun z ↦ f_χ z * f_ℓ z
  have hfχ_cd : ContDiff ℝ (2 : WithTop ℕ∞) f_χ :=
    hχ₀_cd.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hfℓ_cd : ContDiff ℝ (2 : WithTop ℕ∞) f_ℓ :=
    ℓ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hw_cd : ContDiff ℝ (2 : WithTop ℕ∞) w := hfχ_cd.mul hfℓ_cd
  have hw_tsupp_cb : tsupport w ⊆ closedBall u_c (3 / 4 * r) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    have hχ_ne : χ₀ (r⁻¹ • (z - u_c)) ≠ 0 := fun h0 ↦ hz (by simp [w, f_χ, h0])
    have hmem : r⁻¹ • (z - u_c) ∈ closedBall (0 : E) χ₀.rOut := by
      rw [← χ₀.tsupport_eq]; exact subset_tsupport _ hχ_ne
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      at hmem
    rw [mem_closedBall, dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_left hmem hr_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
    dsimp [χ₀] at hmul
    linarith
  have hcb34_sub_ball : closedBall u_c (3 / 4 * r) ⊆ ball u_c r := fun z hz ↦ by
    rw [mem_closedBall] at hz; rw [mem_ball]; linarith
  have hw_tsupp_tgt : tsupport w ⊆ φ_c.target :=
    hw_tsupp_cb.trans (hcb34_sub_ball.trans (ball_subset_closedBall.trans
      (hcb_sub.trans hK_big_sub)))
  have hw_comp : HasCompactSupport w :=
    (isCompact_closedBall u_c (3 / 4 * r)).of_isClosed_subset (isClosed_tsupport w) hw_tsupp_cb
  obtain ⟨g_fun, hg_cm, _, hg_tsupp, hg_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := (2 : WithTop ℕ∞))
      (c := m₀) hw_cd hw_comp hw_tsupp_tgt
  let ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨g_fun ∘ (φ^[τ.1]), hg_cm.comp (contMDiff_iterate_diffeomorph φ τ.1)⟩
  have hψ_tsupp : tsupport (ψ : M → ℝ) ⊆ (φ.symm^[τ.1]) '' (φ_c.symm '' ball u_c r) := by
    let S_cl : Set M := (φ.symm^[τ.1]) '' (φ_c.symm '' closedBall u_c (3 / 4 * r))
    have hScl_closed : IsClosed S_cl :=
      (((isCompact_closedBall u_c (3 / 4 * r)).image_of_continuousOn
        ((continuousOn_extChartAt_symm m₀).mono
          (hcb34_sub_ball.trans (ball_subset_closedBall.trans
            (hcb_sub.trans hK_big_sub))))).image
        (contMDiff_iterate_diffeomorph φ.symm τ.1).continuous).isClosed
    have hsupp_sub : Function.support (ψ : M → ℝ) ⊆ S_cl := fun x hx ↦ by
      have hgx : (φ^[τ.1]) x ∈ tsupport g_fun := subset_tsupport _ hx
      obtain ⟨y, hy, hy_eq⟩ := hg_tsupp hgx
      refine ⟨φ_c.symm y, ⟨y, hw_tsupp_cb hy, rfl⟩, ?_⟩
      rw [hy_eq, iterate_symm_comp_iterate_eq_id]
    exact (closure_minimal hsupp_sub hScl_closed).trans
      (Set.image_mono (Set.image_mono hcb34_sub_ball))
  have hψ_deriv : ∀ y ∈ ball u_c (r / 2),
      fderiv ℝ (((ψ : M → ℝ) ∘ (φ.symm^[τ.1])) ∘ φ_c.symm) y = ℓ := by
    intro y hy
    have hev : (((ψ : M → ℝ) ∘ (φ.symm^[τ.1])) ∘ φ_c.symm) =ᶠ[𝓝 y] f_ℓ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have hz_tgt : z ∈ φ_c.target :=
        hK_big_sub (hcb_sub (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)))
      change g_fun ((φ^[τ.1]) ((φ.symm^[τ.1]) (φ_c.symm z))) = ℓ (z - u_c)
      rw [iterate_comp_iterate_symm_apply, hg_eq z hz_tgt]
      dsimp only [w, f_χ, f_ℓ]
      have hmem_in : r⁻¹ • (z - u_c) ∈ closedBall (0 : E) χ₀.rIn := by
        rw [mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        rw [mem_ball, dist_eq_norm] at hz
        have h1 : r⁻¹ * ‖z - u_c‖ ≤ r⁻¹ * (r / 2) :=
          mul_le_mul_of_nonneg_left hz.le (inv_nonneg.mpr hr_pos.le)
        have h2 : r⁻¹ * (r / 2) = 1 / 2 := by field_simp [hr_pos.ne']
        dsimp [χ₀]; linarith
      rw [χ₀.one_of_mem_closedBall hmem_in, one_mul]
    rw [hev.fderiv_eq]
    have hhd : HasFDerivAt f_ℓ ℓ y := by
      have hsub : HasFDerivAt (fun z : E ↦ z - u_c) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const u_c
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        ℓ.hasFDerivAt.comp y hsub
    exact hhd.fderiv
  have hw_c0 : ∀ z : E, |w z| ≤ M_b * r₀ := fun z ↦ by
    by_cases hz : z ∈ ball u_c r
    · rw [mem_ball, dist_eq_norm] at hz
      dsimp only [w, f_χ, f_ℓ]
      rw [abs_mul, abs_of_nonneg χ₀.nonneg]
      have hℓ_bd : |ℓ (z - u_c)| ≤ M_b * r₀ := by
        calc |ℓ (z - u_c)| = ‖ℓ (z - u_c)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ℓ‖ * ‖z - u_c‖ := ℓ.le_opNorm (z - u_c)
          _ ≤ M_b * r₀ := mul_le_mul hℓ_le (hz.le.trans hr_le) (norm_nonneg _) hMb_pos.le
      calc χ₀ (r⁻¹ • (z - u_c)) * |ℓ (z - u_c)|
          ≤ 1 * (M_b * r₀) := mul_le_mul χ₀.le_one hℓ_bd (abs_nonneg _) zero_le_one
        _ = M_b * r₀ := one_mul _
    · have hnot : z ∉ tsupport w := fun h ↦ hz (hcb34_sub_ball (hw_tsupp_cb h))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact mul_nonneg hMb_pos.le hr₀_pos.le
  have hw_c1 : ∀ z : E, ‖fderiv ℝ w z‖ ≤ (B₁ + 1) * M_b := fun z ↦ by
    by_cases hz : z ∈ ball u_c r
    · rw [mem_ball, dist_eq_norm] at hz
      have hd_arg : HasFDerivAt (fun y : E ↦ r⁻¹ • (y - u_c))
          (r⁻¹ • ContinuousLinearMap.id ℝ E) z :=
        ((hasFDerivAt_id z).sub_const u_c).const_smul r⁻¹
      have hd_χ : HasFDerivAt f_χ
          ((fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
        (hχ₀_cd.differentiable (by norm_num) _).hasFDerivAt.comp z hd_arg
      have hd_ℓ : HasFDerivAt f_ℓ ℓ z := by
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
          ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const u_c)
      have hd_w : HasFDerivAt w (f_χ z • ℓ + f_ℓ z •
          ((fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E))) z :=
        hd_χ.mul hd_ℓ
      rw [hd_w.fderiv]
      have hterm1 : ‖f_χ z • ℓ‖ ≤ M_b := by
        rw [norm_smul, Real.norm_of_nonneg χ₀.nonneg]
        exact (mul_le_mul χ₀.le_one hℓ_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hterm2 : ‖f_ℓ z • ((fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ E))‖ ≤ B₁ * M_b := by
        rw [norm_smul, Real.norm_eq_abs]
        have hcomp_bd : ‖(fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤ B₁ * r⁻¹ := by
          calc ‖(fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖
              ≤ ‖fderiv ℝ χ₀ (r⁻¹ • (z - u_c))‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ B₁ * (r⁻¹ * 1) := by
                refine mul_le_mul (hB₁_all _) ?_ (norm_nonneg _) hB₁_pos.le
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
                exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                  (inv_nonneg.mpr hr_pos.le)
            _ = B₁ * r⁻¹ := by ring
        have hℓz_bd : |f_ℓ z| ≤ M_b * r := by
          calc |ℓ (z - u_c)| = ‖ℓ (z - u_c)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖ℓ‖ * ‖z - u_c‖ := ℓ.le_opNorm (z - u_c)
            _ ≤ M_b * r := mul_le_mul hℓ_le hz.le (norm_nonneg _) hMb_pos.le
        calc |f_ℓ z| * ‖(fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp
              (r⁻¹ • ContinuousLinearMap.id ℝ E)‖
            ≤ (M_b * r) * (B₁ * r⁻¹) :=
              mul_le_mul hℓz_bd hcomp_bd (norm_nonneg _) (mul_nonneg hMb_pos.le hr_pos.le)
          _ = B₁ * M_b := by field_simp [hr_pos.ne']
      calc ‖f_χ z • ℓ + f_ℓ z • ((fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp
              (r⁻¹ • ContinuousLinearMap.id ℝ E))‖
          ≤ ‖f_χ z • ℓ‖ + ‖f_ℓ z • ((fderiv ℝ χ₀ (r⁻¹ • (z - u_c))).comp
              (r⁻¹ • ContinuousLinearMap.id ℝ E))‖ := norm_add_le _ _
        _ ≤ M_b + B₁ * M_b := add_le_add hterm1 hterm2
        _ = (B₁ + 1) * M_b := by ring
    · have hev : w =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds
          (fun h ↦ hz (hcb34_sub_ball (hw_tsupp_cb h)))] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      positivity
  refine ⟨ψ, hψ_tsupp, hψ_deriv, ?_⟩
  refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 1 (by norm_num) ψ hκ_pos.le).mpr
    fun i m hm z hzK ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hκ_ge0 : M_b * r₀ ≤ κ := (le_max_left _ _).trans (by dsimp [κ]; linarith)
  have hκ_ge1 : (B₁ + 1) * M_b * M_trans ≤ κ := (le_max_right _ _).trans (by dsimp [κ]; linarith)
  interval_cases m
  · rw [norm_iteratedFDerivWithin_zero]
    change |g_fun ((φ^[τ.1]) ((extChartAt I (c i)).symm z.1))| ≤ κ
    by_cases hmem : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∈ S_big
    · obtain ⟨y, hyK, hy_eq⟩ := hmem
      rw [← hy_eq, hg_eq y (hK_big_sub hyK)]
      exact (hw_c0 y).trans hκ_ge0
    · have hnot : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∉ tsupport g_fun := fun h ↦ by
        obtain ⟨y, hy, hy_eq⟩ := hg_tsupp h
        exact hmem ⟨y, hcb_sub (ball_subset_closedBall (hcb34_sub_ball (hw_tsupp_cb hy))), hy_eq⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact hκ_pos.le
  · rw [norm_iteratedFDerivWithin_one _ ((uniqueDiffOn_extChartAt_target (c i)) _ z.2),
      fderivWithin_of_mem_nhds ((isOpen_extChartAt_target (c i)).mem_nhds z.2)]
    by_cases hmem : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∈ S_big
    · have hsrc : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∈ φ_c.source := by
        obtain ⟨y, hyK, hy_eq⟩ := hmem
        rw [← hy_eq]
        exact φ_c.map_target (hK_big_sub hyK)
      let T : E → E := φ_c ∘ (φ^[τ.1]) ∘ (extChartAt I (c i)).symm
      have hev : ((ψ : M → ℝ) ∘ (extChartAt I (c i)).symm) =ᶠ[𝓝 z.1] w ∘ T := by
        have hcont : ContinuousAt ((φ^[τ.1]) ∘ (extChartAt I (c i)).symm) z.1 :=
          (contMDiff_iterate_diffeomorph φ τ.1).continuous.continuousAt.comp
            ((continuousOn_extChartAt_symm (c i)).continuousAt
              ((isOpen_extChartAt_target (c i)).mem_nhds z.2))
        filter_upwards [hcont.preimage_mem_nhds ((isOpen_extChartAt_source m₀).mem_nhds hsrc)]
          with y hy
        have hy' : (φ^[τ.1]) ((extChartAt I (c i)).symm y) ∈ φ_c.source := hy
        change g_fun ((φ^[τ.1]) ((extChartAt I (c i)).symm y)) =
          w (φ_c ((φ^[τ.1]) ((extChartAt I (c i)).symm y)))
        rw [← hg_eq _ (φ_c.map_source hy'), φ_c.left_inv hy']
      have hT_diff : DifferentiableAt ℝ T z.1 := by
        have h1 : ContMDiffAt I 𝓘(ℝ, E) (2 : WithTop ℕ∞) (φ_c ∘ (φ^[τ.1]))
            ((extChartAt I (c i)).symm z.1) :=
          (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsrc)).comp _
            (contMDiff_iterate_diffeomorph φ τ.1).contMDiffAt
        have h2 : ContMDiffAt 𝓘(ℝ, E) I (2 : WithTop ℕ∞) (extChartAt I (c i)).symm z.1 :=
          (contMDiffOn_extChartAt_symm (c i)).contMDiffAt
            ((isOpen_extChartAt_target (c i)).mem_nhds z.2)
        exact (h1.comp z.1 h2).contDiffAt.differentiableAt (by norm_num)
      rw [hev.fderiv_eq, fderiv_comp z.1 (hw_cd.differentiable (by norm_num) _) hT_diff]
      calc ‖(fderiv ℝ w (T z.1)).comp (fderiv ℝ T z.1)‖
          ≤ ‖fderiv ℝ w (T z.1)‖ * ‖fderiv ℝ T z.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((B₁ + 1) * M_b) * M_trans :=
            mul_le_mul (hw_c1 (T z.1)) ((hMT_bd i τ z hzK hmem).trans (hMtrans_ge i τ))
              (norm_nonneg _) (by positivity)
        _ ≤ κ := hκ_ge1
    · have hnot : (φ^[τ.1]) ((extChartAt I (c i)).symm z.1) ∉ S_big := hmem
      have hcont : ContinuousAt ((φ^[τ.1]) ∘ (extChartAt I (c i)).symm) z.1 :=
        (contMDiff_iterate_diffeomorph φ τ.1).continuous.continuousAt.comp
          ((continuousOn_extChartAt_symm (c i)).continuousAt
            ((isOpen_extChartAt_target (c i)).mem_nhds z.2))
      have hev : ((ψ : M → ℝ) ∘ (extChartAt I (c i)).symm) =ᶠ[𝓝 z.1] 0 := by
        filter_upwards [hcont.preimage_mem_nhds (hS_big_closed.isOpen_compl.mem_nhds hnot)]
          with y hy
        change g_fun ((φ^[τ.1]) ((extChartAt I (c i)).symm y)) = 0
        exact image_eq_zero_of_notMem_tsupport fun h ↦ by
          obtain ⟨w', hw', hw'_eq⟩ := hg_tsupp h
          exact hy ⟨w', hcb_sub (ball_subset_closedBall (hcb34_sub_ball (hw_tsupp_cb hw'))),
            hw'_eq⟩
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact hκ_pos.le

/-- Uniform orbit-disjointness radius on a compact chart subset `K` whose image in `M` contains
no periodic points of `\phi`. -/
theorem exists_uniform_orbit_disjoint_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (m₀ : M) {K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ (extChartAt I m₀).target)
    (hK_np : ∀ u ∈ K, (extChartAt I m₀).symm u ∉ periodicPoints φ)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (T : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ u ∈ K, ∀ t₁ < T, ∀ t₂ < T, t₁ ≠ t₂ →
      Disjoint ((φ.symm^[t₁]) '' ((extChartAt I m₀).symm '' ball u r))
        ((φ.symm^[t₂]) '' ((extChartAt I m₀).symm '' ball u r)) := by
  classical
  set φ_c := extChartAt I m₀
  rcases K.eq_empty_or_nonempty with rfl | ⟨u_ne, hu_ne⟩
  · exact ⟨r₀, hr₀_pos, le_rfl, fun _ h ↦ False.elim h⟩
  have hloc : ∀ u : K, ∃ (δ : ℝ) (O : Fin T → Set M),
      0 < δ ∧ (∀ t : Fin T, IsOpen (O t)) ∧
      (∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (O t₁) (O t₂)) ∧
      ∀ z ∈ ball u.1 (2 * δ), z ∈ φ_c.target ∧
        ∀ t : Fin T, (φ.symm^[t.1]) (φ_c.symm z) ∈ O t := by
    intro ⟨u, huK⟩
    have hinj : Function.Injective (fun t : ℕ ↦ (φ.symm^[t]) (φ_c.symm u)) :=
      notMem_periodicPoints_iff_injective_iterate_symm.mp (hK_np u huK)
    have hsep : ∀ p : {p : Fin T × Fin T // p.1 ≠ p.2},
        ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧
          (φ.symm^[p.1.1.1]) (φ_c.symm u) ∈ U ∧ (φ.symm^[p.1.2.1]) (φ_c.symm u) ∈ V ∧
          Disjoint U V := fun ⟨⟨t₁, t₂⟩, hne⟩ ↦
      t2_separation fun heq ↦ hne (Fin.ext (hinj heq))
    choose U_p V_p hU_open hV_open hU_mem hV_mem hUV_disj using hsep
    let O : Fin T → Set M := fun t ↦
      (⋂ p : {p : Fin T × Fin T // p.1 ≠ p.2}, if p.1.1 = t then U_p p else Set.univ) ∩
      (⋂ p : {p : Fin T × Fin T // p.1 ≠ p.2}, if p.1.2 = t then V_p p else Set.univ)
    have hO_open : ∀ t : Fin T, IsOpen (O t) := fun t ↦
      (isOpen_iInter_of_finite fun p ↦ by split_ifs; exacts [hU_open p, isOpen_univ]).inter
        (isOpen_iInter_of_finite fun p ↦ by split_ifs; exacts [hV_open p, isOpen_univ])
    have hO_mem : ∀ t : Fin T, (φ.symm^[t.1]) (φ_c.symm u) ∈ O t := fun t ↦
      ⟨mem_iInter.mpr fun p ↦ by split_ifs with h; exacts [h ▸ hU_mem p, mem_univ _],
       mem_iInter.mpr fun p ↦ by split_ifs with h; exacts [h ▸ hV_mem p, mem_univ _]⟩
    have hO_disj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (O t₁) (O t₂) := fun t₁ t₂ hne ↦ by
      let p : {p : Fin T × Fin T // p.1 ≠ p.2} := ⟨(t₁, t₂), hne⟩
      refine (hUV_disj p).mono ?_ ?_
      · intro x hx
        have h1 := mem_iInter.mp hx.1 p
        simpa [p] using h1
      · intro x hx
        have h2 := mem_iInter.mp hx.2 p
        simpa [p] using h2
    let G : Set E := φ_c.target ∩
      ⋂ t : Fin T, ((φ.symm^[t.1]) ∘ φ_c.symm) ⁻¹' O t
    have hG_open : IsOpen G := by
      by_cases hT0 : T = 0
      · subst hT0
        have : G = φ_c.target := by ext z; simp [G]
        rw [this]; exact isOpen_extChartAt_target m₀
      · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
        have hG_eq' : G = ⋂ t : Fin T, (φ_c.target ∩ ((φ.symm^[t.1]) ∘ φ_c.symm) ⁻¹' O t) := by
          ext z
          simp only [G, mem_inter_iff, mem_iInter]
          exact ⟨fun ⟨hz, h⟩ t ↦ ⟨hz, h t⟩, fun h ↦ ⟨(h ⟨0, hT_pos⟩).1, fun t ↦ (h t).2⟩⟩
        rw [hG_eq']
        refine isOpen_iInter_of_finite fun t ↦ ?_
        have hcont : ContinuousOn ((φ.symm^[t.1]) ∘ φ_c.symm) φ_c.target :=
          (contMDiff_iterate_diffeomorph φ.symm t.1).continuous.comp_continuousOn
            (continuousOn_extChartAt_symm m₀)
        exact hcont.isOpen_inter_preimage (isOpen_extChartAt_target m₀) (hO_open t)
    have hu_G : u ∈ G := ⟨hK_sub huK, mem_iInter.mpr fun t ↦ hO_mem t⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hG_open u hu_G
    refine ⟨ε / 2, O, half_pos hε_pos, hO_open, hO_disj, fun z hz ↦ ?_⟩
    have hz_G : z ∈ G := hε_sub (by simpa [two_mul, add_halves] using hz)
    exact ⟨hz_G.1, fun t ↦ mem_iInter.mp hz_G.2 t⟩
  choose δ_f O_f hδ_pos hO_open hO_disj hball_prop using hloc
  obtain ⟨s_fin, hs_cov⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ ball p.1 (δ_f p))
    (fun _ ↦ isOpen_ball) (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hδ_pos ⟨u, hu⟩)⟩)
  obtain ⟨a₀, ha₀, _⟩ := mem_iUnion₂.mp (hs_cov hu_ne)
  have hs_ne : s_fin.Nonempty := ⟨a₀, ha₀⟩
  let r : ℝ := min r₀ (s_fin.inf' hs_ne δ_f)
  have hr_pos : 0 < r := lt_min hr₀_pos ((Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ hδ_pos a)
  refine ⟨r, hr_pos, min_le_left _ _, fun u huK t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
  obtain ⟨a, ha_mem, hua⟩ := mem_iUnion₂.mp (hs_cov huK)
  have hr_le_a : r ≤ δ_f a := (min_le_right _ _).trans (Finset.inf'_le δ_f ha_mem)
  have hball_sub : ball u r ⊆ ball a.1 (2 * δ_f a) := fun z hz ↦ by
    rw [mem_ball] at hz hua ⊢
    have htri := dist_triangle z u a.1
    linarith
  refine (hO_disj a ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ (fun h ↦ hne (congrArg Fin.val h))).mono ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hball_prop a z (hball_sub hz)).2 ⟨t₁, ht₁⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hball_prop a z (hball_sub hz)).2 ⟨t₂, ht₂⟩

end BumpAndOrbitHelpers

/-! ### 2. Openness of Injectivity and Partial Linear Independence on Compact Sets -/

section OpennessHelpers

private theorem curryFin1_iteratedFDerivWithin_eq_fderiv_imm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : M) {w : E} (hw : w ∈ (extChartAt I x).target) :
    continuousMultilinearCurryFin1 ℝ E F
        (iteratedFDerivWithin ℝ 1 g (extChartAt I x).target w) =
      fderiv ℝ g w := by
  have hnhds : (extChartAt I x).target ∈ 𝓝 w := (isOpen_extChartAt_target x).mem_nhds hw
  have hu : UniqueDiffWithinAt ℝ (extChartAt I x).target w :=
    uniqueDiffOn_extChartAt_target x w hw
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply hu,
    Fin.snoc_zero, fderivWithin_of_mem_nhds hnhds]

private theorem tendsto_fderiv_chart_euclid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (m₀ : M)
    (f₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯)
    {u₀ : E} (hu₀ : u₀ ∈ (extChartAt I m₀).target) :
    Tendsto (fun p : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
        EuclideanSpace ℝ (Fin N)⟯ × E ↦
        fderiv ℝ ((p.1 : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) p.2)
      (𝓝 (f₀, u₀))
      (𝓝 (fderiv ℝ ((f₀ : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u₀)) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  set φ_c := extChartAt I m₀
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  have hsrc : f₀ (φ_c.symm u₀) ∈ (extChartAt J (0 : EuclideanSpace ℝ (Fin N))).source := by
    rw [extChartAt_model_space_eq_id]; exact mem_univ _
  have ht := ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt
    (I := I) (J := J) (x := m₀) (y := (0 : EuclideanSpace ℝ (Fin N))) hu₀ hsrc h1
  have hcomp := (continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))).continuous.tendsto _
    |>.comp ht
  rw [(isOpen_extChartAt_target m₀).nhdsWithin_eq hu₀, ← nhds_prod_eq] at hcomp
  have hcomp' : Tendsto
      (fun p : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ × E ↦
        continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))
          (iteratedFDerivWithin ℝ 1 ((p.1 : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm)
            φ_c.target p.2))
      (𝓝 (f₀, u₀))
      (𝓝 (continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))
        (iteratedFDerivWithin ℝ 1 ((f₀ : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm)
          φ_c.target u₀))) := hcomp
  rw [curryFin1_iteratedFDerivWithin_eq_fderiv_imm _ m₀ hu₀] at hcomp'
  refine hcomp'.congr' ?_
  have hev : ∀ᶠ p : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ × E in 𝓝 (f₀, u₀),
      p.2 ∈ φ_c.target :=
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds hu₀)
  filter_upwards [hev] with p hp
  exact curryFin1_iteratedFDerivWithin_eq_fderiv_imm _ m₀ hp

/-- For any compact subset `K_{\mathrm{sub}}` of a chart target and `k \le \dim M`, the set of
`C^2` maps whose first `k` chart directional derivatives are linearly independent at every point
of `K_{\mathrm{sub}}` is open in the weak Whitney `C^2` topology. -/
theorem isOpen_setOf_chart_linearIndependent_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (m₀ : M) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {K_sub : Set E} (hK_comp : IsCompact K_sub) (hK_sub : K_sub ⊆ (extChartAt I m₀).target) :
    IsOpen {f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
        EuclideanSpace ℝ (Fin N)⟯ |
      ∀ u ∈ K_sub, LinearIndependent ℝ (fun j : Fin k ↦
        fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u
          (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩))} := by
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  let B_map : (Fin k → ℝ) →L[ℝ] E :=
    ∑ j : Fin k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).smulRight
      (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  have hli_iff : ∀ (L : E →L[ℝ] EuclideanSpace ℝ (Fin N)),
      LinearIndependent ℝ (fun j : Fin k ↦ L (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) ↔
        Function.Injective (L.comp B_map) := fun L ↦ by
    have heval : ∀ α : Fin k → ℝ,
        (L.comp B_map) α = ∑ j : Fin k, α j • L (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := fun α ↦ by
      simp [B_map, map_sum, map_smul]
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    constructor
    · intro h α hα
      rw [heval] at hα
      exact funext (h α hα)
    · intro h α hα j
      exact congrFun (h α (by rw [heval]; exact hα)) j
  let Φ_comp : (E →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      ((Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    ContinuousLinearMap.compL ℝ (Fin k → ℝ) E (EuclideanSpace ℝ (Fin N)) |>.flip B_map
  have hopen_L :
      IsOpen {L : E →L[ℝ] EuclideanSpace ℝ (Fin N) | Function.Injective (L.comp B_map)} :=
    ContinuousLinearMap.isOpen_injective.preimage Φ_comp.continuous
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  have hloc : ∀ u : K_sub, ∃ W : Set E, IsOpen W ∧ u.1 ∈ W ∧
      ∀ᶠ f : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ in 𝓝 f₀,
        ∀ z ∈ W, LinearIndependent ℝ (fun j : Fin k ↦
          fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) z
            (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
    intro ⟨u, huK⟩
    have ht := (tendsto_fderiv_chart_euclid m₀ f₀ (hK_sub huK)).eventually
      (hopen_L.mem_nhds ((hli_iff _).mp (hf₀ u huK)))
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨W', hW'sub, hW'open, huW'⟩ := _root_.mem_nhds_iff.mp hW
    refine ⟨W', hW'open, huW', Filter.eventually_of_mem hU fun f hfU z hzW' ↦
      (hli_iff _).mpr (hUW (mk_mem_prod hfU (hW'sub hzW')))⟩
  choose W hW_open hW_mem hW_ev using hloc
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover W hW_open fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, hW_mem ⟨u, hu⟩⟩
  have hU := (Filter.eventually_all_finset t).mpr fun u _ ↦ hW_ev u
  filter_upwards [hU] with f hf z hzK
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (ht hzK)
  exact hf u hu z hzu

/-- Around any `C^2` map `f_0` whose first `k` chart directional derivatives are linearly
independent on a compact set `K \subseteq (extChartAt I m_0).target`, there exist constants
`c_{\mathrm{li}} > 0`, `M_v > 0` and an open weak-Whitney neighborhood `U_{\mathrm{bd}}` of `f_0`
on which the uniform lower linear-independence bound and upper basis-derivative bound hold
throughout `K`. -/
theorem exists_uniform_li_and_norm_bounds_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (m₀ : M) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ (extChartAt I m₀).target)
    (f₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯)
    (hli₀ : ∀ u ∈ K, LinearIndependent ℝ (fun j : Fin k ↦
      fderiv ℝ ((f₀ : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u
        (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩))) :
    ∃ (c_li M_v : ℝ)
      (U_bd : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
        EuclideanSpace ℝ (Fin N)⟯),
      0 < c_li ∧ 0 < M_v ∧ IsOpen U_bd ∧ f₀ ∈ U_bd ∧
      ∀ f ∈ U_bd, ∀ u ∈ K,
        (∀ α : Fin k → ℝ,
          c_li * ‖α‖ ≤ ‖∑ j : Fin k, α j •
            fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u
              (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)‖) ∧
        (∀ j : Fin (Module.finrank ℝ E),
          ‖fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u (b j)‖ ≤
            M_v) := by
  classical
  have _ : ProperSpace (Fin k → ℝ) := FiniteDimensional.proper_rclike ℝ (Fin k → ℝ)
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  set φ_c := extChartAt I m₀
  let D : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ → E →
      (E →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun f u ↦ fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
  have hD_cont_f₀ : ContinuousOn (fun u ↦ D f₀ u) K := fun u hu ↦ by
    have hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) ((f₀ : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u :=
      (f₀.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)).contDiffOn.contDiffAt
        ((isOpen_extChartAt_target m₀).mem_nhds (hK_sub hu))
    exact (hcd.continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨M_op, hM_op⟩ := hK_comp.exists_bound_of_continuousOn hD_cont_f₀
  let B_b : ℝ := 1 + ∑ j : Fin (Module.finrank ℝ E), ‖b j‖
  have hBb_pos : 0 < B_b := by
    have : 0 ≤ ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [B_b]; linarith
  let M_raw : ℝ := (max M_op 0 + 1) * B_b
  let M_v : ℝ := M_raw + 1
  have hMv_pos : 0 < M_v := by positivity
  have hMv_lt₀ : ∀ u ∈ K, ∀ j : Fin (Module.finrank ℝ E), ‖D f₀ u (b j)‖ < M_v := fun u hu j ↦ by
    have hbj : ‖b j‖ ≤ B_b := by
      have h1 : ‖b j‖ ≤ ∑ j' : Fin (Module.finrank ℝ E), ‖b j'‖ :=
        Finset.single_le_sum (f := fun j' ↦ ‖b j'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      dsimp [B_b]; linarith
    have h1 : ‖D f₀ u (b j)‖ ≤ M_raw :=
      calc ‖D f₀ u (b j)‖ ≤ ‖D f₀ u‖ * ‖b j‖ := (D f₀ u).le_opNorm (b j)
        _ ≤ (max M_op 0 + 1) * B_b :=
            mul_le_mul ((hM_op u hu).trans ((le_max_left _ _).trans (by linarith))) hbj
              (norm_nonneg _) (by positivity)
    dsimp [M_v]; linarith
  let S_k : Set (Fin k → ℝ) := Metric.sphere (0 : Fin k → ℝ) 1
  have hSk_comp : IsCompact S_k := isCompact_sphere (0 : Fin k → ℝ) 1
  let evalSum : (E →L[ℝ] EuclideanSpace ℝ (Fin N)) → (Fin k → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun L α ↦ ∑ j : Fin k, α j • L (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  let g_eval : (E →L[ℝ] EuclideanSpace ℝ (Fin N)) × (Fin k → ℝ) → ℝ := fun p ↦ ‖evalSum p.1 p.2‖
  have heval_cont : Continuous g_eval := by
    have hsum : ∀ s : Finset (Fin k),
        Continuous (fun p : (E →L[ℝ] EuclideanSpace ℝ (Fin N)) × (Fin k → ℝ) ↦
          ∑ j ∈ s, p.2 j • p.1 (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) :=
      fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).comp continuous_snd).smul
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
            (b ⟨a.1, lt_of_lt_of_le a.2 hk⟩)).continuous.comp continuous_fst)).add ih
    exact (hsum Finset.univ).norm
  have hc_ex : ∃ c_li > 0, ∀ u ∈ K, ∀ α ∈ S_k, c_li < ‖evalSum (D f₀ u) α‖ := by
    rcases (K ×ˢ S_k).eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨1, zero_lt_one, fun u hu α hα ↦ False.elim ?_⟩
      have : (u, α) ∈ (∅ : Set (E × (Fin k → ℝ))) := h_emp ▸ mk_mem_prod hu hα
      exact this
    · let f_prod : E × (Fin k → ℝ) → (E →L[ℝ] EuclideanSpace ℝ (Fin N)) × (Fin k → ℝ) :=
        fun p ↦ (D f₀ p.1, p.2)
      have hprod_cont : ContinuousOn f_prod (K ×ˢ S_k) :=
        (hD_cont_f₀.comp (continuousOn_fst (s := K ×ˢ S_k)) (fun _ hp ↦ hp.1)).prodMk
          continuousOn_snd
      have hcont_KS : ContinuousOn (g_eval ∘ f_prod) (K ×ˢ S_k) :=
        heval_cont.comp_continuousOn hprod_cont
      obtain ⟨p_min, hp_mem, hp_min⟩ := (hK_comp.prod hSk_comp).exists_isMinOn h_ne hcont_KS
      have hpos : 0 < ‖evalSum (D f₀ p_min.1) p_min.2‖ := by
        rw [norm_pos_iff]
        intro hzero
        have hα0 : p_min.2 = 0 := funext (Fintype.linearIndependent_iff.mp (hli₀ p_min.1 hp_mem.1)
          p_min.2 hzero)
        have hnorm1 : ‖p_min.2‖ = 1 := by simpa [S_k] using hp_mem.2
        rw [hα0, norm_zero] at hnorm1
        norm_num at hnorm1
      refine ⟨‖evalSum (D f₀ p_min.1) p_min.2‖ / 2, half_pos hpos, fun u hu α hα ↦ ?_⟩
      have hmin_le : (g_eval ∘ f_prod) p_min ≤ (g_eval ∘ f_prod) (u, α) :=
        hp_min (mk_mem_prod hu hα)
      dsimp only [Function.comp_apply, g_eval, f_prod] at hmin_le
      exact (half_lt_self hpos).trans_le hmin_le
  obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ := hc_ex
  have hc₀_all : ∀ u ∈ K, ∀ α : Fin k → ℝ, c₀ * ‖α‖ ≤ ‖evalSum (D f₀ u) α‖ := fun u hu α ↦ by
    by_cases hα : α = 0
    · simp [hα]
    · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      let α₁ : Fin k → ℝ := ‖α‖⁻¹ • α
      have hα₁_mem : α₁ ∈ S_k := by
        simp [S_k, α₁, norm_smul, inv_mul_cancel₀ hα_pos.ne']
      have h1 : c₀ < ‖evalSum (D f₀ u) α₁‖ := hc₀_lt u hu α₁ hα₁_mem
      have hscale : evalSum (D f₀ u) α = ‖α‖ • evalSum (D f₀ u) α₁ := by
        dsimp only [evalSum, α₁]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      rw [hscale, norm_smul, Real.norm_of_nonneg hα_pos.le]
      calc c₀ * ‖α‖ = ‖α‖ * c₀ := mul_comm _ _
        _ ≤ ‖α‖ * ‖evalSum (D f₀ u) α₁‖ := mul_le_mul_of_nonneg_left h1.le hα_pos.le
  let δ : ℝ := min (c₀ / (2 * B_b)) (1 / B_b)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hloc : ∀ u : K, ∃ (U_u : Set C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯)
      (W_u : Set E), IsOpen U_u ∧ f₀ ∈ U_u ∧ IsOpen W_u ∧ u.1 ∈ W_u ∧
      ∀ f ∈ U_u, ∀ z ∈ W_u, ‖D f z - D f₀ u.1‖ < δ / 2 := by
    intro ⟨u, huK⟩
    have ht := (tendsto_fderiv_chart_euclid m₀ f₀ (hK_sub huK)).eventually
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ_pos)))
    obtain ⟨U_raw, hU_raw, W_raw, hW_raw, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨U_u, hUu_sub, hUu_open, hf₀_Uu⟩ := _root_.mem_nhds_iff.mp hU_raw
    obtain ⟨W_u, hWu_sub, hWu_open, hu_Wu⟩ := _root_.mem_nhds_iff.mp hW_raw
    refine ⟨U_u, W_u, hUu_open, hf₀_Uu, hWu_open, hu_Wu, fun f hf z hz ↦ ?_⟩
    have hmem := hUW (mk_mem_prod (hUu_sub hf) (hWu_sub hz))
    simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm] using hmem
  choose U_f W_f hUf_open hf₀_Uf hWf_open hu_Wf hUW_bd using hloc
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover W_f hWf_open fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, hu_Wf ⟨u, hu⟩⟩
  let U_bd : Set C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ := ⋂ u ∈ t, U_f u
  have hU_open : IsOpen U_bd := isOpen_biInter_finset fun u _ ↦ hUf_open u
  have hf₀_U : f₀ ∈ U_bd := mem_iInter₂.mpr fun u _ ↦ hf₀_Uf u
  have hdiff_lt : ∀ f ∈ U_bd, ∀ z ∈ K, ‖D f z - D f₀ z‖ < δ := fun f hf z hzK ↦ by
    obtain ⟨u, hu_t, hzu⟩ := mem_iUnion₂.mp (ht hzK)
    have h1 : ‖D f z - D f₀ u.1‖ < δ / 2 := hUW_bd u f (mem_iInter₂.mp hf u hu_t) z hzu
    have h2 : ‖D f₀ z - D f₀ u.1‖ < δ / 2 := hUW_bd u f₀ (hf₀_Uf u) z hzu
    calc ‖D f z - D f₀ z‖ = ‖(D f z - D f₀ u.1) - (D f₀ z - D f₀ u.1)‖ := by congr 1; abel
      _ ≤ ‖D f z - D f₀ u.1‖ + ‖D f₀ z - D f₀ u.1‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  refine ⟨c₀ / 2, M_v + 1, U_bd, half_pos hc₀_pos, by positivity, hU_open, hf₀_U,
    fun f hf u hu ↦ ⟨fun α ↦ ?_, fun j ↦ ?_⟩⟩
  · have hd := hdiff_lt f hf u hu
    have hpert : ‖evalSum (D f u) α - evalSum (D f₀ u) α‖ ≤ (c₀ / 2) * ‖α‖ := by
      have hsub_eq : evalSum (D f u) α - evalSum (D f₀ u) α =
          ∑ j : Fin k, α j • (D f u - D f₀ u) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
        dsimp only [evalSum]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [sub_apply, smul_sub]
      rw [hsub_eq]
      have hsum_emb : ∑ j : Fin k, ‖b ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖ ≤ B_b := by
        let emb : Fin k ↪ Fin (Module.finrank ℝ E) :=
          ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
        have heq : ∑ j : Fin k, ‖b ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖ =
            ∑ j ∈ Finset.univ.map emb, ‖b j‖ := by rw [Finset.sum_map]; rfl
        rw [heq]
        have h1 : ∑ j ∈ Finset.univ.map emb, ‖b j‖ ≤ ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
        dsimp [B_b]; linarith
      calc ‖∑ j : Fin k, α j • (D f u - D f₀ u) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)‖
          ≤ ∑ j : Fin k, ‖α j • (D f u - D f₀ u) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin k, ‖α‖ * (δ * ‖b ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul]
            have hαj : ‖α j‖ ≤ ‖α‖ := norm_le_pi_norm α j
            have hdb : ‖(D f u - D f₀ u) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)‖ ≤
                δ * ‖b ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖ :=
              ((D f u - D f₀ u).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
            exact mul_le_mul hαj hdb (norm_nonneg _) (norm_nonneg _)
        _ = (δ * ∑ j : Fin k, ‖b ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖) * ‖α‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (δ * B_b) * ‖α‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_emb hδ_pos.le)
              (norm_nonneg _)
        _ ≤ (c₀ / 2) * ‖α‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hδ1 : δ ≤ c₀ / (2 * B_b) := min_le_left _ _
            calc δ * B_b ≤ (c₀ / (2 * B_b)) * B_b := mul_le_mul_of_nonneg_right hδ1 hBb_pos.le
              _ = c₀ / 2 := by field_simp [hBb_pos.ne']
    have htri : ‖evalSum (D f₀ u) α‖ ≤
        ‖evalSum (D f u) α‖ + ‖evalSum (D f u) α - evalSum (D f₀ u) α‖ := by
      have h1 : evalSum (D f₀ u) α = evalSum (D f u) α - (evalSum (D f u) α - evalSum (D f₀ u) α) :=
        by abel
      conv_lhs => rw [h1]
      exact norm_sub_le _ _
    linarith [hc₀_all u hu α]
  · have hd := hdiff_lt f hf u hu
    have hbj : ‖b j‖ ≤ B_b := by
      have h1 : ‖b j‖ ≤ ∑ j' : Fin (Module.finrank ℝ E), ‖b j'‖ :=
        Finset.single_le_sum (f := fun j' ↦ ‖b j'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      dsimp [B_b]; linarith
    have hδ2 : δ * B_b ≤ 1 := by
      have h1 : δ ≤ 1 / B_b := min_le_right _ _
      calc δ * B_b ≤ (1 / B_b) * B_b := mul_le_mul_of_nonneg_right h1 hBb_pos.le
        _ = 1 := by field_simp [hBb_pos.ne']
    calc ‖D f u (b j)‖ = ‖D f₀ u (b j) + (D f u - D f₀ u) (b j)‖ := by
          congr 1; rw [sub_apply]; abel
      _ ≤ ‖D f₀ u (b j)‖ + ‖(D f u - D f₀ u) (b j)‖ := norm_add_le _ _
      _ ≤ M_v + δ * B_b := add_le_add (hMv_lt₀ u hu j).le
          (((D f u - D f₀ u).le_opNorm (b j)).trans
            (mul_le_mul hd.le hbj (norm_nonneg _) hδ_pos.le))
      _ ≤ M_v + 1 := by linarith

end OpennessHelpers

/-! ### 3. Single-Ball Submersion + Sard Rank Increment -/

section SingleBallSubmersionStep

private theorem surjective_neg_equiv_add_of_norm_lt
    {N : ℕ} (Φ_Q : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (E_pert : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hsmall : ‖E_pert‖ * ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ < 1) :
    Function.Surjective ((-Φ_Q.toContinuousLinearMap + E_pert :
      (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N))) := by
  have hfin : Module.finrank ℝ (Fin N → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  have hinj : Function.Injective (-Φ_Q.toContinuousLinearMap + E_pert).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro ε hε
    have hpeq : Φ_Q ε = E_pert ε := by
      have h1 : -(Φ_Q ε) + E_pert ε = 0 := hε
      exact neg_add_eq_zero.mp h1
    have hnorm : ‖ε‖ ≤ (‖E_pert‖ * ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖) *
        ‖ε‖ := by
      have hsym : ε = Φ_Q.symm (E_pert ε) := by rw [← hpeq, Φ_Q.symm_apply_apply]
      conv_lhs => rw [hsym]
      calc ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)) (E_pert ε)‖
          ≤ ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ * ‖E_pert ε‖ :=
            (Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).le_opNorm _
        _ ≤ ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ * (‖E_pert‖ * ‖ε‖) :=
            mul_le_mul_of_nonneg_left (E_pert.le_opNorm ε) (norm_nonneg _)
        _ = (‖E_pert‖ * ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖) * ‖ε‖ := by
            ring
    have h0 : ‖ε‖ ≤ 0 := by nlinarith [norm_nonneg ε]
    exact norm_le_zero_iff.mp h0
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

private theorem contDiffOn_fderiv_chart_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (m₀ : M) {U : Set E} (hU_open : IsOpen U) (hU_sub : U ⊆ (extChartAt I m₀).target)
    (f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯) (w : E) :
    ContDiffOn ℝ (1 : WithTop ℕ∞)
      (fun u ↦ fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u w) U := by
  have hcd2 : ContDiffOn ℝ (2 : WithTop ℕ∞)
      ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) U :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)).contDiffOn.mono hU_sub
  have hcd1 : ContDiffOn ℝ (1 : WithTop ℕ∞)
      (fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm)) U :=
    hcd2.fderiv_of_isOpen hU_open (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) w).contDiff.comp_contDiffOn hcd1

private theorem fderiv_chart_affine_sum_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (m₀ : M) {u : E} (hu : u ∈ (extChartAt I m₀).target)
    (ω₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (ψ : Fin N → C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (ε : Fin N → ℝ) (w : E) :
    fderiv ℝ ((Θ (ω₀ + ∑ τ : Fin N, ε τ • ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
        (extChartAt I m₀).symm) u w =
      fderiv ℝ ((Θ ω₀ : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u w +
        ∑ τ : Fin N, ε τ •
          fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u w := by
  have hdiff : ∀ f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯,
      DifferentiableAt ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u :=
    fun f ↦
      ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)).contDiffOn.contDiffAt
        ((isOpen_extChartAt_target m₀).mem_nhds hu)).differentiableAt (by norm_num)
  have hΘ_lin : Θ (ω₀ + ∑ τ : Fin N, ε τ • ψ τ) =
      Θ ω₀ + ∑ τ : Fin N, ε τ • Θ (ψ τ) := by
    rw [map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ map_smul Θ (ε τ) (ψ τ)
  have hfun_eq : ((Θ (ω₀ + ∑ τ : Fin N, ε τ • ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
        (extChartAt I m₀).symm) =
      ((Θ ω₀ : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) +
        fun z ↦ ∑ τ : Fin N, ε τ • ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
          (extChartAt I m₀).symm) z := by
    funext z
    rw [hΘ_lin]
    change (Θ ω₀ + ∑ τ : Fin N, ε τ • Θ (ψ τ)) ((extChartAt I m₀).symm z) = _
    have hcoe_sum : ∀ (s : Finset (Fin N)) (x : M),
        (∑ τ ∈ s, ε τ • Θ (ψ τ)) x = ∑ τ ∈ s, ε τ • Θ (ψ τ) x :=
      fun s x ↦ Finset.induction_on s rfl fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]
    change Θ ω₀ ((extChartAt I m₀).symm z) +
        (∑ τ : Fin N, ε τ • Θ (ψ τ)) ((extChartAt I m₀).symm z) = _
    rw [hcoe_sum]
    rfl
  have hsum_hd : ∀ s : Finset (Fin N),
      HasFDerivAt
        (fun z ↦ ∑ τ ∈ s, ε τ • ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
          (extChartAt I m₀).symm) z)
        (∑ τ ∈ s, ε τ • fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
          (extChartAt I m₀).symm) u) u := fun s ↦ by
    classical
    refine Finset.induction_on s ?_ fun a s ha ih ↦ ?_
    · simpa using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) u
    · simp_rw [Finset.sum_insert ha]
      exact ((hdiff (Θ (ψ a))).hasFDerivAt.const_smul (ε a)).add ih
  have htot : HasFDerivAt
      ((Θ (ω₀ + ∑ τ : Fin N, ε τ • ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm)
      (fderiv ℝ ((Θ ω₀ : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u +
        ∑ τ : Fin N, ε τ • fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘
          (extChartAt I m₀).symm) u) u := by
    rw [hfun_eq]
    exact (hdiff (Θ ω₀)).hasFDerivAt.add (hsum_hd Finset.univ)
  rw [htot.fderiv]
  simp

/-- **Single-ball submersion + Sard rank increment (`RC21.tex:486-568`).**
Given `k < \dim M`, `2 \dim M \le N`, a compact subball `K_p \subseteq B(u_c, r/2)`, an open
neighborhood `U_{\mathrm{cur}} \ni \omega_{\mathrm{cur}}` on which the first `k` chart
directional derivatives satisfy a uniform lower linear-independence bound `c_{\mathrm{li}}` and the
`(k+1)`-th derivative is bounded by `M_v`, and `N` bump perturbations `\psi_\tau` whose chart
derivatives approximate `b_k^* \otimes A^\tau C` to error `\eta` small enough to preserve
surjectivity on `K_{\alpha u}`, there exists `\omega' \in U_{\mathrm{cur}}` for which the first
`k + 1` chart directional derivatives are linearly independent at every point of `K_p`. -/
theorem exists_single_ball_rank_increment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (m₀ : M) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    {k : ℕ} (hk : k < Module.finrank ℝ E)
    {u_c : E} {r : ℝ} (hball_tgt : ball u_c (r / 2) ⊆ (extChartAt I m₀).target)
    {K_p : Set E} (hKp_comp : IsCompact K_p) (hKp_sub : K_p ⊆ ball u_c (r / 2))
    {c_li M_v : ℝ} (hc_pos : 0 < c_li) (hMv_pos : 0 < M_v)
    {U_cur : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U_cur)
    (hU_bd : ∀ ω ∈ U_cur, ∀ u ∈ K_p,
      (∀ α : Fin k → ℝ,
        c_li * ‖α‖ ≤ ‖∑ j : Fin k, α j •
          fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u
            (b ⟨j.1, lt_trans j.2 hk⟩)‖) ∧
      ‖fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u (b ⟨k, hk⟩)‖ ≤
        M_v)
    {ω_cur : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hω_cur : ω_cur ∈ U_cur)
    (ψ : Fin N → C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯)
    {η : ℝ} (hη_nn : 0 ≤ η)
    (hψ_approx : ∀ (τ : Fin N), ∀ u ∈ ball u_c (r / 2),
      ‖fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u -
        ((b.coord ⟨k, hk⟩).toContinuousLinearMap).smulRight ((matrixCLM A ^ τ.1) C)‖ ≤ η)
    (hη_small :
      let b_Q := basisOfLinearIndependentOfCardEqFinrank'
        (fun τ : Fin N ↦ (matrixCLM A ^ τ.1) C) hreach
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      let Φ_Q : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
        b_Q.equivFun.symm.toContinuousLinearEquiv
      let R_α : ℝ := (M_v + 1) / c_li + 1
      let B_b : ℝ := 1 + ∑ j : Fin (Module.finrank ℝ E), ‖b j‖
      (N : ℝ) * η * (R_α + 1) * B_b *
        (‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ + 1) < 1 / 2) :
    ∃ ω' ∈ U_cur, ∀ u ∈ K_p,
      LinearIndependent ℝ (fun j : Fin (k + 1) ↦
        fderiv ℝ ((Θ ω' : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm) u
          (b ⟨j.1, by omega⟩)) := by
  classical
  have _ : ProperSpace (Fin k → ℝ) := FiniteDimensional.proper_rclike ℝ (Fin k → ℝ)
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  set φ_c := extChartAt I m₀
  let b_Q := basisOfLinearIndependentOfCardEqFinrank'
    (fun τ : Fin N ↦ (matrixCLM A ^ τ.1) C) hreach
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  let Φ_Q : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    b_Q.equivFun.symm.toContinuousLinearEquiv
  have hΦQ_apply : ∀ ε : Fin N → ℝ, Φ_Q ε = ∑ τ : Fin N, ε τ • (matrixCLM A ^ τ.1) C := fun ε ↦ by
    change b_Q.equivFun.symm ε = _
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [b_Q]
  let R_α : ℝ := (M_v + 1) / c_li + 1
  have hRα_pos : 0 < R_α := by positivity
  let B_b : ℝ := 1 + ∑ j : Fin (Module.finrank ℝ E), ‖b j‖
  have hBb_pos : 0 < B_b := by
    have : 0 ≤ ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [B_b]; linarith
  let E_dom := ((Fin k → ℝ) × E) × (Fin N → ℝ)
  let I_dom := 𝓘(ℝ, E_dom)
  let J_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  let v₀ : E → Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin N) :=
    fun u j ↦ fderiv ℝ ((Θ ω_cur : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b j)
  let D_ψ : Fin N → E → Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin N) :=
    fun τ u j ↦ fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b j)
  let F : E_dom → EuclideanSpace ℝ (Fin N) := fun p ↦
    (∑ j : Fin k, p.1.1 j • (v₀ p.1.2 ⟨j.1, lt_trans j.2 hk⟩ +
      ∑ τ : Fin N, p.2 τ • D_ψ τ p.1.2 ⟨j.1, lt_trans j.2 hk⟩)) -
    (v₀ p.1.2 ⟨k, hk⟩ + ∑ τ : Fin N, p.2 τ • D_ψ τ p.1.2 ⟨k, hk⟩)
  let O_set : Set E_dom := {p : E_dom | p.1.2 ∈ ball u_c (r / 2)}
  have hO_open : IsOpen O_set := isOpen_ball.preimage (continuous_snd.comp continuous_fst)
  have hF_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) F O_set := by
    have hproj_u : ContDiffOn ℝ (1 : WithTop ℕ∞) (fun p : E_dom ↦ p.1.2) O_set :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hv₀_cd : ∀ j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ (1 : WithTop ℕ∞) (fun p : E_dom ↦ v₀ p.1.2 j) O_set := fun j ↦
      (contDiffOn_fderiv_chart_apply m₀ isOpen_ball hball_tgt (Θ ω_cur) (b j)).comp hproj_u
        (fun _ hp ↦ hp)
    have hDψ_cd : ∀ (τ : Fin N) (j : Fin (Module.finrank ℝ E)),
        ContDiffOn ℝ (1 : WithTop ℕ∞) (fun p : E_dom ↦ D_ψ τ p.1.2 j) O_set := fun τ j ↦
      (contDiffOn_fderiv_chart_apply m₀ isOpen_ball hball_tgt (Θ (ψ τ)) (b j)).comp hproj_u
        (fun _ hp ↦ hp)
    have hpert_cd : ∀ j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ (1 : WithTop ℕ∞)
          (fun p : E_dom ↦ v₀ p.1.2 j + ∑ τ : Fin N, p.2 τ • D_ψ τ p.1.2 j) O_set := fun j ↦ by
      have hsum : ∀ s : Finset (Fin N), ContDiffOn ℝ (1 : WithTop ℕ∞)
          (fun p : E_dom ↦ ∑ τ ∈ s, p.2 τ • D_ψ τ p.1.2 j) O_set :=
        fun s ↦ Finset.induction_on s contDiffOn_const fun a s ha ih ↦ by
          simp_rw [Finset.sum_insert ha]
          exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).contDiff.comp
            contDiff_snd).contDiffOn.smul (hDψ_cd a j)).add ih
      exact (hv₀_cd j).add (hsum Finset.univ)
    have hlin_sum : ∀ s : Finset (Fin k), ContDiffOn ℝ (1 : WithTop ℕ∞)
        (fun p : E_dom ↦ ∑ j ∈ s, p.1.1 j •
          (v₀ p.1.2 ⟨j.1, lt_trans j.2 hk⟩ +
            ∑ τ : Fin N, p.2 τ • D_ψ τ p.1.2 ⟨j.1, lt_trans j.2 hk⟩)) O_set :=
      fun s ↦ Finset.induction_on s contDiffOn_const fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).contDiff.comp
          (contDiff_fst.comp contDiff_fst)).contDiffOn.smul
            (hpert_cd ⟨a.1, lt_trans a.2 hk⟩)).add ih
    exact (hlin_sum Finset.univ).sub (hpert_cd ⟨k, hk⟩)
  let O_open : TopologicalSpace.Opens E_dom := ⟨O_set, hO_open⟩
  let F_O : O_open → EuclideanSpace ℝ (Fin N) := fun q ↦ F q.1
  have hFO_cmd : ContMDiff I_dom J_N (1 : WithTop ℕ∞) F_O := by
    intro q
    have hFq : ContDiffAt ℝ (1 : WithTop ℕ∞) F q.1 := hF_cd.contDiffAt (hO_open.mem_nhds q.2)
    have hval : ContMDiff I_dom I_dom (1 : WithTop ℕ∞) (Subtype.val : O_open → E_dom) := by
      simpa only [TauCeti.SmoothEmbedding.coe_ofOpens] using
        (TauCeti.SmoothEmbedding.ofOpens (I := I_dom) (n := (1 : WithTop ℕ∞)) O_open).contMDiff
    exact hFq.contMDiffAt.comp q (hval q)
  have hreg_zero : ∀ α ∈ closedBall (0 : Fin k → ℝ) R_α, ∀ u ∈ K_p,
      TauCeti.IsRegularPoint I_dom J_N F ((α, u), 0) := by
    intro α hα u hu
    have hu_ball : u ∈ ball u_c (r / 2) := hKp_sub hu
    have hα_le : ‖α‖ ≤ R_α := by simpa [mem_closedBall, dist_zero_right] using hα
    let R_op : Fin N → (E →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun τ ↦
      fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u -
        ((b.coord ⟨k, hk⟩).toContinuousLinearMap).smulRight ((matrixCLM A ^ τ.1) C)
    have hR_bd : ∀ τ : Fin N, ‖R_op τ‖ ≤ η := fun τ ↦ hψ_approx τ u hu_ball
    have hDψ_lt : ∀ (τ : Fin N) (j : Fin k),
        D_ψ τ u ⟨j.1, lt_trans j.2 hk⟩ = R_op τ (b ⟨j.1, lt_trans j.2 hk⟩) := fun τ j ↦ by
      have hcoord : b.coord ⟨k, hk⟩ (b ⟨j.1, lt_trans j.2 hk⟩) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      dsimp only [R_op, D_ψ]
      simp [ContinuousLinearMap.smulRight_apply, hcoord]
    have hDψ_eq : ∀ τ : Fin N,
        D_ψ τ u ⟨k, hk⟩ = (matrixCLM A ^ τ.1) C + R_op τ (b ⟨k, hk⟩) := fun τ ↦ by
      have hcoord : b.coord ⟨k, hk⟩ (b ⟨k, hk⟩) = 1 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      dsimp only [R_op, D_ψ]
      simp [ContinuousLinearMap.smulRight_apply, hcoord]
    let E_pert : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ∑ τ : Fin N, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) τ).smulRight
        ((∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)) - R_op τ (b ⟨k, hk⟩))
    let D_ε : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      -Φ_Q.toContinuousLinearMap + E_pert
    let ι : (Fin N → ℝ) → E_dom := fun ε ↦ ((α, u), ε)
    have hcomp_eq : F ∘ ι = fun ε ↦ F ((α, u), 0) + D_ε ε := by
      funext ε
      dsimp only [Function.comp_apply, F, ι, D_ε, E_pert]
      simp only [add_apply, neg_apply, ContinuousLinearEquiv.coe_coe, hΦQ_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      have h1 : (∑ j : Fin k, α j • (v₀ u ⟨j.1, lt_trans j.2 hk⟩ +
            ∑ τ : Fin N, ε τ • D_ψ τ u ⟨j.1, lt_trans j.2 hk⟩)) =
          (∑ j : Fin k, α j • v₀ u ⟨j.1, lt_trans j.2 hk⟩) +
            ∑ τ : Fin N, ε τ • ∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩) := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.smul_sum, hDψ_lt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      have h2 : (v₀ u ⟨k, hk⟩ + ∑ τ : Fin N, ε τ • D_ψ τ u ⟨k, hk⟩) =
          v₀ u ⟨k, hk⟩ + (∑ τ : Fin N, ε τ • (matrixCLM A ^ τ.1) C) +
            ∑ τ : Fin N, ε τ • R_op τ (b ⟨k, hk⟩) := by
        simp_rw [hDψ_eq, smul_add, Finset.sum_add_distrib, add_assoc]
      rw [h1, h2]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      abel
    have hE_norm : ‖E_pert‖ ≤ (N : ℝ) * η * (R_α + 1) * B_b := by
      refine ContinuousLinearMap.opNorm_le_bound E_pert (by positivity) fun ε ↦ ?_
      dsimp only [E_pert]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      calc ‖∑ τ : Fin N, ε τ • ((∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)) -
              R_op τ (b ⟨k, hk⟩))‖
          ≤ ∑ τ : Fin N, ‖ε τ • ((∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)) -
              R_op τ (b ⟨k, hk⟩))‖ := norm_sum_le _ _
        _ ≤ ∑ _τ : Fin N, ‖ε‖ * (η * (R_α + 1) * B_b) := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            rw [norm_smul]
            have hετ : ‖ε τ‖ ≤ ‖ε‖ := norm_le_pi_norm ε τ
            have hinner : ‖(∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)) -
                R_op τ (b ⟨k, hk⟩)‖ ≤ η * (R_α + 1) * B_b := by
              have hsum_k : ‖∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)‖ ≤
                  R_α * η * ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ := by
                calc ‖∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)‖
                    ≤ ∑ j : Fin k, ‖α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)‖ := norm_sum_le _ _
                  _ ≤ ∑ j : Fin k, R_α * (η * ‖b ⟨j.1, lt_trans j.2 hk⟩‖) := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      rw [norm_smul]
                      have hαj : ‖α j‖ ≤ R_α := (norm_le_pi_norm α j).trans hα_le
                      have hRb : ‖R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)‖ ≤
                          η * ‖b ⟨j.1, lt_trans j.2 hk⟩‖ :=
                        ((R_op τ).le_opNorm _).trans
                          (mul_le_mul_of_nonneg_right (hR_bd τ) (norm_nonneg _))
                      exact mul_le_mul hαj hRb (norm_nonneg _) hRα_pos.le
                  _ = R_α * η * ∑ j : Fin k, ‖b ⟨j.1, lt_trans j.2 hk⟩‖ := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun j _ ↦ by ring
                  _ ≤ R_α * η * ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      let emb : Fin k ↪ Fin (Module.finrank ℝ E) :=
                        ⟨Fin.castLE hk.le, Fin.castLE_injective hk.le⟩
                      have hsum_emb : ∑ j : Fin k, ‖b ⟨j.1, lt_trans j.2 hk⟩‖ =
                          ∑ j ∈ Finset.univ.map emb, ‖b j‖ := by
                        rw [Finset.sum_map]; rfl
                      rw [hsum_emb]
                      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
              have hbk : ‖R_op τ (b ⟨k, hk⟩)‖ ≤ η * B_b := by
                have hbk_le : ‖b ⟨k, hk⟩‖ ≤ B_b := by
                  have h1 : ‖b ⟨k, hk⟩‖ ≤ ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ :=
                    Finset.single_le_sum (f := fun j ↦ ‖b j‖) (fun _ _ ↦ norm_nonneg _)
                      (Finset.mem_univ _)
                  dsimp [B_b]; linarith
                exact ((R_op τ).le_opNorm _).trans
                  (mul_le_mul (hR_bd τ) hbk_le (norm_nonneg _) hη_nn)
              have hsum_le_B : ∑ j : Fin (Module.finrank ℝ E), ‖b j‖ ≤ B_b := by
                dsimp [B_b]; linarith
              calc ‖(∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)) -
                      R_op τ (b ⟨k, hk⟩)‖
                  ≤ ‖∑ j : Fin k, α j • R_op τ (b ⟨j.1, lt_trans j.2 hk⟩)‖ +
                      ‖R_op τ (b ⟨k, hk⟩)‖ := norm_sub_le _ _
                _ ≤ R_α * η * B_b + η * B_b :=
                    add_le_add (hsum_k.trans (mul_le_mul_of_nonneg_left hsum_le_B (by positivity)))
                      hbk
                _ = η * (R_α + 1) * B_b := by ring
            exact mul_le_mul hετ hinner (norm_nonneg _) (norm_nonneg _)
        _ = (N : ℝ) * η * (R_α + 1) * B_b * ‖ε‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hD_surj : Function.Surjective D_ε := by
      refine surjective_neg_equiv_add_of_norm_lt Φ_Q E_pert ?_
      have h1 : ‖E_pert‖ * ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ ≤
          (N : ℝ) * η * (R_α + 1) * B_b *
            (‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ + 1) :=
        mul_le_mul hE_norm (by linarith) (norm_nonneg _) (by positivity)
      linarith
    have hfderiv_comp : fderiv ℝ (F ∘ ι) 0 = D_ε := by
      rw [hcomp_eq]
      exact (D_ε.hasFDerivAt.const_add (F ((α, u), 0))).fderiv
    have hF_diff : DifferentiableAt ℝ F ((α, u), 0) :=
      (hF_cd.contDiffAt (hO_open.mem_nhds hu_ball)).differentiableAt (by norm_num)
    have hι_diff : DifferentiableAt ℝ ι 0 :=
      (differentiableAt_const (α, u)).prodMk differentiableAt_id
    have hchain : fderiv ℝ (F ∘ ι) 0 = (fderiv ℝ F ((α, u), 0)).comp (fderiv ℝ ι 0) :=
      fderiv_comp 0 hF_diff hι_diff
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hsurj_comp : Function.Surjective ((fderiv ℝ F ((α, u), 0)).comp (fderiv ℝ ι 0)) := by
      rw [← hchain, hfderiv_comp]; exact hD_surj
    exact Function.Surjective.of_comp hsurj_comp
  let X_O : Set O_open := {q : O_open | TauCeti.IsRegularPoint I_dom J_N F_O q}
  have hXO_open : IsOpen X_O := TauCeti.isOpen_setOf_isRegularPoint hFO_cmd le_rfl
  let X_E : Set E_dom := Subtype.val '' X_O
  have hXE_open : IsOpen X_E := hO_open.isOpenMap_subtype_val X_O hXO_open
  have hK_αu_comp : IsCompact (closedBall (0 : Fin k → ℝ) R_α ×ˢ K_p) :=
    (isCompact_closedBall (0 : Fin k → ℝ) R_α).prod hKp_comp
  have hsub_XE : (closedBall (0 : Fin k → ℝ) R_α ×ˢ K_p) ×ˢ ({0} : Set (Fin N → ℝ)) ⊆ X_E := by
    rintro ⟨⟨α, u⟩, ε⟩ ⟨⟨hα, hu⟩, rfl⟩
    let q₀ : O_open := ⟨((α, u), 0), hKp_sub hu⟩
    refine ⟨q₀, ?_, rfl⟩
    have hq₀ : TauCeti.IsRegularPoint I_dom J_N F q₀.1 := hreg_zero α hα u hu
    exact hq₀.comp (TauCeti.isRegularPoint_subtype_val (I := I_dom) q₀)
  obtain ⟨U_αu, U_X, _, hUX_open, hK_Uαu, h0_UX, hUX_sub⟩ :=
    generalized_tube_lemma hK_αu_comp isCompact_singleton hXE_open hsub_XE
  let X_open : TopologicalSpace.Opens E_dom := ⟨X_E, hXE_open⟩
  let F_X : X_open → EuclideanSpace ℝ (Fin N) := fun q ↦ F q.1
  have hval_X : ContMDiff I_dom I_dom (1 : WithTop ℕ∞) (Subtype.val : X_open → E_dom) := by
    simpa only [TauCeti.SmoothEmbedding.coe_ofOpens] using
      (TauCeti.SmoothEmbedding.ofOpens (I := I_dom) (n := (1 : WithTop ℕ∞)) X_open).contMDiff
  have hFX_cmd : ContMDiff I_dom J_N (1 : WithTop ℕ∞) F_X := by
    intro q
    obtain ⟨q₀, _, hq₀_eq⟩ := q.2
    have hq_O : q.1 ∈ O_set := hq₀_eq ▸ q₀.2
    exact (hF_cd.contDiffAt (hO_open.mem_nhds hq_O)).contMDiffAt.comp q (hval_X q)
  have h0_regval : TauCeti.IsRegularValue I_dom J_N F_X 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro q _
    obtain ⟨q₀, hq₀_reg, hq₀_eq⟩ := q.2
    have hq_reg : TauCeti.IsRegularPoint I_dom J_N F q.1 := by
      have h1 : TauCeti.IsRegularPoint I_dom J_N F q₀.1 := by
        change TauCeti.IsRegularPoint I_dom J_N F_O q₀ at hq₀_reg
        rw [TauCeti.isRegularPoint_iff] at hq₀_reg ⊢
        have hval_O : ContMDiff I_dom I_dom (1 : WithTop ℕ∞) (Subtype.val : O_open → E_dom) := by
          simpa only [TauCeti.SmoothEmbedding.coe_ofOpens] using
            (TauCeti.SmoothEmbedding.ofOpens (I := I_dom) (n := (1 : WithTop ℕ∞)) O_open).contMDiff
        have hF_md : MDifferentiableAt I_dom J_N F q₀.1 :=
          (hF_cd.contDiffAt (hO_open.mem_nhds q₀.2)).contMDiffAt.mdifferentiableAt (by norm_num)
        have hmcomp := mfderiv_comp (I := I_dom) (I' := I_dom) (I'' := J_N) q₀ hF_md
          (hval_O.mdifferentiableAt (by norm_num))
        change Function.Surjective (mfderiv I_dom J_N (F ∘ Subtype.val) q₀) at hq₀_reg
        rw [hmcomp] at hq₀_reg
        exact Function.Surjective.of_comp hq₀_reg
      exact hq₀_eq ▸ h1
    exact hq_reg.comp (TauCeti.isRegularPoint_subtype_val (I := I_dom) q)
  obtain ⟨cs_Z, hman_Z, hemb_Z, _⟩ := TauCeti.exists_regularFiber_smoothEmbedding
    (hm := le_rfl) hFX_cmd BoundarylessManifold.isInteriorPoint h0_regval
  let Z := {q : X_open // F_X q = 0}
  let _ : ChartedSpace (Fin (Module.finrank ℝ E_dom -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) Z := cs_Z
  have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E_dom -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) (1 : WithTop ℕ∞) Z := hman_Z
  let π_Z : Z → (Fin N → ℝ) := fun z ↦ z.1.1.2
  have hπ_cmd : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E_dom -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ)
      𝓘(ℝ, Fin N → ℝ) (1 : WithTop ℕ∞) π_Z :=
    (ContinuousLinearMap.snd ℝ ((Fin k → ℝ) × E) (Fin N → ℝ)).contMDiff.comp
      (hval_X.comp hemb_Z.contMDiff)
  have hdim_lt : Module.finrank ℝ (Fin (Module.finrank ℝ E_dom -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) <
      Module.finrank ℝ (Fin N → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    omega
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, Fin N → ℝ) (Set.range π_Z) :=
    (hπ_cmd.mdifferentiable (by norm_num)).isNullSet_range_of_finrank_lt_finrank hdim_lt
  have hdense_compl : Dense (Set.range π_Z)ᶜ := hnull.dense_compl
  let γ : (Fin N → ℝ) → C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    fun ε ↦ ω_cur + ∑ τ : Fin N, ε τ • ψ τ
  have hγ_open : IsOpen (U_X ∩ γ ⁻¹' U_cur) :=
    hUX_open.inter (hU_open.preimage (continuous_affine_finset_sum_weakWhitney_imm ω_cur ψ))
  have hγ_ne : (U_X ∩ γ ⁻¹' U_cur).Nonempty := by
    refine ⟨0, h0_UX (mem_singleton 0), ?_⟩
    simpa [γ] using hω_cur
  obtain ⟨ε_star, ⟨hε_UX, hε_Ucur⟩, hε_not_range⟩ :=
    hdense_compl.inter_open_nonempty _ hγ_open hγ_ne
  refine ⟨γ ε_star, hε_Ucur, fun u huK ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro β hβ_sum
  have hu_tgt : u ∈ φ_c.target := hball_tgt (hKp_sub huK)
  have hlast_zero : β (Fin.last k) = 0 := by
    by_contra hlast_ne
    let α : Fin k → ℝ := fun j ↦ -(β (Fin.last k))⁻¹ * β j.castSucc
    have hsplit : ∑ j : Fin (k + 1), β j •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, by omega⟩) =
        (∑ j : Fin k, β j.castSucc •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, lt_trans j.2 hk⟩)) +
        β (Fin.last k) •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨k, hk⟩) := Fin.sum_univ_castSucc _
    rw [hsplit] at hβ_sum
    have hα_eq : ∑ j : Fin k, α j •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, lt_trans j.2 hk⟩) =
        fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b ⟨k, hk⟩) := by
      have h1 : β (Fin.last k) •
            fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b ⟨k, hk⟩) =
          -(∑ j : Fin k, β j.castSucc •
            fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
              (b ⟨j.1, lt_trans j.2 hk⟩)) := eq_neg_of_add_eq_zero_right hβ_sum
      have h2 := congrArg ((β (Fin.last k))⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hlast_ne, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [α]
      rw [neg_mul, neg_smul, mul_smul]
    obtain ⟨hli_bd, hvk_bd⟩ := hU_bd (γ ε_star) hε_Ucur u huK
    have hα_norm_le : ‖α‖ ≤ R_α := by
      have h1 : c_li * ‖α‖ ≤ M_v := (hli_bd α).trans (by rw [hα_eq]; exact hvk_bd)
      have h2 : ‖α‖ ≤ M_v / c_li := (le_div_iff₀ hc_pos).mpr (by linarith)
      have h3 : M_v / c_li ≤ (M_v + 1) / c_li :=
        div_le_div_of_nonneg_right (by linarith) hc_pos.le
      dsimp [R_α]; linarith
    have hα_mem : α ∈ closedBall (0 : Fin k → ℝ) R_α := by
      simpa [mem_closedBall, dist_zero_right] using hα_norm_le
    have hp_X : ((α, u), ε_star) ∈ X_E :=
      hUX_sub (mk_mem_prod (hK_Uαu (mk_mem_prod hα_mem huK)) hε_UX)
    have hF_zero : F ((α, u), ε_star) = 0 := by
      have hsub := sub_eq_zero.mpr hα_eq
      dsimp only [F]
      have hterm_j : ∀ j : Fin k,
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, lt_trans j.2 hk⟩) =
          v₀ u ⟨j.1, lt_trans j.2 hk⟩ +
            ∑ τ : Fin N, ε_star τ • D_ψ τ u ⟨j.1, lt_trans j.2 hk⟩ := fun j ↦
        fderiv_chart_affine_sum_apply Θ m₀ hu_tgt ω_cur ψ ε_star (b ⟨j.1, lt_trans j.2 hk⟩)
      have hterm_k :
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b ⟨k, hk⟩) =
          v₀ u ⟨k, hk⟩ + ∑ τ : Fin N, ε_star τ • D_ψ τ u ⟨k, hk⟩ :=
        fderiv_chart_affine_sum_apply Θ m₀ hu_tgt ω_cur ψ ε_star (b ⟨k, hk⟩)
      simp_rw [hterm_j, hterm_k] at hsub
      exact hsub
    exact hε_not_range ⟨⟨⟨((α, u), ε_star), hp_X⟩, hF_zero⟩, rfl⟩
  have hcast_zero : ∀ j : Fin k, β j.castSucc = 0 := by
    have hsplit : ∑ j : Fin (k + 1), β j •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, by omega⟩) =
        (∑ j : Fin k, β j.castSucc •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨j.1, lt_trans j.2 hk⟩)) +
        β (Fin.last k) •
          fderiv ℝ ((Θ (γ ε_star) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
            (b ⟨k, hk⟩) := Fin.sum_univ_castSucc _
    rw [hsplit, hlast_zero, zero_smul, add_zero] at hβ_sum
    have hbd := (hU_bd (γ ε_star) hε_Ucur u huK).1 (fun j : Fin k ↦ β j.castSucc)
    rw [hβ_sum, norm_zero] at hbd
    have hnorm0 : ‖fun j : Fin k ↦ β j.castSucc‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hbd hc_pos) (norm_nonneg _)
    have hfun0 : (fun j : Fin k ↦ β j.castSucc) = 0 := norm_eq_zero.mp hnorm0
    intro j
    exact congrFun hfun0 j
  intro i
  refine Fin.lastCases hlast_zero hcast_zero i

end SingleBallSubmersionStep

end Papers.arxiv_2108_05024
