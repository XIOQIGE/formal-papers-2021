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
public import Papers.arxiv_2108_05024.PeriodicImmersionDensity
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Papers.arxiv_2108_05024.ImmersiveGSStep2
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Generic Immersivity of Linear Generalized Synchronizations (Theorem 3.1)

This file formalizes Step 2 (non-periodic local immersion density) and the complete statement of
Theorem 3.1 (`Theorem immersion`, `RC21.tex:306-319`, proof `RC21.tex:444-575`) of Grigoryeva,
Hart, and Ortega (*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`) under
standard Lean axioms and the exact literal hypotheses of the paper:

1. **Step 2 (local non-periodic immersion density)**:
   `exists_local_immersion_perturbation_nonperiodic` produces an arbitrarily small weak-Whitney
   `C^2` perturbation making `\Theta \omega'` immersive on an open neighborhood of any
   non-periodic point, via rank-by-rank induction (`k = 0, \dots, q`), uniform orbit disjointness,
   the automatic chart-derivative tail bound from `AutoContraction`, and the single-ball
   submersion + Sard rank increment from `ImmersiveGSStep2`.
2. **Theorem 3.1 (`isOpen_and_dense_setOf_isImmersion_linearGS` and
   `isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin`)**:
   combines Step 1 (`exists_periodic_immersion_perturbation`), Step 2 on a finite compact chart
   cover of the non-periodic complement, and openness of immersions on compact manifolds.

## Main declarations

* `exists_local_immersion_perturbation_nonperiodic`
* `isOpen_and_dense_setOf_isImmersion_linearGS`
* `isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin`

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 3 (`RC21.tex:306-319`, Theorem 3.1 `Theorem immersion`):
    `isOpen_and_dense_setOf_isImmersion_linearGS`,
    `isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin`.
  - Section 3 (`RC21.tex:444-575`, Step 2 and global assembly):
    `exists_local_immersion_perturbation_nonperiodic`,
    `isOpen_and_dense_setOf_isImmersion_linearGS`.
-/

public section

namespace Papers.arxiv_2108_05024

open Filter Function Manifold Metric Set Topology
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

/-! ### 1. Openness of Differential Injectivity on Compact Subsets -/

section CompactOpenness

private theorem curryFin1_iteratedFDerivWithin_eq_fderiv_gs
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

private theorem isOpen_setOf_injective_mfderiv_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    {S : Set M} (hS_comp : IsCompact S) :
    IsOpen {f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯ |
      ∀ x ∈ S, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)} := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  have hn : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  have hloc : ∀ x : S, ∃ O : Set M, IsOpen O ∧ x.1 ∈ O ∧
      ∀ᶠ f : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ in 𝓝 f₀,
        ∀ z ∈ O, Function.Injective (mfderiv I J f z) := by
    intro ⟨x, hxS⟩
    set φ_c := extChartAt I x
    set ψ_c := extChartAt J (f₀ x)
    set w₀ : E := φ_c x
    have hw₀ : w₀ ∈ φ_c.target := mem_extChartAt_target x
    have hf₀x : f₀ (φ_c.symm w₀) ∈ ψ_c.source := by
      rw [extChartAt_to_inv]; exact mem_extChartAt_source (f₀ x)
    let V : Set (E [×1]→L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      (continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))) ⁻¹'
        {L : E →L[ℝ] EuclideanSpace ℝ (Fin N) | Function.Injective L}
    have hV_open : IsOpen V :=
      ContinuousLinearMap.isOpen_injective.preimage
        (continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))).continuous
    have hV_mem : V ∈ 𝓝 (iteratedFDerivWithin ℝ 1 (ψ_c ∘ f₀ ∘ φ_c.symm) φ_c.target w₀) := by
      refine hV_open.mem_nhds ?_
      change Function.Injective (continuousMultilinearCurryFin1 ℝ E (EuclideanSpace ℝ (Fin N))
        (iteratedFDerivWithin ℝ 1 (ψ_c ∘ f₀ ∘ φ_c.symm) φ_c.target w₀))
      rw [curryFin1_iteratedFDerivWithin_eq_fderiv_gs (ψ_c ∘ f₀ ∘ φ_c.symm) x hw₀]
      exact (ContMDiffMap.injective_fderiv_extChartAt_iff f₀ hn
        (mem_extChartAt_source x) (mem_extChartAt_source (f₀ x))).mpr (hf₀ x hxS)
    have ht1 : ∀ᶠ p : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ × E in
        𝓝 f₀ ×ˢ 𝓝[φ_c.target] w₀, p.1 (φ_c.symm p.2) ∈ ψ_c.source :=
      ContMDiffMap.eventually_mem_extChartAt_source hw₀ hf₀x
    have ht2 : ∀ᶠ p : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ × E in
        𝓝 f₀ ×ˢ 𝓝[φ_c.target] w₀,
        iteratedFDerivWithin ℝ 1 (ψ_c ∘ p.1 ∘ φ_c.symm) φ_c.target p.2 ∈ V :=
      (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw₀ hf₀x h1).eventually hV_mem
    have ht : ∀ᶠ p : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ × E in
        𝓝 f₀ ×ˢ 𝓝 w₀, p.1 (φ_c.symm p.2) ∈ ψ_c.source ∧
        iteratedFDerivWithin ℝ 1 (ψ_c ∘ p.1 ∘ φ_c.symm) φ_c.target p.2 ∈ V := by
      rw [← (isOpen_extChartAt_target x).nhdsWithin_eq hw₀]
      exact ht1.and ht2
    rw [← nhds_prod_eq] at ht
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨W', hW'sub, hW'open, hw₀W'⟩ := _root_.mem_nhds_iff.mp hW
    let O : Set M := φ_c.source ∩ φ_c ⁻¹' (φ_c.target ∩ W')
    have hO_open : IsOpen O :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        ((isOpen_extChartAt_target x).inter hW'open)
    refine ⟨O, hO_open, ⟨mem_extChartAt_source x, hw₀, hw₀W'⟩,
      Filter.eventually_of_mem hU fun f hfU z hzO ↦ ?_⟩
    have hp := hUW (mk_mem_prod hfU (hW'sub hzO.2.2))
    have hfz_src : f z ∈ ψ_c.source := by simpa only [φ_c.left_inv hzO.1] using hp.1
    refine (ContMDiffMap.injective_fderiv_extChartAt_iff f hn hzO.1 hfz_src).mp ?_
    rw [← curryFin1_iteratedFDerivWithin_eq_fderiv_gs (ψ_c ∘ f ∘ φ_c.symm) x hzO.2.1]
    exact hp.2
  choose O hO_open hO_mem hO_ev using hloc
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover O hO_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hO_mem ⟨x, hx⟩⟩
  have hU : ∀ᶠ f : C^(2 : WithTop ℕ∞)⟮I, M; J, EuclideanSpace ℝ (Fin N)⟯ in 𝓝 f₀,
      ∀ x ∈ t, ∀ z ∈ O x, Function.Injective (mfderiv I J f z) :=
    (Filter.eventually_all_finset t).mpr fun x _ ↦ hO_ev x
  filter_upwards [hU] with f hf z hzS
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hzS)
  exact hf x hx z hzx

end CompactOpenness

/-! ### 2. Compact Chart-Subset & Local Non-Periodic Immersion Perturbation (Step 2) -/

section NonPeriodicStep2

private theorem exists_chart_compact_immersion_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (m₀ : M) {K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ (extChartAt I m₀).target)
    (hK_np : ∀ u ∈ K, (extChartAt I m₀).symm u ∉ periodicPoints φ)
    {U : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U)
    {ω₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hω₀ : ω₀ ∈ U) :
    ∃ ω' ∈ U, ∀ u ∈ K,
      Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω') ((extChartAt I m₀).symm u)) := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  rcases K.eq_empty_or_nonempty with rfl | ⟨u_ne, hu_ne⟩
  · exact ⟨ω₀, hω₀, fun _ h ↦ False.elim h⟩
  set φ_c := extChartAt I m₀
  let q := Module.finrank ℝ E
  let b : Module.Basis (Fin q) ℝ E := Module.finBasis ℝ E
  obtain ⟨N_cov, c_cov, K_cov, hK_cov⟩ :=
    TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  have hloc_cb : ∀ u : K, ∃ δ > 0, closedBall u.1 δ ⊆ φ_c.target := fun ⟨u, huK⟩ ↦
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_extChartAt_target m₀).mem_nhds (hK_sub huK))
  choose δ_u hδu_pos hδu_sub using hloc_cb
  obtain ⟨s_cov, hs_cov⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ ball p.1 (δ_u p / 2))
    (fun _ ↦ isOpen_ball)
    (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (half_pos (hδu_pos _))⟩)
  obtain ⟨p₀, hp₀_s, _⟩ := mem_iUnion₂.mp (hs_cov hu_ne)
  have hs_ne : s_cov.Nonempty := ⟨p₀, hp₀_s⟩
  let K_big : Set E := ⋃ p ∈ s_cov, closedBall p.1 (δ_u p)
  have hKbig_comp : IsCompact K_big := s_cov.isCompact_biUnion fun p _ ↦ isCompact_closedBall _ _
  have hKbig_sub : K_big ⊆ φ_c.target := by
    intro z hz
    obtain ⟨p, _, hzp⟩ := mem_iUnion₂.mp hz
    exact hδu_sub p hzp
  let r₀ : ℝ := min 1 (s_cov.inf' hs_ne fun p ↦ δ_u p / 2)
  have hr₀_pos : 0 < r₀ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ half_pos (hδu_pos p))
  have hcb_in_Kbig : ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ → closedBall u r ⊆ K_big := by
    intro u huK r _ hr_le z hz
    obtain ⟨p, hp_s, hup⟩ := mem_iUnion₂.mp (hs_cov huK)
    have hr_p : r ≤ δ_u p / 2 := hr_le.trans ((min_le_right _ _).trans
      (Finset.inf'_le (fun p' ↦ δ_u p' / 2) hp_s))
    rw [mem_ball] at hup
    rw [mem_closedBall] at hz
    refine mem_iUnion₂.mpr ⟨p, hp_s, ?_⟩
    rw [mem_closedBall]
    have htri := dist_triangle z u p.1
    linarith
  have hper_pts_fin : (Function.periodicPts (φ.symm : M → M)).Finite := by
    rwa [← periodicPoints_eq_periodicPts φ]
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ :=
    exists_chart_deriv_tail_bound_of_continuous_linearGS φ hper_pts_fin A C hρ hreach Θ hΘ_apply
      hΘ_cont c_cov K_cov hK_cov m₀ hKbig_comp hKbig_sub
  obtain ⟨κ, hκ_pos, hbumps⟩ :=
    exists_uniform_c1_coord_bumps φ c_cov K_cov (N := N) m₀ hKbig_comp hKbig_sub hr₀_pos b
  let b_Q := basisOfLinearIndependentOfCardEqFinrank'
    (fun τ : Fin N ↦ (matrixCLM A ^ τ.1) C) hreach
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  let Φ_Q : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    b_Q.equivFun.symm.toContinuousLinearEquiv
  let C_Q : ℝ := ‖(Φ_Q.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))‖ + 1
  have hCQ_pos : 0 < C_Q := by positivity
  let B_b : ℝ := 1 + ∑ j : Fin q, ‖b j‖
  have hBb_pos : 0 < B_b := by
    have : 0 ≤ ∑ j : Fin q, ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [B_b]; linarith
  have hind : ∀ k : ℕ, (hk : k ≤ q) →
      ∃ ω ∈ U, ∀ u ∈ K, LinearIndependent ℝ (fun j : Fin k ↦
        fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
          (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨ω₀, hω₀, fun _ _ ↦ linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk_succ
      have hk_lt : k < q := Nat.lt_of_succ_le hk_succ
      obtain ⟨ω_k, hωk_U, hωk_li⟩ := ih hk_lt.le
      obtain ⟨c_li, M_v, U_bd_f, hc_pos, hMv_pos, hUbd_open, hωk_bdf, hUbd_prop⟩ :=
        exists_uniform_li_and_norm_bounds_open m₀ b hk_lt.le hK_comp hK_sub (Θ ω_k) hωk_li
      let U_bd : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := U ∩ Θ ⁻¹' U_bd_f
      have hUbd_open' : IsOpen U_bd := hU_open.inter (hUbd_open.preimage hΘ_cont)
      have hωk_bd : ω_k ∈ U_bd := ⟨hωk_U, hωk_bdf⟩
      let R_α : ℝ := (M_v + 1) / c_li + 1
      have hRα_pos : 0 < R_α := by positivity
      let coeff : ℝ := (N : ℝ) * (C_tail * κ) * (R_α + 1) * B_b * C_Q
      have hcoeff_pos : 0 < coeff := by
        have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        positivity
      have htail_lim : Tendsto (fun T : ℕ ↦ coeff *
          ∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
        simpa using (tendsto_tsum_norm_matrixCLM_pow_rpow_half A hρ).const_mul coeff
      have hev_T : ∀ᶠ T : ℕ in atTop,
          coeff * (∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2)) < 1 / 2 :=
        htail_lim.eventually (Iio_mem_nhds (by norm_num))
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_T
      let T : ℕ := max N T₀
      have hNT : N ≤ T := le_max_left N T₀
      have hT_small : coeff * (∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2)) < 1 / 2 :=
        hT₀ T (le_max_right N T₀)
      let tail_T : ℝ := ∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2)
      let η : ℝ := C_tail * κ * tail_T
      have hη_nn : 0 ≤ η :=
        mul_nonneg (mul_nonneg hCtail_pos.le hκ_pos.le)
          (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have hη_small : (N : ℝ) * η * (R_α + 1) * B_b * C_Q < 1 / 2 := by
        have heq : (N : ℝ) * η * (R_α + 1) * B_b * C_Q = coeff * tail_T := by
          dsimp only [η, coeff]; ring
        rw [heq]; exact hT_small
      obtain ⟨r, hr_pos, hr_le, hdisj⟩ :=
        exists_uniform_orbit_disjoint_radius φ m₀ hK_comp hK_sub hK_np hr₀_pos T
      obtain ⟨s_balls, hs_balls⟩ := hK_comp.elim_finite_subcover
        (fun p : K ↦ ball p.1 (r / 4)) (fun _ ↦ isOpen_ball)
        (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (by positivity)⟩)
      have hinner : ∀ s : Finset K,
          ∃ ω ∈ U_bd, ∀ p ∈ s, ∀ u ∈ K ∩ closedBall p.1 (r / 4),
            LinearIndependent ℝ (fun j : Fin (k + 1) ↦
              fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
                (b ⟨j.1, lt_of_lt_of_le j.2 hk_succ⟩)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨ω_k, hωk_bd, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        | @insert p s hp_not ih_s =>
          obtain ⟨ω_cur, hωcur_bd, hωcur_s⟩ := ih_s
          let K_of : K → Set E := fun p' ↦ K ∩ closedBall p'.1 (r / 4)
          have hKof_comp : ∀ p' : K, IsCompact (K_of p') := fun p' ↦
            hK_comp.inter_right isClosed_closedBall
          have hKof_sub : ∀ p' : K, K_of p' ⊆ φ_c.target := fun _ _ hu ↦ hK_sub hu.1
          let U_cur : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
            U_bd ∩ ⋂ p' ∈ s, Θ ⁻¹' {f | ∀ u ∈ K_of p', LinearIndependent ℝ (fun j : Fin (k + 1) ↦
              fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
                (b ⟨j.1, lt_of_lt_of_le j.2 hk_succ⟩))}
          have hUcur_open : IsOpen U_cur :=
            hUbd_open'.inter (isOpen_biInter_finset fun p' _ ↦
              (isOpen_setOf_chart_linearIndependent_on_compact m₀ b hk_succ (hKof_comp p')
                (hKof_sub p')).preimage hΘ_cont)
          have hωcur_U : ω_cur ∈ U_cur :=
            ⟨hωcur_bd, mem_iInter₂.mpr fun p' hp' ↦ hωcur_s p' hp'⟩
          have hcb_p : closedBall p.1 r ⊆ K_big := hcb_in_Kbig p.1 p.2 r hr_pos hr_le
          have hball_tgt : ball p.1 (r / 2) ⊆ φ_c.target :=
            (Metric.ball_subset_ball (by linarith)).trans
              (ball_subset_closedBall.trans (hcb_p.trans hKbig_sub))
          have hKp_sub : K_of p ⊆ ball p.1 (r / 2) := fun u hu ↦ by
            rw [mem_ball]; have h1 : dist u p.1 ≤ r / 4 := mem_closedBall.mp hu.2; linarith
          choose ψ hψ_supp hψ_deriv hψ_sem using
            fun τ : Fin N ↦ hbumps p.1 r hr_pos hr_le hcb_p τ ⟨k, hk_lt⟩
          have hψ_approx : ∀ (τ : Fin N), ∀ u ∈ ball p.1 (r / 2),
              ‖fderiv ℝ ((Θ (ψ τ) : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u -
                ((b.coord ⟨k, hk_lt⟩).toContinuousLinearMap).smulRight
                  ((matrixCLM A ^ τ.1) C)‖ ≤ η := by
            intro τ u hu_b
            have hu_Kbig : u ∈ K_big :=
              hcb_p (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu_b))
            have hu_tgt : u ∈ φ_c.target := hKbig_sub hu_Kbig
            have htb := hCtail (ψ τ) u hu_Kbig T
            rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds hu_tgt)] at htb
            have hsum_eq : ∑ t ∈ Finset.range T,
                (fderivWithin ℝ (((ψ τ : M → ℝ) ∘ (φ.symm^[t])) ∘ φ_c.symm) φ_c.target u).smulRight
                  ((matrixCLM A ^ t) C) =
                ((b.coord ⟨k, hk_lt⟩).toContinuousLinearMap).smulRight
                  ((matrixCLM A ^ τ.1) C) := by
              rw [Finset.sum_eq_single τ.1]
              · rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds hu_tgt),
                  hψ_deriv τ u hu_b]
              · intro t ht hne
                have ht_lt : t < T := Finset.mem_range.mp ht
                have hτ_lt : τ.1 < T := lt_of_lt_of_le τ.2 hNT
                have hdisj_t := hdisj p.1 p.2 t ht_lt τ.1 hτ_lt hne
                have hev0 : (((ψ τ : M → ℝ) ∘ (φ.symm^[t])) ∘ φ_c.symm) =ᶠ[𝓝 u] 0 := by
                  filter_upwards [isOpen_ball.mem_nhds
                    (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hu_b)] with z hz
                  have hz_not : (φ.symm^[t]) (φ_c.symm z) ∉ tsupport (ψ τ : M → ℝ) := fun hmem ↦
                    Set.disjoint_left.mp hdisj_t ⟨φ_c.symm z, ⟨z, hz, rfl⟩, rfl⟩ (hψ_supp τ hmem)
                  change (ψ τ : M → ℝ) ((φ.symm^[t]) (φ_c.symm z)) = 0
                  exact image_eq_zero_of_notMem_tsupport hz_not
                rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds hu_tgt),
                  hev0.fderiv_eq, fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_smulRight]
              · intro habs
                exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le τ.2 hNT)) habs
            rw [hsum_eq] at htb
            refine htb.trans ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hψ_sem τ) hCtail_pos.le)
              (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          have hUcur_bd : ∀ ω ∈ U_cur, ∀ u ∈ K_of p,
              (∀ α : Fin k → ℝ, c_li * ‖α‖ ≤ ‖∑ j : Fin k, α j •
                fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u
                  (b ⟨j.1, lt_trans j.2 hk_lt⟩)‖) ∧
              ‖fderiv ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b ⟨k, hk_lt⟩)‖ ≤
                M_v := fun ω hω u hu ↦
            ⟨(hUbd_prop (Θ ω) hω.1.2 u hu.1).1, (hUbd_prop (Θ ω) hω.1.2 u hu.1).2 ⟨k, hk_lt⟩⟩
          obtain ⟨ω', hω'_Ucur, hω'_Kp⟩ := exists_single_ball_rank_increment h2qN A C hreach Θ m₀ b
            hk_lt hball_tgt (hKof_comp p) hKp_sub hc_pos hMv_pos hUcur_open hUcur_bd hωcur_U ψ
            hη_nn hψ_approx hη_small
          refine ⟨ω', hω'_Ucur.1, fun p' hp' ↦ ?_⟩
          rcases Finset.mem_insert.mp hp' with rfl | hp's
          · exact hω'_Kp
          · exact mem_iInter₂.mp hω'_Ucur.2 p' hp's
      obtain ⟨ω_next, hωnext_bd, hωnext_all⟩ := hinner s_balls
      refine ⟨ω_next, hωnext_bd.1, fun u huK ↦ ?_⟩
      obtain ⟨p, hp_s, hup⟩ := mem_iUnion₂.mp (hs_balls huK)
      exact hωnext_all p hp_s u ⟨huK, ball_subset_closedBall hup⟩
  obtain ⟨ω', hω'U, hω'_li⟩ := hind q le_rfl
  refine ⟨ω', hω'U, fun u huK ↦ ?_⟩
  have hu_tgt : u ∈ φ_c.target := hK_sub huK
  have hlin_inj : Function.Injective
      (fderiv ℝ ((Θ ω' : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [← b.sum_repr v] at hv ⊢
    rw [map_sum] at hv
    have hsum : ∑ j : Fin q, (b.repr v j) •
        fderiv ℝ ((Θ ω' : M → EuclideanSpace ℝ (Fin N)) ∘ φ_c.symm) u (b j) = 0 := by
      simpa only [map_smul] using hv
    have hcoeff : ∀ j : Fin q, b.repr v j = 0 :=
      Fintype.linearIndependent_iff.mp (hω'_li u huK) (fun j ↦ b.repr v j) hsum
    simp [hcoeff]
  have hx_src : φ_c.symm u ∈ φ_c.source := φ_c.map_target hu_tgt
  have hfx_src : Θ ω' (φ_c.symm u) ∈
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (0 : EuclideanSpace ℝ (Fin N))).source := by
    rw [extChartAt_model_space_eq_id]; exact mem_univ _
  refine (ContMDiffMap.injective_fderiv_extChartAt_iff (Θ ω') (by norm_num) hx_src hfx_src).mp ?_
  have hre : extChartAt I m₀ (φ_c.symm u) = u := φ_c.right_inv hu_tgt
  simpa only [hre, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
    hlin_inj

/-- **Step 2 (local non-periodic immersion density, `RC21.tex:444-568`).**
Around any non-periodic point `m_0 \notin \mathrm{periodicPoints}(\phi)` and any weak-Whitney open
neighborhood `U` of `\omega_0 \in C^2(M, \mathbb{R})`, under `2 \dim M \le N`, `\rho(A) < 1`,
reachability of `(A, C)`, finiteness of `periodicPoints \phi`, and continuity of `\Theta`, there
exist an open neighborhood `W_m \subseteq M` of `m_0` and a perturbed observation `\omega' \in U`
such that `mfderiv (\Theta \omega') x` is injective for every `x \in W_m`. -/
theorem exists_local_immersion_perturbation_nonperiodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    {m₀ : M} (hm₀_np : m₀ ∉ periodicPoints φ)
    {U : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U)
    {ω₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hω₀ : ω₀ ∈ U) :
    ∃ (W_m : Set M) (ω' : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯),
      IsOpen W_m ∧ m₀ ∈ W_m ∧ ω' ∈ U ∧
      ∀ x ∈ W_m, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω') x) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | _
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    refine ⟨Set.univ, ω₀, isOpen_univ, mem_univ m₀, hω₀, fun x _ u v _ ↦
      (tangentSpaceCastModel I x).injective (Subsingleton.elim _ _)⟩
  set φ_c := extChartAt I m₀
  have hopen_tgt : IsOpen (φ_c.target ∩ φ_c.symm ⁻¹' (periodicPoints φ)ᶜ) :=
    (continuousOn_extChartAt_symm m₀).isOpen_inter_preimage (isOpen_extChartAt_target m₀)
      hper_fin.isClosed.isOpen_compl
  have hz₀_mem : φ_c m₀ ∈ φ_c.target ∩ φ_c.symm ⁻¹' (periodicPoints φ)ᶜ :=
    ⟨mem_extChartAt_target m₀, by simpa [φ_c, extChartAt_to_inv] using hm₀_np⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopen_tgt.mem_nhds hz₀_mem)
  obtain ⟨ω', hω'U, hω'_inj⟩ := exists_chart_compact_immersion_perturbation φ hper_fin h2qN
    A C hρ hreach Θ hΘ_apply hΘ_cont m₀ (isCompact_closedBall (φ_c m₀) r)
    (fun u hu ↦ (hr_sub hu).1) (fun u hu ↦ (hr_sub hu).2) hU_open hω₀
  let W_m : Set M := φ_c.source ∩ φ_c ⁻¹' ball (φ_c m₀) r
  have hWm_open : IsOpen W_m :=
    (continuousOn_extChartAt m₀).isOpen_inter_preimage (isOpen_extChartAt_source m₀) isOpen_ball
  refine ⟨W_m, ω', hWm_open, ⟨mem_extChartAt_source m₀, mem_ball_self hr_pos⟩, hω'U, fun x hx ↦ ?_⟩
  have h1 := hω'_inj (φ_c x) (ball_subset_closedBall hx.2)
  rwa [φ_c.left_inv hx.1] at h1

end NonPeriodicStep2

/-! ### 3. Main Theorem 3.1: Generic Immersivity of Linear Generalized Synchronizations -/

section TheoremImmersion

/-- **Theorem 3.1 (`Theorem immersion`, `RC21.tex:306-319`).**
Let `\phi \in \mathrm{Diff}^2(M)` on a compact boundaryless `C^2` manifold `M` with finitely many
periodic points, let `(A, C)` be a reachable linear reservoir system with `N \ge 2 \dim M` and
`\rho(A) < 1`, and let `\Theta : C^2(M, \mathbb{R}) \to C^2(M, \mathbb{R}^N)` be the continuous
linear generalized synchronization operator. Under the periodic-point distinct-eigenvalue,
spectral-radius, and periodic-orbit linear-independence hypotheses, the set of observations
`\omega \in C^2(M, \mathbb{R})` for which `\Theta \omega` is a `C^2` immersion is open and dense
in the weak Whitney `C^2` topology. -/
theorem isOpen_and_dense_setOf_isImmersion_linearGS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (hper_cond : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ)))))) :
    IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} ∧
      Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  refine ⟨(ContMDiffMap.isOpen_setOf_isImmersion (by norm_num)).preimage hΘ_cont, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU_open ⟨ω₀, hω₀⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | _
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    refine ⟨ω₀, ⟨hω₀, ?_⟩⟩
    exact (Θ ω₀).contMDiff.isImmersion_of_injective_mfderiv (by norm_num)
      fun x u v _ ↦ (tangentSpaceCastModel I x).injective (Subsingleton.elim _ _)
  -- Step 1: Perturb to an observation immersive on an open neighborhood V_per of periodicPoints φ.
  obtain ⟨ω₁, V_per, hω₁_U, hVper_open, hper_sub, hω₁_Vper⟩ :=
    exists_periodic_immersion_perturbation φ hper_fin A C hρ Θ hΘ_apply hΘ_cont hper_cond
      hU_open hω₀
  -- Separate periodicPoints φ from V_perᶜ inside the compact Hausdorff (hence normal) space M.
  obtain ⟨V_per', W_out, hVper'_open, hWout_open, hper_V', hVper_W, hVW_disj⟩ :=
    normal_separation hper_fin.isClosed hVper_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hper_sub)
  let K_per : Set M := closure V_per'
  have hKper_comp : IsCompact K_per := isClosed_closure.isCompact
  have hKper_sub : K_per ⊆ V_per := by
    have h1 : K_per ⊆ W_outᶜ :=
      closure_minimal (Set.disjoint_left.mp hVW_disj) hWout_open.isClosed_compl
    exact h1.trans (compl_subset_comm.mp hVper_W)
  let ℳ : Set M := V_per'ᶜ
  have hM_comp : IsCompact ℳ := hVper'_open.isClosed_compl.isCompact
  have hM_np : ∀ x ∈ ℳ, x ∉ periodicPoints φ := fun x hxM hxper ↦ hxM (hper_V' hxper)
  -- Cover the compact non-periodic remainder ℳ by finitely many compact chart balls.
  have hloc_chart : ∀ x : ℳ, ∃ r > 0,
      closedBall (extChartAt I x.1 x.1) r ⊆
        (extChartAt I x.1).target ∩ (extChartAt I x.1).symm ⁻¹' (periodicPoints φ)ᶜ := by
    intro ⟨x, hxM⟩
    have hopen : IsOpen ((extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (periodicPoints φ)ᶜ) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        hper_fin.isClosed.isOpen_compl
    have hmem : extChartAt I x x ∈ (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (periodicPoints φ)ᶜ :=
      ⟨mem_extChartAt_target x, by simpa [extChartAt_to_inv] using hM_np x hxM⟩
    exact Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
  choose r_x hrx_pos hrx_sub using hloc_chart
  let O_x : ℳ → Set M := fun x ↦
    (extChartAt I x.1).source ∩ (extChartAt I x.1) ⁻¹' ball (extChartAt I x.1 x.1) (r_x x)
  have hOx_open : ∀ x : ℳ, IsOpen (O_x x) := fun x ↦
    (continuousOn_extChartAt x.1).isOpen_inter_preimage (isOpen_extChartAt_source x.1) isOpen_ball
  obtain ⟨s_fin, hs_cov⟩ := hM_comp.elim_finite_subcover O_x hOx_open
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨mem_extChartAt_source x, mem_ball_self (hrx_pos _)⟩⟩)
  let S_x : ℳ → Set M := fun x ↦
    (extChartAt I x.1).symm '' closedBall (extChartAt I x.1 x.1) (r_x x)
  have hSx_comp : ∀ x : ℳ, IsCompact (S_x x) := fun x ↦
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x.1).mono fun u hu ↦ (hrx_sub x hu).1)
  have hOx_sub_Sx : ∀ x : ℳ, O_x x ⊆ S_x x := fun x z hz ↦
    ⟨extChartAt I x.1 z, ball_subset_closedBall hz.2, (extChartAt I x.1).left_inv hz.1⟩
  -- Step 2: Finite induction over s ⊆ s_fin preserving immersivity on K_per and previous balls.
  have hstep2 : ∀ s : Finset ℳ,
      ∃ ω ∈ U,
        (∀ z ∈ K_per, Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω) z)) ∧
        (∀ x ∈ s, ∀ z ∈ S_x x, Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω) z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨ω₁, hω₁_U, fun z hz ↦ hω₁_Vper z (hKper_sub hz),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s ha_not ih =>
      obtain ⟨ω_cur, hωcur_U, hωcur_per, hωcur_s⟩ := ih
      let U_next : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
        U ∩ Θ ⁻¹' {f | ∀ z ∈ K_per, Function.Injective
            (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f z)} ∩
          ⋂ x ∈ s, Θ ⁻¹' {f | ∀ z ∈ S_x x, Function.Injective
            (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f z)}
      have hUnext_open : IsOpen U_next :=
        (hU_open.inter
            ((isOpen_setOf_injective_mfderiv_on_compact hKper_comp).preimage hΘ_cont)).inter
          (isOpen_biInter_finset fun x _ ↦
            (isOpen_setOf_injective_mfderiv_on_compact (hSx_comp x)).preimage hΘ_cont)
      have hωcur_Unext : ω_cur ∈ U_next :=
        ⟨⟨hωcur_U, hωcur_per⟩, mem_iInter₂.mpr fun x hx ↦ hωcur_s x hx⟩
      obtain ⟨ω', hω'_Unext, hω'_a⟩ := exists_chart_compact_immersion_perturbation φ
        hper_fin h2qN A C hρ hreach Θ hΘ_apply hΘ_cont a.1
        (isCompact_closedBall (extChartAt I a.1 a.1) (r_x a))
        (fun u hu ↦ (hrx_sub a hu).1) (fun u hu ↦ (hrx_sub a hu).2) hUnext_open hωcur_Unext
      refine ⟨ω', hω'_Unext.1.1, hω'_Unext.1.2, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rintro _ ⟨u, hu, rfl⟩
        exact hω'_a u hu
      · exact mem_iInter₂.mp hω'_Unext.2 x hxs
  obtain ⟨ω_final, hωf_U, hωf_per, hωf_s⟩ := hstep2 s_fin
  refine ⟨ω_final, ⟨hωf_U, ?_⟩⟩
  refine (Θ ω_final).contMDiff.isImmersion_of_injective_mfderiv (by norm_num) fun z ↦ ?_
  by_cases hz : z ∈ V_per'
  · exact hωf_per z (subset_closure hz)
  · obtain ⟨x, hx_s, hzx⟩ := mem_iUnion₂.mp (hs_cov hz)
    exact hωf_s x hx_s z (hOx_sub_Sx x hzx)

/-- **Theorem 3.1 (`RC21.tex:306-319`, `\lambda_{\max}` / `n_{\min}` formulation).**
Accepts the literal maximal eigenvalue `\lambda_{\max}` and minimal period `n_{\min}` hypothesis
`\rho(\lambda_{\max} A^{n_{\min}}) < 1` from `RC21.tex:310`, derives the per-orbit condition
`\rho(\lambda_j A^n) < 1` via `periodicPoint_spectralRadius_and_hasSum`, and concludes openness
and density of immersive linear generalized synchronizations. -/
theorem isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (lam_max : ℂ) (n_min : ℕ)
    (hρ_max : spectralRadius ℂ (lam_max • (A.map Complex.ofRealHom) ^ n_min) < 1)
    (hn_min : ∀ m ∈ periodicPoints φ, ∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n_min ≤ n')
    (hper_cond : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, ‖lam j‖ ≤ ‖lam_max‖) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ)))))) :
    IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} ∧
      Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} := by
  refine isOpen_and_dense_setOf_isImmersion_linearGS φ hper_fin h2qN A C hρ hreach Θ hΘ_apply
    hΘ_cont fun m hm ↦ ?_
  obtain ⟨n, hn_pos, hm_per, lam, v, hmin, hlam_inj, hv_li, hv_eig, hlam_le, hvec_li⟩ :=
    hper_cond m hm
  have _ : FiniteDimensional ℝ (TangentSpace I m) :=
    FiniteDimensional.of_injective (tangentSpaceCastModel I m).toLinearMap
      (tangentSpaceCastModel I m).injective
  have hfin_T : Module.finrank ℝ (TangentSpace I m) = Module.finrank ℝ E :=
    (tangentSpaceCastModel I m).toLinearEquiv.finrank_eq
  obtain ⟨_, hfin_C'⟩ := finrank_complexification (TangentSpace I m)
  have hfin_C : Module.finrank ℂ (TauCeti.Complexification (TangentSpace I m)) =
      Module.finrank ℝ E := hfin_C'.trans hfin_T
  let b_v : Module.Basis (Fin (Module.finrank ℝ E)) ℂ
      (TauCeti.Complexification (TangentSpace I m)) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_li (by rw [hfin_C, Fintype.card_fin])
  have hlam_max_all : ∀ μ : ℂ,
      (∃ w : TauCeti.Complexification (TangentSpace I m), w ≠ 0 ∧
        complexifyLinearMap (returnMFDeriv φ n m).toLinearMap w = μ • w) →
      ‖μ‖ ≤ ‖lam_max‖ := by
    rintro μ ⟨w, hw_ne, hw_eig⟩
    have hex_j : ∃ j : Fin (Module.finrank ℝ E), b_v.repr w j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw_ne
      rw [← b_v.sum_repr w]
      simp [hall]
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hw_sum : w = ∑ j : Fin (Module.finrank ℝ E), (b_v.repr w j) • v j := by
      have hb := b_v.sum_repr w
      simpa only [b_v, coe_basisOfLinearIndependentOfCardEqFinrank'] using hb.symm
    have hdiff : ∑ j : Fin (Module.finrank ℝ E), (b_v.repr w j * (lam j - μ)) • v j = 0 := by
      have h1 : complexifyLinearMap (returnMFDeriv φ n m).toLinearMap w =
          ∑ j : Fin (Module.finrank ℝ E), (b_v.repr w j * lam j) • v j := by
        conv_lhs => rw [hw_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, hv_eig j, smul_smul]
      have h2 : μ • w = ∑ j : Fin (Module.finrank ℝ E), (b_v.repr w j * μ) • v j := by
        conv_lhs => rw [hw_sum]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_comm]
      have hsub : complexifyLinearMap (returnMFDeriv φ n m).toLinearMap w - μ • w = 0 :=
        sub_eq_zero.mpr hw_eig
      rw [h1, h2, ← Finset.sum_sub_distrib] at hsub
      simpa only [← sub_smul, ← mul_sub] using hsub
    have hcoeff0 := Fintype.linearIndependent_iff.mp hv_li _ hdiff j₀
    have hμ_eq : μ = lam j₀ := (sub_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hj₀)).symm
    rw [hμ_eq]
    exact hlam_le j₀
  have hlam_ρ : ∀ j : Fin (Module.finrank ℝ E),
      spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1 := fun j ↦
    (periodicPoint_spectralRadius_and_hasSum A hρ φ hn_pos hm_per (hn_min m hm)
      ⟨v j, hv_li.ne_zero j, hv_eig j⟩ hlam_max_all hρ_max).1
  exact ⟨n, hn_pos, hm_per, lam, v, hmin, hlam_inj, hv_li, hv_eig, hlam_ρ, hvec_li⟩

end TheoremImmersion

end Papers.arxiv_2108_05024
