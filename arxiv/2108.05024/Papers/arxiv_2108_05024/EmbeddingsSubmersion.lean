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

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2108_05024.HigherOrderGS

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Papers.arxiv_2108_05024.SpectralRadius
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Off-Diagonal Orbit Separation via Submersions and Sard's Theorem

This file formalizes the bump-perturbation, same-orbit/distinct-orbit separation, submersion,
regular-level-set, and low-dimension Sard machinery for Step 2 of Theorem 4.1 (`RC21.tex:695-781`)
of Grigoryeva, Hart, and Ortega (*Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`):

1. **Weak-Whitney perturbation rays and `C^2` chart bump coverings**:
   - `continuous_ray_weakWhitney` and `exists_chart_bump_inside_open`.
2. **Krylov-basis nilpotent-shift invertibility and tail domination**:
   - Uniform right-inverse bounds for `1 - S_{k, c}` (`1 \le k \le N`, `|c_t| \le 1`) in the
     reachable basis `\{A^0 C, \ldots, A^{N-1} C\}`, handling both distinct orbits and same-orbit
     pairs `y_* = \phi^{-k}(x_*)` (`1 \le k < N`).
3. **Submersion and Sard argument on compact off-diagonal sets (`RC21.tex:739-781`)**:
   - `exists_perturbation_separating_compact_offDiag`: constructs an arbitrarily small `C^2`
     observation perturbation `\omega_{\mathrm{emb}}` separating `\Theta \omega_{\mathrm{emb}}` on
     any compact set `W \subseteq M \times M` disjoint from the diagonal and from
     `M_P \times M_P`.

## Main declarations

* `continuous_ray_weakWhitney`, `exists_chart_bump_inside_open`.
* `exists_perturbation_separating_compact_offDiag`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 4.1 (`RC21.tex:708-781`, Step 2 of `the immersions are embeddings`):
    `exists_perturbation_separating_compact_offDiag`.
-/

public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Function Manifold Metric Set Topology
open scoped Bundle Manifold NNReal TauCeti.ManifoldWeakWhitney

/-! ### 1. Weak-Whitney Affine Perturbations and `C^2` Bump Functions -/

section BumpCoverHelpers

private theorem continuous_affine_finset_sum_weakWhitney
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

/-- Continuity of a 1-parameter perturbation ray `t \mapsto \omega_0 + t \psi_0` in the weak
Whitney `C^2` topology. -/
theorem continuous_ray_weakWhitney
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (ω₀ ψ₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) :
    Continuous (fun t : ℝ ↦ ω₀ + t • ψ₀) := by
  let J := ContMDiffMap.compactChartJet (I := I) (M := M) (F := ℝ) (n := (2 : WithTop ℕ∞))
  refine ContMDiffMap.isInducing_compactChartJet.continuous_iff.mpr ?_
  have heq : (J ∘ fun t : ℝ ↦ ω₀ + t • ψ₀) = fun t : ℝ ↦ J ω₀ + t • J ψ₀ := by
    funext t
    exact (J.map_add _ _).trans (congrArg (J ω₀ + ·) (J.map_smul t ψ₀))
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Construction of a `[0, 1]`-valued `C^2` bump function on a Hausdorff boundaryless `C^2`
manifold `M`, supported inside a given open neighborhood `O` of `x` and equal to `1` on an open
neighborhood `V` of `x`. -/
theorem exists_chart_bump_inside_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (x : M) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (V : Set M),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ tsupport (u : M → ℝ) ⊆ O ∧
      (∀ y : M, 0 ≤ u y ∧ u y ≤ 1) ∧ ∀ y ∈ V, u y = 1 := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  set φ_c := extChartAt I x
  have hopen_tgt : IsOpen (φ_c.target ∩ φ_c.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have hmem_tgt : φ_c x ∈ φ_c.target ∩ φ_c.symm ⁻¹' O :=
    ⟨mem_extChartAt_target x, by simpa [φ_c, extChartAt_to_inv] using hxO⟩
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopen_tgt.mem_nhds hmem_tgt)
  let b : ContDiffBump (φ_c x) := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  have hb_tsupp : tsupport b ⊆ φ_c.target := by
    rw [b.tsupport_eq]
    exact fun z hz ↦ (hR_sub hz).1
  have hb_cd : ContDiff ℝ (2 : WithTop ℕ∞) b :=
    (b.contDiff (n := (2 : ℕ∞))).of_le (by norm_num)
  obtain ⟨u₀, hu₀_cmd, _, hu₀_supp, hu₀_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := (2 : WithTop ℕ∞))
      (c := x) hb_cd b.hasCompactSupport hb_tsupp
  let u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨u₀, hu₀_cmd⟩
  let V : Set M := O ∩ (φ_c.source ∩ φ_c ⁻¹' Metric.ball (φ_c x) (R / 2))
  have hV_open : IsOpen V :=
    hO.inter ((continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_ball)
  have hxV : x ∈ V := ⟨hxO, mem_extChartAt_source x, mem_ball_self (half_pos hR_pos)⟩
  have hut_O : tsupport (u : M → ℝ) ⊆ O := by
    refine hu₀_supp.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [b.tsupport_eq] at hz
    exact (hR_sub hz).2
  refine ⟨u, V, hV_open, hxV, inter_subset_left, hut_O, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport u₀
    · obtain ⟨z, hz, rfl⟩ := hu₀_supp hy
      have hzt : z ∈ φ_c.target := hb_tsupp hz
      change 0 ≤ u₀ (φ_c.symm z) ∧ u₀ (φ_c.symm z) ≤ 1
      rw [hu₀_eq z hzt]
      exact ⟨b.nonneg, b.le_one⟩
    · have hy0 : u₀ y = 0 := notMem_support.mp fun h ↦ hy (subset_tsupport _ h)
      change 0 ≤ u₀ y ∧ u₀ y ≤ 1
      rw [hy0]
      exact ⟨le_rfl, zero_le_one⟩
  · intro y hy
    have hysrc : y ∈ φ_c.source := hy.2.1
    have hyball : φ_c y ∈ Metric.ball (φ_c x) (R / 2) := hy.2.2
    change u₀ y = 1
    rw [← φ_c.left_inv hysrc, hu₀_eq (φ_c y) (φ_c.map_source hysrc)]
    exact b.one_of_mem_closedBall (ball_subset_closedBall hyball)

private theorem exists_finite_bump_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [CompactSpace M'] [Nonempty M']
    [IsManifold I (2 : WithTop ℕ∞) M'] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ℓ_cov : ℕ) (c_cov : Fin ℓ_cov → M')
      (lam : Fin ℓ_cov → C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯),
      0 < ℓ_cov ∧
      (∀ (i : Fin ℓ_cov) (y : M'), 0 ≤ lam i y ∧ lam i y ≤ 1) ∧
      (∀ i : Fin ℓ_cov, tsupport (lam i : M' → ℝ) ⊆ Metric.ball (c_cov i) δ) ∧
      ∀ y : M', ∃ i : Fin ℓ_cov, lam i y = 1 := by
  classical
  choose u V hV_open hxV _ hut hubnd hu_one using fun x : M' ↦
    exists_chart_bump_inside_open (I := I) x (O := Metric.ball x δ) isOpen_ball (mem_ball_self hδ)
  obtain ⟨s, hs_cov⟩ :=
    isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨x₀⟩ := ‹Nonempty M'›
  obtain ⟨x₁, hx₁s, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀))
  have hs_ne : s.Nonempty := ⟨x₁, hx₁s⟩
  let ℓ_cov : ℕ := s.card
  let e : Fin ℓ_cov ≃ s := s.equivFin.symm
  refine ⟨ℓ_cov, fun i ↦ (e i).1, fun i ↦ u (e i).1, Finset.card_pos.mpr hs_ne,
    fun i y ↦ hubnd (e i).1 y, fun i ↦ hut (e i).1, fun y ↦ ?_⟩
  obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y))
  let i : Fin ℓ_cov := e.symm ⟨z, hzs⟩
  have hi : (e i).1 = z := by simp [i]
  exact ⟨i, by dsimp only; rw [hi]; exact hu_one z y hyz⟩

end BumpCoverHelpers

/-! ### 2. Krylov Shift Invertibility and Tail Perturbation Surjectivity -/

section KrylovShiftSurjectivity

private theorem exists_orbit_horizon_surjective {N : ℕ} (hN_pos : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C)) :
    ∃ L_orbit : ℕ, N ≤ L_orbit ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (c : Fin N → ℝ), (∀ t : Fin N, |c t| ≤ 1) →
      ∀ (w : Fin N → EuclideanSpace ℝ (Fin N)),
      (∀ t : Fin N,
        ‖w t - ((matrixCLM A ^ (t : ℕ)) C -
            if k ≤ t.1 then c t • (matrixCLM A ^ (t.1 - k)) C else 0)‖ ≤
          (∑' s : ℕ, ‖matrixCLM A ^ (s + L_orbit)‖) * ‖C‖) →
      ∀ v : EuclideanSpace ℝ (Fin N), ∃ u : Fin N → ℝ, ∑ t : Fin N, u t • w t = v := by
  classical
  let v_b : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ (matrixCLM A ^ (j : ℕ)) C
  let Φ_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun u ↦ ∑ t : Fin N, u t • v_b t
      map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [mul_smul, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ_lin := fun u₁ u₂ hu ↦ by
    have hsub : ∑ t : Fin N, (u₁ t - u₂ t) • v_b t = 0 := by
      have h0 : Φ_lin (u₁ - u₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hu
      simpa [Φ_lin, sub_smul] using h0
    ext t
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hreach _ hsub t)
  have hΦ_bij : Function.Bijective Φ_lin :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  let Φ_equiv : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearEquiv.ofBijective Φ_lin hΦ_bij).toContinuousLinearEquiv
  let B_shift : ℝ := ∑ m ∈ Finset.range N, (N : ℝ) ^ m
  have hB_pos : 0 < B_shift := by
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN_pos
    refine lt_of_lt_of_le (by simp : (0 : ℝ) < (N : ℝ) ^ 0) ?_
    exact Finset.single_le_sum (fun m _ ↦ by positivity) h0
  let C_inv : ℝ := B_shift * (‖Φ_equiv.symm.toContinuousLinearMap‖ + 1)
  have hCinv_pos : 0 < C_inv := by positivity
  have hsum_A := summable_norm_matrixCLM_pow A hρ
  have htail_tendsto : Tendsto (fun L : ℕ ↦ ∑' s : ℕ, ‖matrixCLM A ^ (s + L)‖) atTop (𝓝 0) := by
    have hhas := hsum_A.hasSum.tendsto_sum_nat
    let S_tot : ℝ := ∑' s : ℕ, ‖matrixCLM A ^ s‖
    have heq : ∀ L : ℕ, (∑' s : ℕ, ‖matrixCLM A ^ (s + L)‖) =
        S_tot - ∑ s ∈ Finset.range L, ‖matrixCLM A ^ s‖ := fun L ↦ by
      have hsplit := hsum_A.sum_add_tsum_nat_add L
      dsimp only [S_tot]
      linarith
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := S_tot)).sub hhas
    simpa only [S_tot, sub_self] using hsub
  have hev_small : ∀ᶠ L : ℕ in atTop,
      (N : ℝ) * ((∑' s : ℕ, ‖matrixCLM A ^ (s + L)‖) * ‖C‖) * C_inv < 1 / 2 := by
    have hlim : Tendsto (fun L : ℕ ↦
        (N : ℝ) * ((∑' s : ℕ, ‖matrixCLM A ^ (s + L)‖) * ‖C‖) * C_inv) atTop (𝓝 0) := by
      simpa using ((htail_tendsto.mul_const ‖C‖).const_mul (N : ℝ)).mul_const C_inv
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev_small
  let L_orbit : ℕ := max N L₀
  refine ⟨L_orbit, le_max_left N L₀, fun k hk c hc w hw v ↦ ?_⟩
  let τ : ℝ := (∑' s : ℕ, ‖matrixCLM A ^ (s + L_orbit)‖) * ‖C‖
  have hτ_nonneg : 0 ≤ τ :=
    mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg C)
  have hsmall : (N : ℝ) * τ * C_inv < 1 / 2 := hL₀ L_orbit (le_max_right N L₀)
  let S_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun s : Fin N ↦
        if hs : s.1 + k < N then c ⟨s.1 + k, hs⟩ * u ⟨s.1 + k, hs⟩ else 0
      map_add' := fun u₁ u₂ ↦ by
        ext s
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r u ↦ by
        ext s
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let S_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    S_lin.toContinuousLinearMap
  have hS_apply : ∀ (u : EuclideanSpace ℝ (Fin N)) (s : Fin N),
      (S_op u) s = if hs : s.1 + k < N then c ⟨s.1 + k, hs⟩ * u ⟨s.1 + k, hs⟩ else 0 :=
    fun _ _ ↦ rfl
  have hS_norm : ‖S_op‖ ≤ (N : ℝ) := by
    refine S_op.opNorm_le_bound (Nat.cast_nonneg N) fun u ↦ ?_
    have hsq : ‖S_op u‖ ^ 2 ≤ ((N : ℝ) * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ s : Fin N, ‖(S_op u) s‖ ^ 2 ≤ ‖u‖ ^ 2 := fun s ↦ by
        rw [Real.norm_eq_abs, hS_apply]
        split_ifs with hs
        · have hu_le : |u ⟨s.1 + k, hs⟩| ≤ ‖u‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u ⟨s.1 + k, hs⟩
          have habs : |c ⟨s.1 + k, hs⟩ * u ⟨s.1 + k, hs⟩| ≤ ‖u‖ := by
            rw [abs_mul]
            calc |c ⟨s.1 + k, hs⟩| * |u ⟨s.1 + k, hs⟩|
                ≤ 1 * ‖u‖ := mul_le_mul (hc _) hu_le (abs_nonneg _) zero_le_one
              _ = ‖u‖ := one_mul _
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        · simp
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
      calc ∑ s : Fin N, ‖(S_op u) s‖ ^ 2
          ≤ ∑ _s : Fin N, ‖u‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ hterm s
        _ = (N : ℝ) * ‖u‖ ^ 2 := by simp
        _ ≤ (N : ℝ) ^ 2 * ‖u‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith
        _ = ((N : ℝ) * ‖u‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg u))
  have hS_pow_zero : ∀ (m : ℕ) (u : EuclideanSpace ℝ (Fin N)) (s : Fin N),
      N ≤ s.1 + m * k → ((S_op ^ m) u) s = 0 := by
    intro m
    induction m with
    | zero =>
      intro u s hs
      omega
    | succ m ih =>
      intro u s hs
      have happly : ((S_op ^ (m + 1)) u) s = (S_op ((S_op ^ m) u)) s := by
        rw [pow_succ']
        rfl
      rw [happly, hS_apply]
      split_ifs with hsk
      · have hge : N ≤ (s.1 + k) + m * k := by
          have : (m + 1) * k = k + m * k := by ring
          omega
        rw [ih u ⟨s.1 + k, hsk⟩ hge, mul_zero]
      · rfl
  have hS_nilp : S_op ^ N = 0 := by
    ext u s
    have hge : N ≤ s.1 + N * k := by
      have h1 : N * 1 ≤ N * k := Nat.mul_le_mul_left N hk
      omega
    exact hS_pow_zero N u s hge
  let R_inv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ∑ m ∈ Finset.range N, S_op ^ m
  have hgeom : ∀ n : ℕ,
      (1 - S_op) * (∑ m ∈ Finset.range n, S_op ^ m) = 1 - S_op ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]
  have hSR_one : (1 - S_op) * R_inv = 1 := by
    dsimp only [R_inv]
    rw [hgeom N, hS_nilp, sub_zero]
  have hR_norm : ‖R_inv‖ ≤ B_shift := by
    dsimp only [R_inv, B_shift]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    calc ‖S_op ^ m‖ ≤ ‖S_op‖ ^ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.norm_id_le
          · exact norm_pow_le' S_op hm
      _ ≤ (N : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg _) hS_norm m
  let main : Fin N → EuclideanSpace ℝ (Fin N) := fun t ↦
    v_b t - if hkt : k ≤ t.1 then c t • v_b ⟨t.1 - k, by omega⟩ else 0
  let M_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Φ_equiv.toContinuousLinearMap * (1 - S_op)
  have hM_apply : ∀ u : EuclideanSpace ℝ (Fin N),
      M_op u = ∑ t : Fin N, u t • main t := fun u ↦ by
    have hlhs : M_op u =
        ∑ s : Fin N, u s • v_b s - ∑ s : Fin N, ((S_op u) s) • v_b s := by
      change Φ_lin ((1 - S_op) u) = _
      simp only [Φ_lin, LinearMap.coe_mk, AddHom.coe_mk, sub_apply,
        one_apply_eq_self, WithLp.ofLp_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have hrhs : (∑ t : Fin N, u t • main t) =
        ∑ t : Fin N, u t • v_b t -
          ∑ t : Fin N, if hkt : k ≤ t.1 then (u t * c t) • v_b ⟨t.1 - k, by omega⟩ else 0 := by
      simp only [main, smul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp [mul_smul]
    rw [hlhs, hrhs]
    congr 1
    let S_left : Finset (Fin N) := Finset.univ.filter fun s : Fin N ↦ s.1 + k < N
    let S_right : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦ k ≤ t.1
    rw [← Finset.sum_subset (Finset.subset_univ S_left) fun s _ hs ↦ by
      simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [hS_apply, hs]]
    rw [← Finset.sum_subset (Finset.subset_univ S_right) fun t _ ht ↦ by
      simp only [S_right, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [ht]]
    refine Finset.sum_bij'
      (fun s hs ↦ ⟨s.1 + k, (Finset.mem_filter.mp hs).2⟩)
      (fun t ht ↦ ⟨t.1 - k, by have := (Finset.mem_filter.mp ht).2; omega⟩)
      (fun s _ ↦ by simp [S_right])
      (fun t ht ↦ by
        have ht' := (Finset.mem_filter.mp ht).2
        simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (fun s _ ↦ by ext; dsimp only; omega)
      (fun t ht ↦ by
        have ht' := (Finset.mem_filter.mp ht).2
        ext; dsimp only; omega)
      fun s hs ↦ ?_
    have hs' : s.1 + k < N := (Finset.mem_filter.mp hs).2
    have hkt : k ≤ s.1 + k := Nat.le_add_left k s.1
    simp [hS_apply, hs', hkt, mul_comm]
  let M_inv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    R_inv * Φ_equiv.symm.toContinuousLinearMap
  have hMM_one : M_op * M_inv = 1 := by
    dsimp only [M_op, M_inv]
    calc Φ_equiv.toContinuousLinearMap * (1 - S_op) *
            (R_inv * Φ_equiv.symm.toContinuousLinearMap)
        = Φ_equiv.toContinuousLinearMap * ((1 - S_op) * R_inv) *
            Φ_equiv.symm.toContinuousLinearMap := by
          simp only [mul_assoc]
      _ = Φ_equiv.toContinuousLinearMap * Φ_equiv.symm.toContinuousLinearMap := by
          rw [hSR_one, mul_one]
      _ = 1 := by
          ext x i
          exact congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) (Φ_equiv.apply_symm_apply x)
  have hMinv_norm : ‖M_inv‖ ≤ C_inv := by
    dsimp only [M_inv, C_inv]
    calc ‖R_inv * Φ_equiv.symm.toContinuousLinearMap‖
        ≤ ‖R_inv‖ * ‖Φ_equiv.symm.toContinuousLinearMap‖ := norm_mul_le _ _
      _ ≤ B_shift * (‖Φ_equiv.symm.toContinuousLinearMap‖ + 1) :=
          mul_le_mul hR_norm (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) hB_pos.le
  let W_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun u ↦ ∑ t : Fin N, u t • w t
      map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [mul_smul, Finset.smul_sum] }
  let W_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    W_lin.toContinuousLinearMap
  have hMW_norm : ‖M_op - W_op‖ ≤ (N : ℝ) * τ := by
    refine (M_op - W_op).opNorm_le_bound (by positivity) fun u ↦ ?_
    have hdiff : (M_op - W_op) u = ∑ t : Fin N, u t • (main t - w t) := by
      rw [sub_apply, hM_apply]
      change (∑ t : Fin N, u t • main t) - ∑ t : Fin N, u t • w t = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (smul_sub (u t) (main t) (w t)).symm
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ t : Fin N, ‖u t • (main t - w t)‖ ≤ ‖u‖ * τ := fun t ↦ by
      rw [norm_smul, norm_sub_rev]
      have hut : ‖u t‖ ≤ ‖u‖ := PiLp.norm_apply_le u t
      have hwt : ‖w t - main t‖ ≤ τ := by
        dsimp only [main, v_b]
        split_ifs with hkt
        · simpa only [hkt, ↓reduceIte] using hw t
        · simpa only [hkt, ↓reduceIte] using hw t
      exact mul_le_mul hut hwt (norm_nonneg _) (norm_nonneg u)
    calc ∑ t : Fin N, ‖u t • (main t - w t)‖
        ≤ ∑ _t : Fin N, ‖u‖ * τ := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (N : ℝ) * τ * ‖u‖ := by simp [mul_assoc, mul_comm ‖u‖ τ]
  let Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := (M_op - W_op) * M_inv
  have hQ_norm : ‖Q‖ ≤ 1 / 2 := by
    dsimp only [Q]
    calc ‖(M_op - W_op) * M_inv‖
        ≤ ‖M_op - W_op‖ * ‖M_inv‖ := norm_mul_le _ _
      _ ≤ ((N : ℝ) * τ) * C_inv :=
          mul_le_mul hMW_norm hMinv_norm (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hsmall.le
  have hQ_sum : Summable (fun m : ℕ ↦ Q ^ m) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) fun m ↦ ?_
    calc ‖Q ^ m‖ ≤ ‖Q‖ ^ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.norm_id_le
          · exact norm_pow_le' Q hm
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg Q) hQ_norm m
  have hQ_inv : (1 - Q) * (∑' m : ℕ, Q ^ m) = 1 := by
    have hS := hQ_sum.hasSum
    have hshift : HasSum (fun m : ℕ ↦ Q ^ (m + 1)) ((∑' m : ℕ, Q ^ m) - 1) := by
      simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hS
    have hmulL : HasSum (fun m : ℕ ↦ Q * Q ^ m) (Q * ∑' m : ℕ, Q ^ m) := hS.mul_left Q
    have heq : Q * (∑' m : ℕ, Q ^ m) = (∑' m : ℕ, Q ^ m) - 1 :=
      hmulL.unique (hshift.congr_fun fun m ↦ (pow_succ' Q m).symm)
    rw [sub_mul, one_mul, heq, sub_sub_cancel]
  have hWM_eq : W_op * M_inv = 1 - Q := by
    dsimp only [Q]
    rw [sub_mul, hMM_one, sub_sub_cancel]
  let u_vec : EuclideanSpace ℝ (Fin N) := M_inv ((∑' m : ℕ, Q ^ m) v)
  refine ⟨fun t ↦ u_vec t, ?_⟩
  change W_op u_vec = v
  change ((W_op * M_inv) * (∑' m : ℕ, Q ^ m)) v = v
  rw [hWM_eq, hQ_inv, one_apply_eq_self]

end KrylovShiftSurjectivity

/-! ### 3. Uniform Orbit Separation and Submersion/Sard Argument on Compact `W` -/

section OrbitSubmersionSard

private theorem mem_periodicPts_iterate_iff {α : Type*} {f : α → α} (hf : Function.Injective f)
    (s : ℕ) {x : α} :
    (f^[s]) x ∈ Function.periodicPts f ↔ x ∈ Function.periodicPts f := by
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt]
  refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩⟩
  · apply hf.iterate s
    rwa [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

private theorem inj_iterate_of_notMem_periodicPts {α : Type*} {f : α → α}
    (hf : Function.Injective f) {x : α} (hx : x ∉ Function.periodicPts f) :
    Function.Injective (fun t : ℕ ↦ (f^[t]) x) := by
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hd : 0 < b - a := Nat.sub_pos_of_lt hlt
    have hb : b = a + (b - a) := (Nat.add_sub_of_le hlt.le).symm
    rw [hb, Function.iterate_add_apply] at hab
    exact False.elim (hx ⟨b - a, hd, (hf.iterate a) hab.symm⟩)
  · rfl
  · have hd : 0 < a - b := Nat.sub_pos_of_lt hgt
    have ha : a = b + (a - b) := (Nat.add_sub_of_le hgt.le).symm
    rw [ha, Function.iterate_add_apply] at hab
    exact False.elim (hx ⟨a - b, hd, (hf.iterate b) hab⟩)

private theorem pointwise_orbit_case {α : Type*} {f : α → α} (hf : Function.Injective f)
    {N L_orbit : ℕ} (hN_pos : 0 < N) {p : α × α} (hp_ne : p.1 ≠ p.2)
    (hp_per : p.1 ∉ Function.periodicPts f ∨ p.2 ∉ Function.periodicPts f) :
    ∃ (swap : Bool) (k : ℕ), 1 ≤ k ∧ k ≤ N ∧
      let xy := if swap then (p.2, p.1) else p
      (∀ t < N, ∀ t' < L_orbit, t' ≠ t → (f^[t]) xy.1 ≠ (f^[t']) xy.1) ∧
      (∀ t < N, ∀ s < L_orbit, s + k ≠ t → (f^[t]) xy.1 ≠ (f^[s]) xy.2) := by
  by_cases h1 : p.1 ∉ Function.periodicPts f ∧
      ∀ t < N, ∀ s < L_orbit, (f^[t]) p.1 ≠ (f^[s]) p.2
  · refine ⟨false, N, hN_pos, le_rfl, ?_, fun t ht s hs _ ↦ h1.2 t ht s hs⟩
    intro t _ t' _ hne heq
    exact hne (inj_iterate_of_notMem_periodicPts hf h1.1 heq).symm
  by_cases h2 : p.2 ∉ Function.periodicPts f ∧
      ∀ t < N, ∀ s < L_orbit, (f^[t]) p.2 ≠ (f^[s]) p.1
  · refine ⟨true, N, hN_pos, le_rfl, ?_, fun t ht s hs _ ↦ h2.2 t ht s hs⟩
    intro t _ t' _ hne heq
    exact hne (inj_iterate_of_notMem_periodicPts hf h2.1 heq).symm
  have hp1_np : p.1 ∉ Function.periodicPts f := by
    intro hp1_p
    have hp2_np : p.2 ∉ Function.periodicPts f := hp_per.resolve_left (not_not.mpr hp1_p)
    refine h2 ⟨hp2_np, fun t _ s _ heq ↦ hp2_np ?_⟩
    exact (mem_periodicPts_iterate_iff hf t).mp
      (heq ▸ (mem_periodicPts_iterate_iff hf s).mpr hp1_p)
  have hp2_np : p.2 ∉ Function.periodicPts f := by
    intro hp2_p
    refine h1 ⟨hp1_np, fun t _ s _ heq ↦ hp1_np ?_⟩
    exact (mem_periodicPts_iterate_iff hf t).mp
      (heq ▸ (mem_periodicPts_iterate_iff hf s).mpr hp2_p)
  have hex : ∃ t₁ < N, ∃ s₁ < L_orbit, (f^[t₁]) p.1 = (f^[s₁]) p.2 := by
    by_contra! hall
    exact h1 ⟨hp1_np, hall⟩
  obtain ⟨t₁, ht₁, s₁, _, heq1⟩ := hex
  rcases le_or_gt t₁ s₁ with hts | hst
  · let k : ℕ := s₁ - t₁
    have hs₁_eq : s₁ = t₁ + k := (Nat.add_sub_of_le hts).symm
    rw [hs₁_eq, Function.iterate_add_apply] at heq1
    have hp1_eq : p.1 = (f^[k]) p.2 := (hf.iterate t₁) heq1
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hpos
      · rw [hk0, Function.iterate_zero_apply] at hp1_eq
        exact absurd hp1_eq hp_ne
      · exact hpos
    have hk_lt : k < N := by
      by_contra! hNk
      refine h2 ⟨hp2_np, fun t ht s _ heq2 ↦ ?_⟩
      rw [hp1_eq, ← Function.iterate_add_apply] at heq2
      have hts_eq := inj_iterate_of_notMem_periodicPts hf hp2_np heq2
      omega
    refine ⟨true, k, hk_pos, hk_lt.le, ?_, ?_⟩
    · intro t _ t' _ hne heq
      exact hne (inj_iterate_of_notMem_periodicPts hf hp2_np heq).symm
    · intro t _ s _ hsk heq
      simp only [↓reduceIte] at heq
      rw [hp1_eq, ← Function.iterate_add_apply] at heq
      exact hsk (inj_iterate_of_notMem_periodicPts hf hp2_np heq).symm
  · let k : ℕ := t₁ - s₁
    have ht₁_eq : t₁ = s₁ + k := (Nat.add_sub_of_le hst.le).symm
    rw [ht₁_eq, Function.iterate_add_apply] at heq1
    have hp2_eq : p.2 = (f^[k]) p.1 := ((hf.iterate s₁) heq1).symm
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ N := by omega
    refine ⟨false, k, hk_pos, hk_le, ?_, ?_⟩
    · intro t _ t' _ hne heq
      exact hne (inj_iterate_of_notMem_periodicPts hf hp1_np heq).symm
    · intro t _ s _ hsk heq
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      rw [hp2_eq, ← Function.iterate_add_apply] at heq
      exact hsk (inj_iterate_of_notMem_periodicPts hf hp1_np heq).symm

private theorem exists_uniform_orbit_separation_on_W
    {M' : Type*} [MetricSpace M'] {f : M' → M'} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) {N L_orbit : ℕ} (hN_pos : 0 < N)
    {W : Set (M' × M')} (hW_compact : IsCompact W)
    (hW_prop : ∀ p ∈ W, p.1 ≠ p.2 ∧
      (p.1 ∉ Function.periodicPts f ∨ p.2 ∉ Function.periodicPts f)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ W, ∃ (swap : Bool) (k : ℕ), 1 ≤ k ∧
      let xy := if swap then (p.2, p.1) else p
      (∀ t < N, ∀ t' < L_orbit, t' ≠ t → 2 * δ < dist ((f^[t]) xy.1) ((f^[t']) xy.1)) ∧
      (∀ t < N, ∀ s < L_orbit, s + k ≠ t → 2 * δ < dist ((f^[t]) xy.1) ((f^[s]) xy.2)) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
  have hloc : ∀ p : W, ∃ (swap : Bool) (k : ℕ) (δ_p : ℝ) (U : Set (M' × M')),
      1 ≤ k ∧ 0 < δ_p ∧ IsOpen U ∧ p.1 ∈ U ∧
      ∀ z ∈ U,
        let xy := if swap then (z.2, z.1) else z
        (∀ t < N, ∀ t' < L_orbit, t' ≠ t → δ_p < dist ((f^[t]) xy.1) ((f^[t']) xy.1)) ∧
        (∀ t < N, ∀ s < L_orbit, s + k ≠ t → δ_p < dist ((f^[t]) xy.1) ((f^[s]) xy.2)) := by
    intro ⟨p, hpW⟩
    obtain ⟨swap, k, hk1, _, hsep1, hsep2⟩ :=
      pointwise_orbit_case (L_orbit := L_orbit) hf_inj hN_pos (hW_prop p hpW).1 (hW_prop p hpW).2
    let xy₀ := if swap then (p.2, p.1) else p
    let pairDist : (Fin N × Fin L_orbit) ⊕ (Fin N × Fin L_orbit) → ℝ := fun idx ↦
      match idx with
      | Sum.inl q =>
          if q.2.1 = q.1.1 then 1 else dist ((f^[q.1.1]) xy₀.1) ((f^[q.2.1]) xy₀.1)
      | Sum.inr q =>
          if q.2.1 + k = q.1.1 then 1 else dist ((f^[q.1.1]) xy₀.1) ((f^[q.2.1]) xy₀.2)
    have hpd_pos : ∀ idx, 0 < pairDist idx := fun idx ↦ by
      cases idx with
      | inl q =>
        dsimp only [pairDist]
        split_ifs with h
        · exact zero_lt_one
        · exact dist_pos.mpr (hsep1 q.1.1 q.1.2 q.2.1 q.2.2 h)
      | inr q =>
        dsimp only [pairDist]
        split_ifs with h
        · exact zero_lt_one
        · exact dist_pos.mpr (hsep2 q.1.1 q.1.2 q.2.1 q.2.2 h)
    let S_vals : Finset ℝ := insert 1 (Finset.univ.image pairDist)
    have hSne : S_vals.Nonempty := Finset.insert_nonempty _ _
    let m_val : ℝ := S_vals.inf' hSne id
    have hm_pos : 0 < m_val := (Finset.lt_inf'_iff hSne).mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact zero_lt_one
      · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx'
        exact hpd_pos idx
    let δ_p : ℝ := m_val / 2
    have hδp_pos : 0 < δ_p := half_pos hm_pos
    have hδp_lt : ∀ idx, δ_p < pairDist idx := fun idx ↦
      (half_lt_self hm_pos).trans_le
        (Finset.inf'_le id (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem pairDist (Finset.mem_univ idx))))
    let sel : M' × M' → M' × M' := fun z ↦ if swap then (z.2, z.1) else z
    have hsel_cont : Continuous sel := by
      dsimp only [sel]
      split_ifs
      · exact continuous_snd.prodMk continuous_fst
      · exact continuous_id
    let U₁ : Set (M' × M') := ⋂ q : Fin N × Fin L_orbit,
      if q.2.1 = q.1.1 then Set.univ
      else {z : M' × M' | δ_p < dist ((f^[q.1.1]) (sel z).1) ((f^[q.2.1]) (sel z).1)}
    let U₂ : Set (M' × M') := ⋂ q : Fin N × Fin L_orbit,
      if q.2.1 + k = q.1.1 then Set.univ
      else {z : M' × M' | δ_p < dist ((f^[q.1.1]) (sel z).1) ((f^[q.2.1]) (sel z).2)}
    have hU₁_open : IsOpen U₁ := isOpen_iInter_of_finite fun q ↦ by
      split_ifs
      · exact isOpen_univ
      · exact isOpen_lt continuous_const
          (((hf_cont.iterate q.1.1).comp (continuous_fst.comp hsel_cont)).dist
            ((hf_cont.iterate q.2.1).comp (continuous_fst.comp hsel_cont)))
    have hU₂_open : IsOpen U₂ := isOpen_iInter_of_finite fun q ↦ by
      split_ifs
      · exact isOpen_univ
      · exact isOpen_lt continuous_const
          (((hf_cont.iterate q.1.1).comp (continuous_fst.comp hsel_cont)).dist
            ((hf_cont.iterate q.2.1).comp (continuous_snd.comp hsel_cont)))
    have hpU : p ∈ U₁ ∩ U₂ := by
      refine ⟨mem_iInter.mpr fun q ↦ ?_, mem_iInter.mpr fun q ↦ ?_⟩
      · split_ifs with h
        · exact mem_univ p
        · have hlt := hδp_lt (Sum.inl q)
          simpa only [pairDist, h, ↓reduceIte, sel, xy₀, mem_ofPred_eq] using hlt
      · split_ifs with h
        · exact mem_univ p
        · have hlt := hδp_lt (Sum.inr q)
          simpa only [pairDist, h, ↓reduceIte, sel, xy₀, mem_ofPred_eq] using hlt
    refine ⟨swap, k, δ_p, U₁ ∩ U₂, hk1, hδp_pos, hU₁_open.inter hU₂_open, hpU, fun z hz ↦ ?_⟩
    refine ⟨fun t ht t' ht' hne ↦ ?_, fun t ht s hs hsk ↦ ?_⟩
    · have hq := mem_iInter.mp hz.1 (⟨t, ht⟩, ⟨t', ht'⟩)
      simpa only [hne, ↓reduceIte, mem_ofPred_eq, sel] using hq
    · have hq := mem_iInter.mp hz.2 (⟨t, ht⟩, ⟨s, hs⟩)
      simpa only [hsk, ↓reduceIte, mem_ofPred_eq, sel] using hq
  choose swap_f k_f δ_f U_f hk_f hδ_f hU_f hpU_f hsep_f using hloc
  obtain ⟨A_fin, hA_cov⟩ := hW_compact.elim_finite_subcover (fun p : W ↦ U_f p) hU_f fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hpU_f ⟨x, hx⟩⟩
  obtain ⟨z₀, hz₀⟩ := hW_ne
  obtain ⟨a₀, ha₀_mem, _⟩ := mem_iUnion₂.mp (hA_cov hz₀)
  have hA_ne : A_fin.Nonempty := ⟨a₀, ha₀_mem⟩
  let m_all : ℝ := A_fin.inf' hA_ne δ_f
  have hm_all_pos : 0 < m_all := (Finset.lt_inf'_iff hA_ne).mpr fun a _ ↦ hδ_f a
  refine ⟨m_all / 4, by positivity, fun z hzW ↦ ?_⟩
  obtain ⟨a, ha_mem, hza⟩ := mem_iUnion₂.mp (hA_cov hzW)
  have hle_a : m_all ≤ δ_f a := Finset.inf'_le δ_f ha_mem
  have h2lt : 2 * (m_all / 4) < δ_f a := by linarith
  obtain ⟨hs1, hs2⟩ := hsep_f a z hza
  exact ⟨swap_f a, k_f a, hk_f a,
    fun t ht t' ht' hne ↦ h2lt.trans (hs1 t ht t' ht' hne),
    fun t ht s hs hsk ↦ h2lt.trans (hs2 t ht s hs hsk)⟩

/-- **Step 2 of Theorem 4.1 (`RC21.tex:708-781`).**
Given an observation `\omega_1` in an open weak-Whitney set `U_{\mathrm{off}W}` and a compact set
`W \subseteq M \times M` disjoint from the diagonal and from `M_P \times M_P`, when
`N > 2 \dim M`, `\rho(A) < 1`, and `(A, C)` is reachable, there exists `\omega_{\mathrm{emb}} \in
U_{\mathrm{off}W}` such that `\Theta \omega_{\mathrm{emb}} p.1 \ne \Theta \omega_{\mathrm{emb}} p.2`
for every `p \in W`. -/
theorem exists_perturbation_separating_compact_offDiag
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [CompactSpace M']
    [IsManifold I (2 : WithTop ℕ∞) M']
    (φ : M' ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M')
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯) (m : M'),
      Θ ω m = linearGS A C φ ω m)
    {U_offW : Set C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U_offW)
    {ω₁ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯} (hω₁ : ω₁ ∈ U_offW)
    {W : Set (M' × M')} (hW_compact : IsCompact W)
    (hW_prop : ∀ p ∈ W, p.1 ≠ p.2 ∧
      (p.1 ∉ Function.periodicPts φ.symm ∨ p.2 ∉ Function.periodicPts φ.symm)) :
    ∃ ω_emb ∈ U_offW, ∀ p ∈ W, Θ ω_emb p.1 ≠ Θ ω_emb p.2 := by
  classical
  rcases isEmpty_or_nonempty M' with hM_empty | hM_ne
  · exact ⟨ω₁, hω₁, fun p _ ↦ isEmptyElim p.1⟩
  have hN_pos : 0 < N := by omega
  obtain ⟨L_orbit, hNL, hsurj_hor⟩ := exists_orbit_horizon_surjective hN_pos A C hρ hreach
  obtain ⟨δ, hδ_pos, hW_sep⟩ := exists_uniform_orbit_separation_on_W (L_orbit := L_orbit)
    φ.symm.continuous φ.symm.injective hN_pos hW_compact hW_prop
  obtain ⟨ℓ_cov, c_cov, lam, hℓcov_pos, hlam_bnd, hlam_supp, hlam_one⟩ :=
    exists_finite_bump_cover (I := I) (M' := M') hδ_pos
  let P_prod := (M' × M') × (Fin ℓ_cov → ℝ)
  let I_prod := (I.prod I).prod 𝓘(ℝ, Fin ℓ_cov → ℝ)
  let J_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  let Ψ_n : P_prod → EuclideanSpace ℝ (Fin N) := fun p ↦
    (Θ ω₁ p.1.1 - Θ ω₁ p.1.2) +
      ∑ i : Fin ℓ_cov, p.2 i • (Θ (lam i) p.1.1 - Θ (lam i) p.1.2)
  have hΨ_cmd : ContMDiff I_prod J_N (2 : WithTop ℕ∞) Ψ_n := by
    have hbase : ContMDiff I_prod J_N (2 : WithTop ℕ∞)
        (fun p : P_prod ↦ Θ ω₁ p.1.1 - Θ ω₁ p.1.2) :=
      ((Θ ω₁).contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).sub
        ((Θ ω₁).contMDiff.comp (contMDiff_snd.comp contMDiff_fst))
    have hsum : ∀ s : Finset (Fin ℓ_cov), ContMDiff I_prod J_N (2 : WithTop ℕ∞)
        (fun p : P_prod ↦ ∑ i ∈ s, p.2 i • (Θ (lam i) p.1.1 - Θ (lam i) p.1.2)) :=
      fun s ↦ Finset.induction_on s contMDiff_const fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        have hproj : ContMDiff I_prod 𝓘(ℝ) (2 : WithTop ℕ∞) (fun p : P_prod ↦ p.2 a) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ_cov ↦ ℝ) a).contMDiff.comp
            contMDiff_snd
        have hdiff_a : ContMDiff I_prod J_N (2 : WithTop ℕ∞)
            (fun p : P_prod ↦ Θ (lam a) p.1.1 - Θ (lam a) p.1.2) :=
          ((Θ (lam a)).contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).sub
            ((Θ (lam a)).contMDiff.comp (contMDiff_snd.comp contMDiff_fst))
        exact (hproj.smul hdiff_a).add ih
    exact hbase.add (hsum Finset.univ)
  have hreg_zero : ∀ z ∈ W, TauCeti.IsRegularPoint I_prod J_N Ψ_n (z, 0) := by
    intro z hzW
    let ι_z : (Fin ℓ_cov → ℝ) → P_prod := fun ε ↦ (z, ε)
    have hι_cmd : ContMDiff 𝓘(ℝ, Fin ℓ_cov → ℝ) I_prod (2 : WithTop ℕ∞) ι_z :=
      contMDiff_const.prodMk contMDiff_id
    let D_ε : (Fin ℓ_cov → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ∑ i : Fin ℓ_cov, (ContinuousLinearMap.proj i).smulRight (Θ (lam i) z.1 - Θ (lam i) z.2)
    have hcomp_eq : Ψ_n ∘ ι_z = fun ε ↦ Ψ_n (z, 0) + D_ε ε := by
      ext ε j
      simp [Ψ_n, ι_z, D_ε, Finset.sum_apply]
    have hfderiv_eq : fderiv ℝ (Ψ_n ∘ ι_z) 0 = D_ε := by
      rw [hcomp_eq]
      exact (D_ε.hasFDerivAt.const_add (Ψ_n (z, 0))).fderiv
    have hD_surj : Function.Surjective D_ε := by
      obtain ⟨swap, k, hk1, hsep1, hsep2⟩ := hW_sep z hzW
      let xy := if swap then (z.2, z.1) else z
      let sgn : ℝ := if swap then -1 else 1
      have hsgn_sq : ∀ x : EuclideanSpace ℝ (Fin N), sgn • (sgn • x) = x := fun x ↦ by
        dsimp only [sgn]
        split_ifs <;> simp
      have hsgn_diff : ∀ i : Fin ℓ_cov,
          sgn • (Θ (lam i) z.1 - Θ (lam i) z.2) =
            linearGS A C φ (lam i) xy.1 - linearGS A C φ (lam i) xy.2 := fun i ↦ by
        rw [hΘ_apply, hΘ_apply]
        dsimp only [sgn, xy]
        split_ifs <;> simp [neg_sub]
      choose j_idx hj_one using fun t : Fin N ↦ hlam_one ((φ.symm^[t.1]) xy.1)
      have hj_zero : ∀ (t : Fin N) (y : M'),
          2 * δ < dist ((φ.symm^[t.1]) xy.1) y → lam (j_idx t) y = 0 := by
        intro t y hdist
        have hx_supp : (φ.symm^[t.1]) xy.1 ∈ tsupport (lam (j_idx t) : M' → ℝ) :=
          subset_tsupport _ (mem_support.mpr (by rw [hj_one t]; exact one_ne_zero))
        have hx_ball : dist ((φ.symm^[t.1]) xy.1) (c_cov (j_idx t)) < δ :=
          mem_ball.mp (hlam_supp (j_idx t) hx_supp)
        have hy_not_ball : y ∉ Metric.ball (c_cov (j_idx t)) δ := by
          rw [mem_ball, not_lt]
          have htri := dist_triangle ((φ.symm^[t.1]) xy.1) (c_cov (j_idx t)) y
          rw [dist_comm (c_cov (j_idx t)) y] at htri
          linarith
        exact notMem_support.mp fun hsupp ↦
          hy_not_ball (hlam_supp (j_idx t) (subset_tsupport _ hsupp))
      let w : Fin N → EuclideanSpace ℝ (Fin N) := fun t ↦
        linearGS A C φ (lam (j_idx t)) xy.1 - linearGS A C φ (lam (j_idx t)) xy.2
      let c_vec : Fin N → ℝ := fun t ↦
        if k ≤ t.1 then lam (j_idx t) ((φ.symm^[t.1 - k]) xy.2) else 0
      have hc_bnd : ∀ t : Fin N, |c_vec t| ≤ 1 := fun t ↦ by
        dsimp only [c_vec]
        split_ifs
        · obtain ⟨h0, h1⟩ := hlam_bnd (j_idx t) ((φ.symm^[t.1 - k]) xy.2)
          exact abs_le.mpr ⟨by linarith, h1⟩
        · simp
      have hw_tail : ∀ t : Fin N,
          ‖w t - ((matrixCLM A ^ (t : ℕ)) C -
              if k ≤ t.1 then c_vec t • (matrixCLM A ^ (t.1 - k)) C else 0)‖ ≤
            (∑' s : ℕ, ‖matrixCLM A ^ (s + L_orbit)‖) * ‖C‖ := by
        intro t
        have hb_lam : BddAbove (Set.range fun y : M' ↦ ‖lam (j_idx t) y‖) :=
          ⟨1, by
            rintro _ ⟨y, rfl⟩
            obtain ⟨h0, h1⟩ := hlam_bnd (j_idx t) y
            dsimp only
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            exact h1⟩
        have hsum1 := linearGS_summable_of_spectralRadius_lt_one A C φ (lam (j_idx t)) hρ hb_lam
          xy.1
        have hsum2 := linearGS_summable_of_spectralRadius_lt_one A C φ (lam (j_idx t)) hρ hb_lam
          xy.2
        let term : ℕ → EuclideanSpace ℝ (Fin N) := fun s ↦
          (lam (j_idx t) ((φ.symm^[s]) xy.1) - lam (j_idx t) ((φ.symm^[s]) xy.2)) •
            (matrixCLM A ^ s) C
        have hterm_sum : Summable term := by
          refine (hsum1.sub hsum2).congr fun s ↦ ?_
          rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ s) xy.1,
            congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ s) xy.2, ← sub_smul]
        have hw_eq : w t = ∑ s ∈ Finset.range L_orbit, term s + ∑' s : ℕ, term (s + L_orbit) := by
          have h1 : w t = ∑' s : ℕ, term s := by
            dsimp only [w]
            rw [linearGS_apply, linearGS_apply, ← hsum1.tsum_sub hsum2]
            refine tsum_congr fun s ↦ ?_
            dsimp only [term]
            rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ s) xy.1,
              congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ s) xy.2, ← sub_smul]
          rw [h1, ← hterm_sum.sum_add_tsum_nat_add L_orbit]
        have hmain_eq : (∑ s ∈ Finset.range L_orbit, term s) =
            (matrixCLM A ^ (t : ℕ)) C -
              if k ≤ t.1 then c_vec t • (matrixCLM A ^ (t.1 - k)) C else 0 := by
          have hsplit_sum : (∑ s ∈ Finset.range L_orbit, term s) =
              (∑ s ∈ Finset.range L_orbit,
                lam (j_idx t) ((φ.symm^[s]) xy.1) • (matrixCLM A ^ s) C) -
              ∑ s ∈ Finset.range L_orbit,
                lam (j_idx t) ((φ.symm^[s]) xy.2) • (matrixCLM A ^ s) C := by
            simp only [term, sub_smul, Finset.sum_sub_distrib]
          rw [hsplit_sum]
          congr 1
          · rw [Finset.sum_eq_single t.1]
            · rw [hj_one t, one_smul]
            · intro s hs hst
              have hs_lt : s < L_orbit := Finset.mem_range.mp hs
              rw [hj_zero t _ (hsep1 t.1 t.2 s hs_lt hst), zero_smul]
            · intro ht_abs
              exact absurd (Finset.mem_range.mpr (t.2.trans_le hNL)) ht_abs
          · split_ifs with hkt
            · rw [Finset.sum_eq_single (t.1 - k)]
              · simp [c_vec, hkt]
              · intro s hs hne
                have hs_lt : s < L_orbit := Finset.mem_range.mp hs
                have hsk_ne : s + k ≠ t.1 := by omega
                rw [hj_zero t _ (hsep2 t.1 t.2 s hs_lt hsk_ne), zero_smul]
              · intro ht_abs
                exact absurd (Finset.mem_range.mpr (by omega)) ht_abs
            · refine Finset.sum_eq_zero fun s hs ↦ ?_
              have hs_lt : s < L_orbit := Finset.mem_range.mp hs
              have hsk_ne : s + k ≠ t.1 := by omega
              rw [hj_zero t _ (hsep2 t.1 t.2 s hs_lt hsk_ne), zero_smul]
        rw [hw_eq, hmain_eq, add_sub_cancel_left]
        have htail_norm_sum : Summable (fun s : ℕ ↦ ‖term (s + L_orbit)‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
            (((summable_nat_add_iff L_orbit).mpr (summable_norm_matrixCLM_pow A hρ)).mul_right ‖C‖)
          dsimp only [term]
          rw [norm_smul, Real.norm_eq_abs]
          obtain ⟨ha0, ha1⟩ := hlam_bnd (j_idx t) ((φ.symm^[s + L_orbit]) xy.1)
          obtain ⟨hb0, hb1⟩ := hlam_bnd (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)
          have habs : |lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.1) -
              lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          calc |lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.1) -
                  lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)| *
                ‖(matrixCLM A ^ (s + L_orbit)) C‖
              ≤ 1 * (‖matrixCLM A ^ (s + L_orbit)‖ * ‖C‖) :=
                mul_le_mul habs ((matrixCLM A ^ (s + L_orbit)).le_opNorm C) (norm_nonneg _)
                  zero_le_one
            _ = ‖matrixCLM A ^ (s + L_orbit)‖ * ‖C‖ := one_mul _
        refine (norm_tsum_le_tsum_norm htail_norm_sum).trans ?_
        rw [← tsum_mul_right]
        refine htail_norm_sum.tsum_le_tsum (fun s ↦ ?_)
          (((summable_nat_add_iff L_orbit).mpr (summable_norm_matrixCLM_pow A hρ)).mul_right ‖C‖)
        dsimp only [term]
        rw [norm_smul, Real.norm_eq_abs]
        obtain ⟨ha0, ha1⟩ := hlam_bnd (j_idx t) ((φ.symm^[s + L_orbit]) xy.1)
        obtain ⟨hb0, hb1⟩ := hlam_bnd (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)
        have habs : |lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.1) -
            lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc |lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.1) -
                lam (j_idx t) ((φ.symm^[s + L_orbit]) xy.2)| *
              ‖(matrixCLM A ^ (s + L_orbit)) C‖
            ≤ 1 * (‖matrixCLM A ^ (s + L_orbit)‖ * ‖C‖) :=
              mul_le_mul habs ((matrixCLM A ^ (s + L_orbit)).le_opNorm C) (norm_nonneg _)
                zero_le_one
          _ = ‖matrixCLM A ^ (s + L_orbit)‖ * ‖C‖ := one_mul _
      intro v
      obtain ⟨u, hu⟩ := hsurj_hor k hk1 c_vec hc_bnd w hw_tail (sgn • v)
      refine ⟨∑ t : Fin N, u t • Pi.single (j_idx t) (1 : ℝ), ?_⟩
      have hD_single : ∀ j : Fin ℓ_cov,
          D_ε (Pi.single j (1 : ℝ)) = Θ (lam j) z.1 - Θ (lam j) z.2 := fun j ↦ by
        dsimp only [D_ε]
        rw [sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · intro hj_abs
          exact absurd (Finset.mem_univ j) hj_abs
      rw [map_sum]
      have hsum_eq : (∑ t : Fin N, D_ε (u t • Pi.single (j_idx t) (1 : ℝ))) =
          sgn • ∑ t : Fin N, u t • w t := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, hD_single, smul_comm,
          ← hsgn_sq (Θ (lam (j_idx t)) z.1 - Θ (lam (j_idx t)) z.2), hsgn_diff (j_idx t)]
      rw [hsum_eq, hu, hsgn_sq]
    have hreg_comp : TauCeti.IsRegularPoint 𝓘(ℝ, Fin ℓ_cov → ℝ) J_N (Ψ_n ∘ ι_z) 0 := by
      rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hfderiv_eq]
      exact hD_surj
    rw [TauCeti.isRegularPoint_iff] at hreg_comp ⊢
    have hmcomp := mfderiv_comp (I := 𝓘(ℝ, Fin ℓ_cov → ℝ)) (I' := I_prod) (I'' := J_N) 0
      (hΨ_cmd.mdifferentiableAt (by norm_num)) (hι_cmd.mdifferentiableAt (by norm_num))
    rw [hmcomp] at hreg_comp
    exact Function.Surjective.of_comp hreg_comp
  let X : Set P_prod := {p : P_prod | TauCeti.IsRegularPoint I_prod J_N Ψ_n p}
  have hX_open : IsOpen X := TauCeti.isOpen_setOf_isRegularPoint hΨ_cmd (by norm_num)
  have hW0_sub : W ×ˢ ({0} : Set (Fin ℓ_cov → ℝ)) ⊆ X := by
    rintro ⟨z, ε⟩ ⟨hzW, rfl⟩
    exact hreg_zero z hzW
  obtain ⟨U_W, U_X, _, hUX_open, hW_UW, h0_UX, hWUX_sub⟩ :=
    generalized_tube_lemma hW_compact isCompact_singleton hX_open hW0_sub
  let X_open : TopologicalSpace.Opens P_prod := ⟨X, hX_open⟩
  let Ψ_X : X_open → EuclideanSpace ℝ (Fin N) := fun q ↦ Ψ_n q.1
  have hval : ContMDiff I_prod I_prod (2 : WithTop ℕ∞) (Subtype.val : X_open → P_prod) := by
    simpa only [TauCeti.SmoothEmbedding.coe_ofOpens] using
      (TauCeti.SmoothEmbedding.ofOpens (I := I_prod) (n := (2 : WithTop ℕ∞)) X_open).contMDiff
  have hΨX_cmd : ContMDiff I_prod J_N (2 : WithTop ℕ∞) Ψ_X := hΨ_cmd.comp hval
  have h0_regval : TauCeti.IsRegularValue I_prod J_N Ψ_X 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro q _
    exact q.2.comp (TauCeti.isRegularPoint_subtype_val q)
  obtain ⟨cs_Z, hman_Z, hemb_Z, _⟩ := TauCeti.exists_regularFiber_smoothEmbedding
    (hm := (by norm_num : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞))) hΨX_cmd
    BoundarylessManifold.isInteriorPoint h0_regval
  let Z := {q : X_open // Ψ_X q = 0}
  let _ : ChartedSpace (Fin (Module.finrank ℝ ((E × E) × (Fin ℓ_cov → ℝ)) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) Z := cs_Z
  have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ ((E × E) × (Fin ℓ_cov → ℝ)) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) (2 : WithTop ℕ∞) Z := hman_Z
  have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ ((E × E) × (Fin ℓ_cov → ℝ)) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) 1 Z :=
    IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞))
  let π_Z : Z → (Fin ℓ_cov → ℝ) := fun z ↦ z.1.1.2
  have hπ_cmd : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ ((E × E) × (Fin ℓ_cov → ℝ)) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ)
      𝓘(ℝ, Fin ℓ_cov → ℝ) (2 : WithTop ℕ∞) π_Z :=
    contMDiff_snd.comp (hval.comp hemb_Z.contMDiff)
  have hdim_lt : Module.finrank ℝ (Fin (Module.finrank ℝ ((E × E) × (Fin ℓ_cov → ℝ)) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℝ) <
      Module.finrank ℝ (Fin ℓ_cov → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    omega
  have _ : SecondCountableTopology M' := by
    have _ : LocallyCompactSpace H := I.locallyCompactSpace
    have _ : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M'
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, Fin ℓ_cov → ℝ) (Set.range π_Z) :=
    (hπ_cmd.mdifferentiable (by norm_num)).isNullSet_range_of_finrank_lt_finrank hdim_lt
  have hdense_compl : Dense (Set.range π_Z)ᶜ := hnull.dense_compl
  let γ : (Fin ℓ_cov → ℝ) → C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ :=
    fun ε ↦ ω₁ + ∑ i : Fin ℓ_cov, ε i • lam i
  have hγ_open : IsOpen (U_X ∩ γ ⁻¹' U_offW) :=
    hUX_open.inter (hU_open.preimage (continuous_affine_finset_sum_weakWhitney ω₁ lam))
  have hγ_ne : (U_X ∩ γ ⁻¹' U_offW).Nonempty := by
    refine ⟨0, h0_UX (mem_singleton 0), ?_⟩
    simpa [γ] using hω₁
  obtain ⟨ε_star, ⟨hε_UX, hε_Uoff⟩, hε_not_range⟩ :=
    hdense_compl.inter_open_nonempty _ hγ_open hγ_ne
  refine ⟨γ ε_star, hε_Uoff, fun z hzW h_eq ↦ hε_not_range ?_⟩
  have hz_X : (z, ε_star) ∈ X := hWUX_sub (mk_mem_prod (hW_UW hzW) hε_UX)
  have hΨ_zero : Ψ_n (z, ε_star) = 0 := by
    have hΘ_γ : Θ (γ ε_star) = Θ ω₁ + ∑ i : Fin ℓ_cov, ε_star i • Θ (lam i) := by
      dsimp only [γ]
      rw [map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ map_smul Θ (ε_star i) (lam i)
    have hcoe_sum : ∀ (s : Finset (Fin ℓ_cov)) (m : M'),
        (∑ i ∈ s, ε_star i • Θ (lam i)) m = ∑ i ∈ s, ε_star i • Θ (lam i) m :=
      fun s m ↦ Finset.induction_on s rfl fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]
    have h1 := sub_eq_zero.mpr h_eq
    rw [hΘ_γ] at h1
    change (Θ ω₁ z.1 + (∑ i : Fin ℓ_cov, ε_star i • Θ (lam i)) z.1) -
      (Θ ω₁ z.2 + (∑ i : Fin ℓ_cov, ε_star i • Θ (lam i)) z.2) = 0 at h1
    rw [hcoe_sum, hcoe_sum] at h1
    dsimp only [Ψ_n]
    rw [← h1]
    simp only [Finset.sum_sub_distrib, smul_sub]
    abel
  exact ⟨⟨⟨(z, ε_star), hz_X⟩, hΨ_zero⟩, rfl⟩

end OrbitSubmersionSard

end Papers.arxiv_2108_05024
