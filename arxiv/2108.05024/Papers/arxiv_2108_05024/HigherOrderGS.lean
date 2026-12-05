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
public import Papers.arxiv_2108_05024.NonCompactC1GS

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Papers.arxiv_2108_05024.DifferentiableGS
import Papers.arxiv_2108_05024.HigherOrderGSBounds
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Higher-Order Regularity and Whitney Continuity of Linear Generalized Synchronizations

This file formalizes Proposition 2.3(ii)–(iii) (`RC21.tex:241-256`) of Grigoryeva, Hart, and
Ortega (*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`):

1. **Un-repaired `C^1` regularity on non-compact manifolds (Proposition 2.3(ii), `r = 1`)**:
   - `linearGS_contMDiff_one_of_spectralRadius_lt_one` (re-exported from `NonCompactC1GS`).
2. **Repaired `C^r` regularity on compact manifolds (Proposition 2.3(ii), `r \ge 1`)**:
   - `linearGS_contMDiff_of_spectralRadius_lt_one_repaired`: on a compact boundaryless Hausdorff
     manifold, `\rho(A) < 1` and `\|A^{k_r}\| \|T\phi^{-k_r}\|_\infty^r < 1` imply
     `linearGS A C \phi \omega \in C^r(M, \mathbb{R}^N)` for every `\omega \in C^r(M, \mathbb{R})`,
     with chart derivatives given termwise by `chartIteratedFDeriv_linearGSOperator_eq_tsum`.
   - `linearGSOperator` and `exists_finiteAtlasSeminorm_linearGSOperator_le`: the linear GS
     operator `\Theta_{(\phi, F)}` and its finite-atlas operator bound.
3. **Whitney continuity and openness of immersions/embeddings (Proposition 2.3(iii))**:
   - `continuous_linearGSOperator`: continuity of `\Theta_{(\phi, F)}` in the weak Whitney
     topology `TauCeti.ManifoldWeakWhitney`.
   - `isOpen_setOf_isImmersion_linearGS` and `isOpen_setOf_isSmoothEmbedding_linearGS`: openness
     of the subsets `\Omega_i` and `\Omega_e` of `C^r(M, \mathbb{R})`.

## Main declarations

* `linearGS_contMDiff_one_of_spectralRadius_lt_one` (re-exported).
* `linearGS_contMDiff_of_spectralRadius_lt_one_repaired`.
* `linearGSOperator`, `linearGSOperator_def`, `linearGSOperator_apply`,
  `chartIteratedFDeriv_linearGSOperator_eq_tsum`, `exists_finiteAtlasSeminorm_linearGSOperator_le`.
* `continuous_linearGSOperator`, `isOpen_setOf_isImmersion_linearGS`,
  `isOpen_setOf_isSmoothEmbedding_linearGS`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:241-256`, `generalized synch with spectral radius` parts (ii)–(iii)):
    all main declarations in this file and `NonCompactC1GS`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle Manifold NNReal TauCeti.ManifoldWeakWhitney

section GluingHelper

private theorem exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn_nat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ} [IsManifold I (r : WithTop ℕ∞) M]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, F), F⟯}
    {q : M → E → FormalMultilinearSeries ℝ E F}
    (hq : ∀ (x : M) (m : ℕ), (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) → TendstoLocallyUniformlyOn
      (fun i z ↦ iteratedFDerivWithin ℝ m (f i ∘ (extChartAt I x).symm)
        (extChartAt I x).target z)
      (fun z ↦ q x z m) l (extChartAt I x).target) :
    ∃ h : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, F), F⟯, ∀ (x : M) (m : ℕ)
      (hm : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞)) (z : (extChartAt I x).target),
      ContMDiffMap.chartIteratedFDeriv h x m hm z = q x z m := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let r_enat : ℕ∞ := r
  have haux : ∀ (n : WithTop ℕ∞) [IsManifold I n M] (hn : (r_enat : WithTop ℕ∞) = n)
      (f : ι → C^n⟮I, M; 𝓘(ℝ, F), F⟯)
      (hq : ∀ (x : M) (m : ℕ), (m : WithTop ℕ∞) ≤ n → TendstoLocallyUniformlyOn
        (fun i z ↦ iteratedFDerivWithin ℝ m (f i ∘ (extChartAt I x).symm)
          (extChartAt I x).target z)
        (fun z ↦ q x z m) l (extChartAt I x).target),
      ∃ h : C^n⟮I, M; 𝓘(ℝ, F), F⟯, ∀ (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n)
        (z : (extChartAt I x).target),
        ContMDiffMap.chartIteratedFDeriv h x m hm z = q x z m := by
    intro n _ hn f' hq'
    subst hn
    exact ContMDiffMap.exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn hq'
  exact haux (r : WithTop ℕ∞) (by norm_cast) f hq

end GluingHelper

section AtlasRemainderHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem exists_finiteAtlasSeminorm_comp_iterate_symm_le
    {r : ℕ} [IsManifold I (r : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N_cov : ℕ} {c₀ : Fin N_cov → M}
    {K₀ : ∀ a : Fin N_cov, TopologicalSpace.Compacts (extChartAt I (c₀ a)).target}
    (hK₀ : ∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c₀ a)).source,
      (⟨extChartAt I (c₀ a) y, (extChartAt I (c₀ a)).map_source hy⟩ :
        (extChartAt I (c₀ a)).target) ∈ interior (K₀ a : Set (extChartAt I (c₀ a)).target))
    (P_step : ℕ) :
    ∃ K_rem : ℝ, 0 ≤ K_rem ∧ ∀ (s : Fin P_step)
      (ω u : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯),
      (u : M → ℝ) = (fun y ↦ ω ((φ.symm^[s.1]) y)) →
      ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u ≤
        K_rem * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω := by
  let φ_symm_map : C^(r : WithTop ℕ∞)⟮I, M; I, M⟯ := ⟨φ.symm, φ.symm.contMDiff⟩
  let φ_pow_map : ℕ → C^(r : WithTop ℕ∞)⟮I, M; I, M⟯ :=
    fun s ↦ Nat.rec ContMDiffMap.id (fun _ prev ↦ φ_symm_map.comp prev) s
  have hφ_pow_coe : ∀ s : ℕ, (φ_pow_map s : M → M) = φ.symm^[s] := by
    intro s
    induction s with
    | zero => rfl
    | succ k ih =>
      ext y
      change φ.symm (φ_pow_map k y) = (φ.symm^[k + 1]) y
      rw [ih, Function.iterate_succ_apply']
  have hrem_bd : ∀ s : Fin P_step, ∃ K_s : ℝ, 0 ≤ K_s ∧
      ∀ ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
        ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl (ω.comp (φ_pow_map s.1)) ≤
          K_s * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω := by
    intro s
    let L_s : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
      { toFun := fun ω ↦ ω.comp (φ_pow_map s.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL_cont : Continuous L_s :=
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney (I := I) (M := M) (J := I) (N := M)
        (I' := 𝓘(ℝ)) (P := ℝ)).comp (continuous_id.prodMk continuous_const)
    have hq_cont : Continuous ((ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl).comp L_s) :=
      (ContMDiffMap.continuous_finiteAtlasSeminorm c₀ K₀ r le_rfl).comp hL_cont
    have hp := ContMDiffMap.withSeminorms_finiteAtlasSeminorm (F := ℝ) r hK₀
    obtain ⟨t_s, K_s, _, hbound⟩ := Seminorm.bound_of_continuous hp _ hq_cont
    refine ⟨(K_s : ℝ), K_s.coe_nonneg, fun ω ↦ (hbound ω).trans ?_⟩
    have hsup_le : (t_s.sup fun _ : Unit ↦
        ContMDiffMap.finiteAtlasSeminorm (F := ℝ) c₀ K₀ r le_rfl) ω ≤
        ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω :=
      Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun _ _ ↦ le_rfl
    exact mul_le_mul_of_nonneg_left hsup_le K_s.coe_nonneg
  choose K_s hKs0 hKs using hrem_bd
  refine ⟨∑ s : Fin P_step, K_s s, Finset.sum_nonneg fun s _ ↦ hKs0 s, fun s ω u hu ↦ ?_⟩
  have hu_eq : u = ω.comp (φ_pow_map s.1) := by
    ext y
    change u y = ω (φ_pow_map s.1 y)
    rw [hφ_pow_coe]
    exact congrFun hu y
  rw [hu_eq]
  have hKs_le : K_s s ≤ ∑ s' : Fin P_step, K_s s' :=
    Finset.single_le_sum (fun s' _ ↦ hKs0 s') (Finset.mem_univ s)
  exact (hKs s ω).trans (mul_le_mul_of_nonneg_right hKs_le (apply_nonneg _ _))

end AtlasRemainderHelper

section RepairedHigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {r_g : WithTop ℕ∞}

private theorem exists_higherOrder_term_atlas_bound
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {k_r : ℕ} (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    ∃ (N_cov : ℕ) (c₀ : Fin N_cov → M)
      (K₀ : ∀ a : Fin N_cov, TopologicalSpace.Compacts (extChartAt I (c₀ a)).target),
      (∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c₀ a)).source,
        (⟨extChartAt I (c₀ a) y, (extChartAt I (c₀ a)).map_source hy⟩ :
          (extChartAt I (c₀ a)).target) ∈
          interior (K₀ a : Set (extChartAt I (c₀ a)).target)) ∧
      ∃ (P_step : ℕ) (κ C_pre : ℝ), 0 < P_step ∧ 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ C_pre ∧
        ∀ (ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (j : ℕ)
          (T_j : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
            EuclideanSpace ℝ (Fin N)⟯),
          (T_j : M → EuclideanSpace ℝ (Fin N)) =
            (fun y ↦ ω ((φ.symm^[j]) y) • (matrixCLM A ^ j) C) →
          ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl T_j ≤
            C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω * κ ^ (j / P_step) := by
  obtain ⟨N_cov, c₀, K₀, hK₀, L, Λ, q, K_A, C_iter, hL1, hΛ1, hq0, hKA0, hCiter0, hqΛ, hKA_pow,
    hfa_iter⟩ := exists_higherOrder_iterate_chart_bound hr g φ A hρ hk_r hcontract
  let P_step : ℕ := L * k_r
  have hP_pos : 0 < P_step := Nat.mul_pos hL1 hk_r
  obtain ⟨K_rem, hKrem0, hrem⟩ := exists_finiteAtlasSeminorm_comp_iterate_symm_le φ hK₀ P_step
  have hiter_cr : ∀ j : ℕ, ContMDiff I I (r : WithTop ℕ∞) (φ.symm^[j]) := fun j ↦ by
    induction j with
    | zero => exact contMDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact φ.symm.contMDiff.comp ih
  let K_A_rem : ℝ := ∑ t ∈ Finset.range P_step, ‖matrixCLM A ^ t‖
  have hKArem0 : 0 ≤ K_A_rem := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let κ : ℝ := (q * Λ ^ r) ^ L
  have hκ0 : 0 ≤ κ := pow_nonneg (mul_nonneg hq0 (pow_nonneg (zero_le_one.trans hΛ1) _)) _
  have hκ1 : κ < 1 := pow_lt_one₀ (mul_nonneg hq0 (pow_nonneg (zero_le_one.trans hΛ1) _))
    hqΛ (by omega)
  let C_pre : ℝ := K_A * K_A_rem * ‖C‖ * C_iter * K_rem
  have hCpre0 : 0 ≤ C_pre :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKA0.le hKArem0) (norm_nonneg C)) hCiter0)
      hKrem0
  refine ⟨N_cov, c₀, K₀, hK₀, P_step, κ, C_pre, hP_pos, hκ0, hκ1, hCpre0, fun ω j T_j hTj ↦ ?_⟩
  let m : ℕ := j / P_step
  let s : ℕ := j % P_step
  have hs_lt : s < P_step := Nat.mod_lt j hP_pos
  let u_s : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun y ↦ ω ((φ.symm^[s]) y), ω.contMDiff.comp (hiter_cr s)⟩
  let f_j : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun y ↦ ω ((φ.symm^[j]) y), ω.contMDiff.comp (hiter_cr j)⟩
  have hfj_iter : (f_j : M → ℝ) = fun y ↦ u_s ((φ.symm^[P_step]^[m]) y) := by
    ext y
    change ω ((φ.symm^[j]) y) = ω ((φ.symm^[s]) ((φ.symm^[P_step]^[m]) y))
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.add_comm s (P_step * m),
      Nat.div_add_mod j P_step]
  let v_j : EuclideanSpace ℝ (Fin N) := (matrixCLM A ^ j) C
  let L_j : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) := (ContinuousLinearMap.id ℝ ℝ).smulRight v_j
  have hLj_norm : ‖L_j‖ ≤ ‖v_j‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
    simp [L_j, norm_smul, mul_comm]
  have hTj_fa : ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl T_j ≤
      ‖v_j‖ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl f_j := by
    refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl T_j
      (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))).mpr fun a i hi z hz ↦ ?_
    have hi_le : ((i : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := Nat.cast_le.mpr hi
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    have hcomp_eq : (T_j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I (c₀ a)).symm =
        L_j ∘ ((f_j : M → ℝ) ∘ (extChartAt I (c₀ a)).symm) := by
      ext w c_idx
      have hw := congrFun hTj ((extChartAt I (c₀ a)).symm w)
      simp only [Function.comp_apply] at hw ⊢
      rw [hw]
      simp [L_j, f_j, v_j]
    rw [hcomp_eq]
    have hcd_w : ContDiffWithinAt ℝ (r : WithTop ℕ∞)
        ((f_j : M → ℝ) ∘ (extChartAt I (c₀ a)).symm) (extChartAt I (c₀ a)).target z :=
      (f_j.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (c₀ a))).contDiffOn _ z.2
    have hclm_bd := L_j.norm_iteratedFDerivWithin_comp_left hcd_w
      (uniqueDiffOn_extChartAt_target (c₀ a)) z.2 hi_le
    have hfa_fj := (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl f_j
      (apply_nonneg _ _)).mp le_rfl a i hi z hz
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hfa_fj
    exact hclm_bd.trans (mul_le_mul hLj_norm hfa_fj (norm_nonneg _) (norm_nonneg _))
  have hvj_bd : ‖v_j‖ ≤ K_A * K_A_rem * ‖C‖ * (q ^ L) ^ m := by
    have hj_split : j = (m * L) * k_r + s := by
      calc j = P_step * m + s := (Nat.div_add_mod j P_step).symm
        _ = (m * L) * k_r + s := by dsimp only [P_step]; ring
    have hmat : ‖matrixCLM A ^ j‖ ≤ K_A * K_A_rem * (q ^ L) ^ m := by
      rw [hj_split, pow_add]
      have hrem_mat : ‖matrixCLM A ^ s‖ ≤ K_A_rem := by
        dsimp only [K_A_rem]
        exact Finset.single_le_sum (f := fun t : ℕ ↦ ‖matrixCLM A ^ t‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hs_lt)
      have hmL : ‖matrixCLM A ^ ((m * L) * k_r)‖ ≤ K_A * (q ^ L) ^ m :=
        (hKA_pow (m * L)).trans_eq (by rw [mul_comm m L, pow_mul])
      have hmL0 : 0 ≤ K_A * (q ^ L) ^ m := mul_nonneg hKA0.le (pow_nonneg (pow_nonneg hq0 _) _)
      calc ‖matrixCLM A ^ ((m * L) * k_r) * matrixCLM A ^ s‖
          ≤ ‖matrixCLM A ^ ((m * L) * k_r)‖ * ‖matrixCLM A ^ s‖ := norm_mul_le _ _
        _ ≤ (K_A * (q ^ L) ^ m) * K_A_rem :=
            mul_le_mul hmL hrem_mat (norm_nonneg _) hmL0
        _ = K_A * K_A_rem * (q ^ L) ^ m := by ring
    calc ‖v_j‖ = ‖(matrixCLM A ^ j) C‖ := rfl
      _ ≤ ‖matrixCLM A ^ j‖ * ‖C‖ := (matrixCLM A ^ j).le_opNorm C
      _ ≤ (K_A * K_A_rem * (q ^ L) ^ m) * ‖C‖ :=
          mul_le_mul_of_nonneg_right hmat (norm_nonneg C)
      _ = K_A * K_A_rem * ‖C‖ * (q ^ L) ^ m := by ring
  have hfj_bd : ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl f_j ≤
      (C_iter * K_rem) * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω *
        (Λ ^ (r * L)) ^ m := by
    have hrem_s := hrem ⟨s, hs_lt⟩ ω u_s rfl
    have hiter_f := hfa_iter u_s f_j m hfj_iter
    calc ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl f_j
        ≤ C_iter * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u_s *
            (Λ ^ (r * L)) ^ m := hiter_f
      _ ≤ C_iter * (K_rem * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) *
            (Λ ^ (r * L)) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrem_s hCiter0)
            (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _)
      _ = (C_iter * K_rem) * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω *
            (Λ ^ (r * L)) ^ m := by ring
  have hbd_vj0 : 0 ≤ K_A * K_A_rem * ‖C‖ * (q ^ L) ^ m :=
    mul_nonneg (mul_nonneg (mul_nonneg hKA0.le hKArem0) (norm_nonneg C))
      (pow_nonneg (pow_nonneg hq0 _) _)
  calc ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl T_j
      ≤ ‖v_j‖ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl f_j := hTj_fa
    _ ≤ (K_A * K_A_rem * ‖C‖ * (q ^ L) ^ m) *
          ((C_iter * K_rem) * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω *
            (Λ ^ (r * L)) ^ m) :=
        mul_le_mul hvj_bd hfj_bd (apply_nonneg _ _) hbd_vj0
    _ = C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω * κ ^ (j / P_step) := by
        dsimp only [C_pre, κ, m]
        rw [mul_pow, ← pow_mul, ← mul_pow, pow_mul]
        ring

private theorem linearGS_higherOrder_core
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {k_r : ℕ} (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    ∃ (N_cov : ℕ) (c₀ : Fin N_cov → M)
      (K₀ : ∀ a : Fin N_cov, TopologicalSpace.Compacts (extChartAt I (c₀ a)).target),
      (∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c₀ a)).source,
        (⟨extChartAt I (c₀ a) y, (extChartAt I (c₀ a)).map_source hy⟩ :
          (extChartAt I (c₀ a)).target) ∈
          interior (K₀ a : Set (extChartAt I (c₀ a)).target)) ∧
      ∃ C₀ > 0, ∀ ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
        ∃ h : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯,
          (h : M → EuclideanSpace ℝ (Fin N)) = linearGS A C φ ω ∧
          ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl h ≤
            C₀ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω ∧
          ∀ (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞))
            (z : (extChartAt I x).target),
            HasSum (fun j : ℕ ↦
              iteratedFDerivWithin ℝ m
                ((fun y ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) y) • (matrixCLM A ^ j) C) ∘
                  (extChartAt I x).symm)
                (extChartAt I x).target z)
              (ContMDiffMap.chartIteratedFDeriv h x m hm z) := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨N_cov, c₀, K₀, hK₀, P_step, κ, C_pre, hP_pos, hκ0, hκ1, hCpre0, hterm_fa⟩ :=
    exists_higherOrder_term_atlas_bound hr g φ A C hρ hk_r hcontract
  have hiter_cr : ∀ j : ℕ, ContMDiff I I (r : WithTop ℕ∞) (φ.symm^[j]) := fun j ↦ by
    induction j with
    | zero => exact contMDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact φ.symm.contMDiff.comp ih
  let C₀ : ℝ := 1 + C_pre * ∑' j : ℕ, κ ^ (j / P_step)
  have hC₀_pos : 0 < C₀ :=
    lt_add_of_lt_of_nonneg zero_lt_one (mul_nonneg hCpre0 (tsum_nonneg fun _ ↦ pow_nonneg hκ0 _))
  refine ⟨N_cov, c₀, K₀, hK₀, C₀, hC₀_pos, fun ω ↦ ?_⟩
  let T_map : ℕ →
      C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
    fun j ↦
      ⟨fun y ↦ ω ((φ.symm^[j]) y) • (matrixCLM A ^ j) C,
        ((ω.contMDiff.comp (hiter_cr j)).smul contMDiff_const)⟩
  have hT_eq : ∀ j : ℕ,
      (fun y : M ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) y) • (matrixCLM A ^ j) C) =
        (T_map j : M → EuclideanSpace ℝ (Fin N)) := fun j ↦ by
    ext y i
    change ω ((φ.toEquiv ^ (-(j : ℤ))) y) * ((matrixCLM A ^ j) C) i =
      ω ((φ.symm^[j]) y) * ((matrixCLM A ^ j) C) i
    rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ j) y]
  have hT_fa : ∀ j : ℕ,
      ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl (T_map j) ≤
        C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω * κ ^ (j / P_step) :=
    fun j ↦ hterm_fa ω j (T_map j) rfl
  let S_N : ℕ →
      C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
    fun n ↦ ∑ j ∈ Finset.range n, T_map j
  have hchart_sum : ∀ (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞)) (K_loc : Set E),
      IsCompact K_loc → K_loc ⊆ (extChartAt I x).target →
      ∃ C_loc > 0, ∀ j : ℕ, ∀ z ∈ K_loc,
        ‖iteratedFDerivWithin ℝ m ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘
          (extChartAt I x).symm) (extChartAt I x).target z‖ ≤
          (C_loc * C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) *
            κ ^ (j / P_step) := by
    intro x m hm K_loc hK_loc hK_sub
    let L_loc : TopologicalSpace.Compacts (extChartAt I x).target :=
      ⟨Subtype.val ⁻¹' K_loc, Subtype.isCompact_iff.mpr
        (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hK_sub])⟩
    obtain ⟨C_loc, hCloc0, hCloc⟩ :=
      ContMDiffMap.exists_chartCkSeminorm_le_finiteAtlasSeminorm
        (F := EuclideanSpace ℝ (Fin N)) hK₀ x L_loc r le_rfl
    refine ⟨C_loc, hCloc0, fun j z hz ↦ ?_⟩
    have hm_r : m ≤ r := Nat.cast_le.mp hm
    have hz_mem : (⟨z, hK_sub hz⟩ : (extChartAt I x).target) ∈ L_loc := hz
    have h1 := (ContMDiffMap.chartCkSeminorm_le_iff x L_loc r le_rfl (T_map j)
      (apply_nonneg _ _)).mp le_rfl m hm_r ⟨z, hK_sub hz⟩ hz_mem
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at h1
    calc ‖iteratedFDerivWithin ℝ m ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘
            (extChartAt I x).symm) (extChartAt I x).target z‖
        ≤ ContMDiffMap.chartCkSeminorm x L_loc r le_rfl (T_map j) := h1
      _ ≤ C_loc * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl (T_map j) := hCloc (T_map j)
      _ ≤ C_loc * (C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω *
            κ ^ (j / P_step)) := mul_le_mul_of_nonneg_left (hT_fa j) hCloc0.le
      _ = (C_loc * C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) *
            κ ^ (j / P_step) := by ring
  let q_ser : M → E → FormalMultilinearSeries ℝ E (EuclideanSpace ℝ (Fin N)) :=
    fun x z m ↦ ∑' j : ℕ, iteratedFDerivWithin ℝ m
      ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I x).symm)
      (extChartAt I x).target z
  have hq_loc : ∀ (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞)),
      TendstoLocallyUniformlyOn
        (fun n z ↦ iteratedFDerivWithin ℝ m
          ((S_N n : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I x).symm)
          (extChartAt I x).target z)
        (fun z ↦ q_ser x z m) atTop (extChartAt I x).target := by
    intro x m hm
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_extChartAt_target x)]
    intro K_loc hK_sub hK_loc
    obtain ⟨C_loc, _, hC_loc⟩ := hchart_sum x m hm K_loc hK_loc hK_sub
    have hsum_u : Summable (fun j : ℕ ↦
        (C_loc * C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) *
          κ ^ (j / P_step)) :=
      (summable_pow_div hκ0 hκ1 hP_pos).mul_left _
    have hlim := tendstoUniformlyOn_tsum_nat hsum_u hC_loc
    refine hlim.congr ?_
    filter_upwards with n z hz
    have hz_tgt : z ∈ (extChartAt I x).target := hK_sub hz
    have hmap_sum :
        ContMDiffMap.chartIteratedFDeriv (∑ j ∈ Finset.range n, T_map j) x m hm =
          ∑ j ∈ Finset.range n, ContMDiffMap.chartIteratedFDeriv (T_map j) x m hm :=
      (ContMDiffMap.chartIteratedFDerivLinearMap_apply x m hm
        (∑ j ∈ Finset.range n, T_map j)).symm.trans
        ((map_sum (ContMDiffMap.chartIteratedFDerivLinearMap
          (F := EuclideanSpace ℝ (Fin N)) (n := (r : WithTop ℕ∞)) x m hm)
          T_map (Finset.range n)).trans
          (Finset.sum_congr rfl fun j _ ↦
            ContMDiffMap.chartIteratedFDerivLinearMap_apply x m hm (T_map j)))
    have hlin := congrArg (fun f : C((extChartAt I x).target,
        E [×m]→L[ℝ] EuclideanSpace ℝ (Fin N)) ↦ f ⟨z, hz_tgt⟩) hmap_sum
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, ContinuousMap.coe_sum,
      Finset.sum_apply] at hlin
    have hsum_eval : ∑ j ∈ Finset.range n,
        ContMDiffMap.chartIteratedFDeriv (T_map j) x m hm ⟨z, hz_tgt⟩ =
        ∑ j ∈ Finset.range n, iteratedFDerivWithin ℝ m
          ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I x).symm)
          (extChartAt I x).target z :=
      Finset.sum_congr rfl fun j _ ↦
        ContMDiffMap.chartIteratedFDeriv_self_target_apply (T_map j) x m hm ⟨z, hz_tgt⟩
    dsimp only [S_N]
    exact (hlin.trans hsum_eval).symm
  obtain ⟨h, hh⟩ := exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn_nat hq_loc
  have h_eq : (h : M → EuclideanSpace ℝ (Fin N)) = linearGS A C φ ω := by
    funext y
    have hzero := hh y 0 (by simp) ⟨extChartAt I y y, mem_extChartAt_target y⟩
    have hval := congrArg (fun L : E [×0]→L[ℝ] EuclideanSpace ℝ (Fin N) ↦
      L (fun j ↦ Fin.elim0 j)) hzero
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, iteratedFDerivWithin_zero_apply,
      Function.comp_apply, (extChartAt I y).left_inv (mem_extChartAt_source y)] at hval
    have hsum_0 : Summable (fun j : ℕ ↦ iteratedFDerivWithin ℝ 0
        ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I y).symm)
        (extChartAt I y).target (extChartAt I y y)) := by
      obtain ⟨C_loc, _, hC_loc⟩ := hchart_sum y 0 (by simp) {extChartAt I y y} isCompact_singleton
        (Set.singleton_subset_iff.mpr (mem_extChartAt_target y))
      refine Summable.of_norm_bounded ((summable_pow_div hκ0 hκ1 hP_pos).mul_left _)
        fun j ↦ hC_loc j _ (Set.mem_singleton _)
    let ev0 : (E [×0]→L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) (EuclideanSpace ℝ (Fin N))
        (fun j ↦ Fin.elim0 j)
    have htsum_0 : ev0 (q_ser y (extChartAt I y y) 0) =
        ∑' j : ℕ, ev0 (iteratedFDerivWithin ℝ 0
          ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I y).symm)
          (extChartAt I y).target (extChartAt I y y)) :=
      ev0.map_tsum hsum_0
    have hev0_term : ∀ j : ℕ, ev0 (iteratedFDerivWithin ℝ 0
        ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I y).symm)
        (extChartAt I y).target (extChartAt I y y)) = T_map j y := fun j ↦ by
      simp [ev0, iteratedFDerivWithin_zero_apply]
    simp_rw [hev0_term] at htsum_0
    have hval' : h y = ev0 (q_ser y (extChartAt I y y) 0) := by simpa [ev0] using hval
    rw [hval', htsum_0, linearGS_apply]
    exact tsum_congr fun j ↦ (congrFun (hT_eq j) y).symm
  refine ⟨h, h_eq, ?_, ?_⟩
  · refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl h
      (mul_nonneg hC₀_pos.le (apply_nonneg _ _))).mpr fun a m hm z hz ↦ ?_
    have hm_le : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := Nat.cast_le.mpr hm
    rw [hh (c₀ a) m hm_le z]
    have hsum_norm : Summable (fun j : ℕ ↦ ‖iteratedFDerivWithin ℝ m
        ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I (c₀ a)).symm)
        (extChartAt I (c₀ a)).target z‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((summable_pow_div hκ0 hκ1 hP_pos).mul_left
          (C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω))
      have h1 := (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl (T_map j)
        (apply_nonneg _ _)).mp le_rfl a m hm z hz
      rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at h1
      exact h1.trans (hT_fa j)
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    refine (hsum_norm.tsum_le_tsum (fun j ↦ ?_)
      ((summable_pow_div hκ0 hκ1 hP_pos).mul_left
        (C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω))).trans ?_
    · have h1 := (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl (T_map j)
        (apply_nonneg _ _)).mp le_rfl a m hm z hz
      rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at h1
      exact h1.trans (hT_fa j)
    · rw [tsum_mul_left]
      have hC0_le : C_pre * ∑' j : ℕ, κ ^ (j / P_step) ≤ C₀ := le_add_of_nonneg_left zero_le_one
      calc (C_pre * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) *
              ∑' j : ℕ, κ ^ (j / P_step)
          = (C_pre * ∑' j : ℕ, κ ^ (j / P_step)) *
              ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω := by ring
        _ ≤ C₀ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω :=
            mul_le_mul_of_nonneg_right hC0_le (apply_nonneg _ _)
  · intro x m hm z
    rw [hh x m hm z]
    have hsum_z : Summable (fun j : ℕ ↦ iteratedFDerivWithin ℝ m
        ((T_map j : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target z) := by
      obtain ⟨C_loc, _, hC_loc⟩ := hchart_sum x m hm {z.1} isCompact_singleton
        (Set.singleton_subset_iff.mpr z.2)
      refine Summable.of_norm_bounded ((summable_pow_div hκ0 hκ1 hP_pos).mul_left _)
        fun j ↦ hC_loc j z.1 (Set.mem_singleton _)
    have hsum_has := hsum_z.hasSum
    simpa only [hT_eq] using hsum_has

/-- **Repaired Proposition 2.3(ii) (`r \ge 1`, compact `M`, `RC21.tex:241-245`).**
On a compact boundaryless Hausdorff manifold `M` with Riemannian metric `g`, if `\rho(A) < 1` and
`\|A^{k_r}\| \|T\phi^{-k_r}\|_\infty^r < 1` for some `k_r > 0`, then for every
`\omega \in C^r(M, \mathbb{R})`, `linearGS A C \phi \omega` belongs to `C^r(M, \mathbb{R}^N)`. -/
theorem linearGS_contMDiff_of_spectralRadius_lt_one_repaired
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    (ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (r : WithTop ℕ∞) (linearGS A C φ ω) := by
  obtain ⟨_, _, _, _, _, _, hcore⟩ := linearGS_higherOrder_core hr g φ A C hρ hk_r hcontract
  obtain ⟨h, h_eq, _, _⟩ := hcore ω
  rw [← h_eq]
  exact h.contMDiff

/-- The linear generalized synchronization operator `\Theta_{(\phi, F)} : C^r(M, \mathbb{R}) \to
C^r(M, \mathbb{R}^N)` (`RC21.tex:247-253`). -/
noncomputable def linearGSOperator
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ where
  toFun ω :=
    ⟨linearGS A C φ ω, linearGS_contMDiff_of_spectralRadius_lt_one_repaired hr g φ A C hρ k_r
      hk_r hcontract ω⟩
  map_add' ω₁ ω₂ := by
    ext m i
    have hbdd₁ : BddAbove (Set.range fun y : M ↦ ‖ω₁ y‖) :=
      (isCompact_range ω₁.contMDiff.continuous.norm).bddAbove
    have hbdd₂ : BddAbove (Set.range fun y : M ↦ ‖ω₂ y‖) :=
      (isCompact_range ω₂.contMDiff.continuous.norm).bddAbove
    have hs₁ := linearGS_summable_of_spectralRadius_lt_one A C φ ω₁ hρ hbdd₁ m
    have hs₂ := linearGS_summable_of_spectralRadius_lt_one A C φ ω₂ hρ hbdd₂ m
    exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (linearGS_add A C φ hs₁ hs₂)
  map_smul' c ω := by
    ext m i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (linearGS_smul A C φ c ω m)

/-- Definitional equality for `linearGSOperator`. -/
theorem linearGSOperator_def
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    (ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) :
    (linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω : M → EuclideanSpace ℝ (Fin N)) =
      linearGS A C φ ω := rfl

/-- Evaluation formula for `linearGSOperator`. -/
@[simp]
theorem linearGSOperator_apply
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    (ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M) :
    linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω m = linearGS A C φ ω m := rfl

/-- Termwise series identity for all chart iterated derivatives of `linearGSOperator` up to order
`r` (`RC21.tex:244`). -/
theorem chartIteratedFDeriv_linearGSOperator_eq_tsum
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    (ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) (m : ℕ)
    (hm : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞)) (z : (extChartAt I x).target) :
    ContMDiffMap.chartIteratedFDeriv (linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω)
        x m hm z =
      ∑' j : ℕ, iteratedFDerivWithin ℝ m
        ((fun y ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) y) • (matrixCLM A ^ j) C) ∘ (extChartAt I x).symm)
        (extChartAt I x).target z := by
  obtain ⟨_, _, _, _, _, _, hcore⟩ := linearGS_higherOrder_core hr g φ A C hρ hk_r hcontract
  obtain ⟨h, h_eq, _, hhas⟩ := hcore ω
  have hgs_eq : h = linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω := by
    ext y i
    exact congrFun (congrArg (fun f : M → EuclideanSpace ℝ (Fin N) ↦ fun y ↦ f y i) h_eq) y
  rw [← hgs_eq]
  exact (hhas x m hm z).tsum_eq.symm

/-- Finite-atlas `C^r` operator bound for `linearGSOperator` (`RC21.tex:294-297`). -/
theorem exists_finiteAtlasSeminorm_linearGSOperator_le
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    {ι : Type*} [Fintype ι] (c : ι → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target)) :
    ∃ C_GS : ℝ, 0 < C_GS ∧ ∀ ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      ContMDiffMap.finiteAtlasSeminorm c K r le_rfl
        (linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω) ≤
        C_GS * ContMDiffMap.finiteAtlasSeminorm c K r le_rfl ω := by
  obtain ⟨_, c₀, K₀, hK₀, C₀, hC₀, hcore⟩ :=
    linearGS_higherOrder_core hr g φ A C hρ hk_r hcontract
  obtain ⟨C₁, hC₁, hle₁⟩ := ContMDiffMap.exists_finiteAtlasSeminorm_le
    (F := EuclideanSpace ℝ (Fin N)) hK₀ c K r le_rfl
  obtain ⟨C₂, hC₂, hle₂⟩ := ContMDiffMap.exists_finiteAtlasSeminorm_le
    (F := ℝ) hK c₀ K₀ r le_rfl
  refine ⟨C₁ * C₀ * C₂, by positivity, fun ω ↦ ?_⟩
  obtain ⟨h, h_eq, hfa, _⟩ := hcore ω
  have hgs_eq : h = linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω := by
    ext y i
    exact congrFun (congrArg (fun f : M → EuclideanSpace ℝ (Fin N) ↦ fun y ↦ f y i) h_eq) y
  rw [← hgs_eq]
  calc ContMDiffMap.finiteAtlasSeminorm c K r le_rfl h
      ≤ C₁ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl h := hle₁ h
    _ ≤ C₁ * (C₀ * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl ω) :=
        mul_le_mul_of_nonneg_left hfa hC₁.le
    _ ≤ C₁ * (C₀ * (C₂ * ContMDiffMap.finiteAtlasSeminorm c K r le_rfl ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle₂ ω) hC₀.le) hC₁.le
    _ = C₁ * C₀ * C₂ * ContMDiffMap.finiteAtlasSeminorm c K r le_rfl ω := by ring

end RepairedHigherOrder

/-! ### 3. Continuity in the Weak Whitney Topology and Openness (Proposition 2.3(iii)) -/

section WhitneyContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {r_g : WithTop ℕ∞}

/-- **Proposition 2.3(iii), continuity (`RC21.tex:246-254`).** On a compact boundaryless Hausdorff
manifold `M`, the linear generalized synchronization operator `\Theta_{(\phi, F)}` is continuous
from `C^r(M, \mathbb{R})` to `C^r(M, \mathbb{R}^N)` in the weak Whitney topology. -/
theorem continuous_linearGSOperator
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    Continuous (linearGSOperator hr g φ A C hρ k_r hk_r hcontract) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨N_cov, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  obtain ⟨C_GS, _, hbd⟩ :=
    exists_finiteAtlasSeminorm_linearGSOperator_le hr g φ A C hρ k_r hk_r hcontract c K hK
  have hp₁ := ContMDiffMap.withSeminorms_finiteAtlasSeminorm (I := I) (M := M) (F := ℝ) (c := c)
    (K := K) r hK
  have hp₂ := ContMDiffMap.withSeminorms_finiteAtlasSeminorm (I := I) (M := M)
    (F := EuclideanSpace ℝ (Fin N)) (c := c) (K := K) r hK
  exact WithSeminorms.continuous_of_isBounded hp₁ hp₂
    (linearGSOperator hr g φ A C hρ k_r hk_r hcontract)
    (Seminorm.IsBounded.of_real fun _ ↦ ⟨{()}, C_GS, fun ω ↦ by
      simpa only [Finset.sup_singleton] using hbd ω⟩)

/-- **Proposition 2.3(iii), openness of immersions (`RC21.tex:254`).** The subset `\Omega_i` of
`C^r(M, \mathbb{R})` consisting of observations whose linear generalized synchronization is an
immersion is open in the weak Whitney topology. -/
theorem isOpen_setOf_isImmersion_linearGS
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    IsOpen {ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
      Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (r : WithTop ℕ∞)
        (linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω)} :=
  (ContMDiffMap.isOpen_setOf_isImmersion (I := I) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
    (M := M) (N := EuclideanSpace ℝ (Fin N)) (n := (r : WithTop ℕ∞))
    (by exact_mod_cast hr)).preimage
    (continuous_linearGSOperator hr g φ A C hρ k_r hk_r hcontract)

/-- **Proposition 2.3(iii), openness of embeddings (`RC21.tex:254`).** The subset `\Omega_e` of
`C^r(M, \mathbb{R})` consisting of observations whose linear generalized synchronization is a smooth
embedding is open in the weak Whitney topology. -/
theorem isOpen_setOf_isSmoothEmbedding_linearGS
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M]
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (k_r : ℕ) (hk_r : 0 < k_r)
    (hcontract :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1) :
    IsOpen {ω : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (r : WithTop ℕ∞)
        (linearGSOperator hr g φ A C hρ k_r hk_r hcontract ω)} :=
  (ContMDiffMap.isOpen_setOf_isSmoothEmbedding (I := I) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
    (M := M) (N := EuclideanSpace ℝ (Fin N)) (n := (r : WithTop ℕ∞))
    (by exact_mod_cast hr)).preimage
    (continuous_linearGSOperator hr g φ A C hρ k_r hk_r hcontract)

end WhitneyContinuity

end Papers.arxiv_2108_05024
