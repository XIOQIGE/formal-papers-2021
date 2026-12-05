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

public import Papers.arxiv_2108_05024.NonCompactC1GS

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.TaylorInverse
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Higher-Order Composition and Iterate Chart Derivative Bounds

This file develops the inductive Faà di Bruno composition estimate and finite-atlas iterate
derivative growth bounds required for Proposition 2.3(ii) (`RC21.tex:241-245`) on compact
boundaryless manifolds in Grigoryeva, Hart, and Ortega (*Learning strange attractors with
reservoir systems*, `arXiv:2108.05024`):

1. **Geometric recurrence and Faà di Bruno split**:
   - `recurrence_half_pow_le`: linear growth bound for sequences satisfying
     `V(m + 1) \le (1/2) R V(m) + B R^m` with `R \ge 1`.
   - `norm_iteratedFDerivWithin_comp_split_le`: separation of the atomic top-order partition
     term `\|D^i U(\Phi z)\| \|D^1 \Phi(z)\|^i` from strictly lower-order outer derivative terms
     in `iteratedFDerivWithin`.
2. **Contracting block parameters and finite-atlas iterate growth**:
   - `exists_higherOrder_GS_params`: unified extraction of block step `L \ge 1`, amplification
     factor `\Lambda \ge 1`, matrix decay base `q \ge 0`, and constant `K_A > 0` satisfying
     `q \Lambda^r < 1` and `B_{\max}^2 \|T\phi^{-k_r}\|_\infty^L \le \Lambda^L / 2` in both the
     contractive (`\|T\phi^{-k_r}\|_\infty < 1`) and expansive (`\|T\phi^{-k_r}\|_\infty \ge 1`)
     regimes.
   - `exists_higherOrder_iterate_chart_bound`: strong-induction bound showing that on a finite
     compact chart cover, the `C^r` finite-atlas seminorm of `u_0 \circ (\phi^{-L k_r})^m`
     grows at most as `C_{\mathrm{iter}} \|u_0\|_{C^r} (\Lambda^{r L})^m` without atlas-constant
     blowup.

## Main declarations

* `recurrence_half_pow_le`, `norm_iteratedFDerivWithin_comp_split_le`.
* `exists_higherOrder_GS_params`, `exists_higherOrder_iterate_chart_bound`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:241-245`, `generalized synch with spectral radius` part (ii)):
    `exists_higherOrder_GS_params`, `exists_higherOrder_iterate_chart_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle Manifold NNReal

section RecurrenceAndComposition

/-- Linear recurrence bound: if `V(m + 1) \le (1/2) R V(m) + B R^m` with `R \ge 1`, then
`V(m) \le (2 B + V_0) R^m` for all `m`. -/
theorem recurrence_half_pow_le {V : ℕ → ℝ} {R B V₀ : ℝ}
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀) (h0 : V 0 ≤ V₀)
    (hstep : ∀ m : ℕ, V (m + 1) ≤ (1 / 2 : ℝ) * R * V m + B * R ^ m) :
    ∀ m : ℕ, V m ≤ (2 * B + V₀) * R ^ m := by
  intro m
  induction m with
  | zero => simpa using h0.trans (le_add_of_nonneg_left (by positivity))
  | succ m ih =>
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hRm : 0 ≤ R ^ m := pow_nonneg hR0 m
    have hpow : R ^ m ≤ R ^ (m + 1) := by
      calc R ^ m = 1 * R ^ m := (one_mul _).symm
        _ ≤ R * R ^ m := mul_le_mul_of_nonneg_right hR hRm
        _ = R ^ (m + 1) := (pow_succ' R m).symm
    calc V (m + 1)
        ≤ (1 / 2 : ℝ) * R * V m + B * R ^ m := hstep m
      _ ≤ (1 / 2 : ℝ) * R * ((2 * B + V₀) * R ^ m) + B * R ^ m :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
      _ = (B + (1 / 2 : ℝ) * V₀) * R ^ (m + 1) + B * R ^ m := by rw [pow_succ']; ring
      _ ≤ (B + (1 / 2 : ℝ) * V₀) * R ^ (m + 1) + B * R ^ (m + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hB)
      _ = (2 * B + (1 / 2 : ℝ) * V₀) * R ^ (m + 1) := by ring
      _ ≤ (2 * B + V₀) * R ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _)
          linarith

/-- Faà di Bruno composition bound separating the atomic top-order partition term
`\|D^i U(\Phi z)\| \|D^1 \Phi(z)\|^i` from the remaining partitions of strictly smaller length
`< i`. -/
theorem norm_iteratedFDerivWithin_comp_split_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : F → G} {Φ : E → F} {s : Set E} {t : Set F} {z : E} {i : ℕ}
    (hU : ContDiffWithinAt ℝ i U t (Φ z)) (hΦ : ContDiffWithinAt ℝ i Φ s z)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hst : ∀ᶠ y in 𝓝[s] z, Φ y ∈ t) :
    ‖iteratedFDerivWithin ℝ i (U ∘ Φ) s z‖ ≤
      ‖iteratedFDerivWithin ℝ i U t (Φ z)‖ * ‖iteratedFDerivWithin ℝ 1 Φ s z‖ ^ i +
        ∑ c ∈ Finset.univ.erase (OrderedFinpartition.atomic i),
          ‖iteratedFDerivWithin ℝ c.length U t (Φ z)‖ *
            ∏ j : Fin c.length, ‖iteratedFDerivWithin ℝ (c.partSize j) Φ s z‖ := by
  classical
  have hcomp := iteratedFDerivWithin_comp_of_eventually_mem hU hΦ ht hs hz hst le_rfl
  rw [hcomp, FormalMultilinearSeries.taylorComp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (OrderedFinpartition.atomic i))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [FormalMultilinearSeries.compAlongOrderedFinpartition_atomic]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin, LinearIsometryEquiv.norm_map]
    rfl
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    exact c.norm_compAlongOrderedFinpartition_le _ _

end RecurrenceAndComposition

section HigherOrderBounds

/-- Extraction of block step `L \ge 1`, amplification factor `\Lambda \ge 1`, matrix decay base
`q \ge 0`, and `K_A > 0` satisfying `q \Lambda^r < 1` and
`B_{\max}^2 \|T\phi^{-k_r}\|_\infty^L \le \Lambda^L / 2`. -/
theorem exists_higherOrder_GS_params
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
    {r : ℕ} (hr : 1 ≤ r) {r_g : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {k_r : ℕ} (hk_r : 0 < k_r)
    (hcontract : ‖matrixCLM A ^ k_r‖ * (supTangentMapNorm g (φ.symm^[k_r])) ^ r < 1)
    (B_max : ℝ) :
    ∃ (L : ℕ) (Λ q K_A : ℝ), 1 ≤ L ∧ 1 ≤ Λ ∧ 0 ≤ q ∧ 0 < K_A ∧ q * Λ ^ r < 1 ∧
      (∀ m : ℕ, ‖matrixCLM A ^ (m * k_r)‖ ≤ K_A * q ^ m) ∧
      B_max ^ 2 * (supTangentMapNorm g (φ.symm^[k_r])) ^ L ≤ Λ ^ L / 2 := by
  let lamStep : ℝ := supTangentMapNorm g (φ.symm^[k_r])
  have hφ_cd1 : ContMDiff I I 1 (φ.symm^[k_r]) := by
    have h1 : ContMDiff I I 1 (φ.symm : M → M) := φ.symm.contMDiff.of_le (by exact_mod_cast hr)
    clear hk_r hcontract
    induction k_r with
    | zero => exact contMDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact h1.comp ih
  have hlam0 : 0 ≤ lamStep := supTangentMapNorm_nonneg g hφ_cd1
  by_cases hlam_lt : lamStep < 1
  · have hgr : gelfandRadius (matrixCLM A) < 1 := by
      rw [spectralRadius_map_ofReal_eq_gelfandRadius] at hρ
      exact ENNReal.ofReal_lt_one.mp hρ
    let r_A : ℝ := (gelfandRadius (matrixCLM A) + 1) / 2
    have hrA0 : 0 ≤ r_A := by
      have := gelfandRadius_nonneg (matrixCLM A)
      dsimp only [r_A]; linarith
    have hrA1 : r_A < 1 := by dsimp only [r_A]; linarith
    have hgr_lt : gelfandRadius (matrixCLM A) < r_A := by dsimp only [r_A]; linarith
    obtain ⟨K_A, hKA0, hKA⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (matrixCLM A) hgr_lt
    have htend : Tendsto (fun L : ℕ ↦ B_max ^ 2 * lamStep ^ L) atTop (𝓝 (B_max ^ 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam_lt).const_mul _
    rw [mul_zero] at htend
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨max 1 L₀, 1, r_A ^ k_r, K_A, le_max_left _ _, le_rfl, pow_nonneg hrA0 _, hKA0,
      ?_, ?_, ?_⟩
    · simpa [one_pow] using pow_lt_one₀ hrA0 hrA1 hk_r.ne'
    · intro m
      rw [← pow_mul, mul_comm m k_r]
      exact hKA (k_r * m)
    · simpa [one_pow] using (hL₀ (max 1 L₀) (le_max_right _ _)).le
  · have hlam_ge : 1 ≤ lamStep := not_lt.mp hlam_lt
    have hlam_pos : 0 < lamStep := zero_lt_one.trans_le hlam_ge
    let q_r : ℝ := ‖matrixCLM A ^ k_r‖
    have htend_d : Tendsto (fun n : ℕ ↦ q_r * ((1 + ((n : ℝ) + 1)⁻¹) * lamStep) ^ r)
        atTop (𝓝 (q_r * ((1 + 0) * lamStep) ^ r)) := by
      refine Tendsto.const_mul q_r (Tendsto.pow (Tendsto.mul_const lamStep ?_) r)
      exact tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hlim_lt : q_r * ((1 + 0) * lamStep) ^ r < 1 := by
      simpa [q_r, lamStep] using hcontract
    obtain ⟨n, hn⟩ := (htend_d.eventually (gt_mem_nhds hlim_lt)).exists
    let d : ℝ := 1 + ((n : ℝ) + 1)⁻¹
    have hd1 : 1 < d := lt_add_of_pos_right 1 (by positivity)
    let Λ : ℝ := d * lamStep
    have hΛ_ge : 1 ≤ Λ := by nlinarith
    have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
    have hratio0 : 0 ≤ lamStep / Λ := div_nonneg hlam0 hΛ_pos.le
    have hratio1 : lamStep / Λ < 1 := (div_lt_one hΛ_pos).mpr (by nlinarith)
    have htend_L : Tendsto (fun L : ℕ ↦ B_max ^ 2 * (lamStep / Λ) ^ L) atTop
        (𝓝 (B_max ^ 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul _
    rw [mul_zero] at htend_L
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
      (htend_L.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let L : ℕ := max 1 L₀
    refine ⟨L, Λ, q_r, 1, le_max_left _ _, hΛ_ge, norm_nonneg _, zero_lt_one, hn, ?_, ?_⟩
    · intro m
      rw [mul_comm m k_r, pow_mul, one_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · change ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' _ hm
    · have hL_le := (hL₀ L (le_max_right _ _)).le
      have hpow_pos : 0 < Λ ^ L := pow_pos hΛ_pos L
      have hmul := mul_le_mul_of_nonneg_right hL_le hpow_pos.le
      have hdiv : B_max ^ 2 * (lamStep / Λ) ^ L * Λ ^ L = B_max ^ 2 * lamStep ^ L := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ hpow_pos.ne']
      linarith

/-- On a compact boundaryless Hausdorff manifold, there exists a finite compact chart cover
`(c₀, K₀)` together with block constants `(L, \Lambda, q, K_A, C_{\mathrm{iter}})` such that for
any `u_0 \in C^r(M, \mathbb{R})`, pulling back along iterates of `g_1 = \phi^{-(L k_r)}` satisfies
`\|u_0 \circ g_1^m\|_{C^r} \le C_{\mathrm{iter}} \|u_0\|_{C^r} (\Lambda^{r L})^m`. -/
theorem exists_higherOrder_iterate_chart_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    {r : ℕ} (hr : 1 ≤ r) [IsManifold I (r : WithTop ℕ∞) M] {r_g : WithTop ℕ∞}
    (g :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
      Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(r : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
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
      ∃ (L : ℕ) (Λ q K_A C_iter : ℝ), 1 ≤ L ∧ 1 ≤ Λ ∧ 0 ≤ q ∧ 0 < K_A ∧ 0 ≤ C_iter ∧
        q * Λ ^ r < 1 ∧ (∀ m : ℕ, ‖matrixCLM A ^ (m * k_r)‖ ≤ K_A * q ^ m) ∧
        ∀ (u₀ u_m : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : ℕ),
          (u_m : M → ℝ) = (fun y ↦ u₀ (((φ.symm^[L * k_r])^[m]) y)) →
          ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u_m ≤
            C_iter * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ *
              (Λ ^ (r * L)) ^ m := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (n := (r : WithTop ℕ∞)) (by exact_mod_cast hr)
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨N_cov, c₀, K₀, hK₀⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  have hK₀_E : ∀ a : Fin N_cov,
      IsCompact (Subtype.val '' (K₀ a : Set (extChartAt I (c₀ a)).target)) :=
    fun a ↦ (K₀ a).isCompact.image continuous_subtype_val
  have hK₀_sub : ∀ a : Fin N_cov,
      Subtype.val '' (K₀ a : Set (extChartAt I (c₀ a)).target) ⊆
        (extChartAt I (c₀ a)).target :=
    fun a z ⟨w, _, hw⟩ ↦ hw ▸ w.2
  choose B_symm hBs_pos hBs_bd using fun a : Fin N_cov ↦
    exists_bound_symmL_trivializationAt_on_isCompact g (c₀ a) (hK₀_E a) (hK₀_sub a)
  choose B_clm hBc_pos hBc_bd using fun b : Fin N_cov ↦
    exists_bound_continuousLinearMapAt_on_isCompact g (c₀ b) (hK₀_E b) (hK₀_sub b)
  let B_max : ℝ := 1 + ∑ a : Fin N_cov, (B_symm a + B_clm a)
  have hB_max_ge1 : 1 ≤ B_max :=
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun a _ ↦ add_nonneg (hBs_pos a).le (hBc_pos a).le)
  have hBs_le : ∀ a : Fin N_cov, B_symm a ≤ B_max := fun a ↦ by
    have h1 : B_symm a ≤ B_symm a + B_clm a := le_add_of_nonneg_right (hBc_pos a).le
    exact h1.trans ((Finset.single_le_sum (fun i _ ↦ add_nonneg (hBs_pos i).le (hBc_pos i).le)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one))
  have hBc_le : ∀ b : Fin N_cov, B_clm b ≤ B_max := fun b ↦ by
    have h1 : B_clm b ≤ B_symm b + B_clm b := le_add_of_nonneg_left (hBs_pos b).le
    exact h1.trans ((Finset.single_le_sum (fun i _ ↦ add_nonneg (hBs_pos i).le (hBc_pos i).le)
      (Finset.mem_univ b)).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨L, Λ, q, K_A, hL1, hΛ1, hq0, hKA0, hqΛ, hKA_pow, hδ₁⟩ :=
    exists_higherOrder_GS_params hr g φ A hρ hk_r hcontract B_max
  let P_step : ℕ := L * k_r
  have hiter_cr : ∀ j : ℕ, ContMDiff I I (r : WithTop ℕ∞) (φ.symm^[j]) := fun j ↦ by
    induction j with
    | zero => exact contMDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact φ.symm.contMDiff.comp ih
  let g₁ : M → M := (φ.symm^[k_r])^[L]
  have hg₁_eq : g₁ = φ.symm^[P_step] := by
    dsimp only [g₁, P_step]
    rw [← Function.iterate_mul, mul_comm]
  have hg₁_cm : ContMDiff I I (r : WithTop ℕ∞) g₁ := by rw [hg₁_eq]; exact hiter_cr P_step
  have hg₁_cd1 : ContMDiff I I 1 g₁ := hg₁_cm.of_le (by exact_mod_cast hr)
  let g₁_map : C^(r : WithTop ℕ∞)⟮I, M; I, M⟯ := ⟨g₁, hg₁_cm⟩
  let lamStep : ℝ := supTangentMapNorm g (φ.symm^[k_r])
  have hlam_cd1 : ContMDiff I I 1 (φ.symm^[k_r]) := (hiter_cr k_r).of_le (by exact_mod_cast hr)
  have hlam0 : 0 ≤ lamStep := supTangentMapNorm_nonneg g hlam_cd1
  have hg₁_tan : ∀ m : M, pointwiseTangentMapNorm g g₁ m ≤ lamStep ^ L := fun m ↦
    pointwiseTangentMapNorm_iterate_le g hlam_cd1 hlam0
      (fun y ↦ pointwiseTangentMapNorm_le_supTangentMapNorm g hlam_cd1 y) L m
  have hg₁_deriv1 : ∀ (a b : Fin N_cov) (z : (extChartAt I (c₀ a)).target), z ∈ K₀ a →
      ∀ (hyb : g₁ ((extChartAt I (c₀ a)).symm z) ∈ (extChartAt I (c₀ b)).source),
        (⟨extChartAt I (c₀ b) (g₁ ((extChartAt I (c₀ a)).symm z)),
          (extChartAt I (c₀ b)).map_source hyb⟩ : (extChartAt I (c₀ b)).target) ∈ K₀ b →
        ‖iteratedFDerivWithin ℝ 1
          (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm)
          (extChartAt I (c₀ a)).target z‖ ≤ Λ ^ L / 2 := by
    intro a b z hza hyb hwb
    let y : M := (extChartAt I (c₀ a)).symm z
    have hya : y ∈ (extChartAt I (c₀ a)).source := (extChartAt I (c₀ a)).map_target z.2
    have hzy : extChartAt I (c₀ a) y = z := (extChartAt I (c₀ a)).right_inv z.2
    have hw_eq : (extChartAt I (c₀ b)).symm (extChartAt I (c₀ b) (g₁ y)) = g₁ y :=
      (extChartAt I (c₀ b)).left_inv hyb
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target (c₀ a) _ z.2)]
    have hfd_range : fderivWithin ℝ (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm)
        (extChartAt I (c₀ a)).target z =
        fderivWithin ℝ (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm) (range I) z := by
      rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target (c₀ a)).mem_nhds z.2),
        I.range_eq_univ, fderivWithin_univ]
    rw [hfd_range]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [← hzy, fderivWithin_extChartAt_self_apply_eq hya hyb
      (hg₁_cd1.mdifferentiable one_ne_zero y) u]
    have hclm_bd :
        ‖(trivializationAt E (TangentSpace I) (c₀ b)).continuousLinearMapAt ℝ (g₁ y)‖ ≤
          B_clm b := by
      have hb := hBc_bd b (extChartAt I (c₀ b) (g₁ y)) ⟨_, hwb, rfl⟩
      rwa [hw_eq] at hb
    have hsymm_bd : ‖(trivializationAt E (TangentSpace I) (c₀ a)).symmL ℝ y‖ ≤ B_symm a :=
      hBs_bd a z ⟨z, hza, rfl⟩
    calc ‖(trivializationAt E (TangentSpace I) (c₀ b)).continuousLinearMapAt ℝ (g₁ y)
            (mfderiv I I g₁ y ((trivializationAt E (TangentSpace I) (c₀ a)).symmL ℝ y u))‖
        ≤ ‖(trivializationAt E (TangentSpace I) (c₀ b)).continuousLinearMapAt ℝ (g₁ y)‖ *
            ‖mfderiv I I g₁ y ((trivializationAt E (TangentSpace I) (c₀ a)).symmL ℝ y u)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_clm b * (pointwiseTangentMapNorm g g₁ y *
            ‖(trivializationAt E (TangentSpace I) (c₀ a)).symmL ℝ y u‖) :=
          mul_le_mul hclm_bd (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            (hBc_pos b).le
      _ ≤ B_clm b * (lamStep ^ L *
            (‖(trivializationAt E (TangentSpace I) (c₀ a)).symmL ℝ y‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hg₁_tan y) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              (pow_nonneg hlam0 _))
            (hBc_pos b).le
      _ ≤ B_clm b * (lamStep ^ L * (B_symm a * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsymm_bd (norm_nonneg u)) (pow_nonneg hlam0 _))
            (hBc_pos b).le
      _ ≤ B_max * (lamStep ^ L * (B_max * ‖u‖)) :=
          mul_le_mul (hBc_le b)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBs_le a) (norm_nonneg u))
              (pow_nonneg hlam0 _))
            (mul_nonneg (pow_nonneg hlam0 _)
              (mul_nonneg (hBs_pos a).le (norm_nonneg u)))
            (zero_le_one.trans hB_max_ge1)
      _ = (B_max ^ 2 * lamStep ^ L) * ‖u‖ := by ring
      _ ≤ (Λ ^ L / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hδ₁ (norm_nonneg u)
  let K_M : Fin N_cov → Set M := fun b ↦
    (extChartAt I (c₀ b)).symm '' (Subtype.val '' (K₀ b : Set (extChartAt I (c₀ b)).target))
  let P_ab : Fin N_cov → Fin N_cov → Set E := fun a b ↦
    (Subtype.val '' (K₀ a : Set (extChartAt I (c₀ a)).target)) ∩
      (g₁ ∘ (extChartAt I (c₀ a)).symm) ⁻¹' K_M b
  have hP_compact : ∀ a b, IsCompact (P_ab a b) := fun a b ↦ by
    have hKM : IsCompact (K_M b) := (hK₀_E b).image_of_continuousOn
      ((continuousOn_extChartAt_symm (c₀ b)).mono (hK₀_sub b))
    have hf : ContinuousOn (g₁ ∘ (extChartAt I (c₀ a)).symm)
        (Subtype.val '' (K₀ a : Set (extChartAt I (c₀ a)).target)) :=
      hg₁_cm.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (c₀ a)).mono (hK₀_sub a))
    have hclosed : IsClosed (P_ab a b) :=
      hf.preimage_isClosed_of_isClosed (hK₀_E a).isClosed hKM.isClosed
    exact (hK₀_E a).of_isClosed_subset hclosed inter_subset_left
  have hP_bd_raw : ∀ p : Fin N_cov × Fin N_cov × Fin (r + 1), ∃ M_p : ℝ,
      ∀ z ∈ P_ab p.1 p.2.1,
        ‖iteratedFDerivWithin ℝ p.2.2
          (extChartAt I (c₀ p.2.1) ∘ g₁ ∘ (extChartAt I (c₀ p.1)).symm)
          (extChartAt I (c₀ p.1)).target z‖ ≤ M_p := by
    rintro ⟨a, b, k⟩
    let U_ab : Set E := (extChartAt I (c₀ a)).target ∩
      (g₁ ∘ (extChartAt I (c₀ a)).symm) ⁻¹' (extChartAt I (c₀ b)).source
    have hU_open : IsOpen U_ab :=
      (hg₁_cm.continuous.comp_continuousOn
        (continuousOn_extChartAt_symm (c₀ a))).isOpen_inter_preimage
        (isOpen_extChartAt_target (c₀ a)) (isOpen_extChartAt_source (c₀ b))
    have hP_sub : P_ab a b ⊆ U_ab := by
      rintro z ⟨hz_K, _, ⟨w, _, rfl⟩, hy_eq⟩
      refine ⟨hK₀_sub a hz_K, ?_⟩
      change (g₁ ∘ (extChartAt I (c₀ a)).symm) z ∈ (extChartAt I (c₀ b)).source
      rw [← hy_eq]
      exact (extChartAt I (c₀ b)).map_target w.2
    have hΦ_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
        (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm) U_ab := by
      have h1 : ContMDiffOn 𝓘(ℝ, E) I (r : WithTop ℕ∞)
          (g₁ ∘ (extChartAt I (c₀ a)).symm) U_ab :=
        hg₁_cm.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (c₀ a)).mono inter_subset_left)
      exact ((contMDiffOn_extChartAt (I := I) (x := c₀ b)).comp h1
        fun z hz ↦ by simpa [extChartAt_source, U_ab] using hz.2).contDiffOn
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
    have hcont_U : ContinuousOn (fun z : E ↦
        ‖iteratedFDerivWithin ℝ k (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm)
          (extChartAt I (c₀ a)).target z‖) U_ab := by
      refine ((hΦ_cd.continuousOn_iteratedFDerivWithin hk_le hU_open.uniqueDiffOn).norm).congr
        fun z hz ↦ ?_
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen k (isOpen_extChartAt_target (c₀ a)) hz.1,
        iteratedFDerivWithin_of_isOpen k hU_open hz]
    obtain ⟨M_p, hMp⟩ := ((hP_compact a b).bddAbove_image (hcont_U.mono hP_sub)).imp
      fun M hM z hz ↦ hM ⟨z, hz, rfl⟩
    exact ⟨M_p, hMp⟩
  choose M_p hMp using hP_bd_raw
  let M_L : ℝ := 1 + ∑ p : Fin N_cov × Fin N_cov × Fin (r + 1), max 0 (M_p p)
  have hML1 : 1 ≤ M_L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hML_bd : ∀ (a b : Fin N_cov) (k : ℕ) (hk : k ≤ r) (z : E), z ∈ P_ab a b →
      ‖iteratedFDerivWithin ℝ k (extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a)).symm)
        (extChartAt I (c₀ a)).target z‖ ≤ M_L := by
    intro a b k hk z hz
    let p : Fin N_cov × Fin N_cov × Fin (r + 1) := (a, b, ⟨k, Nat.lt_succ_of_le hk⟩)
    have h1 := hMp p z hz
    have h2 : max 0 (M_p p) ≤ ∑ q : Fin N_cov × Fin N_cov × Fin (r + 1), max 0 (M_p q) :=
      Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ p)
    exact h1.trans ((le_max_right 0 (M_p p)).trans (h2.trans (le_add_of_nonneg_left zero_le_one)))
  let u_iter : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ → ℕ → C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    fun u₀ m ↦ Nat.rec u₀ (fun _ prev ↦ prev.comp g₁_map) m
  have hu_iter_coe : ∀ (u₀ : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : ℕ),
      (u_iter u₀ m : M → ℝ) = fun y ↦ u₀ (g₁^[m] y) := by
    intro u₀ m
    induction m with
    | zero => rfl
    | succ k ih =>
      ext y
      change u_iter u₀ k (g₁ y) = u₀ ((g₁^[k + 1]) y)
      rw [ih, Function.iterate_succ_apply]
  have hind_bound : ∀ i : ℕ, ∀ hir : i ≤ r, ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ (u₀ : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : ℕ) (a : Fin N_cov)
        (z : (extChartAt I (c₀ a)).target), z ∈ K₀ a →
        ‖ContMDiffMap.chartIteratedFDeriv (u_iter u₀ m) (c₀ a) i (Nat.cast_le.mpr hir) z‖ ≤
          C_i * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ * (Λ ^ (r * L)) ^ m := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hir
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · refine ⟨1, zero_le_one, fun u₀ m a z _ ↦ ?_⟩
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, norm_iteratedFDerivWithin_zero,
          Function.comp_apply, hu_iter_coe]
        let y : M := g₁^[m] ((extChartAt I (c₀ a)).symm z)
        obtain ⟨b, hyb, hwb⟩ := hK₀ y
        have h0_bd : ‖u₀ y‖ ≤ ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ := by
          have hfa := (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl u₀
            (apply_nonneg _ _)).mp le_rfl b 0 (Nat.zero_le r) _ (interior_subset hwb)
          rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, norm_iteratedFDerivWithin_zero,
            Function.comp_apply, (extChartAt I (c₀ b)).left_inv hyb] at hfa
          exact hfa
        have hR1 : 1 ≤ (Λ ^ (r * L)) ^ m := one_le_pow₀ (one_le_pow₀ hΛ1)
        calc ‖u₀ y‖ ≤ ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ := h0_bd
          _ ≤ 1 * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ * (Λ ^ (r * L)) ^ m := by
            rw [one_mul]
            exact le_mul_of_one_le_right (apply_nonneg _ _) hR1
      · have hlt : ∀ k : ℕ, ∀ hk : k < i, ∃ C_k : ℝ, 0 ≤ C_k ∧
            ∀ (u₀ : C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : ℕ) (a : Fin N_cov)
              (z : (extChartAt I (c₀ a)).target), z ∈ K₀ a →
              ‖ContMDiffMap.chartIteratedFDeriv (u_iter u₀ m) (c₀ a) k
                (Nat.cast_le.mpr (hk.le.trans hir)) z‖ ≤
                C_k * ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀ *
                  (Λ ^ (r * L)) ^ m :=
          fun k hk ↦ ih k hk (hk.le.trans hir)
        choose C_k hCk0 hCk using fun k : Fin i ↦ hlt k.1 k.2
        let C_lt : ℝ := ∑ k : Fin i, C_k k
        have hClt0 : 0 ≤ C_lt := Finset.sum_nonneg fun k _ ↦ hCk0 k
        let A_i : ℝ := (Fintype.card (OrderedFinpartition i) : ℝ) * M_L ^ i * C_lt
        have hAi0 : 0 ≤ A_i := by positivity
        refine ⟨2 * A_i + 1, by positivity, fun u₀ m a z hza ↦ ?_⟩
        let S_i : Seminorm ℝ C^(r : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
          Finset.univ.sup fun a' : Fin N_cov ↦
            ContMDiffMap.chartDerivativeSeminorm (c₀ a') (K₀ a') i (by exact_mod_cast hir)
        let S₀ : ℝ := ContMDiffMap.finiteAtlasSeminorm c₀ K₀ r le_rfl u₀
        have hS₀0 : 0 ≤ S₀ := apply_nonneg _ _
        let V : ℕ → ℝ := fun m' ↦ S_i (u_iter u₀ m')
        have hV0 : V 0 ≤ S₀ := by
          refine Seminorm.finset_sup_apply_le hS₀0 fun a' _ ↦ ?_
          exact (ContMDiffMap.chartDerivativeSeminorm_le_iff _ _ _ _ _ hS₀0).mpr fun z' hz' ↦
            (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl u₀ hS₀0).mp le_rfl a' i hir
              z' hz'
        have hVstep : ∀ m' : ℕ, V (m' + 1) ≤
            (1 / 2 : ℝ) * Λ ^ (r * L) * V m' + (A_i * S₀) * (Λ ^ (r * L)) ^ m' := by
          intro m'
          have hVm'0 : 0 ≤ V m' := apply_nonneg _ _
          have hrhs0 : 0 ≤ (1 / 2 : ℝ) * Λ ^ (r * L) * V m' +
              (A_i * S₀) * (Λ ^ (r * L)) ^ m' :=
            add_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hΛ1) _)) hVm'0)
              (mul_nonneg (mul_nonneg hAi0 hS₀0)
                (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _))
          refine Seminorm.finset_sup_apply_le hrhs0 fun a' _ ↦ ?_
          refine (ContMDiffMap.chartDerivativeSeminorm_le_iff _ _ _ _ _ hrhs0).mpr
            fun z' hz' ↦ ?_
          let y : M := g₁ ((extChartAt I (c₀ a')).symm z')
          obtain ⟨b, hyb, hwb⟩ := hK₀ y
          have hzP : (z' : E) ∈ P_ab a' b :=
            ⟨⟨z', hz', rfl⟩,
              ⟨extChartAt I (c₀ b) y, ⟨⟨extChartAt I (c₀ b) y,
                (extChartAt I (c₀ b)).map_source hyb⟩, interior_subset hwb, rfl⟩,
                (extChartAt I (c₀ b)).left_inv hyb⟩⟩
          let U_map : E → ℝ := (u_iter u₀ m' : M → ℝ) ∘ (extChartAt I (c₀ b)).symm
          let Φ_map : E → E := extChartAt I (c₀ b) ∘ g₁ ∘ (extChartAt I (c₀ a')).symm
          let V_open : Set E := (extChartAt I (c₀ a')).target ∩
            (g₁ ∘ (extChartAt I (c₀ a')).symm) ⁻¹' (extChartAt I (c₀ b)).source
          have hV_open : IsOpen V_open :=
            (hg₁_cm.continuous.comp_continuousOn
              (continuousOn_extChartAt_symm (c₀ a'))).isOpen_inter_preimage
              (isOpen_extChartAt_target (c₀ a')) (isOpen_extChartAt_source (c₀ b))
          have hz'_V : (z' : E) ∈ V_open := ⟨z'.2, hyb⟩
          have hΦ_cd : ContDiffWithinAt ℝ i Φ_map (extChartAt I (c₀ a')).target z' := by
            have h1 : ContMDiffOn 𝓘(ℝ, E) I (r : WithTop ℕ∞)
                (g₁ ∘ (extChartAt I (c₀ a')).symm) V_open :=
              hg₁_cm.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (c₀ a')).mono inter_subset_left)
            have h2 : ContDiffOn ℝ (r : WithTop ℕ∞) Φ_map V_open :=
              ((contMDiffOn_extChartAt (I := I) (x := c₀ b)).comp h1
                fun z hz ↦ by simpa [extChartAt_source, V_open] using hz.2).contDiffOn
            exact ((h2.contDiffAt (hV_open.mem_nhds hz'_V)).of_le
              (by exact_mod_cast hir)).contDiffWithinAt
          have hU_cd : ContDiffWithinAt ℝ i U_map (extChartAt I (c₀ b)).target (Φ_map z') := by
            have h1 : ContDiffOn ℝ (r : WithTop ℕ∞) U_map (extChartAt I (c₀ b)).target :=
              ((u_iter u₀ m').contMDiff.comp_contMDiffOn
                (contMDiffOn_extChartAt_symm (c₀ b))).contDiffOn
            exact (h1 _ ((extChartAt I (c₀ b)).map_source hyb)).of_le (by exact_mod_cast hir)
          have hst : ∀ᶠ v in 𝓝[(extChartAt I (c₀ a')).target] (z' : E),
              Φ_map v ∈ (extChartAt I (c₀ b)).target :=
            Filter.Eventually.mono (nhdsWithin_le_nhds (hV_open.mem_nhds hz'_V)) fun _ hv ↦
              (extChartAt I (c₀ b)).map_source hv.2
          have heq_loc :
              ((u_iter u₀ (m' + 1) : M → ℝ) ∘ (extChartAt I (c₀ a')).symm) =ᶠ[
                𝓝[(extChartAt I (c₀ a')).target] (z' : E)] U_map ∘ Φ_map := by
            refine Filter.Eventually.mono (nhdsWithin_le_nhds (hV_open.mem_nhds hz'_V))
              fun v hv ↦ ?_
            change u_iter u₀ m' (g₁ ((extChartAt I (c₀ a')).symm v)) =
              u_iter u₀ m' ((extChartAt I (c₀ b)).symm
                (extChartAt I (c₀ b) (g₁ ((extChartAt I (c₀ a')).symm v))))
            have hmem : g₁ ((extChartAt I (c₀ a')).symm v) ∈ (extChartAt I (c₀ b)).source := hv.2
            rw [(extChartAt I (c₀ b)).left_inv hmem]
          rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
          have hiter_eq := heq_loc.iteratedFDerivWithin_eq (𝕜 := ℝ) (by
            change u_iter u₀ m' y =
              u_iter u₀ m' ((extChartAt I (c₀ b)).symm (extChartAt I (c₀ b) y))
            rw [(extChartAt I (c₀ b)).left_inv hyb]) i
          rw [hiter_eq]
          have hsplit := norm_iteratedFDerivWithin_comp_split_le hU_cd hΦ_cd
            (uniqueDiffOn_extChartAt_target (c₀ b)) (uniqueDiffOn_extChartAt_target (c₀ a'))
            z'.2 hst
          refine hsplit.trans (add_le_add ?_ ?_)
          · let w_pt : (extChartAt I (c₀ b)).target :=
              ⟨Φ_map z', (extChartAt I (c₀ b)).map_source hyb⟩
            have hw_mem : w_pt ∈ K₀ b := interior_subset hwb
            have hU_bd : ‖iteratedFDerivWithin ℝ i U_map (extChartAt I (c₀ b)).target (Φ_map z')‖ ≤
                V m' := by
              have hle_b : ContMDiffMap.chartDerivativeSeminorm (c₀ b) (K₀ b) i
                  (by exact_mod_cast hir) (u_iter u₀ m') ≤ V m' :=
                (Finset.le_sup (f := fun a' : Fin N_cov ↦
                  ContMDiffMap.chartDerivativeSeminorm (c₀ a') (K₀ a') i (by exact_mod_cast hir))
                  (Finset.mem_univ b) :
                  ContMDiffMap.chartDerivativeSeminorm (c₀ b) (K₀ b) i (by exact_mod_cast hir) ≤
                    S_i) (u_iter u₀ m')
              have hch := (ContMDiffMap.chartDerivativeSeminorm_le_iff (c₀ b) (K₀ b) i
                (by exact_mod_cast hir) (u_iter u₀ m') hVm'0).mp hle_b w_pt hw_mem
              rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hch
              exact hch
            have hΦ1_bd : ‖iteratedFDerivWithin ℝ 1 Φ_map (extChartAt I (c₀ a')).target z'‖ ≤
                Λ ^ L / 2 := hg₁_deriv1 a' b z' hz' hyb (interior_subset hwb)
            have hpow_bd : (Λ ^ L / 2) ^ i ≤ (1 / 2 : ℝ) * Λ ^ (r * L) := by
              rw [div_pow, div_eq_mul_inv, mul_comm]
              have h2i : ((2 : ℝ) ^ i)⁻¹ ≤ 1 / 2 := by
                have h2_le : (2 : ℝ) ≤ 2 ^ i := by
                  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi_pos)
                simpa [one_div] using inv_anti₀ (by norm_num) h2_le
              have hΛ_pow : (Λ ^ L) ^ i ≤ Λ ^ (r * L) := by
                rw [← pow_mul, mul_comm L i]
                exact pow_le_pow_right₀ hΛ1 (Nat.mul_le_mul_right L hir)
              exact mul_le_mul h2i hΛ_pow (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _)
                (by norm_num)
            calc ‖iteratedFDerivWithin ℝ i U_map (extChartAt I (c₀ b)).target (Φ_map z')‖ *
                  ‖iteratedFDerivWithin ℝ 1 Φ_map (extChartAt I (c₀ a')).target z'‖ ^ i
                ≤ V m' * (Λ ^ L / 2) ^ i :=
                  mul_le_mul hU_bd (pow_le_pow_left₀ (norm_nonneg _) hΦ1_bd i)
                    (pow_nonneg (norm_nonneg _) _) hVm'0
              _ ≤ V m' * ((1 / 2 : ℝ) * Λ ^ (r * L)) :=
                  mul_le_mul_of_nonneg_left hpow_bd hVm'0
              _ = (1 / 2 : ℝ) * Λ ^ (r * L) * V m' := by ring
          · have hterm_bd : ∀ p ∈ Finset.univ.erase (OrderedFinpartition.atomic i),
                ‖iteratedFDerivWithin ℝ p.length U_map (extChartAt I (c₀ b)).target (Φ_map z')‖ *
                  ∏ j : Fin p.length,
                    ‖iteratedFDerivWithin ℝ (p.partSize j) Φ_map
                      (extChartAt I (c₀ a')).target z'‖ ≤
                  (M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m' := by
              intro p hp
              have hplen : p.length < i :=
                p.length_lt_of_ne_atomic (Finset.mem_erase.mp hp).1
              have hU_lt := hCk ⟨p.length, hplen⟩ u₀ m' b
                ⟨Φ_map z', (extChartAt I (c₀ b)).map_source hyb⟩ (interior_subset hwb)
              rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hU_lt
              have hCk_le : C_k ⟨p.length, hplen⟩ ≤ C_lt :=
                Finset.single_le_sum (fun k _ ↦ hCk0 k)
                  (Finset.mem_univ (⟨p.length, hplen⟩ : Fin i))
              have hU_lt' : ‖iteratedFDerivWithin ℝ p.length U_map (extChartAt I (c₀ b)).target
                  (Φ_map z')‖ ≤ C_lt * S₀ * (Λ ^ (r * L)) ^ m' :=
                hU_lt.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCk_le hS₀0)
                  (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _))
              have hprod_bd : ∏ j : Fin p.length,
                  ‖iteratedFDerivWithin ℝ (p.partSize j) Φ_map (extChartAt I (c₀ a')).target z'‖ ≤
                  M_L ^ i := by
                have h1 : ∏ j : Fin p.length,
                    ‖iteratedFDerivWithin ℝ (p.partSize j) Φ_map
                      (extChartAt I (c₀ a')).target z'‖ ≤
                    ∏ _j : Fin p.length, M_L :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
                    hML_bd a' b (p.partSize j) ((p.partSize_le j).trans hir) z' hzP
                rw [Finset.prod_const, Finset.card_fin] at h1
                exact h1.trans (pow_le_pow_right₀ hML1 p.length_le)
              calc ‖iteratedFDerivWithin ℝ p.length U_map (extChartAt I (c₀ b)).target
                      (Φ_map z')‖ *
                    ∏ j : Fin p.length,
                      ‖iteratedFDerivWithin ℝ (p.partSize j) Φ_map
                        (extChartAt I (c₀ a')).target z'‖
                  ≤ (C_lt * S₀ * (Λ ^ (r * L)) ^ m') * M_L ^ i :=
                    mul_le_mul hU_lt' hprod_bd (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                      (by positivity)
                _ = (M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m' := by ring
            have hsum_nonneg : 0 ≤ (M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m' :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hML1) _) hClt0)
                hS₀0) (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _)
            calc ∑ p ∈ Finset.univ.erase (OrderedFinpartition.atomic i),
                  ‖iteratedFDerivWithin ℝ p.length U_map (extChartAt I (c₀ b)).target (Φ_map z')‖ *
                    ∏ j : Fin p.length,
                      ‖iteratedFDerivWithin ℝ (p.partSize j) Φ_map
                        (extChartAt I (c₀ a')).target z'‖
                ≤ ∑ _p ∈ Finset.univ.erase (OrderedFinpartition.atomic i),
                    (M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m' := Finset.sum_le_sum hterm_bd
              _ = (Finset.univ.erase (OrderedFinpartition.atomic i)).card •
                    ((M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m') := Finset.sum_const _
              _ = ((Finset.univ.erase (OrderedFinpartition.atomic i)).card : ℝ) *
                    ((M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m') := nsmul_eq_mul _ _
              _ ≤ (Fintype.card (OrderedFinpartition i) : ℝ) *
                    ((M_L ^ i * C_lt) * S₀ * (Λ ^ (r * L)) ^ m') :=
                  mul_le_mul_of_nonneg_right
                    (Nat.cast_le.mpr (Finset.card_le_univ _)) hsum_nonneg
              _ = A_i * S₀ * (Λ ^ (r * L)) ^ m' := by dsimp only [A_i]; ring
        have hrec := recurrence_half_pow_le (one_le_pow₀ hΛ1) (mul_nonneg hAi0 hS₀0) hS₀0 hV0
          hVstep m
        have hle_a : ContMDiffMap.chartDerivativeSeminorm (c₀ a) (K₀ a) i
            (by exact_mod_cast hir) (u_iter u₀ m) ≤ V m :=
          (Finset.le_sup (f := fun a' : Fin N_cov ↦
            ContMDiffMap.chartDerivativeSeminorm (c₀ a') (K₀ a') i (by exact_mod_cast hir))
            (Finset.mem_univ a) :
            ContMDiffMap.chartDerivativeSeminorm (c₀ a) (K₀ a) i (by exact_mod_cast hir) ≤ S_i)
            (u_iter u₀ m)
        have hpt := (ContMDiffMap.chartDerivativeSeminorm_le_iff (c₀ a) (K₀ a) i
          (by exact_mod_cast hir) (u_iter u₀ m) (by positivity)).mp
          (hle_a.trans hrec) z hza
        refine hpt.trans_eq ?_
        ring
  choose C_i hCi0 hCi using fun i : Fin (r + 1) ↦ hind_bound i.1 (Nat.le_of_lt_succ i.2)
  let C_iter : ℝ := ∑ i : Fin (r + 1), C_i i
  have hCiter0 : 0 ≤ C_iter := Finset.sum_nonneg fun i _ ↦ hCi0 i
  refine ⟨N_cov, c₀, K₀, hK₀, L, Λ, q, K_A, C_iter, hL1, hΛ1, hq0, hKA0, hCiter0, hqΛ, hKA_pow,
    fun u₀ u_m m hum ↦ ?_⟩
  have hum_eq : u_m = u_iter u₀ m := by
    ext y
    rw [hum, hu_iter_coe, ← hg₁_eq]
  rw [hum_eq]
  refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c₀ K₀ r le_rfl (u_iter u₀ m)
    (by positivity)).mpr fun a i hi z hz ↦ ?_
  have hCi_le : C_i ⟨i, Nat.lt_succ_of_le hi⟩ ≤ C_iter :=
    Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ _)
  refine (hCi ⟨i, Nat.lt_succ_of_le hi⟩ u₀ m a z hz).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCi_le (apply_nonneg _ _))
    (pow_nonneg (pow_nonneg (zero_le_one.trans hΛ1) _) _)

end HigherOrderBounds

end Papers.arxiv_2108_05024
