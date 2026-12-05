module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05169.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Closability Examples, Planar Singleton Polarity, and Proposition 3.4 (`arXiv:2105.05169`, §3)

Planar singleton polarity ($N = 2$), Section 3 Examples 3.1–3.3 (`main.tex:256–269`), and
Proposition 3.4 (`main.tex:282–288`) — both the public Case-1 counterexample disproving the
literal $\hat{\theta}$ disjunct when $\kappa = 0$ and the sharp repaired Dirichlet closure
theorem under `IsLocallyInfiniteEverywhere κ` — from Ait Oussaid, Akhlil, Ben Aadi, and El Ouali,
*Generalized Nonlocal Robin Laplacian on Arbitrary Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `isPolar_singleton_fin2`, `isRelPolar_singleton_fin2`: singletons in $\mathbb{R}^2$ are polar
  and relatively polar.
* `unitDiskFin2`, `eastPoleFin2`, `westPoleFin2`, `example_3_1_preForm_eq`,
  `example_3_1_seq_not_closable`, `example_3_1_not_closable` (Example 3.1, `main.tex:256–261`).
* `example_3_2_not_closable_dirac`, `example_3_2_closable_of_admissible`
  (Example 3.2, `main.tex:263–265`).
* `fractionalJumpMeasure`, `isSymmetricJumpMeasure_fractionalJumpMeasure`,
  `isAdmissiblePair_fractionalJumpMeasure`, `example_3_3_closable_of_admissible`
  (Example 3.3, `main.tex:267–269`).
* `proposition_3_4_hatTheta_counterexample`,
  `proposition_3_4_hatTheta_counterexample_nonvacuous`,
  `proposition_3_4_isClosable_of_locallyInfinite_kappa`,
  `proposition_3_4_closure_eq_dirichlet` (Proposition 3.4, `main.tex:282–288`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

private lemma submodule_coe_sub {M : Type*} [SeminormedAddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (a b : S) : ((a - b : S) : M) = a.1 - b.1 := rfl

private lemma w1p_value_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    ContinuousLinearMap.map_sub]

theorem dirac_preimage_offDiagSwap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {Ω : Opens E} (q : OffDiagBoundary Ω) {A : Set (OffDiagBoundary Ω)}
    (hA : MeasurableSet A) :
    (Measure.dirac q) (offDiagSwap ⁻¹' A) = (Measure.dirac (offDiagSwap q)) A := by
  rw [Measure.dirac_apply' _ (measurable_offDiagSwap hA), Measure.dirac_apply' _ hA]
  rfl

/-! ### Planar singleton polarity and the unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ -/

section PlanarPolarity

/-- Ambient Euclidean plane $\mathbb{R}^2$. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
def unitDiskFin2 : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

@[simp] theorem coe_unitDiskFin2 : (unitDiskFin2 : Set E2) = Metric.ball 0 1 := by rfl

theorem isBounded_unitDiskFin2 : IsBounded (unitDiskFin2 : Set E2) := by
  rw [coe_unitDiskFin2]; exact Metric.isBounded_ball

private lemma finrank_E2 : Module.finrank ℝ E2 = 2 :=
  (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).trans
    (Fintype.card_fin 2)

theorem norm_eastVec : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : E2)]

private lemma mem_frontier_unitDisk_of_norm_one {v : E2} (hv : ‖v‖ = 1) :
    v ∈ frontier (unitDiskFin2 : Set E2) := by
  rw [unitDiskFin2.isOpen.frontier_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let t : ℝ := max 0 (1 - ε / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨t • v, ?_, ?_⟩
    · change dist (t • v) 0 < 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0, hv, mul_one]; exact ht1
    · rw [dist_eq_norm, show v - t • v = (1 - t) • v by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith), hv, mul_one]
      have hge : 1 - ε / 2 ≤ t := le_max_right _ _
      linarith
  · change ¬ dist v 0 < 1
    rw [dist_zero_right, hv]; exact lt_irrefl 1

/-- Boundary point $z = (1, 0) \in \partial B(0, 1) \subset \mathbb{R}^2$. -/
def eastPoleFin2 : Boundary unitDiskFin2 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), mem_frontier_unitDisk_of_norm_one norm_eastVec⟩

/-- Antipodal boundary point $z' = (-1, 0) \in \partial B(0, 1) \subset \mathbb{R}^2$. -/
def westPoleFin2 : Boundary unitDiskFin2 :=
  ⟨-EuclideanSpace.single 0 (1 : ℝ),
    mem_frontier_unitDisk_of_norm_one (by rw [norm_neg, norm_eastVec])⟩

theorem eastPoleFin2_ne_westPoleFin2 : eastPoleFin2 ≠ westPoleFin2 := by
  intro h
  have h0 : (eastPoleFin2.1 : Fin 2 → ℝ) 0 = (westPoleFin2.1 : Fin 2 → ℝ) 0 :=
    congrFun (congrArg (fun z : Boundary unitDiskFin2 ↦ (z.1 : Fin 2 → ℝ)) h) 0
  simp [eastPoleFin2, westPoleFin2] at h0
  norm_num at h0

private lemma sum_two_mul_three_inv_pow_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, 2 * (3⁻¹ : ℝ) ^ (k + 1) ≤ 1 := by
  suffices h : ∑ k ∈ Finset.range N, 2 * (3⁻¹ : ℝ) ^ (k + 1) = 1 - (3⁻¹ : ℝ) ^ N by
    rw [h]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) N]
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma orth_finset_sum_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (horth : ∀ j k, j ≠ k → ⟪g j, g k⟫_ℝ = 0) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, g k‖ ^ 2 = ∑ k ∈ Finset.range N, ‖g k‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ih,
      Finset.sum_range_succ]
    have h1 : ⟪∑ k ∈ Finset.range n, g k, g n⟫_ℝ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun k hk ↦ horth k n (Finset.mem_range.mp hk).ne
    have h2 : ⟪g n, ∑ k ∈ Finset.range n, g k⟫_ℝ = 0 := by rw [real_inner_comm, h1]
    linarith

private lemma lp_coeFn_finset_sum_top (N : ℕ) (f : ℕ → Lp ℝ 2 (volume.restrict (univ : Set E2))) :
    ⇑(∑ k ∈ Finset.range N, f k) =ᵐ[volume.restrict (univ : Set E2)]
      fun x ↦ ∑ k ∈ Finset.range N, f k x := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (univ : Set E2))] with x hx
    rw [Finset.range_zero, Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range n, f k) (f n), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_range_succ]

/-- Every singleton $\{x_0\} \subseteq \mathbb{R}^2$ is polar ($\mathrm{Cap}(\{x_0\}) = 0$). -/
theorem isPolar_singleton_fin2 (x₀ : E2) : IsPolarSet {x₀} := by
  rw [isPolarSet_iff]
  by_contra hne
  have hfin : Analysis.absCap {x₀} < ⊤ :=
    Analysis.absCap_lt_top_of_isBounded isBounded_singleton
  let δ : ℝ := (Analysis.absCap {x₀}).toReal / 2
  have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hne hfin.ne)
  obtain ⟨C, hC0, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E2)
  let r : ℕ → ℝ := fun k ↦ (3⁻¹ : ℝ) ^ (k + 1)
  have hr_pos (k : ℕ) : 0 < r k := pow_pos (by norm_num) (k + 1)
  choose ρ ρ' hcd h01 h1 h0 hfderiv hnorm_fd using fun k ↦ hcut x₀ (r k) (hr_pos k)
  have hts (k : ℕ) : tsupport (ρ k) ⊆ closedBall x₀ (2 * r k) :=
    closure_minimal (fun x hx ↦ le_of_not_gt fun hgt ↦ hx (h0 k x hgt)) isClosed_closedBall
  have hcpt (k : ℕ) : HasCompactSupport (ρ k) :=
    (isCompact_closedBall x₀ (2 * r k)).of_isClosed_subset (isClosed_tsupport _) (hts k)
  let φ : ℕ → 𝓓((⊤ : Opens E2), ℝ) := fun k ↦ ⟨ρ k, hcd k (⊤ : ℕ∞), hcpt k, subset_univ _⟩
  let u : ℕ → W1p volume (⊤ : Opens E2) 2 :=
    fun k ↦ W1p.ofTestFunctionₗ volume (⊤ : Opens E2) 2 (φ k)
  let V₁ : ℝ := volume.real (closedBall (0 : E2) 1)
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  have hvol (k : ℕ) : volume.real (closedBall x₀ (2 * r k)) = (2 * r k) ^ 2 * V₁ := by
    have h := Measure.addHaar_real_closedBall' (μ := volume) x₀ (r := 2 * r k)
      (mul_nonneg zero_le_two (hr_pos k).le)
    rwa [finrank_E2] at h
  have hval_norm (k : ℕ) : ‖W1p.value (u k)‖ ≤ 2 * r k * Real.sqrt V₁ := by
    have hsq : ‖W1p.value (u k)‖ ^ 2 ≤ (2 * r k * Real.sqrt V₁) ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      have hae : (fun x ↦ (W1p.value (u k) x) ^ 2) =ᵐ[volume.restrict ((⊤ : Opens E2) : Set E2)]
          fun x ↦ (ρ k x) ^ 2 :=
        (TauCeti.W1p.value_ofTestFunctionₗ_ae
          (mu := volume) (Omega := (⊤ : Opens E2)) (p := 2) (φ k)).mono
          fun x hx ↦ by dsimp only; rw [hx]; rfl
      rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ]
      have hint_ρ : Integrable (fun x ↦ (ρ k x) ^ 2) volume := by
        have hcont : Continuous (fun x ↦ (ρ k x) ^ 2) := ((hcd k (⊤ : ℕ∞)).continuous).pow 2
        have hcs : HasCompactSupport (fun x ↦ (ρ k x) ^ 2) :=
          (hcpt k).comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero)
        exact hcont.integrable_of_hasCompactSupport hcs
      have hint_ind : Integrable ((closedBall x₀ (2 * r k)).indicator fun _ ↦ (1 : ℝ)) volume :=
        (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      calc ∫ x, (ρ k x) ^ 2 ∂volume
          ≤ ∫ x, (closedBall x₀ (2 * r k)).indicator (fun _ ↦ (1 : ℝ)) x ∂volume := by
            refine integral_mono hint_ρ hint_ind fun x ↦ ?_
            by_cases hx : x ∈ closedBall x₀ (2 * r k)
            · rw [indicator_of_mem hx]
              nlinarith [(h01 k x).1, (h01 k x).2]
            · have hρ0 : ρ k x = 0 :=
                Function.notMem_support.mp fun hs ↦ hx (hts k (subset_tsupport _ hs))
              simp [hx, hρ0]
        _ = volume.real (closedBall x₀ (2 * r k)) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]
        _ = (2 * r k * Real.sqrt V₁) ^ 2 := by
            rw [hvol k, mul_pow (2 * r k) (Real.sqrt V₁) 2, Real.sq_sqrt hV₁]
    nlinarith [norm_nonneg (W1p.value (u k)),
      mul_nonneg (mul_nonneg zero_le_two (hr_pos k).le) (Real.sqrt_nonneg V₁)]
  have hgrad_bound (k : ℕ) (x : E2) : ‖_root_.gradient (ρ k) x‖ ≤ C * (r k)⁻¹ := by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map, (hfderiv k x).fderiv]
    exact hnorm_fd k x
  have hgrad_norm_sq (k : ℕ) : ‖W1p.gradient (u k)‖ ^ 2 ≤ 4 * C ^ 2 * V₁ := by
    rw [l2_vec_norm_sq_eq_integral, TauCeti.W1p.gradient_ofTestFunctionₗ]
    have hae : (fun x ↦
          ‖TauCeti.gradientTestFunctionLp (mu := volume) (Omega := (⊤ : Opens E2)) 2 (φ k) x‖ ^ 2)
        =ᵐ[volume.restrict ((⊤ : Opens E2) : Set E2)] fun x ↦ ‖_root_.gradient (ρ k) x‖ ^ 2 :=
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E2)) 2
        (φ k)).mono fun x hx ↦ by dsimp only; rw [hx]; rfl
    rw [integral_congr_ae hae, Opens.coe_top]
    calc ∫ x in univ, ‖_root_.gradient (ρ k) x‖ ^ 2 ∂volume
        ≤ (C * (r k)⁻¹) ^ 2 * volume.real (closedBall x₀ (2 * r k)) :=
          TauCeti.setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall (hts k)
            fun x _ ↦ hgrad_bound k x
      _ = 4 * C ^ 2 * V₁ := by
          rw [hvol k]
          have hrne : r k ≠ 0 := (hr_pos k).ne'
          field_simp [hrne]; ring
  have hgrad_orth_lt {j k : ℕ} (hjk : j < k) : ⟪W1p.gradient (u j), W1p.gradient (u k)⟫_ℝ = 0 := by
    rw [L2.inner_def, TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := (⊤ : Opens E2)) 2 (φ j),
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := (⊤ : Opens E2)) 2 (φ k)] with x hgj hgk
    rw [hgj, hgk]
    change ⟪_root_.gradient (ρ j) x, _root_.gradient (ρ k) x⟫_ℝ = 0
    have hgap : 2 * r k < r j := by
      have hpow : (3⁻¹ : ℝ) ^ (k + 1) ≤ (3⁻¹ : ℝ) ^ (j + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc 2 * r k = 2 * (3⁻¹ : ℝ) ^ (k + 1) := rfl
        _ ≤ 2 * (3⁻¹ : ℝ) ^ (j + 2) := by linarith
        _ = (2 / 3) * r j := by dsimp [r]; rw [pow_succ]; ring
        _ < r j := by linarith [hr_pos j]
    rcases lt_or_ge (dist x x₀) (r j) with hlt | hge
    · have hev : ρ j =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hlt] with y hy
        exact h1 j y (ball_subset_closedBall hy)
      dsimp only [_root_.gradient]
      rw [hev.fderiv_eq, fderiv_const_apply, map_zero, inner_zero_left]
    · have hgt : 2 * r k < dist x x₀ := hgap.trans_le hge
      have hev : ρ k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        have hop : IsOpen {y : E2 | 2 * r k < dist y x₀} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hop.mem_nhds hgt] with y hy
        exact h0 k y hy
      dsimp only [_root_.gradient]
      rw [hev.fderiv_eq, fderiv_const_apply, map_zero, inner_zero_right]
  have hgrad_orth (j k : ℕ) (hne' : j ≠ k) : ⟪W1p.gradient (u j), W1p.gradient (u k)⟫_ℝ = 0 := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hgrad_orth_lt hlt
    · exact absurd rfl hne'
    · rw [real_inner_comm]; exact hgrad_orth_lt hgt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((V₁ + 4 * C ^ 2 * V₁ + 1) / δ ^ 2)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let U : W1p volume (⊤ : Opens E2) 2 := ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, u k
  have hU_val_norm_sq : ‖W1p.value U‖ ^ 2 ≤ V₁ / (N : ℝ) ^ 2 := by
    have hval_eq : W1p.value U = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, W1p.value (u k) := by
      simp only [U, ← TauCeti.W1p.valueL_apply, map_smul, map_sum]
    have hle : ‖W1p.value U‖ ≤ ((N : ℝ)⁻¹) * Real.sqrt V₁ := by
      rw [hval_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      calc ‖∑ k ∈ Finset.range N, W1p.value (u k)‖
          ≤ ∑ k ∈ Finset.range N, ‖W1p.value (u k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, 2 * r k * Real.sqrt V₁ :=
            Finset.sum_le_sum fun k _ ↦ hval_norm k
        _ = (∑ k ∈ Finset.range N, 2 * r k) * Real.sqrt V₁ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * Real.sqrt V₁ := mul_le_mul_of_nonneg_right
            (sum_two_mul_three_inv_pow_le_one N) (Real.sqrt_nonneg V₁)
        _ = Real.sqrt V₁ := one_mul _
    calc ‖W1p.value U‖ ^ 2 ≤ (((N : ℝ)⁻¹) * Real.sqrt V₁) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = V₁ / (N : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hV₁, inv_pow, div_eq_inv_mul]
  have hU_grad_norm_sq : ‖W1p.gradient U‖ ^ 2 ≤ 4 * C ^ 2 * V₁ / (N : ℝ) := by
    have hgrad_eq : W1p.gradient U = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, W1p.gradient (u k) := by
      simp only [U, ← TauCeti.W1p.gradientL_apply, map_smul, map_sum]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow,
      orth_finset_sum_norm_sq (fun k ↦ W1p.gradient (u k)) hgrad_orth N]
    calc ((N : ℝ)⁻¹) ^ 2 * ∑ k ∈ Finset.range N, ‖W1p.gradient (u k)‖ ^ 2
        ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ _ ∈ Finset.range N, (4 * C ^ 2 * V₁) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hgrad_norm_sq k) (sq_nonneg _)
      _ = 4 * C ^ 2 * V₁ / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have hU_norm_lt : ‖U‖ < δ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N₀)
    have hV_le : V₁ / (N : ℝ) ^ 2 ≤ V₁ / (N : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos, sq]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hN_pos.le hN1) hV₁
    have hsq : ‖U‖ ^ 2 < δ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      calc ‖W1p.value U‖ ^ 2 + ‖W1p.gradient U‖ ^ 2
          ≤ V₁ / (N : ℝ) + 4 * C ^ 2 * V₁ / (N : ℝ) :=
            add_le_add (hU_val_norm_sq.trans hV_le) hU_grad_norm_sq
        _ < (V₁ + 4 * C ^ 2 * V₁ + 1) / (N : ℝ) := by
            rw [← add_div]; exact div_lt_div_of_pos_right (by linarith) hN_pos
        _ < δ ^ 2 := by
            rw [div_lt_iff₀ hN_pos]
            have hN_gt : (V₁ + 4 * C ^ 2 * V₁ + 1) / δ ^ 2 < (N : ℝ) :=
              hN₀.trans_le (by exact_mod_cast Nat.le_succ N₀)
            have h := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN_gt
            linarith
    nlinarith [norm_nonneg U]
  have hU_one : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ ((3⁻¹ : ℝ) ^ N)), 1 ≤ W1p.value U x := by
    have hval_eq : W1p.value U = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, W1p.value (u k) := by
      simp only [U, ← TauCeti.W1p.valueL_apply, map_smul, map_sum]
    have hae_top : ∀ᵐ x ∂volume.restrict (univ : Set E2),
        x ∈ Metric.ball x₀ ((3⁻¹ : ℝ) ^ N) → 1 ≤ W1p.value U x := by
      filter_upwards [hval_eq ▸ Lp.coeFn_smul ((N : ℝ)⁻¹) (∑ k ∈ Finset.range N, W1p.value (u k)),
        lp_coeFn_finset_sum_top N (fun k ↦ W1p.value (u k)),
        ae_all_iff.mpr fun k ↦ TauCeti.W1p.value_ofTestFunctionₗ_ae
          (mu := volume) (Omega := (⊤ : Opens E2)) (p := 2) (φ k)] with x hsm hsum hφx hxB
      rw [hsm, Pi.smul_apply, hsum, smul_eq_mul]
      have hterm (k : ℕ) (hk : k ∈ Finset.range N) : W1p.value (u k) x = 1 := by
        rw [hφx k]
        change ρ k x = 1
        refine h1 k x (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hxB).le.trans ?_))
        have hk_lt : k < N := Finset.mem_range.mp hk
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hN_pos.ne']
    have hsub_ae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ ((3⁻¹ : ℝ) ^ N)),
        x ∈ Metric.ball x₀ ((3⁻¹ : ℝ) ^ N) → 1 ≤ W1p.value U x :=
      hae_top.filter_mono (ae_mono (Measure.restrict_mono (subset_univ _)
        (le_rfl : (volume : Measure E2) ≤ volume)))
    filter_upwards [hsub_ae, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB
    exact hx hxB
  have hcap_le : Analysis.absCap {x₀} ≤ ENNReal.ofReal ‖U‖ := by
    rw [Analysis.absCap_def]
    exact iInf₂_le U ⟨Metric.ball x₀ ((3⁻¹ : ℝ) ^ N), isOpen_ball,
      singleton_subset_iff.mpr (mem_ball_self (pow_pos (by norm_num) N)), hU_one⟩
  have hlt : Analysis.absCap {x₀} < Analysis.absCap {x₀} := by
    calc Analysis.absCap {x₀} ≤ ENNReal.ofReal ‖U‖ := hcap_le
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hU_norm_lt.le
      _ < ENNReal.ofReal ((Analysis.absCap {x₀}).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hne hfin.ne)).mpr
            (half_lt_self (ENNReal.toReal_pos hne hfin.ne))
      _ = Analysis.absCap {x₀} := ENNReal.ofReal_toReal hfin.ne
  exact lt_irrefl _ hlt

/-- Every singleton $\{x_0\} \subseteq \mathbb{R}^2$ is relatively polar with respect to any open
set $\Omega \subseteq \mathbb{R}^2$. -/
theorem isRelPolar_singleton_fin2 (Ω : Opens E2) (x₀ : E2) :
    IsRelativelyPolarSet Ω {x₀} := by
  rw [isRelativelyPolarSet_iff]
  exact le_antisymm ((relCap_le_absCap_on_closure Ω {x₀}).trans_eq
    (isPolarSet_iff.mp (isPolar_singleton_fin2 x₀))) zero_le

end PlanarPolarity

/-! ### Examples 3.1, 3.2, and 3.3 (`main.tex:256–269`) -/

section Examples3_1_to_3_3

section GeneralAntipodalExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Symmetric two-point jump measure $\frac{1}{2}(\delta_{(z, z')} + \delta_{(z', z)})$ on
$(\partial\Omega \times \partial\Omega) \setminus d$ for distinct $z \ne z' \in \partial\Omega$. -/
def antipodalJumpMeasure {Ω : Opens E} {z z' : Boundary Ω} (hzz' : z ≠ z') :
    Measure (OffDiagBoundary Ω) :=
  ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac ⟨(z, z'), hzz'⟩ + Measure.dirac ⟨(z', z), hzz'.symm⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem antipodalJumpMeasure_eq {Ω : Opens E} {z z' : Boundary Ω} (hzz' : z ≠ z') :
    antipodalJumpMeasure hzz' =
      ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac ⟨(z, z'), hzz'⟩ + Measure.dirac ⟨(z', z), hzz'.symm⟩) :=
  by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isSymmetricJumpMeasure_antipodalJumpMeasure {Ω : Opens E} {z z' : Boundary Ω}
    (hzz' : z ≠ z') : IsSymmetricJumpMeasure (antipodalJumpMeasure hzz') := by
  let q₁ : OffDiagBoundary Ω := ⟨(z, z'), hzz'⟩
  let q₂ : OffDiagBoundary Ω := ⟨(z', z), hzz'.symm⟩
  have hswap1 : offDiagSwap q₁ = q₂ := Subtype.ext (Prod.ext (by simp [q₁, q₂]) (by simp [q₁, q₂]))
  have hswap2 : offDiagSwap q₂ = q₁ := Subtype.ext (Prod.ext (by simp [q₁, q₂]) (by simp [q₁, q₂]))
  rw [antipodalJumpMeasure_eq]
  refine IsSymmetricJumpMeasure.smul ?_ _
  rw [isSymmetricJumpMeasure_iff]
  ext A hA
  rw [Measure.map_apply measurable_offDiagSwap hA, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    dirac_preimage_offDiagSwap _ hA, dirac_preimage_offDiagSwap _ hA, hswap1, hswap2, add_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
instance isFiniteMeasure_antipodalJumpMeasure {Ω : Opens E} {z z' : Boundary Ω} (hzz' : z ≠ z') :
    IsFiniteMeasure (antipodalJumpMeasure hzz') := by
  rw [antipodalJumpMeasure_eq]; constructor; simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integral_antipodalJumpMeasure {Ω : Opens E} {z z' : Boundary Ω} (hzz' : z ≠ z')
    (g : OffDiagBoundary Ω → ℝ) :
    ∫ q, g q ∂antipodalJumpMeasure hzz' =
      2⁻¹ * (g ⟨(z, z'), hzz'⟩ + g ⟨(z', z), hzz'.symm⟩) := by
  rw [antipodalJumpMeasure_eq, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, smul_eq_mul]
  simp

theorem h1ContCompact_mem_preDomainW1p_of_finite {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    {u : W1p volume Ω 2} (hu : u ∈ Analysis.h1ContCompact Ω) :
    u ∈ preDomainW1p Ω κ θ := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_contBoundaryTrace Ω ⟨u, hu⟩).continuousOn
  rw [mem_preDomainW1p_iff]
  refine ⟨hu, ?_, ?_⟩
  · exact MemLp.of_bound (measurable_contBoundaryTrace Ω ⟨u, hu⟩).aestronglyMeasurable C
      (Eventually.of_forall fun z ↦ hC z (mem_univ z))
  · exact MemLp.of_bound (measurable_contJump Ω ⟨u, hu⟩).aestronglyMeasurable (2 * C)
      (Eventually.of_forall fun q ↦ by
        rw [contJump_apply]
        calc ‖contBoundaryTrace Ω ⟨u, hu⟩ q.1.1 - contBoundaryTrace Ω ⟨u, hu⟩ q.1.2‖
            ≤ ‖contBoundaryTrace Ω ⟨u, hu⟩ q.1.1‖ + ‖contBoundaryTrace Ω ⟨u, hu⟩ q.1.2‖ :=
              norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _))
          _ = 2 * C := (two_mul C).symm)

theorem antipodal_preForm_eq {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z z' : Boundary Ω} (hzz' : z ≠ z') {u : W1p volume Ω 2}
    (hu : u ∈ Analysis.h1ContCompact Ω) :
    let hpre := h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z)
      (antipodalJumpMeasure hzz') hu
    nonlocalRobinPreForm Ω (Measure.dirac z) (antipodalJumpMeasure hzz')
      ⟨W1p.value u, value_mem_preDomain hpre⟩ ⟨W1p.value u, value_mem_preDomain hpre⟩ =
      ‖W1p.gradient u‖ ^ 2 + (contBoundaryTrace Ω ⟨u, hu⟩ z) ^ 2 +
        (contBoundaryTrace Ω ⟨u, hu⟩ z - contBoundaryTrace Ω ⟨u, hu⟩ z') ^ 2 := by
  intro hpre
  rw [nonlocalRobinPreForm_apply_w1p _ _ hpre hpre hu hu, real_inner_self_eq_norm_sq,
    integral_dirac, ← sq, integral_antipodalJumpMeasure]
  simp only [contJump_apply]
  ring

theorem nonlocalRobinPreForm_zero_left_diag {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω))
    {u : W1p volume Ω 2} (hu : u ∈ preDomainW1p Ω 0 θ) (hcc : u ∈ Analysis.h1ContCompact Ω) :
    nonlocalRobinPreForm Ω 0 θ ⟨W1p.value u, value_mem_preDomain hu⟩
      ⟨W1p.value u, value_mem_preDomain hu⟩ =
      ‖W1p.gradient u‖ ^ 2 + ∫ q, (contJump Ω ⟨u, hcc⟩ q) ^ 2 ∂θ := by
  rw [nonlocalRobinPreForm_apply_w1p 0 θ hu hu hcc hcc, real_inner_self_eq_norm_sq,
    integral_zero_measure, add_zero]
  simp_rw [← sq]

theorem not_isClosableForm_zero_left_of_seq {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (w : ℕ → Analysis.h1ContCompact Ω)
    (hw_pre : ∀ n, (w n : W1p volume Ω 2) ∈ preDomainW1p Ω 0 θ)
    (hw_tend : Tendsto (fun n ↦ (w n : W1p volume Ω 2)) atTop (𝓝 0))
    (hjump_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ < ε)
    (hjump_ge : ∀ n, 1 ≤ ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ) :
    ¬ Analysis.IsClosableForm (preDomain Ω 0 θ) (nonlocalRobinPreForm Ω 0 θ) := by
  intro hclos
  let f : ℕ → preDomain Ω 0 θ :=
    fun n ↦ ⟨W1p.value (w n : W1p volume Ω 2), value_mem_preDomain (hw_pre n)⟩
  have hf_l2 : Tendsto (fun n ↦ (f n : L2Omega Ω)) atTop (𝓝 0) := by
    have hv := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).continuous.tendsto 0).comp hw_tend
    rw [ContinuousLinearMap.map_zero] at hv
    exact hv.congr fun n ↦ TauCeti.W1p.valueL_apply (w n : W1p volume Ω 2)
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      nonlocalRobinPreForm Ω 0 θ (f m - f n) (f m - f n) < ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw_tend.cauchySeq (Real.sqrt (ε / 2))
      (Real.sqrt_pos.mpr (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := hjump_cauchy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hdiff_pre : (w m : W1p volume Ω 2) - (w n : W1p volume Ω 2) ∈ preDomainW1p Ω 0 θ :=
      (preDomainW1p Ω 0 θ).sub_mem (hw_pre m) (hw_pre n)
    have hdiff_cc : (w m : W1p volume Ω 2) - (w n : W1p volume Ω 2) ∈ Analysis.h1ContCompact Ω :=
      (w m - w n).2
    have hsub_f : f m - f n =
        ⟨W1p.value ((w m : W1p volume Ω 2) - (w n : W1p volume Ω 2)),
          value_mem_preDomain hdiff_pre⟩ :=
      Subtype.ext (w1p_value_sub (w m : W1p volume Ω 2) (w n : W1p volume Ω 2)).symm
    rw [hsub_f, nonlocalRobinPreForm_zero_left_diag θ hdiff_pre hdiff_cc]
    have hmk : (⟨(w m : W1p volume Ω 2) - (w n : W1p volume Ω 2), hdiff_cc⟩ :
        Analysis.h1ContCompact Ω) = w m - w n := Subtype.ext rfl
    rw [hmk]
    have hd : ‖(w m : W1p volume Ω 2) - (w n : W1p volume Ω 2)‖ < Real.sqrt (ε / 2) := by
      simpa [dist_eq_norm] using hN₁ m ((le_max_left N₁ N₂).trans hm) n
        ((le_max_left N₁ N₂).trans hn)
    have hg : ‖W1p.gradient ((w m : W1p volume Ω 2) - (w n : W1p volume Ω 2))‖ ^ 2 ≤
        ‖(w m : W1p volume Ω 2) - (w n : W1p volume Ω 2)‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖W1p.value ((w m : W1p volume Ω 2) - (w n : W1p volume Ω 2))‖]
    have hsq : ‖(w m : W1p volume Ω 2) - (w n : W1p volume Ω 2)‖ ^ 2 < ε / 2 :=
      (by nlinarith [norm_nonneg ((w m : W1p volume Ω 2) - (w n : W1p volume Ω 2))] :
        _ < (Real.sqrt (ε / 2)) ^ 2).trans_eq (Real.sq_sqrt (half_pos hε).le)
    have hj := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
    linarith
  have hlim0 := (Analysis.isClosableForm_iff _ _).mp hclos |>.2.2 f hcauchy hf_l2
  have hge1 (n : ℕ) : 1 ≤ nonlocalRobinPreForm Ω 0 θ (f n) (f n) := by
    dsimp only [f]
    rw [nonlocalRobinPreForm_zero_left_diag θ (hw_pre n) (w n).2]
    have hmk : (⟨(w n : W1p volume Ω 2), (w n).2⟩ : Analysis.h1ContCompact Ω) = w n :=
      Subtype.ext rfl
    rw [hmk]
    linarith [hjump_ge n, sq_nonneg ‖W1p.gradient (w n : W1p volume Ω 2)‖]
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall hge1)
  norm_num at h1le0

theorem exists_seq_not_closable_of_relPolar_singleton {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z z' : Boundary Ω} (hzz' : z ≠ z') (hz_pol : IsRelativelyPolarSet Ω {z.1}) :
    ∃ (u : ℕ → W1p volume Ω 2) (hu : ∀ n, u n ∈ Analysis.h1ContCompact Ω),
      Tendsto u atTop (𝓝 0) ∧
      (∀ n, contBoundaryTrace Ω ⟨u n, hu n⟩ z = 1) ∧
      (∀ n, contBoundaryTrace Ω ⟨u n, hu n⟩ z' = 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        let f := fun k ↦ (⟨W1p.value (u k), value_mem_preDomain
          (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z)
            (antipodalJumpMeasure hzz') (hu k))⟩ :
          preDomain Ω (Measure.dirac z) (antipodalJumpMeasure hzz'))
        nonlocalRobinPreForm Ω (Measure.dirac z) (antipodalJumpMeasure hzz')
          (f m - f n) (f m - f n) < ε) ∧
      Tendsto (fun n ↦
        let f_n : preDomain Ω (Measure.dirac z) (antipodalJumpMeasure hzz') :=
          ⟨W1p.value (u n), value_mem_preDomain
            (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z)
              (antipodalJumpMeasure hzz') (hu n))⟩
        nonlocalRobinPreForm Ω (Measure.dirac z) (antipodalJumpMeasure hzz') f_n f_n)
        atTop (𝓝 2) := by
  have hpol : Analysis.IsRelPolar Ω {z.1} :=
    Analysis.isRelPolar_iff.mpr (isRelativelyPolarSet_iff.mp hz_pol)
  obtain ⟨v, _, hv1, hv_norm⟩ := Analysis.exists_contCompact_unit_on_compact_of_isRelPolar
    hΩ isCompact_singleton (singleton_subset_iff.mpr (frontier_subset_closure z.2)) hpol
  have hopen_compl : IsOpen ({z'.1}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hmem_compl : ({z.1} : Set E) ⊆ {z'.1}ᶜ :=
    singleton_subset_iff.mpr fun heq ↦ hzz' (Subtype.ext heq)
  obtain ⟨ψ, hψ, hψ01, hψ_one, hψ_cpt, hψ_ts⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hopen_compl hmem_compl
  obtain ⟨Cψ, hCψ⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ_cpt.fderiv (𝕜 := ℝ))
  let M : ℝ := max 1 Cψ
  have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
  have hψM : ∀ x ∈ Ω, |ψ x| ≤ M := fun x _ ↦ by
    have hx := hψ01 (mem_range_self x)
    exact (abs_of_nonneg hx.1).trans_le (hx.2.trans (le_max_left 1 Cψ))
  have hgM : ∀ x ∈ Ω, ‖_root_.gradient ψ x‖ ≤ M := fun x _ ↦ by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hCψ x).trans (le_max_right 1 Cψ)
  let w : ℕ → W1p volume Ω 2 :=
    fun n ↦ TauCeti.W1p.contDiffSMul ψ hψ hM0 hψM hgM (v n : W1p volume Ω 2)
  have hw_cc (n : ℕ) : w n ∈ Analysis.h1ContCompact Ω :=
    Analysis.contDiffSMul_mem_h1ContCompact hψ hM0 hψM hgM (v n).2
  have hψ_z : ψ z.1 = 1 := interior_subset (hψ_one (mem_singleton _))
  have hψ_z' : ψ z'.1 = 0 :=
    Function.notMem_support.mp fun hs ↦ hψ_ts (subset_tsupport _ hs) (mem_singleton _)
  have hw_z (n : ℕ) : contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z = 1 := by
    rw [contBoundaryTrace_apply]; dsimp only [w]
    rw [Analysis.contCompactRep_contDiffSMul, hψ_z, (hv1 n z.1 (mem_singleton _)).2, mul_one]
  have hw_z' (n : ℕ) : contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z' = 0 := by
    rw [contBoundaryTrace_apply]; dsimp only [w]
    rw [Analysis.contCompactRep_contDiffSMul, hψ_z', zero_mul]
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    let T := TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := Ω) (p := 2) ψ hψ hM0 hψM hgM
    have hv0 : Tendsto (fun n ↦ ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm
    have hT := (T.continuous.tendsto 0).comp hv0
    rw [ContinuousLinearMap.map_zero] at hT
    exact hT.congr fun n ↦
      TauCeti.W1p.contDiffSMulL_apply (mu := volume) (Omega := Ω) (p := 2) hψ hM0 hψM hgM
        ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)
  refine ⟨w, hw_cc, hw_tend, hw_z, hw_z', ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw_tend.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    intro f
    have hdiff_cc : w m - w n ∈ Analysis.h1ContCompact Ω :=
      (Analysis.h1ContCompact Ω).sub_mem (hw_cc m) (hw_cc n)
    have hsub_f : f m - f n = ⟨W1p.value (w m - w n), value_mem_preDomain
        (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z)
          (antipodalJumpMeasure hzz') hdiff_cc)⟩ :=
      Subtype.ext (w1p_value_sub (w m) (w n)).symm
    rw [hsub_f, antipodal_preForm_eq hΩ hzz' hdiff_cc]
    have htr_sub : (⟨w m - w n, hdiff_cc⟩ : Analysis.h1ContCompact Ω) =
        ⟨w m, hw_cc m⟩ - ⟨w n, hw_cc n⟩ := Subtype.ext rfl
    rw [htr_sub, contBoundaryTrace_sub, Pi.sub_apply, Pi.sub_apply, hw_z m, hw_z n,
      hw_z' m, hw_z' n]
    have hd : ‖w m - w n‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN m hm n hn
    have hgrad_le : ‖W1p.gradient (w m - w n)‖ ^ 2 ≤ ‖w m - w n‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖W1p.value (w m - w n)‖]
    have hsq : ‖w m - w n‖ ^ 2 < ε :=
      (by nlinarith [norm_nonneg (w m - w n)] : _ < (Real.sqrt ε) ^ 2).trans_eq
        (Real.sq_sqrt hε.le)
    linarith
  · have hgrad_0 : Tendsto (fun n ↦ ‖W1p.gradient (w n)‖ ^ 2) atTop (𝓝 0) := by
      have hg : Tendsto (fun n ↦ W1p.gradient (w n)) atTop (𝓝 0) := by
        have h0 := ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω)
          (p := 2)).continuous.tendsto 0).comp hw_tend
        rw [ContinuousLinearMap.map_zero] at h0
        exact h0.congr fun n ↦ TauCeti.W1p.gradientL_apply (w n)
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hg).pow 2
    have hlim : Tendsto (fun n ↦ ‖W1p.gradient (w n)‖ ^ 2 + 1 ^ 2 + (1 - 0) ^ 2)
        atTop (𝓝 2) := by
      have h := (hgrad_0.add (tendsto_const_nhds (x := (1 : ℝ) ^ 2))).add
        (tendsto_const_nhds (x := ((1 : ℝ) - 0) ^ 2))
      rwa [show (0 : ℝ) + 1 ^ 2 + (1 - 0) ^ 2 = 2 by norm_num] at h
    refine hlim.congr fun n ↦ ?_
    symm
    rw [antipodal_preForm_eq hΩ hzz' (hw_cc n), hw_z n, hw_z' n]

theorem not_isClosableForm_dirac_antipodal {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z z' : Boundary Ω} (hzz' : z ≠ z') (hz_pol : IsRelativelyPolarSet Ω {z.1}) :
    ¬ Analysis.IsClosableForm (preDomain Ω (Measure.dirac z) (antipodalJumpMeasure hzz'))
      (nonlocalRobinPreForm Ω (Measure.dirac z) (antipodalJumpMeasure hzz')) := by
  intro hclos
  obtain ⟨u, hu, hu_tend, _, _, hcauchy, hlim2⟩ :=
    exists_seq_not_closable_of_relPolar_singleton hΩ hzz' hz_pol
  let f : ℕ → preDomain Ω (Measure.dirac z) (antipodalJumpMeasure hzz') := fun n ↦
    ⟨W1p.value (u n), value_mem_preDomain
      (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z)
        (antipodalJumpMeasure hzz') (hu n))⟩
  have hf_l2 : Tendsto (fun n ↦ (f n : L2Omega Ω)) atTop (𝓝 0) := by
    have hv := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).continuous.tendsto 0).comp hu_tend
    rw [ContinuousLinearMap.map_zero] at hv
    exact hv.congr fun n ↦ TauCeti.W1p.valueL_apply (u n)
  have hlim0 := (Analysis.isClosableForm_iff _ _).mp hclos |>.2.2 f hcauchy hf_l2
  have h2eq0 : (2 : ℝ) = 0 := tendsto_nhds_unique hlim2 hlim0
  norm_num at h2eq0

theorem not_isClosableForm_dirac_zero {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z z' : Boundary Ω} (hzz' : z ≠ z') (hz_pol : IsRelativelyPolarSet Ω {z.1}) :
    ¬ Analysis.IsClosableForm (preDomain Ω (Measure.dirac z) 0)
      (nonlocalRobinPreForm Ω (Measure.dirac z) 0) := by
  intro hclos
  obtain ⟨u, hu, hu_tend, hu_z, _, _, _⟩ :=
    exists_seq_not_closable_of_relPolar_singleton hΩ hzz' hz_pol
  let f : ℕ → preDomain Ω (Measure.dirac z) 0 := fun n ↦
    ⟨W1p.value (u n), value_mem_preDomain
      (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z) 0 (hu n))⟩
  have hform_eq (v : W1p volume Ω 2) (hv : v ∈ Analysis.h1ContCompact Ω) :
      nonlocalRobinPreForm Ω (Measure.dirac z) 0
        ⟨W1p.value v, value_mem_preDomain
          (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z) 0 hv)⟩
        ⟨W1p.value v, value_mem_preDomain
          (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z) 0 hv)⟩ =
        ‖W1p.gradient v‖ ^ 2 + (contBoundaryTrace Ω ⟨v, hv⟩ z) ^ 2 := by
    have hpre := h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z) 0 hv
    rw [nonlocalRobinPreForm_apply_w1p _ _ hpre hpre hv hv, real_inner_self_eq_norm_sq,
      integral_zero_measure, add_zero, integral_dirac, ← sq]
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      nonlocalRobinPreForm Ω (Measure.dirac z) 0 (f m - f n) (f m - f n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_cc := (Analysis.h1ContCompact Ω).sub_mem (hu m) (hu n)
    have hsub_f : f m - f n = ⟨W1p.value (u m - u n), value_mem_preDomain
        (h1ContCompact_mem_preDomainW1p_of_finite hΩ (Measure.dirac z) 0 hdiff_cc)⟩ :=
      Subtype.ext (w1p_value_sub (u m) (u n)).symm
    rw [hsub_f, hform_eq (u m - u n) hdiff_cc]
    have htr : (⟨u m - u n, hdiff_cc⟩ : Analysis.h1ContCompact Ω) =
        ⟨u m, hu m⟩ - ⟨u n, hu n⟩ := Subtype.ext rfl
    rw [htr, contBoundaryTrace_sub, Pi.sub_apply, hu_z m, hu_z n, sub_self]
    have hd : ‖u m - u n‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN m hm n hn
    have hgrad_le : ‖W1p.gradient (u m - u n)‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖W1p.value (u m - u n)‖]
    have hsq : ‖u m - u n‖ ^ 2 < ε :=
      (by nlinarith [norm_nonneg (u m - u n)] : _ < (Real.sqrt ε) ^ 2).trans_eq
        (Real.sq_sqrt hε.le)
    linarith
  have hf_l2 : Tendsto (fun n ↦ (f n : L2Omega Ω)) atTop (𝓝 0) := by
    have hv := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).continuous.tendsto 0).comp hu_tend
    rw [ContinuousLinearMap.map_zero] at hv
    exact hv.congr fun n ↦ TauCeti.W1p.valueL_apply (u n)
  have hlim0 := (Analysis.isClosableForm_iff _ _).mp hclos |>.2.2 f hcauchy hf_l2
  have hge1 (n : ℕ) : 1 ≤ nonlocalRobinPreForm Ω (Measure.dirac z) 0 (f n) (f n) := by
    dsimp only [f]; rw [hform_eq (u n) (hu n), hu_z n]
    linarith [sq_nonneg ‖W1p.gradient (u n)‖]
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall hge1)
  norm_num at h1le0

end GeneralAntipodalExample

/-- Boundary measure $\kappa = \delta_z$ of Example 3.1 (`main.tex:256`). -/
abbrev example3_1Kappa : Measure (Boundary unitDiskFin2) := Measure.dirac eastPoleFin2

theorem example3_1Kappa_eq : example3_1Kappa = Measure.dirac eastPoleFin2 := by rfl

/-- Off-diagonal jump measure $\theta = \frac{1}{2}(\delta_{(z, z')} + \delta_{(z', z)})$ of
Example 3.1 (`main.tex:256`). -/
abbrev example3_1Theta : Measure (OffDiagBoundary unitDiskFin2) :=
  antipodalJumpMeasure eastPoleFin2_ne_westPoleFin2

theorem example3_1Theta_eq :
    example3_1Theta = ((2 : ℝ≥0∞)⁻¹) •
      (Measure.dirac ⟨(eastPoleFin2, westPoleFin2), eastPoleFin2_ne_westPoleFin2⟩ +
        Measure.dirac ⟨(westPoleFin2, eastPoleFin2), eastPoleFin2_ne_westPoleFin2.symm⟩) :=
  by rfl

theorem isSymmetricJumpMeasure_example3_1Theta : IsSymmetricJumpMeasure example3_1Theta :=
  isSymmetricJumpMeasure_antipodalJumpMeasure eastPoleFin2_ne_westPoleFin2

theorem integral_example3_1Theta (g : OffDiagBoundary unitDiskFin2 → ℝ) :
    ∫ q, g q ∂example3_1Theta =
      2⁻¹ * (g ⟨(eastPoleFin2, westPoleFin2), eastPoleFin2_ne_westPoleFin2⟩ +
        g ⟨(westPoleFin2, eastPoleFin2), eastPoleFin2_ne_westPoleFin2.symm⟩) :=
  integral_antipodalJumpMeasure eastPoleFin2_ne_westPoleFin2 g

/-- Example 3.1 (`main.tex:258`): quadratic form formula
$\mathcal{E}_{\kappa,\theta}(u, u) = \|\nabla u\|_{L^2}^2 + u(z)^2 + (u(z) - u(z'))^2$ on
`preDomain`. -/
theorem example_3_1_preForm_eq {u : W1p volume unitDiskFin2 2}
    (hu : u ∈ Analysis.h1ContCompact unitDiskFin2) :
    let hpre := h1ContCompact_mem_preDomainW1p_of_finite isBounded_unitDiskFin2
      example3_1Kappa example3_1Theta hu
    nonlocalRobinPreForm unitDiskFin2 example3_1Kappa example3_1Theta
      ⟨W1p.value u, value_mem_preDomain hpre⟩ ⟨W1p.value u, value_mem_preDomain hpre⟩ =
      ‖W1p.gradient u‖ ^ 2 + (contBoundaryTrace unitDiskFin2 ⟨u, hu⟩ eastPoleFin2) ^ 2 +
        (contBoundaryTrace unitDiskFin2 ⟨u, hu⟩ eastPoleFin2 -
          contBoundaryTrace unitDiskFin2 ⟨u, hu⟩ westPoleFin2) ^ 2 :=
  antipodal_preForm_eq isBounded_unitDiskFin2 eastPoleFin2_ne_westPoleFin2 hu

/-- Example 3.1 (`main.tex:260`): explicit sequence $(u_n) \subseteq E$ on $\Omega = B(0, 1)
\subset \mathbb{R}^2$ such that $u_n \to 0$ in $H^1(\Omega)$ (hence in $L^2(\Omega)$),
$u_n(z) = 1$, $u_n(z') = 0$, $\mathcal{E}_{\kappa,\theta}(u_n - u_m) \to 0$, and
$\mathcal{E}_{\kappa,\theta}(u_n, u_n) \to 2$. -/
theorem example_3_1_seq_not_closable :
    ∃ (u : ℕ → W1p volume unitDiskFin2 2)
      (hu : ∀ n, u n ∈ Analysis.h1ContCompact unitDiskFin2),
      Tendsto u atTop (𝓝 0) ∧
      (∀ n, contBoundaryTrace unitDiskFin2 ⟨u n, hu n⟩ eastPoleFin2 = 1) ∧
      (∀ n, contBoundaryTrace unitDiskFin2 ⟨u n, hu n⟩ westPoleFin2 = 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        let f := fun k ↦ (⟨W1p.value (u k), value_mem_preDomain
          (h1ContCompact_mem_preDomainW1p_of_finite isBounded_unitDiskFin2
            example3_1Kappa example3_1Theta (hu k))⟩ :
          preDomain unitDiskFin2 example3_1Kappa example3_1Theta)
        nonlocalRobinPreForm unitDiskFin2 example3_1Kappa example3_1Theta
          (f m - f n) (f m - f n) < ε) ∧
      Tendsto (fun n ↦
        let f_n : preDomain unitDiskFin2 example3_1Kappa example3_1Theta :=
          ⟨W1p.value (u n), value_mem_preDomain
            (h1ContCompact_mem_preDomainW1p_of_finite isBounded_unitDiskFin2
              example3_1Kappa example3_1Theta (hu n))⟩
        nonlocalRobinPreForm unitDiskFin2 example3_1Kappa example3_1Theta f_n f_n)
        atTop (𝓝 2) :=
  exists_seq_not_closable_of_relPolar_singleton isBounded_unitDiskFin2 eastPoleFin2_ne_westPoleFin2
    (isRelPolar_singleton_fin2 unitDiskFin2 eastPoleFin2.1)

/-- Example 3.1 (`main.tex:256–261`): the nonlocal Robin pre-form on $B(0, 1) \subset \mathbb{R}^2$
with $\kappa = \delta_z$ and $\theta = \frac{1}{2}(\delta_{(z, z')} + \delta_{(z', z)})$ is not
closable. -/
theorem example_3_1_not_closable :
    ¬ Analysis.IsClosableForm (preDomain unitDiskFin2 example3_1Kappa example3_1Theta)
      (nonlocalRobinPreForm unitDiskFin2 example3_1Kappa example3_1Theta) :=
  not_isClosableForm_dirac_antipodal isBounded_unitDiskFin2 eastPoleFin2_ne_westPoleFin2
    (isRelPolar_singleton_fin2 unitDiskFin2 eastPoleFin2.1)

/-- Example 3.2(a) (`main.tex:263–264`): when $\theta = 0$, the local Robin pre-form
$\mathcal{E}_{\kappa, 0}$ is not closable in general (witnessed by $\kappa = \delta_z$ on
$B(0, 1) \subset \mathbb{R}^2$). -/
theorem example_3_2_not_closable_dirac :
    ¬ Analysis.IsClosableForm (preDomain unitDiskFin2 example3_1Kappa 0)
      (nonlocalRobinPreForm unitDiskFin2 example3_1Kappa 0) :=
  not_isClosableForm_dirac_zero isBounded_unitDiskFin2 eastPoleFin2_ne_westPoleFin2
    (isRelPolar_singleton_fin2 unitDiskFin2 eastPoleFin2.1)

/-- General closability sufficiency: whenever $(\kappa, \theta)$ is globally admissible and $\theta$
is symmetric, $(\mathcal{E}_{\kappa,\theta}, E)$ is closable (since `nonlocalRobinClosedForm` is a
closed extension!). -/
theorem isClosableForm_of_isAdmissiblePair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ) := by
  rw [Analysis.isClosableForm_iff]
  refine ⟨nonlocalRobinPreForm_symm κ θ, nonlocalRobinPreForm_nonneg κ θ, fun f hcauchy hf0 ↦ ?_⟩
  let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
  let g : ℕ → a.domain :=
    fun n ↦ ⟨f n, preDomain_le_nonlocalRobinClosedForm_domain hsym hadm (f n).2⟩
  have hclos := (Analysis.isClosableForm_iff a.domain a.form).mp a.isClosableForm
  refine (hclos.2.2 g (fun ε hε ↦ ?_) hf0).congr fun n ↦ ?_
  · obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    let d : preDomain Ω κ θ := f m - f n
    have hsub : g m - g n = ⟨(d : L2Omega Ω),
        preDomain_le_nonlocalRobinClosedForm_domain hsym hadm d.2⟩ := Subtype.ext rfl
    dsimp only [a]
    rw [hsub, nonlocalRobinClosedForm_extends_preForm hsym hadm d d]
    exact hN m hm n hn
  · exact nonlocalRobinClosedForm_extends_preForm hsym hadm (f n) (f n)

/-- Example 3.2(b) (`main.tex:264–265`): if $\kappa$ is admissible, $\mathcal{E}_{\kappa, 0}$ is
closable. -/
theorem example_3_2_closable_of_admissible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {κ : Measure (Boundary Ω)} (hadm : IsAdmissibleMeasure κ) :
    Analysis.IsClosableForm (preDomain Ω κ 0) (nonlocalRobinPreForm Ω κ 0) :=
  isClosableForm_of_isAdmissiblePair (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero_right hadm)

/-- Fractional jump measure $\theta(dx, dy) = \|x - y\|^{-(N + 2s)} \kappa(dx)\kappa(dy)$ on
$(\partial\Omega \times \partial\Omega) \setminus d$ for a $\sigma$-finite Borel measure $\kappa$
(`main.tex:268`). -/
def fractionalJumpMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (Ω : Opens E)
    (κ : Measure (Boundary Ω)) (s : ℝ) : Measure (OffDiagBoundary Ω) :=
  (Measure.comap (Subtype.val : OffDiagBoundary Ω → Boundary Ω × Boundary Ω) (κ.prod κ)).withDensity
    fun q ↦ ENNReal.ofReal (‖q.1.1.1 - q.1.2.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))

theorem isSymmetricJumpMeasure_fractionalJumpMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (κ : Measure (Boundary Ω)) [SFinite κ] (s : ℝ) :
    IsSymmetricJumpMeasure (fractionalJumpMeasure Ω κ s) := by
  let emb : MeasurableEmbedding (Subtype.val : OffDiagBoundary Ω → Boundary Ω × Boundary Ω) :=
    MeasurableEmbedding.subtype_coe (isOpen_offDiagSet Ω).measurableSet
  let w : OffDiagBoundary Ω → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (‖q.1.1.1 - q.1.2.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
  have hw_meas : Measurable w := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ _)
    exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).norm).measurable
  have hw_sym (q : OffDiagBoundary Ω) : w (offDiagSwap q) = w q := by
    dsimp only [w]
    rw [offDiagSwap_fst, offDiagSwap_snd, norm_sub_rev]
  rw [isSymmetricJumpMeasure_iff]
  ext S hS
  rw [Measure.map_apply measurable_offDiagSwap hS, fractionalJumpMeasure,
    withDensity_apply _ (measurable_offDiagSwap hS), withDensity_apply _ hS]
  have hcomap_inv : Measure.map offDiagSwap
      (Measure.comap Subtype.val (κ.prod κ)) = Measure.comap Subtype.val (κ.prod κ) := by
    ext T hT
    rw [Measure.map_apply measurable_offDiagSwap hT,
      Measure.comap_apply _ emb.injective (fun _ h ↦ emb.measurableSet_image' h) _
        (measurable_offDiagSwap hT),
      Measure.comap_apply _ emb.injective (fun _ h ↦ emb.measurableSet_image' h) _ hT]
    have himg : Subtype.val '' (offDiagSwap ⁻¹' T) = Prod.swap ⁻¹' (Subtype.val '' T) := by
      ext p; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨offDiagSwap q, hq, Prod.ext (offDiagSwap_fst q) (offDiagSwap_snd q)⟩
      · rintro ⟨q, hq, heq⟩
        have hneq : p.1 ≠ p.2 := by
          intro hp
          have : (Prod.swap p).1 = (Prod.swap p).2 := by simp [hp]
          rw [← heq] at this
          exact q.2 this
        refine ⟨⟨p, hneq⟩, ?_, rfl⟩
        have hsq : offDiagSwap ⟨p, hneq⟩ = q := by
          apply Subtype.ext
          rw [heq]
          exact Prod.ext (offDiagSwap_fst ⟨p, hneq⟩) (offDiagSwap_snd ⟨p, hneq⟩)
        rwa [hsq]
    rw [himg, ← Measure.map_apply measurable_swap (emb.measurableSet_image' hT),
      Measure.prod_swap]
  calc ∫⁻ q in offDiagSwap ⁻¹' S, w q ∂Measure.comap Subtype.val (κ.prod κ)
      = ∫⁻ q in offDiagSwap ⁻¹' S, w (offDiagSwap q) ∂Measure.comap Subtype.val (κ.prod κ) :=
          setLIntegral_congr_fun (measurable_offDiagSwap hS) (fun q _ ↦ (hw_sym q).symm)
    _ = ∫⁻ q in S, w q ∂Measure.map offDiagSwap (Measure.comap Subtype.val (κ.prod κ)) :=
          (setLIntegral_map hS hw_meas measurable_offDiagSwap).symm
    _ = ∫⁻ q in S, w q ∂Measure.comap Subtype.val (κ.prod κ) := by rw [hcomap_inv]

/-- Example 3.3 admissibility (`main.tex:267–269`): whenever $\kappa$ is admissible, the pair
$(\kappa, \theta_s)$ with fractional kernel $\theta_s(dx, dy) = \|x - y\|^{-(N+2s)}
\kappa(dx)\kappa(dy)$ is globally admissible. -/
theorem isAdmissiblePair_fractionalJumpMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {κ : Measure (Boundary Ω)} [SFinite κ] (s : ℝ)
    (hadm : IsAdmissibleMeasure κ) :
    IsAdmissiblePair κ (fractionalJumpMeasure Ω κ s) := by
  rw [isAdmissiblePair_iff, isAdmissibleMeasure_iff]
  intro A hA hpol
  have hkA : κ A = 0 := isAdmissibleMeasure_iff.mp hadm A hA hpol
  rw [FunLike.coe_add, Pi.add_apply, hkA, zero_add]
  have hA' : MeasurableSet {q : OffDiagBoundary Ω | q.1.1 ∈ A} :=
    (measurable_fst.comp measurable_subtype_coe) hA
  rw [hatTheta_apply _ hA, fractionalJumpMeasure, withDensity_apply _ hA']
  let emb : MeasurableEmbedding (Subtype.val : OffDiagBoundary Ω → Boundary Ω × Boundary Ω) :=
    MeasurableEmbedding.subtype_coe (isOpen_offDiagSet Ω).measurableSet
  have hnull : Measure.comap Subtype.val (κ.prod κ) {q : OffDiagBoundary Ω | q.1.1 ∈ A} = 0 := by
    rw [Measure.comap_apply _ emb.injective (fun _ h ↦ emb.measurableSet_image' h) _ hA']
    refine measure_mono_null (t := A ×ˢ univ) ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨hq, mem_univ _⟩
    · rw [Measure.prod_prod, hkA, zero_mul]
  exact setLIntegral_measure_zero _ _ hnull

/-- Example 3.3 sufficiency (`main.tex:267–269`): if $\kappa$ is admissible, the fractional
nonlocal Robin pre-form $\mathcal{E}_{\kappa, \theta_s}$ is closable. -/
theorem example_3_3_closable_of_admissible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {κ : Measure (Boundary Ω)} [SFinite κ] (s : ℝ)
    (hadm : IsAdmissibleMeasure κ) :
    Analysis.IsClosableForm (preDomain Ω κ (fractionalJumpMeasure Ω κ s))
      (nonlocalRobinPreForm Ω κ (fractionalJumpMeasure Ω κ s)) :=
  isClosableForm_of_isAdmissiblePair (isSymmetricJumpMeasure_fractionalJumpMeasure Ω κ s)
    (isAdmissiblePair_fractionalJumpMeasure s hadm)

end Examples3_1_to_3_3

/-! ### Proposition 3.4: Case-1 $\hat{\theta}$ Counterexample and Sharp $\kappa = \infty$ Theorem
(`main.tex:282–302`) -/

section Proposition3_4

/-- Rational Cayley planar rotation on $\mathbb{R}^2$ with parameter $t = \alpha / 2$. -/
def rotE2 (α : ℝ) (x : E2) : E2 :=
  let t : ℝ := α / 2
  WithLp.toLp 2
    ![((1 - t ^ 2) / (1 + t ^ 2)) * x 0 - (2 * t / (1 + t ^ 2)) * x 1,
      (2 * t / (1 + t ^ 2)) * x 0 + ((1 - t ^ 2) / (1 + t ^ 2)) * x 1]

private lemma norm_rotE2 (α : ℝ) (x : E2) : ‖rotE2 α x‖ = ‖x‖ := by
  have hpos : 0 < 1 + (α / 2) ^ 2 := by positivity
  have hsq : ‖rotE2 α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotE2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    field_simp [hpos.ne']
    ring
  nlinarith [norm_nonneg (rotE2 α x), norm_nonneg x]

private lemma norm_rotE2_sub_eq (α : ℝ) (x : E2) :
    ‖rotE2 α x - x‖ ^ 2 = (α ^ 2 / (1 + (α / 2) ^ 2)) * ‖x‖ ^ 2 := by
  have hpos : 0 < 1 + (α / 2) ^ 2 := by positivity
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rotE2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  field_simp [hpos.ne']
  ring

private lemma norm_eq_one_of_mem_boundary_unitDisk (z : Boundary unitDiskFin2) : ‖z.1‖ = 1 := by
  let v : E2 := z.1
  have hfr : v ∈ frontier (unitDiskFin2 : Set E2) := z.2
  rw [unitDiskFin2.isOpen.frontier_eq] at hfr
  have hle : ‖v‖ ≤ 1 := by
    simpa [coe_unitDiskFin2, closure_ball (0 : E2) one_ne_zero] using hfr.1
  exact le_antisymm hle (not_lt.mp (by simpa [coe_unitDiskFin2] using hfr.2))

/-- Rational Cayley planar rotation restricted to $\partial B(0, 1) \subset \mathbb{R}^2$. -/
def rotBoundary (α : ℝ) (z : Boundary unitDiskFin2) : Boundary unitDiskFin2 :=
  ⟨rotE2 α z.1, mem_frontier_unitDisk_of_norm_one
    ((norm_rotE2 α z.1).trans (norm_eq_one_of_mem_boundary_unitDisk z))⟩

theorem rotBoundary_dist_pos_and_le_of_pos {α : ℝ} (hα_pos : 0 < α) (_hα_lt1 : α < 1)
    (z : Boundary unitDiskFin2) :
    rotBoundary α z ≠ z ∧ dist (rotBoundary α z) z ≤ α := by
  have hz_norm : ‖z.1‖ = 1 := norm_eq_one_of_mem_boundary_unitDisk z
  have hden_pos : 0 < 1 + (α / 2) ^ 2 := by positivity
  have hdist_sq : dist (rotBoundary α z) z ^ 2 = α ^ 2 / (1 + (α / 2) ^ 2) := by
    change ‖rotE2 α z.1 - z.1‖ ^ 2 = _
    rw [norm_rotE2_sub_eq, hz_norm, one_pow, mul_one]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [heq, dist_self, zero_pow two_ne_zero] at hdist_sq
    have hpos_rhs : 0 < α ^ 2 / (1 + (α / 2) ^ 2) := div_pos (sq_pos_of_pos hα_pos) hden_pos
    linarith
  · have hle_sq : dist (rotBoundary α z) z ^ 2 ≤ α ^ 2 := by
      rw [hdist_sq]
      exact div_le_self (sq_nonneg α) (by linarith [sq_nonneg (α / 2)])
    nlinarith [dist_nonneg (x := rotBoundary α z) (y := z)]

private lemma rotBoundary_dist_pos_and_le {k m : ℕ} (z : Boundary unitDiskFin2) :
    let α : ℝ := 1 / ((k : ℝ) + (m : ℝ) + 2)
    rotBoundary α z ≠ z ∧ dist (rotBoundary α z) z ≤ α :=
  rotBoundary_dist_pos_and_le_of_pos (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith) z

/-- **Case-1 Counterexample to the literal $\hat{\theta}$ disjunct of Proposition 3.4**
(`main.tex:282–288`): on the planar unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$, there exists
a symmetric Radon (`IsLocallyFiniteMeasure`) jump measure $\theta$ on
$(\partial\Omega \times \partial\Omega) \setminus d$ such that $\hat{\theta}$ is locally infinite
everywhere on $\partial\Omega$, yet with $\kappa = 0$ the constant function $\mathbf{1}_\Omega$
lies in $E \setminus H^1_0(\Omega)$, so the closure of $(\mathcal{E}_{0,\theta}, E)$ cannot have
domain $H^1_0(\Omega)$. -/
theorem proposition_3_4_hatTheta_counterexample :
    ∃ θ : Measure (OffDiagBoundary unitDiskFin2),
      IsLocallyFiniteMeasure θ ∧
      IsSymmetricJumpMeasure θ ∧
      IsLocallyInfiniteEverywhere (hatTheta θ) ∧
      ¬ (preDomain unitDiskFin2 0 θ ≤ h10Submodule unitDiskFin2) ∧
      ¬ ∃ hclos : Analysis.IsClosableForm (preDomain unitDiskFin2 0 θ)
          (nonlocalRobinPreForm unitDiskFin2 0 θ),
          Analysis.closureForm (dense_preDomain unitDiskFin2 0 θ) hclos =
            dirichletLaplacianForm unitDiskFin2 := by
  have : Nonempty (Boundary unitDiskFin2) := ⟨eastPoleFin2⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Boundary unitDiskFin2)
  let q : ℕ × ℕ → OffDiagBoundary unitDiskFin2 := fun p ↦
    ⟨(rotBoundary (1 / ((p.1 : ℝ) + (p.2 : ℝ) + 2)) (d p.1), d p.1),
      (rotBoundary_dist_pos_and_le (k := p.1) (m := p.2) (d p.1)).1⟩
  let q' : ℕ × ℕ → OffDiagBoundary unitDiskFin2 := fun p ↦ offDiagSwap (q p)
  let term : ℕ × ℕ → Measure (OffDiagBoundary unitDiskFin2) :=
    fun p ↦ Measure.dirac (q' p) + Measure.dirac (offDiagSwap (q' p))
  let θ : Measure (OffDiagBoundary unitDiskFin2) := Measure.sum term
  have hloc : IsLocallyFiniteMeasure θ := by
    refine ⟨fun q₀ ↦ ?_⟩
    let δ : ℝ := dist q₀.1.1 q₀.1.2 / 3
    have hδ : 0 < δ := div_pos (dist_pos.mpr q₀.2) (by norm_num)
    let U : Set (OffDiagBoundary unitDiskFin2) :=
      {w | dist w.1.1 q₀.1.1 < δ ∧ dist w.1.2 q₀.1.2 < δ}
    have hU_open : IsOpen U :=
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).dist continuous_const)
        continuous_const).inter
        (isOpen_lt ((continuous_snd.comp continuous_subtype_val).dist continuous_const)
          continuous_const)
    have hq₀U : q₀ ∈ U := by simp [U, hδ]
    refine ⟨U, hU_open.mem_nhds hq₀U, ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
    have hzero_off (p : ℕ × ℕ) (hp : p ∉ S) : term p U = 0 := by
      have hsum_ge : (M : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
        rcases hp with h1 | h2
        · have : (M : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
          linarith [Nat.cast_nonneg (α := ℝ) p.2]
        · have : (M : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
          linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have hdist_qp : dist (q' p).1.1 (q' p).1.2 < δ := by
        have hle := (rotBoundary_dist_pos_and_le (k := p.1) (m := p.2) (d p.1)).2
        have hd_eq : dist (q' p).1.1 (q' p).1.2 =
            dist (rotBoundary (1 / ((p.1 : ℝ) + (p.2 : ℝ) + 2)) (d p.1)) (d p.1) := by
          dsimp only [q', q]
          rw [offDiagSwap_fst, offDiagSwap_snd, dist_comm]
        rw [hd_eq]
        refine hle.trans_lt ?_
        rw [div_lt_iff₀ (by positivity)]
        have hM' : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
        nlinarith
      have hnot1 : q' p ∉ U := fun ⟨h1, h2⟩ ↦ by
        have htri : dist q₀.1.1 q₀.1.2 ≤
            dist q₀.1.1 (q' p).1.1 + dist (q' p).1.1 (q' p).1.2 + dist (q' p).1.2 q₀.1.2 :=
          dist_triangle4 _ _ _ _
        rw [dist_comm q₀.1.1 (q' p).1.1] at htri
        dsimp [δ] at h1 h2 hdist_qp
        linarith
      have hnot2 : offDiagSwap (q' p) ∉ U := fun ⟨h1, h2⟩ ↦ by
        rw [offDiagSwap_fst] at h1
        rw [offDiagSwap_snd] at h2
        have htri : dist q₀.1.1 q₀.1.2 ≤
            dist q₀.1.1 (q' p).1.2 + dist (q' p).1.2 (q' p).1.1 + dist (q' p).1.1 q₀.1.2 :=
          dist_triangle4 _ _ _ _
        rw [dist_comm q₀.1.1 (q' p).1.2, dist_comm (q' p).1.2 (q' p).1.1] at htri
        dsimp [δ] at h1 h2 hdist_qp
        linarith
      dsimp only [term]
      simp [Measure.dirac_apply' _ hU_open.measurableSet, hnot1, hnot2]
    rw [Measure.sum_apply _ hU_open.measurableSet, tsum_eq_sum hzero_off]
    refine ENNReal.sum_lt_top.mpr fun p _ ↦ ?_
    dsimp only [term]
    rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hU_open.measurableSet,
      Measure.dirac_apply' _ hU_open.measurableSet]
    exact ENNReal.add_lt_top.mpr
      ⟨(Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _).trans_lt ENNReal.one_lt_top,
       (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _).trans_lt ENNReal.one_lt_top⟩
  have hsym : IsSymmetricJumpMeasure θ := by
    rw [isSymmetricJumpMeasure_iff]
    dsimp only [θ]
    ext A hA
    rw [Measure.map_apply measurable_offDiagSwap hA,
      Measure.sum_apply _ (measurable_offDiagSwap hA), Measure.sum_apply _ hA]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term]
    rw [FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      dirac_preimage_offDiagSwap _ hA, dirac_preimage_offDiagSwap _ hA,
      offDiagSwap_involutive, add_comm]
  have hinf : IsLocallyInfiniteEverywhere (hatTheta θ) := by
    rw [isLocallyInfiniteEverywhere_iff]
    intro z r hr
    obtain ⟨k, hk⟩ := hd.exists_dist_lt z hr
    have hk_ball : d k ∈ Metric.ball z r := by rwa [Metric.mem_ball, dist_comm]
    have hmeas_b : MeasurableSet {w : OffDiagBoundary unitDiskFin2 |
        w.1.1 ∈ Metric.ball z r} :=
      (measurable_fst.comp measurable_subtype_coe) isOpen_ball.measurableSet
    rw [hatTheta_apply θ isOpen_ball.measurableSet, Measure.sum_apply _ hmeas_b]
    have hge (m : ℕ) : (1 : ℝ≥0∞) ≤ term (k, m) {w | w.1.1 ∈ Metric.ball z r} := by
      dsimp only [term]
      rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hmeas_b]
      have hmem : q' (k, m) ∈ {w : OffDiagBoundary unitDiskFin2 | w.1.1 ∈ Metric.ball z r} := by
        change (q' (k, m)).1.1 ∈ Metric.ball z r
        dsimp only [q', q]; rw [offDiagSwap_fst]; exact hk_ball
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact le_self_add
    rw [tsum_prod']
    refine eq_top_iff.mpr (le_trans ?_ (le_tsum _ k))
    refine le_trans ?_ (tsum_le_tsum hge)
    simp
  have hnot_le : ¬ (preDomain unitDiskFin2 0 θ ≤ h10Submodule unitDiskFin2) := by
    intro hle
    have : IsFiniteMeasure (volume.restrict (unitDiskFin2 : Set E2)) :=
      isFiniteMeasure_restrict.mpr isBounded_unitDiskFin2.measure_lt_top.ne
    let c1 : W1p volume unitDiskFin2 2 := TauCeti.W1p.const 1
    have hc1_cc : c1 ∈ Analysis.h1ContCompact unitDiskFin2 :=
      Analysis.const_mem_h1ContCompact isBounded_unitDiskFin2 1
    have hjump0 : contJump unitDiskFin2 ⟨c1, hc1_cc⟩ = 0 := by
      ext w
      simp only [contJump_apply, contBoundaryTrace_apply, c1, Pi.zero_apply]
      rw [Analysis.contCompactRep_const isBounded_unitDiskFin2,
        Analysis.contCompactRep_const isBounded_unitDiskFin2, sub_self]
    have hc1_pre : c1 ∈ preDomainW1p unitDiskFin2 0 θ :=
      mem_preDomainW1p_iff.mpr ⟨hc1_cc, MemLp.zero.ae_eq (by simp [EventuallyEq]),
        hjump0 ▸ MemLp.zero⟩
    obtain ⟨u₀, hu₀, heq⟩ := mem_h10Submodule_iff.mp (hle (value_mem_preDomain hc1_pre))
    have hc1_eq : c1 = u₀ := (TauCeti.W1p.ext_value heq).symm
    have hc1_mem : c1 ∈ TauCeti.w1p0Submodule volume unitDiskFin2 2 := hc1_eq.symm ▸ hu₀
    exact Analysis.ball_fin_two_const_one_not_mem_w1p0Submodule hc1_mem
  refine ⟨θ, hloc, hsym, hinf, hnot_le, ?_⟩
  rintro ⟨hclos, heq_cl⟩
  apply hnot_le
  have hsub := Analysis.le_closureForm_domain (dense_preDomain unitDiskFin2 0 θ) hclos
  rwa [heq_cl, dirichletLaplacianForm_domain] at hsub

/-- Non-vacuity witness for the hypotheses of Proposition 3.4's $\hat{\theta}$ counterexample. -/
theorem proposition_3_4_hatTheta_counterexample_nonvacuous :
    ∃ θ : Measure (OffDiagBoundary unitDiskFin2),
      IsLocallyFiniteMeasure θ ∧ IsSymmetricJumpMeasure θ ∧
        IsLocallyInfiniteEverywhere (hatTheta θ) := by
  obtain ⟨θ, h1, h2, h3, _, _⟩ := proposition_3_4_hatTheta_counterexample
  exact ⟨θ, h1, h2, h3⟩

section SharpKappaInfinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem contBoundaryTrace_eq_zero_of_locallyInfinite_kappa {Ω : Opens E}
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hκ : IsLocallyInfiniteEverywhere κ) {u : W1p volume Ω 2}
    (hu : u ∈ preDomainW1p Ω κ θ) (hcc : u ∈ Analysis.h1ContCompact Ω) :
    contBoundaryTrace Ω ⟨u, hcc⟩ = 0 := by
  obtain ⟨hcc', hku, _⟩ := mem_preDomainW1p_iff.mp hu
  have hku' : MemLp (contBoundaryTrace Ω ⟨u, hcc⟩) 2 κ := hku
  ext z
  by_contra hne
  let g := contBoundaryTrace Ω ⟨u, hcc⟩
  let c : ℝ := |g z| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hne)
  have hcont : Continuous g := continuous_contBoundaryTrace Ω ⟨u, hcc⟩
  have hop : IsOpen {w : Boundary Ω | c < |g w|} := isOpen_lt continuous_const hcont.abs
  have hz_mem : z ∈ {w : Boundary Ω | c < |g w|} := by
    change |g z| / 2 < |g z|; linarith [abs_pos.mpr hne]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hz_mem)
  have hfin_int : ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ < ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hcont.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hku'.integrable_sq |>.lt_top
  have hmul : ENNReal.ofReal (c ^ 2) * κ (Metric.ball z r) ≤
      ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ := by
    calc ENNReal.ofReal (c ^ 2) * κ (Metric.ball z r)
        = ∫⁻ _ in Metric.ball z r, ENNReal.ofReal (c ^ 2) ∂κ := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ w in Metric.ball z r, ENNReal.ofReal ((g w) ^ 2) ∂κ :=
          setLIntegral_mono (hcont.measurable.pow_const 2).ennreal_ofReal fun w hw ↦ by
            have hcw : c ≤ |g w| := (hball hw).le
            rw [← sq_abs (g w)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le hcw 2)
      _ ≤ ∫⁻ w in univ, ENNReal.ofReal ((g w) ^ 2) ∂κ := lintegral_mono_set (subset_univ _)
      _ = ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ := by rw [Measure.restrict_univ]
  have hlt_top : κ (Metric.ball z r) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hmul.trans_lt hfin_int).ne
      (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hc))
  exact hlt_top.ne (isLocallyInfiniteEverywhere_iff.mp hκ z hr)

theorem preDomainW1p_le_w1p0_of_locallyInfinite_kappa {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hκ : IsLocallyInfiniteEverywhere κ) :
    preDomainW1p Ω κ θ ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule := by
  intro u hu
  obtain ⟨hcc, _, _⟩ := mem_preDomainW1p_iff.mp hu
  have hb0 := contBoundaryTrace_eq_zero_of_locallyInfinite_kappa hκ hu hcc
  change u ∈ TauCeti.w1p0Submodule volume Ω 2
  rw [mem_h10_iff_rqc_zero_on_boundary hΩ]
  refine ⟨Analysis.h1ContCompact_le_h1Tilde Ω hcc, ?_⟩
  rw [holdsRelQuasiEverywhere_iff, ← Analysis.relQuasiEverywhere_def]
  refine Analysis.relQuasiEverywhere_mono (fun x _ heq hxfr ↦ ?_)
    (rqcBoundaryTrace_eq_cont_rqe ⟨u, hcc⟩)
  rw [heq hxfr, hb0, Pi.zero_apply]

theorem preDomain_le_dirichletDomain_of_locallyInfinite_kappa {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hκ : IsLocallyInfiniteEverywhere κ) :
    preDomain Ω κ θ ≤ (dirichletLaplacianForm Ω).domain := by
  rw [dirichletLaplacianForm_domain]
  intro f hf
  obtain ⟨u, hu, rfl⟩ := mem_preDomain_iff.mp hf
  exact value_mem_h10Submodule (preDomainW1p_le_w1p0_of_locallyInfinite_kappa hΩ hκ hu)

theorem dirichletForm_extends_preForm_of_locallyInfinite_kappa {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hκ : IsLocallyInfiniteEverywhere κ) (f g : preDomain Ω κ θ) :
    (dirichletLaplacianForm Ω).form
      ⟨f, preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ f.2⟩
      ⟨g, preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ g.2⟩ =
      nonlocalRobinPreForm Ω κ θ f g := by
  obtain ⟨u, hu, huf⟩ := mem_preDomain_iff.mp f.2
  obtain ⟨v, hv, hvg⟩ := mem_preDomain_iff.mp g.2
  obtain ⟨hcc_u, _, _⟩ := mem_preDomainW1p_iff.mp hu
  obtain ⟨hcc_v, _, _⟩ := mem_preDomainW1p_iff.mp hv
  have hf_eq : f = ⟨W1p.value u, value_mem_preDomain hu⟩ := SetLike.coe_eq_coe.mp huf.symm
  have hg_eq : g = ⟨W1p.value v, value_mem_preDomain hv⟩ := SetLike.coe_eq_coe.mp hvg.symm
  subst hf_eq hg_eq
  have hu0 : u ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    preDomainW1p_le_w1p0_of_locallyInfinite_kappa hΩ hκ hu
  have hv0 : v ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    preDomainW1p_le_w1p0_of_locallyInfinite_kappa hΩ hκ hv
  have hbu := contBoundaryTrace_eq_zero_of_locallyInfinite_kappa hκ hu hcc_u
  have hbv := contBoundaryTrace_eq_zero_of_locallyInfinite_kappa hκ hv hcc_v
  have hju : contJump Ω ⟨u, hcc_u⟩ = 0 := by ext q; rw [contJump_apply, hbu]; simp
  have hjv : contJump Ω ⟨v, hcc_v⟩ = 0 := by ext q; rw [contJump_apply, hbv]; simp
  have hmu : (⟨W1p.value u, preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ
      (value_mem_preDomain hu)⟩ : (dirichletLaplacianForm Ω).domain) =
      ⟨W1p.value u, (dirichletLaplacianForm_domain Ω).symm ▸ value_mem_h10Submodule hu0⟩ :=
    Subtype.ext rfl
  have hmv : (⟨W1p.value v, preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ
      (value_mem_preDomain hv)⟩ : (dirichletLaplacianForm Ω).domain) =
      ⟨W1p.value v, (dirichletLaplacianForm_domain Ω).symm ▸ value_mem_h10Submodule hv0⟩ :=
    Subtype.ext rfl
  rw [hmu, hmv]
  have hlhs := dirichletLaplacianForm_apply_w1p hu0 hv0
    (hmem_u := (dirichletLaplacianForm_domain Ω).symm ▸ value_mem_h10Submodule hu0)
    (hmem_v := (dirichletLaplacianForm_domain Ω).symm ▸ value_mem_h10Submodule hv0)
  have hrhs := nonlocalRobinPreForm_apply_w1p κ θ hu hv hcc_u hcc_v
  rw [hbu, hbv, hju, hjv] at hrhs
  simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero] at hrhs
  exact hlhs.trans hrhs.symm

/-- Proposition 3.4 closability (`main.tex:282–288`, sharp $\kappa$-locally-infinite form): on a
bounded open set $\Omega$, if $\kappa$ is locally infinite everywhere on $\partial\Omega$, then
$(\mathcal{E}_{\kappa,\theta}, E)$ is closable for any Borel jump measure $\theta$. -/
theorem proposition_3_4_isClosable_of_locallyInfinite_kappa {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {κ : Measure (Boundary Ω)}
    (θ : Measure (OffDiagBoundary Ω)) (hκ : IsLocallyInfiniteEverywhere κ) :
    Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ) := by
  rw [Analysis.isClosableForm_iff]
  refine ⟨nonlocalRobinPreForm_symm κ θ, nonlocalRobinPreForm_nonneg κ θ, fun f hcauchy hf0 ↦ ?_⟩
  let a := dirichletLaplacianForm Ω
  let g : ℕ → a.domain :=
    fun n ↦ ⟨f n, preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ (f n).2⟩
  have hclos := (Analysis.isClosableForm_iff a.domain a.form).mp a.isClosableForm
  refine (hclos.2.2 g (fun ε hε ↦ ?_) hf0).congr fun n ↦ ?_
  · obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    let d : preDomain Ω κ θ := f m - f n
    have hsub : g m - g n = ⟨(d : L2Omega Ω),
        preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ d.2⟩ := Subtype.ext rfl
    dsimp only [a]
    rw [hsub, dirichletForm_extends_preForm_of_locallyInfinite_kappa hΩ hκ d d]
    exact hN m hm n hn
  · exact dirichletForm_extends_preForm_of_locallyInfinite_kappa hΩ hκ (f n) (f n)

/-- Proposition 3.4 (`main.tex:282–288`, sharp repaired theorem): on a bounded open set $\Omega$,
whenever $\kappa$ is locally infinite everywhere on $\partial\Omega$, the closure of
$(\mathcal{E}_{\kappa,\theta}, E)$ equals the Dirichlet Laplacian form
$(\mathcal{E}_D, H^1_0(\Omega))$. -/
theorem proposition_3_4_closure_eq_dirichlet {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} (θ : Measure (OffDiagBoundary Ω))
    (hκ : IsLocallyInfiniteEverywhere κ) :
    Analysis.closureForm (dense_preDomain Ω κ θ)
      (proposition_3_4_isClosable_of_locallyInfinite_kappa hΩ θ hκ) =
      dirichletLaplacianForm Ω := by
  symm
  refine Analysis.eq_closureForm_of_dense (dense_preDomain Ω κ θ)
    (proposition_3_4_isClosable_of_locallyInfinite_kappa hΩ θ hκ)
    (dirichletLaplacianForm Ω)
    (preDomain_le_dirichletDomain_of_locallyInfinite_kappa hΩ hκ)
    (dirichletForm_extends_preForm_of_locallyInfinite_kappa hΩ hκ) ?_
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_mem : (y.val : L2Omega Ω) ∈ h10Submodule Ω := by
    rw [← dirichletLaplacianForm_domain]; exact y.val.2
  obtain ⟨u, hu0, huy⟩ := mem_h10Submodule_iff.mp hy_mem
  have hu_cl : u ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact hu0
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
  let uφ := W1p.ofTestFunctionₗ volume Ω 2 φ
  have huφ0 : uφ ∈ TauCeti.w1p0Submodule volume Ω 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have hmem_u : W1p.value u ∈ (dirichletLaplacianForm Ω).domain := by
    rw [dirichletLaplacianForm_domain]; exact value_mem_h10Submodule hu0
  have hmem_φ : W1p.value uφ ∈ (dirichletLaplacianForm Ω).domain := by
    rw [dirichletLaplacianForm_domain]; exact value_mem_h10Submodule huφ0
  let x : Analysis.FormHilbert (dirichletLaplacianForm Ω) := ⟨⟨W1p.value uφ, hmem_φ⟩⟩
  refine ⟨x, testFunction_mem_preDomain κ θ φ, ?_⟩
  rw [dist_eq_norm]
  have hy_eq : y = ⟨⟨W1p.value u, hmem_u⟩⟩ :=
    Analysis.FormHilbert.ext (Subtype.ext huy.symm)
  have hsq : ‖y - x‖ ^ 2 = ‖u - uφ‖ ^ 2 := by
    rw [hy_eq, Analysis.FormHilbert.norm_sq_eq_formNormSq, Analysis.FormHilbert.val_sub,
      Analysis.ClosedSymmetricForm.formNormSq_def]
    have hmem_diff : W1p.value (u - uφ) ∈ h10Submodule Ω :=
      value_mem_h10Submodule ((TauCeti.w1p0Submodule volume Ω 2).sub_mem hu0 huφ0)
    have hmem_diff_d : W1p.value (u - uφ) ∈ (dirichletLaplacianForm Ω).domain :=
      (dirichletLaplacianForm_domain Ω).symm ▸ hmem_diff
    have hsub_dom : (⟨W1p.value u, hmem_u⟩ : (dirichletLaplacianForm Ω).domain) -
        ⟨W1p.value uφ, hmem_φ⟩ = ⟨W1p.value (u - uφ), hmem_diff_d⟩ :=
      Subtype.ext (w1p_value_sub u uφ).symm
    dsimp only [x]
    rw [hsub_dom]
    have hform := dirichletLaplacianForm_apply_w1p
      ((TauCeti.w1p0Submodule volume Ω 2).sub_mem hu0 huφ0)
      ((TauCeti.w1p0Submodule volume Ω 2).sub_mem hu0 huφ0)
      (hmem_u := hmem_diff_d) (hmem_v := hmem_diff_d)
    rw [hform, real_inner_self_eq_norm_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    ring
  rw [dist_eq_norm] at hφ
  have hlt : ‖y - x‖ ^ 2 < ε ^ 2 := hsq.trans_lt (pow_lt_pow_left₀ hφ (norm_nonneg _) two_ne_zero)
  nlinarith [norm_nonneg (y - x)]

end SharpKappaInfinite

end Proposition3_4

end Papers.arxiv_2105_05169

end
