module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.AbelianJBTriplesFaces

import Papers.arxiv_2110_11120.ChoquetBoundary

/-!
# Induced Orbit-Slice and Circle Maps for Sphere Isometries (`arXiv:2110.11120`, Section 3)

Formalization of the first half of the Section 3 Tingley extension machinery from
Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new solutions to Tingley's problem
for function algebras* (`arXiv:2110.11120`), proved under standard Lean axioms:

- `phiMap`: induced injective map `φ : X₀ → Y` from `Lemma \ref{l faces maximal non-overlapping}`.
- `exists_disjointSupport_approx_of_apply_eq_zero` and `apply_phiMap_eq_zero_of_apply_eq_zero`:
  `Lemma \ref{l functions vanishing at phit0}`.
- `phiMap_image_isMaximalNonOverlapping` and `phiMap_symm_eq`:
  `Lemma \ref{Y0 is a maximal non-overlapping}`.
- `tildePhiMap`, `sigmaMap`: `\eqref{eq definition tildephi sigma}`.
- `sigmaMap_neg`, `tildePhiMap_neg`, `tildePhiMap_eq_phiMap`, `sigmaMap_symm_comp`,
  `sigmaMap_isometry`, `sigmaMap_circle_dichotomy`:
  `Lemma \ref{l sigma is odd and tildephi is even}`,
  `Proposition \ref{p tildephi and phi are self determined}`,
  `Lemma \ref{l sigmaDelta-1 inverse of sigma delta}`,
  `Lemma \ref{l sigmat0 dot is an isometry}`, and the partition `X₀ = X₀⁺ ∪ X₀⁻`.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter Topology
open scoped ZeroAtInfty

private abbrev C0T (X : Type*) [TopologicalSpace X] [MulAction Circle X] :=
  circleZeroAtInftySubmodule X

private lemma norm_c0t_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C0T X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖a.1 t‖ ≤ r) : ‖a‖ ≤ r :=
  (ZeroAtInftyContinuousMap.norm_le hr).mpr h

private lemma norm_apply_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (t : X) : ‖a.1 t‖ ≤ ‖a‖ :=
  ZeroAtInftyContinuousMap.norm_coe_le_norm a.1 t

private lemma c0t_smul_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (lam : Circle) (t : X) : a.1 (lam • t) = (lam : ℂ) * a.1 t :=
  mem_circleZeroAtInftySubmodule_iff.mp a.2 lam t

private lemma complex_eq_zero_of_norm_add_sub_one_le {z : ℂ}
    (hadd : ‖z + 1‖ ≤ 1) (hsub : ‖z - 1‖ ≤ 1) : z = 0 := by
  have hpar := parallelogram_law_with_norm ℝ z (1 : ℂ); rw [norm_one] at hpar
  have h1 : ‖z + 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z + 1)]
  have h2 : ‖z - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - 1)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖z‖)))

/-! ### 1. Induced point bijection `φ : X₀ → Y₀` and vanishing preservation -/

section PhiMapAndVanishing

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁]
  [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂]
  [ContinuousSMul ℂ E₂]

/-- For each `t₀ : X`, there exists a unique `s₀ : Y` such that `Δ(F_{t₀, 1}^X) = F_{s₀, 1}^Y`
(`Lemma \ref{l faces maximal non-overlapping}`). -/
theorem existsUnique_ballFace_one_image {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃! s₀ : Y, sphereImg Δ (ballFace X t₀ 1) = ballFace Y s₀ 1 := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  obtain ⟨s, mu, heq⟩ := sphere_isometry_map_ballFace hX hY Δ t₀ 1
  refine ⟨mu⁻¹ • s, ?_, fun s' hs' ↦ ?_⟩
  · dsimp only; rwa [← ballFace_eq_ballFace_one s mu]
  · exact (ballFace_one_eq_iff hY s' (mu⁻¹ • s)).mp (by
      rw [← hs', heq, ballFace_eq_ballFace_one s mu])

/-- Induced point map `φ = φ^Δ : X → Y` characterized by `Δ(F_{t₀, 1}^X) = F_{φ(t₀), 1}^Y`
(`Lemma \ref{l faces maximal non-overlapping}`). -/
noncomputable def phiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) : Y :=
  Classical.choose (existsUnique_ballFace_one_image hX hY Δ t₀).exists

/-- Defining face identity `Δ(F_{t₀, 1}^X) = F_{φ(t₀), 1}^Y`. -/
theorem phiMap_ballFace {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    sphereImg Δ (ballFace X t₀ 1) = ballFace Y (phiMap hX hY Δ t₀) 1 :=
  Classical.choose_spec (existsUnique_ballFace_one_image hX hY Δ t₀).exists

/-- Uniqueness characterization of `phiMap`. -/
theorem phiMap_eq_iff {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) (s₀ : Y) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    phiMap hX hY Δ t₀ = s₀ ↔ sphereImg Δ (ballFace X t₀ 1) = ballFace Y s₀ 1 := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  refine ⟨fun h ↦ h ▸ phiMap_ballFace hX hY Δ t₀, fun h ↦ ?_⟩
  exact (existsUnique_ballFace_one_image hX hY Δ t₀).unique (phiMap_ballFace hX hY Δ t₀) h

/-- `phiMap` is injective (`Lemma \ref{l faces maximal non-overlapping}`). -/
theorem phiMap_injective {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1)) :
    Function.Injective (phiMap hX hY Δ) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  intro t₁ t₂ h
  have hF : sphereImg Δ (ballFace X t₁ 1) = sphereImg Δ (ballFace X t₂ 1) := by
    rw [phiMap_ballFace, phiMap_ballFace, h]
  have hXeq : ballFace X t₁ 1 = ballFace X t₂ 1 := by
    rw [← sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₁ 1),
      ← sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₂ 1), hF]
  exact (ballFace_one_eq_iff hX t₁ t₂).mp hXeq

/-- Disjointly supported approximation of a unit-sphere function `a ∈ S(C₀ᵀ(X))` vanishing at a
free-orbit point `t₀`. -/
theorem exists_disjointSupport_approx_of_apply_eq_zero {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    {t₀ : X} (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    {a : circleZeroAtInftySubmodule X} (ha_norm : ‖a‖ = 1) (hat₀ : (a : C₀(X, ℂ)) t₀ = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (aε bε : circleZeroAtInftySubmodule X),
      ‖aε‖ = 1 ∧ (aε : C₀(X, ℂ)) t₀ = 0 ∧ ‖bε‖ ≤ 1 ∧ (bε : C₀(X, ℂ)) t₀ = 1 ∧
      ‖a - aε‖ < ε ∧ ∀ t : X, (aε : C₀(X, ℂ)) t = 0 ∨ (bε : C₀(X, ℂ)) t = 0 := by
  let U : Set X := {t : X | ‖a.1 t‖ < ε / 2}
  have hU_open : IsOpen U := isOpen_lt (map_continuous a.1).norm continuous_const
  have ht₀U : t₀ ∈ U := by change ‖a.1 t₀‖ < ε / 2; rw [hat₀, norm_zero]; exact half_pos hε0
  have hU_inv : ∀ (lam : Circle) {t : X}, t ∈ U → lam • t ∈ U := fun lam t ht ↦ by
    change ‖a.1 (lam • t)‖ < ε / 2
    rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]; exact ht
  obtain ⟨W₁, K₁, hW₁_open, ht₀W₁, hW₁_inv, hK₁_comp, hW₁K₁, hK₁U⟩ :=
    exists_circleInvariant_nhd_between hU_open ht₀U hU_inv
  obtain ⟨u₁, _, hu₁_t₀, hu₁_W₁⟩ :=
    urysohn_circleZeroAtInfty hfree hW₁_open ht₀W₁ hW₁_inv hK₁_comp hW₁K₁
  let W₂ : Set X := {t : X | (1 / 2 : ℝ) < ‖u₁.1 t‖}
  have hW₂_open : IsOpen W₂ := isOpen_lt continuous_const (map_continuous u₁.1).norm
  have ht₀W₂ : t₀ ∈ W₂ := by change (1 / 2 : ℝ) < ‖u₁.1 t₀‖; rw [hu₁_t₀, norm_one]; norm_num
  have hW₂_inv : ∀ (lam : Circle) {t : X}, t ∈ W₂ → lam • t ∈ W₂ := fun lam t ht ↦ by
    change (1 / 2 : ℝ) < ‖u₁.1 (lam • t)‖
    rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]; exact ht
  obtain ⟨W_ε, K_ε, hW_ε_open, ht₀W_ε, hW_ε_inv, hK_ε_comp, hW_εK_ε, hK_εW₂⟩ :=
    exists_circleInvariant_nhd_between hW₂_open ht₀W₂ hW₂_inv
  obtain ⟨bε, hbε_norm, hbε_t₀, hbε_W⟩ :=
    urysohn_circleZeroAtInfty hfree hW_ε_open ht₀W_ε hW_ε_inv hK_ε_comp hW_εK_ε
  let χ : X → ℝ := fun t ↦ max (1 - 2 * ‖u₁.1 t‖) 0
  have hχ_cont : Continuous χ :=
    (continuous_const.sub (continuous_const.mul (map_continuous u₁.1).norm)).max continuous_const
  have hχ0 (t : X) : 0 ≤ χ t := le_max_right _ 0
  have hχ1 (t : X) : χ t ≤ 1 := max_le (by linarith [norm_nonneg (u₁.1 t)]) zero_le_one
  have hχ_inv (lam : Circle) (t : X) : χ (lam • t) = χ t := by
    change max (1 - 2 * ‖u₁.1 (lam • t)‖) 0 = max (1 - 2 * ‖u₁.1 t‖) 0
    rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]
  let aε_fun : X → ℂ := fun t ↦ (χ t : ℂ) * a.1 t
  have haε_cont : Continuous aε_fun :=
    (Complex.continuous_ofReal.comp hχ_cont).mul (map_continuous a.1)
  have haε_cocomp : Tendsto aε_fun (cocompact X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty a.1) δ hδ] with t ht
    rw [dist_zero_right] at ht ⊢
    have hle : ‖aε_fun t‖ ≤ ‖a.1 t‖ := by
      change ‖(χ t : ℂ) * a.1 t‖ ≤ ‖a.1 t‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
    exact hle.trans_lt ht
  have haε_mem : (⟨⟨aε_fun, haε_cont⟩, haε_cocomp⟩ : C₀(X, ℂ)) ∈ C0T X := by
    rw [mem_circleZeroAtInftySubmodule_iff]; intro lam t
    change (χ (lam • t) : ℂ) * a.1 (lam • t) = (lam : ℂ) * ((χ t : ℂ) * a.1 t)
    rw [hχ_inv, c0t_smul_apply]; ring
  let aε : C0T X := ⟨⟨⟨aε_fun, haε_cont⟩, haε_cocomp⟩, haε_mem⟩
  have haε_le : ‖aε‖ ≤ 1 := norm_c0t_le zero_le_one fun t ↦ by
    change ‖(χ t : ℂ) * a.1 t‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)).trans
      ((norm_apply_le a t).trans ha_norm.le)
  have ha_ne0 : (a : C₀(X, ℂ)) ≠ 0 := fun h0 ↦ by
    have hn : ‖a‖ = 0 := by change ‖(a : C₀(X, ℂ))‖ = 0; rw [h0, norm_zero]
    linarith
  obtain ⟨t₁, ht₁_norm⟩ := exists_norm_eq_of_ne_zero_zeroAtInfty ha_ne0
  have ht₁_notU : t₁ ∉ U := fun ht₁U ↦ by
    change ‖a.1 t₁‖ < ε / 2 at ht₁U
    have ha1 : ‖(a : C₀(X, ℂ))‖ = 1 := ha_norm
    linarith
  have ht₁_notW₁ : t₁ ∉ W₁ := fun ht₁W ↦ ht₁_notU (hK₁U (hW₁K₁ ht₁W))
  have haε_ge : 1 ≤ ‖aε‖ := by
    have hχt₁ : χ t₁ = 1 := by simp [χ, hu₁_W₁ t₁ ht₁_notW₁]
    have ha1 : ‖(a : C₀(X, ℂ))‖ = 1 := ha_norm
    calc (1 : ℝ) = ‖a.1 t₁‖ := by rw [ht₁_norm, ha1]
      _ = ‖aε.1 t₁‖ := by change _ = ‖(χ t₁ : ℂ) * a.1 t₁‖; rw [hχt₁, Complex.ofReal_one, one_mul]
      _ ≤ ‖aε‖ := norm_apply_le aε t₁
  have hdiff : ‖a - aε‖ ≤ ε / 2 := norm_c0t_le (half_pos hε0).le fun t ↦ by
    change ‖a.1 t - (χ t : ℂ) * a.1 t‖ ≤ ε / 2
    rw [show a.1 t - (χ t : ℂ) * a.1 t = ((1 - χ t : ℝ) : ℂ) * a.1 t by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ1 t))]
    by_cases htW₁ : t ∈ W₁
    · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 t])).trans
        (le_of_lt (hK₁U (hW₁K₁ htW₁)))
    · have h0 : χ t = 1 := by simp [χ, hu₁_W₁ t htW₁]
      rw [h0, sub_self, zero_mul]
      exact (half_pos hε0).le
  refine ⟨aε, bε, le_antisymm haε_le haε_ge, ?_, hbε_norm, hbε_t₀,
    hdiff.trans_lt (half_lt_self hε0), fun t ↦ ?_⟩
  · change (χ t₀ : ℂ) * a.1 t₀ = 0; rw [hat₀, mul_zero]
  · by_cases htW₂ : t ∈ W₂
    · left; change (χ t : ℂ) * a.1 t = 0
      have hle0 : 1 - 2 * ‖u₁.1 t‖ ≤ 0 := by change (1 / 2 : ℝ) < ‖u₁.1 t‖ at htW₂; linarith
      rw [show χ t = 0 from max_eq_right hle0, Complex.ofReal_zero, zero_mul]
    · right; exact hbε_W t fun htW ↦ htW₂ (hK_εW₂ (hW_εK_ε htW))

/-- `Lemma \ref{l functions vanishing at phit0}`: if `a ∈ S(C₀ᵀ(X))` vanishes at `t₀`, then
`Δ(a)` vanishes at `φ(t₀)`. -/
theorem apply_phiMap_eq_zero_of_apply_eq_zero {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {t₀ : X}
    {a : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1)}
    (hat₀ : (a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)).1 t₀ = 0) :
    (Δ a : (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y)).1
      (phiMap hX hY Δ t₀) = 0 := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]; set δ := min ε (1 / 2); have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨aδ, bδ, haδ_norm, _, hbδ_norm, hbδ_t₀, ha_diff, hdisj⟩ :=
    exists_disjointSupport_approx_of_apply_eq_zero (hfreeX t₀) (mem_sphere_zero_iff_norm.mp a.2)
      hat₀ hδ0 hδ1
  let aδ_sph : Metric.sphere (0 : C0T X) 1 := ⟨aδ, mem_sphere_zero_iff_norm.mpr haδ_norm⟩
  let bδ_sph : Metric.sphere (0 : C0T X) 1 :=
    ⟨bδ, ballFace_subset_sphere t₀ 1 (mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hbδ_norm,
      by simp [hbδ_t₀]⟩)⟩
  let mbδ_sph : Metric.sphere (0 : C0T X) 1 :=
    ⟨-bδ, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp bδ_sph.2)⟩
  have hΔb_val : (Δ bδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) = 1 := by
    have hmem : (Δ bδ_sph : C0T Y) ∈ ballFace Y (phiMap hX hY Δ t₀) 1 := by
      rw [← phiMap_ballFace hX hY Δ t₀]
      exact sphereImg_apply_mem Δ
        (mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hbδ_norm, by simp [bδ_sph, hbδ_t₀]⟩)
    simpa using (mem_ballFace_iff.mp hmem).2
  have hΔmb_val : (Δ mbδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) = -1 := by
    have hneg := sphereImg_neg_of_isMaximalConvexSphere Δ (ballFace_isMaximalConvexSphere hX t₀ 1)
      (ballFace_nonempty (hfreeX t₀) 1)
    have hmem : (Δ mbδ_sph : C0T Y) ∈ ballFace Y (phiMap hX hY Δ t₀) (-1) := by
      rw [← neg_ballFace, ← phiMap_ballFace hX hY Δ t₀, ← hneg]
      refine sphereImg_apply_mem Δ (Set.mem_neg.mpr (mem_ballFace_iff.mpr ⟨?_, ?_⟩))
      · rw [mem_closedBall_zero_iff]; simpa [mbδ_sph] using hbδ_norm
      · simp [mbδ_sph, hbδ_t₀]
    simpa using (mem_ballFace_iff.mp hmem).2
  have hadd_le : ‖(Δ aδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) + 1‖ ≤ 1 := by
    rw [show (Δ aδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) + 1 =
        (Δ aδ_sph - Δ mbδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) by
      change _ = (Δ aδ_sph : C0T Y).1 _ - (Δ mbδ_sph : C0T Y).1 _; rw [hΔmb_val]; ring]
    calc ‖((Δ aδ_sph : C0T Y) - (Δ mbδ_sph : C0T Y)).1 (phiMap hX hY Δ t₀)‖
        ≤ ‖(Δ aδ_sph : C0T Y) - (Δ mbδ_sph : C0T Y)‖ := norm_apply_le _ _
      _ = dist (Δ aδ_sph) (Δ mbδ_sph) := by rw [Subtype.dist_eq, dist_eq_norm]
      _ = dist aδ_sph mbδ_sph := Δ.dist_eq aδ_sph mbδ_sph
      _ = ‖aδ + bδ‖ := by rw [Subtype.dist_eq, dist_eq_norm]; simp [aδ_sph, mbδ_sph, sub_neg_eq_add]
      _ ≤ 1 := norm_c0t_le zero_le_one fun t ↦ by
          change ‖aδ.1 t + bδ.1 t‖ ≤ 1; rcases hdisj t with h0 | h0
          · rw [h0, zero_add]; exact (norm_apply_le bδ t).trans hbδ_norm
          · rw [h0, add_zero]; exact (norm_apply_le aδ t).trans haδ_norm.le
  have hsub_le : ‖(Δ aδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) - 1‖ ≤ 1 := by
    rw [show (Δ aδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) - 1 =
        (Δ aδ_sph - Δ bδ_sph : C0T Y).1 (phiMap hX hY Δ t₀) by
      change _ = (Δ aδ_sph : C0T Y).1 _ - (Δ bδ_sph : C0T Y).1 _; rw [hΔb_val]]
    calc ‖((Δ aδ_sph : C0T Y) - (Δ bδ_sph : C0T Y)).1 (phiMap hX hY Δ t₀)‖
        ≤ ‖(Δ aδ_sph : C0T Y) - (Δ bδ_sph : C0T Y)‖ := norm_apply_le _ _
      _ = dist (Δ aδ_sph) (Δ bδ_sph) := by rw [Subtype.dist_eq, dist_eq_norm]
      _ = dist aδ_sph bδ_sph := Δ.dist_eq aδ_sph bδ_sph
      _ = ‖aδ - bδ‖ := by rw [Subtype.dist_eq, dist_eq_norm]
      _ ≤ 1 := norm_c0t_le zero_le_one fun t ↦ by
          change ‖aδ.1 t - bδ.1 t‖ ≤ 1; rcases hdisj t with h0 | h0
          · rw [h0, zero_sub, norm_neg]; exact (norm_apply_le bδ t).trans hbδ_norm
          · rw [h0, sub_zero]; exact (norm_apply_le aδ t).trans haδ_norm.le
  have hΔaδ0 := complex_eq_zero_of_norm_add_sub_one_le hadd_le hsub_le
  calc ‖(Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖
      = ‖(Δ a - Δ aδ_sph : C0T Y).1 (phiMap hX hY Δ t₀)‖ := by
        change ‖(Δ a : C0T Y).1 _‖ = ‖(Δ a : C0T Y).1 _ - (Δ aδ_sph : C0T Y).1 _‖
        rw [hΔaδ0, sub_zero]
    _ ≤ ‖(Δ a : C0T Y) - (Δ aδ_sph : C0T Y)‖ := norm_apply_le _ _
    _ = dist (Δ a) (Δ aδ_sph) := by rw [Subtype.dist_eq, dist_eq_norm]
    _ = dist a aδ_sph := Δ.dist_eq a aδ_sph
    _ = ‖(a : C0T X) - aδ‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    _ ≤ δ := ha_diff.le
    _ ≤ ε := min_le_left ε (1 / 2)

/-- `Lemma \ref{Y0 is a maximal non-overlapping}` (part 1): the image `Y₀ = φ(X₀)` of a
non-overlapping subset `X₀ ⊆ X` is non-overlapping in `Y`. -/
theorem phiMap_image_isNonOverlapping {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsNonOverlapping X₀) :
    let _ := hY.mulActionCircle; IsNonOverlapping (phiMap hX hY Δ '' X₀) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  rw [isNonOverlapping_def] at hX₀ ⊢
  refine ⟨let ⟨x₀, hx₀⟩ := hX₀.1; ⟨phiMap hX hY Δ x₀, x₀, hx₀, rfl⟩, ?_⟩
  rintro _ ⟨t₁, ht₁X₀, rfl⟩; ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by subst h; exact ⟨⟨t₁, ht₁X₀, rfl⟩, ⟨1, one_smul _ _⟩⟩⟩
  rintro ⟨⟨t₂, ht₂X₀, rfl⟩, ⟨lam, hlam⟩⟩; by_contra hne
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ hne (by subst h; rfl)
  have horb : t₂ ∉ MulAction.orbit Circle t₁ := fun ht₂_orb ↦ ht₁₂ (by
    have hmem : t₂ ∈ X₀ ∩ MulAction.orbit Circle t₁ := ⟨ht₂X₀, ht₂_orb⟩
    rw [hX₀.2 t₁ ht₁X₀, Set.mem_singleton_iff] at hmem; exact hmem.symm)
  obtain ⟨a, ha_norm, hat₁, hat₂⟩ :=
    exists_circleZeroAtInfty_apply_eq_one_apply_eq_zero (hfreeX t₁) horb
  let a_sph : Metric.sphere (0 : C0T X) 1 := ⟨a, mem_sphere_zero_iff_norm.mpr ha_norm⟩
  have hΔa_t₁ : (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₁) = 1 := by
    have hmem : (Δ a_sph : C0T Y) ∈ ballFace Y (phiMap hX hY Δ t₁) 1 := by
      rw [← phiMap_ballFace hX hY Δ t₁]
      exact sphereImg_apply_mem Δ
        (mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr ha_norm.le, hat₁⟩)
    exact (mem_ballFace_iff.mp hmem).2
  have hΔa_t₂ : (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₂) = 0 :=
    apply_phiMap_eq_zero_of_apply_eq_zero hX hY Δ hat₂
  have h1 : (1 : ℂ) = 0 := by
    have hlam' : lam • phiMap hX hY Δ t₁ = phiMap hX hY Δ t₂ := hlam
    calc (1 : ℂ) = (lam : ℂ)⁻¹ * ((lam : ℂ) * (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₁)) := by
          rw [hΔa_t₁, mul_one, inv_mul_cancel₀ lam.coe_ne_zero]
      _ = (lam : ℂ)⁻¹ * (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₂) := by
          rw [← c0t_smul_apply _ lam, hlam']
      _ = 0 := by rw [hΔa_t₂, mul_zero]
  exact one_ne_zero h1

/-- `Lemma \ref{Y0 is a maximal non-overlapping}` (part 2): `φ` maps any maximal non-overlapping
subset `X₀ ⊆ X` onto a maximal non-overlapping subset `Y₀ = φ(X₀) ⊆ Y`, and `φ^{Δ⁻¹}` inverts `φ`.
-/
theorem phiMap_image_isMaximalNonOverlapping {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀) :
    let _ := hY.mulActionCircle; IsMaximalNonOverlapping (phiMap hX hY Δ '' X₀) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
  have hfreeY (s : Y) (lam : Circle) (hlam : lam • s = s) : lam = 1 :=
    (hY.subtype_smul_eq_iff s).mp (by simpa using hlam)
  rw [isMaximalNonOverlapping_def] at hX₀ ⊢
  have hY₀_non : IsNonOverlapping (phiMap hX hY Δ '' X₀) :=
    phiMap_image_isNonOverlapping hX hY Δ hX₀.1
  refine ⟨hY₀_non, fun Y' hY' hsub s₃ hs₃ ↦ ?_⟩
  by_contra hs₃_not
  let ψ := phiMap hY hX Δ.symm
  have hψφ (t : X) : ψ (phiMap hX hY Δ t) = t := by
    refine (phiMap_eq_iff hY hX Δ.symm (phiMap hX hY Δ t) t).mpr ?_
    rw [← phiMap_ballFace hX hY Δ t]
    exact sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t 1)
  have hψ_non : IsNonOverlapping (ψ '' Y') :=
    phiMap_image_isNonOverlapping hY hX Δ.symm hY'
  have hX₀_sub : X₀ ⊆ ψ '' Y' := fun t₀ ht₀X₀ ↦
    ⟨phiMap hX hY Δ t₀, hsub ⟨t₀, ht₀X₀, rfl⟩, hψφ t₀⟩
  have hψ_eq : ψ '' Y' = X₀ := Set.Subset.antisymm (hX₀.2 hψ_non hX₀_sub) hX₀_sub
  have hψs₃ : ψ s₃ ∈ X₀ := hψ_eq ▸ ⟨s₃, hs₃, rfl⟩
  have horb : phiMap hX hY Δ (ψ s₃) ∉ MulAction.orbit Circle s₃ := by
    rintro ⟨lam, hlam⟩
    have hmem : phiMap hX hY Δ (ψ s₃) ∈ Y' ∩ MulAction.orbit Circle s₃ :=
      ⟨hsub ⟨ψ s₃, hψs₃, rfl⟩, ⟨lam, hlam⟩⟩
    rw [(isNonOverlapping_def _).mp hY' |>.2 s₃ hs₃, Set.mem_singleton_iff] at hmem
    exact hs₃_not (hmem ▸ ⟨ψ s₃, hψs₃, rfl⟩)
  obtain ⟨b, hb_norm, hbs₃, hbφ⟩ :=
    exists_circleZeroAtInfty_apply_eq_one_apply_eq_zero (hfreeY s₃) horb
  let b_sph : Metric.sphere (0 : C0T Y) 1 := ⟨b, mem_sphere_zero_iff_norm.mpr hb_norm⟩
  have hΔib_zero : (Δ.symm b_sph : C0T X).1 (ψ (phiMap hX hY Δ (ψ s₃))) = 0 :=
    apply_phiMap_eq_zero_of_apply_eq_zero hY hX Δ.symm hbφ
  rw [hψφ] at hΔib_zero
  have hΔib_mem : (Δ.symm b_sph : C0T X) ∈ ballFace X (ψ s₃) 1 := by
    rw [← phiMap_ballFace hY hX Δ.symm s₃]
    exact sphereImg_apply_mem Δ.symm
      (mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hb_norm.le, hbs₃⟩)
  have h1 : (1 : ℂ) = 0 := (mem_ballFace_iff.mp hΔib_mem).2.symm.trans hΔib_zero
  exact one_ne_zero h1

/-- Global left/right inverse identity between `phiMap hX hY Δ` and `phiMap hY hX Δ.symm`. -/
@[simp]
theorem phiMap_symm_apply {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) :
    phiMap hY hX Δ.symm (phiMap hX hY Δ t₀) = t₀ := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  refine (phiMap_eq_iff hY hX Δ.symm (phiMap hX hY Δ t₀) t₀).mpr ?_
  rw [← phiMap_ballFace hX hY Δ t₀]
  exact sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₀ 1)

/-- Symmetric inverse identity `phiMap Δ (phiMap Δ⁻¹ s₀) = s₀`. -/
@[simp]
theorem phiMap_apply_symm {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (s₀ : Y) :
    phiMap hX hY Δ (phiMap hY hX Δ.symm s₀) = s₀ :=
  phiMap_symm_apply hY hX Δ.symm s₀

end PhiMapAndVanishing

/-! ### 2. Induced circle maps `σ^Δ(t₀, ·)`, `σ^{Δ⁻¹}`, and the partition `X₀ = X₀⁺ ∪ X₀⁻` -/

section SigmaMapAndDichotomy

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁]
  [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂]
  [ContinuousSMul ℂ E₂]

/-- Unique representation `\eqref{eq definition tildephi sigma}` of `Δ(F_{t₀, μ}^X)` with base in
`Y₀ = φ(X₀)`. -/
theorem existsUnique_tildePhi_sigma {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃! p : (phiMap hX hY Δ '' X₀) × Circle,
      sphereImg Δ (ballFace X t₀ mu) = ballFace Y (p.1 : Y) p.2 := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  obtain ⟨s, nu, heq⟩ := sphere_isometry_map_ballFace hX hY Δ t₀ mu
  obtain ⟨s₀, hs₀Y₀, γ, rfl⟩ := exists_mem_smul_eq_of_isMaximalNonOverlapping hY₀ s
  refine ⟨(⟨s₀, hs₀Y₀⟩, γ⁻¹ * nu), ?_, ?_⟩
  · dsimp only; rw [heq, ← ballFace_smul s₀ γ (γ⁻¹ * nu), mul_inv_cancel_left]
  · rintro ⟨⟨s₁, hs₁Y₀⟩, σ₁⟩ h₁
    have hface : ballFace Y s₁ σ₁ = ballFace Y s₀ (γ⁻¹ * nu) := by
      rw [← h₁, heq, ← ballFace_smul s₀ γ (γ⁻¹ * nu), mul_inv_cancel_left]
    obtain ⟨hs_eq, hσ_eq⟩ := eq_of_ballFace_eq_on_isMaximalNonOverlapping hY hY₀ hs₁Y₀ hs₀Y₀ hface
    subst hs_eq; subst hσ_eq; rfl

/-- Orbit-slice component `tildePhiMap Δ hX₀ t₀ mu ∈ φ(X₀)` from
`\eqref{eq definition tildephi sigma}`. -/
noncomputable def tildePhiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) : Y :=
  (Classical.choose (existsUnique_tildePhi_sigma hX hY Δ hX₀ t₀ mu).exists).1.1

/-- Circle component `σ^Δ(t₀, μ) ∈ 𝕋` from `\eqref{eq definition tildephi sigma}`. -/
noncomputable def sigmaMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) : Circle :=
  (Classical.choose (existsUnique_tildePhi_sigma hX hY Δ hX₀ t₀ mu).exists).2

/-- `tildePhiMap` takes values in `φ(X₀)`. -/
theorem tildePhiMap_mem {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) :
    tildePhiMap hX hY Δ hX₀ t₀ mu ∈ phiMap hX hY Δ '' X₀ :=
  (Classical.choose (existsUnique_tildePhi_sigma hX hY Δ hX₀ t₀ mu).exists).1.2

/-- Defining face identity `Δ(F_{t₀, μ}^X) = F_{tildePhi(t₀, μ), σ(t₀, μ)}^Y`. -/
theorem sphereImg_ballFace_eq_tildePhi_sigma {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    sphereImg Δ (ballFace X t₀ mu) =
      ballFace Y (tildePhiMap hX hY Δ hX₀ t₀ mu) (sigmaMap hX hY Δ hX₀ t₀ mu) :=
  Classical.choose_spec (existsUnique_tildePhi_sigma hX hY Δ hX₀ t₀ mu).exists

/-- Uniqueness for `(tildePhiMap, sigmaMap)` on `Y₀ = φ(X₀)`. -/
theorem tildePhi_sigma_eq_of_ballFace_eq {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) {s₀ : Y} (hs₀ : s₀ ∈ phiMap hX hY Δ '' X₀) (nu : Circle)
    (h : let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
      sphereImg Δ (ballFace X t₀ mu) = ballFace Y s₀ nu) :
    tildePhiMap hX hY Δ hX₀ t₀ mu = s₀ ∧ sigmaMap hX hY Δ hX₀ t₀ mu = nu := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  exact eq_of_ballFace_eq_on_isMaximalNonOverlapping hY hY₀
    (tildePhiMap_mem hX hY Δ hX₀ t₀ mu) hs₀
    ((sphereImg_ballFace_eq_tildePhi_sigma hX hY Δ hX₀ t₀ mu).symm.trans h)

/-- `Lemma \ref{l sigma is odd and tildephi is even}`: `tildePhiMap` is even and `sigmaMap` is
odd in `μ ∈ 𝕋`. -/
theorem tildePhiMap_neg_and_sigmaMap_neg {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    (t₀ : X) (mu : Circle) :
    tildePhiMap hX hY Δ hX₀ t₀ (-mu) = tildePhiMap hX hY Δ hX₀ t₀ mu ∧
      sigmaMap hX hY Δ hX₀ t₀ (-mu) = -sigmaMap hX hY Δ hX₀ t₀ mu := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  refine tildePhi_sigma_eq_of_ballFace_eq hX hY Δ hX₀ t₀ (-mu)
    (tildePhiMap_mem hX hY Δ hX₀ t₀ mu) (-sigmaMap hX hY Δ hX₀ t₀ mu) ?_
  dsimp only
  have hface := sphereImg_ballFace_eq_tildePhi_sigma hX hY Δ hX₀ t₀ mu
  dsimp only at hface
  rw [← neg_ballFace t₀ mu,
    sphereImg_neg_of_isMaximalConvexSphere Δ (ballFace_isMaximalConvexSphere hX t₀ mu)
      (ballFace_nonempty (hfreeX t₀) mu),
    hface, neg_ballFace]

/-- `Proposition \ref{p tildephi and phi are self determined}`: for every `t₀ ∈ X₀` and `μ ∈ 𝕋`,
`tildePhi(t₀, μ) = φ(t₀)`, so `Δ(F_{t₀, μ}^X) = F_{φ(t₀), σ^Δ(t₀, μ)}^Y`. -/
theorem tildePhiMap_eq_phiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (mu : Circle) :
    tildePhiMap hX hY Δ hX₀ t₀ mu = phiMap hX hY Δ t₀ := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
  have hfreeY (s : Y) (lam : Circle) (hlam : lam • s = s) : lam = 1 :=
    (hY.subtype_smul_eq_iff s).mp (by simpa using hlam)
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  rw [isMaximalNonOverlapping_def] at hY₀
  have hY₀_non := (isNonOverlapping_def _).mp hY₀.1
  have hcase (ν : Circle) (hre : (ν : ℂ).re ≤ 0) :
      tildePhiMap hX hY Δ hX₀ t₀ ν = phiMap hX hY Δ t₀ := by
    by_contra hne
    set s₁ : Y := tildePhiMap hX hY Δ hX₀ t₀ ν
    set s₂ : Y := phiMap hX hY Δ t₀
    have hs₁Y₀ : s₁ ∈ phiMap hX hY Δ '' X₀ := tildePhiMap_mem hX hY Δ hX₀ t₀ ν
    have hs₁_not_orb : s₁ ∉ MulAction.orbit Circle s₂ := by
      rintro ⟨lam, hlam⟩
      have hmem : s₁ ∈ (phiMap hX hY Δ '' X₀) ∩ MulAction.orbit Circle s₂ :=
        ⟨hs₁Y₀, ⟨lam, hlam⟩⟩
      rw [hY₀_non.2 s₂ ⟨t₀, ht₀, rfl⟩, Set.mem_singleton_iff] at hmem
      exact hne hmem
    let O₁ : Set Y := (MulAction.orbit Circle s₂)ᶜ
    have hO₁_open : IsOpen O₁ :=
      (isCompact_range (continuous_id.smul continuous_const :
        Continuous fun lam : Circle ↦ lam • s₂)).isClosed.isOpen_compl
    have hO₁_inv : ∀ (lam : Circle) {y : Y}, y ∈ O₁ → lam • y ∈ O₁ := fun lam y hy ⟨g, hg⟩ ↦
      hy ⟨lam⁻¹ * g, by dsimp at hg ⊢; rw [mul_smul, hg, inv_smul_smul]⟩
    obtain ⟨W₁, K₁, hW₁_open, hs₁W₁, hW₁_inv, hK₁_comp, hW₁K₁, hK₁O₁⟩ :=
      exists_circleInvariant_nhd_between hO₁_open hs₁_not_orb hO₁_inv
    let SatK₁ : Set Y := Set.range fun p : Circle × K₁ ↦ p.1 • (p.2 : Y)
    have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁_comp
    have hSat_comp : IsCompact SatK₁ :=
      isCompact_range ((continuous_fst : Continuous fun p : Circle × K₁ ↦ p.1).smul
        (continuous_subtype_val.comp continuous_snd))
    let O₂ : Set Y := SatK₁ᶜ
    have hO₂_open : IsOpen O₂ := hSat_comp.isClosed.isOpen_compl
    have hs₂O₂ : s₂ ∈ O₂ := by
      rintro ⟨⟨lam, y⟩, hy⟩
      have hy_eq : (y : Y) = lam⁻¹ • s₂ := by dsimp at hy ⊢; rw [← hy, inv_smul_smul]
      exact hK₁O₁ y.2 ⟨lam⁻¹, hy_eq.symm⟩
    have hO₂_inv : ∀ (lam : Circle) {y : Y}, y ∈ O₂ → lam • y ∈ O₂ := by
      rintro lam y hy ⟨⟨mu', z⟩, hz⟩
      refine hy ⟨⟨lam⁻¹ * mu', z⟩, ?_⟩
      dsimp at hz ⊢; rw [mul_smul, hz, inv_smul_smul]
    obtain ⟨W₂, K₂, hW₂_open, hs₂W₂, hW₂_inv, hK₂_comp, hW₂K₂, hK₂O₂⟩ :=
      exists_circleInvariant_nhd_between hO₂_open hs₂O₂ hO₂_inv
    obtain ⟨a₀, ha₀_norm, ha₀_s₁, ha₀_W₁⟩ :=
      urysohn_circleZeroAtInfty (hfreeY s₁) hW₁_open hs₁W₁ hW₁_inv hK₁_comp hW₁K₁
    obtain ⟨b_tilde, hb_norm, hb_s₂, hb_W₂⟩ :=
      urysohn_circleZeroAtInfty (hfreeY s₂) hW₂_open hs₂W₂ hW₂_inv hK₂_comp hW₂K₂
    let σ₀ := sigmaMap hX hY Δ hX₀ t₀ ν
    let a_tilde : C0T Y := (σ₀ : ℂ) • a₀
    have ha_norm : ‖a_tilde‖ ≤ 1 := by
      rw [norm_smul, Circle.norm_coe, one_mul]; exact ha₀_norm
    have ha_mem : a_tilde ∈ ballFace Y s₁ σ₀ :=
      mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr ha_norm, by simp [a_tilde, ha₀_s₁]⟩
    have hb_mem : b_tilde ∈ ballFace Y s₂ 1 :=
      mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hb_norm, by simp [hb_s₂]⟩
    have hdisj : ∀ y : Y, a_tilde.1 y = 0 ∨ b_tilde.1 y = 0 := fun y ↦ by
      by_cases hyW₁ : y ∈ W₁
      · right; exact hb_W₂ y fun hyW₂ ↦ hK₂O₂ (hW₂K₂ hyW₂)
          ⟨⟨1, ⟨y, hW₁K₁ hyW₁⟩⟩, one_smul _ _⟩
      · left; change (σ₀ : ℂ) * a₀.1 y = 0; rw [ha₀_W₁ y hyW₁, mul_zero]
    let a_sph : Metric.sphere (0 : C0T Y) 1 := ⟨a_tilde, ballFace_subset_sphere s₁ σ₀ ha_mem⟩
    let b_sph : Metric.sphere (0 : C0T Y) 1 := ⟨b_tilde, ballFace_subset_sphere s₂ 1 hb_mem⟩
    have ha_inv_mem : (Δ.symm a_sph : C0T X) ∈ ballFace X t₀ ν := by
      have ha_img : a_tilde ∈ sphereImg Δ (ballFace X t₀ ν) := by
        rw [sphereImg_ballFace_eq_tildePhi_sigma hX hY Δ hX₀ t₀ ν]; exact ha_mem
      rw [← sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₀ ν)]
      exact sphereImg_apply_mem Δ.symm ha_img
    have hb_inv_mem : (Δ.symm b_sph : C0T X) ∈ ballFace X t₀ 1 := by
      have hb_img : b_tilde ∈ sphereImg Δ (ballFace X t₀ 1) := by
        rw [phiMap_ballFace hX hY Δ t₀]; exact hb_mem
      rw [← sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₀ 1)]
      exact sphereImg_apply_mem Δ.symm hb_img
    have hdiff_ge : Real.sqrt 2 ≤ ‖(Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)‖ := by
      have hval : ((Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)).1 t₀ = 1 - (ν : ℂ) := by
        change (Δ.symm b_sph : C0T X).1 t₀ - (Δ.symm a_sph : C0T X).1 t₀ = _
        rw [(mem_ballFace_iff.mp hb_inv_mem).2, (mem_ballFace_iff.mp ha_inv_mem).2, Circle.coe_one]
      have h1 : (ν : ℂ).re * (ν : ℂ).re + (ν : ℂ).im * (ν : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
      have hsq : 2 ≤ ‖(1 : ℂ) - (ν : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
          mul_neg, neg_mul, neg_neg]
        nlinarith
      calc Real.sqrt 2 ≤ Real.sqrt (‖(1 : ℂ) - (ν : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖(1 : ℂ) - (ν : ℂ)‖ := Real.sqrt_sq (norm_nonneg _)
        _ = ‖((Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)).1 t₀‖ := by rw [hval]
        _ ≤ ‖(Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)‖ := norm_apply_le _ t₀
    have hdiff_le : ‖(Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)‖ ≤ 1 := by
      calc ‖(Δ.symm b_sph : C0T X) - (Δ.symm a_sph : C0T X)‖
          = dist (Δ.symm b_sph) (Δ.symm a_sph) := by rw [Subtype.dist_eq, dist_eq_norm]
        _ = dist b_sph a_sph := Δ.symm.dist_eq b_sph a_sph
        _ = ‖b_tilde - a_tilde‖ := by rw [Subtype.dist_eq, dist_eq_norm]
        _ ≤ 1 := norm_c0t_le zero_le_one fun y ↦ by
            change ‖b_tilde.1 y - a_tilde.1 y‖ ≤ 1; rcases hdisj y with h0 | h0
            · rw [h0, sub_zero]; exact (norm_apply_le b_tilde y).trans hb_norm
            · rw [h0, zero_sub, norm_neg]; exact (norm_apply_le a_tilde y).trans ha_norm
    have hlt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  by_cases hre : (mu : ℂ).re ≤ 0
  · exact hcase mu hre
  · push Not at hre
    have hneg_re : ((-mu : Circle) : ℂ).re ≤ 0 := by
      rw [Circle.coe_neg, Complex.neg_re]; linarith
    calc tildePhiMap hX hY Δ hX₀ t₀ mu
        = tildePhiMap hX hY Δ hX₀ t₀ (-mu) :=
          (tildePhiMap_neg_and_sigmaMap_neg hX hY Δ hX₀ t₀ mu).1.symm
      _ = phiMap hX hY Δ t₀ := hcase (-mu) hneg_re

/-- Simplified face image identity `Δ(F_{t₀, μ}^X) = F_{φ(t₀), σ^Δ(t₀, μ)}^Y` for `t₀ ∈ X₀`. -/
theorem ballFace_image_eq_phiMap_sigma {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (mu : Circle) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    sphereImg Δ (ballFace X t₀ mu) =
      ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  dsimp only
  have hface := sphereImg_ballFace_eq_tildePhi_sigma hX hY Δ hX₀ t₀ mu
  dsimp only at hface
  rw [hface, tildePhiMap_eq_phiMap hX hY Δ hX₀ ht₀ mu]

/-- `Lemma \ref{l sigmaDelta-1 inverse of sigma delta}` (left inverse):
`σ^{Δ⁻¹}(φ(t₀), σ^Δ(t₀, μ)) = μ` for all `t₀ ∈ X₀` and `μ ∈ 𝕋`. -/
theorem sigmaMap_symm_comp {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (mu : Circle) :
    let hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
    sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu) = mu := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  have hface : ballFace X t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀)
      (sigmaMap hX hY Δ hX₀ t₀ mu)) = ballFace X t₀ mu := by
    calc ballFace X t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀)
          (sigmaMap hX hY Δ hX₀ t₀ mu))
        = ballFace X (phiMap hY hX Δ.symm (phiMap hX hY Δ t₀))
            (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu)) := by
          rw [phiMap_symm_apply]
      _ = sphereImg Δ.symm (ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu)) :=
          (ballFace_image_eq_phiMap_sigma hY hX Δ.symm hY₀ ⟨t₀, ht₀, rfl⟩ _).symm
      _ = sphereImg Δ.symm (sphereImg Δ (ballFace X t₀ mu)) := by
          rw [ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ mu]
      _ = ballFace X t₀ mu := sphereImg_symm_sphereImg Δ (ballFace_subset_sphere t₀ mu)
  exact (eq_of_ballFace_eq_on_isMaximalNonOverlapping hX hX₀ ht₀ ht₀ hface).2

/-- `Lemma \ref{l sigmaDelta-1 inverse of sigma delta}` (right inverse):
`σ^Δ(t₀, σ^{Δ⁻¹}(φ(t₀), ν)) = ν` for all `t₀ ∈ X₀` and `ν ∈ 𝕋`. -/
theorem sigmaMap_comp_symm {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (nu : Circle) :
    let hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
    sigmaMap hX hY Δ hX₀ t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) nu) = nu := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  have hface : ballFace Y (phiMap hX hY Δ t₀)
      (sigmaMap hX hY Δ hX₀ t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) nu)) =
      ballFace Y (phiMap hX hY Δ t₀) nu := by
    calc ballFace Y (phiMap hX hY Δ t₀)
          (sigmaMap hX hY Δ hX₀ t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) nu))
        = sphereImg Δ (ballFace X t₀ (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) nu)) :=
          (ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ _).symm
      _ = sphereImg Δ (ballFace X (phiMap hY hX Δ.symm (phiMap hX hY Δ t₀))
            (sigmaMap hY hX Δ.symm hY₀ (phiMap hX hY Δ t₀) nu)) := by
          rw [phiMap_symm_apply]
      _ = sphereImg Δ (sphereImg Δ.symm (ballFace Y (phiMap hX hY Δ t₀) nu)) := by
          rw [ballFace_image_eq_phiMap_sigma hY hX Δ.symm hY₀ ⟨t₀, ht₀, rfl⟩ nu]
      _ = ballFace Y (phiMap hX hY Δ t₀) nu :=
          sphereImg_symm_sphereImg Δ.symm (ballFace_subset_sphere _ nu)
  exact (eq_of_ballFace_eq_on_isMaximalNonOverlapping hY hY₀ ⟨t₀, ht₀, rfl⟩ ⟨t₀, ht₀, rfl⟩ hface).2

private lemma sigmaMap_dist_le {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (mu₁ mu₂ : Circle) :
    dist (sigmaMap hX hY Δ hX₀ t₀ mu₁) (sigmaMap hX hY Δ hX₀ t₀ mu₂) ≤ dist mu₁ mu₂ := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  obtain ⟨a, ha⟩ := ballFace_nonempty (hfreeX t₀) 1
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (ballFace_subset_sphere t₀ 1 ha)
  have ha_val : a.1 t₀ = 1 := by simpa using (mem_ballFace_iff.mp ha).2
  have ha_le : ‖a‖ ≤ 1 := ha_norm.le
  let a₁ : C0T X := (mu₁ : ℂ) • a
  let a₂ : C0T X := (mu₂ : ℂ) • a
  have ha₁_mem : a₁ ∈ ballFace X t₀ mu₁ := mem_ballFace_iff.mpr
    ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Circle.norm_coe, one_mul]; exact ha_le),
      by simp [a₁, ha_val]⟩
  have ha₂_mem : a₂ ∈ ballFace X t₀ mu₂ := mem_ballFace_iff.mpr
    ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Circle.norm_coe, one_mul]; exact ha_le),
      by simp [a₂, ha_val]⟩
  let s₁ : Metric.sphere (0 : C0T X) 1 := ⟨a₁, ballFace_subset_sphere t₀ mu₁ ha₁_mem⟩
  let s₂ : Metric.sphere (0 : C0T X) 1 := ⟨a₂, ballFace_subset_sphere t₀ mu₂ ha₂_mem⟩
  have hΔ₁ : (Δ s₁ : C0T Y) ∈ ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu₁) := by
    rw [← ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ mu₁]
    exact sphereImg_apply_mem Δ ha₁_mem
  have hΔ₂ : (Δ s₂ : C0T Y) ∈ ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ mu₂) := by
    rw [← ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ mu₂]
    exact sphereImg_apply_mem Δ ha₂_mem
  change dist ((sigmaMap hX hY Δ hX₀ t₀ mu₁ : Circle) : ℂ)
      ((sigmaMap hX hY Δ hX₀ t₀ mu₂ : Circle) : ℂ) ≤ dist mu₁ mu₂
  rw [dist_eq_norm, ← (mem_ballFace_iff.mp hΔ₁).2, ← (mem_ballFace_iff.mp hΔ₂).2]
  change ‖((Δ s₁ : C0T Y) - (Δ s₂ : C0T Y)).1 (phiMap hX hY Δ t₀)‖ ≤ dist mu₁ mu₂
  calc ‖((Δ s₁ : C0T Y) - (Δ s₂ : C0T Y)).1 (phiMap hX hY Δ t₀)‖
      ≤ ‖(Δ s₁ : C0T Y) - (Δ s₂ : C0T Y)‖ := norm_apply_le _ _
    _ = dist (Δ s₁) (Δ s₂) := by rw [Subtype.dist_eq, dist_eq_norm]
    _ = dist s₁ s₂ := Δ.dist_eq s₁ s₂
    _ = ‖a₁ - a₂‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    _ = ‖((mu₁ : ℂ) - (mu₂ : ℂ)) • a‖ := by rw [sub_smul]
    _ = ‖(mu₁ : ℂ) - (mu₂ : ℂ)‖ * ‖a‖ := norm_smul _ _
    _ = dist mu₁ mu₂ := by rw [ha_norm, mul_one, ← dist_eq_norm]; rfl

/-- `Lemma \ref{l sigmat0 dot is an isometry}`: for each `t₀ ∈ X₀`, `σ^Δ(t₀, ·) : 𝕋 ≃ᵢ 𝕋` is a
surjective isometry of the unit circle. -/
noncomputable def sigmaCircleIsometry {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) : Circle ≃ᵢ Circle where
  toFun := sigmaMap hX hY Δ hX₀ t₀
  invFun := sigmaMap hY hX Δ.symm
    (phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀) (phiMap hX hY Δ t₀)
  left_inv := sigmaMap_symm_comp hX hY Δ hX₀ ht₀
  right_inv := sigmaMap_comp_symm hX hY Δ hX₀ ht₀
  isometry_toFun := isometry_iff_dist_eq.mpr fun mu₁ mu₂ ↦ le_antisymm
    (sigmaMap_dist_le hX hY Δ hX₀ ht₀ mu₁ mu₂)
    (by
      have hle := sigmaMap_dist_le hY hX Δ.symm
        (phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀) ⟨t₀, ht₀, rfl⟩
        (sigmaMap hX hY Δ hX₀ t₀ mu₁) (sigmaMap hX hY Δ hX₀ t₀ mu₂)
      rwa [sigmaMap_symm_comp hX hY Δ hX₀ ht₀, sigmaMap_symm_comp hX hY Δ hX₀ ht₀] at hle)

private def circleToSphere : Circle ≃ᵢ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩
  invFun z := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- Dichotomy (`\eqref{eq sigma t0 is identity or conjugation}`) for `σ^Δ(t₀, ·)`: for each
`t₀ ∈ X₀`, either `σ^Δ(t₀, μ) = σ^Δ(t₀, 1) * μ` for all `μ ∈ 𝕋`, or
`σ^Δ(t₀, μ) = σ^Δ(t₀, 1) * μ⁻¹` for all `μ ∈ 𝕋`. -/
theorem sigmaMap_circle_dichotomy {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) :
    (∀ mu : Circle, sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu) ∨
      (∀ mu : Circle, sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu⁻¹) := by
  let α : Metric.sphere (0 : ℂ) 1 ≃ᵢ Metric.sphere (0 : ℂ) 1 :=
    circleToSphere.symm.trans ((sigmaCircleIsometry hX hY Δ hX₀ ht₀).trans circleToSphere)
  have hα (z : Circle) : ((α (circleToSphere z) : Metric.sphere (0 : ℂ) 1) : ℂ) =
      (sigmaMap hX hY Δ hX₀ t₀ z : ℂ) := by
    dsimp only [α]
    rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
    rfl
  have hcircle (z : Circle) : ((circleToSphere z : Metric.sphere (0 : ℂ) 1) : ℂ) = (z : ℂ) := rfl
  have h1 : (⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ : Metric.sphere (0 : ℂ) 1) =
      circleToSphere 1 := Subtype.ext rfl
  rcases circle_isometryEquiv_dichotomy α with hlin | hconj
  · left; intro mu
    have h := hlin (circleToSphere mu)
    rw [hα mu, h1, hα 1, hcircle mu] at h
    exact Subtype.ext h
  · right; intro mu
    have h := hconj (circleToSphere mu)
    rw [hα mu, h1, hα 1, hcircle mu, Complex.star_def, ← Circle.coe_inv_eq_conj mu] at h
    exact Subtype.ext h

/-- The complex-linear orbit slice `X₀⁺ = {t₀ ∈ X₀ : ∀ μ, σ^Δ(t₀, μ) = σ^Δ(t₀, 1) * μ}`. -/
def plusOrbitSlice {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀) : Set X :=
  {t₀ ∈ X₀ | ∀ mu : Circle, sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu}

/-- Membership characterization for `plusOrbitSlice`. -/
@[simp]
theorem mem_plusOrbitSlice_iff {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} :
    t₀ ∈ plusOrbitSlice hX hY Δ hX₀ ↔
      t₀ ∈ X₀ ∧ ∀ mu : Circle,
        sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu :=
  Iff.rfl

/-- The conjugate-linear orbit slice `X₀⁻ = {t₀ ∈ X₀ : ∀ μ, σ^Δ(t₀, μ) = σ^Δ(t₀, 1) * μ⁻¹}`. -/
def minusOrbitSlice {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀) : Set X :=
  {t₀ ∈ X₀ | ∀ mu : Circle, sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu⁻¹}

/-- Membership characterization for `minusOrbitSlice`. -/
@[simp]
theorem mem_minusOrbitSlice_iff {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} :
    t₀ ∈ minusOrbitSlice hX hY Δ hX₀ ↔
      t₀ ∈ X₀ ∧ ∀ mu : Circle,
        sigmaMap hX hY Δ hX₀ t₀ mu = sigmaMap hX hY Δ hX₀ t₀ 1 * mu⁻¹ :=
  Iff.rfl

/-- `X₀⁺` and `X₀⁻` are disjoint and cover `X₀`. -/
theorem plusOrbitSlice_union_minusOrbitSlice {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀) :
    plusOrbitSlice hX hY Δ hX₀ ∪ minusOrbitSlice hX hY Δ hX₀ = X₀ ∧
      Disjoint (plusOrbitSlice hX hY Δ hX₀) (minusOrbitSlice hX hY Δ hX₀) := by
  refine ⟨Set.Subset.antisymm (fun t₀ h ↦ h.elim (fun hp ↦ hp.1) (fun hm ↦ hm.1))
    fun t₀ ht₀ ↦ ?_, Set.disjoint_left.mpr fun t₀ hp hm ↦ ?_⟩
  · exact (sigmaMap_circle_dichotomy hX hY Δ hX₀ ht₀).elim
      (fun h ↦ Or.inl ⟨ht₀, h⟩) (fun h ↦ Or.inr ⟨ht₀, h⟩)
  · let lamI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    have heq := (hp.2 lamI).symm.trans (hm.2 lamI)
    have hI := mul_left_cancel₀ (sigmaMap hX hY Δ hX₀ t₀ 1).coe_ne_zero (congrArg Subtype.val heq)
    rw [Circle.coe_inv_eq_conj] at hI
    have hI' : Complex.I = -Complex.I := by simpa [lamI] using hI
    simp [Complex.ext_iff] at hI'; norm_num at hI'

end SigmaMapAndDichotomy

end Papers.arxiv_2110_11120
