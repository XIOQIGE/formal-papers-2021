module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Aiolfi, Leonardo Bonorino, Jaime
   Ripoll, Marc Soret, Marina Ville, "A Moser/Bernstein type theorem in a Lie group with a left
   invariant metric under a gradient decay condition", arXiv:2108.02844,
   https://arxiv.org/abs/2108.02844, DOI: https://doi.org/10.1007/s00013-022-01728-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import Papers.arxiv_2108_02844.Defs
public import Papers.arxiv_2108_02844.GradientEstimate
public import Papers.arxiv_2108_02844.HyperbolicGroup
public import Papers.arxiv_2108_02844.HyperbolicTheorem

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Necessity of Additive-Constant Invariance in Theorem 1 and Corollary 1

This module constructs a geometric local comparison PDE `bumpSheafPDE` on hyperbolic space
(`HypSpace 1` and, via `hypToUpperIso 1`, on `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` = `ℍ²`)
that fails `IsAddConstInvariantPDE`, together with a smooth non-constant entire solution `u₀` whose
radial gradient decays fast enough that `e^R * sup_{S_R(o)} ‖∇ u₀‖ → 0` as `R → ∞`.

This establishes that `IsAddConstInvariantPDE P` cannot be dropped from Theorem 1 (`\label{hyp}`,
`theorem1_hypSpace` and `theorem1_upperHalfSpace`) or Corollary 1 (`\label{mt}`,
`eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`).

## Main declarations

* `Papers.arxiv_2108_02844.counterexample_theorem1_hypSpace_without_addConstInvariant`:
  disproof on `HypSpace 1` for Theorem 1 without `IsAddConstInvariantPDE`.
* `Papers.arxiv_2108_02844.counterexample_theorem1_upperHalfSpace_without_addConstInvariant`:
  disproof on `ℍ²` for Theorem 1 without `IsAddConstInvariantPDE`.
* `Papers.arxiv_2108_02844.counterexample_corollary1_without_addConstInvariant`:
  disproof on `ℍ²` for Corollary 1 without `IsAddConstInvariantPDE`.
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section
namespace Papers.arxiv_2108_02844
open scoped Papers.arxiv_2108_02844

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. The Hyperbolic Bump Sheaf PDE on `HypSpace m` -/

private def hypBump {m : ℕ} (z p : HypSpace m) : ℝ := (Real.cosh (hypDist z p))⁻¹ ^ 2

private def bumpSheafPDE (m : ℕ) : ScalarPDE (HypSpace m) where
  IsSolution Ω u := ∀ x ∈ Ω, ∃ U : Set (HypSpace m), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
    ∃ z : HypSpace m, ∀ p ∈ U, u p = hypBump z p

private theorem lorentzForm_sub_left' {m : ℕ} (a b c : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    lorentzForm (a - b) c = lorentzForm a c - lorentzForm b c := by
  simp only [lorentzForm_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

private theorem continuous_hypBump {m : ℕ} (z : HypSpace m) : Continuous (hypBump z) := by
  have hc : Continuous (fun p : HypSpace m ↦ hypTime z.ofWithMetric * hypTime p.ofWithMetric -
      ⟪z.ofWithMetric, p.ofWithMetric⟫_ℝ) :=
    (continuous_const.mul (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric)).sub
      (continuous_const.inner WithMetric.continuous_ofWithMetric)
  rw [show hypBump z = fun p ↦ (hypTime z.ofWithMetric * hypTime p.ofWithMetric -
      ⟪z.ofWithMetric, p.ofWithMetric⟫_ℝ)⁻¹ ^ 2 from funext fun p ↦ by
    simp only [hypBump, cosh_hypDist_eq]]
  refine (hc.inv₀ fun p ↦ ?_).pow 2
  rw [← cosh_hypDist_eq]; exact (Real.cosh_pos _).ne'

private theorem isLocal_bumpSheafPDE (m : ℕ) : IsLocalScalarPDE (bumpSheafPDE m) := by
  rw [isLocalScalarPDE_iff]; intro U V u hU hUV hu x hx
  obtain ⟨W, hW, hxW, _, z, hz⟩ := hu x (hUV hx)
  exact ⟨U ∩ W, hU.inter hW, ⟨hx, hxW⟩, inter_subset_left, z, fun p hp ↦ hz p hp.2⟩

private theorem isGeometric_bumpSheafPDE (m : ℕ) : IsGeometricPDE (𝓡 (m + 1)) (bumpSheafPDE m) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  rw [isGeometricPDE_iff]; intro Ω u hu φ x hx
  obtain ⟨W, hW, hφxW, hWΩ, z, hz⟩ := hu (φ x) hx
  refine ⟨φ ⁻¹' W, hW.preimage φ.toDiffeomorph.continuous, hφxW, preimage_mono hWΩ,
    φ.symm z, fun p hp ↦ ?_⟩
  have hdist : hypDist (φ.symm z) p = hypDist z (φ p) := by
    have hd := (IsometryClass.isometry φ).dist_eq (φ.symm z) p
    rw [φ.apply_symm_apply z] at hd; simpa only [hypDist_eq_dist] using hd.symm
  simp only [Function.comp_apply, hz (φ p) hp, hypBump, hdist]

/-! ### 2. Germ Uniqueness and Comparison Principle for `bumpSheafPDE` -/

private theorem eq_of_hypBump_eqOn {m : ℕ} {U : Set (HypSpace m)} {x z₁ z₂ : HypSpace m}
    (hU : IsOpen U) (hxU : x ∈ U) (h : ∀ y ∈ U, hypBump z₁ y = hypBump z₂ y) : z₁ = z₂ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let B : LorentzGroup m := (LorentzGroup.boostTo x.ofWithMetric)⁻¹
  let w : ℝ × E := B (hypLift z₂.ofWithMetric) - B (hypLift z₁.ofWithMetric)
  have hlor : ∀ y ∈ U, lorentzForm w (hypLift (B • y).ofWithMetric) = 0 := fun y hy ↦ by
    have hinv : (Real.cosh (hypDist z₁ y))⁻¹ = (Real.cosh (hypDist z₂ y))⁻¹ :=
      (sq_eq_sq₀ (inv_pos.mpr (Real.cosh_pos _)).le
        (inv_pos.mpr (Real.cosh_pos _)).le).mp (h y hy)
    have hcosh : Real.cosh (hypDist z₁ y) = Real.cosh (hypDist z₂ y) := inv_injective hinv
    rw [cosh_hypDist, cosh_hypDist, neg_inj] at hcosh
    have hB := (B.map_lorentzForm (hypLift z₁.ofWithMetric) (hypLift y.ofWithMetric)).trans
      (hcosh.trans (B.map_lorentzForm (hypLift z₂.ofWithMetric) (hypLift y.ofWithMetric)).symm)
    rw [← LorentzGroup.hypLift_smul B y] at hB
    dsimp only [w]; rw [lorentzForm_sub_left', sub_eq_zero, hB]
  have hBx : B • x = hypOrigin m := by
    change (LorentzGroup.boostTo x.ofWithMetric)⁻¹ • x = hypOrigin m
    rw [← hypCenterIsom_symm_apply]; nth_rw 2 [← hypCenterIsom_hypOrigin_apply x]
    exact (hypCenterIsom x).symm_apply_apply _
  have hw1 : w.1 = 0 := by
    have h0 := hlor x hxU
    rw [hBx, ofWithMetric_hypOrigin, hypLift_zero, lorentzForm_apply] at h0
    simpa only [inner_zero_right, mul_one, zero_sub, neg_eq_zero] using h0
  have hw2 : w.2 = 0 := by
    ext i
    let θ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single i 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let γ : ℝ → HypSpace m := fun t ↦ hypCenterIsom x (hypPolarOrigin t θ)
    have hγ_cont : Continuous γ :=
      (hypCenterIsom x).toDiffeomorph.continuous.comp
        (Continuous.comp (contMDiff_hypPolarAt (hypOrigin m)).continuous
          (continuous_id.prodMk (continuous_const (y := θ))) |>.congr fun t ↦ by simp)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds (show γ 0 ∈ U by simpa [γ] using hxU)))
    have ht_pos : 0 < δ / 2 := half_pos hδ_pos
    have hγt : γ (δ / 2) ∈ U := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
    have hBγt : B • γ (δ / 2) = hypPolarOrigin (δ / 2) θ := by
      rw [← hypCenterIsom_symm_apply]; exact (hypCenterIsom x).symm_apply_apply _
    have ht_eq := hlor (γ (δ / 2)) hγt
    rw [hBγt, hypLift_hypPolarOrigin, lorentzForm_apply, hw1, zero_mul, sub_zero,
      inner_smul_right, show (θ : E) = EuclideanSpace.single i 1 from rfl,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul] at ht_eq
    exact (mul_eq_zero.mp ht_eq).resolve_left (Real.sinh_pos_iff.mpr ht_pos).ne'
  have hLeq : hypLift z₁.ofWithMetric = hypLift z₂.ofWithMetric :=
    B.toLinearEquiv.injective (sub_eq_zero.mp (Prod.ext hw1 hw2)).symm
  have h2 := congrArg Prod.snd hLeq
  simp only [hypLift_snd] at h2
  exact WithMetric.ofWithMetric_injective h2

private theorem exists_hypBump_eqOn_connectedComponentIn {m : ℕ} {Ω : Set (HypSpace m)}
    (hΩ : IsOpen Ω) {u : HypSpace m → ℝ} (hu : (bumpSheafPDE m).IsSolution Ω u)
    {y₀ : HypSpace m} (hy₀ : y₀ ∈ Ω) :
    ∃ z : HypSpace m, ∀ p ∈ connectedComponentIn Ω y₀, u p = hypBump z p := by
  let C : Set (HypSpace m) := connectedComponentIn Ω y₀
  have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen (I := 𝓡 (m + 1)) hΩ y₀
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω y₀
  obtain ⟨U₀, hU₀, hy₀U₀, _, z, hz⟩ := hu y₀ hy₀
  let S : Set (HypSpace m) :=
    {p ∈ C | ∃ V : Set (HypSpace m), IsOpen V ∧ p ∈ V ∧ V ⊆ C ∧ ∀ q ∈ V, u q = hypBump z q}
  have hy₀S : y₀ ∈ S := ⟨mem_connectedComponentIn hy₀, C ∩ U₀, hC_open.inter hU₀,
    ⟨mem_connectedComponentIn hy₀, hy₀U₀⟩, inter_subset_left, fun q hq ↦ hz q hq.2⟩
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun p ⟨_, V, hV, hpV, hVC, hVz⟩ ↦
    mem_of_superset (hV.mem_nhds hpV) fun q hqV ↦ ⟨hVC hqV, V, hV, hqV, hVC, hVz⟩
  have hCS_open : IsOpen (C \ S) := isOpen_iff_mem_nhds.mpr fun p ⟨hpC, hpS⟩ ↦ by
    obtain ⟨W, hW, hpW, _, z', hz'⟩ := hu p (hC_sub hpC)
    refine mem_of_superset ((hC_open.inter hW).mem_nhds ⟨hpC, hpW⟩) fun q hq ↦ ⟨hq.1, ?_⟩
    rintro ⟨_, V, hV, hqV, _, hVz⟩
    have hz_eq : z = z' := eq_of_hypBump_eqOn (hV.inter hW) ⟨hqV, hq.2⟩ fun r hr ↦ by
      rw [← hVz r hr.1, hz' r hr.2]
    subst hz_eq
    exact hpS ⟨hpC, C ∩ W, hC_open.inter hW, ⟨hpC, hpW⟩, inter_subset_left,
      fun r hr ↦ hz' r hr.2⟩
  refine ⟨z, fun p hpC ↦ ?_⟩
  by_cases hpS : p ∈ S
  · obtain ⟨_, V, _, hpV, _, hVz⟩ := hpS; exact hVz p hpV
  · exfalso
    obtain ⟨q, _, hqS, _, hqnotS⟩ := isPreconnected_connectedComponentIn (F := Ω) (x := y₀)
      S (C \ S) hS_open hCS_open
      (fun q hqC ↦ by by_cases hqS : q ∈ S <;> [exact Or.inl hqS; exact Or.inr ⟨hqC, hqS⟩])
      ⟨y₀, mem_connectedComponentIn hy₀, hy₀S⟩ ⟨p, hpC, hpC, hpS⟩
    exact hqnotS hqS

private theorem not_isLocalMin_lorentzForm_diff {m : ℕ} {z₁ z₂ p₀ : HypSpace m} (hne : z₁ ≠ z₂)
    {r : ℝ} (hr : 0 < r) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    ¬ ∀ q ∈ Metric.ball p₀ r,
      lorentzForm (hypLift z₂.ofWithMetric - hypLift z₁.ofWithMetric) (hypLift p₀.ofWithMetric) ≤
        lorentzForm (hypLift z₂.ofWithMetric - hypLift z₁.ofWithMetric)
          (hypLift q.ofWithMetric) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  dsimp only; intro hmin
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let B : LorentzGroup m := (LorentzGroup.boostTo p₀.ofWithMetric)⁻¹
  let w' : ℝ × E := B (hypLift z₂.ofWithMetric) - B (hypLift z₁.ofWithMetric)
  have hw'2 : w'.2 ≠ 0 := fun hzero ↦ hne <| by
    have heq : (B • z₂).ofWithMetric = (B • z₁).ofWithMetric := by
      simpa only [w', Prod.snd_sub, LorentzGroup.ofWithMetric_smul] using sub_eq_zero.mp hzero
    simpa using (congrArg (fun q ↦ B⁻¹ • q) (WithMetric.ofWithMetric_injective heq)).symm
  have hnorm_pos : 0 < ‖w'.2‖ := norm_pos_iff.mpr hw'2
  let θ : Metric.sphere (0 : E) 1 := ⟨-(‖w'.2‖⁻¹ • w'.2), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']⟩
  let γ : ℝ → HypSpace m := fun t ↦ hypCenterIsom p₀ (hypPolarOrigin t θ)
  let L : HypSpace m → ℝ := fun q ↦
    lorentzForm (hypLift z₂.ofWithMetric - hypLift z₁.ofWithMetric) (hypLift q.ofWithMetric)
  have hL_eq : ∀ t : ℝ, L (γ t) = -w'.1 * Real.cosh t - ‖w'.2‖ * Real.sinh t := fun t ↦ by
    have hBγ : B • γ t = hypPolarOrigin t θ := by
      rw [← hypCenterIsom_symm_apply]; exact (hypCenterIsom p₀).symm_apply_apply _
    have hform : L (γ t) = lorentzForm w' (hypLift (B • γ t).ofWithMetric) := by
      dsimp only [L, w']
      rw [LorentzGroup.hypLift_smul B (γ t), lorentzForm_sub_left', lorentzForm_sub_left',
        B.map_lorentzForm, B.map_lorentzForm]
    rw [hform, hBγ, hypLift_hypPolarOrigin, lorentzForm_apply]
    have hinner : ⟪w'.2, Real.sinh t • (θ : E)⟫_ℝ = -‖w'.2‖ * Real.sinh t := by
      change ⟪w'.2, Real.sinh t • -(‖w'.2‖⁻¹ • w'.2)⟫_ℝ = _
      rw [inner_smul_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]; ring
    rw [hinner]; ring
  have hderiv : HasDerivAt (L ∘ γ) (-‖w'.2‖) 0 := by
    rw [show (L ∘ γ) = fun t ↦ -w'.1 * Real.cosh t - ‖w'.2‖ * Real.sinh t from funext hL_eq]
    simpa [Real.sinh_zero,
      Real.cosh_zero] using ((Real.hasDerivAt_cosh 0).const_mul (-w'.1)).fun_sub
      ((Real.hasDerivAt_sinh 0).const_mul ‖w'.2‖)
  obtain ⟨t, ht_neg, ht_Ioo⟩ := ((hderiv.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (by linarith : -‖w'.2‖ < 0))).and (Ioo_mem_nhdsGT hr)).exists
  have hlt : L (γ t) < L p₀ := by
    have hγ0 : γ 0 = p₀ := by simp [γ]
    rw [← hγ0]
    have hmul := mul_lt_mul_of_pos_left (show t⁻¹ * (L (γ t) - L (γ 0)) < 0 by simpa using ht_neg)
      ht_Ioo.1
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_Ioo.1.ne', one_mul] at hmul; linarith
  have hmem : γ t ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, dist_comm, hypDist_eq_dist,
      show γ t = hypPolarAt p₀ t θ from (hypPolarAt_eq_hypCenterIsom p₀ t θ).symm,
      hypDist_hypPolarAt ht_Ioo.1.le]
    exact ht_Ioo.2
  exact absurd (hmin (γ t) hmem) (not_le_of_gt hlt)

private theorem hasComparisonPrinciple_bumpSheafPDE (m : ℕ) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    HasComparisonPrinciple (bumpSheafPDE m) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  have _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  have _ : ProperSpace (HypSpace m) := properSpace_of_completeSpace (I := 𝓡 (m + 1))
  dsimp only; rw [hasComparisonPrinciple_iff]
  intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y₀ hy₀
  let C : Set (HypSpace m) := connectedComponentIn Ω y₀
  have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen (I := 𝓡 (m + 1)) hΩ_open y₀
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω y₀
  obtain ⟨z₁, hz₁⟩ := exists_hypBump_eqOn_connectedComponentIn hΩ_open hu hy₀
  obtain ⟨z₂, hz₂⟩ := exists_hypBump_eqOn_connectedComponentIn hΩ_open hv hy₀
  by_contra hlt; push Not at hlt
  rw [hz₁ y₀ (mem_connectedComponentIn hy₀), hz₂ y₀ (mem_connectedComponentIn hy₀)] at hlt
  have hne : z₁ ≠ z₂ := by rintro rfl; exact lt_irrefl _ hlt
  let L : HypSpace m → ℝ := fun p ↦
    lorentzForm (hypLift z₂.ofWithMetric - hypLift z₁.ofWithMetric) (hypLift p.ofWithMetric)
  have hL_lt_iff : ∀ p, L p < 0 ↔ hypBump z₂ p < hypBump z₁ p := fun p ↦ by
    have hL_eq : L p = Real.cosh (hypDist z₁ p) - Real.cosh (hypDist z₂ p) := by
      dsimp only [L]; rw [lorentzForm_sub_left', cosh_hypDist, cosh_hypDist]; ring
    rw [hL_eq, sub_lt_zero]
    have hc₁ : 0 < Real.cosh (hypDist z₁ p) := Real.cosh_pos _
    have hc₂ : 0 < Real.cosh (hypDist z₂ p) := Real.cosh_pos _
    exact ⟨fun h ↦ (sq_lt_sq₀ (inv_pos.mpr hc₂).le (inv_pos.mpr hc₁).le).mpr
        (inv_strictAnti₀ hc₁ h),
      fun h ↦ (inv_lt_inv₀ hc₂ hc₁).mp
        ((sq_lt_sq₀ (inv_pos.mpr hc₂).le (inv_pos.mpr hc₁).le).mp h)⟩
  have hL_cont : Continuous L := by
    rw [show L = fun p : HypSpace m ↦ ⟪z₂.ofWithMetric - z₁.ofWithMetric, p.ofWithMetric⟫_ℝ -
        (hypTime z₂.ofWithMetric - hypTime z₁.ofWithMetric) * hypTime p.ofWithMetric from
      funext fun p ↦ by
        dsimp only [L]; rw [lorentzForm_sub_left', lorentzForm_apply, lorentzForm_apply]
        simp only [hypLift_fst, hypLift_snd, inner_sub_left]; ring]
    exact (continuous_const.inner WithMetric.continuous_ofWithMetric).sub
      (continuous_const.mul (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric))
  let U₁ : Set (HypSpace m) := {p ∈ C | L p < 0}
  have hU₁_sub_C : U₁ ⊆ C := fun _ h ↦ h.1
  have hy₀_U₁ : y₀ ∈ U₁ := ⟨mem_connectedComponentIn hy₀, (hL_lt_iff y₀).mpr hlt⟩
  obtain ⟨p₀, hp₀_clos, hp₀_min⟩ :=
    (hΩ_bdd.subset (hU₁_sub_C.trans hC_sub)).isCompact_closure.exists_isMinOn
      ⟨y₀, subset_closure hy₀_U₁⟩ hL_cont.continuousOn
  have hp₀_lt : L p₀ < 0 :=
    lt_of_le_of_lt (hp₀_min (subset_closure hy₀_U₁)) ((hL_lt_iff y₀).mpr hlt)
  have hp₀_U₁ : p₀ ∈ U₁ := by
    by_cases hp₀_C : p₀ ∈ C
    · exact ⟨hp₀_C, hp₀_lt⟩
    · exfalso
      have hp₀_not_Ω : p₀ ∉ Ω := fun hp₀Ω ↦ by
        obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp (closure_mono hU₁_sub_C hp₀_clos) _
          (isOpen_connectedComponentIn_of_isOpen (I := 𝓡 (m + 1)) hΩ_open p₀)
          (mem_connectedComponentIn hp₀Ω)
        have heq : connectedComponentIn Ω p₀ = C :=
          (connectedComponentIn_eq hq1).trans (connectedComponentIn_eq hq2).symm
        exact hp₀_C (heq ▸ mem_connectedComponentIn hp₀Ω)
      obtain ⟨seq, hseq_U₁, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hp₀_clos
      have hleaves : LeavesCompactSubsets Ω seq := leavesCompactSubsets_of_tendsto_notMem
        (fun k ↦ hC_sub (hseq_U₁ k).1) hp₀_not_Ω hseq_tend
      have hdiff_tend : Tendsto (fun k ↦ u (seq k) - v (seq k)) atTop
          (𝓝 (hypBump z₁ p₀ - hypBump z₂ p₀)) := by
        rw [show (fun k ↦ u (seq k) - v (seq k)) = fun k ↦ hypBump z₁ (seq k) - hypBump z₂ (seq k)
          from funext fun k ↦ by rw [hz₁ (seq k) (hseq_U₁ k).1, hz₂ (seq k) (hseq_U₁ k).1]]
        exact ((continuous_hypBump z₁).sub (continuous_hypBump z₂)).continuousAt.tendsto.comp
          hseq_tend
      have hdiff_nonpos : hypBump z₁ p₀ - hypBump z₂ p₀ ≤ 0 := by
        by_contra hpos; push Not at hpos
        obtain ⟨k, hk1, hk2⟩ := ((limsup_coe_ereal_nonpos_iff.mp (hbdry seq hleaves))
          ((hypBump z₁ p₀ - hypBump z₂ p₀) / 2) (half_pos hpos)).and
          (hdiff_tend.eventually (lt_mem_nhds (half_lt_self hpos))) |>.exists
        linarith
      exact (by linarith : ¬ hypBump z₂ p₀ < hypBump z₁ p₀) ((hL_lt_iff p₀).mp hp₀_lt)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (hC_open.inter (isOpen_lt hL_cont continuous_const)) p₀ hp₀_U₁
  exact not_isLocalMin_lorentzForm_diff hne hr_pos fun q hq ↦ hp₀_min (subset_closure (hr_sub hq))

private theorem not_isAddConstInvariant_bumpSheafPDE (m : ℕ) :
    ¬ IsAddConstInvariantPDE (bumpSheafPDE m) := by
  intro hadd
  have hu : (bumpSheafPDE m).IsSolution univ (hypBump (hypOrigin m)) := fun x _ ↦
    ⟨univ, isOpen_univ, mem_univ x, Subset.rfl, hypOrigin m, fun _ _ ↦ rfl⟩
  obtain ⟨U, _, h0U, _, z, hz⟩ := isAddConstInvariantPDE_iff.mp hadd 1 hu (hypOrigin m) (mem_univ _)
  have hval := hz (hypOrigin m) h0U; dsimp only at hval
  rw [show hypBump (hypOrigin m) (hypOrigin m) = 1 by
    simp [hypBump, hypDist_self, Real.cosh_zero]] at hval
  have hle : hypBump z (hypOrigin m) ≤ 1 := by
    dsimp only [hypBump]
    have hinv : (Real.cosh (hypDist z (hypOrigin m)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    nlinarith [inv_nonneg.mpr (Real.cosh_pos (hypDist z (hypOrigin m))).le]
  linarith

/-! ### 3. Explicit Solution `u₀ = hypBump (hypOrigin m)` and Rapid Gradient Decay -/

private def bumpOriginSol (m : ℕ) (p : HypSpace m) : ℝ := hypBump (hypOrigin m) p

private theorem bumpOriginSol_eq {m : ℕ} (p : HypSpace m) :
    bumpOriginSol m p = (1 + ‖p.ofWithMetric‖ ^ 2)⁻¹ := by
  have hch : Real.cosh (hypDist (hypOrigin m) p) = hypTime p.ofWithMetric := by
    rw [cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul, inner_zero_left, sub_zero]
  rw [bumpOriginSol, hypBump, hch, inv_pow, hypTime_sq]

private theorem contMDiff_bumpOriginSol (m : ℕ) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 (bumpOriginSol m) := by
  rw [show bumpOriginSol m =
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 + ‖x‖ ^ 2)⁻¹) ∘ WithMetric.ofWithMetric from
    funext bumpOriginSol_eq]
  exact (((contDiff_const.add (contDiff_id.norm_sq ℝ)).inv fun x ↦ by
    positivity).contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le le_top

private theorem isSolution_bumpOriginSol (m : ℕ) :
    (bumpSheafPDE m).IsSolution univ (bumpOriginSol m) := fun x _ ↦
  ⟨univ, isOpen_univ, mem_univ x, Subset.rfl, hypOrigin m, fun _ _ ↦ rfl⟩

private theorem not_const_bumpOriginSol (m : ℕ) :
    ¬ ∃ c : ℝ, ∀ x : HypSpace m, bumpOriginSol m x = c := by
  rintro ⟨c, hc⟩
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : bumpOriginSol m (hypOrigin m) = 1 := by
    simp [bumpOriginSol, hypBump, hypDist_self, Real.cosh_zero]
  have h1 : bumpOriginSol m (hypPolarOrigin 1 θ₀) = (Real.cosh 1)⁻¹ ^ 2 := by
    simp [bumpOriginSol, hypBump, hypDist_hypOrigin_hypPolarOrigin zero_le_one]
  have hlt : (Real.cosh 1)⁻¹ ^ 2 < 1 := by
    have hch1 : 1 < Real.cosh 1 := by
      have hsq : 1 < Real.cosh 1 ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq 1, sq_pos_of_pos (Real.sinh_pos_iff.mpr one_pos)]
      nlinarith [Real.cosh_pos 1]
    have hinv : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hch1
    nlinarith [inv_pos.mpr (Real.cosh_pos 1)]
  linarith [hc (hypOrigin m), hc (hypPolarOrigin 1 θ₀)]

private theorem norm_mgradient_bumpOriginSol {m : ℕ} {R : ℝ} (hR : 0 < R)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖mgradient (𝓡 (m + 1)) (bumpOriginSol m) (hypPolarOrigin R θ)‖ =
      2 * Real.sinh R / Real.cosh R ^ 3 := by
  have hrad_fn : (fun t : ℝ ↦ bumpOriginSol m (hypPolarAt (hypOrigin m) t θ)) =
      fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹ := funext fun t ↦ by
    rw [hypPolarAt_hypOrigin, bumpOriginSol_eq, ← hypTime_sq, hypTime_hypPolarOrigin]
  have hrad_deriv : HasDerivAt (fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹)
      (-2 * Real.sinh R / Real.cosh R ^ 3) R := by
    have hch_ne : Real.cosh R ≠ 0 := (Real.cosh_pos R).ne'
    convert ((Real.hasDerivAt_cosh R).fun_pow 2).fun_inv (pow_ne_zero 2 hch_ne) using 1
    field_simp [hch_ne]; ring
  have hsph_fn : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      bumpOriginSol m (hypPolarAt (hypOrigin m) R q)) = fun _ ↦ (Real.cosh R ^ 2)⁻¹ :=
    funext fun q ↦ by
      rw [hypPolarAt_hypOrigin, bumpOriginSol_eq, ← hypTime_sq, hypTime_hypPolarOrigin]
  have hsph_grad : mgradient (𝓡 m)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        bumpOriginSol m (hypPolarAt (hypOrigin m) R q)) θ = 0 := by
    rw [hsph_fn, mgradient_eq_zero_iff]
    ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
  have hsq := norm_sq_mgradient_hypPolarAt (x₀ := hypOrigin m) hR θ
    ((contMDiff_bumpOriginSol m).mdifferentiableAt (by simp))
  rw [hypPolarAt_hypOrigin, hrad_fn, hrad_deriv.deriv, hsph_grad, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero] at hsq
  have hsq' : ‖mgradient (𝓡 (m + 1)) (bumpOriginSol m) (hypPolarOrigin R θ)‖ ^ 2 =
      (2 * Real.sinh R / Real.cosh R ^ 3) ^ 2 := by rw [hsq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg two_pos.le
    (Real.sinh_pos_iff.mpr hR).le) (pow_nonneg (Real.cosh_pos R).le 3))).mp hsq'

private theorem supNormGrad_sphere_bumpOriginSol {m : ℕ} {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    supNormGrad (𝓡 (m + 1)) (Metric.sphere (hypOrigin m) R) (bumpOriginSol m) =
      2 * Real.sinh R / Real.cosh R ^ 3 := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  dsimp only
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp₀ : hypPolarOrigin R θ₀ ∈ Metric.sphere (hypOrigin m) R := by
    rw [Metric.mem_sphere, dist_comm, hypDist_eq_dist, hypDist_hypOrigin_hypPolarOrigin hR.le]
  have hpt : ∀ p ∈ Metric.sphere (hypOrigin m) R,
      ‖mgradient (𝓡 (m + 1)) (bumpOriginSol m) p‖ = 2 * Real.sinh R / Real.cosh R ^ 3 := by
    intro p hp
    have hp_dist : hypDist (hypOrigin m) p = R := by
      rw [hypDist_comm]; simpa [Metric.mem_sphere, hypDist_eq_dist] using hp
    have hp_ne : p ≠ hypOrigin m :=
      (hypDist_pos_iff (x := hypOrigin m) (y := p)).mp (hp_dist ▸ hR) |>.symm
    have hpol : hypPolarOrigin R (hypPolarDir (hypOrigin m) p) = p := by
      rw [← hypPolarAt_hypOrigin, ← hp_dist]; exact hypPolarAt_hypDist_hypPolarDir hp_ne
    rw [← hpol, norm_mgradient_bumpOriginSol hR]
  rw [supNormGrad_def]; apply le_antisymm
  · exact csSup_le ⟨_, Set.mem_image_of_mem _ hp₀⟩ (by rintro _ ⟨p, hp, rfl⟩; exact (hpt p hp).le)
  · rw [← norm_mgradient_bumpOriginSol hR θ₀]
    refine le_csSup ⟨2 * Real.sinh R / Real.cosh R ^ 3, ?_⟩ (Set.mem_image_of_mem _ hp₀)
    rintro _ ⟨p, hp, rfl⟩; exact (hpt p hp).le

private theorem limsup_exp_mul_supNormGrad_bumpOriginSol (m : ℕ) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    Filter.limsup (fun R : ℝ ↦
      ((Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere (hypOrigin m) R) (bumpOriginSol m) :
        ℝ) : EReal)) atTop = 0 := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  dsimp only
  have hlim_real : Tendsto (fun R : ℝ ↦
      Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere (hypOrigin m) R) (bumpOriginSol m))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun R : ℝ ↦ 8 * Real.exp (-R)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul Real.tendsto_exp_neg_atTop_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [supNormGrad_sphere_bumpOriginSol hR]
      exact mul_nonneg (Real.exp_pos R).le (div_nonneg (mul_nonneg two_pos.le
        (Real.sinh_pos_iff.mpr hR).le) (pow_nonneg (Real.cosh_pos R).le 3))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [supNormGrad_sphere_bumpOriginSol hR]
      have hch_pos : 0 < Real.cosh R := Real.cosh_pos R
      have hexp_le : Real.exp R ≤ 2 * Real.cosh R := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)]
      have hsh_le : Real.sinh R ≤ Real.cosh R := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-R)]
      have h1 : Real.exp R * (2 * Real.sinh R / Real.cosh R ^ 3) ≤ 4 / Real.cosh R := by
        calc Real.exp R * (2 * Real.sinh R / Real.cosh R ^ 3)
            ≤ (2 * Real.cosh R) * (2 * Real.cosh R / Real.cosh R ^ 3) :=
              mul_le_mul hexp_le (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsh_le two_pos.le) (pow_nonneg hch_pos.le 3))
                (div_nonneg (mul_nonneg two_pos.le (Real.sinh_pos_iff.mpr hR).le)
                  (pow_nonneg hch_pos.le 3)) (by positivity)
          _ = 4 / Real.cosh R := by field_simp [hch_pos.ne']; ring
      have h2 : 4 / Real.cosh R ≤ 8 * Real.exp (-R) := by
        rw [div_le_iff₀ hch_pos]
        calc (4 : ℝ) = 8 * (Real.exp (-R) * (Real.exp R / 2)) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos R).ne']; ring
          _ ≤ 8 * (Real.exp (-R) * Real.cosh R) := by
              gcongr; rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)]
          _ = 8 * Real.exp (-R) * Real.cosh R := by ring
      linarith
  exact (EReal.tendsto_coe.mpr hlim_real).limsup_eq

/-! ### 4. Disproof for Theorem 1 on `HypSpace 1` -/

/-- Counterexample showing `IsAddConstInvariantPDE P` cannot be dropped from Theorem 1 on
`HypSpace 1` (`\label{hyp}`, `theorem1_hypSpace`). -/
theorem counterexample_theorem1_hypSpace_without_addConstInvariant :
    let _ : MetricSpace (HypSpace 1) := MetricSpace.ofRiemannianMetric (𝓡 2) (HypSpace 1)
    ∃ (P : ScalarPDE (HypSpace 1)) (o : HypSpace 1) (u : HypSpace 1 → ℝ),
      IsLocalScalarPDE P ∧ IsGeometricPDE (𝓡 2) P ∧ HasComparisonPrinciple P ∧
      ¬ IsAddConstInvariantPDE P ∧ ContMDiff (𝓡 2) 𝓘(ℝ) 1 u ∧ P.IsSolution univ u ∧
      Filter.limsup (fun R : ℝ ↦
        ((Real.exp R * supNormGrad (𝓡 2) (Metric.sphere o R) u : ℝ) : EReal)) atTop = 0 ∧
      ¬ (∃ c : ℝ, ∀ x : HypSpace 1, u x = c) :=
  ⟨bumpSheafPDE 1, hypOrigin 1, bumpOriginSol 1, isLocal_bumpSheafPDE 1,
    isGeometric_bumpSheafPDE 1, hasComparisonPrinciple_bumpSheafPDE 1,
    not_isAddConstInvariant_bumpSheafPDE 1, contMDiff_bumpOriginSol 1,
    isSolution_bumpOriginSol 1, limsup_exp_mul_supNormGrad_bumpOriginSol 1,
    not_const_bumpOriginSol 1⟩

/-! ### 5. Isometric Transfer to `ℍ²` (`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`) -/

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev P₂ := WithLp 2 (E₁ × ℝ)
private abbrev J₂ := 𝓘(ℝ, P₂)
private abbrev H₂ := UpperHalfSpace E₁

private def pullbackPDE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (P : ScalarPDE N) : ScalarPDE M where
  IsSolution Ω u := P.IsSolution (Φ '' Ω) (u ∘ Φ.symm)

private def uhsToHypIso : RiemannianIsometry J₂ (𝓡 2) H₂ (HypSpace 1) :=
  (TauCeti.mulLeftIsom ((isLeftInvariantMetric_iff J₂).mp isLeftInvariantMetric_upperHalfSpace)
    (hypToUpperIso 1 (hypOrigin 1))).trans (hypToUpperIso 1).symm

private theorem uhsToHypIso_one : uhsToHypIso (1 : H₂) = hypOrigin 1 := by
  dsimp only [uhsToHypIso]
  rw [RiemannianIsometry.trans_apply, TauCeti.mulLeftIsom_apply, mul_one]
  exact (hypToUpperIso 1).symm_apply_apply (hypOrigin 1)

private theorem uhs_bumpOriginSol_props :
    IsLocalScalarPDE (pullbackPDE uhsToHypIso (bumpSheafPDE 1)) ∧
    IsGeometricPDE J₂ (pullbackPDE uhsToHypIso (bumpSheafPDE 1)) ∧
    HasComparisonPrinciple (pullbackPDE uhsToHypIso (bumpSheafPDE 1)) ∧
    ¬ IsAddConstInvariantPDE (pullbackPDE uhsToHypIso (bumpSheafPDE 1)) ∧
    ContMDiff J₂ 𝓘(ℝ) 1 (bumpOriginSol 1 ∘ uhsToHypIso) ∧
    (pullbackPDE uhsToHypIso (bumpSheafPDE 1)).IsSolution univ
      (bumpOriginSol 1 ∘ uhsToHypIso) ∧
    Filter.limsup (fun R : ℝ ↦
      ((Real.exp R * supNormGrad J₂ (Metric.sphere (1 : H₂) R)
        (bumpOriginSol 1 ∘ uhsToHypIso) : ℝ) : EReal)) atTop = 0 := by
  let _ : MetricSpace (HypSpace 1) := MetricSpace.ofRiemannianMetric (𝓡 2) (HypSpace 1)
  let Φ := uhsToHypIso
  refine ⟨?_, ?_, ?_, ?_,
    (contMDiff_bumpOriginSol 1).comp (Φ.toDiffeomorph.contMDiff.of_le (by simp)), ?_, ?_⟩
  · rw [isLocalScalarPDE_iff]; intro U _ _ hU hUV hu
    exact isLocalScalarPDE_iff.mp (isLocal_bumpSheafPDE 1)
      (Φ.toDiffeomorph.toHomeomorph.isOpenMap U hU) (Set.image_mono hUV) hu
  · rw [isGeometricPDE_iff]; intro Ω u hu ψ
    let χ : Isom (𝓡 2) (HypSpace 1) := (Φ.symm.trans ψ).trans Φ
    have hχ : ∀ y : HypSpace 1, χ y = Φ (ψ (Φ.symm y)) := fun y ↦ by simp [χ]
    have him : Φ '' (ψ ⁻¹' Ω) = χ ⁻¹' (Φ '' Ω) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨ψ x, hx, by simp [hχ]⟩
      · rintro ⟨w, hw, hweq⟩; refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
        have hψ : ψ (Φ.symm y) = w := Φ.toDiffeomorph.injective (by simpa [hχ] using hweq.symm)
        change ψ (Φ.symm y) ∈ Ω; exact hψ ▸ hw
    change (bumpSheafPDE 1).IsSolution (Φ '' (ψ ⁻¹' Ω)) ((u ∘ ψ) ∘ Φ.symm)
    rw [him, show (u ∘ ψ) ∘ Φ.symm = (u ∘ Φ.symm) ∘ χ from funext fun y ↦ by simp [hχ]]
    exact (isGeometricPDE_iff (𝓡 2)).mp (isGeometric_bumpSheafPDE 1) hu χ
  · rw [hasComparisonPrinciple_iff]; intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y hy
    have hbdry' : ∀ seq : ℕ → HypSpace 1, LeavesCompactSubsets (Φ '' Ω) seq →
        Filter.limsup (fun k ↦ (((u ∘ Φ.symm) (seq k) - (v ∘ Φ.symm) (seq k) : ℝ) : EReal))
          atTop ≤ 0 := by
      intro seq hseq; rw [leavesCompactSubsets_iff] at hseq
      refine hbdry (fun k ↦ Φ.symm (seq k)) ((leavesCompactSubsets_iff).mpr ⟨fun k ↦ ?_,
        fun K hK hKΩ ↦ ?_⟩)
      · obtain ⟨x, _, hxeq⟩ := hseq.1 k; rwa [← hxeq, Φ.symm_apply_apply]
      · filter_upwards [hseq.2 (Φ '' K) (hK.image Φ.toDiffeomorph.continuous)
          (Set.image_mono hKΩ)] with k hk hmem
        exact hk ⟨Φ.symm (seq k), hmem, Φ.apply_symm_apply (seq k)⟩
    simpa [Function.comp_apply, Φ, uhsToHypIso.symm_apply_apply] using
      hasComparisonPrinciple_iff.mp (hasComparisonPrinciple_bumpSheafPDE 1)
        (Φ.toDiffeomorph.toHomeomorph.isOpenMap Ω hΩ_open)
        ((IsometryClass.isometry Φ).lipschitzWith.isBounded_image hΩ_bdd) hu hv hbdry' (Φ y)
        ⟨y, hy, rfl⟩
  · intro hadd; rw [isAddConstInvariantPDE_iff] at hadd
    apply not_isAddConstInvariant_bumpSheafPDE 1; rw [isAddConstInvariantPDE_iff]
    intro Ω u c hu
    have him : (Φ : H₂ → HypSpace 1) '' (Φ ⁻¹' Ω) = Ω :=
      Set.image_preimage_eq Ω fun y ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    have hu' : (pullbackPDE Φ (bumpSheafPDE 1)).IsSolution (Φ ⁻¹' Ω) (u ∘ Φ) := by
      change (bumpSheafPDE 1).IsSolution (Φ '' (Φ ⁻¹' Ω)) ((u ∘ Φ) ∘ Φ.symm)
      rwa [him, show (u ∘ Φ) ∘ Φ.symm = u from funext fun _ ↦ by simp]
    have hc' := hadd c hu'
    change (bumpSheafPDE 1).IsSolution (Φ '' (Φ ⁻¹' Ω)) (fun y ↦ (u ∘ Φ) (Φ.symm y) + c) at hc'
    rwa [him, show (fun y ↦ (u ∘ Φ) (Φ.symm y) + c) = fun y ↦ u y + c from
      funext fun _ ↦ by simp] at hc'
  · change (bumpSheafPDE 1).IsSolution (Φ '' univ) ((bumpOriginSol 1 ∘ Φ) ∘ Φ.symm)
    have him : (Φ : H₂ → HypSpace 1) '' univ = univ :=
      Set.eq_univ_of_forall fun y ↦ ⟨Φ.symm y, mem_univ _, Φ.apply_symm_apply y⟩
    rw [him, show (bumpOriginSol 1 ∘ Φ) ∘ Φ.symm = bumpOriginSol 1 from funext fun _ ↦ by simp]
    exact isSolution_bumpOriginSol 1
  · have heq : (fun R : ℝ ↦ ((Real.exp R * supNormGrad J₂ (Metric.sphere (1 : H₂) R)
          (bumpOriginSol 1 ∘ Φ) : ℝ) : EReal)) =
        fun R : ℝ ↦ ((Real.exp R * supNormGrad (𝓡 2) (Metric.sphere (hypOrigin 1) R)
          (bumpOriginSol 1) : ℝ) : EReal) := by
      ext R
      have him : (Φ : H₂ → HypSpace 1) '' Metric.sphere (1 : H₂) R =
          Metric.sphere (hypOrigin 1) R := by
        change (Φ : H₂ ≃ᵢ HypSpace 1) '' Metric.sphere (1 : H₂) R = _
        rw [(Φ : H₂ ≃ᵢ HypSpace 1).image_sphere]
        change Metric.sphere (Φ (1 : H₂)) R = _; rw [uhsToHypIso_one]
      have hsup : supNormGrad J₂ (Metric.sphere (1 : H₂) R) (bumpOriginSol 1 ∘ Φ) =
          supNormGrad (𝓡 2) (Φ '' Metric.sphere (1 : H₂) R) (bumpOriginSol 1) := by
        have hnorm : ∀ x ∈ Metric.sphere (1 : H₂) R,
            ‖mgradient J₂ (bumpOriginSol 1 ∘ Φ) x‖ =
              ‖mgradient (𝓡 2) (bumpOriginSol 1) (Φ x)‖ := fun x _ ↦ by
          rw [← Φ.mpullback_mgradient_comp ((contMDiff_bumpOriginSol 1).mdifferentiable
              one_ne_zero (Φ x)), norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
            Φ.isLocalRiemannianIsometry.inner_mpullback]
        rw [supNormGrad_def, supNormGrad_def]; congr 1; ext r; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (hnorm x hx).symm⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hnorm x hx⟩
      rw [hsup, him]
    rw [heq]; exact limsup_exp_mul_supNormGrad_bumpOriginSol 1

/-! ### 6. Disproofs for Theorem 1 and Corollary 1 on `ℍ²` -/

/-- Counterexample showing `IsAddConstInvariantPDE P` cannot be dropped from Theorem 1 on
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (`\label{hyp}`, `theorem1_upperHalfSpace`). -/
theorem counterexample_theorem1_upperHalfSpace_without_addConstInvariant :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (o : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLocalScalarPDE P ∧
      IsGeometricPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) P ∧
      HasComparisonPrinciple P ∧
      ¬ IsAddConstInvariantPDE P ∧
      ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u ∧
      P.IsSolution univ u ∧
      Filter.limsup (fun R : ℝ ↦
        ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          (Metric.sphere o R) u : ℝ) : EReal)) atTop = 0 ∧
      ¬ (∃ c : ℝ, ∀ x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)), u x = c) := by
  obtain ⟨hloc, hgeom, hcomp, hnot, hreg, hsol, hlim⟩ := uhs_bumpOriginSol_props
  refine ⟨pullbackPDE uhsToHypIso (bumpSheafPDE 1), (1 : H₂), bumpOriginSol 1 ∘ uhsToHypIso,
    hloc, hgeom, hcomp, hnot, hreg, hsol, hlim, ?_⟩
  rintro ⟨c, hc⟩
  exact not_const_bumpOriginSol 1 ⟨c, fun x ↦ by simpa using hc (uhsToHypIso.symm x)⟩

/-- Counterexample showing `IsAddConstInvariantPDE P` cannot be dropped from Corollary 1 on
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (`\label{mt}`,
`eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`). -/
theorem counterexample_corollary1_without_addConstInvariant :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLeftInvariantMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      NoncompactSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      ConnectedSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      IsLocalScalarPDE P ∧ IsLeftInvariantPDE P ∧ HasComparisonPrinciple P ∧
      ¬ IsAddConstInvariantPDE P ∧
      ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u ∧
      P.IsSolution univ u ∧
      Filter.limsup (fun R : ℝ ↦
        ((supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            (Metric.ball (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            (Metric.sphere (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) u : ℝ) :
          EReal)) atTop = 0 ∧
      ¬ (∀ x y : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)), u x = u y) := by
  obtain ⟨hloc, hgeom, hcomp, hnot, hreg, hsol, hlim⟩ := uhs_bumpOriginSol_props
  have hlim_adj : Filter.limsup (fun R : ℝ ↦
      ((supAdjointNorm J₂ (Metric.ball (1 : H₂) R) *
        supNormGrad J₂ (Metric.sphere (1 : H₂) R) (bumpOriginSol 1 ∘ uhsToHypIso) : ℝ) :
        EReal)) atTop = 0 := by
    have hev : (fun R : ℝ ↦ ((supAdjointNorm J₂ (Metric.ball (1 : H₂) R) *
          supNormGrad J₂ (Metric.sphere (1 : H₂) R) (bumpOriginSol 1 ∘ uhsToHypIso) : ℝ) :
          EReal)) =ᶠ[atTop]
        fun R : ℝ ↦ ((Real.exp R * supNormGrad J₂ (Metric.sphere (1 : H₂) R)
          (bumpOriginSol 1 ∘ uhsToHypIso) : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [supAdjointNorm_ball_upperHalfSpace (by rw [finrank_euclideanSpace_fin]) hR,
        Real.cosh_add_sinh]
    rw [Filter.limsup_congr hev]; exact hlim
  refine ⟨pullbackPDE uhsToHypIso (bumpSheafPDE 1), bumpOriginSol 1 ∘ uhsToHypIso,
    isLeftInvariantMetric_upperHalfSpace, inferInstance, inferInstance,
    hloc, hgeom.isLeftInvariantPDE isLeftInvariantMetric_upperHalfSpace,
    hcomp, hnot, hreg, hsol, hlim_adj, ?_⟩
  intro hconst
  exact not_const_bumpOriginSol 1
    ⟨(bumpOriginSol 1 ∘ uhsToHypIso) 1, fun x ↦ by simpa using hconst (uhsToHypIso.symm x) 1⟩

end Papers.arxiv_2108_02844

end
