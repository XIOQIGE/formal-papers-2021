/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Ghaani Farashahi, "Banach Convolution
   Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups",
   arXiv:2103.04929, https://arxiv.org/abs/2103.04929. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.NormalQuotientL1
public import Papers.arxiv_2103_04929.CovariantSpaces

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Convolution Action on Covariant Function Spaces (`arXiv:2103.04929`, Section 4, Part 1)

This module formalizes the first half of Section 4 (`main.tex` lines 279–348) of Arash Ghaani
Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant Functions of Characters of
Normal Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms.

## Main declarations

- `ccConvFun`, `ccConv`: group convolution `(f *_G g)(x) = ∫_G f(y) g(y⁻¹ x) dλ_G(y)` on
  `C_c(G, ℂ)` (``).
- `covariantConvFun`, `covariantConv`, `covariantConvBilin`: convolution module action
  `(f *_G ψ)(x) = ∫_G f(y) ψ(y⁻¹ x) dλ_G(y)` on `𝒞_ξ(G, N)` (``, quietly fixing the
  dummy integration variable `dλ_G(x)` to `dλ_G(y)` in line 284).
- `thm_mult_Cc`: intertwining identity `T_ξ(f *_G g) = f *_G T_ξ(g)` (`Theorem `).
- `cor_left_module_action_Cc`: left `(C_c(G, ℂ), *_G)`-module laws on `𝒞_ξ(G, N)` (lines 307–310).
- `remark_J1_M1`, `remark_NC_conv`: trivial-character (``) and compact-subgroup
  (``) identifications.
- `thm_covariantConv_lp_bound`: Minkowski bound `‖f *_G ψ‖_{(p)} ≤ ‖f‖_{L^1(G)} ‖ψ‖_{(p)}`
  (`Theorem`, lines 320–338).
- `cor_normed_module_and_hom`: normed left `C_c(G, ℂ)`-module laws on `CovariantPreLp` and module
  homomorphism property of `T_ξ` (`Corollary`, lines 341–347).
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

/-! ### Auxiliary topological lemmas -/

section Helpers

private lemma t2Space_quotient_of_isClosed' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

private lemma continuous_smul_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} : Continuous (fun p : G × (G ⧸ N) ↦ p.1 • p.2) :=
  ((IsOpenQuotientMap.id.prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.continuous_iff).mpr
    (QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_snd))

/-- Scoped Haar measure instance on `G ⧸ N` for `normalQuotientHaar`. -/
scoped instance instIsHaarMeasureNormalQuotientHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) [MeasurableSpace (G ⧸ N)]
    [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] :
    (normalQuotientHaar hN μG μN).IsHaarMeasure :=
  normalQuotientHaar_isHaarMeasure hN μG μN
end Helpers

/-! ### Standard convolution on `C_c(G, ℂ)` -/

section CcConvolution
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pointwise group convolution `(f *_G g)(x) = ∫ y, f y * g (y⁻¹ * x) ∂μG` on a group `G`. -/
noncomputable def ccConvFun (μG : Measure G) (f g : G → ℂ) (x : G) : ℂ :=
  ∫ y : G, f y * g (y⁻¹ * x) ∂μG

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Unapplied unfolding equation for `ccConvFun`. -/
theorem ccConvFun_def (μG : Measure G) (f g : G → ℂ) :
    ccConvFun μG f g = fun x ↦ ∫ y : G, f y * g (y⁻¹ * x) ∂μG := by rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pointwise evaluation of `ccConvFun`. -/
@[simp] theorem ccConvFun_apply (μG : Measure G) (f g : G → ℂ) (x : G) :
    ccConvFun μG f g x = ∫ y : G, f y * g (y⁻¹ * x) ∂μG := by rfl

/-- Continuity of `ccConvFun μG f g` when `f` and `g` are continuous and `f` has compact
support. -/
theorem continuous_ccConvFun (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) (hfs : HasCompactSupport f) :
    Continuous (ccConvFun μG f g) := by
  rw [ccConvFun_def]
  refine TauCeti.continuous_integral_of_compact_support (K := tsupport f) μG hfs
    ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst)))
    fun x y hne ↦ subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hne))

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- Support inclusion `support (ccConvFun μG f g) ⊆ tsupport f * tsupport g`. -/
theorem support_ccConvFun_subset (μG : Measure G) (f g : G → ℂ) :
    Function.support (ccConvFun μG f g) ⊆ tsupport f * tsupport g := by
  rw [ccConvFun_def]
  exact TauCeti.support_integral_subset_mul μG fun x y hne ↦
    ⟨subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hne)),
     subset_tsupport g (Function.mem_support.mpr (right_ne_zero_of_mul hne))⟩

omit [BorelSpace G] in
/-- Compact support of `ccConvFun μG f g` when both `f` and `g` have compact support. -/
theorem hasCompactSupport_ccConvFun (μG : Measure G) {f g : G → ℂ}
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasCompactSupport (ccConvFun μG f g) := by
  rw [ccConvFun_def]
  exact TauCeti.hasCompactSupport_integral_of_inv_mul_mem μG hfs hgs fun x y hne ↦
    ⟨subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hne)),
     subset_tsupport g (Function.mem_support.mpr (right_ne_zero_of_mul hne))⟩

/-- Bundled group convolution `f *_G g` on `C_c(G, ℂ)`. -/
noncomputable def ccConv (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f g : C_c(G, ℂ)) :
    C_c(G, ℂ) :=
  ⟨⟨ccConvFun μG f g, continuous_ccConvFun μG f.continuous g.continuous f.hasCompactSupport⟩,
    hasCompactSupport_ccConvFun μG f.hasCompactSupport g.hasCompactSupport⟩

/-- Coercion of `ccConv μG f g` to a function equals `ccConvFun μG f g`. -/
theorem ccConv_def (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f g : C_c(G, ℂ)) :
    (ccConv μG f g : G → ℂ) = ccConvFun μG f g := by rfl

/-- Pointwise evaluation of `ccConv`. -/
@[simp] theorem ccConv_apply (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f g : C_c(G, ℂ))
    (x : G) : ccConv μG f g x = ∫ y : G, f y * g (y⁻¹ * x) ∂μG := by rfl

/-- Integrability of `y ↦ f y * g (y⁻¹ * x)` for `f ∈ C_c(G, ℂ)` and continuous `g`. -/
theorem integrable_ccConv_integrand (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (f : C_c(G, ℂ)) {g : G → ℂ} (hg : Continuous g) (x : G) :
    Integrable (fun y : G ↦ f y * g (y⁻¹ * x)) μG :=
  (f.continuous.mul
    (hg.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- Right distributivity of `ccConv` over addition in the first argument. -/
theorem ccConv_add_left (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f₁ f₂ g : C_c(G, ℂ)) :
    ccConv μG (f₁ + f₂) g = ccConv μG f₁ g + ccConv μG f₂ g := by
  ext x; simp only [ccConv_apply, coe_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_ccConv_integrand μG f₁ g.continuous x)
    (integrable_ccConv_integrand μG f₂ g.continuous x)

/-- Left distributivity of `ccConv` over addition in the second argument. -/
theorem ccConv_add_right (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f g₁ g₂ : C_c(G, ℂ)) :
    ccConv μG f (g₁ + g₂) = ccConv μG f g₁ + ccConv μG f g₂ := by
  ext x; simp only [ccConv_apply, coe_add, Pi.add_apply, mul_add]
  exact integral_add (integrable_ccConv_integrand μG f g₁.continuous x)
    (integrable_ccConv_integrand μG f g₂.continuous x)

/-- Compatibility of `ccConv` with scalar multiplication in the first argument. -/
theorem ccConv_smul_left (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (c : ℂ)
    (f g : C_c(G, ℂ)) : ccConv μG (c • f) g = c • ccConv μG f g := by
  ext x; simp only [ccConv_apply, coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Compatibility of `ccConv` with scalar multiplication in the second argument. -/
theorem ccConv_smul_right (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (c : ℂ)
    (f g : C_c(G, ℂ)) : ccConv μG f (c • g) = c • ccConv μG f g := by
  ext x; simp only [ccConv_apply, coe_smul, Pi.smul_apply, smul_eq_mul]
  exact (integral_congr_ae (g := fun y ↦ c * (f y * g (y⁻¹ * x)))
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans (integral_const_mul c _)

/-- Associativity of group convolution on `C_c(G, ℂ)` with respect to any locally finite
left-invariant Borel measure on `G`. -/
theorem ccConv_assoc (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    (f g h : C_c(G, ℂ)) : ccConv μG (ccConv μG f g) h = ccConv μG f (ccConv μG g h) := by
  ext x; simp only [ccConv_apply]
  let F : G → G → ℂ := fun z y ↦ f y * g (y⁻¹ * z) * h (z⁻¹ * x)
  have hFc : Continuous (Function.uncurry F) :=
    (((f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
      (h.continuous.comp (continuous_fst.inv.mul continuous_const)))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine ((f.hasCompactSupport.mul g.hasCompactSupport).prod
      f.hasCompactSupport).closure_of_subset fun p hp ↦ ?_
    have hfg : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact ⟨⟨p.2, subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hfg)),
      p.2⁻¹ * p.1, subset_tsupport g (Function.mem_support.mpr (right_ne_zero_of_mul hfg)),
      mul_inv_cancel_left p.2 p.1⟩,
      subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hfg))⟩
  calc
    ∫ z : G, (∫ y : G, f y * g (y⁻¹ * z) ∂μG) * h (z⁻¹ * x) ∂μG
        = ∫ z : G, ∫ y : G, F z y ∂μG ∂μG := integral_congr_ae <| Filter.Eventually.of_forall
          fun z ↦ (integral_mul_const (h (z⁻¹ * x)) (fun y ↦ f y * g (y⁻¹ * z))).symm
    _ = ∫ y : G, ∫ z : G, F z y ∂μG ∂μG := integral_integral_swap_of_hasCompactSupport hFc hFs
    _ = ∫ y : G, f y * (∫ w : G, g w * h (w⁻¹ * (y⁻¹ * x)) ∂μG) ∂μG := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have hemb : MeasurableEmbedding (fun w : G ↦ y * w) :=
            (Homeomorph.mulLeft y).toMeasurableEquiv.measurableEmbedding
          have himg := hemb.integral_map (μ := μG) (fun z : G ↦ g (y⁻¹ * z) * h (z⁻¹ * x))
          rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self y] at himg
          calc
            ∫ z : G, F z y ∂μG = ∫ z : G, f y * (g (y⁻¹ * z) * h (z⁻¹ * x)) ∂μG :=
                  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc (f y) _ _)
            _ = f y * ∫ z : G, g (y⁻¹ * z) * h (z⁻¹ * x) ∂μG := integral_const_mul (f y) _
            _ = f y * ∫ w : G, g (y⁻¹ * (y * w)) * h ((y * w)⁻¹ * x) ∂μG := by rw [← himg]
            _ = f y * ∫ w : G, g w * h (w⁻¹ * (y⁻¹ * x)) ∂μG := congrArg (f y * ·) <|
                  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_assoc])
end CcConvolution

/-! ### Convolution module action `f *_G ψ` on `𝒞_ξ(G, N)` -/

section CovariantConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pointwise convolution `(f *_G ψ)(x) = ∫ y, f y * ψ (y⁻¹ * x) ∂μG` of `f` with `ψ`. -/
noncomputable def covariantConvFun (μG : Measure G) (f ψ : G → ℂ) (x : G) : ℂ :=
  ∫ y : G, f y * ψ (y⁻¹ * x) ∂μG

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Unapplied unfolding equation for `covariantConvFun`. -/
theorem covariantConvFun_def (μG : Measure G) (f ψ : G → ℂ) :
    covariantConvFun μG f ψ = fun x ↦ ∫ y : G, f y * ψ (y⁻¹ * x) ∂μG := by rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pointwise evaluation of `covariantConvFun`. -/
@[simp] theorem covariantConvFun_apply (μG : Measure G) (f ψ : G → ℂ) (x : G) :
    covariantConvFun μG f ψ x = ∫ y : G, f y * ψ (y⁻¹ * x) ∂μG := by rfl

/-- Integrability of `y ↦ f y * ψ (y⁻¹ * x)` for compactly supported continuous `f` and
continuous `ψ`. -/
theorem integrable_covariantConv_integrand (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {f ψ : G → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (hψ : Continuous ψ) (x : G) :
    Integrable (fun y : G ↦ f y * ψ (y⁻¹ * x)) μG :=
  (hf.mul (hψ.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    hfs.mul_right

/-- Continuity of `covariantConvFun μG f ψ` for compactly supported continuous `f` and
continuous `ψ`. -/
theorem continuous_covariantConv (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {f ψ : G → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (hψ : Continuous ψ) :
    Continuous (covariantConvFun μG f ψ) := by
  rw [covariantConvFun_def, ← ccConvFun_def]; exact continuous_ccConvFun μG hf hψ hfs

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- If `ψ` vanishes outside `q ⁻¹' K`, then `covariantConvFun μG f ψ` vanishes outside
`q ⁻¹' (tsupport f • K)` for any subgroup `N ≤ G`. -/
theorem covariantConvFun_eq_zero_of_notMem_smul (μG : Measure G)
    {f ψ : G → ℂ} {K : Set (G ⧸ N)} (hK0 : ∀ z : G, (z : G ⧸ N) ∉ K → ψ z = 0)
    {x : G} (hx : (x : G ⧸ N) ∉ (fun p : G × (G ⧸ N) ↦ p.1 • p.2) '' (tsupport f ×ˢ K)) :
    covariantConvFun μG f ψ x = 0 := by
  rw [covariantConvFun_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport f
  · have hyx : ((y⁻¹ * x : G) : G ⧸ N) ∉ K := fun hmem ↦
      hx ⟨(y, ((y⁻¹ * x : G) : G ⧸ N)), ⟨hy, hmem⟩, by
        change ((y * (y⁻¹ * x) : G) : G ⧸ N) = (x : G ⧸ N); rw [mul_inv_cancel_left]⟩
    simp [hK0 (y⁻¹ * x) hyx]
  · simp [image_eq_zero_of_notMem_tsupport hy]

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- When `N` is normal, if `ψ` vanishes outside `q ⁻¹' K`, then `covariantConvFun μG f ψ`
vanishes outside `q ⁻¹' (((q '' tsupport f) * K))`. -/
theorem covariantConvFun_eq_zero_of_notMem_mul [N.Normal] (μG : Measure G)
    {f ψ : G → ℂ} {K : Set (G ⧸ N)} (hK0 : ∀ z : G, (z : G ⧸ N) ∉ K → ψ z = 0)
    {x : G} (hx : (x : G ⧸ N) ∉ ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f) * K) :
    covariantConvFun μG f ψ x = 0 := by
  refine covariantConvFun_eq_zero_of_notMem_smul μG hK0 fun ⟨⟨y, q⟩, ⟨hy, hq⟩, hsmul⟩ ↦ hx ?_
  refine ⟨(y : G ⧸ N), ⟨y, hy, rfl⟩, q, hq, ?_⟩
  induction q using QuotientGroup.induction_on with | H z => exact hsmul

omit [BorelSpace G] in
/-- Compact support modulo `N` is preserved by `covariantConvFun μG f ψ` for any subgroup `N ≤ G`
when `f` has compact support on `G`. -/
theorem hasCompactQuotientSupport_covariantConv (μG : Measure G)
    {f ψ : G → ℂ} (hfs : HasCompactSupport f) (hψ : HasCompactQuotientSupport N ψ) :
    HasCompactQuotientSupport N (covariantConvFun μG f ψ) := by
  obtain ⟨K, hKc, hK0⟩ := hψ
  exact ⟨(fun p : G × (G ⧸ N) ↦ p.1 • p.2) '' (tsupport f ×ˢ K),
    (hfs.prod hKc).image continuous_smul_quotient, fun _ hx ↦
      covariantConvFun_eq_zero_of_notMem_smul μG hK0 hx⟩

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- Right `ξ`-covariance is preserved by `covariantConvFun μG f ψ` for any subgroup `N ≤ G`. -/
theorem isCovariant_covariantConv (μG : Measure G) {ξ : PontryaginDual N}
    (f : G → ℂ) {ψ : G → ℂ} (hψ : IsCovariant ξ ψ) :
    IsCovariant ξ (covariantConvFun μG f ψ) := by
  intro x s; simp only [covariantConvFun_apply]
  refine (integral_congr_ae (g := fun y ↦ (ξ s : ℂ) * (f y * ψ (y⁻¹ * x))) ?_).trans
    (integral_const_mul _ _)
  exact Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [← mul_assoc, hψ (y⁻¹ * x) s]; ring

/-- Bundled convolution action `f *_G ψ ∈ 𝒞_ξ(G, N)` for `f ∈ C_c(G, ℂ)` and `ψ ∈ 𝒞_ξ(G, N)`,
valid for any closed subgroup `N ≤ G`. -/
noncomputable def covariantConv (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) : CovariantSpace G N ξ :=
  ⟨⟨covariantConvFun μG f ψ,
      continuous_covariantConv μG f.continuous f.hasCompactSupport ψ.continuous⟩,
    ⟨(fun p : G × (G ⧸ N) ↦ p.1 • p.2) ''
        (tsupport f ×ˢ ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ)),
      (f.hasCompactSupport.prod
        (isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport'
          ψ.norm_mul_subgroup)).image continuous_smul_quotient,
      fun x hx ↦ covariantConvFun_eq_zero_of_notMem_smul (x := x) μG
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport (x := z) fun hm ↦
          hz (Set.mem_image_of_mem _ hm)) hx⟩,
    isCovariant_covariantConv μG f ψ.isCovariant'⟩

/-- Coercion of `covariantConv hN μG f ψ` to a function equals `covariantConvFun μG f ψ`. -/
theorem covariantConv_def (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) : (covariantConv hN μG f ψ : G → ℂ) = covariantConvFun μG f ψ := by
  rfl

/-- Pointwise evaluation of `covariantConv`. -/
@[simp] theorem covariantConv_apply (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) (x : G) :
    covariantConv hN μG f ψ x = ∫ y : G, f y * ψ (y⁻¹ * x) ∂μG := by rfl

/-- Right distributivity of `covariantConv` over addition in `C_c(G, ℂ)`. -/
theorem covariantConv_add_left (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f₁ f₂ : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) :
    covariantConv hN μG (f₁ + f₂) ψ = covariantConv hN μG f₁ ψ + covariantConv hN μG f₂ ψ := by
  ext x; simp only [covariantConv_apply, CovariantSpace.coe_add, coe_add, Pi.add_apply, add_mul]
  exact integral_add
    (integrable_covariantConv_integrand μG f₁.continuous f₁.hasCompactSupport ψ.continuous x)
    (integrable_covariantConv_integrand μG f₂.continuous f₂.hasCompactSupport ψ.continuous x)

/-- Left distributivity of `covariantConv` over addition in `𝒞_ξ(G, N)`. -/
theorem covariantConv_add_right (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ₁ ψ₂ : CovariantSpace G N ξ) :
    covariantConv hN μG f (ψ₁ + ψ₂) = covariantConv hN μG f ψ₁ + covariantConv hN μG f ψ₂ := by
  ext x; simp only [covariantConv_apply, CovariantSpace.coe_add, Pi.add_apply, mul_add]
  exact integral_add
    (integrable_covariantConv_integrand μG f.continuous f.hasCompactSupport ψ₁.continuous x)
    (integrable_covariantConv_integrand μG f.continuous f.hasCompactSupport ψ₂.continuous x)

/-- Scalar linearity of `covariantConv` in the first argument. -/
theorem covariantConv_smul_left (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (c : ℂ) (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) : covariantConv hN μG (c • f) ψ = c • covariantConv hN μG f ψ := by
  ext x; simp only [covariantConv_apply, CovariantSpace.coe_smul, coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Scalar linearity of `covariantConv` in the second argument. -/
theorem covariantConv_smul_right (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (c : ℂ) (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) : covariantConv hN μG f (c • ψ) = c • covariantConv hN μG f ψ := by
  ext x; simp only [covariantConv_apply, CovariantSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact (integral_congr_ae (g := fun y ↦ c * (f y * ψ (y⁻¹ * x)))
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans (integral_const_mul c _)

/-- Bundled `ℂ`-bilinear convolution operator `C_c(G, ℂ) →ₗ[ℂ] 𝒞_ξ(G, N) →ₗ[ℂ] 𝒞_ξ(G, N)`. -/
noncomputable def covariantConvBilin (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] (ξ : PontryaginDual N) :
    C_c(G, ℂ) →ₗ[ℂ] CovariantSpace G N ξ →ₗ[ℂ] CovariantSpace G N ξ where
  toFun f := { toFun := covariantConv hN μG f, map_add' := covariantConv_add_right hN μG f,
               map_smul' := fun c ψ ↦ covariantConv_smul_right hN μG c f ψ }
  map_add' f₁ f₂ := LinearMap.ext fun ψ ↦ covariantConv_add_left hN μG f₁ f₂ ψ
  map_smul' c f := LinearMap.ext fun ψ ↦ covariantConv_smul_left hN μG c f ψ

/-- Evaluation of `covariantConvBilin`. -/
@[simp] theorem covariantConvBilin_apply (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] (ξ : PontryaginDual N) (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) : covariantConvBilin hN μG ξ f ψ = covariantConv hN μG f ψ := by
  rfl

/-- Left annihilation of `0` under `covariantConv`. -/
@[simp] theorem covariantConv_zero_left (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ) :
    covariantConv hN μG 0 ψ = 0 := by
  rw [← covariantConvBilin_apply hN μG ξ, map_zero, LinearMap.zero_apply]

/-- Right annihilation of `0` under `covariantConv`. -/
@[simp] theorem covariantConv_zero_right (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ)) :
    covariantConv hN μG f (0 : CovariantSpace G N ξ) = 0 := by
  rw [← covariantConvBilin_apply hN μG ξ, map_zero]
end CovariantConvolution

/-! ### Intertwining of `T_ξ`, left module action, and special cases -/

section IntertwiningAndModuleAction
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

/-- The character-twisted Weil operator `T_ξ` intertwines convolution on `C_c(G, ℂ)` with the
convolution action on `𝒞_ξ(G, N)` for any closed subgroup `N ≤ G`:
`T_ξ(f *_G g) = f *_G T_ξ(g)`. -/
theorem thm_mult_Cc (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μG] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f g : C_c(G, ℂ)) :
    twistOperator hN μN ξ (ccConv μG f g) =
      covariantConv hN μG f (twistOperator hN μN ξ g) := by
  ext x; rw [twistOperator_apply, covariantConv_apply]
  let F : N → G → ℂ := fun s y ↦ f y * g (y⁻¹ * x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)
  have hFc : Continuous (Function.uncurry F) :=
    (((f.continuous.comp continuous_snd).mul
      (g.continuous.comp (((continuous_snd.inv.mul continuous_const).mul
        (continuous_subtype_val.comp continuous_fst))))).mul
      (Complex.continuous_conj.comp
        (continuous_subtype_val.comp (ξ.continuous.comp continuous_fst))))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    let KN : Set N := ((↑) : N → G) ⁻¹' (({x⁻¹} * tsupport f) * tsupport g)
    have hKNc : IsCompact KN := hN.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_singleton.mul f.hasCompactSupport).mul g.hasCompactSupport)
    refine (hKNc.prod f.hasCompactSupport).closure_of_subset fun p hp ↦ ?_
    have hfg : f p.2 * g (p.2⁻¹ * x * (p.1 : G)) ≠ 0 := left_ne_zero_of_mul hp
    have hy : p.2 ∈ tsupport f :=
      subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hfg))
    have hys : p.2⁻¹ * x * (p.1 : G) ∈ tsupport g :=
      subset_tsupport g (Function.mem_support.mpr (right_ne_zero_of_mul hfg))
    exact ⟨⟨x⁻¹ * p.2, ⟨x⁻¹, rfl, p.2, hy, rfl⟩, p.2⁻¹ * x * (p.1 : G), hys, by group⟩, hy⟩
  calc
    ∫ s : N, ccConv μG f g (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN
        = ∫ s : N, ∫ y : G, F s y ∂μG ∂μN := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only; rw [ccConv_apply, ← integral_mul_const]
          exact integral_congr_ae <|
            Filter.Eventually.of_forall fun _ ↦ by simp only [F, mul_assoc]
    _ = ∫ y : G, ∫ s : N, F s y ∂μN ∂μG := integral_integral_swap_of_hasCompactSupport hFc hFs
    _ = ∫ y : G, f y * twistOperator hN μN ξ g (y⁻¹ * x) ∂μG := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          change ∫ s : N, F s y ∂μN = f y * twistOperator hN μN ξ g (y⁻¹ * x)
          rw [twistOperator_apply, ← integral_const_mul]
          exact integral_congr_ae <|
            Filter.Eventually.of_forall fun _ ↦ by simp only [F, mul_assoc]

/-- Associativity of the convolution module action `(f *_G g) *_G ψ = f *_G (g *_G ψ)` for any
closed subgroup `N ≤ G`, deduced from `thm_mult_Cc` and surjectivity of `T_ξ`. -/
theorem covariantConv_assoc (hN : IsClosed (N : Set G)) (μG : Measure G) [μG.IsHaarMeasure]
    {ξ : PontryaginDual N} (f g : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ) :
    covariantConv hN μG (ccConv μG f g) ψ = covariantConv hN μG f (covariantConv hN μG g ψ) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  let μN : Measure N := Measure.haar
  obtain ⟨h, rfl⟩ := twistOperator_surjective hN μN ξ ψ
  rw [← thm_mult_Cc hN μG μN ξ (ccConv μG f g) h, ccConv_assoc μG f g h,
    thm_mult_Cc hN μG μN ξ f (ccConv μG g h), thm_mult_Cc hN μG μN ξ g h]

/-- For any closed subgroup `N ≤ G`, `(f, ψ) ↦ covariantConv hN μG f ψ` defines a left module
action of the convolution algebra `(C_c(G, ℂ), ccConv μG)` on `𝒞_ξ(G, N)`. -/
theorem cor_left_module_action_Cc (hN : IsClosed (N : Set G)) (μG : Measure G)
    [μG.IsHaarMeasure] (ξ : PontryaginDual N) :
    (∀ (f g : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ),
      covariantConv hN μG (ccConv μG f g) ψ = covariantConv hN μG f (covariantConv hN μG g ψ)) ∧
    (∀ (f : C_c(G, ℂ)) (ψ₁ ψ₂ : CovariantSpace G N ξ),
      covariantConv hN μG f (ψ₁ + ψ₂) = covariantConv hN μG f ψ₁ + covariantConv hN μG f ψ₂) ∧
    (∀ (f₁ f₂ : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ),
      covariantConv hN μG (f₁ + f₂) ψ = covariantConv hN μG f₁ ψ + covariantConv hN μG f₂ ψ) ∧
    (∀ (c : ℂ) (f : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ),
      covariantConv hN μG (c • f) ψ = c • covariantConv hN μG f ψ ∧
        covariantConv hN μG f (c • ψ) = c • covariantConv hN μG f ψ) :=
  ⟨fun f g ψ ↦ covariantConv_assoc hN μG f g ψ,
   fun f ψ₁ ψ₂ ↦ covariantConv_add_right hN μG f ψ₁ ψ₂,
   fun f₁ f₂ ψ ↦ covariantConv_add_left hN μG f₁ f₂ ψ,
   fun c f ψ ↦ ⟨covariantConv_smul_left hN μG c f ψ, covariantConv_smul_right hN μG c f ψ⟩⟩

/-- For the trivial character `ξ = 1` of a closed normal subgroup `N ◁ G`, the identification
`𝒞_1(G, N) ≃ₗ[ℂ] C_c(G ⧸ N, ℂ)` intertwines `f *_G ψ` with quotient convolution
`T_N(f) *_{G/N} ψ̃`. -/
theorem remark_J1_M1 [T2Space G] (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal] [MeasurableSpace (G ⧸ N)]
    [BorelSpace (G ⧸ N)] (f : C_c(G, ℂ)) (ψ : CovariantSpace G N 1) :
    trivialCharEquivCc hN (covariantConv hN μG f ψ) =
      ccConv (normalQuotientHaar hN μG μN) (normalQuotientIntegralCc hN μN f)
        (trivialCharEquivCc hN ψ) := by
  ext q; induction q using QuotientGroup.induction_on with | H x =>
  rw [trivialCharEquivCc_apply, covariantConv_apply, ccConv_apply]
  have hcont : Continuous (fun y : G ↦ f y * ψ (y⁻¹ * x)) :=
    f.continuous.mul (ψ.continuous.comp (continuous_inv.mul continuous_const))
  rw [← integral_normalQuotientIntegral_eq_of_hasCompactSupport_complex hN μG μN hcont
    f.hasCompactSupport.mul_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun yN ↦ ?_)
  induction yN using QuotientGroup.induction_on with | H y =>
  dsimp only; rw [normalQuotientIntegral_mk, normalQuotientIntegralCc_mk, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; congr 1
  rw [← trivialCharEquivCc_apply hN ψ ((y * (s : G))⁻¹ * x)]; congr 1
  have hs1 : ((s : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff (s : G)).mpr s.2
  simp [QuotientGroup.mk_mul, hs1]

omit [LocallyCompactSpace G] in
/-- When `N ≤ G` is compact, the inclusion `𝒞_ξ(G, N) →ₗ[ℂ] C_c(G, ℂ)` identifies the convolution
module action `f *_G ψ` with standard group convolution on `C_c(G, ℂ)`. -/
theorem remark_NC_conv (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) :
    covariantSpaceToCcOfIsCompact hN hNc ξ (covariantConv hN μG f ψ) =
      ccConv μG f (covariantSpaceToCcOfIsCompact hN hNc ξ ψ) := by
  ext x
  change covariantConv hN μG f ψ x = ccConv μG f (covariantSpaceToCcOfIsCompact hN hNc ξ ψ) x
  rw [covariantConv_apply, ccConv_apply]; rfl
end IntertwiningAndModuleAction

/-! ### Minkowski `L^p` norm inequality and normed module corollary -/

section NormBoundAndNormedModule
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

omit [LocallyCompactSpace G] [T2Space G] in
/-- Pointwise norm estimate `‖(f *_G ψ)(x)‖ ≤ ∫ y, ‖f y‖ * ‖ψ (y⁻¹ * x)‖ ∂μG`. -/
theorem norm_covariantConv_le (hN : IsClosed (N : Set G)) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {ξ : PontryaginDual N} (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) (x : G) :
    ‖covariantConv hN μG f ψ x‖ ≤ ∫ y : G, ‖f y‖ * ‖ψ (y⁻¹ * x)‖ ∂μG := by
  rw [covariantConv_apply]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ norm_mul (f y) (ψ (y⁻¹ * x)))

/-- Minkowski `L^p` convolution inequality `‖f *_G ψ‖_{(p)} ≤ ‖f‖_{L^1(G)} ‖ψ‖_{(p)}` for a
closed normal subgroup `N ◁ G`, `1 ≤ p < ∞`, `f ∈ C_c(G, ℂ)`, and `ψ ∈ 𝒞_ξ(G, N)`. -/
theorem thm_covariantConv_lp_bound (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal] [MeasurableSpace (G ⧸ N)]
    [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N} {p : ℝ} (hp : 1 ≤ p) (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p (covariantConv hN μG f ψ) ≤
      (eLpNorm (f : G → ℂ) 1 μG).toReal * covariantLpNorm hN μG μN p ψ := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed' hN
  let ν : Measure (G ⧸ N) := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Ψ : G ⧸ N → ℝ := descendCoset (fun x : G ↦ ‖ψ x‖) (fun x s ↦ ψ.norm_mul_subgroup x s)
  have hΨ_cont : Continuous Ψ := continuous_descendCoset ψ.continuous.norm _
  have hΨ_nonneg : ∀ q : G ⧸ N, 0 ≤ Ψ q := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H x => simp [Ψ, descendCoset_mk]
  let Kf : Set G := tsupport f
  let Kψ : Set (G ⧸ N) := (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ
  have hKψc : IsCompact Kψ :=
    isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport' ψ.norm_mul_subgroup
  let KQ : Set (G ⧸ N) := ((QuotientGroup.mk : G → G ⧸ N) '' Kf) * Kψ
  have hKQc : IsCompact KQ := (f.hasCompactSupport.image QuotientGroup.continuous_mk).mul hKψc
  have : Fact (ν KQ < ∞) := ⟨hKQc.measure_lt_top⟩
  have : Fact (μG Kf < ∞) := ⟨f.hasCompactSupport.measure_lt_top⟩
  let F : G ⧸ N → G → ℝ := fun q y ↦ ‖f y‖ * Ψ ((y : G ⧸ N)⁻¹ * q)
  have hFc : Continuous (Function.uncurry F) :=
    (f.continuous.norm.comp continuous_snd).mul
      (hΨ_cont.comp (((QuotientGroup.continuous_mk.comp continuous_snd).inv).mul continuous_fst))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine (hKQc.prod f.hasCompactSupport).closure_of_subset fun r hr ↦ ?_
    have hy : r.2 ∈ Kf := subset_tsupport f <| Function.mem_support.mpr fun h0 ↦
      hr (by change F r.1 r.2 = 0; simp [F, h0])
    have hq : (r.2 : G ⧸ N)⁻¹ * r.1 ∈ Kψ := by
      by_contra hnot
      obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((r.2 : G ⧸ N)⁻¹ * r.1)
      have hz0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ⟨z, hm, hz⟩
      have hΨ0 : Ψ ((r.2 : G ⧸ N)⁻¹ * r.1) = 0 := by rw [← hz]; simp [Ψ, hz0]
      exact hr (by change F r.1 r.2 = 0; simp [F, hΨ0])
    exact ⟨⟨(r.2 : G ⧸ N), ⟨r.2, hy, rfl⟩, (r.2 : G ⧸ N)⁻¹ * r.1, hq,
      mul_inv_cancel_left _ _⟩, hy⟩
  let Fe : G ⧸ N → G → ℝ≥0∞ := fun q y ↦ ENNReal.ofReal (F q y)
  have hFe_meas : Measurable (Function.uncurry Fe) :=
    ENNReal.measurable_ofReal.comp (hFs.stronglyMeasurable_of_prod hFc).measurable
  have hMink := TauCeti.lintegral_Lp_lintegral_le
    (μ := ν.restrict KQ) (ν := μG.restrict Kf) hFe_meas.aemeasurable hp
  let Φ := covariantConv hN μG f ψ
  have hΦ_zero : ∀ q : G ⧸ N, q ∉ KQ → covariantAbsPow hN p hp0 Φ q = 0 := fun q hq ↦ by
    induction q using QuotientGroup.induction_on with | H x =>
    have hx0 : Φ x = 0 := by
      rw [covariantConv_apply, ← covariantConvFun_apply]
      exact covariantConvFun_eq_zero_of_notMem_mul μG (fun z hz ↦
        image_eq_zero_of_notMem_tsupport (x := z) fun hm ↦ hz (Set.mem_image_of_mem _ hm)) hq
    simp [covariantAbsPow_mk, hx0, Real.zero_rpow hp0.ne']
  have hLHS : ENNReal.ofReal (covariantLpNorm hN μG μN p Φ) ≤
      (∫⁻ q in KQ, (∫⁻ y in Kf, Fe q y ∂μG) ^ p ∂ν) ^ (1 / p) := by
    rw [covariantLpNorm_of_pos hN μG μN hp0 Φ,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (covariantAbsPow_nonneg hN p hp0 Φ))
        (by positivity),
      ofReal_integral_eq_lintegral_ofReal (f := ⇑(covariantAbsPow hN p hp0 Φ))
        ((covariantAbsPow hN p hp0 Φ).continuous.integrable_of_hasCompactSupport
          (covariantAbsPow hN p hp0 Φ).hasCompactSupport)
        (Filter.Eventually.of_forall (covariantAbsPow_nonneg hN p hp0 Φ)),
      (setLIntegral_eq_of_support_subset fun q hq ↦
        by_contra fun hnot ↦ hq (by simp [hΦ_zero q hnot])).symm]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun q ↦ ?_) (by positivity)
    induction q using QuotientGroup.induction_on with | H x =>
    rw [covariantAbsPow_mk, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hInt_F : Integrable (F (x : G ⧸ N)) μG :=
      (hFc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        f.hasCompactSupport.norm.mul_right
    have hset_y : ∫⁻ y : G, Fe (x : G ⧸ N) y ∂μG = ∫⁻ y in Kf, Fe (x : G ⧸ N) y ∂μG :=
      (setLIntegral_eq_of_support_subset fun y hy ↦ by_contra fun hnot ↦
        hy (by simp [Fe, F, image_eq_zero_of_notMem_tsupport hnot])).symm
    rw [← hset_y, ← ofReal_integral_eq_lintegral_ofReal hInt_F
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg _) (hΨ_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ((norm_covariantConv_le hN μG f ψ x).trans_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F, Ψ]; rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, descendCoset_mk]
  have hψ_lint : ∫⁻ q : G ⧸ N, (ENNReal.ofReal (Ψ q)) ^ p ∂ν =
      ENNReal.ofReal (∫ q : G ⧸ N, covariantAbsPow hN p hp0 ψ q ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := ⇑(covariantAbsPow hN p hp0 ψ))
      ((covariantAbsPow hN p hp0 ψ).continuous.integrable_of_hasCompactSupport
        (covariantAbsPow hN p hp0 ψ).hasCompactSupport)
      (Filter.Eventually.of_forall (covariantAbsPow_nonneg hN p hp0 ψ))]
    refine lintegral_congr fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H z =>
    dsimp only [Ψ]; rw [descendCoset_mk, covariantAbsPow_mk,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hRHS : ∫⁻ y in Kf, (∫⁻ q in KQ, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG ≤
      eLpNorm (f : G → ℂ) 1 μG * ENNReal.ofReal (covariantLpNorm hN μG μN p ψ) := by
    calc
      ∫⁻ y in Kf, (∫⁻ q in KQ, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG
          ≤ ∫⁻ y : G, (∫⁻ q : G ⧸ N, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG :=
            (setLIntegral_le_lintegral Kf _).trans (lintegral_mono fun y ↦
              ENNReal.rpow_le_rpow (setLIntegral_le_lintegral KQ _) (by positivity))
      _ = ∫⁻ y : G, ‖f y‖ₑ * ENNReal.ofReal (covariantLpNorm hN μG μN p ψ) ∂μG := by
            refine lintegral_congr fun y ↦ ?_
            have hpoint : ∀ q : G ⧸ N, Fe q y ^ p = (ENNReal.ofReal ‖f y‖) ^ p *
                (ENNReal.ofReal (Ψ ((y : G ⧸ N)⁻¹ * q))) ^ p := fun q ↦ by
              simp only [Fe, F, ENNReal.ofReal_mul (norm_nonneg _),
                ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            simp_rw [hpoint]
            have hmeas_q : Measurable
                (fun q : G ⧸ N ↦ (ENNReal.ofReal (Ψ ((y : G ⧸ N)⁻¹ * q))) ^ p) :=
              ((ENNReal.continuous_ofReal.comp
                (hΨ_cont.comp (continuous_const.mul continuous_id))).measurable).pow_const p
            rw [lintegral_const_mul _ hmeas_q]
            have hemb : MeasurableEmbedding (fun q : G ⧸ N ↦ (y : G ⧸ N)⁻¹ * q) :=
              (Homeomorph.mulLeft ((y : G ⧸ N)⁻¹)).toMeasurableEquiv.measurableEmbedding
            have himg := hemb.lintegral_map (μ := ν) (fun q : G ⧸ N ↦ (ENNReal.ofReal (Ψ q)) ^ p)
            rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self ((y : G ⧸ N)⁻¹)] at himg
            rw [← himg, hψ_lint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg
                (integral_nonneg (covariantAbsPow_nonneg hN p hp0 ψ)) (by positivity),
              ← covariantLpNorm_of_pos hN μG μN hp0 ψ, ofReal_norm]
      _ = (∫⁻ y : G, ‖f y‖ₑ ∂μG) * ENNReal.ofReal (covariantLpNorm hN μG μN p ψ) :=
            lintegral_mul_const _ f.continuous.eNorm.measurable
      _ = eLpNorm (f : G → ℂ) 1 μG * ENNReal.ofReal (covariantLpNorm hN μG μN p ψ) := by
            rw [← eLpNorm_one_eq_lintegral_eNorm (f := (f : G → ℂ))
              f.continuous.aestronglyMeasurable]
  have hf_fin : eLpNorm (f : G → ℂ) 1 μG ≠ ∞ :=
    (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).eLpNorm_ne_top
  have hcomb : ENNReal.ofReal (covariantLpNorm hN μG μN p Φ) ≤
      ENNReal.ofReal ((eLpNorm (f : G → ℂ) 1 μG).toReal * covariantLpNorm hN μG μN p ψ) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf_fin]
    exact (hLHS.trans hMink).trans hRHS
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg (covariantLpNorm_nonneg hN μG μN p ψ))).mp hcomb

omit [T2Space G] in
/-- `T_ξ` is a left `C_c(G, ℂ)`-module homomorphism: `T_ξ(f *_G g) = f *_G T_ξ(g)`. -/
theorem twistOperator_ccConv (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μG] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f g : C_c(G, ℂ)) :
    twistOperator hN μN ξ (ccConv μG f g) = covariantConv hN μG f (twistOperator hN μN ξ g) :=
  thm_mult_Cc hN μG μN ξ f g

section PreLp
variable (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
  [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- Convolution action lifted to the normed linear space `CovariantPreLp hN μG μN ξ p`. -/
noncomputable def covariantConvPreLp (ξ : PontryaginDual N) (p : ℝ) (f : C_c(G, ℂ))
    (ψ : CovariantPreLp hN μG μN ξ p) : CovariantPreLp hN μG μN ξ p :=
  ⟨covariantConv hN μG f ψ.toCovariantSpace⟩

omit [LocallyCompactSpace G] [T2Space G] in
/-- Underlying element in `𝒞_ξ(G, N)` of `covariantConvPreLp`. -/
@[simp] theorem covariantConvPreLp_toCovariantSpace (ξ : PontryaginDual N) (p : ℝ)
    (f : C_c(G, ℂ)) (ψ : CovariantPreLp hN μG μN ξ p) :
    (covariantConvPreLp hN μG μN ξ p f ψ).toCovariantSpace =
      covariantConv hN μG f ψ.toCovariantSpace := by rfl

omit [LocallyCompactSpace G] [T2Space G] in
/-- Pointwise evaluation of `covariantConvPreLp`. -/
theorem covariantConvPreLp_apply (ξ : PontryaginDual N) (p : ℝ) (f : C_c(G, ℂ))
    (ψ : CovariantPreLp hN μG μN ξ p) (x : G) :
    covariantConvPreLp hN μG μN ξ p f ψ x = ∫ y : G, f y * ψ (y⁻¹ * x) ∂μG := by
  rw [show (covariantConvPreLp hN μG μN ξ p f ψ : G → ℂ) =
    (covariantConvPreLp hN μG μN ξ p f ψ).toCovariantSpace from rfl,
    covariantConvPreLp_toCovariantSpace, covariantConv_apply]

/-- Norm submultiplicativity `‖f *_G ψ‖ ≤ ‖f‖_{L^1(G)} * ‖ψ‖` on `CovariantPreLp`. -/
theorem norm_covariantConvPreLp_le {ξ : PontryaginDual N} {p : ℝ} (hp : 1 ≤ p) (f : C_c(G, ℂ))
    (ψ : CovariantPreLp hN μG μN ξ p) :
    ‖covariantConvPreLp hN μG μN ξ p f ψ‖ ≤ (eLpNorm (f : G → ℂ) 1 μG).toReal * ‖ψ‖ := by
  rw [CovariantPreLp.norm_def, CovariantPreLp.norm_def, covariantConvPreLp_toCovariantSpace]
  exact thm_covariantConv_lp_bound hN μG μN hp f ψ.toCovariantSpace

/-- Character-twisted Weil operator valued in `CovariantPreLp hN μG μN ξ p`. -/
noncomputable def twistOperatorPreLp (ξ : PontryaginDual N) (p : ℝ) :
    C_c(G, ℂ) →ₗ[ℂ] CovariantPreLp hN μG μN ξ p where
  toFun f := ⟨twistOperator hN μN ξ f⟩
  map_add' f₁ f₂ := CovariantPreLp.ext ((twistOperator hN μN ξ).map_add f₁ f₂)
  map_smul' c f := CovariantPreLp.ext ((twistOperator hN μN ξ).map_smul c f)

omit [T2Space G] in
/-- `twistOperatorPreLp` intertwines convolution on `C_c(G, ℂ)` with `covariantConvPreLp`. -/
theorem twistOperatorPreLp_ccConv (ξ : PontryaginDual N) (p : ℝ) (f g : C_c(G, ℂ)) :
    twistOperatorPreLp hN μG μN ξ p (ccConv μG f g) =
      covariantConvPreLp hN μG μN ξ p f (twistOperatorPreLp hN μG μN ξ p g) :=
  CovariantPreLp.ext (twistOperator_ccConv hN μG μN ξ f g)

/-- For a closed normal subgroup `N ◁ G` and `1 ≤ p < ∞`, `(CovariantPreLp hN μG μN ξ p)` is a
normed left module over `(C_c(G, ℂ), ‖·‖_{L^1(G)})` under `covariantConvPreLp`, and
`twistOperator` is a `C_c(G, ℂ)`-module homomorphism. -/
theorem cor_normed_module_and_hom (ξ : PontryaginDual N) {p : ℝ} (hp : 1 ≤ p) :
    (∀ (f : C_c(G, ℂ)) (ψ : CovariantPreLp hN μG μN ξ p),
      ‖covariantConvPreLp hN μG μN ξ p f ψ‖ ≤ (eLpNorm (f : G → ℂ) 1 μG).toReal * ‖ψ‖) ∧
    (∀ (f g : C_c(G, ℂ)) (ψ : CovariantPreLp hN μG μN ξ p),
      covariantConvPreLp hN μG μN ξ p (ccConv μG f g) ψ =
        covariantConvPreLp hN μG μN ξ p f (covariantConvPreLp hN μG μN ξ p g ψ)) ∧
    (∀ (f : C_c(G, ℂ)) (ψ₁ ψ₂ : CovariantPreLp hN μG μN ξ p),
      covariantConvPreLp hN μG μN ξ p f (ψ₁ + ψ₂) =
        covariantConvPreLp hN μG μN ξ p f ψ₁ + covariantConvPreLp hN μG μN ξ p f ψ₂) ∧
    (∀ (f₁ f₂ : C_c(G, ℂ)) (ψ : CovariantPreLp hN μG μN ξ p),
      covariantConvPreLp hN μG μN ξ p (f₁ + f₂) ψ =
        covariantConvPreLp hN μG μN ξ p f₁ ψ + covariantConvPreLp hN μG μN ξ p f₂ ψ) ∧
    (∀ (c : ℂ) (f : C_c(G, ℂ)) (ψ : CovariantPreLp hN μG μN ξ p),
      covariantConvPreLp hN μG μN ξ p (c • f) ψ = c • covariantConvPreLp hN μG μN ξ p f ψ ∧
      covariantConvPreLp hN μG μN ξ p f (c • ψ) = c • covariantConvPreLp hN μG μN ξ p f ψ) ∧
    (∀ (f g : C_c(G, ℂ)),
      twistOperatorPreLp hN μG μN ξ p (ccConv μG f g) =
        covariantConvPreLp hN μG μN ξ p f (twistOperatorPreLp hN μG μN ξ p g)) :=
  ⟨fun f ψ ↦ norm_covariantConvPreLp_le hN μG μN hp f ψ,
   fun f g ψ ↦ CovariantPreLp.ext (covariantConv_assoc hN μG f g ψ.toCovariantSpace),
   fun f ψ₁ ψ₂ ↦ CovariantPreLp.ext
     (covariantConv_add_right hN μG f ψ₁.toCovariantSpace ψ₂.toCovariantSpace),
   fun f₁ f₂ ψ ↦ CovariantPreLp.ext (covariantConv_add_left hN μG f₁ f₂ ψ.toCovariantSpace),
   fun c f ψ ↦ ⟨CovariantPreLp.ext (covariantConv_smul_left hN μG c f ψ.toCovariantSpace),
     CovariantPreLp.ext (covariantConv_smul_right hN μG c f ψ.toCovariantSpace)⟩,
   fun f g ↦ twistOperatorPreLp_ccConv hN μG μN ξ p f g⟩
end PreLp
end NormBoundAndNormedModule
end
end Papers.arxiv_2103_04929
