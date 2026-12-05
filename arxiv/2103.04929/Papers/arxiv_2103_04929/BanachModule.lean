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

public import Papers.arxiv_2103_04929.TwistOperatorL1
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Banach Convolution Modules on Covariant `L^p` Spaces (`arXiv:2103.04929`, Section 4, Part 2b)

This module formalizes the Banach left `L^1(G)`-module convolution action on the covariant Banach
spaces `L^p_ξ(G, N)` (`1 ≤ p < ∞`), its locally almost everywhere integral formula, the Banach
`L^1(G)`-module homomorphism property of the character-twisted Weil operator
`T_ξ : L^1(G) → L^1_ξ(G, N)`, and the trivial-character and compact-subgroup module
identifications from Sections 2 and 4 (`main.tex` lines 206–211, 359–373, and 404–471) of Arash
Ghaani Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant Functions of
Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms.

## Main declarations

- `convolutionL_ccToLp`: bridge identifying `MeasureTheory.Lp.convolutionL` on `L^1(G) × L^p(G)`
  with `ccConv μG` on compactly supported continuous functions.
- `normalQuotientL1`, `normalQuotientL1_convolutionL`: norm-decreasing Banach algebra homomorphism
  `T_N : L^1(G) →L[ℂ] L^1(G ⧸ N)` intertwining `MeasureTheory.Lp.convolutionL`.
- `covariantLpConv`, `covariantLpConv_unique`, `covariantLpConv_assoc`, `thm_astLp`: unique
  contractive continuous bilinear extension `L^1(G) × L^p_ξ(G, N) → L^p_ξ(G, N)` making
  `L^p_ξ(G, N)` a Banach left `L^1(G)`-module.
- `ae_quotient_covariantLpConv_formula`, `thm_covariantLpConv_formula`: locally almost everywhere
  Bochner integral representation `(f *_G ψ)(x) = ∫_G f(y) ψ(y⁻¹ x) dλ_G(y)` for `f ∈ L^1(G)` and
  `ψ ∈ L^p_ξ(G, N)`.
- `prop_twistOperatorL1_module_hom`: left Banach `L^1(G)`-module homomorphism property
  `T_ξ(f *_G g) = f *_G T_ξ(g)` of `twistOperatorL1`.
- `remark_J1_L1_Lp`, `remark_NC_L1_Lp`, `remark_NC_L1_Lp_prob`: identifications of the extended
  covariant module action with `MeasureTheory.Lp.convolutionL` on `L^p(G ⧸ N)` when `ξ = 1` and
  on `L^p(G)` when `N ◁ G` is compact.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Sections 2 and 4):
  - `main.tex:188–195, 206–211`: `convolutionL_ccToLp`, `normalQuotientL1`,
    `normalQuotientL1_convolutionL`.
  - `main.tex:359–373` (Theorem ``): `covariantLpConv`,
    `covariantLpConv_ccToLp_ofCovariantSpace`, `norm_covariantLpConv_le`,
    `covariantLpConv_unique`, `covariantLpConv_assoc`, `thm_astLp`.
  - `main.tex:406–451` (Theorem ``): `ae_quotient_covariantLpConv_formula`,
    `thm_covariantLpConv_formula`.
  - `main.tex:455–465` (Proposition): `prop_twistOperatorL1_module_hom`.
  - `main.tex:466–468` (Remark): `remark_J1_L1_Lp`.
  - `main.tex:469–471` (Remark ``): `remark_NC_L1_Lp`, `remark_NC_L1_Lp_prob`.

## Formalization Notes

None.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

/-! ### Continuous linear and bilinear extension from dense subspaces -/

section BilinearExtend

private lemma t2Space_quotient_of_isClosed''' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

private lemma continuous_clm_apply {F H : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [SeminormedAddCommGroup H] [NormedSpace ℂ H] (y : F) :
    Continuous (fun L : F →L[ℂ] H ↦ L y) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ‖y‖) fun L₁ L₂ ↦ by
    rw [Real.coe_toNNReal _ (norm_nonneg y), dist_eq_norm, dist_eq_norm, ← _root_.sub_apply,
      mul_comm]
    exact (L₁ - L₂).le_opNorm y).continuous

private lemma ker_le_of_norm_le_mod {E₀ E F : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f₀ : E₀ →ₗ[ℂ] F} {i : E₀ →ₗ[ℂ] E} {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) :
    LinearMap.ker i ≤ LinearMap.ker f₀ := fun x hx ↦
  norm_le_zero_iff.mp <| (hf₀ x).trans (by rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero])

private noncomputable def denseRangeCLM_mod {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : LinearMap.range i →L[ℂ] F :=
  (((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le_mod hf₀)).comp
    i.quotKerEquivRange.symm.toLinearMap).mkContinuous C fun ⟨y, x, hxy⟩ ↦ by
      have hval : ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le_mod hf₀))
          (i.quotKerEquivRange.symm ⟨y, x, hxy⟩) = f₀ x := by
        have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨y, x, hxy⟩ := Subtype.ext hxy
        rw [← hq, LinearEquiv.symm_apply_apply]; rfl
      simpa [LinearMap.comp_apply, hval, ← hxy] using hf₀ x

private lemma denseRangeCLM_mod_apply {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    denseRangeCLM_mod f₀ i hf₀ ⟨i x, x, rfl⟩ = f₀ x := by
  change ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le_mod hf₀))
    (i.quotKerEquivRange.symm ⟨i x, x, rfl⟩) = f₀ x
  have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨i x, x, rfl⟩ := Subtype.ext rfl
  rw [← hq, LinearEquiv.symm_apply_apply]; rfl

private lemma denseRange_subtypeL_mod {E₀ E : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {i : E₀ →ₗ[ℂ] E} (hd : DenseRange i) :
    DenseRange (LinearMap.range i).subtypeL := by
  have hr : Set.range (LinearMap.range i).subtypeL = Set.range i := by ext y; simp
  rw [DenseRange, hr]; exact hd

private noncomputable def extendDenseOfNorm_mod {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : E →L[ℂ] F :=
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM_mod f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL_mod hd
  let h_cont : Continuous ((he_ui.isDenseInducing he_dense).extend g₀) :=
    (uniformContinuous_uniformly_extend he_ui he_dense g₀.uniformContinuous).continuous
  let h_eq := uniformly_extend_of_ind he_ui he_dense g₀.uniformContinuous
  { toFun := (he_ui.isDenseInducing he_dense).extend g₀
    map_add' := he_dense.induction_on₂
      (isClosed_eq (h_cont.comp continuous_add)
        ((h_cont.comp continuous_fst).add (h_cont.comp continuous_snd)))
      fun u v ↦ by simp only [h_eq, ← e.map_add, g₀.map_add]
    map_smul' := fun c b ↦ he_dense.induction_on b
      (isClosed_eq (h_cont.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp h_cont))
      fun u ↦ by rw [← map_smul]; simp only [h_eq, RingHom.id_apply, g₀.map_smul]
    cont := h_cont }

private lemma extendDenseOfNorm_mod_eq {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    extendDenseOfNorm_mod f₀ i hd hf₀ (i x) = f₀ x := by
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM_mod f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL_mod hd
  have h_eq := uniformly_extend_of_ind he_ui he_dense g₀.uniformContinuous ⟨i x, x, rfl⟩
  change (he_ui.isDenseInducing he_dense).extend g₀ (e ⟨i x, x, rfl⟩) = f₀ x
  rw [h_eq]; exact denseRangeCLM_mod_apply f₀ i hf₀ x

private lemma opNorm_extendDenseOfNorm_mod_le {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hC : 0 ≤ C) (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) :
    ‖extendDenseOfNorm_mod f₀ i hd hf₀‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ hd.induction ?_
    (isClosed_le (continuous_norm.comp (extendDenseOfNorm_mod f₀ i hd hf₀).continuous)
      (continuous_const.mul continuous_norm)) v
  rintro _ ⟨x, rfl⟩; rw [extendDenseOfNorm_mod_eq]; exact hf₀ x

private noncomputable def extendDenseBilinRight {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H) (iE : E₀ →ₗ[ℂ] E) (iF : F₀ →ₗ[ℂ] F)
    (hdF : DenseRange iF) {C : ℝ}
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) :
    E₀ →ₗ[ℂ] (F →L[ℂ] H) where
  toFun x := extendDenseOfNorm_mod (B₀ x) iF hdF fun w ↦ hB₀ x w
  map_add' x₁ x₂ := by
    refine ContinuousLinearMap.ext fun v ↦ hdF.induction ?_ (isClosed_eq
      (extendDenseOfNorm_mod (B₀ (x₁ + x₂)) iF hdF fun w ↦ hB₀ (x₁ + x₂) w).continuous
      (((extendDenseOfNorm_mod (B₀ x₁) iF hdF fun w ↦ hB₀ x₁ w) +
        (extendDenseOfNorm_mod (B₀ x₂) iF hdF fun w ↦ hB₀ x₂ w)).continuous)) v
    rintro _ ⟨y, rfl⟩
    rw [_root_.add_apply, extendDenseOfNorm_mod_eq, extendDenseOfNorm_mod_eq,
      extendDenseOfNorm_mod_eq, map_add, LinearMap.add_apply]
  map_smul' c x := by
    rw [RingHom.id_apply]
    refine ContinuousLinearMap.ext fun v ↦ hdF.induction ?_ (isClosed_eq
      (extendDenseOfNorm_mod (B₀ (c • x)) iF hdF fun w ↦ hB₀ (c • x) w).continuous
      ((c • extendDenseOfNorm_mod (B₀ x) iF hdF fun w ↦ hB₀ x w).continuous)) v
    rintro _ ⟨y, rfl⟩
    rw [_root_.smul_apply, extendDenseOfNorm_mod_eq, extendDenseOfNorm_mod_eq,
      map_smul, LinearMap.smul_apply]

private lemma opNorm_extendDenseBilinRight_le {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H) (iE : E₀ →ₗ[ℂ] E) (iF : F₀ →ₗ[ℂ] F)
    (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) (z : E₀) :
    ‖extendDenseBilinRight B₀ iE iF hdF hB₀ z‖ ≤ C * ‖iE z‖ :=
  opNorm_extendDenseOfNorm_mod_le (B₀ z) iF hdF (mul_nonneg hC (norm_nonneg _)) fun w ↦ hB₀ z w

private noncomputable def extendDenseBilin {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H) (iE : E₀ →ₗ[ℂ] E) (iF : F₀ →ₗ[ℂ] F)
    (hdE : DenseRange iE) (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) :
    E →L[ℂ] F →L[ℂ] H :=
  extendDenseOfNorm_mod (extendDenseBilinRight B₀ iE iF hdF hB₀) iE hdE
    (opNorm_extendDenseBilinRight_le B₀ iE iF hdF hC hB₀)

private lemma extendDenseBilin_eq {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H} {iE : E₀ →ₗ[ℂ] E} {iF : F₀ →ₗ[ℂ] F}
    (hdE : DenseRange iE) (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) (x : E₀) (y : F₀) :
    extendDenseBilin B₀ iE iF hdE hdF hC hB₀ (iE x) (iF y) = B₀ x y := by
  dsimp only [extendDenseBilin]
  rw [extendDenseOfNorm_mod_eq]
  exact extendDenseOfNorm_mod_eq (B₀ x) iF hdF (fun w ↦ hB₀ x w) y

private lemma opNorm_extendDenseBilin_le {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H} {iE : E₀ →ₗ[ℂ] E} {iF : F₀ →ₗ[ℂ] F}
    (hdE : DenseRange iE) (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) :
    ‖extendDenseBilin B₀ iE iF hdE hdF hC hB₀‖ ≤ C :=
  opNorm_extendDenseOfNorm_mod_le (extendDenseBilinRight B₀ iE iF hdF hB₀) iE hdE hC
    (opNorm_extendDenseBilinRight_le B₀ iE iF hdF hC hB₀)

private lemma norm_extendDenseBilin_le {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H} {iE : E₀ →ₗ[ℂ] E} {iF : F₀ →ₗ[ℂ] F}
    (hdE : DenseRange iE) (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖) (u : E) (v : F) :
    ‖extendDenseBilin B₀ iE iF hdE hdF hC hB₀ u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ((extendDenseBilin B₀ iE iF hdE hdF hC hB₀ u).le_opNorm v).trans <| mul_le_mul_of_nonneg_right
    ((extendDenseBilin B₀ iE iF hdE hdF hC hB₀).le_of_opNorm_le
      (opNorm_extendDenseBilin_le hdE hdF hC hB₀) u)
    (norm_nonneg v)

private lemma extendDenseBilin_unique {E₀ F₀ E F H : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {B₀ : E₀ →ₗ[ℂ] F₀ →ₗ[ℂ] H} {iE : E₀ →ₗ[ℂ] E} {iF : F₀ →ₗ[ℂ] F}
    (hdE : DenseRange iE) (hdF : DenseRange iF) {C : ℝ} (hC : 0 ≤ C)
    (hB₀ : ∀ x y, ‖B₀ x y‖ ≤ C * ‖iE x‖ * ‖iF y‖)
    (B' : E →L[ℂ] F →L[ℂ] H) (hB' : ∀ x y, B' (iE x) (iF y) = B₀ x y) :
    B' = extendDenseBilin B₀ iE iF hdE hdF hC hB₀ := by
  refine ContinuousLinearMap.ext fun u ↦ hdE.induction ?_
    (isClosed_eq B'.continuous (extendDenseBilin B₀ iE iF hdE hdF hC hB₀).continuous) u
  rintro _ ⟨x, rfl⟩
  refine ContinuousLinearMap.ext fun v ↦ hdF.induction ?_
    (isClosed_eq (B' (iE x)).continuous
      (extendDenseBilin B₀ iE iF hdE hdF hC hB₀ (iE x)).continuous) v
  rintro _ ⟨y, rfl⟩
  rw [hB' x y, extendDenseBilin_eq hdE hdF hC hB₀ x y]

private lemma assoc_of_dense {E₀ F₀ E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {iE : E₀ → E} {iF : F₀ → F} (hdE : DenseRange iE) (hdF : DenseRange iF)
    (M : E →L[ℂ] E →L[ℂ] E) (A : E →L[ℂ] F →L[ℂ] F)
    (h0 : ∀ (f₀ g₀ : E₀) (ψ₀ : F₀),
      A (M (iE f₀) (iE g₀)) (iF ψ₀) = A (iE f₀) (A (iE g₀) (iF ψ₀)))
    (f g : E) (ψ : F) :
    A (M f g) ψ = A f (A g ψ) := by
  have step1 : ∀ (f₀ g₀ : E₀) (v : F),
      A (M (iE f₀) (iE g₀)) v = A (iE f₀) (A (iE g₀) v) := fun f₀ g₀ v ↦
    hdF.induction (by rintro _ ⟨ψ₀, rfl⟩; exact h0 f₀ g₀ ψ₀)
      (isClosed_eq (A (M (iE f₀) (iE g₀))).continuous
        ((A (iE f₀)).continuous.comp (A (iE g₀)).continuous)) v
  have step2 : ∀ (f₀ : E₀) (u : E) (v : F),
      A (M (iE f₀) u) v = A (iE f₀) (A u v) := fun f₀ u v ↦
    hdE.induction (by rintro _ ⟨g₀, rfl⟩; exact step1 f₀ g₀ v)
      (isClosed_eq (((continuous_clm_apply v).comp A.continuous).comp (M (iE f₀)).continuous)
        ((A (iE f₀)).continuous.comp ((continuous_clm_apply v).comp A.continuous))) u
  exact hdE.induction (by rintro _ ⟨f₀, rfl⟩; exact step2 f₀ g ψ)
    (isClosed_eq (((continuous_clm_apply ψ).comp A.continuous).comp
      ((continuous_clm_apply g).comp M.continuous))
      ((continuous_clm_apply (A g ψ)).comp A.continuous)) f

private lemma intertwine_of_dense {E₀ F₀ E₁ F₁ G₁ E₂ F₂ G₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SeminormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    {iE : E₀ → E₁} {iF : F₀ → F₁} (hdE : DenseRange iE) (hdF : DenseRange iF)
    (A₁ : E₁ →L[ℂ] F₁ →L[ℂ] G₁) (A₂ : E₂ →L[ℂ] F₂ →L[ℂ] G₂)
    (S : E₁ →L[ℂ] E₂) (T : F₁ →L[ℂ] F₂) (U : G₁ →L[ℂ] G₂)
    (h0 : ∀ (x₀ : E₀) (y₀ : F₀),
      U (A₁ (iE x₀) (iF y₀)) = A₂ (S (iE x₀)) (T (iF y₀)))
    (x : E₁) (y : F₁) :
    U (A₁ x y) = A₂ (S x) (T y) := by
  have step1 : ∀ (x₀ : E₀) (v : F₁), U (A₁ (iE x₀) v) = A₂ (S (iE x₀)) (T v) := fun x₀ v ↦
    hdF.induction (by rintro _ ⟨y₀, rfl⟩; exact h0 x₀ y₀)
      (isClosed_eq (U.continuous.comp (A₁ (iE x₀)).continuous)
        ((A₂ (S (iE x₀))).continuous.comp T.continuous)) v
  exact hdE.induction (by rintro _ ⟨x₀, rfl⟩; exact step1 x₀ y)
    (isClosed_eq (U.continuous.comp ((continuous_clm_apply y).comp A₁.continuous))
      (((continuous_clm_apply (T y)).comp A₂.continuous).comp S.continuous)) x

end BilinearExtend

/-! ### Classical `L^1 * L^p` convolution bridge and quotient algebra homomorphism `T_N` -/

section ClassicalLpConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Bridge identifying `MeasureTheory.Lp.convolutionL` on `C_c(G, ℂ) × C_c(G, ℂ)` with `ccConv` for
any `1 ≤ q < ∞`. -/
@[simp] theorem convolutionL_ccToLp (μG : Measure G) [μG.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μG] [μG.InnerRegularCompactLTTop] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (f g : C_c(G, ℂ)) :
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG q hq (ccToLp 1 μG f) (ccToLp q μG g) =
      ccToLp q μG (ccConv μG f g) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ hq0 hq
    (fun s _ hμs ↦ (L1.integrable_coeFn (Set.LpToL1RestrictCLM (𝕜 := ℂ) s hμs _)).congr
      (Set.LpToL1RestrictCLM_coeFn s hμs _))
    (fun s _ hμs ↦ (L1.integrable_coeFn (Set.LpToL1RestrictCLM (𝕜 := ℂ) s hμs _)).congr
      (Set.LpToL1RestrictCLM_coeFn s hμs _))
    fun s _ hμs ↦ ?_)
  let T : Lp ℂ q μG →L[ℂ] ℂ := Set.setIntegralLp (𝕜 := ℂ) (F := ℂ) s hμs
  have hT (u : Lp ℂ q μG) : T u = ∫ x in s, u x ∂μG := Set.setIntegralLp_apply s hμs u
  have hf_int : Integrable (f : G → ℂ) μG :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hconv_eq :
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG q hq (ccToLp 1 μG f) (ccToLp q μG g) =
        ∫ y : G, (f : G → ℂ) y • Lp.leftTranslation μG q ℂ y (ccToLp q μG g) ∂μG := by
    rw [Lp.convolutionL_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccToLp 1 μG f] with y hy
    rw [hy]
  have hL (y : G) :
      T (Lp.leftTranslation μG q ℂ y (ccToLp q μG g)) = ∫ x in s, g (y⁻¹ * x) ∂μG := by
    rw [hT]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) y (ccToLp q μG g),
      (measurePreserving_mul_left μG y⁻¹).quasiMeasurePreserving.ae (coeFn_ccToLp q μG g)]
      with x h₁ h₂
    exact h₁.trans h₂
  let F : G → G → ℂ := fun x y ↦ f y * g (y⁻¹ * x)
  have hFc : Continuous (Function.uncurry F) :=
    (f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))
  have hFsupp (x y : G) (hxy : F x y ≠ 0) : y ∈ tsupport f ∧ y⁻¹ * x ∈ tsupport g :=
    ⟨subset_tsupport _ (left_ne_zero_of_mul hxy), subset_tsupport _ (right_ne_zero_of_mul hxy)⟩
  have hFs : HasCompactSupport (Function.uncurry F) :=
    TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem f.hasCompactSupport g.hasCompactSupport hFsupp
  have _ : IsFiniteMeasure (μG.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  rw [← hT, hconv_eq,
    ← T.integral_comp_comm (Lp.integrable_smul_leftTranslation hq hf_int (ccToLp q μG g))]
  simp_rw [map_smul, hL, ← integral_smul, smul_eq_mul]
  rw [integral_integral_swap_of_hasCompactSupport (f := fun y x ↦ F x y)
    (hFc.comp continuous_swap) (hFs.comp_homeomorph (Homeomorph.prodComm G G))]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [coeFn_ccToLp q μG (ccConv μG f g)] with x hx
  rw [hx, ccConv_apply]

end ClassicalLpConvolution

section QuotientAlgebraHom

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

/-- Bundled `ℂ`-linear quotient integration operator `T_N : C_c(G, ℂ) →ₗ[ℂ] C_c(G ⧸ N, ℂ)`. -/
noncomputable def normalQuotientIntegralCcLinear (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] :
    C_c(G, ℂ) →ₗ[ℂ] C_c(G ⧸ N, ℂ) where
  toFun := normalQuotientIntegralCc hN μN
  map_add' f g := by
    ext q; induction q using QuotientGroup.induction_on with | H x =>
    simp only [normalQuotientIntegralCc_mk, coe_add, Pi.add_apply]
    exact integral_add
      ((f.continuous.comp
        (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
        (hasCompactSupport_cosetRestrict hN f.hasCompactSupport x))
      ((g.continuous.comp
        (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
        (hasCompactSupport_cosetRestrict hN g.hasCompactSupport x))
  map_smul' c f := by
    ext q; induction q using QuotientGroup.induction_on with | H x =>
    simp only [RingHom.id_apply, normalQuotientIntegralCc_mk, coe_smul, Pi.smul_apply,
      smul_eq_mul, integral_const_mul]

/-- Evaluation of `normalQuotientIntegralCcLinear`. -/
@[simp] theorem normalQuotientIntegralCcLinear_apply (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] (f : C_c(G, ℂ)) :
    normalQuotientIntegralCcLinear hN μN f = normalQuotientIntegralCc hN μN f := by rfl

variable [T2Space G] [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- Contraction bound `‖T_N(f)‖_{L^1(G/N)} ≤ ‖f‖_{L^1(G)}` for `f ∈ C_c(G, ℂ)`. -/
theorem norm_normalQuotientIntegralCc_one_le (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ‖ccToLp 1 (normalQuotientHaar hN μG μN) (normalQuotientIntegralCc hN μN f)‖ ≤
      ‖ccToLp 1 μG f‖ := by
  have hfn_c : Continuous (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.continuous.norm
  have hfn_s : HasCompactSupport (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.hasCompactSupport.norm
  rw [norm_ccToLp_one, norm_ccToLp_one,
    ← integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfn_c hfn_s]
  refine integral_mono
    ((normalQuotientIntegralCc hN μN f).continuous.norm.integrable_of_hasCompactSupport
      (normalQuotientIntegralCc hN μN f).hasCompactSupport.norm)
    ((continuous_normalQuotientIntegral_of_hasCompactSupport hN μN hfn_c
      hfn_s).integrable_of_hasCompactSupport
      (hasCompactSupport_normalQuotientIntegral hN μN hfn_s)) fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H x =>
  rw [normalQuotientIntegralCc_mk, normalQuotientIntegral_mk]
  exact norm_integral_le_integral_norm _

/-- Unique continuous linear contraction `T_N : L^1(G) →L[ℂ] L^1(G ⧸ N)` extending
`normalQuotientIntegralCc hN μN` from `C_c(G, ℂ)`. -/
noncomputable def normalQuotientL1 (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] :
    Lp ℂ 1 μG →L[ℂ] Lp ℂ 1 (normalQuotientHaar hN μG μN) :=
  extendDenseOfNorm_mod (C := 1)
    ((ccToLp 1 (normalQuotientHaar hN μG μN)).comp (normalQuotientIntegralCcLinear hN μN))
    (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG) fun g ↦ by
      rw [LinearMap.comp_apply, normalQuotientIntegralCcLinear_apply, one_mul]
      exact norm_normalQuotientIntegralCc_one_le hN μG μN g

/-- Agreement of `normalQuotientL1` with `normalQuotientIntegralCc` on `C_c(G, ℂ)`. -/
@[simp] theorem normalQuotientL1_ccToLp (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (f : C_c(G, ℂ)) :
    normalQuotientL1 hN μG μN (ccToLp 1 μG f) =
      ccToLp 1 (normalQuotientHaar hN μG μN) (normalQuotientIntegralCc hN μN f) :=
  extendDenseOfNorm_mod_eq _ (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (C := 1) (fun g ↦ by
      rw [LinearMap.comp_apply, normalQuotientIntegralCcLinear_apply, one_mul]
      exact norm_normalQuotientIntegralCc_one_le hN μG μN g) f

/-- Operator norm bound `‖normalQuotientL1 hN μG μN‖ ≤ 1`. -/
theorem opNorm_normalQuotientL1_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] :
    ‖normalQuotientL1 hN μG μN‖ ≤ 1 :=
  opNorm_extendDenseOfNorm_mod_le _ (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    zero_le_one fun g ↦ by
      rw [LinearMap.comp_apply, normalQuotientIntegralCcLinear_apply, one_mul]
      exact norm_normalQuotientIntegralCc_one_le hN μG μN g

/-- Norm-decreasing property `‖T_N(f)‖_{L^1(G/N)} ≤ ‖f‖_{L^1(G)}` for `f ∈ L^1(G)`. -/
theorem norm_normalQuotientL1_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (f : Lp ℂ 1 μG) :
    ‖normalQuotientL1 hN μG μN f‖ ≤ ‖f‖ := by
  simpa using (normalQuotientL1 hN μG μN).le_of_opNorm_le (opNorm_normalQuotientL1_le hN μG μN) f

/-- The quotient projection `T_N : L^1(G) →L[ℂ] L^1(G ⧸ N)` is a norm-decreasing homomorphism of
Banach convolution algebras: `T_N(f *_G g) = T_N(f) *_{G/N} T_N(g)`. -/
theorem normalQuotientL1_convolutionL (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (f g : Lp ℂ 1 μG) :
    normalQuotientL1 hN μG μN (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top f g) =
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) (normalQuotientHaar hN μG μN) 1 ENNReal.one_ne_top
        (normalQuotientL1 hN μG μN f) (normalQuotientL1 hN μG μN g) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed''' hN
  have htw1 : ∀ h : C_c(G, ℂ),
      trivialCharEquivCc hN (twistOperator hN μN 1 h) = normalQuotientIntegralCc hN μN h :=
    fun h ↦ by
      ext q; induction q using QuotientGroup.induction_on with | H x =>
      rw [trivialCharEquivCc_apply, twistOperator_apply, normalQuotientIntegralCc_mk]; simp
  refine intertwine_of_dense (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) (normalQuotientHaar hN μG μN) 1 ENNReal.one_ne_top)
    (normalQuotientL1 hN μG μN) (normalQuotientL1 hN μG μN) (normalQuotientL1 hN μG μN)
    (fun f₀ g₀ ↦ ?_) f g
  rw [convolutionL_ccToLp, normalQuotientL1_ccToLp, normalQuotientL1_ccToLp,
    normalQuotientL1_ccToLp, convolutionL_ccToLp]
  congr 1
  have h1 := congrArg (trivialCharEquivCc hN) (thm_mult_Cc hN μG μN 1 f₀ g₀)
  rwa [htw1 (ccConv μG f₀ g₀), remark_J1_M1 hN μG μN f₀, htw1 g₀] at h1

end QuotientAlgebraHom

/-! ### Extended Banach left `L^1(G)`-module action on `CovariantLp` -/

section ExtendedCovariantModule

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

private noncomputable def covariantConvToLpBilin (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] :
    C_c(G, ℂ) →ₗ[ℂ] CovariantSpace G N ξ →ₗ[ℂ] CovariantLp hN μG μN ξ p where
  toFun f := (ofCovariantSpace hN μG μN ξ p).comp (covariantConvBilin hN μG ξ f)
  map_add' f₁ f₂ := LinearMap.ext fun ψ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c f := LinearMap.ext fun ψ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

private lemma covariantConvToLpBilin_apply (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (f : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ) :
    covariantConvToLpBilin hN μG μN ξ p f ψ =
      ofCovariantSpace hN μG μN ξ p (covariantConv hN μG f ψ) := by
  simp [covariantConvToLpBilin]

private lemma norm_covariantConvToLpBilin_le (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [hp : Fact (1 ≤ p)] (f : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ) :
    ‖covariantConvToLpBilin hN μG μN ξ p f ψ‖ ≤
      1 * ‖ccToLp 1 μG f‖ * ‖ofCovariantSpace hN μG μN ξ p ψ‖ := by
  rw [covariantConvToLpBilin_apply, one_mul, norm_ofCovariantSpace, norm_ccToLp,
    norm_ofCovariantSpace]
  exact thm_covariantConv_lp_bound hN μG μN hp.out f ψ

/-- Continuous bilinear Banach left `L^1(G)`-module action
`L^1(G) →L[ℂ] L^p_ξ(G, N) →L[ℂ] L^p_ξ(G, N)` extending `covariantConv hN μG` (`1 ≤ p < ∞`). -/
noncomputable def covariantLpConv (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] :
    Lp ℂ 1 μG →L[ℂ] CovariantLp hN μG μN ξ p →L[ℂ] CovariantLp hN μG μN ξ p :=
  extendDenseBilin (covariantConvToLpBilin hN μG μN ξ p) (ccToLp 1 μG)
    (ofCovariantSpace hN μG μN ξ p) (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) zero_le_one
    (norm_covariantConvToLpBilin_le hN μG μN ξ p)

/-- Agreement of `covariantLpConv` with `covariantConv` on `C_c(G, ℂ) × 𝒞_ξ(G, N)`. -/
@[simp] theorem covariantLpConv_ccToLp_ofCovariantSpace (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (f : C_c(G, ℂ))
    (ψ : CovariantSpace G N ξ) :
    covariantLpConv hN μG μN ξ p (ccToLp 1 μG f) (ofCovariantSpace hN μG μN ξ p ψ) =
      ofCovariantSpace hN μG μN ξ p (covariantConv hN μG f ψ) := by
  rw [covariantLpConv, extendDenseBilin_eq (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) zero_le_one
    (norm_covariantConvToLpBilin_le hN μG μN ξ p) f ψ, covariantConvToLpBilin_apply]

/-- Operator norm bound `‖covariantLpConv hN μG μN ξ p‖ ≤ 1`. -/
theorem opNorm_covariantLpConv_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] :
    ‖covariantLpConv hN μG μN ξ p‖ ≤ 1 :=
  opNorm_extendDenseBilin_le (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) zero_le_one
    (norm_covariantConvToLpBilin_le hN μG μN ξ p)

/-- Banach module norm inequality `‖f *_G 𝔄‖_{(p)} ≤ ‖f‖_{L^1(G)} * ‖𝔄‖_{(p)}` for every
`f ∈ L^1(G)` and `𝔄 ∈ L^p_ξ(G, N)`. -/
theorem norm_covariantLpConv_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (f : Lp ℂ 1 μG) (𝔄 : CovariantLp hN μG μN ξ p) :
    ‖covariantLpConv hN μG μN ξ p f 𝔄‖ ≤ ‖f‖ * ‖𝔄‖ := by
  rw [covariantLpConv, ← one_mul ‖f‖]
  exact norm_extendDenseBilin_le (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) zero_le_one
    (norm_covariantConvToLpBilin_le hN μG μN ξ p) f 𝔄

/-- Uniqueness of `covariantLpConv` among continuous bilinear maps
`L^1(G) →L[ℂ] L^p_ξ(G, N) →L[ℂ] L^p_ξ(G, N)` agreeing with `covariantConv` on
`C_c(G, ℂ) × 𝒞_ξ(G, N)`. -/
theorem covariantLpConv_unique (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)]
    (B : Lp ℂ 1 μG →L[ℂ] CovariantLp hN μG μN ξ p →L[ℂ] CovariantLp hN μG μN ξ p)
    (hB : ∀ (f : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ),
      B (ccToLp 1 μG f) (ofCovariantSpace hN μG μN ξ p ψ) =
        ofCovariantSpace hN μG μN ξ p (covariantConv hN μG f ψ)) :
    B = covariantLpConv hN μG μN ξ p :=
  extendDenseBilin_unique (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) zero_le_one
    (norm_covariantConvToLpBilin_le hN μG μN ξ p) B fun f ψ ↦ by
      rw [hB f ψ, covariantConvToLpBilin_apply]

/-- Left Banach `L^1(G)`-module associativity `(f *_G g) *_G 𝔄 = f *_G (g *_G 𝔄)` on
`L^p_ξ(G, N)`. -/
theorem covariantLpConv_assoc (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (f g : Lp ℂ 1 μG) (𝔄 : CovariantLp hN μG μN ξ p) :
    covariantLpConv hN μG μN ξ p
        (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top f g) 𝔄 =
      covariantLpConv hN μG μN ξ p f (covariantLpConv hN μG μN ξ p g 𝔄) :=
  assoc_of_dense (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top) (covariantLpConv hN μG μN ξ p)
    (fun f₀ g₀ ψ₀ ↦ by simp [covariantConv_assoc hN μG f₀ g₀ ψ₀]) f g 𝔄

/-- Existence and uniqueness of the continuous bilinear extension
`L^1(G) × L^p_ξ(G, N) → L^p_ξ(G, N)` of `covariantConv` making `L^p_ξ(G, N)` a contractive left
Banach `L^1(G)`-module (`1 ≤ p < ∞`). -/
theorem thm_astLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] :
    ∃! B : Lp ℂ 1 μG →L[ℂ] CovariantLp hN μG μN ξ p →L[ℂ] CovariantLp hN μG μN ξ p,
      (∀ (f : C_c(G, ℂ)) (ψ : CovariantSpace G N ξ),
        B (ccToLp 1 μG f) (ofCovariantSpace hN μG μN ξ p ψ) =
          ofCovariantSpace hN μG μN ξ p (covariantConv hN μG f ψ)) ∧
      (∀ (f : Lp ℂ 1 μG) (𝔄 : CovariantLp hN μG μN ξ p), ‖B f 𝔄‖ ≤ ‖f‖ * ‖𝔄‖) ∧
      (∀ (f g : Lp ℂ 1 μG) (𝔄 : CovariantLp hN μG μN ξ p),
        B (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top f g) 𝔄 =
          B f (B g 𝔄)) := by
  exact ⟨covariantLpConv hN μG μN ξ p,
    ⟨covariantLpConv_ccToLp_ofCovariantSpace hN μG μN ξ p,
     norm_covariantLpConv_le hN μG μN ξ p,
     covariantLpConv_assoc hN μG μN ξ p⟩,
    fun B hB ↦ covariantLpConv_unique hN μG μN ξ p B hB.1⟩

end ExtendedCovariantModule

/-! ### Locally almost everywhere integral formula for `f *_G ψ` on `L^1(G) × L^p_ξ(G, N)` -/

section ConvolutionFormula

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {N : Subgroup G} [N.Normal]

private noncomputable def convMaj (μG : Measure G) {ξ : PontryaginDual N}
    (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) (q : G ⧸ N) : ℝ :=
  ∫ y : G, ‖g y‖ * quotientNorm N ⇑φ ((y : G ⧸ N)⁻¹ * q) ∂μG

private lemma convMaj_nonneg (μG : Measure G) {ξ : PontryaginDual N}
    (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) (q : G ⧸ N) : 0 ≤ convMaj μG g φ q :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (quotientNorm_nonneg N _ _)

variable [IsTopologicalGroup G]

private lemma hasCompactSupport_convMaj (hN : IsClosed (N : Set G)) (μG : Measure G)
    {ξ : PontryaginDual N} (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) :
    HasCompactSupport (convMaj μG g φ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed''' hN
  let KQ : Set (G ⧸ N) :=
    ((QuotientGroup.mk : G → G ⧸ N) '' tsupport g) *
      ((QuotientGroup.mk : G → G ⧸ N) '' tsupport φ)
  have hKQc : IsCompact KQ := (g.hasCompactSupport.image QuotientGroup.continuous_mk).mul
    (isCompact_image_tsupport_of_rightInvariant hN φ.hasCompactQuotientSupport'
      φ.norm_mul_subgroup)
  refine HasCompactSupport.intro' hKQc hKQc.isClosed fun q hq ↦ ?_
  dsimp only [convMaj]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ tsupport g
  · have hyq : (y : G ⧸ N)⁻¹ * q ∉ (QuotientGroup.mk : G → G ⧸ N) '' tsupport φ := fun hmem ↦
      hq ⟨(y : G ⧸ N), ⟨y, hy, rfl⟩, (y : G ⧸ N)⁻¹ * q, hmem, mul_inv_cancel_left _ _⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((y : G ⧸ N)⁻¹ * q)
    have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyq ⟨z, hm, hz⟩
    rw [← hz, quotientNorm_mk_of_isCovariant φ.isCovariant' z, hz0, norm_zero, mul_zero]
  · simp [image_eq_zero_of_notMem_tsupport hy]

variable [BorelSpace G]

private lemma continuous_convMaj (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {ξ : PontryaginDual N} (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) :
    Continuous (convMaj μG g φ) := by
  have hφq : Continuous (quotientNorm N ⇑φ) := by
    rw [quotientNorm_eq_descendCoset φ.norm_mul_subgroup]
    exact continuous_descendCoset φ.continuous.norm φ.norm_mul_subgroup
  refine TauCeti.continuous_integral_of_compact_support (K := tsupport g) μG g.hasCompactSupport
    ((g.continuous.norm.comp continuous_snd).mul
      (hφq.comp (((QuotientGroup.continuous_mk.comp continuous_snd).inv).mul continuous_fst)))
    fun q y hne ↦ subset_tsupport g <| Function.mem_support.mpr fun h0 ↦
      hne (by simp [h0])

private lemma ofReal_convMaj_mk (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {ξ : PontryaginDual N} (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) (x : G) :
    ENNReal.ofReal (convMaj μG g φ (x : G ⧸ N)) = ∫⁻ y : G, ‖g y‖ₑ * ‖φ (y⁻¹ * x)‖ₑ ∂μG := by
  have hpt : ∀ y : G, ‖g y‖ * quotientNorm N ⇑φ ((y : G ⧸ N)⁻¹ * (x : G ⧸ N)) =
      ‖g y‖ * ‖φ (y⁻¹ * x)‖ := fun y ↦ by
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      quotientNorm_mk_of_isCovariant φ.isCovariant' (y⁻¹ * x)]
  have hint : Integrable (fun y : G ↦ ‖g y‖ * ‖φ (y⁻¹ * x)‖) μG :=
    (g.continuous.norm.mul (φ.continuous.norm.comp
      (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      g.hasCompactSupport.norm.mul_right
  dsimp only [convMaj]
  rw [integral_congr_ae (Eventually.of_forall hpt),
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact lintegral_congr fun y ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

private lemma eLpNorm_convMaj_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {ξ : PontryaginDual N} {p : ℝ} (hp : 1 ≤ p)
    (g : C_c(G, ℂ)) (φ : CovariantSpace G N ξ) :
    eLpNorm (convMaj μG g φ) (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) ≤
      ENNReal.ofReal (‖ccToLp 1 μG g‖ * covariantLpNorm hN μG μN p φ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed''' hN
  let ν := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hφq_cont : Continuous (quotientNorm N ⇑φ) := by
    rw [quotientNorm_eq_descendCoset φ.norm_mul_subgroup]
    exact continuous_descendCoset φ.continuous.norm φ.norm_mul_subgroup
  let Kg : Set G := tsupport g
  let Kφ : Set (G ⧸ N) := (QuotientGroup.mk : G → G ⧸ N) '' tsupport φ
  let KQ : Set (G ⧸ N) := ((QuotientGroup.mk : G → G ⧸ N) '' Kg) * Kφ
  have hKQc : IsCompact KQ := (g.hasCompactSupport.image QuotientGroup.continuous_mk).mul
    (isCompact_image_tsupport_of_rightInvariant hN φ.hasCompactQuotientSupport'
      φ.norm_mul_subgroup)
  have : Fact (ν KQ < ∞) := ⟨hKQc.measure_lt_top⟩
  have : Fact (μG Kg < ∞) := ⟨g.hasCompactSupport.measure_lt_top⟩
  let F : G ⧸ N → G → ℝ := fun q y ↦ ‖g y‖ * quotientNorm N ⇑φ ((y : G ⧸ N)⁻¹ * q)
  have hFc : Continuous (Function.uncurry F) :=
    (g.continuous.norm.comp continuous_snd).mul
      (hφq_cont.comp (((QuotientGroup.continuous_mk.comp continuous_snd).inv).mul continuous_fst))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine (hKQc.prod g.hasCompactSupport).closure_of_subset fun r hr ↦ ?_
    have hy : r.2 ∈ Kg := subset_tsupport g <| Function.mem_support.mpr fun h0 ↦
      hr (by change F r.1 r.2 = 0; simp [F, h0])
    have hq : (r.2 : G ⧸ N)⁻¹ * r.1 ∈ Kφ := by
      by_contra hnot
      obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((r.2 : G ⧸ N)⁻¹ * r.1)
      have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ⟨z, hm, hz⟩
      exact hr (by
        change F r.1 r.2 = 0; dsimp only [F]
        rw [← hz, quotientNorm_mk_of_isCovariant φ.isCovariant' z, hz0, norm_zero, mul_zero])
    exact ⟨⟨(r.2 : G ⧸ N), ⟨r.2, hy, rfl⟩, (r.2 : G ⧸ N)⁻¹ * r.1, hq,
      mul_inv_cancel_left _ _⟩, hy⟩
  let Fe : G ⧸ N → G → ℝ≥0∞ := fun q y ↦ ENNReal.ofReal (F q y)
  have hFe_meas : Measurable (Function.uncurry Fe) :=
    ENNReal.measurable_ofReal.comp (hFs.stronglyMeasurable_of_prod hFc).measurable
  have hMink := TauCeti.lintegral_Lp_lintegral_le
    (μ := ν.restrict KQ) (ν := μG.restrict Kg) hFe_meas.aemeasurable hp
  have hLHS : eLpNorm (convMaj μG g φ) (ENNReal.ofReal p) ν ≤
      (∫⁻ q in KQ, (∫⁻ y in Kg, Fe q y ∂μG) ^ p ∂ν) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (continuous_convMaj μG g φ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hsupp_Q : ∫⁻ q : G ⧸ N, ‖convMaj μG g φ q‖ₑ ^ p ∂ν =
        ∫⁻ q in KQ, ‖convMaj μG g φ q‖ₑ ^ p ∂ν :=
      (setLIntegral_eq_of_support_subset fun q hq ↦ by_contra fun hnot ↦ hq <| by
        have h0 : convMaj μG g φ q = 0 := by
          dsimp only [convMaj]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only [Pi.zero_apply]
          by_cases hy : y ∈ Kg
          · have hyq : (y : G ⧸ N)⁻¹ * q ∉ Kφ := fun hm ↦
              hnot ⟨(y : G ⧸ N), ⟨y, hy, rfl⟩, (y : G ⧸ N)⁻¹ * q, hm, mul_inv_cancel_left _ _⟩
            obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((y : G ⧸ N)⁻¹ * q)
            have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyq ⟨z, hm, hz⟩
            rw [← hz, quotientNorm_mk_of_isCovariant φ.isCovariant' z, hz0, norm_zero, mul_zero]
          · simp [image_eq_zero_of_notMem_tsupport hy]
        simp [h0, ENNReal.zero_rpow_of_pos hp0]).symm
    rw [hsupp_Q]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun q ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
      (by positivity)
    have hInt_F : Integrable (F q) μG :=
      (hFc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        g.hasCompactSupport.norm.mul_right
    have hset_y : ∫⁻ y : G, Fe q y ∂μG = ∫⁻ y in Kg, Fe q y ∂μG :=
      (setLIntegral_eq_of_support_subset fun y hy ↦ by_contra fun hnot ↦
        hy (by simp [Fe, F, image_eq_zero_of_notMem_tsupport hnot])).symm
    rw [← ofReal_norm, Real.norm_of_nonneg (convMaj_nonneg μG g φ q), convMaj,
      ofReal_integral_eq_lintegral_ofReal hInt_F
        (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (quotientNorm_nonneg N _ _)),
      hset_y]
  have hφ_rpow : (∫⁻ q : G ⧸ N, ENNReal.ofReal (quotientNorm N ⇑φ q) ^ p ∂ν) ^ (1 / p) =
      ENNReal.ofReal (covariantLpNorm hN μG μN p φ) := by
    rw [covariantLpNorm_of_pos hN μG μN hp0 φ,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (covariantAbsPow_nonneg hN p hp0 φ))
        (by positivity),
      ofReal_integral_eq_lintegral_ofReal
        ((map_continuous (covariantAbsPow hN p hp0 φ)).integrable_of_hasCompactSupport
          (covariantAbsPow hN p hp0 φ).hasCompactSupport)
        (Eventually.of_forall (covariantAbsPow_nonneg hN p hp0 φ))]
    congr 1; refine lintegral_congr fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H z =>
    rw [quotientNorm_mk_of_isCovariant φ.isCovariant' z, covariantAbsPow_mk,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hRHS : ∫⁻ y in Kg, (∫⁻ q in KQ, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG ≤
      ENNReal.ofReal (‖ccToLp 1 μG g‖ * covariantLpNorm hN μG μN p φ) := by
    calc
      ∫⁻ y in Kg, (∫⁻ q in KQ, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG
          ≤ ∫⁻ y : G, (∫⁻ q : G ⧸ N, Fe q y ^ p ∂ν) ^ (1 / p) ∂μG :=
            (setLIntegral_le_lintegral Kg _).trans (lintegral_mono fun y ↦
              ENNReal.rpow_le_rpow (setLIntegral_le_lintegral KQ _) (by positivity))
      _ = ∫⁻ y : G, ‖g y‖ₑ * ENNReal.ofReal (covariantLpNorm hN μG μN p φ) ∂μG := by
            refine lintegral_congr fun y ↦ ?_
            have hpt : ∀ q : G ⧸ N, Fe q y ^ p = ‖g y‖ₑ ^ p *
                ENNReal.ofReal (quotientNorm N ⇑φ ((y : G ⧸ N)⁻¹ * q)) ^ p := fun q ↦ by
              simp only [Fe, F, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
                ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            simp_rw [hpt]
            have hmeas_q : Measurable (fun q : G ⧸ N ↦
                ENNReal.ofReal (quotientNorm N ⇑φ ((y : G ⧸ N)⁻¹ * q)) ^ p) :=
              ((ENNReal.continuous_ofReal.comp
                (hφq_cont.comp (continuous_const.mul continuous_id))).measurable).pow_const p
            rw [lintegral_const_mul _ hmeas_q]
            have hemb : MeasurableEmbedding (fun q : G ⧸ N ↦ (y : G ⧸ N)⁻¹ * q) :=
              (Homeomorph.mulLeft (y : G ⧸ N)⁻¹).toMeasurableEquiv.measurableEmbedding
            have himg := hemb.lintegral_map (μ := ν)
              (fun q : G ⧸ N ↦ ENNReal.ofReal (quotientNorm N ⇑φ q) ^ p)
            rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := ν) (y : G ⧸ N)⁻¹] at himg
            rw [← himg, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hφ_rpow,
              ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ = (∫⁻ y : G, ‖g y‖ₑ ∂μG) * ENNReal.ofReal (covariantLpNorm hN μG μN p φ) :=
            lintegral_mul_const _ (map_continuous g).eNorm.measurable
      _ = ENNReal.ofReal (‖ccToLp 1 μG g‖ * covariantLpNorm hN μG μN p φ) := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), norm_ccToLp,
              ENNReal.ofReal_toReal
                ((map_continuous g).memLp_of_hasCompactSupport g.hasCompactSupport).eLpNorm_ne_top,
              eLpNorm_one_eq_lintegral_eNorm (map_continuous g).aestronglyMeasurable]
  exact (hLHS.trans hMink).trans hRHS

private lemma summable_pair_mul_of_nonneg (e : ℕ ≃ ℕ × ℕ) {a b : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (hb0 : ∀ k, 0 ≤ b k) (ha : Summable a) (hb : Summable b) :
    Summable fun m : ℕ ↦ a (e m).1 * b (e m).2 := by
  refine summable_of_sum_le (fun m ↦ mul_nonneg (ha0 _) (hb0 _))
    (c := (∑' j, a j) * (∑' k, b k)) fun s ↦ ?_
  let M : ℕ := s.sup (fun m ↦ max (e m).1 (e m).2) + 1
  have hsub : s.image e ⊆ Finset.range M ×ˢ Finset.range M := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    have hle : max (e m).1 (e m).2 ≤ s.sup (fun n ↦ max (e n).1 (e n).2) :=
      Finset.le_sup (f := fun n ↦ max (e n).1 (e n).2) hm
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hle)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hle))⟩
  calc
    ∑ m ∈ s, a (e m).1 * b (e m).2
        = ∑ p ∈ s.image e, a p.1 * b p.2 :=
          (Finset.sum_image (f := fun r : ℕ × ℕ ↦ a r.1 * b r.2) fun _ _ _ _ h ↦ e.injective h).symm
    _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, a p.1 * b p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (ha0 _) (hb0 _)
    _ = (∑ j ∈ Finset.range M, a j) * (∑ k ∈ Finset.range M, b k) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' j, a j) * (∑' k, b k) :=
          mul_le_mul (ha.sum_le_tsum (Finset.range M) fun j _ ↦ ha0 j)
            (hb.sum_le_tsum (Finset.range M) fun k _ ↦ hb0 k)
            (Finset.sum_nonneg fun k _ ↦ hb0 k) (tsum_nonneg ha0)

private lemma lintegral_tsum_rpow_lt_top_of_eLpNorm_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {p : ℝ} (hp : 1 ≤ p) {H : ℕ → X → ℝ} {c : ℕ → ℝ}
    (hH_nn : ∀ m q, 0 ≤ H m q) (hH_meas : ∀ m, Measurable (H m))
    (hH_mem : ∀ m, MemLp (H m) (ENNReal.ofReal p) ν)
    (hc_nn : ∀ m, 0 ≤ c m) (hc_sum : Summable c)
    (hH_le : ∀ m, eLpNorm (H m) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (c m)) :
    ∫⁻ q : X, (∑' m : ℕ, ENNReal.ofReal (H m q)) ^ p ∂ν < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine lt_of_le_of_lt ?_ (ENNReal.rpow_lt_top_of_nonneg hp0.le
    (x := ENNReal.ofReal (∑' m, c m)) ENNReal.ofReal_ne_top)
  let S : ℕ → X → ℝ≥0∞ := fun n q ↦ ∑ m ∈ Finset.range n, ENNReal.ofReal (H m q)
  have hS_meas : ∀ n, Measurable (fun q ↦ S n q ^ p) := fun n ↦
    (Finset.measurable_sum _ fun m _ ↦ ENNReal.measurable_ofReal.comp (hH_meas m)).pow_const p
  have hS_mono : Monotone (fun n q ↦ S n q ^ p) := fun n₁ n₂ hn q ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hn)) hp0.le
  have hS_sup : ∀ q, (⨆ n, S n q ^ p) = (∑' m : ℕ, ENNReal.ofReal (H m q)) ^ p := fun q ↦ by
    have htend : Tendsto (fun n ↦ S n q ^ p) atTop
        (𝓝 ((∑' m : ℕ, ENNReal.ofReal (H m q)) ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        (ENNReal.tendsto_nat_tsum fun m ↦ ENNReal.ofReal (H m q))
    have hbdd : BddAbove (Set.range fun n ↦ S n q ^ p) := by
      refine ⟨(∑' m : ℕ, ENNReal.ofReal (H m q)) ^ p, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact ENNReal.rpow_le_rpow (sum_le_tsum (f := fun m ↦ ENNReal.ofReal (H m q)) _) hp0.le
    exact tendsto_nhds_unique (tendsto_atTop_ciSup (fun a b hab ↦ hS_mono hab q) hbdd) htend
  rw [← lintegral_congr hS_sup, lintegral_iSup hS_meas hS_mono]
  refine iSup_le fun n ↦ ?_
  let Sr : X → ℝ := ∑ m ∈ Finset.range n, H m
  have hSr_mem : MemLp Sr (ENNReal.ofReal p) ν :=
    memLp_finsetSum' (Finset.range n) fun m _ ↦ hH_mem m
  have hSr_eq : ∀ q, S n q = ‖Sr q‖ₑ := fun q ↦ by
    have hval : Sr q = ∑ m ∈ Finset.range n, H m q := Finset.sum_apply q (Finset.range n) H
    rw [← ofReal_norm, Real.norm_of_nonneg (hval ▸ Finset.sum_nonneg fun m _ ↦ hH_nn m q), hval]
    exact (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hH_nn m q).symm
  have hlint_Sr : ∫⁻ q, S n q ^ p ∂ν = (eLpNorm Sr (ENNReal.ofReal p) ν) ^ p := by
    simp_rw [hSr_eq]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      hSr_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [hlint_Sr]; refine ENNReal.rpow_le_rpow ?_ hp0.le
  calc
    eLpNorm Sr (ENNReal.ofReal p) ν
        ≤ ∑ m ∈ Finset.range n, eLpNorm (H m) (ENNReal.ofReal p) ν :=
          eLpNorm_sum_le (f := H) (s := Finset.range n) hp1
    _ ≤ ∑ m ∈ Finset.range n, ENNReal.ofReal (c m) := Finset.sum_le_sum fun m _ ↦ hH_le m
    _ = ENNReal.ofReal (∑ m ∈ Finset.range n, c m) :=
          (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hc_nn m).symm
    _ ≤ ENNReal.ofReal (∑' m, c m) :=
          ENNReal.ofReal_le_ofReal (hc_sum.sum_le_tsum (Finset.range n) fun m _ ↦ hc_nn m)

private lemma ae_tsum_convMaj_lt_top (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {ξ : PontryaginDual N} {p : ℝ} [hp : Fact (1 ≤ p)]
    {Δf : ℕ → C_c(G, ℂ)} {Δψ : ℕ → CovariantSpace G N ξ}
    (hf : Summable fun j ↦ ‖ccToLp 1 μG (Δf j)‖)
    (hψ : Summable fun k ↦ covariantLpNorm hN μG μN p (Δψ k)) :
    ∀ᵐ q ∂(normalQuotientHaar hN μG μN),
      (∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (convMaj μG (Δf j) (Δψ k) q)) < ∞ := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed''' hN
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × ℕ) := ⟨Nat.pairEquiv.symm⟩
  have hc_sum : Summable (fun m ↦
      ‖ccToLp 1 μG (Δf (e m).1)‖ * covariantLpNorm hN μG μN p (Δψ (e m).2)) :=
    summable_pair_mul_of_nonneg e (a := fun j ↦ ‖ccToLp 1 μG (Δf j)‖)
      (b := fun k ↦ covariantLpNorm hN μG μN p (Δψ k))
      (fun j ↦ norm_nonneg (ccToLp 1 μG (Δf j)))
      (fun k ↦ covariantLpNorm_nonneg hN μG μN p (Δψ k)) hf hψ
  have hBp_lt := lintegral_tsum_rpow_lt_top_of_eLpNorm_le (normalQuotientHaar hN μG μN) hp.out
    (H := fun m ↦ convMaj μG (Δf (e m).1) (Δψ (e m).2))
    (c := fun m ↦ ‖ccToLp 1 μG (Δf (e m).1)‖ * covariantLpNorm hN μG μN p (Δψ (e m).2))
    (fun m q ↦ convMaj_nonneg μG (Δf (e m).1) (Δψ (e m).2) q)
    (fun m ↦ (continuous_convMaj μG (Δf (e m).1) (Δψ (e m).2)).measurable)
    (fun m ↦ (continuous_convMaj μG (Δf (e m).1) (Δψ (e m).2)).memLp_of_hasCompactSupport
      (hasCompactSupport_convMaj hN μG (Δf (e m).1) (Δψ (e m).2)))
    (fun m ↦ mul_nonneg (norm_nonneg (ccToLp 1 μG (Δf (e m).1)))
      (covariantLpNorm_nonneg hN μG μN p (Δψ (e m).2)))
    hc_sum
    (fun m ↦ eLpNorm_convMaj_le hN μG μN hp.out (Δf (e m).1) (Δψ (e m).2))
  have hB_meas : Measurable (fun q : G ⧸ N ↦
      ∑' m : ℕ, ENNReal.ofReal (convMaj μG (Δf (e m).1) (Δψ (e m).2) q)) :=
    Measurable.tsum fun m ↦
      ENNReal.measurable_ofReal.comp (continuous_convMaj μG (Δf (e m).1) (Δψ (e m).2)).measurable
  filter_upwards [ae_lt_top (hB_meas.pow_const p) hBp_lt.ne] with q hq
  have hBq : (∑' m : ℕ, ENNReal.ofReal (convMaj μG (Δf (e m).1) (Δψ (e m).2) q)) < ∞ := by
    by_contra htop
    rw [not_lt_top_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos hp0] at hq
    exact lt_irrefl ∞ hq
  have heq : (∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (convMaj μG (Δf j) (Δψ k) q)) =
      ∑' m : ℕ, ENNReal.ofReal (convMaj μG (Δf (e m).1) (Δψ (e m).2) q) :=
    (tsum_prod (f := fun j k ↦ ENNReal.ofReal (convMaj μG (Δf j) (Δψ k) q))).symm.trans
      (e.tsum_eq fun r : ℕ × ℕ ↦ ENNReal.ofReal (convMaj μG (Δf r.1) (Δψ r.2) q)).symm
  rwa [heq]

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma ae_tendsto_rapid_ccToLp_one (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (f : Lp ℂ 1 μG) {fSeq : ℕ → C_c(G, ℂ)}
    (hf_lt : ∀ n : ℕ, ‖ccToLp 1 μG (fSeq n) - f‖ < (2⁻¹ : ℝ) ^ (n + 2)) :
    ∀ᵐ y ∂μG, Tendsto (fun n ↦ (fSeq n : G → ℂ) y) atTop (𝓝 ((f : G → ℂ) y)) := by
  have hf_int : Integrable (f : G → ℂ) μG := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hlint_n : ∀ n, ∫⁻ y : G, ‖(fSeq n : G → ℂ) y - (f : G → ℂ) y‖ₑ ∂μG ≤
      (2⁻¹ : ℝ≥0∞) ^ (n + 2) := fun n ↦ by
    have h1 : ∫⁻ y : G, ‖(fSeq n : G → ℂ) y - (f : G → ℂ) y‖ₑ ∂μG =
        eLpNorm (ccToLp 1 μG (fSeq n) - f) 1 μG := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ccToLp 1 μG (fSeq n)) f, coeFn_ccToLp 1 μG (fSeq n)]
        with y hsub hc
      simp only [Pi.sub_apply] at hsub; rw [hsub, hc]
    have hfin : eLpNorm (ccToLp 1 μG (fSeq n) - f) 1 μG ≠ ∞ := (Lp.memLp _).eLpNorm_ne_top
    rw [h1, ← ENNReal.ofReal_toReal hfin, ← Lp.norm_def]
    have hle := ENNReal.ofReal_le_ofReal (hf_lt n).le
    rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_ofNat] at hle
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) < ∞ := by
    simp_rw [pow_add]; rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (ENNReal.tsum_geometric_two ▸ (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)).lt_top
  have haesm_n : ∀ n, AEMeasurable (fun y : G ↦ ‖(fSeq n : G → ℂ) y - (f : G → ℂ) y‖ₑ) μG :=
    fun n ↦ ((fSeq n).continuous.aestronglyMeasurable.sub hf_int.aestronglyMeasurable).eNorm
  have hsum_lt : ∫⁻ y : G, (∑' n : ℕ, ‖(fSeq n : G → ℂ) y - (f : G → ℂ) y‖ₑ) ∂μG < ∞ := by
    rw [lintegral_tsum haesm_n]; exact lt_of_le_of_lt (tsum_le_tsum hlint_n) hgeom
  filter_upwards [ae_lt_top' (AEMeasurable.tsum haesm_n) hsum_lt.ne] with y hy
  have hen := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hnorm0 : Tendsto (fun n ↦ ‖(fSeq n : G → ℂ) y - (f : G → ℂ) y‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, toReal_eNorm] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

private lemma rapid_conv_seq_tendsto_and_summable (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (f : Lp ℂ 1 μG)
    (𝔄 : CovariantLp hN μG μN ξ p) {fSeq : ℕ → C_c(G, ℂ)}
    (hf_lt : ∀ n : ℕ, ‖ccToLp 1 μG (fSeq n) - f‖ < (2⁻¹ : ℝ) ^ (n + 2)) :
    Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ p
        (covariantConv hN μG (fSeq n) (covariantLpRapidSeq hN μG μN ξ p 𝔄 n)))
      atTop (𝓝 (covariantLpConv hN μG μN ξ p f 𝔄)) ∧
    Summable fun n ↦ covariantLpNorm hN μG μN p
      (covariantConv hN μG (fSeq (n + 1)) (covariantLpRapidSeq hN μG μN ξ p 𝔄 (n + 1)) -
        covariantConv hN μG (fSeq n) (covariantLpRapidSeq hN μG μN ξ p 𝔄 n)) := by
  let ψSeq := covariantLpRapidSeq hN μG μN ξ p 𝔄
  let ΦSeq : ℕ → CovariantSpace G N ξ := fun n ↦ covariantConv hN μG (fSeq n) (ψSeq n)
  let M : ℝ := max (‖f‖ + 1) (‖𝔄‖ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < ‖f‖ + 1) (le_max_left _ _)
  have hf_bound : ∀ n, ‖ccToLp 1 μG (fSeq n)‖ ≤ M := fun n ↦ by
    have h1 : ‖ccToLp 1 μG (fSeq n)‖ ≤ ‖f‖ + (2⁻¹ : ℝ) ^ (n + 2) := by
      calc
        ‖ccToLp 1 μG (fSeq n)‖ = ‖f + (ccToLp 1 μG (fSeq n) - f)‖ := by congr 1; abel
        _ ≤ ‖f‖ + ‖ccToLp 1 μG (fSeq n) - f‖ := norm_add_le _ _
        _ ≤ ‖f‖ + (2⁻¹ : ℝ) ^ (n + 2) := add_le_add le_rfl (hf_lt n).le
    have hpow1 : (2⁻¹ : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (h1.trans (add_le_add le_rfl hpow1)).trans (le_max_left _ _)
  have hψ_bound : ∀ n, ‖ofCovariantSpace hN μG μN ξ p (ψSeq n)‖ ≤ M := fun n ↦ by
    have hlt := norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt hN μG μN ξ p 𝔄 n
    have h1 : ‖ofCovariantSpace hN μG μN ξ p (ψSeq n)‖ ≤ ‖𝔄‖ + (2⁻¹ : ℝ) ^ (n + 2) := by
      calc
        ‖ofCovariantSpace hN μG μN ξ p (ψSeq n)‖
            = ‖𝔄 + (ofCovariantSpace hN μG μN ξ p (ψSeq n) - 𝔄)‖ := by congr 1; abel
        _ ≤ ‖𝔄‖ + ‖ofCovariantSpace hN μG μN ξ p (ψSeq n) - 𝔄‖ := norm_add_le _ _
        _ ≤ ‖𝔄‖ + (2⁻¹ : ℝ) ^ (n + 2) := add_le_add le_rfl hlt.le
    have hpow1 : (2⁻¹ : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (h1.trans (add_le_add le_rfl hpow1)).trans (le_max_right _ _)
  have hΦ_err : ∀ n, ‖ofCovariantSpace hN μG μN ξ p (ΦSeq n) -
      covariantLpConv hN μG μN ξ p f 𝔄‖ ≤ 2 * M * (2⁻¹ : ℝ) ^ (n + 2) := fun n ↦ by
    rw [← covariantLpConv_ccToLp_ofCovariantSpace]
    have hsplit : covariantLpConv hN μG μN ξ p (ccToLp 1 μG (fSeq n))
          (ofCovariantSpace hN μG μN ξ p (ψSeq n)) - covariantLpConv hN μG μN ξ p f 𝔄 =
        covariantLpConv hN μG μN ξ p (ccToLp 1 μG (fSeq n) - f)
          (ofCovariantSpace hN μG μN ξ p (ψSeq n)) +
          covariantLpConv hN μG μN ξ p f (ofCovariantSpace hN μG μN ξ p (ψSeq n) - 𝔄) := by
      simp only [map_sub, _root_.sub_apply]; abel
    rw [hsplit]
    calc
      ‖covariantLpConv hN μG μN ξ p (ccToLp 1 μG (fSeq n) - f)
          (ofCovariantSpace hN μG μN ξ p (ψSeq n)) +
          covariantLpConv hN μG μN ξ p f (ofCovariantSpace hN μG μN ξ p (ψSeq n) - 𝔄)‖
          ≤ ‖ccToLp 1 μG (fSeq n) - f‖ * ‖ofCovariantSpace hN μG μN ξ p (ψSeq n)‖ +
              ‖f‖ * ‖ofCovariantSpace hN μG μN ξ p (ψSeq n) - 𝔄‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_covariantLpConv_le hN μG μN ξ p _ _)
              (norm_covariantLpConv_le hN μG μN ξ p _ _))
      _ ≤ (2⁻¹ : ℝ) ^ (n + 2) * M + M * (2⁻¹ : ℝ) ^ (n + 2) :=
            add_le_add (mul_le_mul (hf_lt n).le (hψ_bound n) (norm_nonneg _) (by positivity))
              (mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
                (norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt hN μG μN ξ p 𝔄 n).le
                (norm_nonneg _) hM_pos.le)
      _ = 2 * M * (2⁻¹ : ℝ) ^ (n + 2) := by ring
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hΦ_err <| by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)).const_mul (2 * M), ?_⟩
  refine Summable.of_nonneg_of_le (f := fun n ↦ M * (2⁻¹ : ℝ) ^ n)
    (fun _ ↦ covariantLpNorm_nonneg hN μG μN p _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left M)
  rw [← norm_ofCovariantSpace hN μG μN ξ p, map_sub]
  calc
    ‖ofCovariantSpace hN μG μN ξ p (ΦSeq (n + 1)) - ofCovariantSpace hN μG μN ξ p (ΦSeq n)‖
        = ‖(ofCovariantSpace hN μG μN ξ p (ΦSeq (n + 1)) - covariantLpConv hN μG μN ξ p f 𝔄) -
            (ofCovariantSpace hN μG μN ξ p (ΦSeq n) - covariantLpConv hN μG μN ξ p f 𝔄)‖ := by
          congr 1; abel
    _ ≤ 2 * M * (2⁻¹ : ℝ) ^ (n + 3) + 2 * M * (2⁻¹ : ℝ) ^ (n + 2) :=
          (norm_sub_le _ _).trans (add_le_add (hΦ_err (n + 1)) (hΦ_err n))
    _ ≤ M * (2⁻¹ : ℝ) ^ n := by
          have hpos : 0 < M * (2⁻¹ : ℝ) ^ n := by positivity
          linarith [show 2 * M * (2⁻¹ : ℝ) ^ (n + 3) + 2 * M * (2⁻¹ : ℝ) ^ (n + 2) =
            (3 / 4 : ℝ) * (M * (2⁻¹ : ℝ) ^ n) by ring]

/-- Quotient-almost-everywhere integral formula for `f *_G 𝔄`: for `normalQuotientHaar`-almost
every coset `q ∈ G ⧸ N` and every `x ∈ G` in `q`, `y ↦ f y * ψ (y⁻¹ * x)` is `μG`-integrable and
`covariantLpToFun ... (covariantLpConv ... f 𝔄) x = ∫ y, f y * ψ (y⁻¹ * x) ∂μG`. -/
theorem ae_quotient_covariantLpConv_formula (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (f : Lp ℂ 1 μG)
    (𝔄 : CovariantLp hN μG μN ξ p) :
    ∀ᵐ q ∂(normalQuotientHaar hN μG μN), ∀ x : G, (x : G ⧸ N) = q →
      Integrable (fun y : G ↦ f y * covariantLpToFun hN μG μN ξ p 𝔄 (y⁻¹ * x)) μG ∧
        covariantLpToFun hN μG μN ξ p (covariantLpConv hN μG μN ξ p f 𝔄) x =
          ∫ y : G, f y * covariantLpToFun hN μG μN ξ p 𝔄 (y⁻¹ * x) ∂μG := by
  choose fSeq hf_lt using fun n : ℕ ↦ exists_ccToLp_norm_sub_lt 1 ENNReal.one_ne_top μG f
    (show 0 < (2⁻¹ : ℝ) ^ (n + 2) by positivity)
  let ψSeq := covariantLpRapidSeq hN μG μN ξ p 𝔄
  let Δf : ℕ → C_c(G, ℂ) := fun j ↦ match j with | 0 => fSeq 0 | n + 1 => fSeq (n + 1) - fSeq n
  let Δψ : ℕ → CovariantSpace G N ξ :=
    fun k ↦ match k with | 0 => ψSeq 0 | n + 1 => ψSeq (n + 1) - ψSeq n
  have hΔf_sum : Summable fun j ↦ ‖ccToLp 1 μG (Δf j)‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (f := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right
        (2⁻¹ : ℝ)).congr fun _ ↦ by ring)
    change ‖ccToLp 1 μG (fSeq (n + 1) - fSeq n)‖ ≤ _
    rw [map_sub]
    calc
      ‖ccToLp 1 μG (fSeq (n + 1)) - ccToLp 1 μG (fSeq n)‖
          = ‖(ccToLp 1 μG (fSeq (n + 1)) - f) - (ccToLp 1 μG (fSeq n) - f)‖ := by congr 1; abel
      _ ≤ (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) :=
            (norm_sub_le _ _).trans (add_le_add (hf_lt (n + 1)).le (hf_lt n).le)
      _ ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
            have hpos : 0 < (2⁻¹ : ℝ) ^ n := by positivity
            linarith [show (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) =
              (3 / 8 : ℝ) * (2⁻¹ : ℝ) ^ n by ring,
              show (2⁻¹ : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ n by ring]
  have hΔψ_sum : Summable fun k ↦ covariantLpNorm hN μG μN p (Δψ k) :=
    (summable_nat_add_iff 1).mp (summable_covariantLpRapidSeq_step hN μG μN ξ p 𝔄)
  obtain ⟨hΦ_tend, hΦ_sum⟩ := rapid_conv_seq_tendsto_and_summable hN μG μN ξ p f 𝔄 hf_lt
  have hae_f := ae_tendsto_rapid_ccToLp_one μG f hf_lt
  filter_upwards [ae_quotient_tendsto_of_summable_covariantLp hN μG μN ξ p hΦ_tend hΦ_sum,
    ae_tsum_convMaj_lt_top hN μG μN hΔf_sum hΔψ_sum] with q hq_Φ hq_maj x rfl
  let Ef : G → ℝ≥0∞ := fun y ↦ ∑' j : ℕ, ‖(Δf j : G → ℂ) y‖ₑ
  let Eψ : G → ℝ≥0∞ := fun y ↦ ∑' k : ℕ, ‖(Δψ k : G → ℂ) (y⁻¹ * x)‖ₑ
  let Bx : G → ℝ≥0∞ := fun y ↦ Ef y * Eψ y
  have hBx_meas : Measurable Bx :=
    (Measurable.tsum fun j ↦ (Δf j).continuous.eNorm.measurable).mul
      (Measurable.tsum fun k ↦
        ((Δψ k).continuous.comp (continuous_inv.mul continuous_const)).eNorm.measurable)
  have hBx_lint : ∫⁻ y : G, Bx y ∂μG < ∞ := by
    have hprod_eq : ∀ y : G, Bx y =
        ∑' m : ℕ, ‖(Δf (Nat.pairEquiv.symm m).1 : G → ℂ) y‖ₑ *
          ‖(Δψ (Nat.pairEquiv.symm m).2 : G → ℂ) (y⁻¹ * x)‖ₑ := fun y ↦ by
      dsimp only [Bx, Ef, Eψ]
      rw [← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      exact (tsum_prod (f := fun j k ↦ ‖(Δf j : G → ℂ) y‖ₑ *
        ‖(Δψ k : G → ℂ) (y⁻¹ * x)‖ₑ)).symm.trans
        (Nat.pairEquiv.symm.tsum_eq fun r : ℕ × ℕ ↦
          ‖(Δf r.1 : G → ℂ) y‖ₑ * ‖(Δψ r.2 : G → ℂ) (y⁻¹ * x)‖ₑ).symm
    simp_rw [hprod_eq]
    have haemeas_m : ∀ m : ℕ, AEMeasurable (fun y : G ↦
        ‖(Δf (Nat.pairEquiv.symm m).1 : G → ℂ) y‖ₑ *
          ‖(Δψ (Nat.pairEquiv.symm m).2 : G → ℂ) (y⁻¹ * x)‖ₑ) μG := fun m ↦
      ((map_continuous (Δf (Nat.pairEquiv.symm m).1)).eNorm.measurable.mul
        (((Δψ (Nat.pairEquiv.symm m).2).continuous.comp
          (continuous_inv.mul continuous_const)).eNorm.measurable)).aemeasurable
    rw [lintegral_tsum haemeas_m]
    simp_rw [← ofReal_convMaj_mk μG]
    rwa [Nat.pairEquiv.symm.tsum_eq
      (fun r : ℕ × ℕ ↦ ENNReal.ofReal (convMaj μG (Δf r.1) (Δψ r.2) (x : G ⧸ N))),
      tsum_prod (f := fun j k ↦ ENNReal.ofReal (convMaj μG (Δf j) (Δψ k) (x : G ⧸ N)))]
  have hBx_int : Integrable (fun y : G ↦ (Bx y).toReal) μG := by
    refine ⟨hBx_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hBx_lint
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have htele_f : ∀ (n : ℕ) (y : G), ‖(fSeq n : G → ℂ) y‖ₑ ≤ Ef y := fun n y ↦ by
    have heq : (fSeq n : G → ℂ) y = ∑ j ∈ Finset.range (n + 1), (Δf j : G → ℂ) y := by
      induction n with
      | zero => simp [Δf]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]; change _ = fSeq m y + (fSeq (m + 1) y - fSeq m y); abel
    rw [heq]
    exact (eNorm_sum_le _ _).trans
      (sum_le_tsum (f := fun j ↦ ‖(Δf j : G → ℂ) y‖ₑ) (Finset.range (n + 1)))
  have htele_ψ : ∀ (n : ℕ) (z : G), ‖(ψSeq n : G → ℂ) z‖ₑ ≤ Eψ (x * z⁻¹) := fun n z ↦ by
    have heq : (ψSeq n : G → ℂ) z = ∑ k ∈ Finset.range (n + 1), (Δψ k : G → ℂ) z := by
      induction n with
      | zero => simp [Δψ]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]; change _ = ψSeq m z + (ψSeq (m + 1) z - ψSeq m z); abel
    have hz : (x * z⁻¹)⁻¹ * x = z := by group
    dsimp only [Eψ]; rw [hz, heq]
    exact (eNorm_sum_le _ _).trans
      (sum_le_tsum (f := fun k ↦ ‖(Δψ k : G → ℂ) z‖ₑ) (Finset.range (n + 1)))
  let Fn : ℕ → G → ℂ := fun n y ↦ fSeq n y * ψSeq n (y⁻¹ * x)
  let F : G → ℂ := fun y ↦ f y * covariantLpToFun hN μG μN ξ p 𝔄 (y⁻¹ * x)
  have hFn_le : ∀ n y, Bx y < ∞ → ‖Fn n y‖ ≤ (Bx y).toReal := fun n y hBy ↦ by
    have hen : ‖Fn n y‖ₑ ≤ Bx y := by
      dsimp only [Fn, Bx]; rw [eNorm_mul]
      refine mul_le_mul' (htele_f n y) ?_
      have hyx : (x * (y⁻¹ * x)⁻¹) = y := by group
      simpa [hyx] using htele_ψ n (y⁻¹ * x)
    have htr := ENNReal.toReal_mono hBy.ne hen
    rwa [toReal_eNorm] at htr
  have hae_Bx_lt : ∀ᵐ y ∂μG, Bx y < ∞ := ae_lt_top hBx_meas hBx_lint.ne
  have hae_Fn_lim : ∀ᵐ y ∂μG, Tendsto (fun n ↦ Fn n y) atTop (𝓝 (F y)) := by
    filter_upwards [hae_f, hae_Bx_lt] with y hy_f hy_B
    by_cases hEf0 : Ef y = 0
    · have hfn0 : ∀ n, (fSeq n : G → ℂ) y = 0 := fun n ↦
        eNorm_eq_zero.mp (le_antisymm ((htele_f n y).trans_eq hEf0) zero_le)
      have hf0 : (f : G → ℂ) y = 0 :=
        tendsto_nhds_unique (hy_f.congr hfn0) tendsto_const_nhds
      simp only [Fn, F, hfn0, hf0, zero_mul]; exact tendsto_const_nhds
    · have hEψ_ne : Eψ y ≠ ∞ := fun htop ↦ hy_B.ne (by simp [Bx, htop, ENNReal.mul_top hEf0])
      have hstep_ne : (∑' k : ℕ, ‖(ψSeq (k + 1) - ψSeq k) (y⁻¹ * x)‖ₑ) ≠ ∞ := by
        refine ne_top_of_le_ne_top hEψ_ne ?_
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have himg : ∑ k ∈ s, ‖(ψSeq (k + 1) - ψSeq k) (y⁻¹ * x)‖ₑ =
            ∑ k ∈ s.image Nat.succ, ‖(Δψ k : G → ℂ) (y⁻¹ * x)‖ₑ :=
          (Finset.sum_image (f := fun k : ℕ ↦ ‖(Δψ k : G → ℂ) (y⁻¹ * x)‖ₑ)
            fun _ _ _ _ h ↦ Nat.succ.inj h).symm
        rw [himg]
        exact sum_le_tsum (f := fun k ↦ ‖(Δψ k : G → ℂ) (y⁻¹ * x)‖ₑ) (s.image Nat.succ)
      exact hy_f.mul (tendsto_covariantLpRapidSeq_of_tsum_ne_top hN μG μN ξ p 𝔄 hstep_ne)
  have hFn_aesm : ∀ n, AEStronglyMeasurable (Fn n) μG := fun n ↦
    ((fSeq n).continuous.mul ((ψSeq n).continuous.comp
      (continuous_inv.mul continuous_const))).aestronglyMeasurable
  have hF_aesm : AEStronglyMeasurable F μG :=
    aestronglyMeasurable_of_tendsto_ae atTop hFn_aesm hae_Fn_lim
  have hF_int : Integrable F μG := by
    refine hBx_int.mono' hF_aesm ?_
    filter_upwards [hae_Fn_lim, hae_Bx_lt] with y hy_lim hy_B
    exact le_of_tendsto hy_lim.norm (Eventually.of_forall fun n ↦ hFn_le n y hy_B)
  have hint_tend : Tendsto (fun n ↦ ∫ y : G, Fn n y ∂μG) atTop (𝓝 (∫ y : G, F y ∂μG)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ (Bx y).toReal) hFn_aesm hBx_int
      (fun n ↦ hae_Bx_lt.mono fun y hy ↦ hFn_le n y hy) hae_Fn_lim
  have hq_Φx := hq_Φ x rfl
  have hΦ_eq_Fn : (fun n ↦ covariantConv hN μG (fSeq n) (ψSeq n) x) =
      fun n ↦ ∫ y : G, Fn n y ∂μG := by
    ext n; exact covariantConv_apply hN μG (fSeq n) (ψSeq n) x
  rw [hΦ_eq_Fn] at hq_Φx
  exact ⟨hF_int, tendsto_nhds_unique hq_Φx hint_tend⟩

/-- Explicit locally almost everywhere integral formula for the extended Banach module action on
`L^p_ξ(G, N)` (`1 ≤ p < ∞`): for locally `μG`-almost every `x ∈ G`, `y ↦ f y * ψ (y⁻¹ * x)` is
`μG`-integrable and `(f *_G 𝔄)(x) = ∫_G f(y) ψ(y⁻¹ x) dλ_G(y)`. -/
theorem thm_covariantLpConv_formula (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (f : Lp ℂ 1 μG) (𝔄 : CovariantLp hN μG μN ξ p) :
    LocallyAE (fun x : G ↦
      Integrable (fun y : G ↦ f y * covariantLpToFun hN μG μN ξ p 𝔄 (y⁻¹ * x)) μG ∧
        covariantLpToFun hN μG μN ξ p (covariantLpConv hN μG μN ξ p f 𝔄) x =
          ∫ y : G, f y * covariantLpToFun hN μG μN ξ p 𝔄 (y⁻¹ * x) ∂μG) μG := by
  exact (locallyAE_of_ae_quotient hN μG μN
    (ae_quotient_covariantLpConv_formula hN μG μN ξ p f 𝔄)).mono fun x hx ↦ hx x rfl

end ConvolutionFormula

/-! ### Module homomorphism property of `T_ξ` and special-case identifications -/

section ModuleHomAndRemarks

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- The extended character-twisted Weil operator `T_ξ : L^1(G) →L[ℂ] L^1_ξ(G, N)` is a left
Banach `L^1(G)`-module homomorphism: `T_ξ(f *_G g) = f *_G T_ξ(g)` for all `f, g ∈ L^1(G)`. -/
theorem prop_twistOperatorL1_module_hom (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (f g : Lp ℂ 1 μG) :
    twistOperatorL1 hN μG μN ξ (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top f g) =
      covariantLpConv hN μG μN ξ 1 f (twistOperatorL1 hN μG μN ξ g) :=
  intertwine_of_dense (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG 1 ENNReal.one_ne_top)
    (covariantLpConv hN μG μN ξ 1) (ContinuousLinearMap.id ℂ (Lp ℂ 1 μG))
    (twistOperatorL1 hN μG μN ξ) (twistOperatorL1 hN μG μN ξ)
    (fun f₀ g₀ ↦ by simp [thm_mult_Cc hN μG μN ξ f₀ g₀]) f g

/-- For the trivial character `ξ = 1` and `1 ≤ p < ∞`, the isometric Banach isomorphism
`trivialCharLpEquiv : L^p_1(G, N) ≃ₗᵢ[ℂ] L^p(G ⧸ N)` intertwines the covariant `L^1(G)`-module
action `f *_G ψ` with classical quotient convolution `T_N(f) *_{G/N} ψ̃` on `L^p(G ⧸ N)`. -/
theorem remark_J1_L1_Lp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (p : ℝ) [Fact (1 ≤ p)]
    (f : Lp ℂ 1 μG) (ψ : CovariantLp hN μG μN 1 p) :
    trivialCharLpEquiv hN μG μN p (covariantLpConv hN μG μN 1 p f ψ) =
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) (normalQuotientHaar hN μG μN) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top (normalQuotientL1 hN μG μN f)
        (trivialCharLpEquiv hN μG μN p ψ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed''' hN
  exact intertwine_of_dense (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN 1 p) (covariantLpConv hN μG μN 1 p)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) (normalQuotientHaar hN μG μN) (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top)
    (normalQuotientL1 hN μG μN)
    (trivialCharLpEquiv hN μG μN p).toContinuousLinearEquiv.toContinuousLinearMap
    (trivialCharLpEquiv hN μG μN p).toContinuousLinearEquiv.toContinuousLinearMap
    (fun f₀ ψ₀ ↦ by
      change trivialCharLpEquiv hN μG μN p
          (covariantLpConv hN μG μN 1 p (ccToLp 1 μG f₀) (ofCovariantSpace hN μG μN 1 p ψ₀)) =
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) (normalQuotientHaar hN μG μN) (ENNReal.ofReal p)
          ENNReal.ofReal_ne_top (normalQuotientL1 hN μG μN (ccToLp 1 μG f₀))
          (trivialCharLpEquiv hN μG μN p (ofCovariantSpace hN μG μN 1 p ψ₀))
      rw [covariantLpConv_ccToLp_ofCovariantSpace, trivialCharLpEquiv_ofCovariantSpace,
        normalQuotientL1_ccToLp, trivialCharLpEquiv_ofCovariantSpace, convolutionL_ccToLp,
        remark_J1_M1 hN μG μN f₀ ψ₀]) f ψ

/-- When `N ◁ G` is compact and `1 ≤ p < ∞`, the closed-range embedding
`covariantLpToLpOfIsCompact : L^p_ξ(G, N) →L[ℂ] L^p(G)` intertwines the covariant `L^1(G)`-module
action with standard group convolution `MeasureTheory.Lp.convolutionL` on `L^p(G)`. -/
theorem remark_NC_L1_Lp (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (f : Lp ℂ 1 μG)
    (ψ : CovariantLp hN μG μN ξ p) :
    covariantLpToLpOfIsCompact hN hNc μG μN ξ p (covariantLpConv hN μG μN ξ p f ψ) =
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG (ENNReal.ofReal p) ENNReal.ofReal_ne_top f
        (covariantLpToLpOfIsCompact hN hNc μG μN ξ p ψ) :=
  intertwine_of_dense (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    (denseRange_ofCovariantSpace hN μG μN ξ p) (covariantLpConv hN μG μN ξ p)
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (ContinuousLinearMap.id ℂ (Lp ℂ 1 μG))
    (covariantLpToLpOfIsCompact hN hNc μG μN ξ p) (covariantLpToLpOfIsCompact hN hNc μG μN ξ p)
    (fun f₀ ψ₀ ↦ by
      simp [covariantLpConv_ccToLp_ofCovariantSpace, covariantLpToLpOfIsCompact_ofCovariantSpace,
        convolutionL_ccToLp, remark_NC_conv hN hNc μG f₀ ψ₀]) f ψ

/-- Isometric form of `remark_NC_L1_Lp` when `N ◁ G` is compact and `μN` is the probability Haar
measure on `N`. -/
theorem remark_NC_L1_Lp_prob (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    [IsProbabilityMeasure μN] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (f : Lp ℂ 1 μG) (ψ : CovariantLp hN μG μN ξ p) :
    covariantLpToLpIsometryOfIsCompact hN hNc μG μN ξ p (covariantLpConv hN μG μN ξ p f ψ) =
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μG (ENNReal.ofReal p) ENNReal.ofReal_ne_top f
        (covariantLpToLpIsometryOfIsCompact hN hNc μG μN ξ p ψ) := by
  simp_rw [covariantLpToLpIsometryOfIsCompact_apply]
  exact remark_NC_L1_Lp hN hNc μG μN ξ p f ψ

end ModuleHomAndRemarks

end

end Papers.arxiv_2103_04929
