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

public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_04929.SemidirectCovariant

import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import PaperLib.Topology.Algebra.Group.PontryaginDuality
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Abstract Weyl–Heisenberg Groups (`arXiv:2103.04929`, Section 5.1)

Formalizes the abstract Weyl–Heisenberg theory in Section 5.1 (`main.tex:549–619`) of Arash
Ghaani Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant Functions of
Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms. Under
`SemidirectCovariant`, `(x, ω, z)` in `L ⋉_θ (L̂ × 𝕋)` corresponds to
`⟨⟨ω, z⟩, x⟩ : WeylHeisenberg L`:
- `circleHaar`, `dualCircleHaar`, `weylHeisenbergAction`, `WeylHeisenberg`, and unimodularity
  `semidirectActionModulus_weylHeisenbergAction` (`main.tex:549–553`);
- `N = 𝕋`: `weylHeisenbergCenter`, `weylHeisenbergCenterChar`,
  `existsUnique_weylHeisenbergCenterChar`, `eq_cov_prop_T`,
  `weylHeisenberg_center_covariantLpNorm_rpow`, `eq_f_conv_psi_T` (`main.tex:554–573`);
- `N = L̂ × 𝕋`: `weylHeisenbergFullSubgroup_normal`, `weylHeisenbergFullSubgroup_isClosed`,
  `weylHeisenbergFullChar`, `existsUnique_weylHeisenbergFullChar`,
  `surjective_weylHeisenbergFullChar`, `range_weylHeisenbergFullChar`, `eq_cov_prop_LT`,
  `weylHeisenberg_full_covariantLpNorm_rpow`, `eq_f_conv_psi_LT` (`main.tex:597–619`, with
  `n : ℤ`).

Concrete Pontryagin dual realizations and Examples 1–6 over `ℝ^d`, `ℤ^d`, and `ℤ_M` live in
`Papers.arxiv_2103_04929.WeylHeisenbergExamples`.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported BigOperators

namespace Papers.arxiv_2103_04929

public section

section CircleAndDualProductHaar
private lemma integral_map_mulEquiv {G H E : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : G ≃ₜ* H) (μ : Measure G)
    (g : H → E) : ∫ y : H, g y ∂(Measure.map e μ) = ∫ x : G, g (e x) ∂μ :=
  (show MeasurableEmbedding (e : G → H) from e.toHomeomorph.measurableEmbedding).integral_map g
/-- Normalized probability Haar measure on `Circle`, assigning mass `1` to the full circle. -/
noncomputable def circleHaar : Measure Circle := Measure.haarMeasure (⊤ : PositiveCompacts Circle)
/-- `circleHaar` is a left Haar measure on `Circle`. -/
instance instIsHaarMeasureCircleHaar : circleHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts Circle)
/-- `circleHaar` is a regular Borel measure on `Circle`. -/
instance instRegularCircleHaar : circleHaar.Regular := Measure.regular_haarMeasure
/-- `circleHaar` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureCircleHaar : IsProbabilityMeasure circleHaar where
  measure_univ := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle))
/-- Any probability Haar measure on `Circle` coincides with `circleHaar`. -/
theorem eq_circleHaar_of_isProbabilityMeasure (μ : Measure Circle) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] : μ = circleHaar :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ circleHaar
private noncomputable def multAddCircleTwoPiEquivCircle :
    Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* Circle where
  toFun x := AddCircle.homeomorphCircle' (Multiplicative.toAdd x)
  invFun z := Multiplicative.ofAdd (AddCircle.homeomorphCircle'.symm z)
  left_inv x := by
    change Multiplicative.ofAdd (AddCircle.homeomorphCircle'.symm
      (AddCircle.homeomorphCircle' (Multiplicative.toAdd x))) = x
    rw [AddCircle.homeomorphCircle'.symm_apply_apply, ofAdd_toAdd]
  right_inv z := AddCircle.homeomorphCircle'.apply_symm_apply z
  map_mul' x y := Real.Angle.toCircle_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  continuous_toFun := AddCircle.homeomorphCircle'.continuous.comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp AddCircle.homeomorphCircle'.symm.continuous
/-- Integration against `circleHaar` equals the normalized angular integral over `[0, 2π]`. -/
theorem integral_circleHaar_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Circle → E) :
    ∫ z : Circle, g z ∂circleHaar =
      (1 / (2 * Real.pi)) • ∫ α in (0 : ℝ)..(2 * Real.pi), g (Circle.exp α) := by
  let h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let ν0 : Measure (AddCircle (2 * Real.pi)) := @AddCircle.haarAddCircle (2 * Real.pi) h2pi
  let ν : Measure (Multiplicative (AddCircle (2 * Real.pi))) := ν0
  have _ := TauCeti.instIsHaarMeasureMultiplicative ν0
  have _ := TauCeti.instIsProbabilityMeasureMultiplicative ν0
  let e := multAddCircleTwoPiEquivCircle
  have _ : (ν.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map ν e
  have _ : IsProbabilityMeasure (ν.map e) := ⟨by
    rw [Measure.map_apply (map_continuous e).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [(eq_circleHaar_of_isProbabilityMeasure (ν.map e)).symm, integral_map_mulEquiv]
  change ∫ t : AddCircle (2 * Real.pi), g (AddCircle.homeomorphCircle' t) ∂ν0 = _
  rw [@AddCircle.integral_haarAddCircle (2 * Real.pi) h2pi,
    ← @AddCircle.intervalIntegral_preimage (2 * Real.pi) h2pi _ _ _ 0
      (fun t ↦ g (AddCircle.homeomorphCircle' t)), zero_add, one_div]; rfl
/-- Complex-valued integration against `circleHaar` as `(2π)⁻¹` times the `[0, 2π]` integral. -/
theorem integral_circleHaar_eq_intervalIntegral_complex (g : Circle → ℂ) :
    ∫ z : Circle, g z ∂circleHaar =
      ((1 : ℂ) / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), g (Circle.exp α) := by
  rw [integral_circleHaar_eq_intervalIntegral g, Complex.real_smul]; push_cast; rfl
private lemma circleExp_zpow_neg (n : ℤ) (α : ℝ) :
    (Circle.exp α : ℂ) ^ (-n) = Complex.exp (-Complex.I * n * α) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
private noncomputable def circleTrivialSemidirectEquiv (G : Type*) [Group G]
    [TopologicalSpace G] : (Circle ⋊[1] G) ≃ₜ* G × Circle where
  toFun x := (x.right, x.left)
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := Prod.ext rfl (by change (a * b).left = a.left * b.left; simp)
  continuous_toFun := SemidirectProduct.continuous_right.prodMk SemidirectProduct.continuous_left
  continuous_invFun := SemidirectProduct.continuous_mk continuous_snd continuous_fst
private instance instContinuousActionOne (G : Type*) [Group G] [TopologicalSpace G] :
    SemidirectProduct.ContinuousAction (1 : G →* MulAut Circle) where
  continuous_apply := continuous_snd
/-- Borel measurable space on `Circle ⋊[1] G`. -/
noncomputable local instance instMeasurableTrivSemidirect (G : Type*) [Group G]
    [TopologicalSpace G] : MeasurableSpace (Circle ⋊[1] G) := borel _
/-- Borel space instance on `Circle ⋊[1] G`. -/
local instance instBorelTrivSemidirect (G : Type*) [Group G] [TopologicalSpace G] :
    BorelSpace (Circle ⋊[1] G) := ⟨rfl⟩
variable (L : Type*) [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [MeasurableSpace (PontryaginDual L)] [BorelSpace (PontryaginDual L)]
/-- Canonical regular left Haar measure on `PontryaginDual L × Circle` extending `μDual` and
`circleHaar` without requiring second countability of `L`. -/
noncomputable def dualCircleHaar (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure] :
    Measure (PontryaginDual L × Circle) :=
  Measure.map (circleTrivialSemidirectEquiv (PontryaginDual L))
    (semidirectHaar (1 : PontryaginDual L →* MulAut Circle) circleHaar μDual)
/-- `dualCircleHaar L μDual` is a left Haar measure on `PontryaginDual L × Circle`. -/
instance instIsHaarMeasureDualCircleHaar (μDual : Measure (PontryaginDual L))
    [μDual.IsHaarMeasure] : (dualCircleHaar L μDual).IsHaarMeasure := by
  have _ := semidirectHaar_isHaarMeasure (1 : PontryaginDual L →* MulAut Circle) circleHaar μDual
  exact ContinuousMulEquiv.isHaarMeasure_map _ (circleTrivialSemidirectEquiv (PontryaginDual L))
/-- `dualCircleHaar L μDual` is a regular Borel measure on `PontryaginDual L × Circle`. -/
instance instRegularDualCircleHaar (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure] :
    (dualCircleHaar L μDual).Regular := by
  have _ := semidirectHaar_regular (1 : PontryaginDual L →* MulAut Circle) circleHaar μDual
  exact Measure.Regular.map (circleTrivialSemidirectEquiv (PontryaginDual L)).toHomeomorph
/-- Iterated integration formula for `dualCircleHaar` on `C_c` Banach-valued functions. -/
theorem integral_dualCircleHaar_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure]
    {g : PontryaginDual L × Circle → E} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∫ p : PontryaginDual L × Circle, g p ∂(dualCircleHaar L μDual) =
      ∫ ω : PontryaginDual L, ∫ z : Circle, g (ω, z) ∂circleHaar ∂μDual := by
  let e := circleTrivialSemidirectEquiv (PontryaginDual L)
  change ∫ p, g p ∂(Measure.map e (semidirectHaar _ circleHaar μDual)) = _
  rw [integral_map_mulEquiv, integral_semidirectHaar_of_hasCompactSupport_vector _ circleHaar μDual
    (show Continuous fun x ↦ g (e x) from hgc.comp (map_continuous e))
    (show HasCompactSupport fun x ↦ g (e x) from hgs.comp_homeomorph e.toHomeomorph)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [semidirectActionModulus_eq_one_of_compactSpace, NNReal.coe_one, one_smul]; rfl
/-- On second-countable LCA groups `L`, `dualCircleHaar L μDual` equals `μDual.prod circleHaar`. -/
theorem dualCircleHaar_eq_prod [SecondCountableTopology L]
    (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure] :
    dualCircleHaar L μDual = μDual.prod circleHaar := by
  have _ : PolishSpace (PontryaginDual L) := TauCeti.instPolishSpacePontryaginDual
  have _ : SecondCountableTopology (PontryaginDual L) := inferInstance
  have _ : SigmaFinite μDual := inferInstance
  have _ : (μDual.prod circleHaar).IsHaarMeasure := inferInstance
  have _ : (μDual.prod circleHaar).Regular := inferInstance
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    (integral_dualCircleHaar_of_hasCompactSupport L μDual f.continuous f.hasCompactSupport).trans
      (integral_prod _ (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).symm
end CircleAndDualProductHaar

section WeylHeisenbergGroup
/-- Twisting action `θ : L →* MulAut (PontryaginDual L × Circle)`, `x ↦ ((ω, z) ↦ (ω, ω x * z))`. -/
noncomputable def weylHeisenbergAction (L : Type*) [CommGroup L] [TopologicalSpace L] :
    L →* MulAut (PontryaginDual L × Circle) where
  toFun x := { toFun := fun p ↦ (p.1, p.1 x * p.2), invFun := fun p ↦ (p.1, (p.1 x)⁻¹ * p.2)
               left_inv := fun p ↦ Prod.ext rfl (inv_mul_cancel_left (p.1 x) p.2)
               right_inv := fun p ↦ Prod.ext rfl (mul_inv_cancel_left (p.1 x) p.2)
               map_mul' := fun p q ↦ Prod.ext rfl (by
                 change (p.1 * q.1) x * (p.2 * q.2) = (p.1 x * p.2) * (q.1 x * q.2)
                 rw [PontryaginDual.mul_apply, mul_mul_mul_comm]) }
  map_one' := MulEquiv.ext fun ⟨ω, z⟩ ↦ Prod.ext rfl (by change ω 1 * z = z; rw [map_one, one_mul])
  map_mul' x y := MulEquiv.ext fun ⟨ω, z⟩ ↦
    Prod.ext rfl (by change ω (x * y) * z = ω x * (ω y * z); rw [map_mul, mul_assoc])
/-- Evaluation of `weylHeisenbergAction L x` on `(ω, z)`. -/
@[simp] theorem weylHeisenbergAction_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (x : L) (ω : PontryaginDual L) (z : Circle) :
    weylHeisenbergAction L x (ω, z) = (ω, ω x * z) := by rfl
/-- Evaluation of `(weylHeisenbergAction L x).symm` on `(ω, z)`. -/
@[simp] theorem weylHeisenbergAction_symm_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (x : L) (ω : PontryaginDual L) (z : Circle) :
    (weylHeisenbergAction L x).symm (ω, z) = (ω, (ω x)⁻¹ * z) := by rfl
/-- Abstract Weyl-Heisenberg group `𝕎(L) = (L̂ × 𝕋) ⋊[θ] L` of a topological abelian group `L`. -/
abbrev WeylHeisenberg (L : Type*) [CommGroup L] [TopologicalSpace L] : Type _ :=
  (PontryaginDual L × Circle) ⋊[weylHeisenbergAction L] L
/-- Joint continuity of `weylHeisenbergAction L` whenever `L` is locally compact. -/
instance instContinuousActionWeylHeisenberg {L : Type*} [CommGroup L] [TopologicalSpace L]
    [LocallyCompactSpace L] : SemidirectProduct.ContinuousAction (weylHeisenbergAction L) where
  continuous_apply := Continuous.prodMk (continuous_fst.comp continuous_snd) <|
    ((continuous_eval (F := L →ₜ* Circle)).comp
      (Continuous.prodMk (continuous_fst.comp continuous_snd) continuous_fst)).mul
      (continuous_snd.comp continuous_snd)
/-- Invariance of `{1} × Circle` (`Subgroup.prod ⊥ ⊤`) under `weylHeisenbergAction L`. -/
theorem weylHeisenbergAction_mem_bot_prod_top {L : Type*} [CommGroup L] [TopologicalSpace L]
    (x : L) (s : Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :
    weylHeisenbergAction L x (s : PontryaginDual L × Circle) ∈
      Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle) := by
  rcases s with ⟨⟨ω, z⟩, hs⟩; rcases Subgroup.mem_prod.mp hs with ⟨hω, -⟩
  rw [Subgroup.mem_bot] at hω; subst hω; simp [Subgroup.mem_prod]
/-- Closedness of `{1} × Circle` in `PontryaginDual L × Circle`. -/
theorem isClosed_bot_prod_top_circle (L : Type*) [CommGroup L] [TopologicalSpace L] :
    IsClosed ((Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle) :
      Subgroup (PontryaginDual L × Circle)) : Set (PontryaginDual L × Circle)) := by
  have heq : ((Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle) :
      Subgroup (PontryaginDual L × Circle)) : Set (PontryaginDual L × Circle)) =
      ({1} : Set (PontryaginDual L)) ×ˢ Set.univ := by ext ⟨ω, z⟩; simp [Subgroup.mem_prod]
  exact heq ▸ isClosed_singleton.prod isClosed_univ
/-- Unimodularity `semidirectActionModulus (weylHeisenbergAction L) x = 1` for LCA groups `L`. -/
@[simp] theorem semidirectActionModulus_weylHeisenbergAction (L : Type*) [CommGroup L]
    [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [MeasurableSpace (PontryaginDual L)] [BorelSpace (PontryaginDual L)] (x : L) :
    semidirectActionModulus (weylHeisenbergAction L) x = 1 := by
  let N : Subgroup (PontryaginDual L × Circle) := Subgroup.prod ⊥ ⊤
  let _ : MeasurableSpace ((PontryaginDual L × Circle) ⧸ N) := borel _
  have _ : BorelSpace ((PontryaginDual L × Circle) ⧸ N) := ⟨rfl⟩
  have hset : (N : Set (PontryaginDual L × Circle)) = ({1} : Set _) ×ˢ Set.univ := by
    ext ⟨ω, z⟩; simp [N, Subgroup.mem_prod]
  have _ : CompactSpace N :=
    isCompact_iff_compactSpace.mp (hset ▸ isCompact_singleton.prod isCompact_univ)
  have hθN := weylHeisenbergAction_mem_bot_prod_top (L := L)
  have _ := semidirectRestrictAction_continuousAction (weylHeisenbergAction L) N hθN
  have _ := semidirectQuotientAction_continuousAction (weylHeisenbergAction L) N hθN
  rw [semidirectActionModulus_restrict_mul_quotient (weylHeisenbergAction L) N hθN
      (isClosed_bot_prod_top_circle L) x,
    semidirectActionModulus_eq_one_of_compactSpace, one_mul, semidirectActionModulus_def]
  have hrefl : actionMulEquiv (semidirectQuotientAction (weylHeisenbergAction L) N hθN) x⁻¹ =
      ContinuousMulEquiv.refl ((PontryaginDual L × Circle) ⧸ N) := by
    ext q; induction q using QuotientGroup.induction_on with | H p =>
      rcases p with ⟨ω, z⟩
      change semidirectQuotientAction (weylHeisenbergAction L) N hθN x⁻¹
        (((ω, z) : PontryaginDual L × Circle) : (PontryaginDual L × Circle) ⧸ N) = _
      rw [semidirectQuotientAction_apply, ContinuousMulEquiv.refl_apply, QuotientGroup.eq]
      simp [N, Subgroup.mem_prod]
  rw [hrefl, mulEquivHaarChar_refl]
private lemma hasCompactSupport_slice_left {K H E : Type*} [Group K] [Group H]
    [TopologicalSpace K] [T2Space K] [TopologicalSpace H] {θ : H →* MulAut K} [Zero E]
    {F : K ⋊[θ] H → E} (hFs : HasCompactSupport F) (h : H) {g : K → E}
    (hg0 : ∀ k : K, F ⟨k, h⟩ = 0 → g k = 0) : HasCompactSupport g := by
  have hcomp : IsCompact (SemidirectProduct.left '' tsupport F) :=
    hFs.image SemidirectProduct.continuous_left
  refine HasCompactSupport.intro' hcomp hcomp.isClosed fun k hk ↦ hg0 k ?_
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hk ⟨⟨k, h⟩, hmem, rfl⟩
end WeylHeisenbergGroup

section CaseCircleAlgebraic
/-- Central circle subgroup `{(1, z, 1) : z ∈ Circle}` inside `WeylHeisenberg L`. -/
@[expose] noncomputable def weylHeisenbergCenter (L : Type*) [CommGroup L] [TopologicalSpace L] :
    Subgroup (WeylHeisenberg L) :=
  semidirectNormalSubgroup (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
/-- Membership criterion for `weylHeisenbergCenter L`. -/
@[simp] theorem mem_weylHeisenbergCenter {L : Type*} [CommGroup L] [TopologicalSpace L]
    (g : WeylHeisenberg L) : g ∈ weylHeisenbergCenter L ↔ g.left.1 = 1 ∧ g.right = 1 := by
  simp [weylHeisenbergCenter, Subgroup.mem_prod]
/-- Every element of `weylHeisenbergCenter L` lies in the group center of `WeylHeisenberg L`. -/
theorem weylHeisenbergCenter_le_center (L : Type*) [CommGroup L] [TopologicalSpace L] :
    weylHeisenbergCenter L ≤ Subgroup.center (WeylHeisenberg L) := by
  intro ⟨⟨ωs, zs⟩, xs⟩ hs
  rw [mem_weylHeisenbergCenter] at hs; dsimp only at hs; rcases hs with ⟨rfl, rfl⟩
  rw [Subgroup.mem_center_iff]; rintro ⟨⟨ωg, zg⟩, xg⟩
  refine SemidirectProduct.ext (Prod.ext (by simp [SemidirectProduct.mul_left])
    (by simp [SemidirectProduct.mul_left, mul_comm])) (by simp [SemidirectProduct.mul_right])
/-- Normality of `weylHeisenbergCenter L` in `WeylHeisenberg L`. -/
instance instNormalWeylHeisenbergCenter {L : Type*} [CommGroup L] [TopologicalSpace L] :
    (weylHeisenbergCenter L).Normal :=
  normal_semidirectNormalSubgroup (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
    weylHeisenbergAction_mem_bot_prod_top
/-- Closedness of `weylHeisenbergCenter L` in `WeylHeisenberg L` when `L` is `T₁`. -/
theorem weylHeisenbergCenter_isClosed {L : Type*} [CommGroup L] [TopologicalSpace L] [T1Space L] :
    IsClosed (weylHeisenbergCenter L : Set (WeylHeisenberg L)) :=
  semidirectNormalSubgroup_isClosed (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
    (isClosed_bot_prod_top_circle L)
/-- Topological group isomorphism `Circle ≃ₜ* Subgroup.prod ⊥ ⊤` sending `z ↦ ⟨(1, z), ...⟩`. -/
noncomputable def weylHeisenbergTorusSubgroupEquiv (L : Type*) [CommGroup L] [TopologicalSpace L] :
    Circle ≃ₜ* Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle) where
  toFun z := ⟨(1, z), Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top z⟩⟩
  invFun s := (s : PontryaginDual L × Circle).2
  left_inv _ := rfl
  right_inv := fun ⟨⟨ω, z⟩, hs⟩ ↦ by
    rcases Subgroup.mem_prod.mp hs with ⟨hω, -⟩; rw [Subgroup.mem_bot] at hω; subst hω; rfl
  map_mul' _ _ := Subtype.ext (Prod.ext (by simp) rfl)
  continuous_toFun := (Continuous.prodMk continuous_const continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val
/-- Coercion formula for `weylHeisenbergTorusSubgroupEquiv`. -/
@[simp] theorem weylHeisenbergTorusSubgroupEquiv_apply {L : Type*} [CommGroup L]
    [TopologicalSpace L] (z : Circle) :
    ((weylHeisenbergTorusSubgroupEquiv L z :
      Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :
        PontryaginDual L × Circle) = (1, z) := by rfl
/-- Inverse evaluation formula for `weylHeisenbergTorusSubgroupEquiv`. -/
@[simp] theorem weylHeisenbergTorusSubgroupEquiv_symm_apply {L : Type*} [CommGroup L]
    [TopologicalSpace L]
    (s : Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :
    (weylHeisenbergTorusSubgroupEquiv L).symm s = (s : PontryaginDual L × Circle).2 := by rfl
/-- Topological group isomorphism `Circle ≃ₜ* weylHeisenbergCenter L` sending `z ↦ ⟨⟨1, z⟩, 1⟩`. -/
noncomputable def weylHeisenbergCenterEquiv (L : Type*) [CommGroup L] [TopologicalSpace L] :
    Circle ≃ₜ* weylHeisenbergCenter L := (weylHeisenbergTorusSubgroupEquiv L).trans
  (semidirectNormalSubgroupEquiv (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤))
/-- Coercion formula for `weylHeisenbergCenterEquiv`. -/
@[simp] theorem weylHeisenbergCenterEquiv_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (z : Circle) :
    ((weylHeisenbergCenterEquiv L z : weylHeisenbergCenter L) : WeylHeisenberg L) =
      ⟨⟨1, z⟩, 1⟩ := by rfl
/-- Compactness of `weylHeisenbergCenter L` inside `WeylHeisenberg L`. -/
theorem weylHeisenbergCenter_isCompact (L : Type*) [CommGroup L] [TopologicalSpace L] :
    IsCompact (weylHeisenbergCenter L : Set (WeylHeisenberg L)) := by
  have hrange : Set.range (fun z : Circle ↦
      ((weylHeisenbergCenterEquiv L z : weylHeisenbergCenter L) : WeylHeisenberg L)) =
      (weylHeisenbergCenter L : Set (WeylHeisenberg L)) := by
    ext g; refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (weylHeisenbergCenterEquiv L z).2, fun hg ↦ ?_⟩
    exact ⟨(weylHeisenbergCenterEquiv L).symm ⟨g, hg⟩,
      congrArg Subtype.val ((weylHeisenbergCenterEquiv L).apply_symm_apply ⟨g, hg⟩)⟩
  exact hrange ▸ isCompact_range
    (continuous_subtype_val.comp (map_continuous (weylHeisenbergCenterEquiv L)))
/-- Probability Haar measure on `weylHeisenbergCenter L` transported from `circleHaar`. -/
noncomputable def weylHeisenbergCenterHaar (L : Type*) [CommGroup L] [TopologicalSpace L]
    [MeasurableSpace (WeylHeisenberg L)] : Measure (weylHeisenbergCenter L) :=
  Measure.map (weylHeisenbergCenterEquiv L) circleHaar
/-- `weylHeisenbergCenterHaar L` is a left Haar measure on `weylHeisenbergCenter L`. -/
instance instIsHaarMeasureWeylHeisenbergCenterHaar (L : Type*) [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [MeasurableSpace (WeylHeisenberg L)]
    [BorelSpace (WeylHeisenberg L)] : (weylHeisenbergCenterHaar L).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map circleHaar (weylHeisenbergCenterEquiv L)
/-- `weylHeisenbergCenterHaar L` is a probability measure on `weylHeisenbergCenter L`. -/
instance instIsProbabilityMeasureWeylHeisenbergCenterHaar (L : Type*) [CommGroup L]
    [TopologicalSpace L] [MeasurableSpace (WeylHeisenberg L)] [BorelSpace (WeylHeisenberg L)] :
    IsProbabilityMeasure (weylHeisenbergCenterHaar L) where
  measure_univ := by
    change Measure.map (weylHeisenbergCenterEquiv L) circleHaar Set.univ = 1
    rw [Measure.map_apply (map_continuous (weylHeisenbergCenterEquiv L)).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]
/-- Continuous character `(1, z) ↦ z ^ n` on `Subgroup.prod ⊥ ⊤ ≤ PontryaginDual L × Circle`. -/
noncomputable def weylHeisenbergTorusChar (L : Type*) [CommGroup L] [TopologicalSpace L] (n : ℤ) :
    PontryaginDual (Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :=
  PontryaginDual.map
    { toMonoidHom := (weylHeisenbergTorusSubgroupEquiv L).symm.toMonoidHom
      continuous_toFun := (weylHeisenbergTorusSubgroupEquiv L).continuous_invFun }
    (Circle.zpowContinuousMonoidHom n)
/-- Pointwise evaluation of `weylHeisenbergTorusChar`. -/
@[simp] theorem weylHeisenbergTorusChar_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (n : ℤ) (s : Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :
    weylHeisenbergTorusChar L n s = (s : PontryaginDual L × Circle).2 ^ n := by
  change (Circle.zpowContinuousMonoidHom n) ((weylHeisenbergTorusSubgroupEquiv L).symm s) = _
  rw [Circle.zpowContinuousMonoidHom_apply, weylHeisenbergTorusSubgroupEquiv_symm_apply]
/-- Continuous character `χ_n` on `weylHeisenbergCenter L` sending `⟨⟨1, z⟩, 1⟩ ↦ z ^ n`. -/
noncomputable def weylHeisenbergCenterChar (L : Type*) [CommGroup L] [TopologicalSpace L] (n : ℤ) :
    PontryaginDual (weylHeisenbergCenter L) :=
  semidirectSubgroupChar (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤) (weylHeisenbergTorusChar L n)
/-- Pointwise evaluation of `weylHeisenbergCenterChar`. -/
@[simp] theorem weylHeisenbergCenterChar_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (n : ℤ) (s : weylHeisenbergCenter L) :
    weylHeisenbergCenterChar L n s = (s : WeylHeisenberg L).left.2 ^ n :=
  (semidirectSubgroupChar_apply (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
    (weylHeisenbergTorusChar L n) s).trans (weylHeisenbergTorusChar_apply n _)
/-- Every character of `weylHeisenbergCenter L` equals `weylHeisenbergCenterChar L n` uniquely. -/
theorem existsUnique_weylHeisenbergCenterChar {L : Type*} [CommGroup L] [TopologicalSpace L]
    (ξ : PontryaginDual (weylHeisenbergCenter L)) :
    ∃! n : ℤ, weylHeisenbergCenterChar L n = ξ := by
  let χ : ContinuousMonoidHom Circle Circle := PontryaginDual.map
    { toMonoidHom := (weylHeisenbergCenterEquiv L).toMonoidHom
      continuous_toFun := (weylHeisenbergCenterEquiv L).continuous_toFun } ξ
  obtain ⟨n, hn, huniq⟩ := Circle.existsUnique_zpowContinuousMonoidHom χ
  refine ⟨n, PontryaginDual.ext fun s ↦ ?_, fun m hm ↦ huniq m (ContinuousMonoidHom.ext fun z ↦ ?_)⟩
  · have hs : s = weylHeisenbergCenterEquiv L (s : WeylHeisenberg L).left.2 :=
      ((weylHeisenbergCenterEquiv L).apply_symm_apply s).symm
    have hval := DFunLike.congr_fun hn (s : WeylHeisenberg L).left.2
    rw [Circle.zpowContinuousMonoidHom_apply] at hval
    rw [weylHeisenbergCenterChar_apply, hval]; exact congrArg ξ hs.symm
  · have hval := DFunLike.congr_fun hm (weylHeisenbergCenterEquiv L z)
    rw [weylHeisenbergCenterChar_apply] at hval
    rw [Circle.zpowContinuousMonoidHom_apply]; exact hval
/-- Covariance identity modulo `weylHeisenbergCenter L` (``). -/
theorem eq_cov_prop_T {L : Type*} [CommGroup L] [TopologicalSpace L] (n : ℤ)
    (ψ : CovariantSpace (WeylHeisenberg L) (weylHeisenbergCenter L) (weylHeisenbergCenterChar L n))
    (x : L) (ω : PontryaginDual L) (z : Circle) :
    ψ ⟨⟨ω, z⟩, x⟩ = (z : ℂ) ^ n * ψ ⟨⟨ω, 1⟩, x⟩ := by
  let s := weylHeisenbergTorusSubgroupEquiv L z
  have hmul := eq_main_cov_prop_mul (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
    weylHeisenbergAction_mem_bot_prod_top (weylHeisenbergTorusChar L n) ψ x (ω, 1) s
  have hks : ((ω, (1 : Circle)) * (s : PontryaginDual L × Circle)) = (ω, z) := by simp [s]
  have hsnd : ((semidirectRestrictAction (weylHeisenbergAction L) (Subgroup.prod ⊥ ⊤)
      weylHeisenbergAction_mem_bot_prod_top x⁻¹ s :
        Subgroup.prod (⊥ : Subgroup (PontryaginDual L)) (⊤ : Subgroup Circle)) :
          PontryaginDual L × Circle).2 = z := by rw [semidirectRestrictAction_apply]; simp [s]
  rw [hks, weylHeisenbergTorusChar_apply, hsnd, Circle.coe_zpow] at hmul; exact hmul
end CaseCircleAlgebraic

section CaseCircleAnalytic
variable (L : Type*) [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace (PontryaginDual L)] [BorelSpace (PontryaginDual L)]
  [MeasurableSpace (WeylHeisenberg L)] [BorelSpace (WeylHeisenberg L)]
  (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure] (μL : Measure L) [μL.IsHaarMeasure]
/-- Equality of `‖ψ‖_{(p)}^p` with the full `L^p` norm `∫ g, ‖ψ g‖^p` on `WeylHeisenberg L`. -/
theorem weylHeisenberg_center_covariantLpNorm_rpow_eq_integral
    [MeasurableSpace ((WeylHeisenberg L) ⧸ weylHeisenbergCenter L)]
    [BorelSpace ((WeylHeisenberg L) ⧸ weylHeisenbergCenter L)] {n : ℤ} {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (WeylHeisenberg L) (weylHeisenbergCenter L)
      (weylHeisenbergCenterChar L n)) :
    have : (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL).IsHaarMeasure :=
      semidirectHaar_isHaarMeasure _ (dualCircleHaar L μDual) μL
    (covariantLpNorm (weylHeisenbergCenter_isClosed (L := L))
      (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL)
      (weylHeisenbergCenterHaar L) p ψ) ^ p = ∫ g : WeylHeisenberg L, ‖ψ g‖ ^ p
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) := by
  intro _; rw [prop_NC_norm_p_rpow (weylHeisenbergCenter_isClosed (L := L))
    (weylHeisenbergCenter_isCompact L)
    (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL)
    (weylHeisenbergCenterHaar L) hp ψ]; simp
/-- Iterated integral formula `‖ψ‖_{(p)}^p = ∫ x, ∫ ω, ‖ψ ⟨⟨ω, 1⟩, x⟩‖ ^ p` modulo `N = 𝕋`. -/
theorem weylHeisenberg_center_covariantLpNorm_rpow
    [MeasurableSpace ((WeylHeisenberg L) ⧸ weylHeisenbergCenter L)]
    [BorelSpace ((WeylHeisenberg L) ⧸ weylHeisenbergCenter L)] {n : ℤ} {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (WeylHeisenberg L) (weylHeisenbergCenter L)
      (weylHeisenbergCenterChar L n)) :
    have : (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL).IsHaarMeasure :=
      semidirectHaar_isHaarMeasure _ (dualCircleHaar L μDual) μL
    (covariantLpNorm (weylHeisenbergCenter_isClosed (L := L))
      (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL)
      (weylHeisenbergCenterHaar L) p ψ) ^ p =
      ∫ x : L, ∫ ω : PontryaginDual L, ‖ψ ⟨⟨ω, 1⟩, x⟩‖ ^ p ∂μDual ∂μL := by
  intro _; rw [weylHeisenberg_center_covariantLpNorm_rpow_eq_integral L μDual μL hp ψ]
  have hψs := hasCompactSupport_of_isCompact_subgroup (weylHeisenbergCenter_isClosed (L := L))
    (weylHeisenbergCenter_isCompact L) ψ
  let F : WeylHeisenberg L → ℝ := fun g ↦ ‖ψ g‖ ^ p
  have hFc : Continuous F := Continuous.rpow_const ψ.continuous.norm fun _ ↦ Or.inr hp.le
  have hFs : HasCompactSupport F := HasCompactSupport.intro' hψs (isClosed_tsupport _) fun g hg ↦ by
    simp [F, image_eq_zero_of_notMem_tsupport hg, Real.zero_rpow hp.ne']
  rw [integral_semidirectHaar_of_hasCompactSupport _ (dualCircleHaar L μDual) μL hFc hFs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [semidirectActionModulus_weylHeisenbergAction, NNReal.coe_one, one_mul]
  let gK : PontryaginDual L × Circle → ℝ := fun k ↦ F ⟨k, x⟩
  have hgKc : Continuous gK :=
    hFc.comp (SemidirectProduct.continuous_mk continuous_id continuous_const)
  have hgKs : HasCompactSupport gK := hasCompactSupport_slice_left hFs x fun _ h0 ↦ h0
  change ∫ k : PontryaginDual L × Circle, gK k ∂(dualCircleHaar L μDual) = _
  rw [integral_dualCircleHaar_of_hasCompactSupport L μDual hgKc hgKs]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [gK, F]
  have hconst : ∀ z : Circle, ‖ψ ⟨⟨ω, z⟩, x⟩‖ ^ p = ‖ψ ⟨⟨ω, 1⟩, x⟩‖ ^ p := fun z ↦ by
    rw [eq_cov_prop_T n ψ x ω z, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  simp_rw [hconst]; simp
private lemma eq_weylHeisenberg_conv_circleHaar (f : C_c(WeylHeisenberg L, ℂ))
    {ψ : WeylHeisenberg L → ℂ} (hψ : Continuous ψ) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      ∫ x' : L, ∫ ω' : PontryaginDual L, ∫ w : Circle, f ⟨⟨ω', w⟩, x'⟩ *
        ψ ⟨⟨ω * ω'⁻¹, (ω x')⁻¹ * ω' x' * z * w⁻¹⟩, x / x'⟩ ∂circleHaar ∂μDual ∂μL := by
  rw [eq_semidirect_conv_of_continuous (weylHeisenbergAction L) (dualCircleHaar L μDual) μL
    f hψ x (ω, z), semidirectCovConvFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
  dsimp only; rw [semidirectActionModulus_weylHeisenbergAction, NNReal.coe_one, one_smul]
  let gK : PontryaginDual L × Circle → ℂ := fun k ↦
    f ⟨k, x'⟩ * ψ ⟨weylHeisenbergAction L x'⁻¹ (k⁻¹ * (ω, z)), x'⁻¹ * x⟩
  have hgKc : Continuous gK :=
    (f.continuous.comp (SemidirectProduct.continuous_mk continuous_id continuous_const)).mul
      (hψ.comp (SemidirectProduct.continuous_mk
        ((SemidirectProduct.ContinuousAction.continuous_mulAut x'⁻¹).comp
          (continuous_inv.mul continuous_const)) continuous_const))
  have hgKs : HasCompactSupport gK := hasCompactSupport_slice_left f.hasCompactSupport x'
    fun k hf0 ↦ by dsimp only [gK]; rw [hf0, zero_mul]
  change ∫ k : PontryaginDual L × Circle, gK k ∂(dualCircleHaar L μDual) = _
  rw [integral_dualCircleHaar_of_hasCompactSupport L μDual hgKc hgKs]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_))
  dsimp only [gK]; congr 2
  refine SemidirectProduct.ext (Prod.ext (mul_comm _ _) ?_)
    (by dsimp; rw [div_eq_mul_inv, mul_comm])
  change ((ω'⁻¹ * ω) x'⁻¹) * (w⁻¹ * z) = (ω x')⁻¹ * ω' x' * z * w⁻¹
  rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, map_inv, map_inv, inv_inv]
  simp only [mul_assoc, mul_comm, mul_left_comm]
/-- Unreduced `[0, 2π]` angular integral formula for `f * ψ` on `WeylHeisenberg L`. -/
theorem eq_weylHeisenberg_conv_intervalIntegral (f : C_c(WeylHeisenberg L, ℂ))
    {ψ : WeylHeisenberg L → ℂ} (hψ : Continuous ψ) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      ((1 : ℂ) / (2 * Real.pi)) * ∫ x' : L, ∫ ω' : PontryaginDual L,
        (∫ α in (0 : ℝ)..(2 * Real.pi), f ⟨⟨ω', Circle.exp α⟩, x'⟩ *
          ψ ⟨⟨ω * ω'⁻¹, (ω x')⁻¹ * ω' x' * z * Circle.exp (-α)⟩, x / x'⟩) ∂μDual ∂μL := by
  rw [eq_weylHeisenberg_conv_circleHaar L μDual μL f hψ x ω z]
  have hinner : ∀ (x' : L) (ω' : PontryaginDual L), ∫ w : Circle, f ⟨⟨ω', w⟩, x'⟩ *
        ψ ⟨⟨ω * ω'⁻¹, (ω x')⁻¹ * ω' x' * z * w⁻¹⟩, x / x'⟩ ∂circleHaar =
      ((1 : ℂ) / (2 * Real.pi)) * (∫ α in (0 : ℝ)..(2 * Real.pi), f ⟨⟨ω', Circle.exp α⟩, x'⟩ *
        ψ ⟨⟨ω * ω'⁻¹, (ω x')⁻¹ * ω' x' * z * Circle.exp (-α)⟩, x / x'⟩) := fun x' ω' ↦ by
    rw [integral_circleHaar_eq_intervalIntegral_complex]; simp_rw [Circle.exp_neg]
  simp_rw [hinner, integral_const_mul]
/-- `Circle`-Haar convolution formula `(f * ψ) ⟨⟨ω, z⟩, x⟩` for `N = 𝕋`. -/
theorem eq_f_conv_psi_T_circleHaar (n : ℤ) (f : C_c(WeylHeisenberg L, ℂ))
    (ψ : CovariantSpace (WeylHeisenberg L) (weylHeisenbergCenter L)
      (weylHeisenbergCenterChar L n)) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      (z : ℂ) ^ n * ∫ x' : L, ∫ ω' : PontryaginDual L, ∫ w : Circle,
        (ω x' : ℂ) ^ (-n) * (ω' x' : ℂ) ^ n * (w : ℂ) ^ (-n) *
          f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, 1⟩, x / x'⟩ ∂circleHaar ∂μDual ∂μL := by
  rw [eq_weylHeisenberg_conv_circleHaar L μDual μL f ψ.continuous x ω z]
  have hpt : ∀ (x' : L) (ω' : PontryaginDual L) (w : Circle),
      f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, (ω x')⁻¹ * ω' x' * z * w⁻¹⟩, x / x'⟩ =
        (z : ℂ) ^ n * ((ω x' : ℂ) ^ (-n) * (ω' x' : ℂ) ^ n * (w : ℂ) ^ (-n) *
          f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, 1⟩, x / x'⟩) := fun x' ω' w ↦ by
    rw [eq_cov_prop_T n ψ (x / x') (ω * ω'⁻¹) ((ω x')⁻¹ * ω' x' * z * w⁻¹)]
    simp only [Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, zpow_neg]; ring
  simp_rw [hpt, integral_const_mul]
/-- `[0, 2π]` angular convolution formula `(f * ψ) ⟨⟨ω, z⟩, x⟩` for `N = 𝕋` (``). -/
theorem eq_f_conv_psi_T (n : ℤ) (f : C_c(WeylHeisenberg L, ℂ))
    (ψ : CovariantSpace (WeylHeisenberg L) (weylHeisenbergCenter L)
      (weylHeisenbergCenterChar L n)) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      ((z : ℂ) ^ n / (2 * Real.pi)) * ∫ x' : L, ∫ ω' : PontryaginDual L,
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (ω x' : ℂ) ^ (-n) * (ω' x' : ℂ) ^ n * Complex.exp (-Complex.I * n * α) *
            f ⟨⟨ω', Circle.exp α⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, 1⟩, x / x'⟩) ∂μDual ∂μL := by
  rw [eq_f_conv_psi_T_circleHaar L μDual μL n f ψ x ω z]
  have hinner : ∀ (x' : L) (ω' : PontryaginDual L),
      ∫ w : Circle, (ω x' : ℂ) ^ (-n) * (ω' x' : ℂ) ^ n * (w : ℂ) ^ (-n) *
          f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, 1⟩, x / x'⟩ ∂circleHaar =
        ((1 : ℂ) / (2 * Real.pi)) * (∫ α in (0 : ℝ)..(2 * Real.pi),
          (ω x' : ℂ) ^ (-n) * (ω' x' : ℂ) ^ n * Complex.exp (-Complex.I * n * α) *
            f ⟨⟨ω', Circle.exp α⟩, x'⟩ * ψ ⟨⟨ω * ω'⁻¹, 1⟩, x / x'⟩) := fun x' ω' ↦ by
    rw [integral_circleHaar_eq_intervalIntegral_complex]; simp_rw [circleExp_zpow_neg]
  simp_rw [hinner, integral_const_mul]; ring
end CaseCircleAnalytic

section CaseFullAlgebraic
/-- Continuous character `(ζ, z) ↦ ζ(y) * z ^ n` on `PontryaginDual L × Circle`. -/
noncomputable def weylHeisenbergFullFactorChar (L : Type*) [CommGroup L] [TopologicalSpace L]
    (y : L) (n : ℤ) : PontryaginDual (PontryaginDual L × Circle) where
  toFun p := p.1 y * p.2 ^ n
  map_one' := by simp
  map_mul' p q := by
    change (p.1 * q.1) y * (p.2 * q.2) ^ n = (p.1 y * p.2 ^ n) * (q.1 y * q.2 ^ n)
    rw [PontryaginDual.mul_apply, mul_zpow, mul_mul_mul_comm]
  continuous_toFun := ((continuous_eval_const (F := L →ₜ* Circle) y).comp continuous_fst).mul
    ((continuous_zpow n).comp continuous_snd)
/-- Pointwise evaluation of `weylHeisenbergFullFactorChar`. -/
@[simp] theorem weylHeisenbergFullFactorChar_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (y : L) (n : ℤ) (ω : PontryaginDual L) (z : Circle) :
    weylHeisenbergFullFactorChar L y n (ω, z) = ω y * z ^ n := by rfl
/-- Continuous character `χ_{y, n}` on `semidirectNormalSubgroup (weylHeisenbergAction L) ⊤`. -/
noncomputable def weylHeisenbergFullChar (L : Type*) [CommGroup L] [TopologicalSpace L]
    (y : L) (n : ℤ) : PontryaginDual (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤) :=
  semidirectTopSubgroupChar (weylHeisenbergAction L) (weylHeisenbergFullFactorChar L y n)
/-- Pointwise evaluation of `weylHeisenbergFullChar`. -/
@[simp] theorem weylHeisenbergFullChar_apply {L : Type*} [CommGroup L] [TopologicalSpace L]
    (y : L) (n : ℤ) (s : semidirectNormalSubgroup (weylHeisenbergAction L) ⊤) :
    weylHeisenbergFullChar L y n s =
      (s : WeylHeisenberg L).left.1 y * (s : WeylHeisenberg L).left.2 ^ n := by
  change semidirectTopSubgroupChar (weylHeisenbergAction L)
    (weylHeisenbergFullFactorChar L y n) s = _
  rw [semidirectTopSubgroupChar_apply]; rfl
/-- Normality of `N = L̂ × 𝕋` inside `WeylHeisenberg L` (`main.tex:599`). -/
theorem weylHeisenbergFullSubgroup_normal {L : Type*} [CommGroup L] [TopologicalSpace L] :
    (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤).Normal :=
  normal_semidirectNormalSubgroup (weylHeisenbergAction L) ⊤ fun _ _ ↦ Subgroup.mem_top _
/-- Scoped normality instance for `semidirectNormalSubgroup (weylHeisenbergAction L) ⊤`. -/
scoped instance instNormalWeylHeisenbergFullSubgroup {L : Type*} [CommGroup L]
    [TopologicalSpace L] : (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤).Normal :=
  weylHeisenbergFullSubgroup_normal
/-- Closedness of `semidirectNormalSubgroup (weylHeisenbergAction L) ⊤` when `L` is `T₁`. -/
theorem weylHeisenbergFullSubgroup_isClosed {L : Type*} [CommGroup L] [TopologicalSpace L]
    [T1Space L] :
    IsClosed (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤ : Set (WeylHeisenberg L)) :=
  semidirectNormalSubgroup_isClosed (weylHeisenbergAction L) ⊤ isClosed_univ
/-- Every continuous character of `N = L̂ × 𝕋` in `WeylHeisenberg L` equals
`weylHeisenbergFullChar L y n` for a unique pair `(y, n) : L × ℤ` (`main.tex:599–600`). -/
theorem existsUnique_weylHeisenbergFullChar {L : Type*} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    (ξ : PontryaginDual (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)) :
    ∃! p : L × ℤ, weylHeisenbergFullChar L p.1 p.2 = ξ := by
  let eTop := semidirectNormalSubgroupTopEquiv (weylHeisenbergAction L)
  let eHom : (PontryaginDual L × Circle) →ₜ*
      semidirectNormalSubgroup (weylHeisenbergAction L) ⊤ :=
    { toMonoidHom := eTop.toMonoidHom, continuous_toFun := eTop.continuous_toFun }
  let η : PontryaginDual (PontryaginDual L × Circle) := PontryaginDual.map eHom ξ
  let pDual := PontryaginDual.prodMulEquiv (PontryaginDual L) Circle η
  let y : L := (PontryaginDual.evalEquiv L).symm pDual.1
  obtain ⟨n, hn, -⟩ := Circle.existsUnique_zpowContinuousMonoidHom pDual.2
  have h_ex : weylHeisenbergFullChar L y n = ξ := PontryaginDual.ext fun s ↦ by
    have hsymm : eTop.symm s = (s : WeylHeisenberg L).left :=
      semidirectNormalSubgroupTopEquiv_symm_apply _ s
    have hs : eTop (s : WeylHeisenberg L).left = s := hsymm ▸ eTop.apply_symm_apply s
    let ω := (s : WeylHeisenberg L).left.1
    let z := (s : WeylHeisenberg L).left.2
    have hη_eq : η (ω, z) = ξ s := by
      change ξ (eTop (s : WeylHeisenberg L).left) = ξ s
      rw [hs]
    have hωy : ω y = η (ω, 1) := by
      change ω ((PontryaginDual.evalEquiv L).symm pDual.1) = η (ω, 1)
      rw [PontryaginDual.apply_evalEquiv_symm]
      rfl
    have hzn : z ^ n = η (1, z) := by
      have hz' := DFunLike.congr_fun hn z
      rw [Circle.zpowContinuousMonoidHom_apply] at hz'
      exact hz'
    rw [weylHeisenbergFullChar_apply]
    change ω y * z ^ n = ξ s
    rw [hωy, hzn, ← map_mul η, Prod.mk_mul_mk, mul_one, one_mul, hη_eq]
  refine ⟨(y, n), h_ex, fun ⟨y', n'⟩ hq ↦ ?_⟩
  have h_eq : weylHeisenbergFullChar L y' n' = weylHeisenbergFullChar L y n := hq.trans h_ex.symm
  have hn_eq : n' = n := by
    apply Circle.zpowContinuousMonoidHom_injective
    refine ContinuousMonoidHom.ext fun z ↦ ?_
    have hz := DFunLike.congr_fun h_eq (eTop (1, z))
    simpa [weylHeisenbergFullChar_apply, eTop] using hz
  have hy_eq : y' = y := by
    apply (PontryaginDual.evalEquiv L).injective
    refine PontryaginDual.ext fun ω ↦ ?_
    have hω := DFunLike.congr_fun h_eq (eTop (ω, 1))
    simpa [weylHeisenbergFullChar_apply, eTop, PontryaginDual.evalEquiv_apply] using hω
  exact Prod.ext hy_eq hn_eq
/-- Surjectivity of `(y, n) ↦ weylHeisenbergFullChar L y n` onto `PontryaginDual (N)`. -/
theorem surjective_weylHeisenbergFullChar {L : Type*} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] :
    Function.Surjective (fun p : L × ℤ ↦ weylHeisenbergFullChar L p.1 p.2) := fun ξ ↦ by
  obtain ⟨p, hp, -⟩ := existsUnique_weylHeisenbergFullChar ξ
  exact ⟨p, hp⟩
/-- Character exhaustion `χ(N) = {χ_{y,n} : y ∈ L, n ∈ ℤ}` for `N = L̂ × 𝕋` (`main.tex:599`). -/
theorem range_weylHeisenbergFullChar {L : Type*} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] :
    Set.range (fun p : L × ℤ ↦ weylHeisenbergFullChar L p.1 p.2) = Set.univ :=
  Set.range_eq_univ.mpr surjective_weylHeisenbergFullChar
/-- Covariance identity modulo `N = L̂ × 𝕋` (``). -/
theorem eq_cov_prop_LT {L : Type*} [CommGroup L] [TopologicalSpace L] (y : L) (n : ℤ)
    (ψ : CovariantSpace (WeylHeisenberg L) (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)
      (weylHeisenbergFullChar L y n)) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ψ ⟨⟨ω, z⟩, x⟩ = (ω y : ℂ) * (ω x : ℂ) ^ (-n) * (z : ℂ) ^ n * ψ ⟨⟨1, 1⟩, x⟩ := by
  have h := eq_main_cov_prop_top (weylHeisenbergAction L)
    (weylHeisenbergFullFactorChar L y n) ψ x (ω, z)
  have h1 : (1 : PontryaginDual L × Circle) = (1, 1) := rfl
  rw [h, h1, weylHeisenbergAction_apply, weylHeisenbergFullFactorChar_apply, map_inv,
    Circle.coe_mul, Circle.coe_zpow, Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, zpow_neg]
  ring
end CaseFullAlgebraic

section CaseFullAnalytic
variable (L : Type*) [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace (PontryaginDual L)] [BorelSpace (PontryaginDual L)]
  [MeasurableSpace (WeylHeisenberg L)] [BorelSpace (WeylHeisenberg L)]
  (μDual : Measure (PontryaginDual L)) [μDual.IsHaarMeasure] (μL : Measure L) [μL.IsHaarMeasure]
/-- Canonical left Haar measure on `semidirectNormalSubgroup (weylHeisenbergAction L) ⊤`. -/
noncomputable def weylHeisenbergFullSubgroupHaar :
    Measure (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤) :=
  Measure.map (semidirectNormalSubgroupTopEquiv (weylHeisenbergAction L)) (dualCircleHaar L μDual)
/-- `weylHeisenbergFullSubgroupHaar L μDual` is a left Haar measure on the full normal factor. -/
instance instIsHaarMeasureWeylHeisenbergFullSubgroupHaar :
    (weylHeisenbergFullSubgroupHaar L μDual).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (dualCircleHaar L μDual)
    (semidirectNormalSubgroupTopEquiv (weylHeisenbergAction L))
private lemma covariantLpNorm_measure_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    (hN : IsClosed (N : Set G)) (μG : Measure G) [μG.IsHaarMeasure]
    (μ₁ μ₂ : Measure N) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] (heq : μ₁ = μ₂)
    {ξ : PontryaginDual N} (p : ℝ) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μ₁ p ψ = covariantLpNorm hN μG μ₂ p ψ := by subst heq; rfl
/-- Quotient `L^p` norm `‖ψ‖_{(p)}^p = ∫ x : L, ‖ψ ⟨⟨1, 1⟩, x⟩‖ ^ p ∂μL` for `N = L̂ × 𝕋`. -/
theorem weylHeisenberg_full_covariantLpNorm_rpow
    [MeasurableSpace ((WeylHeisenberg L) ⧸ semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)]
    [BorelSpace ((WeylHeisenberg L) ⧸ semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)]
    {y : L} {n : ℤ} {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (WeylHeisenberg L) (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)
      (weylHeisenbergFullChar L y n)) :
    have : (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤).Normal :=
      normal_semidirectNormalSubgroup (weylHeisenbergAction L) ⊤ (fun _ _ ↦ Subgroup.mem_top _)
    have : (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL).IsHaarMeasure :=
      semidirectHaar_isHaarMeasure _ (dualCircleHaar L μDual) μL
    (covariantLpNorm (weylHeisenbergFullSubgroup_isClosed (L := L))
      (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL)
      (weylHeisenbergFullSubgroupHaar L μDual) p ψ) ^ p = ∫ x : L, ‖ψ ⟨⟨1, 1⟩, x⟩‖ ^ p ∂μL := by
  intro _ _; let K := PontryaginDual L × Circle
  let hθtop : ∀ (x : L) (s : (⊤ : Subgroup K)),
      weylHeisenbergAction L x (s : K) ∈ (⊤ : Subgroup K) := fun _ _ ↦ Subgroup.mem_top _
  let Q := K ⧸ (⊤ : Subgroup K)
  let _ : MeasurableSpace Q := borel Q; have _ : BorelSpace Q := ⟨rfl⟩
  let _ : MeasurableSpace (Q ⋊[semidirectQuotientAction (weylHeisenbergAction L) ⊤ hθtop] L) :=
    borel _
  have _ : BorelSpace (Q ⋊[semidirectQuotientAction (weylHeisenbergAction L) ⊤ hθtop] L) := ⟨rfl⟩
  let topEquiv : K ≃ₜ* (⊤ : Subgroup K) := { Subgroup.topEquiv.symm with
    continuous_toFun := continuous_id.subtype_mk _, continuous_invFun := continuous_subtype_val }
  let μN_top : Measure (⊤ : Subgroup K) := Measure.map topEquiv (dualCircleHaar L μDual)
  have _ : μN_top.IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map (dualCircleHaar L μDual) topEquiv
  have _ : μN_top.Regular := Measure.Regular.map topEquiv.toHomeomorph
  let eN := semidirectNormalSubgroupEquiv (weylHeisenbergAction L) (⊤ : Subgroup K)
  have _ : (Measure.map eN μN_top).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μN_top eN
  have hcomp : (eN ∘ topEquiv) = ⇑(semidirectNormalSubgroupTopEquiv (weylHeisenbergAction L)) :=
    funext fun k ↦ Subtype.ext ((semidirectNormalSubgroupEquiv_apply _ _ _).trans
      (semidirectNormalSubgroupTopEquiv_apply _ k).symm)
  have hμN'_eq : weylHeisenbergFullSubgroupHaar L μDual = Measure.map eN μN_top :=
    ((Measure.map_map (map_continuous eN).measurable
      (map_continuous topEquiv).measurable).trans (by rw [hcomp]; rfl)).symm
  rw [covariantLpNorm_measure_congr (weylHeisenbergFullSubgroup_isClosed (L := L))
      (semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL)
      (weylHeisenbergFullSubgroupHaar L μDual) (Measure.map eN μN_top) hμN'_eq p ψ,
    semidirect_covariantLpNorm_rpow (weylHeisenbergAction L) ⊤ hθtop isClosed_univ
      (dualCircleHaar L μDual) μL μN_top hp ψ]
  have _ : Subsingleton Q := QuotientGroup.subsingleton_quotient_top
  have _ : DiscreteTopology Q := Subsingleton.discreteTopology
  have _ : Finite Q := inferInstance; have _ : SecondCountableTopology Q := inferInstance
  have _ : CompactSpace Q := Finite.compactSpace
  have _ := semidirectQuotientAction_continuousAction (weylHeisenbergAction L) ⊤ hθtop
  have _ : (Measure.dirac (1 : Q)).Regular := inferInstance
  have hdirac_eq : normalQuotientHaar isClosed_univ (dualCircleHaar L μDual) μN_top =
      Measure.dirac (1 : Q) := by
    symm; refine normalQuotientHaar_unique isClosed_univ (dualCircleHaar L μDual) μN_top
      (Measure.dirac (1 : Q)) fun φ _ _ ↦ ?_
    rw [integral_dirac]; change normalQuotientIntegral μN_top φ (((1 : K) : K) : Q) = _
    rw [normalQuotientIntegral_mk]; dsimp only [μN_top]; rw [integral_map_mulEquiv]
    exact integral_congr_ae (ae_of_all _ fun k ↦ by change φ (1 * k) = φ k; rw [one_mul])
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [semidirectActionModulus_eq_one_of_compactSpace, NNReal.coe_one, one_mul, hdirac_eq,
    integral_dirac]
  change descendCoset (fun k : K ↦ ‖ψ ⟨k, x⟩‖ ^ p) _ (((1 : K) : K) : Q) = _
  rw [descendCoset_mk]; rfl
/-- `Circle`-Haar convolution formula `(f * ψ) ⟨⟨ω, z⟩, x⟩` for `N = L̂ × 𝕋`. -/
theorem eq_f_conv_psi_LT_circleHaar (y : L) (n : ℤ) (f : C_c(WeylHeisenberg L, ℂ))
    (ψ : CovariantSpace (WeylHeisenberg L) (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)
      (weylHeisenbergFullChar L y n)) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      ((z : ℂ) ^ n * (ω y : ℂ) / (ω x : ℂ) ^ n) * ∫ x' : L, ∫ ω' : PontryaginDual L, ∫ w : Circle,
        f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨1, 1⟩, x / x'⟩ *
          starRingEnd ℂ (ω' y : ℂ) * (ω' x : ℂ) ^ n * (w : ℂ) ^ (-n) ∂circleHaar ∂μDual ∂μL := by
  rw [prop_Jxi_K (weylHeisenbergAction L) (dualCircleHaar L μDual) μL
    (weylHeisenbergFullFactorChar L y n) f ψ x (ω, z)]
  have hpre : (weylHeisenbergFullFactorChar L y n (weylHeisenbergAction L x⁻¹ (ω, z)) : ℂ) =
      (z : ℂ) ^ n * (ω y : ℂ) / (ω x : ℂ) ^ n := by
    rw [weylHeisenbergAction_apply, weylHeisenbergFullFactorChar_apply, map_inv, Circle.coe_mul,
      Circle.coe_zpow, Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, div_eq_mul_inv]; ring
  rw [hpre]; congr 1; refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
  dsimp only; rw [semidirectActionModulus_weylHeisenbergAction, NNReal.coe_one, one_smul]
  let ξ := weylHeisenbergFullFactorChar L y n
  let gK : PontryaginDual L × Circle → ℂ := fun k ↦
    f ⟨k, x'⟩ * ψ ⟨1, x'⁻¹ * x⟩ * starRingEnd ℂ (ξ (weylHeisenbergAction L x⁻¹ k) : ℂ)
  have hgKc : Continuous gK :=
    ((f.continuous.comp (SemidirectProduct.continuous_mk continuous_id continuous_const)).mul
      continuous_const).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp (ξ.continuous.comp
        (SemidirectProduct.ContinuousAction.continuous_mulAut x⁻¹))))
  have hgKs : HasCompactSupport gK := hasCompactSupport_slice_left f.hasCompactSupport x'
    fun k hf0 ↦ by dsimp only [gK]; rw [hf0, zero_mul, zero_mul]
  change ∫ k : PontryaginDual L × Circle, gK k ∂(dualCircleHaar L μDual) = _
  rw [integral_dualCircleHaar_of_hasCompactSupport L μDual hgKc hgKs]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_))
  dsimp only [gK, ξ]
  have hconj : starRingEnd ℂ (weylHeisenbergFullFactorChar L y n
      (weylHeisenbergAction L x⁻¹ (ω', w)) : ℂ) =
      starRingEnd ℂ (ω' y : ℂ) * (ω' x : ℂ) ^ n * (w : ℂ) ^ (-n) := by
    rw [← Circle.coe_inv_eq_conj]
    have hinv : (weylHeisenbergFullFactorChar L y n (weylHeisenbergAction L x⁻¹ (ω', w)))⁻¹ =
        (ω' y)⁻¹ * (ω' x) ^ n * w ^ (-n) := by
      rw [weylHeisenbergAction_apply, weylHeisenbergFullFactorChar_apply, map_inv, mul_inv,
        mul_zpow, inv_zpow, zpow_neg, mul_inv, inv_inv]; simp only [mul_assoc, mul_comm]
    rw [hinv, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_zpow,
      Circle.coe_zpow]
  have hxdiv : x'⁻¹ * x = x / x' := by rw [div_eq_mul_inv, mul_comm]
  have h1 : (1 : PontryaginDual L × Circle) = (1, 1) := rfl; rw [hconj, hxdiv, h1]; ring
/-- `[0, 2π]` convolution `(f * ψ) ⟨⟨ω, z⟩, x⟩` for `N = L̂ × 𝕋` (``). -/
theorem eq_f_conv_psi_LT (y : L) (n : ℤ) (f : C_c(WeylHeisenberg L, ℂ))
    (ψ : CovariantSpace (WeylHeisenberg L) (semidirectNormalSubgroup (weylHeisenbergAction L) ⊤)
      (weylHeisenbergFullChar L y n)) (x : L) (ω : PontryaginDual L) (z : Circle) :
    ∫ g : WeylHeisenberg L, f g * ψ (g⁻¹ * ⟨⟨ω, z⟩, x⟩)
        ∂(semidirectHaar (weylHeisenbergAction L) (dualCircleHaar L μDual) μL) =
      ((z : ℂ) ^ n * (ω y : ℂ) / (2 * Real.pi * (ω x : ℂ) ^ n)) * ∫ x' : L, ∫ ω' : PontryaginDual L,
        (∫ α in (0 : ℝ)..(2 * Real.pi), f ⟨⟨ω', Circle.exp α⟩, x'⟩ * ψ ⟨⟨1, 1⟩, x / x'⟩ *
          starRingEnd ℂ (ω' y : ℂ) * (ω' x : ℂ) ^ n *
          Complex.exp (-Complex.I * n * α)) ∂μDual ∂μL := by
  rw [eq_f_conv_psi_LT_circleHaar L μDual μL y n f ψ x ω z]
  have hinner : ∀ (x' : L) (ω' : PontryaginDual L),
      ∫ w : Circle, f ⟨⟨ω', w⟩, x'⟩ * ψ ⟨⟨1, 1⟩, x / x'⟩ *
          starRingEnd ℂ (ω' y : ℂ) * (ω' x : ℂ) ^ n * (w : ℂ) ^ (-n) ∂circleHaar =
        ((1 : ℂ) / (2 * Real.pi)) * (∫ α in (0 : ℝ)..(2 * Real.pi),
          f ⟨⟨ω', Circle.exp α⟩, x'⟩ * ψ ⟨⟨1, 1⟩, x / x'⟩ *
            starRingEnd ℂ (ω' y : ℂ) * (ω' x : ℂ) ^ n *
            Complex.exp (-Complex.I * n * α)) := fun x' ω' ↦ by
    rw [integral_circleHaar_eq_intervalIntegral_complex]; simp_rw [circleExp_zpow_neg]
  simp_rw [hinner, integral_const_mul]; ring
end CaseFullAnalytic

end

end Papers.arxiv_2103_04929
