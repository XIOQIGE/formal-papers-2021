module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2110_10932.GaussianGW
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subspace Detours for Gromov-Wasserstein

This module formalizes the subspace detour framework and invariance properties from
*Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`), including the orthogonal
subspace decomposition, subspace-optimal and `(E, F)`-optimal coupling sets, Monge-Independent and
Monge-Knothe couplings via measure disintegration, and the orthogonal invariance theorems of
Proposition 2. The Case-2 refutation of Proposition 1 is in
`Papers/arxiv_2110_10932/SubspaceCounterexample.lean`.

## Main declarations

* `Papers.arxiv_2110_10932.subspaceProdEquiv`
* `Papers.arxiv_2110_10932.norm_sub_sq_eq_subspaceProdEquiv`
* `Papers.arxiv_2110_10932.inner_eq_subspaceProdEquiv`
* `Papers.arxiv_2110_10932.subspacePairEquiv`
* `Papers.arxiv_2110_10932.subspaceProjCouplings`
* `Papers.arxiv_2110_10932.subspaceOptimalPlans`
* `Papers.arxiv_2110_10932.gwSubspaceOptimalPlans`
* `Papers.arxiv_2110_10932.orthCondKernel`
* `Papers.arxiv_2110_10932.mongeIndependentPlan`
* `Papers.arxiv_2110_10932.mongeKnothePlan`
* `Papers.arxiv_2110_10932.diffSubspaceGWInf`
* `Papers.arxiv_2110_10932.liftBotMap`
* `Papers.arxiv_2110_10932.subspaceProjCouplings_map_liftBot`
* `Papers.arxiv_2110_10932.prop2_distanceGW_subspace_invariant`
* `Papers.arxiv_2110_10932.prop2_innerGW_subspace_invariant`

## Source correspondence

* Section 2.2 (`neurips_2021.tex:216-241`): `subspaceProdEquiv`, `subspaceOptimalPlans`,
  `orthCondKernel`, `mongeIndependentPlan`, `mongeKnothePlan`.
* Section 3.1 (`neurips_2021.tex:280-285`): `subspaceProjCouplings`, `gwSubspaceOptimalPlans`.
* Section 3.2 (`neurips_2021.tex:300-310`, `appendix.tex:25-89`): `diffSubspaceGWInf`,
  `liftBotMap`, `subspaceProjCouplings_map_liftBot`, `prop2_distanceGW_subspace_invariant`,
  `prop2_innerGW_subspace_invariant`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace

section SubspaceDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (E : Submodule ℝ H) [E.HasOrthogonalProjection]

/-- Continuous linear equivalence decomposing an inner product space `H` into a subspace `E`
having an orthogonal projection and its orthogonal complement `Eᗮ`. -/
def subspaceProdEquiv : H ≃L[ℝ] E × Eᗮ where
  toFun x := (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x)
  invFun z := (z.1 : H) + (z.2 : H)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' c x := by refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [map_smul]
  left_inv x := by
    simp only [Submodule.coe_orthogonalProjectionOnto_apply]
    exact E.starProjection_add_starProjection_orthogonal x
  right_inv z := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.eq_starProjection_of_mem_orthogonal' z.1.2 z.2.2 rfl
    · rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.eq_starProjection_of_mem_orthogonal' z.2.2
        (E.le_orthogonal_orthogonal z.1.2) (add_comm (z.1 : H) z.2)
  continuous_toFun :=
    (E.orthogonalProjectionOnto.continuous).prodMk (Eᗮ.orthogonalProjectionOnto.continuous)
  continuous_invFun := continuous_subtype_val.fst'.add continuous_subtype_val.snd'

@[simp]
lemma subspaceProdEquiv_apply (x : H) :
    subspaceProdEquiv E x = (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x) := by rfl

@[simp]
lemma subspaceProdEquiv_symm_apply (z : E × Eᗮ) :
    (subspaceProdEquiv E).symm z = (z.1 : H) + (z.2 : H) := by rfl

/-- Pythagorean decomposition of squared distances under `subspaceProdEquiv`. -/
lemma norm_sub_sq_eq_subspaceProdEquiv (x x' : H) :
    ‖x - x'‖ ^ 2 =
      ‖E.orthogonalProjectionOnto x - E.orthogonalProjectionOnto x'‖ ^ 2 +
        ‖Eᗮ.orthogonalProjectionOnto x - Eᗮ.orthogonalProjectionOnto x'‖ ^ 2 := by
  simpa [map_sub] using Submodule.norm_sq_eq_add_norm_sq_projection (x - x') E

/-- Orthogonal decomposition of inner products under `subspaceProdEquiv`. -/
lemma inner_eq_subspaceProdEquiv (x x' : H) :
    ⟪x, x'⟫_ℝ =
      ⟪E.orthogonalProjectionOnto x, E.orthogonalProjectionOnto x'⟫_ℝ +
        ⟪Eᗮ.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x'⟫_ℝ := by
  have hx : x = (E.orthogonalProjectionOnto x : H) + (Eᗮ.orthogonalProjectionOnto x : H) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      E.starProjection_add_starProjection_orthogonal]
  have hx' : x' = (E.orthogonalProjectionOnto x' : H) + (Eᗮ.orthogonalProjectionOnto x' : H) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      E.starProjection_add_starProjection_orthogonal]
  have h12 : ⟪(E.orthogonalProjectionOnto x : H), (Eᗮ.orthogonalProjectionOnto x' : H)⟫_ℝ = 0 :=
    (E.mem_orthogonal _).1 (Eᗮ.orthogonalProjectionOnto x').2 _ (E.orthogonalProjectionOnto x).2
  have h21 : ⟪(Eᗮ.orthogonalProjectionOnto x : H), (E.orthogonalProjectionOnto x' : H)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (E.mem_orthogonal _).1 (Eᗮ.orthogonalProjectionOnto x).2 _
      (E.orthogonalProjectionOnto x').2
  conv_lhs => rw [hx, hx']
  rw [inner_add_left, inner_add_right, inner_add_right, h12, h21, add_zero, zero_add]
  rfl

end SubspaceDecomposition

section PairDecomposition

variable {Hp Hq : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
  [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq]
  (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
  [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]

/-- Continuous linear equivalence splitting a product `Hp × Hq` into its projected component
`E × F` and orthogonal component `Eᗮ × Fᗮ`. -/
def subspacePairEquiv : (Hp × Hq) ≃L[ℝ] (E × F) × (Eᗮ × Fᗮ) where
  toFun z := ((E.orthogonalProjectionOnto z.1, F.orthogonalProjectionOnto z.2),
    (Eᗮ.orthogonalProjectionOnto z.1, Fᗮ.orthogonalProjectionOnto z.2))
  invFun w := ((subspaceProdEquiv E).symm (w.1.1, w.2.1), (subspaceProdEquiv F).symm (w.1.2, w.2.2))
  map_add' z₁ z₂ := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp [map_add]
  map_smul' c z := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp [map_smul]
  left_inv z := Prod.ext ((subspaceProdEquiv E).left_inv z.1) ((subspaceProdEquiv F).left_inv z.2)
  right_inv w := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp
  continuous_toFun :=
    ((E.orthogonalProjectionOnto.continuous.comp continuous_fst).prodMk
      (F.orthogonalProjectionOnto.continuous.comp continuous_snd)).prodMk
      ((Eᗮ.orthogonalProjectionOnto.continuous.comp continuous_fst).prodMk
        (Fᗮ.orthogonalProjectionOnto.continuous.comp continuous_snd))
  continuous_invFun :=
    ((subspaceProdEquiv E).symm.continuous.comp
      (continuous_fst.fst'.prodMk continuous_fst.snd')).prodMk
      ((subspaceProdEquiv F).symm.continuous.comp
        (continuous_snd.fst'.prodMk continuous_snd.snd'))

@[simp]
lemma subspacePairEquiv_apply (z : Hp × Hq) :
    subspacePairEquiv E F z = ((E.orthogonalProjectionOnto z.1, F.orthogonalProjectionOnto z.2),
      (Eᗮ.orthogonalProjectionOnto z.1, Fᗮ.orthogonalProjectionOnto z.2)) := by rfl

@[simp]
lemma subspacePairEquiv_symm_apply (w : (E × F) × (Eᗮ × Fᗮ)) :
    (subspacePairEquiv E F).symm w =
      ((w.1.1 : Hp) + (w.2.1 : Hp), (w.1.2 : Hq) + (w.2.2 : Hq)) := by rfl

end PairDecomposition

section SubspaceDetourPlans

/-- The set `Π_{E,F}(μ, ν; γEF)` of couplings of `μ` and `ν` whose pushforward onto `E × F`
under `(π^E, π^F)` equals `γEF`. -/
def subspaceProjCouplings {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (μ : Measure Hp) (ν : Measure Hq) (γEF : Measure (E × F)) : Set (Measure (Hp × Hq)) :=
  {γ | IsCoupling γ μ ν ∧
    γ.map (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) = γEF}

@[simp]
lemma mem_subspaceProjCouplings_iff {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    {E : Submodule ℝ Hp} {F : Submodule ℝ Hq}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    {μ : Measure Hp} {ν : Measure Hq} {γEF : Measure (E × F)} {γ : Measure (Hp × Hq)} :
    γ ∈ subspaceProjCouplings E F μ ν γEF ↔ IsCoupling γ μ ν ∧
      γ.map (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) = γEF := by rfl

/-- Predicate stating that `γ` is a `2`-Wasserstein optimal coupling between `μ` and `ν`. -/
def IsW2OptimalCoupling {X : Type*} [MeasurableSpace X] [EDist X]
    (γ : Measure (X × X)) (μ ν : Measure X) : Prop :=
  IsCoupling γ μ ν ∧ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 γ = wassersteinEDist 2 μ ν

@[simp]
lemma isW2OptimalCoupling_iff {X : Type*} [MeasurableSpace X] [EDist X]
    {γ : Measure (X × X)} {μ ν : Measure X} :
    IsW2OptimalCoupling γ μ ν ↔
      IsCoupling γ μ ν ∧ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 γ = wassersteinEDist 2 μ ν := by
  rfl

lemma isW2OptimalCoupling_iff_isOptimalCoupling {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {γ : Measure (X × X)} {μ ν : Measure X} :
    IsW2OptimalCoupling γ μ ν ↔
      IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) γ μ ν := by
  simpa only [IsW2OptimalCoupling, ENNReal.toReal_ofNat] using
    (isOptimalCoupling_edist_rpow_iff hd (p := 2) (by norm_num) (by norm_num)).symm

/-- The set `Π_E(μ, ν)` of `E`-optimal plans: couplings `γ ∈ Π(μ, ν)` whose projection
`(π^E, π^E)_# γ` is `W₂`-optimal between `μ_E = π^E_# μ` and `ν_E = π^E_# ν`. -/
def subspaceOptimalPlans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (μ ν : Measure H) : Set (Measure (H × H)) :=
  {γ | IsCoupling γ μ ν ∧ IsW2OptimalCoupling
    (γ.map (Prod.map E.orthogonalProjectionOnto E.orthogonalProjectionOnto))
    (μ.map E.orthogonalProjectionOnto) (ν.map E.orthogonalProjectionOnto)}

lemma mem_subspaceOptimalPlans_iff_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {E : Submodule ℝ H} [E.HasOrthogonalProjection]
    {μ ν : Measure H} {γ : Measure (H × H)} :
    γ ∈ subspaceOptimalPlans E μ ν ↔
      ∃ γE, IsW2OptimalCoupling γE (μ.map E.orthogonalProjectionOnto)
        (ν.map E.orthogonalProjectionOnto) ∧ γ ∈ subspaceProjCouplings E E μ ν γE :=
  ⟨fun ⟨hγ, hopt⟩ ↦ ⟨_, hopt, hγ, rfl⟩, fun ⟨_, hopt, hγ, h⟩ ↦ ⟨hγ, h ▸ hopt⟩⟩

/-- Predicate stating that `γ` attains the `p`-Gromov-Wasserstein distance between `(μ, ωX)` and
`(ν, ωY)`. -/
def IsGWOptimalCoupling {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [EDist Z]
    (p : ℝ≥0∞) (ωX : X × X → Z) (ωY : Y × Y → Z)
    (γ : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  IsCoupling γ μ ν ∧ gromovWassersteinDistortion p ωX ωY γ = gromovWassersteinEDist p μ ωX ν ωY

@[simp]
lemma isGWOptimalCoupling_iff {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [EDist Z]
    {p : ℝ≥0∞} {ωX : X × X → Z} {ωY : Y × Y → Z} {γ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} :
    IsGWOptimalCoupling p ωX ωY γ μ ν ↔
      IsCoupling γ μ ν ∧
        gromovWassersteinDistortion p ωX ωY γ = gromovWassersteinEDist p μ ωX ν ωY := by rfl

/-- The set `Π_{E,F}(μ, ν)` of `(E, F)`-optimal plans for Gromov-Wasserstein with kernels `ωE`,
`ωF`: couplings `γ ∈ Π(μ, ν)` whose projection `(π^E, π^F)_# γ` minimizes the `2`-GW distortion
between `μ_E` and `ν_F`. -/
def gwSubspaceOptimalPlans {Hp Hq Z : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    [EDist Z] (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (ωE : E × E → Z) (ωF : F × F → Z) (μ : Measure Hp) (ν : Measure Hq) :
    Set (Measure (Hp × Hq)) :=
  {γ | IsCoupling γ μ ν ∧ IsGWOptimalCoupling 2 ωE ωF
    (γ.map (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto))
    (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto)}

lemma mem_gwSubspaceOptimalPlans_iff_exists {Hp Hq Z : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    [EDist Z] {E : Submodule ℝ Hp} {F : Submodule ℝ Hq}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    {ωE : E × E → Z} {ωF : F × F → Z} {μ : Measure Hp} {ν : Measure Hq}
    {γ : Measure (Hp × Hq)} :
    γ ∈ gwSubspaceOptimalPlans E F ωE ωF μ ν ↔
      ∃ γEF, IsGWOptimalCoupling 2 ωE ωF γEF
        (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto) ∧
        γ ∈ subspaceProjCouplings E F μ ν γEF :=
  ⟨fun ⟨hγ, hopt⟩ ↦ ⟨_, hopt, hγ, rfl⟩, fun ⟨_, hopt, hγ, h⟩ ↦ ⟨hγ, h ▸ hopt⟩⟩

/-- Conditional probability kernel `μ_{Eᗮ | E}` obtained by disintegrating `μ` pushed forward
along `subspaceProdEquiv E : H ≃L[ℝ] E × Eᗮ`. -/
def orthCondKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (μ : Measure H) [IsFiniteMeasure μ] : Kernel E Eᗮ :=
  condDistrib Prod.snd Prod.fst (μ.map (subspaceProdEquiv E))

lemma orthCondKernel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (μ : Measure H) [IsFiniteMeasure μ] :
    orthCondKernel E μ = condDistrib Prod.snd Prod.fst (μ.map (subspaceProdEquiv E)) := by rfl

instance instIsMarkovKernelOrthCondKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (μ : Measure H) [IsFiniteMeasure μ] : IsMarkovKernel (orthCondKernel E μ) := by
  rw [orthCondKernel_def]; infer_instance

lemma compProd_orthCondKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (μ : Measure H) [IsFiniteMeasure μ] :
    (μ.map E.orthogonalProjectionOnto) ⊗ₘ orthCondKernel E μ = μ.map (subspaceProdEquiv E) := by
  have hfst : (μ.map (subspaceProdEquiv E)).map Prod.fst = μ.map E.orthogonalProjectionOnto := by
    rw [Measure.map_map (measurable_fst (α := E) (β := Eᗮ))
      (subspaceProdEquiv E).continuous.measurable]; rfl
  rw [orthCondKernel_def, ← hfst]
  have heta : (fun a : E × Eᗮ ↦ (a.1, a.2)) = id := funext Prod.eta
  simpa only [heta, Measure.map_id] using
    ProbabilityTheory.compProd_map_condDistrib (μ := μ.map (subspaceProdEquiv E))
      (X := (Prod.fst : E × Eᗮ → E)) (Y := (Prod.snd : E × Eᗮ → Eᗮ))
      measurable_fst.aemeasurable measurable_snd.aemeasurable

/-- Monge-Knothe lifting of a subspace plan `γEF` on `E × F` and a conditional kernel `γBot` on
`Eᗮ × Fᗮ` given `(x_E, y_F)` to `Hp × Hq`. -/
def mongeKnothePlan {Hp Hq : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [MeasurableSpace Hp] [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (γEF : Measure (E × F)) (γBot : Kernel (E × F) (Eᗮ × Fᗮ)) : Measure (Hp × Hq) :=
  (γEF ⊗ₘ γBot).map (subspacePairEquiv E F).symm

lemma mongeKnothePlan_def {Hp Hq : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [MeasurableSpace Hp] [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (γEF : Measure (E × F)) (γBot : Kernel (E × F) (Eᗮ × Fᗮ)) :
    mongeKnothePlan E F γEF γBot = (γEF ⊗ₘ γBot).map (subspacePairEquiv E F).symm := by rfl

/-- Pushing a Monge-Knothe plan forward along `subspacePairEquiv E F` recovers the
composition-product `γEF ⊗ₘ γBot`. -/
lemma map_subspacePairEquiv_mongeKnothePlan {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [SecondCountableTopology Hp]
    [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [SecondCountableTopology Hq]
    [MeasurableSpace Hq] [BorelSpace Hq]
    {E : Submodule ℝ Hp} {F : Submodule ℝ Hq}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (γEF : Measure (E × F)) (γBot : Kernel (E × F) (Eᗮ × Fᗮ)) :
    (mongeKnothePlan E F γEF γBot).map (subspacePairEquiv E F) = γEF ⊗ₘ γBot := by
  rw [mongeKnothePlan_def, Measure.map_map (subspacePairEquiv E F).continuous.measurable
    (subspacePairEquiv E F).symm.continuous.measurable]
  simp only [ContinuousLinearEquiv.self_comp_symm, Measure.map_id]

private lemma compProd_map_prodMap {A B C D E' F' : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace E'] [MeasurableSpace F']
    {γ : Measure (A × B)} {κ : Kernel (A × B) (C × D)} [IsFiniteMeasure γ] [IsMarkovKernel κ]
    {π₁ : A × B → E'} {π₂ : C × D → F'} (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂)
    {μ : Measure E'} {η : Kernel E' F'} [IsMarkovKernel η]
    (hmap : γ.map π₁ = μ) (hker : ∀ᵐ p ∂γ, (κ p).map π₂ = η (π₁ p)) :
    (γ ⊗ₘ κ).map (fun w : (A × B) × (C × D) ↦ (π₁ w.1, π₂ w.2)) = μ ⊗ₘ η := by
  have hfinμ : IsFiniteMeasure μ := by
    rw [← hmap]
    exact Measure.isFiniteMeasure_map γ π₁
  have hφ : Measurable (fun w : (A × B) × (C × D) ↦ (π₁ w.1, π₂ w.2)) :=
    (hπ₁.comp measurable_fst).prodMk (hπ₂.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.compProd_apply (hs.preimage hφ), Measure.compProd_apply hs]
  have hae : (fun p : A × B ↦ κ p (Prod.mk p ⁻¹' ((fun w ↦ (π₁ w.1, π₂ w.2)) ⁻¹' s))) =ᵐ[γ]
      fun p : A × B ↦ η (π₁ p) (Prod.mk (π₁ p) ⁻¹' s) := by
    filter_upwards [hker] with p hp
    have hpre : Prod.mk p ⁻¹' ((fun w : (A × B) × (C × D) ↦ (π₁ w.1, π₂ w.2)) ⁻¹' s) =
        π₂ ⁻¹' (Prod.mk (π₁ p) ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply hπ₂ (hs.preimage measurable_prodMk_left), hp]
  rw [lintegral_congr_ae hae, ← lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hπ₁, hmap]

/-- Any Monge-Knothe lifting whose conditional kernel couples the orthogonal conditionals belongs
to `subspaceProjCouplings E F μ ν γEF`. -/
lemma mongeKnothePlan_mem_subspaceProjCouplings {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp] [SecondCountableTopology Hp]
    [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [CompleteSpace Hq] [SecondCountableTopology Hq]
    [MeasurableSpace Hq] [BorelSpace Hq]
    {E : Submodule ℝ Hp} {F : Submodule ℝ Hq}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    {μ : Measure Hp} {ν : Measure Hq} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γEF : Measure (E × F)}
    (hγEF : IsCoupling γEF (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto))
    (γBot : Kernel (E × F) (Eᗮ × Fᗮ)) [IsMarkovKernel γBot]
    (hBot : ∀ᵐ p ∂γEF, IsCoupling (γBot p) (orthCondKernel E μ p.1) (orthCondKernel F ν p.2)) :
    mongeKnothePlan E F γEF γBot ∈ subspaceProjCouplings E F μ ν γEF := by
  have hfinEF : IsFiniteMeasure γEF := hγEF.isFiniteMeasure
  have hmSymm : Measurable (subspacePairEquiv E F).symm :=
    (subspacePairEquiv E F).symm.continuous.measurable
  have hmE : Measurable (subspaceProdEquiv E) := (subspaceProdEquiv E).continuous.measurable
  have hmF : Measurable (subspaceProdEquiv F) := (subspaceProdEquiv F).continuous.measurable
  have hfstMap : (mongeKnothePlan E F γEF γBot).fst.map (subspaceProdEquiv E) =
      μ.map (subspaceProdEquiv E) := by
    have hcomp : ((subspaceProdEquiv E : Hp → E × Eᗮ) ∘ Prod.fst) ∘
        ((subspacePairEquiv E F).symm : (E × F) × (Eᗮ × Fᗮ) → Hp × Hq) =
        fun w ↦ (w.1.1, w.2.1) := funext fun w ↦ (subspaceProdEquiv E).apply_symm_apply _
    rw [mongeKnothePlan_def, Measure.fst, Measure.map_map hmE measurable_fst,
      Measure.map_map (hmE.comp measurable_fst) hmSymm, hcomp, ← compProd_orthCondKernel E μ]
    exact compProd_map_prodMap measurable_fst measurable_fst hγEF.fst_eq
      (hBot.mono fun p hp ↦ hp.fst_eq)
  have hsndMap : (mongeKnothePlan E F γEF γBot).snd.map (subspaceProdEquiv F) =
      ν.map (subspaceProdEquiv F) := by
    have hcomp : ((subspaceProdEquiv F : Hq → F × Fᗮ) ∘ Prod.snd) ∘
        ((subspacePairEquiv E F).symm : (E × F) × (Eᗮ × Fᗮ) → Hp × Hq) =
        fun w ↦ (w.1.2, w.2.2) := funext fun w ↦ (subspaceProdEquiv F).apply_symm_apply _
    rw [mongeKnothePlan_def, Measure.snd, Measure.map_map hmF measurable_snd,
      Measure.map_map (hmF.comp measurable_snd) hmSymm, hcomp, ← compProd_orthCondKernel F ν]
    exact compProd_map_prodMap measurable_snd measurable_snd hγEF.snd_eq
      (hBot.mono fun p hp ↦ hp.snd_eq)
  have hfst : (mongeKnothePlan E F γEF γBot).fst = μ := by
    have h := congrArg (Measure.map (subspaceProdEquiv E).symm) hfstMap
    simpa [Measure.map_map (subspaceProdEquiv E).symm.continuous.measurable hmE,
      ContinuousLinearEquiv.symm_comp_self, Measure.map_id] using h
  have hsnd : (mongeKnothePlan E F γEF γBot).snd = ν := by
    have h := congrArg (Measure.map (subspaceProdEquiv F).symm) hsndMap
    simpa [Measure.map_map (subspaceProdEquiv F).symm.continuous.measurable hmF,
      ContinuousLinearEquiv.symm_comp_self, Measure.map_id] using h
  refine ⟨⟨hfst, hsnd⟩, ?_⟩
  have hproj : (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) ∘
      ((subspacePairEquiv E F).symm : (E × F) × (Eᗮ × Fᗮ) → Hp × Hq) = Prod.fst := by
    funext w
    refine Prod.ext ?_ ?_ <;> simp
  rw [mongeKnothePlan_def, Measure.map_map (E.orthogonalProjectionOnto.continuous.prodMap
    F.orthogonalProjectionOnto.continuous).measurable hmSymm, hproj]
  exact Measure.fst_compProd γEF γBot

/-- Monge-Independent plan `γEF ⊗ (μ_{Eᗮ | E} ⊗ ν_{Fᗮ | F})` lifted to `Hp × Hq`. -/
def mongeIndependentPlan {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp] [SecondCountableTopology Hp]
    [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [CompleteSpace Hq] [SecondCountableTopology Hq]
    [MeasurableSpace Hq] [BorelSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (μ : Measure Hp) (ν : Measure Hq) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γEF : Measure (E × F)) : Measure (Hp × Hq) :=
  mongeKnothePlan E F γEF (orthCondKernel E μ ∥ₖ orthCondKernel F ν)

lemma mongeIndependentPlan_def {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp] [SecondCountableTopology Hp]
    [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [CompleteSpace Hq] [SecondCountableTopology Hq]
    [MeasurableSpace Hq] [BorelSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (μ : Measure Hp) (ν : Measure Hq) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γEF : Measure (E × F)) :
    mongeIndependentPlan E F μ ν γEF =
      mongeKnothePlan E F γEF (orthCondKernel E μ ∥ₖ orthCondKernel F ν) := by rfl

/-- The Monge-Independent lifting belongs to `subspaceProjCouplings E F μ ν γEF` whenever `γEF`
couples the projected marginals `μ_E` and `ν_F`. -/
lemma mongeIndependentPlan_mem_subspaceProjCouplings {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp] [SecondCountableTopology Hp]
    [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [CompleteSpace Hq] [SecondCountableTopology Hq]
    [MeasurableSpace Hq] [BorelSpace Hq]
    {E : Submodule ℝ Hp} {F : Submodule ℝ Hq}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    {μ : Measure Hp} {ν : Measure Hq} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γEF : Measure (E × F)}
    (hγEF : IsCoupling γEF (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto)) :
    mongeIndependentPlan E F μ ν γEF ∈ subspaceProjCouplings E F μ ν γEF := by
  rw [mongeIndependentPlan_def]
  refine mongeKnothePlan_mem_subspaceProjCouplings hγEF _ (.of_forall fun p ↦ ?_)
  rw [Kernel.parallelComp_apply]
  exact isCoupling_prod (orthCondKernel E μ p.1) (orthCondKernel F ν p.2)

/-- Infimal `p`-Gromov-Wasserstein distortion over the subspace-projected coupling class
`subspaceProjCouplings E F μ ν γEF`. -/
def diffSubspaceGWInf {Hp Hq Z : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    [EDist Z] (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (μ : Measure Hp) (ν : Measure Hq) (γEF : Measure (E × F))
    (p : ℝ≥0∞) (ωX : Hp × Hp → Z) (ωY : Hq × Hq → Z) : ℝ≥0∞ :=
  ⨅ (γ : Measure (Hp × Hq)) (_ : γ ∈ subspaceProjCouplings E F μ ν γEF),
    gromovWassersteinDistortion p ωX ωY γ

lemma diffSubspaceGWInf_def {Hp Hq Z : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [MeasurableSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    [EDist Z] (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (μ : Measure Hp) (ν : Measure Hq) (γEF : Measure (E × F))
    (p : ℝ≥0∞) (ωX : Hp × Hp → Z) (ωY : Hq × Hq → Z) :
    diffSubspaceGWInf E F μ ν γEF p ωX ωY =
      ⨅ (γ : Measure (Hp × Hq)) (_ : γ ∈ subspaceProjCouplings E F μ ν γEF),
        gromovWassersteinDistortion p ωX ωY γ := by rfl

end SubspaceDetourPlans

section Proposition2

/-- Lift a transformation `fBot : Eᗮ → Eᗮ` to `H → H` acting as the identity on `E` and as
`fBot` on `Eᗮ`. -/
def liftBotMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (fBot : Eᗮ → Eᗮ) : H → H :=
  fun x ↦ (E.orthogonalProjectionOnto x : H) + (fBot (Eᗮ.orthogonalProjectionOnto x) : H)

@[simp]
lemma liftBotMap_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (fBot : Eᗮ → Eᗮ) (x : H) :
    liftBotMap E fBot x =
      (E.orthogonalProjectionOnto x : H) + (fBot (Eᗮ.orthogonalProjectionOnto x) : H) := by
  rfl

lemma orthogonalProjectionOnto_liftBotMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (fBot : Eᗮ → Eᗮ) (x : H) :
    E.orthogonalProjectionOnto (liftBotMap E fBot x) = E.orthogonalProjectionOnto x := by
  ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, liftBotMap_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal' (E.orthogonalProjectionOnto x).2
    (fBot (Eᗮ.orthogonalProjectionOnto x)).2 rfl

lemma orthogonal_orthogonalProjectionOnto_liftBotMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (fBot : Eᗮ → Eᗮ) (x : H) :
    Eᗮ.orthogonalProjectionOnto (liftBotMap E fBot x) = fBot (Eᗮ.orthogonalProjectionOnto x) := by
  ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, liftBotMap_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal'
    (fBot (Eᗮ.orthogonalProjectionOnto x)).2
    (E.le_orthogonal_orthogonal (E.orthogonalProjectionOnto x).2)
    (add_comm _ _)

@[simp]
lemma liftBotMap_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] :
    liftBotMap E id = id := by
  ext x
  simp only [liftBotMap_apply, id_eq, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_add_starProjection_orthogonal]

lemma liftBotMap_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (fBot gBot : Eᗮ → Eᗮ) :
    liftBotMap E fBot ∘ liftBotMap E gBot = liftBotMap E (fBot ∘ gBot) := by
  funext x
  dsimp only [Function.comp_apply]
  rw [liftBotMap_apply, orthogonalProjectionOnto_liftBotMap,
    orthogonal_orthogonalProjectionOnto_liftBotMap]
  rfl

/-- Measurable equivalence on `H` lifted from a measurable equivalence on `Eᗮ`. -/
def liftBotMeasurableEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ᵐ Eᗮ) : H ≃ᵐ H where
  toFun := liftBotMap E eBot
  invFun := liftBotMap E eBot.symm
  left_inv x := by
    have h := congrFun (liftBotMap_comp E eBot.symm eBot) x
    simpa only [Function.comp_apply, MeasurableEquiv.symm_comp_self, liftBotMap_id, id_eq] using h
  right_inv x := by
    have h := congrFun (liftBotMap_comp E eBot eBot.symm) x
    simpa only [Function.comp_apply, MeasurableEquiv.self_comp_symm, liftBotMap_id, id_eq] using h
  measurable_toFun :=
    (continuous_subtype_val.measurable.comp E.orthogonalProjectionOnto.continuous.measurable).add
      (continuous_subtype_val.measurable.comp
        (eBot.measurable.comp Eᗮ.orthogonalProjectionOnto.continuous.measurable))
  measurable_invFun :=
    (continuous_subtype_val.measurable.comp E.orthogonalProjectionOnto.continuous.measurable).add
      (continuous_subtype_val.measurable.comp
        (eBot.symm.measurable.comp Eᗮ.orthogonalProjectionOnto.continuous.measurable))

@[simp]
lemma coe_liftBotMeasurableEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ᵐ Eᗮ) :
    (liftBotMeasurableEquiv E eBot : H → H) = liftBotMap E eBot := by
  rfl

/-- Isometric equivalence on `H` lifted from an isometric equivalence on `Eᗮ`. -/
def liftBotIsometryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ᵢ Eᗮ) : H ≃ᵢ H where
  toFun := liftBotMap E eBot
  invFun := liftBotMap E eBot.symm
  left_inv x := by
    have h := congrFun (liftBotMap_comp E eBot.symm eBot) x
    simpa only [Function.comp_apply, IsometryEquiv.symm_comp_self, liftBotMap_id, id_eq] using h
  right_inv x := by
    have h := congrFun (liftBotMap_comp E eBot eBot.symm) x
    simpa only [Function.comp_apply, IsometryEquiv.self_comp_symm, liftBotMap_id, id_eq] using h
  isometry_toFun := Isometry.of_dist_eq fun x x' ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_eq_subspaceProdEquiv E, norm_sub_sq_eq_subspaceProdEquiv E,
      orthogonalProjectionOnto_liftBotMap, orthogonalProjectionOnto_liftBotMap,
      orthogonal_orthogonalProjectionOnto_liftBotMap,
      orthogonal_orthogonalProjectionOnto_liftBotMap]
    have hdist : ‖eBot (Eᗮ.orthogonalProjectionOnto x) -
        eBot (Eᗮ.orthogonalProjectionOnto x')‖ =
        ‖Eᗮ.orthogonalProjectionOnto x - Eᗮ.orthogonalProjectionOnto x'‖ := by
      simpa only [dist_eq_norm] using eBot.dist_eq _ _
    rw [hdist]

@[simp]
lemma coe_liftBotIsometryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ᵢ Eᗮ) :
    (liftBotIsometryEquiv E eBot : H → H) = liftBotMap E eBot := by
  rfl

/-- Linear isometric equivalence on `H` lifted from a linear isometric equivalence on `Eᗮ`. -/
def liftBotLinearIsometryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ₗᵢ[ℝ] Eᗮ) : H ≃ₗᵢ[ℝ] H where
  toFun := liftBotMap E eBot
  invFun := liftBotMap E eBot.symm
  map_add' x y := by
    simp only [liftBotMap_apply, map_add, Submodule.coe_add, add_add_add_comm]
  map_smul' c x := by
    simp only [liftBotMap_apply, map_smul, Submodule.coe_smul, smul_add, RingHom.id_apply]
  left_inv x := by
    have h := congrFun (liftBotMap_comp E eBot.symm eBot) x
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_comp_self, liftBotMap_id, id_eq]
      using h
  right_inv x := by
    have h := congrFun (liftBotMap_comp E eBot eBot.symm) x
    simpa only [Function.comp_apply, LinearIsometryEquiv.self_comp_symm, liftBotMap_id, id_eq]
      using h
  norm_map' x := by
    have hn : ‖liftBotMap E eBot x‖ ^ 2 = ‖x‖ ^ 2 := by
      calc ‖liftBotMap E eBot x‖ ^ 2
          = ‖liftBotMap E eBot x - 0‖ ^ 2 := by rw [sub_zero]
        _ = ‖E.orthogonalProjectionOnto (liftBotMap E eBot x) - E.orthogonalProjectionOnto 0‖ ^ 2 +
              ‖Eᗮ.orthogonalProjectionOnto (liftBotMap E eBot x) -
                Eᗮ.orthogonalProjectionOnto 0‖ ^ 2 :=
            norm_sub_sq_eq_subspaceProdEquiv E _ 0
        _ = ‖E.orthogonalProjectionOnto x - E.orthogonalProjectionOnto 0‖ ^ 2 +
              ‖Eᗮ.orthogonalProjectionOnto x - Eᗮ.orthogonalProjectionOnto 0‖ ^ 2 := by
            simp only [orthogonalProjectionOnto_liftBotMap,
              orthogonal_orthogonalProjectionOnto_liftBotMap, map_zero, sub_zero, eBot.norm_map]
        _ = ‖x - 0‖ ^ 2 := (norm_sub_sq_eq_subspaceProdEquiv E x 0).symm
        _ = ‖x‖ ^ 2 := by rw [sub_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn

@[simp]
lemma coe_liftBotLinearIsometryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (eBot : Eᗮ ≃ₗᵢ[ℝ] Eᗮ) :
    (liftBotLinearIsometryEquiv E eBot : H → H) = liftBotMap E eBot := by
  rfl

/-- Equivariance of `subspaceProjCouplings` under measurable equivalences on `Eᗮ` and `Fᗮ`
(Paty-Cuturi Lemma 6 adapted to `(E, F)`-projections). -/
lemma subspaceProjCouplings_map_liftBot {Hp Hq : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [SecondCountableTopology Hp] [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq]
    [SecondCountableTopology Hq] [MeasurableSpace Hq] [BorelSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (eE : Eᗮ ≃ᵐ Eᗮ) (eF : Fᗮ ≃ᵐ Fᗮ)
    (μ : Measure Hp) (ν : Measure Hq) (γEF : Measure (E × F)) :
    subspaceProjCouplings E F (μ.map (liftBotMap E eE)) (ν.map (liftBotMap F eF)) γEF =
      (fun γ ↦ γ.map (Prod.map (liftBotMap E eE) (liftBotMap F eF))) ''
        subspaceProjCouplings E F μ ν γEF := by
  let fE : Hp ≃ᵐ Hp := liftBotMeasurableEquiv E eE
  let fF : Hq ≃ᵐ Hq := liftBotMeasurableEquiv F eF
  have hfE : (fE : Hp → Hp) = liftBotMap E eE := rfl
  have hfF : (fF : Hq → Hq) = liftBotMap F eF := rfl
  have hproj : ∀ γ : Measure (Hp × Hq),
      (γ.map (Prod.map (liftBotMap E eE) (liftBotMap F eF))).map
          (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) =
        γ.map (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) := by
    intro γ
    rw [← hfE, ← hfF, Measure.map_map
      (E.orthogonalProjectionOnto.continuous.prodMap
        F.orthogonalProjectionOnto.continuous).measurable
      (fE.measurable.prodMap fF.measurable)]
    congr 1
    funext z
    exact Prod.ext (orthogonalProjectionOnto_liftBotMap E eE z.1)
      (orthogonalProjectionOnto_liftBotMap F eF z.2)
  ext γ'
  simp only [mem_subspaceProjCouplings_iff, Set.mem_image]
  constructor
  · rintro ⟨hγ'c, hγ'p⟩
    rw [← hfE, ← hfF] at hγ'c
    refine ⟨γ'.map (Prod.map fE.symm fF.symm), ⟨?_, ?_⟩, ?_⟩
    · rw [← isCoupling_map_prodMap_iff fE fF]
      have hid : (γ'.map (Prod.map fE.symm fF.symm)).map (Prod.map fE fF) = γ' :=
        MeasurableEquiv.map_map_symm (ν := γ') (fE.prodCongr fF)
      simpa only [hid] using hγ'c
    · have hid : (γ'.map (Prod.map fE.symm fF.symm)).map (Prod.map fE fF) = γ' :=
        MeasurableEquiv.map_map_symm (ν := γ') (fE.prodCongr fF)
      rw [← hproj (γ'.map (Prod.map fE.symm fF.symm))]
      simpa only [← hfE, ← hfF, hid] using hγ'p
    · simp only [← hfE, ← hfF]
      exact MeasurableEquiv.map_map_symm (ν := γ') (fE.prodCongr fF)
  · rintro ⟨γ, ⟨hγc, hγp⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hfE, ← hfF]
      exact hγc.map fE.measurable fF.measurable
    · exact (hproj γ).trans hγp

private lemma diffSubspaceGWInf_map_liftBot_eq {Hp Hq Z : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [SecondCountableTopology Hp] [MeasurableSpace Hp] [BorelSpace Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq]
    [SecondCountableTopology Hq] [MeasurableSpace Hq] [BorelSpace Hq]
    [PseudoEMetricSpace Z]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (eE : Eᗮ ≃ᵐ Eᗮ) (eF : Fᗮ ≃ᵐ Fᗮ)
    (μ : Measure Hp) (ν : Measure Hq) (γEF : Measure (E × F)) (p : ℝ≥0∞)
    (ωX : Hp × Hp → Z) (ωY : Hq × Hq → Z)
    (hωX : ∀ x x' : Hp, ωX (liftBotMap E eE x, liftBotMap E eE x') = ωX (x, x'))
    (hωY : ∀ y y' : Hq, ωY (liftBotMap F eF y, liftBotMap F eF y') = ωY (y, y')) :
    diffSubspaceGWInf E F (μ.map (liftBotMap E eE)) (ν.map (liftBotMap F eF)) γEF p ωX ωY =
      diffSubspaceGWInf E F μ ν γEF p ωX ωY := by
  let fE : Hp ≃ᵐ Hp := liftBotMeasurableEquiv E eE
  let fF : Hq ≃ᵐ Hq := liftBotMeasurableEquiv F eF
  have hfE : (fE : Hp → Hp) = liftBotMap E eE := rfl
  have hfF : (fF : Hq → Hq) = liftBotMap F eF := rfl
  have he : MeasurableEmbedding
      (Prod.map (Prod.map (liftBotMap E eE) (liftBotMap F eF))
        (Prod.map (liftBotMap E eE) (liftBotMap F eF))) :=
    (fE.prodCongr fF).measurableEmbedding.prodMap (fE.prodCongr fF).measurableEmbedding
  have hdist : ∀ γ : Measure (Hp × Hq),
      gromovWassersteinDistortion p ωX ωY
          (γ.map (Prod.map (liftBotMap E eE) (liftBotMap F eF))) =
        gromovWassersteinDistortion p ωX ωY γ := by
    intro γ
    by_cases hsf : SFinite γ
    · rw [gromovWassersteinDistortion_def, gromovWassersteinDistortion_def, ← hfE, ← hfF,
        Measure.map_prod_map γ γ (fE.measurable.prodMap fF.measurable)
          (fE.measurable.prodMap fF.measurable)]
      rw [hfE, hfF, he.eLpNorm_map_measure]
      refine eLpNorm_congr_ae (.of_forall fun q ↦ ?_)
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hωX, hωY]
    · have hsf' : ¬ SFinite (γ.map (Prod.map (liftBotMap E eE) (liftBotMap F eF))) := by
        intro hmap
        apply hsf
        have hid : γ = (γ.map (Prod.map fE fF)).map (Prod.map fE.symm fF.symm) :=
          (MeasurableEquiv.map_map_symm (ν := γ) (fE.symm.prodCongr fF.symm)).symm
        rw [hid, hfE, hfF]
        infer_instance
      rw [gromovWassersteinDistortion_def, gromovWassersteinDistortion_def,
        Measure.prod_eq_zero_of_not_sfinite hsf', Measure.prod_eq_zero_of_not_sfinite hsf]
  rw [diffSubspaceGWInf_def, diffSubspaceGWInf_def,
    subspaceProjCouplings_map_liftBot E F eE eF μ ν γEF]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ hγ ↦ ?_
    exact (iInf₂_le (γ.map (Prod.map (liftBotMap E eE) (liftBotMap F eF)))
      ⟨γ, hγ, rfl⟩).trans_eq (hdist γ)
  · refine le_iInf₂ fun γ' ⟨γ, hγ, hmap⟩ ↦ ?_
    rw [← hmap, hdist γ]
    exact iInf₂_le γ hγ

/-- **Proposition 2 (Distance-GW subspace invariance)**: for the squared Euclidean distance
kernel, `diffSubspaceGWInf` is invariant under arbitrary isometric equivalences on `Eᗮ` and
`Fᗮ` (in particular, translations and orthogonal linear isometries). -/
theorem prop2_distanceGW_subspace_invariant {d₁ d₂ : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d₁)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d₂)))
    (eE : Eᗮ ≃ᵢ Eᗮ) (eF : Fᗮ ≃ᵢ Fᗮ)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    (γEF : Measure (E × F)) (p : ℝ≥0∞) :
    diffSubspaceGWInf E F (μ.map (liftBotMap E eE)) (ν.map (liftBotMap F eF))
        γEF p (distSqKernel d₁) (distSqKernel d₂) =
      diffSubspaceGWInf E F μ ν γEF p (distSqKernel d₁) (distSqKernel d₂) := by
  have heE : ⇑(eE.toHomeomorph.toMeasurableEquiv) = ⇑eE := rfl
  have heF : ⇑(eF.toHomeomorph.toMeasurableEquiv) = ⇑eF := rfl
  rw [← heE, ← heF]
  refine diffSubspaceGWInf_map_liftBot_eq E F
    eE.toHomeomorph.toMeasurableEquiv eF.toHomeomorph.toMeasurableEquiv μ ν γEF p
    (distSqKernel d₁) (distSqKernel d₂) ?_ ?_
  · intro x x'
    have h := (liftBotIsometryEquiv E eE).dist_eq x x'
    rw [heE]
    simpa only [distSqKernel_apply, dist_eq_norm, coe_liftBotIsometryEquiv] using
      congrArg (fun t : ℝ ↦ t ^ 2) h
  · intro y y'
    have h := (liftBotIsometryEquiv F eF).dist_eq y y'
    rw [heF]
    simpa only [distSqKernel_apply, dist_eq_norm, coe_liftBotIsometryEquiv] using
      congrArg (fun t : ℝ ↦ t ^ 2) h

/-- **Proposition 2 (Translation invariance on `Eᗮ`, `Fᗮ`)**: `diffSubspaceGWInf` with squared
Euclidean distance kernel is invariant under translations along `Eᗮ` and `Fᗮ`. -/
theorem prop2_distanceGW_subspace_translation_invariant {d₁ d₂ : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d₁)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d₂)))
    (vE : Eᗮ) (vF : Fᗮ)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    (γEF : Measure (E × F)) (p : ℝ≥0∞) :
    diffSubspaceGWInf E F (μ.map (liftBotMap E (· + vE))) (ν.map (liftBotMap F (· + vF)))
        γEF p (distSqKernel d₁) (distSqKernel d₂) =
      diffSubspaceGWInf E F μ ν γEF p (distSqKernel d₁) (distSqKernel d₂) := by
  have hE : ⇑(IsometryEquiv.addRight vE) = (· + vE) := rfl
  have hF : ⇑(IsometryEquiv.addRight vF) = (· + vF) := rfl
  rw [← hE, ← hF]
  exact prop2_distanceGW_subspace_invariant E F (IsometryEquiv.addRight vE)
    (IsometryEquiv.addRight vF) μ ν γEF p

/-- **Proposition 2 (Linear isometry invariance for distance-GW)**: `diffSubspaceGWInf` with
squared Euclidean distance kernel is invariant under linear isometries on `Eᗮ` and `Fᗮ`. -/
theorem prop2_distanceGW_subspace_linearIsometry_invariant {d₁ d₂ : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d₁)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d₂)))
    (eE : Eᗮ ≃ₗᵢ[ℝ] Eᗮ) (eF : Fᗮ ≃ₗᵢ[ℝ] Fᗮ)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    (γEF : Measure (E × F)) (p : ℝ≥0∞) :
    diffSubspaceGWInf E F (μ.map (liftBotMap E eE)) (ν.map (liftBotMap F eF))
        γEF p (distSqKernel d₁) (distSqKernel d₂) =
      diffSubspaceGWInf E F μ ν γEF p (distSqKernel d₁) (distSqKernel d₂) :=
  prop2_distanceGW_subspace_invariant E F eE.toIsometryEquiv eF.toIsometryEquiv μ ν γEF p

/-- **Proposition 2 (Inner-product GW subspace invariance)**: for the Euclidean inner-product
kernel, `diffSubspaceGWInf` is invariant under arbitrary linear isometric equivalences on `Eᗮ`
and `Fᗮ`. -/
theorem prop2_innerGW_subspace_invariant {d₁ d₂ : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d₁)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d₂)))
    (eE : Eᗮ ≃ₗᵢ[ℝ] Eᗮ) (eF : Fᗮ ≃ₗᵢ[ℝ] Fᗮ)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    (γEF : Measure (E × F)) (p : ℝ≥0∞) :
    diffSubspaceGWInf E F (μ.map (liftBotMap E eE)) (ν.map (liftBotMap F eF))
        γEF p (innerKernel d₁) (innerKernel d₂) =
      diffSubspaceGWInf E F μ ν γEF p (innerKernel d₁) (innerKernel d₂) := by
  have heE : ⇑(eE.toHomeomorph.toMeasurableEquiv) = ⇑eE := rfl
  have heF : ⇑(eF.toHomeomorph.toMeasurableEquiv) = ⇑eF := rfl
  rw [← heE, ← heF]
  refine diffSubspaceGWInf_map_liftBot_eq E F
    eE.toHomeomorph.toMeasurableEquiv eF.toHomeomorph.toMeasurableEquiv μ ν γEF p
    (innerKernel d₁) (innerKernel d₂) ?_ ?_
  · intro x x'
    rw [heE]
    simpa only [innerKernel_apply, coe_liftBotLinearIsometryEquiv] using
      (liftBotLinearIsometryEquiv E eE).inner_map_map x x'
  · intro y y'
    rw [heF]
    simpa only [innerKernel_apply, coe_liftBotLinearIsometryEquiv] using
      (liftBotLinearIsometryEquiv F eF).inner_map_map y y'

end Proposition2

end Papers.arxiv_2110_10932
