module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Papers.arxiv_2112_00349.MetricApproximation
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Associate Spaces and Rearrangement Invariance

This module develops the Köthe dual (associate space) construction and rearrangement-invariance
theory for Section 5 ("metric approximation property") of Maciej Ciesielski and Grzegorz Lewicki,
*Admissibility of Fréchet spaces* (`arXiv:2112.00349v1`), under standard Lean axioms:

* the extended associate gauge `associateENorm`, the abstract associate-space predicate
  `IsAssociateSpace`, and the canonical isometric integral embedding `associateToDual` into
  `StrongDual ℝ E`;
* the canonical complete associate Banach function space `AssociateSpace α E`;
* equimeasurability invariance of `associateENorm` (`associateENorm_eq_of_areEquimeasurable`) and
  symmetry (`IsSymmetricSpace α E'`) of every associate space $E'$ of a symmetric Banach function
  space $E$ on $I = [0, \alpha)$ (`isSymmetricSpace_of_isAssociateSpace`).

Order-continuous duality ($E' \simeq E^*$ iff $E$ is order continuous) and transfer of the metric
approximation property to $E^*$ are proved in `Papers/arxiv-2112.00349/AssociateDuality.lean`.

## Main declarations

* `associateENorm`, `IsAssociateSpace`, `integrable_mul_of_associateENorm_lt_top`,
  `associateToDual`: Köthe dual gauge, associate-space predicate, and isometric embedding into
  `StrongDual ℝ E`.
* `AssociateSpace`, `instBanachFunctionSpaceAssociateSpace`, `isAssociateSpace_associateSpace`:
  canonical complete associate Banach function space of a symmetric space on $I = [0, \alpha)$.
* `associateENorm_eq_of_areEquimeasurable`, `isSymmetricSpace_of_isAssociateSpace`,
  `instIsSymmetricSpaceAssociateSpace`: equimeasurability invariance of the associate gauge and
  symmetry of associate spaces.

## Source correspondence

* Section 5 definitions (line 929): `associateENorm`, `IsAssociateSpace`, `AssociateSpace`,
  `associateToDual`.
* Section 5, Corollary 5.2 (`\label{coro:approx:1}`, lines 972–978, associate-space symmetry):
  `associateENorm_eq_of_areEquimeasurable`, `isSymmetricSpace_of_isAssociateSpace`,
  `instIsSymmetricSpaceAssociateSpace`.

## Formalization notes

None in this module (see `Papers/arxiv-2112.00349/AssociateDuality.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter Function MeasureTheory Set NormedSpace
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

/-! ### Associate gauge and isometric integral embedding into $E^*$ -/

/-- Extended Köthe dual norm $\sup_{\|x\|_E \le 1} \int_I |x(t) g(t)|\,d\mu \in [0, \infty]$ of a
measurable function class $g \in L^0(I)$ with respect to a Banach function space $E$. -/
noncomputable def associateENorm (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    (g : α.Elem →ₘ[α.measure] ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (_ : ‖x‖ ≤ 1),
    ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure

theorem associateENorm_def (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    (g : α.Elem →ₘ[α.measure] ℝ) :
    associateENorm α E g = ⨆ (x : E) (_ : ‖x‖ ≤ 1),
      ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure := by rfl

/-- A Banach function space $E'$ on $I$ is an associate space (Köthe dual) of $E$ if its elements
are precisely those $g \in L^0(I)$ of finite associate gauge and its norm equals that gauge. -/
def IsAssociateSpace (α : IntervalEndpoint) (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [BanachFunctionSpace α E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] [BanachFunctionSpace α E'] : Prop :=
  (∀ g : α.Elem →ₘ[α.measure] ℝ,
      (∃ y : E', BanachFunctionSpace.toL0 y = g) ↔ associateENorm α E g < ⊤) ∧
    ∀ y : E', ENNReal.ofReal ‖y‖ = associateENorm α E (BanachFunctionSpace.toL0 y)

theorem isAssociateSpace_def (α : IntervalEndpoint) (E E' : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E'] :
    IsAssociateSpace α E E' ↔
      (∀ g : α.Elem →ₘ[α.measure] ℝ,
          (∃ y : E', BanachFunctionSpace.toL0 y = g) ↔ associateENorm α E g < ⊤) ∧
        ∀ y : E', ENNReal.ofReal ‖y‖ = associateENorm α E (BanachFunctionSpace.toL0 y) := Iff.rfl

section AssociateGaugeProps

variable {α : IntervalEndpoint} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [BanachFunctionSpace α E']

@[simp, grind =]
theorem associateENorm_zero : associateENorm α E 0 = 0 := by
  rw [associateENorm_def]
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) zero_le
  have hae : (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t *
      (0 : α.Elem →ₘ[α.measure] ℝ) t|) =ᵐ[α.measure] fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht
    simp [ht]
  rw [lintegral_congr_ae hae]
  simp

theorem associateENorm_mono_ae {g₁ g₂ : α.Elem →ₘ[α.measure] ℝ}
    (hdom : ∀ᵐ t ∂α.measure, |g₁ t| ≤ |g₂ t|) :
    associateENorm α E g₁ ≤ associateENorm α E g₂ := by
  rw [associateENorm_def]
  refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx (lintegral_mono_ae ?_)
  filter_upwards [hdom] with t ht
  rw [abs_mul, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

@[simp, grind =]
theorem associateENorm_eq_zero_iff {g : α.Elem →ₘ[α.measure] ℝ} :
    associateENorm α E g = 0 ↔ g = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ hg ▸ associateENorm_zero⟩
  obtain ⟨u, hu_pos⟩ := BanachFunctionSpace.exists_strictly_pos (α := α) (E := E)
  have hu_ne : u ≠ 0 := by
    intro huz
    subst huz
    have hfalse : ∀ᵐ _ : α.Elem ∂α.measure, False := by
      filter_upwards [hu_pos,
        AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht h0t
      rw [map_zero, h0t, Pi.zero_apply] at ht
      exact lt_irrefl 0 ht
    exact α.measure_univ_ne_zero (by simpa using ae_iff.mp hfalse)
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let x : E := ‖u‖⁻¹ • u
  have hx_le : ‖x‖ ≤ 1 := by simp [x, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hlint0 : ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure = 0 :=
    le_antisymm ((le_iSup₂_of_le x hx_le le_rfl).trans_eq h0) zero_le
  have hmeas : Measurable (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((BanachFunctionSpace.toL0 x).measurable.mul g.measurable))
  have hae_zero := (lintegral_eq_zero_iff hmeas).mp hlint0
  have hx_smul : ⇑(BanachFunctionSpace.toL0 (α := α) x) =ᵐ[α.measure]
      ‖u‖⁻¹ • ⇑(BanachFunctionSpace.toL0 u) := by
    dsimp [x]; rw [map_smul]; exact AEEqFun.coeFn_smul _ _
  apply AEEqFun.ext
  filter_upwards [hae_zero, hx_smul, hu_pos,
    AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht hxs hup h0t
  rw [h0t, Pi.zero_apply]
  have hle0 : |BanachFunctionSpace.toL0 x t * g t| ≤ 0 := ENNReal.ofReal_eq_zero.mp ht
  have hmul0 : BanachFunctionSpace.toL0 x t * g t = 0 :=
    abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  have hx_pos : 0 < BanachFunctionSpace.toL0 x t := by
    rw [hxs, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hnorm_pos) hup
  exact (mul_eq_zero.mp hmul0).resolve_left hx_pos.ne'

theorem associateENorm_add_le (g₁ g₂ : α.Elem →ₘ[α.measure] ℝ) :
    associateENorm α E (g₁ + g₂) ≤ associateENorm α E g₁ + associateENorm α E g₂ := by
  rw [associateENorm_def]
  refine iSup₂_le fun x hx ↦ ?_
  have hmeas (h : α.Elem →ₘ[α.measure] ℝ) :
      Measurable (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * h t|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((BanachFunctionSpace.toL0 x).measurable.mul h.measurable))
  have hle_ae : ∀ᵐ t ∂α.measure,
      ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g₁ + g₂) t| ≤
        ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₁ t| +
          ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₂ t| := by
    filter_upwards [AEEqFun.coeFn_add g₁ g₂] with t ht
    rw [ht, Pi.add_apply, mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g₁ + g₂) t| ∂α.measure
      ≤ ∫⁻ t, (ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₁ t| +
          ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₂ t|) ∂α.measure :=
        lintegral_mono_ae hle_ae
    _ = (∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₁ t| ∂α.measure) +
          ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g₂ t| ∂α.measure :=
        lintegral_add_left (hmeas g₁) _
    _ ≤ associateENorm α E g₁ + associateENorm α E g₂ :=
        add_le_add (le_iSup₂_of_le x hx le_rfl) (le_iSup₂_of_le x hx le_rfl)

theorem associateENorm_smul (c : ℝ) (g : α.Elem →ₘ[α.measure] ℝ) :
    associateENorm α E (c • g) = ENNReal.ofReal |c| * associateENorm α E g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [associateENorm_def, associateENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    have hmeas : Measurable (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((BanachFunctionSpace.toL0 x).measurable.mul g.measurable))
    rw [← lintegral_const_mul _ hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_smul c g] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul]
    congr 2
    ring

/-- Every $g \in L^0(I)$ of finite associate gauge is integrable against every $x \in E$, with
$L^1$ pairing bounded by $(\mathrm{associateENorm}\;g).\mathrm{toReal} \cdot \|x\|_E$. -/
theorem integrable_mul_of_associateENorm_lt_top {g : α.Elem →ₘ[α.measure] ℝ}
    (hg : associateENorm α E g < ⊤) (x : E) :
    Integrable (fun t ↦ BanachFunctionSpace.toL0 x t * g t) α.measure ∧
      (∫ t, |BanachFunctionSpace.toL0 x t * g t| ∂α.measure) ≤
        (associateENorm α E g).toReal * ‖x‖ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ BanachFunctionSpace.toL0 x t * g t) α.measure :=
    (BanachFunctionSpace.toL0 x).aestronglyMeasurable.mul g.aestronglyMeasurable
  rcases eq_or_ne ‖x‖ 0 with hx0 | hxpos
  · have hx_zero : x = 0 := norm_eq_zero.mp hx0
    subst hx_zero
    have hae0 : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (0 : E) t * g t) =ᵐ[α.measure]
        fun _ ↦ (0 : ℝ) := by
      rw [map_zero]
      filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht
      exact show (0 : α.Elem →ₘ[α.measure] ℝ) t * g t = 0 by rw [ht, Pi.zero_apply, zero_mul]
    refine ⟨(integrable_zero _ _ _).congr hae0.symm, ?_⟩
    rw [norm_zero, mul_zero, integral_congr_ae (hae0.mono fun t ht ↦ by
      dsimp only at ht
      rw [ht, abs_zero]), integral_zero]
  · have hnpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hxpos)
    let u : E := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxpos]
    have hlu : ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 u t * g t| ∂α.measure ≤
        associateENorm α E g := le_iSup₂_of_le u hu_norm le_rfl
    have hae_u : (fun t ↦ BanachFunctionSpace.toL0 u t * g t) =ᵐ[α.measure]
        fun t ↦ ‖x‖⁻¹ * (BanachFunctionSpace.toL0 x t * g t) := by
      have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) u) =ᵐ[α.measure]
          ‖x‖⁻¹ • ⇑(BanachFunctionSpace.toL0 x) := by
        dsimp [u]; rw [map_smul]; exact AEEqFun.coeFn_smul _ _
      filter_upwards [hsm] with t ht; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hlint_eq : ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 u t * g t| ∂α.measure =
        ENNReal.ofReal ‖x‖⁻¹ *
          ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure := by
      have hfm : AEMeasurable (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|)
          α.measure :=
        (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp ((BanachFunctionSpace.toL0 x).measurable.mul
            g.measurable))).aemeasurable
      calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 u t * g t| ∂α.measure
          = ∫⁻ t, ENNReal.ofReal ‖x‖⁻¹ *
              ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure :=
            lintegral_congr_ae (hae_u.mono fun t ht ↦ by
              dsimp only at ht ⊢
              rw [ht, abs_mul, abs_of_pos (inv_pos.mpr hnpos),
                ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le)])
        _ = ENNReal.ofReal ‖x‖⁻¹ *
              ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure :=
            lintegral_const_mul'' _ hfm
    have hfin : ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure < ⊤ := by
      have hinv0 : ENNReal.ofReal ‖x‖⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hnpos)).ne'
      have hmul_lt : ENNReal.ofReal ‖x‖⁻¹ *
          ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure < ⊤ :=
        hlint_eq ▸ hlu.trans_lt hg
      by_contra htop; rw [not_lt, top_le_iff] at htop
      exact hmul_lt.ne (htop ▸ ENNReal.mul_top hinv0)
    have hint : Integrable (fun t ↦ BanachFunctionSpace.toL0 x t * g t) α.measure :=
      ⟨hmeas, by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin⟩
    refine ⟨hint, ?_⟩
    have htoReal : (∫ t, |BanachFunctionSpace.toL0 x t * g t| ∂α.measure) =
        (∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hmeas.norm
    rw [htoReal]
    have hinv_le : ENNReal.ofReal ‖x‖⁻¹ *
        ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure ≤
          associateENorm α E g := hlint_eq ▸ hlu
    have hmul_le := ENNReal.toReal_mono hg.ne hinv_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hnpos.le)] at hmul_le
    exact (inv_mul_le_iff₀' hnpos).mp hmul_le

/-- Continuous linear functional $x \mapsto \int_I x(t) y(t)\,d\mu$ induced by $y \in E'$. -/
noncomputable def associateToCLM (hAssoc : IsAssociateSpace α E E') (y : E') :
    StrongDual ℝ E :=
  have hlt : associateENorm α E (BanachFunctionSpace.toL0 y) < ⊤ := (hAssoc.1 _).mp ⟨y, rfl⟩
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t, BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t ∂α.measure
      map_add' := fun x₁ x₂ ↦ by
        have hadd : ⇑(BanachFunctionSpace.toL0 (α := α) (x₁ + x₂)) =ᵐ[α.measure]
            ⇑(BanachFunctionSpace.toL0 x₁) + ⇑(BanachFunctionSpace.toL0 x₂) := by
          rw [map_add]; exact AEEqFun.coeFn_add _ _
        have hae : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (x₁ + x₂) t *
            BanachFunctionSpace.toL0 y t) =ᵐ[α.measure]
            fun t ↦ BanachFunctionSpace.toL0 x₁ t * BanachFunctionSpace.toL0 y t +
              BanachFunctionSpace.toL0 x₂ t * BanachFunctionSpace.toL0 y t :=
          hadd.mono fun t ht ↦ by simp only [ht, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add
          (integrable_mul_of_associateENorm_lt_top hlt x₁).1
          (integrable_mul_of_associateENorm_lt_top hlt x₂).1]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) (c • x)) =ᵐ[α.measure]
            c • ⇑(BanachFunctionSpace.toL0 x) := by
          rw [map_smul]; exact AEEqFun.coeFn_smul _ _
        exact integral_congr_ae (hsm.mono fun t ht ↦ by
          simp only [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]) }
    ‖y‖ fun x ↦ by
      rw [Real.norm_eq_abs]
      have hbd := (integrable_mul_of_associateENorm_lt_top hlt x).2
      have hy_eq : (associateENorm α E (BanachFunctionSpace.toL0 y)).toReal = ‖y‖ := by
        rw [← hAssoc.2 y, ENNReal.toReal_ofReal (norm_nonneg y)]
      exact (abs_integral_le_integral_abs).trans (hy_eq ▸ hbd)

theorem associateToCLM_apply (hAssoc : IsAssociateSpace α E E') (y : E') (x : E) :
    associateToCLM hAssoc y x =
      ∫ t, BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t ∂α.measure := rfl

theorem norm_associateToCLM_le (hAssoc : IsAssociateSpace α E E') (y : E') :
    ‖associateToCLM hAssoc y‖ ≤ ‖y‖ := by
  dsimp [associateToCLM]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-- Canonical isometric embedding of any associate space $E'$ of $E$ into the continuous dual
$E^*$ via the integral pairing $(y, x) \mapsto \int_I x(t) y(t)\,d\mu$. -/
noncomputable def associateToDual (hAssoc : IsAssociateSpace α E E') : E' →ₗᵢ[ℝ] StrongDual ℝ E :=
  have hlt (y : E') : associateENorm α E (BanachFunctionSpace.toL0 y) < ⊤ :=
    (hAssoc.1 _).mp ⟨y, rfl⟩
  { toFun := associateToCLM hAssoc
    map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [FunLike.coe_add, Pi.add_apply]
      simp only [associateToCLM_apply]
      have hadd : ⇑(BanachFunctionSpace.toL0 (α := α) (y₁ + y₂)) =ᵐ[α.measure]
          ⇑(BanachFunctionSpace.toL0 y₁) + ⇑(BanachFunctionSpace.toL0 y₂) := by
        rw [map_add]; exact AEEqFun.coeFn_add _ _
      rw [integral_congr_ae (hadd.mono fun t ht ↦ by
          change BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 (y₁ + y₂) t =
            BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y₁ t +
              BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y₂ t
          rw [ht, Pi.add_apply, mul_add]),
        integral_add (integrable_mul_of_associateENorm_lt_top (hlt y₁) x).1
          (integrable_mul_of_associateENorm_lt_top (hlt y₂) x).1]
    map_smul' := fun c y ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp only [associateToCLM_apply]
      have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) (c • y)) =ᵐ[α.measure]
          c • ⇑(BanachFunctionSpace.toL0 y) := by
        rw [map_smul]; exact AEEqFun.coeFn_smul _ _
      rw [← integral_const_mul]
      exact integral_congr_ae (hsm.mono fun t ht ↦ by
        change BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 (c • y) t =
          c * (BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t)
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring)
    norm_map' := fun y ↦ by
      apply le_antisymm (norm_associateToCLM_le hAssoc y)
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg (associateToCLM hAssoc y)), hAssoc.2 y]
      refine iSup₂_le fun x hx ↦ ?_
      let sgn (t : α.Elem) : ℝ := if 0 ≤ BanachFunctionSpace.toL0 y t then 1 else -1
      have hsgn_m : Measurable sgn :=
        Measurable.ite ((BanachFunctionSpace.toL0 y).measurable measurableSet_Ici)
          measurable_const measurable_const
      let gfn (t : α.Elem) : ℝ := sgn t * |BanachFunctionSpace.toL0 x t|
      have hgfn_m : AEStronglyMeasurable gfn α.measure :=
        hsgn_m.aestronglyMeasurable.mul (BanachFunctionSpace.toL0 x).aestronglyMeasurable.norm
      obtain ⟨x', hx', hx'norm⟩ := BanachFunctionSpace.ideal (AEEqFun.mk gfn hgfn_m) x (by
        filter_upwards [AEEqFun.coeFn_mk gfn hgfn_m] with t ht
        rw [ht]; dsimp [gfn]; rw [abs_mul, abs_abs]
        by_cases h0 : 0 ≤ BanachFunctionSpace.toL0 y t <;> simp [sgn, h0])
      have hae_abs : (fun t ↦ |BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t|)
          =ᵐ[α.measure] fun t ↦ BanachFunctionSpace.toL0 x' t * BanachFunctionSpace.toL0 y t := by
        rw [hx']
        filter_upwards [AEEqFun.coeFn_mk gfn hgfn_m] with t ht
        rw [ht]; dsimp [gfn]; rw [abs_mul]
        by_cases h0 : 0 ≤ BanachFunctionSpace.toL0 y t
        · simp [sgn, h0, abs_of_nonneg h0]
        · have hneg : BanachFunctionSpace.toL0 y t < 0 := not_le.mp h0
          simp [sgn, h0, abs_of_neg hneg]
      have hint_x :
          Integrable (fun t ↦ |BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t|)
            α.measure := (integrable_mul_of_associateENorm_lt_top (hlt y) x).1.abs
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_congr_ae hae_abs]
      calc (∫ t, BanachFunctionSpace.toL0 x' t * BanachFunctionSpace.toL0 y t ∂α.measure)
          ≤ |associateToCLM hAssoc y x'| := le_abs_self _
        _ ≤ ‖associateToCLM hAssoc y‖ * ‖x'‖ := (associateToCLM hAssoc y).le_opNorm x'
        _ ≤ ‖associateToCLM hAssoc y‖ * 1 := by gcongr; exact hx'norm.trans hx
        _ = ‖associateToCLM hAssoc y‖ := mul_one _ }

@[simp, grind =]
theorem associateToDual_apply (hAssoc : IsAssociateSpace α E E') (y : E') (x : E) :
    associateToDual hAssoc y x =
      ∫ t, BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t ∂α.measure := by rfl

end AssociateGaugeProps

/-! ### Canonical complete associate space `AssociateSpace α E` -/

/-- Canonical associate space (Köthe dual) $E'$ of a Banach function space $E$ on $I = [0, \alpha)$,
consisting of equivalence classes $g \in L^0(I)$ with finite associate gauge. -/
structure AssociateSpace (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] where
  /-- Underlying measurable function class in $L^0(I)$. -/
  val : α.Elem →ₘ[α.measure] ℝ
  /-- Finiteness of the associate gauge. -/
  lt_top : associateENorm α E val < ⊤

section AssociateSpaceInstances

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E]

@[ext]
theorem AssociateSpace.ext {y₁ y₂ : AssociateSpace α E} (h : y₁.val = y₂.val) : y₁ = y₂ := by
  cases y₁; cases y₂; congr

noncomputable instance : Zero (AssociateSpace α E) :=
  ⟨⟨0, by simp⟩⟩

noncomputable instance : Add (AssociateSpace α E) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.val + y₂.val,
    (associateENorm_add_le y₁.val y₂.val).trans_lt (ENNReal.add_lt_top.mpr ⟨y₁.lt_top, y₂.lt_top⟩)⟩⟩

noncomputable instance : Neg (AssociateSpace α E) :=
  ⟨fun y ↦ ⟨-y.val, by
    rw [show -y.val = (-1 : ℝ) • y.val from (neg_one_smul ℝ y.val).symm, associateENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.lt_top⟩⟩

noncomputable instance : Sub (AssociateSpace α E) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.val - y₂.val, by
    rw [sub_eq_add_neg]
    refine (associateENorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨y₁.lt_top, ?_⟩)
    rw [show -y₂.val = (-1 : ℝ) • y₂.val from (neg_one_smul ℝ y₂.val).symm, associateENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top y₂.lt_top⟩⟩

noncomputable instance : SMul ℕ (AssociateSpace α E) :=
  ⟨fun n y ↦ ⟨n • y.val, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, associateENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.lt_top⟩⟩

noncomputable instance : SMul ℤ (AssociateSpace α E) :=
  ⟨fun n y ↦ ⟨n • y.val, by
    rw [← Int.cast_smul_eq_zsmul ℝ, associateENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.lt_top⟩⟩

noncomputable instance : SMul ℝ (AssociateSpace α E) :=
  ⟨fun c y ↦ ⟨c • y.val, by
    rw [associateENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.lt_top⟩⟩

@[simp, grind =] theorem AssociateSpace.val_zero : (0 : AssociateSpace α E).val = 0 := rfl
@[simp, grind =] theorem AssociateSpace.val_add (y₁ y₂ : AssociateSpace α E) :
    (y₁ + y₂).val = y₁.val + y₂.val := rfl
@[simp, grind =] theorem AssociateSpace.val_neg (y : AssociateSpace α E) :
    (-y).val = -y.val := rfl
@[simp, grind =] theorem AssociateSpace.val_sub (y₁ y₂ : AssociateSpace α E) :
    (y₁ - y₂).val = y₁.val - y₂.val := rfl
@[simp, grind =] theorem AssociateSpace.val_nsmul (n : ℕ) (y : AssociateSpace α E) :
    (n • y).val = n • y.val := rfl
@[simp, grind =] theorem AssociateSpace.val_zsmul (n : ℤ) (y : AssociateSpace α E) :
    (n • y).val = n • y.val := rfl
@[simp, grind =] theorem AssociateSpace.val_smul (c : ℝ) (y : AssociateSpace α E) :
    (c • y).val = c • y.val := rfl

noncomputable instance : AddCommGroup (AssociateSpace α E) where
  add_assoc a b c := AssociateSpace.ext (add_assoc a.val b.val c.val)
  zero_add a := AssociateSpace.ext (zero_add a.val)
  add_zero a := AssociateSpace.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := AssociateSpace.ext (zero_nsmul a.val)
  nsmul_succ n a := AssociateSpace.ext (succ_nsmul a.val n)
  zsmul n a := n • a
  zsmul_zero' a := AssociateSpace.ext (zero_zsmul a.val)
  zsmul_succ' n a := AssociateSpace.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := AssociateSpace.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := AssociateSpace.ext (neg_add_cancel a.val)
  add_comm a b := AssociateSpace.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := AssociateSpace.ext (sub_eq_add_neg a.val b.val)

noncomputable instance : Module ℝ (AssociateSpace α E) where
  one_smul a := AssociateSpace.ext (one_smul ℝ a.val)
  mul_smul r s a := AssociateSpace.ext (mul_smul r s a.val)
  smul_zero r := AssociateSpace.ext (smul_zero r)
  smul_add r a b := AssociateSpace.ext (smul_add r a.val b.val)
  add_smul r s a := AssociateSpace.ext (add_smul r s a.val)
  zero_smul a := AssociateSpace.ext (zero_smul ℝ a.val)

noncomputable instance : Norm (AssociateSpace α E) :=
  ⟨fun y ↦ (associateENorm α E y.val).toReal⟩

theorem AssociateSpace.norm_def (y : AssociateSpace α E) :
    ‖y‖ = (associateENorm α E y.val).toReal := rfl

theorem associateSpace_normedCore : NormedSpace.Core ℝ (AssociateSpace α E) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c y := by
    rw [Real.norm_eq_abs, AssociateSpace.norm_def, AssociateSpace.norm_def,
      AssociateSpace.val_smul, associateENorm_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg c)]
  norm_triangle y₁ y₂ := by
    rw [AssociateSpace.norm_def, AssociateSpace.norm_def, AssociateSpace.norm_def,
      AssociateSpace.val_add, ← ENNReal.toReal_add y₁.lt_top.ne y₂.lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨y₁.lt_top.ne, y₂.lt_top.ne⟩)
      (associateENorm_add_le y₁.val y₂.val)
  norm_eq_zero_iff y := by
    rw [AssociateSpace.norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left y.lt_top.ne,
      associateENorm_eq_zero_iff]
    exact ⟨fun h ↦ AssociateSpace.ext h, fun h ↦ h ▸ rfl⟩

noncomputable instance : NormedAddCommGroup (AssociateSpace α E) :=
  NormedAddCommGroup.ofCore associateSpace_normedCore

noncomputable instance : NormedSpace ℝ (AssociateSpace α E) :=
  NormedSpace.ofCore associateSpace_normedCore

noncomputable instance : CompleteSpace (AssociateSpace α E) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun u hu ↦ ?_
  let d (n : ℕ) : AssociateSpace α E := u (n + 1) - u n
  have hd_norm (n : ℕ) : ‖d n‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hlt := hu n n (n + 1) le_rfl (Nat.le_succ n)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  have hd_enorm (n : ℕ) : associateENorm α E (d n).val ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← ENNReal.ofReal_toReal (d n).lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (hd_norm n)
  obtain ⟨v₀, hv₀_pos⟩ := BanachFunctionSpace.exists_strictly_pos (α := α) (E := E)
  have hv₀_ne : v₀ ≠ 0 := by
    intro hz; subst hz
    have hf : ∀ᵐ _ : α.Elem ∂α.measure, False := by
      filter_upwards [hv₀_pos,
        AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht h0
      rw [map_zero, h0, Pi.zero_apply] at ht; exact lt_irrefl 0 ht
    exact α.measure_univ_ne_zero (by simpa using ae_iff.mp hf)
  let v : E := ‖v₀‖⁻¹ • v₀
  have hv_le1 : ‖v‖ ≤ 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hv_pos : ∀ᵐ t ∂α.measure, 0 < BanachFunctionSpace.toL0 v t := by
    have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) v) =ᵐ[α.measure]
        ‖v₀‖⁻¹ • ⇑(BanachFunctionSpace.toL0 v₀) := by
      dsimp [v]; rw [map_smul]; exact AEEqFun.coeFn_smul _ _
    filter_upwards [hsm, hv₀_pos] with t hst hpt
    rw [hst, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)) hpt
  have htsum_lt : ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 v t| *
      (∑' n : ℕ, ENNReal.ofReal |(d n).val t|) ∂α.measure < ⊤ := by
    have hmeas_n (n : ℕ) : AEMeasurable
        (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 v t * (d n).val t|) α.measure :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((BanachFunctionSpace.toL0 v).measurable.mul (d n).val.measurable))).aemeasurable
    have hcongr : (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 v t| *
        ∑' n : ℕ, ENNReal.ofReal |(d n).val t|) =
        fun t ↦ ∑' n : ℕ, ENNReal.ofReal |BanachFunctionSpace.toL0 v t * (d n).val t| := by
      ext t
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_mul]
    rw [hcongr, lintegral_tsum hmeas_n]
    calc (∑' n : ℕ, ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 v t * (d n).val t| ∂α.measure)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          tsum_le_tsum fun n ↦ (le_iSup₂_of_le (f := fun (x : E) (_ : ‖x‖ ≤ 1) ↦
            ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (d n).val t| ∂α.measure)
            v hv_le1 le_rfl).trans (hd_enorm n)
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hmeas_tsum : Measurable (fun t ↦ ∑' n : ℕ, ENNReal.ofReal |(d n).val t|) :=
    measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (d n).val.measurable))
      (tendsto_pi_nhds.mpr fun _ ↦ ENNReal.tendsto_nat_tsum _)
  have hmeas_prod : AEMeasurable (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 v t| *
      ∑' n : ℕ, ENNReal.ofReal |(d n).val t|) α.measure :=
    ((ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 v).measurable)).mul
      hmeas_tsum).aemeasurable
  have hae_fin := ae_lt_top' hmeas_prod htsum_lt.ne
  have hu_step (n : ℕ) : ∀ᵐ t ∂α.measure, (u n).val t =
      (u 0).val t + ∑ k ∈ Finset.range n, (d k).val t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : ⇑((d n).val) =ᵐ[α.measure] ⇑((u (n + 1)).val) - ⇑((u n).val) :=
        AEEqFun.coeFn_sub (u (n + 1)).val (u n).val
      filter_upwards [ih, hsub] with t iht hst
      rw [Finset.sum_range_succ, ← add_assoc, ← iht, hst, Pi.sub_apply, add_sub_cancel]
  have hae_conv : ∀ᵐ t ∂α.measure, ∃ y : ℝ, Tendsto (fun n ↦ (u n).val t) atTop (𝓝 y) := by
    filter_upwards [hv_pos, hae_fin, ae_all_iff.mpr hu_step] with t hvt hft hst
    have hsum_fin : (∑' n : ℕ, ENNReal.ofReal |(d n).val t|) ≠ ⊤ := by
      intro htop
      rw [htop, abs_of_pos hvt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hvt).ne'] at hft
      exact lt_irrefl ⊤ hft
    have hsumm : Summable (fun n ↦ (d n).val t) := by
      refine Summable.of_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
        (c := (∑' n : ℕ, ENNReal.ofReal |(d n).val t|).toReal) fun S ↦ ?_)
      have hS : ENNReal.ofReal (∑ n ∈ S, ‖(d n).val t‖) ≤
          ENNReal.ofReal (∑' n : ℕ, ENNReal.ofReal |(d n).val t|).toReal := by
        rw [ENNReal.ofReal_toReal hsum_fin,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp_rw [Real.norm_eq_abs]
        exact sum_le_tsum S
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hS
    refine ⟨(u 0).val t + ∑' k : ℕ, (d k).val t, ?_⟩
    exact (tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).congr fun n ↦ (hst n).symm
  classical
  let g_raw (t : α.Elem) : ℝ :=
    if h : ∃ y : ℝ, Tendsto (fun n ↦ (u n).val t) atTop (𝓝 y) then h.choose else 0
  have hg_lim : ∀ᵐ t ∂α.measure, Tendsto (fun n ↦ (u n).val t) atTop (𝓝 (g_raw t)) := by
    filter_upwards [hae_conv] with t ht
    dsimp [g_raw]; rw [dite_eq_left ht]; exact ht.choose_spec
  have hg_meas : AEStronglyMeasurable g_raw α.measure :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (u n).val.aestronglyMeasurable) hg_lim
  let g : α.Elem →ₘ[α.measure] ℝ := AEEqFun.mk g_raw hg_meas
  have htail_enorm (N : ℕ) :
      associateENorm α E (g - (u N).val) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
    rw [associateENorm_def]
    refine iSup₂_le fun x hx ↦ ?_
    let fn (m : ℕ) (t : α.Elem) : ℝ≥0∞ :=
      ENNReal.ofReal |BanachFunctionSpace.toL0 x t * ((u (N + m)).val - (u N).val) t|
    have hfn_meas (m : ℕ) : AEMeasurable (fn m) α.measure :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((BanachFunctionSpace.toL0 x).measurable.mul
          ((u (N + m)).val - (u N).val).measurable))).aemeasurable
    have hae_lim : ∀ᵐ t ∂α.measure,
        ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g - (u N).val) t| ≤
          Filter.liminf (fun m ↦ fn m t) atTop := by
      filter_upwards [hg_lim, AEEqFun.coeFn_mk g_raw hg_meas,
        AEEqFun.coeFn_sub g (u N).val,
        ae_all_iff.mpr fun m ↦ AEEqFun.coeFn_sub (u (N + m)).val (u N).val]
        with t ht hmk hsub hsub_m
      have ht_shift : Tendsto (fun m ↦ (u (N + m)).val t) atTop (𝓝 (g t)) := by
        rw [hmk]
        exact ht.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat N)
      have ht_fn : Tendsto (fun m ↦ fn m t) atTop
          (𝓝 (ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g - (u N).val) t|)) := by
        have h1 : Tendsto (fun m ↦ ENNReal.ofReal
            |BanachFunctionSpace.toL0 x t * ((u (N + m)).val t - (u N).val t)|) atTop
            (𝓝 (ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g t - (u N).val t)|)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((tendsto_const_nhds.mul (ht_shift.sub tendsto_const_nhds))).abs)
        rw [hsub, Pi.sub_apply]
        exact h1.congr fun m ↦ by simp [fn, hsub_m m]
      exact ht_fn.liminf_eq.symm.le
    have hfn_bound (m : ℕ) : ∫⁻ t, fn m t ∂α.measure ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
      have h1 : ∫⁻ t, fn m t ∂α.measure ≤ associateENorm α E (u (N + m) - u N).val :=
        le_iSup₂_of_le x hx le_rfl
      refine h1.trans ?_
      rw [← ENNReal.ofReal_toReal (u (N + m) - u N).lt_top.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlt := hu N (N + m) N (Nat.le_add_right N m) le_rfl
      rw [dist_eq_norm] at hlt
      exact hlt.le
    calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * (g - (u N).val) t| ∂α.measure
        ≤ ∫⁻ t, Filter.liminf (fun m ↦ fn m t) atTop ∂α.measure := lintegral_mono_ae hae_lim
      _ ≤ Filter.liminf (fun m ↦ ∫⁻ t, fn m t ∂α.measure) atTop := lintegral_liminf_le' hfn_meas
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) :=
          (Filter.liminf_le_liminf (Eventually.of_forall hfn_bound)).trans_eq (liminf_const _)
  have hg_lt : associateENorm α E g < ⊤ := by
    rw [show g = (u 0).val + (g - (u 0).val) by abel]
    exact (associateENorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(u 0).lt_top, (htail_enorm 0).trans_lt ENNReal.ofReal_lt_top⟩)
  refine ⟨⟨g, hg_lt⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, AssociateSpace.norm_def, AssociateSpace.val_sub]
  have hle : (associateENorm α E (g - (u n).val)).toReal ≤ (1 / 2 : ℝ) ^ n := by
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_enorm n)
  exact hle.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN)

/-- Unit half-open cell $[n, n + 1) \cap I$ inside $I = [0, \alpha)$. -/
noncomputable def unitCell (α : IntervalEndpoint) (n : ℕ) : Set α.Elem :=
  Subtype.val ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1)

theorem unitCell_def (α : IntervalEndpoint) (n : ℕ) :
    unitCell α n = Subtype.val ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) := rfl

theorem measurableSet_unitCell (α : IntervalEndpoint) (n : ℕ) :
    MeasurableSet (unitCell α n) :=
  measurable_subtype_coe measurableSet_Ico

theorem measure_unitCell_lt_top (α : IntervalEndpoint) (n : ℕ) :
    α.measure (unitCell α n) < ⊤ :=
  (measure_mono (Set.preimage_mono Set.Ico_subset_Iio_self)).trans_lt
    (α.measure_preimage_Iio_lt_top _)

theorem mem_unitCell_natFloor {α : IntervalEndpoint} (t : α.Elem) :
    t ∈ unitCell α ⌊(t : ℝ)⌋₊ :=
  ⟨Nat.floor_le (α.set_subset_Ici t.2), Nat.lt_floor_add_one (t : ℝ)⟩

theorem eq_natFloor_of_mem_unitCell {α : IntervalEndpoint} {t : α.Elem} {n : ℕ}
    (ht : t ∈ unitCell α n) : ⌊(t : ℝ)⌋₊ = n :=
  Nat.floor_eq_iff (α.set_subset_Ici t.2) |>.mpr ht

theorem pairwiseDisjoint_unitCell (α : IntervalEndpoint) :
    Pairwise (Disjoint on unitCell α) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro t htm htn
  exact hmn ((eq_natFloor_of_mem_unitCell htm).symm.trans (eq_natFloor_of_mem_unitCell htn))

theorem iUnion_unitCell (α : IntervalEndpoint) :
    (⋃ n : ℕ, unitCell α n) = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ⟨⌊(t : ℝ)⌋₊, mem_unitCell_natFloor t⟩

private theorem lintegral_toL0_le_of_norm_le_one [IsSymmetricSpace α E]
    {A : Set α.Elem} (hAm : MeasurableSet A) (hApos : 0 < α.measure A) (hAf : α.measure A < ⊤)
    {x : E} (hx : ‖x‖ ≤ 1) :
    ∫⁻ t in A, ENNReal.ofReal |BanachFunctionSpace.toL0 x t| ∂α.measure ≤
      ENNReal.ofReal (α.measure.real A / ‖indicatorElem α E A hAm hAf‖) := by
  let ax : E := BanachFunctionSpace.abs (α := α) x
  have hax_norm : ‖ax‖ ≤ 1 := (BanachFunctionSpace.norm_abs (α := α) x).trans_le hx
  have hnorm_pos : 0 < ‖indicatorElem α E A hAm hAf‖ := norm_indicatorElem_pos hAm hApos hAf
  have hA_real_pos : 0 < α.measure.real A := ENNReal.toReal_pos hApos.ne' hAf.ne
  have hstep := norm_sum_cell_avg_le (E := E) (ι := Unit) (A := fun _ ↦ A)
    (fun _ ↦ hAm) (fun _ ↦ hApos) (fun _ ↦ hAf) (fun _ _ hne ↦ (hne rfl).elim) ax
  simp only [Fintype.univ_punit, Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hstep
  have hae_abs : (fun t ↦ BanachFunctionSpace.toL0 ax t) =ᵐ[α.measure.restrict A]
      fun t ↦ |BanachFunctionSpace.toL0 x t| := by
    dsimp [ax]; rw [BanachFunctionSpace.toL0_abs]
    exact ae_restrict_of_ae (AEEqFun.coeFn_abs _)
  have hint : IntegrableOn (fun t ↦ |BanachFunctionSpace.toL0 x t|) A α.measure :=
    (integrableOn_toL0 x hAm hAf).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_congr_ae hae_abs]
  have hint_nn : 0 ≤ ∫ t in A, BanachFunctionSpace.toL0 ax t ∂α.measure :=
    (integral_congr_ae hae_abs).symm ▸ integral_nonneg fun _ ↦ abs_nonneg _
  have hstep' := hstep.trans hax_norm
  rw [abs_of_nonneg (by positivity)] at hstep'
  rw [le_div_iff₀ hnorm_pos]
  calc (∫ t in A, BanachFunctionSpace.toL0 ax t ∂α.measure) * ‖indicatorElem α E A hAm hAf‖
      = α.measure.real A *
          ((α.measure.real A)⁻¹ * (∫ t in A, BanachFunctionSpace.toL0 ax t ∂α.measure) *
            ‖indicatorElem α E A hAm hAf‖) := by field_simp [hA_real_pos.ne']
    _ ≤ α.measure.real A * 1 := by gcongr
    _ = α.measure.real A := mul_one _

/-- For any symmetric Banach function space $E$ on $I = [0, \alpha)$, `AssociateSpace α E` is a
Banach function space on $I$. -/
noncomputable instance instBanachFunctionSpaceAssociateSpace [IsSymmetricSpace α E] :
    BanachFunctionSpace α (AssociateSpace α E) where
  toL0 :=
    { toFun := AssociateSpace.val
      map_add' := AssociateSpace.val_add
      map_smul' := AssociateSpace.val_smul }
  toL0_injective := fun _ _ ↦ AssociateSpace.ext
  ideal f y hdom := by
    have hle := associateENorm_mono_ae (E := E) hdom
    refine ⟨⟨f, hle.trans_lt y.lt_top⟩, rfl, ?_⟩
    exact ENNReal.toReal_mono y.lt_top.ne hle
  exists_strictly_pos := by
    cases α with
    | one =>
      have hpos_univ : 0 < IntervalEndpoint.one.measure Set.univ :=
        pos_iff_ne_zero.mpr IntervalEndpoint.one.measure_univ_ne_zero
      have hsub_univ : (Set.univ : Set IntervalEndpoint.one.Elem) ⊆
          Subtype.val ⁻¹' Set.Iio 1 := fun t _ ↦
        ((Set.ext_iff.mp IntervalEndpoint.set_one t.1).mp t.2).2
      have hfin_univ : IntervalEndpoint.one.measure Set.univ < ⊤ :=
        (measure_mono hsub_univ).trans_lt (IntervalEndpoint.one.measure_preimage_Iio_lt_top 1)
      let g : IntervalEndpoint.one.Elem →ₘ[IntervalEndpoint.one.measure] ℝ :=
        AEEqFun.mk (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      have hlt : associateENorm .one E g < ⊤ := by
        rw [associateENorm_def]
        refine lt_of_le_of_lt (b := ENNReal.ofReal (IntervalEndpoint.one.measure.real Set.univ /
            ‖indicatorElem .one E Set.univ MeasurableSet.univ hfin_univ‖))
          (iSup₂_le fun x hx ↦ ?_) ENNReal.ofReal_lt_top
        have hae : (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|) =ᵐ[
            IntervalEndpoint.one.measure]
            fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t| := by
          filter_upwards [AEEqFun.coeFn_mk (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const]
            with t ht
          rw [ht, mul_one]
        rw [lintegral_congr_ae hae, ← setLIntegral_univ]
        exact lintegral_toL0_le_of_norm_le_one MeasurableSet.univ hpos_univ hfin_univ hx
      refine ⟨⟨g, hlt⟩, ?_⟩
      filter_upwards [AEEqFun.coeFn_mk (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const] with t ht
      change 0 < g t
      rw [ht]
      exact zero_lt_one
    | top =>
      have hsub_cell (n : ℕ) : Set.Ico (n : ℝ) ((n : ℝ) + 1) ⊆ IntervalEndpoint.top.set := by
        rw [IntervalEndpoint.set_top]
        exact fun s hs ↦ (Nat.cast_nonneg n).trans hs.1
      have hpos_cell (n : ℕ) : 0 < IntervalEndpoint.top.measure (unitCell .top n) := by
        rw [unitCell, IntervalEndpoint.measure_apply, Subtype.image_preimage_coe,
          Set.inter_eq_right.mpr (hsub_cell n), Real.volume_Ico]
        simp
      have hreal_cell (n : ℕ) : IntervalEndpoint.top.measure.real (unitCell .top n) = 1 := by
        rw [Measure.real, unitCell, IntervalEndpoint.measure_apply, Subtype.image_preimage_coe,
          Set.inter_eq_right.mpr (hsub_cell n), Real.volume_Ico]
        simp
      let wt (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ (n + 1)) *
        ‖indicatorElem .top E (unitCell .top n) (measurableSet_unitCell .top n)
          (measure_unitCell_lt_top .top n)‖
      have hwt_pos (n : ℕ) : 0 < wt n :=
        mul_pos (by positivity) (norm_indicatorElem_pos (measurableSet_unitCell .top n)
          (hpos_cell n) (measure_unitCell_lt_top .top n))
      let g_raw (t : IntervalEndpoint.top.Elem) : ℝ := wt ⌊(t : ℝ)⌋₊
      have hg_meas : Measurable g_raw := by
        have hlim : ∀ t, Tendsto (fun K ↦ ∑ n ∈ Finset.range K,
            (unitCell .top n).indicator (fun _ ↦ wt n) t) atTop (𝓝 (g_raw t)) := fun t ↦ by
          refine tendsto_atTop_of_eventually_const (i₀ := ⌊(t : ℝ)⌋₊ + 1) fun K hK ↦ ?_
          rw [Finset.sum_eq_single ⌊(t : ℝ)⌋₊]
          · exact Set.indicator_of_mem (mem_unitCell_natFloor t) _
          · intro m _ hm
            exact Set.indicator_of_notMem
              (fun htm ↦ hm (eq_natFloor_of_mem_unitCell htm).symm) _
          · intro hmem
            exact (hmem (Finset.mem_range.mpr hK)).elim
        exact measurable_of_tendsto_metrizable (fun K ↦ Finset.measurable_sum _ fun n _ ↦
          measurable_const.indicator (measurableSet_unitCell .top n)) (tendsto_pi_nhds.mpr hlim)
      let g : IntervalEndpoint.top.Elem →ₘ[IntervalEndpoint.top.measure] ℝ :=
        AEEqFun.mk g_raw hg_meas.aestronglyMeasurable
      have hlt : associateENorm .top E g < ⊤ := by
        rw [associateENorm_def]
        refine (iSup₂_le fun x hx ↦ ?_).trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)
        have hae : (fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|) =ᵐ[
            IntervalEndpoint.top.measure]
            fun t ↦ ENNReal.ofReal |BanachFunctionSpace.toL0 x t| *
              ENNReal.ofReal (g_raw t) := by
          filter_upwards [AEEqFun.coeFn_mk g_raw hg_meas.aestronglyMeasurable] with t ht
          rw [ht, abs_mul, abs_of_pos (hwt_pos ⌊(t : ℝ)⌋₊), ENNReal.ofReal_mul (abs_nonneg _)]
        rw [lintegral_congr_ae hae, ← setLIntegral_univ, ← iUnion_unitCell .top,
          lintegral_iUnion (measurableSet_unitCell .top) (pairwiseDisjoint_unitCell .top)]
        calc (∑' n : ℕ, ∫⁻ t in unitCell .top n,
              ENNReal.ofReal |BanachFunctionSpace.toL0 x t| *
                ENNReal.ofReal (g_raw t) ∂IntervalEndpoint.top.measure)
            ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
              refine tsum_le_tsum fun n ↦ ?_
              have hcell_eq : ∀ t ∈ unitCell .top n, g_raw t = wt n := fun t ht ↦ by
                dsimp [g_raw]; rw [eq_natFloor_of_mem_unitCell ht]
              rw [setLIntegral_congr_fun (measurableSet_unitCell .top n)
                  (fun t ht ↦ by rw [hcell_eq t ht]),
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              have hbd := lintegral_toL0_le_of_norm_le_one (measurableSet_unitCell .top n)
                (hpos_cell n) (measure_unitCell_lt_top .top n) hx
              rw [hreal_cell n] at hbd
              refine (mul_le_mul_of_nonneg_right hbd zero_le).trans_eq ?_
              rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (norm_nonneg _))]
              congr 1
              dsimp [wt]
              have hne : ‖indicatorElem .top E (unitCell .top n) (measurableSet_unitCell .top n)
                  (measure_unitCell_lt_top .top n)‖ ≠ 0 :=
                (norm_indicatorElem_pos (measurableSet_unitCell .top n) (hpos_cell n)
                  (measure_unitCell_lt_top .top n)).ne'
              field_simp [hne]
          _ = 1 := by
              have hts := ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))
                (fun _ ↦ by positivity)
                (summable_geometric_two.comp_injective Nat.succ_injective)
              rw [← hts]
              have hsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
                simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
              rw [hsum, ENNReal.ofReal_one]
      refine ⟨⟨g, hlt⟩, ?_⟩
      filter_upwards [AEEqFun.coeFn_mk g_raw hg_meas.aestronglyMeasurable] with t ht
      change 0 < g t
      rw [ht]
      exact hwt_pos ⌊(t : ℝ)⌋₊

@[simp, grind =]
theorem AssociateSpace.toL0_eq [IsSymmetricSpace α E] (y : AssociateSpace α E) :
    BanachFunctionSpace.toL0 (α := α) y = y.val := rfl

end AssociateSpaceInstances

/-- `AssociateSpace α E` satisfies `IsAssociateSpace α E (AssociateSpace α E)`. -/
theorem isAssociateSpace_associateSpace (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] :
    IsAssociateSpace α E (AssociateSpace α E) :=
  ⟨fun g ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.lt_top, fun hlt ↦ ⟨⟨g, hlt⟩, rfl⟩⟩, fun y ↦ by
    rw [AssociateSpace.norm_def, AssociateSpace.toL0_eq, ENNReal.ofReal_toReal y.lt_top.ne]⟩

/-! ### Rearrangement invariance of associate spaces -/

section AssociateSymmetric

private theorem exists_subset_measure_eq_of_lt_top (α : IntervalEndpoint) {U : Set α.Elem}
    (hUm : MeasurableSet U) {a : ℝ≥0∞} (ha_lt : a < ⊤) (ha : a ≤ α.measure U) :
    ∃ D ⊆ U, MeasurableSet D ∧ α.measure D = a := by
  rcases ne_or_eq (α.measure U) ⊤ with hUf | hUtop
  · exact α.exists_subset_measure_eq hUm hUf ha
  · let Un (n : ℕ) : Set α.Elem := U ∩ Subtype.val ⁻¹' Set.Iio ((n : ℝ) + 1)
    have hUn_m (n : ℕ) : MeasurableSet (Un n) :=
      hUm.inter (measurable_subtype_coe measurableSet_Iio)
    have hUn_mono : Monotone Un := fun m n hmn ↦ by
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact Set.inter_subset_inter_right U (Set.preimage_mono (Set.Iio_subset_Iio hle))
    have hUn_union : (⋃ n : ℕ, Un n) = U := by
      ext t; simp only [Un, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio]
      refine ⟨fun ⟨_, htU, _⟩ ↦ htU, fun htU ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
      exact ⟨n, htU, by linarith⟩
    have hsup : (⨆ n : ℕ, α.measure (Un n)) = ⊤ := by
      rw [← hUn_mono.measure_iUnion, hUn_union, hUtop]
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hsup ▸ ha_lt)
    have hUn_f : α.measure (Un n) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (α.measure_preimage_Iio_lt_top _)
    obtain ⟨D, hDsub, hDm, hDeq⟩ := α.exists_subset_measure_eq (hUn_m n) hUn_f.ne hn.le
    exact ⟨D, hDsub.trans inter_subset_left, hDm, hDeq⟩

private theorem exists_disjoint_subsets_of_antitone (α : IntervalEndpoint) :
    ∀ (m : ℕ) {E U : ℕ → Set α.Elem},
      Antitone E → Antitone U →
      (∀ k, MeasurableSet (E k)) → (∀ k, MeasurableSet (U k)) →
      (∀ k, α.measure (E k) < ⊤) → (∀ k ≤ m, α.measure (E k) ≤ α.measure (U k)) →
      ∃ D : Fin (m + 1) → Set α.Elem,
        (∀ i, MeasurableSet (D i)) ∧
        Pairwise (Disjoint on D) ∧
        (∀ i : Fin (m + 1), D i ⊆ U i.1) ∧
        (∀ i : Fin m, α.measure (D i.castSucc) = α.measure (E i.1 \ E (i.1 + 1))) ∧
        α.measure (D (Fin.last m)) = α.measure (E m)
  | 0, E, U, _, _, hEm, hUm, hEf, hle => by
    obtain ⟨D₀, hD₀sub, hD₀m, hD₀eq⟩ :=
      exists_subset_measure_eq_of_lt_top α (hUm 0) (hEf 0) (hle 0 le_rfl)
    refine ⟨fun _ ↦ D₀, fun _ ↦ hD₀m,
      fun i j hij ↦ (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim,
      fun i ↦ by rw [Fin.eq_zero i]; exact hD₀sub, fun i ↦ Fin.elim0 i, hD₀eq⟩
  | m + 1, E, U, hE_anti, hU_anti, hEm, hUm, hEf, hle => by
    obtain ⟨Dtop, hDtop_sub, hDtop_m, hDtop_eq⟩ :=
      exists_subset_measure_eq_of_lt_top α (hUm (m + 1)) (hEf (m + 1)) (hle (m + 1) le_rfl)
    have hDtop_f : α.measure Dtop ≠ ⊤ := hDtop_eq ▸ (hEf (m + 1)).ne
    let E' (k : ℕ) : Set α.Elem := E k \ E (m + 1)
    let U' (k : ℕ) : Set α.Elem := U k \ Dtop
    have hE'_anti : Antitone E' := fun a b hab ↦ Set.sdiff_subset_sdiff_left (hE_anti hab)
    have hU'_anti : Antitone U' := fun a b hab ↦ Set.sdiff_subset_sdiff_left (hU_anti hab)
    have hE'_m (k : ℕ) : MeasurableSet (E' k) := (hEm k).diff (hEm (m + 1))
    have hU'_m (k : ℕ) : MeasurableSet (U' k) := (hUm k).diff hDtop_m
    have hE'_f (k : ℕ) : α.measure (E' k) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt (hEf k)
    have hle' (k : ℕ) (hk : k ≤ m) : α.measure (E' k) ≤ α.measure (U' k) := by
      have hk1 : k ≤ m + 1 := Nat.le_succ_of_le hk
      rw [measure_sdiff (hE_anti hk1) (hEm (m + 1)).nullMeasurableSet (hEf (m + 1)).ne,
        measure_sdiff (hDtop_sub.trans (hU_anti hk1)) hDtop_m.nullMeasurableSet hDtop_f, hDtop_eq]
      exact tsub_le_tsub_right (hle k hk1) _
    obtain ⟨D', hD'_m, hD'_disj, hD'_sub, hD'_mid, hD'_last⟩ :=
      exists_disjoint_subsets_of_antitone α m hE'_anti hU'_anti hE'_m hU'_m hE'_f hle'
    let D : Fin (m + 2) → Set α.Elem := Fin.snoc D' Dtop
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [D] using hDtop_m
      | cast j => simpa [D] using hD'_m j
    · intro i₁ i₂ hne
      change Disjoint (D i₁) (D i₂)
      induction i₁ using Fin.lastCases with
      | last =>
        induction i₂ using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast j₂ =>
          dsimp [D]
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ (hD'_sub j₂ ht2).2 ht1
      | cast j₁ =>
        induction i₂ using Fin.lastCases with
        | last =>
          dsimp [D]
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ (hD'_sub j₁ ht1).2 ht2
        | cast j₂ =>
          dsimp [D]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hD'_disj fun h ↦ hne (congrArg Fin.castSucc h)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [D] using hDtop_sub
      | cast j => simpa [D] using (hD'_sub j).trans sdiff_subset
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have hsnoc : D (Fin.last m).castSucc = D' (Fin.last m) := by
          dsimp [D]
          have heq : (Fin.last m).castSucc = (Fin.last m : Fin (m + 1)).castSucc := rfl
          rw [heq, Fin.snoc_castSucc]
        rw [hsnoc, hD'_last]
        rfl
      | cast j =>
        have hsnoc : D j.castSucc.castSucc = D' j.castSucc := by
          dsimp [D]; rw [Fin.snoc_castSucc]
        rw [hsnoc, hD'_mid j]
        congr 1
        ext t
        constructor
        · rintro ⟨⟨ht1, hnot_m1⟩, ht2⟩
          exact ⟨ht1, fun h ↦ ht2 ⟨h, hnot_m1⟩⟩
        · rintro ⟨ht1, ht2⟩
          exact ⟨⟨ht1, fun h ↦ ht2 (hE_anti (by omega) h)⟩, fun h ↦ ht2 h.1⟩
    · simpa [D] using hDtop_eq

private theorem exists_partition_of_sum_eq (α : IntervalEndpoint) :
    ∀ (s : Finset ℝ) {D : Set α.Elem} (_ : MeasurableSet D) (_ : α.measure D < ⊤)
      (w : ℝ → ℝ≥0∞), (∑ c ∈ s, w c) = α.measure D →
      ∃ P : ℝ → Set α.Elem,
        (∀ c, MeasurableSet (P c)) ∧
        (∀ c, P c ⊆ D) ∧
        (∀ c ∉ s, P c = ∅) ∧
        Pairwise (Disjoint on P) ∧
        ∀ c ∈ s, α.measure (P c) = w c := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro D _ _ _ _
    refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ ↦ Set.empty_subset D,
      fun _ _ ↦ rfl, fun _ _ _ ↦ disjoint_bot_left, fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
  | insert c₀ s' hc₀ ih =>
    intro D hDm hDf w hsum
    rw [Finset.sum_insert hc₀] at hsum
    have hwc₀ : w c₀ ≤ α.measure D := le_self_add.trans_eq hsum
    obtain ⟨P₀, hP₀sub, hP₀m, hP₀eq⟩ := α.exists_subset_measure_eq hDm hDf.ne hwc₀
    have hP₀f : α.measure P₀ ≠ ⊤ := (hP₀eq.trans_le hwc₀ |>.trans_lt hDf).ne
    have hrem : (∑ c ∈ s', w c) = α.measure (D \ P₀) := by
      rw [measure_sdiff hP₀sub hP₀m.nullMeasurableSet hP₀f, ← hsum, hP₀eq,
        ENNReal.add_sub_cancel_left (hP₀eq ▸ hP₀f)]
    obtain ⟨P', hP'm, hP'sub, hP'out, hP'disj, hP'eq⟩ :=
      ih (hDm.diff hP₀m) ((measure_mono sdiff_subset).trans_lt hDf) w hrem
    let P (c : ℝ) : Set α.Elem := if c = c₀ then P₀ else P' c
    refine ⟨P, fun c ↦ ?_, fun c ↦ ?_, fun c hc ↦ ?_, fun c₁ c₂ hne ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp [P]; split_ifs <;> [exact hP₀m; exact hP'm c]
    · dsimp [P]; split_ifs <;> [exact hP₀sub; exact (hP'sub c).trans sdiff_subset]
    · have hne₀ : c ≠ c₀ := fun h ↦ hc (h ▸ Finset.mem_insert_self c₀ s')
      have hns' : c ∉ s' := fun h ↦ hc (Finset.mem_insert_of_mem h)
      simp [P, hne₀, hP'out c hns']
    · dsimp [P, Function.onFun]
      split_ifs with h1 h2 h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ (hP'sub c₂ ht2).2 ht1
      · exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ (hP'sub c₁ ht1).2 ht2
      · exact hP'disj hne
    · rcases Finset.mem_insert.mp hc with rfl | hcs'
      · simp [P, hP₀eq]
      · simp [P, show c ≠ c₀ from fun h ↦ hc₀ (h ▸ hcs'), hP'eq c hcs']

private theorem associateENorm_le_of_areEquimeasurable {α : IntervalEndpoint} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    {f g : α.Elem →ₘ[α.measure] ℝ} (hfg : AreEquimeasurable α f g) :
    associateENorm α E f ≤ associateENorm α E g := by
  classical
  rcases eq_or_ne (associateENorm α E g) ⊤ with htop | hg_ne_top
  · simp [htop]
  rw [associateENorm_def]
  refine iSup₂_le fun x hx ↦ ?_
  let fx (t : α.Elem) : ℝ≥0∞ := ENNReal.ofReal |BanachFunctionSpace.toL0 x t|
  have hfx_m : Measurable fx := ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 x).measurable)
  let sx (n : ℕ) : SimpleFunc α.Elem ℝ := (SimpleFunc.eapprox fx n).map ENNReal.toReal
  have hsx_nn (n : ℕ) (t : α.Elem) : 0 ≤ sx n t := ENNReal.toReal_nonneg
  have hsx_le (n : ℕ) (t : α.Elem) : sx n t ≤ |BanachFunctionSpace.toL0 x t| := by
    have hle : SimpleFunc.eapprox fx n t ≤ fx t := by
      rw [← SimpleFunc.iSup_eapprox_apply hfx_m t]
      exact le_iSup (fun m ↦ SimpleFunc.eapprox fx m t) n
    simpa [sx, fx, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hsx_lim (t : α.Elem) :
      Tendsto (fun n ↦ sx n t) atTop (𝓝 |BanachFunctionSpace.toL0 x t|) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox hfx_m t)
    have htarget : (fx t).toReal = |BanachFunctionSpace.toL0 x t| :=
      ENNReal.toReal_ofReal (abs_nonneg _)
    rw [htarget] at h1
    exact h1.congr fun _ ↦ rfl
  let Sn (n : ℕ) : Set α.Elem := Subtype.val ⁻¹' Set.Iio ((n : ℝ) + 1)
  have hSn_m (n : ℕ) : MeasurableSet (Sn n) := measurable_subtype_coe measurableSet_Iio
  have hSn_f (n : ℕ) : α.measure (Sn n) < ⊤ := α.measure_preimage_Iio_lt_top _
  let δ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let m (n : ℕ) : ℕ := (n + 1) * 2 ^ n
  let Ek (n k : ℕ) : Set α.Elem := Sn n ∩ {t | ((k : ℝ) + 1) * δ n < |f t|}
  let Uk (n k : ℕ) : Set α.Elem := {t | ((k : ℝ) + 1) * δ n < |g t|}
  have hEk_m (n k : ℕ) : MeasurableSet (Ek n k) :=
    (hSn_m n).inter ((continuous_abs.measurable.comp f.measurable) measurableSet_Ioi)
  have hUk_m (n k : ℕ) : MeasurableSet (Uk n k) :=
    (continuous_abs.measurable.comp g.measurable) measurableSet_Ioi
  let stepF (n : ℕ) (t : α.Elem) : ℝ :=
    ∑ j : Fin (m n + 1), (Ek n j.1).indicator (fun _ ↦ δ n) t
  have hstepF_m (n : ℕ) : Measurable (stepF n) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hEk_m n j.1)
  have hstepF_nn (n : ℕ) (t : α.Elem) : 0 ≤ stepF n t :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t
  have hstep_bound (n : ℕ) :
      ∫⁻ t, ENNReal.ofReal (sx n t * stepF n t) ∂α.measure ≤ associateENorm α E g := by
    have hEk_anti : Antitone (Ek n) := fun a b hab t ht ↦ by
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      exact ⟨ht.1, show ((a : ℝ) + 1) * δ n < |f t| from
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab' (by positivity)) ht.2⟩
    have hUk_anti : Antitone (Uk n) := fun a b hab t ht ↦ by
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      exact show ((a : ℝ) + 1) * δ n < |g t| from
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab' (by positivity)) ht
    have hEk_f (k : ℕ) : α.measure (Ek n k) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (hSn_f n)
    have hEk_le_Uk (k : ℕ) (_ : k ≤ m n) : α.measure (Ek n k) ≤ α.measure (Uk n k) := by
      have hdist := (areEquimeasurable_iff_distFunc α f g).mp hfg (((k : ℝ) + 1) * δ n)
        (by positivity)
      rw [distFunc_def, distFunc_def] at hdist
      exact (measure_mono inter_subset_right).trans_eq hdist
    obtain ⟨D, hDm, hDdisj, hDsub, hDmid, hDlast⟩ :=
      exists_disjoint_subsets_of_antitone α (m n) hEk_anti hUk_anti
        (hEk_m n) (hUk_m n) hEk_f hEk_le_Uk
    let A (i : Fin (m n + 1)) : Set α.Elem :=
      if i.1 < m n then Ek n i.1 \ Ek n (i.1 + 1) else Ek n (m n)
    have hAm (i : Fin (m n + 1)) : MeasurableSet (A i) := by
      dsimp [A]; split_ifs <;> [exact (hEk_m n i.1).diff (hEk_m n (i.1 + 1)); exact hEk_m n (m n)]
    have hAf (i : Fin (m n + 1)) : α.measure (A i) < ⊤ := by
      dsimp [A]; split_ifs
      · exact (measure_mono sdiff_subset).trans_lt (hEk_f i.1)
      · exact hEk_f (m n)
    have hDA_eq (i : Fin (m n + 1)) : α.measure (D i) = α.measure (A i) := by
      induction i using Fin.lastCases with
      | last => simpa [A] using hDlast
      | cast j => simpa [A, j.2] using hDmid j
    have hAdisj : Pairwise (Disjoint on A) := by
      intro i₁ i₂ hne
      wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt)
          (Fin.val_ne_of_ne hne.symm))).symm
      have hi₁_lt : i₁.1 < m n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.2)
      have hsub₂ : A i₂ ⊆ Ek n (i₁.1 + 1) := by
        dsimp [A]; split_ifs with hi₂
        · exact sdiff_subset.trans (hEk_anti (Nat.succ_le_of_lt hlt))
        · have heq : i₂.1 = m n := le_antisymm (Nat.le_of_lt_succ i₂.2) (not_lt.mp hi₂)
          exact hEk_anti (by omega)
      exact Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        dsimp [A] at ht₁; simp only [hi₁_lt, ↓reduceIte] at ht₁; exact ht₁.2 (hsub₂ ht₂)
    have hAunion : (⋃ i : Fin (m n + 1), A i) = Ek n 0 := by
      ext t; simp only [mem_iUnion]
      refine ⟨fun ⟨i, hti⟩ ↦ ?_, fun ht0 ↦ ?_⟩
      · dsimp [A] at hti; split_ifs at hti
        · exact hEk_anti (Nat.zero_le _) hti.1
        · exact hEk_anti (Nat.zero_le _) hti
      · by_cases htm : t ∈ Ek n (m n)
        · exact ⟨Fin.last (m n), by simpa [A] using htm⟩
        · let S : Finset ℕ := (Finset.range (m n + 1)).filter fun k ↦ t ∈ Ek n k
          have hSne : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht0⟩⟩
          let k₀ := S.max' hSne
          have hk₀_mem : k₀ ∈ S := S.max'_mem hSne
          obtain ⟨hk₀_range, htk₀⟩ := Finset.mem_filter.mp hk₀_mem
          have hk₀_lt : k₀ < m n := by
            have hle_m : k₀ ≤ m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_range)
            exact lt_of_le_of_ne hle_m fun heq ↦ htm (heq ▸ htk₀)
          have hnot_succ : t ∉ Ek n (k₀ + 1) := fun hts ↦ by
            have hle_max := S.le_max' (k₀ + 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hts⟩)
            omega
          exact ⟨⟨k₀, by omega⟩, by simp [A, hk₀_lt, htk₀, hnot_succ]⟩
    have hstepF_on_A (i : Fin (m n + 1)) {t : α.Elem} (ht : t ∈ A i) :
        stepF n t = ((i.1 : ℝ) + 1) * δ n := by
      have hmem_iff (j : Fin (m n + 1)) : t ∈ Ek n j.1 ↔ j.1 ≤ i.1 := by
        dsimp [A] at ht
        split_ifs at ht with hi
        · exact ⟨fun htj ↦ not_lt.mp fun hgt ↦ ht.2 (hEk_anti (Nat.succ_le_of_lt hgt) htj),
            fun hle ↦ hEk_anti hle ht.1⟩
        · have heq : i.1 = m n := le_antisymm (Nat.le_of_lt_succ i.2) (not_lt.mp hi)
          exact ⟨fun _ ↦ by omega, fun _ ↦ hEk_anti (by omega) ht⟩
      dsimp [stepF]
      have hsum_eq : (∑ j : Fin (m n + 1), (Ek n j.1).indicator (fun _ ↦ δ n) t) =
          ∑ _ ∈ Finset.univ.filter (fun j : Fin (m n + 1) ↦ j.1 ≤ i.1), δ n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 ≤ i.1
        · rw [Set.indicator_of_mem ((hmem_iff j).mpr hj)]; simp [hj]
        · rw [Set.indicator_of_notMem (mt (hmem_iff j).mp hj)]; simp [hj]
      have hcard : (Finset.univ.filter (fun j : Fin (m n + 1) ↦ j.1 ≤ i.1)).card = i.1 + 1 := by
        have hij : Finset.univ.filter (fun j : Fin (m n + 1) ↦ j.1 ≤ i.1) =
            Finset.Iic i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          rfl
        rw [hij, Fin.card_Iic]
      rw [hsum_eq, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hstepF_out {t : α.Elem} (ht : t ∉ Ek n 0) : stepF n t = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun htj ↦ ht (hEk_anti (Nat.zero_le _) htj)) _
    have hpart_i (i : Fin (m n + 1)) :
        (∑ c ∈ (sx n).range, α.measure (A i ∩ sx n ⁻¹' {c})) = α.measure (D i) := by
      rw [hDA_eq i]
      symm
      conv_lhs => rw [show A i = ⋃ c ∈ (sx n).range, A i ∩ sx n ⁻¹' {c} by
        ext t; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun htA ↦ ⟨sx n t, (sx n).mem_range_self t, htA, rfl⟩, fun ⟨_, _, htA, _⟩ ↦ htA⟩]
      exact measure_biUnion_finset
        (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2))
        fun c _ ↦ (hAm i).inter ((sx n).measurableSet_fiber c)
    choose P hPm hPsub _ hPdisj hPeq using fun i ↦
      exists_partition_of_sum_eq α (sx n).range (hDm i) (hDA_eq i ▸ hAf i)
        (fun c ↦ α.measure (A i ∩ sx n ⁻¹' {c})) (hpart_i i)
    let h_raw (t : α.Elem) : ℝ :=
      ∑ i : Fin (m n + 1), ∑ c ∈ (sx n).range, (P i c).indicator (fun _ ↦ c) t
    have hh_m : Measurable h_raw :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun c _ ↦
        measurable_const.indicator (hPm i c)
    have hdisj_all {i₁ i₂ : Fin (m n + 1)} {c₁ c₂ : ℝ}
        (hne : (i₁, c₁) ≠ (i₂, c₂)) : Disjoint (P i₁ c₁) (P i₂ c₂) := by
      by_cases hi : i₁ = i₂
      · subst hi
        exact hPdisj i₁ fun hc ↦ hne (Prod.ext rfl hc)
      · exact (hDdisj hi).mono (hPsub i₁ c₁) (hPsub i₂ c₂)
    have hh_eval {i₀ : Fin (m n + 1)} {c₀ : ℝ} (hc₀ : c₀ ∈ (sx n).range) {t : α.Elem}
        (ht : t ∈ P i₀ c₀) : h_raw t = c₀ := by
      dsimp [h_raw]
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single c₀, Set.indicator_of_mem ht]
      · exact fun c _ hc ↦ Set.indicator_of_notMem
          (fun ht' ↦ Set.disjoint_left.mp (hPdisj i₀ hc.symm) ht ht') _
      · exact fun h ↦ (h hc₀).elim
      · exact fun i _ hi ↦ Finset.sum_eq_zero fun c _ ↦ Set.indicator_of_notMem
          (fun ht' ↦ Set.disjoint_left.mp (hDdisj hi.symm) (hPsub i₀ c₀ ht) (hPsub i c ht')) _
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hh_out {t : α.Elem} (ht : ∀ i, ∀ c ∈ (sx n).range, t ∉ P i c) : h_raw t = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c hc ↦
        Set.indicator_of_notMem (ht i c hc) _
    have hh_nn (t : α.Elem) : 0 ≤ h_raw t :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun c hc ↦ by
        obtain ⟨s, rfl⟩ := (sx n).mem_range.mp hc
        exact Set.indicator_nonneg (fun _ _ ↦ hsx_nn n s) t
    let y₀_raw (t : α.Elem) : ℝ := (Ek n 0).indicator (sx n) t
    have hy₀_m : Measurable y₀_raw := (sx n).measurable.indicator (hEk_m n 0)
    obtain ⟨y₀, hy₀_L0, hy₀_norm⟩ := BanachFunctionSpace.ideal
      (AEEqFun.mk y₀_raw hy₀_m.aestronglyMeasurable) x (by
        filter_upwards [AEEqFun.coeFn_mk y₀_raw hy₀_m.aestronglyMeasurable] with t ht
        rw [ht]; dsimp [y₀_raw]
        by_cases htE : t ∈ Ek n 0
        · rw [Set.indicator_of_mem htE, abs_of_nonneg (hsx_nn n t)]; exact hsx_le n t
        · rw [Set.indicator_of_notMem htE, abs_zero]; exact abs_nonneg _)
    have heqm : AreEquimeasurable α (AEEqFun.mk h_raw hh_m.aestronglyMeasurable)
        (BanachFunctionSpace.toL0 y₀) := by
      rw [hy₀_L0, areEquimeasurable_iff_distFunc]
      intro lam hlam
      have hdist_mk (u : α.Elem → ℝ) (hu : Measurable u) :
          distFunc α (AEEqFun.mk u hu.aestronglyMeasurable) lam = α.measure {t | lam < |u t|} := by
        rw [distFunc_def]
        refine measure_congr ?_
        filter_upwards [AEEqFun.coeFn_mk u hu.aestronglyMeasurable] with t ht
        simp [ht]
      rw [hdist_mk h_raw hh_m, hdist_mk y₀_raw hy₀_m]
      let S : Finset (Fin (m n + 1) × ℝ) :=
        (Finset.univ ×ˢ (sx n).range).filter fun p ↦ lam < p.2
      have hset_h : {t : α.Elem | lam < |h_raw t|} = ⋃ p ∈ S, P p.1 p.2 := by
        ext t; simp only [Set.mem_ofPred_eq, mem_iUnion, S, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.exists]
        refine ⟨fun hlt ↦ ?_, fun ⟨i, c, ⟨hc, hlam_c⟩, htP⟩ ↦ ?_⟩
        · rw [abs_of_nonneg (hh_nn t)] at hlt
          by_contra! hall
          have hout : ∀ i, ∀ c ∈ (sx n).range, t ∉ P i c := fun i c hc htP ↦ by
            have hval := hh_eval hc htP
            exact hall i c ⟨hc, hval ▸ hlt⟩ htP
          linarith [hh_out hout]
        · rw [hh_eval hc htP, abs_of_nonneg (hlam.trans hlam_c.le)]; exact hlam_c
      have hset_y : {t : α.Elem | lam < |y₀_raw t|} = ⋃ p ∈ S, A p.1 ∩ sx n ⁻¹' {p.2} := by
        ext t; simp only [Set.mem_ofPred_eq, mem_iUnion, S, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.exists, mem_inter_iff, mem_preimage, mem_singleton_iff]
        refine ⟨fun hlt ↦ ?_, fun ⟨i, c, ⟨_, hlam_c⟩, htA, htsx⟩ ↦ ?_⟩
        · dsimp [y₀_raw] at hlt
          by_cases htE : t ∈ Ek n 0
          · rw [Set.indicator_of_mem htE, abs_of_nonneg (hsx_nn n t)] at hlt
            obtain ⟨i, htAi⟩ := mem_iUnion.mp (hAunion.symm ▸ htE)
            exact ⟨i, sx n t, ⟨(sx n).mem_range_self t, hlt⟩, htAi, rfl⟩
          · rw [Set.indicator_of_notMem htE, abs_zero] at hlt; linarith
        · have htE : t ∈ Ek n 0 := hAunion ▸ mem_iUnion.mpr ⟨i, htA⟩
          dsimp [y₀_raw]
          rw [Set.indicator_of_mem htE, abs_of_nonneg (hsx_nn n t), htsx]
          exact hlam_c
      rw [hset_h, hset_y,
        measure_biUnion_finset (fun p _ q _ hpq ↦ hdisj_all hpq) (fun p _ ↦ hPm p.1 p.2),
        measure_biUnion_finset
          (fun p _ q _ hpq ↦ by
            by_cases hi : p.1 = q.1
            · refine Set.disjoint_left.mpr fun t htp htq ↦ hpq (Prod.ext hi ?_)
              exact htp.2.symm.trans htq.2
            · exact (hAdisj hi).mono inter_subset_left inter_subset_left)
          (fun p _ ↦ (hAm p.1).inter ((sx n).measurableSet_fiber p.2))]
      exact Finset.sum_congr rfl fun p hp ↦ hPeq p.1 p.2 (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).2
    obtain ⟨x', hx'_L0, hx'_norm⟩ :=
      IsSymmetricSpace.mem_and_norm_eq_of_equimeasurable _ y₀ heqm
    have hx'_le1 : ‖x'‖ ≤ 1 := hx'_norm.trans_le (hy₀_norm.trans hx)
    refine le_trans ?_ (le_iSup₂_of_le x' hx'_le1 le_rfl)
    let Uall : Finset (Fin (m n + 1) × ℝ) := Finset.univ ×ˢ (sx n).range
    have hUall_m : MeasurableSet (⋃ p ∈ Uall, A p.1 ∩ sx n ⁻¹' {p.2}) :=
      Uall.measurableSet_biUnion fun p _ ↦ (hAm p.1).inter ((sx n).measurableSet_fiber p.2)
    have hsum_A : ∫⁻ t, ENNReal.ofReal (sx n t * stepF n t) ∂α.measure =
        ∑ p ∈ Uall, ENNReal.ofReal (p.2 * (((p.1.1 : ℝ) + 1) * δ n)) *
          α.measure (A p.1 ∩ sx n ⁻¹' {p.2}) := by
      have hzero_out : ∀ t ∉ ⋃ p ∈ Uall, A p.1 ∩ sx n ⁻¹' {p.2},
          ENNReal.ofReal (sx n t * stepF n t) = 0 := fun t hnot ↦ by
        have hnotE : t ∉ Ek n 0 := fun htE ↦ by
          obtain ⟨i, htAi⟩ := mem_iUnion.mp (hAunion.symm ▸ htE)
          exact hnot (mem_iUnion₂.mpr ⟨(i, sx n t),
            Finset.mem_product.mpr ⟨Finset.mem_univ i, (sx n).mem_range_self t⟩, htAi, rfl⟩)
        rw [hstepF_out hnotE, mul_zero, ENNReal.ofReal_zero]
      rw [← setLIntegral_univ, ← lintegral_inter_add_sdiff (hB := hUall_m), Set.univ_inter,
        setLIntegral_congr_fun (MeasurableSet.univ.diff hUall_m)
          (fun t ht ↦ hzero_out t ht.2), lintegral_zero, add_zero,
        lintegral_biUnion_finset
          (fun p _ q _ hpq ↦ by
            by_cases hi : p.1 = q.1
            · exact Set.disjoint_left.mpr fun t htp htq ↦
                hpq (Prod.ext hi (htp.2.symm.trans htq.2))
            · exact (hAdisj hi).mono inter_subset_left inter_subset_left)
          (fun p _ ↦ (hAm p.1).inter ((sx n).measurableSet_fiber p.2))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [setLIntegral_congr_fun ((hAm p.1).inter ((sx n).measurableSet_fiber p.2))
        (fun t ⟨htA, htsx⟩ ↦ by rw [htsx, hstepF_on_A p.1 htA]), setLIntegral_const]
    rw [hsum_A]
    calc (∑ p ∈ Uall, ENNReal.ofReal (p.2 * (((p.1.1 : ℝ) + 1) * δ n)) *
          α.measure (A p.1 ∩ sx n ⁻¹' {p.2}))
        = ∑ p ∈ Uall, ∫⁻ t in P p.1 p.2,
            ENNReal.ofReal (p.2 * (((p.1.1 : ℝ) + 1) * δ n)) ∂α.measure := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [setLIntegral_const, hPeq p.1 p.2 (Finset.mem_product.mp hp).2]
      _ ≤ ∑ p ∈ Uall, ∫⁻ t in P p.1 p.2,
            ENNReal.ofReal |BanachFunctionSpace.toL0 x' t * g t| ∂α.measure := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_range : p.2 ∈ (sx n).range := (Finset.mem_product.mp hp).2
          obtain ⟨s₀, hs₀⟩ := (sx n).mem_range.mp hp_range
          have hp2_nn : 0 ≤ p.2 := hs₀ ▸ hsx_nn n s₀
          have hx'_ae : ∀ᵐ t ∂α.measure.restrict (P p.1 p.2),
              ENNReal.ofReal (p.2 * (((p.1.1 : ℝ) + 1) * δ n)) ≤
                ENNReal.ofReal |BanachFunctionSpace.toL0 x' t * g t| := by
            rw [hx'_L0]
            filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_mk h_raw hh_m.aestronglyMeasurable),
              ae_restrict_mem (hPm p.1 p.2)] with t hmk htP
            rw [hmk, hh_eval hp_range htP, abs_mul, abs_of_nonneg hp2_nn]
            have hgt : ((p.1.1 : ℝ) + 1) * δ n < |g t| := hDsub p.1 (hPsub p.1 p.2 htP)
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgt.le hp2_nn)
          exact lintegral_mono_ae hx'_ae
      _ = ∫⁻ t in ⋃ p ∈ Uall, P p.1 p.2,
            ENNReal.ofReal |BanachFunctionSpace.toL0 x' t * g t| ∂α.measure :=
          (lintegral_biUnion_finset (fun p _ q _ hpq ↦ hdisj_all hpq)
            (fun p _ ↦ hPm p.1 p.2) _).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x' t * g t| ∂α.measure :=
          setLIntegral_le_lintegral _ _
  have hstepF_lim (t : α.Elem) : Tendsto (fun n ↦ stepF n t) atTop (𝓝 |f t|) := by
    have hstepF_le (n : ℕ) : stepF n t ≤ |f t| := by
      by_cases h0 : ∃ j : Fin (m n + 1), t ∈ Ek n j.1
      · let S : Finset (Fin (m n + 1)) := Finset.univ.filter fun j ↦ t ∈ Ek n j.1
        obtain ⟨j₀, hj₀⟩ := h0
        have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
        let jmax := S.max' hSne
        have hjmax_mem : t ∈ Ek n jmax.1 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
        have hcard_le : S.card ≤ jmax.1 + 1 := by
          have hsub : S ⊆ Finset.Iic jmax := fun j hj ↦ Finset.mem_Iic.mpr (S.le_max' j hj)
          exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iic jmax)
        have hsum_eq : stepF n t = (S.card : ℝ) * δ n := by
          dsimp [stepF]
          rw [show (∑ j : Fin (m n + 1), (Ek n j.1).indicator (fun _ ↦ δ n) t) =
              ∑ _ ∈ S, δ n by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : t ∈ Ek n j.1 <;> simp [hj]]
          rw [Finset.sum_const, nsmul_eq_mul]
        calc stepF n t = (S.card : ℝ) * δ n := hsum_eq
          _ ≤ ((jmax.1 : ℝ) + 1) * δ n := mul_le_mul_of_nonneg_right
              (by exact_mod_cast hcard_le) (by positivity)
          _ ≤ |f t| := hjmax_mem.2.le
      · push Not at h0
        dsimp [stepF]
        rw [Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (h0 j) _]
        exact abs_nonneg _
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt |f t|
    have hlow : ∀ᶠ n in atTop, |f t| - 2 * δ n ≤ stepF n t := by
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
      have htSn : t ∈ Sn n := by
        change (t : ℝ) < (n : ℝ) + 1
        have h1 : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        linarith
      have hf_le : |f t| ≤ (n : ℝ) + 1 := by
        have h2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ N₂).trans hn
        linarith
      have hδ_pos : 0 < δ n := by positivity
      let r : ℝ := |f t| / δ n
      by_cases hr2 : r < 2
      · have hft_lt : |f t| < 2 * δ n := (div_lt_iff₀ hδ_pos).mp hr2
        linarith [hstepF_nn n t]
      · have hr_ge2 : 2 ≤ r := not_lt.mp hr2
        let K : ℕ := ⌊r⌋₊ - 1
        have hfloor_ge2 : 2 ≤ ⌊r⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hr_ge2
        have hK_lt_r : (K : ℝ) < r := by
          have h1 : (K : ℝ) + 1 = (⌊r⌋₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
          linarith [Nat.floor_le (by positivity : 0 ≤ r)]
        have hr_le_m : r ≤ (m n : ℝ) := by
          dsimp [r, δ, m]
          rw [one_div, inv_pow, div_inv_eq_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right hf_le (by positivity)
        have hK_le_m : K ≤ m n := by
          have : (K : ℝ) < (m n : ℝ) + 1 := by linarith
          exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
        let J : Finset (Fin (m n + 1)) := Finset.univ.filter fun j ↦ j.1 < K
        have hJ_mem : ∀ j ∈ J, t ∈ Ek n j.1 := fun j hj ↦ by
          have hjK : j.1 + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2
          have hlt_r : ((j.1 : ℝ) + 1) < r :=
            lt_of_le_of_lt (by exact_mod_cast hjK) hK_lt_r
          exact ⟨htSn, (lt_div_iff₀ hδ_pos).mp hlt_r⟩
        have hJ_card : J.card = K := by
          let emb (k : ↥(Finset.range K)) : Fin (m n + 1) :=
            ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) (Nat.le_succ_of_le hK_le_m)⟩
          have hbij : J = (Finset.range K).attach.image emb := by
            ext j; simp only [J, emb, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨k, hk, hjk⟩ ↦ hjk ▸ hk⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
            Finset.card_attach, Finset.card_range]
        have hge_J : (K : ℝ) * δ n ≤ stepF n t := by
          dsimp [stepF]
          calc (K : ℝ) * δ n = ∑ _ ∈ J, δ n := by rw [Finset.sum_const, hJ_card, nsmul_eq_mul]
            _ = ∑ j ∈ J, (Ek n j.1).indicator (fun _ ↦ δ n) t :=
                Finset.sum_congr rfl fun j hj ↦
                  (Set.indicator_of_mem (hJ_mem j hj) (fun _ : α.Elem ↦ δ n)).symm
            _ ≤ ∑ j : Fin (m n + 1), (Ek n j.1).indicator (fun _ ↦ δ n) t :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
                  fun j _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hδ_pos.le) t
        have hK_real : r - 2 ≤ (K : ℝ) := by
          have h1 : (K : ℝ) + 1 = (⌊r⌋₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
          linarith [Nat.lt_floor_add_one r]
        calc |f t| - 2 * δ n = (r - 2) * δ n := by
              dsimp [r]; rw [sub_mul, div_mul_cancel₀ _ hδ_pos.ne']
          _ ≤ (K : ℝ) * δ n := mul_le_mul_of_nonneg_right hK_real hδ_pos.le
          _ ≤ stepF n t := hge_J
    have hlow_lim : Tendsto (fun n ↦ |f t| - 2 * δ n) atTop (𝓝 |f t|) := by
      simpa using (tendsto_const_nhds (x := |f t|)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow
      (Eventually.of_forall hstepF_le)
  have hfn_meas (n : ℕ) : Measurable (fun t ↦ ENNReal.ofReal (sx n t * stepF n t)) :=
    ENNReal.measurable_ofReal.comp ((sx n).measurable.mul (hstepF_m n))
  have hfn_lim (t : α.Elem) :
      ENNReal.ofReal |BanachFunctionSpace.toL0 x t * f t| ≤
        Filter.liminf (fun n ↦ ENNReal.ofReal (sx n t * stepF n t)) atTop := by
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (sx n t * stepF n t)) atTop
        (𝓝 (ENNReal.ofReal (|BanachFunctionSpace.toL0 x t| * |f t|))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hsx_lim t).mul (hstepF_lim t))
    rw [abs_mul]
    exact ht.liminf_eq.symm.le
  calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * f t| ∂α.measure
      ≤ ∫⁻ t, Filter.liminf (fun n ↦ ENNReal.ofReal (sx n t * stepF n t)) atTop ∂α.measure :=
        lintegral_mono hfn_lim
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ t, ENNReal.ofReal (sx n t * stepF n t) ∂α.measure) atTop :=
        lintegral_liminf_le hfn_meas
    _ ≤ associateENorm α E g :=
        (Filter.liminf_le_liminf (Eventually.of_forall hstep_bound)).trans_eq (liminf_const _)

/-- For a symmetric Banach function space $E$ on $I$, equimeasurable functions in $L^0(I)$ have
equal associate gauge. -/
theorem associateENorm_eq_of_areEquimeasurable {α : IntervalEndpoint} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    {f g : α.Elem →ₘ[α.measure] ℝ} (hfg : AreEquimeasurable α f g) :
    associateENorm α E f = associateENorm α E g :=
  le_antisymm (associateENorm_le_of_areEquimeasurable hfg)
    (associateENorm_le_of_areEquimeasurable
      ((areEquimeasurable_def α g f).mpr ((areEquimeasurable_def α f g).mp hfg).symm))

/-- Every associate space $E'$ of a symmetric Banach function space $E$ on $I = [0, \alpha)$ is
symmetric (rearrangement-invariant). -/
theorem isSymmetricSpace_of_isAssociateSpace {α : IntervalEndpoint} {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E']
    (hAssoc : IsAssociateSpace α E E') : IsSymmetricSpace α E' where
  mem_and_norm_eq_of_equimeasurable f y hfy := by
    have heq : associateENorm α E f = associateENorm α E (BanachFunctionSpace.toL0 y) :=
      associateENorm_eq_of_areEquimeasurable hfy
    have hlt : associateENorm α E f < ⊤ := heq.trans_lt ((hAssoc.1 _).mp ⟨y, rfl⟩)
    obtain ⟨z, hz⟩ := (hAssoc.1 f).mpr hlt
    refine ⟨z, hz, ?_⟩
    have hnorm : ENNReal.ofReal ‖z‖ = ENNReal.ofReal ‖y‖ := by
      rw [hAssoc.2 z, hz, heq, ← hAssoc.2 y]
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using congrArg ENNReal.toReal hnorm

/-- The canonical associate space `AssociateSpace α E` of a symmetric Banach function space $E$ on
$I = [0, \alpha)$ is symmetric. -/
instance instIsSymmetricSpaceAssociateSpace (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] :
    IsSymmetricSpace α (AssociateSpace α E) :=
  isSymmetricSpace_of_isAssociateSpace (isAssociateSpace_associateSpace α E)

end AssociateSymmetric

end Papers.arxiv_2112_00349
