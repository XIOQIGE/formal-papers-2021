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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2110_11120.Defs
public import TauCeti.MeasureTheory.Integral.Circle.Haar

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Topology.TietzeExtension

/-!
# Structural Foundations for Abelian JB*-Triples (`arXiv:2110.11120`, Section 3)

Foundational topological and analytic structure for principal `𝕋`-bundles `X` and the spaces
`C₀ᵀ(X)` from Section 3 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new
solutions to Tingley's problem for function algebras* (`arXiv:2110.11120`), proved under standard
Lean axioms:

1. Principal `𝕋`-bundles `X` (Hausdorffness, local compactness, free continuous `Circle`-action)
   and norm/triple-product closure of `C₀ᵀ(X)`.
2. Contractive `𝕋`-averaging projection `circleAvgCLM : C₀(X, ℂ) →L[ℂ] C₀ᵀ(X)`.
3. Urysohn-type separation (`urysohn_circleZeroAtInfty`), orbit separation, compact-orbit
   supported functions (`exists_circleZeroAtInfty_eq_one_supp_orbit`), norm attainment, and
   nonemptiness of evaluation faces `ballFace_nonempty`.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter MeasureTheory Topology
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

/-- Construct an element of `C₀ᵀ(X)` from a continuous `Circle`-equivariant function on a compact
space `X`. -/
noncomputable def circleZeroAtInfty_ofCompact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Circle X] (f : X → ℂ) (hf : Continuous f)
    (heq : ∀ (lam : Circle) (x : X), f (lam • x) = (lam : ℂ) * f x) :
    circleZeroAtInftySubmodule X :=
  ⟨⟨⟨f, hf⟩, by rw [Filter.cocompact_eq_bot]; exact tendsto_bot⟩,
    mem_circleZeroAtInftySubmodule_iff.mpr heq⟩

/-- Evaluation of `circleZeroAtInfty_ofCompact`. -/
@[simp]
theorem circleZeroAtInfty_ofCompact_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Circle X] (f : X → ℂ) (hf : Continuous f)
    (heq : ∀ (lam : Circle) (x : X), f (lam • x) = (lam : ℂ) * f x) (x : X) :
    (circleZeroAtInfty_ofCompact f hf heq : C₀(X, ℂ)) x = f x := by
  simp [circleZeroAtInfty_ofCompact]

/-- Rescaling a nonzero vector in a real normed space produces a vector of norm at most `1`. -/
theorem norm_inv_smul_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : ‖x‖ ≠ 0) : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hx]

/-! ### 1. Principal `𝕋`-bundle topological & algebraic properties -/

section PrincipalBundle

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Every principal `𝕋`-bundle in a Hausdorff topological vector space is Hausdorff. -/
theorem IsPrincipalCircleBundle.t2Space [T2Space E] {X : Set E}
    (_hX : IsPrincipalCircleBundle X) : T2Space X := inferInstance

/-- Every principal `𝕋`-bundle `X` in a Hausdorff topological vector space is locally compact,
since `X` is homeomorphic to the open complement of `{0}` in the compact Hausdorff space
`X ∪ {0}`. -/
theorem IsPrincipalCircleBundle.locallyCompactSpace [T2Space E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) : LocallyCompactSpace X := by
  obtain ⟨hX0, hXK, _⟩ := (isPrincipalCircleBundle_def X).mp hX
  let K : Set E := insert (0 : E) X; have : CompactSpace K := isCompact_iff_compactSpace.mp hXK
  let z₀ : K := ⟨0, Set.mem_insert (0 : E) X⟩; let U : Set K := {y : K | y ≠ z₀}
  let e : X ≃ₜ U :=
    { toFun := fun x ↦ ⟨⟨(x : E), Set.mem_insert_of_mem (0 : E) x.2⟩, fun h ↦ by
        have hx0 : (x : E) = 0 := congrArg Subtype.val h
        exact hX0 (hx0 ▸ x.2)⟩
      invFun := fun u ↦ ⟨(u.1 : E),
        (Set.mem_insert_iff.mp u.1.2).resolve_left fun h0 ↦ u.2 (Subtype.ext h0)⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  exact ((isOpen_ne : IsOpen U).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding).locallyCompactSpace

/-- A principal `𝕋`-bundle carries a canonical `MulAction Circle X` by restriction of scalar
multiplication on `E`. -/
@[expose, instance_reducible]
def IsPrincipalCircleBundle.mulActionCircle {X : Set E}
    (hX : IsPrincipalCircleBundle X) : MulAction Circle X where
  smul lam x := ⟨(lam : ℂ) • (x : E), ((isPrincipalCircleBundle_def X).mp hX).2.2 lam x.2⟩
  one_smul x := Subtype.ext (one_smul ℂ (x : E))
  mul_smul lam mu x := Subtype.ext (mul_smul (lam : ℂ) (mu : ℂ) (x : E))

@[simp]
theorem IsPrincipalCircleBundle.coe_smul {X : Set E}
    (hX : IsPrincipalCircleBundle X) (lam : Circle) (x : X) :
    ((@HSMul.hSMul Circle X X (@instHSMul Circle X hX.mulActionCircle.toSMul) lam x : X) : E) =
      (lam : ℂ) • (x : E) :=
  rfl

/-- Scalar multiplication by `Circle` on a principal `𝕋`-bundle is jointly continuous when `E`
has continuous scalar multiplication by `ℂ`. -/
theorem IsPrincipalCircleBundle.continuousSMulCircle [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) :
    @ContinuousSMul Circle X hX.mulActionCircle.toSMul inferInstance inferInstance :=
  @ContinuousSMul.mk Circle X hX.mulActionCircle.toSMul inferInstance inferInstance
    (Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_fst : Continuous fun p : Circle × X ↦ p.1)).smul
        (continuous_subtype_val.comp (continuous_snd : Continuous fun p : Circle × X ↦ p.2)))
      (fun p ↦ ((isPrincipalCircleBundle_def X).mp hX).2.2 p.1 p.2.2))

/-- On a principal `𝕋`-bundle `X`, the `𝕋`-action is free: `lam • x = mu • x ↔ lam = mu` for all
`x ∈ X`. -/
theorem IsPrincipalCircleBundle.smul_eq_iff {X : Set E}
    (hX : IsPrincipalCircleBundle X) {x : E} (hx : x ∈ X) {lam mu : Circle} :
    (lam : ℂ) • x = (mu : ℂ) • x ↔ lam = mu := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hx0 : x ≠ 0 := fun h0 ↦ ((isPrincipalCircleBundle_def X).mp hX).1 (h0 ▸ hx)
  have hsub : ((lam : ℂ) - (mu : ℂ)) • x = 0 := by rw [sub_smul (R := ℂ), sub_eq_zero]; exact h
  exact (smul_eq_zero.mp hsub).elim (fun hc ↦ Subtype.ext (sub_eq_zero.mp hc)) (absurd · hx0)

/-- Subtype version of `IsPrincipalCircleBundle.smul_eq_iff`. -/
theorem IsPrincipalCircleBundle.subtype_smul_eq_iff {X : Set E}
    (hX : IsPrincipalCircleBundle X) (x : X) {lam mu : Circle} :
    @HSMul.hSMul Circle X X (@instHSMul Circle X hX.mulActionCircle.toSMul) lam x =
      @HSMul.hSMul Circle X X (@instHSMul Circle X hX.mulActionCircle.toSMul) mu x ↔
      lam = mu :=
  ⟨fun h ↦ (hX.smul_eq_iff x.2).mp (congrArg Subtype.val h), fun h ↦ by rw [h]⟩

/-- The unit circle `Metric.sphere (0 : ℂ) 1 ⊆ ℂ` is a principal `𝕋`-bundle. -/
theorem isPrincipalCircleBundle_sphere_one :
    IsPrincipalCircleBundle (Metric.sphere (0 : ℂ) 1) := by
  rw [isPrincipalCircleBundle_def]; refine ⟨by simp, ((isCompact_singleton (x := (0 : ℂ))).union
      (isCompact_sphere (0 : ℂ) 1)).of_isClosed_subset
    ((isClosed_singleton (x := (0 : ℂ))).union Metric.isClosed_sphere) (fun z hz ↦ ?_),
    fun lam z hz ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
      Metric.mem_sphere, dist_zero_right] at hz ⊢; exact hz
  · simp only [mem_sphere_zero_iff_norm, smul_eq_mul, norm_mul,
      Circle.norm_coe, one_mul] at hz ⊢; exact hz

end PrincipalBundle

section CircleZeroAtInftyProps

/-- `C₀ᵀ(X)` is norm-closed in `C₀(X, ℂ)`. -/
theorem isClosed_circleZeroAtInftySubmodule (X : Type*) [TopologicalSpace X] [MulAction Circle X] :
    IsClosed (circleZeroAtInftySubmodule X : Set C₀(X, ℂ)) := by
  rw [show (C0T X : Set C₀(X, ℂ)) =
      ⋂ (lam : Circle) (t : X), {a : C₀(X, ℂ) | a (lam • t) = (lam : ℂ) * a t} by
    ext a; simp [mem_circleZeroAtInftySubmodule_iff]]
  have hev (y : X) : Continuous (fun a : C₀(X, ℂ) ↦ a y) :=
    (ZeroAtInftyContinuousMap.evalCLM (β := ℂ) ℂ y).continuous.congr
      fun a ↦ ZeroAtInftyContinuousMap.evalCLM_apply ℂ y a
  exact isClosed_iInter fun lam ↦ isClosed_iInter fun t ↦
    isClosed_eq (hev (lam • t)) (continuous_const.mul (hev t))

/-- `C₀ᵀ(X)` is a complete normed space (Banach space). -/
instance instCompleteSpaceCircleZeroAtInftySubmodule (X : Type*) [TopologicalSpace X]
    [MulAction Circle X] : CompleteSpace (circleZeroAtInftySubmodule X) :=
  (isClosed_circleZeroAtInftySubmodule X).completeSpace_coe

/-- `C₀ᵀ(X)` is closed under the Jordan triple product `{a, b, c} = a * star b * c`. -/
theorem tripleProd_mem_circleZeroAtInftySubmodule {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] {a b c : C₀(X, ℂ)}
    (ha : a ∈ circleZeroAtInftySubmodule X) (hb : b ∈ circleZeroAtInftySubmodule X)
    (hc : c ∈ circleZeroAtInftySubmodule X) :
    tripleProd a b c ∈ circleZeroAtInftySubmodule X := by
  rw [mem_circleZeroAtInftySubmodule_iff] at ha hb hc ⊢; intro lam t
  rw [tripleProd_apply, tripleProd_apply, ha lam t, hb lam t, hc lam t, star_mul]
  have hunit : (lam : ℂ) * star (lam : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one]
  calc (lam : ℂ) * a t * (star (b t) * star (lam : ℂ)) * ((lam : ℂ) * c t)
        = ((lam : ℂ) * star (lam : ℂ)) * ((lam : ℂ) * (a t * star (b t) * c t)) := by ring
    _ = (lam : ℂ) * (a t * star (b t) * c t) := by rw [hunit, one_mul]

/-- `C₀ᵀ(X)` is closed under all odd triple powers `a^{[2n+1]}`. -/
theorem tripleOddPow_mem_circleZeroAtInftySubmodule {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] {a : C₀(X, ℂ)}
    (ha : a ∈ circleZeroAtInftySubmodule X) (n : ℕ) :
    tripleOddPow a n ∈ circleZeroAtInftySubmodule X := by
  induction n with
  | zero => exact ha
  | succ n ih => exact tripleProd_mem_circleZeroAtInftySubmodule ha ha ih

/-- Any nonzero function in `C₀(X, ℂ)` attains its supremum norm on `X`. -/
theorem exists_norm_eq_of_ne_zero_zeroAtInfty {X : Type*} [TopologicalSpace X]
    {f : C₀(X, ℂ)} (hf : f ≠ 0) : ∃ x : X, ‖f x‖ = ‖f‖ := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let K : Set X := {x : X | ‖f‖ / 2 ≤ ‖f x‖}
  have hKcomp : IsCompact K := by
    rcases Filter.mem_cocompact.mp
        (ZeroAtInftyContinuousMapClass.zero_at_infty f (Metric.ball_mem_nhds 0 (half_pos hpos)))
        with ⟨C, hCc, hCs⟩
    refine hCc.of_isClosed_subset
      (isClosed_le continuous_const (map_continuous f).norm) fun x (hx : ‖f‖ / 2 ≤ ‖f x‖) ↦ ?_
    by_contra hxn
    have hb : ‖f x‖ < ‖f‖ / 2 := by simpa [dist_zero_right] using hCs hxn
    linarith
  have hKne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : ‖f‖ ≤ ‖f‖ / 2 := (ZeroAtInftyContinuousMap.norm_le (half_pos hpos).le).mpr
      fun x ↦ le_of_lt (not_le.mp (by simp [hemp] : x ∉ K))
    linarith
  obtain ⟨x, hxK, hxmax⟩ := hKcomp.exists_isMaxOn hKne (map_continuous f).norm.continuousOn
  refine ⟨x, le_antisymm (ZeroAtInftyContinuousMap.norm_coe_le_norm f x) ?_⟩
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (f x))).mpr fun y ↦ ?_
  exact if hy : y ∈ K then hxmax hy else (not_le.mp hy).le.trans hxK

end CircleZeroAtInftyProps

/-! ### 2. `𝕋`-averaging contractive projection `π_𝕋` -/

section CircleAverage

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def circleAvgRaw {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C₀(X, ℂ)) (t : X) : ℂ :=
  ∫ θ : AddCircle (2 * Real.pi),
    (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t) ∂AddCircle.haarAddCircle

private lemma circleAvgRaw_integrand_continuous {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] (a : C₀(X, ℂ)) (t : X) :
    Continuous fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t) :=
  ((continuous_subtype_val.comp AddCircle.continuous_toCircle).inv₀ fun θ ↦
    (AddCircle.toCircle θ).coe_ne_zero).mul
      ((map_continuous a).comp (AddCircle.continuous_toCircle.smul continuous_const))

private lemma norm_circleAvgRaw_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C₀(X, ℂ)) (t : X) : ‖circleAvgRaw a t‖ ≤ ‖a‖ := by
  have hle : ‖circleAvgRaw a t‖ ≤ ‖a‖ * AddCircle.haarAddCircle.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all AddCircle.haarAddCircle fun θ ↦ by
      rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm a _)
  simpa [MeasureTheory.probReal_univ] using hle

private lemma continuous_circleAvgRaw {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (a : C₀(X, ℂ)) : Continuous (circleAvgRaw a) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let F : AddCircle (2 * Real.pi) × X → ℂ :=
    fun p ↦ (AddCircle.toCircle p.1 : ℂ)⁻¹ * a (AddCircle.toCircle p.1 • p.2)
  have hF_cont : Continuous F :=
    ((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).inv₀
      fun p ↦ (AddCircle.toCircle p.1).coe_ne_zero).mul
      ((map_continuous a).comp
        ((AddCircle.continuous_toCircle.comp continuous_fst).smul continuous_snd))
  have hnbd (θ : AddCircle (2 * Real.pi)) :
      ∃ (U : Set (AddCircle (2 * Real.pi))) (V : Set X), IsOpen U ∧ IsOpen V ∧
        θ ∈ U ∧ t₀ ∈ V ∧ ∀ p ∈ U ×ˢ V, dist (F p) (F (θ, t₀)) < ε / 4 := by
    have hpre := hF_cont.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (F (θ, t₀)) (div_pos hε zero_lt_four))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre; obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hpre
    obtain ⟨U, hU_sub, hU_open, hθU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨V, hV_sub, hV_open, ht₀V⟩ := mem_nhds_iff.mp hV₀
    exact ⟨U, V, hU_open, hV_open, hθU, ht₀V,
      fun p hp ↦ Metric.mem_ball.mp (hsub (Set.prod_mono hU_sub hV_sub hp))⟩
  choose U V hU_open hV_open hθU ht₀V hUV_dist using hnbd; obtain ⟨s, hs_cov⟩ :=
    isCompact_univ.elim_nhds_subcover U (fun θ _ ↦ (hU_open θ).mem_nhds (hθU θ))
  refine Filter.mem_of_superset ((isOpen_biInter_finset (s := s) fun θ _ ↦ hV_open θ).mem_nhds
    (Set.mem_iInter₂.mpr fun θ _ ↦ ht₀V θ)) fun t htW ↦ ?_
  change dist (circleAvgRaw a t) (circleAvgRaw a t₀) < ε
  rw [dist_eq_norm, show circleAvgRaw a t - circleAvgRaw a t₀ =
      ∫ θ : AddCircle (2 * Real.pi), (F (θ, t) - F (θ, t₀)) ∂AddCircle.haarAddCircle from
    (MeasureTheory.integral_sub
      ((circleAvgRaw_integrand_continuous a t).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((circleAvgRaw_integrand_continuous a t₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm]
  have hpt (θ : AddCircle (2 * Real.pi)) : ‖F (θ, t) - F (θ, t₀)‖ ≤ ε / 2 := by
    obtain ⟨θᵢ, hθᵢ_s, hθ_U⟩ := Set.mem_iUnion₂.mp (hs_cov.2 (Set.mem_univ θ))
    rw [← dist_eq_norm]; linarith [dist_triangle_right (F (θ, t)) (F (θ, t₀)) (F (θᵢ, t₀)),
      hUV_dist θᵢ (θ, t) ⟨hθ_U, Set.mem_iInter₂.mp htW θᵢ hθᵢ_s⟩,
      hUV_dist θᵢ (θ, t₀) ⟨hθ_U, ht₀V θᵢ⟩]
  have hle := norm_integral_le_of_norm_le_const (ae_of_all AddCircle.haarAddCircle hpt)
  rw [MeasureTheory.probReal_univ, mul_one] at hle; exact hle.trans_lt (half_lt_self hε)

private lemma tendsto_cocompact_circleAvgRaw {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] (a : C₀(X, ℂ)) :
    Tendsto (circleAvgRaw a) (cocompact X) (𝓝 0) := by
  rw [Filter.hasBasis_cocompact.tendsto_iff (Metric.nhds_basis_ball (x := (0 : ℂ)))]; intro ε hε
  obtain ⟨K, hK_comp, hK_bound⟩ :=
    (Filter.hasBasis_cocompact.tendsto_iff (Metric.nhds_basis_ball (x := (0 : ℂ)))).mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty a) (ε / 2) (half_pos hε)
  refine ⟨(fun p : AddCircle (2 * Real.pi) × X ↦ (AddCircle.toCircle p.1)⁻¹ • p.2) ''
    (Set.univ ×ˢ K), (isCompact_univ.prod hK_comp).image
      (((AddCircle.continuous_toCircle.comp continuous_fst).inv).smul continuous_snd),
    fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]; have hpt (θ : AddCircle (2 * Real.pi)) :
      ‖(AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t)‖ ≤ ε / 2 := by
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact (mem_ball_zero_iff.mp (hK_bound _ fun hmemK ↦
      ht ⟨(θ, AddCircle.toCircle θ • t), ⟨Set.mem_univ θ, hmemK⟩, inv_smul_smul _ _⟩)).le
  have hle := norm_integral_le_of_norm_le_const (ae_of_all AddCircle.haarAddCircle hpt)
  rw [MeasureTheory.probReal_univ, mul_one] at hle; exact hle.trans_lt (half_lt_self hε)

private lemma circleAvgRaw_equivariant {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C₀(X, ℂ)) (lam : Circle) (t : X) :
    circleAvgRaw a (lam • t) = (lam : ℂ) * circleAvgRaw a t := by
  let θ₀ : AddCircle (2 * Real.pi) := (Complex.arg (lam : ℂ) : AddCircle (2 * Real.pi))
  have hθ₀ : AddCircle.toCircle θ₀ = lam :=
    Subtype.ext (AddCircle.toCircle_arg_of_mem_sphere (by simp [Circle.norm_coe]))
  have hshift (θ : AddCircle (2 * Real.pi)) :
      (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • (lam • t)) =
        (lam : ℂ) * ((AddCircle.toCircle (θ + θ₀) : ℂ)⁻¹ *
          a (AddCircle.toCircle (θ + θ₀) • t)) := by
    rw [← hθ₀, AddCircle.toCircle_add, mul_smul, Circle.coe_mul, mul_inv]
    have hne : (AddCircle.toCircle θ₀ : ℂ) ≠ 0 := (AddCircle.toCircle θ₀).coe_ne_zero
    calc (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • (AddCircle.toCircle θ₀ • t))
          = ((AddCircle.toCircle θ₀ : ℂ) * (AddCircle.toCircle θ₀ : ℂ)⁻¹) *
              ((AddCircle.toCircle θ : ℂ)⁻¹ *
                a (AddCircle.toCircle θ • (AddCircle.toCircle θ₀ • t))) := by
            rw [mul_inv_cancel₀ hne, one_mul]
      _ = _ := by ring
  simp_rw [circleAvgRaw, hshift]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add_right_eq_self
    (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t)) θ₀]

/-- The `𝕋`-averaging contractive projection `π_𝕋 : C₀(X, ℂ) →L[ℂ] C₀ᵀ(X)` defined by
`(π_𝕋 a)(t) = ∫_{θ ∈ AddCircle (2π)} (toCircle θ)⁻¹ * a (toCircle θ • t) dμ(θ)`. -/
noncomputable def circleAvgCLM (X : Type*) [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] :
    C₀(X, ℂ) →L[ℂ] circleZeroAtInftySubmodule X :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        ⟨⟨⟨circleAvgRaw a, continuous_circleAvgRaw a⟩, tendsto_cocompact_circleAvgRaw a⟩,
          mem_circleZeroAtInftySubmodule_iff.mpr fun lam t ↦ circleAvgRaw_equivariant a lam t⟩
      map_add' := fun a b ↦ by
        ext t; change circleAvgRaw (a + b) t = circleAvgRaw a t + circleAvgRaw b t
        simp only [circleAvgRaw, add_apply, mul_add]; exact MeasureTheory.integral_add
          ((circleAvgRaw_integrand_continuous a t).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((circleAvgRaw_integrand_continuous b t).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c a ↦ by
        ext t; change circleAvgRaw (c • a) t = c * circleAvgRaw a t
        simp only [circleAvgRaw, smul_apply, smul_eq_mul]
        have hmul (θ : AddCircle (2 * Real.pi)) :
            (AddCircle.toCircle θ : ℂ)⁻¹ * (c * a (AddCircle.toCircle θ • t)) =
              c * ((AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t)) := by ring
        simp_rw [hmul]; exact MeasureTheory.integral_const_mul c _ }
    1 (fun a ↦ by rw [one_mul]; exact norm_c0t_le (norm_nonneg a) (norm_circleAvgRaw_le a))

/-- Pointwise evaluation formula for `circleAvgCLM`. -/
theorem circleAvgCLM_apply {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] (a : C₀(X, ℂ)) (t : X) :
    (circleAvgCLM X a : C₀(X, ℂ)) t = ∫ θ : AddCircle (2 * Real.pi),
        (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t) ∂AddCircle.haarAddCircle := by
  simp [circleAvgCLM, circleAvgRaw]

/-- `circleAvgCLM X` is a contraction (`‖π_𝕋‖ ≤ 1`). -/
theorem opNorm_circleAvgCLM_le_one (X : Type*) [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] :
    ‖circleAvgCLM X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]; exact norm_c0t_le (norm_nonneg a) (norm_circleAvgRaw_le a)

/-- `circleAvgCLM X` acts as the identity on `C₀ᵀ(X)`. -/
theorem circleAvgCLM_apply_of_mem {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X]
    {a : C₀(X, ℂ)} (ha : a ∈ circleZeroAtInftySubmodule X) :
    circleAvgCLM X a = ⟨a, ha⟩ := by
  ext t; rw [circleAvgCLM_apply]; have hconst (θ : AddCircle (2 * Real.pi)) :
      (AddCircle.toCircle θ : ℂ)⁻¹ * a (AddCircle.toCircle θ • t) = a t := by
    rw [mem_circleZeroAtInftySubmodule_iff.mp ha, ← mul_assoc,
      inv_mul_cancel₀ (AddCircle.toCircle θ).coe_ne_zero, one_mul]
  simp_rw [hconst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

end CircleAverage

/-! ### 3. Urysohn's type lemma for `C₀ᵀ(X)` -/

section UrysohnCircle

variable {X : Type*} [TopologicalSpace X] [MulAction Circle X]

/-- Radial retraction `z ↦ z / max(1, ‖z‖)` of `ℂ` onto the closed unit disk. -/
noncomputable def radialUnitProj (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (‖z‖⁻¹ : ℝ) • z

/-- `radialUnitProj` is continuous on `ℂ`. -/
theorem continuous_radialUnitProj : Continuous radialUnitProj := by
  have hunion : {w : ℂ | ‖w‖ ≤ 1} ∪ {w : ℂ | 1 ≤ ‖w‖} = Set.univ := by ext z; simp [le_total ‖z‖ 1]
  refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
    (continuousOn_id.congr fun z (hz : ‖z‖ ≤ 1) ↦ by simp [radialUnitProj, hz])
    (((continuous_norm.continuousOn.inv₀ fun z (hz : 1 ≤ ‖z‖) ↦ by linarith).smul
      continuousOn_id).congr fun z (hz : 1 ≤ ‖z‖) ↦ by
        unfold radialUnitProj; split_ifs with hle; · simp [le_antisymm hle hz]
        · rfl)
    (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm))

/-- `radialUnitProj z` has norm at most `1`. -/
theorem norm_radialUnitProj_le_one (z : ℂ) : ‖radialUnitProj z‖ ≤ 1 := by
  unfold radialUnitProj; split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := lt_trans zero_lt_one (not_le.mp h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- `radialUnitProj` acts as the identity on the closed unit disk. -/
theorem radialUnitProj_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : radialUnitProj z = z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- `radialUnitProj` is `Circle`-equivariant. -/
theorem radialUnitProj_circle_mul (lam : Circle) (z : ℂ) :
    radialUnitProj ((lam : ℂ) * z) = (lam : ℂ) * radialUnitProj z := by
  have hnorm : ‖(lam : ℂ) * z‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  unfold radialUnitProj; rw [hnorm]; split_ifs
  · rfl
  · rw [Complex.real_smul, Complex.real_smul]; ring

/-- Existence of a `𝕋`-invariant precompact open neighborhood `W ⊆ K ⊆ U` around `t₀` inside a
`𝕋`-invariant open set `U`. -/
theorem exists_circleInvariant_nhd_between [LocallyCompactSpace X] [T2Space X]
    [ContinuousSMul Circle X] {t₀ : X} {U : Set X} (hU : IsOpen U)
    (ht₀ : t₀ ∈ U) (hU_inv : ∀ (lam : Circle) {t : X}, t ∈ U → lam • t ∈ U) :
    ∃ (W K : Set X), IsOpen W ∧ t₀ ∈ W ∧
      (∀ (lam : Circle) {t : X}, t ∈ W → lam • t ∈ W) ∧ IsCompact K ∧ W ⊆ K ∧ K ⊆ U := by
  obtain ⟨C₀, hC₀_comp, horb_int, hC₀_U⟩ := exists_compact_between (isCompact_range
      (continuous_id.smul continuous_const : Continuous fun lam : Circle ↦ lam • t₀))
    hU (by rintro _ ⟨lam, rfl⟩; exact hU_inv lam ht₀)
  let W : Set X := {x : X | ∀ lam : Circle, lam • x ∈ interior C₀}
  let K : Set X := {x : X | ∀ lam : Circle, lam • x ∈ C₀}; have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; intro x hx; obtain ⟨_, v, _, hv_open, hu_univ, hxv, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton
        (isOpen_interior.preimage continuous_smul) (by rintro ⟨lam, y⟩ ⟨_, rfl⟩; exact hx lam)
    exact Filter.mem_of_superset (hv_open.mem_nhds (hxv rfl)) fun y hy lam ↦
      huv (Set.mk_mem_prod (hu_univ (Set.mem_univ lam)) hy)
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ lam : Circle, (fun x : X ↦ lam • x) ⁻¹' C₀ by ext x; simp [K]]
    exact isClosed_iInter fun lam ↦ hC₀_comp.isClosed.preimage (continuous_const_smul lam)
  have hK_sub_C₀ : K ⊆ C₀ := fun x hx ↦ by simpa using hx 1
  exact ⟨W, K, hW_open, fun lam ↦ horb_int ⟨lam, rfl⟩,
    fun lam t ht mu ↦ by rw [← mul_smul]; exact ht (mu * lam),
    hC₀_comp.of_isClosed_subset hK_closed hK_sub_C₀,
    fun x hx lam ↦ interior_subset (hx lam), hK_sub_C₀.trans hC₀_U⟩

/-- **Urysohn's type lemma for `C₀ᵀ(X)`** (`Remark \ref{r Urysohn's type lemma}`, `[Ol74]`):
given `t₀ ∈ X` with free `𝕋`-orbit and a `𝕋`-invariant open neighborhood `W` of `t₀` contained
in a compact set `K`, there exists `h ∈ C₀ᵀ(X)` with `‖h‖ ≤ 1`, `h(t₀) = 1`, and `h = 0` outside
`W`. -/
theorem urysohn_circleZeroAtInfty [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X]
    {t₀ : X} (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    {W K : Set X} (hW_open : IsOpen W) (ht₀W : t₀ ∈ W)
    (hW_inv : ∀ (lam : Circle) {t : X}, t ∈ W → lam • t ∈ W)
    (hK_comp : IsCompact K) (hWK : W ⊆ K) :
    ∃ h : circleZeroAtInftySubmodule X,
      ‖h‖ ≤ 1 ∧ (h : C₀(X, ℂ)) t₀ = 1 ∧ ∀ t ∉ W, (h : C₀(X, ℂ)) t = 0 := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let orb : Set X := MulAction.orbit Circle t₀
  have horb_cont : Continuous fun lam : Circle ↦ lam • t₀ := continuous_id.smul continuous_const
  have horb_comp : IsCompact orb := isCompact_range horb_cont
  have horb_sub_W : orb ⊆ W := by rintro _ ⟨lam, rfl⟩; exact hW_inv lam ht₀W
  let orbK : Set K := Subtype.val ⁻¹' orb; let bdK : Set K := Subtype.val ⁻¹' Wᶜ
  have horbK_closed : IsClosed orbK := horb_comp.isClosed.preimage continuous_subtype_val
  have hbdK_closed : IsClosed bdK := hW_open.isClosed_compl.preimage continuous_subtype_val
  let SK : Set K := orbK ∪ bdK
  have hSK_emb : Topology.IsClosedEmbedding (Subtype.val : SK → K) :=
    (horbK_closed.union hbdK_closed).isClosedEmbedding_subtypeVal
  let orbMap : Circle → orb := fun lam ↦ ⟨lam • t₀, ⟨lam, rfl⟩⟩
  have horbMap_bij : Function.Bijective orbMap := by
    refine ⟨fun lam mu h ↦ ?_, fun ⟨_, ⟨lam, rfl⟩⟩ ↦ ⟨lam, rfl⟩⟩
    have h1 : lam • t₀ = mu • t₀ := congrArg Subtype.val h
    have h2 := hfree (mu⁻¹ * lam) (by rw [mul_smul, h1, inv_smul_smul])
    calc lam = mu * (mu⁻¹ * lam) := by group
      _ = mu := by rw [h2, mul_one]
  let orbHomeo : Circle ≃ₜ orb :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective orbMap horbMap_bij)
      (horb_cont.subtype_mk _)
  let g₀ : SK → ℂ := fun y ↦
    if hy : ((y : K) : X) ∈ orb then (orbHomeo.symm ⟨((y : K) : X), hy⟩ : ℂ) else 0
  have hg₀_cont : Continuous g₀ := by
    have hS_union :
        (Subtype.val ⁻¹' orbK : Set SK) ∪ (Subtype.val ⁻¹' bdK : Set SK) = Set.univ := by
      ext y; exact iff_of_true y.2 trivial
    refine continuousOn_univ.mp (hS_union ▸ ContinuousOn.union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.congr (f := fun y : (Subtype.val ⁻¹' orbK : Set SK) ↦
            (orbHomeo.symm ⟨(((y : SK) : K) : X), y.2⟩ : ℂ))
          (continuous_subtype_val.comp (orbHomeo.symm.continuous.comp (Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
            fun y ↦ y.2)))
          fun y ↦ by
            change _ = g₀ (y : SK); simp only [g₀]; split_ifs with hnot; · rfl
            · exact absurd y.2 hnot))
      ((continuousOn_const (c := (0 : ℂ))).congr fun y hy ↦ by
        have hnot : ((y : SK) : X) ∉ orb := fun horb ↦ hy (horb_sub_W horb)
        simp only [g₀]; split_ifs; rfl)
      (horbK_closed.preimage continuous_subtype_val) (hbdK_closed.preimage continuous_subtype_val))
  obtain ⟨g₁_re, hg₁_re_ext⟩ :=
    ContinuousMap.exists_extension hSK_emb ⟨fun y ↦ (g₀ y).re, Complex.continuous_re.comp hg₀_cont⟩
  obtain ⟨g₁_im, hg₁_im_ext⟩ :=
    ContinuousMap.exists_extension hSK_emb ⟨fun y ↦ (g₀ y).im, Complex.continuous_im.comp hg₀_cont⟩
  let g₁ : C(K, ℂ) := ⟨fun y ↦ (g₁_re y : ℂ) + Complex.I * (g₁_im y : ℂ),
    (Complex.continuous_ofReal.comp (map_continuous g₁_re)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (map_continuous g₁_im)))⟩
  have hg₁_ext (y : SK) : g₁ (y : K) = g₀ y := by
    change (g₁_re (y : K) : ℂ) + Complex.I * (g₁_im (y : K) : ℂ) = g₀ y
    have hre := DFunLike.congr_fun hg₁_re_ext y
    have him := DFunLike.congr_fun hg₁_im_ext y
    dsimp at hre him
    rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
  let gtilde_fun : X → ℂ := fun x ↦ if hx : x ∈ K then radialUnitProj (g₁ ⟨x, hx⟩) else 0
  have hgtilde_cont : Continuous gtilde_fun := by
    have hKW_union : K ∪ Wᶜ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact if hxW : x ∈ W then Or.inl (hWK hxW) else Or.inr hxW
    refine continuousOn_univ.mp (hKW_union ▸ ContinuousOn.union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_radialUnitProj.comp (map_continuous g₁)).congr fun y ↦ by
          change _ = gtilde_fun (y : X); simp only [gtilde_fun]; split_ifs with hnot; · rfl
          · exact absurd y.2 hnot))
      ((continuousOn_const (c := (0 : ℂ))).congr fun x hxW ↦ by
        simp only [gtilde_fun]; split_ifs with hxK
        · have hnot : x ∉ orb := fun horb ↦ hxW (horb_sub_W horb)
          have hg0 : g₀ ⟨⟨x, hxK⟩, Or.inr hxW⟩ = 0 := by simp only [g₀]; split_ifs; rfl
          rw [hg₁_ext ⟨⟨x, hxK⟩, Or.inr hxW⟩, hg0, radialUnitProj_of_norm_le_one (by simp)]
        · rfl) hK_comp.isClosed hW_open.isClosed_compl)
  have hgtilde_cocomp : Tendsto gtilde_fun (cocompact X) (𝓝 0) := by
    rw [tendsto_nhds]; intro U _ h0U
    refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨K, hK_comp, Set.Subset.rfl⟩)
      fun x (hxK : x ∈ Kᶜ) ↦ ?_
    have h0 : gtilde_fun x = 0 := by
      simp only [gtilde_fun]; split_ifs with h; · exact absurd h hxK
      · rfl
    change gtilde_fun x ∈ U; rwa [h0]
  let gtilde : C₀(X, ℂ) := ⟨⟨gtilde_fun, hgtilde_cont⟩, hgtilde_cocomp⟩
  have hgtilde_norm : ‖gtilde‖ ≤ 1 :=
    (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
      change ‖gtilde_fun x‖ ≤ 1; simp only [gtilde_fun]; split_ifs
      · exact norm_radialUnitProj_le_one _
      · simp
  have hgtilde_orb (lam : Circle) : gtilde (lam • t₀) = (lam : ℂ) := by
    have hmemK : lam • t₀ ∈ K := hWK (horb_sub_W ⟨lam, rfl⟩)
    have hg0 : g₀ ⟨⟨lam • t₀, hmemK⟩, Or.inl ⟨lam, rfl⟩⟩ = (lam : ℂ) := by
      simp only [g₀]; split_ifs with horb
      · exact congrArg Subtype.val (orbHomeo.symm_apply_apply lam)
      · exact absurd ⟨lam, rfl⟩ horb
    change gtilde_fun (lam • t₀) = (lam : ℂ); simp only [gtilde_fun]; split_ifs
    rw [hg₁_ext ⟨⟨lam • t₀, hmemK⟩, Or.inl ⟨lam, rfl⟩⟩, hg0]
    exact radialUnitProj_of_norm_le_one (by simp [Circle.norm_coe])
  have hgtilde_compl (t : X) (htW : t ∉ W) : gtilde t = 0 := by
    change gtilde_fun t = 0; simp only [gtilde_fun]; split_ifs with htK
    · have hnot : t ∉ orb := fun horb ↦ htW (horb_sub_W horb)
      have hg0 : g₀ ⟨⟨t, htK⟩, Or.inr htW⟩ = 0 := by simp only [g₀]; split_ifs; rfl
      rw [hg₁_ext ⟨⟨t, htK⟩, Or.inr htW⟩, hg0, radialUnitProj_of_norm_le_one (by simp)]
    · rfl
  refine ⟨circleAvgCLM X gtilde, (le_trans ((circleAvgCLM X).le_opNorm gtilde)
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_circleAvgCLM_le_one X))).trans hgtilde_norm,
    ?_, fun t htW ↦ ?_⟩
  · rw [circleAvgCLM_apply]
    have hint (θ : AddCircle (2 * Real.pi)) :
        (AddCircle.toCircle θ : ℂ)⁻¹ * gtilde (AddCircle.toCircle θ • t₀) = 1 := by
      rw [hgtilde_orb, inv_mul_cancel₀ (AddCircle.toCircle θ).coe_ne_zero]
    simp_rw [hint, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  · rw [circleAvgCLM_apply]
    have hint (θ : AddCircle (2 * Real.pi)) :
        (AddCircle.toCircle θ : ℂ)⁻¹ * gtilde (AddCircle.toCircle θ • t) = 0 := by
      have hnotW : AddCircle.toCircle θ • t ∉ W := fun hmem ↦
        htW (by simpa [inv_smul_smul] using hW_inv (AddCircle.toCircle θ)⁻¹ hmem)
      rw [hgtilde_compl _ hnotW, mul_zero]
    simp_rw [hint, MeasureTheory.integral_zero]

/-- Orbit separation in `C₀ᵀ(X)`: if `t₀` has free `𝕋`-orbit and `t₁ ∉ 𝕋 t₀`, there exists
`h ∈ C₀ᵀ(X)` with `‖h‖ = 1`, `h(t₀) = 1`, and `h(t₁) = 0`. -/
theorem exists_circleZeroAtInfty_apply_eq_one_apply_eq_zero
    [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X] {t₀ t₁ : X}
    (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    (ht₁ : t₁ ∉ MulAction.orbit Circle t₀) :
    ∃ h : circleZeroAtInftySubmodule X,
      ‖h‖ = 1 ∧ (h : C₀(X, ℂ)) t₀ = 1 ∧ (h : C₀(X, ℂ)) t₁ = 0 := by
  have horb₁_comp : IsCompact (MulAction.orbit Circle t₁) :=
    isCompact_range (continuous_id.smul continuous_const)
  have ht₀_not_orb₁ : t₀ ∈ (MulAction.orbit Circle t₁)ᶜ := fun ⟨lam, hlam⟩ ↦
    ht₁ ⟨lam⁻¹, by dsimp at hlam ⊢; rw [← hlam, inv_smul_smul]⟩
  have hU_inv : ∀ (lam : Circle) {t : X},
      t ∈ (MulAction.orbit Circle t₁)ᶜ → lam • t ∈ (MulAction.orbit Circle t₁)ᶜ :=
    fun lam t ht ⟨mu, hmu⟩ ↦
      ht ⟨lam⁻¹ * mu, by dsimp at hmu ⊢; rw [mul_smul, hmu, inv_smul_smul]⟩
  obtain ⟨W, K, hW_open, ht₀W, hW_inv, hK_comp, hWK, hKU⟩ :=
    exists_circleInvariant_nhd_between horb₁_comp.isClosed.isOpen_compl ht₀_not_orb₁ hU_inv
  obtain ⟨h, hh_norm, hht₀, hhW⟩ :=
    urysohn_circleZeroAtInfty hfree hW_open ht₀W hW_inv hK_comp hWK
  refine ⟨h, le_antisymm hh_norm ?_, hht₀, hhW t₁ fun ht₁W ↦ hKU (hWK ht₁W) ⟨1, one_smul _ _⟩⟩
  exact (by rw [hht₀, norm_one] : (1 : ℝ) = ‖h.1 t₀‖).trans_le (norm_apply_le h t₀)

/-- Nonemptiness of the unit-ball evaluation face `F_{t₀, μ}^X` when `t₀` has free `𝕋`-orbit. -/
theorem ballFace_nonempty [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X]
    {t₀ : X} (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1) (mu : Circle) :
    (ballFace X t₀ mu).Nonempty := by
  obtain ⟨W, K, hW_open, ht₀W, hW_inv, hK_comp, hWK, _⟩ :=
    exists_circleInvariant_nhd_between isOpen_univ (Set.mem_univ t₀) (fun _ _ _ ↦ Set.mem_univ _)
  obtain ⟨h, hh_norm, hht₀, _⟩ :=
    urysohn_circleZeroAtInfty hfree hW_open ht₀W hW_inv hK_comp hWK
  refine ⟨(mu : ℂ) • h, mem_ballFace_iff.mpr ⟨?_, by simp [hht₀]⟩⟩
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, one_mul]; exact hh_norm

/-- Existence of a unit-ball element of `C₀ᵀ(X)` taking value `1` at a free-orbit point `t`. -/
theorem ballFace_one_val [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X] {t : X}
    (hf : ∀ lam : Circle, lam • t = t → lam = 1) :
    ∃ h : circleZeroAtInftySubmodule X, ‖h‖ ≤ 1 ∧ (h : C₀(X, ℂ)) t = 1 := by
  obtain ⟨h, hm⟩ := ballFace_nonempty hf 1; obtain ⟨hn, hv⟩ := mem_ballFace_iff.mp hm
  exact ⟨h, mem_closedBall_zero_iff.mp hn, by simpa using hv⟩

/-- When `X` has a point with free `𝕋`-orbit, `C₀ᵀ(X)` is nontrivial. -/
theorem nontrivial_circleZeroAtInfty_of_free [LocallyCompactSpace X] [T2Space X]
    [ContinuousSMul Circle X] {t : X} (hf : ∀ lam : Circle, lam • t = t → lam = 1) :
    Nontrivial (circleZeroAtInftySubmodule X) := by
  obtain ⟨h, _, ht⟩ := ballFace_one_val hf; refine ⟨⟨h, 0, fun h0 ↦ ?_⟩⟩
  rw [h0, ZeroMemClass.coe_zero, zero_apply] at ht; exact zero_ne_one ht

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Existence of `a ∈ C₀ᵀ(X)` with `a(t₀) = 1` supported in the `𝕋`-saturation `𝕋 W` of a
neighborhood `W` of a free-orbit point `t₀`. -/
theorem exists_circleZeroAtInfty_eq_one_supp_orbit
    [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X] {t₀ : X}
    (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    {W : Set X} (hW_open : IsOpen W) (ht₀W : t₀ ∈ W) :
    ∃ a : circleZeroAtInftySubmodule X, (a : C₀(X, ℂ)) t₀ = 1 ∧
      ∀ t : X, (a : C₀(X, ℂ)) t ≠ 0 → ∃ (lam : Circle) (y : X), y ∈ W ∧ t = lam • y := by
  classical
  obtain ⟨C₀, hC₀_comp, ht₀_int, hC₀_W⟩ :=
    exists_compact_between isCompact_singleton hW_open (Set.singleton_subset_iff.mpr ht₀W)
  have : CompactSpace C₀ := isCompact_iff_compactSpace.mp hC₀_comp
  let S_bad : Set Circle := (fun lam : Circle ↦ (lam : ℂ).re) ⁻¹' Set.Iic 0
  have hS_bad_comp : IsCompact S_bad :=
    (isCompact_univ (X := Circle)).of_isClosed_subset
      (isClosed_Iic.preimage
        (Complex.continuous_re.comp (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ))))
      (Set.subset_univ _)
  let C_bad : Set X := Set.image (fun lam : Circle ↦ lam • t₀) S_bad
  have hCbad_comp : IsCompact C_bad := hS_bad_comp.image (continuous_id.smul continuous_const)
  let W₁ : Set X := interior C₀ \ C_bad
  have hW₁_open : IsOpen W₁ := isOpen_interior.sdiff hCbad_comp.isClosed
  have ht₀W₁ : t₀ ∈ W₁ := ⟨ht₀_int (Set.mem_singleton t₀), by
    rintro ⟨lam, hlam_re, hlam⟩; simp [S_bad] at hlam_re
    have h1 := hfree lam hlam; subst h1; norm_num at hlam_re⟩
  have hW₁_C₀ : W₁ ⊆ C₀ := fun x hx ↦ interior_subset hx.1
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed
    (hW₁_open.isClosed_compl.preimage continuous_subtype_val)
    (isClosed_singleton (x := (⟨t₀, hW₁_C₀ ht₀W₁⟩ : C₀)))
    (Set.disjoint_singleton_right.mpr fun h ↦ h ht₀W₁)
  let χf : X → ℂ := fun x ↦ if hx : x ∈ C₀ then (χ ⟨x, hx⟩ : ℂ) else 0
  have hχf_cont : Continuous χf := by
    have hunion : C₀ ∪ W₁ᶜ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact if hx : x ∈ W₁ then Or.inl (hW₁_C₀ hx) else Or.inr hx
    refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.mpr
        ((Complex.continuous_ofReal.comp (map_continuous χ)).congr fun y ↦ by
          change _ = χf (y : X); simp only [χf]; split_ifs with h; · rfl
          · exact absurd y.2 h))
      ((continuousOn_const (c := (0 : ℂ))).congr fun x hxW ↦ by
        simp only [χf]; split_ifs with hxC
        · simp [hχ0 (show (⟨x, hxC⟩ : C₀) ∈ Subtype.val ⁻¹' W₁ᶜ from hxW)]
        · rfl) hC₀_comp.isClosed hW₁_open.isClosed_compl)
  have hχf_cocomp : Tendsto χf (cocompact X) (𝓝 0) := by
    rw [tendsto_nhds]; intro U _ h0U
    refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨C₀, hC₀_comp, Set.Subset.rfl⟩)
      fun x (hxC : x ∈ C₀ᶜ) ↦ ?_
    have h0 : χf x = 0 := by
      simp only [χf]; split_ifs with h
      · exact absurd h hxC
      · rfl
    change χf x ∈ U; rwa [h0]
  let χc : C₀(X, ℂ) := ⟨⟨χf, hχf_cont⟩, hχf_cocomp⟩; let b := circleAvgCLM X χc
  let g_re : AddCircle (2 * Real.pi) → ℝ :=
    fun θ ↦ ((AddCircle.toCircle θ : ℂ)⁻¹ * χf (AddCircle.toCircle θ • t₀)).re
  have hg_cont : Continuous g_re := Complex.continuous_re.comp
    (((continuous_subtype_val.comp AddCircle.continuous_toCircle).inv₀ fun θ ↦
      (AddCircle.toCircle θ).coe_ne_zero).mul
      (hχf_cont.comp (AddCircle.continuous_toCircle.smul continuous_const)))
  have hre_nonneg (z : ℂ) (r : ℝ) (hz : 0 < z.re) (hr : 0 ≤ r) : 0 ≤ (z⁻¹ * (r : ℂ)).re := by
    simp only [Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_nonneg (div_nonneg hz.le (Complex.normSq_nonneg z)) hr
  have hg_nonneg : 0 ≤ g_re := fun θ ↦ by
    dsimp [g_re, χf]; split_ifs with hxC
    · by_cases hxW : AddCircle.toCircle θ • t₀ ∈ W₁
      · have hpos : 0 < (AddCircle.toCircle θ : ℂ).re := by
          by_contra hle; push Not at hle; exact hxW.2 ⟨AddCircle.toCircle θ, hle, rfl⟩
        exact hre_nonneg (AddCircle.toCircle θ : ℂ) _ hpos (hχ01 _).1
      · simp [hχ0 (show (⟨AddCircle.toCircle θ • t₀, hxC⟩ : C₀) ∈ Subtype.val ⁻¹' W₁ᶜ from hxW)]
    · simp
  have hg0 : g_re 0 ≠ 0 := by
    have h0_eq : AddCircle.toCircle (0 : AddCircle (2 * Real.pi)) = 1 := Subtype.ext (by simp)
    simp [g_re, h0_eq, χf, hW₁_C₀ ht₀W₁, hχ1 (Set.mem_singleton _)]
  have hb_re : 0 < (b.1 t₀).re := by
    have hpos : 0 < ∫ θ : AddCircle (2 * Real.pi), g_re θ ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont
        (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g_re))
        hg_nonneg hg0
    have hcomm' : (∫ θ : AddCircle (2 * Real.pi), g_re θ ∂AddCircle.haarAddCircle) =
        (∫ θ : AddCircle (2 * Real.pi), (AddCircle.toCircle θ : ℂ)⁻¹ *
          χc (AddCircle.toCircle θ • t₀) ∂AddCircle.haarAddCircle).re := by
      dsimp only [g_re]; exact (Complex.reCLM.integral_comp_comm (μ := AddCircle.haarAddCircle)
        ((circleAvgRaw_integrand_continuous χc t₀).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).trans (by simp [Complex.reCLM_apply])
    rw [circleAvgCLM_apply]; change 0 < (∫ θ : AddCircle (2 * Real.pi),
      (AddCircle.toCircle θ : ℂ)⁻¹ * χc (AddCircle.toCircle θ • t₀) ∂AddCircle.haarAddCircle).re
    exact hcomm' ▸ hpos
  have hb_ne : b.1 t₀ ≠ 0 := fun h0 ↦ by simp [h0] at hb_re
  refine ⟨(b.1 t₀)⁻¹ • b, by simp [inv_mul_cancel₀ hb_ne], fun t ht ↦ ?_⟩
  by_contra hall; push Not at hall; apply ht; change (b.1 t₀)⁻¹ * b.1 t = 0
  suffices hbt0 : b.1 t = 0 by rw [hbt0, mul_zero]
  rw [circleAvgCLM_apply]
  have hint0 (θ : AddCircle (2 * Real.pi)) :
      (AddCircle.toCircle θ : ℂ)⁻¹ * χc (AddCircle.toCircle θ • t) = 0 := by
    have hnotW₁ : AddCircle.toCircle θ • t ∉ W₁ := fun hmem ↦
      hall (AddCircle.toCircle θ)⁻¹ (AddCircle.toCircle θ • t) (hC₀_W (hW₁_C₀ hmem))
        (by simp [inv_smul_smul])
    have hχ0' : χc (AddCircle.toCircle θ • t) = 0 := by
      change χf (AddCircle.toCircle θ • t) = 0; simp only [χf]; split_ifs with hxC
      · exact congrArg Complex.ofReal
          (hχ0 (show (⟨AddCircle.toCircle θ • t, hxC⟩ : C₀) ∈ Subtype.val ⁻¹' W₁ᶜ from hnotW₁))
      · rfl
    rw [hχ0', mul_zero]
  simp_rw [hint0, MeasureTheory.integral_zero]

/-- Approximating a function `k ∈ C₀ᵀ(X)` vanishing at a free-orbit point `t₀` by a function `g`
satisfying `‖u + g‖ ≤ 1` and `‖u - g‖ ≤ 1` for a peaking-like bump `u` with `u(t₀) = 1`. -/
theorem exists_circleZeroAtInfty_approx_zero_and_bump
    [LocallyCompactSpace X] [T2Space X] [ContinuousSMul Circle X] {t₀ : X}
    (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    {k : circleZeroAtInftySubmodule X} (hkt₀ : (k : C₀(X, ℂ)) t₀ = 0)
    (hk_norm : ‖k‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u g : circleZeroAtInftySubmodule X, ‖u‖ ≤ 1 ∧ (u : C₀(X, ℂ)) t₀ = 1 ∧
      ‖u + g‖ ≤ 1 ∧ ‖u - g‖ ≤ 1 ∧ ‖k - g‖ ≤ ε := by
  let U : Set X := {t : X | ‖k.1 t‖ < ε}
  have hU_inv : ∀ (lam : Circle) {t : X}, t ∈ U → lam • t ∈ U := fun lam t ht ↦ by
    change ‖k.1 (lam • t)‖ < ε; rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]; exact ht
  obtain ⟨W, K, hW_open, ht₀W, hW_inv, hK_comp, hWK, hKU⟩ :=
    exists_circleInvariant_nhd_between (isOpen_lt (map_continuous k.1).norm continuous_const)
      (by rw [Set.mem_ofPred_eq, hkt₀, norm_zero]; exact hε) hU_inv
  obtain ⟨u, hu_norm, hut₀, huW⟩ := urysohn_circleZeroAtInfty hfree hW_open ht₀W hW_inv hK_comp hWK
  let g_fun : X → ℂ := fun t ↦ ((1 - ‖u.1 t‖ : ℝ) : ℂ) * k.1 t
  have hg_cont : Continuous g_fun := (Complex.continuous_ofReal.comp
    (continuous_const.sub (map_continuous u.1).norm)).mul (map_continuous k.1)
  have hg_cocomp : Tendsto g_fun (cocompact X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty k.1) δ hδ] with t ht
    rw [dist_zero_right] at ht ⊢
    have h1u : 0 ≤ 1 - ‖u.1 t‖ := sub_nonneg.mpr ((norm_apply_le u t).trans hu_norm)
    have hle1 : 1 - ‖u.1 t‖ ≤ 1 := by linarith [norm_nonneg (u.1 t)]
    calc ‖g_fun t‖ = (1 - ‖u.1 t‖) * ‖k.1 t‖ := by
          simp only [g_fun, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1u]
      _ ≤ 1 * ‖k.1 t‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ < δ := by simpa using ht
  have hg_mem : (⟨⟨g_fun, hg_cont⟩, hg_cocomp⟩ : C₀(X, ℂ)) ∈ C0T X := by
    rw [mem_circleZeroAtInftySubmodule_iff]; intro lam t
    change ((1 - ‖u.1 (lam • t)‖ : ℝ) : ℂ) * k.1 (lam • t) =
      (lam : ℂ) * (((1 - ‖u.1 t‖ : ℝ) : ℂ) * k.1 t)
    rw [c0t_smul_apply u, c0t_smul_apply k, norm_mul, Circle.norm_coe, one_mul]; ring
  let g : C0T X := ⟨⟨⟨g_fun, hg_cont⟩, hg_cocomp⟩, hg_mem⟩
  have hpt (t : X) : ‖(u + g).1 t‖ ≤ 1 ∧ ‖(u - g).1 t‖ ≤ 1 := by
    change ‖u.1 t + g.1 t‖ ≤ 1 ∧ ‖u.1 t - g.1 t‖ ≤ 1
    have h1u : 0 ≤ 1 - ‖u.1 t‖ := sub_nonneg.mpr ((norm_apply_le u t).trans hu_norm)
    have hgt : ‖g.1 t‖ ≤ 1 - ‖u.1 t‖ := by
      change ‖g_fun t‖ ≤ 1 - ‖u.1 t‖
      simp only [g_fun, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1u]
      exact mul_le_of_le_one_right h1u ((norm_apply_le k t).trans hk_norm)
    exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩
  have hkg_norm : ‖k - g‖ ≤ ε := by
    refine norm_c0t_le hε.le fun t ↦ ?_
    have hpt_eq : (k - g).1 t = (‖u.1 t‖ : ℂ) * k.1 t := by
      change k.1 t - g_fun t = _; simp only [g_fun, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hpt_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    by_cases htW : t ∈ W
    · exact (mul_le_mul_of_nonneg_left (le_of_lt (hKU (hWK htW))) (norm_nonneg _)).trans
        (mul_le_of_le_one_left hε.le ((norm_apply_le u t).trans hu_norm))
    · rw [huW t htW, norm_zero, zero_mul]; exact hε.le
  exact ⟨u, g, hu_norm, hut₀, norm_c0t_le zero_le_one fun t ↦ (hpt t).1,
    norm_c0t_le zero_le_one fun t ↦ (hpt t).2, hkg_norm⟩

end UrysohnCircle

end Papers.arxiv_2110_11120
