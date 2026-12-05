module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Weights
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Degenerate Weighted Sobolev Spaces `H¹_a`, `H¹_{a,0}`, and `W¹_a`

This module defines the weighted Lebesgue measure `a dx`, the Hilbert jet space
`L²(Ω) ×₂ L²(Ω, a dx)`, the smooth-closure spaces `H¹_a(Ω)` and `H¹_{a,0}(Ω)`, and the weak
Sobolev space `W¹_a(Ω)` on `Ω = (c, d)`. Local `W^{1,2}` restrictions, continuous representatives
on `Ω̄ \ {1}`, boundary traces `W¹_{a,0}(Ω)`, `H¹_{a,0}(Ω) = H¹_a(Ω) ∩ W¹_{a,0}(Ω)`, and the
strong-degeneration counterexamples for literal `W¹_a` follow in `SpaceTraces.lean`.

## Main declarations

* `Papers.«arxiv-2103.08260».weightedMeasure`: weighted measure `(volume.restrict Ω).withDensity a`.
* `Papers.«arxiv-2103.08260».WeightedH1Jet`: Hilbert space `L²(Ω) ×₂ L²(Ω, a dx)`.
* `Papers.«arxiv-2103.08260».WeightedH1Jet.ofW1pL`: continuous linear embedding
  `W^{1,2}(Ω) →L[ℝ] WeightedH1Jet D W`.
* `Papers.«arxiv-2103.08260».ofTestFunctionL`: continuous linear embedding
  `𝓓(Ω, ℝ) →ₗ[ℝ] WeightedH1Jet D W`.
* `Papers.«arxiv-2103.08260».h1aSubmodule`: closure `H¹_a(Ω)` of `C^∞(Ω̄)` in `‖·‖_a`.
* `Papers.«arxiv-2103.08260».h1a0Submodule`: closure `H¹_{a,0}(Ω)` of `C_c^∞(Ω)` in `‖·‖_a`.
* `Papers.«arxiv-2103.08260».w1aSubmodule`: weak Sobolev space `W¹_a(Ω)` (weak derivative on
  `Ω₀ = Ω \ {1}`, and globally on `Ω` when `1/a ∈ L¹(Ω)`).

## Source correspondence

* `main.tex`:
  * Section 1 definitions of `‖·‖_a`, `H¹_a(Ω)`, `H¹_{a,0}(Ω)`, and `W¹_a(Ω)` (lines 133–145).
  * Inclusions `H¹_{a,0}(Ω) ⊆ H¹_a(Ω)` and `H¹_a(Ω) ⊆ W¹_a(Ω)` (lines 147–158).

## Formalization notes

* Under strong degeneration (`1/a ∉ L¹(Ω)`), literally requiring `u ∈ W¹_a(Ω)` to have a global
  distributional derivative on `Ω` in `L¹(Ω)` (`main.tex:141`) falsifies both
  `H¹_a(Ω) ⊆ W¹_a(Ω)` (`main.tex:155`) and membership of the paper's explicit discontinuous
  example (`main.tex:508`) in `W¹_a(Ω)`. The repaired definition `w1aSubmodule` requires weak
  differentiability on `Ω₀ = Ω \ {1}` in general and globally on `Ω` when `1/a ∈ L¹(Ω)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Weighted measure `a dx` and basic weight bounds -/

section WeightFacts

variable {D : SpatialDomain} (W : DegenerateWeight D)

/-- Nonnegativity of `W.a` on `Ω̄ = [c, d]`. -/
lemma DegenerateWeight.a_nonneg_omegaClosure {x : ℝ} (hx : x ∈ D.omegaClosure) : 0 ≤ W.a x := by
  by_cases h1 : x = 1
  · subst h1; rw [W.a_one]
  · exact (W.a_pos x hx h1).le

/-- Strict positivity of `W.a` on the punctured domain `Ω₀ = (c, d) \ {1}`. -/
lemma DegenerateWeight.a_pos_omega0 {x : ℝ} (hx : x ∈ D.omega0) : 0 < W.a x :=
  W.a_pos x (Ioo_subset_Icc_self hx.1) hx.2

/-- Upper bound `‖a‖_{L^∞(Ω̄)}` from continuity of `a` on the compact interval `[c, d]`. -/
lemma DegenerateWeight.exists_upper_bound :
    ∃ M > 0, ∀ x ∈ D.omegaClosure, W.a x ≤ M := by
  have hne : D.omegaClosure.Nonempty := ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne W.a_continuousOn
  have ha_d : 0 < W.a D.d := W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne'
  exact ⟨W.a x₀, ha_d.trans_le (hmax (right_mem_Icc.2 D.c_le_d)), fun x hx ↦ hmax hx⟩

/-- Strictly positive lower bound for `a` on any compact subset of `Ω̄ \ {1}`. -/
lemma DegenerateWeight.exists_lower_bound_of_compact {K : Set ℝ} (hK : IsCompact K)
    (hKsub : K ⊆ D.omegaClosure \ {1}) :
    ∃ m > 0, ∀ x ∈ K, m ≤ W.a x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (W.a_continuousOn.mono (hKsub.trans sdiff_subset))
    have hx₀_mem := hKsub hx₀
    exact ⟨W.a x₀, W.a_pos x₀ hx₀_mem.1 hx₀_mem.2, fun x hx ↦ hmin hx⟩

end WeightFacts

/-- Nonnegative measurable density `x ↦ a(x)` on `Ω` (zero outside `Ω`). -/
def weightDensityNNReal (D : SpatialDomain) (W : DegenerateWeight D) (x : ℝ) : ℝ≥0 :=
  D.omega.indicator (fun y ↦ Real.toNNReal (W.a y)) x

lemma weightDensityNNReal_def (D : SpatialDomain) (W : DegenerateWeight D) (x : ℝ) :
    weightDensityNNReal D W x = D.omega.indicator (fun y ↦ Real.toNNReal (W.a y)) x := by rfl

lemma measurable_weightDensityNNReal (D : SpatialDomain) (W : DegenerateWeight D) :
    Measurable (weightDensityNNReal D W) := by
  classical
  have hpiece : Measurable fun x ↦ if x ∈ D.omega then W.a x else 0 := by
    refine ContinuousOn.measurable_piecewise ?_ continuous_zero.continuousOn measurableSet_Ioo
    exact W.a_continuousOn.mono Ioo_subset_Icc_self
  have heq : weightDensityNNReal D W =
      fun x ↦ Real.toNNReal (if x ∈ D.omega then W.a x else 0) := by
    funext x
    dsimp only [weightDensityNNReal]
    rw [Set.indicator_apply]
    split_ifs <;> simp
  rw [heq]
  exact hpiece.real_toNNReal

@[simp]
lemma coe_weightDensityNNReal_of_mem {D : SpatialDomain} (W : DegenerateWeight D) {x : ℝ}
    (hx : x ∈ D.omega) : (weightDensityNNReal D W x : ℝ) = W.a x := by
  rw [weightDensityNNReal_def, Set.indicator_of_mem hx,
    Real.coe_toNNReal _ (W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx))]

/-- The weighted Lebesgue measure `a(x) dx` restricted to `Ω = (c, d)`. -/
def weightedMeasure (D : SpatialDomain) (W : DegenerateWeight D) : Measure ℝ :=
  (volume.restrict D.omega).withDensity (fun x ↦ (weightDensityNNReal D W x : ℝ≥0∞))

lemma weightedMeasure_def (D : SpatialDomain) (W : DegenerateWeight D) :
    weightedMeasure D W =
      (volume.restrict D.omega).withDensity
        (fun x ↦ (weightDensityNNReal D W x : ℝ≥0∞)) := by rfl

lemma isFiniteMeasure_restrict_omega (D : SpatialDomain) :
    IsFiniteMeasure (volume.restrict D.omega) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, SpatialDomain.omega_def, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

instance instIsFiniteMeasureWeightedMeasure (D : SpatialDomain) (W : DegenerateWeight D) :
    IsFiniteMeasure (weightedMeasure D W) := by
  refine ⟨?_⟩
  rw [weightedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨M, _, hle⟩ := W.exists_upper_bound
  calc
    ∫⁻ x in D.omega, (weightDensityNNReal D W x : ℝ≥0∞)
        ≤ ∫⁻ _ in D.omega, ENNReal.ofReal M := by
      refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_weightDensityNNReal_of_mem W hx]
      exact ENNReal.ofReal_le_ofReal (hle x (Ioo_subset_Icc_self hx))
    _ = ENNReal.ofReal M * volume D.omega := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [SpatialDomain.omega_def, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top)

lemma weightedMeasure_absolutelyContinuous (D : SpatialDomain) (W : DegenerateWeight D) :
    weightedMeasure D W ≪ volume.restrict D.omega := by
  rw [weightedMeasure_def]
  exact withDensity_absolutelyContinuous _ _

lemma restrict_omega_absolutelyContinuous_weightedMeasure
    (D : SpatialDomain) (W : DegenerateWeight D) :
    volume.restrict D.omega ≪ weightedMeasure D W := by
  rw [weightedMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_weightDensityNNReal D W).coe_nnreal_ennreal.aemeasurable ?_
  rw [SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hmem h0
  have h1 : (weightDensityNNReal D W x : ℝ) = 0 := by exact_mod_cast h0
  rw [coe_weightDensityNNReal_of_mem W hmem] at h1
  exact (W.a_pos x (Ioo_subset_Icc_self hmem) hx).ne' h1

lemma ae_weightedMeasure_iff {D : SpatialDomain} (W : DegenerateWeight D) {P : ℝ → Prop} :
    (∀ᵐ x ∂weightedMeasure D W, P x) ↔ ∀ᵐ x ∂volume.restrict D.omega, P x :=
  ⟨fun h ↦ (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le h,
   fun h ↦ (weightedMeasure_absolutelyContinuous D W).ae_le h⟩

lemma integral_weightedMeasure {D : SpatialDomain} (W : DegenerateWeight D) (g : ℝ → ℝ) :
    ∫ x, g x ∂weightedMeasure D W = ∫ x in D.omega, W.a x * g x := by
  rw [weightedMeasure_def,
    integral_withDensity_eq_integral_smul (measurable_weightDensityNNReal D W)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [NNReal.smul_def, coe_weightDensityNNReal_of_mem W hx, smul_eq_mul]

lemma integrable_weightedMeasure_iff {D : SpatialDomain} (W : DegenerateWeight D) (g : ℝ → ℝ) :
    Integrable g (weightedMeasure D W) ↔ IntegrableOn (fun x ↦ W.a x * g x) D.omega := by
  rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul
    (measurable_weightDensityNNReal D W)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [NNReal.smul_def, coe_weightDensityNNReal_of_mem W hx, smul_eq_mul]

lemma weightedMeasure_le_smul_volume (D : SpatialDomain) (W : DegenerateWeight D) :
    ∃ M > 0, (∀ x ∈ D.omegaClosure, W.a x ≤ M) ∧
      weightedMeasure D W ≤ ENNReal.ofReal M • volume.restrict D.omega := by
  obtain ⟨M, hM, hMle⟩ := W.exists_upper_bound
  refine ⟨M, hM, hMle, fun s ↦ ?_⟩
  rw [weightedMeasure_def, withDensity_apply' _ s, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ D.omega
  · rw [← ENNReal.ofReal_coe_nnreal, coe_weightDensityNNReal_of_mem W hx]
    exact ENNReal.ofReal_le_ofReal (hMle x (Ioo_subset_Icc_self hx))
  · simp [weightDensityNNReal_def, Set.indicator_of_notMem hx]

/-! ### Weighted Sobolev jet space `L²(Ω) ×₂ L²(Ω, a dx)` -/

/-- Ambient Hilbert space `L²(Ω) ×₂ L²(Ω, a dx)` endowed with the norm
`‖(u, u')‖² = ∫_Ω u² dx + ∫_Ω a (u')² dx` (`‖·‖_a`). -/
abbrev WeightedH1Jet (D : SpatialDomain) (W : DegenerateWeight D) : Type :=
  WithLp 2 (Lp ℝ 2 (volume.restrict D.omega) × Lp ℝ 2 (weightedMeasure D W))

namespace WeightedH1Jet

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Continuous linear projection from a weighted jet to its `L²(Ω)` value component. -/
def valueL (D : SpatialDomain) (W : DegenerateWeight D) :
    WeightedH1Jet D W →L[ℝ] Lp ℝ 2 (volume.restrict D.omega) :=
  WithLp.fstL 2 ℝ (Lp ℝ 2 (volume.restrict D.omega)) (Lp ℝ 2 (weightedMeasure D W))

/-- Continuous linear projection from a weighted jet to its `L²(Ω, a dx)` derivative component. -/
def derivL (D : SpatialDomain) (W : DegenerateWeight D) :
    WeightedH1Jet D W →L[ℝ] Lp ℝ 2 (weightedMeasure D W) :=
  WithLp.sndL 2 ℝ (Lp ℝ 2 (volume.restrict D.omega)) (Lp ℝ 2 (weightedMeasure D W))

/-- Value component `u ∈ L²(Ω)` of a weighted Sobolev jet. -/
def value (J : WeightedH1Jet D W) : Lp ℝ 2 (volume.restrict D.omega) := valueL D W J

/-- Derivative component `u_x ∈ L²(Ω, a dx)` of a weighted Sobolev jet. -/
def deriv (J : WeightedH1Jet D W) : Lp ℝ 2 (weightedMeasure D W) := derivL D W J

@[simp]
lemma valueL_apply (J : WeightedH1Jet D W) : valueL D W J = J.value := by rfl

@[simp]
lemma derivL_apply (J : WeightedH1Jet D W) : derivL D W J = J.deriv := by rfl

@[simp]
lemma value_add (J K : WeightedH1Jet D W) : (J + K).value = J.value + K.value :=
  map_add (valueL D W) J K

@[simp]
lemma value_sub (J K : WeightedH1Jet D W) : (J - K).value = J.value - K.value :=
  map_sub (valueL D W) J K

@[simp]
lemma value_neg (J : WeightedH1Jet D W) : (-J).value = -J.value :=
  map_neg (valueL D W) J

@[simp]
lemma value_smul (c : ℝ) (J : WeightedH1Jet D W) : (c • J).value = c • J.value :=
  map_smul (valueL D W) c J

@[simp]
lemma deriv_add (J K : WeightedH1Jet D W) : (J + K).deriv = J.deriv + K.deriv :=
  map_add (derivL D W) J K

@[simp]
lemma deriv_sub (J K : WeightedH1Jet D W) : (J - K).deriv = J.deriv - K.deriv :=
  map_sub (derivL D W) J K

@[simp]
lemma deriv_neg (J : WeightedH1Jet D W) : (-J).deriv = -J.deriv :=
  map_neg (derivL D W) J

@[simp]
lemma deriv_smul (c : ℝ) (J : WeightedH1Jet D W) : (c • J).deriv = c • J.deriv :=
  map_smul (derivL D W) c J

/-- Construct a `WeightedH1Jet` from an `L²(Ω)` value and an `L²(Ω, a dx)` derivative. -/
def mk (u : Lp ℝ 2 (volume.restrict D.omega)) (u' : Lp ℝ 2 (weightedMeasure D W)) :
    WeightedH1Jet D W :=
  WithLp.toLp 2 (u, u')

@[simp] lemma value_mk (u : Lp ℝ 2 (volume.restrict D.omega))
    (u' : Lp ℝ 2 (weightedMeasure D W)) : (mk u u').value = u := by rfl

@[simp] lemma deriv_mk (u : Lp ℝ 2 (volume.restrict D.omega))
    (u' : Lp ℝ 2 (weightedMeasure D W)) : (mk u u').deriv = u' := by rfl

@[ext]
lemma ext {J K : WeightedH1Jet D W} (hval : J.value = K.value) (hder : J.deriv = K.deriv) :
    J = K := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hval hder

lemma norm_sq_eq (J : WeightedH1Jet D W) :
    ‖J‖ ^ 2 = ‖J.value‖ ^ 2 + ‖J.deriv‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 J

lemma norm_value_le (J : WeightedH1Jet D W) : ‖J.value‖ ≤ ‖J‖ := by
  have h : ‖J.value‖ ^ 2 ≤ ‖J‖ ^ 2 := by
    rw [J.norm_sq_eq]
    linarith [sq_nonneg ‖J.deriv‖]
  nlinarith [norm_nonneg J.value, norm_nonneg J]

lemma norm_deriv_le (J : WeightedH1Jet D W) : ‖J.deriv‖ ≤ ‖J‖ := by
  have h : ‖J.deriv‖ ^ 2 ≤ ‖J‖ ^ 2 := by
    rw [J.norm_sq_eq]
    linarith [sq_nonneg ‖J.value‖]
  nlinarith [norm_nonneg J.deriv, norm_nonneg J]

lemma norm_value_sq_eq_integral (J : WeightedH1Jet D W) :
    ‖J.value‖ ^ 2 = ∫ x in D.omega, (J.value x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq J.value]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

lemma norm_deriv_sq_eq_integral (J : WeightedH1Jet D W) :
    ‖J.deriv‖ ^ 2 = ∫ x in D.omega, W.a x * (J.deriv x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq J.deriv, integral_weightedMeasure]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

lemma norm_sq_eq_integral (J : WeightedH1Jet D W) :
    ‖J‖ ^ 2 = (∫ x in D.omega, (J.value x) ^ 2) + ∫ x in D.omega, W.a x * (J.deriv x) ^ 2 := by
  rw [J.norm_sq_eq, J.norm_value_sq_eq_integral, J.norm_deriv_sq_eq_integral]

lemma inner_eq (J K : WeightedH1Jet D W) :
    ⟪J, K⟫_ℝ = ⟪J.value, K.value⟫_ℝ + ⟪J.deriv, K.deriv⟫_ℝ :=
  WithLp.prod_inner_apply J K

lemma inner_eq_integral (J K : WeightedH1Jet D W) :
    ⟪J, K⟫_ℝ = (∫ x in D.omega, J.value x * K.value x) +
      ∫ x in D.omega, W.a x * (J.deriv x * K.deriv x) := by
  rw [J.inner_eq K, L2.inner_def, L2.inner_def, integral_weightedMeasure]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      simp only [RCLike.inner_apply, conj_trivial]; ring)

lemma memLp_value_omega0 (J : WeightedH1Jet D W) :
    MemLp (J.value : ℝ → ℝ) 2 (volume.restrict D.omega0) :=
  (Lp.memLp J.value).mono_measure (Measure.restrict_mono D.omega0_subset_omega le_rfl)

/-- On any compact subset `K ⊆ Ω₀`, `u_x ∈ L²(K)`. -/
lemma memLp_deriv_of_compact {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ D.omega0)
    (J : WeightedH1Jet D W) :
    MemLp (J.deriv : ℝ → ℝ) 2 (volume.restrict K) := by
  obtain ⟨m, hm, hge⟩ := W.exists_lower_bound_of_compact hK fun x hx ↦
    ⟨Ioo_subset_Icc_self (hKsub hx).1, (hKsub hx).2⟩
  have hmem : MemLp (J.deriv : ℝ → ℝ) 2 (weightedMeasure D W) := Lp.memLp J.deriv
  have hmeas : AEStronglyMeasurable (J.deriv : ℝ → ℝ) (volume.restrict K) :=
    (hmem.aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)).mono_measure
      (Measure.restrict_mono (hKsub.trans D.omega0_subset_omega) le_rfl)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have hint_w : IntegrableOn (fun x ↦ W.a x * (J.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact hmem.integrable_sq
  have hint_K : IntegrableOn (fun x ↦ m⁻¹ * (W.a x * (J.deriv x) ^ 2)) K :=
    (hint_w.mono_set (hKsub.trans D.omega0_subset_omega)).const_mul m⁻¹
  refine hint_K.mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : 1 ≤ m⁻¹ * W.a x := by
    rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
    exact hge x hx
  calc
    (J.deriv x) ^ 2 = 1 * (J.deriv x) ^ 2 := (one_mul _).symm
    _ ≤ (m⁻¹ * W.a x) * (J.deriv x) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = m⁻¹ * (W.a x * (J.deriv x) ^ 2) := mul_assoc _ _ _

lemma locallyIntegrableOn_value_omega (J : WeightedH1Jet D W) :
    LocallyIntegrableOn (J.value : ℝ → ℝ) D.omega volume := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  have hint : IntegrableOn (J.value : ℝ → ℝ) D.omega volume :=
    (Lp.memLp J.value).integrable one_le_two
  exact fun _ _ ↦ ⟨D.omega, self_mem_nhdsWithin, hint⟩

lemma locallyIntegrableOn_value_omega0 (J : WeightedH1Jet D W) :
    LocallyIntegrableOn (J.value : ℝ → ℝ) D.omega0 volume :=
  J.locallyIntegrableOn_value_omega.mono_set D.omega0_subset_omega

lemma locallyIntegrableOn_deriv_omega0 (J : WeightedH1Jet D W) :
    LocallyIntegrableOn (J.deriv : ℝ → ℝ) D.omega0 volume := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 D.omega0Opens.isOpen x hx
  have hKc : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
  have hKsub : Metric.closedBall x (r / 2) ⊆ D.omega0 :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_closedBall.measure_lt_top⟩
  have hint : IntegrableOn (J.deriv : ℝ → ℝ) (Metric.closedBall x (r / 2)) volume :=
    (J.memLp_deriv_of_compact hKc hKsub).integrable one_le_two
  exact ⟨Metric.closedBall x (r / 2),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), hint⟩

lemma integrableOn_deriv_of_inv_integrable
    (hweak : IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega) (J : WeightedH1Jet D W) :
    IntegrableOn (J.deriv : ℝ → ℝ) D.omega := by
  have hmul_eq : ∀ᵐ x ∂volume.restrict D.omega,
      J.deriv x = (W.a x) ^ (-(1 / 2 : ℝ)) * ((W.a x) ^ (1 / 2 : ℝ) * J.deriv x) := by
    rw [SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hmem
    have ha : 0 < W.a x := W.a_pos x (Ioo_subset_Icc_self hmem) hx
    rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  have hf1 : MemLp (fun x ↦ (W.a x) ^ (-(1 / 2 : ℝ))) 2 (volume.restrict D.omega) := by
    refine memLp_two_iff_integrable_sq ?_ |>.2 ?_
    · have hmeas_w : AEStronglyMeasurable (fun x ↦ (W.a x) ^ (-(1 / 2 : ℝ)))
          (volume.restrict D.omega0) := by
        have hc : ContinuousOn (fun x ↦ (W.a x) ^ (-(1 / 2 : ℝ))) D.omega0 :=
          (W.a_continuousOn.mono (D.omega0_subset_omega.trans Ioo_subset_Icc_self)).rpow_const
            fun x hx ↦ Or.inl (W.a_pos_omega0 hx).ne'
        exact hc.aestronglyMeasurable (isOpen_Ioo.sdiff isClosed_singleton).measurableSet
      have h_eq : volume.restrict D.omega = volume.restrict D.omega0 := by
        refine Measure.restrict_congr_set ?_
        filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
        exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
      rwa [h_eq]
    · refine hweak.congr_fun ?_ measurableSet_Ioo
      intro x hx
      have ha : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
      dsimp only
      rw [Real.rpow_neg ha, inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
      norm_num
  have hf2 : MemLp (fun x ↦ (W.a x) ^ (1 / 2 : ℝ) * J.deriv x) 2 (volume.restrict D.omega) := by
    refine memLp_two_iff_integrable_sq ?_ |>.2 ?_
    · have hc : ContinuousOn (fun x ↦ (W.a x) ^ (1 / 2 : ℝ)) D.omega :=
        (W.a_continuousOn.mono Ioo_subset_Icc_self).rpow_const fun _ _ ↦ Or.inr (by norm_num)
      exact (hc.aestronglyMeasurable measurableSet_Ioo).mul
        ((Lp.memLp J.deriv).aestronglyMeasurable.mono_ac
          (restrict_omega_absolutelyContinuous_weightedMeasure D W))
    · have hint : Integrable (fun x ↦ (J.deriv x) ^ 2) (weightedMeasure D W) :=
        (Lp.memLp J.deriv).integrable_sq
      rw [integrable_weightedMeasure_iff] at hint
      refine hint.congr_fun ?_ measurableSet_Ioo
      intro x hx
      have ha : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
      dsimp only
      rw [mul_pow, ← Real.rpow_natCast (W.a x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ha]
      norm_num
  exact (hf1.integrable_mul hf2).congr (EventuallyEq.symm hmul_eq)

lemma integrableOn_value_of_compact {K : Set ℝ} (hKsub : K ⊆ D.omega) (J : WeightedH1Jet D W) :
    IntegrableOn (J.value : ℝ → ℝ) K := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  exact ((Lp.memLp J.value).integrable one_le_two).mono_measure (Measure.restrict_mono hKsub le_rfl)

lemma integrableOn_deriv_of_compact {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ D.omega0)
    (J : WeightedH1Jet D W) : IntegrableOn (J.deriv : ℝ → ℝ) K := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (J.memLp_deriv_of_compact hK hKsub).integrable one_le_two

/-- Any function in `L²(Ω)` also lies in `L²(Ω, a dx)` since `a` is bounded on `[c, d]`. -/
lemma memLp_weighted_of_memLp_omega {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict D.omega)) :
    MemLp g 2 (weightedMeasure D W) := by
  obtain ⟨M, _, hMle⟩ := W.exists_upper_bound
  have hmeas : AEStronglyMeasurable g (weightedMeasure D W) :=
    hg.aestronglyMeasurable.mono_ac (weightedMeasure_absolutelyContinuous D W)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  rw [integrable_weightedMeasure_iff]
  have ha_meas : AEStronglyMeasurable (fun x ↦ W.a x * g x ^ 2) (volume.restrict D.omega) :=
    ((W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (hg.aestronglyMeasurable.pow 2)
  refine (hg.integrable_sq.const_mul M).mono' ha_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hMle x (Ioo_subset_Icc_self hx)) (sq_nonneg _)

/-- Helper: a continuous function on `[c, d]` lies in `L²(μ)` for any finite measure supported on
`Ω̄ = [c, d]`. -/
private lemma memLp_of_continuousOn_omegaClosure {μ : Measure ℝ} (hμ : IsFiniteMeasure μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ D.omegaClosure) {f : ℝ → ℝ} (hf : ContinuousOn f D.omegaClosure) :
    MemLp f 2 μ := by
  classical
  have : IsFiniteMeasure μ := hμ
  have hne : D.omegaClosure.Nonempty := ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  have hmeas : AEStronglyMeasurable f μ := by
    have hsm : Measurable fun x ↦ if x ∈ D.omegaClosure then f x else 0 :=
      hf.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hsupp] with x hx
    simp [hx]
  refine MemLp.of_bound hmeas ‖f x₀‖ ?_
  filter_upwards [hsupp] with x hx
  exact hmax hx

private lemma ae_mem_omegaClosure_volume (D : SpatialDomain) :
    ∀ᵐ x ∂volume.restrict D.omega, x ∈ D.omegaClosure :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Ioo_subset_Icc_self hx

private lemma ae_mem_omegaClosure_weighted (D : SpatialDomain) (W : DegenerateWeight D) :
    ∀ᵐ x ∂weightedMeasure D W, x ∈ D.omegaClosure :=
  (ae_weightedMeasure_iff W).2 (ae_mem_omegaClosure_volume D)

/-- Continuous linear map embedding `L²(Ω)` into `L²(Ω, a dx)` via `a ≤ M` on `[c, d]`. -/
def l2OmegaToWeightedL (D : SpatialDomain) (W : DegenerateWeight D) :
    Lp ℝ 2 (volume.restrict D.omega) →L[ℝ] Lp ℝ 2 (weightedMeasure D W) :=
  let M : ℝ := W.exists_upper_bound.choose
  have hspec := W.exists_upper_bound.choose_spec
  have hM : 0 < M := hspec.1
  have hMle : ∀ x ∈ D.omegaClosure, W.a x ≤ M := hspec.2
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)).toLp g
      map_add' := fun g h ↦ by
        ext1
        have h1 : (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp (g + h))).toLp
            ((g + h : Lp ℝ 2 (volume.restrict D.omega)) : ℝ → ℝ) =ᵐ[weightedMeasure D W]
              (g + h : Lp ℝ 2 (volume.restrict D.omega)) :=
          MemLp.coeFn_toLp _
        have h2 : (g + h : Lp ℝ 2 (volume.restrict D.omega)) =ᵐ[weightedMeasure D W]
            (g : ℝ → ℝ) + (h : ℝ → ℝ) :=
          (weightedMeasure_absolutelyContinuous D W).ae_le (Lp.coeFn_add g h)
        have h3 : (((memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)).toLp g +
            (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp h)).toLp h :
              Lp ℝ 2 (weightedMeasure D W)) : ℝ → ℝ) =ᵐ[weightedMeasure D W]
                (g : ℝ → ℝ) + (h : ℝ → ℝ) :=
          (Lp.coeFn_add _ _).trans
            ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))
        exact h1.trans (h2.trans h3.symm)
      map_smul' := fun c g ↦ by
        ext1
        have h1 : (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp (c • g))).toLp
            ((c • g : Lp ℝ 2 (volume.restrict D.omega)) : ℝ → ℝ) =ᵐ[weightedMeasure D W]
              (c • g : Lp ℝ 2 (volume.restrict D.omega)) :=
          MemLp.coeFn_toLp _
        have h2 : (c • g : Lp ℝ 2 (volume.restrict D.omega)) =ᵐ[weightedMeasure D W]
            c • (g : ℝ → ℝ) :=
          (weightedMeasure_absolutelyContinuous D W).ae_le (Lp.coeFn_smul c g)
        have h3 : ((c • (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)).toLp g :
            Lp ℝ 2 (weightedMeasure D W)) : ℝ → ℝ) =ᵐ[weightedMeasure D W]
              c • (g : ℝ → ℝ) :=
          (Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)
        exact h1.trans (h2.trans h3.symm) }
    (Real.sqrt M)
    (fun g ↦ by
      have hsq : ‖(memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)).toLp g‖ ^ 2 ≤
          (Real.sqrt M * ‖g‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, integral_weightedMeasure]
        have hle_int : ∫ x in D.omega, W.a x * ‖((memLp_weighted_of_memLp_omega (W := W)
            (Lp.memLp g)).toLp g : ℝ → ℝ) x‖ ^ 2 ≤
            ∫ x in D.omega, M * ‖g x‖ ^ 2 := by
          have ha_eq : (fun x ↦ W.a x * ‖((memLp_weighted_of_memLp_omega (W := W)
              (Lp.memLp g)).toLp g : ℝ → ℝ) x‖ ^ 2) =ᵐ[volume.restrict D.omega]
              fun x ↦ W.a x * ‖g x‖ ^ 2 := by
            filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (MemLp.coeFn_toLp (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)))]
              with x hx
            rw [hx]
          rw [integral_congr_ae ha_eq]
          have hint1 : IntegrableOn (fun x ↦ W.a x * ‖g x‖ ^ 2) D.omega := by
            rw [← integrable_weightedMeasure_iff]
            exact (Lp.memLp g |> memLp_weighted_of_memLp_omega (W := W)).integrable_sq.congr
              (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
          have hint2 : IntegrableOn (fun x ↦ M * ‖g x‖ ^ 2) D.omega :=
            ((Lp.memLp g).integrable_sq.const_mul M).congr
              (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact mul_le_mul_of_nonneg_right (hMle x (Ioo_subset_Icc_self hx)) (sq_nonneg _)
        rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq g] at hle_int
        rwa [mul_pow, Real.sq_sqrt hM.le]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq)

@[simp]
lemma l2OmegaToWeightedL_apply (D : SpatialDomain) (W : DegenerateWeight D)
    (g : Lp ℝ 2 (volume.restrict D.omega)) :
    l2OmegaToWeightedL D W g = (memLp_weighted_of_memLp_omega (W := W) (Lp.memLp g)).toLp g := by
  rfl

lemma l2OmegaToWeightedL_ae (D : SpatialDomain) (W : DegenerateWeight D)
    (g : Lp ℝ 2 (volume.restrict D.omega)) :
    (l2OmegaToWeightedL D W g : ℝ → ℝ) =ᵐ[weightedMeasure D W] g := by
  rw [l2OmegaToWeightedL_apply]
  exact MemLp.coeFn_toLp _

private lemma aeEq_omega_of_opens {D : SpatialDomain} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (D.omegaOpens : Set ℝ)] g) :
    f =ᵐ[volume.restrict D.omega] g := h

private def castL2Opens {D : SpatialDomain}
    (f : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) :
    Lp ℝ 2 (volume.restrict D.omega) := f

private lemma castL2Opens_coe {D : SpatialDomain}
    (f : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) :
    ((castL2Opens f : Lp ℝ 2 (volume.restrict D.omega)) : ℝ → ℝ) = (f : ℝ → ℝ) := rfl

private lemma castL2Opens_add {D : SpatialDomain}
    (f g : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) :
    castL2Opens (f + g) = castL2Opens f + castL2Opens g := by
  ext1
  rw [castL2Opens_coe]
  refine (aeEq_omega_of_opens (Lp.coeFn_add f g)).trans ?_
  rw [← castL2Opens_coe f, ← castL2Opens_coe g]
  exact (Lp.coeFn_add (castL2Opens f) (castL2Opens g)).symm

private lemma castL2Opens_smul {D : SpatialDomain} (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) :
    castL2Opens (c • f) = c • castL2Opens f := by
  ext1
  rw [castL2Opens_coe]
  refine (aeEq_omega_of_opens (Lp.coeFn_smul c f)).trans ?_
  rw [← castL2Opens_coe f]
  exact (Lp.coeFn_smul c (castL2Opens f)).symm

private lemma norm_castL2Opens {D : SpatialDomain}
    (f : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) :
    ‖castL2Opens f‖ = ‖f‖ := by
  have hsq : ‖castL2Opens f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (castL2Opens f),
      ← Lp.integral_norm_sq_eq_norm_sq f]
    congr 1
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.symm.le)

private lemma w1p_gradient_smul (D : SpatialDomain) (c : ℝ) (u : W1p volume D.omegaOpens 2) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  have h := (W1p.gradientL (mu := volume) (Omega := D.omegaOpens) (p := 2)).map_smul c u
  simpa only [W1p.gradientL_apply] using h

/-- Continuous linear embedding `W^{1,2}(Ω) →L[ℝ] WeightedH1Jet D W`. -/
def ofW1pL (D : SpatialDomain) (W : DegenerateWeight D) :
    W1p volume D.omegaOpens 2 →L[ℝ] WeightedH1Jet D W :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        WeightedH1Jet.mk (castL2Opens (W1p.value u))
          (l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u)))
      map_add' := fun u v ↦ by
        apply WeightedH1Jet.ext
        · ext1
          rw [value_mk, value_add, value_mk, value_mk, castL2Opens_coe]
          refine (aeEq_omega_of_opens (W1p.value_add_ae u v)).trans ?_
          rw [← castL2Opens_coe (W1p.value u), ← castL2Opens_coe (W1p.value v)]
          exact (Lp.coeFn_add (castL2Opens (W1p.value u)) (castL2Opens (W1p.value v))).symm
        · rw [deriv_mk, deriv_add, deriv_mk, deriv_mk, W1p.gradient_add, castL2Opens_add, map_add]
      map_smul' := fun c u ↦ by
        apply WeightedH1Jet.ext
        · ext1
          rw [value_mk, value_smul, value_mk, castL2Opens_coe]
          refine (aeEq_omega_of_opens (W1p.value_smul_ae c u)).trans ?_
          rw [← castL2Opens_coe (W1p.value u), RingHom.id_apply]
          exact (Lp.coeFn_smul c (castL2Opens (W1p.value u))).symm
        · rw [deriv_mk, deriv_smul, deriv_mk, w1p_gradient_smul D c u, castL2Opens_smul,
            map_smul, RingHom.id_apply] }
    (1 + ‖l2OmegaToWeightedL D W‖)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖WeightedH1Jet.mk (castL2Opens (W1p.value u))
            (l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u)))‖ ^ 2 ≤
          ((1 + ‖l2OmegaToWeightedL D W‖) * ‖u‖) ^ 2 := by
        have h1 : ‖castL2Opens (W1p.value u)‖ ≤ ‖u‖ := by
          rw [norm_castL2Opens]; exact W1p.norm_value_le u
        have h2 : ‖l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u))‖ ≤
            ‖l2OmegaToWeightedL D W‖ * ‖u‖ :=
          ((l2OmegaToWeightedL D W).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (by rw [norm_castL2Opens]; exact W1p.norm_gradient_le u)
              (norm_nonneg _))
        have hmk : ‖WeightedH1Jet.mk (castL2Opens (W1p.value u))
              (l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u)))‖ ^ 2 =
            ‖castL2Opens (W1p.value u)‖ ^ 2 +
              ‖l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u))‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        rw [hmk]
        nlinarith [norm_nonneg (castL2Opens (W1p.value u)),
          norm_nonneg (l2OmegaToWeightedL D W (castL2Opens (W1p.gradient u))),
          norm_nonneg (l2OmegaToWeightedL D W), norm_nonneg u]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq)

lemma ofW1pL_value (u : W1p volume D.omegaOpens 2) :
    (ofW1pL D W u).value = W1p.value u := by rfl

lemma ofW1pL_deriv (u : W1p volume D.omegaOpens 2) :
    (ofW1pL D W u).deriv = l2OmegaToWeightedL D W (W1p.gradient u) := by rfl

lemma ofW1pL_deriv_ae (u : W1p volume D.omegaOpens 2) :
    ((ofW1pL D W u).deriv : ℝ → ℝ) =ᵐ[weightedMeasure D W] W1p.gradient u := by
  rw [ofW1pL_deriv]
  exact l2OmegaToWeightedL_ae D W (W1p.gradient u)

lemma ofW1pL_injective : Function.Injective (ofW1pL D W) := by
  intro u v huv
  have h := congrArg WeightedH1Jet.value huv
  simp only [ofW1pL_value] at h
  have hv : W1p.value u = W1p.value v := by
    ext1
    exact EventuallyEq.of_eq
      (congrArg (fun x : Lp ℝ 2 (volume.restrict D.omega) ↦ (x : ℝ → ℝ)) h)
  exact W1p.ext_value hv

/-- Construct a `WeightedH1Jet` from a smooth function `φ ∈ C^∞(Ω̄)`. -/
def ofSmoothFun (D : SpatialDomain) (W : DegenerateWeight D)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) : WeightedH1Jet D W :=
  mk ((memLp_of_continuousOn_omegaClosure (isFiniteMeasure_restrict_omega D)
        (ae_mem_omegaClosure_volume D) hf.continuousOn).toLp f)
     ((memLp_of_continuousOn_omegaClosure (instIsFiniteMeasureWeightedMeasure D W)
        (ae_mem_omegaClosure_weighted D W)
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc D.c_lt_d) (by simp))).toLp
        (derivWithin f D.omegaClosure))

lemma ofSmoothFun_value_ae (D : SpatialDomain) (W : DegenerateWeight D)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    ((ofSmoothFun D W f hf).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] f := by
  rw [ofSmoothFun, value_mk]
  exact MemLp.coeFn_toLp _

lemma ofSmoothFun_deriv_ae (D : SpatialDomain) (W : DegenerateWeight D)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    ((ofSmoothFun D W f hf).deriv : ℝ → ℝ) =ᵐ[weightedMeasure D W]
      derivWithin f D.omegaClosure := by
  rw [ofSmoothFun, deriv_mk]
  exact MemLp.coeFn_toLp _

lemma ofSmoothFun_deriv_ae_omega (D : SpatialDomain) (W : DegenerateWeight D)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    ((ofSmoothFun D W f hf).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] _root_.deriv f := by
  have h1 : ((ofSmoothFun D W f hf).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      derivWithin f D.omegaClosure :=
    (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (ofSmoothFun_deriv_ae D W f hf)
  refine h1.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hnhds : D.omegaClosure ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  exact derivWithin_of_mem_nhds hnhds

lemma ofSmoothFun_zero :
    ofSmoothFun D W (0 : ℝ → ℝ) contDiffOn_const = 0 := by
  ext1
  · ext1
    refine (ofSmoothFun_value_ae D W (0 : ℝ → ℝ) contDiffOn_const).trans ?_
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict D.omega)).symm
  · ext1
    refine (ofSmoothFun_deriv_ae D W (0 : ℝ → ℝ) contDiffOn_const).trans ?_
    have h0 : derivWithin (0 : ℝ → ℝ) D.omegaClosure =ᵐ[weightedMeasure D W] 0 :=
      Eventually.of_forall fun x ↦ by simp
    exact h0.trans (Lp.coeFn_zero ℝ 2 (weightedMeasure D W)).symm

lemma ofSmoothFun_add {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f D.omegaClosure)
    (hg : ContDiffOn ℝ ∞ g D.omegaClosure) :
    ofSmoothFun D W (f + g) (hf.add hg) = ofSmoothFun D W f hf + ofSmoothFun D W g hg := by
  ext1
  · ext1
    refine (ofSmoothFun_value_ae D W (f + g) (hf.add hg)).trans ?_
    refine (EventuallyEq.symm
      ((ofSmoothFun_value_ae D W f hf).add (ofSmoothFun_value_ae D W g hg))).trans ?_
    exact (Lp.coeFn_add _ _).symm
  · ext1
    refine (ofSmoothFun_deriv_ae D W (f + g) (hf.add hg)).trans ?_
    have hsum : derivWithin (f + g) D.omegaClosure =ᵐ[weightedMeasure D W]
        derivWithin f D.omegaClosure + derivWithin g D.omegaClosure := by
      refine (weightedMeasure_absolutelyContinuous D W).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnhds : D.omegaClosure ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hdf : DifferentiableAt ℝ f x :=
        ((hf.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt hnhds
      have hdg : DifferentiableAt ℝ g x :=
        ((hg.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt hnhds
      simp only [Pi.add_apply, derivWithin_of_mem_nhds hnhds]
      exact _root_.deriv_add hdf hdg
    refine hsum.trans ?_
    refine (EventuallyEq.symm
      ((ofSmoothFun_deriv_ae D W f hf).add (ofSmoothFun_deriv_ae D W g hg))).trans ?_
    exact (Lp.coeFn_add _ _).symm

lemma ofSmoothFun_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    ofSmoothFun D W (c • f) (hf.const_smul c) = c • ofSmoothFun D W f hf := by
  ext1
  · ext1
    refine (ofSmoothFun_value_ae D W (c • f) (hf.const_smul c)).trans ?_
    refine (EventuallyEq.symm ((ofSmoothFun_value_ae D W f hf).const_smul c)).trans ?_
    exact (Lp.coeFn_smul c _).symm
  · ext1
    refine (ofSmoothFun_deriv_ae D W (c • f) (hf.const_smul c)).trans ?_
    have hsm : derivWithin (c • f) D.omegaClosure =ᵐ[weightedMeasure D W]
        c • derivWithin f D.omegaClosure := by
      refine (weightedMeasure_absolutelyContinuous D W).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnhds : D.omegaClosure ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hfun : (c • f) = fun y ↦ c * f y := rfl
      rw [Pi.smul_apply, derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hfun,
        _root_.deriv_const_mul_field, smul_eq_mul]
    refine hsm.trans ?_
    refine (EventuallyEq.symm ((ofSmoothFun_deriv_ae D W f hf).const_smul c)).trans ?_
    exact (Lp.coeFn_smul c _).symm

end WeightedH1Jet

/-! ### Spaces `H¹_a(Ω)`, `H¹_{a,0}(Ω)`, and `W¹_a(Ω)` -/

section Subspaces

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Submodule of jets coming from smooth functions `C^∞(Ω̄)`. -/
def smoothJets (D : SpatialDomain) (W : DegenerateWeight D) :
    Submodule ℝ (WeightedH1Jet D W) where
  carrier := {J | ∃ (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure),
    J = WeightedH1Jet.ofSmoothFun D W f hf}
  zero_mem' := ⟨0, contDiffOn_const, WeightedH1Jet.ofSmoothFun_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, (WeightedH1Jet.ofSmoothFun_add hf hg).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, hf.const_smul c, (WeightedH1Jet.ofSmoothFun_smul c hf).symm⟩

lemma mem_smoothJets_iff {J : WeightedH1Jet D W} :
    J ∈ smoothJets D W ↔ ∃ (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure),
      J = WeightedH1Jet.ofSmoothFun D W f hf := by rfl

/-- Closure `H¹_a(Ω)` of `C^∞(Ω̄)` with respect to the `‖·‖_a`-norm (`main.tex:139`). -/
def h1aSubmodule (D : SpatialDomain) (W : DegenerateWeight D) :
    ClosedSubmodule ℝ (WeightedH1Jet D W) :=
  (smoothJets D W).closure

/-- Bundled Hilbert space `H¹_a(Ω)` as a submodule of `WeightedH1Jet D W`. -/
abbrev H1a (D : SpatialDomain) (W : DegenerateWeight D) :=
  (h1aSubmodule D W).toSubmodule

lemma h1aSubmodule_def (D : SpatialDomain) (W : DegenerateWeight D) :
    h1aSubmodule D W = (smoothJets D W).closure := by rfl

lemma mem_h1aSubmodule_iff {J : WeightedH1Jet D W} :
    J ∈ h1aSubmodule D W ↔ J ∈ closure (smoothJets D W : Set (WeightedH1Jet D W)) := by
  rw [h1aSubmodule_def, Submodule.mem_closure_iff]
  rfl

lemma ofSmoothFun_mem_h1aSubmodule (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    WeightedH1Jet.ofSmoothFun D W f hf ∈ h1aSubmodule D W :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨f, hf, rfl⟩)

/-- Linear embedding of compactly supported smooth test functions `C_c^∞(Ω)` into
`WeightedH1Jet D W`. -/
def ofTestFunctionL (D : SpatialDomain) (W : DegenerateWeight D) :
    𝓓(D.omegaOpens, ℝ) →ₗ[ℝ] WeightedH1Jet D W :=
  (WeightedH1Jet.ofW1pL D W).toLinearMap.comp (W1p.ofTestFunctionₗ volume D.omegaOpens 2)

lemma ofTestFunctionL_eq_ofW1pL (φ : 𝓓(D.omegaOpens, ℝ)) :
    ofTestFunctionL D W φ =
      WeightedH1Jet.ofW1pL D W (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) := by rfl

lemma ofTestFunctionL_value_ae (φ : 𝓓(D.omegaOpens, ℝ)) :
    ((ofTestFunctionL D W φ).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] φ := by
  have h1 : ((ofTestFunctionL D W φ).value : ℝ → ℝ) =
      (W1p.value (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) : ℝ → ℝ) := rfl
  rw [h1]
  exact WeightedH1Jet.aeEq_omega_of_opens
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D.omegaOpens) (p := 2) φ)

lemma ofTestFunctionL_eq_ofSmoothFun (φ : 𝓓(D.omegaOpens, ℝ)) :
    ofTestFunctionL D W φ =
      WeightedH1Jet.ofSmoothFun D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn := by
  have hu_val : ((ofTestFunctionL D W φ).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] φ :=
    ofTestFunctionL_value_ae φ
  have hwd1 : HasWeakLineDerivOn volume D.omegaOpens
      (W1p.value (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) : ℝ → ℝ)
      (W1p.gradient (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) : ℝ → ℝ) 1 := by
    have hf :=
      (W1p.hasWeakFDerivOn (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ)).hasWeakLineDerivOn 1
    refine hf.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [innerSL_apply_apply, RCLike.inner_apply]
  have hwd2 : HasWeakLineDerivOn volume D.omegaOpens (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ)) 1 := by
    have hdiff : ∀ x ∈ D.omega,
        HasLineDerivAt ℝ (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x 1 := by
      intro x _
      have hd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x :=
        ((φ.contDiff.differentiable (by simp)) x).hasDerivAt
      simpa using hd.hasFDerivAt.hasLineDerivAt 1
    have hloc1 : LocallyIntegrableOn (φ : ℝ → ℝ) D.omega volume :=
      φ.continuous.locallyIntegrable.locallyIntegrableOn D.omega
    have hloc2 : LocallyIntegrableOn (deriv (φ : ℝ → ℝ)) D.omega volume :=
      (φ.contDiff.continuous_deriv (by simp)).locallyIntegrable.locallyIntegrableOn D.omega
    exact hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 hdiff
  have hder_ae : (W1p.gradient (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) : ℝ → ℝ) =ᵐ[
      volume.restrict D.omega] deriv (φ : ℝ → ℝ) :=
    (hwd1.congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D.omegaOpens)
      (p := 2) φ)).ae_eq hwd2
  ext1
  · ext1
    exact hu_val.trans
      (WeightedH1Jet.ofSmoothFun_value_ae D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn).symm
  · ext1
    have h1 : ((ofTestFunctionL D W φ).deriv : ℝ → ℝ) =ᵐ[weightedMeasure D W]
        W1p.gradient (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) :=
      WeightedH1Jet.ofW1pL_deriv_ae (W := W) (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ)
    have h2 : (W1p.gradient (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) : ℝ → ℝ) =ᵐ[
        weightedMeasure D W] deriv (φ : ℝ → ℝ) :=
      (weightedMeasure_absolutelyContinuous D W).ae_le hder_ae
    have h3 : deriv (φ : ℝ → ℝ) =ᵐ[weightedMeasure D W]
        ((WeightedH1Jet.ofSmoothFun D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn).deriv : ℝ → ℝ) :=
      EventuallyEq.symm ((weightedMeasure_absolutelyContinuous D W).ae_le
        (WeightedH1Jet.ofSmoothFun_deriv_ae_omega D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn))
    exact h1.trans (h2.trans h3)

lemma ofTestFunctionL_deriv_ae (φ : 𝓓(D.omegaOpens, ℝ)) :
    ((ofTestFunctionL D W φ).deriv : ℝ → ℝ) =ᵐ[weightedMeasure D W] deriv (φ : ℝ → ℝ) := by
  rw [ofTestFunctionL_eq_ofSmoothFun]
  exact (weightedMeasure_absolutelyContinuous D W).ae_le
    (WeightedH1Jet.ofSmoothFun_deriv_ae_omega D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn)

lemma ofTestFunctionL_injective : Function.Injective (ofTestFunctionL D W) := by
  intro φ ψ h
  exact W1p.ofTestFunctionₗ_injective (WeightedH1Jet.ofW1pL_injective h)

/-- Closure `H¹_{a,0}(Ω)` of `C_c^∞(Ω)` with respect to the `‖·‖_a`-norm (`main.tex:140`). -/
def h1a0Submodule (D : SpatialDomain) (W : DegenerateWeight D) :
    ClosedSubmodule ℝ (WeightedH1Jet D W) :=
  (LinearMap.range (ofTestFunctionL D W)).closure

/-- Bundled Hilbert space `H¹_{a,0}(Ω)` as a submodule of `WeightedH1Jet D W`. -/
abbrev H1a0 (D : SpatialDomain) (W : DegenerateWeight D) :=
  (h1a0Submodule D W).toSubmodule

lemma h1a0Submodule_def (D : SpatialDomain) (W : DegenerateWeight D) :
    h1a0Submodule D W = (LinearMap.range (ofTestFunctionL D W)).closure := by rfl

lemma mem_h1a0Submodule_iff {J : WeightedH1Jet D W} :
    J ∈ h1a0Submodule D W ↔
      J ∈ closure (LinearMap.range (ofTestFunctionL D W) : Set (WeightedH1Jet D W)) := by
  rw [h1a0Submodule_def, Submodule.mem_closure_iff]
  rfl

lemma ofTestFunctionL_mem_h1a0Submodule (φ : 𝓓(D.omegaOpens, ℝ)) :
    ofTestFunctionL D W φ ∈ h1a0Submodule D W :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨φ, rfl⟩)

lemma h1a0Submodule_le_h1aSubmodule : h1a0Submodule D W ≤ h1aSubmodule D W := by
  rw [h1a0Submodule, Submodule.closure_le]
  rintro J ⟨φ, rfl⟩
  rw [ofTestFunctionL_eq_ofSmoothFun]
  exact ofSmoothFun_mem_h1aSubmodule _ _

/-- Weak Sobolev differentiability predicate defining `W¹_a(Ω)`: weak differentiability on
`Ω₀ = Ω \ {1}`, and globally on `Ω` when `1/a ∈ L¹(Ω)`. -/
def HasWeightedWeakDeriv (D : SpatialDomain) (W : DegenerateWeight D)
    (J : WeightedH1Jet D W) : Prop :=
  HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1 ∧
    (IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega →
      HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1)

lemma hasWeightedWeakDeriv_iff (J : WeightedH1Jet D W) :
    HasWeightedWeakDeriv D W J ↔
      HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1 ∧
      (IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega →
        HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1) := by
  rfl

private lemma memLp_lineDeriv_testFunction (D : SpatialDomain) {U : Opens ℝ} (φ : 𝓓(U, ℝ)) :
    MemLp (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) 2 (volume.restrict D.omega) := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  let φ' : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ 1 φ
  have hcont : Continuous (φ' : ℝ → ℝ) := φ'.continuous
  have hsupp := φ'.hasCompactSupport
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hcont
  have heq : (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) = (φ' : ℝ → ℝ) :=
    funext fun x ↦ (TestFunction.lineDerivCLM_apply_of_le le_top).symm
  rw [heq]
  exact MemLp.of_bound hcont.aestronglyMeasurable B (Eventually.of_forall hB)

private lemma memLp_testFunction_div_weight_omega0 (φ : 𝓓(D.omega0Opens, ℝ)) :
    MemLp (D.omega0.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x) 2
      (weightedMeasure D W) := by
  classical
  let K : Set ℝ := tsupport (φ : ℝ → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKsub : K ⊆ D.omega0 := φ.tsupport_subset
  obtain ⟨m, hm, hmle⟩ := W.exists_lower_bound_of_compact hKc fun x hx ↦
    ⟨Ioo_subset_Icc_self (hKsub hx).1, (hKsub hx).2⟩
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hcont_on : ContinuousOn (fun x ↦ (φ : ℝ → ℝ) x / W.a x) D.omega0 :=
    φ.continuous.continuousOn.div
      (W.a_continuousOn.mono (D.omega0_subset_omega.trans Ioo_subset_Icc_self))
      fun x hx ↦ (W.a_pos_omega0 hx).ne'
  have hmeas : AEStronglyMeasurable
      (D.omega0.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x) (weightedMeasure D W) := by
    have hsm : Measurable fun x ↦ if x ∈ D.omega0 then (φ : ℝ → ℝ) x / W.a x else 0 :=
      hcont_on.measurable_piecewise continuous_zero.continuousOn
        (isOpen_Ioo.sdiff isClosed_singleton).measurableSet
    have heq : (D.omega0.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x) =
        fun x ↦ if x ∈ D.omega0 then (φ : ℝ → ℝ) x / W.a x else 0 :=
      funext fun x ↦ Set.indicator_apply _ _ x
    rw [heq]
    exact hsm.aestronglyMeasurable
  refine MemLp.of_bound hmeas (B / m) (Eventually.of_forall fun x ↦ ?_)
  rw [Set.indicator_apply]
  split_ifs with hx
  · by_cases hxK : x ∈ K
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (W.a_pos_omega0 hx)]
      exact div_le_div₀ (le_trans (norm_nonneg _) (hB x))
        (by simpa [Real.norm_eq_abs] using hB x) hm (hmle x hxK)
    · have h0 : (φ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [h0, zero_div, norm_zero]
      exact div_nonneg (le_trans (norm_nonneg _) (hB x)) hm.le
  · rw [norm_zero]
    exact div_nonneg (le_trans (norm_nonneg _) (hB x)) hm.le

private lemma memLp_testFunction_div_weight_omega
    (hweak : IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega) (φ : 𝓓(D.omegaOpens, ℝ)) :
    MemLp (D.omega.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x) 2
      (weightedMeasure D W) := by
  classical
  let ψ : ℝ → ℝ := D.omega.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x
  have hcont_on : ContinuousOn (fun x ↦ (φ : ℝ → ℝ) x / W.a x) D.omega0 :=
    φ.continuous.continuousOn.div
      (W.a_continuousOn.mono (D.omega0_subset_omega.trans Ioo_subset_Icc_self))
      fun x hx ↦ (W.a_pos_omega0 hx).ne'
  have hmeas_vol : AEStronglyMeasurable ψ (volume.restrict D.omega) := by
    have h_eq : volume.restrict D.omega = volume.restrict D.omega0 := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
      exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    have hsm : Measurable fun x ↦ if x ∈ D.omega0 then (φ : ℝ → ℝ) x / W.a x else 0 :=
      hcont_on.measurable_piecewise continuous_zero.continuousOn
        (isOpen_Ioo.sdiff isClosed_singleton).measurableSet
    rw [h_eq]
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_Ioo.sdiff isClosed_singleton).measurableSet] with x hx
    dsimp only [ψ]
    rw [Set.indicator_of_mem (D.omega0_subset_omega hx), ite_eq_left hx]
  have hmeas_w : AEStronglyMeasurable ψ (weightedMeasure D W) :=
    hmeas_vol.mono_ac (weightedMeasure_absolutelyContinuous D W)
  refine (memLp_two_iff_integrable_sq hmeas_w).2 ?_
  rw [integrable_weightedMeasure_iff]
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hint_prod : IntegrableOn (fun x ↦ W.a x * ψ x ^ 2) D.omega := by
    have hae_meas : AEStronglyMeasurable (fun x ↦ W.a x * ψ x ^ 2) (volume.restrict D.omega) :=
      ((W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        (hmeas_vol.pow 2)
    refine (hweak.const_mul (B ^ 2)).mono' hae_meas ?_
    rw [SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hxom
    have ha_pos : 0 < W.a x := W.a_pos x (Ioo_subset_Icc_self hxom) hx1
    have hψ : ψ x = (φ : ℝ → ℝ) x / W.a x := Set.indicator_of_mem hxom _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_pos.le (sq_nonneg _)), hψ, div_pow]
    have hdiv : W.a x * ((φ : ℝ → ℝ) x ^ 2 / W.a x ^ 2) = (φ : ℝ → ℝ) x ^ 2 * (W.a x)⁻¹ := by
      field_simp
    rw [hdiv]
    have hφB : ((φ : ℝ → ℝ) x) ^ 2 ≤ B ^ 2 := by
      have hnx : |(φ : ℝ → ℝ) x| ≤ B := by simpa [Real.norm_eq_abs] using hB x
      nlinarith [abs_nonneg ((φ : ℝ → ℝ) x), sq_abs ((φ : ℝ → ℝ) x)]
    exact mul_le_mul_of_nonneg_right hφB (inv_nonneg.2 ha_pos.le)
  exact hint_prod

private lemma isClosed_hasWeakLineDerivOn_omega0 (D : SpatialDomain) (W : DegenerateWeight D) :
    IsClosed {J : WeightedH1Jet D W |
      HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} := by
  classical
  have heq : {J : WeightedH1Jet D W |
      HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} =
      ⋂ φ : 𝓓(D.omega0Opens, ℝ),
        {J : WeightedH1Jet D W |
          (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) +
            ∫ x, (φ : ℝ → ℝ) x * J.deriv x = 0} := by
    ext J
    simp only [mem_ofPred_eq, mem_iInter]
    rw [hasWeakLineDerivOn_iff_testFunction]
    constructor
    · rintro ⟨_, _, _, h⟩ φ
      rw [show (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) =
          -∫ x, (φ : ℝ → ℝ) x * J.deriv x from h φ]
      ring
    · intro h
      refine ⟨inferInstance, J.locallyIntegrableOn_value_omega0,
        J.locallyIntegrableOn_deriv_omega0, fun φ ↦ ?_⟩
      simpa only [smul_eq_mul] using eq_neg_of_add_eq_zero_left (h φ)
  rw [heq]
  refine isClosed_iInter fun φ ↦ ?_
  let φ'Lp := (memLp_lineDeriv_testFunction D φ).toLp
    (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1)
  let ψLp := (memLp_testFunction_div_weight_omega0 (W := W) φ).toLp
    (D.omega0.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x)
  let F : WeightedH1Jet D W →L[ℝ] ℝ :=
    ((innerSL ℝ φ'Lp).comp (WeightedH1Jet.valueL D W)) +
      ((innerSL ℝ ψLp).comp (WeightedH1Jet.derivL D W))
  have hF_eq : ∀ J : WeightedH1Jet D W, F J =
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) + ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
    intro J
    have h_eq : volume.restrict D.omega = volume.restrict D.omega0 := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
      exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    have h1 : ⟪φ'Lp, J.value⟫_ℝ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x := by
      calc
        ⟪φ'Lp, J.value⟫_ℝ = ∫ x in D.omega0, ⟪φ'Lp x, J.value x⟫_ℝ := by
          rw [L2.inner_def]
          congr 1
        _ = ∫ x in D.omega0, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • J.value x := by
          refine integral_congr_ae ?_
          have hcoe : (φ'Lp : ℝ → ℝ) =ᵐ[volume.restrict D.omega0]
              fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
            rw [← h_eq]
            exact MemLp.coeFn_toLp (memLp_lineDeriv_testFunction D φ)
          filter_upwards [hcoe] with x hx
          simp only [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, mul_comm]
        _ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x := by
          simp only [← SpatialDomain.omega0Opens_coe]
          rw [setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ 1]
          simp only [smul_eq_mul]
    have h2 : ⟪ψLp, J.deriv⟫_ℝ = ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
      calc
        ⟪ψLp, J.deriv⟫_ℝ = ∫ x in D.omega0, W.a x * ⟪ψLp x, J.deriv x⟫_ℝ := by
          rw [L2.inner_def, integral_weightedMeasure]
          congr 1
        _ = ∫ x in D.omega0, (φ : ℝ → ℝ) x • J.deriv x := by
          refine integral_congr_ae ?_
          have hcoe : (ψLp : ℝ → ℝ) =ᵐ[volume.restrict D.omega0]
              D.omega0.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x := by
            rw [← h_eq]
            exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (MemLp.coeFn_toLp (memLp_testFunction_div_weight_omega0 (W := W) φ))
          filter_upwards [hcoe, ae_restrict_mem D.omega0Opens.isOpen.measurableSet] with x hψ hx
          simp only [RCLike.inner_apply, conj_trivial, hψ, smul_eq_mul]
          rw [Set.indicator_of_mem hx]
          have ha : W.a x ≠ 0 := (W.a_pos_omega0 hx).ne'
          field_simp
        _ = ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
          simp only [← SpatialDomain.omega0Opens_coe]
          rw [setIntegral_smul_eq_integral_smul (μ := volume) φ]
          simp only [smul_eq_mul]
    have hF_eval : F J = ⟪φ'Lp, J.value⟫_ℝ + ⟪ψLp, J.deriv⟫_ℝ := by
      simp only [F, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        WeightedH1Jet.valueL_apply, WeightedH1Jet.derivL_apply, innerSL_apply_apply]
    rw [hF_eval, h1, h2]
  have hpre : {J : WeightedH1Jet D W |
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) + ∫ x, (φ : ℝ → ℝ) x * J.deriv x = 0} =
      F ⁻¹' {(0 : ℝ)} := by
    ext J
    simp [hF_eq J]
  rw [hpre]
  exact isClosed_singleton.preimage F.continuous

private lemma isClosed_hasWeakLineDerivOn_omega (D : SpatialDomain) (W : DegenerateWeight D)
    (hweak : IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega) :
    IsClosed {J : WeightedH1Jet D W |
      HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} := by
  classical
  have heq : {J : WeightedH1Jet D W |
      HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} =
      ⋂ φ : 𝓓(D.omegaOpens, ℝ),
        {J : WeightedH1Jet D W |
          (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) +
            ∫ x, (φ : ℝ → ℝ) x * J.deriv x = 0} := by
    ext J
    simp only [mem_ofPred_eq, mem_iInter]
    rw [hasWeakLineDerivOn_iff_testFunction]
    constructor
    · rintro ⟨_, _, _, h⟩ φ
      rw [show (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) =
          -∫ x, (φ : ℝ → ℝ) x * J.deriv x from h φ]
      ring
    · intro h
      have hloc_der : LocallyIntegrableOn (J.deriv : ℝ → ℝ) D.omega volume :=
        fun _ _ ↦ ⟨D.omega, self_mem_nhdsWithin, J.integrableOn_deriv_of_inv_integrable hweak⟩
      refine ⟨inferInstance, J.locallyIntegrableOn_value_omega, hloc_der, fun φ ↦ ?_⟩
      simpa only [smul_eq_mul] using eq_neg_of_add_eq_zero_left (h φ)
  rw [heq]
  refine isClosed_iInter fun φ ↦ ?_
  let φ'Lp := (memLp_lineDeriv_testFunction D φ).toLp
    (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1)
  let ψLp := (memLp_testFunction_div_weight_omega (W := W) hweak φ).toLp
    (D.omega.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x)
  let F : WeightedH1Jet D W →L[ℝ] ℝ :=
    ((innerSL ℝ φ'Lp).comp (WeightedH1Jet.valueL D W)) +
      ((innerSL ℝ ψLp).comp (WeightedH1Jet.derivL D W))
  have hF_eq : ∀ J : WeightedH1Jet D W, F J =
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) + ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
    intro J
    have h1 : ⟪φ'Lp, J.value⟫_ℝ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x := by
      calc
        ⟪φ'Lp, J.value⟫_ℝ = ∫ x in D.omega, ⟪φ'Lp x, J.value x⟫_ℝ := by
          rw [L2.inner_def]
        _ = ∫ x in D.omega, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • J.value x := by
          refine integral_congr_ae ?_
          have hcoe : (φ'Lp : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
              fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 :=
            MemLp.coeFn_toLp (memLp_lineDeriv_testFunction D φ)
          filter_upwards [hcoe] with x hx
          simp only [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, mul_comm]
        _ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x := by
          simp only [← SpatialDomain.omegaOpens_coe]
          rw [setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ 1]
          simp only [smul_eq_mul]
    have h2 : ⟪ψLp, J.deriv⟫_ℝ = ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
      calc
        ⟪ψLp, J.deriv⟫_ℝ = ∫ x in D.omega, W.a x * ⟪ψLp x, J.deriv x⟫_ℝ := by
          rw [L2.inner_def, integral_weightedMeasure]
        _ = ∫ x in D.omega, (φ : ℝ → ℝ) x • J.deriv x := by
          refine integral_congr_ae ?_
          have hcoe : (ψLp : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
              D.omega.indicator fun x ↦ (φ : ℝ → ℝ) x / W.a x :=
            (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (MemLp.coeFn_toLp (memLp_testFunction_div_weight_omega (W := W) hweak φ))
          have hne1 : ∀ᵐ x ∂volume.restrict D.omega, x ≠ (1 : ℝ) :=
            ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))
          filter_upwards [hcoe, hne1, ae_restrict_mem measurableSet_Ioo] with x hψ hx1 hx
          simp only [RCLike.inner_apply, conj_trivial, hψ, smul_eq_mul]
          rw [Set.indicator_of_mem hx]
          have ha : W.a x ≠ 0 := (W.a_pos x (Ioo_subset_Icc_self hx) hx1).ne'
          field_simp
        _ = ∫ x, (φ : ℝ → ℝ) x * J.deriv x := by
          simp only [← SpatialDomain.omegaOpens_coe]
          rw [setIntegral_smul_eq_integral_smul (μ := volume) φ]
          simp only [smul_eq_mul]
    have hF_eval : F J = ⟪φ'Lp, J.value⟫_ℝ + ⟪ψLp, J.deriv⟫_ℝ := by
      simp only [F, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        WeightedH1Jet.valueL_apply, WeightedH1Jet.derivL_apply, innerSL_apply_apply]
    rw [hF_eval, h1, h2]
  have hpre : {J : WeightedH1Jet D W |
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * J.value x) + ∫ x, (φ : ℝ → ℝ) x * J.deriv x = 0} =
      F ⁻¹' {(0 : ℝ)} := by
    ext J
    simp [hF_eq J]
  rw [hpre]
  exact isClosed_singleton.preimage F.continuous

private lemma hasWeightedWeakDeriv_zero : HasWeightedWeakDeriv D W (0 : WeightedH1Jet D W) := by
  have hval : ((0 : WeightedH1Jet D W).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 := by
    change ((0 : Lp ℝ 2 (volume.restrict D.omega)) : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0
    exact Lp.coeFn_zero ℝ 2 (volume.restrict D.omega)
  have hder : ((0 : WeightedH1Jet D W).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 := by
    change ((0 : Lp ℝ 2 (weightedMeasure D W)) : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (Lp.coeFn_zero ℝ 2 (weightedMeasure D W))
  have hval0 : ((0 : WeightedH1Jet D W).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega0] 0 :=
    ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hval
  have hder0 : ((0 : WeightedH1Jet D W).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega0] 0 :=
    ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hder
  refine ⟨((hasWeakLineDerivOn_zero (μ := volume) (Ω := D.omega0Opens) (v := 1)).congr_ae
      (EventuallyEq.symm hval0)).congr_ae_deriv (EventuallyEq.symm hder0), fun _ ↦ ?_⟩
  exact ((hasWeakLineDerivOn_zero (μ := volume) (Ω := D.omegaOpens) (v := 1)).congr_ae
    (EventuallyEq.symm hval)).congr_ae_deriv (EventuallyEq.symm hder)

private lemma hasWeightedWeakDeriv_add {J K : WeightedH1Jet D W}
    (hJ : HasWeightedWeakDeriv D W J) (hK : HasWeightedWeakDeriv D W K) :
    HasWeightedWeakDeriv D W (J + K) := by
  have hval : ((J + K).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (J.value : ℝ → ℝ) + (K.value : ℝ → ℝ) := by
    rw [WeightedH1Jet.value_add]
    exact Lp.coeFn_add J.value K.value
  have hder : ((J + K).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (J.deriv : ℝ → ℝ) + (K.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_add]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (Lp.coeFn_add J.deriv K.deriv)
  have hval0 := ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hval
  have hder0 := ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hder
  refine ⟨((hJ.1.add hK.1).congr_ae (EventuallyEq.symm hval0)).congr_ae_deriv
      (EventuallyEq.symm hder0), fun hw ↦ ?_⟩
  exact (((hJ.2 hw).add (hK.2 hw)).congr_ae (EventuallyEq.symm hval)).congr_ae_deriv
    (EventuallyEq.symm hder)

private lemma hasWeightedWeakDeriv_smul (c : ℝ) {J : WeightedH1Jet D W}
    (hJ : HasWeightedWeakDeriv D W J) :
    HasWeightedWeakDeriv D W (c • J) := by
  have hval : ((c • J).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] c • (J.value : ℝ → ℝ) := by
    rw [WeightedH1Jet.value_smul]
    exact Lp.coeFn_smul c J.value
  have hder : ((c • J).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] c • (J.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_smul]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (Lp.coeFn_smul c J.deriv)
  have hval0 := ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hval
  have hder0 := ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl) hder
  refine ⟨((hJ.1.const_smul c).congr_ae (EventuallyEq.symm hval0)).congr_ae_deriv
      (EventuallyEq.symm hder0), fun hw ↦ ?_⟩
  exact (((hJ.2 hw).const_smul c).congr_ae (EventuallyEq.symm hval)).congr_ae_deriv
    (EventuallyEq.symm hder)

/-- Weak weighted Sobolev space `W¹_a(Ω)` as a closed submodule of `WeightedH1Jet D W`
(`main.tex:141`). A jet belongs to `W¹_a(Ω)` iff `u_x` is the weak derivative of `u` on
`Ω₀ = Ω \ {1}`, and globally on `Ω` whenever `1/a ∈ L¹(Ω)`. -/
def w1aSubmodule (D : SpatialDomain) (W : DegenerateWeight D) :
    ClosedSubmodule ℝ (WeightedH1Jet D W) where
  carrier := {J | HasWeightedWeakDeriv D W J}
  zero_mem' := hasWeightedWeakDeriv_zero
  add_mem' := hasWeightedWeakDeriv_add
  smul_mem' := hasWeightedWeakDeriv_smul
  isClosed' := by
    by_cases hweak : IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega
    · have heq : {J : WeightedH1Jet D W | HasWeightedWeakDeriv D W J} =
          {J | HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} ∩
          {J | HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} := by
        ext J
        simp [HasWeightedWeakDeriv, hweak]
      rw [heq]
      exact (isClosed_hasWeakLineDerivOn_omega0 D W).inter
        (isClosed_hasWeakLineDerivOn_omega D W hweak)
    · have heq : {J : WeightedH1Jet D W | HasWeightedWeakDeriv D W J} =
          {J | HasWeakLineDerivOn volume D.omega0Opens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1} := by
        ext J
        simp [HasWeightedWeakDeriv, hweak]
      rw [heq]
      exact isClosed_hasWeakLineDerivOn_omega0 D W

/-- Bundled Hilbert space `W¹_a(Ω)` as a submodule of `WeightedH1Jet D W`. -/
abbrev W1a (D : SpatialDomain) (W : DegenerateWeight D) :=
  (w1aSubmodule D W).toSubmodule

@[simp]
lemma mem_w1aSubmodule_iff {J : WeightedH1Jet D W} :
    J ∈ w1aSubmodule D W ↔ HasWeightedWeakDeriv D W J := by
  rfl

lemma ofW1pL_mem_w1aSubmodule (u : W1p volume D.omegaOpens 2) :
    WeightedH1Jet.ofW1pL D W u ∈ w1aSubmodule D W := by
  rw [mem_w1aSubmodule_iff]
  have hwd : HasWeakLineDerivOn volume D.omegaOpens
      ((WeightedH1Jet.ofW1pL D W u).value : ℝ → ℝ)
      ((WeightedH1Jet.ofW1pL D W u).deriv : ℝ → ℝ) 1 := by
    have hf := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1
    have hder_ae : (fun x ↦ (innerSL ℝ (W1p.gradient u x)) 1) =ᵐ[
        volume.restrict D.omega] ((WeightedH1Jet.ofW1pL D W u).deriv : ℝ → ℝ) := by
      have hae := (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
        (WeightedH1Jet.ofW1pL_deriv_ae u)
      refine EventuallyEq.symm hae |>.mono fun x hx ↦ ?_
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
      exact hx
    rw [WeightedH1Jet.ofW1pL_value]
    exact hf.congr_ae_deriv hder_ae
  exact ⟨hwd.mono D.omega0Opens_le_omegaOpens, fun _ ↦ hwd⟩

lemma ofSmoothFun_mem_w1aSubmodule (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    WeightedH1Jet.ofSmoothFun D W f hf ∈ w1aSubmodule D W := by
  rw [mem_w1aSubmodule_iff]
  have hdiff : ∀ x ∈ D.omega, HasLineDerivAt ℝ f (deriv f x) x 1 := by
    intro x hx
    have hnhds : D.omegaClosure ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hd : HasDerivAt f (deriv f x) x :=
      ((hf.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).differentiableAt hnhds).hasDerivAt
    simpa using hd.hasFDerivAt.hasLineDerivAt 1
  have hloc1 : LocallyIntegrableOn f D.omega volume :=
    (hf.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
  have hloc2 : LocallyIntegrableOn (deriv f) D.omega volume := by
    have hcont : ContinuousOn (deriv f) D.omega := by
      refine (hf.continuousOn_derivWithin (uniqueDiffOn_Icc D.c_lt_d) (by simp) |>.mono
        Ioo_subset_Icc_self).congr fun x hx ↦ ?_
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
    exact hcont.locallyIntegrableOn measurableSet_Ioo
  have hwd_f : HasWeakLineDerivOn volume D.omegaOpens f (deriv f) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 hdiff
  have hwd : HasWeakLineDerivOn volume D.omegaOpens
      ((WeightedH1Jet.ofSmoothFun D W f hf).value : ℝ → ℝ)
      ((WeightedH1Jet.ofSmoothFun D W f hf).deriv : ℝ → ℝ) 1 :=
    (hwd_f.congr_ae
      (EventuallyEq.symm (WeightedH1Jet.ofSmoothFun_value_ae D W f hf))).congr_ae_deriv
      (EventuallyEq.symm (WeightedH1Jet.ofSmoothFun_deriv_ae_omega D W f hf))
  exact ⟨hwd.mono D.omega0Opens_le_omegaOpens, fun _ ↦ hwd⟩

lemma h1aSubmodule_le_w1aSubmodule : h1aSubmodule D W ≤ w1aSubmodule D W := by
  rw [h1aSubmodule, Submodule.closure_le]
  rintro J ⟨f, hf, rfl⟩
  exact ofSmoothFun_mem_w1aSubmodule f hf

/-- Two elements of `W¹_a(Ω)` with equal `L²(Ω)` values have equal `L²(Ω, a dx)` derivatives. -/
lemma mem_w1aSubmodule_ext {J K : WeightedH1Jet D W} (hJ : J ∈ w1aSubmodule D W)
    (hK : K ∈ w1aSubmodule D W) (hval : J.value = K.value) : J = K := by
  have hsub : J - K ∈ w1aSubmodule D W := (w1aSubmodule D W).sub_mem hJ hK
  rw [mem_w1aSubmodule_iff] at hsub
  have hv0 : ((J - K).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega0] (0 : ℝ → ℝ) := by
    have h0 : (J - K).value = 0 := by rw [WeightedH1Jet.value_sub, hval, sub_self]
    rw [h0]
    exact ae_mono (Measure.restrict_mono D.omega0_subset_omega le_rfl)
      (Lp.coeFn_zero ℝ 2 (volume.restrict D.omega))
  have hwd0 : HasWeakLineDerivOn volume D.omega0Opens
      ((J - K).value : ℝ → ℝ) (0 : ℝ → ℝ) 1 :=
    (hasWeakLineDerivOn_zero (μ := volume) (Ω := D.omega0Opens) (v := 1)).congr_ae
      (EventuallyEq.symm hv0)
  have hd0 : ((J - K).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega0] 0 :=
    hsub.1.ae_eq hwd0
  have h_eq : volume.restrict D.omega = volume.restrict D.omega0 := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hd_w : ((J - K).deriv : ℝ → ℝ) =ᵐ[weightedMeasure D W] 0 :=
    (weightedMeasure_absolutelyContinuous D W).ae_le (ae_mono (le_of_eq h_eq) hd0)
  have hd_eq : (J - K).deriv = 0 := by
    ext1
    exact hd_w.trans (Lp.coeFn_zero ℝ 2 (weightedMeasure D W)).symm
  have hder : J.deriv = K.deriv := sub_eq_zero.1 (by rwa [← WeightedH1Jet.deriv_sub])
  exact WeightedH1Jet.ext hval hder

lemma W1a.ext_value {u v : W1a D W}
    (hval : (u : WeightedH1Jet D W).value = (v : WeightedH1Jet D W).value) : u = v :=
  Subtype.ext (mem_w1aSubmodule_ext u.2 v.2 hval)

end Subspaces

end Papers.arxiv_2103_08260


