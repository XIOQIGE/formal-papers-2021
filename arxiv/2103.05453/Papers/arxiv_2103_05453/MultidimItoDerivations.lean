module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05453.DerivativesAttribution
public import Papers.arxiv_2103_05453.MultifactorAttribution
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multivariable `C²` Itô Derivations for SABR and Multifactor Portfolios

Formalizes the general multivariable `ContDiff ℝ 2` Itô change-of-variables derivations of
Section 4 (`main.tex:513–514`, Eq. (21) at `main.tex:519`, Eq. (27) at
`main.tex:547`, and Eq. (40) at `main.tex:638`) of Hagan, Lesniewski, Skoufis, and Woodward (2021),
*Portfolio risk allocation through Shapley value* (`arXiv:2103.05453v1`), under standard Lean
axioms via `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_vector_predictable`:

1. `MultiWienerSpace` all-time vector `C²` Itô bridge connecting
   `multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener κ)` to
   `multiWienerLocalItoIntegral`.
2. General `ContDiff ℝ 2` SABR implied-volatility Itô formula (`sabr_impVol_contDiff_ito`).
3. General `ContDiff ℝ 2` SABR option-value decompositions (`sabr_optionValue_ito_riskDec`,
   `sabr_optionValue_ito_altRiskDec`, `compositeOptionValue_ito_riskDec`,
   `compositeOptionValue_ito_altRiskDec`).
4. General `n`-factor `ContDiff ℝ 2` portfolio P&L decomposition
   (`multifactor_optionValue_ito_decomposition`).
5. Non-polynomial `ContDiff ℝ 2` witness (`sabr_nonpoly_optionValue_ito_witness`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2103_05453

/-! ### 1. `MultiWienerSpace` all-time vector `C²` Itô bridge -/

/-- On `MultiWienerSpace κ`, `multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener κ)`
agrees with `multiWienerLocalItoIntegral`. -/
theorem multiLocalItoIntegral_isFilteredIndepPreBrownian_multiWiener_eq
    {κ : Type*} [Fintype κ] (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
    multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener κ) b =
      multiWienerLocalItoIntegral b := by
  rw [multiLocalItoIntegral_def, multiWienerLocalItoIntegral_def]

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

/-- All-time `MultiWienerSpace κ` specialization of `ito_formula_contDiff_vector_predictable`
via countable intersection over `T = (N : ℕ)`. -/
theorem multiWiener_ito_formula_contDiff_vector_all_time
    {d κ : Type*} [Fintype d] [Fintype κ]
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d}
    {σ : κ → ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d}
    {b : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d}
    (hX_pred : IsStronglyPredictable (multiWienerFiltration κ) X)
    (hX_cont : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ X t ω))
    (hσ : ∀ k j, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Set.Ioc 0 T) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      (X t ω).ofLp j = (X 0 ω).ofLp j +
        multiWienerLocalItoIntegral (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
        ∫ s in Set.Ioc 0 t, (b s ω).ofLp j ∂nnvolume) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      F (X t ω) - F (X 0 ω) =
        multiWienerLocalItoIntegral (fun k s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) t ω +
        ∫ s in Set.Ioc 0 t, (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  let hB := isFilteredIndepPreBrownian_multiWiener κ
  have hcB : ∀ k : κ, ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
        fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hN (N : ℕ) : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t ≤ (N : ℝ≥0),
      F (X t ω) - F (X 0 ω) =
        multiLocalItoIntegral hB (fun k s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) t ω +
        ∫ s in Set.Iic t, (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume :=
    hB.ito_formula_contDiff_vector_predictable hcB hF (T := (N : ℝ≥0)) hX_pred hX_cont hσ
      (fun j ↦ (hb j).mono fun ω hω ↦ show Integrable (fun s ↦ (b s ω).ofLp j)
        (nnvolume.restrict (Set.Iic (N : ℝ≥0))) from by
          rw [nnvolume_restrict_Iic_eq_Ioc]; exact hω N)
      (fun j ↦ (hX j).mono fun ω hω t _ ↦ by
        rw [multiLocalItoIntegral_isFilteredIndepPreBrownian_multiWiener_eq, integral_Iic_eq_Ioc]
        exact hω t)
  filter_upwards [ae_all_iff.mpr hN] with ω hω t; obtain ⟨N, hN_ge⟩ := exists_nat_ge (t : ℝ)
  simpa only [multiLocalItoIntegral_isFilteredIndepPreBrownian_multiWiener_eq, integral_Iic_eq_Ioc]
    using hω N t (by exact_mod_cast hN_ge)

private lemma isMultiLocalItoProcess_affine_time {κ : Type*} [Fintype κ] (τ₀ cτ : ℝ) :
    IsMultiLocalItoProcess (fun t (_ : MultiWienerSpace κ) ↦ τ₀ + cτ * (t : ℝ))
      (fun _ ↦ τ₀) (fun _ _ ↦ cτ) (fun _ _ _ ↦ 0) := by
  have h0 := (IsMultiLocalItoProcess.const (κ := κ) (ξ := fun _ ↦ (0 : ℝ))
    stronglyMeasurable_const).eq_indist
  have hc : Continuous (fun t : ℝ≥0 ↦ τ₀ + cτ * (t : ℝ)) :=
    continuous_const.add (continuous_const.mul NNReal.continuous_coe)
  refine ⟨(hc.measurable.comp
      (multiWienerFiltration κ).measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hc, stronglyMeasurable_const,
    .of_forall fun _ T ↦ integrableOn_const (hs := by simp [nnvolume_Ioc]),
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := multiWienerMeasure κ)).mpr
      stronglyMeasurable_zero, ?_⟩
  filter_upwards [h0] with ω hω t
  have hzero : multiWienerLocalItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 := by
    have ht := hω t; simp only [zero_add, integral_zero] at ht; exact ht.symm
  simp only [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, hzero, add_zero, mul_comm]

private lemma multiWiener_ito_of_coord_processes
    {d κ : Type*} [Finite d] [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : EuclideanSpace ℝ d →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {Y : d → ℝ≥0 → MultiWienerSpace κ → ℝ} {Y₀ : d → MultiWienerSpace κ → ℝ}
    {a : d → ℝ≥0 → MultiWienerSpace κ → ℝ} {b : d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hY : ∀ j, IsMultiLocalItoProcess (Y j) (Y₀ j) (a j) (b j)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      f (e (WithLp.toLp 2 fun j ↦ Y j t ω)) - f (e (WithLp.toLp 2 fun j ↦ Y₀ j ω)) =
        multiWienerLocalItoIntegral (fun k s ω' ↦ fderiv ℝ f
          (e (WithLp.toLp 2 fun j ↦ Y j s ω')) (e (WithLp.toLp 2 fun j ↦ b j k s ω'))) t ω +
        ∫ s in Set.Ioc 0 t,
          (fderiv ℝ f (e (WithLp.toLp 2 fun j ↦ Y j s ω)) (e (WithLp.toLp 2 fun j ↦ a j s ω)) +
            (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ f) (e (WithLp.toLp 2 fun j ↦ Y j s ω))
              (e (WithLp.toLp 2 fun j ↦ b j k s ω))
              (e (WithLp.toLp 2 fun j ↦ b j k s ω))) ∂nnvolume := by
  have : Fintype d := Fintype.ofFinite d
  let X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d := fun t ω ↦ WithLp.toLp 2 fun j ↦ Y j t ω
  let σ : κ → ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d :=
    fun k t ω ↦ WithLp.toLp 2 fun j ↦ b j k t ω
  let drift : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ d :=
    fun t ω ↦ WithLp.toLp 2 fun j ↦ a j t ω
  have hX_pred : IsStronglyPredictable (multiWienerFiltration κ) X := by
    let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace κ) := (multiWienerFiltration κ).predictable
    exact ((PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (hY j).isStronglyPredictable_X.measurable)).stronglyMeasurable
  have hX_cont : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ X t ω) :=
    (ae_all_iff.mpr fun j ↦ (hY j).ae_continuous_X).mono fun _ hω ↦
      (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).comp (continuous_pi hω)
  have hX_eq : ∀ j, ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, (X t ω).ofLp j = (X 0 ω).ofLp j +
      multiWienerLocalItoIntegral (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Set.Ioc 0 t, (drift s ω).ofLp j ∂nnvolume := fun j ↦ by
    filter_upwards [(hY j).eq_indist, (hY j).zero_ae_eq] with ω hω h0 t
    dsimp only [X, σ, drift, WithLp.ofLp_toLp]; rw [h0]; linarith [hω t]
  have hito := multiWiener_ito_formula_contDiff_vector_all_time (hf.comp e.contDiff)
    hX_pred hX_cont (fun k j ↦ (hY j).locallyBrownianIntegrable_diff k)
    (fun j ↦ (hY j).ae_integrableOn_drift) hX_eq
  have hfderiv1 (x v : EuclideanSpace ℝ d) : fderiv ℝ (f ∘ e) x v = fderiv ℝ f (e x) (e v) := by
    rw [(((hf.differentiable (by norm_num) (e x)).hasFDerivAt).comp x e.hasFDerivAt).fderiv]; rfl
  have hfderiv2 (x v w : EuclideanSpace ℝ d) :
      fderiv ℝ (fderiv ℝ (f ∘ e)) x v w = fderiv ℝ (fderiv ℝ f) (e x) (e v) (e w) := by
    have hfd1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (e x)
    have hder := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ d) E ℝ).flip e).hasFDerivAt.comp x
      (hfd1.hasFDerivAt.comp x e.hasFDerivAt)
    have hF_eq : fderiv ℝ (f ∘ e) =
        ⇑((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ d) E ℝ).flip e) ∘ fderiv ℝ f ∘ ⇑e := by
      ext z u; exact hfderiv1 z u
    rw [hF_eq, hder.fderiv]; rfl
  filter_upwards [hito, ae_all_iff.mpr fun j ↦ (hY j).zero_ae_eq] with ω hω h0 t
  have hX0 : X 0 ω = WithLp.toLp 2 fun j ↦ Y₀ j ω := by ext j; exact h0 j
  have ht := hω t; rw [hX0] at ht; simpa only [Function.comp_apply, hfderiv1, hfderiv2] using ht

/-! ### 2. Calculus helpers on `ℝ × ℝ × ℝ` and SABR Itô derivations -/

private def euclid3ToProd : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

private lemma euclid3ToProd_of_fn (g : Fin 3 → ℝ) :
    euclid3ToProd (WithLp.toLp 2 g) = (g 0, g 1, g 2) := rfl

private lemma hasDerivAt_prod3_fst {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun u ↦ f (u, p.2.1, p.2.2)) (fderiv ℝ f p (1, 0, 0)) p.1 :=
  (hf p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk
    ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))

private lemma hasDerivAt_prod3_snd {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun u ↦ f (p.1, u, p.2.2)) (fderiv ℝ f p (0, 1, 0)) p.2.1 :=
  (hf p).hasFDerivAt.comp_hasDerivAt p.2.1 ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))

private lemma hasDerivAt_prod3_trd {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun u ↦ f (p.1, p.2.1, u)) (fderiv ℝ f p (0, 0, 1)) p.2.2 :=
  (hf p).hasFDerivAt.comp_hasDerivAt p.2.2 ((hasDerivAt_const p.2.2 p.1).prodMk
    ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))

private lemma fderiv_prod3_eq {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p u : ℝ × ℝ × ℝ) :
    fderiv ℝ f p u = u.1 * deriv (fun τ' ↦ f (τ', p.2.1, p.2.2)) p.1 +
      u.2.1 * deriv (fun F' ↦ f (p.1, F', p.2.2)) p.2.1 +
      u.2.2 * deriv (fun σ' ↦ f (p.1, p.2.1, σ')) p.2.2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      u.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, smul_eq_mul, (hasDerivAt_prod3_fst hd p).deriv,
    (hasDerivAt_prod3_snd hd p).deriv, (hasDerivAt_prod3_trd hd p).deriv]

private lemma sndFDeriv_prod3_spatial_eq {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (p : ℝ × ℝ × ℝ) (v₁ w₁ v₂ w₂ : ℝ) :
    fderiv ℝ (fderiv ℝ f) p (0, v₁, w₁) (0, v₂, w₂) =
      (v₁ * v₂) * deriv (fun F' ↦ deriv (fun u ↦ f (p.1, u, p.2.2)) F') p.2.1 +
        (v₁ * w₂ + w₁ * v₂) * deriv (fun σ' ↦ deriv (fun u ↦ f (p.1, u, σ')) p.2.1) p.2.2 +
        (w₁ * w₂) * deriv (fun σ' ↦ deriv (fun u ↦ f (p.1, p.2.1, u)) σ') p.2.2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsym : fderiv ℝ (fderiv ℝ f) p (0, 1, 0) (0, 0, 1) =
      fderiv ℝ (fderiv ℝ f) p (0, 0, 1) (0, 1, 0) :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1, 0) (0, 0, 1)
  have hdir {q : ℝ → ℝ × ℝ × ℝ} {dq : ℝ × ℝ × ℝ} {x₀ : ℝ} (hq : HasDerivAt q dq x₀)
      (hx₀ : q x₀ = p) (w : ℝ × ℝ × ℝ) :
      deriv (fun u ↦ fderiv ℝ f (q u) w) x₀ = fderiv ℝ (fderiv ℝ f) p dq w := by
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (q x₀) := by
      rw [hx₀]; exact (hfd p).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (q x₀) hfd' |>.comp_hasDerivAt
      x₀ hq).deriv
  have hpF := (hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hpσ := (hasDerivAt_const p.2.2 p.1).prodMk
    ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have hFF : deriv (fun F' ↦ deriv (fun u ↦ f (p.1, u, p.2.2)) F') p.2.1 =
      fderiv ℝ (fderiv ℝ f) p (0, 1, 0) (0, 1, 0) := by
    rw [congr_arg (deriv · p.2.1) (funext fun F' ↦ (hasDerivAt_prod3_snd hd (p.1, F',
      p.2.2)).deriv)]
    exact hdir hpF rfl (0, 1, 0)
  have hFσ : deriv (fun σ' ↦ deriv (fun u ↦ f (p.1, u, σ')) p.2.1) p.2.2 =
      fderiv ℝ (fderiv ℝ f) p (0, 0, 1) (0, 1, 0) := by
    rw [congr_arg (deriv · p.2.2) (funext fun σ' ↦ (hasDerivAt_prod3_snd hd (p.1, p.2.1,
      σ')).deriv)]
    exact hdir hpσ rfl (0, 1, 0)
  have hσσ : deriv (fun σ' ↦ deriv (fun u ↦ f (p.1, p.2.1, u)) σ') p.2.2 =
      fderiv ℝ (fderiv ℝ f) p (0, 0, 1) (0, 0, 1) := by
    rw [congr_arg (deriv · p.2.2) (funext fun σ' ↦ (hasDerivAt_prod3_trd hd (p.1, p.2.1,
      σ')).deriv)]
    exact hdir hpσ rfl (0, 0, 1)
  have hv : ((0 : ℝ), v₁, w₁) = v₁ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      w₁ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hw : ((0 : ℝ), v₂, w₂) = v₂ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      w₂ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hFF, hFσ, hσσ, hsym]; ring

private lemma sabr_second_order_sum_eq {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (C : ℝ → ℝ) (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α τ : ℝ) (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    (1 / 2) * ∑ k : Fin 2, fderiv ℝ (fderiv ℝ f) (τ, F s ω, σProc s ω)
        (0, sabrForwardDiff C F σProc k s ω, sabrVolDiff ρ α σProc k s ω)
        (0, sabrForwardDiff C F σProc k s ω, sabrVolDiff ρ α σProc k s ω) =
      (1 / 2) * (σProc s ω) ^ 2 *
        (C (F s ω) ^ 2 * deriv (fun F' ↦ deriv (fun u ↦ f (τ, u, σProc s ω)) F') (F s ω) +
          2 * ρ * α * C (F s ω) * deriv (fun σ' ↦ deriv (fun u ↦ f (τ, u, σ')) (F s ω))
            (σProc s ω) +
          α ^ 2 * deriv (fun σ' ↦ deriv (fun u ↦ f (τ, F s ω, u)) σ') (σProc s ω)) := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [Fin.sum_univ_two]; simp_rw [sndFDeriv_prod3_spatial_eq hf, sabrForwardDiff_def,
    sabrVolDiff_def]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, mul_zero, add_zero, zero_add]
  linear_combination (1 / 2) * (σProc s ω) ^ 2 * α ^ 2 *
    deriv (fun σ' ↦ deriv (fun u ↦ f (τ, F s ω, u)) σ') (σProc s ω) * hsq

private lemma sabr_contDiff_ito_general {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (τ₀ cτ : ℝ) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      f (τ₀ + cτ * (t : ℝ), F t ω, σProc t ω) - f (τ₀, F₀ ω, σ₀ ω) =
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          deriv (fun F' ↦ f (τ₀ + cτ * (s : ℝ), F', σProc s ω')) (F s ω') *
              sabrForwardDiff C F σProc k s ω' +
            deriv (fun σ' ↦ f (τ₀ + cτ * (s : ℝ), F s ω', σ')) (σProc s ω') *
              sabrVolDiff ρ α σProc k s ω') t ω +
        ∫ s in Set.Ioc 0 t,
          (cτ * deriv (fun τ' ↦ f (τ', F s ω, σProc s ω)) (τ₀ + cτ * (s : ℝ)) +
            (1 / 2) * (σProc s ω) ^ 2 * (C (F s ω) ^ 2 *
                deriv (fun F' ↦ deriv (fun u ↦ f (τ₀ + cτ * (s : ℝ), u, σProc s ω)) F') (F s ω) +
              2 * ρ * α * C (F s ω) *
                deriv (fun σ' ↦ deriv (fun u ↦ f (τ₀ + cτ * (s : ℝ), u, σ')) (F s ω))
                  (σProc s ω) +
              α ^ 2 * deriv (fun σ' ↦ deriv (fun u ↦ f (τ₀ + cτ * (s : ℝ), F s ω, u)) σ')
                (σProc s ω))) ∂nnvolume := by
  let Y : Fin 3 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := ![fun t _ ↦ τ₀ + cτ * (t : ℝ), F, σProc]
  let Y₀ : Fin 3 → MultiWienerSpace (Fin 2) → ℝ := ![fun _ ↦ τ₀, F₀, σ₀]
  let a : Fin 3 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := ![fun _ _ ↦ cτ, fun _ _ ↦ 0, fun _ _ ↦ 0]
  let b : Fin 3 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    ![fun _ _ _ ↦ 0, sabrForwardDiff C F σProc, sabrVolDiff ρ α σProc]
  have hY : ∀ j : Fin 3, IsMultiLocalItoProcess (Y j) (Y₀ j) (a j) (b j) := fun j ↦ by
    fin_cases j
    · exact isMultiLocalItoProcess_affine_time τ₀ cτ
    · exact hF
    · exact hσ
  have hstoch : ∀ k (s : ℝ≥0) ω',
      fderiv ℝ f (euclid3ToProd (WithLp.toLp 2 fun j ↦ Y j s ω'))
        (euclid3ToProd (WithLp.toLp 2 fun j ↦ b j k s ω')) =
      deriv (fun F' ↦ f (τ₀ + cτ * (s : ℝ), F', σProc s ω')) (F s ω') *
          sabrForwardDiff C F σProc k s ω' +
        deriv (fun σ' ↦ f (τ₀ + cτ * (s : ℝ), F s ω', σ')) (σProc s ω') *
          sabrVolDiff ρ α σProc k s ω' := fun k s ω' ↦ by
    rw [euclid3ToProd_of_fn, euclid3ToProd_of_fn, fderiv_prod3_eq hf]
    simp only [Y, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply, zero_mul,
      zero_add]; ring
  filter_upwards [multiWiener_ito_of_coord_processes euclid3ToProd hf hY] with ω hω t
  have ht := hω t; simp_rw [hstoch, euclid3ToProd_of_fn] at ht
  simp only [Y, Y₀, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply] at ht
  refine ht.trans ?_; congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [fderiv_prod3_eq hf, sabr_second_order_sum_eq hf C F σProc hρ α (τ₀ + cτ * (s : ℝ)) s ω]; simp

/-- General `ContDiff ℝ 2` SABR implied-volatility Itô formula (`main.tex:513–514`) along any
`IsMultiLocalItoProcess` SABR pair `(F, σProc)` with `ρ ∈ [-1, 1]` and `∀ s ω, C (F s ω) ≠ 0`. -/
theorem sabr_impVol_contDiff_ito {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hC : ∀ s ω, C (F s ω) ≠ 0)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {σImp : ℝ × ℝ × ℝ → ℝ} (hσImp : ContDiff ℝ 2 σImp) (T : ℝ) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      σImp (T - (t : ℝ), F t ω, σProc t ω) - σImp (T, F₀ ω, σ₀ ω) =
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          (deriv (fun F' ↦ σImp (T - (s : ℝ), F', σProc s ω')) (F s ω') +
            deriv (fun σ' ↦ σImp (T - (s : ℝ), F s ω', σ')) (σProc s ω') *
              (ρ * α / C (F s ω'))) * sabrForwardDiff C F σProc k s ω' +
          deriv (fun σ' ↦ σImp (T - (s : ℝ), F s ω', σ')) (σProc s ω') *
            sabrOrthVegaDiff ρ α σProc k s ω') t ω +
        ∫ s in Set.Ioc 0 t,
          (-deriv (fun τ' ↦ σImp (τ', F s ω, σProc s ω)) (T - (s : ℝ)) +
            (1 / 2) * (σProc s ω) ^ 2 * (C (F s ω) ^ 2 *
                deriv (fun F' ↦ deriv (fun u ↦ σImp (T - (s : ℝ), u, σProc s ω)) F') (F s ω) +
              2 * ρ * α * C (F s ω) *
                deriv (fun σ' ↦ deriv (fun u ↦ σImp (T - (s : ℝ), u, σ')) (F s ω)) (σProc s ω) +
              α ^ 2 *
                deriv (fun σ' ↦ deriv (fun u ↦ σImp (T - (s : ℝ), F s ω, u)) σ') (σProc s ω)))
          ∂nnvolume := by
  have hgen := sabr_contDiff_ito_general hρ hF hσ hσImp T (-1)
  have hsub : ∀ u : ℝ, T + (-1 : ℝ) * u = T - u := fun u ↦ by ring
  have hint_eq : (fun k (s : ℝ≥0) ω' ↦
      (deriv (fun F' ↦ σImp (T - (s : ℝ), F', σProc s ω')) (F s ω') +
        deriv (fun σ' ↦ σImp (T - (s : ℝ), F s ω', σ')) (σProc s ω') *
          (ρ * α / C (F s ω'))) * sabrForwardDiff C F σProc k s ω' +
      deriv (fun σ' ↦ σImp (T - (s : ℝ), F s ω', σ')) (σProc s ω') *
        sabrOrthVegaDiff ρ α σProc k s ω') = fun k (s : ℝ≥0) ω' ↦
      deriv (fun F' ↦ σImp (T - (s : ℝ), F', σProc s ω')) (F s ω') *
          sabrForwardDiff C F σProc k s ω' +
        deriv (fun σ' ↦ σImp (T - (s : ℝ), F s ω', σ')) (σProc s ω') *
          sabrVolDiff ρ α σProc k s ω' := by
    ext k s ω'; rw [← sabrOrthVegaDiff_eq_residual C F σProc ρ α (hC s ω')]
    have hCs := hC s ω'; field_simp [hCs]; ring
  filter_upwards [hgen] with ω hω t
  have ht := hω t; simp_rw [hsub, neg_one_mul] at ht; rw [ht, hint_eq]

/-- General `ContDiff ℝ 2` SABR option-value risk decomposition (Eq. (21),
`main.tex:519`) in terms of the Bartlett delta `Δ^B` and orthogonalized volatility move
`b_σ^⊥ = sabrOrthVegaDiff ρ α σProc`, under `∀ s ω, C (F s ω) ≠ 0`. -/
theorem sabr_optionValue_ito_riskDec {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hC : ∀ s ω, C (F s ω) ≠ 0)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ 2 V) :
    let Δ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun s ω ↦ deriv (fun F' ↦ V ((s : ℝ), F', σProc s ω)) (F s ω)
    let Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun s ω ↦ deriv (fun σ' ↦ V ((s : ℝ), F s ω, σ')) (σProc s ω)
    let ΔB : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun s ω ↦ Δ s ω + ρ * (α / C (F s ω)) * Λ s ω
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      V ((t : ℝ), F t ω, σProc t ω) - V (0, F₀ ω, σ₀ ω) =
        ∫ s in Set.Ioc 0 t, (deriv (fun t' ↦ V (t', F s ω, σProc s ω)) (s : ℝ) +
          (1 / 2) * (σProc s ω) ^ 2 * (C (F s ω) ^ 2 *
              deriv (fun F' ↦ deriv (fun u ↦ V ((s : ℝ), u, σProc s ω)) F') (F s ω) +
            2 * ρ * α * C (F s ω) *
              deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), u, σ')) (F s ω)) (σProc s ω) +
            α ^ 2 * deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), F s ω, u)) σ') (σProc s ω)))
          ∂nnvolume +
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          ΔB s ω' * sabrForwardDiff C F σProc k s ω' +
            Λ s ω' * sabrOrthVegaDiff ρ α σProc k s ω') t ω := by
  intro Δ Λ ΔB
  have hgen := sabr_contDiff_ito_general hρ hF hσ hV 0 1
  simp only [zero_add, one_mul] at hgen
  have hint : (fun k (s : ℝ≥0) ω' ↦
      ΔB s ω' * sabrForwardDiff C F σProc k s ω' + Λ s ω' * sabrOrthVegaDiff ρ α σProc k s ω') =
      fun k (s : ℝ≥0) ω' ↦
        Δ s ω' * sabrForwardDiff C F σProc k s ω' + Λ s ω' * sabrVolDiff ρ α σProc k s ω' := by
    ext k s ω'; rw [← sabrOrthVegaDiff_eq_residual C F σProc ρ α (hC s ω')]
    dsimp only [ΔB]; have hCs := hC s ω'; field_simp [hCs]; ring
  filter_upwards [hgen] with ω hω t; rw [hω t, hint, add_comm]

/-- Alternative `ContDiff ℝ 2` SABR option-value risk decomposition (Eq. (27),
`main.tex:547`) in terms of the orthogonalized forward move `b_F^⊥` and Bartlett vega `Λ^B`,
under `α ≠ 0`. -/
theorem sabr_optionValue_ito_altRiskDec {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ≠ 0)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ 2 V) :
    let Δ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun s ω ↦ deriv (fun F' ↦ V ((s : ℝ), F', σProc s ω)) (F s ω)
    let Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun s ω ↦ deriv (fun σ' ↦ V ((s : ℝ), F s ω, σ')) (σProc s ω)
    let ΛB : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun s ω ↦ Λ s ω + ρ * (C (F s ω) / α) * Δ s ω
    let bFPerp : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k s ω ↦
      sabrForwardDiff C F σProc k s ω - (ρ * C (F s ω) / α) * sabrVolDiff ρ α σProc k s ω
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      V ((t : ℝ), F t ω, σProc t ω) - V (0, F₀ ω, σ₀ ω) =
        ∫ s in Set.Ioc 0 t, (deriv (fun t' ↦ V (t', F s ω, σProc s ω)) (s : ℝ) +
          (1 / 2) * (σProc s ω) ^ 2 * (C (F s ω) ^ 2 *
              deriv (fun F' ↦ deriv (fun u ↦ V ((s : ℝ), u, σProc s ω)) F') (F s ω) +
            2 * ρ * α * C (F s ω) *
              deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), u, σ')) (F s ω)) (σProc s ω) +
            α ^ 2 * deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), F s ω, u)) σ') (σProc s ω)))
          ∂nnvolume +
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          Δ s ω' * bFPerp k s ω' + ΛB s ω' * sabrVolDiff ρ α σProc k s ω') t ω := by
  intro Δ Λ ΛB bFPerp
  have hgen := sabr_contDiff_ito_general hρ hF hσ hV 0 1
  simp only [zero_add, one_mul] at hgen
  have hint : (fun k (s : ℝ≥0) ω' ↦
      Δ s ω' * bFPerp k s ω' + ΛB s ω' * sabrVolDiff ρ α σProc k s ω') =
      fun k (s : ℝ≥0) ω' ↦
        Δ s ω' * sabrForwardDiff C F σProc k s ω' + Λ s ω' * sabrVolDiff ρ α σProc k s ω' := by
    ext k s ω'; dsimp only [bFPerp, ΛB]; field_simp [hα]; ring
  filter_upwards [hgen] with ω hω t; rw [hω t, hint, add_comm]

private lemma contDiff_compositeOptionValue {B σImp : ℝ × ℝ × ℝ → ℝ}
    (hB : ContDiff ℝ 2 B) (hσImp : ContDiff ℝ 2 σImp) (T : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ compositeOptionValue B σImp T p.1 p.2.1 p.2.2) := by
  have hp1 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ T - p.1) := contDiff_const.sub contDiff_fst
  have hp2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hp3 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  simpa only [Function.comp_def, compositeOptionValue_def] using
    hB.comp (hp1.prodMk (hp2.prodMk (hσImp.comp (hp1.prodMk (hp2.prodMk hp3)))))

private lemma compositeOptionValue_partials {B σImp : ℝ × ℝ × ℝ → ℝ}
    (hB : ContDiff ℝ 2 B) (hσImp : ContDiff ℝ 2 σImp) (T t F σ : ℝ) :
    let qσ := (T - t, F, σ); let qB := (T - t, F, σImp qσ)
    deriv (fun t' ↦ compositeOptionValue B σImp T t' F σ) t =
        -(sabrTheta (deriv (fun u ↦ B (u, qB.2.1, qB.2.2)) qB.1)
          (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)
          (deriv (fun u ↦ σImp (u, qσ.2.1, qσ.2.2)) qσ.1)) ∧
      deriv (fun F' ↦ compositeOptionValue B σImp T t F' σ) F =
        sabrNaiveDelta (deriv (fun u ↦ B (qB.1, u, qB.2.2)) qB.2.1)
          (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)
          (deriv (fun u ↦ σImp (qσ.1, u, qσ.2.2)) qσ.2.1) ∧
      deriv (fun σ' ↦ compositeOptionValue B σImp T t F σ') σ =
        sabrNaiveVega (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)
          (deriv (fun u ↦ σImp (qσ.1, qσ.2.1, u)) qσ.2.2) := by
  intro qσ qB
  have hfB : HasFDerivAt B (triLinearMap (deriv (fun u ↦ B (u, qB.2.1, qB.2.2)) qB.1)
      (deriv (fun u ↦ B (qB.1, u, qB.2.2)) qB.2.1)
      (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)) qB := by
    convert (hB.differentiable (by norm_num) qB).hasFDerivAt
    exact ContinuousLinearMap.ext fun u ↦ by rw [fderiv_prod3_eq hB qB u, triLinearMap_apply]; ring
  have hfσ : HasFDerivAt σImp (triLinearMap (deriv (fun u ↦ σImp (u, qσ.2.1, qσ.2.2)) qσ.1)
      (deriv (fun u ↦ σImp (qσ.1, u, qσ.2.2)) qσ.2.1)
      (deriv (fun u ↦ σImp (qσ.1, qσ.2.1, u)) qσ.2.2)) qσ := by
    convert (hσImp.differentiable (by norm_num) qσ).hasFDerivAt
    exact ContinuousLinearMap.ext fun u ↦ by
      rw [fderiv_prod3_eq hσImp qσ u, triLinearMap_apply]; ring
  rw [sabrTheta_def, sabrNaiveDelta_def, sabrNaiveVega_def]
  exact ⟨(hasDerivAt_compositeOptionValue_time hfB hfσ).deriv,
    (hasDerivAt_compositeOptionValue_forward hfB hfσ).deriv,
    (hasDerivAt_compositeOptionValue_vol hfB hfσ).deriv⟩

/-- Composite SABR option-value decomposition (Eq. (21), `main.tex:519`) for
`compositeOptionValue B σImp T` when `B, σImp : ℝ × ℝ × ℝ → ℝ` are `ContDiff ℝ 2` and
`∀ s ω, C (F s ω) ≠ 0`, expressing first-order terms via `sabrTheta`, `bartlettDelta`, and
`sabrNaiveVega`. -/
theorem compositeOptionValue_ito_riskDec {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hC : ∀ s ω, C (F s ω) ≠ 0)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {B σImp : ℝ × ℝ × ℝ → ℝ} (hB : ContDiff ℝ 2 B) (hσImp : ContDiff ℝ 2 σImp) (T : ℝ) :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ compositeOptionValue B σImp T p.1 p.2.1 p.2.2
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      compositeOptionValue B σImp T (t : ℝ) (F t ω) (σProc t ω) -
          compositeOptionValue B σImp T 0 (F₀ ω) (σ₀ ω) =
        ∫ s in Set.Ioc 0 t,
          (let qσ := (T - (s : ℝ), F s ω, σProc s ω)
           let qB := (T - (s : ℝ), F s ω, σImp qσ)
           sabrTrueDrift (sabrTheta (deriv (fun u ↦ B (u, qB.2.1, qB.2.2)) qB.1)
               (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)
               (deriv (fun u ↦ σImp (u, qσ.2.1, qσ.2.2)) qσ.1))
             (deriv (fun F' ↦ deriv (fun u ↦ V ((s : ℝ), u, σProc s ω)) F') (F s ω))
             (deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), u, σ')) (F s ω)) (σProc s ω))
             (deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), F s ω, u)) σ') (σProc s ω))
             (σProc s ω) ρ α (C (F s ω))) ∂nnvolume +
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          let qσ := (T - (s : ℝ), F s ω', σProc s ω')
          let qB := (T - (s : ℝ), F s ω', σImp qσ)
          let dB_dσ := deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2
          let dσ_dσ := deriv (fun u ↦ σImp (qσ.1, qσ.2.1, u)) qσ.2.2
          bartlettDelta (deriv (fun u ↦ B (qB.1, u, qB.2.2)) qB.2.1) dB_dσ
              (deriv (fun u ↦ σImp (qσ.1, u, qσ.2.2)) qσ.2.1) dσ_dσ ρ α (C (F s ω')) *
              sabrForwardDiff C F σProc k s ω' +
            sabrNaiveVega dB_dσ dσ_dσ * sabrOrthVegaDiff ρ α σProc k s ω') t ω := by
  intro V
  have hdec := sabr_optionValue_ito_riskDec hρ hC hF hσ (contDiff_compositeOptionValue hB hσImp T)
  dsimp only at hdec; filter_upwards [hdec] with ω hω t; refine (hω t).trans ?_; congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    obtain ⟨hΘ, _, _⟩ := compositeOptionValue_partials hB hσImp T (s : ℝ) (F s ω) (σProc s ω)
    dsimp only [V] at hΘ ⊢; rw [hΘ, sabrTrueDrift_def]
  · congr 1; ext k s ω'
    obtain ⟨_, hΔ, hΛ⟩ := compositeOptionValue_partials hB hσImp T (s : ℝ) (F s ω') (σProc s ω')
    dsimp only [V] at hΔ hΛ ⊢; rw [hΔ, hΛ, bartlettDelta_eq_add_sabrNaiveVega]

/-- Alternative composite SABR option-value decomposition (Eq. (27), `main.tex:547`)
for `compositeOptionValue B σImp T` when `B, σImp : ℝ × ℝ × ℝ → ℝ` are `ContDiff ℝ 2` and `α ≠ 0`,
expressing first-order terms via `sabrTheta`, `sabrNaiveDelta`, and `bartlettVega`. -/
theorem compositeOptionValue_ito_altRiskDec {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ≠ 0)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc))
    {B σImp : ℝ × ℝ × ℝ → ℝ} (hB : ContDiff ℝ 2 B) (hσImp : ContDiff ℝ 2 σImp) (T : ℝ) :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ compositeOptionValue B σImp T p.1 p.2.1 p.2.2
    let bFPerp : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k s ω ↦
      sabrForwardDiff C F σProc k s ω - (ρ * C (F s ω) / α) * sabrVolDiff ρ α σProc k s ω
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      compositeOptionValue B σImp T (t : ℝ) (F t ω) (σProc t ω) -
          compositeOptionValue B σImp T 0 (F₀ ω) (σ₀ ω) =
        ∫ s in Set.Ioc 0 t,
          (let qσ := (T - (s : ℝ), F s ω, σProc s ω)
           let qB := (T - (s : ℝ), F s ω, σImp qσ)
           sabrTrueDrift (sabrTheta (deriv (fun u ↦ B (u, qB.2.1, qB.2.2)) qB.1)
               (deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2)
               (deriv (fun u ↦ σImp (u, qσ.2.1, qσ.2.2)) qσ.1))
             (deriv (fun F' ↦ deriv (fun u ↦ V ((s : ℝ), u, σProc s ω)) F') (F s ω))
             (deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), u, σ')) (F s ω)) (σProc s ω))
             (deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), F s ω, u)) σ') (σProc s ω))
             (σProc s ω) ρ α (C (F s ω))) ∂nnvolume +
        multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
          let qσ := (T - (s : ℝ), F s ω', σProc s ω')
          let qB := (T - (s : ℝ), F s ω', σImp qσ)
          let dB_dF := deriv (fun u ↦ B (qB.1, u, qB.2.2)) qB.2.1
          let dB_dσ := deriv (fun u ↦ B (qB.1, qB.2.1, u)) qB.2.2
          let dσ_dF := deriv (fun u ↦ σImp (qσ.1, u, qσ.2.2)) qσ.2.1
          sabrNaiveDelta dB_dF dB_dσ dσ_dF * bFPerp k s ω' +
            bartlettVega dB_dF dB_dσ dσ_dF (deriv (fun u ↦ σImp (qσ.1, qσ.2.1, u)) qσ.2.2)
              ρ α (C (F s ω')) * sabrVolDiff ρ α σProc k s ω') t ω := by
  intro V bFPerp
  have hdec := sabr_optionValue_ito_altRiskDec hρ hα hF hσ
    (contDiff_compositeOptionValue hB hσImp T)
  dsimp only at hdec; filter_upwards [hdec] with ω hω t; refine (hω t).trans ?_; congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    obtain ⟨hΘ, _, _⟩ := compositeOptionValue_partials hB hσImp T (s : ℝ) (F s ω) (σProc s ω)
    dsimp only [V] at hΘ ⊢; rw [hΘ, sabrTrueDrift_def]
  · congr 1; ext k s ω'
    obtain ⟨_, hΔ, hΛ⟩ := compositeOptionValue_partials hB hσImp T (s : ℝ) (F s ω') (σProc s ω')
    dsimp only [V] at hΔ hΛ ⊢; rw [hΔ, hΛ, bartlettVega_eq_add_sabrNaiveDelta]

/-! ### 3. General `n`-factor `ContDiff ℝ 2` portfolio P&L decomposition -/

private def euclidSuccToProd (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ × (Fin n → ℝ) :=
  (EuclideanSpace.proj 0).prod (ContinuousLinearMap.pi fun j : Fin n ↦ EuclideanSpace.proj j.succ)

private lemma euclidSuccToProd_of_fn {n : ℕ} (g : Fin (n + 1) → ℝ) :
    euclidSuccToProd n (WithLp.toLp 2 g) = (g 0, fun j : Fin n ↦ g j.succ) := by
  ext <;> simp [euclidSuccToProd]

private lemma factorDelta_eq_fderiv_prodN {n : ℕ} {V : ℝ × (Fin n → ℝ) → ℝ}
    (hd : Differentiable ℝ V) (t : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    factorDelta (fun τ y ↦ V (τ, y)) t x j = fderiv ℝ V (t, x) (0, Pi.single j (1 : ℝ)) := by
  have hd_x : HasFDerivAt ((fun τ y ↦ V (τ, y)) t)
      ((fderiv ℝ V (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) x :=
    (hd (t, x)).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simpa using factorDelta_eq_fderiv (V := fun τ y ↦ V (τ, y)) hd_x j

private lemma fderiv_prodN_eq {n : ℕ} {V : ℝ × (Fin n → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (t : ℝ) (x : Fin n → ℝ) (u : ℝ) (v : Fin n → ℝ) :
    fderiv ℝ V (t, x) (u, v) = u * deriv (fun t' ↦ V (t', x)) t +
      ∑ j : Fin n, factorDelta (fun τ y ↦ V (τ, y)) t x j * v j := by
  have hd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hd_t : HasDerivAt (fun t' ↦ V (t', x)) (fderiv ℝ V (t, x) (1, 0)) t :=
    (hd (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have huv : (u, v) = u • ((1 : ℝ), (0 : Fin n → ℝ)) +
      ∑ j : Fin n, v j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [huv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hd_t.deriv, factorDelta_eq_fderiv_prodN hd]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sndFDeriv_prodN_spatial_eq {n : ℕ} {V : ℝ × (Fin n → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (t : ℝ) (x v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ V) (t, x) (0, v) (0, w) = ∑ j : Fin n, ∑ k : Fin n,
      deriv (fun u ↦ factorDelta (fun τ y ↦ V (τ, y)) t (Function.update x k u) j) (x k) *
        (v j * w k) := by
  have hd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hfd : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hentry (j k : Fin n) :
      deriv (fun u ↦ factorDelta (fun τ y ↦ V (τ, y)) t (Function.update x k u) j) (x k) =
        fderiv ℝ (fderiv ℝ V) (t, x) (0, Pi.single j (1 : ℝ)) (0, Pi.single k (1 : ℝ)) := by
    simp_rw [fun u ↦ factorDelta_eq_fderiv_prodN hd t (Function.update x k u) j]
    have hpath : HasDerivAt (fun u ↦ (t, Function.update x k u)) (0, Pi.single k (1 : ℝ)) (x k) :=
      (hasDerivAt_const (x k) t).prodMk (hasDerivAt_pi.mpr fun r ↦ by
        by_cases hr : r = k
        · subst hr; simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x r)
        · simpa only [Function.update_of_ne hr, Pi.single_eq_of_ne hr] using
            hasDerivAt_const (x k) (x r))
    have h0 : (t, Function.update x k (x k)) = (t, x) := by simp
    have hfd' : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (t, x))
        (t, Function.update x k (x k)) := by rw [h0]; exact (hfd (t, x)).hasFDerivAt
    refine ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j (1 : ℝ))).hasFDerivAt.comp
      (t, Function.update x k (x k)) hfd' |>.comp_hasDerivAt (x k) hpath).deriv.trans ?_
    exact (hV.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hv : ((0 : ℝ), v) = ∑ j : Fin n, v j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have hw : ((0 : ℝ), w) = ∑ k : Fin n, w k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hentry]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- General `n`-factor `ContDiff ℝ 2` portfolio P&L decomposition (`main.tex:638`) via
`ito_formula_contDiff_vector_predictable`: expresses `V (t, X_t) - V (0, X₀)` as the time-plus-
Hessian Lebesgue drift `∂V/∂t + multifactorHessianDrift (∇²V) ρ D` plus the `i`-conditioned
martingale integral `∫ 𝔇_i dX_i + ∑_{j ≠ i} ∫ Δ_j dX^⊥_{i,j}` for symmetric `ρ` and
`∀ s ω, D i s ω ≠ 0`. -/
theorem multifactor_optionValue_ito_decomposition {n m : ℕ}
    {V : ℝ × (Fin n → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    {X : Fin n → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ}
    {X₀ : Fin n → MultiWienerSpace (Fin m) → ℝ} {A : Fin n → Fin m → ℝ}
    {D : Fin n → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ} {ρ : Fin n → Fin n → ℝ}
    (hX : ∀ j, IsMultiLocalItoProcess (X j) (X₀ j) (fun _ _ ↦ 0) (multifactorDiff A D j))
    (hA : ∀ j k, ∑ l : Fin m, A j l * A k l = ρ j k)
    (hρ : ∀ j k, ρ j k = ρ k j) (i : Fin n) (hDi : ∀ s ω, D i s ω ≠ 0) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin m)), ∀ t : ℝ≥0,
      V ((t : ℝ), fun j ↦ X j t ω) - V (0, fun j ↦ X₀ j ω) =
        ∫ s in Set.Ioc 0 t,
          (deriv (fun t' ↦ V (t', fun j ↦ X j s ω)) (s : ℝ) +
            multifactorHessianDrift (fun j k ↦ deriv (fun u ↦ factorDelta (fun τ y ↦ V (τ, y))
              (s : ℝ) (Function.update (fun r ↦ X r s ω) k u) j) (X k s ω))
              ρ (fun j ↦ D j s ω)) ∂nnvolume +
        multiWienerLocalItoIntegral (fun l (s : ℝ≥0) ω' ↦
          let Δ : Fin n → ℝ := factorDelta (fun τ y ↦ V (τ, y)) (s : ℝ) (fun j ↦ X j s ω')
          corrAdjustedSensitivity ρ (fun j ↦ D j s ω') Δ i * multifactorDiff A D i l s ω' +
            ∑ j ∈ Finset.univ.erase i, Δ j * (multifactorDiff A D j l s ω' -
              ρ j i * (D j s ω' / D i s ω') * multifactorDiff A D i l s ω')) t ω := by
  let Y : Fin (n + 1) → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ := Fin.cons (fun t _ ↦ (t : ℝ)) X
  let Y₀ : Fin (n + 1) → MultiWienerSpace (Fin m) → ℝ := Fin.cons (fun _ ↦ 0) X₀
  let a : Fin (n + 1) → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ :=
    Fin.cons (fun _ _ ↦ 1) (fun _ _ _ ↦ 0)
  let b : Fin (n + 1) → Fin m → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ :=
    Fin.cons (fun _ _ _ ↦ 0) (fun j ↦ multifactorDiff A D j)
  have hY : ∀ j : Fin (n + 1), IsMultiLocalItoProcess (Y j) (Y₀ j) (a j) (b j) :=
    Fin.cases (by simpa only [Y, Y₀, a, b, Fin.cons_zero, zero_add, one_mul] using
      isMultiLocalItoProcess_affine_time (κ := Fin m) 0 1) hX
  have hstoch : ∀ l (s : ℝ≥0) ω',
      fderiv ℝ V (euclidSuccToProd n (WithLp.toLp 2 fun j ↦ Y j s ω'))
        (euclidSuccToProd n (WithLp.toLp 2 fun j ↦ b j l s ω')) =
      corrAdjustedSensitivity ρ (fun j ↦ D j s ω')
          (factorDelta (fun τ y ↦ V (τ, y)) (s : ℝ) (fun j ↦ X j s ω')) i *
          multifactorDiff A D i l s ω' +
        ∑ j ∈ Finset.univ.erase i,
          factorDelta (fun τ y ↦ V (τ, y)) (s : ℝ) (fun j ↦ X j s ω') j *
            (multifactorDiff A D j l s ω' -
              ρ j i * (D j s ω' / D i s ω') * multifactorDiff A D i l s ω') := fun l s ω' ↦ by
    rw [euclidSuccToProd_of_fn, euclidSuccToProd_of_fn]
    simp only [Y, b, Fin.cons_zero, Fin.cons_succ]; rw [fderiv_prodN_eq hV, zero_mul, zero_add]
    simpa only [orthResidualMove_def] using (corrAdjusted_decomposition_eq ρ (fun j ↦ D j s ω')
      (factorDelta (fun τ y ↦ V (τ, y)) (s : ℝ) (fun j ↦ X j s ω'))
      (fun j ↦ multifactorDiff A D j l s ω') i (hρ i) (hDi s ω')).symm
  filter_upwards [multiWiener_ito_of_coord_processes (euclidSuccToProd n) hV hY] with ω hω t
  have ht := hω t; simp_rw [hstoch, euclidSuccToProd_of_fn] at ht
  simp only [Y, Y₀, a, b, Fin.cons_zero, Fin.cons_succ] at ht
  refine ht.trans ?_; rw [add_comm]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [fderiv_prodN_eq hV, one_mul]; simp_rw [mul_zero, Finset.sum_const_zero, add_zero]
  congr 1; simp_rw [sndFDeriv_prodN_spatial_eq hV, multifactorDiff_def]
  rw [multifactorHessianDrift_def]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [show ∑ l : Fin m, (D j s ω * A j l) * (D k s ω * A k l) =
      (∑ l : Fin m, A j l * A k l) * D j s ω * D k s ω from by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring, hA j k]

/-! ### 4. Non-polynomial `ContDiff ℝ 2` SABR witness -/

private lemma nonpoly_val_partials (t F σ : ℝ) :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ Real.cos p.2.1 + Real.exp (-p.1) * Real.sin p.2.2
    deriv (fun t' ↦ V (t', F, σ)) t = -Real.exp (-t) * Real.sin σ ∧
      deriv (fun F' ↦ V (t, F', σ)) F = -Real.sin F ∧
      deriv (fun σ' ↦ V (t, F, σ')) σ = Real.exp (-t) * Real.cos σ ∧
      deriv (fun F' ↦ deriv (fun u ↦ V (t, u, σ)) F') F = -Real.cos F ∧
      deriv (fun σ' ↦ deriv (fun u ↦ V (t, u, σ')) F) σ = 0 ∧
      deriv (fun σ' ↦ deriv (fun u ↦ V (t, F, u)) σ') σ = -Real.exp (-t) * Real.sin σ := by
  intro V
  have hF (F' σ' : ℝ) : HasDerivAt (fun u ↦ V (t, u, σ')) (-Real.sin F') F' := by
    simpa only [V] using (Real.hasDerivAt_cos F').add_const (Real.exp (-t) * Real.sin σ')
  have hσ (σ' : ℝ) : HasDerivAt (fun u ↦ V (t, F, u)) (Real.exp (-t) * Real.cos σ') σ' := by
    simpa only [V] using ((Real.hasDerivAt_sin σ').const_mul (Real.exp (-t))).const_add (Real.cos F)
  exact ⟨(((hasDerivAt_id t).neg.exp.mul_const (Real.sin σ)).const_add (Real.cos F)).congr_deriv
      (by simp [id]) |>.deriv,
    (hF F σ).deriv, (hσ σ).deriv,
    by simp_rw [fun F' ↦ (hF F' σ).deriv]; exact (Real.hasDerivAt_sin F).neg.deriv,
    by simp_rw [fun σ' ↦ (hF F σ').deriv]; exact (hasDerivAt_const σ (-Real.sin F)).deriv,
    by simp_rw [fun σ' ↦ (hσ σ').deriv]; simpa only [mul_neg, neg_mul] using
      ((Real.hasDerivAt_cos σ).const_mul (Real.exp (-t))).deriv⟩

/-- Genuine non-polynomial `ContDiff ℝ 2` instantiation of `sabr_optionValue_ito_riskDec` and
`sabr_optionValue_ito_altRiskDec` for `V(t, F, σ) = cos F + exp(-t) sin σ` along the correlated
normal-SABR solution `(sabrNormalForward 1 1 (1 / 2) 2, sabrExpVol 1 (1 / 2) 2)`. -/
theorem sabr_nonpoly_optionValue_ito_witness :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ Real.cos p.2.1 + Real.exp (-p.1) * Real.sin p.2.2
    let F := sabrNormalForward 1 1 (1 / 2) 2; let σProc := sabrExpVol 1 (1 / 2) 2
    let Δ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun s ω ↦ -Real.sin (F s ω)
    let Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun s ω ↦ Real.exp (-(s : ℝ)) * Real.cos (σProc s ω)
    let ΔB : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun s ω ↦ Δ s ω + 1 * Λ s ω
    let ΛB : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun s ω ↦ Λ s ω + (1 / 4) * Δ s ω
    let bF := sabrForwardDiff (fun _ ↦ 1) F σProc; let bσ := sabrVolDiff (1 / 2) 2 σProc
    let bσPerp := sabrOrthVegaDiff (1 / 2) 2 σProc
    let bFPerp : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun k s ω ↦ bF k s ω - (1 / 4) * bσ k s ω
    ContDiff ℝ 2 V ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
        V ((t : ℝ), F t ω, σProc t ω) - V (0, 1, 1) =
          ∫ s in Set.Ioc 0 t, (-Real.exp (-(s : ℝ)) * Real.sin (σProc s ω) +
            (1 / 2) * (σProc s ω) ^ 2 * (-Real.cos (F s ω) +
              4 * (-Real.exp (-(s : ℝ)) * Real.sin (σProc s ω)))) ∂nnvolume +
          multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
            ΔB s ω' * bF k s ω' + Λ s ω' * bσPerp k s ω') t ω) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
        V ((t : ℝ), F t ω, σProc t ω) - V (0, 1, 1) =
          ∫ s in Set.Ioc 0 t, (-Real.exp (-(s : ℝ)) * Real.sin (σProc s ω) +
            (1 / 2) * (σProc s ω) ^ 2 * (-Real.cos (F s ω) +
              4 * (-Real.exp (-(s : ℝ)) * Real.sin (σProc s ω)))) ∂nnvolume +
          multiWienerLocalItoIntegral (fun k (s : ℝ≥0) ω' ↦
            Δ s ω' * bFPerp k s ω' + ΛB s ω' * bσ k s ω') t ω) := by
  intro V F σProc Δ Λ ΔB ΛB bF bσ bσPerp bFPerp
  have hV : ContDiff ℝ 2 V := (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).add
    ((Real.contDiff_exp.comp contDiff_fst.neg).mul
      (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrisk := sabr_optionValue_ito_riskDec hρ (fun _ _ ↦ one_ne_zero)
    (isMultiLocalItoProcess_sabrNormalForward 1 1 hρ 2)
    (isMultiLocalItoProcess_sabrExpVol 1 hρ 2) hV
  have halt := sabr_optionValue_ito_altRiskDec hρ (by norm_num : (2 : ℝ) ≠ 0)
    (isMultiLocalItoProcess_sabrNormalForward 1 1 hρ 2)
    (isMultiLocalItoProcess_sabrExpVol 1 hρ 2) hV
  dsimp only at hrisk halt; have hp := nonpoly_val_partials
  have hdrift (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
      deriv (fun t' ↦ V (t', F s ω, σProc s ω)) (s : ℝ) +
        (1 / 2) * (σProc s ω) ^ 2 * (1 ^ 2 *
            deriv (fun F' ↦ deriv (fun u ↦ V ((s : ℝ), u, σProc s ω)) F') (F s ω) +
          2 * (1 / 2) * 2 * 1 *
            deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), u, σ')) (F s ω)) (σProc s ω) +
          2 ^ 2 * deriv (fun σ' ↦ deriv (fun u ↦ V ((s : ℝ), F s ω, u)) σ') (σProc s ω)) =
      -Real.exp (-(s : ℝ)) * Real.sin (σProc s ω) + (1 / 2) * (σProc s ω) ^ 2 *
        (-Real.cos (F s ω) + 4 * (-Real.exp (-(s : ℝ)) * Real.sin (σProc s ω))) := by
    have h := hp (s : ℝ) (F s ω) (σProc s ω); dsimp only [V] at h
    rw [h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]; ring
  refine ⟨hV, ?_, ?_⟩
  · filter_upwards [hrisk] with ω hω t; refine (hω t).trans ?_; congr 1
    · exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hdrift s ω
    · congr 1; ext k s ω'; have h := hp (s : ℝ) (F s ω') (σProc s ω')
      rw [h.2.1, h.2.2.1]; dsimp only [ΔB, bF, bσPerp]; ring
  · filter_upwards [halt] with ω hω t; refine (hω t).trans ?_; congr 1
    · exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hdrift s ω
    · congr 1; ext k s ω'; have h := hp (s : ℝ) (F s ω') (σProc s ω')
      rw [h.2.1, h.2.2.1]; dsimp only [bFPerp, ΛB, bF, bσ]; ring

end Papers.arxiv_2103_05453
