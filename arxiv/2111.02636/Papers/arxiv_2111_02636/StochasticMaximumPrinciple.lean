module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02636.Defs
public import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bensoussan Stochastic Maximum Principle for `arXiv:2111.02636`

Formalizes Bensoussan's stochastic maximum principle (`stochasticMaximumPrinciple_linear` and
`stochasticMaximumPrinciple_legendreCost`) for $dx_t = u_t\,dt + v_t\,dB_t$, $x_0 = a$, under
standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 1. General-Cost Control Functional and Optimal Control -/

section CostFunctionalOf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Optimal control cost functional for running cost `f` and terminal cost `Φ`. -/
def costFunctionalOf (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (a : State n)
    (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T, f t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
    Φ (controlledState hB a u v T ω)) ∂P

/-- Definitional unfolding of `costFunctionalOf`. -/
theorem costFunctionalOf_def (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (a : State n)
    (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ) :
    costFunctionalOf hB T a f Φ = fun u v ↦ ∫ ω, ((∫ t in Set.Ioc 0 T,
      f t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
      Φ (controlledState hB a u v T ω)) ∂P := by rfl

/-- Pointwise evaluation of `costFunctionalOf`. -/
@[simp] theorem costFunctionalOf_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ)
    (Φ : State n → ℝ) (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) :
    costFunctionalOf hB T a f Φ u v = ∫ ω, ((∫ t in Set.Ioc 0 T,
      f t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
      Φ (controlledState hB a u v T ω)) ∂P := by rfl

/-- Identification of `costFunctional` with `costFunctionalOf` at `legendreCost H`. -/
theorem costFunctional_eq_costFunctionalOf (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ) :
    costFunctional hB T a H Φ = costFunctionalOf hB T a (legendreCost H) Φ := by
  funext u v; rw [costFunctional_apply, costFunctionalOf_apply]

/-- Optimal control predicate for general running cost `f` and terminal cost `Φ`. -/
def IsOptimalControlOf (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (a : State n)
    (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ)
    (uStar : ℝ≥0 → Ω → State n) (vStar : ℝ≥0 → Ω → MatrixSpace n d) : Prop :=
  IsAdmissibleControl ℱ P uStar vStar ∧ ∀ u v, IsAdmissibleControl ℱ P u v →
    costFunctionalOf hB T a f Φ uStar vStar ≤ costFunctionalOf hB T a f Φ u v

/-- Definitional unfolding of `IsOptimalControlOf`. -/
theorem isOptimalControlOf_def (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (a : State n)
    (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ)
    (uStar : ℝ≥0 → Ω → State n) (vStar : ℝ≥0 → Ω → MatrixSpace n d) :
    IsOptimalControlOf hB T a f Φ uStar vStar =
      (IsAdmissibleControl ℱ P uStar vStar ∧ ∀ u v, IsAdmissibleControl ℱ P u v →
        costFunctionalOf hB T a f Φ uStar vStar ≤ costFunctionalOf hB T a f Φ u v) := by rfl

/-- Definitional `↔` characterization of `IsOptimalControlOf`. -/
@[simp] theorem isOptimalControlOf_iff {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ}
    {Φ : State n → ℝ} {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d} :
    IsOptimalControlOf hB T a f Φ uStar vStar ↔
      IsAdmissibleControl ℱ P uStar vStar ∧ ∀ u v, IsAdmissibleControl ℱ P u v →
        costFunctionalOf hB T a f Φ uStar vStar ≤ costFunctionalOf hB T a f Φ u v := by rfl

/-- `IsOptimalControl` coincides with `IsOptimalControlOf` at `legendreCost H`. -/
theorem isOptimalControl_iff_isOptimalControlOf {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d} :
    IsOptimalControl hB T a H Φ uStar vStar ↔
      IsOptimalControlOf hB T a (legendreCost H) Φ uStar vStar := by
  rw [isOptimalControl_iff, isOptimalControlOf_iff, costFunctional_eq_costFunctionalOf]

end CostFunctionalOf

/-! ### 2. Measurability, Predictability, and Integrability Bridges -/

section PhaseHelpers

variable {n d : ℕ}

private def phaseF (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ)
    (t : ℝ≥0) (w : PhaseSpace n d) : ℝ := f t (phaseX w) (phaseY w) (phaseZ w)

private def phaseInlCLM (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (State n) (DualSpace n d))).toContinuousLinearMap

private def phaseMidCLM (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInlCLM n d)

private def phaseInrCLM (n d : ℕ) : MatrixSpace n d →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInrCLM n d)

private lemma phaseInlCLM_apply (x : State n) : phaseInlCLM n d x = mkPhase x 0 0 := by
  dsimp only [phaseInlCLM]; rw [mkPhase_def]; dsimp only; rw [mkDual_zero]; rfl

private lemma phaseMidCLM_apply (u : State n) : phaseMidCLM n d u = mkPhase 0 u 0 := by
  dsimp only [phaseMidCLM]
  rw [ContinuousLinearMap.comp_apply, dualInlCLM_apply, phaseDualInrCLM_apply, mkPhase_def]

private lemma phaseInrCLM_apply (v : MatrixSpace n d) : phaseInrCLM n d v = mkPhase 0 0 v := by
  dsimp only [phaseInrCLM]
  rw [ContinuousLinearMap.comp_apply, dualInrCLM_apply, phaseDualInrCLM_apply, mkPhase_def]

private lemma phaseInlCLM_add (x u : State n) (v : MatrixSpace n d) :
    mkPhase 0 u v + phaseInlCLM n d x = mkPhase x u v := by
  rw [phaseInlCLM_apply, ← mkPhase_add, zero_add, add_zero, add_zero]

private lemma phaseMidCLM_add (x u : State n) (v : MatrixSpace n d) :
    mkPhase x 0 v + phaseMidCLM n d u = mkPhase x u v := by
  rw [phaseMidCLM_apply, ← mkPhase_add, add_zero, zero_add, add_zero]

private lemma phaseInrCLM_add (x u : State n) (v : MatrixSpace n d) :
    mkPhase x u 0 + phaseInrCLM n d v = mkPhase x u v := by
  rw [phaseInrCLM_apply, ← mkPhase_add, add_zero, add_zero, zero_add]

private lemma gradient_comp_add_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {c : F} {L : E →L[ℝ] F} (proj : F → E) {y : E}
    (hg : DifferentiableAt ℝ g (c + L y)) (h_adj : ∀ u h, ⟪u, L h⟫_ℝ = ⟪proj u, h⟫_ℝ) :
    gradient (fun y' ↦ g (c + L y')) y = proj (gradient g (c + L y)) := by
  have hfd := hg.hasGradientAt.hasFDerivAt.comp y (L.hasFDerivAt.const_add c)
  have hgr : HasGradientAt (fun y' ↦ g (c + L y')) (proj (gradient g (c + L y))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, h_adj]
  exact hgr.gradient

private lemma phaseInl_adj (w : PhaseSpace n d) (h : State n) :
    ⟪w, phaseInlCLM n d h⟫_ℝ = ⟪phaseX w, h⟫_ℝ := by
  rw [← mkPhase_eta w, phaseInlCLM_apply, inner_mkPhase, phaseX_mkPhase]; simp

private lemma phaseMid_adj (w : PhaseSpace n d) (h : State n) :
    ⟪w, phaseMidCLM n d h⟫_ℝ = ⟪phaseY w, h⟫_ℝ := by
  rw [← mkPhase_eta w, phaseMidCLM_apply, inner_mkPhase, phaseY_mkPhase]; simp

private lemma phaseInr_adj (w : PhaseSpace n d) (h : MatrixSpace n d) :
    ⟪w, phaseInrCLM n d h⟫_ℝ = ⟪phaseZ w, h⟫_ℝ := by
  rw [← mkPhase_eta w, phaseInrCLM_apply, inner_mkPhase, phaseZ_mkPhase]; simp

private lemma phaseF_gradient_eq {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ}
    {t : ℝ≥0} {x u : State n} {v : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (phaseF f t) (mkPhase x u v)) :
    gradient (phaseF f t) (mkPhase x u v) = mkPhase (gradient (fun x' ↦ f t x' u v) x)
      (gradient (fun u' ↦ f t x u' v) u) (gradient (fun v' ↦ f t x u v') v) := by
  have hx : gradient (fun x' ↦ f t x' u v) x =
      phaseX (gradient (phaseF f t) (mkPhase x u v)) := by
    rw [show (fun x' ↦ f t x' u v) = fun x' ↦ phaseF f t (mkPhase 0 u v + phaseInlCLM n d x')
      from funext fun x' ↦ by
        rw [phaseInlCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase],
      gradient_comp_add_clm phaseX (by rwa [phaseInlCLM_add]) phaseInl_adj, phaseInlCLM_add]
  have hu : gradient (fun u' ↦ f t x u' v) u =
      phaseY (gradient (phaseF f t) (mkPhase x u v)) := by
    rw [show (fun u' ↦ f t x u' v) = fun u' ↦ phaseF f t (mkPhase x 0 v + phaseMidCLM n d u')
      from funext fun u' ↦ by
        rw [phaseMidCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase],
      gradient_comp_add_clm phaseY (by rwa [phaseMidCLM_add]) phaseMid_adj, phaseMidCLM_add]
  have hv : gradient (fun v' ↦ f t x u v') v =
      phaseZ (gradient (phaseF f t) (mkPhase x u v)) := by
    rw [show (fun v' ↦ f t x u v') = fun v' ↦ phaseF f t (mkPhase x u 0 + phaseInrCLM n d v')
      from funext fun v' ↦ by
        rw [phaseInrCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase],
      gradient_comp_add_clm phaseZ (by rwa [phaseInrCLM_add]) phaseInr_adj, phaseInrCLM_add]
  rw [hx, hu, hv, mkPhase_eta]

private lemma measurable_ite_gradient_ofLp {ι : Type*} [Fintype ι]
    {T : ℝ≥0} {g : ℝ≥0 → EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hg_meas : ∀ z, Measurable (fun t ↦ g t z))
    (hg_diff : ∀ t ≤ T, DifferentiableAt ℝ (g t) y) (i : ι) :
    Measurable (fun t : ℝ≥0 ↦ if t ≤ T then (gradient (g t) y).ofLp i else 0) := by
  classical
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  let approx (k : ℕ) (t : ℝ≥0) : ℝ :=
    if t ≤ T then ((k : ℝ) + 1) * (g t (y + (1 / ((k : ℝ) + 1)) • e) - g t y) else 0
  refine measurable_of_tendsto_metrizable (f := approx) (fun k ↦ Measurable.ite measurableSet_Iic
    (measurable_const.mul ((hg_meas _).sub (hg_meas _))) measurable_const)
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t ≤ T
  · simp only [approx, ht, ↓reduceIte]
    have h1 : fderiv ℝ (g t) y e = (gradient (g t) y).ofLp i := by
      rw [← inner_gradient_left]
      simpa [e] using EuclideanSpace.inner_single_right i (1 : ℝ) (gradient (g t) y)
    have hcomp : HasDerivAt (fun s : ℝ ↦ g t (y + s • e)) ((gradient (g t) y).ofLp i) 0 := by
      rw [← h1]
      have hfd : HasFDerivAt (g t) (fderiv ℝ (g t) y) (y + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact (hg_diff t ht).hasFDerivAt
      simpa only [Function.comp_def, one_smul] using
        hfd.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y)
    refine (hcomp.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun k ↦ one_div_pos.mpr (by positivity)⟩)).congr fun k ↦ ?_
    simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]
  · simp only [approx, ht, ↓reduceIte, tendsto_const_nhds_iff]

private lemma norm_mkPhase_le (x y : State n) (z : MatrixSpace n d) :
    ‖mkPhase x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  have hsq : ‖mkPhase x y z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    rw [norm_sq_mkPhase]; nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖)] using Real.sqrt_le_sqrt hsq

private lemma continuous_mkPhase :
    Continuous (fun p : State n × State n × MatrixSpace n d ↦ mkPhase p.1 p.2.1 p.2.2) := by
  simp_rw [mkPhase_def, mkDual_def]
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp continuous_snd))

private lemma continuous_phase_comp :
    Continuous (phaseX : PhaseSpace n d → State n) ∧
    Continuous (phaseY : PhaseSpace n d → State n) ∧
    Continuous (phaseZ : PhaseSpace n d → MatrixSpace n d) := by
  simp_rw [phaseX_def, phaseY_def, phaseZ_def, dualY_def, dualZ_def]
  exact ⟨continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _),
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))),
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))⟩

private lemma norm_phaseF_gradient_le
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf : SatisfiesAssu2 T f C) {t : ℝ≥0} (ht : t ≤ T) (w : PhaseSpace n d) :
    ‖gradient (phaseF f t) w‖ ≤ 3 * C * (3 * ‖w‖ + 1) := by
  rw [satisfiesAssu2_iff] at hf
  have hdiff : DifferentiableAt ℝ (phaseF f t) (mkPhase (phaseX w) (phaseY w) (phaseZ w)) :=
    ((hf.2.1 t ht).differentiable one_ne_zero) _
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    rw [← mkPhase_eta w, norm_sq_mkPhase, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]
  have h1 : ‖phaseX w‖ ≤ ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt (by rw [hsq]; linarith [sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
  have h2 : ‖phaseY w‖ ≤ ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt (by rw [hsq]; linarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseZ w‖])
  have h3 : ‖phaseZ w‖ ≤ ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt (by rw [hsq]; linarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖])
  have hX := hf.2.2.1 t ht (phaseX w) (phaseY w) (phaseZ w)
  have hU := hf.2.2.2.1 t ht (phaseX w) (phaseY w) (phaseZ w)
  have hV := hf.2.2.2.2.1 t ht (phaseX w) (phaseY w) (phaseZ w)
  have hC := hf.1.le
  have htri : ‖gradient (phaseF f t) w‖ ≤ ‖gradient (fun x' ↦ f t x' (phaseY w) (phaseZ w))
      (phaseX w)‖ + ‖gradient (fun u' ↦ f t (phaseX w) u' (phaseZ w)) (phaseY w)‖ +
      ‖gradient (fun v' ↦ f t (phaseX w) (phaseY w) v') (phaseZ w)‖ := by
    conv_lhs => rw [← mkPhase_eta w, phaseF_gradient_eq hdiff]
    exact norm_mkPhase_le _ _ _
  nlinarith [norm_nonneg w]

end PhaseHelpers

section Bridges

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {P : Measure Ω}

private lemma measurable_predictable_mkPhase
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX : IsStronglyPredictable ℱ X) (hu : IsStronglyPredictable ℱ u)
    (hv : IsStronglyPredictable ℱ v) :
    @Measurable (ℝ≥0 × Ω) (PhaseSpace n d) ℱ.predictable _
      (Function.uncurry fun t ω ↦ mkPhase (X t ω) (u t ω) (v t ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact continuous_mkPhase.measurable.comp
    (hX.measurable.prodMk (hu.measurable.prodMk hv.measurable))

private lemma fst_le_ae_timeMeasure_prod (T : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2

private lemma brownianIntegrable_caratheodory_phase [IsProbabilityMeasure P]
    {m : Type*} [Fintype m] {K : ℝ} {G : ℝ≥0 → PhaseSpace n d → EuclideanSpace ℝ m}
    (hG_meas : ∀ w, ∀ i : m, Measurable (fun t ↦ (G t w).ofLp i))
    (hG_cont : ∀ t, Continuous (G t))
    (hG_growth : ∀ t w, ‖G t w‖ ≤ K * (‖phaseX w‖ + ‖phaseY w‖ + ‖phaseZ w‖ + 1))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) (i : m) :
    BrownianIntegrable ℱ P (fun t ω ↦ (G t (mkPhase (X t ω) (u t ω) (v t ω))).ofLp i) := by
  rw [isAdmissibleControl_iff] at hadm
  obtain ⟨hX_pred, hX_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hX_bi
  obtain ⟨hu_pred, hu_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hadm.1
  obtain ⟨hv_pred, hv_lp⟩ :=
    forall_brownianIntegrable_ofLp_iff.mp (fun p : Fin n × Fin d ↦ hadm.2 p.1 p.2)
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ (G t (mkPhase (X t ω) (u t ω) (v t ω))).ofLp i) :=
    isStronglyPredictable_caratheodory_comp (F := fun t _ w ↦ G t w)
      (u := fun t ω ↦ mkPhase (X t ω) (u t ω) (v t ω))
      (fun w j ↦ ((hG_meas w j).comp ℱ.measurable_fst_predictable).stronglyMeasurable)
      (fun t _ ↦ hG_cont t) (measurable_predictable_mkPhase hX_pred hu_pred hv_pred) i
  refine ⟨hpred, fun S ↦ ?_⟩; rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hdom : MemLp (fun p : ℝ≥0 × Ω ↦
      K * (‖X p.1 p.2‖ + ‖u p.1 p.2‖ + ‖v p.1 p.2‖ + 1)) 2 ((timeMeasure S).prod P) :=
    ((((hX_lp S).norm.add (hu_lp S).norm).add (hv_lp S).norm).add (memLp_const 1)).const_mul K
  refine hdom.mono (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have h2 := hG_growth p.1 (mkPhase (X p.1 p.2) (u p.1 p.2) (v p.1 p.2))
  rw [phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase] at h2
  exact ((PiLp.norm_apply_le _ i).trans h2).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)

private lemma brownianIntegrable_dir_grad [IsProbabilityMeasure P]
    {m : Type*} [Fintype m]
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C)
    (L : EuclideanSpace ℝ m →L[ℝ] PhaseSpace n d) (proj : PhaseSpace n d → EuclideanSpace ℝ m)
    (base : PhaseSpace n d → PhaseSpace n d) (hproj_cont : Continuous proj)
    (h_adj : ∀ w h, ⟪w, L h⟫_ℝ = ⟪proj w, h⟫_ℝ) (h_split : ∀ w, base w + L (proj w) = w)
    (eval : ℝ≥0 → PhaseSpace n d → EuclideanSpace ℝ m → ℝ)
    (heval_eq : ∀ t w y, eval t w y = phaseF f t (base w + L y))
    (heval_meas : ∀ w y, Measurable (fun t ↦ eval t w y))
    (heval_bd : ∀ t ≤ T, ∀ w,
      ‖gradient (eval t w) (proj w)‖ ≤ C * (‖phaseX w‖ + ‖phaseY w‖ + ‖phaseZ w‖ + 1))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) (i : m) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (gradient
      (eval t (mkPhase (X t ω) (u t ω) (v t ω))) (proj (mkPhase (X t ω) (u t ω) (v t ω)))).ofLp i
      else 0) := by
  have ha := satisfiesAssu2_iff.mp hf_assu
  let G : ℝ≥0 → PhaseSpace n d → EuclideanSpace ℝ m :=
    fun t w ↦ if t ≤ T then proj (gradient (phaseF f t) w) else 0
  have hG_eq (t : ℝ≥0) (w : PhaseSpace n d) :
      G t w = if t ≤ T then gradient (eval t w) (proj w) else 0 := by
    dsimp only [G]; by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]
      have hdiff : DifferentiableAt ℝ (phaseF f t) (base w + L (proj w)) := by
        rw [h_split w]; exact ((ha.2.1 t ht).differentiable one_ne_zero) w
      rw [show eval t w = fun y ↦ phaseF f t (base w + L y) from funext (heval_eq t w),
        gradient_comp_add_clm proj hdiff h_adj, h_split w]
    · simp only [ht, ↓reduceIte]
  have hbi := brownianIntegrable_caratheodory_phase (P := P) (K := C) (G := G)
    (fun w j ↦ by
      rw [show (fun t ↦ (G t w).ofLp j) =
          fun t ↦ if t ≤ T then (gradient (eval t w) (proj w)).ofLp j else 0 from
        funext fun t ↦ by rw [hG_eq]; by_cases ht : t ≤ T <;> simp [ht]]
      refine measurable_ite_gradient_ofLp (heval_meas w) (fun t ht ↦ ?_) j
      rw [show eval t w = fun y ↦ phaseF f t (base w + L y) from funext (heval_eq t w)]
      exact ((ha.2.1 t ht).comp (contDiff_const.add L.contDiff)).differentiable one_ne_zero _)
    (fun t ↦ by
      dsimp only [G]; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte]
        exact hproj_cont.comp ((InnerProductSpace.toDual ℝ (PhaseSpace n d)).symm.continuous.comp
          ((ha.2.1 t ht).continuous_fderiv one_ne_zero))
      · simp only [ht, ↓reduceIte]; exact continuous_const)
    (fun t w ↦ by
      rw [hG_eq]; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte]; exact heval_bd t ht w
      · simp only [ht, ↓reduceIte, norm_zero]; have hC := ha.1.le; positivity)
    hX_bi hadm i
  rwa [show (fun t ω ↦ (G t (mkPhase (X t ω) (u t ω) (v t ω))).ofLp i) = fun t ω ↦ if t ≤ T then
    (gradient (eval t (mkPhase (X t ω) (u t ω) (v t ω)))
      (proj (mkPhase (X t ω) (u t ω) (v t ω)))).ofLp i else 0 from
    funext fun t ↦ funext fun ω ↦ by rw [hG_eq]; by_cases ht : t ≤ T <;> simp [ht]] at hbi

/-- `BrownianIntegrable` for the `x`-gradient of `f` along `(X, u, v)` cut off at `t ≤ T`. -/
theorem brownianIntegrable_gradX_comp [IsProbabilityMeasure P]
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) (i : Fin n) :
    BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (gradient (fun x' ↦ f t x' (u t ω) (v t ω)) (X t ω)).ofLp i else 0) := by
  have ha := satisfiesAssu2_iff.mp hf_assu
  simpa only [phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase] using
    brownianIntegrable_dir_grad hf_assu (phaseInlCLM n d) phaseX
      (fun w ↦ mkPhase 0 (phaseY w) (phaseZ w)) continuous_phase_comp.1 phaseInl_adj
      (fun w ↦ by rw [phaseInlCLM_add, mkPhase_eta])
      (fun t w x' ↦ f t x' (phaseY w) (phaseZ w)) (fun t w x' ↦ by
        rw [phaseInlCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase])
      (fun w x' ↦ hf_meas x' _ _) (fun t ht w ↦ ha.2.2.1 t ht _ _ _) hX_bi hadm i

/-- `BrownianIntegrable` for the `u`-gradient of `f` along `(X, u, v)` cut off at `t ≤ T`. -/
theorem brownianIntegrable_gradU_comp [IsProbabilityMeasure P]
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) (i : Fin n) :
    BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (gradient (fun u' ↦ f t (X t ω) u' (v t ω)) (u t ω)).ofLp i else 0) := by
  have ha := satisfiesAssu2_iff.mp hf_assu
  simpa only [phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase] using
    brownianIntegrable_dir_grad hf_assu (phaseMidCLM n d) phaseY
      (fun w ↦ mkPhase (phaseX w) 0 (phaseZ w)) continuous_phase_comp.2.1 phaseMid_adj
      (fun w ↦ by rw [phaseMidCLM_add, mkPhase_eta])
      (fun t w u' ↦ f t (phaseX w) u' (phaseZ w)) (fun t w u' ↦ by
        rw [phaseMidCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase])
      (fun w u' ↦ hf_meas _ u' _) (fun t ht w ↦ ha.2.2.2.1 t ht _ _ _) hX_bi hadm i

/-- `BrownianIntegrable` for the `v`-gradient of `f` along `(X, u, v)` cut off at `t ≤ T`. -/
theorem brownianIntegrable_gradV_comp [IsProbabilityMeasure P]
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) (i : Fin n) (j : Fin d) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then
      (gradient (fun v' ↦ f t (X t ω) (u t ω) v') (v t ω)).ofLp (i, j) else 0) := by
  have ha := satisfiesAssu2_iff.mp hf_assu
  simpa only [phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase] using
    brownianIntegrable_dir_grad hf_assu (phaseInrCLM n d) phaseZ
      (fun w ↦ mkPhase (phaseX w) (phaseY w) 0) continuous_phase_comp.2.2 phaseInr_adj
      (fun w ↦ by rw [phaseInrCLM_add, mkPhase_eta])
      (fun t w v' ↦ f t (phaseX w) (phaseY w) v') (fun t w v' ↦ by
        rw [phaseInrCLM_add, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase])
      (fun w v' ↦ hf_meas _ _ v') (fun t ht w ↦ ha.2.2.2.2.1 t ht _ _ _) hX_bi hadm (i, j)

/-- Product-measure integrability of `f` along `(X, u, v)` on `(timeMeasure T).prod P`. -/
theorem integrable_runningCost_comp [IsProbabilityMeasure P]
    {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {X u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hadm : IsAdmissibleControl ℱ P u v) :
    Integrable (fun p : ℝ≥0 × Ω ↦ f p.1 (X p.1 p.2) (u p.1 p.2) (v p.1 p.2))
      ((timeMeasure T).prod P) := by
  have hf_assu' := satisfiesAssu2_iff.mp hf_assu; rw [isAdmissibleControl_iff] at hadm
  obtain ⟨hX_pred, hX_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hX_bi
  obtain ⟨hu_pred, hu_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hadm.1
  obtain ⟨hv_pred, hv_lp⟩ :=
    forall_brownianIntegrable_ofLp_iff.mp (fun p : Fin n × Fin d ↦ hadm.2 p.1 p.2)
  have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      if p.1 ≤ T then phaseF f p.1 (mkPhase (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)) else 0) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_caratheodory_comp (S := ℝ≥0 × Ω) (W := PhaseSpace n d)
      (F := fun p w ↦ if p.1 ≤ T then phaseF f p.1 w else 0)
      (u := Function.uncurry fun t ω ↦ mkPhase (X t ω) (u t ω) (v t ω))
      (fun w ↦ Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
        ((hf_meas _ _ _).comp ℱ.measurable_fst_predictable) measurable_const)
      (fun p ↦ by
        by_cases hp : p.1 ≤ T
        · simp only [hp, ↓reduceIte]; exact (hf_assu'.2.1 p.1 hp).continuous
        · simp only [hp, ↓reduceIte]; exact continuous_const)
      (measurable_predictable_mkPhase hX_pred hu_pred hv_pred)
  have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      f p.1 (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)) ((timeMeasure T).prod P) := by
    refine (hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr ?_
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp
    simp only [phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, ite_eq_left hp]
  let S_norm : ℝ≥0 × Ω → ℝ := fun p ↦ ‖X p.1 p.2‖ + ‖u p.1 p.2‖ + ‖v p.1 p.2‖
  have hS_lp : MemLp S_norm 2 ((timeMeasure T).prod P) :=
    ((hX_lp T).norm.add (hu_lp T).norm).add (hv_lp T).norm
  refine ((integrable_const C).add ((((hS_lp.const_mul 3).add (memLp_const 1)).const_mul
    (3 * C)).integrable_mul hS_lp)).mono haesm ?_
  filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp
  let w : PhaseSpace n d := mkPhase (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)
  have hC := hf_assu'.1.le
  have hmv : ‖phaseF f p.1 w - phaseF f p.1 0‖ ≤ 3 * C * (3 * ‖w‖ + 1) * ‖w - 0‖ := by
    refine (convex_closedBall (0 : PhaseSpace n d) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w' _ ↦ ((hf_assu'.2.1 p.1 hp).differentiable one_ne_zero) w') (fun w' hw' ↦ ?_)
      (Metric.mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [mem_closedBall_zero_iff] at hw'; rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact (norm_phaseF_gradient_le hf_assu hp w').trans (by nlinarith)
  have h0 : ‖phaseF f p.1 0‖ ≤ C := by
    simpa [phaseF, ← mkPhase_zero] using hf_assu'.2.2.2.2.2 p.1 hp
  have hw_le : ‖w‖ ≤ S_norm p := by
    simpa only [S_norm] using norm_mkPhase_le (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)
  rw [sub_zero, show phaseF f p.1 w = f p.1 (X p.1 p.2) (u p.1 p.2) (v p.1 p.2) by
    simp [phaseF, w]] at hmv
  have htri := norm_le_norm_sub_add (f p.1 (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)) (phaseF f p.1 0)
  have hmono : C + 3 * C * (3 * ‖w‖ + 1) * ‖w‖ ≤ C + 3 * C * (3 * S_norm p + 1) * S_norm p := by
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w; gcongr
  exact (show ‖f p.1 (X p.1 p.2) (u p.1 p.2) (v p.1 p.2)‖ ≤
    C + 3 * C * (3 * S_norm p + 1) * S_norm p by linarith).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)

/-- Integrability of `Φ ∘ Y` under `ContDiff ℝ 1 Φ` and linear gradient growth. -/
theorem integrable_terminalCost_comp [IsProbabilityMeasure P]
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {Y : Ω → State n} (hY : MemLp Y 2 P) : Integrable (fun ω ↦ Φ (Y ω)) P := by
  obtain ⟨CΦ, hCΦ, hgr⟩ := hΦ_growth; have hCΦ' : 0 ≤ CΦ := hCΦ
  refine ((integrable_const |Φ 0|).add (((hY.norm.add (memLp_const 1)).const_mul CΦ).integrable_mul
    hY.norm)).mono (hΦ_cd.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  have hmv : ‖Φ (Y ω) - Φ 0‖ ≤ CΦ * (‖Y ω‖ + 1) * ‖Y ω - 0‖ := by
    refine (convex_closedBall (0 : State n) ‖Y ω‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hΦ_cd.differentiable one_ne_zero) y) (fun y hy ↦ ?_)
      (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [mem_closedBall_zero_iff] at hy
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map, ← phiGrad_apply Φ y]
    exact (hgr y).trans (mul_le_mul_of_nonneg_left (by linarith) hCΦ')
  rw [sub_zero] at hmv
  have hle : ‖Φ (Y ω)‖ ≤ |Φ 0| + CΦ * (‖Y ω‖ + 1) * ‖Y ω‖ := by
    have := norm_le_norm_sub_add (Φ (Y ω)) (Φ 0); rw [Real.norm_eq_abs (Φ 0)] at this; linarith
  exact hle.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)

/-- `L²(P)` membership of `ω ↦ phiGrad Φ (Y ω)`. -/
theorem memLp_phiGrad_comp [IsProbabilityMeasure P]
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {Y : Ω → State n} (hY_lp : MemLp Y 2 P) : MemLp (fun ω ↦ phiGrad Φ (Y ω)) 2 P := by
  obtain ⟨CΦ, _, hgr⟩ := hΦ_growth
  have hcont : Continuous (phiGrad Φ) := by
    rw [phiGrad_def]
    exact (InnerProductSpace.toDual ℝ (State n)).symm.continuous.comp
      (hΦ_cd.continuous_fderiv one_ne_zero)
  refine ((hY_lp.norm.add (memLp_const 1)).const_mul CΦ).mono
    (hcont.comp_aestronglyMeasurable hY_lp.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  exact (hgr (Y ω)).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)

/-- Integrability and product-measure decomposition of `costFunctionalOf`. -/
theorem integrable_costFunctionalOf {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) :
    let x := controlledState hB a u v
    Integrable (fun ω ↦ (∫ t in Set.Ioc 0 T, f t (x t ω) (u t ω) (v t ω) ∂nnvolume) +
        Φ (x T ω)) P ∧
      costFunctionalOf hB T a f Φ u v =
        (∫ p, f p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂((timeMeasure T).prod P)) +
          ∫ ω, Φ (x T ω) ∂P := by
  have := hB.isProbabilityMeasure; intro x
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hrun :=
    integrable_runningCost_comp hf_assu hf_meas (hx_ito.brownianIntegrable_coord hc) hadm
  have hrun_ω :
      Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T, f t (x t ω) (u t ω) (v t ω) ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hrun.integral_prod_right
  have hterm := integrable_terminalCost_comp hΦ_cd hΦ_growth (hx_ito.memLp T)
  refine ⟨hrun_ω.add hterm, ?_⟩
  rw [costFunctionalOf_apply, integral_add hrun_ω hterm]; congr 1
  simpa only [timeMeasure_eq_nnvolume_restrict] using (integral_prod_symm _ hrun).symm

end Bridges

/-! ### 3. Affine State Perturbation and Gateaux First-Order Optimality -/

section Gateaux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma isAdmissibleControl_add_smul {u η : ℝ≥0 → Ω → State n}
    {v ζ : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) (hpert : IsAdmissibleControl ℱ P η ζ) (ε : ℝ) :
    IsAdmissibleControl ℱ P (u + ε • η) (v + ε • ζ) := by
  rw [isAdmissibleControl_iff] at hadm hpert ⊢
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩ <;>
    simpa only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] using
      by first | exact (hadm.1 i).add ((hpert.1 i).const_mul ε)
               | exact (hadm.2 i j).add ((hpert.2 i j).const_mul ε)

private lemma memLp_ite_of_bi_ofLp {m : Type*} [Fintype m]
    {G : ℝ≥0 → Ω → EuclideanSpace ℝ m} {T : ℝ≥0}
    (hG : ∀ i : m, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (G t ω).ofLp i else 0)) :
    MemLp (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then G p.1 p.2 else 0) 2 ((timeMeasure T).prod P) := by
  have hbi (i : m) : BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then G t ω else 0).ofLp i) := by
    simpa only [apply_ite (fun v : EuclideanSpace ℝ m ↦ v.ofLp i), PiLp.zero_apply] using hG i
  exact (forall_brownianIntegrable_ofLp_iff.mp hbi).2 T

private lemma norm_add_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : |ε| < 1) (a b : E) : ‖a + ε • b‖ ≤ ‖a‖ + ‖b‖ :=
  (norm_add_le a (ε • b)).trans (add_le_add_right (by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg b) hε.le) _)

private lemma norm_inner_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g v : E} {M : ℝ} (hg : ‖g‖ ≤ M) : ‖⟪g, v⟫_ℝ‖ ≤ M * ‖v‖ :=
  (norm_inner_le_norm (𝕜 := ℝ) g v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg v))

/-- Affine linearity of `controlledState` in the initial state and control pair. -/
theorem controlledState_add_smul_indist
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (a : State n) {u η : ℝ≥0 → Ω → State n} {v ζ : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) (hpert : IsAdmissibleControl ℱ P η ζ) (ε : ℝ) :
    controlledState hB a (u + ε • η) (v + ε • ζ) ≡ᵐ[P]
      fun t ω ↦ controlledState hB a u v t ω + ε • controlledState hB 0 η ζ t ω := by
  have := hB.isProbabilityMeasure
  have hadm_uv := isAdmissibleControl_iff.mp hadm
  have hadm_pert := isAdmissibleControl_iff.mp hpert
  have hx_eps := isVectorMultiItoProcess_controlledState hB hc a
    (isAdmissibleControl_add_smul hadm hpert ε)
  have hx_u := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hx_p := isVectorMultiItoProcess_controlledState hB hc 0 hpert
  rw [indist_iff_forall_ae_eq hx_eps.ae_continuous (by
    filter_upwards [hx_u.ae_continuous, hx_p.ae_continuous] with ω hc1 hc2
    exact hc1.add (hc2.const_smul ε))]; intro t
  have h_int {g : ℝ≥0 → Ω → State n} (hg : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ (g s ω).ofLp i))
      (i : Fin n) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (g s ω).ofLp i) (Set.Ioc 0 t) nnvolume := by
    filter_upwards [(hg i).locallyBrownianIntegrable.ae_integrableOn] with ω hω; exact hω t
  have hito (i : Fin n) (j : Fin d) :
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ ((v + ε • ζ) s ω').ofLp (i, j)) t =ᵐ[P]
        fun ω ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω +
          ε * (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (ζ s ω').ofLp (i, j)) t ω := by
    rw [show (fun s ω' ↦ ((v + ε • ζ) s ω').ofLp (i, j)) = (fun s ω' ↦ (v s ω').ofLp (i, j)) +
        fun s ω' ↦ ε * (ζ s ω').ofLp (i, j) from by ext s ω'; simp [smul_eq_mul]]
    have h1 := ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_add_indist (hc j)
      (hadm_uv.2 i j) ((hadm_pert.2 i j).const_mul ε)).ae_eq_eval t
    have h2 := ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_const_mul_indist (hc j)
      (hadm_pert.2 i j) ε).ae_eq_eval t
    filter_upwards [h1, h2] with ω ha hm; simp only [Pi.add_apply] at ha; rw [ha, hm]
  filter_upwards [ae_all_iff.mpr (h_int hadm_uv.1), ae_all_iff.mpr (h_int hadm_pert.1),
    ae_all_iff.mpr fun p : Fin n × Fin d ↦ hito p.1 p.2] with ω hiu hiη hit
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, controlledState_ofLp,
    PiLp.zero_apply, zero_add]
  rw [show (fun s ↦ ((u + ε • η) s ω).ofLp i) = fun s ↦ (u s ω).ofLp i + ε * (η s ω).ofLp i
    from by ext s; simp [smul_eq_mul], integral_add (hiu i) ((hiη i).const_mul ε),
    integral_const_mul, show (∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
      (fun s ω' ↦ ((v + ε • ζ) s ω').ofLp (i, j)) t ω) = (∑ j : Fin d,
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω) +
      ε * ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (ζ s ω').ofLp (i, j)) t ω from by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hit (i, j)]
  ring

private lemma gateaux_prod_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {uStar η : ℝ≥0 → Ω → State n} {vStar ζ : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControlOf hB T a f Φ uStar vStar)
    (hpert : IsAdmissibleControl ℱ P η ζ) :
    let xStar := controlledState hB a uStar vStar; let δx := controlledState hB 0 η ζ
    Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2) (vStar p.1 p.2)) (xStar p.1 p.2),
        δx p.1 p.2⟫_ℝ + ⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2))
        (uStar p.1 p.2), η p.1 p.2⟫_ℝ + ⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2)
        (uStar p.1 p.2) v') (vStar p.1 p.2), ζ p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) ∧
    Integrable (fun ω ↦ ⟪phiGrad Φ (xStar T ω), δx T ω⟫_ℝ) P ∧
    (∫ p, (⟪gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2) (vStar p.1 p.2)) (xStar p.1 p.2),
        δx p.1 p.2⟫_ℝ + ⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2))
        (uStar p.1 p.2), η p.1 p.2⟫_ℝ + ⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2)
        (uStar p.1 p.2) v') (vStar p.1 p.2), ζ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P)) +
      ∫ ω, ⟪phiGrad Φ (xStar T ω), δx T ω⟫_ℝ ∂P = 0 := by
  have := hB.isProbabilityMeasure; intro xStar δx; let μT := (timeMeasure T).prod P
  have hadm := (isOptimalControlOf_iff.mp hopt).1
  have hadm_uv := isAdmissibleControl_iff.mp hadm
  have hadm_pert := isAdmissibleControl_iff.mp hpert
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hdx_ito := isVectorMultiItoProcess_controlledState hB hc 0 hpert
  have hx_bi := hx_ito.brownianIntegrable_coord hc
  have hdx_bi := hdx_ito.brownianIntegrable_coord hc
  have hx_lp := hx_ito.memLp_timeMeasure hc T; have hdx_lp := hdx_ito.memLp_timeMeasure hc T
  have hu_lp := (forall_brownianIntegrable_ofLp_iff.mp hadm_uv.1).2 T
  have hη_lp := (forall_brownianIntegrable_ofLp_iff.mp hadm_pert.1).2 T
  have hv_lp := (forall_brownianIntegrable_ofLp_iff.mp fun q : Fin n × Fin d ↦
    hadm_uv.2 q.1 q.2).2 T
  have hζ_lp := (forall_brownianIntegrable_ofLp_iff.mp fun q : Fin n × Fin d ↦
    hadm_pert.2 q.1 q.2).2 T
  let F_run (ε : ℝ) (p : ℝ≥0 × Ω) : ℝ := f p.1 (xStar p.1 p.2 + ε • δx p.1 p.2)
    (uStar p.1 p.2 + ε • η p.1 p.2) (vStar p.1 p.2 + ε • ζ p.1 p.2)
  let F'_run (ε : ℝ) (p : ℝ≥0 × Ω) : ℝ :=
    ⟪gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2 + ε • η p.1 p.2)
        (vStar p.1 p.2 + ε • ζ p.1 p.2)) (xStar p.1 p.2 + ε • δx p.1 p.2), δx p.1 p.2⟫_ℝ +
      ⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2 + ε • δx p.1 p.2) u'
        (vStar p.1 p.2 + ε • ζ p.1 p.2)) (uStar p.1 p.2 + ε • η p.1 p.2), η p.1 p.2⟫_ℝ +
      ⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2 + ε • δx p.1 p.2)
        (uStar p.1 p.2 + ε • η p.1 p.2) v') (vStar p.1 p.2 + ε • ζ p.1 p.2), ζ p.1 p.2⟫_ℝ
  have hF_run_int (ε : ℝ) : Integrable (F_run ε) μT :=
    integrable_runningCost_comp hf_assu hf_meas (X := fun t ω ↦ xStar t ω + ε • δx t ω)
      (fun i ↦ by
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (hx_bi i).add ((hdx_bi i).const_mul ε))
      (isAdmissibleControl_add_smul hadm hpert ε)
  have hF'_run_meas : AEStronglyMeasurable (F'_run 0) μT := by
    have gx := memLp_ite_of_bi_ofLp (brownianIntegrable_gradX_comp hf_assu hf_meas hx_bi hadm)
    have gu := memLp_ite_of_bi_ofLp (brownianIntegrable_gradU_comp hf_assu hf_meas hx_bi hadm)
    have gv := memLp_ite_of_bi_ofLp (fun q : Fin n × Fin d ↦
      brownianIntegrable_gradV_comp hf_assu hf_meas hx_bi hadm q.1 q.2)
    refine (((gx.aestronglyMeasurable.inner hdx_lp.aestronglyMeasurable).add
      (gu.aestronglyMeasurable.inner hη_lp.aestronglyMeasurable)).add
      (gv.aestronglyMeasurable.inner hζ_lp.aestronglyMeasurable)).congr ?_
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp
    dsimp only [Function.uncurry, xStar, δx, F'_run]
    simp only [Pi.add_apply, zero_smul, add_zero, hp, ↓reduceIte]
  let b_run : ℝ≥0 × Ω → ℝ := fun p ↦ C * (‖xStar p.1 p.2‖ + ‖δx p.1 p.2‖ +
    ‖uStar p.1 p.2‖ + ‖η p.1 p.2‖ + ‖vStar p.1 p.2‖ + ‖ζ p.1 p.2‖ + 1) *
    (‖δx p.1 p.2‖ + ‖η p.1 p.2‖ + ‖ζ p.1 p.2‖)
  have hb_run_int : Integrable b_run μT :=
    (((((((hx_lp.norm.add hdx_lp.norm).add hu_lp.norm).add hη_lp.norm).add
      hv_lp.norm).add hζ_lp.norm).add (memLp_const 1)).const_mul C).integrable_mul
      ((hdx_lp.norm.add hη_lp.norm).add hζ_lp.norm)
  have h_assu := satisfiesAssu2_iff.mp hf_assu
  have hb_run_ae : ∀ᵐ p ∂μT, ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F'_run ε p‖ ≤ b_run p := by
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hxe := norm_add_smul_le hε (xStar p.1 p.2) (δx p.1 p.2)
    have hue := norm_add_smul_le hε (uStar p.1 p.2) (η p.1 p.2)
    have hve := norm_add_smul_le hε (vStar p.1 p.2) (ζ p.1 p.2)
    let M := C * (‖xStar p.1 p.2‖ + ‖δx p.1 p.2‖ + ‖uStar p.1 p.2‖ + ‖η p.1 p.2‖ +
      ‖vStar p.1 p.2‖ + ‖ζ p.1 p.2‖ + 1)
    have hsum : C * (‖xStar p.1 p.2 + ε • δx p.1 p.2‖ + ‖uStar p.1 p.2 + ε • η p.1 p.2‖ +
        ‖vStar p.1 p.2 + ε • ζ p.1 p.2‖ + 1) ≤ M := by
      refine mul_le_mul_of_nonneg_left ?_ h_assu.1.le; linarith
    have hcs1 := norm_inner_le_mul (v := δx p.1 p.2) ((h_assu.2.2.1 p.1 hp _ _ _).trans hsum)
    have hcs2 := norm_inner_le_mul (v := η p.1 p.2) ((h_assu.2.2.2.1 p.1 hp _ _ _).trans hsum)
    have hcs3 := norm_inner_le_mul (v := ζ p.1 p.2) ((h_assu.2.2.2.2.1 p.1 hp _ _ _).trans hsum)
    have htri : ‖F'_run ε p‖ ≤
        ‖⟪gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2 + ε • η p.1 p.2)
            (vStar p.1 p.2 + ε • ζ p.1 p.2))
            (xStar p.1 p.2 + ε • δx p.1 p.2), δx p.1 p.2⟫_ℝ‖ +
        ‖⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2 + ε • δx p.1 p.2) u'
            (vStar p.1 p.2 + ε • ζ p.1 p.2))
            (uStar p.1 p.2 + ε • η p.1 p.2), η p.1 p.2⟫_ℝ‖ +
        ‖⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2 + ε • δx p.1 p.2)
            (uStar p.1 p.2 + ε • η p.1 p.2) v')
            (vStar p.1 p.2 + ε • ζ p.1 p.2), ζ p.1 p.2⟫_ℝ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [b_run]; linarith
  have hd_run_ae : ∀ᵐ p ∂μT, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun e ↦ F_run e p) (F'_run ε p) ε := by
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp ε _
    let w0 : PhaseSpace n d := mkPhase (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
    let dw : PhaseSpace n d := mkPhase (δx p.1 p.2) (η p.1 p.2) (ζ p.1 p.2)
    have hline : HasDerivAt (fun e : ℝ ↦ w0 + e • dw) dw ε := by
      simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const dw).const_add w0
    have hw_eq : w0 + ε • dw = mkPhase (xStar p.1 p.2 + ε • δx p.1 p.2)
        (uStar p.1 p.2 + ε • η p.1 p.2) (vStar p.1 p.2 + ε • ζ p.1 p.2) := by
      simp only [w0, dw, ← mkPhase_smul, ← mkPhase_add]
    have hdiff_w : DifferentiableAt ℝ (phaseF f p.1) (w0 + ε • dw) :=
      ((h_assu.2.1 p.1 hp).differentiable one_ne_zero) _
    have hcomp := hdiff_w.hasFDerivAt.comp_hasDerivAt ε hline
    dsimp only [Function.comp_def] at hcomp
    rw [show (fun e : ℝ ↦ phaseF f p.1 (w0 + e • dw)) = fun e ↦ F_run e p from funext fun e ↦ by
        simp only [w0, dw, ← mkPhase_smul, ← mkPhase_add, phaseF, phaseX_mkPhase, phaseY_mkPhase,
          phaseZ_mkPhase, F_run],
      show fderiv ℝ (phaseF f p.1) (w0 + ε • dw) dw = F'_run ε p from by
        rw [← inner_gradient_left, hw_eq, phaseF_gradient_eq (hw_eq ▸ hdiff_w), inner_mkPhase]]
      at hcomp
    exact hcomp
  obtain ⟨hrun_int, hrun_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos) (.of_forall fun ε ↦ (hF_run_int ε).aestronglyMeasurable)
    (hF_run_int 0) hF'_run_meas hb_run_ae hb_run_int hd_run_ae
  let F_term (ε : ℝ) (ω : Ω) : ℝ := Φ (xStar T ω + ε • δx T ω)
  let F'_term (ε : ℝ) (ω : Ω) : ℝ := ⟪phiGrad Φ (xStar T ω + ε • δx T ω), δx T ω⟫_ℝ
  have hF_term_int (ε : ℝ) : Integrable (F_term ε) P := integrable_terminalCost_comp hΦ_cd
    hΦ_growth ((hx_ito.memLp T).add ((hdx_ito.memLp T).const_smul ε))
  have hF'_term_meas : AEStronglyMeasurable (F'_term 0) P := by
    simpa only [F'_term, zero_smul, add_zero] using
      (memLp_phiGrad_comp hΦ_cd hΦ_growth (hx_ito.memLp T)).aestronglyMeasurable.inner
        (hdx_ito.memLp T).aestronglyMeasurable
  have ⟨CΦ, hCΦ, hΦ_gr⟩ := hΦ_growth; have hCΦ' : 0 ≤ CΦ := hCΦ
  let b_term : Ω → ℝ := fun ω ↦ CΦ * (‖xStar T ω‖ + ‖δx T ω‖ + 1) * ‖δx T ω‖
  have hb_term_int : Integrable b_term P :=
    (((hx_ito.memLp T).norm.add (hdx_ito.memLp T).norm).add (memLp_const 1)).const_mul CΦ
      |>.integrable_mul (hdx_ito.memLp T).norm
  have hb_term_ae : ∀ᵐ ω ∂P, ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F'_term ε ω‖ ≤ b_term ω :=
    .of_forall fun ω ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      have hxe := norm_add_smul_le hε (xStar T ω) (δx T ω)
      exact norm_inner_le_mul ((hΦ_gr _).trans (mul_le_mul_of_nonneg_left (by linarith) hCΦ'))
  have hd_term_ae : ∀ᵐ ω ∂P, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun e ↦ F_term e ω) (F'_term ε ω) ε := .of_forall fun ω ε _ ↦ by
    have hline : HasDerivAt (fun e : ℝ ↦ xStar T ω + e • δx T ω) (δx T ω) ε := by
      simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const (δx T ω)).const_add (xStar T ω)
    simpa only [Function.comp_def, F_term, F'_term, phiGrad_apply, inner_gradient_left] using
      ((hΦ_cd.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt ε hline
  obtain ⟨hterm_int, hterm_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos) (.of_forall fun ε ↦ (hF_term_int ε).aestronglyMeasurable)
    (hF_term_int 0) hF'_term_meas hb_term_ae hb_term_int hd_term_ae
  have hcost_eq (ε : ℝ) : costFunctionalOf hB T a f Φ (uStar + ε • η) (vStar + ε • ζ) =
      (∫ p, F_run ε p ∂μT) + ∫ ω, F_term ε ω ∂P := by
    have hind := controlledState_add_smul_indist hB hc a hadm hpert ε
    have h1 : (∫ p : ℝ≥0 × Ω, f p.1 (controlledState hB a (uStar + ε • η) (vStar + ε • ζ) p.1 p.2)
        ((uStar + ε • η) p.1 p.2) ((vStar + ε • ζ) p.1 p.2) ∂μT) = ∫ p, F_run ε p ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (hind.mono fun ω hω t ↦ hω t)] with p hp
      dsimp only [F_run, xStar, δx]; rw [hp p.1]; rfl
    have h2 : (∫ ω : Ω, Φ (controlledState hB a (uStar + ε • η) (vStar + ε • ζ) T ω) ∂P) =
        ∫ ω, F_term ε ω ∂P := by
      refine integral_congr_ae (hind.mono fun ω hω ↦ ?_)
      dsimp only [F_term, xStar, δx]; rw [hω T]
    rw [(integrable_costFunctionalOf hB hc hf_assu hf_meas hΦ_cd hΦ_growth
      (isAdmissibleControl_add_smul hadm hpert ε)).2, h1, h2]
  have hmin : IsLocalMin (fun ε ↦ (∫ p, F_run ε p ∂μT) + ∫ ω, F_term ε ω ∂P) 0 := by
    refine .of_forall fun ε ↦ ?_; dsimp only
    rw [← hcost_eq 0, zero_smul, add_zero, zero_smul, add_zero, ← hcost_eq ε]
    exact (isOptimalControlOf_iff.mp hopt).2 _ _ (isAdmissibleControl_add_smul hadm hpert ε)
  have hzero := hmin.hasDerivAt_eq_zero (hrun_deriv.add hterm_deriv)
  simp only [F'_run, F'_term, zero_smul, add_zero] at hrun_int hterm_int hzero
  exact ⟨hrun_int, hterm_int, hzero⟩

/-- **Gateaux first-order optimality condition** for `costFunctionalOf` under Assumption 2. -/
theorem gateaux_costFunctionalOf_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {uStar η : ℝ≥0 → Ω → State n} {vStar ζ : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControlOf hB T a f Φ uStar vStar)
    (hpert : IsAdmissibleControl ℱ P η ζ) :
    let xStar := controlledState hB a uStar vStar; let δx := controlledState hB 0 η ζ
    ∫ ω, ((∫ t in Set.Ioc 0 T,
      (⟪gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω), δx t ω⟫_ℝ +
       ⟪gradient (fun u' ↦ f t (xStar t ω) u' (vStar t ω)) (uStar t ω), η t ω⟫_ℝ +
       ⟪gradient (fun v' ↦ f t (xStar t ω) (uStar t ω) v') (vStar t ω), ζ t ω⟫_ℝ) ∂nnvolume) +
      ⟪phiGrad Φ (xStar T ω), δx T ω⟫_ℝ) ∂P = 0 := by
  have := hB.isProbabilityMeasure; intro xStar δx
  obtain ⟨hrun_int, hterm_int, hzero⟩ :=
    gateaux_prod_eq_zero hB hc hf_assu hf_meas hΦ_cd hΦ_growth hopt hpert
  have hrun_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T,
      (⟪gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω), δx t ω⟫_ℝ +
       ⟪gradient (fun u' ↦ f t (xStar t ω) u' (vStar t ω)) (uStar t ω), η t ω⟫_ℝ +
       ⟪gradient (fun v' ↦ f t (xStar t ω) (uStar t ω) v') (vStar t ω), ζ t ω⟫_ℝ)
      ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hrun_int.integral_prod_right
  have hfub := (integral_prod_symm _ hrun_int).symm
  rw [integral_add hrun_ω hterm_int]
  simp_rw [← timeMeasure_eq_nnvolume_restrict]
  rw [hfub, hzero]

end Gateaux

/-! ### 4. Adjoint BSDE and Bensoussan Stochastic Maximum Principle -/

section SMP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma inner_gradient_le_sub_of_convexOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} (hconv : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g) (x y : F) :
    ⟪gradient g x, y - x⟫_ℝ ≤ g y - g x := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ : HasDerivAt φ ⟪gradient g x, y - x⟫_ℝ 0 := by
    have hd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      rw [zero_smul, add_zero]; exact (hg x).hasFDerivAt
    simpa only [Function.comp_def] using
      (hd.comp_hasDerivAt 0 hγ).congr_deriv inner_gradient_left.symm
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hle; rw [smul_eq_mul]
    simp only [φ, zero_add, zero_smul, add_zero, hpt]; rw [inv_mul_le_iff₀ ht.1]; linarith
  exact le_of_tendsto hφ.tendsto_slope_zero_right hbound

private lemma mkPhase_add_phaseDualInrCLM (x : State n) (uv : DualSpace n d) :
    mkPhase x 0 0 + phaseDualInrCLM n d uv = mkPhase x (dualY uv) (dualZ uv) := by
  rw [phaseDualInrCLM_apply]; simp_rw [mkPhase_def]
  rw [mkDual_zero, mkDual_eta]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

private lemma dual_grad_mkDual {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ}
    {t : ℝ≥0} {x u : State n} {v : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (phaseF f t) (mkPhase x u v)) :
    gradient (fun uv : DualSpace n d ↦ f t x (dualY uv) (dualZ uv)) (mkDual u v) =
      mkDual (gradient (fun u' ↦ f t x u' v) u) (gradient (fun v' ↦ f t x u v') v) := by
  have heq : (fun uv : DualSpace n d ↦ f t x (dualY uv) (dualZ uv)) =
      fun uv ↦ phaseF f t (mkPhase x 0 0 + phaseDualInrCLM n d uv) := funext fun uv ↦ by
    rw [mkPhase_add_phaseDualInrCLM, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]
  have hadj : ∀ (w : PhaseSpace n d) (δ : DualSpace n d),
      ⟪w, phaseDualInrCLM n d δ⟫_ℝ = ⟪mkDual (phaseY w) (phaseZ w), δ⟫_ℝ := fun w δ ↦ by
    rw [← mkPhase_eta w, phaseDualInrCLM_apply,
      show WithLp.toLp 2 (0, δ) = mkPhase 0 (dualY δ) (dualZ δ) by
        rw [mkPhase_def]; dsimp only; rw [mkDual_eta],
      inner_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, inner_zero_right, zero_add,
      ← mkDual_eta δ, inner_mkDual, dualY_mkDual, dualZ_mkDual]
  have h1 : mkPhase x 0 0 + phaseDualInrCLM n d (mkDual u v) = mkPhase x u v := by
    rw [mkPhase_add_phaseDualInrCLM, dualY_mkDual, dualZ_mkDual]
  rw [heq, gradient_comp_add_clm _ (by rwa [h1]) hadj, h1, phaseF_gradient_eq hdiff,
    phaseY_mkPhase, phaseZ_mkPhase]

private lemma eq_of_norm_sq_add_norm_sq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {a : E} {b : F}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖b‖]) (sq_nonneg _))),
   norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖a‖]) (sq_nonneg _)))⟩

/-- **Bensoussan's Stochastic Maximum Principle** for an arbitrary `C¹` running cost `f`
satisfying Assumption 2 (`SatisfiesAssu2 T f C`) and terminal cost `Φ`. -/
theorem stochasticMaximumPrinciple_linear
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ}
    (hf_assu : SatisfiesAssu2 T f C) (hf_meas : ∀ x u v, Measurable (fun t ↦ f t x u v))
    {Φ : State n → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControlOf hB T a f Φ uStar vStar) :
    let xStar := controlledState hB a uStar vStar
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) yStar (yStar 0)
        (fun t ω ↦ if t ≤ T then
          gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) ∧
      (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (zStar t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → zStar t ω = 0) ∧
      (yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xStar T ω)) ∧
      (∀ t ≤ T, yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T,
          -gradient (fun x' ↦ f s x' (uStar s ω) (vStar s ω)) (xStar s ω) ∂nnvolume) -
            phiGrad Φ (xStar T ω) | ℱ t]) ∧
      (Function.uncurry yStar =ᵐ[(timeMeasure T).prod P] fun p ↦
        gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2)) ∧
      (Function.uncurry zStar =ᵐ[(timeMeasure T).prod P] fun p ↦
        gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2)) ∧
      ((∀ t ≤ T, ∀ x, ConvexOn ℝ Set.univ
        (fun uv : DualSpace n d ↦ f t x (dualY uv) (dualZ uv))) →
        ∀ᵐ p ∂((timeMeasure T).prod P), ∀ (u : State n) (v : MatrixSpace n d),
          ⟪yStar p.1 p.2, u⟫_ℝ + ⟪zStar p.1 p.2, v⟫_ℝ - f p.1 (xStar p.1 p.2) u v ≤
            ⟪yStar p.1 p.2, uStar p.1 p.2⟫_ℝ + ⟪zStar p.1 p.2, vStar p.1 p.2⟫_ℝ -
              f p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) := by
  have := hB.isProbabilityMeasure; intro xStar
  have hadm := (isOptimalControlOf_iff.mp hopt).1
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hx_bi := hx_ito.brownianIntegrable_coord hc
  let ξ : Ω → State n := fun ω ↦ -phiGrad Φ (xStar T ω)
  have hξ_sm : StronglyMeasurable[ℱ T] ξ := by
    have hcont : Continuous (fun x ↦ -phiGrad Φ x) := by
      rw [phiGrad_def]
      exact ((InnerProductSpace.toDual ℝ (State n)).symm.continuous.comp
        (hΦ_cd.continuous_fderiv one_ne_zero)).neg
    exact hcont.comp_stronglyMeasurable (hx_ito.isStronglyPredictable.stronglyAdapted T)
  have hξ_lp : MemLp ξ 2 P := (memLp_phiGrad_comp hΦ_cd hΦ_growth (hx_ito.memLp T)).neg
  let h_drv : ℝ≥0 → Ω → State n := fun t ω ↦
    if t ≤ T then -gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0
  have hh_bi (i : Fin n) : BrownianIntegrable ℱ P (fun t ω ↦ (h_drv t ω).ofLp i) := by
    rw [show (fun t ω ↦ (h_drv t ω).ofLp i) = fun t ω ↦ -1 * (if t ≤ T then
        (gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω)).ofLp i else 0) from by
      funext t ω; dsimp only [h_drv]; by_cases ht : t ≤ T <;> simp [ht]]
    exact (brownianIntegrable_gradX_comp hf_assu hf_meas hx_bi hadm i).const_mul (-1)
  obtain ⟨yStar, zStar, hy_ito_raw, hz_bi, hz_gt, hy_T⟩ :=
    exists_linearBSDE_solution hB hc hmeas T hnat 0 hξ_sm hξ_lp hh_bi
  have hdrift_eq : (fun t ω ↦ if t ≤ T then (0 : ℝ) • yStar t ω - h_drv t ω else 0) =
      fun t ω ↦ if t ≤ T then
        gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0 := by
    funext t ω; dsimp only [h_drv]; by_cases ht : t ≤ T <;> simp [ht]
  have hdiff_eq : (fun j t ω ↦ if t ≤ T then
        WithLp.toLp 2 (fun i ↦ (zStar t ω).ofLp (i, j)) else 0) =
      fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0 := by simp_rw [matrixCol_def]
  have hy_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      yStar (yStar 0) (fun t ω ↦ if t ≤ T then
        gradient (fun x' ↦ f t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) := by
    rwa [hdrift_eq, hdiff_eq] at hy_ito_raw
  have hy_ce (t : ℝ≥0) (ht : t ≤ T) : yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T,
        -gradient (fun x' ↦ f s x' (uStar s ω) (vStar s ω)) (xStar s ω) ∂nnvolume) -
          phiGrad Φ (xStar T ω) | ℱ t] := by
    refine (linearBSDE_zero_condExp_ae_eq hB hc (by
      simpa only [zero_smul, zero_sub] using hy_ito_raw) hy_T ht).trans
      (condExp_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only; rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left hs.2,
      add_comm, ← sub_eq_add_neg]
  have hvar {η : ℝ≥0 → Ω → State n} {ζ : ℝ≥0 → Ω → MatrixSpace n d}
      (hpert : IsAdmissibleControl ℱ P η ζ) :
      ∫ p, (⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2) -
          yStar p.1 p.2, η p.1 p.2⟫_ℝ +
        ⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2) -
          zStar p.1 p.2, ζ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) = 0 := by
    obtain ⟨hrun_int, _, hgat⟩ :=
      gateaux_prod_eq_zero hB hc hf_assu hf_meas hΦ_cd hΦ_growth hopt hpert
    have hδx := isVectorMultiItoProcess_controlledState hB hc 0 hpert
    have hibp_int := hδx.integrable_inner_ibp hc hy_ito T
    have hibp := hδx.integral_inner_sub_eq hc (isCrossOrthogonalBrownian_of_indep hB hc) hy_ito T
    have h0_zero : ∫ ω, ⟪(0 : State n), yStar 0 ω⟫_ℝ ∂P = 0 := by simp
    have hT_eq : ∫ ω, ⟪controlledState hB 0 η ζ T ω, yStar T ω⟫_ℝ ∂P =
        -∫ ω, ⟪phiGrad Φ (xStar T ω), controlledState hB 0 η ζ T ω⟫_ℝ ∂P := by
      rw [← integral_neg]; refine integral_congr_ae (hy_T.mono fun ω hω ↦ ?_)
      dsimp only; rw [hω, inner_neg_right, real_inner_comm]
    rw [h0_zero, sub_zero, hT_eq] at hibp
    dsimp only [xStar] at hibp_int hibp ⊢
    have hsub :
        (∫ p, (⟪gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2) (vStar p.1 p.2))
            (xStar p.1 p.2), controlledState hB 0 η ζ p.1 p.2⟫_ℝ +
          ⟪gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2))
            (uStar p.1 p.2), η p.1 p.2⟫_ℝ +
          ⟪gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v')
            (vStar p.1 p.2), ζ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P)) -
        (∫ p, (⟪controlledState hB 0 η ζ p.1 p.2,
            if p.1 ≤ T then
              gradient (fun x' ↦ f p.1 x' (uStar p.1 p.2) (vStar p.1 p.2)) (xStar p.1 p.2)
            else 0⟫_ℝ +
          ⟪yStar p.1 p.2, η p.1 p.2⟫_ℝ +
          ∑ j : Fin d, ⟪matrixCol (ζ p.1 p.2) j,
            if p.1 ≤ T then matrixCol (zStar p.1 p.2) j else 0⟫_ℝ) ∂((timeMeasure T).prod P)) =
        0 := by
      rw [← hibp]; linarith
    rw [← integral_sub hrun_int hibp_int] at hsub; rw [← hsub]
    refine integral_congr_ae ?_
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp
    simp only [hp, ↓reduceIte, sum_inner_matrixCol, inner_sub_left]
    rw [real_inner_comm (controlledState hB 0 η ζ p.1 p.2) _,
      real_inner_comm (ζ p.1 p.2) (zStar p.1 p.2)]
    ring
  let η0 : ℝ≥0 → Ω → State n := fun t ω ↦ if t ≤ T then
    gradient (fun u' ↦ f t (xStar t ω) u' (vStar t ω)) (uStar t ω) - yStar t ω else 0
  let ζ0 : ℝ≥0 → Ω → MatrixSpace n d := fun t ω ↦ if t ≤ T then
    gradient (fun v' ↦ f t (xStar t ω) (uStar t ω) v') (vStar t ω) - zStar t ω else 0
  have hpert0 : IsAdmissibleControl ℱ P η0 ζ0 := by
    rw [isAdmissibleControl_iff]; refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [show (fun t ω ↦ (η0 t ω).ofLp i) = (fun t ω ↦ if t ≤ T then (gradient (fun u' ↦
          f t (xStar t ω) u' (vStar t ω)) (uStar t ω)).ofLp i else 0) -
          (fun t ω ↦ if t ≤ T then (yStar t ω).ofLp i else 0) from by
        funext t ω; dsimp only [η0, Pi.sub_apply]; by_cases ht : t ≤ T <;> simp [ht]]
      exact (brownianIntegrable_gradU_comp hf_assu hf_meas hx_bi hadm i).sub
        ((hy_ito.brownianIntegrable_coord hc i).ite_le_const T)
    · rw [show (fun t ω ↦ (ζ0 t ω).ofLp (i, j)) = (fun t ω ↦ if t ≤ T then (gradient (fun v' ↦
          f t (xStar t ω) (uStar t ω) v') (vStar t ω)).ofLp (i, j) else 0) -
          (fun t ω ↦ if t ≤ T then (zStar t ω).ofLp (i, j) else 0) from by
        funext t ω; dsimp only [ζ0, Pi.sub_apply]; by_cases ht : t ≤ T <;> simp [ht]]
      exact (brownianIntegrable_gradV_comp hf_assu hf_meas hx_bi hadm i j).sub
        ((hz_bi i j).ite_le_const T)
  have hvar0 := hvar hpert0
  have hvar0' : ∫ p,
      (‖gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2) -
          yStar p.1 p.2‖ ^ 2 +
        ‖gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2) -
          zStar p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) = 0 := by
    rw [← hvar0]
    refine integral_congr_ae (fst_le_ae_timeMeasure_prod (P := P) T |>.mono fun p hp ↦ ?_)
    dsimp only [η0, ζ0]
    rw [ite_eq_left hp, ite_eq_left hp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2) -
          yStar p.1 p.2‖ ^ 2 +
        ‖gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2) -
          zStar p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    have gu := memLp_ite_of_bi_ofLp (brownianIntegrable_gradU_comp hf_assu hf_meas hx_bi hadm)
    have gv := memLp_ite_of_bi_ofLp (fun q : Fin n × Fin d ↦
      brownianIntegrable_gradV_comp hf_assu hf_meas hx_bi hadm q.1 q.2)
    have hz := (forall_brownianIntegrable_ofLp_iff.mp fun q : Fin n × Fin d ↦ hz_bi q.1 q.2).2 T
    refine (((gu.sub (hy_ito.memLp_timeMeasure hc T)).norm.integrable_sq).add
      ((gv.sub hz).norm.integrable_sq)).congr ?_
    filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T] with p hp
    dsimp only [xStar]; simp only [Pi.add_apply, Pi.sub_apply, hp, ↓reduceIte]; rfl
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_int).mp hvar0'
  have hy_stat : Function.uncurry yStar =ᵐ[(timeMeasure T).prod P] fun p ↦
      gradient (fun u' ↦ f p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2) := by
    filter_upwards [hzero_ae] with p hp; simp only [Pi.zero_apply] at hp
    exact (sub_eq_zero.mp (eq_of_norm_sq_add_norm_sq_zero hp).1).symm
  have hz_stat : Function.uncurry zStar =ᵐ[(timeMeasure T).prod P] fun p ↦
      gradient (fun v' ↦ f p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2) := by
    filter_upwards [hzero_ae] with p hp; simp only [Pi.zero_apply] at hp
    exact (sub_eq_zero.mp (eq_of_norm_sq_add_norm_sq_zero hp).2).symm
  refine ⟨yStar, zStar, hy_ito, hz_bi, hz_gt, hy_T, hy_ce, hy_stat, hz_stat, fun hconv ↦ ?_⟩
  have h_assu := satisfiesAssu2_iff.mp hf_assu
  filter_upwards [fst_le_ae_timeMeasure_prod (P := P) T, hy_stat, hz_stat] with p hp hy hz u v
  have hdiff : DifferentiableAt ℝ (phaseF f p.1)
      (mkPhase (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) :=
    ((h_assu.2.1 p.1 hp).differentiable one_ne_zero) _
  have hcd_dual : Differentiable ℝ (fun uv : DualSpace n d ↦
      f p.1 (xStar p.1 p.2) (dualY uv) (dualZ uv)) := by
    rw [show (fun uv : DualSpace n d ↦ f p.1 (xStar p.1 p.2) (dualY uv) (dualZ uv)) =
        fun uv ↦ phaseF f p.1 (mkPhase (xStar p.1 p.2) 0 0 + phaseDualInrCLM n d uv) from
      funext fun uv ↦ by
        rw [mkPhase_add_phaseDualInrCLM, phaseF, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]]
    exact ((h_assu.2.1 p.1 hp).differentiable one_ne_zero).comp
      ((differentiable_const _).add (phaseDualInrCLM n d).differentiable)
  have hsupp := inner_gradient_le_sub_of_convexOn (hconv p.1 hp (xStar p.1 p.2)) hcd_dual
    (mkDual (uStar p.1 p.2) (vStar p.1 p.2)) (mkDual u v)
  rw [dual_grad_mkDual hdiff, ← hy, ← hz, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair, ← mkDual_sub, inner_mkDual, dualY_mkDual, dualZ_mkDual,
    dualY_mkDual, dualZ_mkDual, inner_sub_right, inner_sub_right] at hsupp
  linarith

/-- $C^2$ regularity of `legendreCost H` on `PhaseSpace n d`. -/
theorem contDiff_legendreCost {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {β₂ : ℝ} (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    {t : ℝ≥0} (ht : t ≤ T) (hH_cd : ContDiff ℝ 2 (H t)) :
    ContDiff ℝ 2
      (fun w : PhaseSpace n d ↦ legendreCost H t (phaseX w) (phaseY w) (phaseZ w)) := by
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := hH_cd.comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hrew : (fun w : PhaseSpace n d ↦ legendreCost H t (phaseX w) (phaseY w) (phaseZ w)) =
      fun w ↦ Convex.parametricFenchel Ht (WithLp.ofLp w) := by
    ext w; rw [legendreCost_apply]; congr 1; rw [phaseX_def, phaseY_def, phaseZ_def, mkDual_eta]
  rw [hrew]
  exact (Convex.contDiff_parametricFenchel hHt_cd
    (isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd)).comp
    ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).toLinearMap.toContinuousLinearMap
      |>.contDiff)

/-- Dual-variable convexity of `legendreCost H` proved directly from the Fenchel supremum. -/
theorem convexOn_dual_legendreCost {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {β₂ : ℝ} (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    {t : ℝ≥0} (ht : t ≤ T) (hH_cd : ContDiff ℝ 2 (H t)) (x : State n) :
    ConvexOn ℝ Set.univ (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) := by
  obtain ⟨hconv, hsup⟩ :=
    isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd x
  refine ⟨convex_univ, fun uv₁ _ uv₂ _ a b ha hb hab ↦ ?_⟩
  have heq (uv : DualSpace n d) : legendreCost H t x (dualY uv) (dualZ uv) =
      sSup (Set.range fun yz : DualSpace n d ↦ ⟪yz, uv⟫_ℝ - H t (WithLp.toLp 2 (x, yz))) := by
    rw [legendreCost_apply, mkDual_eta, Convex.parametricFenchel_apply,
      Dynamics.fenchelDual_apply]
  dsimp only; rw [heq (a • uv₁ + b • uv₂)]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨yz, rfl⟩
  have hbd (uv : DualSpace n d) :
      ⟪yz, uv⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) ≤ legendreCost H t x (dualY uv) (dualZ uv) := by
    rw [legendreCost_apply, mkDual_eta, Convex.parametricFenchel_apply]
    linarith [Dynamics.inner_le_add_fenchelDual hconv hsup yz uv]
  have hlin : ⟪yz, a • uv₁ + b • uv₂⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) =
      a * (⟪yz, uv₁⟫_ℝ - H t (WithLp.toLp 2 (x, yz))) +
        b * (⟪yz, uv₂⟫_ℝ - H t (WithLp.toLp 2 (x, yz))) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * ⟪yz, uv₁⟫_ℝ + b * ⟪yz, uv₂⟫_ℝ - H t (WithLp.toLp 2 (x, yz))
        = a * ⟪yz, uv₁⟫_ℝ + b * ⟪yz, uv₂⟫_ℝ - (a + b) * H t (WithLp.toLp 2 (x, yz)) := by
            rw [hab, one_mul]
      _ = _ := by ring
  dsimp only; rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hbd uv₁) ha) (mul_le_mul_of_nonneg_left (hbd uv₂) hb)

private def cutoffCost (T : ℝ≥0) (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ)
    (t : ℝ≥0) (x u : State n) (v : MatrixSpace n d) : ℝ := if t ≤ T then f t x u v else 0

private lemma cutoffCost_eq_of_le {T : ℝ≥0}
    {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {t : ℝ≥0} (ht : t ≤ T) :
    cutoffCost T f t = f t := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ ite_eq_left ht

private lemma satisfiesAssu2_cutoffCost {T : ℝ≥0}
    {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ} (hf : SatisfiesAssu2 T f C) :
    SatisfiesAssu2 T (cutoffCost T f) C := by
  have h_a := satisfiesAssu2_iff.mp hf; rw [satisfiesAssu2_iff]
  refine ⟨h_a.1, fun t ht ↦ ?_, fun t ht x u v ↦ ?_, fun t ht x u v ↦ ?_,
    fun t ht x u v ↦ ?_, fun t ht ↦ ?_⟩ <;> simp only [cutoffCost_eq_of_le ht]
  · exact h_a.2.1 t ht
  · exact h_a.2.2.1 t ht x u v
  · exact h_a.2.2.2.1 t ht x u v
  · exact h_a.2.2.2.2.1 t ht x u v
  · exact h_a.2.2.2.2.2 t ht

private lemma measurable_cutoff_legendreCost {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    {Φ : State n → ℝ} {β₂ : ℝ} (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (x u : State n) (v : MatrixSpace n d) :
    Measurable (fun t : ℝ≥0 ↦ cutoffCost T (legendreCost H) t x u v) := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (DualSpace n d)
  let seq (k : ℕ) (t : ℝ≥0) : EReal :=
    ((⟪D k, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, D k))) : ℝ)
  have hseq_meas (k : ℕ) : Measurable (seq k) :=
    continuous_coe_real_ereal.measurable.comp (measurable_const.sub (hH_meas _))
  have heq : (fun t : ℝ≥0 ↦ cutoffCost T (legendreCost H) t x u v) =
      fun t : ℝ≥0 ↦ if t ≤ T then (⨆ k : ℕ, seq k t).toReal else 0 := by
    ext t; dsimp only [cutoffCost]; split_ifs with ht
    · obtain ⟨_, hsup⟩ :=
        isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht) x
      have hHt_cont : Continuous (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) :=
        (hH_cd t ht).continuous.comp
          ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
      let φ : DualSpace n d → ℝ := fun yz ↦ ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz))
      have hφ_cont : Continuous φ := (continuous_id.inner continuous_const).sub hHt_cont
      have hbdd := Dynamics.bddAbove_fenchelDual_range hHt_cont hsup (mkDual u v)
      have hle : ⨆ k : ℕ, seq k t ≤ (sSup (Set.range φ) : ℝ) :=
        iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨D k, rfl⟩)
      have hne_top : ⨆ k : ℕ, seq k t ≠ ⊤ := ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
      have hne_bot : ⨆ k : ℕ, seq k t ≠ ⊥ := fun hbot ↦ by
        have h0 : seq 0 t ≤ ⨆ k : ℕ, seq k t := le_iSup (fun k ↦ seq k t) 0
        rw [hbot] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
      have hreal : (⨆ k : ℕ, seq k t).toReal = sSup (Set.range φ) := by
        refine le_antisymm ?_ (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
        · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]; exact hle
        · rintro _ ⟨yz, rfl⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := yz)) ε hε
          obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD yz δ hδ
          have hdist : φ yz < φ (D k) + ε := by
            have := hball (by rwa [dist_comm])
            rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
          have hk_real : φ (D k) ≤ (⨆ m : ℕ, seq m t).toReal := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
            exact le_iSup (fun m ↦ seq m t) k
          linarith
      rw [legendreCost_apply, Convex.parametricFenchel_apply, Dynamics.fenchelDual_apply]
      exact hreal.symm
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iic (Measurable.iSup hseq_meas).ereal_toReal measurable_const

/-- **Bensoussan's Stochastic Maximum Principle for `legendreCost H`**. -/
theorem stochasticMaximumPrinciple_legendreCost
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControl hB T a H Φ uStar vStar) :
    let xStar := controlledState hB a uStar vStar
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) yStar (yStar 0)
        (fun t ω ↦ if t ≤ T then gradient (fun x' ↦
          legendreCost H t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) ∧
      (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (zStar t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → zStar t ω = 0) ∧
      (yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xStar T ω)) ∧
      (∀ t ≤ T, yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T, -gradient (fun x' ↦
          legendreCost H s x' (uStar s ω) (vStar s ω)) (xStar s ω) ∂nnvolume) -
            phiGrad Φ (xStar T ω) | ℱ t]) ∧
      (Function.uncurry yStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun u' ↦
          legendreCost H p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2)) ∧
      (Function.uncurry zStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun v' ↦
          legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2)) ∧
      (∀ᵐ p ∂((timeMeasure T).prod P), ∀ (u : State n) (v : MatrixSpace n d),
        extendedHamiltonian H p.1 (xStar p.1 p.2) u v (yStar p.1 p.2) (zStar p.1 p.2) ≤
          extendedHamiltonian H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
            (yStar p.1 p.2) (zStar p.1 p.2)) := by
  have := hB.isProbabilityMeasure; intro xStar
  have hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1) := by
    have h_l := satisfiesAssu1Lipschitz_iff.mp hlip
    refine ⟨max β₁ ‖phiGrad Φ 0‖, le_trans h_l.1.le (le_max_left _ _), fun x ↦ ?_⟩
    have h0 := h_l.2.2 x 0; rw [sub_zero] at h0
    have := norm_le_norm_sub_add (phiGrad Φ x) (phiGrad Φ 0)
    have : β₁ * ‖x‖ ≤ max β₁ ‖phiGrad Φ 0‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
    have : ‖phiGrad Φ 0‖ ≤ max β₁ ‖phiGrad Φ 0‖ * 1 := by
      simpa only [mul_one] using le_max_right β₁ ‖phiGrad Φ 0‖
    linarith
  have hcost_eq (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) :
      costFunctionalOf hB T a (cutoffCost T (legendreCost H)) Φ u v =
        costFunctionalOf hB T a (legendreCost H) Φ u v := by
    rw [costFunctionalOf_apply, costFunctionalOf_apply]
    exact integral_congr_ae (.of_forall fun ω ↦ congrArg (· + _)
      (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ite_eq_left ht.2))
  have hopt0 : IsOptimalControlOf hB T a (cutoffCost T (legendreCost H)) Φ uStar vStar := by
    rw [isOptimalControl_iff_isOptimalControlOf, isOptimalControlOf_iff] at hopt
    rw [isOptimalControlOf_iff]
    exact ⟨hopt.1, fun u v hadm ↦ by rw [hcost_eq, hcost_eq]; exact hopt.2 u v hadm⟩
  obtain ⟨yStar, zStar, hy_ito, hz_bi, hz_gt, hy_T, hy_ce, hy_stat, hz_stat, hmax⟩ :=
    stochasticMaximumPrinciple_linear hB hc hmeas T hnat (satisfiesAssu2_cutoffCost hf_assu)
      (measurable_cutoff_legendreCost hmono hH_cd hH_meas) hΦ_cd hΦ_growth hopt0
  rw [show (fun t ω ↦ if t ≤ T then gradient (fun x' ↦ cutoffCost T (legendreCost H) t x'
      (uStar t ω) (vStar t ω)) (xStar t ω) else 0) = fun t ω ↦ if t ≤ T then
      gradient (fun x' ↦ legendreCost H t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0 from by
    funext t ω; by_cases ht : t ≤ T <;> simp [ht, cutoffCost_eq_of_le]] at hy_ito
  have hy_ce' (t : ℝ≥0) (ht : t ≤ T) : yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T, -gradient
      (fun x' ↦ legendreCost H s x' (uStar s ω) (vStar s ω)) (xStar s ω) ∂nnvolume) -
        phiGrad Φ (xStar T ω) | ℱ t] := by
    refine (hy_ce t ht).trans (condExp_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [cutoffCost_eq_of_le hs.2]; rfl
  have hy_stat' : Function.uncurry yStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun u' ↦
      legendreCost H p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2) := by
    filter_upwards [hy_stat, fst_le_ae_timeMeasure_prod (P := P) T] with p hp hpT
    rwa [cutoffCost_eq_of_le hpT] at hp
  have hz_stat' : Function.uncurry zStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun v' ↦
      legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2) := by
    filter_upwards [hz_stat, fst_le_ae_timeMeasure_prod (P := P) T] with p hp hpT
    rwa [cutoffCost_eq_of_le hpT] at hp
  have hconv0 : ∀ t ≤ T, ∀ x, ConvexOn ℝ Set.univ (fun uv : DualSpace n d ↦
      cutoffCost T (legendreCost H) t x (dualY uv) (dualZ uv)) := fun t ht x ↦ by
    simpa only [cutoffCost_eq_of_le ht] using convexOn_dual_legendreCost hmono ht (hH_cd t ht) x
  have hmax' : ∀ᵐ p ∂((timeMeasure T).prod P), ∀ (u : State n) (v : MatrixSpace n d),
      extendedHamiltonian H p.1 (xStar p.1 p.2) u v (yStar p.1 p.2) (zStar p.1 p.2) ≤
        extendedHamiltonian H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2) := by
    filter_upwards [hmax hconv0, fst_le_ae_timeMeasure_prod (P := P) T] with p hp hpT u v
    simp only [extendedHamiltonian_apply]; simpa only [cutoffCost, ite_eq_left hpT] using hp u v
  exact ⟨yStar, zStar, hy_ito, hz_bi, hz_gt, hy_T, hy_ce', hy_stat', hz_stat', hmax'⟩

end SMP

end Papers.arxiv_2111_02636

end
