module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceGirsanov

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Finite Gaussian Path Bridge and Uniform-in-`N` `finiteCellSum` Bounds

Develops the finite-$N$ Gaussian bridge and uniform-in-$N$ $C^m$ bounds for `finiteCellSum`
supporting Section 4.3 (`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Finite-$N$ Gaussian product space & path law**: `stdGaussianN`, `extendFin`,
   `schemePath2DFrom_extendFin_law`, `periodOp2D_eq_integral_stdGaussianN`, and
   `finiteCellSum_lift_eq_sum_integral_stdGaussianN`.
2. **Uniform-in-`(σ, N)` $C^m$ bound on `finiteCellSum`**: `continuous_iteratedFDeriv_fst`,
   `contDiffAt_and_iteratedFDeriv_integral_of_bound`, `contDiff_schemePath2DFrom_extendFin`, and
   `norm_iteratedFDeriv_finiteCellSum_lift_le`.

## Main declarations

* `Papers.«arxiv-2106.00953».stdGaussianN`, `Papers.«arxiv-2106.00953».extendFin`,
  `Papers.«arxiv-2106.00953».periodOp2D_eq_integral_stdGaussianN`
* `Papers.«arxiv-2106.00953».contDiff_schemePath2DFrom_extendFin`,
  `Papers.«arxiv-2106.00953».contDiffAt_and_iteratedFDeriv_integral_of_bound`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_finiteCellSum_lift_le`

## Source correspondence & formalization notes

* Supporting uniform-in-$N$ analytic and probabilistic machinery for Section 4.3
  (`thm:disc-to-cont`) of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
* Formalization notes: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Finite-$N$ Gaussian Product Space and Path Law -/

section FiniteGaussianPathLaw

/-- Finite-$N$ i.i.d. 2D standard Gaussian noise measure
`Measure.pi (fun _ : Fin N ↦ stdGaussian2D)`. -/
def stdGaussianN (N : ℕ) : Measure (Fin N → Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin N ↦ stdGaussian2D

/-- Definitional unfolding of `stdGaussianN`. -/
theorem stdGaussianN_def (N : ℕ) :
    stdGaussianN N = Measure.pi fun _ : Fin N ↦ stdGaussian2D := by
  rfl

instance instIsProbabilityMeasureStdGaussianN (N : ℕ) :
    IsProbabilityMeasure (stdGaussianN N) := by
  rw [stdGaussianN_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Zero-padded extension of a finite noise tuple `η : Fin N → Fin 2 → ℝ` to `ℕ → Fin 2 → ℝ`. -/
def extendFin (N : ℕ) (η : Fin N → Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  if hk : k < N then η ⟨k, hk⟩ else 0

@[simp] theorem extendFin_of_lt {N : ℕ} (η : Fin N → Fin 2 → ℝ) {k : ℕ} (hk : k < N) :
    extendFin N η k = η ⟨k, hk⟩ := by
  simp [extendFin, hk]

@[fun_prop] theorem measurable_extendFin (N : ℕ) : Measurable (extendFin N) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  dsimp only [extendFin]
  split_ifs with hk
  · exact measurable_pi_apply (⟨k, hk⟩ : Fin N)
  · exact measurable_const

theorem map_restrict_infinitePi_eq_stdGaussianN (N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map
        (fun ξ : ℕ → Fin 2 → ℝ ↦ fun i : Fin N ↦ ξ i.1) =
      stdGaussianN N := by
  let e : Fin N ≃ Finset.range N :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.isLt⟩
      invFun := fun r ↦ ⟨r.1, Finset.mem_range.mp r.2⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun r ↦ Subtype.ext rfl }
  let Φ : (Finset.range N → Fin 2 → ℝ) ≃ᵐ (Fin N → Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Fin 2 → ℝ) e.symm
  have hmp : MeasurePreserving Φ
      (Measure.pi fun _ : Finset.range N ↦ stdGaussian2D) (stdGaussianN N) := by
    simpa [Φ, stdGaussianN] using
      (measurePreserving_piCongrLeft (fun _ : Fin N ↦ stdGaussian2D) e.symm)
  have hcomp : (fun ξ : ℕ → Fin 2 → ℝ ↦ fun i : Fin N ↦ ξ i.1) =
      Φ ∘ (Finset.range N).restrict := by
    ext ξ i c
    have hΦ : Φ ((Finset.range N).restrict ξ) (e.symm (e i)) =
        (Finset.range N).restrict ξ (e i) := by
      simpa [Φ] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Fin 2 → ℝ) e.symm
        ((Finset.range N).restrict ξ) (e i)
    rw [Equiv.symm_apply_apply] at hΦ
    exact congrFun hΦ.symm c
  rw [hcomp, ← Measure.map_map Φ.measurable (Finset.measurable_restrict _),
    Measure.infinitePi_map_restrict, hmp.map_eq]

private lemma schemePath2DFrom_extendFin_eq (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) {N : ℕ} (ξ : ℕ → Fin 2 → ℝ) :
    ∀ k ≤ N,
      schemePath2DFrom v σ dt τ₀ (extendFin N fun i : Fin N ↦ ξ i.1) x₀ k =
        schemePath2DFrom v σ dt τ₀ ξ x₀ k := fun k hk ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < N := hk
    rw [schemePath2DFrom_succ, schemePath2DFrom_succ, ih hkn.le, extendFin_of_lt _ hkn]

/-- Pushforward law of `schemePath2DFrom` driven by `extendFin N η` under `stdGaussianN N`. -/
theorem schemePath2DFrom_extendFin_law (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    {N k : ℕ} (hk : k ≤ N) :
    (stdGaussianN N).map
        (fun η ↦ fun c : Fin 2 ↦
          (schemePath2DFrom v σ dt τ₀ (extendFin N η) x₀ k c : UnitAddCircle)) =
      multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k (fun c ↦ (x₀ c : UnitAddCircle)) := by
  have hm_map : Measurable (fun η : Fin N → Fin 2 → ℝ ↦ fun c : Fin 2 ↦
      (schemePath2DFrom v σ dt τ₀ (extendFin N η) x₀ k c : UnitAddCircle)) :=
    measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply c).comp
        ((measurable_schemePath2DFrom v σ dt τ₀ x₀ k).comp (measurable_extendFin N)))
  have hm_res : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ fun i : Fin N ↦ ξ i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [← map_restrict_infinitePi_eq_stdGaussianN N, Measure.map_map hm_map hm_res]
  have heq : ((fun η : Fin N → Fin 2 → ℝ ↦ fun c : Fin 2 ↦
      (schemePath2DFrom v σ dt τ₀ (extendFin N η) x₀ k c : UnitAddCircle)) ∘
        fun ξ : ℕ → Fin 2 → ℝ ↦ fun i : Fin N ↦ ξ i.1) =
      fun ξ ↦ fun c : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k c : UnitAddCircle) := by
    ext ξ c
    simp only [Function.comp_apply, schemePath2DFrom_extendFin_eq v σ dt τ₀ x₀ ξ k hk]
  rw [heq]
  exact schemePath2DFrom_law v σ dt τ₀ x₀ k

/-- Finite-$N$ Gaussian representation of `periodOp2D`:
`periodOp2D v σ N (q.1 : UnitAddCircle) ψ (fun c ↦ (q.2 c : UnitAddCircle))` as an integral
over `stdGaussianN N`. -/
theorem periodOp2D_eq_integral_stdGaussianN (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    {ψ : UnitAddTorus (Fin 2) → ℝ} (hψ : Measurable ψ) (q : STVec) :
    periodOp2D v σ N (q.1 : UnitAddCircle) ψ (fun c ↦ (q.2 c : UnitAddCircle)) =
      ∫ η : Fin N → Fin 2 → ℝ,
        ψ (fun c ↦ (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 N c :
          UnitAddCircle))
        ∂(stdGaussianN N) := by
  rw [periodOp2D_apply, periodKernel2D_def,
    ← schemePath2DFrom_extendFin_law v σ (1 / (N : ℝ)) q.1 q.2 le_rfl]
  have hm_map : Measurable (fun η : Fin N → Fin 2 → ℝ ↦ fun c : Fin 2 ↦
      (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 N c : UnitAddCircle)) :=
    measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply c).comp
        ((measurable_schemePath2DFrom v σ (1 / (N : ℝ)) q.1 q.2 N).comp (measurable_extendFin N)))
  rw [integral_map hm_map.aemeasurable hψ.aestronglyMeasurable]

/-- Finite-$N$ Gaussian representation of `finiteCellSum v σ N g` on Euclidean lifts `q : STVec`.
-/
theorem finiteCellSum_lift_eq_sum_integral_stdGaussianN (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) (q : STVec) :
    liftFun2 (finiteCellSum v σ N g) q =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ η : Fin N → Fin 2 → ℝ,
          liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
          ∂(stdGaussianN N) := by
  simp only [liftFun2_apply, finiteCellSum_apply, spaceTimeLift_apply]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∫ η : Fin N → Fin 2 → ℝ,
    g (((q.1 + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle),
      fun c ↦ (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i c : UnitAddCircle))
    ∂(stdGaussianN N))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i < N := Finset.mem_range.mp hi
  have hlaw := (schemePath2DFrom_extendFin_law v σ (1 / (N : ℝ)) q.1 q.2 hiN.le).symm
  have hm_map : Measurable (fun η : Fin N → Fin 2 → ℝ ↦ fun c : Fin 2 ↦
      (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i c : UnitAddCircle)) :=
    measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply c).comp
        ((measurable_schemePath2DFrom v σ (1 / (N : ℝ)) q.1 q.2 i).comp (measurable_extendFin N)))
  have hτ : (q.1 : UnitAddCircle) +
      ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) =
      ((q.1 + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add]
  have hmeas_g : AEStronglyMeasurable (fun y : UnitAddTorus (Fin 2) ↦
      g ((q.1 : UnitAddCircle) +
        ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y))
      ((stdGaussianN N).map (fun η ↦ fun c ↦
        (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i c : UnitAddCircle))) :=
    (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [hlaw, integral_map hm_map.aemeasurable hmeas_g]
  simp only [hτ]

end FiniteGaussianPathLaw

/-! ### 2. Joint Smoothness & Uniform-in-`N` $C^m$ Bound for `finiteCellSum` -/

section FiniteCellSumDerivatives

/-- If `H : E₁ × E₂ → G` is `ContDiff ℝ ∞`, then `x₂ ↦ iteratedFDeriv ℝ j (fun z ↦ H (z, x₂)) x₁`
is continuous in `x₂`. -/
theorem continuous_iteratedFDeriv_fst {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {H : E₁ × E₂ → G} (hH : ContDiff ℝ ∞ H) (j : ℕ) (x₁ : E₁) :
    Continuous fun x₂ : E₂ ↦ iteratedFDeriv ℝ j (fun z : E₁ ↦ H (z, x₂)) x₁ := by
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) H (ftaylorSeries ℝ H) := hH.ftaylorSeries
  have heq : ∀ x₂ : E₂,
      iteratedFDeriv ℝ j (fun z : E₁ ↦ H (z, x₂)) x₁ =
        (ftaylorSeries ℝ H (x₁, x₂) j).compContinuousLinearMap
          fun _ ↦ ContinuousLinearMap.inl ℝ E₁ E₂ := fun x₂ ↦ by
    let ι : E₁ →ᴬ[ℝ] E₁ × E₂ :=
      { toFun := fun z ↦ (z, x₂)
        linear := LinearMap.inl ℝ E₁ E₂
        map_vadd' := fun p v ↦ by simp
        cont := by fun_prop }
    have hι : ι.contLinear = ContinuousLinearMap.inl ℝ E₁ E₂ := by ext z <;> rfl
    have h1 : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (H ∘ ⇑ι)
        (fun y m ↦ (ftaylorSeries ℝ H (ι y) m).compContinuousLinearMap
          fun _ ↦ ι.contLinear) :=
      hasFTaylorSeriesUpToOn_univ_iff.mp
        ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
    simp only [hι] at h1
    exact (h1.eq_iteratedFDeriv (by simp) x₁).symm
  simp_rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin j ↦ ContinuousLinearMap.inl ℝ E₁ E₂)).continuous.comp
    ((hTS.cont j (by simp)).comp (continuous_const.prodMk continuous_id))

/-- Strengthened version of `iteratedFDeriv_integral_of_bound` also proving
`ContDiffAt ℝ (m : ℕ∞ω)` for `x ↦ ∫ a, F x a ∂P` at `x₀`. -/
theorem contDiffAt_and_iteratedFDeriv_integral_of_bound {Ω E G : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → Ω → G} {x₀ : E} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hF : ∀ a, ContDiff ℝ ∞ fun z ↦ F z a)
    (hmeas : ∀ j ≤ m, ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ F z a) x) P)
    {L : ℕ → Ω → ℝ} (hL_int : ∀ j ≤ m, Integrable (L j) P)
    (hbd : ∀ j ≤ m, ∀ x ∈ Metric.ball x₀ r, ∀ a,
      ‖iteratedFDeriv ℝ j (fun z ↦ F z a) x‖ ≤ L j a) :
    ContDiffAt ℝ (m : ℕ∞ω) (fun x ↦ ∫ a, F x a ∂P) x₀ ∧
      iteratedFDeriv ℝ m (fun x ↦ ∫ a, F x a ∂P) x₀ =
        ∫ a, iteratedFDeriv ℝ m (fun z ↦ F z a) x₀ ∂P := by
  let s : Set E := Metric.ball x₀ r
  have hs : IsOpen s := Metric.isOpen_ball
  let p : E → FormalMultilinearSeries ℝ E G := fun x j ↦
    ∫ a, iteratedFDeriv ℝ j (fun z ↦ F z a) x ∂P
  have hcont_p : ∀ j ≤ m, ContinuousOn (fun x ↦ p x j) s := fun j hj ↦
    continuousOn_of_dominated (μ := P) (bound := L j)
      (fun x hx ↦ hmeas j hj x hx)
      (fun x hx ↦ Eventually.of_forall fun a ↦ hbd j hj x hx a) (hL_int j hj)
      (Eventually.of_forall fun a ↦ ((hF a).continuous_iteratedFDeriv (by simp)).continuousOn)
  have hseries : HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun x ↦ ∫ a, F x a ∂P) p s := by
    refine ⟨fun x hx ↦ ?_, fun k hk x hx ↦ ?_, fun k hk ↦ hcont_p k (by exact_mod_cast hk)⟩
    · let C := (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv
      have hcomm := C.integral_comp_comm (𝕜 := ℝ) (μ := P) (fun a ↦ F x a)
      dsimp only [p]
      have heq : (fun a ↦ iteratedFDeriv ℝ 0 (fun z ↦ F z a) x) = fun a ↦ C (F x a) :=
        funext fun a ↦ by ext v; simp [C]
      rw [heq, hcomm]
      simp [C]
    · have hk_lt : k < m := by exact_mod_cast hk
      have hk0 : k ≤ m := hk_lt.le
      have hk1 : k + 1 ≤ m := hk_lt
      let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G)
      have hcurry : ∀ (M : E [×k + 1]→L[ℝ] G),
          C.toContinuousLinearEquiv M = C M := fun _ ↦ rfl
      have hF_int : Integrable (fun a ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) x) P :=
        Integrable.mono' (hL_int k hk0) (hmeas k hk0 x hx)
          (Eventually.of_forall fun a ↦ hbd k hk0 x hx a)
      have hF'_meas : AEStronglyMeasurable
          (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) P := by
        have heq : (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) =
            fun a ↦ C.toContinuousLinearEquiv (iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x) :=
          funext fun a ↦ by
            rw [hcurry, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, C.apply_symm_apply]
        rw [heq]
        exact C.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
          (hmeas (k + 1) hk1 x hx)
      have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := P)
        (F := fun y a ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) y)
        (F' := fun y a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) y)
        (bound := L (k + 1)) (hs.mem_nhds hx)
        (Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hmeas k hk0 y hy)
        hF_int hF'_meas
        (Eventually.of_forall fun a y hy ↦ by
          rw [norm_fderiv_iteratedFDeriv]
          exact hbd (k + 1) hk1 y hy a)
        (hL_int (k + 1) hk1)
        (Eventually.of_forall fun a y _ ↦
          ((hF a).differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasFDerivAt)
      have heq_int : (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) =
          fun a ↦ C.toContinuousLinearEquiv (iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x) :=
        funext fun a ↦ by
          rw [hcurry, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, C.apply_symm_apply]
      rw [heq_int] at hD
      have hcomm := C.toContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := P)
        (fun a ↦ iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x)
      rw [hcomm, hcurry] at hD
      exact hD.hasFDerivWithinAt
  have hx₀ : x₀ ∈ s := Metric.mem_ball_self hr
  have hsm := hseries.contDiffOn
  have hcd : ContDiffAt ℝ (m : ℕ∞ω) (fun x ↦ ∫ a, F x a ∂P) x₀ :=
    (hsm x₀ hx₀).contDiffAt (hs.mem_nhds hx₀)
  refine ⟨hcd, ?_⟩
  have heq1 := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) le_rfl hs.uniqueDiffOn hx₀
  have heq2 := iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hcd.of_le le_rfl) hx₀
  rw [heq2] at heq1
  exact heq1.symm

private lemma norm_iteratedFDeriv_prodMk_le' {E F₁ F₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {f : E → F₁} {g : E → F₂} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun z ↦ (f z, g z)) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  let f₁ : E → F₁ × F₂ := fun z ↦ ContinuousLinearMap.inl ℝ F₁ F₂ (f z)
  let g₁ : E → F₁ × F₂ := fun z ↦ ContinuousLinearMap.inr ℝ F₁ F₂ (g z)
  have heq : (fun z ↦ (f z, g z)) = f₁ + g₁ :=
    funext fun z ↦ Prod.ext (by simp [f₁, g₁]) (by simp [f₁, g₁])
  have h1 : ContDiff ℝ ∞ f₁ := (ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp hf
  have h2 : ContDiff ℝ ∞ g₁ := (ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp hg
  conv_lhs => rw [heq]
  rw [iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))]
  have hinl : ‖ContinuousLinearMap.inl ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
  have hinr : ‖ContinuousLinearMap.inr ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.inl ℝ F₁ F₂) ∘ f) x‖ ≤ _
    rw [(ContinuousLinearMap.inl ℝ F₁ F₂).iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact ((ContinuousLinearMap.inl ℝ F₁ F₂).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hinl)
  · change ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.inr ℝ F₁ F₂) ∘ g) x‖ ≤ _
    rw [(ContinuousLinearMap.inr ℝ F₁ F₂).iteratedFDeriv_comp_left hg.contDiffAt (by simp)]
    exact ((ContinuousLinearMap.inr ℝ F₁ F₂).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hinr)

private lemma contDiff_schemePath2DFrom_q (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (k : ℕ) : ContDiff ℝ ∞ fun q : STVec ↦ schemePath2DFrom v σ dt q.1 ξ q.2 k := by
  induction k with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact contDiff_snd
  | succ k ih =>
    have heq : (fun q : STVec ↦ schemePath2DFrom v σ dt q.1 ξ q.2 (k + 1)) =
        fun q ↦ schemePath2DFrom v σ dt q.1 ξ q.2 k +
          dt • driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) +
          (σ * Real.sqrt dt) • ξ k := funext fun q ↦ by
      rw [schemePath2DFrom_succ, liftStep2D_def, liftStepDet2D_eq_add_drift]
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    rw [heq]
    have hdrift : ContDiff ℝ ∞ fun q : STVec ↦
        driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) :=
      (contDiff_driftStep2D v dt).comp ((contDiff_fst.add contDiff_const).prodMk ih)
    have hsmul : ContDiff ℝ ∞ fun q : STVec ↦
        dt • driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) :=
      (contDiff_const : ContDiff ℝ ∞ fun _ : STVec ↦ dt).smul hdrift
    exact (ih.add hsmul).add contDiff_const

/-- Joint `ContDiff ℝ ∞` regularity of `(q, η) ↦ schemePath2DFrom v σ dt q.1 (extendFin N η) q.2 k`
on `STVec × (Fin N → Fin 2 → ℝ)`. -/
theorem contDiff_schemePath2DFrom_extendFin (v : VelocityField 2) (σ dt : ℝ) (N k : ℕ) :
    ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
      schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 k := by
  induction k with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact contDiff_snd.comp contDiff_fst
  | succ k ih =>
    have hξ : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ extendFin N p.2 k := by
      dsimp only [extendFin]
      split_ifs with hk
      · exact (ContinuousLinearMap.proj (⟨k, hk⟩ : Fin N) :
          (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).contDiff.comp contDiff_snd
      · exact contDiff_const
    have heq : (fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 (k + 1)) =
        fun p ↦ schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 k +
          dt • driftStep2D v dt (p.1.1 + (k : ℝ) * dt)
            (schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 k) +
          (σ * Real.sqrt dt) • extendFin N p.2 k := funext fun p ↦ by
      rw [schemePath2DFrom_succ, liftStep2D_def, liftStepDet2D_eq_add_drift]
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    rw [heq]
    have hdrift : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        driftStep2D v dt (p.1.1 + (k : ℝ) * dt)
          (schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 k) :=
      (contDiff_driftStep2D v dt).comp
        (((contDiff_fst.comp contDiff_fst).add contDiff_const).prodMk ih)
    have hsmul : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        dt • driftStep2D v dt (p.1.1 + (k : ℝ) * dt)
          (schemePath2DFrom v σ dt p.1.1 (extendFin N p.2) p.1.2 k) :=
      (contDiff_const : ContDiff ℝ ∞ fun _ : STVec × (Fin N → Fin 2 → ℝ) ↦ dt).smul hdrift
    exact (ih.add hsmul).add ((contDiff_const : ContDiff ℝ ∞ fun _ ↦ σ * Real.sqrt dt).smul hξ)

private lemma iteratedFDeriv_finsetSum_at {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F} {n : ℕ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (n : ℕ∞ω) (f i) x) :
    iteratedFDeriv ℝ n (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, iteratedFDeriv ℝ n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp
  | insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ (n : ℕ∞ω) (fun z ↦ ∑ i ∈ s, f i z) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert has
    rw [heq, iteratedFDeriv_add_apply hfa hfs, Finset.sum_insert has,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Uniform-in-`(σ, N)` $C^m$ bound on `finiteCellSum`**: for every `m : ℕ`, there exists
`C ≥ 0` depending only on `v` and `m` such that `‖D^m (liftFun2 (finiteCellSum v σ N g)) q‖`
is bounded uniformly in `σ`, `N ≥ 1`, and `q`, linearly in `∑ j ∈ Finset.range (m + 1), G j`. -/
theorem norm_iteratedFDeriv_finiteCellSum_lift_le (v : VelocityField 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) {N : ℕ}, 0 < N →
      ∀ {g : SpaceTimeTorus 2 → ℝ}, IsSmoothSpaceTime 2 g →
      ∀ {G : ℕ → ℝ}, (∀ j ≤ m, 0 ≤ G j) →
        (∀ j ≤ m, ∀ q : STVec, ‖iteratedFDeriv ℝ j (liftFun2 g) q‖ ≤ G j) →
        ∀ q : STVec,
          ‖iteratedFDeriv ℝ m (liftFun2 (finiteCellSum v σ N g)) q‖ ≤
            C * ∑ j ∈ Finset.range (m + 1), G j := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, zero_le_one, fun σ {N} hN {g} hg {G} hG_nn hG_bd q ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul, Finset.range_one,
      Finset.sum_singleton]
    rw [finiteCellSum_lift_eq_sum_integral_stdGaussianN v σ N hg.measurable q, abs_mul,
      abs_of_nonneg (by positivity)]
    have hterm : ∀ i : Fin N,
        |∫ η : Fin N → Fin 2 → ℝ,
          liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
          ∂(stdGaussianN N)| ≤ G 0 := fun i ↦ by
      refine abs_integral_le_integral_abs.trans ?_
      have hmeas_i : Measurable (fun η : Fin N → Fin 2 → ℝ ↦
          liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)) :=
        (contDiff_liftFun2 hg).continuous.measurable.comp
          (measurable_const.prodMk ((measurable_schemePath2DFrom v σ (1 / (N : ℝ)) q.1 q.2
            i.1).comp (measurable_extendFin N)))
      have hg_bd : ∀ η : Fin N → Fin 2 → ℝ,
          |liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)| ≤ G 0 := fun η ↦ by
        have h0 := hG_bd 0 le_rfl (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
          schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have hint_i : Integrable (fun η : Fin N → Fin 2 → ℝ ↦
          |liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)|)
          (stdGaussianN N) :=
        .of_bound (continuous_abs.measurable.comp hmeas_i).aestronglyMeasurable (G 0)
          (Eventually.of_forall fun η ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact hg_bd η)
      have hmono := integral_mono hint_i (integrable_const (G 0)) hg_bd
      simpa [measure_univ] using hmono
    calc (1 / (N : ℝ)) * |∑ i : Fin N, ∫ η : Fin N → Fin 2 → ℝ,
          liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
            schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
          ∂(stdGaussianN N)|
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |∫ η : Fin N → Fin 2 → ℝ,
            liftFun2 g (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
              schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
            ∂(stdGaussianN N)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, G 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = G 0 := by simp [hNpos.ne']
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    choose Kpath hK_nn hK_bd using fun j : ℕ ↦
      norm_iteratedFDeriv_schemePath2DFrom_le v (show 1 ≤ max 1 j by omega)
    let Ksum : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), Kpath j
    have hKsum_ge : 1 ≤ Ksum := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hK_nn j)
    let cardMax : ℝ := ∑ j ∈ Finset.range (m + 1), (Fintype.card (OrderedFinpartition j) : ℝ) + 1
    let C : ℝ := cardMax * Ksum ^ m
    refine ⟨C, by positivity, fun σ {N} hN {g} hg {G} hG_nn hG_bd q₀ ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using norm_fst_le z
    let Φ : Fin N → STVec → (Fin N → Fin 2 → ℝ) → STVec := fun i q η ↦
      (q.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)),
        schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 i.1)
    have hΦ_joint : ∀ i : Fin N, ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        Φ i p.1 p.2 := fun i ↦
      ((contDiff_fst.comp contDiff_fst).add contDiff_const).prodMk
        (contDiff_schemePath2DFrom_extendFin v σ (1 / (N : ℝ)) N i.1)
    have hΦ_cd : ∀ i : Fin N, ∀ η : Fin N → Fin 2 → ℝ, ContDiff ℝ ∞ fun q ↦ Φ i q η :=
      fun i η ↦ (contDiff_fst.add contDiff_const).prodMk
        (contDiff_schemePath2DFrom_q v σ (1 / (N : ℝ)) (extendFin N η) i.1)
    have hΦ_der : ∀ (i : Fin N) (η : Fin N → Fin 2 → ℝ) (q : STVec) (k : ℕ),
        1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k (fun z ↦ Φ i z η) q‖ ≤ Ksum :=
      fun i η q k hk1 hkm ↦ by
        have hpm := norm_iteratedFDeriv_prodMk_le'
          (contDiff_fst.add contDiff_const : ContDiff ℝ ∞ fun z : STVec ↦
            z.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)))
          (contDiff_schemePath2DFrom_q v σ (1 / (N : ℝ)) (extendFin N η) i.1) k q
        have hf1 : ‖iteratedFDeriv ℝ k (fun z : STVec ↦
            z.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ))) q‖ ≤ 1 := by
          have hlin : (fun z : STVec ↦ z.1 + ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ))) =
              fun z ↦ ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) z +
                ((i.1 : ℝ) + 1 / 2) * (1 / (N : ℝ)) := rfl
          rw [hlin]
          exact (norm_iteratedFDeriv_clm_add_const_le
            (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) _ hk1 q).trans hfst_norm
        have hmax : max 1 k = k := Nat.max_eq_right hk1
        have hfx := hK_bd k σ hN (extendFin N η) i.1 i.isLt.le q
        rw [hmax] at hfx
        have hks : Kpath k ≤ ∑ j ∈ Finset.range (m + 1), Kpath j :=
          Finset.single_le_sum (fun j _ ↦ hK_nn j) (Finset.mem_range.mpr (by omega))
        dsimp only [Ksum]
        linarith
    let Gsum : ℝ := ∑ j ∈ Finset.range (m + 1), G j
    have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun j hj ↦
      hG_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    let F : Fin N → STVec → (Fin N → Fin 2 → ℝ) → ℝ := fun i q η ↦ liftFun2 g (Φ i q η)
    have hF_joint : ∀ i : Fin N, ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        F i p.1 p.2 := fun i ↦ (contDiff_liftFun2 hg).comp (hΦ_joint i)
    have hF_cd : ∀ i η, ContDiff ℝ ∞ fun q ↦ F i q η := fun i η ↦
      (contDiff_liftFun2 hg).comp (hΦ_cd i η)
    have hF_bd : ∀ i : Fin N, ∀ j ≤ m, ∀ q : STVec, ∀ η : Fin N → Fin 2 → ℝ,
        ‖iteratedFDeriv ℝ j (fun z ↦ F i z η) q‖ ≤ C * Gsum := by
      intro i j hj q η
      by_cases hj0 : j = 0
      · subst hj0
        have hg0 : ‖liftFun2 g (Φ i q η)‖ ≤ G 0 := by
          have h0 := hG_bd 0 (Nat.zero_le m) (Φ i q η)
          rwa [norm_iteratedFDeriv_zero] at h0
        have hG0 : G 0 ≤ Gsum := Finset.single_le_sum (fun r hr ↦
          hG_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (Finset.mem_range.mpr (by omega))
        rw [norm_iteratedFDeriv_zero]
        have hc1 : 1 ≤ C := by
          have hc : 1 ≤ cardMax := by
            dsimp only [cardMax]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have hkpow : 1 ≤ Ksum ^ m := one_le_pow₀ hKsum_ge
          dsimp only [C]; nlinarith
        calc ‖liftFun2 g (Φ i q η)‖ ≤ G 0 := hg0
          _ ≤ Gsum := hG0
          _ = 1 * Gsum := (one_mul _).symm
          _ ≤ C * Gsum := mul_le_mul_of_nonneg_right hc1 hGsum_nn
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hcomp := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
          ((contDiff_liftFun2 hg).contDiffAt.of_le (by simp))
          ((hΦ_cd i η).contDiffAt.of_le (by simp))
          (fun r hr1 hrj ↦ hΦ_der i η q r hr1 (hrj.trans hj))
        have hsum_g : ∑ c : OrderedFinpartition j,
            ‖iteratedFDeriv ℝ c.length (liftFun2 g) (Φ i q η)‖ ≤
            (Fintype.card (OrderedFinpartition j) : ℝ) * Gsum := by
          have ht : ∀ c : OrderedFinpartition j,
              ‖iteratedFDeriv ℝ c.length (liftFun2 g) (Φ i q η)‖ ≤ Gsum := fun c ↦ by
            have hcl : c.length ≤ j := c.length_le
            have h1 := hG_bd c.length (hcl.trans hj) (Φ i q η)
            have h2 : G c.length ≤ Gsum := Finset.single_le_sum (fun r hr ↦
              hG_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
              (Finset.mem_range.mpr (by omega))
            exact h1.trans h2
          simpa using Finset.sum_le_card_nsmul Finset.univ _ Gsum fun c _ ↦ ht c
        have hmax1 : max 1 Ksum = Ksum := max_eq_right hKsum_ge
        rw [hmax1] at hcomp
        have hcard : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ cardMax := by
          have hs := Finset.single_le_sum (fun r _ ↦ (Nat.cast_nonneg _ :
              (0 : ℝ) ≤ (Fintype.card (OrderedFinpartition r) : ℝ)))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          dsimp only [cardMax]; linarith
        have hpow : Ksum ^ j ≤ Ksum ^ m := pow_le_pow_right₀ hKsum_ge hj
        calc ‖iteratedFDeriv ℝ j (fun z ↦ F i z η) q‖
            ≤ Ksum ^ j * ∑ c : OrderedFinpartition j,
                ‖iteratedFDeriv ℝ c.length (liftFun2 g) (Φ i q η)‖ := hcomp
          _ ≤ Ksum ^ j * ((Fintype.card (OrderedFinpartition j) : ℝ) * Gsum) :=
              mul_le_mul_of_nonneg_left hsum_g (pow_nonneg (zero_le_one.trans hKsum_ge) j)
          _ ≤ Ksum ^ m * (cardMax * Gsum) := by
              gcongr
          _ = C * Gsum := by dsimp only [C]; ring
    have hterm_diff : ∀ i : Fin N,
        ContDiffAt ℝ (m : ℕ∞ω) (fun q ↦ ∫ η : Fin N → Fin 2 → ℝ, F i q η ∂(stdGaussianN N)) q₀ ∧
          iteratedFDeriv ℝ m (fun q ↦ ∫ η : Fin N → Fin 2 → ℝ, F i q η ∂(stdGaussianN N)) q₀ =
            ∫ η : Fin N → Fin 2 → ℝ, iteratedFDeriv ℝ m (fun z ↦ F i z η) q₀
              ∂(stdGaussianN N) := fun i ↦
      contDiffAt_and_iteratedFDeriv_integral_of_bound (x₀ := q₀) one_pos m (hF_cd i)
        (fun j _ x _ ↦ (continuous_iteratedFDeriv_fst (hF_joint i) j x).aestronglyMeasurable)
        (fun _ _ ↦ integrable_const (C * Gsum))
        (fun j hj x _ η ↦ hF_bd i j hj x η)
    have hsum_fn : liftFun2 (finiteCellSum v σ N g) =
        (1 / (N : ℝ)) • fun q : STVec ↦
          ∑ i : Fin N, ∫ η : Fin N → Fin 2 → ℝ, F i q η ∂(stdGaussianN N) := by
      ext q
      rw [finiteCellSum_lift_eq_sum_integral_stdGaussianN v σ N hg.measurable q]
      rfl
    have hsum_cd : ContDiffAt ℝ (m : ℕ∞ω)
        (fun q : STVec ↦ ∑ i : Fin N, ∫ η : Fin N → Fin 2 → ℝ, F i q η ∂(stdGaussianN N))
        q₀ := by
      simpa only [Finset.sum_apply] using
        ContDiffAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hterm_diff i).1
    rw [hsum_fn, iteratedFDeriv_const_smul_apply hsum_cd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hsum_apply_eq : (fun q : STVec ↦ ∑ i : Fin N, ∫ η, F i q η ∂(stdGaussianN N)) =
        fun q ↦ ∑ i ∈ Finset.univ, (fun z ↦ ∫ η, F i z η ∂(stdGaussianN N)) q := rfl
    rw [hsum_apply_eq, iteratedFDeriv_finsetSum_at Finset.univ fun i _ ↦ (hterm_diff i).1]
    have hterm_norm : ∀ i : Fin N,
        ‖iteratedFDeriv ℝ m (fun q ↦ ∫ η, F i q η ∂(stdGaussianN N)) q₀‖ ≤ C * Gsum := fun i ↦ by
      rw [(hterm_diff i).2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_n : Integrable (fun η ↦ ‖iteratedFDeriv ℝ m (fun z ↦ F i z η) q₀‖)
          (stdGaussianN N) :=
        (integrable_const (C * Gsum)).mono'
          (continuous_iteratedFDeriv_fst (hF_joint i) m q₀).aestronglyMeasurable.norm
          (Eventually.of_forall fun η ↦ by
            simpa only [Real.norm_eq_abs, abs_norm] using hF_bd i m le_rfl q₀ η)
      have hmono := integral_mono hint_n (integrable_const (C * Gsum)) fun η ↦
        hF_bd i m le_rfl q₀ η
      simpa [measure_univ] using hmono
    calc (1 / (N : ℝ)) * ‖∑ i : Fin N,
          iteratedFDeriv ℝ m (fun q ↦ ∫ η, F i q η ∂(stdGaussianN N)) q₀‖
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N,
            ‖iteratedFDeriv ℝ m (fun q ↦ ∫ η, F i q η ∂(stdGaussianN N)) q₀‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, C * Gsum :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_norm i) (by positivity)
      _ = C * Gsum := by simp [hNpos.ne']

end FiniteCellSumDerivatives

end Papers.arxiv_2106_00953
