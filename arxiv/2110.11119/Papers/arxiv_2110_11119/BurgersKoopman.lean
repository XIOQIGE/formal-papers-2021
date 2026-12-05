module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.BurgersSpectral
public import Papers.arxiv_2110_11119.ColeHopf
public import Papers.arxiv_2110_11119.LinearHeatEstimates
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.NonlinearHeatDynamics
public import Papers.arxiv_2110_11119.NonlinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis
public import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burgers Koopman Flow, Basin Thresholds, and Spectral Decompositions

Formalization of the Burgers flow map `Φ^t_ℬ`, the Koopman semigroup `𝒦^t_ℬ` on
`C(L²(0, 1), ℝ)` and its eigen-observables, the threshold time `τ_ℬ`, the open sink basin
`Ω_ℬ(θ₀)`, and the ordered and unconditional Koopman decompositions around `s₀ = C(f̃₀)`
(`arXiv:2110.11119v1` §5.3–§5.5, §6.5–§6.7), proved with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_11119.burgersFlowMap`, `Papers.arxiv_2110_11119.continuous_burgersFlowMap`,
  `Papers.arxiv_2110_11119.burgersFlowMap_add`,
  `Papers.arxiv_2110_11119.hopfTransform_burgersFlowMap`,
  `Papers.arxiv_2110_11119.burgersFlowMap_ae_eq_classicalCole`
* `Papers.arxiv_2110_11119.burgersKoopman`,
  `Papers.arxiv_2110_11119.burgersKoopman_phiObservableCont`,
  `Papers.arxiv_2110_11119.not_burgersKoopman_one_eq_exp_eigenval_one`
* `Papers.arxiv_2110_11119.tauB`, `Papers.arxiv_2110_11119.continuous_tauB`,
  `Papers.arxiv_2110_11119.nhdOmegaB`, `Papers.arxiv_2110_11119.isOpen_nhdOmegaB`,
  `Papers.arxiv_2110_11119.abs_burgersRemainderRatio_lt_one_of_tauB_lt`,
  `Papers.arxiv_2110_11119.hasSum_ordered_burgersKoopman_of_tauB_lt`,
  `Papers.arxiv_2110_11119.hasSum_ordered_burgersKoopman_of_mem_nhdOmegaB`,
  `Papers.arxiv_2110_11119.hasSum_burgersKoopman_eval_of_tauTildeB_lt`,
  `Papers.arxiv_2110_11119.hasSum_burgersKoopman_eval_of_mem_nhdOmegaTildeB`,
  `Papers.arxiv_2110_11119.exists_nondegenerate_burgersKoopman_witness`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`): Section 5.3 (`\label{ssKBf}`,
`\label{KNass}`, `\label{finalKF}`, `\label{L2H1}`), Section 5.4 (`\label{ssAKB}`,
`\label{finalKB}`), Section 5.5 (`\label{ssKB}`, `\label{fKB}`, `\label{mult}`, `\label{vpKB1}`,
`\label{vpKB2}`), Section 6.6 (`\label{proof4bis}`), Section 6.7 (`\label{proof4ter}`), and
Section 6.8 (`\label{proof5}`).

## Formalization Notes

* Section 5.5, Eq. (55) (`\label{vpKB2}`, `arXiv:2110.11119v1`) writes
  $\varphi_\nu = \prod_{i=1}^k \frac{c_{q_i} \circ H}{c_0 \circ H}$ (with lower product index
  $i = 1$ instead of $i = 0$, dummy upper limit $k$ instead of $m$, and
  $q_0 \in \mathbb{N} \setminus \{0\}$). Omitting the $i = 0$ factor collapses $m = 0$ ($k = 0$) to
  the empty product $\varphi_{(q_0)} = 1$, which is fixed by $\mathcal{K}^t_{\mathcal{B}}$ rather
  than scaled by $e^{-(\mu_{q_0} - \mu_0)t}$ (`burgersKoopman_phiObservableCont` proves the
  corrected $i = 0 \dots m$ formula; `not_burgersKoopman_one_eq_exp_eigenval_one` gives a
  compiling counterexample at $V \equiv 1$, $t = 1$, $q_0 = 1$).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Burgers Flow Map `Φ^t_ℬ` and Koopman Semigroup `𝒦^t_ℬ` -/

section BurgersKoopmanFlow

/-- Burgers dynamical flow $\Phi^t_{\mathcal{B}}(u_0) = C(\Phi^t_{\mathcal{H}}(H(u_0)))$ on
$L^2(0, 1)$ for $t \ge 0$ (`u₀` for $t \le 0$). -/
def burgersFlowMap (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (u₀ : L2UnitInterval) : L2UnitInterval :=
  if t ≤ 0 then u₀ else coleTransform (linearHeatFlow V hV t (hopfTransform u₀))

/-- Unfolding identity for `burgersFlowMap`. -/
theorem burgersFlowMap_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (u₀ : L2UnitInterval) :
    burgersFlowMap V hV t u₀ =
      if t ≤ 0 then u₀ else coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) := by
  unfold burgersFlowMap; rfl

/-- Initial identity `burgersFlowMap V hV 0 u₀ = u₀`. -/
@[simp, grind =]
theorem burgersFlowMap_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    burgersFlowMap V hV 0 u₀ = u₀ := by
  rw [burgersFlowMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]

/-- Cole–Hopf representation `Φ^t_ℬ(u₀) = C(Φ^t_ℋ(H(u₀)))` for all `t ≥ 0`. -/
theorem burgersFlowMap_of_nonneg (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (u₀ : L2UnitInterval) :
    burgersFlowMap V hV t u₀ = coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [burgersFlowMap_zero, linearHeatFlow_zero, ContinuousLinearMap.id_apply,
      coleTransform_hopfTransform]
  · rw [burgersFlowMap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_pos))]

/-- Global continuity of `burgersFlowMap V hV t : L2UnitInterval → L2UnitInterval`. -/
theorem continuous_burgersFlowMap (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    Continuous (burgersFlowMap V hV t) := by
  by_cases ht : t ≤ 0
  · have heq : burgersFlowMap V hV t = id := funext fun u₀ ↦ by
      rw [burgersFlowMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), id_eq]
    rw [heq]
    exact continuous_id
  · have ht_nn : 0 ≤ t := (not_le.mp ht).le
    have heq : burgersFlowMap V hV t =
        fun u₀ ↦ coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) :=
      funext fun u₀ ↦ burgersFlowMap_of_nonneg V hV ht_nn u₀
    rw [heq]
    exact continuousOn_coleTransform.comp_continuous
      ((linearHeatFlow V hV t).continuous.comp differentiable_hopfTransform.continuous)
      fun u₀ ↦ linearHeatFlow_mem_posH1Set hV ht_nn (hopfTransform_mem_posH1Set u₀)

/-- Cole–Hopf intertwining `H(Φ^t_ℬ(u₀)) = Φ^t_𝒩(H(u₀))` (`main.tex` §5.1, §5.5). -/
theorem hopfTransform_burgersFlowMap {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : L2UnitInterval) :
    hopfTransform (burgersFlowMap V hV t u₀) = nonlinearHeatFlow V hV t (hopfTransform u₀) := by
  rw [burgersFlowMap_of_nonneg V hV ht u₀,
    hopfTransform_coleTransform_of_mem_posH1Set
      (linearHeatFlow_mem_posH1Set hV ht (hopfTransform_mem_posH1Set u₀)),
    ← linearHeatMean_def,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV (hopfTransform_mem_unitMeanPosH1Set u₀) ht]

/-- Nonlinear-heat Cole–Hopf representation `Φ^t_ℬ(u₀) = C(Φ^t_𝒩(H(u₀)))` for `t ≥ 0`. -/
theorem burgersFlowMap_eq_coleTransform_nonlinearHeatFlow {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t) (u₀ : L2UnitInterval) :
    burgersFlowMap V hV t u₀ = coleTransform (nonlinearHeatFlow V hV t (hopfTransform u₀)) := by
  rw [← coleTransform_hopfTransform (burgersFlowMap V hV t u₀),
    hopfTransform_burgersFlowMap hV ht u₀]

/-- Semiflow property `Φ^{t+s}_ℬ(u₀) = Φ^t_ℬ(Φ^s_ℬ(u₀))` for `t, s ≥ 0`. -/
theorem burgersFlowMap_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (u₀ : L2UnitInterval) :
    burgersFlowMap V hV (t + s) u₀ = burgersFlowMap V hV t (burgersFlowMap V hV s u₀) := by
  have hg_ne : (linearHeatMean V hV (hopfTransform u₀) s)⁻¹ ≠ 0 :=
    inv_ne_zero (linearHeatMean_pos_of_mem_posH1Set hV hs (hopfTransform_mem_posH1Set u₀)).ne'
  rw [burgersFlowMap_of_nonneg V hV (add_nonneg ht hs) u₀,
    burgersFlowMap_of_nonneg V hV ht _,
    hopfTransform_burgersFlowMap hV hs u₀,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV (hopfTransform_mem_unitMeanPosH1Set u₀) hs,
    map_smul, ← ContinuousLinearMap.comp_apply, ← linearHeatFlow_add hV ht hs,
    coleTransform_smul hg_ne
      (linearHeatFlow_mem_posH1Set hV (add_nonneg ht hs) (hopfTransform_mem_posH1Set u₀))]

/-- Almost-everywhere agreement on `(0, 1)` of `burgersFlowMap V hV t u₀` (`t > 0`) with the
classical Cole transform of `linearHeatEval V hV (hopfTransform u₀) t`. -/
theorem burgersFlowMap_ae_eq_classicalCole {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) :
    (burgersFlowMap V hV t u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) := by
  let v : H1UnitInterval := linearHeatFlow V hV t (hopfTransform u₀)
  have hv_pos : v ∈ posH1Set := linearHeatFlow_mem_posH1Set hV ht.le (hopfTransform_mem_posH1Set u₀)
  have hval : ∀ s : ℝ, evalH1 v (Set.projIcc 0 1 zero_le_one s) =
      linearHeatEval V hV (hopfTransform u₀) t s := fun s ↦
    evalH1_linearHeatFlow_projIcc_eq hV (hopfTransform u₀) ht.le s
  have hae_grad : (TauCeti.W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      derivWithin (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) (Icc (0 : ℝ) 1) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_hasDerivAt_evalH1 v] with x hx hxI
    have hd : HasDerivAt (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y)
        (TauCeti.W1p.gradient v x) x := by
      simpa only [hval] using hx (Ioo_subset_Ioc_self hxI)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxI.1 hxI.2), hd.deriv]
  rw [burgersFlowMap_of_nonneg V hV ht.le u₀]
  filter_upwards [coeFn_coleTransform_of_mem_posH1Set hv_pos, hae_grad] with x hc hg
  rw [hc, coleRaw_def, hval, hg, classicalCole_apply]

/-- Burgers Koopman operator
$\mathcal{K}^t_{\mathcal{B}}(\phi)(u_0) = \phi(\Phi^t_{\mathcal{B}}(u_0))$
on $C(L^2(0, 1), \mathbb{R})$ (`main.tex` §5.5 Eq. `\label{fKB}`). -/
def burgersKoopman (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(L2UnitInterval, ℝ)) : C(L2UnitInterval, ℝ) :=
  ϕ.comp ⟨burgersFlowMap V hV t, continuous_burgersFlowMap V hV t⟩

/-- Unfolding identity for `burgersKoopman`. -/
theorem burgersKoopman_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV t ϕ =
      ϕ.comp ⟨burgersFlowMap V hV t, continuous_burgersFlowMap V hV t⟩ := by
  unfold burgersKoopman; rfl

/-- Pointwise evaluation formula `𝒦^t_ℬ(ϕ)(u₀) = ϕ(Φ^t_ℬ(u₀))` (`main.tex` Eq. `\label{fKB}`). -/
@[simp, grind =]
theorem burgersKoopman_apply (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(L2UnitInterval, ℝ)) (u₀ : L2UnitInterval) :
    burgersKoopman V hV t ϕ u₀ = ϕ (burgersFlowMap V hV t u₀) := by
  unfold burgersKoopman; rfl

/-- Additivity `𝒦^t_ℬ(ϕ₁ + ϕ₂) = 𝒦^t_ℬ(ϕ₁) + 𝒦^t_ℬ(ϕ₂)`. -/
theorem burgersKoopman_add (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV t (ϕ₁ + ϕ₂) = burgersKoopman V hV t ϕ₁ + burgersKoopman V hV t ϕ₂ := by
  ext u₀; simp

/-- Homogeneity `𝒦^t_ℬ(r • ϕ) = r • 𝒦^t_ℬ(ϕ)`. -/
theorem burgersKoopman_smul (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) (r : ℝ)
    (ϕ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV t (r • ϕ) = r • burgersKoopman V hV t ϕ := by
  ext u₀; simp

/-- Multiplicativity `𝒦^t_ℬ(ϕ₁ * ϕ₂) = 𝒦^t_ℬ(ϕ₁) * 𝒦^t_ℬ(ϕ₂)` (`main.tex` Eq. `\label{mult}`). -/
theorem burgersKoopman_mul (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV t (ϕ₁ * ϕ₂) = burgersKoopman V hV t ϕ₁ * burgersKoopman V hV t ϕ₂ := by
  ext u₀; simp

/-- Unit preservation `𝒦^t_ℬ(1) = 1`. -/
theorem burgersKoopman_one (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    burgersKoopman V hV t 1 = 1 := by ext u₀; simp

/-- Initial identity `𝒦⁰_ℬ(ϕ) = ϕ`. -/
theorem burgersKoopman_zero_time (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (ϕ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV 0 ϕ = ϕ := by ext u₀; simp

/-- Semigroup law `𝒦^{t+s}_ℬ(ϕ) = 𝒦^s_ℬ(𝒦^t_ℬ(ϕ))` for `t, s ≥ 0`. -/
theorem burgersKoopman_time_add (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ϕ : C(L2UnitInterval, ℝ)) :
    burgersKoopman V hV (t + s) ϕ = burgersKoopman V hV s (burgersKoopman V hV t ϕ) := by
  ext u₀; simp [burgersFlowMap_add hV ht hs u₀]

private lemma koopmanEigenval_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    koopmanEigenval V ν =
      (eigenval V ν.q₀ - eigenval V 0) +
        ∑ i : Fin ν.m, (eigenval V (ν.tail i : ℕ) - eigenval V 0) := by
  let S : Finset ℕ := insert ν.q₀ (Finset.univ.image fun i : Fin ν.m ↦ (ν.tail i : ℕ))
  let v₀ : H1UnitInterval := ∑ q ∈ S, eigenfuncH1 V q
  have hfc : ∀ q ∈ S, fourierCoeff V q v₀ = 1 := fun q hq ↦ by
    simp only [v₀, map_sum, fourierCoeff_eigenfuncH1 hV q]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq; simp [Ne.symm hrq]
    · intro hnot; exact absurd hq hnot
  have hobs : linearHeatProductObs V ν v₀ = 1 := by
    rw [linearHeatProductObs_apply, hfc ν.q₀ (Finset.mem_insert_self _ _), one_mul]
    exact Finset.prod_eq_one fun i _ ↦
      hfc (ν.tail i : ℕ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h1 := congrArg (fun ϕ : C(H1UnitInterval, ℝ) ↦ ϕ v₀)
    (linearHeatKoopmanH1_linearHeatProductObs hV zero_le_one ν)
  rw [linearHeatKoopmanH1_apply, linearHeatProductObs_apply, ContinuousMap.smul_apply,
    smul_eq_mul, hobs, mul_one, fourierCoeff_linearHeatFlow hV zero_le_one v₀ ν.q₀,
    hfc ν.q₀ (Finset.mem_insert_self _ _), mul_one] at h1
  simp only [fourierCoeff_linearHeatFlow hV zero_le_one v₀,
    fun i : Fin ν.m ↦ hfc (ν.tail i : ℕ)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    mul_one, ← Real.exp_sum, ← Real.exp_add] at h1
  have hexp_eq := Real.exp_injective h1
  simp only [Finset.sum_neg_distrib] at hexp_eq
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [linearHeatEigenSum_eq_koopmanEigenval_add V ν]

/-- Eigen-observable theorem (`main.tex` §5.5 Eq. `\label{vpKB1}`–`\label{vpKB2}`): for every
multi-index `ν : KoopmanIndex` and `t ≥ 0`,
`𝒦^t_ℬ(φ_ν) = e^{-λ_ν t} • φ_ν`. -/
theorem burgersKoopman_phiObservableCont {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (ν : KoopmanIndex) :
    burgersKoopman V hV t (phiObservableCont V hV ν) =
      Real.exp (-koopmanEigenval V ν * t) • phiObservableCont V hV ν := by
  ext u₀
  let v₀ : H1UnitInterval := hopfTransform u₀
  let g : ℝ := linearHeatMean V hV v₀ t
  have hv₀ : v₀ ∈ unitMeanPosH1Set := hopfTransform_mem_unitMeanPosH1Set u₀
  have hg : g ≠ 0 := (linearHeatMean_pos_of_mem_posH1Set hV ht hv₀.1).ne'
  have hintw : hopfTransform (burgersFlowMap V hV t u₀) = g⁻¹ • linearHeatFlow V hV t v₀ := by
    rw [hopfTransform_burgersFlowMap hV ht u₀,
      nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV hv₀ ht]
  have hratio : ∀ q : ℕ,
      fourierCoeff V q (hopfTransform (burgersFlowMap V hV t u₀)) /
          fourierCoeff V 0 (hopfTransform (burgersFlowMap V hV t u₀)) =
        Real.exp (-(eigenval V q - eigenval V 0) * t) *
          (fourierCoeff V q v₀ / fourierCoeff V 0 v₀) := fun q ↦ by
    rw [hintw, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      fourierCoeff_linearHeatFlow hV ht v₀ q, fourierCoeff_linearHeatFlow hV ht v₀ 0,
      mul_div_mul_left _ _ (inv_ne_zero hg)]
    have hexp_sub : Real.exp (-eigenval V q * t) / Real.exp (-eigenval V 0 * t) =
        Real.exp (-(eigenval V q - eigenval V 0) * t) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [mul_div_mul_comm, hexp_sub]
  simp only [burgersKoopman_apply, phiObservableCont_apply, phiObservable_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [hratio ν.q₀]
  simp_rw [fun i : Fin ν.m ↦ hratio (ν.tail i : ℕ)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hexp_all :
      Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
        Real.exp (∑ i : Fin ν.m, -(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t) =
      Real.exp (-koopmanEigenval V ν * t) := by
    rw [← Real.exp_add, koopmanEigenval_eq hV ν]
    congr 1
    simp only [neg_add, add_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  calc Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
          (fourierCoeff V ν.q₀ v₀ / fourierCoeff V 0 v₀) *
        (Real.exp (∑ i : Fin ν.m, -(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t) *
          ∏ i : Fin ν.m, fourierCoeff V (ν.tail i : ℕ) v₀ / fourierCoeff V 0 v₀)
      = (Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
          Real.exp (∑ i : Fin ν.m, -(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t)) *
        ((fourierCoeff V ν.q₀ v₀ / fourierCoeff V 0 v₀) *
          ∏ i : Fin ν.m, fourierCoeff V (ν.tail i : ℕ) v₀ / fourierCoeff V 0 v₀) := by ring
    _ = _ := by rw [hexp_all]

/-- Counterexample to the `i = 1` lower-index product typo in Eq. `(38)` (`\label{vpKB2}`,
`main.tex` line 642): for $V(x) = 1$, $t = 1 > 0$, and $q_0 = 1$, the $i = 0$-omitted product
$\prod_{i=1}^0 = 1$ is fixed by $\mathcal{K}^1_{\mathcal{B}}$ and is not an eigen-observable with
eigenvalue $e^{-(\mu_1 - \mu_0)}$. -/
theorem not_burgersKoopman_one_eq_exp_eigenval_one :
    burgersKoopman (fun _ : ℝ ↦ (1 : ℝ)) (isRegularPosPotential_const zero_lt_one) 1 1 ≠
      Real.exp (-(eigenval (fun _ : ℝ ↦ (1 : ℝ)) 1 -
        eigenval (fun _ : ℝ ↦ (1 : ℝ)) 0) * 1) • (1 : C(L2UnitInterval, ℝ)) := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : IsRegularPosPotential V := isRegularPosPotential_const zero_lt_one
  intro heq
  have h0 := congrArg (fun ϕ : C(L2UnitInterval, ℝ) ↦ ϕ 0) heq
  simp only [burgersKoopman_one, ContinuousMap.one_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mul_one] at h0
  have hlt : -(eigenval (fun _ : ℝ ↦ (1 : ℝ)) 1 - eigenval (fun _ : ℝ ↦ (1 : ℝ)) 0) < 0 := by
    have hgap : eigenval V 0 < eigenval V 1 := eigenval_zero_lt_one hV
    dsimp only [V] at hgap
    linarith
  linarith [Real.exp_lt_one_iff.mpr hlt]

end BurgersKoopmanFlow

/-! ### 2. Convergence Time `τ_ℬ`, Sink Basin `Ω_ℬ(θ₀)`, and Koopman Decompositions -/

section BurgersKoopmanDecomposition

/-- Ordered-expansion threshold time $\tau_{\mathcal{B}}(u_0) \ge 0$ (`0` when
$H(u_0) = \tilde{f}_0$, else $h_1^{-1}(m_0^2 / \|H(u_0) - \tilde{f}_0\|_{L^2})$,
`main.tex` §5.3). -/
def tauB (V : ℝ → ℝ) (_hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) : ℝ :=
  if ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ = 0 then 0
  else h1Inv V (groundMin V ^ 2 /
    ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖)

/-- Unfolding identity for `tauB`. -/
theorem tauB_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    tauB V hV u₀ =
      if ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ = 0 then 0
      else h1Inv V (groundMin V ^ 2 /
        ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖) := by
  unfold tauB; rfl

/-- Nonnegativity `0 ≤ tauB V hV u₀`. -/
theorem tauB_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    0 ≤ tauB V hV u₀ := by
  rw [tauB_def]
  split_ifs with hd
  · exact le_rfl
  · exact (h1Inv_pos hV (div_pos (pow_pos (groundMin_pos hV) 2)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)))).le

private lemma continuous_hopfSubSteadyNorm (V : ℝ → ℝ) :
    Continuous (fun u₀ : L2UnitInterval ↦
      ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖) := by
  have h1 : Continuous (fun u₀ : L2UnitInterval ↦ TauCeti.W1p.value (hopfTransform u₀)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      TauCeti.W1p.valueL.continuous.comp differentiable_hopfTransform.continuous
  exact (h1.sub continuous_const).norm

/-- Global continuity of `tauB V hV : L2UnitInterval → ℝ` (`main.tex` §6.6 line 853). -/
theorem continuous_tauB {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Continuous (tauB V hV) := by
  let d : L2UnitInterval → ℝ := fun u₀ ↦
    ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖
  have hd_cont : Continuous d := continuous_hopfSubSteadyNorm V
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hd0 : d u₀ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_h1Inv_atTop hV) ε hε
    let M₁ : ℝ := max 1 M
    have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt
      (groundMin V ^ 2 / M₁) (div_pos (pow_pos (groundMin_pos hV) 2) hM₁)
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have htau0 : tauB V hV u₀ = 0 := by
      rw [tauB_def]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h)
    rw [htau0, Real.dist_eq, sub_zero, tauB_def]
    split_ifs with hdu
    · simpa only [abs_zero] using hε
    · have hdu_pos : 0 < d u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdu)
      have hdu_lt : d u < groundMin V ^ 2 / M₁ := by
        have h1 := hδ_ball hu
        rw [Real.dist_eq, hd0, sub_zero] at h1
        exact (abs_of_nonneg (norm_nonneg _)).symm.trans_lt h1
      have hM_le : M ≤ groundMin V ^ 2 / d u := by
        have h1 : M₁ < groundMin V ^ 2 / d u := (lt_div_iff₀ hdu_pos).mpr
          (by linarith [mul_comm (d u) M₁, (lt_div_iff₀ hM₁).mp hdu_lt])
        exact (le_max_right 1 M).trans h1.le
      simpa only [Real.dist_eq, sub_zero] using hM (groundMin V ^ 2 / d u) hM_le
  · have hd_pos : 0 < d u₀ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hcomp : ContinuousAt (fun u ↦ h1Inv V (groundMin V ^ 2 / d u)) u₀ :=
      ContinuousAt.comp (g := h1Inv V) (f := fun u ↦ groundMin V ^ 2 / d u)
        ((continuousOn_h1Inv hV).continuousAt
          (Ioi_mem_nhds (div_pos (pow_pos (groundMin_pos hV) 2) hd_pos)))
        (continuousAt_const.div hd_cont.continuousAt hd0)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage hd_cont).mem_nhds hd0] with u hu
    rw [tauB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- Open basin neighbourhood $\Omega_{\mathcal{B}}(\theta_0) \subset L^2(0, 1)$ of the stationary
sink $s_0 = C(\tilde{f}_0)$ (`main.tex` §5.3 Eq. `\label{L2H1}`). -/
def nhdOmegaB (V : ℝ → ℝ) (θ₀ : ℝ) : Set L2UnitInterval :=
  {u₀ : L2UnitInterval |
    ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ <
      groundMin V ^ 2 / h1Fun V θ₀}

/-- Unfolding identity for `nhdOmegaB`. -/
theorem nhdOmegaB_def (V : ℝ → ℝ) (θ₀ : ℝ) :
    nhdOmegaB V θ₀ =
      {u₀ : L2UnitInterval |
        ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ <
          groundMin V ^ 2 / h1Fun V θ₀} := by
  unfold nhdOmegaB; rfl

/-- Membership characterization for `nhdOmegaB`. -/
@[simp, grind =]
theorem mem_nhdOmegaB_iff {V : ℝ → ℝ} {θ₀ : ℝ} {u₀ : L2UnitInterval} :
    u₀ ∈ nhdOmegaB V θ₀ ↔
      ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ <
        groundMin V ^ 2 / h1Fun V θ₀ := Iff.rfl

/-- `nhdOmegaB V θ₀` is open in `L²(0, 1)` (`main.tex` §5.3 Eq. `\label{L2H1}`). -/
theorem isOpen_nhdOmegaB (V : ℝ → ℝ) (θ₀ : ℝ) : IsOpen (nhdOmegaB V θ₀) := by
  rw [nhdOmegaB_def]
  exact isOpen_lt (continuous_hopfSubSteadyNorm V) continuous_const

/-- The stationary Burgers sink `s₀ = C(f̃₀)` belongs to `nhdOmegaB V θ₀` for every `θ₀ > 0`. -/
theorem steadyStateBurgers_mem_nhdOmegaB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    coleTransform (steadyStateN V) ∈ nhdOmegaB V θ₀ := by
  rw [mem_nhdOmegaB_iff, hopfTransform_coleTransform (steadyStateN_mem_unitMeanPosH1Set hV),
    sub_self, norm_zero]
  exact div_pos (pow_pos (groundMin_pos hV) 2) (h1Fun_pos hV hθ₀)

/-- Every `u₀ ∈ nhdOmegaB V θ₀` (`θ₀ > 0`) satisfies `tauB V hV u₀ < θ₀`. -/
theorem tauB_lt_of_mem_nhdOmegaB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval} (hu₀ : u₀ ∈ nhdOmegaB V θ₀) :
    tauB V hV u₀ < θ₀ := by
  set d : ℝ := ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖
  rw [mem_nhdOmegaB_iff] at hu₀
  rw [tauB_def]
  split_ifs with hd0
  · exact hθ₀
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hh1_lt : h1Fun V θ₀ < groundMin V ^ 2 / d :=
      (lt_div_iff₀ hd_pos).mpr
        (by linarith [mul_comm d (h1Fun V θ₀), (lt_div_iff₀ (h1Fun_pos hV hθ₀)).mp hu₀])
    exact (h1Fun_lt_iff_h1Inv_lt hV hθ₀
      (div_pos (pow_pos (groundMin_pos hV) 2) hd_pos)).mp hh1_lt

/-- Pythagorean decomposition
`‖H(u₀) - f̃₀‖² = ‖H(u₀) - c₀(H(u₀)) e₀‖² + ‖(c₀(H(u₀)) - (∫₀¹ e₀)⁻¹) e₀‖²`
(`main.tex` §5.4 line 605, §6.6 line 837). -/
theorem norm_hopfTransform_sub_steadyStateN_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ ^ 2 =
      ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ ^ 2 +
      ‖(fourierCoeff V 0 (hopfTransform u₀) - (spatialMean (eigenfuncH1 V 0))⁻¹) •
        eigenfuncL2 V 0‖ ^ 2 := by
  let w : L2UnitInterval := TauCeti.W1p.value (hopfTransform u₀)
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  let s : ℝ := (spatialMean (eigenfuncH1 V 0))⁻¹
  have hw0 : ⟪w, eigenfuncL2 V 0⟫_ℝ = c₀ := by
    dsimp only [w, c₀]
    rw [fourierCoeff_apply, real_inner_comm]
  have horth : ⟪w - c₀ • eigenfuncL2 V 0, (c₀ - s) • eigenfuncL2 V 0⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_eigenfuncL2 hV 0, one_pow, mul_one, hw0]
    ring
  have hs_val : TauCeti.W1p.value (steadyStateN V) = s • eigenfuncL2 V 0 := by
    rw [steadyStateN_def, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
      eigenfuncL2_def]
  have hsplit : w - TauCeti.W1p.value (steadyStateN V) =
      (w - c₀ • eigenfuncL2 V 0) + (c₀ - s) • eigenfuncL2 V 0 := by
    rw [hs_val, sub_smul]
    abel
  change ‖w - TauCeti.W1p.value (steadyStateN V)‖ ^ 2 =
    ‖w - c₀ • eigenfuncL2 V 0‖ ^ 2 + ‖(c₀ - s) • eigenfuncL2 V 0‖ ^ 2
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

private lemma norm_hopfTransform_sub_zero_mode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ ≤
      ‖TauCeti.W1p.value (hopfTransform u₀) - TauCeti.W1p.value (steadyStateN V)‖ :=
  le_of_sq_le_sq
    (by linarith [norm_hopfTransform_sub_steadyStateN_sq hV u₀,
      sq_nonneg ‖(fourierCoeff V 0 (hopfTransform u₀) - (spatialMean (eigenfuncH1 V 0))⁻¹) •
        eigenfuncL2 V 0‖])
    (norm_nonneg _)

/-- Uniform small-remainder bound `|k̃_ℬ(t, x)| < 1` on `[0, 1]` for `t > tauB V hV u₀`
(`main.tex` Eq. `\label{KNass}`, §6.6 `\label{proof4ter}`). -/
theorem abs_burgersRemainderRatio_lt_one_of_tauB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {u₀ : L2UnitInterval} {t x : ℝ} (ht_tau : tauB V hV u₀ < t) (ht : 0 < t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |burgersRemainderRatio V hV u₀ t x| < 1 := by
  let w : L2UnitInterval := TauCeti.W1p.value (hopfTransform u₀)
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  let d : ℝ := ‖w - TauCeti.W1p.value (steadyStateN V)‖
  have hm0 : 0 < groundMin V := groundMin_pos hV
  have hc0_ge : groundMin V ≤ c₀ :=
    groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set hV
      (hopfTransform_mem_unitMeanPosH1Set u₀)
  have hc0 : 0 < c₀ := hm0.trans_le hc0_ge
  have he0 : 0 < eigenfunc V 0 x := eigenfunc_zero_pos hV hx
  have he0_ge : groundMin V ≤ eigenfunc V 0 x := groundMin_le_eigenfunc_zero V hx
  have hnum_lt : ‖w - c₀ • eigenfuncL2 V 0‖ * h1Fun V t < c₀ * eigenfunc V 0 x := by
    have hprod_lt : ‖w - c₀ • eigenfuncL2 V 0‖ * h1Fun V t < groundMin V ^ 2 := by
      by_cases hd0 : d = 0
      · have horth0 : ‖w - c₀ • eigenfuncL2 V 0‖ = 0 :=
          le_antisymm ((norm_hopfTransform_sub_zero_mode_le hV u₀).trans_eq hd0) (norm_nonneg _)
        rw [horth0, zero_mul]
        exact pow_pos hm0 2
      · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        have hinv_lt : h1Inv V (groundMin V ^ 2 / d) < t := by
          rwa [tauB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)] at ht_tau
        have hh1_lt : h1Fun V t < groundMin V ^ 2 / d :=
          (h1Fun_lt_iff_h1Inv_lt hV ht (div_pos (pow_pos hm0 2) hd_pos)).mpr hinv_lt
        calc ‖w - c₀ • eigenfuncL2 V 0‖ * h1Fun V t
            ≤ d * h1Fun V t :=
              mul_le_mul_of_nonneg_right (norm_hopfTransform_sub_zero_mode_le hV u₀)
                (h1Fun_pos hV ht).le
          _ < groundMin V ^ 2 := (lt_div_iff₀' hd_pos).mp hh1_lt
    calc ‖w - c₀ • eigenfuncL2 V 0‖ * h1Fun V t
        < groundMin V ^ 2 := hprod_lt
      _ = groundMin V * groundMin V := sq _
      _ ≤ c₀ * eigenfunc V 0 x := mul_le_mul hc0_ge he0_ge hm0.le hc0.le
  rw [burgersRemainderRatio_def, abs_div, abs_of_pos (mul_pos hc0 he0),
    div_lt_one (mul_pos hc0 he0)]
  exact (abs_exp_mul_linearHeatEval_sub_le hV ht (hopfTransform u₀) hx).trans_lt hnum_lt

/-- Signed small-remainder bound `burgersRemainderRatio V hV u₀ t x < 1` for `t > tauB V hV u₀`. -/
theorem burgersRemainderRatio_lt_one_of_tauB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {u₀ : L2UnitInterval} {t x : ℝ} (ht_tau : tauB V hV u₀ < t) (ht : 0 < t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    burgersRemainderRatio V hV u₀ t x < 1 :=
  (le_abs_self _).trans_lt (abs_burgersRemainderRatio_lt_one_of_tauB_lt hV ht_tau ht hx)

/-- Small-remainder bound `burgersRemainderRatio V hV u₀ t x < 1` on `nhdOmegaB V θ₀` for
`t > θ₀`. -/
theorem burgersRemainderRatio_lt_one_of_mem_nhdOmegaB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ t x : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval} (hu₀ : u₀ ∈ nhdOmegaB V θ₀)
    (ht : θ₀ < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    burgersRemainderRatio V hV u₀ t x < 1 :=
  burgersRemainderRatio_lt_one_of_tauB_lt hV
    ((tauB_lt_of_mem_nhdOmegaB hV hθ₀ hu₀).trans ht) (hθ₀.trans ht) hx

/-- Ordered Burgers Koopman decomposition (`main.tex` §5.3 Eq. `(30)` `\label{finalKF}`) for all
`t > tauB V hV u₀` (`t > 0`) and `x ∈ [0, 1]`. -/
theorem hasSum_ordered_burgersKoopman_of_tauB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht_tau : tauB V hV u₀ < t) (ht : 0 < t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+, let ν : KoopmanIndex := ⟨q₀, m, tail⟩
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_ordered_burgersKoopman_eq_classicalCole hV u₀ ht hx
    (abs_burgersRemainderRatio_lt_one_of_tauB_lt hV ht_tau ht hx)

/-- Ordered Burgers Koopman decomposition (`main.tex` §5.3 Eq. `(30)` `\label{finalKF}`,
`\label{L2H1}`) for all `t > θ₀` whenever `u₀ ∈ nhdOmegaB V θ₀` (`θ₀ > 0`). -/
theorem hasSum_ordered_burgersKoopman_of_mem_nhdOmegaB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ t x : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval} (hu₀ : u₀ ∈ nhdOmegaB V θ₀)
    (ht : θ₀ < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+, let ν : KoopmanIndex := ⟨q₀, m, tail⟩
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_ordered_burgersKoopman_of_tauB_lt hV u₀
    ((tauB_lt_of_mem_nhdOmegaB hV hθ₀ hu₀).trans ht) (hθ₀.trans ht) hx

/-- Unconditional (`KoopmanIndex`-indexed) Burgers Koopman expansion (`main.tex` §5.4, §6.7
Eq. `\label{finalKFB}`) for all `t > tauTildeB V hV u₀` (`t > 0`) and `x ∈ [0, 1]`. -/
theorem hasSum_burgersKoopman_eval_of_tauTildeB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht_tau : tauTildeB V hV u₀ < t) (ht : 0 < t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_burgersKoopman_of_tauTildeB_lt hV u₀ ht_tau ht hx

/-- Unconditional (`KoopmanIndex`-indexed) Burgers Koopman expansion (`main.tex` §5.4
Eq. `\label{finalKB}`) for all `t > θ₀` whenever `u₀ ∈ nhdOmegaTildeB V hV θ₀` (`θ₀ > 0`). -/
theorem hasSum_burgersKoopman_eval_of_mem_nhdOmegaTildeB {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {θ₀ t x : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval}
    (hu₀ : u₀ ∈ nhdOmegaTildeB V hV θ₀) (ht : θ₀ < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_burgersKoopman_of_mem_nhdOmegaTildeB hV hθ₀ hu₀ ht hx

/-- Joint non-vacuity witness on the nonconstant smooth potential $V(x) = 1 + x^2$: the stationary
Burgers sink $s_0 = C(\tilde{f}_0)$ belongs to both $\Omega_{\mathcal{B}}(1)$ and
$\tilde{\Omega}_{\mathcal{B}}(1)$, is fixed by $\Phi^2_{\mathcal{B}}$, satisfies
$\tilde{k}_{\mathcal{B}}(2, x) < 1$ on $[0, 1]$, and admits both the ordered and unconditional
Koopman expansions at $t = 2$. -/
theorem exists_nondegenerate_burgersKoopman_witness :
    let V : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    ∃ (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval),
      u₀ ∈ nhdOmegaB V 1 ∧ u₀ ∈ nhdOmegaTildeB V hV 1 ∧ burgersFlowMap V hV 2 u₀ = u₀ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, burgersRemainderRatio V hV u₀ 2 x < 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasSum
        (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+, let ν : KoopmanIndex := ⟨q₀, m, tail⟩
          Real.exp (-koopmanEigenval V ν * 2) * phiObservable V ν u₀ * burgersMode V ν x)
        (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) 2 y) x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasSum
        (fun ν : KoopmanIndex ↦
          Real.exp (-koopmanEigenval V ν * 2) * phiObservable V ν u₀ * burgersMode V ν x)
        (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) 2 y) x)) := by
  let V : ℝ → ℝ := fun x ↦ 1 + x ^ 2
  have hV : IsRegularPosPotential V := isRegularPosPotential_one_add_sq
  let u₀ : L2UnitInterval := coleTransform (steadyStateN V)
  have huB : u₀ ∈ nhdOmegaB V 1 := steadyStateBurgers_mem_nhdOmegaB hV zero_lt_one
  have huTilde : u₀ ∈ nhdOmegaTildeB V hV 1 := by
    have hst := steadyBurgers_mem_nhdOmegaTildeB hV zero_lt_one
    rwa [← steadyStateN_def] at hst
  have hfix : burgersFlowMap V hV 2 u₀ = u₀ := by
    rw [burgersFlowMap_eq_coleTransform_nonlinearHeatFlow hV (by norm_num) u₀,
      hopfTransform_coleTransform (steadyStateN_mem_unitMeanPosH1Set hV),
      nonlinearHeatFlow_steadyStateN hV (by norm_num)]
  exact ⟨hV, u₀, huB, huTilde, hfix,
    fun x hx ↦ burgersRemainderRatio_lt_one_of_mem_nhdOmegaB hV zero_lt_one huB one_lt_two hx,
    fun x hx ↦ hasSum_ordered_burgersKoopman_of_mem_nhdOmegaB hV zero_lt_one huB one_lt_two hx,
    fun x hx ↦ hasSum_burgersKoopman_eval_of_mem_nhdOmegaTildeB hV zero_lt_one huTilde
      one_lt_two hx⟩

end BurgersKoopmanDecomposition

end Papers.arxiv_2110_11119
