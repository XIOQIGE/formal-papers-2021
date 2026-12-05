module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2107_05291.RegMatrixBounds

import Mathlib.Analysis.PSeries
import Papers.arxiv_2107_05291.SelfConcordance
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Stochastic Adaptedness, Conditional Disintegration, and Robbins–Siegmund Step

Measurability, independence disintegration, filtration adaptedness, `L¹` propagation, and the
one-step Robbins–Siegmund inequality for the regularized Stochastic Gauss-Newton (SGN) algorithm
in *A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`):

1. `condExp_comp_of_indep`: conditional expectation disintegration formula
   `μProb[F(X_{n+1}, Y_n) | m] =ᵐ ∫ x, F x (Y_n ω) ∂μ` from `Indep (comap X_{n+1}) m μProb`,
   without requiring `[StandardBorelSpace Ω]`.
2. `pairwise_indepFun_shift`: pairwise independence of `k ↦ Xseq (k + 1)` from adaptedness and
   conditional independence.
3. Measurability and filtration adaptedness (`adapted_sgnPair`, `adapted_sgnV`, `adapted_sgnS`,
   `stronglyAdapted_sgnV`) plus `integrable_sgnV`.
4. Continuous operator/eigenvalue bounds (`continuous_eigMax`, `eigMax_sgnS_inv_le_one`),
   objective Lipschitz and quadratic bounds (`abs_HEps_sub_le`, `HEps_sub_le_inner_grad_add`),
   and the Robbins–Siegmund quadruple `isAlmostSupermartingale_HEps_sgnV` plus summability
   `summable_sgn_quad_err`.

## Source correspondence

* Section 6.1 (lines 1197–1280) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Measurability, Independence Disintegration, and Adaptedness of SGN -/

section DisintegrationAndAdaptedness

/-- Conditional expectation of `ω ↦ F (Xrv ω) (Y ω)` given a sub-σ-algebra `m` when `Xrv` is
independent of `m` with law `μ` and `Y` is `m`-measurable. -/
theorem condExp_comp_of_indep {X Ω β E : Type*} [MeasurableSpace X] {m m0 : MeasurableSpace Ω}
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ m0) {Xrv : Ω → X} (hX_meas : Measurable Xrv)
    (hX_law : Measure.map Xrv μProb = μ)
    (hX_indep : Indep (MeasurableSpace.comap Xrv inferInstance) m μProb)
    {Y : Ω → β} (hY_meas : Measurable[m] Y) {F : X → β → E}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F (Xrv ω) (Y ω)) μProb) :
    μProb[fun ω ↦ F (Xrv ω) (Y ω) | m] =ᵐ[μProb] fun ω ↦ ∫ x, F x (Y ω) ∂μ := by
  have hF_sm : StronglyMeasurable (Function.uncurry F) := hF_meas.stronglyMeasurable
  have hG_sm : StronglyMeasurable (fun y : β ↦ ∫ x, F x y ∂μ) := hF_sm.integral_prod_left
  have hGm_sm : StronglyMeasurable[m] (fun ω ↦ ∫ x, F x (Y ω) ∂μ) :=
    hG_sm.comp_measurable hY_meas
  have hY_amb : Measurable Y := hY_meas.mono hm le_rfl
  have hindep_fun : IndepFun Xrv Y μProb := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [Indep_iff] at hX_indep
    exact hX_indep (Xrv ⁻¹' s) (Y ⁻¹' t) ⟨s, hs, rfl⟩ (hY_meas ht)
  have hmap_XY : Measure.map (fun ω ↦ (Xrv ω, Y ω)) μProb =
      μ.prod (Measure.map Y μProb) := by
    rw [← hX_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      hY_amb.aemeasurable).mp hindep_fun
  have hprod_int : Integrable (Function.uncurry F) (μ.prod (Measure.map Y μProb)) := by
    rw [← hmap_XY]
    exact (integrable_map_measure hF_sm.aestronglyMeasurable
      (hX_meas.prodMk hY_amb).aemeasurable).mpr hF_int
  have hG_int_map : Integrable (fun y : β ↦ ∫ x, F x y ∂μ) (Measure.map Y μProb) :=
    hprod_int.swap.integral_prod_left
  have hG_int : Integrable (fun ω ↦ ∫ x, F x (Y ω) ∂μ) μProb :=
    (integrable_map_measure hG_sm.aestronglyMeasurable hY_amb.aemeasurable).mp hG_int_map
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hF_int
    (fun _ _ _ ↦ hG_int.integrableOn) (fun s hs _ ↦ ?_)
    hGm_sm.aestronglyMeasurable).symm
  classical
  let Z : Ω → β × ℝ := fun ω ↦ (Y ω, if ω ∈ s then 1 else 0)
  have hZ_m : Measurable[m] Z :=
    hY_meas.prodMk (Measurable.ite hs measurable_const measurable_const)
  have hZ_amb : Measurable Z := hZ_m.mono hm le_rfl
  have hindep_XZ : IndepFun Xrv Z μProb := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro u v hu hv
    rw [Indep_iff] at hX_indep
    exact hX_indep (Xrv ⁻¹' u) (Z ⁻¹' v) ⟨u, hu, rfl⟩ (hZ_m hv)
  have hmap_XZ : Measure.map (fun ω ↦ (Xrv ω, Z ω)) μProb =
      μ.prod (Measure.map Z μProb) := by
    rw [← hX_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      hZ_amb.aemeasurable).mp hindep_XZ
  let φ : X × (β × ℝ) → E := fun p ↦ p.2.2 • F p.1 p.2.1
  have hφ_sm : StronglyMeasurable φ :=
    (measurable_snd.comp measurable_snd).stronglyMeasurable.smul
      (hF_sm.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hφ_comp_eq : (fun ω ↦ φ (Xrv ω, Z ω)) = s.indicator (fun ω ↦ F (Xrv ω) (Y ω)) := by
    ext ω
    dsimp only [φ, Z]
    by_cases hω : ω ∈ s <;> simp [hω]
  have hφ_comp_int : Integrable (fun ω ↦ φ (Xrv ω, Z ω)) μProb := by
    rw [hφ_comp_eq]
    exact hF_int.indicator (hm s hs)
  have hφ_int : Integrable φ (μ.prod (Measure.map Z μProb)) := by
    rw [← hmap_XZ]
    exact (integrable_map_measure hφ_sm.aestronglyMeasurable
      (hX_meas.prodMk hZ_amb).aemeasurable).mpr hφ_comp_int
  have hGφ_eq : (fun ω ↦ (Z ω).2 • ∫ x, F x (Z ω).1 ∂μ) =
      s.indicator (fun ω ↦ ∫ x, F x (Y ω) ∂μ) := by
    ext ω
    dsimp only [Z]
    by_cases hω : ω ∈ s <;> simp [hω]
  have hGφ_sm : StronglyMeasurable (fun yz : β × ℝ ↦ yz.2 • ∫ x, F x yz.1 ∂μ) :=
    measurable_snd.stronglyMeasurable.smul (hG_sm.comp_measurable measurable_fst)
  rw [← integral_indicator (hm s hs), ← integral_indicator (hm s hs), ← hGφ_eq, ← hφ_comp_eq]
  have hm1 := integral_map (μ := μProb) hZ_amb.aemeasurable hGφ_sm.aestronglyMeasurable
  have hm2 := integral_map (μ := μProb) (hX_meas.prodMk hZ_amb).aemeasurable
    hφ_sm.aestronglyMeasurable
  change ∫ ω, (fun yz : β × ℝ ↦ yz.2 • ∫ x, F x yz.1 ∂μ) (Z ω) ∂μProb =
    ∫ ω, φ (Xrv ω, Z ω) ∂μProb
  rw [← hm1, ← hm2, hmap_XZ, integral_prod_symm _ hφ_int]
  refine integral_congr_ae (ae_of_all _ fun yz ↦ ?_)
  dsimp only [φ]
  rw [integral_smul]

lemma pairwise_indepFun_shift {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {μProb : Measure Ω} {ℱ : Filtration ℕ m0} {Xseq : ℕ → Ω → X}
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb) :
    Pairwise (fun i j ↦ Xseq (i + 1) ⟂ᵢ[μProb] Xseq (j + 1)) := by
  have hlt : ∀ {i j : ℕ}, i < j → Xseq (i + 1) ⟂ᵢ[μProb] Xseq (j + 1) := by
    intro i j hij
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hind := (Indep_iff _ _ _).mp (hX_indep j).symm
    have hsi : MeasurableSet[ℱ j] (Xseq (i + 1) ⁻¹' s) :=
      ℱ.mono (Nat.succ_le_of_lt hij) _ (hX_meas i hs)
    have htj : MeasurableSet[MeasurableSpace.comap (Xseq (j + 1)) inferInstance]
        (Xseq (j + 1) ⁻¹' t) := ⟨t, ht, rfl⟩
    exact hind (Xseq (i + 1) ⁻¹' s) (Xseq (j + 1) ⁻¹' t) hsi htj
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

lemma measurable_gibbsWeight_comp {X Ω : Type*} [MeasurableSpace X]
    {m : MeasurableSpace Ω} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) {ξ : Ω → X} (hξ : Measurable[m] ξ)
    {v : Ω → EuclideanSpace ℝ (Fin J)} (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ gibbsWeight c ε ν (ξ ω) (v ω)) := by
  have hcoord : ∀ j : Fin J, Measurable[m] fun ω ↦ (gibbsWeight c ε ν (ξ ω) (v ω)).ofLp j :=
    fun j ↦ by
      have harg : ∀ k : Fin J, Measurable[m] fun ω ↦ ((v ω).ofLp k - c (ξ ω) k) / ε := fun k ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) k).measurable.comp hv).sub
          ((hc_meas k).comp hξ)).div_const ε
      have hterm : ∀ k : Fin J, Measurable[m] fun ω ↦
          ν k * Real.exp (((v ω).ofLp k - c (ξ ω) k) / ε) := fun k ↦
        measurable_const.mul (harg k).exp
      have hdiv : Measurable[m] fun ω ↦
          ν j * Real.exp (((v ω).ofLp j - c (ξ ω) j) / ε) /
            ∑ k : Fin J, ν k * Real.exp (((v ω).ofLp k - c (ξ ω) k) / ε) :=
        (hterm j).div (Finset.measurable_sum Finset.univ fun k _ ↦ hterm k)
      simpa only [gibbsWeight_apply] using hdiv
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcoord)

lemma measurable_gradhEps_comp {X Ω : Type*} [MeasurableSpace X] {m : MeasurableSpace Ω}
    {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) {ξ : Ω → X} (hξ : Measurable[m] ξ)
    {v : Ω → EuclideanSpace ℝ (Fin J)} (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ gradhEps c ε ν (ξ ω) (v ω)) := by
  have hg := measurable_gibbsWeight_comp c ε ν hc_meas hξ hv
  have hcoord : ∀ j : Fin J, Measurable[m] fun ω ↦ (gradhEps c ε ν (ξ ω) (v ω)).ofLp j :=
    fun j ↦ by
      have hj := ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hg).sub
        (measurable_const (a := ν j))
      simpa only [Pi.sub_def, Function.comp_def, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply]
        using hj
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcoord)

lemma measurable_hEps_comp {X Ω : Type*} [MeasurableSpace X] {m : MeasurableSpace Ω}
    {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) {ξ : Ω → X} (hξ : Measurable[m] ξ)
    {v : Ω → EuclideanSpace ℝ (Fin J)} (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ hEps c ε ν (ξ ω) (v ω)) := by
  have harg : ∀ k : Fin J, Measurable[m] fun ω ↦ ((v ω).ofLp k - c (ξ ω) k) / ε := fun k ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) k).measurable.comp hv).sub
      ((hc_meas k).comp hξ)).div_const ε
  have hterm : ∀ k : Fin J, Measurable[m] fun ω ↦
      ν k * Real.exp (((v ω).ofLp k - c (ξ ω) k) / ε) := fun k ↦
    measurable_const.mul (harg k).exp
  have hsum : Measurable[m] fun ω ↦
      ∑ j : Fin J, ν j * Real.exp (((v ω).ofLp j - c (ξ ω) j) / ε) :=
    Finset.measurable_sum _ fun j _ ↦ hterm j
  have hlin : Measurable[m] fun ω ↦ ∑ j : Fin J, (v ω).ofLp j * ν j :=
    Finset.measurable_sum _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv).mul measurable_const
  simpa only [Pi.sub_def, Pi.add_def, Pi.mul_def, hEps_def] using
    (measurable_const.add (measurable_const.mul hsum.log)).sub hlin

lemma measurable_gibbsWeight {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (ν : Fin J → ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) :
    Measurable (Function.uncurry fun x (v : EuclideanSpace ℝ (Fin J)) ↦
      gibbsWeight c ε ν x v) :=
  measurable_gibbsWeight_comp c ε ν hc_meas measurable_fst measurable_snd

lemma measurable_gradhEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (ν : Fin J → ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) :
    Measurable (Function.uncurry fun x (v : EuclideanSpace ℝ (Fin J)) ↦
      gradhEps c ε ν x v) :=
  measurable_gradhEps_comp c ε ν hc_meas measurable_fst measurable_snd

lemma measurable_hEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (ν : Fin J → ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) :
    Measurable (Function.uncurry fun x (v : EuclideanSpace ℝ (Fin J)) ↦ hEps c ε ν x v) :=
  measurable_hEps_comp c ε ν hc_meas measurable_fst measurable_snd

lemma measurable_inner_comp {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin J)} (hu : Measurable[m] u) (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ ⟪u ω, v ω⟫_ℝ) := by
  have hsum : Measurable[m] (fun ω ↦ ∑ j : Fin J, (v ω).ofLp j * (u ω).ofLp j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hu)
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hsum

private lemma measurable_mat_add {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A B : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B) :
    Measurable[m] (fun ω ↦ A ω + B ω) :=
  Measurable.of_eval_matrix _ fun i j ↦
    (hA.eval_matrix (i := i) (j := j)).add (hB.eval_matrix (i := i) (j := j))

private lemma measurable_mat_toEuclideanLin_pair {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} {v : Ω → EuclideanSpace ℝ (Fin J)}
    (hA : Measurable[m] A) (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hcomp : ∀ i : Fin J, Measurable[m] (fun ω ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hA.eval_matrix (i := i) (j := j)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv)
  have heq : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) := by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcomp)

theorem adapted_sgnPair {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) :
    Adapted ℱ (sgnPair c ε ν Xseq V₀ α γ β) := by
  have hproj_cont : Continuous ((projJ J).toEuclideanLin :
      EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)) :=
    (projJ J).toEuclideanLin.toContinuousLinearMap.continuous
  have hinvm_meas : Measurable (fun M : Matrix (Fin J) (Fin J) ℝ ↦ M⁻¹) :=
    TauCeti.measurable_matrix_inv
  have hvec_meas : ∀ {v : Ω → EuclideanSpace ℝ (Fin J)} {m : MeasurableSpace Ω},
      Measurable[m] v → Measurable[m] (fun ω ↦ Matrix.vecMulVec (v ω).ofLp (v ω).ofLp) :=
    fun {v m} hv ↦ Measurable.of_eval_matrix _ fun i j ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) i).measurable.comp hv).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv)
  intro n
  induction n with
  | zero => exact hV0_meas.measurable.prodMk measurable_const
  | succ k ih =>
    have hpair_meas : Measurable[ℱ (k + 1)] (sgnPair c ε ν Xseq V₀ α γ β k) :=
      ih.mono (ℱ.mono k.le_succ) le_rfl
    have hV_k : Measurable[ℱ (k + 1)] (fun ω ↦ (sgnPair c ε ν Xseq V₀ α γ β k ω).1) :=
      measurable_fst.comp hpair_meas
    have hS_k : Measurable[ℱ (k + 1)] (fun ω ↦ (sgnPair c ε ν Xseq V₀ α γ β k ω).2) :=
      measurable_snd.comp hpair_meas
    have hg_k : Measurable[ℱ (k + 1)] (fun ω ↦
        gradhEps c ε ν (Xseq (k + 1) ω) (sgnPair c ε ν Xseq V₀ α γ β k ω).1) :=
      measurable_gradhEps_comp c ε ν hc_meas (hX_meas k) hV_k
    have hSinv_k : Measurable[ℱ (k + 1)] (fun ω ↦ (sgnPair c ε ν Xseq V₀ α γ β k ω).2⁻¹) :=
      hinvm_meas.comp hS_k
    have hstep_k : Measurable[ℱ (k + 1)] (fun ω ↦
        (sgnPair c ε ν Xseq V₀ α γ β k ω).2⁻¹.toEuclideanLin
          (gradhEps c ε ν (Xseq (k + 1) ω) (sgnPair c ε ν Xseq V₀ α γ β k ω).1)) :=
      measurable_mat_toEuclideanLin_pair hSinv_k hg_k
    have hV_succ : Measurable[ℱ (k + 1)] (fun ω ↦ (sgnPair c ε ν Xseq V₀ α γ β (k + 1) ω).1) :=
      hproj_cont.measurable.comp (hV_k.sub (hstep_k.const_smul ((k : ℝ) ^ α)))
    have hS_succ : Measurable[ℱ (k + 1)] (fun ω ↦ (sgnPair c ε ν Xseq V₀ α γ β (k + 1) ω).2) :=
      measurable_mat_add (measurable_mat_add hS_k (hvec_meas hg_k)) measurable_const
    exact hV_succ.prodMk hS_succ

theorem adapted_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) :
    Adapted ℱ (sgnV c ε ν Xseq V₀ α γ β) := fun n ↦
  measurable_fst.comp (adapted_sgnPair c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n)

theorem adapted_sgnS {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) :
    Adapted ℱ (sgnS c ε ν Xseq V₀ α γ β) := fun n ↦
  measurable_snd.comp (adapted_sgnPair c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n)

theorem stronglyAdapted_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) :
    StronglyAdapted ℱ (sgnV c ε ν Xseq V₀ α γ β) := fun n ↦
  (adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).stronglyMeasurable

end DisintegrationAndAdaptedness

/-! ### 2. Norm, Continuity, and One-Step Robbins–Siegmund Bounds -/

section RobbinsSiegmundStep

private lemma inner_toEuclideanLin_left_eq_transpose {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (u v : EuclideanSpace ℝ (Fin J)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_inner_nonneg {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin J)) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.re_dotProduct_nonneg v.ofLp

lemma eigMax_nonneg_of_posSemidef {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) : 0 ≤ eigMax A := by
  obtain ⟨v, _, hveq⟩ := exists_unit_eq_eigMax hJ A
  rw [← hveq]
  exact posSemidef_inner_nonneg hA v

section L2NormHelpers

lemma norm_projJ_toEuclideanLin_le (J : ℕ) (w : EuclideanSpace ℝ (Fin J)) :
    ‖(projJ J).toEuclideanLin w‖ ≤ ‖w‖ := by
  by_cases hJ : 0 < J
  · have hsq : ‖(projJ J).toEuclideanLin w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [projJ_mulVec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sq_vJ hJ, mul_one, inner_smul_right, real_inner_comm w (vJ J)]
      nlinarith [sq_nonneg ⟪vJ J, w⟫_ℝ]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hJ0 : J = 0 := by omega
    subst hJ0
    simp [Subsingleton.elim w 0]

lemma norm_mulVec_le_eigMax_mul {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (w : EuclideanSpace ℝ (Fin J)) :
    ‖A.toEuclideanLin w‖ ≤ eigMax A * ‖w‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖A‖ ≤ eigMax A := by
    refine l2_opNorm_le_of_isHermitian_inner_le hA.isHermitian
      (eigMax_nonneg_of_posSemidef hJ hA) fun u ↦ ?_
    rw [abs_of_nonneg (posSemidef_inner_nonneg hA u)]
    exact rayleigh_le_eigMax A u
  open scoped Matrix.Norms.L2Operator in
  calc ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.l2_opNorm_toEuclideanCLM] using
          A.l2_opNorm_mulVec w
    _ ≤ eigMax A * ‖w‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg w)

lemma continuous_eigMax {J : ℕ} : Continuous (eigMax (J := J)) := by
  by_cases hJ : 0 < J
  · have hl1 : ∀ (A B : Matrix (Fin J) (Fin J) ℝ) (v : EuclideanSpace ℝ (Fin J)), ‖v‖ = 1 →
        |⟪v, (A - B).toEuclideanLin v⟫_ℝ| ≤ ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := by
      intro A B v hv1
      have hcoord : ∀ i : Fin J, |v.ofLp i| ≤ 1 := fun i ↦ by
        simpa [Real.norm_eq_abs, hv1] using PiLp.norm_apply_le v i
      have hexp : ⟪v, (A - B).toEuclideanLin v⟫_ℝ =
          ∑ i : Fin J, v.ofLp i * ∑ j : Fin J, (A i j - B i j) * v.ofLp j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, mul_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc |⟪v, (A - B).toEuclideanLin v⟫_ℝ|
          = |∑ i : Fin J, v.ofLp i * ∑ j : Fin J, (A i j - B i j) * v.ofLp j| := by rw [hexp]
        _ ≤ ∑ i : Fin J, |v.ofLp i * ∑ j : Fin J, (A i j - B i j) * v.ofLp j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            calc |v.ofLp i| * |∑ j : Fin J, (A i j - B i j) * v.ofLp j|
                ≤ 1 * |∑ j : Fin J, (A i j - B i j) * v.ofLp j| :=
                  mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
              _ = |∑ j : Fin J, (A i j - B i j) * v.ofLp j| := one_mul _
              _ ≤ ∑ j : Fin J, |(A i j - B i j) * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin J, |A i j - B i j| := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hcoord j)
    have hdiff : ∀ A B : Matrix (Fin J) (Fin J) ℝ,
        |eigMax A - eigMax B| ≤ ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := fun A B ↦ by
      have h1 : eigMax A - eigMax B ≤ ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := by
        obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ A
        have hB := rayleigh_le_eigMax B v
        rw [hv1, one_pow, mul_one] at hB
        have hsub : ⟪v, A.toEuclideanLin v⟫_ℝ - ⟪v, B.toEuclideanLin v⟫_ℝ =
            ⟪v, (A - B).toEuclideanLin v⟫_ℝ := by
          rw [map_sub, LinearMap.sub_apply, inner_sub_right]
        linarith [(abs_le.mp (hl1 A B v hv1)).2]
      have h2 : eigMax B - eigMax A ≤ ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := by
        obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ B
        have hA := rayleigh_le_eigMax A v
        rw [hv1, one_pow, mul_one] at hA
        have hsub : ⟪v, B.toEuclideanLin v⟫_ℝ - ⟪v, A.toEuclideanLin v⟫_ℝ =
            -⟪v, (A - B).toEuclideanLin v⟫_ℝ := by
          rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring
        linarith [(abs_le.mp (hl1 A B v hv1)).1]
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    refine continuous_iff_continuousAt.mpr fun A ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    have hsum_cont : Continuous fun B : Matrix (Fin J) (Fin J) ℝ ↦
        ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j| := by
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact (continuous_const.sub (Continuous.matrix_elem continuous_id i j)).abs
    have hlim : Tendsto (fun B : Matrix (Fin J) (Fin J) ℝ ↦
        ∑ i : Fin J, ∑ j : Fin J, |A i j - B i j|) (𝓝 A) (𝓝 0) := by
      simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
        (hsum_cont.continuousAt (x := A)).tendsto
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with B hB
    rw [Real.dist_eq]
    exact (hdiff B A).trans_lt (by simpa only [abs_sub_comm] using hB)
  · have hJ0 : J = 0 := by omega
    subst hJ0
    have hconst : eigMax (J := 0) = fun _ ↦ 0 := by
      ext A
      rw [eigMax_def, show {v : EuclideanSpace ℝ (Fin 0) | v ≠ 0} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hv (Subsingleton.elim v 0),
        Set.image_empty, Real.sSup_empty]
    rw [hconst]
    exact continuous_const

end L2NormHelpers

lemma sgnS_ge_one {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    (1 : Matrix (Fin J) (Fin J) ℝ) ≤ sgnS c ε ν Xseq V₀ α γ β n ω := by
  rw [sgnS_eq_one_add_sum, Matrix.le_iff]
  have heq : 1 + (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp) +
      sgnRegMatrix J ν γ β n - 1 =
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec
        (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp) +
        sgnRegMatrix J ν γ β n := by abel
  rw [heq]
  have hsum_psd : (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq i ω) (sgnV c ε ν Xseq V₀ α γ β (i - 1) ω)).ofLp).PosSemidef := by
    clear heq
    induction n with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ m hm =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      exact hm.add (Matrix.posSemidef_vecMulVec_self_star _)
  exact hsum_psd.add (sgnRegMatrix_posSemidef J hγ β n)

lemma eigMax_sgnS_inv_le_one {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) (ω : Ω) :
    eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤ 1 := by
  have hSk_pd := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω
  have hSk_ge1 := sgnS_ge_one c ε ν Xseq V₀ α hγ β n ω
  have hmin1 : 1 ≤ eigMin (sgnS c ε ν Xseq V₀ α γ β n ω) := le_eigMin_of_forall hJ _ fun u ↦ by
    have h1 := posSemidef_inner_nonneg (Matrix.le_iff.mp hSk_ge1) u
    rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h1
    have hu1 : ⟪u, (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 := by
      simp
    linarith
  rw [eigMin_pos_inv_eigMax hJ hSk_pd]
  exact inv_le_one_of_one_le₀ hmin1

lemma integrable_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) {μProb : Measure Ω} [IsFiniteMeasure μProb]
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb) (n : ℕ) :
    Integrable (sgnV c ε ν Xseq V₀ α γ β n) μProb := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hadp := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  induction n with
  | zero => exact hV0_int
  | succ k ih =>
    have hbound : ∀ ω, ‖sgnV c ε ν Xseq V₀ α γ β (k + 1) ω‖ ≤
        ‖sgnV c ε ν Xseq V₀ α γ β k ω‖ + 2 * (k : ℝ) ^ α := fun ω ↦ by
      rw [sgnV_succ, precondNext_def]
      set Vk := sgnV c ε ν Xseq V₀ α γ β k ω
      set Sk := sgnS c ε ν Xseq V₀ α γ β k ω
      set gk := gradhEps c ε ν (Xseq (k + 1) ω) Vk
      have hSk_pd : Sk.PosDef := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β k ω
      have heig_inv_le1 : eigMax Sk⁻¹ ≤ 1 :=
        eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β k ω
      have hSinv_norm : ‖Sk⁻¹.toEuclideanLin gk‖ ≤ 2 := by
        calc ‖Sk⁻¹.toEuclideanLin gk‖ ≤ eigMax Sk⁻¹ * ‖gk‖ :=
              norm_mulVec_le_eigMax_mul hJ hSk_pd.inv.posSemidef gk
          _ ≤ 1 * 2 := mul_le_mul heig_inv_le1 (norm_gradhEps_le c ε hν hν_sum _ _)
              (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      calc ‖(projJ J).toEuclideanLin (Vk - ((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk)‖
          ≤ ‖Vk - ((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk‖ := norm_projJ_toEuclideanLin_le J _
        _ ≤ ‖Vk‖ + ‖((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk‖ := norm_sub_le _ _
        _ = ‖Vk‖ + (k : ℝ) ^ α * ‖Sk⁻¹.toEuclideanLin gk‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) α)]
        _ ≤ ‖Vk‖ + (k : ℝ) ^ α * 2 := by gcongr
        _ = ‖Vk‖ + 2 * (k : ℝ) ^ α := by ring
    refine Integrable.mono' (ih.norm.add (integrable_const (2 * (k : ℝ) ^ α)))
      ((hadp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (ae_of_all _ hbound)

private lemma lineDeriv_HEps_asc {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (v₀ w : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w)) ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t ∧
    HasDerivAt (fun s ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ)
      ⟪w, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ t := by
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hγ : HasDerivAt (fun s : ℝ ↦ v₀ + s • w) w t :=
    (((hasDerivAt_id t).smul_const w).const_add v₀).congr_deriv (by simp)
  have hg_comp : HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w))
      ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t := by
    refine ((hasGradientAt_HEps c hε μ hν hν_sum hc_int
      (v₀ + t • w)).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨hg_comp, ?_⟩
  have hgrad_d := (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas (v₀ + t • w)).comp_hasDerivAt t hγ
  have heq : (fun s : ℝ ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ) =
      (innerSL ℝ w) ∘ gradHEps c ε μ ν ∘ fun s : ℝ ↦ v₀ + s • w :=
    funext fun _ ↦ real_inner_comm _ _
  rw [heq]
  exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hgrad_d

lemma abs_HEps_sub_le {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (u v : EuclideanSpace ℝ (Fin J)) :
    |HEps c ε μ ν v - HEps c ε μ ν u| ≤ 2 * ‖v - u‖ := by
  let w : EuclideanSpace ℝ (Fin J) := v - u
  let φ : ℝ → ℝ := fun t ↦ HEps c ε μ ν (u + t • w)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪gradHEps c ε μ ν (u + t • w), w⟫_ℝ t := fun t ↦
    (lineDeriv_HEps_asc c hε μ hν hν_sum hc_int u w t).1
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ 2 * ‖w‖ := fun t _ ↦ by
    rw [(hderiv t).deriv, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradHEps_le c ε μ hν hν_sum _) (norm_nonneg w))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [φ, one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one,
    w, add_sub_cancel] using hmvt

lemma HEps_sub_le_inner_grad_add {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (u v : EuclideanSpace ℝ (Fin J)) :
    HEps c ε μ ν v - HEps c ε μ ν u ≤
      ⟪gradHEps c ε μ ν u, v - u⟫_ℝ + (2 * ε)⁻¹ * ‖v - u‖ ^ 2 := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let w : EuclideanSpace ℝ (Fin J) := v - u
  let C : ℝ := ε⁻¹ * ‖w‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ ⟪gradHEps c ε μ ν (u + t • w), w⟫_ℝ - C * t
  let h : ℝ → ℝ := fun t ↦
    HEps c ε μ ν (u + t • w) - ⟪gradHEps c ε μ ν u, w⟫_ℝ * t - (C / 2) * t ^ 2
  have hline := fun t ↦ lineDeriv_HEps_asc c hε μ hν hν_sum hc_int u w t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (⟪w, (hessHEps c ε μ ν (u + t • w)).toEuclideanLin w⟫_ℝ - C) t := fun t ↦
    (hline t).2.sub (by simpa using (hasDerivAt_id t).const_mul C)
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hg_deriv t).deriv]
    have hray := rayleigh_le_eigMax (hessHEps c ε μ ν (u + t • w)) w
    have heig := eigMax_hessHEps_le hJ c hε.le μ hν hc_meas (u + t • w)
    nlinarith [sq_nonneg ‖w‖]
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t - ⟪gradHEps c ε μ ν u, w⟫_ℝ) t := fun t ↦ by
    have hc1 : HasDerivAt (fun s : ℝ ↦ ⟪gradHEps c ε μ ν u, w⟫_ℝ * s)
        ⟪gradHEps c ε μ ν u, w⟫_ℝ t := by
      simpa using (hasDerivAt_id t).const_mul ⟪gradHEps c ε μ ν u, w⟫_ℝ
    have hc2 : HasDerivAt (fun s : ℝ ↦ (C / 2) * s ^ 2) (C * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (C / 2)).congr_deriv (by ring)
    exact (((hline t).1.sub hc1).sub hc2).congr_deriv (by dsimp only [g]; ring)
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hh_deriv t).deriv]
    have hg0 : g 0 = ⟪gradHEps c ε μ ν u, w⟫_ℝ := by simp [g]
    exact sub_nonpos.mpr ((hg_anti (Set.left_mem_Icc.mpr zero_le_one) (interior_subset ht)
      (interior_subset ht).1).trans_eq hg0)
  have h10 := hh_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0val : h 0 = HEps c ε μ ν u := by simp [h]
  have h1val : h 1 = HEps c ε μ ν v - ⟪gradHEps c ε μ ν u, w⟫_ℝ - (2 * ε)⁻¹ * ‖w‖ ^ 2 := by
    simp only [h, one_smul, add_sub_cancel, one_pow, mul_one, C, w]; ring
  linarith

lemma gradHEps_mem_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    gradHEps c ε μ ν v ∈ vJOrth J := by
  rw [mem_vJOrth_iff_inner]
  have hgi : ⟪vJ J, gradHEps c ε μ ν v⟫_ℝ =
      ∫ x, ⟪vJ J, gradhEps c ε ν x v⟫_ℝ ∂μ := by
    rw [gradHEps_def]
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ (vJ J)).integral_comp_comm
        (integrable_gradhEps c ε μ hν hν_sum hc_meas v)).symm
  have h0x : ∀ x, ⟪vJ J, gradhEps c ε ν x v⟫_ℝ = 0 := fun x ↦
    (mem_vJOrth_iff_inner _).mp (gradhEps_mem_vJOrth c ε hJ hν hν_sum x v)
  simp [hgi, h0x]

theorem sgnV_condExp_HEps_sub_le {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) (vStar : EuclideanSpace ℝ (Fin J)) (n : ℕ) :
    μProb[fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω) - HEps c ε μ ν vStar |
        ℱ n] ≤ᵐ[μProb]
      fun ω ↦ (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar) -
        (n : ℝ) ^ α * ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
          (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
            (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ +
        (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hadpS := adapted_sgnS c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hcont_H : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  let Vn : Ω → EuclideanSpace ℝ (Fin J) := sgnV c ε ν Xseq V₀ α γ β n
  let Vnp1 : Ω → EuclideanSpace ℝ (Fin J) := sgnV c ε ν Xseq V₀ α γ β (n + 1)
  let Sn : Ω → Matrix (Fin J) (Fin J) ℝ := sgnS c ε ν Xseq V₀ α γ β n
  let Mn : Ω → Matrix (Fin J) (Fin J) ℝ := fun ω ↦ projJ J * (Sn ω)⁻¹ * projJ J
  let un : Ω → EuclideanSpace ℝ (Fin J) :=
    fun ω ↦ (Mn ω).toEuclideanLin (gradHEps c ε μ ν (Vn ω))
  let F : X → EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J) → ℝ :=
    fun x p ↦ ⟪p.2, gradhEps c ε ν x p.1⟫_ℝ
  have hHE_int : ∀ k : ℕ, Integrable
      (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar) μProb := by
    intro k
    have hk_int := integrable_sgnV c ε hν hν_sum Xseq V₀ α hγ β hc_meas hX_meas hV0_meas hV0_int k
    have hsm : AEStronglyMeasurable
        (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar) μProb :=
      (((hcont_H.comp_stronglyMeasurable (hadpV k)).mono (ℱ.le k)).sub
        stronglyMeasurable_const).aestronglyMeasurable
    refine Integrable.mono' ((hk_int.sub (integrable_const vStar)).norm.const_mul 2) hsm
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_HEps_sub_le c hε μ hν hν_sum hc_int vStar _
  have hun_meas : Measurable[ℱ n] un := by
    have hSn_m : Measurable[ℱ n] Sn := hadpS n
    have hMn_m : Measurable[ℱ n] Mn :=
      (measurable_const.mul (TauCeti.measurable_matrix_inv.comp hSn_m)).mul measurable_const
    have hgV_m : Measurable[ℱ n] (fun ω ↦ gradHEps c ε μ ν (Vn ω)) :=
      hcont_g.measurable.comp (hadpV n).measurable
    exact measurable_mat_toEuclideanLin_pair hMn_m hgV_m
  have hPg_eq : ∀ ω, (projJ J).toEuclideanLin (gradHEps c ε μ ν (Vn ω)) =
      gradHEps c ε μ ν (Vn ω) := fun ω ↦
    (projJ_mulVec_eq_self_iff hJ _).mpr (gradHEps_mem_vJOrth hJ c ε μ hν hν_sum hc_aem (Vn ω))
  have hun_eq : ∀ ω, un ω =
      (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω))) := fun ω ↦ by
    dsimp only [un, Mn]
    calc (projJ J * (Sn ω)⁻¹ * projJ J).toEuclideanLin (gradHEps c ε μ ν (Vn ω))
        = (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin
            ((projJ J).toEuclideanLin (gradHEps c ε μ ν (Vn ω)))) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω))) := by
          rw [hPg_eq ω]
  have hun_bdd : ∀ ω, ‖un ω‖ ≤ 2 := fun ω ↦ by
    rw [hun_eq ω]
    have hSn_pd := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω
    have hmax1 := eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β n ω
    calc ‖(projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω)))‖
        ≤ ‖(Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω))‖ := norm_projJ_toEuclideanLin_le J _
      _ ≤ eigMax (Sn ω)⁻¹ * ‖gradHEps c ε μ ν (Vn ω)‖ :=
          norm_mulVec_le_eigMax_mul hJ hSn_pd.inv.posSemidef _
      _ ≤ 1 * 2 := mul_le_mul hmax1 (norm_gradHEps_le c ε μ hν hν_sum _)
          (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hF_meas : Measurable (Function.uncurry F) := by
    have hg_comp : Measurable fun p : X × (EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J)) ↦
        gradhEps c ε ν p.1 p.2.1 :=
      measurable_gradhEps_comp c ε ν hc_meas measurable_fst (measurable_fst.comp measurable_snd)
    have hu_comp : Measurable fun p : X × (EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J)) ↦
        p.2.2 := measurable_snd.comp measurable_snd
    exact measurable_inner_comp hu_comp hg_comp
  have hF_int : Integrable (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un ω)) μProb := by
    have hg_m : Measurable (fun ω ↦ gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)) :=
      measurable_gradhEps_comp c ε ν hc_meas ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl)
        ((hadpV n).measurable.mono (ℱ.le n) le_rfl)
    have hsm : AEStronglyMeasurable (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un ω)) μProb :=
      (measurable_inner_comp (hun_meas.mono (ℱ.le n) le_rfl)
        hg_m).stronglyMeasurable.aestronglyMeasurable
    refine Integrable.of_bound hsm 4 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪un ω, gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)⟫_ℝ|
        ≤ ‖un ω‖ * ‖gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * 2 := mul_le_mul (hun_bdd ω) (norm_gradhEps_le c ε hν hν_sum _ _)
          (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hcond_F := condExp_comp_of_indep (ℱ.le n) ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl)
    (hX_law n) (hX_indep n) ((hadpV n).measurable.prodMk hun_meas) hF_meas hF_int
  have hstep_pt : ∀ ω, HEps c ε μ ν (Vnp1 ω) - HEps c ε μ ν vStar ≤
      (HEps c ε μ ν (Vn ω) - HEps c ε μ ν vStar) -
        (n : ℝ) ^ α * F (Xseq (n + 1) ω) (Vn ω, un ω) +
        (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2 := fun ω ↦ by
    have hV_diff : Vnp1 ω - Vn ω = -((n : ℝ) ^ α •
        (Mn ω).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))) := by
      have hsucc := sgnV_succ_eq_sub_projJ hJ c ε hν hν_sum Xseq V₀ α γ β hV0_orth n ω
      change Vnp1 ω = Vn ω - (n : ℝ) ^ α • (Mn ω).toEuclideanLin _ at hsucc
      rw [hsucc, sub_sub_cancel_left]
    have hT := HEps_sub_le_inner_grad_add c hε μ hν hν_sum hc_int (Vn ω) (Vnp1 ω)
    have hlin : ⟪gradHEps c ε μ ν (Vn ω), Vnp1 ω - Vn ω⟫_ℝ =
        -(n : ℝ) ^ α * F (Xseq (n + 1) ω) (Vn ω, un ω) := by
      rw [hV_diff, inner_neg_right, inner_smul_right]
      have hsym_M : (Mn ω)ᵀ = Mn ω := by
        have hSinv_sym : ((Sn ω)⁻¹)ᵀ = (Sn ω)⁻¹ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.isHermitian.eq]
        dsimp only [Mn]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, projJ_transpose, hSinv_sym,
          Matrix.mul_assoc]
      have hadj : ⟪gradHEps c ε μ ν (Vn ω),
          (Mn ω).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))⟫_ℝ =
          ⟪(Mn ω).toEuclideanLin (gradHEps c ε μ ν (Vn ω)),
            gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)⟫_ℝ := by
        have hid1 := inner_toEuclideanLin_left_eq_transpose (Mn ω)
          (gradHEps c ε μ ν (Vn ω)) (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))
        simpa [hsym_M, real_inner_comm] using hid1.symm
      rw [hadj]; dsimp only [F, un]; ring
    have hquad_norm : ‖Vnp1 ω - Vn ω‖ ≤ 2 * (n : ℝ) ^ α * eigMax (Sn ω)⁻¹ := by
      rw [hV_diff, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
      have hM_le : ‖(Mn ω).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))‖ ≤
          2 * eigMax (Sn ω)⁻¹ := by
        have hPg : (projJ J).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)) =
            gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω) :=
          (projJ_mulVec_eq_self_iff hJ _).mpr (gradhEps_mem_vJOrth c ε hJ hν hν_sum _ _)
        have hMeq : (Mn ω).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)) =
            (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin
              (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))) := by
          dsimp only [Mn]
          calc (projJ J * (Sn ω)⁻¹ * projJ J).toEuclideanLin
                (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))
              = (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin
                  ((projJ J).toEuclideanLin (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)))) := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
            _ = (projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin
                  (gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω))) := by rw [hPg]
        rw [hMeq]
        calc ‖(projJ J).toEuclideanLin ((Sn ω)⁻¹.toEuclideanLin _)‖
            ≤ ‖(Sn ω)⁻¹.toEuclideanLin _‖ := norm_projJ_toEuclideanLin_le J _
          _ ≤ eigMax (Sn ω)⁻¹ * ‖gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)‖ :=
              norm_mulVec_le_eigMax_mul hJ
                (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef _
          _ ≤ eigMax (Sn ω)⁻¹ * 2 :=
              mul_le_mul_of_nonneg_left (norm_gradhEps_le c ε hν hν_sum _ _)
                (eigMax_nonneg_of_posSemidef hJ
                  (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef)
          _ = 2 * eigMax (Sn ω)⁻¹ := by ring
      calc (n : ℝ) ^ α * ‖(Mn ω).toEuclideanLin _‖ ≤ (n : ℝ) ^ α * (2 * eigMax (Sn ω)⁻¹) :=
            mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg (Nat.cast_nonneg n) α)
        _ = 2 * (n : ℝ) ^ α * eigMax (Sn ω)⁻¹ := by ring
    have hquad_sq : (2 * ε)⁻¹ * ‖Vnp1 ω - Vn ω‖ ^ 2 ≤
        (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2 := by
      have hpow : ‖Vnp1 ω - Vn ω‖ ^ 2 ≤ (2 * (n : ℝ) ^ α * eigMax (Sn ω)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hquad_norm 2
      have hpow2 : (2 * (n : ℝ) ^ α * eigMax (Sn ω)⁻¹) ^ 2 =
          4 * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2 := by
        have hrp : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1; ring
        rw [mul_pow, mul_pow, hrp]; ring
      rw [hpow2] at hpow
      have hinv : 0 ≤ (2 * ε)⁻¹ := by positivity
      calc (2 * ε)⁻¹ * ‖Vnp1 ω - Vn ω‖ ^ 2
          ≤ (2 * ε)⁻¹ * (4 * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow hinv
        _ = (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2 := by field_simp [hε.ne']; ring
    linarith [hT, hlin, hquad_sq]
  let T1 : Ω → ℝ := fun ω ↦ HEps c ε μ ν (Vn ω) - HEps c ε μ ν vStar
  let T2 : Ω → ℝ := fun ω ↦ (n : ℝ) ^ α * F (Xseq (n + 1) ω) (Vn ω, un ω)
  let T3 : Ω → ℝ := fun ω ↦ (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2
  have hT1_sm : StronglyMeasurable[ℱ n] T1 :=
    (hcont_H.comp_stronglyMeasurable (hadpV n)).sub stronglyMeasurable_const
  have hT1_int : Integrable T1 μProb := hHE_int n
  have hT2_int : Integrable T2 μProb := hF_int.const_mul ((n : ℝ) ^ α)
  have hT3_sm : StronglyMeasurable[ℱ n] T3 := by
    have hSinv_m : Measurable[ℱ n] (fun ω ↦ (Sn ω)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (hadpS n)
    exact (((continuous_eigMax.pow 2).const_mul
      ((2 / ε) * (n : ℝ) ^ (2 * α))).measurable.comp hSinv_m).stronglyMeasurable
  have hT3_int : Integrable T3 μProb := by
    refine Integrable.of_bound (hT3_sm.mono (ℱ.le n)).aestronglyMeasurable
      ((2 / ε) * (n : ℝ) ^ (2 * α)) (ae_of_all _ fun ω ↦ ?_)
    have heig_nn : 0 ≤ eigMax (Sn ω)⁻¹ :=
      eigMax_nonneg_of_posSemidef hJ (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef
    have heig_le1 : eigMax (Sn ω)⁻¹ ≤ 1 := eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β n ω
    have heig_sq : (eigMax (Sn ω)⁻¹) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ heig_nn heig_le1 2
    have hc_nn : 0 ≤ (2 / ε) * (n : ℝ) ^ (2 * α) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nn (sq_nonneg _))]
    calc (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (Sn ω)⁻¹) ^ 2
        ≤ (2 / ε) * (n : ℝ) ^ (2 * α) * 1 := mul_le_mul_of_nonneg_left heig_sq hc_nn
      _ = (2 / ε) * (n : ℝ) ^ (2 * α) := mul_one _
  have hmono := condExp_mono (m := ℱ n) (hHE_int (n + 1)) ((hT1_int.sub hT2_int).add hT3_int)
    (ae_of_all _ hstep_pt)
  have hcond_T1 : μProb[T1 | ℱ n] = T1 := condExp_of_stronglyMeasurable (ℱ.le n) hT1_sm hT1_int
  have hcond_T3 : μProb[T3 | ℱ n] = T3 := condExp_of_stronglyMeasurable (ℱ.le n) hT3_sm hT3_int
  have hcond_T2 : μProb[T2 | ℱ n] =ᵐ[μProb]
      fun ω ↦ (n : ℝ) ^ α * ∫ x, F x (Vn ω, un ω) ∂μ := by
    refine (condExp_smul (μ := μProb) ((n : ℝ) ^ α)
      (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un ω)) (ℱ n)).trans ?_
    filter_upwards [hcond_F] with ω hω
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg ((n : ℝ) ^ α * ·) hω
  have hint_F : ∀ ω, ∫ x, F x (Vn ω, un ω) ∂μ =
      ⟪gradHEps c ε μ ν (Vn ω), (Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω))⟫_ℝ := fun ω ↦ by
    have hgrad_int := integrable_gradhEps c ε μ hν hν_sum hc_aem (Vn ω)
    have hcomm := (innerSL ℝ (un ω)).integral_comp_comm hgrad_int
    have h1 : ∫ x, F x (Vn ω, un ω) ∂μ = ⟪un ω, gradHEps c ε μ ν (Vn ω)⟫_ℝ := by
      simpa only [F, innerSL_apply_apply, gradHEps_def] using hcomm
    rw [h1, hun_eq ω]
    have h2 := inner_toEuclideanLin_left_eq_transpose (projJ J)
      ((Sn ω)⁻¹.toEuclideanLin (gradHEps c ε μ ν (Vn ω))) (gradHEps c ε μ ν (Vn ω))
    rw [projJ_transpose] at h2
    rw [h2, hPg_eq ω, real_inner_comm]
  filter_upwards [hmono, condExp_add (hT1_int.sub hT2_int) hT3_int (ℱ n),
    condExp_sub hT1_int hT2_int (ℱ n), hcond_T2] with ω hm ha hs ht2
  simp only [Pi.add_apply, Pi.sub_apply] at hm ha hs ⊢
  rw [ha, hs, hcond_T1, hcond_T3, ht2, hint_F ω] at hm
  exact hm

theorem isAlmostSupermartingale_HEps_sgnV {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    IsAlmostSupermartingale
      (fun n ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar)
      0
      (fun n ω ↦ (n : ℝ) ^ α * ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
        (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
          (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ)
      (fun n ω ↦ (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2)
      ℱ μProb := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hadpS := adapted_sgnS c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hcont_H : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  rw [isAlmostSupermartingale_iff]
  refine ⟨fun n ↦ (hcont_H.comp_stronglyMeasurable (hadpV n)).sub stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_zero, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ ae_of_all _ fun ω ↦ sub_nonneg.mpr (hvStar (Set.mem_univ _)),
    fun _ ↦ EventuallyLE.rfl, fun n ↦ ae_of_all _ fun ω ↦ ?_,
    fun n ↦ ae_of_all _ fun ω ↦ by positivity, fun n ↦ ?_⟩
  · have hSn_m : Measurable[ℱ n] (fun ω ↦ (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (hadpS n)
    have hg_m : Measurable[ℱ n] (fun ω ↦ gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)) :=
      hcont_g.measurable.comp (hadpV n).measurable
    have hinner_m : Measurable[ℱ n] (fun ω ↦
        ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
          (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
            (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ) :=
      measurable_inner_comp hg_m (measurable_mat_toEuclideanLin_pair hSn_m hg_m)
    exact (hinner_m.const_mul ((n : ℝ) ^ α)).stronglyMeasurable
  · have hSn_m : Measurable[ℱ n] (fun ω ↦ (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (hadpS n)
    exact (((continuous_eigMax.pow 2).const_mul
      ((2 / ε) * (n : ℝ) ^ (2 * α))).measurable.comp hSn_m).stronglyMeasurable
  · have hk_int := integrable_sgnV c ε hν hν_sum Xseq V₀ α hγ β hc_meas hX_meas hV0_meas hV0_int n
    have hsm : AEStronglyMeasurable
        (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar) μProb :=
      (((hcont_H.comp_stronglyMeasurable (hadpV n)).mono (ℱ.le n)).sub
        stronglyMeasurable_const).aestronglyMeasurable
    refine Integrable.mono' ((hk_int.sub (integrable_const vStar)).norm.const_mul 2) hsm
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_HEps_sub_le c hε μ hν hν_sum hc_int vStar _
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)
      (posSemidef_inner_nonneg (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef _)
  · simpa only [Pi.zero_apply, add_zero, one_mul] using
      sgnV_condExp_HEps_sub_le c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
        hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth vStar n

lemma summable_sgn_quad_err {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ) (ω : Ω) :
    Summable (fun n : ℕ ↦
      (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2) := by
  have hβ1 : β < 1 := by linarith
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmν : 0 < mν := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hν j
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpow_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) / J + 1) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1mβ).comp
      (((tendsto_natCast_atTop_atTop.atTop_div_const hJ_pos).atTop_add tendsto_const_nhds))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_top.eventually_ge_atTop (2 * (2 : ℝ) ^ (1 - β)))
  let N₀ : ℕ := max (max N₁ J) 1
  let c_den : ℝ := γ * mν / (2 * (J : ℝ) ^ (1 - β))
  have hc_den : 0 < c_den := by positivity
  let K : ℝ := (1 - β) / c_den
  have hK : 0 < K := by positivity
  let p : ℝ := 2 - 2 * (α + β)
  have hp : 1 < p := by dsimp only [p]; linarith
  have hmaj : Summable (fun n : ℕ ↦ ((2 / ε) * K ^ 2) * ((n : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left ((2 / ε) * K ^ 2)
  refine (summable_nat_add_iff N₀).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((summable_nat_add_iff N₀).mpr hmaj))
  intro k
  let n : ℕ := k + N₀
  have hn_N1 : N₁ ≤ n := (le_max_left N₁ J).trans (le_max_left _ 1) |>.trans (Nat.le_add_left N₀ k)
  have hn_J : J ≤ n := (le_max_right N₁ J).trans (le_max_left _ 1) |>.trans (Nat.le_add_left N₀ k)
  have hn_1 : 1 ≤ n := (le_max_right (max N₁ J) 1).trans (Nat.le_add_left N₀ k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
  have hsharp := eigMax_sgnS_inv_le_sharp hJ c ε (fun j ↦ (hν j).le) Xseq V₀ α hγ.le hβ0 hβ1
    hn_J ω
  have hpow_ge : ((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β) ≥
      (1 / 2) * ((n : ℝ) / J) ^ (1 - β) := by
    have h1 : (2 : ℝ) ^ (1 - β) ≤ (1 / 2) * ((n : ℝ) / J + 1) ^ (1 - β) := by
      linarith [hN₁ n hn_N1]
    have h2 : ((n : ℝ) / J) ^ (1 - β) ≤ ((n : ℝ) / J + 1) ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) h1mβ.le
    linarith
  have hden_ge : c_den * (n : ℝ) ^ (1 - β) ≤
      1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) := by
    have hmul_eq : γ * mν * ((1 / 2) * ((n : ℝ) / J) ^ (1 - β)) = c_den * (n : ℝ) ^ (1 - β) := by
      rw [Real.div_rpow hn_pos.le hJ_pos.le]
      dsimp only [c_den]; ring
    linarith [mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hγ.le hmν.le)]
  have heig_le : eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤ K * (n : ℝ) ^ (-(1 - β)) := by
    have hcd_pos : 0 < c_den * (n : ℝ) ^ (1 - β) := by positivity
    calc eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹
        ≤ (1 - β) / (1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β))) :=
          hsharp
      _ ≤ (1 - β) / (c_den * (n : ℝ) ^ (1 - β)) :=
          div_le_div_of_nonneg_left h1mβ.le hcd_pos hden_ge
      _ = K * (n : ℝ) ^ (-(1 - β)) := by
          rw [Real.rpow_neg hn_pos.le]; dsimp only [K]; ring
  have heig_nn : 0 ≤ eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ :=
    eigMax_nonneg_of_posSemidef hJ (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
  have hsq_le : (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 ≤
      K ^ 2 * (n : ℝ) ^ (-2 * (1 - β)) := by
    have h1 := pow_le_pow_left₀ heig_nn heig_le 2
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 - β))) 2, ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hcomb : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β)) = ((n : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; dsimp only [p]; ring
  calc (2 / ε) * (n : ℝ) ^ (2 * α) * (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2
      ≤ (2 / ε) * (n : ℝ) ^ (2 * α) * (K ^ 2 * (n : ℝ) ^ (-2 * (1 - β))) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = ((2 / ε) * K ^ 2) * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β))) := by ring
    _ = ((2 / ε) * K ^ 2) * ((n : ℝ) ^ p)⁻¹ := by rw [hcomb]

end RobbinsSiegmundStep

end Papers.arxiv_2107_05291
