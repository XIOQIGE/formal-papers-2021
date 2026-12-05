module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Stationarity, Strong Mixing, and Ergodicity of Zero-Mean Gaussian Sequences

This module establishes under standard Lean axioms strict stationarity, strong mixing on trajectory
space, ergodicity, and sliding-block strong laws for discrete-time zero-mean Gaussian sequences,
together with a sharp counterexample when lag covariances do not vanish at infinity:

1. **Strict stationarity from weak stationarity**: any real-valued Gaussian sequence `Y : ℕ → Ω → ℝ`
   with zero coordinate expectations and translation-invariant lag covariances
   `cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P]` is strictly stationary (`IsStationaryProcess Y P`),
   proved by matching dual characteristic functions of finite-dimensional block laws.
2. **Strong mixing and Maruyama ergodicity under vanishing lag covariance**: when in addition
   `cov[Y k, Y 0; P] → 0` as `k → ∞`, finite-coordinate complex characters factorize asymptotically
   under iterates of `TauCeti.Probability.shift ℝ`, span a dense subspace of
   `Lp ℂ 2 (TauCeti.Probability.pathLaw P Y)` by finite-marginal characteristic-function uniqueness,
   and yield both strong mixing of the path law
   (`tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero`) and ergodicity of the process
   (`isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero`).
3. **Sliding-block strong law and `L¹` convergence**: measurable sliding-block observables of an
   ergodic process satisfy almost-everywhere and `L¹` Cesàro convergence to their expectation
   (`ae_tendsto_average_slidingBlock_of_isErgodicProcess`,
   `tendsto_l1_average_slidingBlock_of_isErgodicProcess`).
4. **Sharpness of vanishing lag covariance**: the constant standard Gaussian sequence
   `fun _ ω ↦ ω` under `gaussianReal 0 1` is a zero-mean strictly stationary Gaussian process with
   constant lag covariance `1` that is not ergodic (`not_isErgodicProcess_const_gaussian`).

## Main declarations

* `isStationaryProcess_of_isGaussianProcess`: strict stationarity of zero-mean weakly stationary
  Gaussian sequences.
* `tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero`: strong mixing of
  `TauCeti.Probability.pathLaw P Y` under `TauCeti.Probability.shift ℝ` when lag covariances
  converge to zero.
* `isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero`: ergodicity of zero-mean weakly
  stationary Gaussian sequences whose lag covariances converge to zero.
* `ae_tendsto_average_slidingBlock_of_isErgodicProcess`,
  `tendsto_l1_average_slidingBlock_of_isErgodicProcess`: pointwise and `L¹` ergodic theorems for
  sliding-block observables.
* `isGaussianProcess_const_gaussian`, `isStationaryProcess_const_gaussian`,
  `not_isErgodicProcess_const_gaussian`: sharpness witness on `(ℝ, gaussianReal 0 1)`.

## Source correspondence

Corresponds to `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
* Conditions `\label{a2}` and `\label{a3}` and the Gaussian weak-to-strict stationarity deduction
  in Section 2.2 (line 283): `isStationaryProcess_of_isGaussianProcess`.
* Strong consistency and asymptotic unbiasedness under vanishing lag autocorrelation `c(τ) → 0`
  in Section 2.4 (line 423): `tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero`,
  `isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero`,
  `ae_tendsto_average_slidingBlock_of_isErgodicProcess`,
  `tendsto_l1_average_slidingBlock_of_isErgodicProcess`,
  `not_isErgodicProcess_const_gaussian`.

-/

@[expose] public section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2111_08661

section StationaryGaussian

private lemma dual_fin_apply {m : ℕ} (L : StrongDual ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    L v = ∑ i : Fin m, L (Pi.single i 1) * v i := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma fun_dual_fin_eq {Ω : Type*} (Y : ℕ → Ω → ℝ) {m : ℕ}
    (L : StrongDual ℝ (Fin m → ℝ)) (k : Fin m → ℕ) :
    (fun ω ↦ L (fun i : Fin m ↦ Y (k i) ω)) =
      fun ω ↦ ∑ i : Fin m, L (Pi.single i 1) * Y (k i) ω :=
  funext fun ω ↦ dual_fin_apply L (fun i ↦ Y (k i) ω)

variable {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma cov_shift_eq
    (hcov : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P])
    (s a b : ℕ) :
    cov[Y (s + a), Y (s + b); P] = cov[Y a, Y b; P] := by
  rcases le_total b a with hba | hab
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [← Nat.add_assoc, hcov k (s + b), hcov k b]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [covariance_comm, ← Nat.add_assoc, hcov k (s + a), covariance_comm (Y a), hcov k a]

private lemma hasGaussianLaw_fin_block (hgp : IsGaussianProcess Y P) {m : ℕ} (k : Fin m → ℕ) :
    HasGaussianLaw (fun ω (i : Fin m) ↦ Y (k i) ω) P := by
  let U : Finset (Fin m) := Finset.univ
  let L : (U → ℝ) →L[ℝ] Fin m → ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (⟨i, Finset.mem_univ i⟩ : U)
  exact ((hgp.comp_right k).hasGaussianLaw U).map_fun L

private lemma hasGaussianLaw_linear_comb (hgp : IsGaussianProcess Y P)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (k : ι → ℕ) :
    @HasGaussianLaw Ω ℝ _ _ Real.normedAddCommGroup.toAddCommMonoid
      RCLike.toInnerProductSpaceReal.toModule _ (fun ω ↦ ∑ i : ι, c i * Y (k i) ω) P := by
  exact ((hgp.comp_right k).smul c).hasGaussianLaw_fun_sum (I := Finset.univ)

private lemma integral_linear_comb_eq_zero (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (k : ι → ℕ) :
    ∫ ω, (∑ i : ι, c i * Y (k i) ω) ∂P = 0 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((hgp.hasGaussianLaw_eval (k i)).integrable).const_mul (c i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hmean (k i), mul_zero]

private lemma variance_linear_comb_eq_sum_cov (hgp : IsGaussianProcess Y P)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (k : ι → ℕ) :
    Var[fun ω ↦ ∑ i : ι, c i * Y (k i) ω; P] =
      ∑ i : ι, ∑ j : ι, c i * (c j * cov[Y (k i), Y (k j); P]) := by
  have := hgp.isProbabilityMeasure
  have hmem : ∀ i : ι, MemLp (fun ω ↦ c i * Y (k i) ω) 2 P :=
    fun i ↦ ((hgp.hasGaussianLaw_eval (k i)).memLp_two).const_mul (c i)
  have hae : AEMeasurable (fun ω ↦ ∑ i : ι, c i * Y (k i) ω) P :=
    Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hmem i).aemeasurable
  rw [← covariance_self hae, covariance_fun_sum_fun_sum hmem hmem]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]

/-- **Strict stationarity of zero-mean weakly stationary Gaussian sequences.** Any real-valued
Gaussian sequence `Y : ℕ → Ω → ℝ` under `P` with zero coordinate means and shift-invariant lag
covariances `cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P]` is strictly stationary. -/
theorem isStationaryProcess_of_isGaussianProcess
    (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (hcov : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P]) :
    IsStationaryProcess Y P := by
  have := hgp.isProbabilityMeasure
  rw [isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw hgp.aemeasurable]
  intro m s
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [(hasGaussianLaw_fin_block hgp (fun i : Fin m ↦ s + i.val)).charFunDual_map_eq_fun L,
    (hasGaussianLaw_fin_block hgp (fun i : Fin m ↦ i.val)).charFunDual_map_eq_fun L,
    fun_dual_fin_eq Y L (fun i : Fin m ↦ s + i.val),
    fun_dual_fin_eq Y L (fun i : Fin m ↦ i.val),
    integral_linear_comb_eq_zero hgp hmean, integral_linear_comb_eq_zero hgp hmean,
    variance_linear_comb_eq_sum_cov hgp, variance_linear_comb_eq_sum_cov hgp]
  suffices hsum :
      (∑ i : Fin m, ∑ j : Fin m,
          L (Pi.single i 1) * (L (Pi.single j 1) * cov[Y (s + i.val), Y (s + j.val); P])) =
        ∑ i : Fin m, ∑ j : Fin m,
          L (Pi.single i 1) * (L (Pi.single j 1) * cov[Y i.val, Y j.val; P]) by
    rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cov_shift_eq hcov s i.val j.val]

end StationaryGaussian

section HilbertMixing

private lemma tendsto_of_mem_closure_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    {F : ℕ → E → ℂ} {f : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n x y, dist (F n x) (F n y) ≤ C * dist x y)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * dist x y)
    {M : Set E} (hlim : ∀ x ∈ M, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    {x : E} (hx : x ∈ closure M) :
    Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < 4 * C + 2 := by positivity
  have hδ : 0 < ε / (4 * C + 2) := div_pos hε hden
  obtain ⟨y, hyM, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / (4 * C + 2)) hδ
  filter_upwards [Metric.tendsto_nhds.mp (hlim y hyM) (ε / 2) (half_pos hε)] with n hn
  have hhalf : (2 * C + 1) * (ε / (4 * C + 2)) = ε / 2 := by
    have htwo : 4 * C + 2 = 2 * (2 * C + 1) := by ring
    rw [htwo, div_mul_eq_div_div, mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hbound : 2 * C * dist x y < ε / 2 := by
    calc
      2 * C * dist x y ≤ 2 * C * (ε / (4 * C + 2)) :=
        mul_le_mul_of_nonneg_left hxy.le (by positivity)
      _ < (2 * C + 1) * (ε / (4 * C + 2)) := by linarith
      _ = ε / 2 := hhalf
  calc
    dist (F n x) (f x)
        ≤ dist (F n x) (F n y) + dist (F n y) (f y) + dist (f y) (f x) := dist_triangle4 _ _ _ _
    _ ≤ C * dist x y + dist (F n y) (f y) + C * dist y x := by
          gcongr
          · exact hF n x y
          · exact hf y x
    _ < ε := by
          rw [dist_comm y x]
          linarith

private lemma tendsto_inner_isometry_of_dense_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℕ → E →ₗᵢ[ℂ] E) (w : E) {S : Set E}
    (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hS : ∀ u ∈ S, ∀ v ∈ S,
      Tendsto (fun n ↦ inner ℂ u (U n v)) atTop (𝓝 (inner ℂ u w * inner ℂ w v)))
    (f g : E) :
    Tendsto (fun n ↦ inner ℂ f (U n g)) atTop (𝓝 (inner ℂ f w * inner ℂ w g)) := by
  have hcl : ∀ x : E, x ∈ closure (Submodule.span ℂ S : Set E) := fun x ↦ by
    have hx : x ∈ ((Submodule.span ℂ S).topologicalClosure : Set E) :=
      SetLike.mem_coe.mpr (hdense ▸ Submodule.mem_top)
    rwa [Submodule.topologicalClosure_coe] at hx
  have h_left_S : ∀ v ∈ S,
      Tendsto (fun n ↦ inner ℂ f (U n v)) atTop (𝓝 (inner ℂ f w * inner ℂ w v)) := by
    intro v hv
    have hspan : ∀ u ∈ Submodule.span ℂ S,
        Tendsto (fun n ↦ inner ℂ u (U n v)) atTop (𝓝 (inner ℂ u w * inner ℂ w v)) := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · exact fun x hx ↦ hS x hx v hv
      · simp
      · intro x y _ _ hx hy
        simpa only [inner_add_left, add_mul] using hx.add hy
      · intro c x _ hx
        simpa only [inner_smul_left, mul_assoc] using hx.const_mul (conj c)
    let C : ℝ := max ‖v‖ (‖w‖ * ‖inner ℂ w v‖)
    have hC : 0 ≤ C := le_trans (norm_nonneg v) (le_max_left _ _)
    refine tendsto_of_mem_closure_of_lipschitz hC (fun n x y ↦ ?_) (fun x y ↦ ?_) hspan (hcl f)
    · rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left]
      calc
        ‖inner ℂ (x - y) (U n v)‖
            ≤ ‖x - y‖ * ‖U n v‖ := norm_inner_le_norm (x - y) (U n v)
        _ = ‖v‖ * ‖x - y‖ := by rw [(U n).norm_map, mul_comm]
        _ ≤ C * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left ‖v‖ (‖w‖ * ‖inner ℂ w v‖)) (norm_nonneg _)
    · rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← inner_sub_left, norm_mul]
      calc
        ‖inner ℂ (x - y) w‖ * ‖inner ℂ w v‖
            ≤ (‖x - y‖ * ‖w‖) * ‖inner ℂ w v‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm (x - y) w) (norm_nonneg _)
        _ = (‖w‖ * ‖inner ℂ w v‖) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right ‖v‖ (‖w‖ * ‖inner ℂ w v‖)) (norm_nonneg _)
  have hspan_right : ∀ v ∈ Submodule.span ℂ S,
      Tendsto (fun n ↦ inner ℂ f (U n v)) atTop (𝓝 (inner ℂ f w * inner ℂ w v)) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · exact h_left_S
    · simp
    · intro x y _ _ hx hy
      simpa only [map_add, inner_add_right, mul_add] using hx.add hy
    · intro c x _ hx
      simpa only [map_smul, inner_smul_right, mul_left_comm] using hx.const_mul c
  let C : ℝ := max ‖f‖ (‖inner ℂ f w‖ * ‖w‖)
  have hC : 0 ≤ C := le_trans (norm_nonneg f) (le_max_left _ _)
  refine tendsto_of_mem_closure_of_lipschitz hC (fun n x y ↦ ?_) (fun x y ↦ ?_) hspan_right (hcl g)
  · rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, ← map_sub]
    calc
      ‖inner ℂ f (U n (x - y))‖
          ≤ ‖f‖ * ‖U n (x - y)‖ := norm_inner_le_norm f (U n (x - y))
      _ = ‖f‖ * ‖x - y‖ := by rw [(U n).norm_map]
      _ ≤ C * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left ‖f‖ (‖inner ℂ f w‖ * ‖w‖)) (norm_nonneg _)
  · rw [dist_eq_norm, dist_eq_norm, ← mul_sub, ← inner_sub_right, norm_mul]
    calc
      ‖inner ℂ f w‖ * ‖inner ℂ w (x - y)‖
          ≤ ‖inner ℂ f w‖ * (‖w‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm w (x - y)) (norm_nonneg _)
      _ = (‖inner ℂ f w‖ * ‖w‖) * ‖x - y‖ := by ring
      _ ≤ C * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_max_right ‖f‖ (‖inner ℂ f w‖ * ‖w‖)) (norm_nonneg _)

end HilbertMixing

section PathCharacters

private noncomputable def pathChar (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) (x : ℕ → ℝ) : ℂ :=
  Complex.exp ((L (TauCeti.Probability.prefixProj ℝ K x) : ℂ) * Complex.I)

private lemma measurable_pathChar (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) :
    Measurable (pathChar K L) := by
  unfold pathChar
  have hL : Measurable (fun x : ℕ → ℝ ↦ L (TauCeti.Probability.prefixProj ℝ K x)) :=
    L.continuous.measurable.comp (TauCeti.Probability.measurable_prefixProj K)
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hL).mul_const Complex.I)

private lemma norm_pathChar (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) (x : ℕ → ℝ) :
    ‖pathChar K L x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (L (TauCeti.Probability.prefixProj ℝ K x))

private lemma conj_pathChar (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) (x : ℕ → ℝ) :
    conj (pathChar K L x) = pathChar K (-L) x := by
  simp [pathChar, ← Complex.exp_conj]

private noncomputable def prefixCastLELinear {K₁ K : ℕ} (h : K₁ ≤ K) :
    (Fin K → ℝ) →L[ℝ] Fin K₁ → ℝ :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castLE h i)

private lemma pathChar_castLE {K₁ K : ℕ} (h : K₁ ≤ K) (L : StrongDual ℝ (Fin K₁ → ℝ))
    (x : ℕ → ℝ) :
    pathChar K₁ L x = pathChar K (L.comp (prefixCastLELinear h)) x := rfl

private lemma memLp_pathChar (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ]
    (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) :
    MemLp (pathChar K L) 2 μ :=
  MemLp.of_bound (measurable_pathChar K L).aestronglyMeasurable 1
    (ae_of_all μ fun x ↦ (norm_pathChar K L x).le)

private noncomputable def pathCharLp (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ]
    (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) : Lp ℂ 2 μ :=
  (memLp_pathChar μ K L).toLp (pathChar K L)

private lemma coeFn_pathCharLp (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ]
    (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) :
    (pathCharLp μ K L : (ℕ → ℝ) → ℂ) =ᵐ[μ] pathChar K L :=
  (memLp_pathChar μ K L).coeFn_toLp

private lemma toReal_ofReal_sub_ofReal_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  rcases le_total 0 r with hr | hr
  · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hr), zero_sub, neg_neg]

private lemma charFunDual_map_prefixProj_withDensity_ofReal
    {μ : Measure (ℕ → ℝ)} {g : (ℕ → ℝ) → ℝ} (hg : Integrable g μ)
    (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)) :
    charFunDual
        ((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).map
          (TauCeti.Probability.prefixProj ℝ K)) L =
      ∫ x, ((ENNReal.ofReal (g x)).toReal : ℂ) * pathChar K L x ∂μ := by
  have hg_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) μ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [charFunDual_apply,
    integral_map (TauCeti.Probability.measurable_prefixProj K).aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hg_ae (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul]
  rfl

private lemma ae_eq_zero_of_forall_integral_ofReal_mul_pathChar_eq_zero
    {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] {f : (ℕ → ℝ) → ℝ} (hf : Integrable f μ)
    (h0 : ∀ (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)),
      ∫ x, (f x : ℂ) * pathChar K L x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  let nuPos : Measure (ℕ → ℝ) := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let nuNeg : Measure (ℕ → ℝ) := μ.withDensity fun x ↦ ENNReal.ofReal (-f x)
  have hfinPos : IsFiniteMeasure nuPos := isFiniteMeasure_withDensity_ofReal hf.2
  have hfinNeg : IsFiniteMeasure nuNeg := isFiniteMeasure_withDensity_ofReal hf.fun_neg.2
  have hpref : ∀ K : ℕ,
      nuPos.map (TauCeti.Probability.prefixProj ℝ K) =
        nuNeg.map (TauCeti.Probability.prefixProj ℝ K) := by
    intro K
    refine Measure.ext_of_charFunDual (funext fun L ↦ sub_eq_zero.mp ?_)
    rw [charFunDual_map_prefixProj_withDensity_ofReal hf K L,
      charFunDual_map_prefixProj_withDensity_ofReal hf.fun_neg K L]
    have hintPos : Integrable (fun x ↦ ((ENNReal.ofReal (f x)).toReal : ℂ) * pathChar K L x) μ := by
      refine (Complex.ofRealCLM.integrable_comp
        (integrable_toReal_of_lintegral_ne_top
          hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (isFiniteMeasure_withDensity_iff.mp hfinPos))).mul_bdd
        (measurable_pathChar K L).aestronglyMeasurable
        (ae_of_all μ fun x ↦ (norm_pathChar K L x).le)
    have hintNeg :
        Integrable (fun x ↦ ((ENNReal.ofReal (-f x)).toReal : ℂ) * pathChar K L x) μ := by
      refine (Complex.ofRealCLM.integrable_comp
        (integrable_toReal_of_lintegral_ne_top
          hf.fun_neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (isFiniteMeasure_withDensity_iff.mp hfinNeg))).mul_bdd
        (measurable_pathChar K L).aestronglyMeasurable
        (ae_of_all μ fun x ↦ (norm_pathChar K L x).le)
    rw [← integral_sub hintPos hintNeg]
    have hsub : (fun x ↦ ((ENNReal.ofReal (f x)).toReal : ℂ) * pathChar K L x -
        ((ENNReal.ofReal (-f x)).toReal : ℂ) * pathChar K L x) =
        fun x ↦ (f x : ℂ) * pathChar K L x := by
      ext x
      rw [← sub_mul, ← ofReal_sub, toReal_ofReal_sub_ofReal_neg]
    rw [hsub, h0 K L]
  have hnu_eq : nuPos = nuNeg := TauCeti.Probability.measure_eq_of_prefixProj_map_eq hpref
  have hae_enn :=
    (withDensity_eq_iff_of_sigmaFinite
      hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hf.fun_neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp hnu_eq
  filter_upwards [hae_enn] with x hx
  rw [Pi.zero_apply]
  have htr : (ENNReal.ofReal (f x)).toReal = (ENNReal.ofReal (-f x)).toReal :=
    congrArg ENNReal.toReal hx
  linarith [toReal_ofReal_sub_ofReal_neg (f x)]

private lemma ae_eq_zero_of_forall_integral_mul_pathChar_eq_zero
    {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] {h : (ℕ → ℝ) → ℂ} (hh : Integrable h μ)
    (h0 : ∀ (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)),
      ∫ x, h x * pathChar K L x ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hre_zero : ∀ {g : (ℕ → ℝ) → ℂ}, Integrable g μ →
      (∀ (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)), ∫ x, g x * pathChar K L x ∂μ = 0) →
      (fun x ↦ (g x).re) =ᵐ[μ] 0 := by
    intro g hg hg0
    refine ae_eq_zero_of_forall_integral_ofReal_mul_pathChar_eq_zero
      (Complex.reCLM.integrable_comp hg) fun K L ↦ ?_
    have hconj : ∫ x, conj (g x) * pathChar K L x ∂μ = 0 := by
      have h1 : (fun x ↦ conj (g x) * pathChar K L x) =
          fun x ↦ conj (g x * pathChar K (-L) x) := by
        ext x
        rw [map_mul, conj_pathChar, neg_neg]
      rw [h1, integral_conj, hg0 K (-L), map_zero]
    have hg_conj : Integrable (fun x ↦ conj (g x)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
    have hint_g : Integrable (fun x ↦ g x * pathChar K L x) μ :=
      hg.mul_bdd (measurable_pathChar K L).aestronglyMeasurable
        (ae_of_all μ fun x ↦ (norm_pathChar K L x).le)
    have hint_cg : Integrable (fun x ↦ conj (g x) * pathChar K L x) μ :=
      hg_conj.mul_bdd (measurable_pathChar K L).aestronglyMeasurable
        (ae_of_all μ fun x ↦ (norm_pathChar K L x).le)
    have hsum : ∫ x, (g x + conj (g x)) * pathChar K L x ∂μ = 0 := by
      have heq : (fun x ↦ (g x + conj (g x)) * pathChar K L x) =
          fun x ↦ g x * pathChar K L x + conj (g x) * pathChar K L x := by
        ext x; ring
      rw [heq, integral_add hint_g hint_cg, hg0 K L, hconj, add_zero]
    have hre_eq : (fun x ↦ ((g x).re : ℂ) * pathChar K L x) =
        fun x ↦ (2 : ℂ)⁻¹ * ((g x + conj (g x)) * pathChar K L x) := by
      ext x
      rw [Complex.add_conj]
      push_cast
      ring
    rw [hre_eq, integral_const_mul, hsum, mul_zero]
  have hre : (fun x ↦ (h x).re) =ᵐ[μ] 0 := hre_zero hh h0
  have him_aux : (fun x ↦ ((-Complex.I) * h x).re) =ᵐ[μ] 0 := by
    refine hre_zero (hh.const_mul (-Complex.I)) fun K L ↦ ?_
    have heq : (fun x ↦ (-Complex.I * h x) * pathChar K L x) =
        fun x ↦ (-Complex.I) * (h x * pathChar K L x) := by ext x; ring
    rw [heq, integral_const_mul, h0 K L, mul_zero]
  filter_upwards [hre, him_aux] with x hxre hxim
  apply Complex.ext
  · exact hxre
  · simpa using hxim

private lemma topologicalClosure_span_pathCharLp_eq_top
    (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] :
    (Submodule.span ℂ {u : Lp ℂ 2 μ | ∃ K L, u = pathCharLp μ K L}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal'] at hg
  have h0 : ∀ (K : ℕ) (L : StrongDual ℝ (Fin K → ℝ)),
      ∫ x, conj ((g : (ℕ → ℝ) → ℂ) x) * pathChar K L x ∂μ = 0 := by
    intro K L
    have hin : inner ℂ g (pathCharLp μ K L) = 0 :=
      hg (pathCharLp μ K L) (Submodule.subset_span ⟨K, L, rfl⟩)
    rw [L2.inner_def] at hin
    rw [← hin]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_pathCharLp μ K L] with x hx
    simp [hx, RCLike.inner_apply, mul_comm]
  have hg_int : Integrable (fun x ↦ conj ((g : (ℕ → ℝ) → ℂ) x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp g).integrable one_le_two)
  have hae_conj := ae_eq_zero_of_forall_integral_mul_pathChar_eq_zero hg_int h0
  refine Lp.ext ?_
  filter_upwards [hae_conj, Lp.coeFn_zero ℂ 2 μ] with x hx hz
  rw [hz, Pi.zero_apply]
  simpa using congrArg conj hx

end PathCharacters

section GaussianStrongMixing

variable {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma integral_cexp_mul_I_of_hasGaussianLaw_zero_mean
    {Z : Ω → ℝ}
    (hZ : @HasGaussianLaw Ω ℝ _ _ Real.normedAddCommGroup.toAddCommMonoid
      RCLike.toInnerProductSpaceReal.toModule _ Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P =
      Complex.exp (-(Var[Z; P] : ℂ) / 2) := by
  have h1 := hZ.charFun_map_eq (1 : ℝ)
  rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)] at h1
  have h2 : ∫ x, Complex.exp ((Z x : ℂ) * Complex.I) ∂P =
      Complex.exp (-((Var[Z; P] : ℂ) / 2)) := by
    simpa [hmean] using h1
  rwa [← neg_div] at h2

private lemma integral_pathChar_pathLaw_eq
    (hgp : IsGaussianProcess Y P) (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (K : ℕ) (M : StrongDual ℝ (Fin K → ℝ)) :
    ∫ x, pathChar K M x ∂(TauCeti.Probability.pathLaw P Y) =
      Complex.exp
        (-(Var[fun ω ↦ ∑ i : Fin K, M (Pi.single i 1) * Y i.val ω; P] : ℂ) / 2) := by
  let c : Fin K → ℝ := fun i ↦ M (Pi.single i 1)
  rw [TauCeti.Probability.pathLaw_def,
    integral_map (AEMeasurable.of_eval hgp.aemeasurable)
      (measurable_pathChar K M).aestronglyMeasurable]
  have hpt : (fun ω ↦ pathChar K M (fun k ↦ Y k ω)) =
      fun ω ↦ Complex.exp (((∑ i : Fin K, c i * Y i.val ω : ℝ) : ℂ) * Complex.I) := by
    ext ω
    rw [pathChar, dual_fin_apply M]
    rfl
  rw [hpt]
  exact integral_cexp_mul_I_of_hasGaussianLaw_zero_mean
    (hasGaussianLaw_linear_comb hgp c (fun i : Fin K ↦ i.val))
    (integral_linear_comb_eq_zero hgp hmean c (fun i : Fin K ↦ i.val))

private lemma tendsto_integral_pathChar_mul_shift_iterate
    (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (hcov : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P])
    (hzero : Tendsto (fun k : ℕ ↦ cov[Y k, Y 0; P]) atTop (𝓝 0))
    (K : ℕ) (M₁ M₂ : StrongDual ℝ (Fin K → ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x, pathChar K M₁ x * pathChar K M₂ ((TauCeti.Probability.shift ℝ)^[n] x)
          ∂(TauCeti.Probability.pathLaw P Y))
      atTop
      (𝓝 ((∫ x, pathChar K M₁ x ∂(TauCeti.Probability.pathLaw P Y)) *
        (∫ x, pathChar K M₂ x ∂(TauCeti.Probability.pathLaw P Y)))) := by
  let c₁ : Fin K → ℝ := fun i ↦ M₁ (Pi.single i 1)
  let c₂ : Fin K → ℝ := fun j ↦ M₂ (Pi.single j 1)
  let v₁ : ℝ := Var[fun ω ↦ ∑ i : Fin K, c₁ i * Y i.val ω; P]
  let v₂ : ℝ := Var[fun ω ↦ ∑ j : Fin K, c₂ j * Y j.val ω; P]
  rw [integral_pathChar_pathLaw_eq hgp hmean K M₁,
    integral_pathChar_pathLaw_eq hgp hmean K M₂, ← Complex.exp_add]
  have hcross_tendsto :
      Tendsto
        (fun n : ℕ ↦ ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]))
        atTop (𝓝 0) := by
    have h0_sum : (0 : ℝ) = ∑ _i : Fin K, (0 : ℝ) := by simp
    rw [h0_sum]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    rw [h0_sum]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hlag : Tendsto (fun n : ℕ ↦ cov[Y (n + j.val - i.val), Y 0; P]) atTop (𝓝 0) :=
      hzero.comp (tendsto_atTop_atTop_of_monotone
        (fun a b hab ↦ by omega) (fun b ↦ ⟨b + i.val, by omega⟩))
    have hev : (fun n : ℕ ↦ cov[Y i.val, Y (n + j.val); P]) =ᶠ[atTop]
        fun n : ℕ ↦ cov[Y (n + j.val - i.val), Y 0; P] := by
      filter_upwards [eventually_ge_atTop K] with n hn
      have hadd : n + j.val = i.val + (n + j.val - i.val) := by omega
      calc
        cov[Y i.val, Y (n + j.val); P]
            = cov[Y (i.val + (n + j.val - i.val)), Y i.val; P] := by
              rw [covariance_comm]
              nth_rw 1 [hadd]
        _ = cov[Y (n + j.val - i.val), Y 0; P] := hcov (n + j.val - i.val) i.val
    simpa only [mul_zero] using (hlag.congr' hev.symm).const_mul (c₂ j) |>.const_mul (c₁ i)
  have hvar_eq : ∀ n : ℕ,
      ∫ x, pathChar K M₁ x * pathChar K M₂ ((TauCeti.Probability.shift ℝ)^[n] x)
          ∂(TauCeti.Probability.pathLaw P Y) =
        Complex.exp
          (-((v₁ + v₂ +
            2 * ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]) : ℝ) :
              ℂ) / 2) := by
    intro n
    let k_idx : Fin K ⊕ Fin K → ℕ := Sum.elim (fun i ↦ i.val) (fun j ↦ n + j.val)
    let c_idx : Fin K ⊕ Fin K → ℝ := Sum.elim c₁ c₂
    have hmeas_prod :
        Measurable (fun x : ℕ → ℝ ↦
          pathChar K M₁ x * pathChar K M₂ ((TauCeti.Probability.shift ℝ)^[n] x)) :=
      (measurable_pathChar K M₁).mul
        ((measurable_pathChar K M₂).comp (TauCeti.Probability.measurable_shift_iterate n))
    rw [TauCeti.Probability.pathLaw_def,
      integral_map (AEMeasurable.of_eval hgp.aemeasurable) hmeas_prod.aestronglyMeasurable]
    have hpt : (fun ω ↦
        pathChar K M₁ (fun k ↦ Y k ω) *
          pathChar K M₂ ((TauCeti.Probability.shift ℝ)^[n] (fun k ↦ Y k ω))) =
        fun ω ↦ Complex.exp (((∑ s : Fin K ⊕ Fin K, c_idx s * Y (k_idx s) ω : ℝ) : ℂ) *
          Complex.I) := by
      ext ω
      rw [pathChar, pathChar, ← Complex.exp_add, Fintype.sum_sum_type,
        dual_fin_apply M₁, dual_fin_apply M₂]
      simp only [c_idx, k_idx, Sum.elim_inl, Sum.elim_inr,
        TauCeti.Probability.prefixProj_apply, TauCeti.Probability.shift_iterate_apply, c₁, c₂,
        Nat.add_comm _ n, ofReal_add, add_mul]
    rw [hpt, integral_cexp_mul_I_of_hasGaussianLaw_zero_mean
      (hasGaussianLaw_linear_comb hgp c_idx k_idx)
      (integral_linear_comb_eq_zero hgp hmean c_idx k_idx)]
    congr 2
    congr 1
    congr 1
    rw [variance_linear_comb_eq_sum_cov hgp c_idx k_idx]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [c_idx, k_idx, Sum.elim_inl, Sum.elim_inr]
    have hv₁_eq : v₁ = ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₁ j * cov[Y i.val, Y j.val; P]) :=
      variance_linear_comb_eq_sum_cov hgp c₁ (fun i : Fin K ↦ i.val)
    have hv₂_eq :
        ∑ i : Fin K, ∑ j : Fin K, c₂ i * (c₂ j * cov[Y (n + i.val), Y (n + j.val); P]) = v₂ := by
      rw [show v₂ = ∑ i : Fin K, ∑ j : Fin K, c₂ i * (c₂ j * cov[Y i.val, Y j.val; P]) from
        variance_linear_comb_eq_sum_cov hgp c₂ (fun j : Fin K ↦ j.val)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cov_shift_eq hcov n i.val j.val]
    have hsymm :
        ∑ i : Fin K, ∑ j : Fin K, c₂ i * (c₁ j * cov[Y (n + i.val), Y j.val; P]) =
          ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [covariance_comm (Y (n + i.val)) (Y j.val)]
      ring
    rw [← hv₁_eq, hv₂_eq, hsymm]
    ring
  simp_rw [hvar_eq]
  have hexp_lim :
      Tendsto
        (fun n : ℕ ↦
          -((v₁ + v₂ +
            2 * ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]) : ℝ) :
              ℂ) / 2)
        atTop (𝓝 (-(v₁ : ℂ) / 2 + -(v₂ : ℂ) / 2)) := by
    have hreal :
        Tendsto
          (fun n : ℕ ↦
            v₁ + v₂ +
              2 * ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]))
          atTop (𝓝 (v₁ + v₂ + 2 * 0)) :=
      tendsto_const_nhds.add (hcross_tendsto.const_mul 2)
    have hcomp :
        Tendsto
          (fun n : ℕ ↦
            ((v₁ + v₂ +
              2 * ∑ i : Fin K, ∑ j : Fin K, c₁ i * (c₂ j * cov[Y i.val, Y (n + j.val); P]) : ℝ) :
                ℂ))
          atTop (𝓝 ((v₁ + v₂ + 2 * 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    have hdiv := hcomp.neg.div_const (2 : ℂ)
    have htarget : -((v₁ + v₂ + 2 * 0 : ℝ) : ℂ) / 2 = -(v₁ : ℂ) / 2 + -(v₂ : ℂ) / 2 := by
      push_cast
      ring
    rwa [htarget] at hdiv
  exact (Complex.continuous_exp.tendsto _).comp hexp_lim

private lemma compMeasurePreserving_indicatorConstLp_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    (hT : MeasurePreserving T μ μ) {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B ≠ ∞) (hμTB : μ (T ⁻¹' B) ≠ ∞) :
    Lp.compMeasurePreserving T hT (indicatorConstLp 2 hB hμB (1 : ℂ)) =
      indicatorConstLp 2 (hT.measurable hB) hμTB (1 : ℂ) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hB hμB (1 : ℂ)) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := μ)
    (hs := hB) (hμs := hμB) (c := (1 : ℂ)))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hT.measurable hB) (hμs := hμTB)
    (c := (1 : ℂ))
  refine (h1.trans h2).trans (EventuallyEq.trans ?_ h3.symm)
  exact Eventually.of_forall fun x ↦ by
    by_cases hx : T x ∈ B <;> simp [Set.indicator, Set.mem_preimage, hx]

/-- **Strong mixing of zero-mean stationary Gaussian sequences with vanishing lag covariance.**
Let `Y : ℕ → Ω → ℝ` be a zero-mean Gaussian sequence with shift-invariant lag covariances
`cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P]` satisfying `cov[Y k, Y 0; P] → 0` as `k → ∞`. Then
for all measurable events `A, B ⊆ (ℕ → ℝ)`, the path law `μ = TauCeti.Probability.pathLaw P Y`
satisfies `μ.real (A ∩ (shift ℝ)^[n] ⁻¹' B) → μ.real A * μ.real B` as `n → ∞`. -/
theorem tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero
    (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (hcov : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P])
    (hzero : Tendsto (fun k : ℕ ↦ cov[Y k, Y 0; P]) atTop (𝓝 0))
    {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto
      (fun n : ℕ ↦
        (TauCeti.Probability.pathLaw P Y).real
          (A ∩ (TauCeti.Probability.shift ℝ)^[n] ⁻¹' B))
      atTop
      (𝓝 ((TauCeti.Probability.pathLaw P Y).real A *
        (TauCeti.Probability.pathLaw P Y).real B)) := by
  have := hgp.isProbabilityMeasure
  have hstat : IsStationaryProcess Y P :=
    isStationaryProcess_of_isGaussianProcess hgp hmean hcov
  let μ : Measure (ℕ → ℝ) := TauCeti.Probability.pathLaw P Y
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (TauCeti.Probability.pathLaw P Y)
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  let T : (ℕ → ℝ) → (ℕ → ℝ) := TauCeti.Probability.shift ℝ
  have hT : MeasurePreserving T μ μ := hstat.measurePreserving_shift
  let U : ℕ → Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun n ↦ Lp.compMeasurePreservingₗᵢ ℂ (T^[n]) (hT.iterate n)
  let oneLp : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  let S : Set (Lp ℂ 2 μ) := {u | ∃ K L, u = pathCharLp μ K L}
  have hS_mix : ∀ u ∈ S, ∀ v ∈ S,
      Tendsto (fun n ↦ inner ℂ u (U n v)) atTop (𝓝 (inner ℂ u oneLp * inner ℂ oneLp v)) := by
    rintro _ ⟨K₁, L₁, rfl⟩ _ ⟨K₂, L₂, rfl⟩
    let K : ℕ := max K₁ K₂
    let M₁ : StrongDual ℝ (Fin K → ℝ) := -(L₁.comp (prefixCastLELinear (le_max_left K₁ K₂)))
    let M₂ : StrongDual ℝ (Fin K → ℝ) := L₂.comp (prefixCastLELinear (le_max_right K₁ K₂))
    have hu_int : inner ℂ (pathCharLp μ K₁ L₁) oneLp = ∫ x, pathChar K M₁ x ∂μ := by
      rw [← conj_conj (inner ℂ (pathCharLp μ K₁ L₁) oneLp), inner_conj_symm,
        L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ),
        setIntegral_univ, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_pathCharLp μ K₁ L₁] with x hx
      rw [hx, pathChar_castLE (le_max_left K₁ K₂), conj_pathChar]
    have hv_int : inner ℂ oneLp (pathCharLp μ K₂ L₂) = ∫ x, pathChar K M₂ x ∂μ := by
      rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ),
        setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_pathCharLp μ K₂ L₂] with x hx
      rw [hx, pathChar_castLE (le_max_right K₁ K₂)]
    have hUn_int : ∀ n : ℕ,
        inner ℂ (pathCharLp μ K₁ L₁) (U n (pathCharLp μ K₂ L₂)) =
          ∫ x, pathChar K M₁ x * pathChar K M₂ (T^[n] x) ∂μ := by
      intro n
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hcomp_ae : (U n (pathCharLp μ K₂ L₂) : (ℕ → ℝ) → ℂ) =ᵐ[μ]
          fun x ↦ pathChar K₂ L₂ (T^[n] x) := by
        have h1 : U n (pathCharLp μ K₂ L₂) =
            Lp.compMeasurePreserving (T^[n]) (hT.iterate n) (pathCharLp μ K₂ L₂) := by
          simp [U]
        rw [h1]
        exact (Lp.coeFn_compMeasurePreserving _ (hT.iterate n)).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp (coeFn_pathCharLp μ K₂ L₂))
      filter_upwards [coeFn_pathCharLp μ K₁ L₁, hcomp_ae] with x hx₁ hx₂
      rw [RCLike.inner_apply, hx₁, hx₂, pathChar_castLE (le_max_left K₁ K₂), conj_pathChar,
        pathChar_castLE (le_max_right K₁ K₂), mul_comm]
    rw [hu_int, hv_int]
    simp_rw [hUn_int]
    exact tendsto_integral_pathChar_mul_shift_iterate hgp hmean hcov hzero K M₁ M₂
  let fA : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  let fB : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)
  have hmix_AB :=
    tendsto_inner_isometry_of_dense_span U oneLp (topologicalClosure_span_pathCharLp_eq_top μ)
      hS_mix fA fB
  have hfA_one : inner ℂ fA oneLp = (μ.real A : ℂ) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one hA MeasurableSet.univ, inter_univ]
    rfl
  have hone_fB : inner ℂ oneLp fB = (μ.real B : ℂ) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ hB, univ_inter]
    rfl
  have hfA_Un : ∀ n : ℕ, inner ℂ fA (U n fB) = (μ.real (A ∩ T^[n] ⁻¹' B) : ℂ) := by
    intro n
    have hUn_eq : U n fB = indicatorConstLp 2 ((hT.iterate n).measurable hB)
        (measure_ne_top μ (T^[n] ⁻¹' B)) (1 : ℂ) := by
      simpa [U, fB] using compMeasurePreserving_indicatorConstLp_one (hT.iterate n) hB
        (measure_ne_top μ B) (measure_ne_top μ (T^[n] ⁻¹' B))
    rw [hUn_eq,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one hA ((hT.iterate n).measurable hB)]
    rfl
  rw [hfA_one, hone_fB] at hmix_AB
  simp_rw [hfA_Un] at hmix_AB
  have hre : Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero] using (Complex.continuous_re.tendsto _).comp hmix_AB
  exact hre

/-- **Maruyama ergodicity theorem for zero-mean stationary Gaussian sequences with vanishing lag
covariance.** Any real-valued Gaussian sequence `Y : ℕ → Ω → ℝ` under `P` with zero coordinate
means, shift-invariant lag covariances `cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P]`, and
`cov[Y k, Y 0; P] → 0` as `k → ∞` is an ergodic process (`IsErgodicProcess Y P`). -/
theorem isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero
    (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (hcov : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P])
    (hzero : Tendsto (fun k : ℕ ↦ cov[Y k, Y 0; P]) atTop (𝓝 0)) :
    IsErgodicProcess Y P := by
  have := hgp.isProbabilityMeasure
  have hstat : IsStationaryProcess Y P :=
    isStationaryProcess_of_isGaussianProcess hgp hmean hcov
  refine ⟨hgp.aemeasurable, ?_⟩
  let μ : Measure (ℕ → ℝ) := TauCeti.Probability.pathLaw P Y
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (TauCeti.Probability.pathLaw P Y)
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  refine Ergodic.of_preimage_eq hstat.measurePreserving_shift fun E hE hTE ↦ ?_
  have hlim := tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero
    hgp hmean hcov hzero hE hE
  have hconst_seq :
      (fun n : ℕ ↦ μ.real (E ∩ (TauCeti.Probability.shift ℝ)^[n] ⁻¹' E)) =
        fun _ : ℕ ↦ μ.real E := by
    ext n
    rw [IsFixedPt.preimage_iterate hTE n, inter_self]
  change Tendsto (fun n : ℕ ↦ μ.real (E ∩ (TauCeti.Probability.shift ℝ)^[n] ⁻¹' E)) atTop
    (𝓝 (μ.real E * μ.real E)) at hlim
  rw [hconst_seq] at hlim
  have heq : μ.real E = μ.real E * μ.real E := tendsto_nhds_unique tendsto_const_nhds hlim
  have hprod : μ.real E * μ.real Eᶜ = 0 := by
    rw [measureReal_compl hE, probReal_univ]
    linarith
  rcases mul_eq_zero.mp hprod with hE0 | hEc0
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hE0
    have hμE0 : μ E = 0 := hE0.resolve_right (measure_ne_top μ E)
    have hset : {a : ℕ → ℝ | ¬ a ∉ E} = E := by ext a; simp
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr ?_))
    change μ {a : ℕ → ℝ | ¬ a ∉ E} = 0
    rwa [hset]
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEc0
    have hμEc0 : μ Eᶜ = 0 := hEc0.resolve_right (measure_ne_top μ Eᶜ)
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hμEc0))

end GaussianStrongMixing

section SlidingBlockStrongLaw

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Pointwise strong law for sliding-block observables of ergodic processes.** On a probability
space `(Ω, P)`, if `Y : ℕ → Ω → α` is an ergodic process and `Φ : (ℕ → α) → ℝ` is measurable with
`fun ω ↦ Φ (fun k ↦ Y k ω)` integrable, then the Cesàro averages
`n⁻¹ * ∑ k ∈ Finset.range n, slidingBlockFactor Φ Y k ω` converge `P`-almost everywhere to
`∫ ω', Φ (fun k ↦ Y k ω') ∂P`. -/
theorem ae_tendsto_average_slidingBlock_of_isErgodicProcess
    {Y : ℕ → Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (herg : IsErgodicProcess Y P) {Φ : (ℕ → α) → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (fun k ↦ Y k ω)) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, slidingBlockFactor Φ Y k ω)
        atTop
        (𝓝 (∫ ω', Φ (fun k ↦ Y k ω') ∂P)) := by
  have h0 : (fun ω ↦ slidingBlockFactor Φ Y 0 ω) = fun ω ↦ Φ (fun k ↦ Y k ω) := by
    ext ω
    rw [slidingBlockFactor_apply]
    congr 1
    ext k
    simp
  have hint0 : Integrable (fun ω ↦ slidingBlockFactor Φ Y 0 ω) P := h0.symm ▸ hint
  simpa only [Function.id_def, h0] using
    (herg.slidingBlockFactor hΦ).ae_tendsto_cesaro_integral measurable_id hint0

/-- **$L^1$ mean convergence for sliding-block observables of ergodic processes.** On a probability
space `(Ω, P)`, if `Y : ℕ → Ω → α` is an ergodic process and `Φ : (ℕ → α) → ℝ` is measurable with
`fun ω ↦ Φ (fun k ↦ Y k ω)` integrable, then the Cesàro averages
`n⁻¹ * ∑ k ∈ Finset.range n, slidingBlockFactor Φ Y k ω` converge in $L^1(P)$ to
`∫ ω', Φ (fun k ↦ Y k ω') ∂P`. -/
theorem tendsto_l1_average_slidingBlock_of_isErgodicProcess
    {Y : ℕ → Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (herg : IsErgodicProcess Y P) {Φ : (ℕ → α) → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (fun k ↦ Y k ω)) P) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω,
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, slidingBlockFactor Φ Y k ω -
            ∫ ω', Φ (fun k ↦ Y k ω') ∂P| ∂P)
      atTop (𝓝 0) := by
  have h0 : (fun ω ↦ slidingBlockFactor Φ Y 0 ω) = fun ω ↦ Φ (fun k ↦ Y k ω) := by
    ext ω
    rw [slidingBlockFactor_apply]
    congr 1
    ext k
    simp
  have hint0 : Integrable (fun ω ↦ slidingBlockFactor Φ Y 0 ω) P := h0.symm ▸ hint
  simpa only [Function.id_def, h0] using
    (herg.slidingBlockFactor hΦ).tendsto_l1_cesaro_integral measurable_id hint0

end SlidingBlockStrongLaw

section SharpnessWitness

/-- On `(ℝ, gaussianReal 0 1)`, the constant-trajectory process `fun _ ω ↦ ω` is a Gaussian
process. -/
theorem isGaussianProcess_const_gaussian :
    IsGaussianProcess (fun (_ : ℕ) (ω : ℝ) ↦ ω) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_fun L

/-- On `(ℝ, gaussianReal 0 1)`, the constant-trajectory process `fun _ ω ↦ ω` is strictly
stationary, with zero coordinate means and constant unit lag covariance
`cov[Y (n + k), Y n; gaussianReal 0 1] = 1`. -/
theorem isStationaryProcess_const_gaussian :
    IsStationaryProcess (fun (_ : ℕ) (ω : ℝ) ↦ ω) (gaussianReal 0 1) :=
  isStationaryProcess_of_isGaussianProcess isGaussianProcess_const_gaussian
    (fun _ ↦ integral_id_gaussianReal) (fun _ _ ↦ rfl)

/-- **Sharpness of vanishing lag covariance in Maruyama's theorem.** On `(ℝ, gaussianReal 0 1)`,
the constant-trajectory Gaussian sequence `fun _ ω ↦ ω` has zero mean and stationary lag covariance
`cov[Y (n + k), Y n; gaussianReal 0 1] = 1`, and is *not* an ergodic process. -/
theorem not_isErgodicProcess_const_gaussian :
    ¬ IsErgodicProcess (fun (_ : ℕ) (ω : ℝ) ↦ ω) (gaussianReal 0 1) := by
  intro herg
  let g : ℝ → ℕ → ℝ := fun ω _ ↦ ω
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_id
  let A : Set (ℕ → ℝ) := (fun x : ℕ → ℝ ↦ x 0) ⁻¹' Set.Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurable_pi_apply 0 measurableSet_Ioi
  let μ : Measure (ℕ → ℝ) :=
    TauCeti.Probability.pathLaw (gaussianReal 0 1) (fun (_ : ℕ) (ω : ℝ) ↦ ω)
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure
      (TauCeti.Probability.pathLaw (gaussianReal 0 1) (fun (_ : ℕ) (ω : ℝ) ↦ ω))
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  have hae_eq : ∀ᵐ x ∂μ, x 1 = x 0 := by
    rw [show μ = (gaussianReal 0 1).map g from TauCeti.Probability.pathLaw_def _ _]
    exact (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0))).mpr
      (Eventually.of_forall fun _ ↦ rfl)
  have hae_inv : (TauCeti.Probability.shift ℝ ⁻¹' A : Set (ℕ → ℝ)) =ᵐ[μ] A := by
    filter_upwards [hae_eq] with x hx
    simp [A, hx]
  have hμA : μ A = gaussianReal 0 1 (Set.Ioi 0) := by
    rw [show μ = (gaussianReal 0 1).map g from TauCeti.Probability.pathLaw_def _ _,
      Measure.map_apply hg hA, show g ⁻¹' A = Set.Ioi (0 : ℝ) by ext ω; simp [g, A]]
  have hac : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have h01 := herg.ergodic_shift.prob_eq_zero_or_one hA.nullMeasurableSet hae_inv
  change μ A = 0 ∨ μ A = 1 at h01
  rw [hμA] at h01
  rcases h01 with h0 | h1
  · have hvol0 : volume (Set.Ioi (0 : ℝ)) = 0 := hac h0
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioo_subset_Ioi_self
    have hpos : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
    exact one_ne_zero (hpos ▸ measure_mono_null hsub hvol0)
  · have hc0 : gaussianReal 0 1 (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      (prob_compl_eq_zero_iff measurableSet_Ioi).mpr h1
    have hvol0 : volume (Set.Ioi (0 : ℝ))ᶜ = 0 := hac hc0
    have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ (Set.Ioi (0 : ℝ))ᶜ := by
      intro x hx
      simp only [mem_compl_iff, mem_Ioi, not_lt]
      exact hx.2.le
    have hpos : volume (Set.Ioo (-1 : ℝ) 0) = 1 := by simp [Real.volume_Ioo]
    exact one_ne_zero (hpos ▸ measure_mono_null hsub hvol0)

end SharpnessWitness

end Papers.arxiv_2111_08661
