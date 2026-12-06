module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01998.Basic
public import Papers.arxiv_2110_01998.GaussianSpace
public import Papers.arxiv_2110_01998.PhaseAlignment
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Continuity, Stationarity, and Gaussian Law of Superlacunar Processes

This module formalizes the continuity, periodicity, `L²` convergence, zero mean, stationary
cosine covariance, and finite-dimensional Gaussian law of the superlacunar Gaussian process
`gaussProcess` and its real counterpart `realGaussProcess` from Section 3 of Formica, Ostrovsky,
and Sirota, "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
stationary random processes" (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.ae_tendstoUniformly_gaussProcess`,
  `Papers.arxiv_2110_01998.ae_continuous_gaussProcess`,
  `Papers.arxiv_2110_01998.ae_periodic_gaussProcess`: for `Δ > 1`, almost-sure uniform
  convergence, path continuity, and `2π`-periodicity of `gaussProcess`.
* `Papers.arxiv_2110_01998.ae_tendstoUniformly_realGaussProcess`,
  `Papers.arxiv_2110_01998.ae_continuous_realGaussProcess`,
  `Papers.arxiv_2110_01998.ae_periodic_realGaussProcess`: for `Δ > 1`, almost-sure uniform
  convergence, path continuity, and `2π`-periodicity of `realGaussProcess`.
* `Papers.arxiv_2110_01998.stationaryCosCov`,
  `Papers.arxiv_2110_01998.superlacunarSignedFreq`,
  `Papers.arxiv_2110_01998.superlacunarCov`: stationary cosine covariance series and the
  canonical odd superlacunar frequency sequence.
* `Papers.arxiv_2110_01998.integral_gaussProcess_eq_zero`,
  `Papers.arxiv_2110_01998.integral_gaussProcess_mul_star`,
  `Papers.arxiv_2110_01998.integral_realGaussProcess_eq_zero`,
  `Papers.arxiv_2110_01998.integral_realGaussProcess_mul`,
  `Papers.arxiv_2110_01998.covariance_realGaussProcess`,
  `Papers.arxiv_2110_01998.isGaussianProcess_realGaussProcess`: for `Δ > 1/2`, `L²`
  convergence, zero mean, exact stationary covariance, and Gaussianity of `realGaussProcess`.

## Source correspondence

* `main.tex`, Section 3 (`\label{key rand process}`,
  `\label{covar fun}`, `\label{covar fun  very}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Real Complex

namespace Papers.arxiv_2110_01998

section SharedHelpers

private lemma coe_toPNat'_of_pos_gp {k : ℕ} (hk : 0 < k) : (k.toPNat' : ℕ) = k := by
  simp [Nat.toPNat'_coe, hk]

private def pnatIccFinset (N : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 N).attach.map
    ⟨fun x ↦ x.1.toPNat', fun x y h ↦ by
      have h1 : (x.1.toPNat' : ℕ) = (y.1.toPNat' : ℕ) := congrArg PNat.val h
      rw [coe_toPNat'_of_pos_gp (Finset.mem_Icc.mp x.2).1,
        coe_toPNat'_of_pos_gp (Finset.mem_Icc.mp y.2).1] at h1
      exact Subtype.ext h1⟩

private lemma tendsto_pnatIccFinset : Tendsto pnatIccFinset atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨(s.image PNat.val).sup id, fun N hN k hk ↦ ?_⟩
  simp only [pnatIccFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Icc]
  have hle : (k : ℕ) ≤ (s.image PNat.val).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hk)
  exact ⟨k, ⟨k.pos, hle.trans hN⟩, PNat.coe_injective (coe_toPNat'_of_pos_gp k.pos)⟩

private lemma sum_pnatIccFinset {M : Type*} [AddCommMonoid M] (f : ℕ+ → M) (N : ℕ) :
    ∑ k ∈ pnatIccFinset N, f k = ∑ k ∈ Finset.Icc 1 N, f k.toPNat' := by
  simp only [pnatIccFinset, Finset.sum_map]
  exact Finset.sum_attach (Finset.Icc 1 N) (fun k ↦ f k.toPNat')

private lemma tendsto_sum_Icc_pnat {E : Type*} [NormedAddCommGroup E]
    {f : ℕ+ → E} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, f k.toPNat') atTop (𝓝 (∑' k : ℕ+, f k)) := by
  refine (hf.hasSum.comp tendsto_pnatIccFinset).congr fun N ↦ ?_
  simp only [Function.comp_apply, sum_pnatIccFinset]

private lemma sum_Icc_neg_erase_zero_gp {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, f k =
      ∑ k ∈ Finset.Icc 1 N, (f (k : ℤ) + f (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ (Finset.Icc (-(N : ℤ)) N).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc, ne_eq, not_and]; omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc, ne_eq, not_or]; omega
    have h_eq : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ)).erase 0 =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0)) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]; omega
    rw [h_eq, Finset.sum_insert h2, Finset.sum_insert h1, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]; abel

private def nzIntIccFinset (N : ℕ) : Finset NzInt :=
  ((Finset.Icc (-(N : ℤ)) N).erase 0).subtype (fun k : ℤ ↦ k ≠ 0)

private lemma tendsto_nzIntIccFinset : Tendsto nzIntIccFinset atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨(s.image (fun k : NzInt ↦ k.1.natAbs)).sup id, fun N hN k hk ↦ ?_⟩
  have hle : k.1.natAbs ≤ (s.image (fun j : NzInt ↦ j.1.natAbs)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hk)
  have hleN : (k.1.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hle.trans hN
  rw [← Int.abs_eq_natAbs] at hleN
  simp only [nzIntIccFinset, Finset.mem_subtype, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨k.2, abs_le.mp hleN⟩

private lemma sum_nzIntIccFinset {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∑ k ∈ nzIntIccFinset N, f k.1 = ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, f k := by
  refine Finset.sum_nbij' (fun k : NzInt ↦ k.1)
    (fun k : ℤ ↦ if hk : k = 0 then ⟨1, one_ne_zero⟩ else ⟨k, hk⟩)
    (fun k hk ↦ by simpa [nzIntIccFinset] using hk)
    (fun k hk ↦ by
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simpa [hk0, nzIntIccFinset] using hk)
    (fun k _ ↦ by simp [k.2])
    (fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
    (fun _ _ ↦ rfl)

end SharedHelpers

section ContinuityAndPeriodicity

private lemma isAbsSummableCoeff_of_rpow_mul_kappa {Δ : ℝ} {ω : GaussOmega}
    (hsum : Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|)) :
    IsAbsSummableCoeff (fun k : ℤ ↦ ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ)) := by
  rw [isAbsSummableCoeff_def]
  refine hsum.congr fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, kappaInt_coe,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]

private lemma tendstoUniformly_gaussProcess_of_summable (n : ℤ → ℤ) (Δ : ℝ) {ω : GaussOmega}
    (hsum : Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|)) :
    let c : ℤ → ℂ := fun k ↦ ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ)
    TendstoUniformly
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
      (fourierSeries n c) atTop ∧
      (∀ t : ℝ, gaussProcess n Δ t ω = fourierSeries n c t) := by
  intro c
  have hc : IsAbsSummableCoeff c := isAbsSummableCoeff_of_rpow_mul_kappa hsum
  have htu_finset :
      TendstoUniformly
        (fun s : Finset NzInt ↦ fun t : ℝ ↦ ∑ k ∈ s, c k * Complex.exp (Complex.I * t * n k))
        (fourierSeries n c) atTop := by
    refine tendstoUniformly_tsum hc fun k t ↦ ?_
    rw [norm_mul, show Complex.I * (t : ℂ) * (n k : ℂ) =
      Complex.I * ((t * n k : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have htu :
      TendstoUniformly
        (fun N : ℕ ↦ fun t : ℝ ↦
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
            ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
        (fourierSeries n c) atTop := by
    have hcomp : TendstoUniformly
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ nzIntIccFinset N, c k * Complex.exp (Complex.I * t * n k))
        (fourierSeries n c) atTop :=
      fun u hu ↦ tendsto_nzIntIccFinset.eventually (htu_finset u hu)
    have heq_fn :
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ nzIntIccFinset N, c k * Complex.exp (Complex.I * t * n k)) =
        (fun N : ℕ ↦ fun t : ℝ ↦
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
            ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) *
              Complex.exp (Complex.I * t * n k)) := by
      ext N t
      exact sum_nzIntIccFinset (fun k ↦ c k * Complex.exp (Complex.I * t * n k)) N
    rwa [← heq_fn]
  refine ⟨htu, fun t ↦ ?_⟩
  rw [gaussProcess_def]
  exact (htu.tendsto_at t).limUnder_eq

/-- For `Δ > 1`, the symmetric partial sums of `gaussProcess n Δ · ω` converge uniformly on `ℝ`
to `gaussProcess n Δ · ω` almost surely under `gaussMeasure`. -/
theorem ae_tendstoUniformly_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure,
      TendstoUniformly
        (fun N : ℕ ↦ fun t : ℝ ↦
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
            ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
        (fun t : ℝ ↦ gaussProcess n Δ t ω) atTop := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨htu, heq⟩ := tendstoUniformly_gaussProcess_of_summable n Δ hω
  have hfun : (fun t : ℝ ↦ gaussProcess n Δ t ω) = fourierSeries n _ := funext heq
  rwa [hfun]

/-- For `Δ > 1`, almost every sample path `t ↦ gaussProcess n Δ t ω` is continuous on `ℝ`. -/
theorem ae_continuous_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, Continuous (fun t : ℝ ↦ gaussProcess n Δ t ω) := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨_, heq⟩ := tendstoUniformly_gaussProcess_of_summable n Δ hω
  have hcont := continuous_fourierSeries (isAbsSummableCoeff_of_rpow_mul_kappa hω) n
  exact hcont.congr fun t ↦ (heq t).symm

/-- For `Δ > 1`, almost every sample path `t ↦ gaussProcess n Δ t ω` is `2 * π`-periodic on `ℝ`. -/
theorem ae_periodic_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, Function.Periodic (fun t : ℝ ↦ gaussProcess n Δ t ω) (2 * Real.pi) := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨_, heq⟩ := tendstoUniformly_gaussProcess_of_summable n Δ hω
  intro t
  dsimp only
  rw [heq, heq]
  exact periodic_fourierSeries n _ t

private lemma realGauss_summable_bound {Δ : ℝ} {ω : GaussOmega}
    (hsum : Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|)) :
    Summable (fun k : ℕ+ ↦
      Real.sqrt 2 * ((k : ℝ) ^ (-Δ) * (|kappa (posNz k) ω| + |kappa (negNz k) ω|))) := by
  have hpos : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-Δ) * |kappa (posNz k) ω|) := by
    have hinj : Function.Injective posNz := fun a b hab ↦ by
      have h1 : (a : ℤ) = (b : ℤ) := congrArg Subtype.val hab
      exact PNat.coe_injective (by exact_mod_cast h1)
    refine (hsum.comp_injective hinj).congr fun k ↦ ?_
    simp only [Function.comp_apply, posNz_coe, Int.cast_natCast, Nat.abs_cast]
  have hneg : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-Δ) * |kappa (negNz k) ω|) := by
    have hinj : Function.Injective negNz := fun a b hab ↦ by
      have h1 : -(a : ℤ) = -(b : ℤ) := congrArg Subtype.val hab
      exact PNat.coe_injective (by exact_mod_cast neg_inj.mp h1)
    refine (hsum.comp_injective hinj).congr fun k ↦ ?_
    simp only [Function.comp_apply, negNz_coe, Int.cast_neg, Int.cast_natCast, abs_neg,
      Nat.abs_cast]
  refine ((hpos.add hneg).const_smul (Real.sqrt 2)).congr fun k ↦ ?_
  simp only [smul_eq_mul]
  ring

private lemma tendstoUniformly_realGaussProcess_of_summable (n : ℤ → ℤ) (Δ : ℝ) {ω : GaussOmega}
    (hsum : Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|)) :
    let F : ℝ → ℝ := fun t ↦ ∑' k : ℕ+,
      Real.sqrt 2 * ((k : ℝ) ^ (-Δ) *
        (kappa (posNz k) ω * Real.cos (n k * t) + kappa (negNz k) ω * Real.sin (n k * t)))
    TendstoUniformly
      (fun N : ℕ ↦ fun t : ℝ ↦ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
      F atTop ∧
      (∀ t : ℝ, realGaussProcess n Δ t ω = F t) ∧
      Continuous F ∧ Function.Periodic F (2 * Real.pi) := by
  intro F
  let term : ℕ+ → ℝ → ℝ := fun k t ↦
    Real.sqrt 2 * ((k : ℝ) ^ (-Δ) *
      (kappa (posNz k) ω * Real.cos (n k * t) + kappa (negNz k) ω * Real.sin (n k * t)))
  let u : ℕ+ → ℝ := fun k ↦
    Real.sqrt 2 * ((k : ℝ) ^ (-Δ) * (|kappa (posNz k) ω| + |kappa (negNz k) ω|))
  have hu : Summable u := realGauss_summable_bound hsum
  have hterm_le : ∀ k : ℕ+, ∀ t : ℝ, ‖term k t‖ ≤ u k := fun k t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.sqrt_nonneg 2)
    calc |kappa (posNz k) ω * Real.cos (n k * t) + kappa (negNz k) ω * Real.sin (n k * t)|
        ≤ |kappa (posNz k) ω * Real.cos (n k * t)| +
            |kappa (negNz k) ω * Real.sin (n k * t)| := abs_add_le _ _
      _ = |kappa (posNz k) ω| * |Real.cos (n k * t)| +
            |kappa (negNz k) ω| * |Real.sin (n k * t)| := by rw [abs_mul, abs_mul]
      _ ≤ |kappa (posNz k) ω| * 1 + |kappa (negNz k) ω| * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |kappa (posNz k) ω| + |kappa (negNz k) ω| := by ring
  have htu_fin : TendstoUniformly
      (fun s : Finset ℕ+ ↦ fun t : ℝ ↦ ∑ k ∈ s, term k t) F atTop :=
    tendstoUniformly_tsum hu hterm_le
  have htu : TendstoUniformly
      (fun N : ℕ ↦ fun t : ℝ ↦ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
      F atTop := by
    have hcomp : TendstoUniformly
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ pnatIccFinset N, term k t) F atTop :=
      fun v hv ↦ tendsto_pnatIccFinset.eventually (htu_fin v hv)
    have heq_fn :
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ pnatIccFinset N, term k t) =
        (fun N : ℕ ↦ fun t : ℝ ↦ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) +
           kappaInt (-(k : ℤ)) ω * Real.sin (n k * t))) := by
      ext N t
      rw [sum_pnatIccFinset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos_gp hk_pos
      have hpos : kappaInt (k : ℤ) ω = kappa (posNz k.toPNat') ω := by
        rw [show (k : ℤ) = ((posNz k.toPNat' : NzInt) : ℤ) by simp [hkn], kappaInt_coe]
      have hneg : kappaInt (-(k : ℤ)) ω = kappa (negNz k.toPNat') ω := by
        rw [show -(k : ℤ) = ((negNz k.toPNat' : NzInt) : ℤ) by simp [hkn], kappaInt_coe]
      dsimp only [term]
      rw [hpos, hneg, hkn]
    rwa [← heq_fn]
  have heq : ∀ t : ℝ, realGaussProcess n Δ t ω = F t := fun t ↦ by
    have hlim_sub : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
        atTop (𝓝 (F t / Real.sqrt 2)) := by
      have hmul := (htu.tendsto_at t).const_mul (Real.sqrt 2)⁻¹
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      rw [show (Real.sqrt 2)⁻¹ * F t = F t / Real.sqrt 2 by ring] at hmul
      refine hmul.congr fun N ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hsq2, one_mul]
    rw [realGaussProcess_def, hlim_sub.limUnder_eq, mul_div_cancel₀ _ (by positivity)]
  have hcont : Continuous F :=
    continuous_tsum (fun k ↦ by fun_prop) hu hterm_le
  have hper : Function.Periodic F (2 * Real.pi) := fun t ↦ by
    refine tsum_congr fun k ↦ ?_
    have harg : (n (k : ℤ) : ℝ) * (t + 2 * Real.pi) =
        (n (k : ℤ) : ℝ) * t + (n (k : ℤ) : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨htu, heq, hcont, hper⟩

/-- For `Δ > 1`, the partial sums of `realGaussProcess n Δ · ω` converge uniformly on `ℝ`
to `realGaussProcess n Δ · ω` almost surely under `gaussMeasure`. -/
theorem ae_tendstoUniformly_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure,
      TendstoUniformly
        (fun N : ℕ ↦ fun t : ℝ ↦ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
          (k : ℝ) ^ (-Δ) *
            (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
        (fun t : ℝ ↦ realGaussProcess n Δ t ω) atTop := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨htu, heq, _, _⟩ := tendstoUniformly_realGaussProcess_of_summable n Δ hω
  have hfun : (fun t : ℝ ↦ realGaussProcess n Δ t ω) = _ := funext heq
  rwa [hfun]

/-- For `Δ > 1`, almost every sample path `t ↦ realGaussProcess n Δ t ω` is continuous on `ℝ`. -/
theorem ae_continuous_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, Continuous (fun t : ℝ ↦ realGaussProcess n Δ t ω) := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨_, heq, hcont, _⟩ := tendstoUniformly_realGaussProcess_of_summable n Δ hω
  exact hcont.congr fun t ↦ (heq t).symm

/-- For `Δ > 1`, almost every sample path `t ↦ realGaussProcess n Δ t ω` is `2 * π`-periodic on
`ℝ`. -/
theorem ae_periodic_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure,
      Function.Periodic (fun t : ℝ ↦ realGaussProcess n Δ t ω) (2 * Real.pi) := by
  filter_upwards [ae_summable_rpow_mul_kappa hΔ] with ω hω
  obtain ⟨_, heq, _, hper⟩ := tendstoUniformly_realGaussProcess_of_summable n Δ hω
  intro t
  dsimp only
  rw [heq, heq]
  exact hper t

end ContinuityAndPeriodicity

section StationarityAndCovariance

/-- Stationary cosine covariance function
`r(t) = 2 * ∑'_{k : ℕ+} k^{-2Δ} cos(n(k) t)` associated with frequencies `n : ℕ+ → ℤ`
and exponent `Δ : ℝ`. -/
def stationaryCosCov (n : ℕ+ → ℤ) (Δ : ℝ) (t : ℝ) : ℝ :=
  2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t)

/-- Definitional formula for `stationaryCosCov`. -/
theorem stationaryCosCov_def (n : ℕ+ → ℤ) (Δ : ℝ) :
    stationaryCosCov n Δ =
      fun t : ℝ ↦ 2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t) :=
  rfl

/-- Pointwise evaluation formula for `stationaryCosCov`. -/
@[simp, grind =]
theorem stationaryCosCov_apply (n : ℕ+ → ℤ) (Δ : ℝ) (t : ℝ) :
    stationaryCosCov n Δ t =
      2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t) :=
  rfl

/-- `stationaryCosCov n Δ` is an even function of `t`. -/
theorem stationaryCosCov_neg (n : ℕ+ → ℤ) (Δ : ℝ) (t : ℝ) :
    stationaryCosCov n Δ (-t) = stationaryCosCov n Δ t := by
  simp only [stationaryCosCov_apply, mul_neg, Real.cos_neg]

/-- `stationaryCosCov n Δ` is `2 * π`-periodic on `ℝ`. -/
theorem periodic_stationaryCosCov (n : ℕ+ → ℤ) (Δ : ℝ) :
    Function.Periodic (stationaryCosCov n Δ) (2 * Real.pi) := fun t ↦ by
  simp only [stationaryCosCov_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have harg : (n k : ℝ) * (t + 2 * Real.pi) =
      (n k : ℝ) * t + (n k : ℤ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma summable_pnat_rpow_neg_two_mul_gp {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ)) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  exact hnat.subtype (fun k : ℕ ↦ 0 < k)

/-- For `Δ > 1 / 2`, `stationaryCosCov n Δ` is continuous on `ℝ`. -/
theorem continuous_stationaryCosCov (n : ℕ+ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Continuous (stationaryCosCov n Δ) := by
  rw [stationaryCosCov_def]
  refine continuous_const.mul (continuous_tsum (fun k ↦ by fun_prop)
    (summable_pnat_rpow_neg_two_mul_gp hΔ) fun k t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.abs_cos_le_one _)

/-- For `Δ > 1 / 2`, `stationaryCosCov n Δ` has bounded range on `ℝ`. -/
theorem isBounded_range_stationaryCosCov (n : ℕ+ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Bornology.IsBounded (Set.range (fun t : ℝ ↦ (stationaryCosCov n Δ t : ℂ))) := by
  have hper : Function.Periodic (fun t : ℝ ↦ (stationaryCosCov n Δ t : ℂ)) (2 * Real.pi) := by
    intro t; dsimp only; rw [periodic_stationaryCosCov n Δ t]
  have hcont : Continuous (fun t : ℝ ↦ (stationaryCosCov n Δ t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_stationaryCosCov n hΔ)
  exact isBounded_range_of_periodic_continuous hper hcont

/-- Canonical odd superlacunar frequency sequence on `ℤ` sending `k ≠ 0` to
`sign(k) * 2 ^ (2 ^ |k|)` (and `0` to `0`). -/
def superlacunarSignedFreq (k : ℤ) : ℤ :=
  if k = 0 then 0 else Int.sign k * (superlacunarNatFreq k.natAbs : ℤ)

/-- Unfolding lemma for `superlacunarSignedFreq`. -/
theorem superlacunarSignedFreq_def (k : ℤ) :
    superlacunarSignedFreq k =
      if k = 0 then 0 else Int.sign k * (superlacunarNatFreq k.natAbs : ℤ) :=
  rfl

@[simp]
theorem superlacunarSignedFreq_pos (k : ℕ+) :
    superlacunarSignedFreq (k : ℤ) = (superlacunarNatFreq (k : ℕ) : ℤ) := by
  have hs : Int.sign (k : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (Int.natCast_pos.mpr k.pos)
  simp [superlacunarSignedFreq, hs]

@[simp]
theorem superlacunarSignedFreq_neg (k : ℕ+) :
    superlacunarSignedFreq (-(k : ℤ)) = -(superlacunarNatFreq (k : ℕ) : ℤ) := by
  have hk0 : -(k : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)
  have hs : Int.sign (-(k : ℤ)) = -1 :=
    Int.sign_eq_neg_one_iff_neg.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr k.pos))
  simp [superlacunarSignedFreq, hk0, hs]

private lemma two_le_superlacunarNatFreq_of_pos {m : ℕ} (hm : 0 < m) :
    2 ≤ superlacunarNatFreq m := by
  rw [superlacunarNatFreq_def]
  have h1 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `superlacunarSignedFreq` is a strict frequency sequence. -/
theorem isStrictFreqSeq_superlacunarSignedFreq : IsStrictFreqSeq superlacunarSignedFreq := by
  have h1 : superlacunarSignedFreq 1 = 4 := by
    rw [superlacunarSignedFreq_def, superlacunarNatFreq_def]; norm_num
  have hm1 : superlacunarSignedFreq (-1) = -4 := by
    rw [superlacunarSignedFreq_def, superlacunarNatFreq_def]; norm_num
  refine ⟨by rw [h1]; norm_num, by rw [hm1]; norm_num, ?_, ?_⟩
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk10 : k + 1 ≠ 0 := by omega
    have hs1 : Int.sign k = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hs2 : Int.sign (k + 1) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hnat_eq : (k + 1).natAbs = k.natAbs + 1 := by omega
    have hge2 : 2 ≤ superlacunarNatFreq k.natAbs := two_le_superlacunarNatFreq_of_pos (by omega)
    have hsq : superlacunarNatFreq (k.natAbs + 1) = superlacunarNatFreq k.natAbs ^ 2 :=
      superlacunarNatFreq_succ k.natAbs
    have hstep : superlacunarNatFreq k.natAbs + 1 ≤ superlacunarNatFreq (k.natAbs + 1) := by
      rw [hsq]; nlinarith
    simp only [superlacunarSignedFreq, hk0, ↓reduceIte, hk10, hs1, hs2, one_mul, hnat_eq]
    exact_mod_cast hstep
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk10 : k - 1 ≠ 0 := by omega
    have hs1 : Int.sign k = -1 := Int.sign_eq_neg_one_iff_neg.mpr hk
    have hs2 : Int.sign (k - 1) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
    have hnat_eq : (k - 1).natAbs = k.natAbs + 1 := by omega
    have hge2 : 2 ≤ superlacunarNatFreq k.natAbs := two_le_superlacunarNatFreq_of_pos (by omega)
    have hsq : superlacunarNatFreq (k.natAbs + 1) = superlacunarNatFreq k.natAbs ^ 2 :=
      superlacunarNatFreq_succ k.natAbs
    have hstep : superlacunarNatFreq k.natAbs + 1 ≤ superlacunarNatFreq (k.natAbs + 1) := by
      rw [hsq]; nlinarith
    simp only [superlacunarSignedFreq, hk0, ↓reduceIte, hk10, hs1, hs2, neg_one_mul, hnat_eq]
    omega

/-- `superlacunarSignedFreq` is a superlacunar frequency sequence. -/
theorem isSuperlacunarFreqSeq_superlacunarSignedFreq :
    IsSuperlacunarFreqSeq superlacunarSignedFreq := by
  refine ⟨isStrictFreqSeq_superlacunarSignedFreq.isAdmFreqSeq, ?_, ?_⟩
  · have h_eq : (fun k : ℕ ↦ (superlacunarSignedFreq ((k : ℤ) + 2) : ℝ) /
        (superlacunarSignedFreq ((k : ℤ) + 1) : ℝ)) =
        fun k : ℕ ↦ superlacunarFreqReal (k + 1) := by
      ext k
      have hk1 : (k : ℤ) + 1 ≠ 0 := by omega
      have hk2 : (k : ℤ) + 2 ≠ 0 := by omega
      have hs1 : Int.sign ((k : ℤ) + 1) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
      have hs2 : Int.sign ((k : ℤ) + 2) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
      have ha1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      have ha2 : ((k : ℤ) + 2).natAbs = k + 2 := by omega
      simp only [superlacunarSignedFreq, hk1, hk2, ↓reduceIte, hs1, hs2, one_mul, ha1, ha2,
        Int.cast_natCast]
      rw [← superlacunarFreqReal_eq_natCast, ← superlacunarFreqReal_eq_natCast,
        superlacunarFreqReal_succ, sq, mul_div_cancel_left₀ _ (superlacunarFreqReal_ne_zero _)]
    rw [h_eq, tendsto_atTop_atTop]
    intro b
    obtain ⟨k₀, _, hk₀⟩ := exists_superlacunarFreqReal_ge b
    exact ⟨k₀, fun k hk ↦ hk₀.trans (superlacunarFreqReal_mono (by omega))⟩
  · have h_eq : (fun k : ℕ ↦ |(superlacunarSignedFreq (-(k + 2 : ℤ)) : ℝ)| /
        |(superlacunarSignedFreq (-(k + 1 : ℤ)) : ℝ)|) =
        fun k : ℕ ↦ superlacunarFreqReal (k + 1) := by
      ext k
      have hk1 : -(k + 1 : ℤ) ≠ 0 := by omega
      have hk2 : -(k + 2 : ℤ) ≠ 0 := by omega
      have hs1 : Int.sign (-(k + 1 : ℤ)) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
      have hs2 : Int.sign (-(k + 2 : ℤ)) = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
      have ha1 : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
      have ha2 : (-(k + 2 : ℤ)).natAbs = k + 2 := by omega
      simp only [superlacunarSignedFreq, hk1, hk2, ↓reduceIte, hs1, hs2, neg_one_mul, ha1, ha2,
        Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      rw [← superlacunarFreqReal_eq_natCast, ← superlacunarFreqReal_eq_natCast,
        superlacunarFreqReal_succ, sq, mul_div_cancel_left₀ _ (superlacunarFreqReal_ne_zero _)]
    rw [h_eq, tendsto_atTop_atTop]
    intro b
    obtain ⟨k₀, _, hk₀⟩ := exists_superlacunarFreqReal_ge b
    exact ⟨k₀, fun k hk ↦ hk₀.trans (superlacunarFreqReal_mono (by omega))⟩

/-- Superlacunar stationary cosine covariance `r(t) = 2 * ∑'_{k=1}^∞ k^{-2Δ} cos(2^{2^k} t)`. -/
def superlacunarCov (Δ : ℝ) (t : ℝ) : ℝ :=
  stationaryCosCov (fun k : ℕ+ ↦ (superlacunarNatFreq (k : ℕ) : ℤ)) Δ t

/-- Definitional formula for `superlacunarCov`. -/
theorem superlacunarCov_def (Δ : ℝ) :
    superlacunarCov Δ =
      fun t : ℝ ↦ 2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * t) :=
  rfl

/-- Pointwise evaluation formula for `superlacunarCov`. -/
@[simp, grind =]
theorem superlacunarCov_apply (Δ : ℝ) (t : ℝ) :
    superlacunarCov Δ t =
      2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * t) :=
  rfl

private lemma measurable_kappaInt (k : ℤ) : Measurable (kappaInt k) := by
  by_cases hk : k = 0
  · subst hk
    rw [show kappaInt 0 = fun _ ↦ (0 : ℝ) from funext kappaInt_zero]
    exact measurable_const
  · rw [show kappaInt k = kappa ⟨k, hk⟩ from funext (kappaInt_of_ne_zero hk)]
    exact measurable_kappa ⟨k, hk⟩

/-- For every `n : ℤ → ℤ`, `Δ : ℝ`, and `t : ℝ`, `gaussProcess n Δ t` is measurable on
`GaussOmega`. -/
@[fun_prop]
lemma measurable_gaussProcess (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) : Measurable (gaussProcess n Δ t) := by
  rw [show gaussProcess n Δ t = fun ω ↦ limUnder atTop (fun N : ℕ ↦
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
    from funext (gaussProcess_def n Δ t)]
  refine (StronglyMeasurable.limUnder fun N ↦ ?_).measurable
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  have hm : Measurable (fun ω : GaussOmega ↦
      ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k)) :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_kappaInt k))).mul
      measurable_const
  exact hm.stronglyMeasurable

/-- For every `n : ℤ → ℤ`, `Δ : ℝ`, and `t : ℝ`, `realGaussProcess n Δ t` is measurable on
`GaussOmega`. -/
@[fun_prop]
lemma measurable_realGaussProcess (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) :
    Measurable (realGaussProcess n Δ t) := by
  rw [show realGaussProcess n Δ t = fun ω ↦ Real.sqrt 2 * limUnder atTop (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) +
           kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
    from funext (realGaussProcess_def n Δ t)]
  refine measurable_const.mul (StronglyMeasurable.limUnder fun N ↦ ?_).measurable
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  have hm : Measurable (fun ω : GaussOmega ↦
      (k : ℝ) ^ (-Δ) *
        (kappaInt (k : ℤ) ω * Real.cos (n k * t) +
         kappaInt (-(k : ℤ)) ω * Real.sin (n k * t))) :=
    measurable_const.mul
      (((measurable_kappaInt (k : ℤ)).mul measurable_const).add
        ((measurable_kappaInt (-(k : ℤ))).mul measurable_const))
  exact hm.stronglyMeasurable

private lemma memLp_kappaInt (k : ℤ) : MemLp (kappaInt k) 2 gaussMeasure := by
  by_cases hk : k = 0
  · subst hk
    rw [show kappaInt 0 = fun _ ↦ (0 : ℝ) from funext kappaInt_zero]
    exact memLp_const 0
  · rw [show kappaInt k = kappa ⟨k, hk⟩ from funext (kappaInt_of_ne_zero hk)]
    exact memLp_kappa ⟨k, hk⟩

private lemma integrable_kappaInt (k : ℤ) : Integrable (kappaInt k) gaussMeasure :=
  (memLp_kappaInt k).integrable one_le_two

private lemma integral_kappaInt_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ ω, kappaInt k ω ∂gaussMeasure = 0 := by
  rw [show (fun ω ↦ kappaInt k ω) = kappa ⟨k, hk⟩ from funext (kappaInt_of_ne_zero hk)]
  exact integral_kappa_eq_zero ⟨k, hk⟩

private lemma integral_kappaInt_mul_kappaInt {j k : ℤ} (hj : j ≠ 0) (hk : k ≠ 0) :
    ∫ ω, kappaInt j ω * kappaInt k ω ∂gaussMeasure = if j = k then 1 else 0 := by
  simp_rw [kappaInt_of_ne_zero hj, kappaInt_of_ne_zero hk]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, ← sq]; exact integral_kappa_sq_eq_one ⟨j, hj⟩
  · have hne : (⟨j, hj⟩ : NzInt) ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Subtype.val h)
    have hmul := (iIndepFun_kappa.indepFun hne).integral_mul_eq_mul_integral
      (measurable_kappa _).aestronglyMeasurable (measurable_kappa _).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul, integral_kappa_eq_zero, integral_kappa_eq_zero, mul_zero, ite_eq_right]
    exact fun heq ↦ absurd heq hjk

private lemma integral_sum_mul_kappaInt_real (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0)
    (a b : ℤ → ℝ) :
    ∫ ω, (∑ j ∈ S, a j * kappaInt j ω) * (∑ k ∈ S, b k * kappaInt k ω) ∂gaussMeasure =
      ∑ k ∈ S, a k * b k := by
  have hprod : (fun ω ↦ (∑ j ∈ S, a j * kappaInt j ω) * (∑ k ∈ S, b k * kappaInt k ω)) =
      fun ω ↦ ∑ j ∈ S, ∑ k ∈ S, (a j * b k) * (kappaInt j ω * kappaInt k ω) := by
    ext ω; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod]
  have hint_jk : ∀ j ∈ S, ∀ k ∈ S,
      Integrable (fun ω ↦ (a j * b k) * (kappaInt j ω * kappaInt k ω)) gaussMeasure :=
    fun j _ k _ ↦ ((memLp_kappaInt j).integrable_mul (memLp_kappaInt k)).const_mul _
  rw [integral_finsetSum S fun j hj ↦ integrable_finsetSum S fun k hk ↦ hint_jk j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S fun k hk ↦ hint_jk j hj k hk]
  have h_each : ∀ k ∈ S,
      ∫ ω, (a j * b k) * (kappaInt j ω * kappaInt k ω) ∂gaussMeasure =
        (a j * b k) * (if j = k then 1 else 0) := fun k hk ↦ by
    rw [integral_const_mul, integral_kappaInt_mul_kappaInt (hS j hj) (hS k hk)]
  rw [Finset.sum_congr rfl h_each, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj.symm]
  · intro hjS; exact False.elim (hjS hj)

private lemma integral_sum_mul_star_kappaInt_complex (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0)
    (a b : ℤ → ℂ) :
    ∫ ω, (∑ j ∈ S, a j * (kappaInt j ω : ℂ)) *
        star (∑ k ∈ S, b k * (kappaInt k ω : ℂ)) ∂gaussMeasure =
      ∑ k ∈ S, a k * star (b k) := by
  have hprod : (fun ω ↦ (∑ j ∈ S, a j * (kappaInt j ω : ℂ)) *
        star (∑ k ∈ S, b k * (kappaInt k ω : ℂ))) =
      fun ω ↦ ∑ j ∈ S, ∑ k ∈ S,
        (a j * star (b k)) * ((kappaInt j ω * kappaInt k ω : ℝ) : ℂ) := by
    ext ω; rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hprod]
  have hint_jk : ∀ j ∈ S, ∀ k ∈ S,
      Integrable (fun ω ↦ (a j * star (b k)) * ((kappaInt j ω * kappaInt k ω : ℝ) : ℂ))
        gaussMeasure :=
    fun j _ k _ ↦ ((memLp_kappaInt j).integrable_mul (memLp_kappaInt k)).ofReal.const_mul _
  rw [integral_finsetSum S fun j hj ↦ integrable_finsetSum S fun k hk ↦ hint_jk j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S fun k hk ↦ hint_jk j hj k hk]
  have h_each : ∀ k ∈ S,
      ∫ ω, (a j * star (b k)) * ((kappaInt j ω * kappaInt k ω : ℝ) : ℂ) ∂gaussMeasure =
        (a j * star (b k)) * (if j = k then 1 else 0) := by
    intro k hk
    rw [integral_const_mul, integral_complex_ofReal,
      integral_kappaInt_mul_kappaInt (hS j hj) (hS k hk)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h_each, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj.symm]
  · intro hjS; exact False.elim (hjS hj)

private lemma memLp_sum_kappaInt_complex (S : Finset ℤ) (a : ℤ → ℂ) :
    MemLp (fun ω ↦ ∑ k ∈ S, a k * (kappaInt k ω : ℂ)) 2 gaussMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact memLp_const 0
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact ((Complex.ofRealCLM.comp_memLp' (memLp_kappaInt k)).const_mul (a k)).add ih

private lemma memLp_sum_kappaInt_real (S : Finset ℤ) (a : ℤ → ℝ) :
    MemLp (fun ω ↦ ∑ k ∈ S, a k * kappaInt k ω) 2 gaussMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact memLp_const 0
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact ((memLp_kappaInt k).const_mul (a k)).add ih

private def gpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) : ℂ :=
  ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
    ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k)

private def rgpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) : ℝ :=
  Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
    (k : ℝ) ^ (-Δ) *
      (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t))

private lemma measurable_gpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) :
    Measurable (gpPartialSum n Δ t N) := by
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_kappaInt k))).mul measurable_const

private lemma measurable_rgpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) :
    Measurable (rgpPartialSum n Δ t N) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact measurable_const.mul
    (((measurable_kappaInt (k : ℤ)).mul measurable_const).add
      ((measurable_kappaInt (-(k : ℤ))).mul measurable_const))

private lemma gpPartialSum_eq_sym_sum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) :
    gpPartialSum n Δ t N ω =
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        (((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * n k)) *
          (kappaInt k ω : ℂ) :=
  Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_Icc_pos_neg_ite_real {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M)
    (P : ℤ → M) (hpos : ∀ k : ℕ, 0 < k → P (k : ℤ) + P (-(k : ℤ)) = f k) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, P k = ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [sum_Icc_neg_erase_zero_gp]
  exact Finset.sum_congr rfl fun k hk ↦ hpos k (Finset.mem_Icc.mp hk).1

private lemma rgpPartialSum_eq_sym_sum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) :
    rgpPartialSum n Δ t N ω =
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        (if 0 < k then Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.cos (n k * t)
         else Real.sqrt 2 * (-k : ℝ) ^ (-Δ) * Real.sin (n (-k) * t)) * kappaInt k ω := by
  rw [rgpPartialSum, Finset.mul_sum]
  symm
  refine sum_Icc_pos_neg_ite_real N _ _ fun k hk ↦ ?_
  simp only [show (0 : ℤ) < (k : ℤ) by omega, show ¬ (0 : ℤ) < -(k : ℤ) by omega, ↓reduceIte,
    Int.cast_neg, Int.cast_natCast, neg_neg]
  ring

private lemma memLp_gpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) :
    MemLp (gpPartialSum n Δ t N) 2 gaussMeasure := by
  rw [show gpPartialSum n Δ t N = _ from funext (gpPartialSum_eq_sym_sum n Δ t N)]
  exact memLp_sum_kappaInt_complex _ _

private lemma memLp_rgpPartialSum (n : ℤ → ℤ) (Δ t : ℝ) (N : ℕ) :
    MemLp (rgpPartialSum n Δ t N) 2 gaussMeasure := by
  rw [show rgpPartialSum n Δ t N = _ from funext (rgpPartialSum_eq_sym_sum n Δ t N)]
  exact memLp_sum_kappaInt_real _ _

private lemma sum_Icc_tail_le_tsum {Δ : ℝ} (hΔ : 1 / 2 < Δ) (M N : ℕ) :
    ∑ k ∈ Finset.Icc (M + 1) N, (k : ℝ) ^ (-2 * Δ) ≤
      ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ) := by
  let e : {k : ℕ // k ∈ Finset.Icc (M + 1) N} → {k : ℕ+ // M < (k : ℕ)} := fun k ↦
    ⟨k.1.toPNat', by
      have hk1 : M + 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      change M < (k.1.toPNat' : ℕ)
      rw [coe_toPNat'_of_pos_gp (by omega)]; omega⟩
  have he_inj : Function.Injective e := fun a b hab ↦ by
    have ha : 0 < a.1 := by have := (Finset.mem_Icc.mp a.2).1; omega
    have hb : 0 < b.1 := by have := (Finset.mem_Icc.mp b.2).1; omega
    have h1 : (a.1.toPNat' : ℕ) = (b.1.toPNat' : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) hab
    rw [coe_toPNat'_of_pos_gp ha, coe_toPNat'_of_pos_gp hb] at h1
    exact Subtype.ext h1
  have hs_tail : Summable (fun k : {k : ℕ+ // M < (k : ℕ)} ↦ (k.1 : ℝ) ^ (-2 * Δ)) :=
    (summable_pnat_rpow_neg_two_mul_gp hΔ).subtype _
  have hsum_fin : ∑ k ∈ Finset.Icc (M + 1) N, (k : ℝ) ^ (-2 * Δ) =
      ∑ k ∈ Finset.univ.image e, (k.1 : ℝ) ^ (-2 * Δ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ he_inj h), ← Finset.sum_coe_sort (Finset.Icc (M + 1) N)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : 0 < k.1 := by have := (Finset.mem_Icc.mp k.2).1; omega
    simp [e, coe_toPNat'_of_pos_gp hk_pos]
  rw [hsum_fin]
  exact hs_tail.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma sdiff_sym_Icc_eq (M N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) N).erase 0) \ ((Finset.Icc (-(M : ℤ)) M).erase 0) =
      (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ -(k : ℤ)) := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc, not_and, not_le,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk0, hk_lo, hk_hi⟩, hk_out⟩
    have hM_lt : (M : ℤ) < |k| := by
      by_contra hle; push Not at hle
      have hbd := abs_le.mp hle
      exact absurd hbd.2 (not_le.mpr (hk_out hk0 hbd.1))
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · right; refine ⟨k.natAbs, ⟨?_, ?_⟩, ?_⟩
      · have : (M : ℤ) < -k := by rwa [abs_of_neg hneg] at hM_lt
        omega
      · omega
      · omega
    · left; refine ⟨k.natAbs, ⟨?_, ?_⟩, ?_⟩
      · have : (M : ℤ) < k := by rwa [abs_of_pos hpos] at hM_lt
        omega
      · omega
      · omega
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨⟨by omega, by omega, by omega⟩, fun _ _ ↦ by omega⟩
    · exact ⟨⟨by omega, by omega, by omega⟩, fun _ _ ↦ by omega⟩

private lemma disjoint_pos_neg_image (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    Disjoint (s.image (fun k : ℕ ↦ (k : ℤ))) (s.image (fun k : ℕ ↦ -(k : ℤ))) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_image] at hx hy
  obtain ⟨m₁, hm₁, rfl⟩ := hx
  obtain ⟨m₂, hm₂, heq⟩ := hy
  have h1 := hs m₁ hm₁
  have h2 := hs m₂ hm₂
  omega

private lemma integral_sq_norm_sub_gpPartialSum_le (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ)
    {M N : ℕ} (hMN : M ≤ N) :
    ∫ ω, ‖gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω‖ ^ 2 ∂gaussMeasure ≤
      2 * ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ) := by
  let S_M : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).erase 0
  let S_N : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
  let T : Finset ℤ := S_N \ S_M
  have hsub : S_M ⊆ S_N := Finset.erase_subset_erase 0 (Finset.Icc_subset_Icc (by omega) (by omega))
  have hT_nz : ∀ k ∈ T, k ≠ 0 := fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
  let a : ℤ → ℂ := fun k ↦ ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * n k)
  have hdiff : ∀ ω, gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω =
      ∑ k ∈ T, a k * (kappaInt k ω : ℂ) := fun ω ↦ by
    rw [gpPartialSum_eq_sym_sum, gpPartialSum_eq_sym_sum]
    change (∑ k ∈ S_N, a k * (kappaInt k ω : ℂ)) - ∑ k ∈ S_M, a k * (kappaInt k ω : ℂ) = _
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]; simp
  have hint_sq : Integrable (fun ω ↦ (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω) *
      star (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω)) gaussMeasure :=
    ((memLp_gpPartialSum n Δ t N).sub (memLp_gpPartialSum n Δ t M)).integrable_mul
      ((memLp_gpPartialSum n Δ t N).sub (memLp_gpPartialSum n Δ t M)).star
  have h_eq1 : ∫ ω, ‖gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω‖ ^ 2 ∂gaussMeasure =
      (∫ ω, (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω) *
        star (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω) ∂gaussMeasure).re := by
    simp_rw [hnorm_sq]
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_sq
  have h_eq2 : ∫ ω, (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω) *
      star (gpPartialSum n Δ t N ω - gpPartialSum n Δ t M ω) ∂gaussMeasure =
      ∑ k ∈ T, a k * star (a k) := by
    simp_rw [hdiff]; exact integral_sum_mul_star_kappaInt_complex T hT_nz a a
  have h_eq3 : (∑ k ∈ T, a k * star (a k)).re = ∑ k ∈ T, |(k : ℝ)| ^ (-2 * Δ) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hnorm_sq (a k)]
    have hnorm_a : ‖a k‖ = |(k : ℝ)| ^ (-Δ) := by
      dsimp only [a]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        show Complex.I * (t : ℂ) * (n k : ℂ) = Complex.I * ((t * n k : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [hnorm_a, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  rw [h_eq1, h_eq2, h_eq3]
  have hT_eq : T = (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ -(k : ℤ)) := sdiff_sym_Icc_eq M N
  have hdisj := disjoint_pos_neg_image (Finset.Icc (M + 1) N)
    fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega
  rw [hT_eq, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h ↦ Int.natCast_inj.mp h),
    Finset.sum_image (fun x _ y _ h ↦ Int.natCast_inj.mp (neg_inj.mp h))]
  simp only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast, ← two_mul]
  exact mul_le_mul_of_nonneg_left (sum_Icc_tail_le_tsum hΔ M N) zero_le_two

private lemma integral_sq_sub_rgpPartialSum_le (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ)
    {M N : ℕ} (hMN : M ≤ N) :
    ∫ ω, (rgpPartialSum n Δ t N ω - rgpPartialSum n Δ t M ω) ^ 2 ∂gaussMeasure ≤
      2 * ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ) := by
  let S_M : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).erase 0
  let S_N : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
  let T : Finset ℤ := S_N \ S_M
  have hsub : S_M ⊆ S_N := Finset.erase_subset_erase 0 (Finset.Icc_subset_Icc (by omega) (by omega))
  have hT_nz : ∀ k ∈ T, k ≠ 0 := fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
  let a : ℤ → ℝ := fun k ↦
    if 0 < k then Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.cos (n k * t)
    else Real.sqrt 2 * (-k : ℝ) ^ (-Δ) * Real.sin (n (-k) * t)
  have hdiff : ∀ ω, rgpPartialSum n Δ t N ω - rgpPartialSum n Δ t M ω =
      ∑ k ∈ T, a k * kappaInt k ω := fun ω ↦ by
    rw [rgpPartialSum_eq_sym_sum, rgpPartialSum_eq_sym_sum]
    change (∑ k ∈ S_N, a k * kappaInt k ω) - ∑ k ∈ S_M, a k * kappaInt k ω = _
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  rw [show (fun ω ↦ (rgpPartialSum n Δ t N ω - rgpPartialSum n Δ t M ω) ^ 2) =
      fun ω ↦ (∑ k ∈ T, a k * kappaInt k ω) * (∑ k ∈ T, a k * kappaInt k ω) from
    funext fun ω ↦ by rw [← sq, hdiff], integral_sum_mul_kappaInt_real T hT_nz a a]
  have hT_eq : T = (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.Icc (M + 1) N).image (fun k : ℕ ↦ -(k : ℤ)) := sdiff_sym_Icc_eq M N
  have hdisj := disjoint_pos_neg_image (Finset.Icc (M + 1) N)
    fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega
  rw [hT_eq, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h ↦ Int.natCast_inj.mp h),
    Finset.sum_image (fun x _ y _ h ↦ Int.natCast_inj.mp (neg_inj.mp h)),
    ← Finset.sum_add_distrib]
  have hsum_eq :
      ∑ x ∈ Finset.Icc (M + 1) N, (a (x : ℤ) * a (x : ℤ) + a (-(x : ℤ)) * a (-(x : ℤ))) =
        2 * ∑ x ∈ Finset.Icc (M + 1) N, (x : ℝ) ^ (-2 * Δ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    dsimp only [a]
    simp only [show (0 : ℤ) < (k : ℤ) by omega, show ¬ (0 : ℤ) < -(k : ℤ) by omega, ↓reduceIte,
      Int.cast_neg, Int.cast_natCast, neg_neg]
    rw [← sq, ← sq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hsq]
    calc 2 * (k : ℝ) ^ (-2 * Δ) * Real.cos (n (k : ℤ) * t) ^ 2 +
          2 * (k : ℝ) ^ (-2 * Δ) * Real.sin (n (k : ℤ) * t) ^ 2
        = 2 * (k : ℝ) ^ (-2 * Δ) *
            (Real.cos (n (k : ℤ) * t) ^ 2 + Real.sin (n (k : ℤ) * t) ^ 2) := by ring
      _ = 2 * (k : ℝ) ^ (-2 * Δ) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (sum_Icc_tail_le_tsum hΔ M N) zero_le_two

private lemma eLpNorm_sq_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E] {f : GaussOmega → E}
    (hf : MemLp f 2 gaussMeasure) :
    eLpNorm f 2 gaussMeasure = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂gaussMeasure)) := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) gaussMeasure :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h_nn : ∀ ω, 0 ≤ ‖f ω‖ ^ 2 := fun _ ↦ sq_nonneg _
  have heq : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂gaussMeasure) =
      ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂gaussMeasure) := by
    have h_fn : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (‖f ω‖ ^ 2) := by
      ext ω; rw [show (‖f ω‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = ‖f ω‖ₑ ^ (2 : ℕ) from by norm_cast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [h_fn, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h_nn)]
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, show (2 : ℝ≥0∞).toReal = 2 by norm_num, heq,
    Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg h_nn) (by norm_num)]

private lemma tendsto_tail_pnat_rpow {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Tendsto (fun M : ℕ ↦ 2 * ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ))
      atTop (𝓝 0) := by
  have hs := summable_pnat_rpow_neg_two_mul_gp hΔ
  have hcompl := tendsto_tsum_compl_atTop_zero (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ))
  have h_tend : Tendsto (fun M : ℕ ↦ ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hcompl ⊢
    intro ε hε
    obtain ⟨S, hS⟩ := hcompl ε hε
    let M₀ : ℕ := (S.image PNat.val).sup id
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hM_sub : ∀ k : ℕ+, M < (k : ℕ) → k ∉ S := fun k hk hkS ↦ by
      have hle : (k : ℕ) ≤ M₀ := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hkS)
      omega
    let ι : {k : ℕ+ // M < (k : ℕ)} → {k : ℕ+ // k ∉ S} := fun k ↦ ⟨k.1, hM_sub k.1 k.2⟩
    have hι : Function.Injective ι :=
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : {k : ℕ+ // k ∉ S} → ℕ+) h)
    have hle := _root_.tsum_comp_le_tsum_of_inj (hs.subtype _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hι
    have hS_lt : ∑' x : {x : ℕ+ // x ∉ S}, (x.1 : ℝ) ^ (-2 * Δ) < ε := by
      have h := hS S subset_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
      exact h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact hle.trans_lt hS_lt
  simpa using h_tend.const_mul 2

private lemma memLp_and_tendsto_of_cauchy {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → GaussOmega → E} {g : GaussOmega → E} {Δ : ℝ} (hΔ : 1 / 2 < Δ)
    (hf_meas : ∀ N, AEStronglyMeasurable (f N) gaussMeasure)
    (hf_L2 : ∀ N, MemLp (f N) 2 gaussMeasure)
    (hg_meas : AEStronglyMeasurable g gaussMeasure)
    (hae : ∀ᵐ ω ∂gaussMeasure, Tendsto (fun N ↦ f N ω) atTop (𝓝 (g ω)))
    (hcauchy : ∀ M N, M ≤ N →
      ∫ ω, ‖f N ω - f M ω‖ ^ 2 ∂gaussMeasure ≤
        2 * ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ)) :
    MemLp g 2 gaussMeasure ∧ Tendsto (fun M ↦ eLpNorm (f M - g) 2 gaussMeasure) atTop (𝓝 0) := by
  let tail : ℕ → ℝ := fun M ↦ 2 * ∑' k : {k : ℕ+ // M < (k : ℕ)}, (k.1 : ℝ) ^ (-2 * Δ)
  have hbound : ∀ M : ℕ,
      eLpNorm (f M - g) 2 gaussMeasure ≤ ENNReal.ofReal (Real.sqrt (tail M)) := by
    intro M
    have hlim : ∀ᵐ ω ∂gaussMeasure, Tendsto (fun N ↦ f N ω - f M ω) atTop (𝓝 (g ω - f M ω)) :=
      hae.mono fun ω hω ↦ hω.sub_const _
    have hle_N : ∀ᶠ N in atTop,
        eLpNorm (fun ω ↦ f N ω - f M ω) 2 gaussMeasure ≤
          ENNReal.ofReal (Real.sqrt (tail M)) := by
      rw [eventually_atTop]
      refine ⟨M, fun N hMN ↦ ?_⟩
      change eLpNorm (f N - f M) 2 gaussMeasure ≤ _
      rw [eLpNorm_sq_eq_ofReal_integral ((hf_L2 N).sub (hf_L2 M))]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hcauchy M N hMN))
    have h_ae : eLpNorm (g - f M) 2 gaussMeasure ≤ ENNReal.ofReal (Real.sqrt (tail M)) :=
      Lp.eLpNorm_le_of_ae_tendsto hle_N (fun N ↦ (hf_meas N).sub (hf_meas M))
        (hg_meas.sub (hf_meas M)) hlim
    rw [show f M - g = -(g - f M) by ext ω; simp, eLpNorm_neg]
    exact h_ae
  have hmem : MemLp g 2 gaussMeasure := by
    have h0 : eLpNorm (f 0 - g) 2 gaussMeasure < ⊤ := (hbound 0).trans_lt ENNReal.ofReal_lt_top
    have hsub : MemLp (f 0 - g) 2 gaussMeasure := h0
    rw [show g = f 0 - (f 0 - g) by ext ω; simp]
    exact (hf_L2 0).sub hsub
  have htend : Tendsto (fun M ↦ ENNReal.ofReal (Real.sqrt (tail M))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp (tendsto_tail_pnat_rpow hΔ)
  exact ⟨hmem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ bot_le) hbound⟩

private lemma memLp_gaussProcess_and_tendsto (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    MemLp (gaussProcess n Δ t) 2 gaussMeasure ∧
      Tendsto (fun M : ℕ ↦ eLpNorm (gpPartialSum n Δ t M - gaussProcess n Δ t) 2 gaussMeasure)
        atTop (𝓝 0) :=
  memLp_and_tendsto_of_cauchy hΔ
    (fun N ↦ (measurable_gpPartialSum n Δ t N).aestronglyMeasurable)
    (memLp_gpPartialSum n Δ t) (measurable_gaussProcess n Δ t).aestronglyMeasurable
    (ae_tendsto_gaussProcess n hΔ t)
    fun _ _ hMN ↦ integral_sq_norm_sub_gpPartialSum_le n hΔ t hMN

/-- For `Δ > 1 / 2` and `t : ℝ`, `gaussProcess n Δ t` belongs to `L²(gaussMeasure)`. -/
theorem memLp_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    MemLp (gaussProcess n Δ t) 2 gaussMeasure :=
  (memLp_gaussProcess_and_tendsto n hΔ t).1

/-- For `Δ > 1 / 2` and `t : ℝ`, `gaussProcess n Δ t` is integrable under `gaussMeasure`. -/
theorem integrable_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    Integrable (gaussProcess n Δ t) gaussMeasure :=
  (memLp_gaussProcess n hΔ t).integrable one_le_two

private lemma memLp_realGaussProcess_and_tendsto (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    MemLp (realGaussProcess n Δ t) 2 gaussMeasure ∧
      Tendsto (fun M : ℕ ↦ eLpNorm (rgpPartialSum n Δ t M - realGaussProcess n Δ t) 2 gaussMeasure)
        atTop (𝓝 0) :=
  memLp_and_tendsto_of_cauchy hΔ
    (fun N ↦ (measurable_rgpPartialSum n Δ t N).aestronglyMeasurable)
    (memLp_rgpPartialSum n Δ t) (measurable_realGaussProcess n Δ t).aestronglyMeasurable
    (ae_tendsto_realGaussProcess n hΔ t) fun M N hMN ↦ by
      have h := integral_sq_sub_rgpPartialSum_le n hΔ t hMN
      simpa only [Real.norm_eq_abs, sq_abs] using h

/-- For `Δ > 1 / 2` and `t : ℝ`, `realGaussProcess n Δ t` belongs to `L²(gaussMeasure)`. -/
theorem memLp_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    MemLp (realGaussProcess n Δ t) 2 gaussMeasure :=
  (memLp_realGaussProcess_and_tendsto n hΔ t).1

/-- For `Δ > 1 / 2` and `t : ℝ`, `realGaussProcess n Δ t` is integrable under `gaussMeasure`. -/
theorem integrable_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    Integrable (realGaussProcess n Δ t) gaussMeasure :=
  (memLp_realGaussProcess n hΔ t).integrable one_le_two

private lemma tendsto_integral_of_eLpNorm_two_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → GaussOmega → E} {g : GaussOmega → E}
    (hf : ∀ N, MemLp (f N) 2 gaussMeasure) (hg : MemLp g 2 gaussMeasure)
    (htend : Tendsto (fun N ↦ eLpNorm (f N - g) 2 gaussMeasure) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ ω, f N ω ∂gaussMeasure) atTop (𝓝 (∫ ω, g ω ∂gaussMeasure)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ N, ‖∫ ω, f N ω ∂gaussMeasure - ∫ ω, g ω ∂gaussMeasure‖ ≤
      (eLpNorm (f N - g) 2 gaussMeasure).toReal := fun N ↦ by
    rw [← integral_sub ((hf N).integrable one_le_two) (hg.integrable one_le_two)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : eLpNorm (f N - g) 1 gaussMeasure ≤ eLpNorm (f N - g) 2 gaussMeasure :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    rw [eLpNorm_one_eq_lintegral_eNorm] at h1
    · have h_int : ∫⁻ x, ‖(f N - g) x‖ₑ ∂gaussMeasure =
          ENNReal.ofReal (∫ x, ‖f N x - g x‖ ∂gaussMeasure) := by
        have h_fn : (fun x ↦ ‖(f N - g) x‖ₑ) = fun x ↦ ENNReal.ofReal ‖f N x - g x‖ := by
          ext x; exact (ofReal_norm _).symm
        rw [h_fn]
        exact (ofReal_integral_eq_lintegral_ofReal (((hf N).sub hg).integrable one_le_two).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
      rw [h_int] at h1
      have h2 := ENNReal.toReal_mono ((hf N).sub hg).eLpNorm_lt_top.ne h1
      simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] using h2
    · exact ((hf N).sub hg).aestronglyMeasurable
  have hzero : Tendsto (fun N ↦ (eLpNorm (f N - g) 2 gaussMeasure).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hle

/-- For `Δ > 1 / 2` and every `t : ℝ`, `gaussProcess n Δ t` has mean zero. -/
theorem integral_gaussProcess_eq_zero (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    ∫ ω, gaussProcess n Δ t ω ∂gaussMeasure = 0 := by
  obtain ⟨hg, htend⟩ := memLp_gaussProcess_and_tendsto n hΔ t
  have h_sum_zero : ∀ N : ℕ, ∫ ω, gpPartialSum n Δ t N ω ∂gaussMeasure = 0 := fun N ↦ by
    rw [show (fun ω ↦ gpPartialSum n Δ t N ω) = fun ω ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * n k) * (kappaInt k ω : ℂ)
      from funext fun ω ↦ Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_kappaInt k).ofReal.const_mul _]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_kappaInt_eq_zero (Finset.mem_erase.mp hk).1]; simp
  have hlim := tendsto_integral_of_eLpNorm_two_tendsto (memLp_gpPartialSum n Δ t) hg htend
  simp_rw [h_sum_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For `Δ > 1 / 2` and every `t : ℝ`, `realGaussProcess n Δ t` has mean zero. -/
theorem integral_realGaussProcess_eq_zero (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    ∫ ω, realGaussProcess n Δ t ω ∂gaussMeasure = 0 := by
  obtain ⟨hg, htend⟩ := memLp_realGaussProcess_and_tendsto n hΔ t
  have h_sum_zero : ∀ N : ℕ, ∫ ω, rgpPartialSum n Δ t N ω ∂gaussMeasure = 0 := fun N ↦ by
    simp_rw [rgpPartialSum_eq_sym_sum]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_kappaInt k).const_mul _]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul, integral_kappaInt_eq_zero (Finset.mem_erase.mp hk).1, mul_zero]
  have hlim := tendsto_integral_of_eLpNorm_two_tendsto (memLp_rgpPartialSum n Δ t) hg htend
  simp_rw [h_sum_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For `Δ > 1 / 2`, if `n (-k) = -n k` for all `k : ℕ+`, then `gaussProcess n Δ` is weakly
stationary with covariance `stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t`:
`∫ ω, gaussProcess n Δ (t + s) ω * star (gaussProcess n Δ s ω) ∂gaussMeasure =
stationaryCosCov ... t`. -/
theorem integral_gaussProcess_mul_star (n : ℤ → ℤ)
    (hn_sym : ∀ k : ℕ+, n (-(k : ℤ)) = -n (k : ℤ)) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t s : ℝ) :
    ∫ ω, gaussProcess n Δ (t + s) ω * star (gaussProcess n Δ s ω) ∂gaussMeasure =
      ((stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t : ℝ) : ℂ) := by
  obtain ⟨hts_L2, hts_tend⟩ := memLp_gaussProcess_and_tendsto n hΔ (t + s)
  obtain ⟨hs_L2, hs_tend⟩ := memLp_gaussProcess_and_tendsto n hΔ s
  let F_N : ℕ → Lp ℂ 2 gaussMeasure := fun N ↦ (memLp_gpPartialSum n Δ (t + s) N).toLp _
  let G_N : ℕ → Lp ℂ 2 gaussMeasure := fun N ↦ (memLp_gpPartialSum n Δ s N).toLp _
  have h_inner_lim : Tendsto (fun N ↦ inner ℂ (G_N N) (F_N N)) atTop
      (𝓝 (inner ℂ (hs_L2.toLp _) (hts_L2.toLp _))) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (gpPartialSum n Δ s) (memLp_gpPartialSum n Δ s)
      (gaussProcess n Δ s) hs_L2).mpr hs_tend).inner
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (gpPartialSum n Δ (t + s))
        (memLp_gpPartialSum n Δ (t + s)) (gaussProcess n Δ (t + s)) hts_L2).mpr hts_tend)
  have h_inner_eq : ∀ N : ℕ, inner ℂ (G_N N) (F_N N) =
      2 * ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t) : ℝ) : ℂ) := fun N ↦ by
    rw [L2.inner_def]
    have hcongr : (fun ω ↦ inner ℂ ((G_N N) ω) ((F_N N) ω)) =ᵐ[gaussMeasure]
        fun ω ↦ gpPartialSum n Δ (t + s) N ω * star (gpPartialSum n Δ s N ω) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_gpPartialSum n Δ (t + s) N),
        MemLp.coeFn_toLp (memLp_gpPartialSum n Δ s N)] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.star_def]
    rw [integral_congr_ae hcongr]
    let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
    have hS : ∀ k ∈ S, k ≠ 0 := fun k hk ↦ (Finset.mem_erase.mp hk).1
    have h_cov := integral_sum_mul_star_kappaInt_complex S hS
      (fun k ↦ ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t + s) * n k))
      (fun k ↦ ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * s * n k))
    have hgp1 : ∀ ω, gpPartialSum n Δ (t + s) N ω =
        ∑ k ∈ S, (((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t + s) * n k)) *
          (kappaInt k ω : ℂ) := fun ω ↦ by
      dsimp only [gpPartialSum, S]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have hgp2 : ∀ ω, gpPartialSum n Δ s N ω =
        ∑ k ∈ S, (((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * s * n k)) *
          (kappaInt k ω : ℂ) := fun ω ↦ by
      dsimp only [gpPartialSum, S]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hgp1, hgp2] at *; rw [h_cov]
    have h_term : ∀ k ∈ S,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t + s) * n k) *
          star (((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * s * n k)) =
          ((|(k : ℝ)| ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * n k) := fun k _ ↦ by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal,
        show Complex.I * (s : ℂ) * (n k : ℂ) = Complex.I * ((s * n k : ℝ) : ℂ) by push_cast; ring,
        ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hre : ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) =
          ((|(k : ℝ)| ^ (-2 * Δ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add' (abs_nonneg _)] <;> [congr 2; linarith]; ring
      calc ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t + s) * n k) *
            (Complex.exp (-Complex.I * (s * n k : ℝ)) * ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ))
          = (((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (t + s) * n k) *
                Complex.exp (-Complex.I * (s * n k : ℝ))) := by ring
        _ = ((|(k : ℝ)| ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * n k) := by
            rw [hre, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl h_term, sum_Icc_neg_erase_zero_gp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos_gp hk_pos
    have hsym : n (-(k : ℤ)) = -n (k : ℤ) := by simpa [hkn] using hn_sym k.toPNat'
    rw [hsym, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    have hexp_sum : Complex.exp (Complex.I * (t : ℂ) * (n (k : ℤ) : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * ((-n (k : ℤ) : ℤ) : ℂ)) =
        2 * ((Real.cos ((n (k : ℤ) : ℝ) * t) : ℝ) : ℂ) := by
      have harg1 : Complex.I * (t : ℂ) * (n (k : ℤ) : ℂ) =
          (((n (k : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have harg2 : Complex.I * (t : ℂ) * ((-n (k : ℤ) : ℤ) : ℂ) =
          ((-((n (k : ℤ) : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [← mul_add, hexp_sum]; push_cast; ring
  have h_inner_rhs : inner ℂ (hs_L2.toLp _) (hts_L2.toLp _) =
      ∫ ω, gaussProcess n Δ (t + s) ω * star (gaussProcess n Δ s ω) ∂gaussMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hts_L2, MemLp.coeFn_toLp hs_L2] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.star_def]
  have hs_real : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) :=
    Summable.of_norm_bounded (summable_pnat_rpow_neg_two_mul_gp hΔ) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.abs_cos_le_one _)
  have h_cov_tend : Tendsto (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.Icc 1 N,
      (((k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t) : ℝ) : ℂ)) atTop
      (𝓝 ((stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t : ℝ) : ℂ)) := by
    have hsum_real : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) atTop
        (𝓝 (∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t))) := by
      refine (tendsto_sum_Icc_pnat hs_real).congr fun N ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      simp [coe_toPNat'_of_pos_gp (Finset.mem_Icc.mp hk).1]
    have hmul := (Complex.continuous_ofReal.tendsto _).comp (hsum_real.const_mul 2)
    refine hmul.congr' ?_
    filter_upwards with N
    simp [Complex.ofReal_sum]
  rw [← h_inner_rhs]
  simp_rw [h_inner_eq] at h_inner_lim
  exact tendsto_nhds_unique h_inner_lim h_cov_tend

/-- For `Δ > 1 / 2` and all `t s : ℝ`, `realGaussProcess n Δ` is weakly stationary with
covariance `stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t`. -/
theorem integral_realGaussProcess_mul (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t s : ℝ) :
    ∫ ω, realGaussProcess n Δ (t + s) ω * realGaussProcess n Δ s ω ∂gaussMeasure =
      stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t := by
  obtain ⟨hts_L2, hts_tend⟩ := memLp_realGaussProcess_and_tendsto n hΔ (t + s)
  obtain ⟨hs_L2, hs_tend⟩ := memLp_realGaussProcess_and_tendsto n hΔ s
  let F_N : ℕ → Lp ℝ 2 gaussMeasure := fun N ↦ (memLp_rgpPartialSum n Δ (t + s) N).toLp _
  let G_N : ℕ → Lp ℝ 2 gaussMeasure := fun N ↦ (memLp_rgpPartialSum n Δ s N).toLp _
  have h_inner_lim : Tendsto (fun N ↦ inner ℝ (G_N N) (F_N N)) atTop
      (𝓝 (inner ℝ (hs_L2.toLp _) (hts_L2.toLp _))) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (rgpPartialSum n Δ s) (memLp_rgpPartialSum n Δ s)
      (realGaussProcess n Δ s) hs_L2).mpr hs_tend).inner
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (rgpPartialSum n Δ (t + s))
        (memLp_rgpPartialSum n Δ (t + s)) (realGaussProcess n Δ (t + s)) hts_L2).mpr hts_tend)
  have h_inner_eq : ∀ N : ℕ, inner ℝ (G_N N) (F_N N) =
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t) := fun N ↦ by
    rw [L2.inner_def]
    have hcongr : (fun ω ↦ inner ℝ ((G_N N) ω) ((F_N N) ω)) =ᵐ[gaussMeasure]
        fun ω ↦ rgpPartialSum n Δ (t + s) N ω * rgpPartialSum n Δ s N ω := by
      filter_upwards [MemLp.coeFn_toLp (memLp_rgpPartialSum n Δ (t + s) N),
        MemLp.coeFn_toLp (memLp_rgpPartialSum n Δ s N)] with ω h1 h2
      rw [h1, h2, Real.inner_apply, mul_comm]
    rw [integral_congr_ae hcongr]
    simp_rw [rgpPartialSum_eq_sym_sum]
    let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
    have hS : ∀ k ∈ S, k ≠ 0 := fun k hk ↦ (Finset.mem_erase.mp hk).1
    rw [integral_sum_mul_kappaInt_real S hS, sum_Icc_pos_neg_ite_real N _ _ fun k hk ↦ ?_,
      Finset.mul_sum]
    · simp only [show (0 : ℤ) < (k : ℤ) by omega, show ¬ (0 : ℤ) < -(k : ℤ) by omega, ↓reduceIte,
        Int.cast_neg, Int.cast_natCast, neg_neg]
      have hsq : (k : ℝ) ^ (-Δ) * (k : ℝ) ^ (-Δ) = (k : ℝ) ^ (-2 * Δ) := by
        rw [← Real.rpow_add' (Nat.cast_nonneg _)] <;> [congr 1; linarith]; ring
      have hcos_sub : Real.cos ((n (k : ℤ) : ℝ) * (t + s)) * Real.cos ((n (k : ℤ) : ℝ) * s) +
          Real.sin ((n (k : ℤ) : ℝ) * (t + s)) * Real.sin ((n (k : ℤ) : ℝ) * s) =
          Real.cos ((n (k : ℤ) : ℝ) * t) := by rw [← Real.cos_sub]; congr 1; ring
      calc (Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.cos ((n (k : ℤ) : ℝ) * (t + s))) *
              (Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.cos ((n (k : ℤ) : ℝ) * s)) +
            (Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.sin ((n (k : ℤ) : ℝ) * (t + s))) *
              (Real.sqrt 2 * (k : ℝ) ^ (-Δ) * Real.sin ((n (k : ℤ) : ℝ) * s))
          = (Real.sqrt 2) ^ 2 * ((k : ℝ) ^ (-Δ) * (k : ℝ) ^ (-Δ)) *
              (Real.cos ((n (k : ℤ) : ℝ) * (t + s)) * Real.cos ((n (k : ℤ) : ℝ) * s) +
               Real.sin ((n (k : ℤ) : ℝ) * (t + s)) * Real.sin ((n (k : ℤ) : ℝ) * s)) := by ring
        _ = 2 * ((k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) := by
            rw [Real.sq_sqrt zero_le_two, hsq, hcos_sub, mul_assoc]
  have h_inner_rhs : inner ℝ (hs_L2.toLp _) (hts_L2.toLp _) =
      ∫ ω, realGaussProcess n Δ (t + s) ω * realGaussProcess n Δ s ω ∂gaussMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hts_L2, MemLp.coeFn_toLp hs_L2] with ω h1 h2
    rw [h1, h2, Real.inner_apply, mul_comm]
  have hs_real : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) :=
    Summable.of_norm_bounded (summable_pnat_rpow_neg_two_mul_gp hΔ) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.abs_cos_le_one _)
  have h_cov_tend : Tendsto (fun N : ℕ ↦
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) atTop
      (𝓝 (stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t)) := by
    have hsum_real : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t)) atTop
        (𝓝 (∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n (k : ℤ) : ℝ) * t))) := by
      refine (tendsto_sum_Icc_pnat hs_real).congr fun N ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      simp [coe_toPNat'_of_pos_gp (Finset.mem_Icc.mp hk).1]
    simpa [stationaryCosCov_apply] using hsum_real.const_mul 2
  rw [← h_inner_rhs]
  simp_rw [h_inner_eq] at h_inner_lim
  exact tendsto_nhds_unique h_inner_lim h_cov_tend

/-- Covariance formula for `realGaussProcess n Δ` (`Δ > 1 / 2`):
`cov[realGaussProcess n Δ (t + s), realGaussProcess n Δ s; gaussMeasure] = stationaryCosCov ... t`.
-/
theorem covariance_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t s : ℝ) :
    cov[realGaussProcess n Δ (t + s), realGaussProcess n Δ s; gaussMeasure] =
      stationaryCosCov (fun k ↦ n (k : ℤ)) Δ t := by
  rw [covariance_eq_sub (memLp_realGaussProcess n hΔ (t + s)) (memLp_realGaussProcess n hΔ s)]
  simp only [Pi.mul_apply]
  rw [integral_realGaussProcess_mul n hΔ t s,
    integral_realGaussProcess_eq_zero n hΔ (t + s),
    integral_realGaussProcess_eq_zero n hΔ s]
  ring

private lemma hasGaussianLaw_linearCombo_kappaInt (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0)
    (c : ℤ → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ k ∈ S, c k * kappaInt k ω) gaussMeasure := by
  let f : S → GaussOmega → ℝ := fun k ω ↦ c k.1 * kappaInt k.1 ω
  have hf_law : ∀ k : S, HasGaussianLaw (f k) gaussMeasure := fun k ↦ by
    have hk0 : k.1 ≠ 0 := hS k.1 k.2
    have hlaw : HasGaussianLaw (kappaInt k.1) gaussMeasure := by
      rw [show kappaInt k.1 = kappa ⟨k.1, hk0⟩ from funext (kappaInt_of_ne_zero hk0)]
      exact (hasLaw_kappa ⟨k.1, hk0⟩).hasGaussianLaw
    exact hlaw.fun_smul (c k.1)
  have hf_ind : iIndepFun f gaussMeasure := by
    let ι : S → NzInt := fun k ↦ ⟨k.1, hS k.1 k.2⟩
    have hι_inj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : NzInt → ℤ) hab)
    have hpre : iIndepFun (fun k : S ↦ kappa (ι k)) gaussMeasure :=
      iIndepFun_kappa.precomp hι_inj
    have hf_eq : f = fun k ω ↦ c k.1 * kappa (ι k) ω := by
      ext k ω; simp [f, ι, kappaInt_of_ne_zero (hS k.1 k.2)]
    rw [hf_eq]
    exact hpre.comp (fun k x ↦ c k.1 * x) (fun k ↦ measurable_const.mul measurable_id)
  have hsum := hf_ind.hasGaussianLaw_fun_sum hf_law
  refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [f]
  exact Finset.sum_attach S (fun k ↦ c k * kappaInt k ω)

/-- For `Δ > 1 / 2` and any frequency sequence `n : ℤ → ℤ`, `realGaussProcess n Δ` is a real
Gaussian process under `gaussMeasure`. -/
theorem isGaussianProcess_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    IsGaussianProcess (fun t ω ↦ realGaussProcess n Δ t ω) gaussMeasure where
  hasGaussianLaw I := by
    let X : GaussOmega → (I → ℝ) := fun ω t ↦ realGaussProcess n Δ t.1 ω
    have hX_meas : Measurable X :=
      measurable_pi_iff.mpr fun t ↦ measurable_realGaussProcess n Δ t.1
    refine ⟨hX_meas.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let a : I → ℝ := fun t ↦ L (Pi.single t 1)
    have hL_eq : ∀ x : I → ℝ, L x = ∑ t : I, a t * x t := fun x ↦ by
      have hx : x = ∑ t : I, x t • Pi.single t (1 : ℝ) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let Z : GaussOmega → ℝ := fun ω ↦ L (X ω)
    have hZ_meas : Measurable Z := L.continuous.measurable.comp hX_meas
    let cCos : ℕ+ → ℝ := fun k ↦ ∑ t : I, a t * Real.cos (n (k : ℤ) * t.1)
    let cSin : ℕ+ → ℝ := fun k ↦ ∑ t : I, a t * Real.sin (n (k : ℤ) * t.1)
    let σ_sq : ℝ := 2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * (cCos k ^ 2 + cSin k ^ 2)
    have hσ_summ : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ) * (cCos k ^ 2 + cSin k ^ 2)) := by
      let A : ℝ := ∑ t : I, |a t|
      have hA : ∀ k : ℕ+, |cCos k| ≤ A ∧ |cSin k| ≤ A := fun k ↦ ⟨
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)),
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))⟩
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (fun k ↦ ?_) ((summable_pnat_rpow_neg_two_mul_gp hΔ).mul_right (2 * A ^ 2))
      have hc1 : cCos k ^ 2 ≤ A ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA k).1 2
      have hc2 : cSin k ^ 2 ≤ A ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA k).2 2
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hσ_nonneg : 0 ≤ σ_sq :=
      mul_nonneg zero_le_two (tsum_nonneg fun k ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨0, σ_sq.toNNReal, ?_⟩
    change Measure.map L (Measure.map X gaussMeasure) = gaussianReal 0 σ_sq.toNNReal
    rw [Measure.map_map L.continuous.measurable hX_meas]
    apply Measure.ext_of_charFun
    ext r
    let Z_N : ℕ → GaussOmega → ℝ := fun N ω ↦ ∑ t : I, a t * rgpPartialSum n Δ t.1 N ω
    have hZ_ae : ∀ᵐ ω ∂gaussMeasure, Tendsto (fun N ↦ Z_N N ω) atTop (𝓝 (Z ω)) := by
      have hae_all : ∀ᵐ ω ∂gaussMeasure, ∀ t : I,
          Tendsto (fun N ↦ rgpPartialSum n Δ t.1 N ω) atTop (𝓝 (realGaussProcess n Δ t.1 ω)) :=
        ae_all_iff.mpr fun t ↦ ae_tendsto_realGaussProcess n hΔ t.1
      filter_upwards [hae_all] with ω hω
      dsimp only [Z, X]
      rw [hL_eq]
      have hcont_sum : Continuous (fun v : I → ℝ ↦ ∑ t : I, a t * v t) :=
        continuous_finsetSum _ fun t _ ↦ continuous_const.mul (continuous_apply t)
      exact (hcont_sum.tendsto _).comp (tendsto_pi_nhds.mpr hω)
    have hZ_N_coeff : ∀ N : ℕ, ∀ ω : GaussOmega, Z_N N ω =
        ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          (if 0 < k then Real.sqrt 2 * (k : ℝ) ^ (-Δ) * (∑ t : I, a t * Real.cos (n k * t.1))
           else Real.sqrt 2 * (-k : ℝ) ^ (-Δ) * (∑ t : I, a t * Real.sin (n (-k) * t.1))) *
            kappaInt k ω := fun N ω ↦ by
      dsimp only [Z_N]
      simp_rw [rgpPartialSum_eq_sym_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk0
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hZ_N_law : ∀ N : ℕ, HasGaussianLaw (Z_N N) gaussMeasure := fun N ↦ by
      have hS : ∀ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, k ≠ 0 :=
        fun k hk ↦ (Finset.mem_erase.mp hk).1
      exact (hasGaussianLaw_linearCombo_kappaInt ((Finset.Icc (-(N : ℤ)) N).erase 0) hS _).congr
        (Eventually.of_forall fun ω ↦ (hZ_N_coeff N ω).symm)
    have hZ_N_mean : ∀ N : ℕ, ∫ ω, Z_N N ω ∂gaussMeasure = 0 := fun N ↦ by
      simp_rw [hZ_N_coeff N]
      rw [integral_finsetSum _ fun k _ ↦ (integrable_kappaInt k).const_mul _]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_const_mul, integral_kappaInt_eq_zero (Finset.mem_erase.mp hk).1, mul_zero]
    have hZ_N_var : ∀ N : ℕ, Var[Z_N N; gaussMeasure] =
        2 * ∑ k ∈ Finset.Icc 1 N,
          (k : ℝ) ^ (-2 * Δ) *
            ((∑ t : I, a t * Real.cos (n (k : ℤ) * t.1)) ^ 2 +
             (∑ t : I, a t * Real.sin (n (k : ℤ) * t.1)) ^ 2) := fun N ↦ by
      rw [variance_of_integral_eq_zero (hZ_N_law N).aemeasurable (hZ_N_mean N)]
      simp_rw [sq, hZ_N_coeff N]
      let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
      rw [integral_sum_mul_kappaInt_real S fun k hk ↦ (Finset.mem_erase.mp hk).1,
        sum_Icc_pos_neg_ite_real N _ _ fun k hk ↦ ?_, Finset.mul_sum]
      · simp only [show (0 : ℤ) < (k : ℤ) by omega, show ¬ (0 : ℤ) < -(k : ℤ) by omega, ↓reduceIte,
          Int.cast_neg, Int.cast_natCast, neg_neg]
        have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
        rw [← sq, ← sq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hsq]; ring
    have hZ_N_char : ∀ N : ℕ, ∫ ω, Complex.exp (r * Z_N N ω * Complex.I) ∂gaussMeasure =
        Complex.exp (-((r : ℂ) ^ 2 * (Var[Z_N N; gaussMeasure] : ℂ) / 2)) := fun N ↦ by
      have hmap : ∫ ω, Complex.exp (r * Z_N N ω * Complex.I) ∂gaussMeasure =
          charFun (gaussMeasure.map (Z_N N)) r := by
        rw [charFun_apply_real, integral_map (hZ_N_law N).aemeasurable (by fun_prop)]
      rw [hmap, (hZ_N_law N).map_eq_gaussianReal, charFun_gaussianReal, hZ_N_mean N,
        Real.coe_toNNReal _ (variance_nonneg _ _)]
      simp only [Complex.ofReal_zero, mul_zero]; congr 1; ring
    have hZ_char : Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (r * Z_N N ω * Complex.I) ∂gaussMeasure)
        atTop (𝓝 (∫ ω, Complex.exp (r * Z ω * Complex.I) ∂gaussMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (r * x * Complex.I)))
          |>.comp_aestronglyMeasurable (hZ_N_law N).aemeasurable.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun N ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [show (r : ℂ) * (Z_N N ω : ℂ) * Complex.I = Complex.I * ((r * Z_N N ω : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp_I_mul_ofReal]
      · filter_upwards [hZ_ae] with ω hω
        exact ((by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (r * x * Complex.I))).tendsto
          (Z ω)).comp hω
    have h_var_tend : Tendsto (fun N : ℕ ↦ Var[Z_N N; gaussMeasure]) atTop (𝓝 σ_sq) := by
      simp_rw [hZ_N_var]
      have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) *
          ((∑ t : I, a t * Real.cos (n (k : ℤ) * t.1)) ^ 2 +
           (∑ t : I, a t * Real.sin (n (k : ℤ) * t.1)) ^ 2)) atTop
          (𝓝 (∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * (cCos k ^ 2 + cSin k ^ 2))) := by
        refine (tendsto_sum_Icc_pnat hσ_summ).congr fun N ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        simp [cCos, cSin, coe_toPNat'_of_pos_gp (Finset.mem_Icc.mp hk).1]
      simpa [σ_sq] using hsum_tend.const_mul 2
    have h_exp_tend : Tendsto (fun N : ℕ ↦
        Complex.exp (-((r : ℂ) ^ 2 * (Var[Z_N N; gaussMeasure] : ℂ) / 2))) atTop
        (𝓝 (Complex.exp (-((r : ℂ) ^ 2 * (σ_sq : ℂ) / 2)))) :=
      ((by fun_prop : Continuous (fun v : ℝ ↦
        Complex.exp (-((r : ℂ) ^ 2 * (v : ℂ) / 2)))).tendsto σ_sq).comp h_var_tend
    simp_rw [hZ_N_char] at hZ_char
    have h_eq_lim : ∫ ω, Complex.exp (r * Z ω * Complex.I) ∂gaussMeasure =
        Complex.exp (-((r : ℂ) ^ 2 * (σ_sq : ℂ) / 2)) :=
      tendsto_nhds_unique hZ_char h_exp_tend
    have h_lhs : charFun (Measure.map (⇑L ∘ X) gaussMeasure) r =
        ∫ ω, Complex.exp (r * Z ω * Complex.I) ∂gaussMeasure := by
      rw [charFun_apply_real]; exact integral_map hZ_meas.aemeasurable (by fun_prop)
    rw [h_lhs, h_eq_lim, charFun_gaussianReal, Real.coe_toNNReal _ hσ_nonneg]
    simp only [Complex.ofReal_zero, mul_zero]; congr 1; ring

end StationarityAndCovariance

end Papers.arxiv_2110_01998
