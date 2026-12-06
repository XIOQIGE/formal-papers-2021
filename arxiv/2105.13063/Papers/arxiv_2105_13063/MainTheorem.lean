module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2105_13063.EllipticWeyl
public import Papers.arxiv_2105_13063.SeriesConvergence
public import Papers.arxiv_2105_13063.WeakTelescoping

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Basic.Real.ConjExponents
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.JordanCurve.Basic

/-!
# Proof of Theorem 1 and Strongly Elliptic Dirichlet Solvability

This module completes the formalization of Astamur Bagapsh, *The perturbation method for the
skew-symmetric strongly elliptic systems of PDEs* (`arXiv:2105.13063v1`) under standard Lean
axioms:

* **Distributional and classical PDE satisfaction**: passing `m → ∞` via Hölder's inequality in
  the partial-sum telescoping identity yields `IsDistributionalEllipticSol τ (domainPerturbSeries
  Ω ω h τ) Ω` (`isDistributionalEllipticSol_domainPerturbSeries`), and Weyl's regularity lemma
  upgrades this to `ContDiffOn ℝ (⊤ : ℕ∞)` and `IsClassicalEllipticSol`
  (`contDiffOn_and_isClassicalEllipticSol_domainPerturbSeries`).
* **Theorem 1 (`\label{dirprob-solv}`)** (`dirichletProblem_solvable_of_holderOn_caratheodoryExt`):
  for every Jordan domain `Ω`, conformal bijection `ω : 𝔻 → Ω`, boundary function `h` continuous
  on `frontier Ω` with `h ∘ caratheodoryExt Ω ω ∈ C^α(𝕋)` (`1 / 2 < α < 1`), and `0 ≤ τ < 1`, the
  perturbation power series `domainPerturbSeries Ω ω h τ` converges uniformly on `closure Ω` to a
  classical (`C^∞(Ω) ∩ C(\overline{Ω})`) solution of `perturbationEllipticOp τ f = 0` on `Ω`
  matching `h` on `frontier Ω`.
* **Section 1 Lindelöf / `ω' ∈ C(\overline{𝔻})` boundary corollary**
  (`dirichletProblem_solvable_of_continuousOn_deriv`) and **skew-symmetric strongly elliptic
  Dirichlet solvability** (`dirichletProblem_solvable_of_canonical_reduction`,
  `exists_canonical_reduction_and_dirichlet_sol_of_isStronglyEllipticCoeffs`).
* **Intended-domain joint non-vacuity witness** (`theorem1_nonholomorphic_witness`): verifies all
  hypotheses and conclusions of Theorem 1 simultaneously on `Ω = ball 0 1`, `ω = id`, `α = 3 / 4`,
  `τ = 1 / 2`, and the non-holomorphic function `h z = (z - (1 / 2) * conj z) ^ 2`.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `isDistributionalEllipticSol_domainPerturbSeries`
* `contDiffOn_and_isClassicalEllipticSol_domainPerturbSeries`
* `dirichletProblem_solvable_of_holderOn_caratheodoryExt` (Theorem 1, `\label{dirprob-solv}`)
* `dirichletProblem_solvable_of_continuousOn_deriv`
* `dirichletProblem_solvable_of_canonical_reduction`
* `exists_canonical_reduction_and_dirichlet_sol_of_isStronglyEllipticCoeffs`
* `theorem1_nonholomorphic_witness`

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Section 1 (lines 97--166),
Section 2 Theorem 1 (`\label{dirprob-solv}`, lines 257--263), and Section 3 conclusion of proof
(lines 428--456).

## Formalization Notes

None in Theorem 1 (see `README.md#formalization-notes` for typographical notes in earlier
sections).
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

private abbrev μDisk : Measure ℂ := (volume : Measure ℂ).restrict unitDisk

private lemma isFiniteMeasure_μDisk : IsFiniteMeasure μDisk :=
  ⟨by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top⟩

private lemma two_lt_ofReal {p : ℝ} (hp2 : 2 < p) : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp2

private lemma one_lt_ofReal_of_two_lt {p : ℝ} (hp2 : 2 < p) : (1 : ℝ≥0∞) < ENNReal.ofReal p :=
  ENNReal.one_lt_ofReal.mpr (by linarith)

private lemma fact_one_le_ofReal_of_two_lt {p : ℝ} (hp2 : 2 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩

private lemma measurable_conformalPhase (ω : ℂ → ℂ) : Measurable (conformalPhase ω) := by
  have h : conformalPhase ω = fun ζ ↦ starRingEnd ℂ (deriv ω ζ) / deriv ω ζ :=
    funext (conformalPhase_def ω)
  rw [h]
  exact (continuous_conj.measurable.comp (measurable_deriv ω)).div (measurable_deriv ω)

private lemma memLp_conformalPhase_mul {q : ℝ≥0∞} (ω : ℂ → ℂ) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ q μDisk) :
    MemLp (fun ζ ↦ conformalPhase ω ζ * ψ ζ) q μDisk :=
  hψ.norm.mono' ((measurable_conformalPhase ω).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_conformalPhase_le_one ω ζ))

private lemma eLpNorm_toReal_conformalPhase_mul_le {q : ℝ≥0∞} (ω : ℂ → ℂ) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ q μDisk) :
    (eLpNorm (fun ζ ↦ conformalPhase ω ζ * ψ ζ) q μDisk).toReal ≤
      (eLpNorm ψ q μDisk).toReal :=
  ENNReal.toReal_mono hψ.eLpNorm_ne_top <|
    eLpNorm_mono ((measurable_conformalPhase ω).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
      fun ζ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_conformalPhase_le_one ω ζ)

private lemma norm_setIntegral_unitDisk_mul_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    {u v : ℂ → ℂ} (hu : MemLp u p μDisk) (hv : MemLp v q μDisk) :
    ‖∫ z in (unitDisk : Set ℂ), u z * v z‖ ≤
      (eLpNorm u p μDisk).toReal * (eLpNorm v q μDisk).toReal := by
  have h := TauCeti.enorm_integral_mul_le (μ := μDisk) (p := p) (q := q) (u := u) (v := v)
  have htop : eLpNorm u p μDisk * eLpNorm v q μDisk ≠ ⊤ :=
    ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top
  have hr := ENNReal.toReal_mono htop h
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at hr
  exact hr

private lemma memLp_of_continuous_hasCompactSupport (g : ℂ → ℂ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (q : ℝ≥0∞) : MemLp g q μDisk :=
  (hg.memLp_of_hasCompactSupport hgc).restrict (unitDisk : Set ℂ)

private lemma memLp_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) (q : ℝ≥0∞) :
    MemLp f q μDisk := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have : IsFiniteMeasure μDisk := isFiniteMeasure_μDisk
  have hsub : (unitDisk : Set ℂ) ⊆ Metric.closedBall 0 1 := by
    rw [unitDisk_def]; exact ball_subset_closedBall
  refine (memLp_top_of_bound ((hf.mono hsub).aestronglyMeasurable
      unitDisk.isOpen.measurableSet) M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
  exact hM z (hsub hz)

/-! ### Part 1: Distributional and classical PDE satisfaction (`main.tex` lines 428--443) -/

/-- Passing `m → ∞` via Hölder's inequality in the partial-sum telescoping identity shows that
`domainPerturbSeries Ω ω h τ` satisfies `perturbationEllipticOp τ f = 0` on `Ω` in the sense of
distributions (`main.tex` lines 428--441). -/
theorem isDistributionalEllipticSol_domainPerturbSeries {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh_cont : ContinuousOn h (frontier Ω))
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    IsDistributionalEllipticSol τ (domainPerturbSeries Ω ω h τ) Ω := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  have hf_cont : ContinuousOn (domainPerturbSeries Ω ω h τ) Ω :=
    (continuousOn_closure_domainPerturbSeries hΩ hωd hωb hα_half hα1 hH hτ0 hτ1).mono subset_closure
  refine ⟨hf_cont.locallyIntegrableOn hΩ.isOpen.measurableSet, fun φ hφ hφc hφs ↦ ?_⟩
  obtain ⟨p, hp2, hp_lt, hpK⟩ := exists_exponent_two_lt_and_beurling_mul_lt_one hα_half hα1 hτ1
  let _ := fact_one_le_ofReal_of_two_lt hp2
  let q_p : ℝ≥0∞ := ENNReal.ofReal p
  have hp1_e : 1 < q_p := one_lt_ofReal_of_two_lt hp2
  have hqtop : q_p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hτK : τ * ‖calderonZygmundBeurlingOp q_p hp1_e hqtop‖ < 1 := hpK hp1_e hqtop
  let q' : ℝ≥0∞ := ENNReal.conjExponent q_p
  let _ : q_p.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hp1_e.le
  have hH_ci : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1 := by
    have hc : ContinuousOn (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) :=
      hh_cont.comp ((caratheodoryExt_continuousOn hΩ hωd hωb).mono sphere_subset_closedBall)
        (caratheodoryExt_bijOn_sphere hΩ hωd hωb).mapsTo
    rw [← abs_one] at hc
    exact hc.circleIntegrable'
  let ϕ : ℂ → ℂ := pullbackTestFun ω φ
  let Mϕ : ℂ → ℂ := diskPulledBackNumOp ω τ ϕ
  let dϕ : ℂ → ℂ := fun z ↦ TauCeti.wirtingerDeriv ϕ z 1
  obtain ⟨hM_cont, hM_cpt, _⟩ :=
    continuous_and_hasCompactSupport_diskPulledBackNumOp_pullbackTestFun τ hωd hωb hφ hφc hφs
  have hM_mem : MemLp Mϕ q' μDisk := memLp_of_continuous_hasCompactSupport Mϕ hM_cont hM_cpt q'
  have hϕ_cd : ContDiff ℝ 2 ϕ := contDiff_pullbackTestFun hωd hωb hφ hφc hφs
  have hϕ_cpt : HasCompactSupport ϕ := hasCompactSupport_pullbackTestFun hωd hωb hφc hφs
  have hdϕ_cont : Continuous dϕ := by
    have heq : dϕ = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ z 1 - Complex.I * fderiv ℝ ϕ z Complex.I) := by
      ext z; dsimp [dϕ]; rw [TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul]
    rw [heq]
    exact continuous_const.mul
      (((hϕ_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const).sub
        (continuous_const.mul ((hϕ_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const)))
  have hdϕ_cpt : HasCompactSupport dϕ := by
    refine hϕ_cpt.of_isClosed_subset (isClosed_tsupport dϕ) (closure_minimal (fun z hz ↦ ?_)
      (isClosed_tsupport ϕ))
    by_contra hnot; apply hz; dsimp only [dϕ]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).wirtingerDeriv_eq,
      TauCeti.wirtingerDeriv_apply]; simp
  have hdϕ_mem : MemLp dϕ q' μDisk := memLp_of_continuous_hasCompactSupport dϕ hdϕ_cont hdϕ_cpt q'
  have hF_mem : MemLp (diskPerturbSeries Ω ω h τ) q_p μDisk :=
    memLp_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 q_p
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp q_p hp1_e hqtop‖
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q_p μDisk).toReal
  have hbound : ∀ m : ℕ,
      ‖∫ w in Ω, domainPerturbSeries Ω ω h τ w * perturbationEllipticOp τ φ w‖ ≤
        (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z)
            q_p μDisk).toReal * (eLpNorm Mϕ q' μDisk).toReal +
          (D₀ * (eLpNorm dϕ q' μDisk).toReal * τ) * (τ * kNorm) ^ m := by
    intro m
    have hS_mem : MemLp (diskPerturbPartialSum Ω ω h τ m) q_p μDisk :=
      memLp_of_continuousOn_closedBall
        (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m) q_p
    have hpull_f : ∫ w in Ω, domainPerturbSeries Ω ω h τ w * perturbationEllipticOp τ φ w =
        ∫ z in (unitDisk : Set ℂ), diskPerturbSeries Ω ω h τ z * Mϕ z := by
      rw [setIntegral_mul_perturbationEllipticOp_eq_unitDisk τ _ hωd hωb hφ]
      refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z hz ↦ ?_
      rw [show domainPerturbSeries Ω ω h τ (ω z) = diskPerturbSeries Ω ω h τ z from
        domainPerturbSeries_comp_ω_eqOn_ball τ hΩ hωd hωb hz]
    have hpull_s : ∫ w in Ω, domainPerturbPartialSum Ω ω h τ m w * perturbationEllipticOp τ φ w =
        ∫ z in (unitDisk : Set ℂ), diskPerturbPartialSum Ω ω h τ m z * Mϕ z := by
      rw [setIntegral_mul_perturbationEllipticOp_eq_unitDisk τ _ hωd hωb hφ]
      refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z hz ↦ ?_
      have hz_b : z ∈ Metric.ball (0 : ℂ) 1 := hz
      rw [← caratheodoryExt_eqOn_ball hΩ hωd hωb hz_b,
        domainPerturbPartialSum_comp_caratheodoryExt τ m hΩ hωd hωb (ball_subset_closedBall hz_b)]
    have htel := setIntegral_domainPerturbPartialSum_mul_perturbationEllipticOp
      (two_lt_ofReal hp2) hqtop τ m hΩ hωd hωb hH_ci
      (fun k _ ↦ memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt k) hφ hφc hφs
    have hi_F : IntegrableOn (fun z ↦ diskPerturbSeries Ω ω h τ z * Mϕ z) unitDisk volume :=
      hF_mem.integrable_mul hM_mem
    have hi_S : IntegrableOn (fun z ↦ diskPerturbPartialSum Ω ω h τ m z * Mϕ z) unitDisk volume :=
      hS_mem.integrable_mul hM_mem
    have hsplit : ∫ w in Ω, domainPerturbSeries Ω ω h τ w * perturbationEllipticOp τ φ w =
        (∫ z in (unitDisk : Set ℂ),
            (diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z) * Mϕ z) +
          (-((τ : ℂ) ^ (m + 1)) * ∫ z in (unitDisk : Set ℂ),
            conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1 * dϕ z) := by
      have hdiff : ∫ z in (unitDisk : Set ℂ),
            (diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z) * Mϕ z =
          (∫ z in (unitDisk : Set ℂ), diskPerturbSeries Ω ω h τ z * Mϕ z) -
            (∫ z in (unitDisk : Set ℂ), diskPerturbPartialSum Ω ω h τ m z * Mϕ z) := by
        rw [← integral_sub hi_F hi_S]
        exact setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ sub_mul _ _ _
      rw [hpull_f, ← htel, hpull_s, hdiff]
      ring
    have hdF_m := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt m
    have hφ_m := memLp_conformalPhase_mul ω hdF_m
    have h1 := norm_setIntegral_unitDisk_mul_le (hF_mem.sub hS_mem) hM_mem
    have h2 : ‖-((τ : ℂ) ^ (m + 1)) * ∫ z in (unitDisk : Set ℂ),
          conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1 * dϕ z‖ ≤
        (D₀ * (eLpNorm dϕ q' μDisk).toReal * τ) * (τ * kNorm) ^ m := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0]
      have h2a := norm_setIntegral_unitDisk_mul_le hφ_m hdϕ_mem
      have h2b : (eLpNorm (fun z ↦ conformalPhase ω z *
            TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1) q_p μDisk).toReal ≤
          kNorm ^ m * D₀ :=
        (eLpNorm_toReal_conformalPhase_mul_le ω hdF_m).trans
          (eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1_e hqtop m)
      calc τ ^ (m + 1) * ‖∫ z in (unitDisk : Set ℂ),
              conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1 * dϕ z‖
          ≤ τ ^ (m + 1) * ((kNorm ^ m * D₀) * (eLpNorm dϕ q' μDisk).toReal) :=
            mul_le_mul_of_nonneg_left
              (h2a.trans (mul_le_mul_of_nonneg_right h2b ENNReal.toReal_nonneg))
              (pow_nonneg hτ0 _)
        _ = (D₀ * (eLpNorm dϕ q' μDisk).toReal * τ) * (τ * kNorm) ^ m := by
            rw [pow_succ', mul_pow]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have ht1 := (tendsto_eLpNorm_diskPerturbSeries_sub_partialSum hα_half hα1 hH hτ0 hτ1
    (by linarith : 1 ≤ p)).mul_const (eLpNorm Mϕ q' μDisk).toReal
  rw [zero_mul] at ht1
  have ht2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hτ0 (norm_nonneg _))
    hτK).const_mul (D₀ * (eLpNorm dϕ q' μDisk).toReal * τ)
  rw [mul_zero] at ht2
  have ht_zero : Tendsto (fun m ↦
      (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z)
          q_p μDisk).toReal * (eLpNorm Mϕ q' μDisk).toReal +
        (D₀ * (eLpNorm dϕ q' μDisk).toReal * τ) * (τ * kNorm) ^ m) atTop (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  have hle0 : ‖∫ w in Ω, domainPerturbSeries Ω ω h τ w * perturbationEllipticOp τ φ w‖ ≤ 0 :=
    ge_of_tendsto ht_zero (Filter.Eventually.of_forall hbound)
  exact norm_le_zero_iff.mp hle0

/-- By Weyl's regularity lemma (`EllipticWeyl`), `domainPerturbSeries Ω ω h τ` is `C^∞` on `Ω`
and a classical solution of `perturbationEllipticOp τ f = 0` on `Ω`. -/
theorem contDiffOn_and_isClassicalEllipticSol_domainPerturbSeries {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh_cont : ContinuousOn h (frontier Ω))
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (domainPerturbSeries Ω ω h τ) Ω ∧
      IsClassicalEllipticSol τ (domainPerturbSeries Ω ω h τ) Ω :=
  contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol hΩ.isOpen hτ0 hτ1
    ((continuousOn_closure_domainPerturbSeries hΩ hωd hωb hα_half hα1 hH hτ0 hτ1).mono
      subset_closure)
    (isDistributionalEllipticSol_domainPerturbSeries hΩ hωd hωb hh_cont hα_half hα1 hH hτ0 hτ1)

/-! ### Part 2: Theorem 1 (`\label{dirprob-solv}`) and Section 1 corollaries -/

/-- **Theorem 1** (`\label{dirprob-solv}` of Bagapsh, `arXiv:2105.13063v1`):
Let `Ω` be a Jordan domain, `ω : ball 0 1 → Ω` a conformal bijection, and `h : ℂ → ℂ` a function
continuous on `frontier Ω` such that `h ∘ caratheodoryExt Ω ω` is `(C_H, α)`-Hölder on the unit
circle `sphere 0 1` for some `1 / 2 < α < 1`. Then for every `τ ∈ [0, 1)`, the perturbation power
series `domainPerturbSeries Ω ω h τ` (`f = ∑_{n=0}^∞ f_n τ^n`) converges uniformly on `closure Ω`
to a function `f ∈ C(closure Ω) ∩ C^∞(Ω)` that classically solves `perturbationEllipticOp τ f = 0`
in `Ω` and agrees with `h` on `frontier Ω`. -/
theorem dirichletProblem_solvable_of_holderOn_caratheodoryExt {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh_cont : ContinuousOn h (frontier Ω))
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    TendstoUniformlyOn (fun m w ↦ domainPerturbPartialSum Ω ω h τ m w)
        (domainPerturbSeries Ω ω h τ) atTop (closure Ω) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (domainPerturbSeries Ω ω h τ) Ω ∧
      IsDirichletProblemSol τ Ω h (domainPerturbSeries Ω ω h τ) := by
  have hunif := tendstoUniformlyOn_domainPerturbPartialSum hΩ hωd hωb hα_half hα1 hH hτ0 hτ1
  have hcl_cont := continuousOn_closure_domainPerturbSeries hΩ hωd hωb hα_half hα1 hH hτ0 hτ1
  obtain ⟨hsmooth, hclass⟩ := contDiffOn_and_isClassicalEllipticSol_domainPerturbSeries hΩ hωd hωb
    hh_cont hα_half hα1 hH hτ0 hτ1
  have hbdry := domainPerturbSeries_eqOn_frontier hΩ hωd hωb hα_half hα1 hH hτ0 hτ1
  exact ⟨hunif, hsmooth, hcl_cont, hclass, hbdry⟩

/-- **Section 1 Lindelöf / Dini-smooth boundary corollary** (`main.tex` lines 158--166):
if `Ω` is a Jordan domain, `ω : ball 0 1 → Ω` is a conformal bijection whose derivative `deriv ω`
admits a continuous extension to `closedBall 0 1`, and `h` is `(C_h, α)`-Hölder on `frontier Ω`
with `1 / 2 < α < 1`, then for every `τ ∈ [0, 1)` the perturbation power series converges uniformly
on `closure Ω` to a classical (`C^∞(Ω) ∩ C(closure Ω)`) solution of the Dirichlet problem for
`perturbationEllipticOp τ` with boundary data `h`. -/
theorem dirichletProblem_solvable_of_continuousOn_deriv {Ω : Set ℂ} {ω h : ℂ → ℂ} {C_h α : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh : HolderOnWith C_h α h (frontier Ω))
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hg : ∃ g : ℂ → ℂ, ContinuousOn g (Metric.closedBall 0 1) ∧
      Set.EqOn g (deriv ω) (Metric.ball 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    TendstoUniformlyOn (fun m w ↦ domainPerturbPartialSum Ω ω h τ m w)
        (domainPerturbSeries Ω ω h τ) atTop (closure Ω) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (domainPerturbSeries Ω ω h τ) Ω ∧
      IsDirichletProblemSol τ Ω h (domainPerturbSeries Ω ω h τ) := by
  obtain ⟨C_H, hH⟩ :=
    exists_holderOnWith_comp_caratheodoryExt_of_continuousOn_deriv hΩ hωd hωb hh hg
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  exact dirichletProblem_solvable_of_holderOn_caratheodoryExt hΩ hωd hωb (hh.continuousOn hα0)
    hα_half hα1 hH hτ0 hτ1

private lemma isJordanDomain_image_cle {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (T : ℂ ≃L[ℝ] ℂ) : TauCeti.IsJordanDomain (T '' Ω) := by
  let e : ℂ ≃ₜ ℂ := T.toHomeomorph
  refine ⟨e.isOpenMap Ω hΩ.isOpen, hΩ.isConnected.image _ T.continuous.continuousOn,
    T.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ.isBounded, ?_⟩
  change TauCeti.IsJordanCurve (frontier (e '' Ω))
  rw [← e.image_frontier Ω]
  exact hΩ.isJordanCurve_frontier.image_homeomorph e

/-- **Dirichlet solvability via canonical real-linear reduction** (`main.tex` Section 1
`\eqref{el-eq}`, `\eqref{el-sys}`, `\eqref{L}` + Theorem 1):
given a real-linear coordinate equivalence `T : ℂ ≃L[ℝ] ℂ` and parameters `κ ∈ ℂ` and
`τ ∈ [0, 1)` reducing `secondOrderComplexPDE a b c (g ∘ T) z = κ * perturbationEllipticOp τ g (T z)`
(as constructed in `exists_canonical_reduction_of_isStronglyEllipticCoeffs`), if `Ω` is a Jordan
domain, `ω : ball 0 1 → T '' Ω` is a conformal bijection onto the transformed Jordan domain
`T '' Ω`, and `(h ∘ T.symm) ∘ caratheodoryExt (T '' Ω) ω` is `(C_H, α)`-Hölder on `sphere 0 1`
(`1 / 2 < α < 1`), then the pulled-back perturbation series
`domainPerturbSeries (T '' Ω) ω (h ∘ T.symm) τ ∘ T` converges uniformly on `closure Ω` to a
classical (`C^∞(Ω) ∩ C(closure Ω)`) solution of `secondOrderComplexPDE a b c f z = 0` on `Ω`
agreeing with `h` on `frontier Ω`. -/
theorem dirichletProblem_solvable_of_canonical_reduction {a b c κ : ℂ} {τ : ℝ}
    (T : ℂ ≃L[ℝ] ℂ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hred : ∀ (g : ℂ → ℂ) (z : ℂ), ContDiffAt ℝ 2 g (T z) →
      secondOrderComplexPDE a b c (g ∘ T) z = κ * perturbationEllipticOp τ g (T z))
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) (T '' Ω))
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α ((h ∘ T.symm) ∘ caratheodoryExt (T '' Ω) ω) (Metric.sphere 0 1)) :
    let f := domainPerturbSeries (T '' Ω) ω (h ∘ T.symm) τ ∘ T
    TendstoUniformlyOn (fun m z ↦ domainPerturbPartialSum (T '' Ω) ω (h ∘ T.symm) τ m (T z))
        f atTop (closure Ω) ∧
      ContinuousOn f (closure Ω) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      (∀ z ∈ Ω, secondOrderComplexPDE a b c f z = 0) ∧ Set.EqOn f h (frontier Ω) := by
  intro f
  have hΩ' : TauCeti.IsJordanDomain (T '' Ω) := isJordanDomain_image_cle hΩ T
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  have hh'_cont : ContinuousOn (h ∘ T.symm) (frontier (T '' Ω)) :=
    continuousOn_frontier_of_holderOn_caratheodoryExt hΩ' hωd hωb hα0 hH
  obtain ⟨hunif_g, hsmooth_g, hcl_g, hclass_g, hbdry_g⟩ :=
    dirichletProblem_solvable_of_holderOn_caratheodoryExt hΩ' hωd hωb hh'_cont hα_half hα1 hH
      hτ0 hτ1
  have hmaps_cl : Set.MapsTo T (closure Ω) (closure (T '' Ω)) :=
    (Set.mapsTo_image T Ω).closure T.continuous
  refine ⟨(hunif_g.comp T).mono hmaps_cl, hcl_g.comp T.continuous.continuousOn hmaps_cl,
    hsmooth_g.comp T.contDiff.contDiffOn (Set.mapsTo_image T Ω), ?_, ?_⟩
  · intro z hz
    have hTz : T z ∈ T '' Ω := Set.mem_image_of_mem T hz
    have hg_cd : ContDiffAt ℝ 2 (domainPerturbSeries (T '' Ω) ω (h ∘ T.symm) τ) (T z) :=
      hclass_g.1.contDiffAt (hΩ'.isOpen.mem_nhds hTz)
    rw [hred _ z hg_cd, hclass_g.2 (T z) hTz, mul_zero]
  · intro z hz
    simp only [f, Function.comp_apply]
    let e : ℂ ≃ₜ ℂ := T.toHomeomorph
    have hTz : T z ∈ frontier (T '' Ω) := by
      change e z ∈ frontier (e '' Ω)
      rw [← e.image_frontier Ω]
      exact Set.mem_image_of_mem e hz
    rw [hbdry_g hTz, Function.comp_apply, T.symm_apply_apply]

/-- **Dirichlet solvability for general skew-symmetric strongly elliptic constant-coefficient
systems** (`main.tex` Section 1 `\eqref{el-eq}`, `\eqref{el-sys}`, `\eqref{L}` + Theorem 1):
if `(a, b, c)` is strongly elliptic (`IsStronglyEllipticCoeffs a b c`), then there exist a
real-linear coordinate equivalence `T : ℂ ≃L[ℝ] ℂ`, `κ ∈ ℂ` (`κ ≠ 0`), and `τ ∈ [0, 1)` reducing
`secondOrderComplexPDE a b c (g ∘ T) z = κ * perturbationEllipticOp τ g (T z)` on `C²` functions
such that for every Jordan domain `Ω`, conformal bijection `ω : ball 0 1 → T '' Ω` onto the
transformed Jordan domain `T '' Ω`, `1 / 2 < α < 1`, and boundary function `h` with
`(h ∘ T.symm) ∘ caratheodoryExt (T '' Ω) ω ∈ C^α(𝕋)`, the pulled-back perturbation series
`f = domainPerturbSeries (T '' Ω) ω (h ∘ T.symm) τ ∘ T` converges uniformly on `closure Ω` to a
classical (`C^∞(Ω) ∩ C(closure Ω)`) solution of `secondOrderComplexPDE a b c f z = 0` on `Ω`
agreeing with `h` on `frontier Ω`. -/
theorem exists_canonical_reduction_and_dirichlet_sol_of_isStronglyEllipticCoeffs {a b c : ℂ}
    (hstrong : IsStronglyEllipticCoeffs a b c) :
    ∃ (T : ℂ ≃L[ℝ] ℂ) (κ : ℂ) (τ : ℝ), κ ≠ 0 ∧ 0 ≤ τ ∧ τ < 1 ∧
      (∀ (g : ℂ → ℂ) (z : ℂ), ContDiffAt ℝ 2 g (T z) →
        secondOrderComplexPDE a b c (g ∘ T) z = κ * perturbationEllipticOp τ g (T z)) ∧
      ∀ {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0},
        TauCeti.IsJordanDomain Ω →
        DifferentiableOn ℂ ω (Metric.ball 0 1) → Set.BijOn ω (Metric.ball 0 1) (T '' Ω) →
        1 / 2 < α → α < 1 →
        HolderOnWith C_H α ((h ∘ T.symm) ∘ caratheodoryExt (T '' Ω) ω) (Metric.sphere 0 1) →
        let f := domainPerturbSeries (T '' Ω) ω (h ∘ T.symm) τ ∘ T
        TendstoUniformlyOn (fun m z ↦ domainPerturbPartialSum (T '' Ω) ω (h ∘ T.symm) τ m (T z))
            f atTop (closure Ω) ∧
          ContinuousOn f (closure Ω) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
          (∀ z ∈ Ω, secondOrderComplexPDE a b c f z = 0) ∧ Set.EqOn f h (frontier Ω) := by
  obtain ⟨T, κ, τ, hκ, hτ0, hτ1, hred⟩ :=
    exists_canonical_reduction_of_isStronglyEllipticCoeffs hstrong
  exact ⟨T, κ, τ, hκ, hτ0, hτ1, hred, fun hΩ hωd hωb hα_half hα1 hH ↦
    dirichletProblem_solvable_of_canonical_reduction T hτ0 hτ1 hred hΩ hωd hωb hα_half hα1 hH⟩

/-! ### Part 3: Joint non-vacuity witness on a genuine non-holomorphic target -/

/-- Intended-domain joint non-vacuity check for Theorem 1: on the Jordan domain `Ω = ball 0 1`
with conformal map `ω = id`, Hölder exponent `α = 3 / 4 ∈ (1 / 2, 1)`, perturbation parameter
`τ = 1 / 2 ∈ [0, 1)`, and the non-holomorphic function `h z = (z - (1 / 2 : ℂ) * conj z) ^ 2`
(whose antiholomorphic derivative at `1 / 2` is `-1 / 4 ≠ 0`), all hypotheses of
`dirichletProblem_solvable_of_holderOn_caratheodoryExt` hold jointly and the perturbation series
`domainPerturbSeries (ball 0 1) id h (1 / 2)` converges uniformly on `closedBall 0 1` to a smooth
classical Dirichlet solution agreeing with `h` on `sphere 0 1`. -/
theorem theorem1_nonholomorphic_witness :
    let Ω : Set ℂ := Metric.ball 0 1
    let ω : ℂ → ℂ := id
    let τ : ℝ := 1 / 2
    let α : ℝ≥0 := 3 / 4
    let h : ℂ → ℂ := fun z ↦ (z - (τ : ℂ) * conj z) ^ 2
    TauCeti.IsJordanDomain Ω ∧
      TauCeti.conjWirtingerDeriv h (1 / 2 : ℂ) 1 ≠ 0 ∧
      (∃ C_H : ℝ≥0, HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) ∧
      TendstoUniformlyOn (fun m w ↦ domainPerturbPartialSum Ω ω h τ m w)
        (domainPerturbSeries Ω ω h τ) atTop (closure Ω) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (domainPerturbSeries Ω ω h τ) Ω ∧
      IsDirichletProblemSol τ Ω h (domainPerturbSeries Ω ω h τ) := by
  intro Ω ω τ α h
  have hΩ : TauCeti.IsJordanDomain Ω := TauCeti.isJordanDomain_ball 0 one_pos
  have hωd : DifferentiableOn ℂ ω (Metric.ball 0 1) := differentiableOn_id
  have hωb : Set.BijOn ω (Metric.ball 0 1) Ω := Set.bijOn_id (Metric.ball 0 1)
  have hnonhol : TauCeti.conjWirtingerDeriv h (1 / 2 : ℂ) 1 ≠ 0 := by
    have hL : HasFDerivAt (fun t : ℂ ↦ t - (τ : ℂ) * conj t)
        (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap)
        (1 / 2 : ℂ) :=
      (hasFDerivAt_id _).sub ((Complex.conjCLE.hasFDerivAt (x := (1 / 2 : ℂ))).const_mul (τ : ℂ))
    have hfderiv : fderiv ℝ h (1 / 2 : ℂ) = (2 * ((1 / 2 : ℂ) - (τ : ℂ) * conj (1 / 2 : ℂ))) •
        (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) := by
      rw [(hL.pow 2).fderiv]; ext v; simp [smul_eq_mul]
    rw [TauCeti.conjWirtingerDeriv_apply, hfderiv]
    simp only [τ, smul_eq_mul, mul_one, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, map_one, map_ofNat,
      Complex.conj_I]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  have hlip_h : LipschitzOnWith 6 h (Metric.closedBall 0 1) := by
    have hdiff_h : ∀ z : ℂ, HasFDerivAt h
        ((2 * (z - (τ : ℂ) * conj z)) •
          (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap)) z := by
      intro z
      have hLz : HasFDerivAt (fun t : ℂ ↦ t - (τ : ℂ) * conj t)
          (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) z :=
        (hasFDerivAt_id z).sub ((Complex.conjCLE.hasFDerivAt (x := z)).const_mul (τ : ℂ))
      convert hLz.pow 2 using 1
      ext v; simp [smul_eq_mul]
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ ↦ (hdiff_h z).hasFDerivWithinAt) (fun z hz ↦ ?_) (convex_closedBall 0 1)
    rw [ ← NNReal.coe_le_coe, coe_nnNorm, norm_smul]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hτ_norm : ‖(τ : ℂ)‖ = 1 / 2 := by
      dsimp [τ]; norm_num
    have h1 : ‖2 * (z - (τ : ℂ) * conj z)‖ ≤ 3 := by
      rw [norm_mul, norm_ofNat]
      have hsub : ‖z - (τ : ℂ) * conj z‖ ≤ 3 / 2 := by
        calc ‖z - (τ : ℂ) * conj z‖
            ≤ ‖z‖ + ‖(τ : ℂ) * conj z‖ := norm_sub_le _ _
          _ = ‖z‖ + (1 / 2) * ‖z‖ := by rw [norm_mul, hτ_norm, Complex.norm_conj]
          _ ≤ 3 / 2 := by linarith
      linarith
    have h2 : ‖ContinuousLinearMap.id ℝ ℂ -
        (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap‖ ≤ 3 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_id, norm_smul, hτ_norm]
      have hconj_norm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      linarith
    calc ‖2 * (z - (τ : ℂ) * conj z)‖ *
          ‖ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap‖
        ≤ 3 * (3 / 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ ≤ (6 : ℝ≥0) := by norm_num
  have hfr_sub : frontier Ω ⊆ Metric.closedBall 0 1 := by
    dsimp [Ω]; rw [frontier_ball 0 one_ne_zero]; exact sphere_subset_closedBall
  have hlip_fr : HolderOnWith 6 1 h (frontier Ω) :=
    (hlip_h.mono hfr_sub).holderOnWith
  have hdiam : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, edist x y ≤ (2 : ℝ≥0) := by
    intro x hx y hy
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfr_sub hx)
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfr_sub hy)
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_of_le_toReal (by norm_num; linarith [norm_sub_le x y])
  have hα_le : α ≤ 1 := by rw [← NNReal.coe_le_coe]; dsimp [α]; norm_num
  have hα_pos : 0 < α := by rw [← NNReal.coe_lt_coe]; dsimp [α]; norm_num
  have hh_holder : HolderOnWith (6 * (2 : ℝ≥0) ^ ((1 : ℝ) - (α : ℝ))) α h (frontier Ω) :=
    hlip_fr.of_le hdiam hα_le
  have hg : ∃ g : ℂ → ℂ, ContinuousOn g (Metric.closedBall 0 1) ∧
      Set.EqOn g (deriv ω) (Metric.ball 0 1) :=
    ⟨fun _ ↦ 1, continuousOn_const, fun z _ ↦ by simp [ω]⟩
  obtain ⟨C_H, hH⟩ :=
    exists_holderOnWith_comp_caratheodoryExt_of_continuousOn_deriv hΩ hωd hωb hh_holder hg
  have hα_half : 1 / 2 < α := by rw [← NNReal.coe_lt_coe]; dsimp [α]; norm_num
  have hα1 : α < 1 := by rw [← NNReal.coe_lt_coe]; dsimp [α]; norm_num
  have hτ0 : 0 ≤ τ := by dsimp [τ]; norm_num
  have hτ1 : τ < 1 := by dsimp [τ]; norm_num
  obtain ⟨hunif, hsmooth, hsol⟩ := dirichletProblem_solvable_of_holderOn_caratheodoryExt hΩ hωd hωb
    (hh_holder.continuousOn hα_pos) hα_half hα1 hH hτ0 hτ1
  exact ⟨hΩ, hnonhol, ⟨C_H, hH⟩, hunif, hsmooth, hsol⟩

end Papers.arxiv_2105_13063
end
