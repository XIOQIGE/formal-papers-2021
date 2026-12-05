module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09445.KineticScheme
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 5 Numerical Benchmarks, Collision Operators, and Intended-Domain Witnesses

This module formalizes under standard Lean axioms Section 5 of
`main.tex` (`arXiv:2106.09445v1`), building on
`Papers.arxiv_2106_09445.KineticScheme`.

## Main declarations

* **1D isotropic scattering benchmark**:
  `Papers.arxiv_2106_09445.oneDimIsotropicCollision`,
  `Papers.arxiv_2106_09445.oneDimIsotropicCollision_eq_linearBoltzmannOp`,
  `Papers.arxiv_2106_09445.oneDimIsotropicCollision_mass_conservation`,
  `Papers.arxiv_2106_09445.oneDimIsotropicCollision_mbEntropy_dissipation`,
  `Papers.arxiv_2106_09445.oneDimIsotropicCollision_equilibrium_iff`.
* **2D unit-disc isotropic collision erratum & repair**:
  `Papers.arxiv_2106_09445.twoDimDisc`,
  `Papers.arxiv_2106_09445.twoDimDisc_eq_ball`,
  `Papers.arxiv_2106_09445.twoDimCollisionLiteral`,
  `Papers.arxiv_2106_09445.twoDimCollisionNormalized`,
  `Papers.arxiv_2106_09445.twoDimCollisionLiteral_not_mass_conserving`,
  `Papers.arxiv_2106_09445.twoDimCollisionNormalized_eq_linearBoltzmannOp`,
  `Papers.arxiv_2106_09445.twoDimCollisionNormalized_mass_conserving`.
* **2D periodic $M_1$ mesh, initial data & entropy dissipation**:
  `Papers.arxiv_2106_09445.periodic2DGrid`,
  `Papers.arxiv_2106_09445.periodic2DVFlux`,
  `Papers.arxiv_2106_09445.periodic2DGrid100`,
  `Papers.arxiv_2106_09445.monomial2DM1`,
  `Papers.arxiv_2106_09445.periodic2DInitMoment`,
  `Papers.arxiv_2106_09445.periodic2DInitMoment_u0_bounds`,
  `Papers.arxiv_2106_09445.periodic2DInitMoment_flux_norm_lt_one`,
  `Papers.arxiv_2106_09445.periodic2DInitMoment_mem_interior_mbRealizableSet`,
  `Papers.arxiv_2106_09445.periodic2D_upwind_entropy_dissipation`.
* **Joint intended-domain witness**:
  `Papers.arxiv_2106_09445.joint_1d_m1_intended_domain_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`):
* `\label{tab_2D_setup}` (lines 929–948): `periodic2DGrid`, `periodic2DGrid100`.
* `\label{sec_numResults}` (lines 975–1133): `oneDimIsotropicCollision`,
  `oneDimIsotropicCollision_mass_conservation`, `oneDimIsotropicCollision_equilibrium_iff`,
  `twoDimDisc`, `twoDimCollisionLiteral`, `twoDimCollisionNormalized`, `monomial2DM1`,
  `periodic2DInitMoment`, `periodic2DInitMoment_mem_interior_mbRealizableSet`,
  `periodic2D_upwind_entropy_dissipation`, and `joint_1d_m1_intended_domain_witness`.

## Formalization Notes

* Line 1073 of `arXiv:2106.09445v1`: on the 2D unit velocity disc
  $\mathbf{V} = \{v \in \mathbb{R}^2 : \|v\|_2 < 1\}$ of area $\pi$, the literal isotropic
  collision operator $\sigma((2\pi)^{-1}\langle f \rangle - f)$ fails mass conservation for
  $\sigma \ne 0$ (`twoDimCollisionLiteral_not_mass_conserving`), whereas the area-normalized
  factor $\pi^{-1}$ restores mass conservation (`twoDimCollisionNormalized_mass_conserving`);
  the 2D periodic benchmark sets $\sigma = 0$.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2106_09445

/-! ### 1. 1D Isotropic Scattering Operator and H-Theorem -/

section OneDimIsotropic

/-- 1D isotropic scattering collision operator:
$Q(f)(\mu) = \sigma\left(\frac{1}{2}\int_{-1}^1 f(v)\,dv - f(\mu)\right)$. -/
def oneDimIsotropicCollision (σ : ℝ) (f : ℝ → ℝ) (μ : ℝ) : ℝ :=
  σ * ((1 / 2 : ℝ) * velAvg volume (Set.Icc (-1 : ℝ) 1) f - f μ)

theorem oneDimIsotropicCollision_def (σ : ℝ) (f : ℝ → ℝ) :
    oneDimIsotropicCollision σ f =
      fun μ ↦ σ * ((1 / 2 : ℝ) * velAvg volume (Set.Icc (-1 : ℝ) 1) f - f μ) := rfl

@[simp, grind =]
theorem oneDimIsotropicCollision_apply (σ : ℝ) (f : ℝ → ℝ) (μ : ℝ) :
    oneDimIsotropicCollision σ f μ =
      σ * ((1 / 2 : ℝ) * velAvg volume (Set.Icc (-1 : ℝ) 1) f - f μ) := rfl

private lemma volume_real_Icc_neg_one_one :
    (volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Measure.real, Real.volume_Icc]
  norm_num

/-- For any integrable `f` on `[-1, 1]`, `oneDimIsotropicCollision σ f` equals
`linearBoltzmannOp volume (Set.Icc (-1) 1) (fun _ _ ↦ σ / 2) f`. -/
theorem oneDimIsotropicCollision_eq_linearBoltzmannOp (σ : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) (μ : ℝ) :
    oneDimIsotropicCollision σ f μ =
      linearBoltzmannOp volume (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ σ / 2) f μ := by
  rw [oneDimIsotropicCollision_apply, linearBoltzmannOp_apply, velAvg_def]
  have hsub : (fun vStar : ℝ ↦ (σ / 2) * (f vStar - f μ)) =
      fun vStar ↦ (σ / 2) * f vStar - (σ / 2) * f μ := by ext vStar; ring
  have h1 : IntegrableOn (fun vStar : ℝ ↦ (σ / 2) * f vStar) (Set.Icc (-1 : ℝ) 1) volume :=
    hf.const_mul (σ / 2)
  have h2 : IntegrableOn (fun _ : ℝ ↦ (σ / 2) * f μ) (Set.Icc (-1 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_Icc
  rw [hsub, integral_sub h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul,
    volume_real_Icc_neg_one_one]
  ring

/-- Mass conservation (`m₀ ≡ 1` is a collision invariant) for `oneDimIsotropicCollision σ`. -/
theorem oneDimIsotropicCollision_mass_conservation (σ : ℝ) :
    IsCollisionInvariant (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)
      {f : ℝ → ℝ | IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume}
      (oneDimIsotropicCollision σ) (fun _ ↦ 1) := by
  intro f hf
  rw [velAvg_def]
  have hcongr : ∫ v in Set.Icc (-1 : ℝ) 1, (1 : ℝ) * oneDimIsotropicCollision σ f v ∂volume =
      ∫ v in Set.Icc (-1 : ℝ) 1,
        (σ / 2) * velAvg volume (Set.Icc (-1 : ℝ) 1) f - σ * f v ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [oneDimIsotropicCollision_apply]; ring
  have h1 : IntegrableOn (fun _ : ℝ ↦ (σ / 2) * velAvg volume (Set.Icc (-1 : ℝ) 1) f)
      (Set.Icc (-1 : ℝ) 1) volume := continuousOn_const.integrableOn_Icc
  have h2 : IntegrableOn (fun v : ℝ ↦ σ * f v) (Set.Icc (-1 : ℝ) 1) volume := hf.const_mul σ
  rw [hcongr, integral_sub h1 h2, setIntegral_const, smul_eq_mul, volume_real_Icc_neg_one_one,
    integral_const_mul, ← velAvg_def]
  ring

private lemma real_Icc_pos_on_open (U : Set ℝ) (hU : IsOpen U)
    (hne : (U ∩ Set.Icc (-1 : ℝ) 1).Nonempty) :
    0 < (volume : Measure ℝ) (U ∩ Set.Icc (-1 : ℝ) 1) := by
  rcases hne with ⟨x, hxU, _, _⟩
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  let a : ℝ := max (-1 : ℝ) (x - ε / 2)
  let b : ℝ := min (1 : ℝ) (x + ε / 2)
  have hab : a < b := by
    dsimp only [a, b]
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ U ∩ Set.Icc (-1 : ℝ) 1 := fun y hy ↦ by
    have hya : -1 ≤ y := (le_max_left (-1) (x - ε / 2)).trans hy.1.le
    have hyb : y ≤ 1 := hy.2.le.trans (min_le_left 1 (x + ε / 2))
    have hyx : |y - x| < ε := by
      have h1 : x - ε / 2 < y := (le_max_right (-1) (x - ε / 2)).trans_lt hy.1
      have h2 : y < x + ε / 2 := hy.2.trans_le (min_le_right 1 (x + ε / 2))
      rw [abs_lt]; constructor <;> linarith
    exact ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using hyx), hya, hyb⟩
  have hpos : 0 < (volume : Measure ℝ) (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  exact hpos.trans_le (measure_mono hsub)

/-- Maxwell–Boltzmann entropy dissipation for `oneDimIsotropicCollision σ` with `0 ≤ σ`. -/
theorem oneDimIsotropicCollision_mbEntropy_dissipation {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_pos : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, 0 < f μ) :
    velAvg volume (Set.Icc (-1 : ℝ) 1)
      (fun μ ↦ mbEntropyDeriv (f μ) * oneDimIsotropicCollision σ f μ) ≤ 0 := by
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume := hf_cont.integrableOn_Icc
  have hcongr : velAvg volume (Set.Icc (-1 : ℝ) 1)
      (fun μ ↦ mbEntropyDeriv (f μ) * oneDimIsotropicCollision σ f μ) =
      velAvg volume (Set.Icc (-1 : ℝ) 1) (fun μ ↦ mbEntropyDeriv (f μ) *
        linearBoltzmannOp volume (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ σ / 2) f μ) := by
    rw [velAvg_def, velAvg_def]
    refine setIntegral_congr_fun measurableSet_Icc fun μ _ ↦ ?_
    rw [oneDimIsotropicCollision_eq_linearBoltzmannOp σ hf_int μ]
  rw [hcongr]
  have hfin_prod : ((volume : Measure ℝ).prod volume)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hcont_prod : ContinuousOn (fun p : ℝ × ℝ ↦
      mbEntropyDeriv (f p.2) * ((σ / 2) * (f p.1 - f p.2)))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hηf : ContinuousOn (fun v ↦ mbEntropyDeriv (f v)) (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_mbEntropyDeriv.comp hf_cont hf_pos
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ mbEntropyDeriv (f p.2))
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      hηf.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      hf_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      hf_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact h1.mul (continuousOn_const.mul (h2.sub h3))
  refine velAvg_mul_linearBoltzmannOp_nonpos (Set.Icc (-1 : ℝ) 1) measurableSet_Icc
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by linarith) strictMonoOn_mbEntropyDeriv.monotoneOn
    (fun z ⟨μ, hμ, hz⟩ ↦ hz ▸ hf_pos μ hμ) ?_
  exact hcont_prod.integrableOn_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc) Subset.rfl hfin_prod

/-- **Equilibrium characterization** for `oneDimIsotropicCollision σ` when `0 < σ`. -/
theorem oneDimIsotropicCollision_equilibrium_iff {σ : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_pos : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, 0 < f μ) :
    (velAvg volume (Set.Icc (-1 : ℝ) 1)
        (fun μ ↦ mbEntropyDeriv (f μ) * oneDimIsotropicCollision σ f μ) = 0 ↔
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, oneDimIsotropicCollision σ f μ = 0) ∧
    ((∀ μ ∈ Set.Icc (-1 : ℝ) 1, oneDimIsotropicCollision σ f μ = 0) ↔
      ∃ c ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1, f μ = c) := by
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume := hf_cont.integrableOn_Icc
  have hcongr1 : velAvg volume (Set.Icc (-1 : ℝ) 1)
      (fun μ ↦ mbEntropyDeriv (f μ) * oneDimIsotropicCollision σ f μ) =
      velAvg volume (Set.Icc (-1 : ℝ) 1) (fun μ ↦ mbEntropyDeriv (f μ) *
        linearBoltzmannOp volume (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ σ / 2) f μ) := by
    rw [velAvg_def, velAvg_def]
    refine setIntegral_congr_fun measurableSet_Icc fun μ _ ↦ ?_
    rw [oneDimIsotropicCollision_eq_linearBoltzmannOp σ hf_int μ]
  have hcongr2 : (∀ μ ∈ Set.Icc (-1 : ℝ) 1, oneDimIsotropicCollision σ f μ = 0) ↔
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        linearBoltzmannOp volume (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ σ / 2) f μ = 0 :=
    forall₂_congr fun μ _ ↦ by rw [oneDimIsotropicCollision_eq_linearBoltzmannOp σ hf_int μ]
  rw [hcongr1, hcongr2]
  exact linearBoltzmannOp_hTheorem (Set.Icc (-1 : ℝ) 1) isCompact_Icc measurableSet_Icc
    ⟨0, by norm_num, by norm_num⟩ real_Icc_pos_on_open continuousOn_const (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by linarith) continuousOn_mbEntropyDeriv strictMonoOn_mbEntropyDeriv
    hf_cont (fun z ⟨μ, hμ, hz⟩ ↦ hz ▸ hf_pos μ hμ)

end OneDimIsotropic

/-! ### 2. 2D Unit-Disc Collision Operator and Normalization Erratum -/

section TwoDimCollision

/-- Open 2D unit velocity disc $\mathbf{V} = \{v \in \mathbb{R}^2 : \|v\|_2 < 1\}$. -/
def twoDimDisc : Set (EuclideanSpace ℝ (Fin 2)) := {v | ‖v‖ < 1}

/-- Equivalence between `twoDimDisc` and the open unit ball `Metric.ball 0 1` in `ℝ²`. -/
theorem twoDimDisc_eq_ball : twoDimDisc = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext v; simp [twoDimDisc, Metric.mem_ball, dist_zero_right]

private lemma twoDimDisc_volume_real :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real twoDimDisc = Real.pi := by
  rw [twoDimDisc_eq_ball, Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- Literal 2D isotropic collision operator $\sigma((2\pi)^{-1}\langle f \rangle - f(v))$. -/
def twoDimCollisionLiteral (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ * ((1 / (2 * Real.pi)) * velAvg volume twoDimDisc f - f v)

theorem twoDimCollisionLiteral_def (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    twoDimCollisionLiteral σ f =
      fun v ↦ σ * ((1 / (2 * Real.pi)) * velAvg volume twoDimDisc f - f v) := rfl

@[simp, grind =]
theorem twoDimCollisionLiteral_apply (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    twoDimCollisionLiteral σ f v =
      σ * ((1 / (2 * Real.pi)) * velAvg volume twoDimDisc f - f v) := rfl

/-- Area-normalized 2D isotropic collision operator on the unit disc of area $\pi$:
$\sigma(\pi^{-1}\langle f \rangle - f(v))$. -/
def twoDimCollisionNormalized (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ * ((1 / Real.pi) * velAvg volume twoDimDisc f - f v)

theorem twoDimCollisionNormalized_def (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    twoDimCollisionNormalized σ f =
      fun v ↦ σ * ((1 / Real.pi) * velAvg volume twoDimDisc f - f v) := rfl

@[simp, grind =]
theorem twoDimCollisionNormalized_apply (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    twoDimCollisionNormalized σ f v =
      σ * ((1 / Real.pi) * velAvg volume twoDimDisc f - f v) := rfl

/-- When `σ = 0`, `twoDimCollisionLiteral 0 f v` vanishes identically. -/
theorem twoDimCollisionLiteral_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    twoDimCollisionLiteral 0 f v = 0 := by
  simp [twoDimCollisionLiteral_apply]

/-- **Source erratum counterexample**: on `twoDimDisc` of area $\pi$, the literal
2D collision operator fails mass conservation whenever $\sigma \ne 0$: for the constant unit
density $f \equiv 1$, $\langle Q_{\mathrm{lit}}(1) \rangle = -\sigma \pi / 2 \ne 0$. -/
theorem twoDimCollisionLiteral_not_mass_conserving {σ : ℝ} (hσ : σ ≠ 0) :
    velAvg volume twoDimDisc (twoDimCollisionLiteral σ (fun _ ↦ 1)) = -(σ * Real.pi / 2) ∧
    velAvg volume twoDimDisc (twoDimCollisionLiteral σ (fun _ ↦ 1)) ≠ 0 := by
  have h1 : velAvg volume twoDimDisc (fun _ ↦ (1 : ℝ)) = Real.pi := by
    rw [velAvg_const, twoDimDisc_volume_real, mul_one]
  have hval : velAvg volume twoDimDisc (twoDimCollisionLiteral σ (fun _ ↦ 1)) =
      -(σ * Real.pi / 2) := by
    have hfun : twoDimCollisionLiteral σ (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ σ * ((1 / (2 * Real.pi)) * Real.pi - 1) := by
      ext v; rw [twoDimCollisionLiteral_apply, h1]
    rw [hfun, velAvg_const, twoDimDisc_volume_real]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero hσ Real.pi_pos.ne') (by norm_num))

/-- The area-normalized 2D collision operator equals
`linearBoltzmannOp volume twoDimDisc (fun _ _ ↦ σ / Real.pi) f` on integrable `f`. -/
theorem twoDimCollisionNormalized_eq_linearBoltzmannOp (σ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f twoDimDisc volume)
    (v : EuclideanSpace ℝ (Fin 2)) :
    twoDimCollisionNormalized σ f v =
      linearBoltzmannOp volume twoDimDisc (fun _ _ ↦ σ / Real.pi) f v := by
  rw [twoDimCollisionNormalized_apply, linearBoltzmannOp_apply, velAvg_def]
  have hsub : (fun vStar : EuclideanSpace ℝ (Fin 2) ↦ (σ / Real.pi) * (f vStar - f v)) =
      fun vStar ↦ (σ / Real.pi) * f vStar - (σ / Real.pi) * f v := by ext vStar; ring
  have h1 : IntegrableOn (fun vStar : EuclideanSpace ℝ (Fin 2) ↦ (σ / Real.pi) * f vStar)
      twoDimDisc volume := hf.const_mul (σ / Real.pi)
  have h2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (σ / Real.pi) * f v)
      twoDimDisc volume := by
    rw [twoDimDisc_eq_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  rw [hsub, integral_sub h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul,
    twoDimDisc_volume_real]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- **Repaired 2D mass conservation**: `twoDimCollisionNormalized σ` preserves mass on all
integrable densities over `twoDimDisc`. -/
theorem twoDimCollisionNormalized_mass_conserving (σ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f twoDimDisc volume) :
    velAvg volume twoDimDisc (twoDimCollisionNormalized σ f) = 0 := by
  rw [velAvg_def]
  have hcongr : ∫ v in twoDimDisc, twoDimCollisionNormalized σ f v ∂volume =
      ∫ v in twoDimDisc, (σ / Real.pi) * velAvg volume twoDimDisc f - σ * f v ∂volume := by
    refine setIntegral_congr_fun (twoDimDisc_eq_ball ▸ measurableSet_ball) fun v _ ↦ ?_
    rw [twoDimCollisionNormalized_apply]; ring
  have h1 : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (σ / Real.pi) * velAvg volume twoDimDisc f)
      twoDimDisc volume := by
    rw [twoDimDisc_eq_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have h2 : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) ↦ σ * f v) twoDimDisc volume :=
    hf.const_mul σ
  rw [hcongr, integral_sub h1 h2, setIntegral_const, smul_eq_mul, twoDimDisc_volume_real,
    integral_const_mul, ← velAvg_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

end TwoDimCollision

/-! ### 3. 2D Periodic $M_1$ Initial Data, Interior Realizability, and Entropy Dissipation -/

section Periodic2DBenchmark

/-- 2D $M_1$ monomial basis $m(v) = (1, v_x, v_y)^T$ in `MomentSpace 2`. -/
def monomial2DM1 (v : EuclideanSpace ℝ (Fin 2)) : MomentSpace 2 :=
  WithLp.toLp 2 ![1, v.ofLp 0, v.ofLp 1]

theorem monomial2DM1_def (v : EuclideanSpace ℝ (Fin 2)) :
    monomial2DM1 v = WithLp.toLp 2 ![1, v.ofLp 0, v.ofLp 1] := rfl

@[simp, grind =]
theorem monomial2DM1_ofLp (v : EuclideanSpace ℝ (Fin 2)) :
    (monomial2DM1 v).ofLp = ![1, v.ofLp 0, v.ofLp 1] := rfl

/-- Initial moment vector for the 2D periodic $M_1$ test case:
$u_0 = 1.5 + \cos(2\pi x)\cos(2\pi y)$, $u_1 = 0.3 u_0$, $u_2 = 0.3 u_0$. -/
def periodic2DInitMoment (x y : ℝ) : MomentSpace 2 :=
  let u0 : ℝ := 1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
  WithLp.toLp 2 ![u0, 0.3 * u0, 0.3 * u0]

theorem periodic2DInitMoment_def (x y : ℝ) :
    periodic2DInitMoment x y =
      let u0 : ℝ := 1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
      WithLp.toLp 2 ![u0, 0.3 * u0, 0.3 * u0] := rfl

@[simp, grind =]
theorem periodic2DInitMoment_ofLp (x y : ℝ) :
    (periodic2DInitMoment x y).ofLp =
      let u0 : ℝ := 1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
      ![u0, 0.3 * u0, 0.3 * u0] := rfl

/-- Uniform density bounds $0.5 \le u_0(x, y) \le 2.5$ for the 2D periodic $M_1$ initial
condition. -/
theorem periodic2DInitMoment_u0_bounds (x y : ℝ) :
    (0.5 : ℝ) ≤ (periodic2DInitMoment x y).ofLp 0 ∧
      (periodic2DInitMoment x y).ofLp 0 ≤ 2.5 := by
  have hprod : |Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos (2 * Real.pi * x)| * |Real.cos (2 * Real.pi * y)|
        ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rcases abs_le.1 hprod with ⟨h1, h2⟩
  dsimp only [periodic2DInitMoment, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  constructor <;> linarith

/-- Sub-unit normalized flux bound $\sqrt{0.3^2 + 0.3^2} < 1$ and
$\sqrt{(u_1/u_0)^2 + (u_2/u_0)^2} < 1$ for `periodic2DInitMoment`. -/
theorem periodic2DInitMoment_flux_norm_lt_one (x y : ℝ) :
    Real.sqrt ((0.3 : ℝ) ^ 2 + (0.3 : ℝ) ^ 2) < 1 ∧
      Real.sqrt (((periodic2DInitMoment x y).ofLp 1 / (periodic2DInitMoment x y).ofLp 0) ^ 2 +
        ((periodic2DInitMoment x y).ofLp 2 / (periodic2DInitMoment x y).ofLp 0) ^ 2) < 1 := by
  have h0_pos : 0 < (periodic2DInitMoment x y).ofLp 0 := by
    linarith [(periodic2DInitMoment_u0_bounds x y).1]
  have h1 : Real.sqrt ((0.3 : ℝ) ^ 2 + (0.3 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hu0_ne : 1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) ≠ 0 := by
    simpa [periodic2DInitMoment] using h0_pos.ne'
  have hu1 : (periodic2DInitMoment x y).ofLp 1 / (periodic2DInitMoment x y).ofLp 0 = 0.3 := by
    change (0.3 * (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y))) /
        (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) = 0.3
    exact mul_div_cancel_right₀ _ hu0_ne
  have hu2 : (periodic2DInitMoment x y).ofLp 2 / (periodic2DInitMoment x y).ofLp 0 = 0.3 := by
    change (0.3 * (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y))) /
        (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) = 0.3
    exact mul_div_cancel_right₀ _ hu0_ne
  refine ⟨h1, ?_⟩
  rw [hu1, hu2]
  exact h1

private lemma setIntegral_closedBall_zero_coord (r : ℝ) (k : Fin 2) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume = 0 := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      volume volume := Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      Metric.closedBall 0 r = Metric.closedBall 0 r := by
    ext v; simp [Metric.mem_closedBall, dist_zero_right]
  have heq := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp k)
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hneg : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) =
      -(∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) := by
    calc ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume
        = ∫ v in ((Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
            Metric.closedBall 0 r), (-v).ofLp k ∂volume := heq.symm
      _ = ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, (-v).ofLp k ∂volume := by
          rw [hpre]
      _ = -(∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) := by
          simp only [WithLp.ofLp_neg, Pi.neg_apply, integral_neg]
  linarith

private lemma setIntegral_ball_zero_coord (r : ℝ) (k : Fin 2) :
    ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume = 0 := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      volume volume := Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      Metric.ball 0 r = Metric.ball 0 r := by
    ext v; simp [Metric.mem_ball, dist_zero_right]
  have heq := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp k)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hneg : (∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) =
      -(∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) := by
    calc ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume
        = ∫ v in ((Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
            Metric.ball 0 r), (-v).ofLp k ∂volume := heq.symm
      _ = ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (-v).ofLp k ∂volume := by
          rw [hpre]
      _ = -(∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, v.ofLp k ∂volume) := by
          simp only [WithLp.ofLp_neg, Pi.neg_apply, integral_neg]
  linarith

private lemma setIntegral_ball_coord (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (k : Fin 2) :
    ∫ v in Metric.ball c r, v.ofLp k ∂volume = c.ofLp k * (r ^ 2 * Real.pi) := by
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + y) volume volume :=
    measurePreserving_add_left volume c
  have hpre : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + y) ⁻¹' Metric.ball c r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = r ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (sq_nonneg r), ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r)
        Real.pi_pos.le)]
  have hInt1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c.ofLp k)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hInt2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp k)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall 0 r) measurableSet_ball Metric.ball_subset_closedBall
      measure_ball_lt_top.ne
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + y) :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  have heq := hmp.setIntegral_preimage_emb hemb
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp k) (Metric.ball c r)
  calc ∫ v in Metric.ball c r, v.ofLp k ∂volume
      = ∫ v in ((fun y ↦ c + y) ⁻¹' Metric.ball c r), (c + v).ofLp k ∂volume := by
        simpa using heq.symm
    _ = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (c.ofLp k + y.ofLp k) ∂volume := by
        rw [hpre]
        refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        simp
    _ = (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, c.ofLp k ∂volume) +
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, y.ofLp k ∂volume :=
        integral_add hInt1 hInt2
    _ = c.ofLp k * (r ^ 2 * Real.pi) := by
        rw [setIntegral_const, smul_eq_mul, hvol, setIntegral_ball_zero_coord, add_zero, mul_comm]

private lemma continuous_monomial2DM1 : Continuous monomial2DM1 := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ContinuousAt.comp (PiLp.continuous_toLp 2 _).continuousAt (continuousAt_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact continuousAt_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt

private lemma momentVec_closedBall_one :
    momentVec volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) monomial2DM1
      (fun _ ↦ 1) = WithLp.toLp 2 ![Real.pi, 0, 0] := by
  have hInt : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) • monomial2DM1 v)
      (Metric.closedBall 0 1) volume := by
    simpa only [one_smul] using
      continuous_monomial2DM1.continuousOn.integrableOn_of_subset_isCompact
        (isCompact_closedBall 0 1) measurableSet_closedBall Subset.rfl
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
  ext i
  rw [momentVec_ofLp_eq hInt i]
  fin_cases i
  · simp [monomial2DM1_ofLp, Measure.real, EuclideanSpace.volume_closedBall_fin_two,
      Real.pi_pos.le]
  · simpa [monomial2DM1_ofLp] using setIntegral_closedBall_zero_coord 1 0
  · simpa [monomial2DM1_ofLp] using setIntegral_closedBall_zero_coord 1 1

private lemma momentVec_ball_sub_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.ball c r ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    momentVec volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) monomial2DM1
        ((Metric.ball c r).indicator 1) =
      (r ^ 2 * Real.pi) • WithLp.toLp 2 ![1, c.ofLp 0, c.ofLp 1] := by
  have hInt_m : IntegrableOn monomial2DM1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      volume :=
    continuous_monomial2DM1.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall 0 1) measurableSet_closedBall Subset.rfl
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
  have hInt : IntegrableOn
      (fun v ↦ (Metric.ball c r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v • monomial2DM1 v)
      (Metric.closedBall 0 1) volume := by
    have heq : (fun v ↦ (Metric.ball c r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
          monomial2DM1 v) =
        (Metric.ball c r).indicator monomial2DM1 := by
      ext v
      by_cases hv : v ∈ Metric.ball c r <;> simp [hv]
    rw [heq]
    exact hInt_m.indicator measurableSet_ball
  have heq_set : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Metric.ball c r).indicator 1 v * f v ∂volume =
        ∫ v in Metric.ball c r, f v ∂volume := fun f ↦ by
    have hpt : (fun v ↦ (Metric.ball c r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v * f v) =
        (Metric.ball c r).indicator f := by
      ext v
      by_cases hv : v ∈ Metric.ball c r <;> simp [hv]
    rw [hpt, setIntegral_indicator measurableSet_ball, Set.inter_eq_self_of_subset_right hsub]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball c r) =
      r ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (sq_nonneg r), ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r)
        Real.pi_pos.le)]
  ext i
  rw [momentVec_ofLp_eq hInt i]
  simp_rw [mul_comm ((monomial2DM1 _).ofLp i)]
  rw [heq_set]
  fin_cases i
  · simp [monomial2DM1_ofLp, hvol]
  · simpa [monomial2DM1_ofLp, mul_comm] using setIntegral_ball_coord c hr 0
  · simpa [monomial2DM1_ofLp, mul_comm] using setIntegral_ball_coord c hr 1

/-- **Interior realizability of the 2D periodic $M_1$ initial condition**: for every
$(x, y) \in \mathbb{R}^2$, `periodic2DInitMoment x y` lies in the interior of the
Maxwell–Boltzmann realizable set on `Metric.closedBall 0 1`. -/
theorem periodic2DInitMoment_mem_interior_mbRealizableSet (x y : ℝ) :
    periodic2DInitMoment x y ∈
      interior (mbRealizableSet volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        monomial2DM1) := by
  let D₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let S := mbRealizableSet volume D₂ monomial2DM1
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 20, 13 / 20]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(13 / 20), 13 / 20]
  let c₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 20, -(13 / 20)]
  let r : ℝ := 1 / 20
  have hr : 0 < r := by norm_num
  have hsub : ∀ c ∈ ({c₁, c₂, c₃} : Finset (EuclideanSpace ℝ (Fin 2))),
      Metric.ball c r ⊆ D₂ := by
    intro c hc v hv
    have hc_norm : ‖c‖ ^ 2 = (169 / 200 : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;>
        (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c₁, c₂, c₃]; norm_num)
    have hc_lt : ‖c‖ < (19 / 20 : ℝ) := by
      have : ‖c‖ ^ 2 < (19 / 20 : ℝ) ^ 2 := by rw [hc_norm]; norm_num
      nlinarith [norm_nonneg c]
    have hv_dist : ‖v - c‖ < 1 / 20 := by simpa [r, Metric.mem_ball, dist_eq_norm] using hv
    have htri : ‖v‖ ≤ ‖v - c‖ + ‖c‖ := by simpa using norm_add_le (v - c) c
    have hv_le : ‖v‖ ≤ 1 := by linarith
    simpa [D₂, Metric.mem_closedBall, dist_zero_right] using hv_le
  let w0 : MomentSpace 2 := WithLp.toLp 2 ![1, 3 / 10, 3 / 10]
  have hball_sub : Metric.ball w0 (1 / 20 : ℝ) ⊆ S := by
    intro w hw
    have hw_dist : ‖w - w0‖ < (1 / 20 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hcoord : ∀ k : Fin 3, |w.ofLp k - w0.ofLp k| < (1 / 20 : ℝ) := fun k ↦ by
      have hk := PiLp.norm_apply_le (w - w0) k
      rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] at hk
      exact hk.trans_lt hw_dist
    have hw0_b := abs_lt.1 (hcoord 0)
    have hw1_b := abs_lt.1 (hcoord 1)
    have hw2_b := abs_lt.1 (hcoord 2)
    have hw0_eq : w0.ofLp 0 = 1 := rfl
    have hw1_eq : w0.ofLp 1 = 3 / 10 := rfl
    have hw2_eq : w0.ofLp 2 = 3 / 10 := rfl
    rw [hw0_eq] at hw0_b
    rw [hw1_eq] at hw1_b
    rw [hw2_eq] at hw2_b
    let a1 : ℝ := (w.ofLp 1 + w.ofLp 2) / (13 / 10 : ℝ)
    let a2 : ℝ := 1 / 13 - (w.ofLp 1 - w.ofLp 2) / (26 / 10 : ℝ)
    let a3 : ℝ := 1 / 13 + (w.ofLp 1 - w.ofLp 2) / (26 / 10 : ℝ)
    let a0 : ℝ := w.ofLp 0 - a1 - a2 - a3
    have ha1_pos : 0 < a1 := by dsimp only [a1]; linarith
    have ha2_pos : 0 < a2 := by dsimp only [a2]; linarith
    have ha3_pos : 0 < a3 := by dsimp only [a3]; linarith
    have ha0_pos : 0 < a0 := by dsimp only [a0, a1, a2, a3]; linarith
    let k0 : ℝ := a0 / Real.pi
    let k1 : ℝ := a1 / (r ^ 2 * Real.pi)
    let k2 : ℝ := a2 / (r ^ 2 * Real.pi)
    let k3 : ℝ := a3 / (r ^ 2 * Real.pi)
    have hk0 : 0 < k0 := div_pos ha0_pos Real.pi_pos
    have hrpi : 0 < r ^ 2 * Real.pi := mul_pos (sq_pos_of_pos hr) Real.pi_pos
    have hk1 : 0 < k1 := div_pos ha1_pos hrpi
    have hk2 : 0 < k2 := div_pos ha2_pos hrpi
    have hk3 : 0 < k3 := div_pos ha3_pos hrpi
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      k0 + k1 * (Metric.ball c₁ r).indicator 1 v +
        k2 * (Metric.ball c₂ r).indicator 1 v +
        k3 * (Metric.ball c₃ r).indicator 1 v
    have hg_meas : Measurable g :=
      (((measurable_const.add (measurable_const.mul
        ((measurable_const.indicator measurableSet_ball)))).add
        (measurable_const.mul (measurable_const.indicator measurableSet_ball))).add
        (measurable_const.mul (measurable_const.indicator measurableSet_ball)))
    have hg_pos : ∀ v ∈ D₂, 0 < g v := fun v _ ↦ by
      have hi1 : 0 ≤ (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
      have hi2 : 0 ≤ (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
      have hi3 : 0 ≤ (Metric.ball c₃ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
      dsimp only [g]
      linarith [mul_nonneg hk1.le hi1, mul_nonneg hk2.le hi2, mul_nonneg hk3.le hi3]
    have hle_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) D₂ ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
    let M : ℝ := k0 + k1 + k2 + k3
    have hg_bound : ∀ v, ‖g v‖ ≤ M := fun v ↦ by
      have hi1 : (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v ∈
          Set.Icc 0 1 := by
        by_cases h : v ∈ Metric.ball c₁ r <;> simp [h]
      have hi2 : (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v ∈
          Set.Icc 0 1 := by
        by_cases h : v ∈ Metric.ball c₂ r <;> simp [h]
      have hi3 : (Metric.ball c₃ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v ∈
          Set.Icc 0 1 := by
        by_cases h : v ∈ Metric.ball c₃ r <;> simp [h]
      have h0 : 0 ≤ g v := by
        dsimp only [g]
        linarith [mul_nonneg hk1.le hi1.1, mul_nonneg hk2.le hi2.1, mul_nonneg hk3.le hi3.1]
      have hup : g v ≤ M := by
        dsimp only [g, M]
        linarith [mul_le_of_le_one_right hk1.le hi1.2, mul_le_of_le_one_right hk2.le hi2.2,
          mul_le_of_le_one_right hk3.le hi3.2]
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hup
    have hg_int : IntegrableOn g D₂ volume :=
      (integrableOn_const hle_top (C := M)).mono' hg_meas.aestronglyMeasurable
        (Eventually.of_forall hg_bound)
    have hInt_m : IntegrableOn monomial2DM1 D₂ volume :=
      continuous_monomial2DM1.continuousOn.integrableOn_of_subset_isCompact
        (isCompact_closedBall 0 1) measurableSet_closedBall Subset.rfl hle_top
    have hg_smul : IntegrableOn (fun v ↦ g v • monomial2DM1 v) D₂ volume := by
      have hm_bd : ∀ v ∈ D₂, ‖monomial2DM1 v‖ ≤ Real.sqrt 2 := fun v hv ↦ by
        have hv1 : ‖v‖ ≤ 1 := by simpa [D₂, Metric.mem_closedBall, dist_zero_right] using hv
        have hsq : ‖monomial2DM1 v‖ ^ 2 ≤ 2 := by
          rw [monomial2DM1_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, Matrix.cons_val_zero, sq_abs, one_pow,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
            Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one]
          have hvsq : (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg v, hv1]
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      have hmeas_smul : AEStronglyMeasurable (fun v ↦ g v • monomial2DM1 v)
          (volume.restrict D₂) :=
        hg_meas.aestronglyMeasurable.smul continuous_monomial2DM1.aestronglyMeasurable
      refine (integrableOn_const hle_top (C := M * Real.sqrt 2)).mono' hmeas_smul ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
      rw [norm_smul]
      exact mul_le_mul (hg_bound v) (hm_bd v hv) (norm_nonneg _) (by positivity)
    have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) D₂ volume := by
      have hk0_le : ∀ v ∈ D₂, k0 ≤ g v := fun v _ ↦ by
        have hi1 : 0 ≤ (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
        have hi2 : 0 ≤ (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
        have hi3 : 0 ≤ (Metric.ball c₃ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
        dsimp only [g]
        linarith [mul_nonneg hk1.le hi1, mul_nonneg hk2.le hi2, mul_nonneg hk3.le hi3]
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := k0) (b := M)).exists_bound_of_continuousOn
        (continuousOn_mbEntropy.mono (fun z hz ↦ hk0.trans_le hz.1))
      have hmeas_ent : AEStronglyMeasurable (fun v ↦ mbEntropy (g v)) (volume.restrict D₂) :=
        ((hg_meas.mul (Real.measurable_log.comp hg_meas)).sub hg_meas).aestronglyMeasurable
      refine (integrableOn_const hle_top (C := C)).mono' hmeas_ent ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
      exact hC (g v) ⟨hk0_le v hv, hg_bound v |> fun h ↦ by
        have : 0 ≤ g v := (hg_pos v hv).le
        rwa [Real.norm_eq_abs, abs_of_nonneg this] at h⟩
    have hmom : momentVec volume D₂ monomial2DM1 g = w := by
      have h0 : IntegrableOn (fun v ↦ k0 • (1 : ℝ) • monomial2DM1 v) D₂ volume :=
        (hInt_m.congr_fun (fun v _ ↦ by simp) measurableSet_closedBall).smul k0
      have h1 : IntegrableOn
          (fun v ↦ k1 • (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) D₂ volume := by
        have heq : (fun v ↦ k1 • (Metric.ball c₁ r).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v • monomial2DM1 v) =
            fun v ↦ k1 • (Metric.ball c₁ r).indicator monomial2DM1 v := by
          ext v; by_cases hv : v ∈ Metric.ball c₁ r <;> simp [hv]
        rw [heq]
        exact (hInt_m.indicator (measurableSet_ball (x := c₁) (ε := r))).smul k1
      have h2 : IntegrableOn
          (fun v ↦ k2 • (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) D₂ volume := by
        have heq : (fun v ↦ k2 • (Metric.ball c₂ r).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v • monomial2DM1 v) =
            fun v ↦ k2 • (Metric.ball c₂ r).indicator monomial2DM1 v := by
          ext v; by_cases hv : v ∈ Metric.ball c₂ r <;> simp [hv]
        rw [heq]
        exact (hInt_m.indicator (measurableSet_ball (x := c₂) (ε := r))).smul k2
      have h3 : IntegrableOn
          (fun v ↦ k3 • (Metric.ball c₃ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) D₂ volume := by
        have heq : (fun v ↦ k3 • (Metric.ball c₃ r).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v • monomial2DM1 v) =
            fun v ↦ k3 • (Metric.ball c₃ r).indicator monomial2DM1 v := by
          ext v; by_cases hv : v ∈ Metric.ball c₃ r <;> simp [hv]
        rw [heq]
        exact (hInt_m.indicator (measurableSet_ball (x := c₃) (ε := r))).smul k3
      have h01 : IntegrableOn (fun v ↦ k0 • (1 : ℝ) • monomial2DM1 v +
          k1 • (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) D₂ volume := h0.add h1
      have h012 : IntegrableOn (fun v ↦ (k0 • (1 : ℝ) • monomial2DM1 v +
          k1 • (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) +
          k2 • (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
            monomial2DM1 v) D₂ volume := h01.add h2
      have hsmul_split : (fun v ↦ g v • monomial2DM1 v) =
          fun v ↦ ((k0 • (1 : ℝ) • monomial2DM1 v +
            k1 • (Metric.ball c₁ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
              monomial2DM1 v) +
            k2 • (Metric.ball c₂ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
              monomial2DM1 v) +
            k3 • (Metric.ball c₃ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) v •
              monomial2DM1 v := by
        ext v; dsimp only [g]; rw [add_smul, add_smul, add_smul, mul_smul, mul_smul, mul_smul]
        simp only [one_smul]
      rw [momentVec_def, hsmul_split, integral_add h012 h3,
        integral_add h01 h2, integral_add h0 h1,
        integral_smul k0, integral_smul k1, integral_smul k2, integral_smul k3]
      change k0 • momentVec volume D₂ monomial2DM1 (fun _ ↦ 1) +
        k1 • momentVec volume D₂ monomial2DM1 ((Metric.ball c₁ r).indicator 1) +
        k2 • momentVec volume D₂ monomial2DM1 ((Metric.ball c₂ r).indicator 1) +
        k3 • momentVec volume D₂ monomial2DM1 ((Metric.ball c₃ r).indicator 1) = w
      rw [momentVec_closedBall_one,
        momentVec_ball_sub_closedBall c₁ hr.le (hsub c₁ (by simp)),
        momentVec_ball_sub_closedBall c₂ hr.le (hsub c₂ (by simp)),
        momentVec_ball_sub_closedBall c₃ hr.le (hsub c₃ (by simp))]
      ext idx
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hrpi_ne : r ^ 2 * Real.pi ≠ 0 := hrpi.ne'
      fin_cases idx
      · simp [k0, k1, k2, k3]
        dsimp only [a0]
        field_simp [hpi, hrpi_ne]
        ring
      · simp [k0, k1, k2, k3, c₁, c₂, c₃]
        dsimp only [a1, a2, a3]
        field_simp [hrpi_ne]
        ring
      · simp [k0, k1, k2, k3, c₁, c₂, c₃]
        dsimp only [a1, a2, a3]
        field_simp [hrpi_ne]
        ring
    exact ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, hmom⟩
  have hu0_pos : 0 < (periodic2DInitMoment x y).ofLp 0 := by
    linarith [(periodic2DInitMoment_u0_bounds x y).1]
  let u0 : ℝ := (periodic2DInitMoment x y).ofLp 0
  change 0 < u0 at hu0_pos
  have heq_smul : periodic2DInitMoment x y = u0 • w0 := by
    have h03 : (0.3 : ℝ) = 3 / 10 := by norm_num
    ext i
    fin_cases i
    · change (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) =
          (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) * 1
      ring
    · change (0.3 : ℝ) * (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) =
          (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) * (3 / 10)
      rw [h03, mul_comm]
    · change (0.3 : ℝ) * (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) =
          (1.5 + Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)) * (3 / 10)
      rw [h03, mul_comm]
  rw [heq_smul]
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    (Metric.ball_mem_nhds (u0 • w0) (mul_pos hu0_pos (by norm_num : (0 : ℝ) < 1 / 20))) ?_)
  intro z hz
  have hz' : u0⁻¹ • z ∈ Metric.ball w0 (1 / 20 : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hdiff : u0⁻¹ • z - w0 = u0⁻¹ • (z - u0 • w0) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hu0_pos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0_pos)]
    calc u0⁻¹ * ‖z - u0 • w0‖ < u0⁻¹ * (u0 * (1 / 20)) :=
          mul_lt_mul_of_pos_left hz (inv_pos.2 hu0_pos)
      _ = 1 / 20 := by rw [← mul_assoc, inv_mul_cancel₀ hu0_pos.ne', one_mul]
  have hmem := hball_sub hz'
  simpa only [smul_smul, mul_inv_cancel₀ hu0_pos.ne', one_smul] using
    smul_mem_mbRealizableSet volume D₂ monomial2DM1 hu0_pos hmem

/-- Periodic 2D quadrilateral finite-volume grid on `Lx × Ly` with `nx × ny` uniform cells. -/
def periodic2DGrid (nx ny : ℕ) [NeZero nx] [NeZero ny] (Lx Ly : ℝ) (hLx : 0 < Lx)
    (hLy : 0 < Ly) : FVGrid (Fin nx × Fin ny) where
  A _ := (Lx / nx) * (Ly / ny)
  nbrs p := {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}
  faceLen p q := if p.2 = q.2 then Ly / ny else if p.1 = q.1 then Lx / nx else 0
  area_pos _ := mul_pos (div_pos hLx (Nat.cast_pos.2 (NeZero.pos nx)))
    (div_pos hLy (Nat.cast_pos.2 (NeZero.pos ny)))
  nbrs_symm p q := by
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right; left; exact ⟨(add_sub_cancel_right _ _).symm, rfl⟩
    · left; exact ⟨(sub_add_cancel _ _).symm, rfl⟩
    · right; right; right; exact ⟨rfl, (add_sub_cancel_right _ _).symm⟩
    · right; right; left; exact ⟨rfl, (sub_add_cancel _ _).symm⟩
    · right; left; exact ⟨(add_sub_cancel_right _ _).symm, rfl⟩
    · left; exact ⟨(sub_add_cancel _ _).symm, rfl⟩
    · right; right; right; exact ⟨rfl, (add_sub_cancel_right _ _).symm⟩
    · right; right; left; exact ⟨rfl, (sub_add_cancel _ _).symm⟩
  faceLen_symm p q := by
    by_cases h2 : p.2 = q.2 <;> by_cases h1 : p.1 = q.1 <;> simp [h2, h1, eq_comm]
  faceLen_nonneg p q := by
    split_ifs
    · exact (div_pos hLy (Nat.cast_pos.2 (NeZero.pos ny))).le
    · exact (div_pos hLx (Nat.cast_pos.2 (NeZero.pos nx))).le
    · exact le_rfl

@[simp, grind =]
theorem periodic2DGrid_area (nx ny : ℕ) [NeZero nx] [NeZero ny] (Lx Ly : ℝ) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (p : Fin nx × Fin ny) :
    (periodic2DGrid nx ny Lx Ly hLx hLy).A p = (Lx / nx) * (Ly / ny) := rfl

@[simp, grind =]
theorem periodic2DGrid_nbrs (nx ny : ℕ) [NeZero nx] [NeZero ny] (Lx Ly : ℝ) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (p : Fin nx × Fin ny) :
    (periodic2DGrid nx ny Lx Ly hLx hLy).nbrs p =
      {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := rfl

@[simp, grind =]
theorem periodic2DGrid_faceLen (nx ny : ℕ) [NeZero nx] [NeZero ny] (Lx Ly : ℝ) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (p q : Fin nx × Fin ny) :
    (periodic2DGrid nx ny Lx Ly hLx hLy).faceLen p q =
      if p.2 = q.2 then Ly / ny else if p.1 = q.1 then Lx / nx else 0 := rfl

/-- Canonical 2D periodic interface velocity flux $v \cdot n_{p,q}$ on `Fin nx × Fin ny`. -/
def periodic2DVFlux (nx ny : ℕ) [NeZero nx] [NeZero ny] (p q : Fin nx × Fin ny)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p.2 = q.2 then
    if q.1 = p.1 + 1 then v.ofLp 0 else if q.1 = p.1 - 1 then -(v.ofLp 0) else 0
  else if p.1 = q.1 then
    if q.2 = p.2 + 1 then v.ofLp 1 else if q.2 = p.2 - 1 then -(v.ofLp 1) else 0
  else 0

private lemma fin_succ_ne_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = ((i + 1) - i) + (i - (i - 1)) := by abel
      _ = (i + 1) - (i - 1) := by abel
      _ = 0 := by rw [h, sub_self]
  have hmod : (((1 : Fin n) + 1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h2
  have hv1 : ((1 : Fin n) : ℕ) = 1 % n := rfl
  rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hmod
  omega

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    calc (1 : Fin n) = (i + 1) - i := by abel
      _ = 0 := by rw [h, sub_self]
  have hmod : ((1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod

private lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hn (i - 1) (by rw [sub_add_cancel, h])

/-- Eastward interface velocity flux on `periodic2DGrid` equals `v.ofLp 0`. -/
theorem periodic2DVFlux_east {nx ny : ℕ} [NeZero nx] [NeZero ny] (p : Fin nx × Fin ny)
    (v : EuclideanSpace ℝ (Fin 2)) :
    periodic2DVFlux nx ny p (p.1 + 1, p.2) v = v.ofLp 0 := by
  simp [periodic2DVFlux]

/-- Westward interface velocity flux on `periodic2DGrid` (`3 ≤ nx`) equals `-v.ofLp 0`. -/
theorem periodic2DVFlux_west {nx ny : ℕ} [NeZero nx] [NeZero ny] (hnx : 3 ≤ nx)
    (p : Fin nx × Fin ny) (v : EuclideanSpace ℝ (Fin 2)) :
    periodic2DVFlux nx ny p (p.1 - 1, p.2) v = -(v.ofLp 0) := by
  have hne : p.1 - 1 ≠ p.1 + 1 := (fin_succ_ne_pred hnx p.1).symm
  simp [periodic2DVFlux, hne]

/-- Northward interface velocity flux on `periodic2DGrid` (`3 ≤ ny`) equals `v.ofLp 1`. -/
theorem periodic2DVFlux_north {nx ny : ℕ} [NeZero nx] [NeZero ny] (hny : 3 ≤ ny)
    (p : Fin nx × Fin ny) (v : EuclideanSpace ℝ (Fin 2)) :
    periodic2DVFlux nx ny p (p.1, p.2 + 1) v = v.ofLp 1 := by
  have hne : p.2 ≠ p.2 + 1 := (fin_add_one_ne_self hny p.2).symm
  simp [periodic2DVFlux, hne]

/-- Southward interface velocity flux on `periodic2DGrid` (`3 ≤ ny`) equals `-v.ofLp 1`. -/
theorem periodic2DVFlux_south {nx ny : ℕ} [NeZero nx] [NeZero ny] (hny : 3 ≤ ny)
    (p : Fin nx × Fin ny) (v : EuclideanSpace ℝ (Fin 2)) :
    periodic2DVFlux nx ny p (p.1, p.2 - 1) v = -(v.ofLp 1) := by
  have hne1 : p.2 ≠ p.2 - 1 := (fin_sub_one_ne_self hny p.2).symm
  have hne2 : p.2 - 1 ≠ p.2 + 1 := (fin_succ_ne_pred hny p.2).symm
  simp [periodic2DVFlux, hne1, hne2]

/-- Skew-symmetry of `periodic2DVFlux` across all periodic cell interfaces (`3 ≤ nx, ny`). -/
theorem periodic2DVFlux_antisymm {nx ny : ℕ} [NeZero nx] [NeZero ny] (hnx : 3 ≤ nx)
    (hny : 3 ≤ ny) (p q : Fin nx × Fin ny) (v : EuclideanSpace ℝ (Fin 2)) :
    periodic2DVFlux nx ny q p v = -periodic2DVFlux nx ny p q v := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  by_cases h2 : py = qy
  · subst h2
    by_cases h1p : qx = px + 1
    · subst h1p
      have heq : (px, py) = ((px + 1, py).1 - 1, (px + 1, py).2) :=
        Prod.ext (by simp) rfl
      rw [heq]
      have heast := periodic2DVFlux_east (nx := nx) (ny := ny) (px, py) v
      have hwest := periodic2DVFlux_west (nx := nx) (ny := ny) hnx (px + 1, py) v
      simpa using hwest.trans (congrArg Neg.neg heast.symm)
    · by_cases h1m : qx = px - 1
      · subst h1m
        have heq : (px, py) = ((px - 1, py).1 + 1, (px - 1, py).2) :=
          Prod.ext (by simp) rfl
        rw [heq]
        have hwest := periodic2DVFlux_west (nx := nx) (ny := ny) hnx (px, py) v
        have heast := periodic2DVFlux_east (nx := nx) (ny := ny) (px - 1, py) v
        simpa using heast.trans (by rw [hwest, neg_neg])
      · have h3 : px ≠ qx + 1 := fun h ↦ h1m (by rw [h]; abel)
        have h4 : px ≠ qx - 1 := fun h ↦ h1p (by rw [h]; abel)
        simp [periodic2DVFlux, h1p, h1m, h3, h4]
  · by_cases h1 : px = qx
    · subst h1
      by_cases h2p : qy = py + 1
      · subst h2p
        have heq : (px, py) = ((px, py + 1).1, (px, py + 1).2 - 1) :=
          Prod.ext rfl (by simp)
        rw [heq]
        have hnorth := periodic2DVFlux_north (nx := nx) (ny := ny) hny (px, py) v
        have hsouth := periodic2DVFlux_south (nx := nx) (ny := ny) hny (px, py + 1) v
        simpa using hsouth.trans (congrArg Neg.neg hnorth.symm)
      · by_cases h2m : qy = py - 1
        · subst h2m
          have heq : (px, py) = ((px, py - 1).1, (px, py - 1).2 + 1) :=
            Prod.ext rfl (by simp)
          rw [heq]
          have hsouth := periodic2DVFlux_south (nx := nx) (ny := ny) hny (px, py) v
          have hnorth := periodic2DVFlux_north (nx := nx) (ny := ny) hny (px, py - 1) v
          simpa using hnorth.trans (by rw [hsouth, neg_neg])
        · have h3 : py ≠ qy + 1 := fun h ↦ h2m (by rw [h]; abel)
          have h4 : py ≠ qy - 1 := fun h ↦ h2p (by rw [h]; abel)
          simp [periodic2DVFlux, h2, Ne.symm h2, h2p, h2m, h3, h4]
    · simp [periodic2DVFlux, h2, Ne.symm h2, h1, Ne.symm h1]

/-- Net outward velocity flux divergence vanishes on every 2D periodic cell (`3 ≤ nx, ny`). -/
theorem periodic2DVFlux_div_eq_zero {nx ny : ℕ} [NeZero nx] [NeZero ny] (hnx : 3 ≤ nx)
    (hny : 3 ≤ ny) (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (p : Fin nx × Fin ny)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ q ∈ (periodic2DGrid nx ny Lx Ly hLx hLy).nbrs p,
      (periodic2DGrid nx ny Lx Ly hLx hLy).faceLen p q * periodic2DVFlux nx ny p q v = 0 := by
  have hx1 : p.1 + 1 ≠ p.1 - 1 := fin_succ_ne_pred hnx p.1
  have hx2 : p.1 + 1 ≠ p.1 := fin_add_one_ne_self hnx p.1
  have hx3 : p.1 - 1 ≠ p.1 := fin_sub_one_ne_self hnx p.1
  have hy1 : p.2 + 1 ≠ p.2 - 1 := fin_succ_ne_pred hny p.2
  have hy2 : p.2 + 1 ≠ p.2 := fin_add_one_ne_self hny p.2
  have hy3 : p.2 - 1 ≠ p.2 := fin_sub_one_ne_self hny p.2
  dsimp only [periodic2DGrid]
  rw [Finset.sum_insert (by simp [hx1, hy2.symm, hy3.symm]),
    Finset.sum_insert (by simp [hy2.symm, hy3.symm]),
    Finset.sum_insert (by simp [hy1]), Finset.sum_singleton]
  rw [periodic2DVFlux_east, periodic2DVFlux_west hnx, periodic2DVFlux_north hny,
    periodic2DVFlux_south hny]
  simp [hy2.symm, hy3.symm]

/-- Instantiated 2D $M_1$ periodic spatial mesh on `[-1.5, 1.5]^2` (`100 × 100` cells). -/
def periodic2DGrid100 : FVGrid (Fin 100 × Fin 100) :=
  periodic2DGrid 100 100 3 3 (by norm_num) (by norm_num)

/-- **Periodic 2D $M_1$ discrete entropy dissipation** (`σ = 0`): on `periodic2DGrid100`
(`[-1.5, 1.5]^2`, `100 × 100` cells) with `periodic2DVFlux 100 100`, any quadrature inside
`twoDimDisc` (`‖pts p‖ < 1`) with nonnegative weights and $\Delta t = 3/2000$ (`CFL = 0.1`)
satisfies discrete Maxwell–Boltzmann entropy dissipation. -/
theorem periodic2D_upwind_entropy_dissipation {nq : ℕ}
    {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q) {pts : Fin nq → EuclideanSpace ℝ (Fin 2)}
    (hpts : ∀ q, ‖pts q‖ < 1)
    {f : (Fin 100 × Fin 100) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ i q, 0 ≤ f i (pts q)) :
    fvTotalEntropy periodic2DGrid100 w pts
      (fvUpwindDensityStep periodic2DGrid100 w pts (fun _ _ ↦ 0)
        (periodic2DVFlux 100 100) (3 / 2000 : ℝ) f) ≤
      fvTotalEntropy periodic2DGrid100 w pts f := by
  refine fvUpwindStep_entropy_dissipation periodic2DGrid100 hw pts
    (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl)
    (periodic2DVFlux_antisymm (by norm_num) (by norm_num))
    (fun i p ↦ periodic2DVFlux_div_eq_zero (by norm_num) (by norm_num) 3 3
      (by norm_num) (by norm_num) i (pts p))
    (by norm_num) hf_nn ?_
  intro i p
  have hpt : ‖pts p‖ < 1 := hpts p
  have hcoord : ∀ k : Fin 2, |(pts p).ofLp k| ≤ 1 := fun k ↦ by
    have hk := PiLp.norm_apply_le (pts p) k
    rw [Real.norm_eq_abs] at hk
    exact hk.trans hpt.le
  have hx1 : i.1 + 1 ≠ i.1 - 1 := fin_succ_ne_pred (by norm_num) i.1
  have hx2 : i.1 + 1 ≠ i.1 := fin_add_one_ne_self (by norm_num) i.1
  have hx3 : i.1 - 1 ≠ i.1 := fin_sub_one_ne_self (by norm_num) i.1
  have hy1 : i.2 + 1 ≠ i.2 - 1 := fin_succ_ne_pred (by norm_num) i.2
  have hy2 : i.2 + 1 ≠ i.2 := fin_add_one_ne_self (by norm_num) i.2
  have hy3 : i.2 - 1 ≠ i.2 := fin_sub_one_ne_self (by norm_num) i.2
  have hsum_flux : ∑ j ∈ periodic2DGrid100.nbrs i,
      periodic2DGrid100.faceLen i j * max (periodic2DVFlux 100 100 i j (pts p)) 0 =
      (3 / 100 : ℝ) * |(pts p).ofLp 0| + (3 / 100 : ℝ) * |(pts p).ofLp 1| := by
    dsimp only [periodic2DGrid100, periodic2DGrid]
    rw [Finset.sum_insert (by simp [hx1, hy2.symm, hy3.symm]),
      Finset.sum_insert (by simp [hy2.symm, hy3.symm]),
      Finset.sum_insert (by simp [hy1]), Finset.sum_singleton]
    rw [periodic2DVFlux_east, periodic2DVFlux_west (by norm_num),
      periodic2DVFlux_north (by norm_num), periodic2DVFlux_south (by norm_num)]
    simp only [hy2.symm, hy3.symm, ↓reduceIte]
    have hmax0 : max ((pts p).ofLp 0) 0 + max (-((pts p).ofLp 0)) 0 = |(pts p).ofLp 0| := by
      rcases le_total 0 ((pts p).ofLp 0) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
    have hmax1 : max ((pts p).ofLp 1) 0 + max (-((pts p).ofLp 1)) 0 = |(pts p).ofLp 1| := by
      rcases le_total 0 ((pts p).ofLp 1) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
    norm_num
    linarith
  have hA : (periodic2DGrid100.A i)⁻¹ = (10000 / 9 : ℝ) := by
    dsimp only [periodic2DGrid100, periodic2DGrid]
    norm_num
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  rw [hA, hsum_flux]
  nlinarith [hcoord 0, hcoord 1]

end Periodic2DBenchmark

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private lemma u0_1d_m1_mem_interior_mbRealizableSet :
    (WithLp.toLp 2 ![1, 1 / 3] : MomentSpace 1) ∈
      interior (mbRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 1)) := by
  let M : Set ℝ := Set.Icc (-1 : ℝ) 1
  let w0 : MomentSpace 1 := WithLp.toLp 2 ![1, 1 / 3]
  refine mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (Metric.ball_mem_nhds w0 (by norm_num : (0 : ℝ) < 1 / 10)) ?_)
  intro w hw
  have hw_dist : ‖w - w0‖ < (1 / 10 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hcoord : ∀ k : Fin 2, |w.ofLp k - w0.ofLp k| < (1 / 10 : ℝ) := fun k ↦ by
    have hk := PiLp.norm_apply_le (w - w0) k
    rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] at hk
    exact hk.trans_lt hw_dist
  have hw0_b := abs_lt.1 (hcoord 0)
  have hw1_b := abs_lt.1 (hcoord 1)
  have hw0_eq : w0.ofLp 0 = 1 := rfl
  have hw1_eq : w0.ofLp 1 = 1 / 3 := rfl
  rw [hw0_eq] at hw0_b
  rw [hw1_eq] at hw1_b
  let c0 : ℝ := (1 / 4 : ℝ) * w.ofLp 0
  let cp : ℝ := (3 / 8 : ℝ) * w.ofLp 0 + (2 / 3 : ℝ) * w.ofLp 1
  let cm : ℝ := (3 / 8 : ℝ) * w.ofLp 0 - (2 / 3 : ℝ) * w.ofLp 1
  have hc0 : 0 < c0 := by dsimp only [c0]; linarith
  have hcp : 0 < cp := by dsimp only [cp]; linarith
  have hcm : 0 < cm := by dsimp only [cm]; linarith
  let g : ℝ → ℝ := fun v ↦
    c0 * (1 / 2 : ℝ) + cp * (2 * (Set.Icc (1 / 2 : ℝ) 1).indicator 1 v) +
      cm * (2 * (Set.Icc (-1 : ℝ) (-1 / 2)).indicator 1 v)
  have hg_meas : Measurable g :=
    ((measurable_const.mul measurable_const).add (measurable_const.mul
      (measurable_const.mul (measurable_const.indicator measurableSet_Icc)))).add
      (measurable_const.mul (measurable_const.mul (measurable_const.indicator measurableSet_Icc)))
  have hg_pos : ∀ v ∈ M, 0 < g v := fun v _ ↦ by
    have hip : 0 ≤ (Set.Icc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) v :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
    have him : 0 ≤ (Set.Icc (-1 : ℝ) (-1 / 2)).indicator (1 : ℝ → ℝ) v :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
    dsimp only [g]
    linarith [mul_nonneg hcp.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hip),
      mul_nonneg hcm.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) him)]
  let B : ℝ := c0 * (1 / 2) + cp * 2 + cm * 2
  have hg_bd : ∀ v, ‖g v‖ ≤ B := fun v ↦ by
    have hip : (Set.Icc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) v ∈ Set.Icc 0 1 := by
      simp [Set.indicator_apply]; split_ifs <;> norm_num
    have him : (Set.Icc (-1 : ℝ) (-1 / 2)).indicator (1 : ℝ → ℝ) v ∈ Set.Icc 0 1 := by
      simp [Set.indicator_apply]; split_ifs <;> norm_num
    have h0 : 0 ≤ g v := by
      dsimp only [g]
      linarith [mul_nonneg hcp.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hip.1),
        mul_nonneg hcm.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) him.1)]
    have hup : g v ≤ B := by
      dsimp only [g, B]
      linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
          (by norm_num : (0 : ℝ) ≤ 2) hip.2) hcp.le,
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
          (by norm_num : (0 : ℝ) ≤ 2) him.2) hcm.le]
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hup
  have hvol_M : (volume : Measure ℝ) M ≠ ⊤ := by
    rw [show M = Set.Icc (-1 : ℝ) 1 from rfl, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hg_int : IntegrableOn g M volume :=
    (integrableOn_const hvol_M (C := B)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall hg_bd)
  have hm_cont : Continuous (monomialBasis 1) := by
    have hm_eq : monomialBasis 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun v (i : Fin 2) ↦ v ^ (i : ℕ) := by
      ext v i; rfl
    rw [hm_eq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_id.pow (i : ℕ))
  have hg_smul : IntegrableOn (fun v ↦ g v • monomialBasis 1 v) M volume := by
    have hm_bd : ∀ v ∈ M, ‖monomialBasis 1 v‖ ≤ Real.sqrt 2 := fun v hv ↦ by
      have hv_abs : |v| ≤ 1 := abs_le.2 ⟨hv.1, hv.2⟩
      have hv2 : v ^ 2 ≤ 1 := by
        rw [← sq_abs v]
        nlinarith [abs_nonneg v, hv_abs]
      have hsq : ‖monomialBasis 1 v‖ ^ 2 ≤ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [monomialBasis_ofLp, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
          Real.norm_eq_abs, abs_one, one_pow, sq_abs]
        linarith
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    refine (integrableOn_const hvol_M (C := B * Real.sqrt 2)).mono'
      (hg_meas.aestronglyMeasurable.smul hm_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_smul]
    exact mul_le_mul (hg_bd v) (hm_bd v hv) (norm_nonneg _) (by positivity)
  have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M volume := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := c0 * (1 / 2)) (b := B)).exists_bound_of_continuousOn
      (continuousOn_mbEntropy.mono fun z hz ↦ (mul_pos hc0 (by norm_num)).trans_le hz.1)
    refine (integrableOn_const hvol_M (C := C)).mono'
      ((hg_meas.mul (Real.measurable_log.comp hg_meas)).sub hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hlow : c0 * (1 / 2 : ℝ) ≤ g v := by
      have hip : 0 ≤ (Set.Icc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) v :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
      have him : 0 ≤ (Set.Icc (-1 : ℝ) (-1 / 2)).indicator (1 : ℝ → ℝ) v :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
      dsimp only [g]
      linarith [mul_nonneg hcp.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hip),
        mul_nonneg hcm.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) him)]
    have hhi : g v ≤ B := by
      have h0 : 0 ≤ g v := (hg_pos v hv).le
      have h1 := hg_bd v
      rwa [Real.norm_eq_abs, abs_of_nonneg h0] at h1
    exact hC (g v) ⟨hlow, hhi⟩
  have hIcc_int : ∀ a b : ℝ, a ≤ b → ∀ k : ℕ,
      ∫ v in Set.Icc a b, v ^ k ∂volume = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1 : ℝ) := by
    intro a b hab k
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]
  have hmom : momentVec volume M (monomialBasis 1) g = w := by
    ext idx
    rw [momentVec_ofLp_eq hg_smul idx]
    have hsub_p : Set.Icc (1 / 2 : ℝ) 1 ⊆ M := fun v hv ↦ ⟨by linarith [hv.1], hv.2⟩
    have hsub_m : Set.Icc (-1 : ℝ) (-1 / 2) ⊆ M := fun v hv ↦ ⟨hv.1, by linarith [hv.2]⟩
    have hind : ∀ (s : Set ℝ) (hs : s ⊆ M) (hsm : MeasurableSet s) (φ : ℝ → ℝ),
        ContinuousOn φ M →
        ∫ v in M, (s.indicator 1 v) * φ v ∂volume = ∫ v in s, φ v ∂volume := fun s hs hsm φ _ ↦ by
      have hpt : (fun v ↦ (s.indicator (1 : ℝ → ℝ) v) * φ v) = s.indicator φ := by
        ext v; by_cases hv : v ∈ s <;> simp [hv]
      rw [hpt, setIntegral_indicator hsm, Set.inter_eq_self_of_subset_right hs]
    have hpow_cont : ∀ k : ℕ, ContinuousOn (fun v : ℝ ↦ v ^ k) M := fun k ↦
      (continuous_pow k).continuousOn
    let f0 : ℝ → ℝ := fun v ↦ (c0 * (1 / 2 : ℝ)) * v ^ (idx : ℕ)
    let fp : ℝ → ℝ := fun v ↦ (cp * 2) * ((Set.Icc (1 / 2 : ℝ) 1).indicator 1 v * v ^ (idx : ℕ))
    let fm : ℝ → ℝ :=
      fun v ↦ (cm * 2) * ((Set.Icc (-1 : ℝ) (-1 / 2)).indicator 1 v * v ^ (idx : ℕ))
    have h0_int : IntegrableOn f0 M volume :=
      (continuousOn_const.mul (hpow_cont idx)).integrableOn_Icc
    have hp_int : IntegrableOn fp M volume := by
      have heq : fp = fun v ↦
          (cp * 2) * (Set.Icc (1 / 2 : ℝ) 1).indicator (fun v ↦ v ^ (idx : ℕ)) v := by
        ext v
        dsimp only [fp]
        simp only [Set.indicator_apply, Pi.one_apply]
        split_ifs <;> ring
      rw [heq]
      exact ((hpow_cont idx).integrableOn_Icc.indicator measurableSet_Icc).const_mul (cp * 2)
    have hm_int : IntegrableOn fm M volume := by
      have heq : fm = fun v ↦
          (cm * 2) * (Set.Icc (-1 : ℝ) (-1 / 2)).indicator (fun v ↦ v ^ (idx : ℕ)) v := by
        ext v
        dsimp only [fm]
        simp only [Set.indicator_apply, Pi.one_apply]
        split_ifs <;> ring
      rw [heq]
      exact ((hpow_cont idx).integrableOn_Icc.indicator measurableSet_Icc).const_mul (cm * 2)
    have h0p_int : IntegrableOn (fun v ↦ f0 v + fp v) M volume := h0_int.add hp_int
    have hsplit : (fun v ↦ (monomialBasis 1 v).ofLp idx * g v) =
        fun v ↦ (f0 v + fp v) + fm v := by
      ext v; simp only [f0, fp, fm, monomialBasis_ofLp, g]; ring
    rw [hsplit, integral_add h0p_int hm_int, integral_add h0_int hp_int]
    simp only [f0, fp, fm]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hind _ hsub_p measurableSet_Icc _ (hpow_cont idx),
      hind _ hsub_m measurableSet_Icc _ (hpow_cont idx),
      hIcc_int (-1) 1 (by norm_num), hIcc_int (1 / 2) 1 (by norm_num),
      hIcc_int (-1) (-1 / 2) (by norm_num)]
    fin_cases idx <;> dsimp only [c0, cp, cm] <;> norm_num <;> ring
  exact ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, hmom⟩

/-- **Joint intended-domain non-vacuity witness** connecting the kinetic, neural-closure, and
finite-volume modules:
1. `monomialBasis 1` spans `MomentSpace 1` on $M = [-1, 1]$ (`span_image_monomialBasis_Icc 1`),
2. $u_0 = (1, 1/3)$ lies in $\mathrm{int}(\mathcal{R})$ for $M = [-1, 1]$,
3. `m1OneDimFullArch` satisfies `IsStrictlyConvexIcnn`, global strict convexity, positive-definite
   Hessian $H(u_0)$, and real-diagonalizable Friedrichs flux Jacobian $J H(u_0)$ for the actual
   1D $M_1$ flux Hessian $J = D^2 j_{*,0}(\alpha_u(u_0))$, and
4. on `periodic1DGrid 100 1` ($\Delta t = 1/2000$, $\mathrm{CFL} = 0.05$, $\sigma = 1$), the
   explicit upwind finite-volume step preserves positivity, discrete realizability, total mass,
   and dissipates total Maxwell–Boltzmann entropy. -/
theorem joint_1d_m1_intended_domain_witness :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Mvec : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let mvec : EuclideanSpace ℝ (Fin 1) → MomentSpace 1 := fun v ↦ monomialBasis 1 (v.ofLp 0)
    let u₀ : MomentSpace 1 := WithLp.toLp 2 ![1, 1 / 3]
    let α₀ : MomentSpace 1 := mbOptimalMultiplier volume Mvec mvec u₀
    let J := TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
      (mbFluxPotential volume Mvec mvec 0) α₀
    let H := TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
      (icnnEval m1OneDimFullArch) u₀
    let grid := periodic1DGrid 100 1 zero_lt_one
    let w : Fin 2 → ℝ := ![1, 1]
    let pts : Fin 2 → ℝ := ![-1, 1]
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let vFlux := periodic1DVFlux 100
    let Δt : ℝ := 1 / 2000
    let f : Fin 100 → ℝ → ℝ := fun _ v ↦ 1 / 2 + 1 / 6 * v
    Submodule.span ℝ (monomialBasis 1 '' M) = ⊤ ∧
    u₀ ∈ interior (mbRealizableSet volume M (monomialBasis 1)) ∧
    IsStrictlyConvexIcnn m1OneDimFullArch ∧
    StrictConvexOn ℝ Set.univ (icnnEval m1OneDimFullArch) ∧
    H.PosDef ∧
    (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (eig : Fin 2 → ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (J * H) * P = Matrix.diagonal eig) ∧
    (∀ i, quadMomentVec w pts (monomialBasis 1) (f i) = u₀) ∧
    (∀ i, fvEulerStep grid w pts (monomialBasis 1) B (upwindFlux vFlux f) f
      (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k)) Δt i ∈
        quadRealizableSet w pts (monomialBasis 1)) ∧
    ((fvTotalMoment grid (fvEulerStep grid w pts (monomialBasis 1) B (upwindFlux vFlux f) f
      (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k)) Δt)).ofLp 0 =
      (fvTotalMoment grid (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k))).ofLp 0) ∧
    fvTotalEntropy grid w pts (fvUpwindDensityStep grid w pts B vFlux Δt f) ≤
      fvTotalEntropy grid w pts f := by
  intro M Mvec mvec u₀ α₀ J H grid w pts B vFlux Δt f
  have hcont_mvec : ContinuousOn mvec Mvec := by
    refine Continuous.continuousOn ?_
    rw [continuous_iff_continuousAt]
    intro v
    refine ContinuousAt.comp (PiLp.continuous_toLp 2 _).continuousAt (continuousAt_pi.2 fun i ↦ ?_)
    fin_cases i
    · simp [continuousAt_const]
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
  have hJ : J.IsSymm := by
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Mvec) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    exact isSymm_hessianMatrix_mbFluxPotential_std (isCompact_closedBall 0 1)
      measurableSet_closedBall hcont_mvec 0 α₀
  have hdiag := (icnnHessian_friedrichs_diagonalizable m1OneDimFullArch_isStrictlyConvex hJ u₀).1
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by fin_cases q <;> norm_num [w]
  have hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p) := fun _ _ ↦ by norm_num [B]
  have hf_pos : ∀ i q, 0 < f i (pts q) := fun _ q ↦ by
    fin_cases q <;> simp only [f, pts] <;> norm_num
  have hmom_u0 : ∀ i, quadMomentVec w pts (monomialBasis 1) (f i) = u₀ := fun i ↦ by
    ext k
    fin_cases k
    · simp [w, pts, f, u₀, Fin.sum_univ_two]; norm_num
    · simp [w, pts, f, u₀, Fin.sum_univ_two]; norm_num
  have hv_anti : ∀ i j v, vFlux j i v = -vFlux i j v := periodic1DVFlux_antisymm (by norm_num)
  have hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) < 1 := fun i p ↦ by
    have hne : i - 1 ≠ i + 1 := (fin_succ_ne_pred (by norm_num) i).symm
    have hsum_adv : ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 =
        |(pts p)| := by
      dsimp only [grid, vFlux]
      rw [periodic1DGrid_nbrs, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
        periodic1DGrid_faceLen, periodic1DGrid_faceLen,
        periodic1DVFlux_pred (by norm_num), periodic1DVFlux_succ]
      simp only [one_mul]
      rcases le_total 0 (pts p) with h | h
      · rw [max_eq_right (neg_nonpos.2 h), max_eq_left h, abs_of_nonneg h, zero_add]
      · rw [max_eq_left (neg_nonneg.2 h), max_eq_right h, abs_of_nonpos h, add_zero]
    have hpts_abs : |(pts p)| = 1 := by fin_cases p <;> simp [pts]
    have hA_inv : (grid.A i)⁻¹ = 100 := by
      dsimp only [grid]; rw [periodic1DGrid_area]; norm_num
    have hsum_coll : ∑ q, w q * B (pts q) (pts p) = 1 := by
      simp [w, B, Fin.sum_univ_two]; norm_num
    rw [hsum_adv, hpts_abs, hA_inv, hsum_coll]
    dsimp only [Δt]; norm_num
  have hreal : ∀ i, fvEulerStep grid w pts (monomialBasis 1) B (upwindFlux vFlux f) f
      (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k)) Δt i ∈
        quadRealizableSet w pts (monomialBasis 1) := fun i ↦
    fvUpwindMoment_realizable_of_cfl grid hw_nn pts (monomialBasis 1) hB_nn vFlux
      (by norm_num [Δt]) hf_pos hcfl i
  have hflux_anti : ∀ i j v, upwindFlux vFlux f i j v + upwindFlux vFlux f j i v = 0 :=
    fun i j v ↦ upwindFlux_antisymm hv_anti f i j v
  have hmass :
      (fvTotalMoment grid (fvEulerStep grid w pts (monomialBasis 1) B (upwindFlux vFlux f) f
        (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k)) Δt)).ofLp 0 =
      (fvTotalMoment grid (fun k ↦ quadMomentVec w pts (monomialBasis 1) (f k))).ofLp 0 :=
    fvEulerStep_mass_conservation grid w pts (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (upwindFlux vFlux f) hflux_anti f _ Δt
  have hent : fvTotalEntropy grid w pts (fvUpwindDensityStep grid w pts B vFlux Δt f) ≤
      fvTotalEntropy grid w pts f :=
    fvUpwindStep_entropy_dissipation grid hw_nn pts (fun _ _ ↦ rfl) hB_nn hv_anti
      (fun i p ↦ periodic1DVFlux_div_eq_zero (by norm_num) 1 zero_lt_one i (pts p))
      (by norm_num [Δt]) (fun i q ↦ (hf_pos i q).le) (fun i p ↦ (hcfl i p).le)
  exact ⟨span_image_monomialBasis_Icc 1, u0_1d_m1_mem_interior_mbRealizableSet,
    m1OneDimFullArch_isStrictlyConvex, strictConvexOn_icnnEval m1OneDimFullArch_isStrictlyConvex,
    posDef_hessianMatrix_icnnEval m1OneDimFullArch_isStrictlyConvex u₀,
    hdiag, hmom_u0, hreal, hmass, hent⟩

end JointWitness

end Papers.arxiv_2106_09445

end
