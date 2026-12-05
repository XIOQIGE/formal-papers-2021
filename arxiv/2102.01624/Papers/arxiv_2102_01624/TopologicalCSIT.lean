module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.PerfectCSIT

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# D2D-Aided Multi-Antenna Multicasting with Topological CSIT (`arXiv:2102.01624v1`)

Continuous spatial channel modeling, two-phase topological reliability metrics, Monte Carlo
`D2D-TMAM` batch averaging, and a two-sector line-of-sight network witness, formalized under
standard Lean axioms:

1. **Polar geometry and continuous spatial channels**:
   `Papers.«arxiv-2102.01624».polarPoint`, `Papers.«arxiv-2102.01624».planarDist`,
   `Papers.«arxiv-2102.01624».topoDirectChannel`, `Papers.«arxiv-2102.01624».topoSNR1`,
   `Papers.«arxiv-2102.01624».topoPhaseOneProb`,
   `Papers.«arxiv-2102.01624».prob_topoSNR1_ge_eq_topoPhaseOneProb`, and
   `Papers.«arxiv-2102.01624».topoD2DChannel`.
2. **Continuous Phase-2 decoding and topological average success probability**:
   `Papers.«arxiv-2102.01624».topoPhaseTwoCoherentProb`,
   `Papers.«arxiv-2102.01624».topoPhaseTwoProb`,
   `Papers.«arxiv-2102.01624».prob_topoPhaseTwo_fixedSet`,
   `Papers.«arxiv-2102.01624».sq_integral_mul_sqrt_le`,
   `Papers.«arxiv-2102.01624».prob_topoPhaseTwo_fixedSet_le`,
   `Papers.«arxiv-2102.01624».topoPhaseTwoCoherentProb_le_topoPhaseTwoProb`,
   `Papers.«arxiv-2102.01624».topoAvgSuccessProb`, and
   `Papers.«arxiv-2102.01624».topoAvgSuccessProb_mem_Icc`.
3. **Monte Carlo `D2D-TMAM` algorithm**:
   `Papers.«arxiv-2102.01624».TmamBatch`, `Papers.«arxiv-2102.01624».topoTmamBatch`,
   `Papers.«arxiv-2102.01624».d2dTmamCov`, `Papers.«arxiv-2102.01624».d2dTmamRate`,
   `Papers.«arxiv-2102.01624».isTransmitCov_d2dTmamCov`,
   `Papers.«arxiv-2102.01624».d2dTmamRate_nonneg`,
   `Papers.«arxiv-2102.01624».d2dTmamRate_le_avg_sup_phaseOneRate`, and
   `Papers.«arxiv-2102.01624».avg_multicastCapacity_le_d2dTmamRate`.
4. **Two-sector line-of-sight topological witness**:
   `Papers.«arxiv-2102.01624».toyTwoSectorsSet`,
   `Papers.«arxiv-2102.01624».polarAreaMeasure`,
   `Papers.«arxiv-2102.01624».polarAreaMeasure_real_toyTwoSectorsSet`,
   `Papers.«arxiv-2102.01624».setIntegral_toyTwoSectorsSet_density`, and
   `Papers.«arxiv-2102.01624».exists_toyTwoSectors_witness`.

## Source correspondence

- Section 5 (`\label{sec:continuous}`, `\eqref{eq:h(p)}`–`\eqref{eq:P_av_succ_cont2}`, lines
  571–606): `polarPoint`, `planarDist`, `topoDirectChannel`, `topoSNR1`, `topoPhaseOneProb`,
  `prob_topoSNR1_ge_eq_topoPhaseOneProb`, `topoD2DChannel`, `topoPhaseTwoCoherentProb`,
  `topoPhaseTwoProb`, `prob_topoPhaseTwo_fixedSet`, `sq_integral_mul_sqrt_le`,
  `prob_topoPhaseTwo_fixedSet_le`, `topoPhaseTwoCoherentProb_le_topoPhaseTwoProb`,
  `topoAvgSuccessProb`, `topoAvgSuccessProb_mem_Icc`.
- Section 5.1 (Algorithm 3 `\label{alg:A3}`, Steps `(S.1)`–`(S.3)`, lines 607–635): `TmamBatch`,
  `topoTmamBatch`, `d2dTmamCov`, `d2dTmamRate`, `isTransmitCov_d2dTmamCov`,
  `d2dTmamRate_nonneg`, `d2dTmamRate_le_avg_sup_phaseOneRate`,
  `avg_multicastCapacity_le_d2dTmamRate`.
- Section 6.3 (`\label{fig:toy1}`, Fig. 5(a) `Toy_ex_scenario2.pdf`, lines 741–743):
  `toyTwoSectorsSet`, `polarAreaMeasure`, `polarAreaMeasure_real_toyTwoSectorsSet`,
  `setIntegral_toyTwoSectorsSet_density`, `exists_toyTwoSectors_witness`.

## Source discrepancies

- In `\eqref{eq:P_2_topol}` (`main.tex`, lines 595–599), the coherent Phase-2 decoding
  probability on the first line (`topoPhaseTwoCoherentProb`) involves the squared integral
  $\big(\int_{\mathcal{U}} f(\mathbf{p}') \sqrt{\gamma(\mathbf{p}, \mathbf{p}')}\,
  \mathrm{d}\mathbf{p}'\big)^2$, which is bounded above via Cauchy--Schwarz
  (`topoPhaseTwoCoherentProb_le_topoPhaseTwoProb`) by the non-coherent exponential expectation
  on the second line (`topoPhaseTwoProb`) whenever $0 \le f$ and
  $\int_{\mathcal{U}} f\,\mathrm{d}\nu \le 1$; equality fails strictly in general, and a formal
  counterexample is proved in `Papers/arxiv-2102.01624/ErrataAsymptotics.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
  Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Polar Geometry and Continuous Spatial Channels -/

section PolarGeometryAndChannels

/-- Planar Cartesian point `WithLp.toLp 2 ![ρ * cos θ, ρ * sin θ]` corresponding to polar
coordinates `(θ, ρ)` relative to the base station at the origin. -/
noncomputable def polarPoint (θ ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]

/-- Definitional unfolding of `polarPoint`. -/
theorem polarPoint_def (θ ρ : ℝ) :
    polarPoint θ ρ = WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] := by rfl

/-- Coordinate evaluation of `polarPoint`. -/
@[simp, grind =] theorem polarPoint_apply (θ ρ : ℝ) (i : Fin 2) :
    (polarPoint θ ρ).ofLp i = ![ρ * Real.cos θ, ρ * Real.sin θ] i := by rfl

/-- Euclidean norm of `polarPoint θ ρ` equals `|ρ|`. -/
@[simp] theorem norm_polarPoint (θ ρ : ℝ) : ‖polarPoint θ ρ‖ = |ρ| := by
  have hsq : ‖polarPoint θ ρ‖ ^ 2 = |ρ| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, polarPoint_apply, polarPoint_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
        = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- Euclidean norm of `polarPoint θ ρ` simplifies to `ρ` when `0 ≤ ρ`. -/
theorem norm_polarPoint_of_nonneg (θ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖polarPoint θ ρ‖ = ρ := by
  rw [norm_polarPoint, abs_of_nonneg hρ]

/-- Planar Euclidean distance $d(\mathbf{p}, \mathbf{p}')$ between two polar coordinate pairs
`p = (θ, ρ)` and `q = (θ', ρ')`. -/
noncomputable def planarDist (p q : ℝ × ℝ) : ℝ :=
  dist (polarPoint p.1 p.2) (polarPoint q.1 q.2)

/-- Definitional unfolding of `planarDist`. -/
theorem planarDist_def (p q : ℝ × ℝ) :
    planarDist p q = dist (polarPoint p.1 p.2) (polarPoint q.1 q.2) := by rfl

/-- `planarDist p p = 0`. -/
@[simp] theorem planarDist_self (p : ℝ × ℝ) : planarDist p p = 0 :=
  dist_self _

/-- Symmetry of `planarDist`. -/
theorem planarDist_comm (p q : ℝ × ℝ) : planarDist p q = planarDist q p :=
  dist_comm _ _

/-- Nonnegativity of `planarDist`. -/
theorem planarDist_nonneg (p q : ℝ × ℝ) : 0 ≤ planarDist p q :=
  dist_nonneg

/-- Reverse triangle inequality in polar coordinates: `|p.2 - q.2| ≤ planarDist p q` whenever
`0 ≤ p.2` and `0 ≤ q.2`. -/
theorem abs_sub_le_planarDist {p q : ℝ × ℝ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    |p.2 - q.2| ≤ planarDist p q := by
  calc |p.2 - q.2| = |‖polarPoint p.1 p.2‖ - ‖polarPoint q.1 q.2‖| := by
        rw [norm_polarPoint_of_nonneg p.1 hp, norm_polarPoint_of_nonneg q.1 hq]
    _ ≤ ‖polarPoint p.1 p.2 - polarPoint q.1 q.2‖ :=
        abs_norm_sub_norm_le (polarPoint p.1 p.2) (polarPoint q.1 q.2)
    _ = planarDist p q := by rw [planarDist_def, dist_eq_norm]

/-- Triangle inequality upper bound `planarDist p q ≤ p.2 + q.2` for `0 ≤ p.2` and
`0 ≤ q.2`. -/
theorem planarDist_le_add {p q : ℝ × ℝ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    planarDist p q ≤ p.2 + q.2 := by
  calc planarDist p q = dist (polarPoint p.1 p.2) (polarPoint q.1 q.2) := planarDist_def p q
    _ ≤ ‖polarPoint p.1 p.2‖ + ‖polarPoint q.1 q.2‖ :=
        dist_le_norm_add_norm (polarPoint p.1 p.2) (polarPoint q.1 q.2)
    _ = p.2 + q.2 := by rw [norm_polarPoint_of_nonneg p.1 hp, norm_polarPoint_of_nonneg q.1 hq]

/-- Direct BS-to-position channel $\mathbf{h}(\mathbf{p}) = \eta \sqrt{\gamma(\mathbf{p})}
\mathbf{a}(\theta)$ at polar location `p = (θ, ρ)`. -/
noncomputable def topoDirectChannel {M : ℕ} (η : ℂ) (γp θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  directChannel η γp θ

/-- Definitional unfolding of `topoDirectChannel`. -/
theorem topoDirectChannel_def {M : ℕ} (η : ℂ) (γp θ : ℝ) :
    topoDirectChannel (M := M) η γp θ = directChannel η γp θ := by rfl

/-- First-phase receive SNR
$\mathrm{SNR}_1(\mathbf{p}, \mathbf{\Gamma}) = |\eta|^2 \gamma(\mathbf{p}) \xi_0
\mathbf{a}^{\mathrm{H}}(\theta) \mathbf{\Gamma} \mathbf{a}(\theta)$ at polar location
`(θ, ρ)`. -/
noncomputable def topoSNR1 {M : ℕ} (ξ₀ γp θ : ℝ) (Γ : Matrix.HermFrobenius (Fin M))
    (η : ℂ) : ℝ :=
  ξ₀ * γp * ‖η‖ ^ 2 * quadForm Γ (ulaArrayVector M θ)

/-- Definitional unfolding of `topoSNR1`. -/
theorem topoSNR1_def {M : ℕ} (ξ₀ γp θ : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (η : ℂ) :
    topoSNR1 ξ₀ γp θ Γ η = ξ₀ * γp * ‖η‖ ^ 2 * quadForm Γ (ulaArrayVector M θ) := by rfl

/-- Relation between `topoSNR1` and the quadratic form of `topoDirectChannel` for `0 ≤ γp`. -/
theorem topoSNR1_eq_quadForm_topoDirectChannel {M : ℕ} (ξ₀ : ℝ) {γp : ℝ} (hγ : 0 ≤ γp)
    (θ : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (η : ℂ) :
    topoSNR1 ξ₀ γp θ Γ η = ξ₀ * quadForm Γ (topoDirectChannel (M := M) η γp θ) := by
  rw [topoSNR1_def, topoDirectChannel_def, quadForm_directChannel Γ η hγ θ]
  ring

/-- `topoSNR1` vanishes at obstacle positions where the average channel power gain `γp = 0`. -/
@[simp] theorem topoSNR1_eq_zero_of_gamma_zero {M : ℕ} (ξ₀ θ : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) (η : ℂ) :
    topoSNR1 ξ₀ 0 θ Γ η = 0 := by
  simp [topoSNR1_def]

/-- Guarded first-phase decoding probability
$\mathrm{P}_1(\mathbf{p}, r, \mathbf{\Gamma}) = \exp\big(-\frac{2^r - 1}{\gamma(\mathbf{p})
\xi_0 \mathbf{a}^{\mathrm{H}}(\theta)\mathbf{\Gamma}\mathbf{a}(\theta)}\big)$ at location
`(θ, ρ)` with pathloss gain `γp`. -/
noncomputable def topoPhaseOneProb {M : ℕ} (ξ₀ γp θ : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) (r : ℝ) : ℝ :=
  statPhaseOneProb ξ₀ γp (quadForm Γ (ulaArrayVector M θ)) r

/-- Definitional unfolding of `topoPhaseOneProb`. -/
theorem topoPhaseOneProb_def {M : ℕ} (ξ₀ γp θ : ℝ) (Γ : Matrix.HermFrobenius (Fin M))
    (r : ℝ) :
    topoPhaseOneProb ξ₀ γp θ Γ r =
      statPhaseOneProb ξ₀ γp (quadForm Γ (ulaArrayVector M θ)) r := by rfl

/-- `topoPhaseOneProb` lies in `[0, 1]`. -/
theorem topoPhaseOneProb_mem_Icc {M : ℕ} (ξ₀ γp θ : ℝ) (Γ : Matrix.HermFrobenius (Fin M))
    (r : ℝ) :
    topoPhaseOneProb ξ₀ γp θ Γ r ∈ Icc 0 1 :=
  statPhaseOneProb_mem_Icc ξ₀ γp (quadForm Γ (ulaArrayVector M θ)) r

/-- For positive target rate `0 < r`, `topoPhaseOneProb` vanishes at obstacle positions
(`γp = 0`). -/
theorem topoPhaseOneProb_eq_zero_of_gamma_zero_pos {M : ℕ} (ξ₀ θ : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) {r : ℝ} (hr : 0 < r) :
    topoPhaseOneProb ξ₀ 0 θ Γ r = 0 := by
  rw [topoPhaseOneProb_def, statPhaseOneProb_def, ite_eq_right (not_le.mpr hr),
    ite_eq_left (by simp)]

private lemma expMeasure_one_real_Ici {c : ℝ} (hc : 0 ≤ c) :
    (expMeasure 1).real (Ici c) = Real.exp (-c) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_expMeasure 1
  have hsub : Ici c ⊆ Ioi c ∪ {c} := fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ Or.inr h.symm) Or.inl
  have hle : (expMeasure 1).real (Ici c) ≤ (expMeasure 1).real (Ioi c) := by
    calc (expMeasure 1).real (Ici c)
        ≤ (expMeasure 1).real (Ioi c ∪ {c}) := measureReal_mono hsub
      _ ≤ (expMeasure 1).real (Ioi c) + (expMeasure 1).real {c} := measureReal_union_le _ _
      _ = (expMeasure 1).real (Ioi c) := by
            rw [measureReal_def, measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  have h01 : (expMeasure 1).real (Ici c) = (expMeasure 1).real (Ioi c) :=
    le_antisymm hle (measureReal_mono Ioi_subset_Ici_self)
  rw [h01, measureReal_Ioi_expMeasure zero_lt_one c, ite_eq_left hc, one_mul]

private lemma expMeasure_one_real_inter_Ici_zero (S : Set ℝ) :
    (expMeasure 1).real (S ∩ Ici 0) = (expMeasure 1).real S := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : (expMeasure 1) (Ici 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      expMeasure_one_real_Ici le_rfl, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hcompl : (expMeasure 1) (Ici 0)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, h0, tsub_self]
  have hdiff : (expMeasure 1) (S \ Ici 0) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl S (Ici 0)) hcompl
  rw [measureReal_def, measureReal_def, ← MeasureTheory.measure_inter_add_sdiff S measurableSet_Ici,
    hdiff, add_zero]

private lemma prob_unit_ge_eq_statPhaseOneProb {ξ₀ γ aGa : ℝ} (hξ : 0 ≤ ξ₀) (hγ : 0 ≤ γ)
    (ha : 0 ≤ aGa) (r : ℝ) :
    (stdComplexGaussianMeasure Unit).real
        {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η ()‖ ^ 2 * aGa)} =
      statPhaseOneProb ξ₀ γ aGa r := by
  have hs_nonneg : 0 ≤ ξ₀ * γ * aGa := mul_nonneg (mul_nonneg hξ hγ) ha
  let S : Set ℝ := {x : ℝ | r ≤ Real.logb 2 (1 + (ξ₀ * γ * aGa) * x)}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_
    simp only [Real.logb]
    fun_prop
  have hset_eq : {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η ()‖ ^ 2 * aGa)} =
      (fun η : Unit → ℂ ↦ ‖η ()‖ ^ 2) ⁻¹' S := by
    ext η; simp only [S, mem_preimage, mem_ofPred_eq]; ring_nf
  have hmap_real : (stdComplexGaussianMeasure Unit).real
      {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η ()‖ ^ 2 * aGa)} =
      (expMeasure 1).real S := by
    rw [hset_eq, ← map_measureReal_apply (by fun_prop) hS_meas,
      map_norm_sq_eval_stdComplexGaussianMeasure Unit ()]
  rw [hmap_real, ← expMeasure_one_real_inter_Ici_zero S, statPhaseOneProb_def]
  rcases le_or_gt r 0 with hr | hr
  · rw [ite_eq_left hr]
    have hinter : S ∩ Ici 0 = Ici 0 := by
      rw [inter_eq_right]
      intro x hx
      rw [mem_Ici] at hx
      exact hr.trans
        (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (mul_nonneg hs_nonneg hx)))
    rw [hinter, expMeasure_one_real_Ici le_rfl, neg_zero, Real.exp_zero]
  · rw [ite_eq_right (not_le.mpr hr)]
    rcases le_or_gt (ξ₀ * γ * aGa) 0 with hs | hs
    · have hs0 : ξ₀ * γ * aGa = 0 := le_antisymm hs hs_nonneg
      rw [ite_eq_left hs]
      have hempty : S ∩ Ici 0 = ∅ := by
        ext x
        simp [S, hs0, hr]
      simp [hempty]
    · rw [ite_eq_right (not_le.mpr hs)]
      let thresh : ℝ := (2 ^ r - 1) / (ξ₀ * γ * aGa)
      have hthresh_nonneg : 0 ≤ thresh :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le)) hs.le
      have hinter : S ∩ Ici 0 = Ici thresh := by
        ext x
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ici]
        constructor
        · rintro ⟨hxS, hx0⟩
          have hpos1 : 0 < 1 + (ξ₀ * γ * aGa) * x :=
            lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hs.le hx0))
          rw [Real.le_logb_iff_rpow_le (by norm_num) hpos1] at hxS
          rw [div_le_iff₀ hs]
          linarith
        · intro hxth
          have hx0 : 0 ≤ x := hthresh_nonneg.trans hxth
          have hpos1 : 0 < 1 + (ξ₀ * γ * aGa) * x :=
            lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hs.le hx0))
          refine ⟨?_, hx0⟩
          rw [Real.le_logb_iff_rpow_le (by norm_num) hpos1]
          rw [div_le_iff₀ hs] at hxth
          linarith
      rw [hinter, expMeasure_one_real_Ici hthresh_nonneg]

/-- Exact first-phase decoding probability under $\eta \sim \mathcal{CN}(0, 1)$ at spatial
position `(θ, ρ)` with pathloss gain `γp`. -/
theorem prob_topoSNR1_ge_eq_topoPhaseOneProb {M : ℕ} {ξ₀ γp : ℝ} (hξ : 0 ≤ ξ₀) (hγ : 0 ≤ γp)
    (θ : ℝ) {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) (r : ℝ) :
    (stdComplexGaussianMeasure Unit).real
        {η : Unit → ℂ | r ≤ Real.logb 2 (1 + topoSNR1 ξ₀ γp θ Γ (η ()))} =
      topoPhaseOneProb ξ₀ γp θ Γ r := by
  simp only [topoSNR1_def, topoPhaseOneProb_def]
  exact prob_unit_ge_eq_statPhaseOneProb hξ hγ (quadForm_nonneg hΓ (ulaArrayVector M θ)) r

/-- Spatial D2D channel $h(\mathbf{p}, \mathbf{p}') = \eta \sqrt{\gamma(\mathbf{p}, \mathbf{p}')}$
between positions `p` and `p'`. -/
noncomputable def topoD2DChannel (η : ℂ) (γpp : ℝ) : ℂ :=
  d2dChannel η γpp

/-- Definitional unfolding of `topoD2DChannel`. -/
theorem topoD2DChannel_def (η : ℂ) (γpp : ℝ) :
    topoD2DChannel η γpp = d2dChannel η γpp := by rfl

end PolarGeometryAndChannels

/-! ### 2. Continuous Phase-2 Decoding and Topological Average Success Probability -/

section ContinuousPhaseTwo

/-- Coherent spatial integral Phase-2 decoding probability
$\mathbb{E}_{\mathcal{U}}\big[\Pr\big[\log_2\big(1 + \big|\int_{\mathcal{U}}
\sqrt{\xi_{\mathrm{ue}}} f(\mathbf{p}') h(\mathbf{p}, \mathbf{p}')\,\mathrm{d}\mathbf{p}'
\big|^2\big) \ge r\big]\big]$ with scalar small-scale fading $\eta \sim \mathcal{CN}(0, 1)$. -/
noncomputable def topoPhaseTwoCoherentProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  ∫ ω, (stdComplexGaussianMeasure Unit).real
    {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U ω,
      (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)} ∂P

/-- Definitional unfolding of `topoPhaseTwoCoherentProb`. -/
theorem topoPhaseTwoCoherentProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) :
    topoPhaseTwoCoherentProb P ν f ξ_ue γd2d U p r =
      ∫ ω, (stdComplexGaussianMeasure Unit).real
        {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U ω,
          (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)}
        ∂P := by rfl

/-- `topoPhaseTwoCoherentProb` lies in `[0, 1]` whenever `P` is a probability measure. -/
theorem topoPhaseTwoCoherentProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ)
    (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) :
    topoPhaseTwoCoherentProb P ν f ξ_ue γd2d U p r ∈ Icc 0 1 := by
  rw [topoPhaseTwoCoherentProb_def]
  refine ⟨integral_nonneg fun _ ↦ measureReal_nonneg, ?_⟩
  by_cases hint : Integrable (fun ω ↦ (stdComplexGaussianMeasure Unit).real
      {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U ω,
        (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)}) P
  · refine (integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
    exact measureReal_le_one
  · rw [integral_undef hint]
    exact zero_le_one

/-- Guarded non-coherent exponential Phase-2 decoding probability
$\mathbb{E}_{\mathcal{U}}\big[\exp\big(-\frac{2^r - 1}{\xi_{\mathrm{ue}} \int_{\mathcal{U}}
f(\mathbf{p}') \gamma(\mathbf{p}, \mathbf{p}')\,\mathrm{d}\mathbf{p}'}\big)\big]$. -/
noncomputable def topoPhaseTwoProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  ∫ ω, (if r ≤ 0 then 1
    else if ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν) ≤ 0 then 0
    else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν))))) ∂P

/-- Definitional unfolding of `topoPhaseTwoProb`. -/
theorem topoPhaseTwoProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) :
    topoPhaseTwoProb P ν f ξ_ue γd2d U p r =
      ∫ ω, (if r ≤ 0 then 1
        else if ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν) ≤ 0 then 0
        else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν))))) ∂P := by
  rfl

/-- `topoPhaseTwoProb` lies in `[0, 1]` whenever `P` is a probability measure. -/
theorem topoPhaseTwoProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (ξ_ue : ℝ)
    (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U : Ω → Set (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ) :
    topoPhaseTwoProb P ν f ξ_ue γd2d U p r ∈ Icc 0 1 := by
  rw [topoPhaseTwoProb_def]
  have hmem : ∀ ω, (if r ≤ 0 then 1
      else if ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν) ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν))))) ∈
      Icc (0 : ℝ) 1 := by
    intro ω
    simpa [statPhaseOneProb_def] using
      statPhaseOneProb_mem_Icc ξ_ue (∫ p' in U ω, f p' * γd2d p p' ∂ν) 1 r
  refine ⟨integral_nonneg fun ω ↦ (hmem ω).1, ?_⟩
  by_cases hint : Integrable (fun ω ↦ if r ≤ 0 then 1
      else if ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν) ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν))))) P
  · exact (integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ (hmem ω).2).trans_eq (by simp)
  · rw [integral_undef hint]
    exact zero_le_one

private lemma norm_sq_integral_topoD2D (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ)
    {ξ_ue : ℝ} (hξ : 0 ≤ ξ_ue) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U₀ : Set (ℝ × ℝ))
    (p : ℝ × ℝ) (η : ℂ) :
    ‖∫ p' in U₀, (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel η (γd2d p p') ∂ν‖ ^ 2 =
      ξ_ue * (∫ p' in U₀, f p' * Real.sqrt (γd2d p p') ∂ν) ^ 2 * ‖η‖ ^ 2 * 1 := by
  have heq : (fun p' ↦ (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel η (γd2d p p')) =
      fun p' ↦ ((Real.sqrt ξ_ue : ℂ) * η) * ((f p' * Real.sqrt (γd2d p p') : ℝ) : ℂ) := by
    ext p'
    simp only [topoD2DChannel_def, d2dChannel_def, Complex.ofReal_mul]
    ring
  rw [heq, integral_const_mul, integral_complex_ofReal, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt hξ]
  ring

/-- Exact evaluation of the coherent Phase-2 decoding probability for a fixed active relay set
`U₀` under `η ~ ℂN(0, 1)`. -/
theorem prob_topoPhaseTwo_fixedSet (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ)
    {ξ_ue : ℝ} (hξ : 0 ≤ ξ_ue) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U₀ : Set (ℝ × ℝ))
    (p : ℝ × ℝ) (r : ℝ) :
    (stdComplexGaussianMeasure Unit).real {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U₀,
      (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)} =
      statPhaseOneProb ξ_ue ((∫ p' in U₀, f p' * Real.sqrt (γd2d p p') ∂ν) ^ 2) 1 r := by
  simp_rw [norm_sq_integral_topoD2D ν f hξ γd2d U₀ p]
  exact prob_unit_ge_eq_statPhaseOneProb hξ (sq_nonneg _) zero_le_one r

/-- Cauchy--Schwarz inequality for the spatial Phase-2 kernel:
$\big(\int_{U_0} f(\mathbf{p}') \sqrt{\gamma(\mathbf{p}, \mathbf{p}')}\,\mathrm{d}\nu\big)^2
\le \big(\int_{U_0} f\,\mathrm{d}\nu\big) \big(\int_{U_0} f(\mathbf{p}')
\gamma(\mathbf{p}, \mathbf{p}')\,\mathrm{d}\nu\big)$. -/
theorem sq_integral_mul_sqrt_le (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ)
    (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U₀ : Set (ℝ × ℝ)) (p : ℝ × ℝ)
    (hf_nn : ∀ᵐ p' ∂(ν.restrict U₀), 0 ≤ f p')
    (hγ_nn : ∀ᵐ p' ∂(ν.restrict U₀), 0 ≤ γd2d p p')
    (hf_int : IntegrableOn f U₀ ν)
    (hfg_int : IntegrableOn (fun p' ↦ f p' * γd2d p p') U₀ ν) :
    (∫ p' in U₀, f p' * Real.sqrt (γd2d p p') ∂ν) ^ 2 ≤
      (∫ p' in U₀, f p' ∂ν) * (∫ p' in U₀, f p' * γd2d p p' ∂ν) := by
  let μ := ν.restrict U₀
  have hf_int' : Integrable f μ := hf_int
  have hfg_int' : Integrable (fun p' ↦ f p' * γd2d p p') μ := hfg_int
  have hsqrt_ae : (fun p' ↦ f p' * Real.sqrt (γd2d p p')) =ᵐ[μ]
      fun p' ↦ Real.sqrt (f p' * (f p' * γd2d p p')) := by
    filter_upwards [hf_nn, hγ_nn] with p' hfp' hgp'
    rw [show f p' * (f p' * γd2d p p') = f p' ^ 2 * γd2d p p' by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfp']
  have h_aem : AEStronglyMeasurable (fun p' ↦ f p' * Real.sqrt (γd2d p p')) μ := by
    refine AEStronglyMeasurable.congr ?_ hsqrt_ae.symm
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hf_int'.aestronglyMeasurable.mul hfg_int'.aestronglyMeasurable))
  have h_bound : ∀ᵐ p' ∂μ, ‖f p' * Real.sqrt (γd2d p p')‖ ≤
      (1 / 2 : ℝ) * (f p' + f p' * γd2d p p') := by
    filter_upwards [hf_nn, hγ_nn] with p' hfp' hgp'
    have hnn : 0 ≤ f p' * Real.sqrt (γd2d p p') := mul_nonneg hfp' (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq : 0 ≤ f p' * (1 - Real.sqrt (γd2d p p')) ^ 2 := mul_nonneg hfp' (sq_nonneg _)
    have hsq' : 0 ≤ f p' - 2 * (f p' * Real.sqrt (γd2d p p')) + f p' * γd2d p p' := by
      calc 0 ≤ f p' * (1 - Real.sqrt (γd2d p p')) ^ 2 := hsq
        _ = f p' - 2 * (f p' * Real.sqrt (γd2d p p')) +
            f p' * (Real.sqrt (γd2d p p') ^ 2) := by ring
        _ = f p' - 2 * (f p' * Real.sqrt (γd2d p p')) + f p' * γd2d p p' := by
            rw [Real.sq_sqrt hgp']
    linarith
  have hsqrt_int : Integrable (fun p' ↦ f p' * Real.sqrt (γd2d p p')) μ :=
    ((hf_int'.add hfg_int').const_mul (1 / 2 : ℝ)).mono' h_aem h_bound
  set A : ℝ := ∫ p' in U₀, f p' ∂ν
  set B : ℝ := ∫ p' in U₀, f p' * γd2d p p' ∂ν
  set C : ℝ := ∫ p' in U₀, f p' * Real.sqrt (γd2d p p') ∂ν
  have hA_nn : 0 ≤ A := integral_nonneg_of_ae hf_nn
  have hC_nn : 0 ≤ C := integral_nonneg_of_ae <| by
    filter_upwards [hf_nn, hγ_nn] with p' hfp' hgp'
    exact mul_nonneg hfp' (Real.sqrt_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hpt : 0 ≤ᵐ[μ] fun p' ↦ t ^ 2 * f p' - 2 * t * (f p' * Real.sqrt (γd2d p p')) +
        f p' * γd2d p p' := by
      filter_upwards [hf_nn, hγ_nn] with p' hfp' hgp'
      calc 0 ≤ f p' * (t - Real.sqrt (γd2d p p')) ^ 2 := mul_nonneg hfp' (sq_nonneg _)
        _ = t ^ 2 * f p' - 2 * t * (f p' * Real.sqrt (γd2d p p')) +
            f p' * (Real.sqrt (γd2d p p') ^ 2) := by ring
        _ = t ^ 2 * f p' - 2 * t * (f p' * Real.sqrt (γd2d p p')) + f p' * γd2d p p' := by
            rw [Real.sq_sqrt hgp']
    have hint_comb : Integrable (fun p' ↦ t ^ 2 * f p' -
        2 * t * (f p' * Real.sqrt (γd2d p p'))) μ :=
      (hf_int'.const_mul (t ^ 2)).sub (hsqrt_int.const_mul (2 * t))
    have hle := integral_nonneg_of_ae hpt
    rw [integral_add hint_comb hfg_int', integral_sub (hf_int'.const_mul (t ^ 2))
      (hsqrt_int.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hle
    exact hle
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hCne
      have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hCne)
      have ht := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at ht
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
        field_simp [hC_pos.ne']
      linarith
    rw [hC0, ← hA0]
    norm_num
  · have ht := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']
      ring
    rw [hsimp, div_nonneg_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma statPhaseOneProb_mono_gamma {ξ₀ γ₁ γ₂ : ℝ} (hξ : 0 ≤ ξ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ : γ₁ ≤ γ₂) (r : ℝ) :
    statPhaseOneProb ξ₀ γ₁ 1 r ≤ statPhaseOneProb ξ₀ γ₂ 1 r := by
  have hγ₂ : 0 ≤ γ₂ := hγ₁.trans hγ
  rw [statPhaseOneProb_def, statPhaseOneProb_def]
  by_cases hr : r ≤ 0
  · simp [hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    have hr_gt : 0 < r := lt_of_not_ge hr
    by_cases hs₁ : ξ₀ * γ₁ * 1 ≤ 0
    · rw [ite_eq_left hs₁]
      by_cases hs₂ : ξ₀ * γ₂ * 1 ≤ 0
      · rw [ite_eq_left hs₂]
      · rw [ite_eq_right hs₂]; exact (Real.exp_pos _).le
    · rw [ite_eq_right hs₁]
      have hs₁_gt : 0 < ξ₀ * γ₁ * 1 := lt_of_not_ge hs₁
      have hmul : ξ₀ * γ₁ * 1 ≤ ξ₀ * γ₂ * 1 := by nlinarith
      have hs₂_gt : 0 < ξ₀ * γ₂ * 1 := hs₁_gt.trans_le hmul
      rw [ite_eq_right (not_le.mpr hs₂_gt), Real.exp_le_exp]
      have hnum : 0 ≤ (2 : ℝ) ^ r - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr_gt.le)
      exact neg_le_neg (div_le_div_of_nonneg_left hnum hs₁_gt hmul)

/-- Set-level inequality relating the coherent Phase-2 probability to the non-coherent
exponential integrand via Cauchy--Schwarz when `∫_{U₀} f ∂ν ≤ 1`. -/
theorem prob_topoPhaseTwo_fixedSet_le (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ)
    {ξ_ue : ℝ} (hξ : 0 ≤ ξ_ue) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U₀ : Set (ℝ × ℝ))
    (p : ℝ × ℝ) (r : ℝ) (hf_nn : ∀ᵐ p' ∂(ν.restrict U₀), 0 ≤ f p')
    (hγ_nn : ∀ᵐ p' ∂(ν.restrict U₀), 0 ≤ γd2d p p')
    (hf_int : IntegrableOn f U₀ ν)
    (hfg_int : IntegrableOn (fun p' ↦ f p' * γd2d p p') U₀ ν)
    (hf_le : ∫ p' in U₀, f p' ∂ν ≤ 1) :
    (stdComplexGaussianMeasure Unit).real {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U₀,
      (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)} ≤
      if r ≤ 0 then 1
      else if ξ_ue * (∫ p' in U₀, f p' * γd2d p p' ∂ν) ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U₀, f p' * γd2d p p' ∂ν)))) := by
  rw [prob_topoPhaseTwo_fixedSet ν f hξ γd2d U₀ p r]
  have hB_nn : 0 ≤ ∫ p' in U₀, f p' * γd2d p p' ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_nn, hγ_nn] with p' hfp' hgp'
    exact mul_nonneg hfp' hgp'
  have hcs := sq_integral_mul_sqrt_le ν f γd2d U₀ p hf_nn hγ_nn hf_int hfg_int
  have hle : (∫ p' in U₀, f p' * Real.sqrt (γd2d p p') ∂ν) ^ 2 ≤
      ∫ p' in U₀, f p' * γd2d p p' ∂ν :=
    hcs.trans (by nlinarith)
  simpa [statPhaseOneProb_def] using
    statPhaseOneProb_mono_gamma hξ (sq_nonneg _) hle r

/-- Global Cauchy--Schwarz comparison between `topoPhaseTwoCoherentProb` and
`topoPhaseTwoProb` whenever the UE density `f` integrates to at most `1` on `U ω` a.e. -/
theorem topoPhaseTwoCoherentProb_le_topoPhaseTwoProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ)
    {ξ_ue : ℝ} (hξ : 0 ≤ ξ_ue) (γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (U : Ω → Set (ℝ × ℝ))
    (p : ℝ × ℝ) (r : ℝ)
    (hm : AEStronglyMeasurable (fun ω ↦ ∫ p' in U ω, f p' * γd2d p p' ∂ν) P)
    (hf_nn : ∀ᵐ ω ∂P, ∀ᵐ p' ∂(ν.restrict (U ω)), 0 ≤ f p')
    (hγ_nn : ∀ᵐ ω ∂P, ∀ᵐ p' ∂(ν.restrict (U ω)), 0 ≤ γd2d p p')
    (hf_int : ∀ᵐ ω ∂P, IntegrableOn f (U ω) ν)
    (hfg_int : ∀ᵐ ω ∂P, IntegrableOn (fun p' ↦ f p' * γd2d p p') (U ω) ν)
    (hf_le : ∀ᵐ ω ∂P, ∫ p' in U ω, f p' ∂ν ≤ 1) :
    topoPhaseTwoCoherentProb P ν f ξ_ue γd2d U p r ≤
      topoPhaseTwoProb P ν f ξ_ue γd2d U p r := by
  let lhsFn : Ω → ℝ := fun ω ↦ (stdComplexGaussianMeasure Unit).real
    {η : Unit → ℂ | r ≤ Real.logb 2 (1 + ‖∫ p' in U ω,
      (Real.sqrt ξ_ue : ℂ) * (f p' : ℂ) * topoD2DChannel (η ()) (γd2d p p') ∂ν‖ ^ 2)}
  let rhsFn : Ω → ℝ := fun ω ↦ if r ≤ 0 then 1
    else if ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν) ≤ 0 then 0
    else Real.exp (-((2 ^ r - 1) / (ξ_ue * (∫ p' in U ω, f p' * γd2d p p' ∂ν))))
  have hrhs_mem : ∀ ω, rhsFn ω ∈ Icc (0 : ℝ) 1 := fun ω ↦ by
    simpa [rhsFn, statPhaseOneProb_def] using
      statPhaseOneProb_mem_Icc ξ_ue (∫ p' in U ω, f p' * γd2d p p' ∂ν) 1 r
  have hrhs_aem : AEMeasurable rhsFn P := by
    by_cases hr : r ≤ 0
    · have heq : rhsFn = fun _ ↦ (1 : ℝ) := by ext ω; simp [rhsFn, hr]
      rw [heq]; exact aemeasurable_const
    · let g : ℝ → ℝ := fun x ↦
        if ξ_ue * x ≤ 0 then 0 else Real.exp (-((2 ^ r - 1) / (ξ_ue * x)))
      have hg_meas : Measurable g := by
        refine Measurable.ite (measurableSet_le (measurable_const.mul measurable_id)
          measurable_const) measurable_const ?_
        fun_prop
      have heq : rhsFn = g ∘ fun ω ↦ ∫ p' in U ω, f p' * γd2d p p' ∂ν := by
        ext ω; simp [rhsFn, g, hr]
      rw [heq]
      exact hg_meas.comp_aemeasurable hm.aemeasurable
  have hrhs_int : Integrable rhsFn P :=
    Integrable.of_mem_Icc 0 1 hrhs_aem (Filter.Eventually.of_forall hrhs_mem)
  rw [topoPhaseTwoCoherentProb_def, topoPhaseTwoProb_def]
  change ∫ ω, lhsFn ω ∂P ≤ ∫ ω, rhsFn ω ∂P
  by_cases hlhs_int : Integrable lhsFn P
  · refine integral_mono_ae hlhs_int hrhs_int ?_
    filter_upwards [hf_nn, hγ_nn, hf_int, hfg_int, hf_le] with ω h1 h2 h3 h4 h5
    exact prob_topoPhaseTwo_fixedSet_le ν f hξ γd2d (U ω) p r h1 h2 h3 h4 h5
  · rw [integral_undef hlhs_int]
    exact integral_nonneg fun ω ↦ (hrhs_mem ω).1

/-- Continuous topological average two-phase success probability
$\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}) = \int_{\mathcal{A}} f(\mathbf{p})
\big(\mathrm{P}_1(\mathbf{p}, r, \mathbf{\Gamma}) +
(1 - \mathrm{P}_1(\mathbf{p}, r, \mathbf{\Gamma}))
\mathrm{P}_2(\mathbf{p}, r, \mathbf{\Gamma})\big)\,\mathrm{d}\nu(\mathbf{p})$. -/
noncomputable def topoAvgSuccessProb (A : Set (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    (f p1 p2 : (ℝ × ℝ) → ℝ) : ℝ :=
  ∫ p in A, f p * (p1 p + (1 - p1 p) * p2 p) ∂ν

/-- Definitional unfolding of `topoAvgSuccessProb`. -/
theorem topoAvgSuccessProb_def (A : Set (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    (f p1 p2 : (ℝ × ℝ) → ℝ) :
    topoAvgSuccessProb A ν f p1 p2 = ∫ p in A, f p * (p1 p + (1 - p1 p) * p2 p) ∂ν := by rfl

/-- `topoAvgSuccessProb A ν f p1 p2` lies in `[0, 1]` whenever `f` is a nonnegative integrable
sub-probability density on `A` and `p1`, `p2` are a.e.-measurable and a.e. in `[0, 1]`. -/
theorem topoAvgSuccessProb_mem_Icc (A : Set (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    (f p1 p2 : (ℝ × ℝ) → ℝ)
    (hf_nn : ∀ᵐ p ∂(ν.restrict A), 0 ≤ f p)
    (hf_int : IntegrableOn f A ν)
    (hf_le : ∫ p in A, f p ∂ν ≤ 1)
    (hp1_m : AEStronglyMeasurable p1 (ν.restrict A))
    (hp2_m : AEStronglyMeasurable p2 (ν.restrict A))
    (hp1_mem : ∀ᵐ p ∂(ν.restrict A), p1 p ∈ Icc 0 1)
    (hp2_mem : ∀ᵐ p ∂(ν.restrict A), p2 p ∈ Icc 0 1) :
    topoAvgSuccessProb A ν f p1 p2 ∈ Icc 0 1 := by
  let μ := ν.restrict A
  let g : (ℝ × ℝ) → ℝ := fun p ↦ f p * (p1 p + (1 - p1 p) * p2 p)
  have hg_aem : AEStronglyMeasurable g μ :=
    hf_int.aestronglyMeasurable.mul
      (hp1_m.add ((aestronglyMeasurable_const.sub hp1_m).mul hp2_m))
  have hg_bounds : ∀ᵐ p ∂μ, 0 ≤ g p ∧ g p ≤ f p := by
    filter_upwards [hf_nn, hp1_mem, hp2_mem] with p hfp hp1 hp2
    have hcomb_nn : 0 ≤ p1 p + (1 - p1 p) * p2 p :=
      add_nonneg hp1.1 (mul_nonneg (sub_nonneg.mpr hp1.2) hp2.1)
    have hcomb_le : p1 p + (1 - p1 p) * p2 p ≤ 1 := by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
    exact ⟨mul_nonneg hfp hcomb_nn, mul_le_of_le_one_right hfp hcomb_le⟩
  have hg_int : Integrable g μ :=
    hf_int.mono' hg_aem (hg_bounds.mono fun _ ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1)
  rw [topoAvgSuccessProb_def]
  exact ⟨integral_nonneg_of_ae (hg_bounds.mono fun _ h ↦ h.1),
    (integral_mono_ae hg_int hf_int (hg_bounds.mono fun _ h ↦ h.2)).trans hf_le⟩

end ContinuousPhaseTwo

/-! ### 3. `D2D-TMAM` Monte Carlo Batch Algorithm -/

section D2DTMAM

/-- One Monte Carlo sample batch for the `D2D-TMAM` algorithm, consisting of BS transmit SNR
`ξ₀`, sampled direct channels `h`, sampled D2D second-phase rate functional `r2`, target outage
`ε`, and inner `D2D-MAM` iteration count `n`. -/
@[ext] structure TmamBatch (M T : ℕ) where
  /-- Base-station transmit SNR. -/
  ξ₀ : ℝ
  /-- Sampled direct BS-to-test-point channel vectors. -/
  h : Fin T → EuclideanSpace ℂ (Fin M)
  /-- Sampled second-phase D2D rate functional. -/
  r2 : Finset (Fin T) → Fin T → ℝ
  /-- Target outage probability. -/
  ε : ℝ
  /-- Number of inner alternating optimization iterations. -/
  n : ℕ

/-- Construct a `TmamBatch` directly from `T` spatial test points `pos` using `topoDirectChannel`
and `topoD2DChannel` with coherent second-phase combining. -/
noncomputable def topoTmamBatch {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) : TmamBatch M T where
  ξ₀ := ξ₀
  h k := topoDirectChannel (η1 k) (γ1 (pos k)) (pos k).1
  r2 := phaseTwoRate (fun _ ↦ ξ_ue) (fun j k ↦ topoD2DChannel (η2 j k) (γ2 (pos j) (pos k)))
  ε := ε
  n := n

@[simp] theorem topoTmamBatch_ξ₀ {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) :
    (topoTmamBatch (M := M) ξ₀ ξ_ue pos γ1 γ2 η1 η2 ε n).ξ₀ = ξ₀ := by rfl

@[simp] theorem topoTmamBatch_h {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) :
    (topoTmamBatch (M := M) ξ₀ ξ_ue pos γ1 γ2 η1 η2 ε n).h =
      fun k ↦ topoDirectChannel (η1 k) (γ1 (pos k)) (pos k).1 := by rfl

@[simp] theorem topoTmamBatch_r2 {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) :
    (topoTmamBatch (M := M) ξ₀ ξ_ue pos γ1 γ2 η1 η2 ε n).r2 =
      phaseTwoRate (fun _ ↦ ξ_ue) (fun j k ↦ topoD2DChannel (η2 j k) (γ2 (pos j) (pos k))) := by
  rfl

@[simp] theorem topoTmamBatch_ε {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) :
    (topoTmamBatch (M := M) ξ₀ ξ_ue pos γ1 γ2 η1 η2 ε n).ε = ε := by rfl

@[simp] theorem topoTmamBatch_n {M T : ℕ} (ξ₀ ξ_ue : ℝ) (pos : Fin T → ℝ × ℝ)
    (γ1 : (ℝ × ℝ) → ℝ) (γ2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (η1 : Fin T → ℂ)
    (η2 : Fin T → Fin T → ℂ) (ε : ℝ) (n : ℕ) :
    (topoTmamBatch (M := M) ξ₀ ξ_ue pos γ1 γ2 η1 η2 ε n).n = n := by rfl

/-- Batch-averaged `D2D-TMAM` transmit covariance
$\mathbf{\Gamma} = \frac{1}{L} \sum_{\ell = 1}^L \mathbf{\Gamma}^{(\ell)}$, where each batch
covariance $\mathbf{\Gamma}^{(\ell)}$ is produced by `d2dMamCov`. -/
noncomputable def d2dTmamCov {M T L : ℕ} (batches : Fin L → TmamBatch M T) :
    Matrix.HermFrobenius (Fin M) :=
  (1 / (L : ℝ)) • ∑ l : Fin L,
    d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε (batches l).n

/-- Definitional unfolding of `d2dTmamCov`. -/
theorem d2dTmamCov_def {M T L : ℕ} (batches : Fin L → TmamBatch M T) :
    d2dTmamCov batches = (1 / (L : ℝ)) • ∑ l : Fin L,
      d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε (batches l).n := by rfl

/-- Batch-averaged `D2D-TMAM` multicast rate
$r = \frac{1}{L} \sum_{\ell = 1}^L r^{(\ell)}$, where each batch rate $r^{(\ell)}$ is
produced by `d2dMamRate`. -/
noncomputable def d2dTmamRate {M T L : ℕ} (batches : Fin L → TmamBatch M T) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L,
    d2dMamRate (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε (batches l).n

/-- Definitional unfolding of `d2dTmamRate`. -/
theorem d2dTmamRate_def {M T L : ℕ} (batches : Fin L → TmamBatch M T) :
    d2dTmamRate batches = (1 / (L : ℝ)) * ∑ l : Fin L,
      d2dMamRate (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε (batches l).n := by rfl

/-- The batch-averaged `D2D-TMAM` transmit covariance `d2dTmamCov batches` is always a feasible
transmit covariance matrix (`PosSemidef` with trace at most `1`). -/
theorem isTransmitCov_d2dTmamCov {M T L : ℕ} (batches : Fin L → TmamBatch M T) :
    IsTransmitCov (d2dTmamCov batches) := by
  by_cases hL : L = 0
  · subst hL
    simpa [d2dTmamCov_def] using (isTransmitCov_zero (M := M))
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hmem : ∀ l : Fin L, d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2
        (batches l).ε (batches l).n ∈ transmitCovSet M := fun l ↦
      (mem_transmitCovSet_iff _).mpr
        (isTransmitCov_d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2
          (batches l).ε (batches l).n)
    have hconv := (convex_transmitCovSet M).sum_mem (w := fun _ : Fin L ↦ (1 / (L : ℝ)))
      (fun _ _ ↦ by positivity)
      (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
        exact mul_inv_cancel₀ hL_pos.ne')
      (fun l _ ↦ hmem l)
    rw [mem_transmitCovSet_iff] at hconv
    simpa [d2dTmamCov_def, Finset.smul_sum] using hconv

/-- Nonnegativity of `d2dTmamRate batches` when `0 < T` and every batch has nonnegative SNR,
empty-relay rate `0`, and `0 ≤ ε < 1`. -/
theorem d2dTmamRate_nonneg {M T L : ℕ} (hT : 0 < T) (batches : Fin L → TmamBatch M T)
    (hξ₀ : ∀ l, 0 ≤ (batches l).ξ₀)
    (hr2_empty : ∀ l k, (batches l).r2 ∅ k = 0)
    (hε₀ : ∀ l, 0 ≤ (batches l).ε) (hε₁ : ∀ l, (batches l).ε < 1) :
    0 ≤ d2dTmamRate batches := by
  rw [d2dTmamRate_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ ?_)
  cases hn : (batches l).n with
  | zero => rw [d2dMamRate_zero]
  | succ m =>
      rw [d2dMamRate_succ hT (hξ₀ l) (batches l).h (hr2_empty l) (hε₀ l) (hε₁ l) m]
      exact (perfAvgSuccessProbWith_perfMaxRate_ge hT (hξ₀ l) (batches l).h (hr2_empty l)
        (hε₀ l) (hε₁ l)
        ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov _ _ _ _ _)).1).1

/-- Upper bound on `d2dTmamRate batches` by the batch average of the maximum per-test-point
first-phase rate across each batch. -/
theorem d2dTmamRate_le_avg_sup_phaseOneRate {M T L : ℕ} (hT : 0 < T)
    (batches : Fin L → TmamBatch M T) (hξ₀ : ∀ l, 0 ≤ (batches l).ξ₀)
    (hr2_empty : ∀ l k, (batches l).r2 ∅ k = 0)
    (hε₀ : ∀ l, 0 ≤ (batches l).ε) (hε₁ : ∀ l, (batches l).ε < 1) :
    d2dTmamRate batches ≤ (1 / (L : ℝ)) * ∑ l : Fin L,
      (Finset.univ : Finset (Fin T)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
        (fun k ↦ phaseOneRate (batches l).ξ₀ ((batches l).h k)
          (d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε (batches l).n)) := by
  rw [d2dTmamRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  cases hn : (batches l).n with
  | zero =>
      rw [d2dMamRate_zero]
      have hpsd0 : (d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2
          (batches l).ε 0).toMatrix.PosSemidef :=
        ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov _ _ _ _ 0)).1
      exact (phaseOneRate_nonneg (hξ₀ l) ((batches l).h ⟨0, hT⟩) hpsd0).trans
        (Finset.le_sup' (fun k ↦ phaseOneRate (batches l).ξ₀ ((batches l).h k)
          (d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2 (batches l).ε 0))
          (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
  | succ m =>
      rw [d2dMamRate_succ hT (hξ₀ l) (batches l).h (hr2_empty l) (hε₀ l) (hε₁ l) m]
      have hpsd' : (d2dMamCov (batches l).ξ₀ (batches l).h (batches l).r2
          (batches l).ε (m + 1)).toMatrix.PosSemidef :=
        ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov _ _ _ _ (m + 1))).1
      exact perfMaxRate_le_sup_phaseOneRate hT (hξ₀ l) (batches l).h (hr2_empty l)
        (hε₀ l) (hε₁ l) hpsd'

/-- Under `MonotonePhaseTwo` and at least one iteration per batch (`1 ≤ (batches l).n`), the
batch-averaged `D2D-TMAM` rate is at least the batch average of single-phase multicast
capacities. -/
theorem avg_multicastCapacity_le_d2dTmamRate {M T L : ℕ} (hT : 0 < T)
    (batches : Fin L → TmamBatch M T) (hξ₀ : ∀ l, 0 ≤ (batches l).ξ₀)
    (hr2_empty : ∀ l k, (batches l).r2 ∅ k = 0)
    (hr2_mono : ∀ l, MonotonePhaseTwo (batches l).r2)
    (hε₀ : ∀ l, 0 ≤ (batches l).ε) (hε₁ : ∀ l, (batches l).ε < 1)
    (hn : ∀ l, 1 ≤ (batches l).n) :
    (1 / (L : ℝ)) * ∑ l : Fin L, multicastCapacity (batches l).ξ₀ (batches l).h hT ≤
      d2dTmamRate batches := by
  rw [d2dTmamRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  exact (multicastCapacity_le_d2dMamRate_one hT (hξ₀ l) (batches l).h (hr2_empty l) (hε₀ l)
    (hε₁ l)).trans (d2dMamRate_mono hT (hξ₀ l) (batches l).h (hr2_empty l) (hr2_mono l)
      (hε₀ l) (hε₁ l) (hn l))

end D2DTMAM

/-! ### 4. Two-Sector Line-of-Sight Topological Witness -/

section ToyTwoSectorsWitness

/-- Two-sector line-of-sight network region of outer radius $20$, consisting of symmetric angular
sectors centered at $35^\circ = \frac{7\pi}{36}$ and $125^\circ = \frac{25\pi}{36}$ of angular
width $\frac{1}{4}$ radian each, with complementary angles occupied by obstacles. -/
def toyTwoSectorsSet : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.2 ≤ 20 ∧
    (p.1 ∈ Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) ∨
     p.1 ∈ Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8))}

/-- Definitional unfolding of `toyTwoSectorsSet`. -/
theorem toyTwoSectorsSet_def :
    toyTwoSectorsSet = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ 20 ∧
      (p.1 ∈ Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) ∨
       p.1 ∈ Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8))} := by rfl

private lemma toyTwoSectorsSet_eq_prod :
    toyTwoSectorsSet =
      (Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) ∪
        Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8)) ×ˢ Ioc 0 20 := by
  ext p
  simp only [toyTwoSectorsSet_def, mem_ofPred_eq, mem_prod, mem_union, mem_Ioc]
  tauto

/-- Measurability of `toyTwoSectorsSet`. -/
theorem measurableSet_toyTwoSectorsSet : MeasurableSet toyTwoSectorsSet := by
  rw [toyTwoSectorsSet_eq_prod]
  exact (measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Ioc

/-- Polar area measure $\mathrm{d}\nu(\theta, \rho) = \rho\,\mathrm{d}\theta\,\mathrm{d}\rho$
for $\rho \ge 0$ on `(θ, ρ) : ℝ × ℝ`. -/
noncomputable def polarAreaMeasure : Measure (ℝ × ℝ) :=
  Measure.prod volume (volume.withDensity fun r ↦ ENNReal.ofReal (max r 0))

/-- Definitional unfolding of `polarAreaMeasure`. -/
theorem polarAreaMeasure_def :
    polarAreaMeasure =
      Measure.prod volume (volume.withDensity fun r ↦ ENNReal.ofReal (max r 0)) := by rfl

/-- `polarAreaMeasure` is sigma-finite. -/
instance sigmaFinite_polarAreaMeasure : SigmaFinite polarAreaMeasure := by
  rw [polarAreaMeasure_def]
  infer_instance

/-- Exact area `polarAreaMeasure.real toyTwoSectorsSet = 100`. -/
theorem polarAreaMeasure_real_toyTwoSectorsSet :
    polarAreaMeasure.real toyTwoSectorsSet = 100 := by
  have hdisj : Disjoint (Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8))
      (Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8)) := by
    rw [Set.disjoint_left]
    rintro θ ⟨_, h1⟩ ⟨h2, _⟩
    linarith [Real.pi_gt_three]
  have htheta : volume (Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) ∪
      Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8)) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    have hw1 : (7 * Real.pi / 36 + 1 / 8) - (7 * Real.pi / 36 - 1 / 8) = (1 / 4 : ℝ) := by ring
    have hw2 : (25 * Real.pi / 36 + 1 / 8) - (25 * Real.pi / 36 - 1 / 8) = (1 / 4 : ℝ) := by ring
    rw [hw1, hw2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hrad : (volume.withDensity fun r ↦ ENNReal.ofReal (max r 0)) (Ioc (0 : ℝ) 20) =
      ENNReal.ofReal 200 := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hcongr : ∫⁻ r in Ioc (0 : ℝ) 20, ENNReal.ofReal (max r 0) ∂volume =
        ∫⁻ r in Ioc (0 : ℝ) 20, ENNReal.ofReal r ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [max_eq_left hr.1.le]
    have hint_id : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 20) volume :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn_id : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 20)] fun r : ℝ ↦ r := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hr.1.le
    have hval : ∫ r in Ioc (0 : ℝ) 20, r ∂volume = 200 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 20), integral_id]
      norm_num
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_id hnn_id, hval]
  rw [measureReal_def, toyTwoSectorsSet_eq_prod, polarAreaMeasure_def, Measure.prod_prod,
    htheta, hrad, ← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * 200 = 100 by norm_num,
    ENNReal.toReal_ofReal (by norm_num)]

/-- The uniform density `1 / 100` integrates to `1` over `toyTwoSectorsSet` under
`polarAreaMeasure`. -/
theorem setIntegral_toyTwoSectorsSet_density :
    ∫ _p in toyTwoSectorsSet, (1 / 100 : ℝ) ∂polarAreaMeasure = 1 := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, polarAreaMeasure_real_toyTwoSectorsSet]
  norm_num

private lemma batch_gap_of_polar_triple {φ ψ : ℝ}
    (pos : Fin 3 → ℝ × ℝ) (h0 : pos 0 = (φ, 1)) (h1 : pos 1 = (φ, 20)) (h2 : pos 2 = (ψ, 20))
    (η1 : Fin 3 → ℂ) (hη1 : ∀ k, η1 k = 1)
    (η2 : Fin 3 → Fin 3 → ℂ) (hη2 : ∀ j k, η2 j k = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let batch := topoTmamBatch (M := 2) 1 1000 pos (fun p ↦ losPathloss 2 p.2)
      (fun p q ↦ losPathloss 2 (planarDist p q)) η1 η2 0 n
    multicastCapacity batch.ξ₀ batch.h (by decide) <
      d2dMamRate batch.ξ₀ batch.h batch.r2 batch.ε batch.n := by
  intro batch
  have hK : 0 < 3 := by decide
  have hξ₀' : batch.ξ₀ = 1 := rfl
  have hε' : batch.ε = 0 := rfl
  have hξ₀ : 0 ≤ batch.ξ₀ := by rw [hξ₀']; exact zero_le_one
  have hε₀ : 0 ≤ batch.ε := by rw [hε']
  have hε₁ : batch.ε < 1 := by rw [hε']; exact zero_lt_one
  have hr2_empty : ∀ k : Fin 3, batch.r2 ∅ k = 0 := fun k ↦ phaseTwoRate_empty _ _ k
  have hr2_mono : MonotonePhaseTwo batch.r2 := by
    refine monotonePhaseTwo_phaseTwoRate_of_nonneg_re _ fun j k ↦ ?_
    simp [topoD2DChannel_def, d2dChannel_def, hη2 j k, Real.sqrt_nonneg]
  have hh0 : batch.h 0 = ulaArrayVector 2 φ := by
    dsimp only [batch]
    rw [topoTmamBatch_h]
    dsimp only
    rw [h0, hη1 0, topoDirectChannel_def, directChannel_def, losPathloss_def,
      ite_eq_right (by norm_num), Real.one_rpow, Real.sqrt_one, Complex.ofReal_one, one_mul,
      one_smul]
  have hh1 : batch.h 1 = ((1 / 20 : ℝ) : ℂ) • ulaArrayVector 2 φ := by
    have hlos : losPathloss 2 (20 : ℝ) = 1 / 400 := by
      rw [losPathloss_def, ite_eq_right (by norm_num), Real.rpow_neg (by norm_num),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hsq : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [batch]
    rw [topoTmamBatch_h]
    dsimp only
    rw [h1, hη1 1, topoDirectChannel_def, directChannel_def, hlos, hsq, one_mul]
  have hh2 : batch.h 2 = ((1 / 20 : ℝ) : ℂ) • ulaArrayVector 2 ψ := by
    have hlos : losPathloss 2 (20 : ℝ) = 1 / 400 := by
      rw [losPathloss_def, ite_eq_right (by norm_num), Real.rpow_neg (by norm_num),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hsq : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [batch]
    rw [topoTmamBatch_h]
    dsimp only
    rw [h2, hη1 2, topoDirectChannel_def, directChannel_def, hlos, hsq, one_mul]
  have hnorm1 : ‖batch.h 1‖ ^ 2 = 1 / 200 := by
    rw [hh1, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20), norm_sq_ulaArrayVector]
    norm_num
  have hnorm2 : ‖batch.h 2‖ ^ 2 = 1 / 200 := by
    rw [hh2, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20), norm_sq_ulaArrayVector]
    norm_num
  have hq0_rel (Γ : Matrix.HermFrobenius (Fin 2)) :
      quadForm Γ (batch.h 0) = 400 * quadForm Γ (batch.h 1) := by
    have h1_eq : batch.h 1 = directChannel 1 (1 / 400) φ := by
      have hsq : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
        rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hh1, directChannel_def, one_mul, hsq]
    have h0_eq : batch.h 0 = directChannel 1 1 φ := by
      rw [hh0, directChannel_def, one_mul, Real.sqrt_one, Complex.ofReal_one, one_smul]
    rw [h0_eq, h1_eq, quadForm_directChannel Γ 1 zero_le_one φ,
      quadForm_directChannel Γ 1 (by norm_num : (0 : ℝ) ≤ 1 / 400) φ]
    ring
  have hcap_lt : multicastCapacity batch.ξ₀ batch.h hK < 1 := by
    have hle_b : multicastCapacity batch.ξ₀ batch.h hK ≤ Real.logb 2 (1 + 1 / 200) := by
      rw [multicastCapacity_def]
      refine csSup_le ⟨singlePhaseRate batch.ξ₀ batch.h hK 0,
        0, (mem_transmitCovSet_iff _).mpr isTransmitCov_zero, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have hΓcov : IsTransmitCov Γ := (mem_transmitCovSet_iff Γ).mp hΓ
      have hΓpsd : Γ.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓcov).1
      have hstep : singlePhaseRate batch.ξ₀ batch.h hK Γ ≤ phaseOneRate batch.ξ₀ (batch.h 1) Γ := by
        rw [singlePhaseRate_def]
        exact Finset.inf'_le (fun k ↦ phaseOneRate batch.ξ₀ (batch.h k) Γ) (Finset.mem_univ 1)
      refine hstep.trans ?_
      rw [phaseOneRate_def]
      have hq_le : quadForm Γ (batch.h 1) ≤ 1 / 200 :=
        (quadForm_le_norm_sq_of_isTransmitCov hΓcov (batch.h 1)).trans_eq hnorm1
      have hpos1 : 0 < 1 + batch.ξ₀ * quadForm Γ (batch.h 1) :=
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (mul_nonneg hξ₀ (quadForm_nonneg hΓpsd _)))
      exact (Real.logb_le_logb (by norm_num) hpos1 (by norm_num)).mpr
        (by rw [hξ₀', one_mul]; linarith)
    refine hle_b.trans_lt ?_
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hrate_ge : 1 ≤ d2dMamRate batch.ξ₀ batch.h batch.r2 batch.ε 1 := by
    let I₂ : Matrix.HermFrobenius (Fin 2) :=
      Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let Γ_iso : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • I₂
    have hΓ_iso_cov : IsTransmitCov Γ_iso := by
      rw [isTransmitCov_iff]
      refine ⟨?_, ?_⟩
      · dsimp [Γ_iso, I₂]
        rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        exact Matrix.PosSemidef.one.smul (by norm_num)
      · dsimp [Γ_iso, I₂]
        rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
          Matrix.trace_one, Fintype.card_fin]
        norm_num
    have hq_iso (θ : ℝ) : quadForm Γ_iso (ulaArrayVector 2 θ) = 1 := by
      rw [quadForm_smul_left, quadForm_eq_re_dotProduct,
        Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
      have hdot : (star (ulaArrayVector 2 θ).ofLp ⬝ᵥ (ulaArrayVector 2 θ).ofLp).re =
          ‖ulaArrayVector 2 θ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hdot, norm_sq_ulaArrayVector]
      norm_num
    have hmin_iso : (1 / 400 : ℝ) ≤
        subsetMinQuadForm batch.h Finset.univ Finset.univ_nonempty Γ_iso := by
      rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
      intro k _
      fin_cases k
      · change 1 / 400 ≤ quadForm Γ_iso (batch.h 0)
        rw [hh0, hq_iso φ]
        norm_num
      · change 1 / 400 ≤ quadForm Γ_iso (batch.h 1)
        have h1_eq : batch.h 1 = directChannel 1 (1 / 400) φ := by
          have hsq : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
            rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hh1, directChannel_def, one_mul, hsq]
        rw [h1_eq, quadForm_directChannel Γ_iso 1 (by norm_num) φ, hq_iso φ]
        norm_num
      · change 1 / 400 ≤ quadForm Γ_iso (batch.h 2)
        have h2_eq : batch.h 2 = directChannel 1 (1 / 400) ψ := by
          have hsq : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
            rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hh2, directChannel_def, one_mul, hsq]
        rw [h2_eq, quadForm_directChannel Γ_iso 1 (by norm_num) ψ, hq_iso ψ]
        norm_num
    let Γ₁ := d2dMamCov batch.ξ₀ batch.h batch.r2 batch.ε 1
    have hΓ₁_cov : IsTransmitCov Γ₁ := isTransmitCov_d2dMamCov _ _ _ _ 1
    have hΓ₁_psd : Γ₁.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓ₁_cov).1
    have hmax1 : (1 / 400 : ℝ) ≤ quadForm Γ₁ (batch.h 1) := by
      have hm := mamCov_isMaxOn batch.h
        (d2dMamState batch.ξ₀ batch.h batch.r2 batch.ε 0)
        (d2dMamState_nonempty hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0)
        ((mem_transmitCovSet_iff Γ_iso).mpr hΓ_iso_cov)
      have hΓ₁_eq : Γ₁ = mamCov batch.h (d2dMamState batch.ξ₀ batch.h batch.r2 batch.ε 0)
          (d2dMamState_nonempty hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0) :=
        d2dMamCov_succ hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0
      rw [← hΓ₁_eq] at hm
      have hmin_eq :
          subsetMinQuadForm batch.h (d2dMamState batch.ξ₀ batch.h batch.r2 batch.ε 0)
              (d2dMamState_nonempty hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0) Γ_iso =
            subsetMinQuadForm batch.h Finset.univ Finset.univ_nonempty Γ_iso := by
        rw [subsetMinQuadForm_def, subsetMinQuadForm_def]
        congr 1
        exact d2dMamState_zero batch.ξ₀ batch.h batch.r2 batch.ε
      have hmin_ge : (1 / 400 : ℝ) ≤
          subsetMinQuadForm batch.h (d2dMamState batch.ξ₀ batch.h batch.r2 batch.ε 0)
            (d2dMamState_nonempty hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0) Γ₁ :=
        (hmin_iso.trans_eq hmin_eq.symm).trans hm
      have hj1 : (1 : Fin 3) ∈ d2dMamState batch.ξ₀ batch.h batch.r2 batch.ε 0 := by
        rw [d2dMamState_zero]; exact Finset.mem_univ 1
      exact hmin_ge.trans (by rw [subsetMinQuadForm_def]; exact Finset.inf'_le _ hj1)
    have hp1_0 : 1 ≤ phaseOneRate batch.ξ₀ (batch.h 0) Γ₁ := by
      rw [phaseOneRate_def, hq0_rel Γ₁]
      have harg : (2 : ℝ) ≤ 1 + batch.ξ₀ * (400 * quadForm Γ₁ (batch.h 1)) := by
        rw [hξ₀', one_mul]; linarith
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
      linarith
    have hp1_lt (k : Fin 3) (hk : k ≠ 0) : phaseOneRate batch.ξ₀ (batch.h k) Γ₁ < 1 := by
      rw [phaseOneRate_def]
      have hnorm_k : ‖batch.h k‖ ^ 2 = 1 / 200 := by
        fin_cases k
        · exact (hk rfl).elim
        · exact hnorm1
        · exact hnorm2
      have hq_le : quadForm Γ₁ (batch.h k) ≤ 1 / 200 :=
        (quadForm_le_norm_sq_of_isTransmitCov hΓ₁_cov (batch.h k)).trans_eq hnorm_k
      have hlt : 1 + batch.ξ₀ * quadForm Γ₁ (batch.h k) < 2 := by
        rw [hξ₀', one_mul]; linarith
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)]
      · linarith
      · exact lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (mul_nonneg hξ₀ (quadForm_nonneg hΓ₁_psd _)))
    have hdec1 : decodedSet batch.ξ₀ batch.h 1 Γ₁ = {0} := by
      ext k
      rw [mem_decodedSet_iff, Finset.mem_singleton]
      fin_cases k
      · exact iff_of_true hp1_0 rfl
      · exact iff_of_false (not_le.mpr (hp1_lt 1 (by decide))) (by decide)
      · exact iff_of_false (not_le.mpr (hp1_lt 2 (by decide))) (by decide)
    have hr2_ge (k : Fin 3) (hk : k ≠ 0) : 1 ≤ batch.r2 {0} k := by
      have hk_rad : (pos k).2 = 20 := by
        fin_cases k
        · exact (hk rfl).elim
        · exact congrArg Prod.snd h1
        · exact congrArg Prod.snd h2
      have h0_rad : (pos 0).2 = 1 := congrArg Prod.snd h0
      have hd_ge : (19 : ℝ) ≤ planarDist (pos 0) (pos k) := by
        have hsub := abs_sub_le_planarDist
          (by rw [h0_rad]; norm_num : 0 ≤ (pos 0).2) (by rw [hk_rad]; norm_num : 0 ≤ (pos k).2)
        rw [h0_rad, hk_rad] at hsub
        calc (19 : ℝ) = |(1 : ℝ) - 20| := by norm_num
          _ ≤ planarDist (pos 0) (pos k) := hsub
      have hd_le : planarDist (pos 0) (pos k) ≤ 21 := by
        have hadd := planarDist_le_add
          (by rw [h0_rad]; norm_num : 0 ≤ (pos 0).2) (by rw [hk_rad]; norm_num : 0 ≤ (pos k).2)
        rw [h0_rad, hk_rad] at hadd
        calc planarDist (pos 0) (pos k) ≤ (1 : ℝ) + 20 := hadd
          _ = 21 := by norm_num
      have hd_pos : 0 < planarDist (pos 0) (pos k) := lt_of_lt_of_le (by norm_num) hd_ge
      have hlos_ge : (1 / 441 : ℝ) ≤ losPathloss 2 (planarDist (pos 0) (pos k)) := by
        rw [losPathloss_def, ite_eq_right (not_le.mpr hd_pos), Real.rpow_neg hd_pos.le,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          show (1 / 441 : ℝ) = ((21 : ℝ) ^ 2)⁻¹ by norm_num]
        exact inv_anti₀ (sq_pos_of_pos hd_pos) (sq_le_sq' (by linarith) hd_le)
      have hlos_nn : 0 ≤ losPathloss 2 (planarDist (pos 0) (pos k)) :=
        le_trans (by norm_num) hlos_ge
      have herase : ({0} : Finset (Fin 3)).erase k = {0} :=
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hk)
      have hterm0 : (Real.sqrt (1000 : ℝ) : ℂ) *
          topoD2DChannel (η2 0 k) (losPathloss 2 (planarDist (pos 0) (pos k))) =
          ((Real.sqrt (1000 * losPathloss 2 (planarDist (pos 0) (pos k))) : ℝ) : ℂ) := by
        rw [topoD2DChannel_def, d2dChannel_def, hη2 0 k, one_mul, ← Complex.ofReal_mul,
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      have hnorm_sq : ‖∑ j ∈ ({0} : Finset (Fin 3)).erase k, (Real.sqrt (1000 : ℝ) : ℂ) *
          topoD2DChannel (η2 j k) (losPathloss 2 (planarDist (pos j) (pos k)))‖ ^ 2 =
          1000 * losPathloss 2 (planarDist (pos 0) (pos k)) := by
        rw [herase, Finset.sum_singleton, hterm0, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg (by norm_num) hlos_nn)]
      dsimp only [batch]
      rw [topoTmamBatch_r2, phaseTwoRate_def, hnorm_sq,
        Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
      linarith
    have hfeas1 : 1 - batch.ε ≤ perfAvgSuccessProbWith batch.ξ₀ batch.h batch.r2 1 Γ₁ := by
      rw [hε', sub_zero, perfAvgSuccessProbWith_eq_card_decoded hK, hdec1]
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
          (1 : ℝ) ≤ phaseOneRate batch.ξ₀ (batch.h k) Γ₁ ∨ 1 ≤ batch.r2 {0} k) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases k
        · exact Or.inl hp1_0
        · exact Or.inr (hr2_ge 1 (by decide))
        · exact Or.inr (hr2_ge 2 (by decide))
      rw [hfilt]
      norm_num
    rw [d2dMamRate_succ hK hξ₀ batch.h hr2_empty hε₀ hε₁ 0]
    exact le_perfMaxRate hK hξ₀ batch.h hr2_empty hε₁ hΓ₁_psd zero_le_one hfeas1
  exact hcap_lt.trans_le (hrate_ge.trans (d2dMamRate_mono hK hξ₀ batch.h hr2_empty hr2_mono
    hε₀ hε₁ hn))

private lemma measurable_losPathloss_two : Measurable (losPathloss 2) := by
  have heq : losPathloss 2 = fun d : ℝ ↦ if d ≤ 0 then 0 else (d ^ 2)⁻¹ := by
    ext d
    rw [losPathloss_def]
    split_ifs with hd
    · rfl
    · have hd_pos : 0 < d := lt_of_not_ge hd
      rw [Real.rpow_neg hd_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (measurable_id.pow_const 2).inv

private lemma continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) =
      WithLp.toLp 2 ∘
        fun p (i : Fin 2) ↦ if i = 0 then p.2 * Real.cos p.1 else p.2 * Real.sin p.1 := by
    ext p i
    fin_cases i <;> rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_snd.mul (Real.continuous_cos.comp continuous_fst)
  · exact continuous_snd.mul (Real.continuous_sin.comp continuous_fst)

private lemma continuous_ulaArrayVector_two : Continuous (ulaArrayVector 2) := by
  have heq : ulaArrayVector 2 = WithLp.toLp 2 ∘
      fun θ (m : Fin 2) ↦ Complex.exp (-Complex.I * Real.pi * (m : ℝ) * Real.cos θ) := by
    funext θ
    exact PiLp.ext fun m ↦ ulaArrayVector_apply 2 θ m
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun m ↦ ?_)
  fun_prop

private lemma measurable_topoSNR1_toy (ξ₀ : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) :
    Measurable fun z : (Unit → ℂ) × (ℝ × ℝ) ↦
      topoSNR1 ξ₀ (losPathloss 2 z.2.2) z.2.1 Γ (z.1 ()) := by
  have hm_qf : Measurable (fun θ : ℝ ↦ quadForm Γ (ulaArrayVector 2 θ)) :=
    ((continuous_quadForm_right Γ).comp continuous_ulaArrayVector_two).measurable
  have heq : (fun z : (Unit → ℂ) × (ℝ × ℝ) ↦
      topoSNR1 ξ₀ (losPathloss 2 z.2.2) z.2.1 Γ (z.1 ())) =
      fun z ↦ ξ₀ * losPathloss 2 z.2.2 * ‖z.1 ()‖ ^ 2 * quadForm Γ (ulaArrayVector 2 z.2.1) := by
    ext z; exact topoSNR1_def ξ₀ (losPathloss 2 z.2.2) z.2.1 Γ (z.1 ())
  rw [heq]
  have h1 : Measurable (fun z : (Unit → ℂ) × (ℝ × ℝ) ↦ losPathloss 2 z.2.2) :=
    measurable_losPathloss_two.comp (measurable_snd.comp measurable_snd)
  have h2 : Measurable (fun z : (Unit → ℂ) × (ℝ × ℝ) ↦ ‖z.1 ()‖ ^ 2) :=
    ((measurable_pi_apply ()).comp measurable_fst).norm.pow_const 2
  have h3 : Measurable (fun z : (Unit → ℂ) × (ℝ × ℝ) ↦ quadForm Γ (ulaArrayVector 2 z.2.1)) :=
    hm_qf.comp (measurable_fst.comp measurable_snd)
  exact ((measurable_const.mul h1).mul h2).mul h3

private def toyRelaysSet (ξ₀ : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) (r : ℝ)
    (η : Unit → ℂ) : Set (ℝ × ℝ) :=
  {q ∈ toyTwoSectorsSet | r ≤ Real.logb 2 (1 + topoSNR1 ξ₀ (losPathloss 2 q.2) q.1 Γ (η ()))}

private lemma measurableSet_toyRelaysSet (ξ₀ : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) (r : ℝ)
    (η : Unit → ℂ) : MeasurableSet (toyRelaysSet ξ₀ Γ r η) := by
  have hm_snr := measurable_topoSNR1_toy ξ₀ Γ
  have hg_snr : Measurable fun q : ℝ × ℝ ↦
      Real.logb 2 (1 + topoSNR1 ξ₀ (losPathloss 2 q.2) q.1 Γ (η ())) := by
    simp only [Real.logb]
    exact (Real.measurable_log.comp (measurable_const.add
      (hm_snr.comp (measurable_const.prodMk measurable_id)))).div_const _
  exact measurableSet_toyTwoSectorsSet.inter (measurableSet_le measurable_const hg_snr)

private lemma measurableSet_toyRelaysProd (ξ₀ : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) (r : ℝ) :
    MeasurableSet {z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) |
      z.2 ∈ toyRelaysSet ξ₀ Γ r z.1.2} := by
  have hm_snr := measurable_topoSNR1_toy ξ₀ Γ
  have hg_snr : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦
      Real.logb 2 (1 + topoSNR1 ξ₀ (losPathloss 2 z.2.2) z.2.1 Γ (z.1.2 ())) := by
    simp only [Real.logb]
    exact (Real.measurable_log.comp (measurable_const.add
      (hm_snr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).div_const _
  exact (measurableSet_toyTwoSectorsSet.preimage measurable_snd).inter
    (measurableSet_le measurable_const hg_snr)

private lemma planarDist_eq_sqrt (p q : ℝ × ℝ) :
    planarDist p q = Real.sqrt ((p.2 * Real.cos p.1 - q.2 * Real.cos q.1) ^ 2 +
      (p.2 * Real.sin p.1 - q.2 * Real.sin q.1) ^ 2) := by
  rw [planarDist_def, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, polarPoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]

private lemma measurable_toyInnerKernel :
    Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦
      (1 / 100 : ℝ) * losPathloss 2 (planarDist z.1.1 z.2) := by
  have heq : (fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦
      (1 / 100 : ℝ) * losPathloss 2 (planarDist z.1.1 z.2)) =
      fun z ↦ (1 / 100 : ℝ) * losPathloss 2 (Real.sqrt
        ((z.1.1.2 * Real.cos z.1.1.1 - z.2.2 * Real.cos z.2.1) ^ 2 +
          (z.1.1.2 * Real.sin z.1.1.1 - z.2.2 * Real.sin z.2.1) ^ 2)) := by
    ext z; rw [planarDist_eq_sqrt]
  rw [heq]
  have hp : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.1.1 :=
    measurable_fst.comp measurable_fst
  have hq : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.2 := measurable_snd
  have hp1 : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.1.1.1 :=
    measurable_fst.comp hp
  have hp2 : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.1.1.2 :=
    measurable_snd.comp hp
  have hq1 : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.2.1 :=
    measurable_fst.comp hq
  have hq2 : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦ z.2.2 :=
    measurable_snd.comp hq
  have hd : Measurable fun z : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) ↦
      Real.sqrt ((z.1.1.2 * Real.cos z.1.1.1 - z.2.2 * Real.cos z.2.1) ^ 2 +
        (z.1.1.2 * Real.sin z.1.1.1 - z.2.2 * Real.sin z.2.1) ^ 2) :=
    ((((hp2.mul (Real.measurable_cos.comp hp1)).sub
        (hq2.mul (Real.measurable_cos.comp hq1))).pow_const 2).add
      (((hp2.mul (Real.measurable_sin.comp hp1)).sub
        (hq2.mul (Real.measurable_sin.comp hq1))).pow_const 2)).sqrt
  exact measurable_const.mul (measurable_losPathloss_two.comp hd)

private lemma measurable_toyInnerIntegral (ξ₀ : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) (r : ℝ) :
    Measurable fun x : (ℝ × ℝ) × (Unit → ℂ) ↦
      ∫ q' in toyRelaysSet ξ₀ Γ r x.2,
        (1 / 100 : ℝ) * losPathloss 2 (planarDist x.1 q') ∂polarAreaMeasure := by
  let S : Set (((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ)) := {z | z.2 ∈ toyRelaysSet ξ₀ Γ r z.1.2}
  let ker : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ) → ℝ := fun z ↦
    (1 / 100 : ℝ) * losPathloss 2 (planarDist z.1.1 z.2)
  have hF_sm : StronglyMeasurable (S.indicator ker) :=
    (measurable_toyInnerKernel.indicator (measurableSet_toyRelaysProd ξ₀ Γ r)).stronglyMeasurable
  have hI_sm : StronglyMeasurable fun x : (ℝ × ℝ) × (Unit → ℂ) ↦
      ∫ q', S.indicator ker (x, q') ∂polarAreaMeasure :=
    hF_sm.integral_prod_right'
  have heq : (fun x : (ℝ × ℝ) × (Unit → ℂ) ↦
      ∫ q' in toyRelaysSet ξ₀ Γ r x.2,
        (1 / 100 : ℝ) * losPathloss 2 (planarDist x.1 q') ∂polarAreaMeasure) =
      fun x ↦ ∫ q', S.indicator ker (x, q') ∂polarAreaMeasure := by
    ext x
    rw [← MeasureTheory.integral_indicator (measurableSet_toyRelaysSet ξ₀ Γ r x.2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q' ↦ ?_)
    dsimp only
    by_cases hq : q' ∈ toyRelaysSet ξ₀ Γ r x.2
    · have hqS : ((x, q') : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ)) ∈ S := hq
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqS]
    · have hqS : ((x, q') : ((ℝ × ℝ) × (Unit → ℂ)) × (ℝ × ℝ)) ∉ S := hq
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hqS]
  rw [heq]
  exact hI_sm.measurable

private lemma stronglyMeasurable_topoPhaseTwoProb_toy
    (ξ₀ ξ_ue : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)) (r : ℝ) :
    StronglyMeasurable fun p : ℝ × ℝ ↦
      topoPhaseTwoProb (stdComplexGaussianMeasure Unit) polarAreaMeasure (fun _ ↦ 1 / 100)
        ξ_ue (fun q q' ↦ losPathloss 2 (planarDist q q'))
        (fun η ↦ {q ∈ toyTwoSectorsSet |
          r ≤ Real.logb 2 (1 + topoSNR1 ξ₀ (losPathloss 2 q.2) q.1 Γ (η ()))})
        p r := by
  let innerFn : (ℝ × ℝ) × (Unit → ℂ) → ℝ := fun x ↦
    ∫ q' in toyRelaysSet ξ₀ Γ r x.2,
      (1 / 100 : ℝ) * losPathloss 2 (planarDist x.1 q') ∂polarAreaMeasure
  have hm_inner : Measurable innerFn := measurable_toyInnerIntegral ξ₀ Γ r
  let G : (ℝ × ℝ) × (Unit → ℂ) → ℝ := fun x ↦
    if r ≤ 0 then 1
    else if ξ_ue * innerFn x ≤ 0 then 0
    else Real.exp (-((2 ^ r - 1) / (ξ_ue * innerFn x)))
  have hG_sm : StronglyMeasurable G := by
    by_cases hr : r ≤ 0
    · have hG_eq : G = fun _ ↦ (1 : ℝ) := by ext x; simp [G, hr]
      rw [hG_eq]
      exact stronglyMeasurable_const
    · have hG_eq : G = fun x ↦
          if ξ_ue * innerFn x ≤ 0 then 0
          else Real.exp (-((2 ^ r - 1) / (ξ_ue * innerFn x))) := by
        ext x; simp [G, hr]
      rw [hG_eq]
      refine (Measurable.ite (measurableSet_le (measurable_const.mul hm_inner) measurable_const)
        measurable_const ?_).stronglyMeasurable
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.div (measurable_const.mul hm_inner)).neg)
  have heq : (fun p : ℝ × ℝ ↦
      topoPhaseTwoProb (stdComplexGaussianMeasure Unit) polarAreaMeasure (fun _ ↦ 1 / 100)
        ξ_ue (fun q q' ↦ losPathloss 2 (planarDist q q'))
        (toyRelaysSet ξ₀ Γ r) p r) =
      fun p ↦ ∫ η, G (p, η) ∂stdComplexGaussianMeasure Unit := by
    ext p
    rw [topoPhaseTwoProb_def]
  change StronglyMeasurable fun p : ℝ × ℝ ↦
    topoPhaseTwoProb (stdComplexGaussianMeasure Unit) polarAreaMeasure (fun _ ↦ 1 / 100)
      ξ_ue (fun q q' ↦ losPathloss 2 (planarDist q q')) (toyRelaysSet ξ₀ Γ r) p r
  rw [heq]
  exact hG_sm.integral_prod_right'

/-- Concrete two-sector line-of-sight topological network witness ($M = 2$ BS antennas, $L = 2$
Monte Carlo batches, $T = 3$ test points per batch inside `toyTwoSectorsSet` centered at
$35^\circ = 7\pi/36$ and $125^\circ = 25\pi/36$ with radius $R_{\max} = 20$ and obstacle-free
LoS channels `losPathloss 2`): `polarAreaMeasure.real toyTwoSectorsSet = 100`, the uniform density
`1 / 100` integrates to `1`, `d2dTmamCov batches` is feasible, `d2dTmamRate batches` strictly
exceeds the batch-averaged single-phase `multicastCapacity`, and the continuous topological
average success probability `topoAvgSuccessProb` lies in `[0, 1]`. -/
theorem exists_toyTwoSectors_witness :
    ∃ (pos : Fin 2 → Fin 3 → ℝ × ℝ) (ξ₀ ξ_ue : ℝ) (η1 : Fin 2 → Fin 3 → ℂ)
      (η2 : Fin 2 → Fin 3 → Fin 3 → ℂ) (ε : ℝ) (n : ℕ),
      0 < ξ₀ ∧ 0 < ξ_ue ∧ 0 ≤ ε ∧ ε < 1 ∧ 1 ≤ n ∧
      (∀ l k, pos l k ∈ toyTwoSectorsSet) ∧
      polarAreaMeasure.real toyTwoSectorsSet = 100 ∧
      (∫ _p in toyTwoSectorsSet, (1 / 100 : ℝ) ∂polarAreaMeasure) = 1 ∧
      let batches : Fin 2 → TmamBatch 2 3 := fun l ↦
        topoTmamBatch ξ₀ ξ_ue (pos l) (fun p ↦ losPathloss 2 p.2)
          (fun p q ↦ losPathloss 2 (planarDist p q)) (η1 l) (η2 l) ε n
      let Γ := d2dTmamCov batches
      let r := d2dTmamRate batches
      let p1 : (ℝ × ℝ) → ℝ := fun p ↦ topoPhaseOneProb ξ₀ (losPathloss 2 p.2) p.1 Γ r
      let p2 : (ℝ × ℝ) → ℝ := fun p ↦
        topoPhaseTwoProb (stdComplexGaussianMeasure Unit) polarAreaMeasure (fun _ ↦ 1 / 100)
          ξ_ue (fun q q' ↦ losPathloss 2 (planarDist q q'))
          (fun η ↦ {q ∈ toyTwoSectorsSet |
            r ≤ Real.logb 2 (1 + topoSNR1 ξ₀ (losPathloss 2 q.2) q.1 Γ (η ()))})
          p r
      IsTransmitCov Γ ∧
      ((1 / (2 : ℝ)) * ∑ l : Fin 2,
          multicastCapacity (batches l).ξ₀ (batches l).h (by decide) < r) ∧
      topoAvgSuccessProb toyTwoSectorsSet polarAreaMeasure (fun _ ↦ 1 / 100) p1 p2 ∈ Icc 0 1 := by
  let θ₁ : ℝ := 7 * Real.pi / 36
  let θ₂ : ℝ := 25 * Real.pi / 36
  let pos : Fin 2 → Fin 3 → ℝ × ℝ := fun l k ↦
    match l, k with
    | 0, 0 => (θ₁, 1)
    | 0, 1 => (θ₁, 20)
    | 0, 2 => (θ₂, 20)
    | 1, 0 => (θ₂, 1)
    | 1, 1 => (θ₂, 20)
    | 1, 2 => (θ₁, 20)
  have hθ₁_mem : θ₁ ∈ Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) :=
    ⟨by dsimp only [θ₁]; linarith, by dsimp only [θ₁]; linarith⟩
  have hθ₂_mem : θ₂ ∈ Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8) :=
    ⟨by dsimp only [θ₂]; linarith, by dsimp only [θ₂]; linarith⟩
  have hpos_mem : ∀ l k, pos l k ∈ toyTwoSectorsSet := by
    intro l k
    fin_cases l <;> fin_cases k <;> dsimp only [pos]
    · exact ⟨by norm_num, by norm_num, Or.inl hθ₁_mem⟩
    · exact ⟨by norm_num, by norm_num, Or.inl hθ₁_mem⟩
    · exact ⟨by norm_num, by norm_num, Or.inr hθ₂_mem⟩
    · exact ⟨by norm_num, by norm_num, Or.inr hθ₂_mem⟩
    · exact ⟨by norm_num, by norm_num, Or.inr hθ₂_mem⟩
    · exact ⟨by norm_num, by norm_num, Or.inl hθ₁_mem⟩
  refine ⟨pos, 1, 1000, fun _ _ ↦ 1, fun _ _ _ ↦ 1, 0, 1,
    zero_lt_one, by norm_num, le_rfl, zero_lt_one, le_rfl, hpos_mem,
    polarAreaMeasure_real_toyTwoSectorsSet, setIntegral_toyTwoSectorsSet_density, ?_⟩
  dsimp only
  let batches : Fin 2 → TmamBatch 2 3 := fun l ↦
    topoTmamBatch 1 1000 (pos l) (fun p ↦ losPathloss 2 p.2)
      (fun p q ↦ losPathloss 2 (planarDist p q)) (fun _ ↦ 1) (fun _ _ ↦ 1) 0 1
  let Γ := d2dTmamCov batches
  let r := d2dTmamRate batches
  let p1 : (ℝ × ℝ) → ℝ := fun p ↦ topoPhaseOneProb 1 (losPathloss 2 p.2) p.1 Γ r
  let p2 : (ℝ × ℝ) → ℝ := fun p ↦
    topoPhaseTwoProb (stdComplexGaussianMeasure Unit) polarAreaMeasure (fun _ ↦ 1 / 100)
      1000 (fun q q' ↦ losPathloss 2 (planarDist q q'))
      (fun η ↦ {q ∈ toyTwoSectorsSet |
        r ≤ Real.logb 2 (1 + topoSNR1 1 (losPathloss 2 q.2) q.1 Γ (η ()))})
      p r
  have hgap0 := batch_gap_of_polar_triple (pos 0) rfl rfl rfl (fun _ ↦ 1) (fun _ ↦ rfl)
    (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (n := 1) le_rfl
  have hgap1 := batch_gap_of_polar_triple (pos 1) rfl rfl rfl (fun _ ↦ 1) (fun _ ↦ rfl)
    (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (n := 1) le_rfl
  have hlt : (1 / (2 : ℝ)) * ∑ l : Fin 2,
      multicastCapacity (batches l).ξ₀ (batches l).h (by decide) < r := by
    rw [show r = d2dTmamRate batches by rfl, d2dTmamRate_def]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_lt_add hgap0 hgap1
  have hp1_m : Measurable p1 := by
    simp only [p1, topoPhaseOneProb_def, statPhaseOneProb_def]
    by_cases hr : r ≤ 0
    · simp only [hr, ↓reduceIte]
      exact measurable_const
    · simp only [hr, ↓reduceIte]
      have hm_qf : Measurable (fun θ : ℝ ↦ quadForm Γ (ulaArrayVector 2 θ)) :=
        ((continuous_quadForm_right Γ).comp continuous_ulaArrayVector_two).measurable
      have hm_scale : Measurable fun q : ℝ × ℝ ↦
          1 * losPathloss 2 q.2 * quadForm Γ (ulaArrayVector 2 q.1) :=
        (measurable_const.mul (measurable_losPathloss_two.comp measurable_snd)).mul
          (hm_qf.comp measurable_fst)
      refine Measurable.ite (measurableSet_le hm_scale measurable_const) measurable_const ?_
      exact Real.continuous_exp.measurable.comp ((measurable_const.div hm_scale).neg)
  have hp2_m : StronglyMeasurable p2 := stronglyMeasurable_topoPhaseTwoProb_toy 1 1000 Γ r
  have hmem_area : polarAreaMeasure toyTwoSectorsSet < ⊤ := by
    have hne : polarAreaMeasure toyTwoSectorsSet ≠ ⊤ := by
      intro htop
      have h0 : polarAreaMeasure.real toyTwoSectorsSet = 0 := by
        rw [measureReal_def, htop, ENNReal.toReal_top]
      linarith [polarAreaMeasure_real_toyTwoSectorsSet]
    exact lt_top_iff_ne_top.mpr hne
  have : Fact (polarAreaMeasure toyTwoSectorsSet < ⊤) := ⟨hmem_area⟩
  refine ⟨isTransmitCov_d2dTmamCov batches, hlt, ?_⟩
  exact topoAvgSuccessProb_mem_Icc toyTwoSectorsSet polarAreaMeasure (fun _ ↦ 1 / 100) p1 p2
    (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    (integrableOn_const hmem_area.ne)
    setIntegral_toyTwoSectorsSet_density.le
    hp1_m.aestronglyMeasurable
    hp2_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ topoPhaseOneProb_mem_Icc _ _ _ _ _)
    (Filter.Eventually.of_forall fun p ↦ topoPhaseTwoProb_mem_Icc _ _ _ _ _ _ _ _)

end ToyTwoSectorsWitness

end Papers.arxiv_2102_01624
