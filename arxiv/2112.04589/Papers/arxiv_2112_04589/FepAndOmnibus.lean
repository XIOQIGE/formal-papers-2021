module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgui Gning, Aladji Babacar Niang, Modou
   Ngom, Gane Samb Lo, "Moments estimators and omnibus chi-square tests for some usual
   probability laws", arXiv:2112.04589 (v1), https://arxiv.org/abs/2112.04589. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2112_04589.Fep

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Two-Parameter Covariance, Standardized Statistics, and Omnibus Chi-Square Derivation

This module formalizes Section 1.3 and the analytical
test-statistic definitions and limits of Section 3(D)–(E) from Gning, Niang, Ngom, and Lo
(`arXiv:2112.04589v1`), on top of `Papers.arxiv_2112_04589.Fep`:

## Main declarations

- **Asymptotic Covariance Matrix (`twoParamCovMatrix`)**: positivity criteria via nonzero
  determinant (`posDef_twoParamCovMatrix_of_det_ne_zero`) and 3-point support for quadratic
  influence pairs (`posDef_twoParamCovMatrix_of_quadratic`).
- **Bivariate CLT Bridge**: `tendstoInDistribution_of_fep_linearization`,
  turning in-probability `fep` linearizations of two estimators into joint convergence to
  $\mathcal{N}_2(0, \Sigma)$.
- **Omnibus $\chi_2^2$ Test (`\label{chisq_02}`, Section 3(E))**: `mahalanobisForm_fin_two_eq`,
  `omnibusChiSqStat` ($Q_n$), `hasLaw_mahalanobisForm_twoParamCovMatrix_of_det_ne_zero`, and
  `tendstoInDistribution_omnibusChiSqStat`.
- **Standardized Marginal Tests (Section 3(D)(2)–(3))**: `stdEstA` ($DA_1$), `stdEstB` ($DB_1$),
  `tendstoInDistribution_stdEstA`, and `tendstoInDistribution_stdEstB`.
- **Non-Vacuity Witness**: `exists_fepVec_and_omnibus_witness` on `Measure.infinitePi` over
  `uniformMeasure 0 1`.

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §1.3 (`\label{chisq_01}`, eq. (1.3), lines 232–245): `twoParamCovMatrix`,
  `posDef_twoParamCovMatrix_of_det_ne_zero`, `tendstoInDistribution_of_fep_linearization`,
  `hasLaw_mahalanobisForm_twoParamCovMatrix_of_det_ne_zero`.
- §1.3 (`\label{chisq_02}`, eq. (1.4), lines 248–257): `mahalanobisForm_fin_two_eq`,
  `omnibusChiSqStat`, `tendstoInDistribution_omnibusChiSqStat`.
- §3(D)(2)–(3) (lines 675–690): `stdEstA`, `stdEstB`, `tendstoInDistribution_stdEstA`,
  `tendstoInDistribution_stdEstB`.
- §3(E) (lines 717–730): `omnibusChiSqStat` (`QExa`, `QEMPDB`, `QNSAMP` with $\chi_2^2$ limit).

## Formalization Notes

- Section 3(B)(c) line 577 prints `DB[j] = \sqrt{n}(bchap - a)` for `bchap - b`, and Section 3(C)(a)
  line 587 prints `SigmaLEMP` as the squared average of `VH` (copy-paste for `VL`).
- Section 3(E) lines 723, 726, and 729 misprint the limiting law of the two-parameter omnibus
  chi-square statistics as $\chi_1^2$ instead of $\chi_2^2$ (line 727 also duplicates the label
  `QEMPDB` for `QNSAMP`); eq. (1.4), Theorems 1–4, and
  `tendstoInDistribution_omnibusChiSqStat` establish the $\chi_2^2$ (`chiSquaredMeasure 2`) limit.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### Section 1.3 & Section 3(D)–(E): Two-Parameter Covariance and Omnibus Chi-Square Law -/

section OmnibusChiSquare

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $2 \times 2$ asymptotic covariance matrix
$\Sigma = \begin{pmatrix} \mathrm{Var}_\nu(H) & \mathrm{Cov}_\nu(H, L) \\
  \mathrm{Cov}_\nu(L, H) & \mathrm{Var}_\nu(L) \end{pmatrix}$
(Section 1.3 `\label{chisq_01}`, line 238). -/
def twoParamCovMatrix (ν : Measure ℝ) (H L : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Var[H; ν], cov[H, L; ν]; cov[L, H; ν], Var[L; ν]]

theorem twoParamCovMatrix_def (ν : Measure ℝ) (H L : ℝ → ℝ) :
    twoParamCovMatrix ν H L = !![Var[H; ν], cov[H, L; ν]; cov[L, H; ν], Var[L; ν]] := by rfl

@[simp, grind =]
theorem twoParamCovMatrix_zero_zero (ν : Measure ℝ) (H L : ℝ → ℝ) :
    twoParamCovMatrix ν H L 0 0 = Var[H; ν] := by rfl

@[simp, grind =]
theorem twoParamCovMatrix_zero_one (ν : Measure ℝ) (H L : ℝ → ℝ) :
    twoParamCovMatrix ν H L 0 1 = cov[H, L; ν] := by rfl

@[simp, grind =]
theorem twoParamCovMatrix_one_zero (ν : Measure ℝ) (H L : ℝ → ℝ) :
    twoParamCovMatrix ν H L 1 0 = cov[L, H; ν] := by rfl

@[simp, grind =]
theorem twoParamCovMatrix_one_one (ν : Measure ℝ) (H L : ℝ → ℝ) :
    twoParamCovMatrix ν H L 1 1 = Var[L; ν] := by rfl

theorem isSymm_twoParamCovMatrix (ν : Measure ℝ) (H L : ℝ → ℝ) :
    (twoParamCovMatrix ν H L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoParamCovMatrix_def, covariance_comm]

theorem det_twoParamCovMatrix (ν : Measure ℝ) (H L : ℝ → ℝ) :
    (twoParamCovMatrix ν H L).det = Var[H; ν] * Var[L; ν] - cov[H, L; ν] ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [twoParamCovMatrix_zero_zero, twoParamCovMatrix_one_one, twoParamCovMatrix_zero_one,
    twoParamCovMatrix_one_zero, covariance_comm L H, sq]

theorem fepCovMatrix_eq_twoParamCovMatrix {P : Measure Ω} {Z₀ : Ω → ℝ} {ν : Measure ℝ}
    (hZ0 : HasLaw Z₀ ν P) {H L : ℝ → ℝ} (hH : Measurable H) (hL : Measurable L) :
    fepCovMatrix P Z₀ ![H, L] = twoParamCovMatrix ν H L := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [fepCov_def,
      ← covariance_map_fun hH.aestronglyMeasurable hH.aestronglyMeasurable hZ0.aemeasurable,
      hZ0.map_eq, covariance_self hH.aemeasurable]
  · simp [fepCov_def,
      ← covariance_map_fun hH.aestronglyMeasurable hL.aestronglyMeasurable hZ0.aemeasurable,
      hZ0.map_eq]
  · simp [fepCov_def,
      ← covariance_map_fun hL.aestronglyMeasurable hH.aestronglyMeasurable hZ0.aemeasurable,
      hZ0.map_eq]
  · simp [fepCov_def,
      ← covariance_map_fun hL.aestronglyMeasurable hL.aestronglyMeasurable hZ0.aemeasurable,
      hZ0.map_eq, covariance_self hL.aemeasurable]

private lemma memLp_toLp_of_forall {ι : Type*} [Fintype ι] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {g : ι → Ω₀ → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω)) 2 μ := by
  classical
  let e (i : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω)) = fun ω ↦ ∑ i : ι, e i (g i ω) := by
    ext ω j; simp [e, Pi.single_apply]
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (e i).comp_memLp' (hg i)

theorem posSemidef_twoParamCovMatrix {ν : Measure ℝ} [IsFiniteMeasure ν] {H L : ℝ → ℝ}
    (hH : MemLp H 2 ν) (hL : MemLp L 2 ν) :
    (twoParamCovMatrix ν H L).PosSemidef := by
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![H x, L x]
  have hY_Lp : MemLp Y 2 ν := by
    refine memLp_toLp_of_forall fun i : Fin 2 ↦ ?_
    fin_cases i
    · exact hH
    · exact hL
  have hcov : TauCeti.covMatrix (ν.map Y) = twoParamCovMatrix ν H L := by
    ext i j
    rw [covMatrix_map_apply hY_Lp]
    fin_cases i <;> fin_cases j
    · simpa [Y] using covariance_self hH.aestronglyMeasurable.aemeasurable
    · simp [Y]
    · simp [Y]
    · simpa [Y] using covariance_self hL.aestronglyMeasurable.aemeasurable
  exact hcov ▸ posSemidef_covMatrix_map hY_Lp

/-- Whenever a $2 \times 2$ covariance matrix `twoParamCovMatrix ν H L` has nonzero determinant,
it is strictly positive definite (Section 1.3, lines 239–242). -/
theorem posDef_twoParamCovMatrix_of_det_ne_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {H L : ℝ → ℝ} (hH : MemLp H 2 ν) (hL : MemLp L 2 ν)
    (hdet : (twoParamCovMatrix ν H L).det ≠ 0) :
    (twoParamCovMatrix ν H L).PosDef := by
  have hpsd := posSemidef_twoParamCovMatrix hH hL
  have hHerm := hpsd.isHermitian
  rw [hHerm.posDef_iff_eigenvalues_pos]
  intro i
  refine lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun hzero ↦ hdet ?_
  rw [hHerm.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm

/-- **General 3-point support positive-definiteness criterion for quadratic influence pairs**:
if `ν` is a finite measure on `ℝ` with `MemLp id 2 ν` and `MemLp h2 2 ν` whose support contains
three distinct points $x_1 < x_2 < x_3$, and $H(x) = c_1 x + c_2 x^2$, $L(x) = d_1 x + d_2 x^2$
satisfy $c_1 d_2 - c_2 d_1 \ne 0$, then `twoParamCovMatrix ν H L` is positive definite. -/
theorem posDef_twoParamCovMatrix_of_quadratic {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν)
    {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hx₁ : x₁ ∈ ν.support) (hx₂ : x₂ ∈ ν.support) (hx₃ : x₃ ∈ ν.support)
    {c₁ c₂ d₁ d₂ : ℝ} (hdet : c₁ * d₂ - c₂ * d₁ ≠ 0) :
    (twoParamCovMatrix ν (fun x ↦ c₁ * h1 x + c₂ * h2 x)
      (fun x ↦ d₁ * h1 x + d₂ * h2 x)).PosDef := by
  let H : ℝ → ℝ := fun x ↦ c₁ * h1 x + c₂ * h2 x
  let L : ℝ → ℝ := fun x ↦ d₁ * h1 x + d₂ * h2 x
  have hLp1' : MemLp h1 2 ν := by
    have heq : h1 = id := funext h1_apply
    rwa [heq]
  have hH_Lp : MemLp H 2 ν := (hLp1'.const_mul c₁).add (hLp2.const_mul c₂)
  have hL_Lp : MemLp L 2 ν := (hLp1'.const_mul d₁).add (hLp2.const_mul d₂)
  have hpsd : (twoParamCovMatrix ν H L).PosSemidef := posSemidef_twoParamCovMatrix hH_Lp hL_Lp
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun u hu ↦ ?_⟩
  have hquad_eq :
      u ⬝ᵥ (twoParamCovMatrix ν H L).mulVec u = Var[fun x ↦ u 0 * H x + u 1 * L x; ν] := by
    rw [variance_fun_add (hH_Lp.const_mul (u 0)) (hL_Lp.const_mul (u 1)),
      variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right]
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, twoParamCovMatrix_def, covariance_comm L H]
    ring
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg u) fun hzero ↦ hu ?_
  let g : ℝ → ℝ := fun x ↦ u 0 * H x + u 1 * L x
  have hzero' : Var[g; ν] = 0 := by
    rw [← hquad_eq]; simpa [H, L] using hzero.symm
  have hg_cont : Continuous g := by
    dsimp [g, H, L]; simp only [h1_apply, h2_apply]; fun_prop
  have hg_Lp : MemLp g 2 ν := (hH_Lp.const_mul (u 0)).add (hL_Lp.const_mul (u 1))
  let m : ℝ := ∫ y, g y ∂ν
  have hsupp : ν.support ⊆ {x : ℝ | g x = m} :=
    Measure.support_subset_of_isClosed (isClosed_eq hg_cont continuous_const)
      (ae_eq_integral_of_variance_eq_zero hg_Lp hzero')
  have hg1 : g x₁ = m := hsupp hx₁
  have hg2 : g x₂ = m := hsupp hx₂
  have hg3 : g x₃ = m := hsupp hx₃
  let α : ℝ := u 0 * c₁ + u 1 * d₁
  let β : ℝ := u 0 * c₂ + u 1 * d₂
  have hpoly (x : ℝ) : g x = α * x + β * x ^ 2 := by
    dsimp [g, H, L, α, β]; simp only [h1_apply, h2_apply]; ring
  have h12_eq : (x₂ - x₁) * (α + β * (x₁ + x₂)) = 0 := by linarith [hpoly x₁, hpoly x₂, hg1, hg2]
  have h23_eq : (x₃ - x₂) * (α + β * (x₂ + x₃)) = 0 := by linarith [hpoly x₂, hpoly x₃, hg2, hg3]
  have hlin1 : α + β * (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp h12_eq).resolve_left (sub_ne_zero.mpr h12.ne')
  have hlin2 : α + β * (x₂ + x₃) = 0 :=
    (mul_eq_zero.mp h23_eq).resolve_left (sub_ne_zero.mpr h23.ne')
  have hβ : β = 0 := by
    have hdiff : β * (x₃ - x₁) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (h12.trans h23).ne')
  have hα : α = 0 := by linarith [hlin1, mul_eq_zero_of_left hβ (x₁ + x₂)]
  have hu0 : u 0 = 0 := by
    have h0 : u 0 * (c₁ * d₂ - c₂ * d₁) = 0 := by
      calc u 0 * (c₁ * d₂ - c₂ * d₁) = d₂ * α - d₁ * β := by dsimp [α, β]; ring
        _ = 0 := by rw [hα, hβ]; ring
    exact (mul_eq_zero.mp h0).resolve_right hdet
  have hu1 : u 1 = 0 := by
    have h1 : u 1 * (c₁ * d₂ - c₂ * d₁) = 0 := by
      calc u 1 * (c₁ * d₂ - c₂ * d₁) = c₁ * β - c₂ * α := by dsimp [α, β]; ring
        _ = 0 := by rw [hα, hβ]; ring
    exact (mul_eq_zero.mp h1).resolve_right hdet
  ext i
  fin_cases i
  · exact hu0
  · exact hu1

/-- **General FEP Linearization Bridge Theorem (`\label{chisq_01}`, line 235)**. -/
theorem tendstoInDistribution_of_fep_linearization {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {H L : ℝ → ℝ} {a b : ℝ} {aHat bHat : ℕ → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) ν P) (hH_meas : Measurable H) (hL_meas : Measurable L)
    (hH_Lp : MemLp H 2 ν) (hL_Lp : MemLp L 2 ν)
    (ha_meas : ∀ n, AEMeasurable (aHat n) P) (hb_meas : ∀ n, AEMeasurable (bHat n) P)
    (ha_fep : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (aHat n ω - a) - fep P X n H ω|}) atTop (𝓝 0))
    (hb_fep : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (bHat n ω - b) - fep P X n L ω|}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (twoParamCovMatrix ν H L)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)])
      atTop Z (fun _ ↦ P) P' := by
  have hf_Lp : ∀ i : Fin 2, MemFepClass P (X 0) (![H, L] i) := fun i ↦ by
    fin_cases i
    · exact memFepClass_of_hasLaw hX0 hH_meas hH_Lp
    · exact memFepClass_of_hasLaw hX0 hL_meas hL_Lp
  have hZ' : HasLaw Z (multivariateGaussian 0 (fepCovMatrix P (X 0) ![H, L])) P' := by
    rwa [fepCovMatrix_eq_twoParamCovMatrix hX0 hH_meas hL_meas]
  have hclt := tendstoInDistribution_fepVec hindep hident hf_Lp hZ'
  have hvec_meas (n : ℕ) :
      AEMeasurable
        (fun ω ↦ WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)]) P := by
    refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ ?_)
    fin_cases i
    · exact ((ha_meas n).sub_const a).const_mul _
    · exact ((hb_meas n).sub_const b).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hvec_meas fun ε hε ↦
    tendsto_measureReal_of_eventually_subset_union (.of_forall fun n ω hω ↦ ?_)
      (ha_fep (ε / 2) (half_pos hε)) (hb_fep (ε / 2) (half_pos hε))
  simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fepVec_apply, Real.dist_eq, sq_abs] at hω
  have hsq :
      (√(n : ℝ) * (aHat n ω - a) - fep P X n H ω) ^ 2 +
        (√(n : ℝ) * (bHat n ω - b) - fep P X n L ω) ^ 2 < ε ^ 2 := by
    nlinarith [sq_abs (√(n : ℝ) * (aHat n ω - a) - fep P X n H ω),
      sq_abs (√(n : ℝ) * (bHat n ω - b) - fep P X n L ω),
      abs_nonneg (√(n : ℝ) * (aHat n ω - a) - fep P X n H ω),
      abs_nonneg (√(n : ℝ) * (bHat n ω - b) - fep P X n L ω)]
  exact not_le_of_gt ((Real.sqrt_lt' hε).mpr hsq) hω

/-- Explicit $2 \times 2$ Mahalanobis quadratic form formula (Section 1.3, lines 248–254). -/
theorem mahalanobisForm_fin_two_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : S.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm S v =
      (S.det)⁻¹ * (S 1 1 * (v 0) ^ 2 + S 0 0 * (v 1) ^ 2 - 2 * S 0 1 * v 0 * v 1) := by
  have h10 : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hSymm.eq 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [mahalanobisForm_def, Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, h10]
  ring

/-- The **omnibus chi-square test statistic** $Q_n$ for a two-parameter estimator pair
$(\hat{a}_n, \hat{b}_n)$ with asymptotic covariance matrix $S$
(Section 1.3, eq. (1.4) `\label{chisq_02}`, line 254; Section 3(E), line 721). -/
def omnibusChiSqStat (S : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (aHat bHat : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) / S.det *
    (S 1 1 * (aHat n ω - a) ^ 2 + S 0 0 * (bHat n ω - b) ^ 2 -
      2 * S 0 1 * (aHat n ω - a) * (bHat n ω - b))

omit [MeasurableSpace Ω] in
theorem omnibusChiSqStat_def (S : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (aHat bHat : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    omnibusChiSqStat S a b aHat bHat n ω =
      (n : ℝ) / S.det *
        (S 1 1 * (aHat n ω - a) ^ 2 + S 0 0 * (bHat n ω - b) ^ 2 -
          2 * S 0 1 * (aHat n ω - a) * (bHat n ω - b)) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem omnibusChiSqStat_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (aHat bHat : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    omnibusChiSqStat S a b aHat bHat n ω =
      (n : ℝ) / S.det *
        (S 1 1 * (aHat n ω - a) ^ 2 + S 0 0 * (bHat n ω - b) ^ 2 -
          2 * S 0 1 * (aHat n ω - a) * (bHat n ω - b)) := by rfl

omit [MeasurableSpace Ω] in
theorem omnibusChiSqStat_eq_mahalanobisForm {S : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : S.IsSymm)
    (a b : ℝ) (aHat bHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    omnibusChiSqStat S a b aHat bHat n ω =
      mahalanobisForm S
        (WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)]) := by
  have hsqrt : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [mahalanobisForm_fin_two_eq hSymm, omnibusChiSqStat_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (n : ℝ) / S.det *
        (S 1 1 * (aHat n ω - a) ^ 2 + S 0 0 * (bHat n ω - b) ^ 2 -
          2 * S 0 1 * (aHat n ω - a) * (bHat n ω - b))
      = (S.det)⁻¹ * (√(n : ℝ) ^ 2 *
          (S 1 1 * (aHat n ω - a) ^ 2 + S 0 0 * (bHat n ω - b) ^ 2 -
            2 * S 0 1 * (aHat n ω - a) * (bHat n ω - b))) := by rw [hsqrt]; ring
    _ = (S.det)⁻¹ *
          (S 1 1 * (√(n : ℝ) * (aHat n ω - a)) ^ 2 +
            S 0 0 * (√(n : ℝ) * (bHat n ω - b)) ^ 2 -
            2 * S 0 1 * (√(n : ℝ) * (aHat n ω - a)) * (√(n : ℝ) * (bHat n ω - b))) := by ring

/-- Exact $\chi_2^2$ law of $Z^T S^{-1} Z$ for $Z \sim \mathcal{N}_2(0, S)$ with $S > 0$
(Section 1.3, line 242). -/
theorem hasLaw_mahalanobisForm_fin_two_chiSquared {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {S : Matrix (Fin 2) (Fin 2) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    HasLaw (fun ω' ↦ mahalanobisForm S (Z ω')) (chiSquaredMeasure 2) P' := by
  simpa using hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ

/-- Whenever $\det(\Sigma) \ne 0$ for $\Sigma = \mathrm{twoParamCovMatrix}\ \nu\ H\ L$,
$Z \sim \mathcal{N}_2(0, \Sigma)$ satisfies $Z^T \Sigma^{-1} Z \sim \chi_2^2$
(Section 1.3, lines 239–242). -/
theorem hasLaw_mahalanobisForm_twoParamCovMatrix_of_det_ne_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {H L : ℝ → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hH : MemLp H 2 ν) (hL : MemLp L 2 ν)
    (hdet : (twoParamCovMatrix ν H L).det ≠ 0)
    (hZ : HasLaw Z (multivariateGaussian 0 (twoParamCovMatrix ν H L)) P') :
    HasLaw (fun ω' ↦ mahalanobisForm (twoParamCovMatrix ν H L) (Z ω'))
      (chiSquaredMeasure 2) P' :=
  hasLaw_mahalanobisForm_fin_two_chiSquared
    (posDef_twoParamCovMatrix_of_det_ne_zero hH hL hdet) hZ

/-- **Omnibus Chi-Square Limit Theorem (`\label{chisq_02}`, Section 1.3, lines 248–255)**. -/
theorem tendstoInDistribution_omnibusChiSqStat {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {S : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} {aHat bHat : ℕ → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {Q : Ω'' → ℝ}
    (hS : S.PosDef)
    (hconv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)])
      atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hQ : HasLaw Q (chiSquaredMeasure 2) P'') :
    TendstoInDistribution (omnibusChiSqStat S a b aHat bHat) atTop Q (fun _ ↦ P) P'' := by
  have hSymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian.eq
  have hcont : Continuous (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hmap := hconv.continuous_comp hcont
  have hZQ : HasLaw (fun ω' ↦ mahalanobisForm S (Z ω')) (chiSquaredMeasure 2) P' :=
    hasLaw_mahalanobisForm_fin_two_chiSquared hS hZ
  have hpm : (⟨P'.map (fun ω' ↦ mahalanobisForm S (Z ω')), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P''.map Q, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZQ.map_eq.trans hQ.map_eq.symm)
  have heq : omnibusChiSqStat S a b aHat bHat =
      fun (n : ℕ) ω ↦ mahalanobisForm S
        (WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)]) := by
    ext n ω; exact omnibusChiSqStat_eq_mahalanobisForm hSymm a b aHat bHat n ω
  rw [heq]
  exact ⟨hmap.forall_aemeasurable, hQ.aemeasurable, hpm ▸ hmap.tendsto⟩

/-- Standardized coordinate test statistic $DA_1 = \sqrt{n / S_{1, 1}} (\hat{a}_n - a)$
(Section 3(D)(2), line 678). -/
def stdEstA (S : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (aHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √((n : ℝ) / S 0 0) * (aHat n ω - a)

omit [MeasurableSpace Ω] in
theorem stdEstA_def (S : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (aHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stdEstA S a aHat n ω = √((n : ℝ) / S 0 0) * (aHat n ω - a) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem stdEstA_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (aHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stdEstA S a aHat n ω = √((n : ℝ) / S 0 0) * (aHat n ω - a) := by rfl

/-- Standardized coordinate test statistic $DB_1 = \sqrt{n / S_{2, 2}} (\hat{b}_n - b)$
(Section 3(D)(3), line 686). -/
def stdEstB (S : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (bHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √((n : ℝ) / S 1 1) * (bHat n ω - b)

omit [MeasurableSpace Ω] in
theorem stdEstB_def (S : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (bHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stdEstB S b bHat n ω = √((n : ℝ) / S 1 1) * (bHat n ω - b) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem stdEstB_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (bHat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stdEstB S b bHat n ω = √((n : ℝ) / S 1 1) * (bHat n ω - b) := by rfl

/-- Asymptotic $\mathcal{N}(0, 1)$ law of `stdEstA` (Section 3(D)(2), line 678). -/
theorem tendstoInDistribution_stdEstA {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {S : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} {aHat bHat : ℕ → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hS : S.PosSemidef) (hS00 : 0 < S 0 0)
    (hconv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)])
      atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (stdEstA S a aHat) atTop W (fun _ ↦ P) P'' := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(√(S 0 0))⁻¹, 0]
  have hproj := hconv.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫)
    (continuous_id.inner continuous_const)
  have hZu := hasLaw_inner_right_multivariateGaussian hS hZ u
  have hquad : u.ofLp ⬝ᵥ S.mulVec u.ofLp = 1 := by
    simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_mul]
    calc
      (√(S 0 0))⁻¹ * (S 0 0 * (√(S 0 0))⁻¹)
        = (√(S 0 0) * √(S 0 0))⁻¹ * S 0 0 := by rw [mul_inv]; ring
      _ = 1 := by rw [Real.mul_self_sqrt hS00.le, inv_mul_cancel₀ hS00.ne']
  have hv1 : (⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) = 1 :=
    NNReal.eq hquad
  rw [inner_zero_left, hv1] at hZu
  have hpm : (⟨P'.map (fun ω' ↦ ⟪Z ω', u⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZu.map_eq.trans hW.map_eq.symm)
  have heq : stdEstA S a aHat =
      fun (n : ℕ) ω ↦
        ⟪WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)], u⟫ := by
    ext n ω
    simp [u, PiLp.inner_apply, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  rw [heq]
  exact ⟨hproj.forall_aemeasurable, hW.aemeasurable, hpm ▸ hproj.tendsto⟩

/-- Asymptotic $\mathcal{N}(0, 1)$ law of `stdEstB` (Section 3(D)(3), line 686). -/
theorem tendstoInDistribution_stdEstB {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {S : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} {aHat bHat : ℕ → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hS : S.PosSemidef) (hS11 : 0 < S 1 1)
    (hconv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)])
      atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (stdEstB S b bHat) atTop W (fun _ ↦ P) P'' := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (√(S 1 1))⁻¹]
  have hproj := hconv.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫)
    (continuous_id.inner continuous_const)
  have hZu := hasLaw_inner_right_multivariateGaussian hS hZ u
  have hquad : u.ofLp ⬝ᵥ S.mulVec u.ofLp = 1 := by
    simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, zero_mul]
    calc
      (√(S 1 1))⁻¹ * (S 1 1 * (√(S 1 1))⁻¹)
        = (√(S 1 1) * √(S 1 1))⁻¹ * S 1 1 := by rw [mul_inv]; ring
      _ = 1 := by rw [Real.mul_self_sqrt hS11.le, inv_mul_cancel₀ hS11.ne']
  have hv1 : (⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) = 1 :=
    NNReal.eq hquad
  rw [inner_zero_left, hv1] at hZu
  have hpm : (⟨P'.map (fun ω' ↦ ⟪Z ω', u⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZu.map_eq.trans hW.map_eq.symm)
  have heq : stdEstB S b bHat =
      fun (n : ℕ) ω ↦
        ⟪WithLp.toLp 2 ![√(n : ℝ) * (aHat n ω - a), √(n : ℝ) * (bHat n ω - b)], u⟫ := by
    ext n ω
    simp [u, PiLp.inner_apply, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  rw [heq]
  exact ⟨hproj.forall_aemeasurable, hW.aemeasurable, hpm ▸ hproj.tendsto⟩

/-- Active non-vacuity witness on the i.i.d. product space `Measure.infinitePi` over
`uniformMeasure 0 1` verifying jointly `S.PosDef`, `0 < S 0 0`, `0 < S 1 1`,
`tendstoInDistribution_fepVec`, `tendstoInDistribution_stdEstA`, `tendstoInDistribution_stdEstB`,
and `tendstoInDistribution_omnibusChiSqStat`. -/
theorem exists_fepVec_and_omnibus_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (ν : Measure ℝ) (H L : ℝ → ℝ) (a b : ℝ) (aHat bHat : ℕ → Ω → ℝ),
      let S := twoParamCovMatrix ν H L
      IsProbabilityMeasure ν ∧
      aHat = sampleMean X ∧ bHat = sampleVariance X ∧
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧
      (∀ i, MemFepClass P (X 0) (![H, L] i)) ∧
      TendstoInDistribution (fun n ω ↦ fepVec P X n ![H, L] ω) atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 (fepCovMatrix P (X 0) ![H, L])) ∧
      TendstoInDistribution (stdEstA S a aHat) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      TendstoInDistribution (stdEstB S b bHat) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
        TendstoInDistribution (omnibusChiSqStat S a b aHat bHat) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (chiSquaredMeasure 2)) := by
  let ν : Measure ℝ := uniformMeasure 0 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_two
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let H : ℝ → ℝ := h1
  let L : ℝ → ℝ := fun x ↦ h2 x - 2 * moment id 1 ν * h1 x
  let a : ℝ := moment id 1 ν
  let b : ℝ := Var[id; ν]
  let aHat : ℕ → (ℕ → ℝ) → ℝ := sampleMean X
  let bHat : ℕ → (ℕ → ℝ) → ℝ := sampleVariance X
  let S : Matrix (Fin 2) (Fin 2) ℝ := twoParamCovMatrix ν H L
  have hindep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hmp (i : ℕ) : MeasurePreserving (X i) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hX0 : HasLaw (X 0) ν P := ⟨(measurable_pi_apply 0).aemeasurable, (hmp 0).map_eq⟩
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩
  have hLp1 : MemLp id 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_uniformMeasure (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).integrableOn_Ioc)
  have hLp2 : MemLp h2 2 ν := by
    have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    exact integrable_uniformMeasure
      (by simp only [h2_apply]; fun_prop : Continuous fun x : ℝ ↦ (h2 x) ^ 2).integrableOn_Ioc
  have hH_meas : Measurable H := by dsimp [H]; rw [funext h1_apply]; exact measurable_id
  have hL_meas : Measurable L := by
    have heq : L = fun x ↦ x ^ 2 - 2 * moment id 1 ν * x := by
      ext x; dsimp [L]; simp only [h1_apply, h2_apply]
    rw [heq]; fun_prop
  have hH_Lp : MemLp H 2 ν := by
    have heq : H = id := funext h1_apply
    rwa [heq]
  have hL_Lp : MemLp L 2 ν := hLp2.sub (hH_Lp.const_mul (2 * moment id 1 ν))
  have hf_Lp : ∀ i : Fin 2, MemFepClass P (X 0) (![H, L] i) := fun i ↦ by
    fin_cases i
    · exact memFepClass_of_hasLaw hX0 hH_meas hH_Lp
    · exact memFepClass_of_hasLaw hX0 hL_meas hL_Lp
  have hS_posDef : S.PosDef := by
    have hH' : H = fun x ↦ 1 * h1 x + 0 * h2 x := by ext x; dsimp [H]; ring
    have hL' : L = fun x ↦ (-2 * moment id 1 ν) * h1 x + 1 * h2 x := by
      ext x; dsimp [L]; ring
    have hsupp := support_uniformMeasure zero_lt_one
    have hx₁ : (0 : ℝ) ∈ ν.support := by rw [hsupp]; exact ⟨le_rfl, zero_le_one⟩
    have hx₂ : (1 / 2 : ℝ) ∈ ν.support := by rw [hsupp]; constructor <;> norm_num
    have hx₃ : (1 : ℝ) ∈ ν.support := by rw [hsupp]; exact ⟨zero_le_one, le_rfl⟩
    rw [show S = twoParamCovMatrix ν H L from rfl, hH', hL']
    exact posDef_twoParamCovMatrix_of_quadratic hLp1 hLp2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hx₁ hx₂ hx₃ (by norm_num)
  have hS00 : 0 < S 0 0 := by
    have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hpos := hS_posDef.dotProduct_mulVec_pos he0
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hpos
  have hS11 : 0 < S 1 1 := by
    have he1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hpos := hS_posDef.dotProduct_mulVec_pos he1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hpos
  have hfep_clt := tendstoInDistribution_fepVec hindep hident hf_Lp
    (HasLaw.id (μ := multivariateGaussian 0 (fepCovMatrix P (X 0) ![H, L])))
  have ha_fep : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (aHat n ω - a) - fep P X n H ω|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hm1 : ∫ ω', X 0 ω' ∂P = a := by
      have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 1)
        (aestronglyMeasurable_id.pow 1)
      rw [hX0.map_eq] at h
      dsimp only [a]; rw [moment_def]; simpa only [pow_one, Pi.pow_apply, id_eq] using h.symm
    rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ _}) fun ω hω ↦ ?_, measureReal_empty]
    simp only [mem_ofPred_eq, aHat, H] at hω
    rw [sampleMean_eq_add_fep hident hn ω, hm1] at hω
    have hzero : √(n : ℝ) * (a + (√(n : ℝ))⁻¹ * fep P X n h1 ω - a) - fep P X n h1 ω = 0 := by
      field_simp [hn_pos.ne']; ring
    rw [hzero, abs_zero] at hω
    exact not_le_of_gt hε hω
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  have hconv := tendstoInDistribution_of_fep_linearization hindep hident hX0 hH_meas hL_meas
    hH_Lp hL_Lp (aemeasurable_sampleMean fun j ↦ (hident j).aemeasurable_fst)
    (aemeasurable_sampleVariance fun j ↦ (hident j).aemeasurable_fst) ha_fep
    (fun _ hε ↦ tendsto_measureReal_sampleVariance_sub_fep hindep hident hX0 hLp1 hLp2 hε) hZ
  have hstdA := tendstoInDistribution_stdEstA hS_posDef.posSemidef hS00 hconv hZ HasLaw.id
  have hstdB := tendstoInDistribution_stdEstB hS_posDef.posSemidef hS11 hconv hZ HasLaw.id
  have homni := tendstoInDistribution_omnibusChiSqStat hS_posDef hconv hZ HasLaw.id
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, ν, H, L, a, b, aHat, bHat,
    inferInstance, rfl, rfl, hS_posDef, hS00, hS11, hf_Lp, hfep_clt, hstdA, hstdB,
    inferInstance, homni⟩

end OmnibusChiSquare

end Papers.arxiv_2112_04589

end
