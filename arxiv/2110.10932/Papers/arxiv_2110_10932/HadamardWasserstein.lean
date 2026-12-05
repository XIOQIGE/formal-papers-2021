module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Attainment
import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Geodesic.Basic

/-!
# Hadamard–Wasserstein Distance and Properties

Formalization of Section 3.4 and Appendix C.1 of *Subspace Detours Meet Gromov-Wasserstein*
(`arXiv:2110.10932v1`), defining the Hadamard–Wasserstein problem, its degenerated weighted
variant, its pseudometric and axis-reflection invariance properties, and its linear interpolation
geodesic property.

## Main declarations

* `Papers.arxiv_2110_10932.hadamardMul`, `hadamardLoss`
* `Papers.arxiv_2110_10932.hadamardWassersteinSq`, `hadamardWassersteinSq_not_triangle`
* `Papers.arxiv_2110_10932.hadamardWassersteinEDist`, `hadamardWassersteinDistortion`
* `Papers.arxiv_2110_10932.degeneratedHadamardMul`, `degeneratedHadamardCost`,
  `degeneratedWeights`, `degeneratedHadamardWassersteinSq`
* `Papers.arxiv_2110_10932.prop5_attainment`, `prop5_pseudometric`,
  `axisReflectionMap`, `prop5_axis_reflection_invariant`, `hadamard_invariant_maps_iff`
* `Papers.arxiv_2110_10932.hadamardInterpKernel`, `appendix_hadamard_geodesic`

## Source correspondence

* `neurips_2021.tex:391-396`: `hadamardMul`,
  `hadamardLoss`, `hadamardWassersteinSq`, `hadamardWassersteinEDist`.
* `neurips_2021.tex:401-407`: `degeneratedHadamardMul`,
  `degeneratedHadamardCost`, `degeneratedWeights`, `degeneratedHadamardWassersteinSq`.
* `neurips_2021.tex:409-417`, `appendix.tex:277-295`: `prop5_attainment`, `prop5_pseudometric`,
  `prop5_axis_reflection_invariant`, `hadamard_invariant_maps_iff`.
* `appendix.tex:297-306`: `hadamardInterpKernel`, `appendix_hadamard_geodesic`.

## Formalization Notes

In `neurips_2021.tex:395`, the Hadamard–Wasserstein objective is
written as the infimum of the squared $L^2$ integral without an outer square root, while
`prop_hadamard` item (2) (`neurips_2021.tex:414`) asserts that `\mathcal{HW}` is a pseudometric.
As shown in `hadamardWassersteinSq_not_triangle`, the unrooted squared objective violates the
triangle inequality even on Dirac measures in dimension `1`; taking the square root yields the
extended pseudometric `hadamardWassersteinEDist` satisfying `prop5_pseudometric`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory Set TauCeti
open scoped ENNReal

/-! ### Hadamard product, loss, and repaired distance -/

/-- Coordinatewise Hadamard product `x ⊙ y` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamardMul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x i * y i

lemma hadamardMul_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardMul x y = WithLp.toLp 2 fun i ↦ x i * y i := by rfl

@[simp]
lemma hadamardMul_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardMul x y i = x i * y i := by rfl

lemma hadamardMul_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardMul x y = hadamardMul y x := by
  ext i; simp [mul_comm]

/-- Joint continuity of the Hadamard product `(x, y) ↦ x ⊙ y` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_hadamardMul {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hadamardMul p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_snd)

/-- Quadratic Hadamard–Wasserstein loss `‖x ⊙ x' - y ⊙ y'‖₂²`. -/
def hadamardLoss {d : ℕ} (x x' y y' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖hadamardMul x x' - hadamardMul y y'‖ ^ 2

lemma hadamardLoss_def {d : ℕ} (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    hadamardLoss x x' y y' = ‖hadamardMul x x' - hadamardMul y y'‖ ^ 2 := by rfl

lemma hadamardLoss_eq_sum {d : ℕ} (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    hadamardLoss x x' y y' = ∑ i : Fin d, (x i * x' i - y i * y' i) ^ 2 := by
  rw [hadamardLoss_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma hadamardLoss_nonneg {d : ℕ} (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hadamardLoss x x' y y' := sq_nonneg _

/-- Repaired $L^2$ Hadamard–Wasserstein distortion of a coupling `γ`. -/
def hadamardWassersteinDistortion (d : ℕ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  gromovWassersteinDistortion 2 (fun p ↦ hadamardMul p.1 p.2) (fun p ↦ hadamardMul p.1 p.2) γ

lemma hadamardWassersteinDistortion_def (d : ℕ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    hadamardWassersteinDistortion d γ =
      gromovWassersteinDistortion 2 (fun p ↦ hadamardMul p.1 p.2)
        (fun p ↦ hadamardMul p.1 p.2) γ := by rfl

/-- Repaired Hadamard–Wasserstein extended pseudometric between measures on
`EuclideanSpace ℝ (Fin d)`. -/
def hadamardWassersteinEDist (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  gromovWassersteinEDist 2 μ (fun p ↦ hadamardMul p.1 p.2) ν (fun p ↦ hadamardMul p.1 p.2)

lemma hadamardWassersteinEDist_def (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    hadamardWassersteinEDist d μ ν =
      gromovWassersteinEDist 2 μ (fun p ↦ hadamardMul p.1 p.2) ν
        (fun p ↦ hadamardMul p.1 p.2) := by rfl

/-- Unrooted squared Hadamard–Wasserstein objective corresponding literally to
`neurips_2021.tex:395`. -/
def hadamardWassersteinSq (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  gromovWassersteinEDist 2 μ (fun p ↦ hadamardMul p.1 p.2) ν
    (fun p ↦ hadamardMul p.1 p.2) ^ (2 : ℝ)

lemma hadamardWassersteinSq_def (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    hadamardWassersteinSq d μ ν =
      gromovWassersteinEDist 2 μ (fun p ↦ hadamardMul p.1 p.2) ν
        (fun p ↦ hadamardMul p.1 p.2) ^ (2 : ℝ) := by rfl

private lemma edist_hadamardMul_sq {d : ℕ} (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    edist (hadamardMul x x') (hadamardMul y y') ^ (2 : ℝ) =
      ENNReal.ofReal (hadamardLoss x x' y y') := by
  rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
    hadamardLoss_def]

lemma hadamardWassersteinDistortion_sq_eq_lintegral {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    hadamardWassersteinDistortion d γ ^ (2 : ℝ) =
      ∫⁻ q, ENNReal.ofReal (hadamardLoss q.1.1 q.2.1 q.1.2 q.2.2) ∂(γ.prod γ) := by
  let f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun q ↦ edist (hadamardMul q.1.1 q.2.1) (hadamardMul q.1.2 q.2.2)
  have hc : Continuous f := continuous_edist.comp
    ((continuous_hadamardMul.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (continuous_hadamardMul.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
  rw [hadamardWassersteinDistortion_def, gromovWassersteinDistortion_def,
    show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) hc.measurable.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  simpa only [ENNReal.toReal_ofNat] using edist_hadamardMul_sq q.1.1 q.2.1 q.1.2 q.2.2

/-- The unrooted `hadamardWassersteinSq` agrees with the infimum over couplings `γ` of the
double integral of `hadamardLoss`. -/
theorem hadamardWassersteinSq_eq_iInf {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ] :
    hadamardWassersteinSq d μ ν =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : IsCoupling γ μ ν),
        ∫⁻ q, ENNReal.ofReal (hadamardLoss q.1.1 q.2.1 q.1.2 q.2.2) ∂(γ.prod γ) := by
  rw [hadamardWassersteinSq_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    gromovWassersteinEDist_rpow (by norm_num) (by norm_num)
      continuous_hadamardMul.aestronglyMeasurable
      continuous_hadamardMul.aestronglyMeasurable]
  refine iInf_congr fun γ ↦ iInf_congr fun _ ↦ lintegral_congr fun q ↦ ?_
  simpa only [ENNReal.toReal_ofNat] using edist_hadamardMul_sq q.1.1 q.2.1 q.1.2 q.2.2

/-- Exact evaluation of `hadamardWassersteinSq` between two Dirac probability measures. -/
theorem hadamardWassersteinSq_dirac_dirac {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardWassersteinSq d (Measure.dirac x) (Measure.dirac y) =
      ENNReal.ofReal (hadamardLoss x x y y) := by
  rw [hadamardWassersteinSq_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le (Measure.dirac (x, y)) (isCoupling_dirac_dirac x y)).trans_eq ?_
    rw [Measure.dirac_prod_dirac, lintegral_dirac]
  · refine le_iInf₂ fun γ hγ ↦ ?_
    rw [hγ.eq_dirac, Measure.dirac_prod_dirac, lintegral_dirac]

/-- **Case-1 counterexample (`neurips_2021.tex:395` vs `414`)**: the unrooted objective
`hadamardWassersteinSq` violates the triangle inequality on Dirac measures `δ_0, δ_1, δ_2` in
`EuclideanSpace ℝ (Fin 1)` (`1 + 9 < 16`). -/
theorem hadamardWassersteinSq_not_triangle :
    hadamardWassersteinSq 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        (Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) +
      hadamardWassersteinSq 1 (Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)))
        (Measure.dirac (EuclideanSpace.single 0 (2 : ℝ))) <
      hadamardWassersteinSq 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        (Measure.dirac (EuclideanSpace.single 0 (2 : ℝ))) := by
  rw [hadamardWassersteinSq_dirac_dirac, hadamardWassersteinSq_dirac_dirac,
    hadamardWassersteinSq_dirac_dirac]
  have h01 : hadamardLoss (0 : EuclideanSpace ℝ (Fin 1)) 0
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    rw [hadamardLoss_eq_sum]; simp [EuclideanSpace.single, PiLp.single_apply]
  have h12 : hadamardLoss (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (2 : ℝ))
      (EuclideanSpace.single 0 (2 : ℝ)) = 9 := by
    rw [hadamardLoss_eq_sum]; norm_num [EuclideanSpace.single, PiLp.single_apply]
  have h02 : hadamardLoss (0 : EuclideanSpace ℝ (Fin 1)) 0
      (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) (EuclideanSpace.single 0 (2 : ℝ)) = 16 := by
    rw [hadamardLoss_eq_sum]; norm_num [EuclideanSpace.single, PiLp.single_apply]
  rw [h01, h12, h02, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Existential formulation of `hadamardWassersteinSq_not_triangle` over probability measures on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem hadamardWassersteinSq_exists_not_triangle :
    ∃ μ ρ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ρ ∧ IsProbabilityMeasure ν ∧
        hadamardWassersteinSq 1 μ ρ + hadamardWassersteinSq 1 ρ ν <
          hadamardWassersteinSq 1 μ ν :=
  ⟨Measure.dirac 0, Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)),
    Measure.dirac (EuclideanSpace.single 0 (2 : ℝ)), inferInstance, inferInstance, inferInstance,
    hadamardWassersteinSq_not_triangle⟩

/-! ### Degenerated Hadamard–Wasserstein cost (`neurips_2021.tex:401-407`) -/

/-- Weighted Hadamard kernel `(x, y) ↦ (√(w i) * (x i * y i))_i` on `EuclideanSpace ℝ (Fin d)`. -/
def degeneratedHadamardMul {d : ℕ} (w : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Real.sqrt (w i) * (x i * y i)

lemma degeneratedHadamardMul_def {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    degeneratedHadamardMul w x y = WithLp.toLp 2 fun i ↦ Real.sqrt (w i) * (x i * y i) := by rfl

@[simp]
lemma degeneratedHadamardMul_apply {d : ℕ} (w : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    degeneratedHadamardMul w x y i = Real.sqrt (w i) * (x i * y i) := by rfl

lemma continuous_degeneratedHadamardMul {d : ℕ} (w : Fin d → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      degeneratedHadamardMul w p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_snd))

/-- Degenerated quadratic Hadamard cost `∑ k, w k * (x k * x' k - y k * y' k) ^ 2`
(`neurips_2021.tex:403`). -/
def degeneratedHadamardCost {d : ℕ} (w : Fin d → ℝ)
    (x x' y y' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * (x i * x' i - y i * y' i) ^ 2

lemma degeneratedHadamardCost_def {d : ℕ} (w : Fin d → ℝ)
    (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    degeneratedHadamardCost w x x' y y' =
      ∑ i : Fin d, w i * (x i * x' i - y i * y' i) ^ 2 := by rfl

/-- When all weights `w i` are nonnegative, the squared Euclidean norm of the difference of
`degeneratedHadamardMul w` equals `degeneratedHadamardCost w`. -/
theorem norm_sq_degeneratedHadamardMul_sub {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    ‖degeneratedHadamardMul w x x' - degeneratedHadamardMul w y y'‖ ^ 2 =
      degeneratedHadamardCost w x x' y y' := by
  rw [EuclideanSpace.norm_sq_eq, degeneratedHadamardCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i)
  simp only [PiLp.sub_apply, degeneratedHadamardMul_apply, Real.norm_eq_abs, sq_abs]
  calc
    (Real.sqrt (w i) * (x i * x' i) - Real.sqrt (w i) * (y i * y' i)) ^ 2
        = Real.sqrt (w i) ^ 2 * (x i * x' i - y i * y' i) ^ 2 := by ring
    _ = w i * (x i * x' i - y i * y' i) ^ 2 := by rw [hsq]

/-- Cumulative diagonal weights `w_k = ∏ i < k, lams i` (`neurips_2021.tex:403`). -/
def degeneratedWeights {d : ℕ} (lams : Fin (d - 1) → ℝ) (k : Fin d) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (d - 1) ↦ (i : ℕ) < k), lams i

lemma degeneratedWeights_def {d : ℕ} (lams : Fin (d - 1) → ℝ) (k : Fin d) :
    degeneratedWeights lams k =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (d - 1) ↦ (i : ℕ) < k), lams i := by rfl

lemma degeneratedWeights_zero {d : ℕ} (hd : 0 < d) (lams : Fin (d - 1) → ℝ) :
    degeneratedWeights lams ⟨0, hd⟩ = 1 := by
  simp [degeneratedWeights_def]

lemma degeneratedWeights_nonneg {d : ℕ} {lams : Fin (d - 1) → ℝ} (hlam : ∀ i, 0 ≤ lams i)
    (k : Fin d) : 0 ≤ degeneratedWeights lams k :=
  Finset.prod_nonneg fun i _ ↦ hlam i

lemma degeneratedWeights_pos {d : ℕ} {lams : Fin (d - 1) → ℝ} (hlam : ∀ i, 0 < lams i)
    (k : Fin d) : 0 < degeneratedWeights lams k :=
  Finset.prod_pos fun i _ ↦ hlam i

/-- Degenerated Hadamard–Wasserstein squared objective `\mathcal{HW}_t` for weight vector `w`. -/
def degeneratedHadamardWassersteinSq (d : ℕ) (w : Fin d → ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  gromovWassersteinEDist 2 μ (fun p ↦ degeneratedHadamardMul w p.1 p.2) ν
    (fun p ↦ degeneratedHadamardMul w p.1 p.2) ^ (2 : ℝ)

lemma degeneratedHadamardWassersteinSq_def (d : ℕ) (w : Fin d → ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    degeneratedHadamardWassersteinSq d w μ ν =
      gromovWassersteinEDist 2 μ (fun p ↦ degeneratedHadamardMul w p.1 p.2) ν
        (fun p ↦ degeneratedHadamardMul w p.1 p.2) ^ (2 : ℝ) := by rfl

theorem degeneratedHadamardWassersteinSq_eq_iInf {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ] :
    degeneratedHadamardWassersteinSq d w μ ν =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : IsCoupling γ μ ν),
        ∫⁻ q, ENNReal.ofReal (degeneratedHadamardCost w q.1.1 q.2.1 q.1.2 q.2.2)
          ∂(γ.prod γ) := by
  rw [degeneratedHadamardWassersteinSq_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    gromovWassersteinEDist_rpow (by norm_num) (by norm_num)
      (continuous_degeneratedHadamardMul w).aestronglyMeasurable
      (continuous_degeneratedHadamardMul w).aestronglyMeasurable]
  refine iInf_congr fun γ ↦ iInf_congr fun _ ↦ lintegral_congr fun q ↦ ?_
  rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_degeneratedHadamardMul_sub hw]

/-! ### Proposition 5: Attainment, pseudometric properties, and axis-reflection invariance -/

/-- **Proposition 5 (1)** (`\label{prop_hadamard}`, `neurips_2021.tex:413`): for any probability
measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`, there exists a coupling attaining
`hadamardWassersteinEDist` (and hence `hadamardWassersteinSq`). -/
theorem prop5_attainment {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ, IsCoupling γ μ ν ∧
      hadamardWassersteinDistortion d γ = hadamardWassersteinEDist d μ ν ∧
      hadamardWassersteinDistortion d γ ^ (2 : ℝ) = hadamardWassersteinSq d μ ν := by
  obtain ⟨γ, hγ, hopt⟩ := exists_isCoupling_gromovWassersteinDistortion_eq μ ν
    continuous_hadamardMul.aestronglyMeasurable
    continuous_hadamardMul.aestronglyMeasurable 2
  refine ⟨γ, hγ, hopt, ?_⟩
  rw [hadamardWassersteinDistortion_def, hopt, hadamardWassersteinSq_def]

/-- Symmetry of `hadamardWassersteinEDist`. -/
theorem hadamardWassersteinEDist_comm {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ] :
    hadamardWassersteinEDist d μ ν = hadamardWassersteinEDist d ν μ :=
  gromovWassersteinEDist_comm 2 μ _ ν _

/-- Self-distance vanishes for `hadamardWassersteinEDist`. -/
@[simp]
theorem hadamardWassersteinEDist_self {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    hadamardWassersteinEDist d μ μ = 0 :=
  gromovWassersteinEDist_self continuous_hadamardMul.aestronglyMeasurable 2

/-- Triangle inequality for the repaired `hadamardWassersteinEDist`. -/
theorem hadamardWassersteinEDist_triangle {d : ℕ}
    (μ ρ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    hadamardWassersteinEDist d μ ν ≤
      hadamardWassersteinEDist d μ ρ + hadamardWassersteinEDist d ρ ν :=
  gromovWassersteinEDist_triangle (by norm_num)
    continuous_hadamardMul.aestronglyMeasurable
    continuous_hadamardMul.aestronglyMeasurable
    continuous_hadamardMul.aestronglyMeasurable

/-- **Proposition 5 (2)** (`\label{prop_hadamard}`, `neurips_2021.tex:414`):
`hadamardWassersteinEDist` is an extended pseudometric on measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem prop5_pseudometric {d : ℕ} (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite μ] [IsFiniteMeasure ρ] :
    0 ≤ hadamardWassersteinEDist d μ ν ∧
      hadamardWassersteinEDist d μ ν = hadamardWassersteinEDist d ν μ ∧
      hadamardWassersteinEDist d μ μ = 0 ∧
      hadamardWassersteinEDist d μ ν ≤
        hadamardWassersteinEDist d μ ρ + hadamardWassersteinEDist d ρ ν :=
  ⟨zero_le, hadamardWassersteinEDist_comm μ ν, hadamardWassersteinEDist_self μ,
    hadamardWassersteinEDist_triangle μ ρ ν⟩

/-- Axis reflection `x ↦ (s i * x i)_i` for signs `s : Fin d → ℝ` satisfying `∀ i, s i ^ 2 = 1`,
bundled as a linear isometry equivalence on `EuclideanSpace ℝ (Fin d)`. -/
def axisReflectionMap {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ s i * x i
  invFun x := WithLp.toLp 2 fun i ↦ s i * x i
  left_inv x := by ext i; simp only [← mul_assoc, ← sq, hs i, one_mul]
  right_inv x := by ext i; simp only [← mul_assoc, ← sq, hs i, one_mul]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      (s i * x i) ^ 2 = s i ^ 2 * x i ^ 2 := by ring
      _ = x i ^ 2 := by rw [hs i, one_mul]

@[simp]
lemma axisReflectionMap_apply {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    axisReflectionMap s hs x i = s i * x i := by rfl

lemma axisReflectionMap_symm {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    (axisReflectionMap s hs).symm = axisReflectionMap s hs := by
  ext x i; rfl

lemma hadamardMul_axisReflectionMap {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (axisReflectionMap s hs x) (axisReflectionMap s hs y) = hadamardMul x y := by
  ext i
  simp only [hadamardMul_apply, axisReflectionMap_apply]
  calc
    s i * x i * (s i * y i) = s i ^ 2 * (x i * y i) := by ring
    _ = x i * y i := by rw [hs i, one_mul]

lemma measurePreserving_axisReflectionMap {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (axisReflectionMap s hs) μ (μ.map (axisReflectionMap s hs)) :=
  ⟨(axisReflectionMap s hs).continuous.measurable, rfl⟩

/-- **Proposition 5 (3)** (`\label{prop_hadamard}`, `neurips_2021.tex:415`):
`hadamardWassersteinEDist` is invariant under axis reflections on the first marginal. -/
theorem prop5_axis_reflection_invariant {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    hadamardWassersteinEDist d (μ.map (axisReflectionMap s hs)) ν =
      hadamardWassersteinEDist d μ ν := by
  let T := axisReflectionMap s hs
  have hzero : hadamardWassersteinEDist d μ (μ.map T) = 0 := by
    rw [hadamardWassersteinEDist_def]
    have hcomp :
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hadamardMul p.1 p.2) ∘
            Prod.map T T = fun p ↦ hadamardMul p.1 p.2 := by
      ext ⟨x, y⟩ i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
        (hadamardMul_axisReflectionMap s hs x y)
    have hg := gromovWassersteinEDist_comp_prodMap_eq_zero
      (measurePreserving_axisReflectionMap s hs μ) continuous_hadamardMul.aestronglyMeasurable 2
    rwa [hcomp] at hg
  have hmap_fin : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  refine le_antisymm ?_ ?_
  · calc
      hadamardWassersteinEDist d (μ.map T) ν
          ≤ hadamardWassersteinEDist d (μ.map T) μ + hadamardWassersteinEDist d μ ν :=
            hadamardWassersteinEDist_triangle _ μ ν
      _ = hadamardWassersteinEDist d μ (μ.map T) + hadamardWassersteinEDist d μ ν := by
          rw [hadamardWassersteinEDist_comm]
      _ = hadamardWassersteinEDist d μ ν := by rw [hzero, zero_add]
  · calc
      hadamardWassersteinEDist d μ ν
          ≤ hadamardWassersteinEDist d μ (μ.map T) + hadamardWassersteinEDist d (μ.map T) ν :=
            hadamardWassersteinEDist_triangle μ (μ.map T) ν
      _ = hadamardWassersteinEDist d (μ.map T) ν := by rw [hzero, zero_add]

/-- **Proposition 5 (3)** on the second marginal: `hadamardWassersteinEDist` is invariant under
axis reflections on `ν`. -/
theorem prop5_axis_reflection_invariant_right {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    hadamardWassersteinEDist d μ (ν.map (axisReflectionMap s hs)) =
      hadamardWassersteinEDist d μ ν := by
  have hmap_fin : IsFiniteMeasure (ν.map (axisReflectionMap s hs)) :=
    Measure.isFiniteMeasure_map ν (axisReflectionMap s hs)
  rw [← hadamardWassersteinEDist_comm (ν.map (axisReflectionMap s hs)) μ,
    prop5_axis_reflection_invariant hs ν μ, ← hadamardWassersteinEDist_comm ν μ]

/-- **Characterization of Hadamard-invariant maps** (`appendix.tex:284-292`): a map `T` on
`EuclideanSpace ℝ (Fin d)` preserves the Hadamard product `x ⊙ x'` if and only if it acts
coordinatewise by multiplication by signs `s i` with `s i ^ 2 = 1`. -/
theorem hadamard_invariant_maps_iff {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (∀ x x', hadamardMul (T x) (T x') = hadamardMul x x') ↔
      ∃ s : Fin d → ℝ, (∀ i, s i ^ 2 = 1) ∧ ∀ x i, T x i = s i * x i := by
  constructor
  · intro hT
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
    refine ⟨fun i ↦ T (e i) i, fun i ↦ ?_, fun x i ↦ ?_⟩
    · have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (hT (e i) (e i))
      simpa [e, hadamardMul_apply, EuclideanSpace.single, PiLp.single_apply, sq] using h
    · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (hT (e i) (e i))
      have hsq : T (e i) i ^ 2 = 1 := by
        simpa [e, hadamardMul_apply, EuclideanSpace.single, PiLp.single_apply, sq] using h1
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (hT (e i) x)
      simp only [e, hadamardMul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
        one_mul] at h2
      calc
        T x i = T (e i) i ^ 2 * T x i := by rw [hsq, one_mul]
        _ = T (e i) i * (T (e i) i * T x i) := by ring
        _ = T (e i) i * x i := by rw [h2]
  · rintro ⟨s, hs, hT⟩ x x'
    ext i
    simp only [hadamardMul_apply, hT]
    calc
      s i * x i * (s i * x' i) = s i ^ 2 * (x i * x' i) := by ring
      _ = x i * x' i := by rw [hs i, one_mul]

/-- Any Hadamard-invariant map `T` preserves all coordinatewise absolute values
(`appendix.tex:286`). -/
theorem hadamard_invariant_map_abs {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ x x', hadamardMul (T x) (T x') = hadamardMul x x') :
    ∀ x i, |T x i| = |x i| := by
  obtain ⟨s, hs, hcoord⟩ := (hadamard_invariant_maps_iff T).mp hT
  intro x i
  have habs : |s i| = 1 := by nlinarith [sq_abs (s i), hs i, abs_nonneg (s i)]
  rw [hcoord, abs_mul, habs, one_mul]

/-! ### Appendix Geodesic Proposition (`appendix.tex:297-306`) -/

/-- Linearly interpolating kernel `f_t((x₀, x₁), (x₀', x₁')) = (1 - t) f₀(x₀, x₀') + t f₁(x₁, x₁')`
(`appendix.tex:300`). -/
def hadamardInterpKernel {d : ℕ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - t) • f₀ (q.1.1, q.2.1) + t • f₁ (q.1.2, q.2.2)

lemma hadamardInterpKernel_def {d : ℕ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    hadamardInterpKernel f₀ f₁ t q =
      (1 - t) • f₀ (q.1.1, q.2.1) + t • f₁ (q.1.2, q.2.2) := by rfl

@[simp]
lemma hadamardInterpKernel_apply {d : ℕ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    hadamardInterpKernel f₀ f₁ t q =
      (1 - t) • f₀ (q.1.1, q.2.1) + t • f₁ (q.1.2, q.2.2) := by rfl

/-- **Appendix Geodesic Proposition** (`appendix.tex:297-306`): along an optimal coupling `γ`
between `(μ₀, f₀)` and `(μ₁, f₁)`, the linearly interpolating kernels `hadamardInterpKernel f₀ f₁ t`
join `(μ₀, f₀)` to `(μ₁, f₁)` with speed at most `GW₂((μ₀, f₀), (μ₁, f₁))`, and form a
constant-speed geodesic whenever `GW₂((μ₀, f₀), (μ₁, f₁)) ≠ ∞`. -/
theorem appendix_hadamard_geodesic {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hf₀ : AEStronglyMeasurable f₀ (μ₀.prod μ₀))
    (hf₁ : AEStronglyMeasurable f₁ (μ₁.prod μ₁))
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsCoupling γ μ₀ μ₁)
    (hγ_opt : gromovWassersteinDistortion 2 f₀ f₁ γ =
      gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁) :
    gromovWassersteinEDist 2 γ (hadamardInterpKernel f₀ f₁ 0) μ₀ f₀ = 0 ∧
      gromovWassersteinEDist 2 γ (hadamardInterpKernel f₀ f₁ 1) μ₁ f₁ = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        gromovWassersteinEDist 2 γ (hadamardInterpKernel f₀ f₁ s) γ
            (hadamardInterpKernel f₀ f₁ t) ≤
          ENNReal.ofReal |t - s| * gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁) ∧
      (gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁ ≠ ∞ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          gromovWassersteinEDist 2 γ (hadamardInterpKernel f₀ f₁ s) γ
              (hadamardInterpKernel f₀ f₁ t) =
            ENNReal.ofReal |t - s| * gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁) := by
  let ft := hadamardInterpKernel f₀ f₁
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hf₀_ae : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ f₀ (q.1.1, q.2.1))
      (γ.prod γ) := hf₀.comp_quasiMeasurePreserving
    (hγ.measurePreserving_fst.prod hγ.measurePreserving_fst).quasiMeasurePreserving
  have hf₁_ae : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ f₁ (q.1.2, q.2.2))
      (γ.prod γ) := hf₁.comp_quasiMeasurePreserving
    (hγ.measurePreserving_snd.prod hγ.measurePreserving_snd).quasiMeasurePreserving
  have hgm : ∀ t : ℝ, AEStronglyMeasurable (ft t) (γ.prod γ) := fun t ↦
    (hf₀_ae.const_smul (1 - t)).add (hf₁_ae.const_smul t)
  have hseg : ∀ᵐ q ∂(γ.prod γ),
      IsGeodesicSegment (fun t ↦ ft t q) (f₀ (q.1.1, q.2.1)) (f₁ (q.1.2, q.2.2)) := by
    refine .of_forall fun q ↦
      (isGeodesicSegment_lineMap (f₀ (q.1.1, q.2.1)) (f₁ (q.1.2, q.2.2))).congr fun t _ ↦ ?_
    simp [ft, AffineMap.lineMap_apply_module, hadamardInterpKernel_apply]
  have h0 : gromovWassersteinEDist 2 γ (ft 0) μ₀ f₀ = 0 := by
    refine gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap_fst hγ hf₀ (.of_forall fun q ↦ ?_) 2
    simp [ft, hadamardInterpKernel_apply]; rfl
  have h1 : gromovWassersteinEDist 2 γ (ft 1) μ₁ f₁ = 0 := by
    refine gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap_snd hγ hf₁ (.of_forall fun q ↦ ?_) 2
    simp [ft, hadamardInterpKernel_apply]; rfl
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      gromovWassersteinEDist 2 γ (ft s) γ (ft t) ≤
        ENNReal.ofReal |t - s| * gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁ := by
    intro s hs t ht
    have hdis := gromovWassersteinEDist_le_of_ae_isGeodesicSegment hseg (fun u _ ↦ hgm u) hs ht 2
    rwa [abs_sub_comm, hγ_opt] at hdis
  refine ⟨h0, h1, hle, fun hfin s hs t ht ↦ ?_⟩
  set D := gromovWassersteinEDist 2 μ₀ f₀ μ₁ f₁
  have hle_ordered : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      gromovWassersteinEDist 2 γ (ft a) γ (ft b) = ENNReal.ofReal (b - a) * D := by
    intro a b ha hb hab
    have hub : gromovWassersteinEDist 2 γ (ft a) γ (ft b) ≤ ENNReal.ofReal (b - a) * D := by
      simpa [abs_of_nonneg (sub_nonneg.2 hab)] using hle a ha b hb
    have h0a : gromovWassersteinEDist 2 γ (ft 0) γ (ft a) ≤ ENNReal.ofReal a * D := by
      simpa [abs_of_nonneg ha.1] using hle 0 (left_mem_Icc.2 zero_le_one) a ha
    have hb1 : gromovWassersteinEDist 2 γ (ft b) γ (ft 1) ≤ ENNReal.ofReal (1 - b) * D := by
      simpa [abs_of_nonneg (sub_nonneg.2 hb.2)] using hle b hb 1 (right_mem_Icc.2 zero_le_one)
    have hD0 : gromovWassersteinEDist 2 μ₀ f₀ γ (ft 0) = 0 := by
      rw [gromovWassersteinEDist_comm, h0]
    have htri : D ≤ ENNReal.ofReal a * D +
        gromovWassersteinEDist 2 γ (ft a) γ (ft b) + ENNReal.ofReal (1 - b) * D := by
      calc
        D ≤ gromovWassersteinEDist 2 μ₀ f₀ γ (ft 0) + gromovWassersteinEDist 2 γ (ft 0) μ₁ f₁ :=
            gromovWassersteinEDist_triangle (p := 2) (by norm_num) hf₀ (hgm 0) hf₁
        _ ≤ gromovWassersteinEDist 2 γ (ft 0) γ (ft a) +
              gromovWassersteinEDist 2 γ (ft a) μ₁ f₁ := by
            rw [hD0, zero_add]
            exact gromovWassersteinEDist_triangle (p := 2) (by norm_num) (hgm 0) (hgm a) hf₁
        _ ≤ gromovWassersteinEDist 2 γ (ft 0) γ (ft a) +
              (gromovWassersteinEDist 2 γ (ft a) γ (ft b) +
                gromovWassersteinEDist 2 γ (ft b) μ₁ f₁) := by
            gcongr
            exact gromovWassersteinEDist_triangle (p := 2) (by norm_num) (hgm a) (hgm b) hf₁
        _ ≤ gromovWassersteinEDist 2 γ (ft 0) γ (ft a) +
              (gromovWassersteinEDist 2 γ (ft a) γ (ft b) +
                (gromovWassersteinEDist 2 γ (ft b) γ (ft 1) +
                  gromovWassersteinEDist 2 γ (ft 1) μ₁ f₁)) := by
            gcongr
            exact gromovWassersteinEDist_triangle (p := 2) (by norm_num) (hgm b) (hgm 1) hf₁
        _ ≤ ENNReal.ofReal a * D + gromovWassersteinEDist 2 γ (ft a) γ (ft b) +
              ENNReal.ofReal (1 - b) * D := by rw [h1, add_zero, ← add_assoc]; gcongr
    have hsumD : ENNReal.ofReal a * D + ENNReal.ofReal (b - a) * D +
        ENNReal.ofReal (1 - b) * D = D := by
      rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add ha.1 (sub_nonneg.2 hab),
        ← ENNReal.ofReal_add (by linarith [ha.1, hab]) (sub_nonneg.2 hb.2),
        show a + (b - a) + (1 - b) = 1 by ring, ENNReal.ofReal_one, one_mul]
    have hne : ENNReal.ofReal a * D + ENNReal.ofReal (1 - b) * D ≠ ∞ :=
      ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩
    have hlb : ENNReal.ofReal (b - a) * D ≤ gromovWassersteinEDist 2 γ (ft a) γ (ft b) := by
      refine (ENNReal.add_le_add_iff_right hne).mp ?_
      calc
        ENNReal.ofReal (b - a) * D + (ENNReal.ofReal a * D + ENNReal.ofReal (1 - b) * D)
            = ENNReal.ofReal a * D + ENNReal.ofReal (b - a) * D +
                ENNReal.ofReal (1 - b) * D := by ring
        _ = D := hsumD
        _ ≤ ENNReal.ofReal a * D + gromovWassersteinEDist 2 γ (ft a) γ (ft b) +
              ENNReal.ofReal (1 - b) * D := htri
        _ = gromovWassersteinEDist 2 γ (ft a) γ (ft b) +
              (ENNReal.ofReal a * D + ENNReal.ofReal (1 - b) * D) := by ring
    exact le_antisymm hub hlb
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hle_ordered hs ht hst
  · rw [gromovWassersteinEDist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]
    exact hle_ordered ht hs hts

end Papers.arxiv_2110_10932
