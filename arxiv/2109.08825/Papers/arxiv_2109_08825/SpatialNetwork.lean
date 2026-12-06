module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.PalmMeasure
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2109_08825.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Spatial Network Model, Palm AoI, and Conditional Transmission Success Probability

Formalizes `arXiv:2109.08825v1` (Yang, Arafa, Quek, Poor) under standard Lean axioms:
1. **Doob displacement**: `bipolarDisplacement`, `uniformAngleMeasure`, and PPP equivalence.
2. **Campbell–Palm & Slivnyak AoI**: disk identities, window invariance, and the annealed
   Campbell–Palm / Slivnyak identities `networkAvgAoI_palm_eq`, `networkPeakAoI_palm_eq`, and
   `networkAoI_slivnyak_tendsto_integral` (`(λ π R²)⁻¹ E[∫_{B(0,R)} f(θ_x N) dN(x)] = E⁰[f]`;
   see `SpatialErgodic.lean` for the quenched `limsup_{R → ∞}` ratio with `N(B(0, R))`).
3. **Conditional success probability**: `condTxSucProbFactor`/`Finset`/`Seq`/`Measure`, SINR tail
   formulas, and a.s. PPP finiteness/positivity (`α > 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Helper lemmas for planar Lebesgue measures -/

private lemma volume_ball_euclideanTwo_eq {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball 0 R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), mul_comm]

private lemma smul_volume_isAddRightInvariant (c : ℝ≥0∞) :
    (c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddRightInvariant :=
  ⟨fun _ ↦ by
    rw [Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self]⟩

private lemma sigmaFinite_ofReal_smul_volume (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  rw [ENNReal.ofReal]; infer_instance

private lemma isFiniteMeasureOnCompacts_ofReal_smul_volume (lam : ℝ) :
    IsFiniteMeasureOnCompacts
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨fun K hK ↦ ?_⟩; rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private lemma inv_ofReal_mul_pi_sq {lam R : ℝ} (hlam : 0 < lam) :
    (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ =
      (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ := by
  rw [mul_assoc, ENNReal.ofReal_mul hlam.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne') (Or.inl ENNReal.ofReal_ne_top)]

private lemma exhaust_ball_cover_fin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    [IsFiniteMeasureOnCompacts (P.bind N)] :
    let F : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Metric.ball 0 ((n : ℝ) + 1)
    (∀ n, MeasurableSet (F n)) ∧ (⋃ n, F n = univ) ∧ ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞ := by
  refine ⟨fun _ ↦ Metric.isOpen_ball.measurableSet, ?_, ae_all_iff.mpr fun n ↦ ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true, Metric.mem_ball, dist_zero_right]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, by linarith⟩
  · have hlt : (P.bind N) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1)) < ∞ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1)).measure_lt_top
    rw [Measure.bind_apply Metric.isOpen_ball.measurableSet hN.aemeasurable] at hlt
    exact ae_lt_top ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hN) hlt.ne

/-! ### Doob displacement theorem for bipolar receivers -/

/-- Random displacement vector `(x, φ) ↦ (x, r • unitCircleDir φ)` pairing each transmitter
with its bipolar receiver offset at distance `r` and orientation `φ`. -/
def bipolarDisplacement (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ (p.1, r • unitCircleDir p.2)

/-- Defining equation for `bipolarDisplacement`. -/
theorem bipolarDisplacement_def (r : ℝ) :
    bipolarDisplacement r = fun p ↦ (p.1, r • unitCircleDir p.2) := (rfl)

/-- Applied formula for `bipolarDisplacement`. -/
@[simp]
theorem bipolarDisplacement_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (phi : ℝ) :
    bipolarDisplacement r (x, phi) = (x, r • unitCircleDir phi) := (rfl)

/-- Measurability of `bipolarDisplacement r`. -/
@[fun_prop]
theorem measurable_bipolarDisplacement (r : ℝ) : Measurable (bipolarDisplacement r) :=
  measurable_fst.prodMk ((measurable_unitCircleDir.comp measurable_snd).const_smul r)

/-- Uniform angular orientation probability measure on `[0, 2π)`. -/
def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))

/-- Defining equation for `uniformAngleMeasure`. -/
theorem uniformAngleMeasure_def : uniformAngleMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi)) :=
  (rfl)

/-- `uniformAngleMeasure` is a probability measure on `ℝ`. -/
scoped instance isProbabilityMeasure_uniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  refine ⟨?_⟩
  rw [uniformAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

private lemma map_bipolarDisplacement_prod (Λ : Measure (EuclideanSpace ℝ (Fin 2)))
    (nuPhi : Measure ℝ) [IsProbabilityMeasure nuPhi] (r : ℝ) :
    (Λ.prod nuPhi).map (bipolarDisplacement r) =
      Λ.prod (nuPhi.map fun phi ↦ r • unitCircleDir phi) := by
  have hg : Measurable fun phi ↦ r • unitCircleDir phi := measurable_unitCircleDir.const_smul r
  have : IsProbabilityMeasure (nuPhi.map fun phi ↦ r • unitCircleDir phi) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  ext s hs; rw [Measure.map_apply (measurable_bipolarDisplacement r) hs,
    Measure.prod_apply ((measurable_bipolarDisplacement r) hs), Measure.prod_apply hs]
  exact lintegral_congr fun x ↦ by rw [Measure.map_apply hg (measurable_prodMk_left hs)]; rfl

private lemma bipolar_ppp_results {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} (r : ℝ)
    {nuPhi : Measure ℝ} [IsProbabilityMeasure nuPhi]
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod nuPhi)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2)
        (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      IdentDistrib (fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2)
        (fun ω ↦ (M ω).map Prod.fst) P P := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal lam • volume
  have : SigmaFinite Λ := sigmaFinite_ofReal_smul_volume lam
  have : Λ.IsAddRightInvariant := smul_volume_isAddRightInvariant (ENNReal.ofReal lam)
  have : IsProbabilityMeasure (nuPhi.map fun phi ↦ r • unitCircleDir phi) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_unitCircleDir.const_smul r).aemeasurable).mpr inferInstance
  have hM' : IsPoissonRandomMeasure P (fun ω ↦ (M ω).map (bipolarDisplacement r))
      (Λ.prod (nuPhi.map fun phi ↦ r • unitCircleDir phi)) := by
    rw [← map_bipolarDisplacement_prod Λ nuPhi r]; exact hM.map (measurable_bipolarDisplacement r)
  have h1 : (fun ω ↦ ((M ω).map (bipolarDisplacement r)).map fun q ↦ q.1 + q.2) =
      fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2 := funext fun ω ↦ by
    rw [Measure.map_map measurable_add (measurable_bipolarDisplacement r)]
    congr 1; funext p; simp [bipolarDisplacement_def, bipolarReceiver_def]
  have h2 : (fun ω ↦ ((M ω).map (bipolarDisplacement r)).map Prod.fst) =
      fun ω ↦ (M ω).map Prod.fst := funext fun ω ↦ by
    rw [Measure.map_map measurable_fst (measurable_bipolarDisplacement r)]; rfl
  exact ⟨h1 ▸ hM'.map_add_of_prod, h1 ▸ h2 ▸ hM'.identDistrib_map_add_map_fst_of_prod⟩

/-- Transmitter point process `ω ↦ (M ω).map Prod.fst` is a homogeneous Poisson random measure
with intensity `ENNReal.ofReal lam • volume`. -/
theorem isPoissonRandomMeasure_transmitter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} {nuPhi : Measure ℝ}
    [IsProbabilityMeasure nuPhi] (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod nuPhi)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Prod.fst)
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  have : SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    sigmaFinite_ofReal_smul_volume lam
  rw [← Measure.compProd_const] at hM; exact hM.map_fst_of_compProd

/-- **Doob displacement theorem for bipolar receivers**: pushing the marked transmitter PPP `M`
along `bipolarReceiver · r ·` yields a homogeneous Poisson random measure with intensity
`ENNReal.ofReal lam • volume`. -/
theorem isPoissonRandomMeasure_bipolarReceiver {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} (r : ℝ) {nuPhi : Measure ℝ}
    [IsProbabilityMeasure nuPhi] (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod nuPhi)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2)
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  (bipolar_ppp_results r hM).1

/-- **Distributional equivalence of transmitter and receiver PPPs**: the bipolar receiver point
process is identically distributed (`IdentDistrib`) with the transmitter point process. -/
theorem identDistrib_bipolarReceiver_transmitter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} (r : ℝ)
    {nuPhi : Measure ℝ} [IsProbabilityMeasure nuPhi] (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod nuPhi)) :
    IdentDistrib (fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2)
      (fun ω ↦ (M ω).map Prod.fst) P P :=
  (bipolar_ppp_results r hM).2

/-- Both the transmitter and bipolar receiver point processes are stationary random measures. -/
theorem isStationaryRandomMeasure_bipolar_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} (r : ℝ) {nuPhi : Measure ℝ}
    [IsProbabilityMeasure nuPhi] (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod nuPhi)) :
    IsStationaryRandomMeasure P (fun ω ↦ (M ω).map Prod.fst) ∧
      IsStationaryRandomMeasure P (fun ω ↦ (M ω).map fun p ↦ bipolarReceiver p.1 r p.2) :=
  let _ := smul_volume_isAddRightInvariant (ENNReal.ofReal lam)
  ⟨(isPoissonRandomMeasure_transmitter hM).isStationaryRandomMeasure,
    (isPoissonRandomMeasure_bipolarReceiver r hM).isStationaryRandomMeasure⟩

/-! ### Campbell–Palm and Slivnyak network average and peak AoI -/

/-- Exact scaling relation between the intensity-normalized Palm measure and the
Lebesgue-normalized Palm measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem palmMeasure_smul_volume_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) {lam : ℝ} (hlam : 0 < lam)
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    palmMeasure P N (ENNReal.ofReal lam • volume) B =
      (ENNReal.ofReal lam)⁻¹ • palmMeasure P N volume B := by
  rw [palmMeasure_def, palmMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne') (Or.inl ENNReal.ofReal_ne_top),
    smul_smul]

/-- **Campbell–Palm identity (`volume`-normalized) on disks**: normalizing the expected spatial
integral over `Metric.ball 0 R` by `ENNReal.ofReal (Real.pi * R ^ 2)` gives the
`volume`-normalized Palm expectation. -/
theorem lintegral_ball_shift_eq_lintegral_palmMeasure_volume {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    [IsFiniteMeasureOnCompacts (P.bind N)] {R : ℝ} (hR : 0 < R)
    {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞} (hf : Measurable f) :
    (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ *
        ∫⁻ ω, ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω ∂P =
      ∫⁻ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) := by
  obtain ⟨hFm, hFcov, hfin⟩ := exhaust_ball_cover_fin P hN
  rw [← volume_ball_euclideanTwo_eq hR.le]
  exact (lintegral_palmMeasure hN Metric.isOpen_ball.measurableSet hFm hFcov hfin hf).symm

/-- **Campbell–Palm identity for stationary point processes on disks**: for a stationary random
measure `N` of spatial intensity `lam > 0`, the `(lam * π * R^2)⁻¹`-normalized expected spatial
sum over `Metric.ball 0 R` equals the probability-normalized Palm expectation and is independent
of the disk radius `R`. -/
theorem lintegral_ball_shift_eq_lintegral_palmMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hstat : IsStationaryRandomMeasure P N) {lam : ℝ} (hlam : 0 < lam)
    (hbind : P.bind N = ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    {R : ℝ} (hR : 0 < R) {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞} (hf : Measurable f) :
    (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ *
        ∫⁻ ω, ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          f ((N ω).shift x) ∂N ω ∂P =
      ∫⁻ ν, f ν ∂palmMeasure P N (ENNReal.ofReal lam • volume) (Metric.ball 0 R) ∧
    (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ *
        ∫⁻ ω, ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          f ((N ω).shift x) ∂N ω ∂P =
      (ENNReal.ofReal lam)⁻¹ * ∫⁻ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) ∧
    palmMeasure P N (ENNReal.ofReal lam • volume) (Metric.ball 0 R) =
      palmMeasure P N (ENNReal.ofReal lam • volume) (Metric.ball 0 1) := by
  have : IsFiniteMeasureOnCompacts (P.bind N) :=
    hbind ▸ isFiniteMeasureOnCompacts_ofReal_smul_volume lam
  have heq_vol : (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ * ∫⁻ ω, ∫⁻ x in
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω ∂P =
      (ENNReal.ofReal lam)⁻¹ * ∫⁻ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) := by
    rw [inv_ofReal_mul_pi_sq hlam, mul_assoc,
      lintegral_ball_shift_eq_lintegral_palmMeasure_volume (P := P) hstat.measurable hR hf]
  refine ⟨?_, heq_vol, ?_⟩
  · rw [heq_vol, palmMeasure_smul_volume_eq P N hlam, lintegral_smul_measure, smul_eq_mul]
  · rw [palmMeasure_smul_volume_eq P N hlam, palmMeasure_smul_volume_eq P N hlam]; congr 1
    refine hstat.palmMeasure_eq_palmMeasure_of_isAddHaarMeasure Metric.isOpen_ball.measurableSet
      ?_ ?_ Metric.isOpen_ball.measurableSet ?_ ?_ <;>
    · first
        | rw [volume_ball_euclideanTwo_eq hR.le]
        | rw [volume_ball_euclideanTwo_eq zero_le_one]
      first | exact ENNReal.ofReal_pos.mpr (by positivity) | exact ENNReal.ofReal_ne_top

private lemma slivnyak_palm_ball_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {R : ℝ} (hR : 0 < R) :
    palmMeasure P N volume (Metric.ball 0 R) =
      ENNReal.ofReal lam • P.map (fun ω ↦ N ω + Measure.dirac 0) := by
  let : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let rlam : ℝ≥0 := ⟨lam, hlam.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hlam.le] at hN ⊢
  have hadd0 : Measurable fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν + Measure.dirac 0 :=
    Measure.measurable_add_dirac.comp
      ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin 2)))).prodMk measurable_id)
  have : SigmaFinite ((rlam : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    Measure.instSigmaFiniteCoeNNRealSMul rlam
  have hvol := volume_ball_euclideanTwo_eq hR.le
  rw [hN.palmMeasure_smul_eq Metric.isOpen_ball.measurableSet
      (hvol.symm ▸ ENNReal.ofReal_pos.mpr (by positivity)) (hvol.symm ▸ ENNReal.ofReal_ne_top),
    ← hN.map_eq_poissonLaw, Measure.map_map hadd0 hN.measurable]; rfl

/-- **Slivnyak specialization for a homogeneous planar PPP**: under
`IsPoissonRandomMeasure P N (ENNReal.ofReal lam • volume)`, the Palm measure on `Metric.ball 0 R`
equals the law of `N ω + Measure.dirac 0`, equating the disk-averaged expected spatial sum with
the typical-link expectation at the origin. -/
theorem lintegral_ball_shift_eq_slivnyak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {R : ℝ} (hR : 0 < R) {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞} (hf : Measurable f) :
    (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ *
        ∫⁻ ω, ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          f ((N ω).shift x) ∂N ω ∂P =
      ∫⁻ ω, f (N ω + Measure.dirac 0) ∂P ∧
    ∫⁻ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) =
      ENNReal.ofReal lam * ∫⁻ ω, f (N ω + Measure.dirac 0) ∂P := by
  have hadd0 : Measurable fun ω ↦ N ω + Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) :=
    (Measure.measurable_add_dirac.comp (measurable_const.prodMk measurable_id)).comp hN.measurable
  have hpalm_vol : ∫⁻ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) =
      ENNReal.ofReal lam * ∫⁻ ω, f (N ω + Measure.dirac 0) ∂P := by
    rw [slivnyak_palm_ball_eq hlam hN hR, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hf hadd0]
  have : IsFiniteMeasureOnCompacts (P.bind N) :=
    hN.bind_eq ▸ isFiniteMeasureOnCompacts_ofReal_smul_volume lam
  refine ⟨?_, hpalm_vol⟩
  rw [inv_ofReal_mul_pi_sq hlam, mul_assoc,
    lintegral_ball_shift_eq_lintegral_palmMeasure_volume (P := P) hN.measurable hR hf, hpalm_vol,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlam).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma ae_integrable_ball_shift_and_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    [IsFiniteMeasureOnCompacts (P.bind N)] {R : ℝ} (hR : 0 < R)
    {u : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (hu : Measurable u) (hu0 : ∀ ν, 0 ≤ u ν)
    (huint : Integrable u (palmMeasure P N volume (Metric.ball 0 R))) :
    (∀ᵐ ω ∂P, IntegrableOn (fun x ↦ u ((N ω).shift x)) (Metric.ball 0 R) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x in Metric.ball 0 R, u ((N ω).shift x) ∂N ω) P ∧
      (Real.pi * R ^ 2)⁻¹ *
          ∫ ω, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            u ((N ω).shift x) ∂N ω ∂P =
        ∫ ν, u ν ∂palmMeasure P N volume (Metric.ball 0 R) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  obtain ⟨hFm, hFcov, hfin⟩ := exhaust_ball_cover_fin P hN
  let F : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Metric.ball 0 ((n : ℝ) + 1)
  let tr : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) →
      Measure (EuclideanSpace ℝ (Fin 2)) :=
    {q | ∀ n, q.2 (F n) < ∞}.indicator fun q ↦ q.2.shift q.1
  have htr_meas : Measurable tr := Measure.measurable_indicator_forall_lt_top_shift hFm hFcov
  let G : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    {μ | μ B < ∞}.indicator fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (u (tr (x, μ))) ∂μ
  have hG_meas : Measurable G :=
    Measure.measurable_indicator_lt_top_setLIntegral hBm (hu.ennreal_ofReal.comp htr_meas)
  have hB_fin : ∀ᵐ ω ∂P, N ω B < ∞ := by
    have hlt : (P.bind N) B < ∞ := (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).measure_lt_top
    rw [Measure.bind_apply hBm hN.aemeasurable] at hlt
    exact ae_lt_top ((Measure.measurable_coe hBm).comp hN) hlt.ne
  have heq_G : (fun ω ↦ ∫⁻ x in B, ENNReal.ofReal (u ((N ω).shift x)) ∂N ω) =ᵐ[P]
      fun ω ↦ G (N ω) := by
    filter_upwards [hfin, hB_fin] with ω hω hωB
    dsimp only [G]; rw [indicator_of_mem (show N ω ∈ {μ | μ B < ∞} from hωB)]
    exact lintegral_congr fun x ↦ by dsimp only [tr]; rw [indicator_of_mem (hω : _)]
  have hmul : ∫⁻ ω, ∫⁻ x in B, ENNReal.ofReal (u ((N ω).shift x)) ∂N ω ∂P =
      ENNReal.ofReal (Real.pi * R ^ 2) *
        ∫⁻ ν, ENNReal.ofReal (u ν) ∂palmMeasure P N volume B := by
    rw [← lintegral_ball_shift_eq_lintegral_palmMeasure_volume (P := P) hN hR hu.ennreal_ofReal,
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hlint_lt : ∫⁻ ω, G (N ω) ∂P < ∞ := by
    rw [← lintegral_congr_ae heq_G, hmul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top huint.lintegral_lt_top
  have hae_G_lt : ∀ᵐ ω ∂P, G (N ω) < ∞ := ae_lt_top (hG_meas.comp hN) hlint_lt.ne
  have hshift_meas : ∀ᵐ ω ∂P, Measurable fun x ↦ u ((N ω).shift x) := hfin.mono fun ω hω ↦ by
    rw [show (fun x ↦ u ((N ω).shift x)) = fun x ↦ u (tr (x, N ω)) from
      funext fun x ↦ congrArg u (by dsimp only [tr]; rw [indicator_of_mem (hω : _)])]
    exact hu.comp (htr_meas.comp (measurable_id.prodMk measurable_const))
  have hae_int : ∀ᵐ ω ∂P, IntegrableOn (fun x ↦ u ((N ω).shift x)) B (N ω) := by
    filter_upwards [hshift_meas, hae_G_lt, heq_G] with ω hm hω_lt heq
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp_rw [fun x ↦ Real.norm_of_nonneg (hu0 ((N ω).shift x))]; rwa [heq]
  have hae_toReal :
      (fun ω ↦ ∫ x in B, u ((N ω).shift x) ∂N ω) =ᵐ[P] fun ω ↦ (G (N ω)).toReal :=
    hshift_meas.mp (heq_G.mono fun ω heq hm ↦ by
      dsimp only at heq ⊢
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hu0 _)
        hm.aestronglyMeasurable, heq])
  refine ⟨hae_int, (integrable_toReal_of_lintegral_ne_top (hG_meas.comp hN).aemeasurable
    hlint_lt.ne).congr hae_toReal.symm, ?_⟩
  rw [integral_congr_ae hae_toReal,
    integral_toReal (f := fun ω ↦ G (N ω)) (hG_meas.comp hN).aemeasurable hae_G_lt,
    ← lintegral_congr_ae heq_G, hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, inv_mul_cancel₀ (by positivity : Real.pi * R ^ 2 ≠ 0), one_mul]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable).symm

/-- **Real Bochner Campbell–Palm identity on disks**: for a measurable real-valued functional `f`
integrable under `palmMeasure P N volume (Metric.ball 0 R)`, the normalized expected spatial sum
over `Metric.ball 0 R` equals the Bochner Palm integral. -/
theorem integral_ball_shift_eq_integral_palmMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    [IsFiniteMeasureOnCompacts (P.bind N)] {R : ℝ} (hR : 0 < R)
    {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (hf : Measurable f)
    (hfint : Integrable f (palmMeasure P N volume (Metric.ball 0 R))) :
    (∀ᵐ ω ∂P, IntegrableOn (fun x ↦ f ((N ω).shift x)) (Metric.ball 0 R) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x in Metric.ball 0 R, f ((N ω).shift x) ∂N ω) P ∧
      (Real.pi * R ^ 2)⁻¹ *
          ∫ ω, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            f ((N ω).shift x) ∂N ω ∂P =
        ∫ ν, f ν ∂palmMeasure P N volume (Metric.ball 0 R) := by
  have h1 := ae_integrable_ball_shift_and_integral_nonneg hN hR (hf.max measurable_const)
    (fun _ ↦ le_max_right _ _) hfint.pos_part
  have h2 := ae_integrable_ball_shift_and_integral_nonneg hN hR (hf.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hfint.neg_part
  have hae_eq : (fun ω ↦ ∫ x in Metric.ball 0 R, f ((N ω).shift x) ∂N ω) =ᵐ[P] fun ω ↦
      (∫ x in Metric.ball 0 R, max (f ((N ω).shift x)) 0 ∂N ω) -
        ∫ x in Metric.ball 0 R, max ((-f) ((N ω).shift x)) 0 ∂N ω := by
    filter_upwards [h1.1, h2.1] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]; congr 1 with x; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  refine ⟨by filter_upwards [h1.1, h2.1] with ω hω1 hω2; rw [show (fun x ↦ f ((N ω).shift x)) =
    fun x ↦ max (f ((N ω).shift x)) 0 - max ((-f) ((N ω).shift x)) 0 from funext fun _ ↦
      (max_zero_sub_max_neg_zero_eq_self _).symm]; exact hω1.sub hω2,
    (h1.2.1.sub h2.2.1).congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_sub h1.2.1 h2.2.1, mul_sub, h1.2.2, h2.2.2,
    show (fun ν ↦ max ((-f) ν) 0) = fun ν ↦ max (-f ν) 0 from rfl,
    ← integral_sub hfint.pos_part hfint.neg_part]
  congr 1 with ν; exact max_zero_sub_max_neg_zero_eq_self (f ν)

/-- **Real Bochner Slivnyak identity on disks**: for a homogeneous planar PPP `N` of intensity
`lam > 0` and any measurable real functional `f` integrable under `ω ↦ N ω + Measure.dirac 0`,
the normalized expected disk spatial average equals `∫ ω, f (N ω + Measure.dirac 0) ∂P`. -/
theorem integral_ball_shift_eq_slivnyak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {R : ℝ} (hR : 0 < R) {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (hf : Measurable f)
    (hfint : Integrable (fun ω ↦ f (N ω + Measure.dirac 0)) P) :
    (∀ᵐ ω ∂P, IntegrableOn (fun x ↦ f ((N ω).shift x)) (Metric.ball 0 R) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x in Metric.ball 0 R, f ((N ω).shift x) ∂N ω) P ∧
      (lam * Real.pi * R ^ 2)⁻¹ *
          ∫ ω, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            f ((N ω).shift x) ∂N ω ∂P =
        ∫ ω, f (N ω + Measure.dirac 0) ∂P := by
  have hadd0 : Measurable fun ω ↦ N ω + Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) :=
    (Measure.measurable_add_dirac.comp (measurable_const.prodMk measurable_id)).comp hN.measurable
  have hpalm_eq := slivnyak_palm_ball_eq hlam hN hR
  have : IsFiniteMeasureOnCompacts (P.bind N) :=
    hN.bind_eq ▸ isFiniteMeasureOnCompacts_ofReal_smul_volume lam
  have hcamp := integral_ball_shift_eq_integral_palmMeasure hN.measurable hR hf (by
    rw [hpalm_eq]
    exact ((integrable_map_measure hf.aestronglyMeasurable hadd0.aemeasurable).mpr
      hfint).smul_measure ENNReal.ofReal_ne_top)
  refine ⟨hcamp.1, hcamp.2.1, ?_⟩
  rw [show (lam * Real.pi * R ^ 2)⁻¹ = lam⁻¹ * (Real.pi * R ^ 2)⁻¹ by field_simp,
    mul_assoc, hcamp.2.2, hpalm_eq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hlam.le, inv_mul_cancel_left₀ hlam.ne',
    integral_map hadd0.aemeasurable hf.aestronglyMeasurable]

private lemma slivnyak_ball_and_tendsto {β : Type*} [TopologicalSpace β]
    {c : ℝ → β} {L : β} (h : ∀ R > 0, c R = L) :
    (∀ R > 0, c R = L) ∧ Tendsto c atTop (𝓝 L) :=
  ⟨h, tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ (h _ hR).symm)⟩

/-- **Network average AoI annealed Campbell–Palm/Slivnyak identity**: for a measurable AoI
trajectory rule `Δ`, the annealed `(λ π R²)⁻¹`-normalized disk expectation of `timeAvgAoI` equals
the typical-link expectation at the origin for every `R > 0` and in the `R → ∞` limit.
(See `networkAvgAoI_quenched_eq` and `networkAvgAoI_quenched_eq_ennreal` in
`SpatialErgodic.lean` for the quenched pathwise `limsup_{R → ∞}` ratio with `N(B(0, R))`.) -/
theorem networkAvgAoI_palm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (hmeas : Measurable fun ν ↦ timeAvgAoI (Δ ν)) :
    (∀ R > 0, (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ * ∫⁻ ω, ∫⁻ x in
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (timeAvgAoI (Δ ((N ω).shift x))) ∂N ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (timeAvgAoI (Δ (N ω + Measure.dirac 0))) ∂P) ∧
    Tendsto (fun R : ℝ ↦ (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ * ∫⁻ ω, ∫⁻ x in
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (timeAvgAoI (Δ ((N ω).shift x))) ∂N ω ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (timeAvgAoI (Δ (N ω + Measure.dirac 0))) ∂P)) :=
  slivnyak_ball_and_tendsto fun _ hR ↦
    (lintegral_ball_shift_eq_slivnyak hlam hN hR hmeas.ennreal_ofReal).1

/-- **Network peak AoI annealed Campbell–Palm/Slivnyak identity**: for measurable AoI trajectory
and delivery-slot rules `Δ, delivSlot`, the annealed `(λ π R²)⁻¹`-normalized disk expectation of
`peakAoI` equals the typical-link expectation at the origin for every `R > 0` and as `R → ∞`.
(See `networkPeakAoI_quenched_eq` and `networkPeakAoI_quenched_eq_ennreal` in
`SpatialErgodic.lean` for the quenched pathwise `limsup_{R → ∞}` ratio with `N(B(0, R))`.) -/
theorem networkPeakAoI_palm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (delivSlot : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℕ)
    (hmeas : Measurable fun ν ↦ peakAoI (Δ ν) (delivSlot ν)) :
    (∀ R > 0, (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ * ∫⁻ ω, ∫⁻ x in
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x))) ∂N ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (peakAoI (Δ (N ω + Measure.dirac 0))
        (delivSlot (N ω + Measure.dirac 0))) ∂P) ∧
    Tendsto (fun R : ℝ ↦ (ENNReal.ofReal (lam * Real.pi * R ^ 2))⁻¹ * ∫⁻ ω, ∫⁻ x in
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x))) ∂N ω ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (peakAoI (Δ (N ω + Measure.dirac 0))
        (delivSlot (N ω + Measure.dirac 0))) ∂P)) :=
  slivnyak_ball_and_tendsto fun _ hR ↦
    (lintegral_ball_shift_eq_slivnyak hlam hN hR hmeas.ennreal_ofReal).1

/-- **Real Bochner annealed network AoI Slivnyak limit**: when `localAoI (N ω + Measure.dirac 0)`
is `P`-integrable, the `(λ π R²)⁻¹`-normalized expected spatial integral over `B(0, R)` equals
`∫ ω, localAoI (N ω + Measure.dirac 0) ∂P` for all `R > 0` and in the `R → ∞` limit.
(See `networkAoI_quenched_eq` in `SpatialErgodic.lean` for the quenched `limsup_{R → ∞}`.) -/
theorem networkAoI_slivnyak_tendsto_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (localAoI : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) (hmeas : Measurable localAoI)
    (hint : Integrable (fun ω ↦ localAoI (N ω + Measure.dirac 0)) P) :
    (∀ R > 0, (lam * Real.pi * R ^ 2)⁻¹ * ∫ ω,
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          localAoI ((N ω).shift x) ∂N ω ∂P =
      ∫ ω, localAoI (N ω + Measure.dirac 0) ∂P) ∧
    Tendsto (fun R : ℝ ↦ (lam * Real.pi * R ^ 2)⁻¹ * ∫ ω, ∫ x in
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, localAoI ((N ω).shift x) ∂N ω ∂P)
      atTop (𝓝 (∫ ω, localAoI (N ω + Measure.dirac 0) ∂P)) :=
  slivnyak_ball_and_tendsto fun _ hR ↦
    (integral_ball_shift_eq_slivnyak hlam hN hR hmeas hint).2.2

/-! ### Conditional transmission success probability definitions and API -/

/-- Single-interferer conditional success probability factor
`1 - p * a / (1 + ‖x‖ ^ α / (θ * r ^ α))`. -/
def condTxSucProbFactor (theta r alpha p a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))

/-- Defining equation for `condTxSucProbFactor`. -/
theorem condTxSucProbFactor_def (theta r alpha p a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    condTxSucProbFactor theta r alpha p a x =
      1 - p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) := (rfl)

/-- Applied formula for `condTxSucProbFactor`. -/
@[simp]
theorem condTxSucProbFactor_apply (theta r alpha p a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    condTxSucProbFactor theta r alpha p a x =
      1 - p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) := (rfl)

/-- Measurability of `x ↦ condTxSucProbFactor theta r alpha p (a x) x` for measurable `a`. -/
@[fun_prop]
theorem measurable_condTxSucProbFactor (theta r alpha p : ℝ)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : Measurable a) :
    Measurable fun x ↦ condTxSucProbFactor theta r alpha p (a x) x := by
  simp only [condTxSucProbFactor_def]
  exact measurable_const.sub ((measurable_const.mul ha).div
    (measurable_const.add ((continuous_norm.measurable.pow_const alpha).div_const _)))

/-- Upper bound `condTxSucProbFactor ≤ 1` whenever `0 ≤ p`, `0 ≤ a`, `0 < θ`, `0 < r`. -/
theorem condTxSucProbFactor_le_one {theta r alpha p a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (ha0 : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin 2)) : condTxSucProbFactor theta r alpha p a x ≤ 1 := by
  rw [condTxSucProbFactor_def, sub_le_self_iff]
  exact div_nonneg (mul_nonneg hp0 ha0) (by positivity)

/-- Nonnegativity `0 ≤ condTxSucProbFactor` when `p ≤ 1`, `0 ≤ a ≤ 1`, `0 < θ`, `0 < r`. -/
theorem condTxSucProbFactor_nonneg {theta r alpha p a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ condTxSucProbFactor theta r alpha p a x := by
  have hden : 1 ≤ 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) := le_add_of_nonneg_right (by positivity)
  rw [condTxSucProbFactor_def, sub_nonneg]
  exact div_le_one_of_le₀ ((mul_le_mul hp1 ha1 ha0 zero_le_one).trans (by linarith)) (by linarith)

/-- Strict positivity `0 < condTxSucProbFactor` away from `x = 0`. -/
theorem condTxSucProbFactor_pos_of_ne_zero {theta r alpha p a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < condTxSucProbFactor theta r alpha p a x := by
  have hrp : 0 < theta * r ^ alpha := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  have hden : 1 < 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) :=
    lt_add_of_pos_right 1 (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) alpha) hrp)
  rw [condTxSucProbFactor_def, sub_pos, div_lt_one (by linarith)]
  exact (mul_le_mul hp1 ha1 ha0 zero_le_one).trans_lt (by simpa using hden)

/-- Strict positivity `0 < condTxSucProbFactor` whenever `p * a < 1` (even at `x = 0`). -/
theorem condTxSucProbFactor_pos_of_mul_lt_one {theta r alpha p a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hpa : p * a < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < condTxSucProbFactor theta r alpha p a x := by
  have hden : 1 ≤ 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) := le_add_of_nonneg_right (by positivity)
  rw [condTxSucProbFactor_def, sub_pos, div_lt_one (by linarith)]; exact hpa.trans_le hden

/-- Antitonicity of `condTxSucProbFactor` in buffer active probability `a`. -/
theorem condTxSucProbFactor_antitone_a {theta r alpha p a₁ a₂ : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (ha : a₁ ≤ a₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    condTxSucProbFactor theta r alpha p a₂ x ≤ condTxSucProbFactor theta r alpha p a₁ x := by
  rw [condTxSucProbFactor_def, condTxSucProbFactor_def, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hp0) (by positivity)

/-- Antitonicity of `condTxSucProbFactor` in ALOHA access probability `p`. -/
theorem condTxSucProbFactor_antitone_p {theta r alpha p₁ p₂ a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (ha0 : 0 ≤ a) (hp : p₁ ≤ p₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    condTxSucProbFactor theta r alpha p₂ a x ≤ condTxSucProbFactor theta r alpha p₁ a x := by
  rw [condTxSucProbFactor_def, condTxSucProbFactor_def, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp ha0) (by positivity)

/-- Finite-interferer conditional transmission success probability over `S : Finset ι`. -/
def condTxSucProbFinset {ι : Type*} (theta r alpha rho p : ℝ) (S : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (a : ι → ℝ) : ℝ :=
  Real.exp (-(theta * r ^ alpha / rho)) * ∏ j ∈ S, condTxSucProbFactor theta r alpha p (a j) (X j)

/-- Defining equation for `condTxSucProbFinset`. -/
theorem condTxSucProbFinset_def {ι : Type*} (theta r alpha rho p : ℝ) (S : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (a : ι → ℝ) :
    condTxSucProbFinset theta r alpha rho p S X a =
      Real.exp (-(theta * r ^ alpha / rho)) *
        ∏ j ∈ S, condTxSucProbFactor theta r alpha p (a j) (X j) := (rfl)

/-- Applied formula for `condTxSucProbFinset`. -/
@[simp]
theorem condTxSucProbFinset_apply {ι : Type*} (theta r alpha rho p : ℝ) (S : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (a : ι → ℝ) :
    condTxSucProbFinset theta r alpha rho p S X a =
      Real.exp (-(theta * r ^ alpha / rho)) *
        ∏ j ∈ S, condTxSucProbFactor theta r alpha p (a j) (X j) := (rfl)

/-- Upper bound `condTxSucProbFinset ≤ 1`. -/
theorem condTxSucProbFinset_le_one {ι : Type*} {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) {a : ι → ℝ}
    (ha0 : ∀ j ∈ S, 0 ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1) :
    condTxSucProbFinset theta r alpha rho p S X a ≤ 1 := by
  have hnn : ∀ j ∈ S, 0 ≤ condTxSucProbFactor theta r alpha p (a j) (X j) := fun j hj ↦
    condTxSucProbFactor_nonneg htheta hr hp1 (ha0 j hj) (ha1 j hj) (X j)
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Finset.prod_le_one₀ hnn fun j hj ↦ condTxSucProbFactor_le_one htheta hr hp0 (ha0 j hj) (X j))
    (Finset.prod_nonneg hnn) zero_le_one).trans (by norm_num)

/-- Positivity `0 < condTxSucProbFinset` when all interferers are nonzero. -/
theorem condTxSucProbFinset_pos {ι : Type*} {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp1 : p ≤ 1)
    (S : Finset ι) {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j ∈ S, X j ≠ 0)
    {a : ι → ℝ} (ha0 : ∀ j ∈ S, 0 ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1) :
    0 < condTxSucProbFinset theta r alpha rho p S X a :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun j hj ↦
    condTxSucProbFactor_pos_of_ne_zero htheta hr hp1 (ha0 j hj) (ha1 j hj) (hX j hj))

/-- Antitonicity of `condTxSucProbFinset` in `a`. -/
theorem condTxSucProbFinset_antitone_a {ι : Type*} {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) {a₁ a₂ : ι → ℝ}
    (ha₂0 : ∀ j ∈ S, 0 ≤ a₂ j) (ha₂1 : ∀ j ∈ S, a₂ j ≤ 1) (ha : ∀ j ∈ S, a₁ j ≤ a₂ j) :
    condTxSucProbFinset theta r alpha rho p S X a₂ ≤
      condTxSucProbFinset theta r alpha rho p S X a₁ :=
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun j hj ↦ condTxSucProbFactor_nonneg htheta hr hp1 (ha₂0 j hj) (ha₂1 j hj) (X j))
    (fun j hj ↦ condTxSucProbFactor_antitone_a htheta hr hp0 (ha j hj) (X j)))
    (Real.exp_pos _).le

/-- Antitonicity of `condTxSucProbFinset` in `p`. -/
theorem condTxSucProbFinset_antitone_p {ι : Type*} {theta r alpha rho p₁ p₂ : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp₂1 : p₂ ≤ 1) (hp : p₁ ≤ p₂)
    (S : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) {a : ι → ℝ}
    (ha0 : ∀ j ∈ S, 0 ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1) :
    condTxSucProbFinset theta r alpha rho p₂ S X a ≤
      condTxSucProbFinset theta r alpha rho p₁ S X a :=
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun j hj ↦ condTxSucProbFactor_nonneg htheta hr hp₂1 (ha0 j hj) (ha1 j hj) (X j))
    (fun j hj ↦ condTxSucProbFactor_antitone_p htheta hr (ha0 j hj) hp (X j)))
    (Real.exp_pos _).le

/-- Countable-network infinite-product conditional transmission success probability. -/
def condTxSucProbSeq (theta r alpha rho p : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin 2))
    (a : ℕ → ℝ) : ℝ :=
  Real.exp (-(theta * r ^ alpha / rho)) *
    ∏' j : ℕ, condTxSucProbFactor theta r alpha p (a j) (X j)

/-- Defining equation for `condTxSucProbSeq`. -/
theorem condTxSucProbSeq_def (theta r alpha rho p : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) (a : ℕ → ℝ) : condTxSucProbSeq theta r alpha rho p X a =
    Real.exp (-(theta * r ^ alpha / rho)) *
      ∏' j : ℕ, condTxSucProbFactor theta r alpha p (a j) (X j) := (rfl)

/-- Applied formula for `condTxSucProbSeq`. -/
@[simp]
theorem condTxSucProbSeq_apply (theta r alpha rho p : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) (a : ℕ → ℝ) : condTxSucProbSeq theta r alpha rho p X a =
    Real.exp (-(theta * r ^ alpha / rho)) *
      ∏' j : ℕ, condTxSucProbFactor theta r alpha p (a j) (X j) := (rfl)

private lemma one_sub_condTxSucProbFactor_le {theta r alpha p a : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 ≤ p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ∧
      p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤ theta * r ^ alpha * ‖x‖ ^ (-alpha) := by
  have hrp : 0 < theta * r ^ alpha := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  have hq_pos : 0 < ‖x‖ ^ alpha / (theta * r ^ alpha) :=
    div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) alpha) hrp
  refine ⟨div_nonneg (mul_nonneg hp0 ha0) (by linarith), ?_⟩
  calc p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))
      ≤ 1 / (‖x‖ ^ alpha / (theta * r ^ alpha)) := div_le_div₀ zero_le_one
        ((mul_le_mul hp1 ha1 ha0 zero_le_one).trans (by norm_num)) hq_pos (by linarith)
    _ = theta * r ^ alpha * ‖x‖ ^ (-alpha) := by
        rw [Real.rpow_neg (norm_nonneg x), one_div, inv_div, div_eq_mul_inv]

private lemma summable_log_condTxSucProbFactor {theta r alpha p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    (Summable fun j : ℕ ↦ p * a j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))) ∧
      Summable fun j : ℕ ↦ Real.log (condTxSucProbFactor theta r alpha p (a j) (X j)) := by
  have hg_sum : Summable fun j : ℕ ↦ p * a j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ (one_sub_condTxSucProbFactor_le htheta hr hp0 hp1 (ha0 j) (ha1 j) (hX j)).1)
      (fun j ↦ (one_sub_condTxSucProbFactor_le htheta hr hp0 hp1 (ha0 j) (ha1 j) (hX j)).2)
      (hsum.mul_left (theta * r ^ alpha))
  exact ⟨hg_sum, by simpa only [condTxSucProbFactor_def, sub_eq_add_neg] using
    Real.summable_log_one_add_of_summable hg_sum.neg⟩

/-- Multipliability criterion: if `∑' j, ‖X j‖ ^ (-α)` converges (`X j ≠ 0`, `p, a j ∈ [0, 1]`),
then the infinite product in `condTxSucProbSeq` converges unconditionally. -/
theorem multipliable_condTxSucProbFactor_of_summable {theta r alpha p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    Multipliable fun j : ℕ ↦ condTxSucProbFactor theta r alpha p (a j) (X j) := by
  obtain ⟨hg_sum, _⟩ := summable_log_condTxSucProbFactor htheta hr hp0 hp1 hX ha0 ha1 hsum
  simpa only [condTxSucProbFactor_def] using multipliable_one_sub_of_summable
    (hg_sum.congr fun j ↦ (Real.norm_of_nonneg
      (one_sub_condTxSucProbFactor_le htheta hr hp0 hp1 (ha0 j) (ha1 j) (hX j)).1).symm)

/-- Strict positivity `0 < condTxSucProbSeq` under summable path-loss weights. -/
theorem condTxSucProbSeq_pos {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    0 < condTxSucProbSeq theta r alpha rho p X a := by
  rw [condTxSucProbSeq_def, ← Real.rexp_tsum_eq_tprod
    (fun j ↦ condTxSucProbFactor_pos_of_ne_zero htheta hr hp1 (ha0 j) (ha1 j) (hX j))
    (summable_log_condTxSucProbFactor htheta hr hp0 hp1 hX ha0 ha1 hsum).2]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma tprod_nonneg_le_one {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    0 ≤ ∏' j : ℕ, f j ∧ ∏' j : ℕ, f j ≤ 1 := by
  by_cases hm : Multipliable f
  · exact ⟨ge_of_tendsto hm.hasProd
        (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦ hf0 j),
      le_of_tendsto hm.hasProd
        (Eventually.of_forall fun _ ↦ Finset.prod_le_one₀ (fun j _ ↦ hf0 j) (fun j _ ↦ hf1 j))⟩
  · rw [tprod_eq_one_of_not_multipliable hm]; exact ⟨zero_le_one, le_rfl⟩

/-- Upper bound `condTxSucProbSeq ≤ 1`. -/
theorem condTxSucProbSeq_le_one {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    condTxSucProbSeq theta r alpha rho p X a ≤ 1 := by
  have hprod := tprod_nonneg_le_one
    (fun j ↦ condTxSucProbFactor_nonneg (alpha := alpha) htheta hr hp1 (ha0 j) (ha1 j) (X j))
    (fun j ↦ condTxSucProbFactor_le_one (alpha := alpha) htheta hr hp0 (ha0 j) (X j))
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    hprod.2 hprod.1 zero_le_one).trans (by norm_num)

/-- Antitonicity of `condTxSucProbSeq` in `a`. -/
theorem condTxSucProbSeq_antitone_a {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a₁ a₂ : ℕ → ℝ} (ha₁0 : ∀ j, 0 ≤ a₁ j) (ha₁1 : ∀ j, a₁ j ≤ 1)
    (ha₂0 : ∀ j, 0 ≤ a₂ j) (ha₂1 : ∀ j, a₂ j ≤ 1)
    (ha : ∀ j, a₁ j ≤ a₂ j) (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    condTxSucProbSeq theta r alpha rho p X a₂ ≤ condTxSucProbSeq theta r alpha rho p X a₁ :=
  mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto
    (multipliable_condTxSucProbFactor_of_summable htheta hr hp0 hp1 hX ha₂0 ha₂1 hsum).hasProd
    (multipliable_condTxSucProbFactor_of_summable htheta hr hp0 hp1 hX ha₁0 ha₁1 hsum).hasProd
    (Eventually.of_forall fun _ ↦ Finset.prod_le_prod₀
      (fun j _ ↦ condTxSucProbFactor_nonneg htheta hr hp1 (ha₂0 j) (ha₂1 j) (X j))
      (fun j _ ↦ condTxSucProbFactor_antitone_a htheta hr hp0 (ha j) (X j))))
    (Real.exp_pos _).le

/-- Antitonicity of `condTxSucProbSeq` in `p`. -/
theorem condTxSucProbSeq_antitone_p {theta r alpha rho p₁ p₂ : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp₁0 : 0 ≤ p₁) (hp₂1 : p₂ ≤ 1) (hp : p₁ ≤ p₂)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    condTxSucProbSeq theta r alpha rho p₂ X a ≤ condTxSucProbSeq theta r alpha rho p₁ X a :=
  mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto
    (multipliable_condTxSucProbFactor_of_summable htheta hr (hp₁0.trans hp) hp₂1 hX ha0 ha1
      hsum).hasProd
    (multipliable_condTxSucProbFactor_of_summable htheta hr hp₁0 (hp.trans hp₂1) hX ha0 ha1
      hsum).hasProd
    (Eventually.of_forall fun _ ↦ Finset.prod_le_prod₀
      (fun j _ ↦ condTxSucProbFactor_nonneg htheta hr hp₂1 (ha0 j) (ha1 j) (X j))
      (fun j _ ↦ condTxSucProbFactor_antitone_p htheta hr (ha0 j) hp (X j))))
    (Real.exp_pos _).le

/-- Point-measure conditional transmission success probability on `EuclideanSpace ℝ (Fin 2)`,
guarded via `ENNReal.expNeg` so non-positive factors or divergent interference sums vanish
cleanly rather than defaulting to `exp (-θ r^α / ρ)`. -/
def condTxSucProbMeasure (theta r alpha rho p : ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.exp (-(theta * r ^ alpha / rho)) *
    (ENNReal.expNeg
      (∫⁻ x,
        if condTxSucProbFactor theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) ∂ν) : ℝ)

/-- Defining equation for `condTxSucProbMeasure`. -/
theorem condTxSucProbMeasure_def (theta r alpha rho p : ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : condTxSucProbMeasure theta r alpha rho p a ν =
    Real.exp (-(theta * r ^ alpha / rho)) * (ENNReal.expNeg (∫⁻ x, if condTxSucProbFactor
      theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal
      (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) ∂ν) : ℝ) := (rfl)

/-- Applied formula for `condTxSucProbMeasure`. -/
@[simp]
theorem condTxSucProbMeasure_apply (theta r alpha rho p : ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : condTxSucProbMeasure theta r alpha rho p a ν =
    Real.exp (-(theta * r ^ alpha / rho)) * (ENNReal.expNeg (∫⁻ x, if condTxSucProbFactor
      theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal
      (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) ∂ν) : ℝ) := (rfl)

/-- Giry measurability of `ν ↦ condTxSucProbMeasure theta r alpha rho p a ν`. -/
@[fun_prop]
theorem measurable_condTxSucProbMeasure (theta r alpha rho p : ℝ)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : Measurable a) :
    Measurable (condTxSucProbMeasure theta r alpha rho p a) :=
  let hfac := measurable_condTxSucProbFactor theta r alpha p ha
  measurable_const.mul (NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
    (Measure.measurable_lintegral (Measurable.ite (measurableSet_le hfac measurable_const)
      measurable_const hfac.log.neg.ennreal_ofReal))))

/-- Nonnegativity `0 ≤ condTxSucProbMeasure`. -/
theorem condTxSucProbMeasure_nonneg (theta r alpha rho p : ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ condTxSucProbMeasure theta r alpha rho p a ν :=
  mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)

/-- Upper bound `condTxSucProbMeasure ≤ 1` when `0 < θ`, `0 < r`, `0 < ρ`. -/
theorem condTxSucProbMeasure_le_one {theta r alpha rho : ℝ} (p : ℝ)
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (a : EuclideanSpace ℝ (Fin 2) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    condTxSucProbMeasure theta r alpha rho p a ν ≤ 1 := by
  rw [condTxSucProbMeasure_def]
  have hsn : 0 ≤ theta * r ^ alpha / rho := by positivity
  have hexp : Real.exp (-(theta * r ^ alpha / rho)) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp hsn)
  have hlint : (ENNReal.expNeg (∫⁻ x,
      if condTxSucProbFactor theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x))
        ∂ν) : ℝ) ≤ 1 :=
    NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
  exact (mul_le_mul hexp hlint (NNReal.coe_nonneg _) zero_le_one).trans (by norm_num)

private lemma coe_expNeg_ofReal {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ) = Real.exp (-y) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

private lemma lintegral_condTxSucProbFactor_dirac {theta r alpha p : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < condTxSucProbFactor theta r alpha p (a x) x) :
    (∫⁻ y, (if condTxSucProbFactor theta r alpha p (a y) y ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a y) y)))
        ∂Measure.dirac x) =
      ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) := by
  rw [lintegral_dirac, ite_eq_right hpos.not_ge]

/-- Compatibility of `condTxSucProbMeasure` with finite point measures `∑ j ∈ S, dirac (X j)`. -/
theorem condTxSucProbMeasure_finsetSum_dirac {ι : Type*} {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p)
    (S : Finset ι) {X : ι → EuclideanSpace ℝ (Fin 2)} {a : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha0 : ∀ j ∈ S, 0 ≤ a (X j))
    (hpos : ∀ j ∈ S, 0 < condTxSucProbFactor theta r alpha p (a (X j)) (X j)) :
    condTxSucProbMeasure theta r alpha rho p a (∑ j ∈ S, Measure.dirac (X j)) =
      condTxSucProbFinset theta r alpha rho p S X (fun j ↦ a (X j)) := by
  classical
  rw [condTxSucProbMeasure_def, condTxSucProbFinset_def]; congr 1
  rw [lintegral_finsetSum_measure]
  have hneg_nn (j : ι) (hj : j ∈ S) :
      0 ≤ -Real.log (condTxSucProbFactor theta r alpha p (a (X j)) (X j)) :=
    neg_nonneg.mpr (Real.log_nonpos (hpos j hj).le
      (condTxSucProbFactor_le_one htheta hr hp0 (ha0 j hj) (X j)))
  rw [Finset.sum_congr rfl (fun j hj ↦ lintegral_condTxSucProbFactor_dirac (hpos j hj)),
    ← ENNReal.ofReal_sum_of_nonneg hneg_nn, coe_expNeg_ofReal (Finset.sum_nonneg hneg_nn),
    ← Finset.sum_neg_distrib]
  simp_rw [neg_neg, Real.exp_sum]; exact Finset.prod_congr rfl fun j hj ↦ Real.exp_log (hpos j hj)

/-- Compatibility of `condTxSucProbMeasure` with countable point measures `Measure.sum dirac`. -/
theorem condTxSucProbMeasure_sum_dirac {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha0 : ∀ j, 0 ≤ a (X j)) (ha1 : ∀ j, a (X j) ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    condTxSucProbMeasure theta r alpha rho p a (Measure.sum fun j ↦ Measure.dirac (X j)) =
      condTxSucProbSeq theta r alpha rho p X (fun j ↦ a (X j)) := by
  rw [condTxSucProbMeasure_def, condTxSucProbSeq_def]; congr 1; rw [lintegral_sum_measure]
  have hpos (j : ℕ) : 0 < condTxSucProbFactor theta r alpha p (a (X j)) (X j) :=
    condTxSucProbFactor_pos_of_ne_zero htheta hr hp1 (ha0 j) (ha1 j) (hX j)
  obtain ⟨_, hlog_sum⟩ := summable_log_condTxSucProbFactor htheta hr hp0 hp1 hX ha0 ha1 hsum
  have hneg_nn : ∀ j, 0 ≤ -Real.log (condTxSucProbFactor theta r alpha p (a (X j)) (X j)) :=
    fun j ↦ neg_nonneg.mpr (Real.log_nonpos (hpos j).le
      (condTxSucProbFactor_le_one htheta hr hp0 (ha0 j) (X j)))
  rw [tsum_congr (fun j ↦ lintegral_condTxSucProbFactor_dirac (hpos j)),
    ← ENNReal.ofReal_tsum_of_nonneg hneg_nn hlog_sum.neg,
    coe_expNeg_ofReal (tsum_nonneg hneg_nn), tsum_neg, neg_neg]
  exact Real.rexp_tsum_eq_tprod hpos hlog_sum

/-- Exponential-integral formula for `condTxSucProbMeasure` when `-log (factor)` is integrable. -/
theorem condTxSucProbMeasure_eq_exp_neg_integral {theta r alpha rho p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hp0 : 0 ≤ p)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (ha0 : ∀ x, 0 ≤ a x)
    (hpos : ∀ x, 0 < condTxSucProbFactor theta r alpha p (a x) x)
    (hint : Integrable (fun x ↦ -Real.log (condTxSucProbFactor theta r alpha p (a x) x)) ν) :
    condTxSucProbMeasure theta r alpha rho p a ν =
      Real.exp (-(theta * r ^ alpha / rho +
        ∫ x, -Real.log (condTxSucProbFactor theta r alpha p (a x) x) ∂ν)) := by
  rw [condTxSucProbMeasure_def, neg_add, Real.exp_add]; congr 1
  have heq : (fun x ↦ if condTxSucProbFactor theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x))) =
      fun x ↦ ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) :=
    funext fun x ↦ ite_eq_right (hpos x).not_ge
  have hnn : ∀ x, 0 ≤ -Real.log (condTxSucProbFactor theta r alpha p (a x) x) := fun x ↦
    neg_nonneg.mpr (Real.log_nonpos (hpos x).le
      (condTxSucProbFactor_le_one htheta hr hp0 (ha0 x) x))
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    coe_expNeg_ofReal (integral_nonneg hnn)]

/-- Giry measurability of `condAvgAoIFormula` composed with `condTxSucProbMeasure`. -/
@[fun_prop] theorem measurable_condAvgAoIFormula_comp_measure (xi theta r alpha rho p : ℝ)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : Measurable a) :
    Measurable fun ν ↦ condAvgAoIFormula xi p (condTxSucProbMeasure theta r alpha rho p a ν) := by
  simp only [condAvgAoIFormula_def]; fun_prop

/-- Giry measurability of `condPeakAoIFormula` composed with `condTxSucProbMeasure`. -/
@[fun_prop] theorem measurable_condPeakAoIFormula_comp_measure (xi theta r alpha rho p : ℝ)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : Measurable a) :
    Measurable fun ν ↦ condPeakAoIFormula xi p (condTxSucProbMeasure theta r alpha rho p a ν) := by
  simp only [condPeakAoIFormula_def]; fun_prop

/-! ### Exponential tail comparison and conditional success probability proofs -/

private lemma bernoulli_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {Ival : unitInterval} (hZ : HasLaw Z (bernoulliMeasure (1 : ℝ) 0 Ival) P) :
    ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1 := by
  refine (hZ.ae_iff (by measurability : Measurable fun z : ℝ ↦ z = 0 ∨ z = 1)).mpr ?_
  rw [ae_iff, show ({z : ℝ | ¬ (z = 0 ∨ z = 1)} : Set ℝ) = ({0, 1} : Set ℝ)ᶜ by ext z; simp,
    measure_compl (by simp) (measure_ne_top _ _), measure_univ,
    bernoulliMeasure_apply_of_mem_of_mem _ (by simp) (by simp) (by simp), tsub_self]

private lemma ae_triple_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H ζ ν : Ω → ℝ} {Iζ Iν : unitInterval} (hH : HasLaw H (expMeasure 1) P)
    (hζ : HasLaw ζ (bernoulliMeasure (1 : ℝ) 0 Iζ) P)
    (hν : HasLaw ν (bernoulliMeasure (1 : ℝ) 0 Iν) P) :
    ∀ᵐ ω ∂P, 0 ≤ H ω ∧ 0 ≤ ζ ω ∧ ζ ω ≤ 1 ∧ 0 ≤ ν ω ∧ ν ω ≤ 1 := by
  filter_upwards [ae_pos_of_hasLaw_expMeasure hH, bernoulli_ae_zero_or_one hζ,
    bernoulli_ae_zero_or_one hν] with ω h1 h2 h3
  have hb : ∀ z : ℝ, z = 0 ∨ z = 1 → 0 ≤ z ∧ z ≤ 1 := by rintro z (rfl | rfl) <;> norm_num
  exact ⟨h1.le, (hb _ h2).1, (hb _ h2).2, (hb _ h3).1, (hb _ h3).2⟩

private lemma aemeasurable_option_elim {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℝ} {H ζ ν : ι → Ω → ℝ} (hh₀ : AEMeasurable h₀ P)
    (hH : ∀ j, AEMeasurable (H j) P) (hζ : ∀ j, AEMeasurable (ζ j) P)
    (hν : ∀ j, AEMeasurable (ν j) P) :
    ∀ k : Option (ι ⊕ ι ⊕ ι), AEMeasurable (Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν))) P
  | none => hh₀ | some (Sum.inl j) => hH j
  | some (Sum.inr (Sum.inl j)) => hζ j | some (Sum.inr (Sum.inr j)) => hν j

/-- Strict-inequality exponential comparison identity: if `h₀ ~ expMeasure 1` is independent of
an a.e. nonnegative random variable `I`, then `P.real {ω | a * (I ω + b) < h₀ ω}` equals
`exp (-(a * b)) * ∫ ω, exp (-(a * I ω)) ∂P`. -/
theorem measureReal_exp_gt_mul_add_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h₀ I : Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hI_meas : AEMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (hind : IndepFun h₀ I P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.real {ω | a * (I ω + b) < h₀ ω} =
      Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : IsProbabilityMeasure P := hh₀.isProbabilityMeasure
  let h₀' := hh₀.aemeasurable.mk h₀; let I' := hI_meas.mk I
  have hh₀_ae := hh₀.aemeasurable.ae_eq_mk; have hI_ae := hI_meas.ae_eq_mk
  have : IsProbabilityMeasure (P.map I') :=
    (Measure.isProbabilityMeasure_map_iff hI_meas.measurable_mk.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (h₀' ω, I' ω)) ((expMeasure 1).prod (P.map I')) P :=
    (hind.congr hh₀_ae hI_ae).hasLaw_prod (hh₀.congr hh₀_ae.symm)
      (hasLaw_map hI_meas.measurable_mk.aemeasurable)
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 = a * (q.2 + b)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst
    (measurable_const.mul (measurable_snd.add measurable_const))
  have hnull' : P {ω | h₀' ω = a * (I' ω + b)} = 0 := by
    rw [show ({ω | h₀' ω = a * (I' ω + b)} : Set Ω) = (fun ω ↦ (h₀' ω, I' ω)) ⁻¹' E from rfl,
      ← Measure.map_apply (hh₀.aemeasurable.measurable_mk.prodMk hI_meas.measurable_mk) hE,
      hpair.map_eq, Measure.prod_apply_symm hE]
    simp [show ∀ y : ℝ, (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' E) = 0 from fun y ↦ by
      change (expMeasure 1) {a * (y + b)} = 0; simp]
  have hnull : P {ω | a * (I ω + b) = h₀ ω} = 0 :=
    (measure_congr (by
      filter_upwards [hh₀_ae, hI_ae] with ω hω₀ hωI
      dsimp only [h₀', I']; rw [← hω₀, ← hωI, eq_comm])).trans hnull'
  have hae_set : ({ω | a * (I ω + b) < h₀ ω} : Set Ω) =ᵐ[P] {ω | a * (I ω + b) ≤ h₀ ω} :=
    (show ∀ᵐ ω ∂P, a * (I ω + b) ≠ h₀ ω by simpa only [ae_iff, not_not] using hnull).mono
      fun _ hω ↦ by simp only [mem_ofPred_eq]; exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω⟩
  rw [measureReal_congr hae_set]
  exact measureReal_exp_ge_mul_add_of_indepFun hh₀ hI_meas hI_nn hind ha hb

/-- Single-interferer Laplace factor expectation: under mutual independence of `H ~ expMeasure 1`,
`ζ ~ Bernoulli(a)`, and `ν ~ Bernoulli(p)`, the exponential moment
`∫ ω, exp (-(θ * r^α * (H ω * ζ ω * ν ω * ‖x‖^(-α)))) ∂P` equals
`condTxSucProbFactor θ r α p a x`. -/
theorem integral_exp_neg_interferer_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {theta r alpha p a : ℝ} (htheta : 0 < theta) (hr : 0 < r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {H ζ ν : Ω → ℝ}
    (hH : HasLaw H (expMeasure 1) P)
    (hζ : HasLaw ζ (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one a)) P)
    (hν : HasLaw ν (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one p)) P)
    (hInd : iIndepFun ![H, ζ, ν] P) :
    ∫ ω, Real.exp (-(theta * r ^ alpha * (H ω * ζ ω * ν ω * ‖x‖ ^ (-alpha)))) ∂P =
      condTxSucProbFactor theta r alpha p a x := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μζ := bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one a)
  let μν := bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one p)
  let H' := hH.aemeasurable.mk H; let ζ' := hζ.aemeasurable.mk ζ; let ν' := hν.aemeasurable.mk ν
  have hInd' : iIndepFun ![H', ζ', ν'] P := hInd.congr fun k ↦ by
    fin_cases k <;> [exact hH.aemeasurable.ae_eq_mk;
      exact hζ.aemeasurable.ae_eq_mk; exact hν.aemeasurable.ae_eq_mk]
  have hH_ζν_ind : IndepFun H' (fun ω ↦ (ζ' ω, ν' ω)) P := by
    have h012 := (hInd'.indepFun_finset ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
      (by decide) (fun k ↦ by fin_cases k <;> [exact hH.aemeasurable.measurable_mk;
        exact hζ.aemeasurable.measurable_mk; exact hν.aemeasurable.measurable_mk])).comp
      (measurable_pi_apply (⟨0, by decide⟩ : ({0} : Finset (Fin 3))))
      ((measurable_pi_apply (⟨1, by decide⟩ : ({1, 2} : Finset (Fin 3)))).prodMk
        (measurable_pi_apply (⟨2, by decide⟩ : ({1, 2} : Finset (Fin 3)))))
    exact h012.congr (ae_of_all _ fun _ ↦ by simp) (ae_of_all _ fun _ ↦ by simp)
  have htrip_law : HasLaw (fun ω ↦ (H' ω, (ζ' ω, ν' ω))) ((expMeasure 1).prod (μζ.prod μν)) P :=
    hH_ζν_ind.hasLaw_prod (hH.congr hH.aemeasurable.ae_eq_mk.symm)
      ((hInd'.indepFun (by decide : (1 : Fin 3) ≠ 2)).hasLaw_prod
        (hζ.congr hζ.aemeasurable.ae_eq_mk.symm) (hν.congr hν.aemeasurable.ae_eq_mk.symm))
  let c : ℝ := theta * r ^ alpha * ‖x‖ ^ (-alpha)
  have hc0 : 0 ≤ c := by positivity
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.exp (-(c * (q.1 * q.2.1 * q.2.2)))
  have hae_int : (fun ω ↦ Real.exp (-(theta * r ^ alpha *
      (H ω * ζ ω * ν ω * ‖x‖ ^ (-alpha))))) =ᵐ[P] fun ω ↦ G (H' ω, (ζ' ω, ν' ω)) := by
    filter_upwards [hH.aemeasurable.ae_eq_mk, hζ.aemeasurable.ae_eq_mk,
      hν.aemeasurable.ae_eq_mk] with ω h1 h2 h3
    dsimp only [G, c, H', ζ', ν']; rw [h1, h2, h3]; ring_nf
  rw [integral_congr_ae hae_int, ← integral_map (hH.aemeasurable.measurable_mk.prodMk
    (hζ.aemeasurable.measurable_mk.prodMk hν.aemeasurable.measurable_mk)).aemeasurable
    (by fun_prop : Measurable G).aestronglyMeasurable, htrip_law.map_eq]
  have hsupp (Ival : unitInterval) : ∀ᵐ z ∂bernoulliMeasure (1 : ℝ) 0 Ival, z = 0 ∨ z = 1 :=
    bernoulli_ae_zero_or_one (HasLaw.id : HasLaw id (bernoulliMeasure (1 : ℝ) 0 Ival) _)
  have hG_int : Integrable G ((expMeasure 1).prod (μζ.prod μν)) :=
    Integrable.of_bound (by fun_prop : Measurable G).aestronglyMeasurable 1 (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1),
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hsupp _)),
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hsupp _))]
        with q h1 h2 h3
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h2, h3, mul_nonneg hc0 h1.le])
  rw [integral_prod_symm G hG_int]
  have houter_congr : (fun p : ℝ × ℝ ↦ ∫ h : ℝ, G (h, p) ∂expMeasure 1) =ᵐ[μζ.prod μν]
      fun p : ℝ × ℝ ↦ if p.1 = 1 ∧ p.2 = 1 then (1 + c)⁻¹ else 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hsupp _),
      Measure.quasiMeasurePreserving_snd.ae (hsupp _)] with q h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [G, h1, h2]
    · simp [G, h1, h2]
    · simp [G, h1, h2]
    · simp only [h1, h2, and_self, ↓reduceIte]
      rw [show (fun h : ℝ ↦ G (h, q)) = fun h ↦ Real.exp ((-c) * h) from
        funext fun h ↦ by simp [G, h1, h2]]
      change mgf id (expMeasure 1) (-c) = (1 + c)⁻¹
      rw [mgf_id_expMeasure one_pos (by linarith : -c < 1), sub_neg_eq_add, one_div]
  have hif_int : Integrable (fun p : ℝ × ℝ ↦ if p.1 = 1 ∧ p.2 = 1 then (1 + c)⁻¹ else (1 : ℝ))
      (μζ.prod μν) := Integrable.of_bound (Measurable.ite
    ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const
    measurable_const).aestronglyMeasurable (max 1 (1 + c)⁻¹) (ae_of_all _ fun p ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact le_max_right _ _
      · rw [norm_one]; exact le_max_left _ _)
  rw [integral_congr_ae houter_congr, integral_prod _ hif_int]
  have h_nu (z : ℝ) : (∫ v : ℝ, (if z = 1 ∧ v = 1 then (1 + c)⁻¹ else (1 : ℝ)) ∂μν) =
      if z = 1 then p * (1 + c)⁻¹ + (1 - p) * 1 else 1 := by
    rw [integral_bernoulliMeasure 1 0 (projIcc 0 1 zero_le_one p)]
    simp only [coe_projIcc, min_eq_right hp1, max_eq_right hp0, smul_eq_mul]
    by_cases hz : z = 1 <;> simp [hz]
  simp_rw [h_nu]; rw [integral_bernoulliMeasure 1 0 (projIcc 0 1 zero_le_one a)]
  simp only [coe_projIcc, min_eq_right ha1, max_eq_right ha0, smul_eq_mul, ↓reduceIte, mul_one,
    show (0 : ℝ) ≠ 1 from zero_ne_one]
  have hnorm_pos : 0 < ‖x‖ ^ alpha := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) alpha
  have hrp : 0 < theta * r ^ alpha := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  rw [condTxSucProbFactor_def]; simp only [c, Real.rpow_neg (norm_nonneg x)]
  field_simp [(by positivity : 1 + theta * r ^ alpha * (‖x‖ ^ alpha)⁻¹ ≠ 0),
    (by positivity : 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) ≠ 0), hnorm_pos.ne', hrp.ne']; ring

private lemma iIndepFun_triple_of_option {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℝ} {H ζ ν : ι → Ω → ℝ}
    (hInd : iIndepFun (fun k ↦ Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν))) P) (j : ι) :
    iIndepFun ![H j, ζ j, ν j] P := by
  let g : Fin 3 → Option (ι ⊕ ι ⊕ ι) :=
    ![some (Sum.inl j), some (Sum.inr (Sum.inl j)), some (Sum.inr (Sum.inr j))]
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
  have hpre := hInd.precomp hg_inj
  rwa [show (fun k : Fin 3 ↦ Option.elim (g k) h₀ (Sum.elim H (Sum.elim ζ ν))) = ![H j, ζ j, ν j]
    from funext fun k ↦ by fin_cases k <;> rfl] at hpre

private lemma indepFun_none_of_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F' : Option (ι ⊕ ι ⊕ ι) → Ω → ℝ}
    (hF'_meas : ∀ k, Measurable (F' k)) (hInd' : iIndepFun F' P)
    {g : ((ι ⊕ ι ⊕ ι) → ℝ) → ℝ} (hg : Measurable g) :
    IndepFun (F' none) (fun ω ↦ g fun k ↦ F' (some k) ω) P := by
  let m : Option (ι ⊕ ι ⊕ ι) → MeasurableSpace Ω :=
    fun k ↦ MeasurableSpace.comap (F' k) inferInstance
  let m_sup : MeasurableSpace Ω := ⨆ k ∈ Set.range (some : ι ⊕ ι ⊕ ι → Option (ι ⊕ ι ⊕ ι)), m k
  have hdisj : Disjoint ({none} : Set (Option (ι ⊕ ι ⊕ ι))) (Set.range some) :=
    disjoint_left.mpr fun _ hx ⟨y, hy⟩ ↦
      absurd (mem_singleton_iff.mp hx ▸ hy) (Option.some_ne_none y)
  have hind_sup := indep_iSup_of_disjoint (fun k ↦ (hF'_meas k).comap_le)
    ((iIndepFun_iff_iIndep _ F' P).mp hInd') hdisj
  have hZ_meas : @Measurable Ω ((ι ⊕ ι ⊕ ι) → ℝ) m_sup _ fun ω k ↦ F' (some k) ω :=
    (@measurable_pi_iff Ω (ι ⊕ ι ⊕ ι) (fun _ ↦ ℝ) m_sup _ _).mpr fun k ↦
      measurable_iff_comap_le.mpr (le_biSup m (Set.mem_range_self k))
  exact ((IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hind_sup (le_biSup m (mem_singleton none)))
    (measurable_iff_comap_le.mp hZ_meas))).comp measurable_id hg

private lemma iIndepFun_tripleProd_of_option {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F' : Option (ι ⊕ ι ⊕ ι) → Ω → ℝ}
    (hF'_meas : ∀ k, Measurable (F' k)) (hInd' : iIndepFun F' P) (w : ι → ℝ) :
    iIndepFun (fun j : ι ↦ fun ω ↦
      F' (some (Sum.inl j)) ω * F' (some (Sum.inr (Sum.inl j))) ω *
        F' (some (Sum.inr (Sum.inr j))) ω * w j) P := by
  classical
  let B : ι → Finset (Option (ι ⊕ ι ⊕ ι)) := fun j ↦
    {some (Sum.inl j), some (Sum.inr (Sum.inl j)), some (Sum.inr (Sum.inr j))}
  have hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := fun i j hij ↦
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> simp_all
  exact (hInd'.finsets_comp (fun k ↦ (hF'_meas k).aemeasurable) B hdisj).comp (fun j u ↦
    u ⟨some (Sum.inl j), by simp [B]⟩ * u ⟨some (Sum.inr (Sum.inl j)), by simp [B]⟩ *
      u ⟨some (Sum.inr (Sum.inr j)), by simp [B]⟩ * w j) fun j ↦ by fun_prop

private lemma integral_exp_neg_finset_of_option {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {theta r alpha p : ℝ} (htheta : 0 < theta)
    (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι)
    {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j ∈ S, X j ≠ 0) {a : ι → ℝ}
    (ha0 : ∀ j ∈ S, 0 ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1) {h₀ : Ω → ℝ} {H ζ ν : ι → Ω → ℝ}
    {F' : Option (ι ⊕ ι ⊕ ι) → Ω → ℝ} (hF'_meas : ∀ k, Measurable (F' k))
    (hF_ae : ∀ k, Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν)) =ᵐ[P] F' k)
    (hInd : iIndepFun (fun k ↦ Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν))) P)
    (hH : ∀ j ∈ S, HasLaw (H j) (expMeasure 1) P)
    (hζ : ∀ j ∈ S, HasLaw (ζ j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one (a j))) P)
    (hν : ∀ j ∈ S, HasLaw (ν j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one p)) P) :
    ∫ ω, Real.exp (-(theta * r ^ alpha *
        ∑ j ∈ S, H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha))) ∂P =
      ∏ j ∈ S, condTxSucProbFactor theta r alpha p (a j) (X j) := by
  let Y : ι → Ω → ℝ := fun j ω ↦ H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha)
  have hY_ae (j : ι) : Y j =ᵐ[P] fun ω ↦ F' (some (Sum.inl j)) ω *
      F' (some (Sum.inr (Sum.inl j))) ω * F' (some (Sum.inr (Sum.inr j))) ω *
        ‖X j‖ ^ (-alpha) := by
    filter_upwards [hF_ae (some (Sum.inl j)), hF_ae (some (Sum.inr (Sum.inl j))),
      hF_ae (some (Sum.inr (Sum.inr j)))] with ω h1 h2 h3
    simp only [Y, Option.elim_some, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 ⊢; rw [h1, h2, h3]
  have hY_meas (j : ι) : AEMeasurable (Y j) P :=
    ((((hF'_meas _).mul (hF'_meas _)).mul (hF'_meas _)).mul measurable_const).aemeasurable.congr
      (hY_ae j).symm
  have hY_nn (j : S) : 0 ≤ᵐ[P] Y j.1 := (ae_triple_bounds (hH j.1 j.2) (hζ j.1 j.2)
    (hν j.1 j.2)).mono fun _ ⟨h1, h2, _, h3, _⟩ ↦
      mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS_ind : iIndepFun (fun j : S ↦ Y j.1) P :=
    ((iIndepFun_tripleProd_of_option hF'_meas (hInd.congr hF_ae)
      (fun j ↦ ‖X j‖ ^ (-alpha))).congr fun j ↦ (hY_ae j).symm).precomp Subtype.coe_injective
  rw [show (fun ω ↦ Real.exp (-(theta * r ^ alpha * ∑ j ∈ S, Y j ω))) =
      fun ω ↦ Real.exp (-(theta * r ^ alpha * ∑ j : S, Y j.1 ω)) from
      funext fun _ ↦ by congr 3; exact (Finset.sum_coe_sort S _).symm,
    hS_ind.integral_exp_neg_sum (fun j ↦ hY_meas j.1) hY_nn
      (mul_nonneg htheta.le (Real.rpow_nonneg hr.le alpha))]
  have hfac (j : S) : ∫ ω, Real.exp (-(theta * r ^ alpha * Y j.1 ω)) ∂P =
      condTxSucProbFactor theta r alpha p (a j.1) (X j.1) :=
    integral_exp_neg_interferer_factor htheta hr hp0 hp1 (ha0 j.1 j.2) (ha1 j.1 j.2)
      (hX j.1 j.2) (hH j.1 j.2) (hζ j.1 j.2) (hν j.1 j.2) (iIndepFun_triple_of_option hInd j.1)
  simp_rw [hfac]
  exact Finset.prod_coe_sort S fun j ↦ condTxSucProbFactor theta r alpha p (a j) (X j)

private lemma condTxSucProb_sinr_tail_bridge {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ptx r alpha sigmaSq theta : ℝ} (hptx : 0 < ptx) (hr : 0 < r)
    (hsigma : 0 < sigmaSq) (htheta : 0 < theta) {h₀ : Ω → ℝ} {H ζ ν : ι → Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P) {F' : Option (ι ⊕ ι ⊕ ι) → Ω → ℝ}
    (hF'_meas : ∀ k, Measurable (F' k))
    (hF_ae : ∀ k, Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν)) =ᵐ[P] F' k)
    (hInd : iIndepFun (fun k ↦ Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν))) P)
    {g : ((ι ⊕ ι ⊕ ι) → ℝ) → ℝ} (hg_meas : Measurable g)
    {I : Ω → ℝ} (hI_ae : I =ᵐ[P] fun ω ↦ g fun k ↦ F' (some k) ω) (hI_nn : 0 ≤ᵐ[P] I) :
    P.real {ω | theta < sinrValue ptx (h₀ ω) r alpha sigmaSq (I ω)} =
      Real.exp (-(theta * r ^ alpha / networkSnr ptx sigmaSq)) *
        ∫ ω, Real.exp (-(theta * r ^ alpha * I ω)) ∂P := by
  have hset_ae : ({ω | theta < sinrValue ptx (h₀ ω) r alpha sigmaSq (I ω)} : Set Ω) =ᵐ[P]
      {ω | theta * r ^ alpha * (I ω + (networkSnr ptx sigmaSq)⁻¹) < h₀ ω} :=
    hI_nn.mono fun _ hω ↦ theta_lt_sinrValue_iff hptx hr hsigma hω
  have hrho_pos : 0 < networkSnr ptx sigmaSq := by
    rw [networkSnr_apply]; exact div_pos hptx hsigma
  rw [measureReal_congr hset_ae, measureReal_exp_gt_mul_add_of_indepFun hh₀
    ((hg_meas.comp (measurable_pi_iff.mpr fun _ ↦ hF'_meas _)).aemeasurable.congr hI_ae.symm)
    hI_nn ((indepFun_none_of_comp hF'_meas (hInd.congr hF_ae) hg_meas).congr
      (hF_ae none).symm hI_ae.symm)
    (mul_nonneg htheta.le (Real.rpow_nonneg hr.le alpha)) (inv_nonneg.mpr hrho_pos.le),
    div_eq_mul_inv]

/-- **Finite-interferer conditional SINR tail formula**: under mutually independent unit-mean
Rayleigh fading `h₀, H_j ~ expMeasure 1`, independent buffer states `ζ_j ~ Bernoulli(a_j)`, and
independent ALOHA channel access `ν_j ~ Bernoulli(p)`, the conditional transmission success
probability `P.real {ω | θ < sinrValue ...}` equals `condTxSucProbFinset`. -/
theorem condTxSucProbFinset_eq_measureReal_sinrValue {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ptx r alpha sigmaSq theta p : ℝ}
    (hptx : 0 < ptx) (hr : 0 < r) (hsigma : 0 < sigmaSq) (htheta : 0 < theta)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j ∈ S, X j ≠ 0)
    {a : ι → ℝ} (ha0 : ∀ j ∈ S, 0 ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1)
    {h₀ : Ω → ℝ} {H ζ ν : ι → Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hH : ∀ j ∈ S, HasLaw (H j) (expMeasure 1) P)
    (hζ : ∀ j ∈ S, HasLaw (ζ j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one (a j))) P)
    (hν : ∀ j ∈ S, HasLaw (ν j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one p)) P)
    (hInd : iIndepFun (fun k : Option (↥S ⊕ ↥S ⊕ ↥S) ↦ Option.elim k h₀
      (Sum.elim (fun j ↦ H j.1) (Sum.elim (fun j ↦ ζ j.1) (fun j ↦ ν j.1)))) P) :
    P.real {ω | theta < sinrValue ptx (h₀ ω) r alpha sigmaSq
        (∑ j ∈ S, H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha))} =
      condTxSucProbFinset theta r alpha (networkSnr ptx sigmaSq) p S X a := by
  let F : Option (↥S ⊕ ↥S ⊕ ↥S) → Ω → ℝ := fun k ↦
    Option.elim k h₀ (Sum.elim (fun j ↦ H j.1) (Sum.elim (fun j ↦ ζ j.1) (fun j ↦ ν j.1)))
  have hFm : ∀ k, AEMeasurable (F k) P := aemeasurable_option_elim hh₀.aemeasurable
    (fun j ↦ (hH j.1 j.2).aemeasurable) (fun j ↦ (hζ j.1 j.2).aemeasurable)
    (fun j ↦ (hν j.1 j.2).aemeasurable)
  let F' := fun k ↦ (hFm k).mk (F k)
  have hF'_meas : ∀ k, Measurable (F' k) := fun k ↦ (hFm k).measurable_mk
  have hF_ae : ∀ k, F k =ᵐ[P] F' k := fun k ↦ (hFm k).ae_eq_mk
  let g : ((↥S ⊕ ↥S ⊕ ↥S) → ℝ) → ℝ := fun u ↦ ∑ j : S,
    u (Sum.inl j) * u (Sum.inr (Sum.inl j)) * u (Sum.inr (Sum.inr j)) * ‖X j.1‖ ^ (-alpha)
  have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ ↦ by fun_prop
  let I : Ω → ℝ := fun ω ↦ ∑ j ∈ S, H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha)
  have hY_ae (j : S) : (fun ω ↦ H j.1 ω * ζ j.1 ω * ν j.1 ω * ‖X j.1‖ ^ (-alpha)) =ᵐ[P]
      fun ω ↦ F' (some (Sum.inl j)) ω * F' (some (Sum.inr (Sum.inl j))) ω *
        F' (some (Sum.inr (Sum.inr j))) ω * ‖X j.1‖ ^ (-alpha) := by
    filter_upwards [hF_ae (some (Sum.inl j)), hF_ae (some (Sum.inr (Sum.inl j))),
      hF_ae (some (Sum.inr (Sum.inr j)))] with ω h1 h2 h3
    simp only [F, Option.elim_some, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3; rw [h1, h2, h3]
  have hI_ae : I =ᵐ[P] fun ω ↦ g fun k ↦ F' (some k) ω :=
    (ae_all_iff.mpr hY_ae).mono fun _ hω ↦ (Finset.sum_coe_sort S _).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ hω j)
  have hY_nn (j : S) : 0 ≤ᵐ[P] fun ω ↦ H j.1 ω * ζ j.1 ω * ν j.1 ω * ‖X j.1‖ ^ (-alpha) :=
    (ae_triple_bounds (hH j.1 j.2) (hζ j.1 j.2) (hν j.1 j.2)).mono fun _ ⟨h1, h2, _, h3, _⟩ ↦
      mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [condTxSucProb_sinr_tail_bridge hptx hr hsigma htheta hh₀ hF'_meas hF_ae hInd hg_meas hI_ae
    ((ae_all_iff.mpr hY_nn).mono fun _ hω ↦ Finset.sum_nonneg fun j hj ↦ hω ⟨j, hj⟩),
    condTxSucProbFinset_def]
  congr 1
  rw [show (fun ω ↦ Real.exp (-(theta * r ^ alpha * I ω))) = fun ω ↦ Real.exp
      (-(theta * r ^ alpha * ∑ j ∈ (Finset.univ : Finset S),
        H j.1 ω * ζ j.1 ω * ν j.1 ω * ‖X j.1‖ ^ (-alpha))) from
      funext fun _ ↦ by congr 3; exact (Finset.sum_coe_sort S _).symm,
    integral_exp_neg_finset_of_option htheta hr hp0 hp1 (Finset.univ : Finset S)
      (fun j _ ↦ hX j.1 j.2) (fun j _ ↦ ha0 j.1 j.2) (fun j _ ↦ ha1 j.1 j.2)
      hF'_meas hF_ae hInd (fun j _ ↦ hH j.1 j.2) (fun j _ ↦ hζ j.1 j.2) (fun j _ ↦ hν j.1 j.2)]
  exact Finset.prod_coe_sort S fun j ↦ condTxSucProbFactor theta r alpha p (a j) (X j)

/-- **Countable-network conditional SINR tail formula**: for a countable sequence of interferers
`X : ℕ → EuclideanSpace ℝ (Fin 2)` with `X j ≠ 0` and `Summable (fun j ↦ ‖X j‖ ^ (-α))`, under
mutually independent unit-mean Rayleigh fading, buffer states, and ALOHA channel access,
`P.real {ω | θ < sinrValue ... (∑' j, ...)}` equals `condTxSucProbSeq`. -/
theorem condTxSucProbSeq_eq_measureReal_sinrValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ptx r alpha sigmaSq theta p : ℝ}
    (hptx : 0 < ptx) (hr : 0 < r) (hsigma : 0 < sigmaSq) (htheta : 0 < theta)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha))
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    {h₀ : Ω → ℝ} {H ζ ν : ℕ → Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hH : ∀ j, HasLaw (H j) (expMeasure 1) P)
    (hζ : ∀ j, HasLaw (ζ j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one (a j))) P)
    (hν : ∀ j, HasLaw (ν j) (bernoulliMeasure (1 : ℝ) 0 (projIcc 0 1 zero_le_one p)) P)
    (hInd : iIndepFun (fun k : Option (ℕ ⊕ ℕ ⊕ ℕ) ↦ Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν)))
      P) :
    P.real {ω | theta < sinrValue ptx (h₀ ω) r alpha sigmaSq
        (∑' j : ℕ, H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha))} =
      condTxSucProbSeq theta r alpha (networkSnr ptx sigmaSq) p X a := by
  let F : Option (ℕ ⊕ ℕ ⊕ ℕ) → Ω → ℝ := fun k ↦ Option.elim k h₀ (Sum.elim H (Sum.elim ζ ν))
  have hFm : ∀ k, AEMeasurable (F k) P := aemeasurable_option_elim hh₀.aemeasurable
    (fun j ↦ (hH j).aemeasurable) (fun j ↦ (hζ j).aemeasurable) (fun j ↦ (hν j).aemeasurable)
  let F' := fun k ↦ (hFm k).mk (F k)
  have hF'_meas : ∀ k, Measurable (F' k) := fun k ↦ (hFm k).measurable_mk
  have hF_ae : ∀ k, F k =ᵐ[P] F' k := fun k ↦ (hFm k).ae_eq_mk
  let Y : ℕ → Ω → ℝ := fun j ω ↦ H j ω * ζ j ω * ν j ω * ‖X j‖ ^ (-alpha)
  let Y' : ℕ → Ω → ℝ := fun j ω ↦ F' (some (Sum.inl j)) ω *
    F' (some (Sum.inr (Sum.inl j))) ω * F' (some (Sum.inr (Sum.inr j))) ω * ‖X j‖ ^ (-alpha)
  let Y'' : ℕ → Ω → ℝ := fun j ω ↦ max (Y' j ω) 0
  have hY_ae (j : ℕ) : Y j =ᵐ[P] Y' j := by
    filter_upwards [hF_ae (some (Sum.inl j)), hF_ae (some (Sum.inr (Sum.inl j))),
      hF_ae (some (Sum.inr (Sum.inr j)))] with ω h1 h2 h3
    simp only [Y, Y', F, Option.elim_some, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hY_nn (j : ℕ) : 0 ≤ᵐ[P] Y j := (ae_triple_bounds (hH j) (hζ j) (hν j)).mono
    fun _ ⟨h1, h2, _, h3, _⟩ ↦
      mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (Real.rpow_nonneg (norm_nonneg _) _)
  have hY_ae'' (j : ℕ) : Y j =ᵐ[P] Y'' j := by
    filter_upwards [hY_ae j, hY_nn j] with ω h1 h2
    rw [h1] at h2; exact h1.trans (max_eq_left h2).symm
  have hY''_meas (j : ℕ) : Measurable (Y'' j) :=
    ((((hF'_meas _).mul (hF'_meas _)).mul (hF'_meas _)).mul measurable_const).max measurable_const
  let g : ((ℕ ⊕ ℕ ⊕ ℕ) → ℝ) → ℝ := fun u ↦ (∑' j : ℕ, ENNReal.ofReal (max (u (Sum.inl j) *
    u (Sum.inr (Sum.inl j)) * u (Sum.inr (Sum.inr j)) * ‖X j‖ ^ (-alpha)) 0)).toReal
  have hg_meas : Measurable g := (Measurable.tsum fun j ↦
    (((((measurable_pi_apply (Sum.inl j)).mul (measurable_pi_apply (Sum.inr (Sum.inl j)))).mul
      (measurable_pi_apply (Sum.inr (Sum.inr j)))).mul measurable_const).max
      measurable_const).ennreal_ofReal).ennreal_toReal
  let I : Ω → ℝ := fun ω ↦ ∑' j : ℕ, Y j ω
  let I'' : Ω → ℝ := fun ω ↦ g fun k ↦ F' (some k) ω
  have hlint_lt : ∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (Y'' j ω) ∂P < ∞ := by
    rw [lintegral_tsum fun j ↦ (hY''_meas j).ennreal_ofReal.aemeasurable]
    have hterm (j : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (Y'' j ω) ∂P ≤ ENNReal.ofReal (‖X j‖ ^ (-alpha)) := by
      have hH1 : ∫ ω, H j ω ∂P = 1 := by
        rw [(hH j).integral_eq, integral_id_expMeasure one_pos, inv_one]
      have hae_le : (fun ω ↦ ENNReal.ofReal (Y'' j ω)) ≤ᵐ[P]
          fun ω ↦ ENNReal.ofReal (‖X j‖ ^ (-alpha)) * ENNReal.ofReal (H j ω) := by
        filter_upwards [hY_ae'' j, ae_triple_bounds (hH j) (hζ j) (hν j)]
          with ω hYω ⟨hH0, _, hζ1, hν0, hν1⟩
        rw [← hYω, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hζ1 hH0) hν1 hν0 (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)) (by rw [mul_one, mul_one, mul_comm]))
      refine (lintegral_mono_ae hae_le).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_of_integral_eq_one hH1) ((ae_pos_of_hasLaw_expMeasure (hH j)).mono
          fun _ h ↦ h.le), hH1, ENNReal.ofReal_one, mul_one]
    exact (tsum_le_tsum hterm).trans_lt hsum.tsum_ofReal_lt_top
  have hae_data : ∀ᵐ ω ∂P, I ω = I'' ω ∧ 0 ≤ I ω ∧ Summable fun j ↦ Y j ω := by
    filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hY''_meas j).ennreal_ofReal) hlint_lt.ne,
      ae_all_iff.mpr hY_ae''] with ω hω_lt hω_eq
    let fω : ℕ → ℝ≥0 := fun j ↦ ⟨Y'' j ω, le_max_right _ _⟩
    have heq_s : (∑' j : ℕ, (fω j : ℝ≥0∞)) = ∑' j : ℕ, ENNReal.ofReal (Y'' j ω) :=
      tsum_congr fun j ↦ (ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _)).symm
    have hsum'' : Summable fun j ↦ Y'' j ω :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (heq_s ▸ hω_lt.ne)
    have hI_eq : I ω = I'' ω := by
      simp only [I, I'', g]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hsum'',
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_right _ _)]
      exact tsum_congr hω_eq
    exact ⟨hI_eq, hI_eq ▸ ENNReal.toReal_nonneg, hsum''.congr fun j ↦ (hω_eq j).symm⟩
  rw [condTxSucProb_sinr_tail_bridge hptx hr hsigma htheta hh₀ hF'_meas hF_ae hInd hg_meas
    (hae_data.mono fun _ h ↦ h.1) (hae_data.mono fun _ h ↦ h.2.1), condTxSucProbSeq_def]
  congr 1
  let g_n : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-(theta * r ^ alpha * ∑ j ∈ Finset.range n, Y j ω))
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g_n n) P := by
    have hsm_ae :
        (fun ω ↦ Real.exp (-(theta * r ^ alpha * ∑ j ∈ Finset.range n, Y' j ω))) =ᵐ[P]
          g_n n := (ae_all_iff.mpr hY_ae).mono fun _ hω ↦ by
      simp only [g_n]; congr 3; exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm
    exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (((hF'_meas _).mul
      (hF'_meas _)).mul (hF'_meas _)).mul measurable_const)).neg.exp).aestronglyMeasurable.congr
      hsm_ae
  have hg_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖g_n n ω‖ ≤ (1 : ℝ) := (ae_all_iff.mpr hY_nn).mono fun _ hω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg htheta.le (Real.rpow_nonneg hr.le alpha))
      (Finset.sum_nonneg fun j _ ↦ hω j)
  have htend_lhs := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas
    (integrable_const (1 : ℝ)) hg_bd (hae_data.mono fun _ ⟨_, _, hsumY⟩ ↦
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hsumY.hasSum.tendsto_sum_nat).neg)
  have hlhs_eq (n : ℕ) :
      ∫ ω, g_n n ω ∂P = ∏ j ∈ Finset.range n, condTxSucProbFactor theta r alpha p (a j) (X j) :=
    integral_exp_neg_finset_of_option htheta hr hp0 hp1 (Finset.range n)
      (fun j _ ↦ hX j) (fun j _ ↦ ha0 j) (fun j _ ↦ ha1 j) hF'_meas hF_ae hInd
      (fun j _ ↦ hH j) (fun j _ ↦ hζ j) (fun j _ ↦ hν j)
  have hm := multipliable_condTxSucProbFactor_of_summable htheta hr hp0 hp1 hX ha0 ha1 hsum
  exact tendsto_nhds_unique htend_lhs
    (by simp_rw [hlhs_eq]; exact hm.hasProd_iff_tendsto_nat.mp hm.hasProd)

/-- **Almost-sure finiteness of planar Rayleigh PPP interference (`2 < α`)**: for a marked
homogeneous planar PPP `M` with spatial density `lam ≥ 0` and unit-mean exponential fading marks
`expMeasure 1`, the aggregate power-law shot noise `planarPowerLawShotNoise M α ω` is `P`-a.s.
finite. -/
theorem ae_planarPowerLawShotNoise_lt_top_of_rayleigh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam alpha : ℝ}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (expMeasure 1)))
    (hlam : 0 ≤ lam) (halpha : 2 < alpha) :
    ∀ᵐ ω ∂P, planarPowerLawShotNoise M alpha ω < ∞ := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hint_pow : Integrable (fun h : ℝ ↦ h ^ (2 / alpha)) (expMeasure 1) :=
    (integrable_rpow_expMeasure_iff one_pos (2 / alpha)).mpr
      (by linarith [div_pos two_pos (by linarith : 0 < alpha)])
  have hae : (fun h : ℝ ↦ max h 0 ^ (2 / alpha)) =ᵐ[expMeasure 1] fun h : ℝ ↦ h ^ (2 / alpha) :=
    (ae_pos_expMeasure 1).mono fun _ hh ↦ by dsimp only; rw [max_eq_left hh.le]
  exact hM.ae_planarPowerLawShotNoise_lt_top hlam halpha (hint_pow.congr hae.symm)

private lemma integrable_log_one_add_rpow_euclideanTwo {c alpha : ℝ} (hc : 0 < c)
    (halpha : 2 < alpha) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + c * ‖x‖ ^ (-alpha))) volume := by
  refine (integrable_comp_norm_euclideanTwo
    (f := fun t : ℝ ↦ Real.log (1 + c * t ^ (-alpha)))).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t ht ↦
    if h : t ≤ 1 then Or.inl ⟨ht, h⟩ else Or.inr (lt_of_not_ge h)
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t • Real.log (1 + c * t ^ (-alpha))) volume :=
    (measurable_id.mul ((measurable_const.add
      (measurable_const.mul (measurable_id.pow_const (-alpha)))).log)).aestronglyMeasurable
  have hnorm (t : ℝ) (ht : 0 < t) :
      ‖t • Real.log (1 + c * t ^ (-alpha))‖ = t * Real.log (1 + c * t ^ (-alpha)) := by
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ht.le
      (Real.log_nonneg (by linarith [mul_nonneg hc.le (Real.rpow_nonneg ht.le (-alpha))])))]
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · have hcont : Continuous fun t : ℝ ↦ Real.log (1 + c) * t - alpha * (t * Real.log t) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hm.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun t ⟨ht0, ht1⟩ ↦ ?_
    rw [hnorm t ht0]
    have h1_le := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith : -alpha ≤ 0)
    have hlog_le : Real.log (1 + c * t ^ (-alpha)) ≤ Real.log (1 + c) - alpha * Real.log t :=
      (Real.log_le_log (by positivity) (show 1 + c * t ^ (-alpha) ≤ (1 + c) * t ^ (-alpha) by
        linarith [h1_le, one_add_mul c (t ^ (-alpha))])).trans_eq (by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht0 _).ne',
            Real.log_rpow ht0 (-alpha)]; ring)
    calc t * Real.log (1 + c * t ^ (-alpha))
        ≤ t * (Real.log (1 + c) - alpha * Real.log t) := mul_le_mul_of_nonneg_left hlog_le ht0.le
      _ = Real.log (1 + c) * t - alpha * (t * Real.log t) := by ring
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - alpha < -1) one_pos).const_mul
      c).mono' hm.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; refine ae_of_all _ fun t (ht : 1 < t) ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht; rw [hnorm t ht0]
    calc t * Real.log (1 + c * t ^ (-alpha))
        ≤ t * (c * t ^ (-alpha)) := mul_le_mul_of_nonneg_left (by
          simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c * t ^ (-alpha)))
          ht0.le
      _ = c * t ^ (1 - alpha) := by rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one]; ring

/-- **Almost-sure positivity of `condTxSucProbMeasure` under planar PPP (`2 < α`)**: for a
homogeneous planar PPP `N` of intensity `ENNReal.ofReal lam • volume` (`2 < α`), parameters
`0 < θ, r, ρ` and `p ≤ 1`, and measurable `a : ℝ² → [0, 1]`, the conditional transmission success
probability `condTxSucProbMeasure theta r alpha rho p a (N ω)` is `P`-a.s. strictly positive. -/
theorem ae_condTxSucProbMeasure_pos_of_ppp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam theta r alpha rho p : ℝ}
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hp1 : p ≤ 1)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha_meas : Measurable a)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) :
    ∀ᵐ ω ∂P, 0 < condTxSucProbMeasure theta r alpha rho p a (N ω) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    if condTxSucProbFactor theta r alpha p (a x) x ≤ 0 then (⊤ : ℝ≥0∞)
    else ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x))
  have hfac := measurable_condTxSucProbFactor theta r alpha p ha_meas
  have hg_meas : Measurable g := Measurable.ite (measurableSet_le hfac measurable_const)
    measurable_const hfac.log.neg.ennreal_ofReal
  let c : ℝ := theta * r ^ alpha
  have hc : 0 < c := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  have hg_le : g ≤ᵐ[volume] fun x ↦ ENNReal.ofReal (Real.log (1 + c * ‖x‖ ^ (-alpha))) := by
    filter_upwards [show ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ≠ 0 by rw [ae_iff]; simp]
      with x (hx : x ≠ 0)
    have hpos :=
      condTxSucProbFactor_pos_of_ne_zero (alpha := alpha) htheta hr hp1 (ha0 x) (ha1 x) hx
    rw [show g x = ENNReal.ofReal (-Real.log (condTxSucProbFactor theta r alpha p (a x) x)) from
      ite_eq_right hpos.not_ge]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_pos : 0 < ‖x‖ ^ alpha := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) alpha
    have hlow_le : (1 + c * ‖x‖ ^ (-alpha))⁻¹ ≤ condTxSucProbFactor theta r alpha p (a x) x := by
      have hdiv_le := div_le_div_of_nonneg_right
        ((mul_le_mul hp1 (ha1 x) (ha0 x) zero_le_one).trans (by norm_num) : p * a x ≤ 1)
        (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ alpha / c)
      have hid : 1 - 1 / (1 + ‖x‖ ^ alpha / c) = (1 + c * ‖x‖ ^ (-alpha))⁻¹ := by
        rw [Real.rpow_neg (norm_nonneg x)]; field_simp [hc.ne', hnorm_pos.ne']; ring
      rw [condTxSucProbFactor_def]; linarith [hdiv_le, hid]
    calc -Real.log (condTxSucProbFactor theta r alpha p (a x) x)
        ≤ -Real.log ((1 + c * ‖x‖ ^ (-alpha))⁻¹) :=
          neg_le_neg (Real.log_le_log (by positivity) hlow_le)
      _ = Real.log (1 + c * ‖x‖ ^ (-alpha)) := by rw [Real.log_inv, neg_neg]
  have hlint_lt : ∫⁻ ω, ∫⁻ x, g x ∂N ω ∂P < ∞ := by
    rw [hN.lintegral_lintegral_eq hg_meas, lintegral_smul_measure, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_ae hg_le).trans_lt ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_log_one_add_rpow_euclideanTwo hc halpha) (ae_of_all _ fun x ↦
        Real.log_nonneg (le_add_of_nonneg_right
          (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg x) _))))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top ((Measure.measurable_lintegral hg_meas).comp hN.measurable)
    hlint_lt.ne] with ω hω
  rw [condTxSucProbMeasure_def]
  exact mul_pos (Real.exp_pos _) (NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr hω.ne)))

end Papers.arxiv_2109_08825
