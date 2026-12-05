module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.TimeIntegral

/-!
# Constructive Continuous Switching OU Diffusion (Subsection 4.1)

Constructive pathwise and strong $L^2$ Itô-SDE formalization on `ReLDSpace d` of the continuous
two-chain replica-exchange Langevin switching diffusion with harmonic energy `harmonicEnergy d`
and clipped swap rate `clippedSwapRate` from Subsection 4.1 of Lin–Wang–Zhang
(`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* **Poisson arrival and mark measurability**: `reLDArrival_le_iff_of_pos`,
  `measurableSet_reLDArrival_le`, `measurableSet_reLDArrival_lt`, `isStoppingTime_reLDArrival`,
  `measurable_reLDMark_ite_le`, `measurable_min_reLDArrival`.
* **Pathwise integration-by-parts OU trajectories & switching states**: `ibpPrim`, `ibpPrim_def`,
  `ibpPrim_zero`, `isStronglyProgressive_ibpPrim`, `ouPathFromState`, `ouPathFromState_def`,
  `switchJumpState`, `switchJumpState_zero`, `switchJumpState_succ`, `ouPathSeq`, `ouPathSeq_def`,
  `ouPath`, `ouPath_zero`, `ouPath_eq_of_pos_le`, `ouPath_eq_of_mem_Ioc`,
  `natFind_arrival_eq_of_mem_Ioc`, `natFind_arrival_spec_Ioc`, `contSwitchState`,
  `contSwitchState_zero`, `contSwitchState_eq_of_mem_Ioc`,
  `measurableSet_reLDArrival_le_switchJumpState`, `stronglyAdapted_contSwitchState`.
* **Predictable diffusion coefficient & global strong SDE solution**: `exists_contSwitchIndPred`,
  `contDiffColPred`, `contDiffColPred_def`, `isStronglyPredictable_contDiffColPred`,
  `brownianIntegrable_contDiffColPred`, `contDiffColPred_ae_eq`, `contSwitchingBeta`,
  `contSwitchingBeta_def`, `isLinearItoSDESolution_contSwitchingBeta`,
  `isVectorMultiItoProcess_contSwitchingBeta`, `memLp_sSup_norm_contSwitchingBeta`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, lines 337–354).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Poisson Arrival Times and Marks under `reLDFiltration` -/

section PoissonArrivals

/-- Equivalence between `reLDArrival r m ω ≤ t` and the unscaled arrival inequality when
`0 < r`. -/
theorem reLDArrival_le_iff_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ≥0)
    (ω : ReLDSpace d) :
    reLDArrival r m ω ≤ t ↔
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) m ω.2 : ℝ) ≤ r * (t : ℝ) := by
  rw [reLDArrival_of_pos hr]
  have hcoe : (arrival (fun k (x : ReLDSpace d) ↦ x.2.1 k) m ω : ℝ) =
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) m ω.2 : ℝ) := by
    rw [arrival_def, arrival_def]
  rw [← NNReal.coe_le_coe, NNReal.coe_div, Real.coe_toNNReal r hr.le, div_le_iff₀ hr, mul_comm,
    hcoe]

private lemma measurable_clockMark_obs {d : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Measurable[reLDFiltration d r t] (fun ω : ReLDSpace d ↦
      (decide (reLDArrival r (k + 1) ω ≤ s),
        if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0)) := by
  let g : ClockMarkSpace → Bool × ℝ := fun tv ↦
    (decide ((arrival (fun j (x : ClockMarkSpace) ↦ x.1 j) (k + 1) tv : ℝ) ≤ r * (s : ℝ)),
      if (arrival (fun j (x : ClockMarkSpace) ↦ x.1 j) (k + 1) tv : ℝ) ≤ r * (s : ℝ) then
        tv.2.1 k
      else 0)
  have hg : Measurable[clockFiltration r t] g := (comap_measurable g).mono (by
    rw [clockFiltration_apply]; exact le_iSup_of_le k (le_iSup_of_le ⟨s, hst⟩ le_rfl)) le_rfl
  have hobs : Measurable[reLDFiltration d r t] (fun ω : ReLDSpace d ↦ g ω.2) :=
    (hg.comp (comap_measurable Prod.snd)).mono (by rw [reLDFiltration_apply]; exact le_sup_right)
      le_rfl
  rw [show (fun ω : ReLDSpace d ↦ (decide (reLDArrival r (k + 1) ω ≤ s),
      if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0)) = fun ω ↦ g ω.2 by
    ext ω <;> simp [g, reLDArrival_le_iff_of_pos hr]]
  exact hobs

/-- For `s ≤ t` and `0 < r`, the sublevel event `{reLDArrival r m ≤ s}` is
`reLDFiltration d r t`-measurable. -/
theorem measurableSet_reLDArrival_le {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSet[reLDFiltration d r t] {ω : ReLDSpace d | reLDArrival r m ω ≤ s} := by
  cases m with
  | zero => simp [reLDArrival_zero]
  | succ k =>
    have hpre : {ω : ReLDSpace d | reLDArrival r (k + 1) ω ≤ s} =
        (fun ω ↦ (decide (reLDArrival r (k + 1) ω ≤ s),
          if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0).1) ⁻¹' {true} := by
      ext ω; simp
    rw [hpre]
    exact (measurable_fst.comp (measurable_clockMark_obs hr k hst)) (measurableSet_singleton true)

/-- For `s ≤ t` and `0 < r`, the strict sublevel event `{reLDArrival r m < s}` is
`reLDFiltration d r t`-measurable. -/
theorem measurableSet_reLDArrival_lt {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSet[reLDFiltration d r t] {ω : ReLDSpace d | reLDArrival r m ω < s} := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
    let q (n : ℕ) : ℝ≥0 := s * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have hq_le (n : ℕ) : q n ≤ t :=
      (mul_le_of_le_one_right zero_le ((div_le_one (by positivity)).mpr le_self_add)).trans hst
    have heq : {ω : ReLDSpace d | reLDArrival r m ω < s} =
        ⋃ n : ℕ, {ω : ReLDSpace d | reLDArrival r m ω ≤ q n} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - (reLDArrival r m ω : ℝ) / s by
          rw [sub_pos, div_lt_one (NNReal.coe_pos.mpr hs_pos)]; exact NNReal.coe_lt_coe.mpr hlt)
        refine ⟨n, ?_⟩
        rw [← NNReal.coe_le_coe]
        push_cast [q]
        rw [← div_le_iff₀' (NNReal.coe_pos.mpr hs_pos)]
        have hsum : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
          have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hnz]; ring
        linarith
      · rintro ⟨n, hn⟩
        exact hn.trans_lt ((mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ≥0))) hs_pos).trans_eq (mul_one s))
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_reLDArrival_le hr m (hq_le n)

/-- Each Poisson arrival time `reLDArrival r m` is a stopping time for `reLDFiltration d r` when
`0 < r`. -/
theorem isStoppingTime_reLDArrival (d : ℕ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IsStoppingTime (reLDFiltration d r) (fun ω ↦ (reLDArrival r m ω : WithTop ℝ≥0)) :=
  fun _ ↦ by simpa only [WithTop.coe_le_coe] using measurableSet_reLDArrival_le hr m le_rfl

/-- For `s ≤ t` and `0 < r`, the revealed thinning mark
`1_{reLDArrival r (k + 1) ≤ s} * reLDMark k` is `reLDFiltration d r t`-measurable. -/
theorem measurable_reLDMark_ite_le {d : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[reLDFiltration d r t]
      (fun ω : ReLDSpace d ↦ if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0) :=
  measurable_snd.comp (measurable_clockMark_obs hr k hst)

/-- For `0 < r`, the capped arrival `min (reLDArrival r m ω) t` is
`reLDFiltration d r t`-measurable. -/
theorem measurable_min_reLDArrival {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ≥0) :
    Measurable[reLDFiltration d r t] (fun ω : ReLDSpace d ↦ min (reLDArrival r m ω) t) := by
  refine measurable_of_Iic fun u ↦ ?_
  by_cases hut : t ≤ u
  · rw [show (fun ω : ReLDSpace d ↦ min (reLDArrival r m ω) t) ⁻¹' Set.Iic u = Set.univ by
      ext ω; simp [min_le_of_right_le hut]]
    exact MeasurableSet.univ
  · push Not at hut
    rw [show (fun ω : ReLDSpace d ↦ min (reLDArrival r m ω) t) ⁻¹' Set.Iic u =
        {ω : ReLDSpace d | reLDArrival r m ω ≤ u} by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim id fun htu ↦ absurd htu hut.not_ge, Or.inl⟩]
    exact measurableSet_reLDArrival_le hr m hut.le

end PoissonArrivals

/-! ### 2. Pathwise Integration-by-Parts Primitives and Switching States -/

section PathwiseTrajectories

/-- Pathwise integration-by-parts primitive $\int_0^t e^s dW_s = e^t W_t - \int_0^t e^s W_s ds$
for coordinate Brownian motion `reLDBrownian d j`. -/
def ibpPrim {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) : ℝ :=
  Real.exp (t : ℝ) * reLDBrownian d j t ω -
    ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * reLDBrownian d j s ω ∂nnvolume

/-- Definitional unfolding of `ibpPrim`. -/
theorem ibpPrim_def {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) :
    ibpPrim j t ω =
      Real.exp (t : ℝ) * reLDBrownian d j t ω -
        ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * reLDBrownian d j s ω ∂nnvolume := by rfl

/-- At `t = 0`, `ibpPrim j 0 ω = 0`. -/
@[simp]
theorem ibpPrim_zero {d : ℕ} (j : Fin 2 × Fin d) (ω : ReLDSpace d) : ibpPrim j 0 ω = 0 := by
  simp [ibpPrim_def]

/-- `ibpPrim j` is strongly progressive relative to `reLDFiltration d r`. -/
theorem isStronglyProgressive_ibpPrim (d : ℕ) (r : ℝ) (j : Fin 2 × Fin d) :
    IsStronglyProgressive (reLDFiltration d r) (ibpPrim j) := by
  have hexp_ad : StronglyAdapted (reLDFiltration d r)
      (fun t ω ↦ Real.exp (t : ℝ) * reLDBrownian d j t ω) := fun t ↦
    (((isFilteredIndepPreBrownian_reLD d r).2.2.1 j t).stronglyMeasurable).const_mul _
  have hprog1 : IsStronglyProgressive (reLDFiltration d r)
      (fun t ω ↦ Real.exp (t : ℝ) * reLDBrownian d j t ω) :=
    hexp_ad.isStronglyProgressive_of_continuous fun ω ↦
      (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_reLDBrownian d j ω)
  have hprog2 := hprog1.integral_Ioc nnvolume 0
  intro t; exact (hprog1 t).sub (hprog2 t)

/-- Pathwise integration-by-parts Ornstein–Uhlenbeck trajectory evaluated on `[0, S_{k+1}]` given
a sequence of discrete switching states `z : ℕ → Fin 2`. -/
def ouPathFromState {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (z : ℕ → Fin 2) (k : ℕ) (t : ℝ≥0) (ω : ReLDSpace d) :
    EuclideanSpace ℝ (Fin 2 × Fin d) :=
  let a (m : ℕ) : ℝ≥0 := min t (reLDArrival r m ω)
  let b (m : ℕ) : ℝ≥0 := if m < k then min t (reLDArrival r (m + 1) ω) else t
  Real.exp (-(t : ℝ)) • (β₀ + ∑ m ∈ Finset.range (k + 1), ∑ j : Fin 2 × Fin d,
    (ibpPrim j (b m) ω - ibpPrim j (a m) ω) • twoChainDiffCol d τ₁ τ₂ (z m) j)

/-- Definitional unfolding of `ouPathFromState`. -/
theorem ouPathFromState_def {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (z : ℕ → Fin 2) (k : ℕ) (t : ℝ≥0) (ω : ReLDSpace d) :
    ouPathFromState τ₁ τ₂ r β₀ z k t ω =
      Real.exp (-(t : ℝ)) • (β₀ + ∑ m ∈ Finset.range (k + 1), ∑ j : Fin 2 × Fin d,
        (ibpPrim j (if m < k then min t (reLDArrival r (m + 1) ω) else t) ω -
          ibpPrim j (min t (reLDArrival r m ω)) ω) • twoChainDiffCol d τ₁ τ₂ (z m) j) := by
  rfl

/-- Recursive jump state `z_k ∈ {0, 1}` of the continuous replica-exchange switching diffusion at
arrival `reLDArrival r k ω`, starting at `z_0 = 0` and flipping whenever `reLDMark k ≤ S_clip`. -/
def switchJumpState {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) : Fin 2 :=
  match k with
  | 0 => 0
  | k + 1 =>
    let zPrevFn : ℕ → Fin 2 := fun m ↦
      if _hm : m ≤ k then switchJumpState τ₁ τ₂ r β₀ m ω else 0
    let βk := ouPathFromState τ₁ τ₂ r β₀ zPrevFn k (reLDArrival r (k + 1) ω) ω
    let zPrev := switchJumpState τ₁ τ₂ r β₀ k ω
    if reLDMark k ω ≤ clippedSwapRate (harmonicEnergy d) τ₁ τ₂
        (twoChainSplit₀ βk) (twoChainSplit₁ βk) then
      1 - zPrev
    else zPrev
termination_by k

/-- `k`-th interval Ornstein–Uhlenbeck trajectory `βseq k t ω` defined via the pathwise
integration-by-parts formula on `[0, S_{k+1}]`. -/
def ouPathSeq {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  ouPathFromState τ₁ τ₂ r β₀ (fun m ↦ switchJumpState τ₁ τ₂ r β₀ m ω) k t ω

/-- Definitional unfolding of `ouPathSeq`. -/
theorem ouPathSeq_def {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (t : ℝ≥0) (ω : ReLDSpace d) :
    ouPathSeq τ₁ τ₂ r β₀ k t ω =
      ouPathFromState τ₁ τ₂ r β₀ (fun m ↦ switchJumpState τ₁ τ₂ r β₀ m ω) k t ω := by rfl

/-- Initial continuous switching regime `switchJumpState ... 0 = 0`. -/
@[simp]
theorem switchJumpState_zero {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) : switchJumpState τ₁ τ₂ r β₀ 0 ω = 0 := by simp [switchJumpState]

/-- Recursive update of `switchJumpState` at arrival `k + 1`. -/
theorem switchJumpState_succ {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    switchJumpState τ₁ τ₂ r β₀ (k + 1) ω =
      let βk := ouPathSeq τ₁ τ₂ r β₀ k (reLDArrival r (k + 1) ω) ω
      let zPrev := switchJumpState τ₁ τ₂ r β₀ k ω
      if reLDMark k ω ≤ clippedSwapRate (harmonicEnergy d) τ₁ τ₂
          (twoChainSplit₀ βk) (twoChainSplit₁ βk) then
        1 - zPrev
      else zPrev := by
  rw [switchJumpState]
  have heq : ouPathFromState τ₁ τ₂ r β₀
      (fun m ↦ if _hm : m ≤ k then switchJumpState τ₁ τ₂ r β₀ m ω else 0)
      k (reLDArrival r (k + 1) ω) ω =
      ouPathSeq τ₁ τ₂ r β₀ k (reLDArrival r (k + 1) ω) ω := by
    simp only [ouPathSeq_def, ouPathFromState_def]
    congr 2
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)]
  rw [heq]

/-- Global pathwise IBP OU trajectory `ouPath`: equals `β₀` at `t = 0` and `ouPathSeq m t ω` on
each Poisson interarrival interval `(reLDArrival r m ω, reLDArrival r (m + 1) ω]`. -/
def ouPath {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) := by
  classical
  exact if h : 0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω then
    ouPathSeq τ₁ τ₂ r β₀ (Nat.find h.2.2) t ω
  else β₀

/-- At `t = 0`, `ouPath` equals `β₀`. -/
@[simp]
theorem ouPath_zero {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) : ouPath τ₁ τ₂ r β₀ 0 ω = β₀ := by simp [ouPath]

/-- On `(0, ∞)` whenever `t` precedes some Poisson arrival `reLDArrival r (n + 1) ω`, `ouPath`
equals `ouPathSeq` at `Nat.find hex`. -/
theorem ouPath_eq_of_pos_le {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {t : ℝ≥0} (ht : 0 < t) {ω : ReLDSpace d}
    (hex : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω) :
    ouPath τ₁ τ₂ r β₀ t ω = ouPathSeq τ₁ τ₂ r β₀ (Nat.find hex) t ω := by
  have hcond : 0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω := ⟨hr, ht, hex⟩
  rw [ouPath, dite_eq_left hcond]

/-- Active left-continuous switching regime `contSwitchState` taking value `0` at `t = 0` and
`switchJumpState τ₁ τ₂ r β₀ m ω` on `(reLDArrival r m ω, reLDArrival r (m + 1) ω]`. -/
def contSwitchState {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) : Fin 2 := by
  classical
  exact if h : 0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω then
    switchJumpState τ₁ τ₂ r β₀ (Nat.find h.2.2) ω
  else 0

/-- Identification of the `Nat.find` arrival interval index on
`(reLDArrival r m, reLDArrival r (m + 1)]`. -/
theorem natFind_arrival_eq_of_mem_Ioc {d : ℕ} {r : ℝ} {t : ℝ≥0} {ω : ReLDSpace d} {m : ℕ}
    (ht : reLDArrival r m ω < t) (hm1 : t ≤ reLDArrival r (m + 1) ω) :
    Nat.find (⟨m, hm1⟩ : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω) = m := by
  classical
  refine le_antisymm (Nat.find_le hm1) ?_
  by_contra hlt; push Not at hlt
  exact ht.not_ge ((Nat.find_spec (⟨m, hm1⟩ : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω)).trans
    (monotone_reLDArrival r ω hlt))

/-- Bracketing specification of `Nat.find` for `0 < t` and
`hex : ∃ n, t ≤ reLDArrival r (n + 1) ω`. -/
theorem natFind_arrival_spec_Ioc {d : ℕ} {r : ℝ} {t : ℝ≥0} (ht : 0 < t)
    {ω : ReLDSpace d} (hex : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω) :
    reLDArrival r (Nat.find hex) ω < t ∧ t ≤ reLDArrival r (Nat.find hex + 1) ω := by
  classical
  refine ⟨?_, Nat.find_spec hex⟩
  cases hfind : Nat.find hex with
  | zero => simpa [reLDArrival_zero] using ht
  | succ j => exact lt_of_not_ge (Nat.find_min hex (by omega))

/-- On `(reLDArrival r m ω, reLDArrival r (m + 1) ω]`, `ouPath` equals `ouPathSeq ... m t ω`. -/
theorem ouPath_eq_of_mem_Ioc {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {t : ℝ≥0} {ω : ReLDSpace d} {m : ℕ}
    (hm0 : reLDArrival r m ω < t) (hm1 : t ≤ reLDArrival r (m + 1) ω) :
    ouPath τ₁ τ₂ r β₀ t ω = ouPathSeq τ₁ τ₂ r β₀ m t ω := by
  rw [ouPath_eq_of_pos_le τ₁ τ₂ hr β₀ (zero_le.trans_lt hm0) ⟨m, hm1⟩,
    natFind_arrival_eq_of_mem_Ioc hm0 hm1]

/-- At `t = 0`, `contSwitchState` equals `0`. -/
@[simp]
theorem contSwitchState_zero {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) : contSwitchState τ₁ τ₂ r β₀ 0 ω = 0 := by simp [contSwitchState]

/-- On `(reLDArrival r m ω, reLDArrival r (m + 1) ω]`, `contSwitchState` equals
`switchJumpState ... m ω`. -/
theorem contSwitchState_eq_of_mem_Ioc {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {t : ℝ≥0} {ω : ReLDSpace d} {m : ℕ}
    (hm0 : reLDArrival r m ω < t) (hm1 : t ≤ reLDArrival r (m + 1) ω) :
    contSwitchState τ₁ τ₂ r β₀ t ω = switchJumpState τ₁ τ₂ r β₀ m ω := by
  have hcond : 0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω :=
    ⟨hr, zero_le.trans_lt hm0, ⟨m, hm1⟩⟩
  rw [contSwitchState, dite_eq_left hcond]
  congr 1
  exact natFind_arrival_eq_of_mem_Ioc hm0 hm1

private lemma measurable_ouPathFromState_ite {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (t : ℝ≥0)
    (z : ℕ → ReLDSpace d → Fin 2) (hz : ∀ m ≤ k, Measurable[reLDFiltration d r t] (z m))
    (τ : ReLDSpace d → ℝ≥0) (hτ_m : Measurable[reLDFiltration d r t] τ)
    (hτ_le : ∀ ω, τ ω ≤ t) :
    Measurable[reLDFiltration d r t]
      (fun ω ↦ ouPathFromState τ₁ τ₂ r β₀ (fun m ↦ z m ω) k (τ ω) ω) := by
  let _ : MeasurableSpace (ReLDSpace d) := reLDFiltration d r t
  have hprog (j : Fin 2 × Fin d) := isStronglyProgressive_ibpPrim d r j t
  have hibp (j : Fin 2 × Fin d) {u : ReLDSpace d → ℝ≥0}
      (hu_m : Measurable[reLDFiltration d r t] u) (hu_le : ∀ ω, u ω ≤ t) :
      Measurable[reLDFiltration d r t] (fun ω ↦ ibpPrim j (u ω) ω) :=
    ((hprog j).comp_measurable ((hu_m.subtype_mk (h := hu_le)).prodMk measurable_id)).measurable
  simp_rw [ouPathFromState_def]
  refine ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.comp hτ_m).smul
    (measurable_const.add (Finset.measurable_fun_sum _ fun m hm ↦
      Finset.measurable_fun_sum _ fun j _ ↦ ?_))
  have ha_m' : Measurable[reLDFiltration d r t]
      (fun ω ↦ min (τ ω) (min (reLDArrival r m ω) t)) :=
    hτ_m.min (measurable_min_reLDArrival hr m t)
  have hb_m' : Measurable[reLDFiltration d r t]
      (fun ω ↦ if m < k then min (τ ω) (min (reLDArrival r (m + 1) ω) t) else τ ω) := by
    split_ifs <;> [exact hτ_m.min (measurable_min_reLDArrival hr (m + 1) t); exact hτ_m]
  have hibp_b : Measurable[reLDFiltration d r t]
      (fun ω ↦ ibpPrim j (if m < k then min (τ ω) (reLDArrival r (m + 1) ω) else τ ω) ω) := by
    rw [show (fun ω ↦ ibpPrim j
        (if m < k then min (τ ω) (reLDArrival r (m + 1) ω) else τ ω) ω) =
        fun ω ↦ ibpPrim j
          (if m < k then min (τ ω) (min (reLDArrival r (m + 1) ω) t) else τ ω) ω by
      funext ω
      split_ifs
      · simp only [min_comm (reLDArrival r (m + 1) ω) t, ← min_assoc, min_eq_left (hτ_le ω)]
      · rfl]
    exact hibp j hb_m' fun ω ↦ by
      split_ifs <;> [exact (min_le_left _ _).trans (hτ_le ω); exact hτ_le ω]
  have hibp_a : Measurable[reLDFiltration d r t]
      (fun ω ↦ ibpPrim j (min (τ ω) (reLDArrival r m ω)) ω) := by
    rw [show (fun ω ↦ ibpPrim j (min (τ ω) (reLDArrival r m ω)) ω) =
        fun ω ↦ ibpPrim j (min (τ ω) (min (reLDArrival r m ω) t)) ω by
      funext ω
      simp only [min_comm (reLDArrival r m ω) t, ← min_assoc, min_eq_left (hτ_le ω)]]
    exact hibp j ha_m' fun ω ↦ (min_le_left _ _).trans (hτ_le ω)
  have hcol : Measurable[reLDFiltration d r t] (fun ω ↦ twoChainDiffCol d τ₁ τ₂ (z m ω) j) :=
    (measurable_of_countable (f := fun u : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ u j)).comp
      (hz m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  exact (hibp_b.sub hibp_a).smul hcol

private lemma continuous_clippedSwapRate_twoChain {d : ℕ} (τ₁ τ₂ : ℝ) :
    Continuous (fun β : EuclideanSpace ℝ (Fin 2 × Fin d) ↦
      clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)) := by
  have h0 : Continuous (twoChainSplit₀ (d := d)) := by
    rw [show (twoChainSplit₀ (d := d)) = fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (0, j) by
      funext β; exact twoChainSplit₀_def β]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_apply (0, j)).comp (PiLp.continuous_ofLp 2 _))
  have h1 : Continuous (twoChainSplit₁ (d := d)) := by
    rw [show (twoChainSplit₁ (d := d)) = fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (1, j) by
      funext β; exact twoChainSplit₁_def β]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_apply (1, j)).comp (PiLp.continuous_ofLp 2 _))
  have hU : Continuous (harmonicEnergy d) := by
    rw [show harmonicEnergy d = fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 by
      funext x; rw [harmonicEnergy_def]]
    exact continuous_const.mul (continuous_norm.pow 2)
  simp_rw [clippedSwapRate_def, swapRate_def]
  exact continuous_const.min (Real.continuous_exp.comp
    (continuous_const.mul ((hU.comp h0).sub (hU.comp h1))))

private lemma measurable_switchJumpState_ite_le {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (t : ℝ≥0) :
    ∀ m ≤ k, Measurable[reLDFiltration d r t]
      (fun ω : ReLDSpace d ↦
        if reLDArrival r m ω ≤ t then switchJumpState τ₁ τ₂ r β₀ m ω else 0) := by
  induction k with
  | zero =>
    intro m hm; obtain rfl := Nat.le_zero.mp hm
    simp only [switchJumpState_zero, ite_self]; exact measurable_const
  | succ k ih =>
    intro m hm
    rcases Nat.le_succ_iff.mp hm with hmk | rfl
    · exact ih m hmk
    · let _ : MeasurableSpace (ReLDSpace d) := reLDFiltration d r t
      let zTrunc (j : ℕ) (ω : ReLDSpace d) : Fin 2 :=
        if reLDArrival r j ω ≤ t then switchJumpState τ₁ τ₂ r β₀ j ω else 0
      let τk (ω : ReLDSpace d) : ℝ≥0 := min (reLDArrival r (k + 1) ω) t
      have hβ_m := measurable_ouPathFromState_ite τ₁ τ₂ hr β₀ k t zTrunc ih τk
        (measurable_min_reLDArrival hr (k + 1) t) fun _ ↦ min_le_right _ _
      have hcond_m := measurableSet_le
        (measurable_reLDMark_ite_le (d := d) hr k le_rfl (t := t))
        ((continuous_clippedSwapRate_twoChain (d := d) τ₁ τ₂).measurable.comp hβ_m)
      have hprev_m := ih k le_rfl
      rw [show (fun ω : ReLDSpace d ↦
          if reLDArrival r (k + 1) ω ≤ t then switchJumpState τ₁ τ₂ r β₀ (k + 1) ω else 0) =
          fun ω ↦ if reLDArrival r (k + 1) ω ≤ t then
            if (if reLDArrival r (k + 1) ω ≤ t then reLDMark k ω else 0) ≤
                clippedSwapRate (harmonicEnergy d) τ₁ τ₂
                  (twoChainSplit₀
                    (ouPathFromState τ₁ τ₂ r β₀ (fun j ↦ zTrunc j ω) k (τk ω) ω))
                  (twoChainSplit₁
                    (ouPathFromState τ₁ τ₂ r β₀ (fun j ↦ zTrunc j ω) k (τk ω) ω))
            then 1 - zTrunc k ω else zTrunc k ω else 0 by
        funext ω
        by_cases hle : reLDArrival r (k + 1) ω ≤ t
        · have hmk (j : ℕ) (hj : j ≤ k) : reLDArrival r j ω ≤ t :=
            (monotone_reLDArrival r ω (Nat.le_succ_of_le hj)).trans hle
          have hβ_eq : ouPathFromState τ₁ τ₂ r β₀ (fun j ↦ zTrunc j ω) k (τk ω) ω =
              ouPathSeq τ₁ τ₂ r β₀ k (reLDArrival r (k + 1) ω) ω := by
            simp only [ouPathSeq_def, ouPathFromState_def, τk, min_eq_left hle]
            congr 2
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [zTrunc, hmk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          simp only [hle, ↓reduceIte, switchJumpState_succ, zTrunc, hmk k le_rfl, hβ_eq]
        · simp [hle]]
      exact Measurable.ite (measurableSet_reLDArrival_le hr (k + 1) le_rfl)
        (Measurable.ite hcond_m (measurable_const.sub hprev_m) hprev_m) measurable_const

/-- For `0 < r`, the joint event `{reLDArrival r k ≤ t ∧ switchJumpState ... k = z}` is
`reLDFiltration d r t`-measurable. -/
theorem measurableSet_reLDArrival_le_switchJumpState {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (t : ℝ≥0) (z : Fin 2) :
    MeasurableSet[reLDFiltration d r t]
      {ω : ReLDSpace d | reLDArrival r k ω ≤ t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} := by
  let _ : MeasurableSpace (ReLDSpace d) := reLDFiltration d r t
  have heq :
      {ω : ReLDSpace d | reLDArrival r k ω ≤ t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} =
        {ω : ReLDSpace d | reLDArrival r k ω ≤ t} ∩
          ((fun ω ↦
            if reLDArrival r k ω ≤ t then switchJumpState τ₁ τ₂ r β₀ k ω else 0) ⁻¹' {z}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simp [h1, h2]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩⟩
  rw [heq]
  exact (measurableSet_reLDArrival_le hr k le_rfl).inter
    ((measurable_switchJumpState_ite_le τ₁ τ₂ hr β₀ k t k le_rfl) (measurableSet_singleton z))

private lemma measurableSet_reLDArrival_lt_switchJumpState {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (t : ℝ≥0) (z : Fin 2) :
    MeasurableSet[reLDFiltration d r t]
      {ω : ReLDSpace d | reLDArrival r k ω < t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} := by
  rw [show {ω : ReLDSpace d | reLDArrival r k ω < t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} =
      {ω : ReLDSpace d | reLDArrival r k ω < t} ∩
        {ω : ReLDSpace d | reLDArrival r k ω ≤ t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩]
  exact (measurableSet_reLDArrival_lt hr k le_rfl).inter
    (measurableSet_reLDArrival_le_switchJumpState τ₁ τ₂ hr β₀ k t z)

/-- The active continuous switching regime `contSwitchState` is strongly adapted to
`reLDFiltration d r`. -/
theorem stronglyAdapted_contSwitchState {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    StronglyAdapted (reLDFiltration d r) (contSwitchState τ₁ τ₂ r β₀) := by
  intro t
  let _ : MeasurableSpace (ReLDSpace d) := reLDFiltration d r t
  refine Measurable.stronglyMeasurable ?_
  by_cases hrt : 0 < r ∧ 0 < t
  · rcases hrt with ⟨hr, ht⟩
    intro s _
    rw [show contSwitchState τ₁ τ₂ r β₀ t ⁻¹' s =
        ⋃ z ∈ s, contSwitchState τ₁ τ₂ r β₀ t ⁻¹' {z} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun z _ ↦ ?_
    have heq : contSwitchState τ₁ τ₂ r β₀ t ⁻¹' {z} =
        (⋃ m : ℕ, {ω : ReLDSpace d | reLDArrival r m ω < t ∧
            t ≤ reLDArrival r (m + 1) ω ∧ switchJumpState τ₁ τ₂ r β₀ m ω = z}) ∪
          (if z = 0 then
            ⋂ n : ℕ, {ω : ReLDSpace d | reLDArrival r (n + 1) ω < t}
          else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      by_cases hex : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω
      · simp only [contSwitchState, dite_eq_left (⟨hr, ht, hex⟩ : 0 < r ∧ 0 < t ∧ _)]
        constructor
        · intro hz; obtain ⟨h1, h2⟩ := natFind_arrival_spec_Ioc ht hex
          exact Or.inl ⟨Nat.find hex, h1, h2, hz⟩
        · rintro (⟨m, hm0, hm1, hm_eq⟩ | hno)
          · rwa [natFind_arrival_eq_of_mem_Ioc hm0 hm1]
          · split_ifs at hno with hz0
            · obtain ⟨n, hn⟩ := hex; exact absurd ((Set.mem_iInter.mp hno) n) hn.not_gt
            · exact absurd hno (Set.notMem_empty _)
      · have hno : ¬ (0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω) :=
          fun h ↦ hex h.2.2
        simp only [contSwitchState, dite_eq_right hno]
        constructor
        · intro hz0; right; subst hz0; simp only [↓reduceIte, Set.mem_iInter]
          exact fun n ↦ lt_of_not_ge fun hle ↦ hex ⟨n, hle⟩
        · rintro (⟨m, _, hm1, _⟩ | h0)
          · exact absurd ⟨m, hm1⟩ hex
          · by_cases hz0 : z = 0
            · exact hz0.symm
            · simp [hz0] at h0
    rw [heq]
    refine (MeasurableSet.iUnion fun m ↦ ?_).union ?_
    · rw [show {ω : ReLDSpace d | reLDArrival r m ω < t ∧
            t ≤ reLDArrival r (m + 1) ω ∧ switchJumpState τ₁ τ₂ r β₀ m ω = z} =
          {ω : ReLDSpace d | reLDArrival r m ω < t ∧ switchJumpState τ₁ τ₂ r β₀ m ω = z} ∩
            {ω : ReLDSpace d | reLDArrival r (m + 1) ω < t}ᶜ by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
        tauto]
      exact (measurableSet_reLDArrival_lt_switchJumpState τ₁ τ₂ hr β₀ m t z).inter
        (measurableSet_reLDArrival_lt hr (m + 1) le_rfl).compl
    · split_ifs
      · exact MeasurableSet.iInter fun n ↦ measurableSet_reLDArrival_lt hr (n + 1) le_rfl
      · exact MeasurableSet.empty
  · rw [show contSwitchState τ₁ τ₂ r β₀ t = 0 by
      ext ω
      have hno : ¬ (0 < r ∧ 0 < t ∧ ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω) :=
        fun h ↦ hrt ⟨h.1, h.2.1⟩
      simp [contSwitchState, hno]]
    exact measurable_const

private lemma ae_isLeftContinuous_contSwitchState {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    ∀ᵐ ω ∂reLDMeasure d, IsLeftContinuous (fun t ↦ contSwitchState τ₁ τ₂ r β₀ t ω) := by
  by_cases hr : 0 < r
  · filter_upwards [ae_pos_reLDExp_and_tendsto_arrival d] with ω ⟨_, htend⟩ t
    by_cases ht0 : t = 0
    · subst ht0; simp [ContinuousWithinAt]
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      have htend_arr : Tendsto (fun m ↦ reLDArrival r (m + 1) ω) atTop atTop := by
        rw [show (fun m ↦ reLDArrival r (m + 1) ω) = (fun y : ℝ≥0 ↦ y / r.toNNReal) ∘
            (fun m ↦ arrival (fun k (ω' : ReLDSpace d) ↦ reLDExp k ω') (m + 1) ω) by
          ext m; simp [reLDArrival_of_pos hr, reLDExp_apply]]
        exact (Tendsto.atTop_div_const (NNReal.coe_pos.mp (by
          rw [Real.coe_toNNReal r hr.le]; exact hr)) tendsto_id).comp
          (htend.comp (tendsto_add_atTop_nat 1))
      obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend_arr t).exists
      have hex : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω := ⟨n, hn⟩
      obtain ⟨hm0, hm1⟩ := natFind_arrival_spec_Ioc ht_pos hex
      refine tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hm0) fun s hs ↦ ?_)
      dsimp only
      rw [contSwitchState_eq_of_mem_Ioc τ₁ τ₂ hr β₀ hs.1 (hs.2.le.trans hm1),
        contSwitchState_eq_of_mem_Ioc τ₁ τ₂ hr β₀ hm0 hm1]
  · filter_upwards with ω t
    rw [show (fun s ↦ contSwitchState τ₁ τ₂ r β₀ s ω) = fun _ ↦ (0 : Fin 2) by
      ext s; simp [contSwitchState, hr]]
    exact continuousWithinAt_const

end PathwiseTrajectories

/-! ### 3. Predictable Diffusion Matrix and Global Strong SDE Solution -/

section StrongSolution

/-- Existence of a strongly predictable version `v` indistinguishable from the continuous
switching indicator `1_{contSwitchState ≠ 0}`. -/
theorem exists_contSwitchIndPred {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    ∃ v : ℝ≥0 → ReLDSpace d → ℝ,
      IsStronglyPredictable (reLDFiltration d r) v ∧
        v ≡ᵐ[reLDMeasure d]
          fun t ω ↦ if contSwitchState τ₁ τ₂ r β₀ t ω = 0 then (0 : ℝ) else 1 := by
  have had : StronglyAdapted (reLDFiltration d r)
      (fun t ω ↦ if contSwitchState τ₁ τ₂ r β₀ t ω = 0 then (0 : ℝ) else 1) := fun t ↦
    ((measurable_of_countable fun z : Fin 2 ↦ if z = 0 then (0 : ℝ) else 1).comp
      (stronglyAdapted_contSwitchState τ₁ τ₂ r β₀ t).measurable).stronglyMeasurable
  have hlc : ∀ᵐ ω ∂reLDMeasure d,
      IsLeftContinuous (fun t ↦ if contSwitchState τ₁ τ₂ r β₀ t ω = 0 then (0 : ℝ) else 1) := by
    filter_upwards [ae_isLeftContinuous_contSwitchState τ₁ τ₂ r β₀] with ω hω t
    exact ((continuous_of_discreteTopology
      (f := fun z : Fin 2 ↦ if z = 0 then (0 : ℝ) else 1)).continuousAt.comp_continuousWithinAt
      (hω t))
  exact had.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous hlc

/-- Predictable version of the `j`-th column of `twoChainDiffMatrix` evaluated along the
continuous switching regime `contSwitchState`. -/
def contDiffColPred {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  if (exists_contSwitchIndPred τ₁ τ₂ r β₀).choose t ω < 1 / 2 then
    twoChainDiffCol d τ₁ τ₂ 0 j
  else
    twoChainDiffCol d τ₁ τ₂ 1 j

/-- Definitional unfolding of `contDiffColPred`. -/
theorem contDiffColPred_def {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) :
    contDiffColPred τ₁ τ₂ r β₀ j t ω =
      if (exists_contSwitchIndPred τ₁ τ₂ r β₀).choose t ω < 1 / 2 then
        twoChainDiffCol d τ₁ τ₂ 0 j
      else twoChainDiffCol d τ₁ τ₂ 1 j := by rfl

/-- `contDiffColPred ... j` is strongly predictable relative to `reLDFiltration d r`. -/
theorem isStronglyPredictable_contDiffColPred {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (j : Fin 2 × Fin d) :
    IsStronglyPredictable (reLDFiltration d r) (contDiffColPred τ₁ τ₂ r β₀ j) := by
  let _ : MeasurableSpace (ℝ≥0 × ReLDSpace d) := (reLDFiltration d r).predictable
  have hset : MeasurableSet[(reLDFiltration d r).predictable]
      {p : ℝ≥0 × ReLDSpace d |
        (exists_contSwitchIndPred τ₁ τ₂ r β₀).choose p.1 p.2 < 1 / 2} :=
    (exists_contSwitchIndPred τ₁ τ₂ r β₀).choose_spec.1.measurable measurableSet_Iio
  exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable

/-- Each coordinate `(contDiffColPred ... j t ω).ofLp i` is `BrownianIntegrable` under
`reLDFiltration d r` and `reLDMeasure d`. -/
theorem brownianIntegrable_contDiffColPred {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (j i : Fin 2 × Fin d) :
    BrownianIntegrable (reLDFiltration d r) (reLDMeasure d)
      (fun t ω ↦ (contDiffColPred τ₁ τ₂ r β₀ j t ω).ofLp i) := by
  have hp := (isStronglyPredictable_euclidean_iff.mp
    (isStronglyPredictable_contDiffColPred τ₁ τ₂ r β₀ j)) i
  refine brownianIntegrable_of_bound hp
    (K := max |(twoChainDiffCol d τ₁ τ₂ 0 j).ofLp i| |(twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i|)
    fun t ω ↦ ?_
  dsimp only [contDiffColPred]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Almost surely under `reLDMeasure d`, `contDiffColPred` agrees simultaneously at all `(t, j)`
with `twoChainDiffCol d τ₁ τ₂ (contSwitchState ... t ω) j`. -/
theorem contDiffColPred_ae_eq {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t j,
      contDiffColPred τ₁ τ₂ r β₀ j t ω =
        twoChainDiffCol d τ₁ τ₂ (contSwitchState τ₁ τ₂ r β₀ t ω) j := by
  filter_upwards [(exists_contSwitchIndPred τ₁ τ₂ r β₀).choose_spec.2] with ω hω t j
  have hvt := hω t
  dsimp only [contDiffColPred] at hvt ⊢
  rw [hvt]
  generalize contSwitchState τ₁ τ₂ r β₀ t ω = z
  fin_cases z <;> norm_num

/-- Global strong $L^2$ solution `contSwitchingBeta` of the continuous replica-exchange
Langevin switching SDE (`main26.tex:341-354`) for the harmonic energy `harmonicEnergy d`. -/
def contSwitchingBeta {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    ℝ≥0 → ReLDSpace d → EuclideanSpace ℝ (Fin 2 × Fin d) :=
  linearItoSDE (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d)
    (fun j ↦ (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j)
    (fun _ ↦ (-1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
    0 0 (contDiffColPred τ₁ τ₂ r β₀) (fun _ ↦ β₀)

/-- Definitional unfolding of `contSwitchingBeta`. -/
theorem contSwitchingBeta_def {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    contSwitchingBeta τ₁ τ₂ r β₀ =
      linearItoSDE (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d)
        (fun j ↦ (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j)
        (fun _ ↦ (-1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
        0 0 (contDiffColPred τ₁ τ₂ r β₀) (fun _ ↦ β₀) := by rfl

/-- `contSwitchingBeta` satisfies `IsLinearItoSDESolution` for the constant drift matrix `-1` and
predictable diffusion columns `contDiffColPred`. -/
theorem isLinearItoSDESolution_contSwitchingBeta {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    IsLinearItoSDESolution (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d)
      (fun j ↦ (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j)
      (fun _ ↦ (-1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
      0 0 (contDiffColPred τ₁ τ₂ r β₀) (fun _ ↦ β₀) (contSwitchingBeta τ₁ τ₂ r β₀) :=
  isLinearItoSDESolution_linearItoSDE _ (fun j ↦ .of_forall (continuous_reLDBrownian d j))
    measurable_const
    (fun _ i j ↦ ⟨1, by rintro _ ⟨_, _, rfl⟩; simp [Matrix.one_apply]; split_ifs <;> norm_num⟩)
    (fun _ ↦ brownianIntegrable_of_bound (H := 0) stronglyMeasurable_zero (K := 0) fun _ _ ↦ by
      simp)
    (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (brownianIntegrable_contDiffColPred τ₁ τ₂ r β₀) stronglyMeasurable_const (memLp_const β₀)

/-- `contSwitchingBeta` is a vector $L^2$ multi-Brownian Itô process solving
$d\beta_t = -\nabla G(\beta_t)\,dt + \Sigma_t\,dW_t$ (`main26.tex:341-354`). -/
theorem isVectorMultiItoProcess_contSwitchingBeta {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    IsVectorMultiItoProcess (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d)
      (fun j ↦ (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j)
      (contSwitchingBeta τ₁ τ₂ r β₀) (fun _ ↦ β₀)
      (fun s ω ↦ twoChainDrift (harmonicEnergy d) (contSwitchingBeta τ₁ τ₂ r β₀ s ω))
      (contDiffColPred τ₁ τ₂ r β₀) := by
  have hsol := (isLinearItoSDESolution_contSwitchingBeta τ₁ τ₂ r β₀).isVectorMultiItoProcess
  have hdr : (fun s ω ↦ WithLp.toLp 2
      ((-1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ).mulVec
        (contSwitchingBeta τ₁ τ₂ r β₀ s ω).ofLp) +
      (0 : ℝ≥0 → ReLDSpace d → EuclideanSpace ℝ (Fin 2 × Fin d)) s ω) =
      fun s ω ↦ twoChainDrift (harmonicEnergy d) (contSwitchingBeta τ₁ τ₂ r β₀ s ω) := by
    ext s ω i
    simp [twoChainDrift_harmonicEnergy, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hdf : (fun (k : Fin 2 × Fin d) (s : ℝ≥0) (ω : ReLDSpace d) ↦
      WithLp.toLp 2 (((0 : (Fin 2 × Fin d) → ℝ≥0 →
        Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) k s).mulVec
        (contSwitchingBeta τ₁ τ₂ r β₀ s ω).ofLp) + contDiffColPred τ₁ τ₂ r β₀ k s ω) =
      contDiffColPred τ₁ τ₂ r β₀ := by
    ext k s ω i; simp
  rwa [hdr, hdf] at hsol

/-- The running supremum `sSup {‖contSwitchingBeta ... t ω‖ | t ∈ [0, T]}` belongs to
`L²(reLDMeasure d)` for every horizon `T : ℝ≥0`. -/
theorem memLp_sSup_norm_contSwitchingBeta {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖contSwitchingBeta τ₁ τ₂ r β₀ t ω‖) '' Set.Icc 0 T)) 2
      (reLDMeasure d) :=
  (isLinearItoSDESolution_contSwitchingBeta τ₁ τ₂ r β₀).memLp_sSup_norm_Icc
    (fun j ↦ .of_forall (continuous_reLDBrownian d j)) T

end StrongSolution

end

end

end Papers.arxiv_2107_06330
