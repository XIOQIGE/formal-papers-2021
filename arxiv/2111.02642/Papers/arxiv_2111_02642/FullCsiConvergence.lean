module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2111_02642.FullCsiPower
public import Papers.arxiv_2111_02642.SampleNetwork
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Compactness, Attainment, and AHB Convergence under Full Eavesdropping CSI

Formalization of the link between strictly positive minimum secrecy capacity and the legitimate
versus eavesdropper gain ordering required by the closed-form power policy, compactness of the
feasible set and global attainment for the full eavesdropping CSI optimization problem (both for a
fixed SIC decoding order and jointly over decoding orders), monotonic non-decrease and convergence
of the alternating optimization / AHB algorithm (Algorithm-2, Proposition 2, and Appendix B), and
a concrete non-degenerate `sampleFullProblem` trajectory.

## Main declarations

- `Papers.arxiv_2111_02642.eveGain_lt_legGain_of_minSecrecyCapacity_pos`: positive secrecy
  capacity implies strict transmit powers, legitimate-over-wiretap gain dominance, and positive
  partial derivative condition for the strong user.
- `Papers.arxiv_2111_02642.exists_isFullCsiOptimal`,
  `Papers.arxiv_2111_02642.exists_isJointOrderFullCsiOptimal`: Weierstrass compactness and
  existence of global optima for Problem `(8)` under fixed and joint SIC decoding orders.
- `Papers.arxiv_2111_02642.AhbSequence`, `Papers.arxiv_2111_02642.AhbSequence.ofPowerPolicy`,
  `Papers.arxiv_2111_02642.AhbSequence.minSecrecy`,
  `Papers.arxiv_2111_02642.AhbSequence.iterate_feasible`,
  `Papers.arxiv_2111_02642.AhbSequence.power_step_rate_ge`,
  `Papers.arxiv_2111_02642.AhbSequence.minSecrecy_monotone`,
  `Papers.arxiv_2111_02642.AhbSequence.minSecrecy_le_upperBound`,
  `Papers.arxiv_2111_02642.AhbSequence.minSecrecy_le_optimal`,
  `Papers.arxiv_2111_02642.AhbSequence.exists_tendsto_minSecrecy`,
  `Papers.arxiv_2111_02642.AhbSequence.exists_stopping_step`: Algorithm-2 trajectory,
  monotonicity `(B-1)`–`(B-3)`, convergence, and finite-step termination.
- `Papers.arxiv_2111_02642.sampleAhbSequence`,
  `Papers.arxiv_2111_02642.sampleAhbSequence_minSecrecy_one_pos`: concrete non-degenerate AHB
  trajectory on `sampleFullProblem`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section II-A (`STAR_NOMA_PLS_arxiv.tex:174-188`, eqs. `(8a)`–`(8f)`) & Appendix B
  (`STAR_NOMA_PLS_arxiv.tex:941`): `exists_isFullCsiOptimal`,
  `exists_isJointOrderFullCsiOptimal`.
- Section III-B (`STAR_NOMA_PLS_arxiv.tex:443-450`):
  `eveGain_lt_legGain_of_minSecrecyCapacity_pos`.
- Section III-C, Algorithm-2, Proposition 2 & Appendix B (`STAR_NOMA_PLS_arxiv.tex:503-532`,
  `STAR_NOMA_PLS_arxiv.tex:924-942`, eqs. `(B-1)`–`(B-3)`): `AhbSequence`,
  `AhbSequence.ofPowerPolicy`, `AhbSequence.iterate_feasible`, `AhbSequence.power_step_rate_ge`,
  `AhbSequence.minSecrecy_monotone`, `AhbSequence.minSecrecy_le_upperBound`,
  `AhbSequence.minSecrecy_le_optimal`, `AhbSequence.exists_tendsto_minSecrecy`,
  `AhbSequence.exists_stopping_step`, `sampleAhbSequence`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-! ### Gain-ordering consequences of strictly positive secrecy capacity -/

section PositiveSecrecy

private lemma lt_of_secrecyCapacity_pos {γ γE : ℝ} (hγ : 0 ≤ γ) (hγE : 0 ≤ γE)
    (hpos : 0 < secrecyCapacity γ γE) : γE < γ := by
  rw [secrecyCapacity_def] at hpos
  have hdiff : 0 < channelCapacity γ - channelCapacity γE := by
    by_contra hle
    have hmax : max (channelCapacity γ - channelCapacity γE) 0 = 0 := max_eq_right (not_lt.mp hle)
    linarith
  have hlog : Real.logb 2 (1 + γE) < Real.logb 2 (1 + γ) := by
    rw [channelCapacity_def, channelCapacity_def] at hdiff
    linarith
  rw [Real.logb, Real.logb, div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num))] at hlog
  have h1 : 1 + γE < 1 + γ := (Real.log_lt_log_iff (by linarith) (by linarith)).mp hlog
  linarith

/-- Strictly positive minimum secrecy capacity implies strictly positive transmit powers,
legitimate channel gains strictly dominating the eavesdropper channel gains, and the positive
strong-user partial-derivative inequality used in the closed-form power policy. -/
theorem eveGain_lt_legGain_of_minSecrecyCapacity_pos {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder) {pI pO : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (hpos : 0 < minSecrecyCapacity C S w order pI pO) :
    0 < pI ∧ 0 < pO ∧ eveGainI C S < legGainI C S w ∧ eveGainO C S < legGainO C S w ∧
      (order = .indoorFirst →
        pO * legGainO C S w * eveGainI C S + eveGainI C S * C.noiseVar <
          legGainI C S w * C.noiseVar) ∧
      (order = .outdoorFirst →
        pI * legGainI C S w * eveGainO C S + eveGainO C S * C.noiseVar <
          legGainO C S w * C.noiseVar) := by
  rw [minSecrecyCapacity_def, lt_min_iff, secrecyCapacityI_def, secrecyCapacityO_def] at hpos
  have hI : eveSnrI C S pI < sinrI C S w order pI pO :=
    lt_of_secrecyCapacity_pos (sinrI_nonneg C S w order hpI hpO) (eveSnrI_nonneg C S hpI) hpos.1
  have hO : eveSnrO C S pO < sinrO C S w order pI pO :=
    lt_of_secrecyCapacity_pos (sinrO_nonneg C S w order hpI hpO) (eveSnrO_nonneg C S hpO) hpos.2
  have hsinrI_pos : 0 < sinrI C S w order pI pO := lt_of_le_of_lt (eveSnrI_nonneg C S hpI) hI
  have hsinrO_pos : 0 < sinrO C S w order pI pO := lt_of_le_of_lt (eveSnrO_nonneg C S hpO) hO
  have hdenI_pos : 0 < order.uI * pO * legGainO C S w + C.noiseVar :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg order.uI_nonneg hpO) (legGainO_nonneg C S w)) C.noiseVar_pos
  have hdenO_pos : 0 < order.uO * pI * legGainI C S w + C.noiseVar :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg order.uO_nonneg hpI) (legGainI_nonneg C S w)) C.noiseVar_pos
  rw [sinrI_eq] at hsinrI_pos
  rw [sinrO_eq] at hsinrO_pos
  have hpI_pos : 0 < pI :=
    pos_of_mul_pos_left ((div_pos_iff_of_pos_right hdenI_pos).mp hsinrI_pos) (legGainI_nonneg C S w)
  have hpO_pos : 0 < pO :=
    pos_of_mul_pos_left ((div_pos_iff_of_pos_right hdenO_pos).mp hsinrO_pos) (legGainO_nonneg C S w)
  cases order with
  | indoorFirst =>
    rw [sinrI_indoorFirst, eveSnrI_def,
      div_lt_div_iff₀ C.noiseVar_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg hpO (legGainO_nonneg C S w)) C.noiseVar_pos)] at hI
    rw [sinrO_indoorFirst, eveSnrO_def, div_lt_div_iff₀ C.noiseVar_pos C.noiseVar_pos] at hO
    have hcI : pO * legGainO C S w * eveGainI C S + eveGainI C S * C.noiseVar <
        legGainI C S w * C.noiseVar := by
      refine lt_of_mul_lt_mul_left ?_ hpI
      linarith
    have hgI : eveGainI C S < legGainI C S w := by
      refine lt_of_mul_lt_mul_right ?_ C.noiseVar_pos.le
      have hnn : 0 ≤ pO * legGainO C S w * eveGainI C S :=
        mul_nonneg (mul_nonneg hpO (legGainO_nonneg C S w)) (eveGainI_nonneg C S)
      linarith
    have hgO : eveGainO C S < legGainO C S w := by
      refine lt_of_mul_lt_mul_left ?_ hpO
      exact lt_of_mul_lt_mul_right (by linarith) C.noiseVar_pos.le
    exact ⟨hpI_pos, hpO_pos, hgI, hgO, fun _ ↦ hcI, (fun h ↦ by cases h)⟩
  | outdoorFirst =>
    rw [sinrI_outdoorFirst, eveSnrI_def, div_lt_div_iff₀ C.noiseVar_pos C.noiseVar_pos] at hI
    rw [sinrO_outdoorFirst, eveSnrO_def,
      div_lt_div_iff₀ C.noiseVar_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg hpI (legGainI_nonneg C S w)) C.noiseVar_pos)] at hO
    have hgI : eveGainI C S < legGainI C S w := by
      refine lt_of_mul_lt_mul_left ?_ hpI
      exact lt_of_mul_lt_mul_right (by linarith) C.noiseVar_pos.le
    have hcO : pI * legGainI C S w * eveGainO C S + eveGainO C S * C.noiseVar <
        legGainO C S w * C.noiseVar := by
      refine lt_of_mul_lt_mul_left ?_ hpO
      linarith
    have hgO : eveGainO C S < legGainO C S w := by
      refine lt_of_mul_lt_mul_right ?_ C.noiseVar_pos.le
      have hnn : 0 ≤ pI * legGainI C S w * eveGainO C S :=
        mul_nonneg (mul_nonneg hpI (legGainI_nonneg C S w)) (eveGainO_nonneg C S)
      linarith
    exact ⟨hpI_pos, hpO_pos, hgI, hgO, (fun h ↦ by cases h), fun _ ↦ hcO⟩

end PositiveSecrecy

/-! ### Compactness and global attainment for Problem (8) -/

section CompactnessAttainment

private abbrev FullCsiTuple (M N : ℕ) :=
  ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin M → ℂ)

private def tPI {M N : ℕ} (t : FullCsiTuple M N) : ℝ := t.1
private def tPO {M N : ℕ} (t : FullCsiTuple M N) : ℝ := t.2.1
private def tBetaT {M N : ℕ} (t : FullCsiTuple M N) : Fin N → ℝ := t.2.2.1
private def tBetaR {M N : ℕ} (t : FullCsiTuple M N) : Fin N → ℝ := t.2.2.2.1
private def tThetaT {M N : ℕ} (t : FullCsiTuple M N) : Fin N → ℝ := t.2.2.2.2.1
private def tThetaR {M N : ℕ} (t : FullCsiTuple M N) : Fin N → ℝ := t.2.2.2.2.2.1
private def tVec {M N : ℕ} (t : FullCsiTuple M N) : Fin M → ℂ := t.2.2.2.2.2.2

private def tupleElemVec {N : ℕ} (β θ : Fin N → ℝ) (n : Fin N) : ℂ :=
  (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (θ n : ℂ))

private def tupleLegGain {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin N → ℂ)
    (β θ : Fin N → ℝ) (w : Fin M → ℂ) : ℝ :=
  ‖star w ⬝ᵥ (Gᴴ *ᵥ fun n ↦ tupleElemVec β θ n * h n)‖ ^ 2

private def tupleEveGain {N : ℕ} (hE h : Fin N → ℂ) (β θ : Fin N → ℝ) : ℝ :=
  ‖star hE ⬝ᵥ (fun n ↦ tupleElemVec β θ n * h n)‖ ^ 2

private def tupleSinrI {M N : ℕ} (C : StarRisChannel M N) (order : SicOrder)
    (t : FullCsiTuple M N) : ℝ :=
  (tPI t * tupleLegGain C.G C.hI (tBetaT t) (tThetaT t) (tVec t)) /
    (order.uI * tPO t * tupleLegGain C.G C.hO (tBetaR t) (tThetaR t) (tVec t) + C.noiseVar)

private def tupleSinrO {M N : ℕ} (C : StarRisChannel M N) (order : SicOrder)
    (t : FullCsiTuple M N) : ℝ :=
  (tPO t * tupleLegGain C.G C.hO (tBetaR t) (tThetaR t) (tVec t)) /
    (order.uO * tPI t * tupleLegGain C.G C.hI (tBetaT t) (tThetaT t) (tVec t) + C.noiseVar)

private def tupleEveSnrI {M N : ℕ} (C : StarRisChannel M N) (t : FullCsiTuple M N) : ℝ :=
  (tPI t * tupleEveGain C.hE C.hI (tBetaT t) (tThetaT t)) / C.noiseVar

private def tupleEveSnrO {M N : ℕ} (C : StarRisChannel M N) (t : FullCsiTuple M N) : ℝ :=
  (tPO t * tupleEveGain C.hE C.hO (tBetaR t) (tThetaR t)) / C.noiseVar

private def tupleMinSecrecy {M N : ℕ} (C : StarRisChannel M N) (order : SicOrder)
    (t : FullCsiTuple M N) : ℝ :=
  min (secrecyCapacity (tupleSinrI C order t) (tupleEveSnrI C t))
    (secrecyCapacity (tupleSinrO C order t) (tupleEveSnrO C t))

private lemma continuous_tPI {M N : ℕ} : Continuous (tPI (M := M) (N := N)) := continuous_fst
private lemma continuous_tPO {M N : ℕ} : Continuous (tPO (M := M) (N := N)) :=
  continuous_fst.comp continuous_snd
private lemma continuous_tBetaT {M N : ℕ} : Continuous (tBetaT (M := M) (N := N)) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)
private lemma continuous_tBetaR {M N : ℕ} : Continuous (tBetaR (M := M) (N := N)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
private lemma continuous_tThetaT {M N : ℕ} : Continuous (tThetaT (M := M) (N := N)) :=
  continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
private lemma continuous_tThetaR {M N : ℕ} : Continuous (tThetaR (M := M) (N := N)) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
private lemma continuous_tVec {M N : ℕ} : Continuous (tVec (M := M) (N := N)) :=
  continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

private lemma continuous_tupleElemVec {X : Type*} [TopologicalSpace X] {N : ℕ}
    {β θ : X → Fin N → ℝ} (hβ : Continuous β) (hθ : Continuous θ) (n : Fin N) :
    Continuous fun x ↦ tupleElemVec (β x) (θ x) n := by
  have h1 : Continuous fun x ↦ (Real.sqrt (β x n) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_apply n).comp hβ))
  have h2 : Continuous fun x ↦ Complex.exp (Complex.I * (θ x n : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply n).comp hθ)))
  exact h1.mul h2

private lemma continuous_tupleLegGain {X : Type*} [TopologicalSpace X] {M N : ℕ}
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin N → ℂ) {β θ : X → Fin N → ℝ} {w : X → Fin M → ℂ}
    (hβ : Continuous β) (hθ : Continuous θ) (hw : Continuous w) :
    Continuous fun x ↦ tupleLegGain G h (β x) (θ x) (w x) := by
  unfold tupleLegGain
  refine (Continuous.norm ?_).pow 2
  change Continuous fun x ↦
    ∑ m : Fin M, star (w x m) * ∑ n : Fin N, Gᴴ m n * (tupleElemVec (β x) (θ x) n * h n)
  refine continuous_finsetSum _ fun m _ ↦ ?_
  refine (continuous_star.comp ((continuous_apply m).comp hw)).mul ?_
  refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
  exact (continuous_tupleElemVec hβ hθ n).mul continuous_const

private lemma continuous_tupleEveGain {X : Type*} [TopologicalSpace X] {N : ℕ}
    (hE h : Fin N → ℂ) {β θ : X → Fin N → ℝ} (hβ : Continuous β) (hθ : Continuous θ) :
    Continuous fun x ↦ tupleEveGain hE h (β x) (θ x) := by
  unfold tupleEveGain
  refine (Continuous.norm ?_).pow 2
  change Continuous fun x ↦ ∑ n : Fin N, star (hE n) * (tupleElemVec (β x) (θ x) n * h n)
  refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
  exact (continuous_tupleElemVec hβ hθ n).mul continuous_const

private def tupleBox {M N : ℕ} (prob : FullCsiProblem M N) : Set (FullCsiTuple M N) :=
  Set.Icc 0 prob.pIMax ×ˢ
    (Set.Icc 0 prob.pOMax ×ˢ
      (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) ×ˢ
          (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
              Metric.closedBall (0 : Fin M → ℂ) 1)))))

private def tupleSicFeasible {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (t : FullCsiTuple M N) : Prop :=
  match order with
  | .indoorFirst =>
      tPO t * tupleLegGain prob.channel.G prob.channel.hO (tBetaR t) (tThetaR t) (tVec t) ≤
        tPI t * tupleLegGain prob.channel.G prob.channel.hI (tBetaT t) (tThetaT t) (tVec t)
  | .outdoorFirst =>
      tPI t * tupleLegGain prob.channel.G prob.channel.hI (tBetaT t) (tThetaT t) (tVec t) ≤
        tPO t * tupleLegGain prob.channel.G prob.channel.hO (tBetaR t) (tThetaR t) (tVec t)

private def tupleFeasibleSet {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder) :
    Set (FullCsiTuple M N) :=
  tupleBox prob ∩
    {t | (∑ m : Fin M, ‖tVec t m‖ ^ 2) = 1} ∩
    (⋂ n : Fin N, {t | tBetaT t n + tBetaR t n ≤ 1}) ∩
    {t | tupleSicFeasible prob order t}

private lemma isCompact_tupleBox {M N : ℕ} (prob : FullCsiProblem M N) :
    IsCompact (tupleBox prob) := by
  refine isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall 0 1))))))

private lemma isCompact_tupleFeasibleSet {M N : ℕ} (prob : FullCsiProblem M N)
    (order : SicOrder) : IsCompact (tupleFeasibleSet prob order) := by
  have h1 : IsClosed {t : FullCsiTuple M N | (∑ m : Fin M, ‖tVec t m‖ ^ 2) = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun m _ ↦
        (continuous_norm.comp ((continuous_apply m).comp continuous_tVec)).pow 2)
      continuous_const
  have h2 : IsClosed (⋂ n : Fin N, {t : FullCsiTuple M N | tBetaT t n + tBetaR t n ≤ 1}) :=
    isClosed_iInter fun n ↦
      isClosed_le (((continuous_apply n).comp continuous_tBetaT).add
        ((continuous_apply n).comp continuous_tBetaR)) continuous_const
  have hcI : Continuous fun t : FullCsiTuple M N ↦
      tPI t * tupleLegGain prob.channel.G prob.channel.hI (tBetaT t) (tThetaT t) (tVec t) :=
    continuous_tPI.mul
      (continuous_tupleLegGain prob.channel.G prob.channel.hI
        continuous_tBetaT continuous_tThetaT continuous_tVec)
  have hcO : Continuous fun t : FullCsiTuple M N ↦
      tPO t * tupleLegGain prob.channel.G prob.channel.hO (tBetaR t) (tThetaR t) (tVec t) :=
    continuous_tPO.mul
      (continuous_tupleLegGain prob.channel.G prob.channel.hO
        continuous_tBetaR continuous_tThetaR continuous_tVec)
  have h3 : IsClosed {t : FullCsiTuple M N | tupleSicFeasible prob order t} := by
    cases order
    · exact isClosed_le hcO hcI
    · exact isClosed_le hcI hcO
  exact (((isCompact_tupleBox prob).inter_right h1).inter_right h2).inter_right h3

private lemma nonempty_tupleFeasibleSet {M N : ℕ} (prob : FullCsiProblem M N)
    (order : SicOrder) (hM : 0 < M) : (tupleFeasibleSet prob order).Nonempty := by
  let i₀ : Fin M := ⟨0, hM⟩
  let w₀ : Fin M → ℂ := Pi.single i₀ 1
  let t₀ : FullCsiTuple M N := (0, 0, 0, 0, 0, 0, w₀)
  have hw₀_ball : w₀ ∈ Metric.closedBall (0 : Fin M → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    by_cases hm : m = i₀ <;> simp [w₀, hm]
  have hw₀_sum : (∑ m : Fin M, ‖w₀ m‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [w₀]
    · intro m _ hm
      simp [w₀, hm]
    · intro hm
      exact absurd (Finset.mem_univ i₀) hm
  have hbox : t₀ ∈ tupleBox prob :=
    ⟨⟨le_rfl, prob.pIMax_pos.le⟩, ⟨le_rfl, prob.pOMax_pos.le⟩,
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩, fun _ _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩, hw₀_ball⟩
  have hsum : t₀ ∈ {t : FullCsiTuple M N | (∑ m : Fin M, ‖tVec t m‖ ^ 2) = 1} := hw₀_sum
  have henergy : t₀ ∈ ⋂ n : Fin N, {t : FullCsiTuple M N | tBetaT t n + tBetaR t n ≤ 1} := by
    simp [t₀, tBetaT, tBetaR]
  have hsic : t₀ ∈ {t : FullCsiTuple M N | tupleSicFeasible prob order t} := by
    cases order <;> simp [tupleSicFeasible, t₀, tPI, tPO]
  exact ⟨t₀, ⟨⟨⟨hbox, hsum⟩, henergy⟩, hsic⟩⟩

private lemma continuousOn_secrecyCapacity_of_nonneg {M N : ℕ} {s : Set (FullCsiTuple M N)}
    {f g : FullCsiTuple M N → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf0 : ∀ t ∈ s, 0 ≤ f t) (hg0 : ∀ t ∈ s, 0 ≤ g t) :
    ContinuousOn (fun t ↦ secrecyCapacity (f t) (g t)) s := by
  have hcap (u : FullCsiTuple M N → ℝ) (hu : ContinuousOn u s) (hu0 : ∀ t ∈ s, 0 ≤ u t) :
      ContinuousOn (fun t ↦ channelCapacity (u t)) s := by
    simpa [channelCapacity_def, Function.comp_def] using
      Real.continuousOn_logb.comp (continuousOn_const.add hu) fun t ht ↦ by
        have h := hu0 t ht; change 1 + u t ≠ 0; linarith
  simpa [secrecyCapacity_def, Function.comp_def] using continuous_max.comp_continuousOn
    (((hcap f hf hf0).sub (hcap g hg hg0)).prodMk continuousOn_const)

private lemma continuousOn_tupleMinSecrecy {M N : ℕ} (prob : FullCsiProblem M N)
    (order : SicOrder) :
    ContinuousOn (tupleMinSecrecy prob.channel order) (tupleFeasibleSet prob order) := by
  refine ContinuousOn.mono ?_ (fun _ ht ↦ ht.1.1.1)
  have hcLegI := continuous_tupleLegGain prob.channel.G prob.channel.hI
    continuous_tBetaT continuous_tThetaT continuous_tVec
  have hcLegO := continuous_tupleLegGain prob.channel.G prob.channel.hO
    continuous_tBetaR continuous_tThetaR continuous_tVec
  have hcEveI := continuous_tupleEveGain prob.channel.hE prob.channel.hI
    (continuous_tBetaT (M := M)) continuous_tThetaT
  have hcEveO := continuous_tupleEveGain prob.channel.hE prob.channel.hO
    (continuous_tBetaR (M := M)) continuous_tThetaR
  have hdenI_pos : ∀ t ∈ tupleBox prob, 0 < order.uI * tPO t *
      tupleLegGain prob.channel.G prob.channel.hO (tBetaR t) (tThetaR t) (tVec t) +
      prob.channel.noiseVar := fun t ht ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg order.uI_nonneg ht.2.1.1) (sq_nonneg _)) prob.channel.noiseVar_pos
  have hdenO_pos : ∀ t ∈ tupleBox prob, 0 < order.uO * tPI t *
      tupleLegGain prob.channel.G prob.channel.hI (tBetaT t) (tThetaT t) (tVec t) +
      prob.channel.noiseVar := fun t ht ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg order.uO_nonneg ht.1.1) (sq_nonneg _)) prob.channel.noiseVar_pos
  have hsinrI_cont : ContinuousOn (tupleSinrI prob.channel order) (tupleBox prob) :=
    ContinuousOn.div (continuous_tPI.mul hcLegI).continuousOn
      ((((continuous_const.mul continuous_tPO).mul hcLegO).add continuous_const).continuousOn)
      fun t ht ↦ (hdenI_pos t ht).ne'
  have hsinrO_cont : ContinuousOn (tupleSinrO prob.channel order) (tupleBox prob) :=
    ContinuousOn.div (continuous_tPO.mul hcLegO).continuousOn
      ((((continuous_const.mul continuous_tPI).mul hcLegI).add continuous_const).continuousOn)
      fun t ht ↦ (hdenO_pos t ht).ne'
  have hsecI := continuousOn_secrecyCapacity_of_nonneg hsinrI_cont
    ((continuous_tPI.mul hcEveI).div_const prob.channel.noiseVar).continuousOn
    (fun t ht ↦ div_nonneg (mul_nonneg ht.1.1 (sq_nonneg _)) (hdenI_pos t ht).le)
    (fun t ht ↦ div_nonneg (mul_nonneg ht.1.1 (sq_nonneg _)) prob.channel.noiseVar_nonneg)
  have hsecO := continuousOn_secrecyCapacity_of_nonneg hsinrO_cont
    ((continuous_tPO.mul hcEveO).div_const prob.channel.noiseVar).continuousOn
    (fun t ht ↦ div_nonneg (mul_nonneg ht.2.1.1 (sq_nonneg _)) (hdenO_pos t ht).le)
    (fun t ht ↦ div_nonneg (mul_nonneg ht.2.1.1 (sq_nonneg _)) prob.channel.noiseVar_nonneg)
  exact continuous_min.comp_continuousOn (hsecI.prodMk hsecO)

private def toTuple {M N : ℕ} (cand : FullCsiCandidate M N) : FullCsiTuple M N :=
  (cand.pI, cand.pO, cand.surface.betaT, cand.surface.betaR,
    cand.surface.thetaT, cand.surface.thetaR, cand.beamformer.vec)

private lemma legGainI_eq_tuple {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) : legGainI C S w = tupleLegGain C.G C.hI S.betaT S.thetaT w.vec := by
  rw [legGainI_def, effChannelI_def, tupleLegGain]
  rw [show S.matT *ᵥ C.hI = fun n ↦ tupleElemVec S.betaT S.thetaT n * C.hI n from funext fun n ↦
    by rw [StarRisSurface.matT_mulVec, StarRisSurface.vecT_apply, tupleElemVec]]

private lemma legGainO_eq_tuple {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) : legGainO C S w = tupleLegGain C.G C.hO S.betaR S.thetaR w.vec := by
  rw [legGainO_def, effChannelO_def, tupleLegGain]
  rw [show S.matR *ᵥ C.hO = fun n ↦ tupleElemVec S.betaR S.thetaR n * C.hO n from funext fun n ↦
    by rw [StarRisSurface.matR_mulVec, StarRisSurface.vecR_apply, tupleElemVec]]

private lemma eveGainI_eq_tuple {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveGainI C S = tupleEveGain C.hE C.hI S.betaT S.thetaT := by
  rw [eveGainI_def, eveChannelI_def, tupleEveGain]
  rw [show S.matT *ᵥ C.hI = fun n ↦ tupleElemVec S.betaT S.thetaT n * C.hI n from funext fun n ↦
    by rw [StarRisSurface.matT_mulVec, StarRisSurface.vecT_apply, tupleElemVec]]

private lemma eveGainO_eq_tuple {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveGainO C S = tupleEveGain C.hE C.hO S.betaR S.thetaR := by
  rw [eveGainO_def, eveChannelO_def, tupleEveGain]
  rw [show S.matR *ᵥ C.hO = fun n ↦ tupleElemVec S.betaR S.thetaR n * C.hO n from funext fun n ↦
    by rw [StarRisSurface.matR_mulVec, StarRisSurface.vecR_apply, tupleElemVec]]

private lemma minSecrecyCapacity_eq_tuple {M N : ℕ} (C : StarRisChannel M N)
    (order : SicOrder) (cand : FullCsiCandidate M N) :
    minSecrecyCapacity C cand.surface cand.beamformer order cand.pI cand.pO =
      tupleMinSecrecy C order (toTuple cand) := by
  simp only [minSecrecyCapacity_def, secrecyCapacityI_def, secrecyCapacityO_def, tupleMinSecrecy,
    sinrI_eq, sinrO_eq, eveSnrI_def, eveSnrO_def, tupleSinrI, tupleSinrO, tupleEveSnrI,
    tupleEveSnrO, toTuple, tPI, tPO, tBetaT, tBetaR, tThetaT, tThetaR, tVec, ← legGainI_eq_tuple,
    ← legGainO_eq_tuple, ← eveGainI_eq_tuple, ← eveGainO_eq_tuple]

private lemma toTuple_mem_tupleFeasibleSet {M N : ℕ} {prob : FullCsiProblem M N}
    {order : SicOrder} {cand : FullCsiCandidate M N} (hfeas : IsFullCsiFeasible prob order cand) :
    toTuple cand ∈ tupleFeasibleSet prob order := by
  rw [isFullCsiFeasible_def] at hfeas
  rcases hfeas with ⟨hpI0, hpIMax, hpO0, hpOMax, hsic⟩
  have hw_ball : cand.beamformer.vec ∈ Metric.closedBall (0 : Fin M → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact cand.beamformer.norm_vec_le_one
  have hbox : toTuple cand ∈ tupleBox prob :=
    ⟨⟨hpI0, hpIMax⟩, ⟨hpO0, hpOMax⟩,
      fun n _ ↦ ⟨cand.surface.betaT_nonneg n, cand.surface.betaT_le_one n⟩,
      fun n _ ↦ ⟨cand.surface.betaR_nonneg n, cand.surface.betaR_le_one n⟩,
      fun n _ ↦ ⟨cand.surface.thetaT_nonneg n, cand.surface.thetaT_le_two_pi n⟩,
      fun n _ ↦ ⟨cand.surface.thetaR_nonneg n, cand.surface.thetaR_le_two_pi n⟩,
      hw_ball⟩
  have hsum : toTuple cand ∈ {t : FullCsiTuple M N | (∑ m : Fin M, ‖tVec t m‖ ^ 2) = 1} :=
    cand.beamformer.normSq_eq_one
  have henergy : toTuple cand ∈ ⋂ n : Fin N, {t : FullCsiTuple M N | tBetaT t n + tBetaR t n ≤ 1} :=
    Set.mem_iInter.mpr cand.surface.energy_conservation
  have hsic' : toTuple cand ∈ {t : FullCsiTuple M N | tupleSicFeasible prob order t} := by
    cases order
    · rw [isSicFeasible_indoorFirst, legGainI_eq_tuple, legGainO_eq_tuple] at hsic
      exact hsic
    · rw [isSicFeasible_outdoorFirst, legGainI_eq_tuple, legGainO_eq_tuple] at hsic
      exact hsic
  exact ⟨⟨⟨hbox, hsum⟩, henergy⟩, hsic'⟩

private def ofTuple {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}
    (t : FullCsiTuple M N) (ht : t ∈ tupleFeasibleSet prob order) : FullCsiCandidate M N :=
  ⟨tPI t, tPO t,
    ⟨tBetaT t, tBetaR t, tThetaT t, tThetaR t,
      fun n ↦ (ht.1.1.1.2.2.1 n (Set.mem_univ n)).1,
      fun n ↦ (ht.1.1.1.2.2.2.1 n (Set.mem_univ n)).1,
      fun n ↦ Set.mem_iInter.mp ht.1.2 n,
      fun n ↦ (ht.1.1.1.2.2.2.2.1 n (Set.mem_univ n)).1,
      fun n ↦ (ht.1.1.1.2.2.2.2.1 n (Set.mem_univ n)).2,
      fun n ↦ (ht.1.1.1.2.2.2.2.2.1 n (Set.mem_univ n)).1,
      fun n ↦ (ht.1.1.1.2.2.2.2.2.1 n (Set.mem_univ n)).2⟩,
    ⟨tVec t, ht.1.1.2⟩⟩

private lemma toTuple_ofTuple {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}
    (t : FullCsiTuple M N) (ht : t ∈ tupleFeasibleSet prob order) :
    toTuple (ofTuple t ht) = t := rfl

private lemma ofTuple_isFullCsiFeasible {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}
    (t : FullCsiTuple M N) (ht : t ∈ tupleFeasibleSet prob order) :
    IsFullCsiFeasible prob order (ofTuple t ht) := by
  rw [isFullCsiFeasible_def]
  refine ⟨ht.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2.1.1, ht.1.1.1.2.1.2, ?_⟩
  cases order
  · rw [isSicFeasible_indoorFirst, legGainI_eq_tuple, legGainO_eq_tuple]
    exact ht.2
  · rw [isSicFeasible_outdoorFirst, legGainI_eq_tuple, legGainO_eq_tuple]
    exact ht.2

/-- Compactness of the feasible set and continuity of `minSecrecyCapacity` guarantee existence of a
global fixed-order optimum for Problem `(8)` whenever the base station has at least one antenna
(`0 < M`). -/
theorem exists_isFullCsiOptimal {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (hM : 0 < M) : ∃ cand : FullCsiCandidate M N, IsFullCsiOptimal prob order cand := by
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := (isCompact_tupleFeasibleSet prob order).exists_isMaxOn
    (nonempty_tupleFeasibleSet prob order hM) (continuousOn_tupleMinSecrecy prob order)
  refine ⟨ofTuple tStar htStar_mem, ?_⟩
  rw [isFullCsiOptimal_def]
  refine ⟨ofTuple_isFullCsiFeasible tStar htStar_mem, fun cand' hfeas' ↦ ?_⟩
  rw [minSecrecyCapacity_eq_tuple, minSecrecyCapacity_eq_tuple, toTuple_ofTuple]
  exact htStar_max (toTuple_mem_tupleFeasibleSet hfeas')

/-- Existence of a joint-order global optimum `(order, cand)` for Problem `(8)` whenever `0 < M`. -/
theorem exists_isJointOrderFullCsiOptimal {M N : ℕ} (prob : FullCsiProblem M N) (hM : 0 < M) :
    ∃ (order : SicOrder) (cand : FullCsiCandidate M N),
      IsJointOrderFullCsiOptimal prob order cand := by
  obtain ⟨candI, hI⟩ := exists_isFullCsiOptimal prob .indoorFirst hM
  obtain ⟨candO, hO⟩ := exists_isFullCsiOptimal prob .outdoorFirst hM
  obtain ⟨hIO, hOI⟩ := isJointOrderFullCsiOptimal_of_orders hI hO
  rcases le_total
      (minSecrecyCapacity prob.channel candO.surface candO.beamformer .outdoorFirst
        candO.pI candO.pO)
      (minSecrecyCapacity prob.channel candI.surface candI.beamformer .indoorFirst
        candI.pI candI.pO) with hle | hle
  · exact ⟨.indoorFirst, candI, hIO hle⟩
  · exact ⟨.outdoorFirst, candO, hOI hle⟩

end CompactnessAttainment

/-! ### Algorithm-2, Proposition 2, and Appendix B convergence -/

/-- Alternating trajectory of beamforming iterates `(surface n, beamformer n)` and transmit powers
`(pI n, pO n)` generated by Algorithm-2 for the full-CSI Problem `(8)`. -/
structure AhbSequence {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder) where
  /-- STAR-RIS passive beamforming trajectory $n \mapsto \bm{\Theta}(n)$. -/
  surface : ℕ → StarRisSurface N
  /-- Base-station receive beamforming trajectory $n \mapsto \mathbf{w}(n)$. -/
  beamformer : ℕ → ReceiveBeamformer M
  /-- Indoor transmit power trajectory $n \mapsto P_{\mathrm{I}}(n)$. -/
  pI : ℕ → ℝ
  /-- Outdoor transmit power trajectory $n \mapsto P_{\mathrm{O}}(n)$. -/
  pO : ℕ → ℝ
  /-- Initial full-CSI feasibility at iteration $0$. -/
  init_feasible : IsFullCsiFeasible prob order ⟨pI 0, pO 0, surface 0, beamformer 0⟩
  /-- Feasibility of each beamforming update `(surface (n + 1), beamformer (n + 1))` at fixed
  transmit powers `(pI n, pO n)`. -/
  beamforming_feasible : ∀ n,
    IsFullCsiFeasible prob order ⟨pI n, pO n, surface (n + 1), beamformer (n + 1)⟩
  /-- Non-decrease `(B-1)` of minimum secrecy capacity across each beamforming update step at fixed
  transmit powers. -/
  beamforming_rate_ge : ∀ n,
    minSecrecyCapacity prob.channel (surface n) (beamformer n) order (pI n) (pO n) ≤
      minSecrecyCapacity prob.channel (surface (n + 1)) (beamformer (n + 1)) order (pI n) (pO n)
  /-- Full-CSI power feasibility of `(pI (n + 1), pO (n + 1))` at `(surface (n + 1),
  beamformer (n + 1))`. -/
  power_feasible : ∀ n,
    IsFullPowerFeasible prob (surface (n + 1)) (beamformer (n + 1)) order (pI (n + 1)) (pO (n + 1))
  /-- Global optimality of `(pI (n + 1), pO (n + 1))` over `IsFullPowerFeasible` at
  `(surface (n + 1), beamformer (n + 1))`. -/
  power_optimal : ∀ n pI' pO',
    IsFullPowerFeasible prob (surface (n + 1)) (beamformer (n + 1)) order pI' pO' →
      minSecrecyCapacity prob.channel (surface (n + 1)) (beamformer (n + 1)) order pI' pO' ≤
        minSecrecyCapacity prob.channel (surface (n + 1)) (beamformer (n + 1)) order
          (pI (n + 1)) (pO (n + 1))

namespace AhbSequence

/-- Construct an `AhbSequence` from a trajectory whose power updates follow the closed-form policy
`optimalPowerPolicy` whenever `eveGainI < legGainI` and `eveGainO < legGainO` hold at each
updated beamforming pair. -/
def ofPowerPolicy {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}
    (surface : ℕ → StarRisSurface N) (beamformer : ℕ → ReceiveBeamformer M) (pI pO : ℕ → ℝ)
    (init_feasible : IsFullCsiFeasible prob order ⟨pI 0, pO 0, surface 0, beamformer 0⟩)
    (beamforming_feasible : ∀ n,
      IsFullCsiFeasible prob order ⟨pI n, pO n, surface (n + 1), beamformer (n + 1)⟩)
    (beamforming_rate_ge : ∀ n,
      minSecrecyCapacity prob.channel (surface n) (beamformer n) order (pI n) (pO n) ≤
        minSecrecyCapacity prob.channel (surface (n + 1)) (beamformer (n + 1))
          order (pI n) (pO n))
    (hI : ∀ n, eveGainI prob.channel (surface (n + 1)) <
      legGainI prob.channel (surface (n + 1)) (beamformer (n + 1)))
    (hO : ∀ n, eveGainO prob.channel (surface (n + 1)) <
      legGainO prob.channel (surface (n + 1)) (beamformer (n + 1)))
    (power_update : ∀ n, (pI (n + 1), pO (n + 1)) =
      optimalPowerPolicy prob (surface (n + 1)) (beamformer (n + 1)) order) :
    AhbSequence prob order where
  surface := surface
  beamformer := beamformer
  pI := pI
  pO := pO
  init_feasible := init_feasible
  beamforming_feasible := beamforming_feasible
  beamforming_rate_ge := beamforming_rate_ge
  power_feasible := fun n ↦ by
    have hopt := optimalPowerPolicy_isOptimal prob (surface (n + 1)) (beamformer (n + 1))
      order (hI n) (hO n)
    have h1 : pI (n + 1) = _ := congrArg Prod.fst (power_update n)
    have h2 : pO (n + 1) = _ := congrArg Prod.snd (power_update n)
    rw [h1, h2]; exact hopt.1
  power_optimal := fun n pI' pO' hf ↦ by
    have hopt := optimalPowerPolicy_isOptimal prob (surface (n + 1)) (beamformer (n + 1))
      order (hI n) (hO n)
    have h1 : pI (n + 1) = _ := congrArg Prod.fst (power_update n)
    have h2 : pO (n + 1) = _ := congrArg Prod.snd (power_update n)
    rw [h1, h2]; exact (hopt.2.2.2 pI' pO' hf).2

section OfPowerPolicy
variable {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}
  (surface : ℕ → StarRisSurface N) (beamformer : ℕ → ReceiveBeamformer M) (pI pO : ℕ → ℝ)
  (init_feasible : IsFullCsiFeasible prob order ⟨pI 0, pO 0, surface 0, beamformer 0⟩)
  (beamforming_feasible : ∀ n,
    IsFullCsiFeasible prob order ⟨pI n, pO n, surface (n + 1), beamformer (n + 1)⟩)
  (beamforming_rate_ge : ∀ n,
    minSecrecyCapacity prob.channel (surface n) (beamformer n) order (pI n) (pO n) ≤
      minSecrecyCapacity prob.channel (surface (n + 1)) (beamformer (n + 1)) order (pI n) (pO n))
  (hI : ∀ n, eveGainI prob.channel (surface (n + 1)) <
    legGainI prob.channel (surface (n + 1)) (beamformer (n + 1)))
  (hO : ∀ n, eveGainO prob.channel (surface (n + 1)) <
    legGainO prob.channel (surface (n + 1)) (beamformer (n + 1)))
  (power_update : ∀ n, (pI (n + 1), pO (n + 1)) =
    optimalPowerPolicy prob (surface (n + 1)) (beamformer (n + 1)) order)
@[simp] theorem ofPowerPolicy_surface :
    (ofPowerPolicy surface beamformer pI pO init_feasible beamforming_feasible
      beamforming_rate_ge hI hO power_update).surface = surface := by rfl
@[simp] theorem ofPowerPolicy_beamformer :
    (ofPowerPolicy surface beamformer pI pO init_feasible beamforming_feasible
      beamforming_rate_ge hI hO power_update).beamformer = beamformer := by rfl
@[simp] theorem ofPowerPolicy_pI :
    (ofPowerPolicy surface beamformer pI pO init_feasible beamforming_feasible
      beamforming_rate_ge hI hO power_update).pI = pI := by rfl
@[simp] theorem ofPowerPolicy_pO :
    (ofPowerPolicy surface beamformer pI pO init_feasible beamforming_feasible
      beamforming_rate_ge hI hO power_update).pO = pO := by rfl
end OfPowerPolicy

section Convergence

variable {M N : ℕ} {prob : FullCsiProblem M N} {order : SicOrder}

/-- Minimum secrecy capacity $R_{\mathrm{s},\min}(n)$ along an `AhbSequence`. -/
def minSecrecy (seq : AhbSequence prob order) (n : ℕ) : ℝ :=
  minSecrecyCapacity prob.channel (seq.surface n) (seq.beamformer n) order (seq.pI n) (seq.pO n)

/-- Definitional unfolding of `AhbSequence.minSecrecy`. -/
theorem minSecrecy_def (seq : AhbSequence prob order) (n : ℕ) :
    seq.minSecrecy n =
      minSecrecyCapacity prob.channel (seq.surface n) (seq.beamformer n) order
        (seq.pI n) (seq.pO n) := by rfl

/-- Full-CSI feasibility of every iterate along `seq`. -/
theorem iterate_feasible (seq : AhbSequence prob order) :
    ∀ n, IsFullCsiFeasible prob order ⟨seq.pI n, seq.pO n, seq.surface n, seq.beamformer n⟩ :=
  fun
  | 0 => seq.init_feasible
  | n + 1 =>
      (isFullPowerFeasible_iff_isFullCsiFeasible prob (seq.surface (n + 1))
        (seq.beamformer (n + 1)) order (seq.pI (n + 1)) (seq.pO (n + 1))).mp
        (seq.power_feasible n)

/-- Non-decrease `(B-2)` of minimum secrecy capacity across each power update step. -/
theorem power_step_rate_ge (seq : AhbSequence prob order) (n : ℕ) :
    minSecrecyCapacity prob.channel (seq.surface (n + 1)) (seq.beamformer (n + 1)) order
        (seq.pI n) (seq.pO n) ≤
      minSecrecyCapacity prob.channel (seq.surface (n + 1)) (seq.beamformer (n + 1)) order
        (seq.pI (n + 1)) (seq.pO (n + 1)) :=
  seq.power_optimal n (seq.pI n) (seq.pO n)
    ((isFullPowerFeasible_iff_isFullCsiFeasible prob (seq.surface (n + 1))
      (seq.beamformer (n + 1)) order (seq.pI n) (seq.pO n)).mpr (seq.beamforming_feasible n))

/-- Monotonic non-decrease `(B-3)` of `seq.minSecrecy`. -/
theorem minSecrecy_monotone (seq : AhbSequence prob order) : Monotone seq.minSecrecy := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [minSecrecy_def, minSecrecy_def]
  exact (seq.beamforming_rate_ge n).trans (seq.power_step_rate_ge n)

/-- Uniform finite upper bound `seq.minSecrecy n ≤ fullCsiUpperBound prob`. -/
theorem minSecrecy_le_upperBound (seq : AhbSequence prob order) (n : ℕ) :
    seq.minSecrecy n ≤ fullCsiUpperBound prob := by
  rw [minSecrecy_def]
  exact minSecrecyCapacity_le_fullCsiUpperBound prob order (seq.iterate_feasible n)

/-- Every iterate value of `seq.minSecrecy` is bounded above by any global fixed-order optimum. -/
theorem minSecrecy_le_optimal (seq : AhbSequence prob order) {candStar : FullCsiCandidate M N}
    (hopt : IsFullCsiOptimal prob order candStar) (n : ℕ) :
    seq.minSecrecy n ≤ minSecrecyCapacity prob.channel candStar.surface candStar.beamformer
      order candStar.pI candStar.pO := by
  rw [isFullCsiOptimal_def] at hopt
  rw [minSecrecy_def]
  exact hopt.2 ⟨seq.pI n, seq.pO n, seq.surface n, seq.beamformer n⟩ (seq.iterate_feasible n)

/-- Proposition 2 (Appendix B): convergence of `seq.minSecrecy` to a finite limit in
`[seq.minSecrecy 0, fullCsiUpperBound prob]`. -/
theorem exists_tendsto_minSecrecy (seq : AhbSequence prob order) :
    ∃ L ∈ Set.Icc (seq.minSecrecy 0) (fullCsiUpperBound prob),
      Filter.Tendsto seq.minSecrecy Filter.atTop (nhds L) := by
  have hbdd : BddAbove (Set.range seq.minSecrecy) := by
    refine ⟨fullCsiUpperBound prob, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact seq.minSecrecy_le_upperBound n
  refine ⟨⨆ n, seq.minSecrecy n,
    ⟨le_ciSup hbdd 0, ciSup_le seq.minSecrecy_le_upperBound⟩, ?_⟩
  exact tendsto_atTop_ciSup seq.minSecrecy_monotone hbdd

/-- Finite-step satisfaction of the Algorithm-2 stopping criterion
$|R_{\mathrm{s},\min}(n) - R_{\mathrm{s},\min}(n-1)| \le \varepsilon$ for every
$\varepsilon > 0$. -/
theorem exists_stopping_step (seq : AhbSequence prob order) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, |seq.minSecrecy n - seq.minSecrecy (n - 1)| ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (fullCsiUpperBound prob / ε)
  have hKε : fullCsiUpperBound prob < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ε < seq.minSecrecy (k + 1) - seq.minSecrecy k := by
    intro k
    have hk := hnot (k + 1) (Nat.succ_pos k)
    have hle : seq.minSecrecy k ≤ seq.minSecrecy (k + 1) :=
      seq.minSecrecy_monotone (Nat.le_succ k)
    rwa [Nat.add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr hle)] at hk
  have hsum_ge :
      (K : ℝ) * ε ≤ ∑ k ∈ Finset.range K, (seq.minSecrecy (k + 1) - seq.minSecrecy k) := by
    calc
      (K : ℝ) * ε = ∑ _k ∈ Finset.range K, ε := by simp
      _ ≤ ∑ k ∈ Finset.range K, (seq.minSecrecy (k + 1) - seq.minSecrecy k) :=
            Finset.sum_le_sum fun k _ ↦ (hstep k).le
  have htelesc : (∑ k ∈ Finset.range K, (seq.minSecrecy (k + 1) - seq.minSecrecy k)) =
      seq.minSecrecy K - seq.minSecrecy 0 := Finset.sum_range_sub seq.minSecrecy K
  have h0_nn : 0 ≤ seq.minSecrecy 0 := minSecrecyCapacity_nonneg _ _ _ _ _ _
  linarith [seq.minSecrecy_le_upperBound K]

end Convergence

end AhbSequence

/-! ### Concrete non-degenerate Algorithm-2 instantiation on `sampleFullProblem` -/

private lemma sampleFullProblem_eveGain_lt :
    eveGainI sampleFullProblem.channel sampleSurface <
        legGainI sampleFullProblem.channel sampleSurface sampleBeamformer ∧
      eveGainO sampleFullProblem.channel sampleSurface <
        legGainO sampleFullProblem.channel sampleSurface sampleBeamformer := by
  have hpos := eveGain_lt_legGain_of_minSecrecyCapacity_pos sampleChannel sampleSurface
    sampleBeamformer .indoorFirst (by norm_num) (by norm_num)
    sampleCandidate_minSecrecyCapacity_pos
  rw [sampleFullProblem_channel]
  exact ⟨hpos.2.2.1, hpos.2.2.2.1⟩

private lemma sampleCandidate_eq_mk :
    (⟨sampleCandidate.pI, sampleCandidate.pO, sampleSurface, sampleBeamformer⟩ :
      FullCsiCandidate 2 2) = sampleCandidate :=
  FullCsiCandidate.ext (by simp) (by simp) (by simp) (by simp)

/-- Concrete non-degenerate `AhbSequence` on `sampleFullProblem` under `.indoorFirst`, initialized
at `sampleCandidate` and updating transmit powers via `optimalPowerPolicy`. -/
def sampleAhbSequence : AhbSequence sampleFullProblem .indoorFirst :=
  AhbSequence.ofPowerPolicy (fun _ ↦ sampleSurface) (fun _ ↦ sampleBeamformer)
    (fun
      | 0 => sampleCandidate.pI
      | _ + 1 =>
          (optimalPowerPolicy sampleFullProblem sampleSurface sampleBeamformer .indoorFirst).1)
    (fun
      | 0 => sampleCandidate.pO
      | _ + 1 =>
          (optimalPowerPolicy sampleFullProblem sampleSurface sampleBeamformer .indoorFirst).2)
    (sampleCandidate_eq_mk ▸ sampleCandidate_isFullCsiFeasible)
    (fun
      | 0 => sampleCandidate_eq_mk ▸ sampleCandidate_isFullCsiFeasible
      | _ + 1 => by
          rw [← isFullPowerFeasible_iff_isFullCsiFeasible]
          exact (optimalPowerPolicy_isOptimal sampleFullProblem sampleSurface sampleBeamformer
            .indoorFirst sampleFullProblem_eveGain_lt.1 sampleFullProblem_eveGain_lt.2).1)
    (fun _ ↦ le_rfl) (fun _ ↦ sampleFullProblem_eveGain_lt.1)
    (fun _ ↦ sampleFullProblem_eveGain_lt.2) (fun _ ↦ rfl)

@[simp] theorem sampleAhbSequence_surface (n : ℕ) :
    sampleAhbSequence.surface n = sampleSurface := by rfl
@[simp] theorem sampleAhbSequence_beamformer (n : ℕ) :
    sampleAhbSequence.beamformer n = sampleBeamformer := by rfl
@[simp] theorem sampleAhbSequence_pI_zero : sampleAhbSequence.pI 0 = sampleCandidate.pI := by rfl
@[simp] theorem sampleAhbSequence_pO_zero : sampleAhbSequence.pO 0 = sampleCandidate.pO := by rfl
@[simp] theorem sampleAhbSequence_pI_succ (n : ℕ) : sampleAhbSequence.pI (n + 1) =
    (optimalPowerPolicy sampleFullProblem sampleSurface sampleBeamformer .indoorFirst).1 := by rfl
@[simp] theorem sampleAhbSequence_pO_succ (n : ℕ) : sampleAhbSequence.pO (n + 1) =
    (optimalPowerPolicy sampleFullProblem sampleSurface sampleBeamformer .indoorFirst).2 := by rfl

/-- Strict positivity of the minimum secrecy capacity at iteration `1` of `sampleAhbSequence`. -/
theorem sampleAhbSequence_minSecrecy_one_pos : 0 < sampleAhbSequence.minSecrecy 1 := by
  rw [AhbSequence.minSecrecy_def, sampleAhbSequence_surface, sampleAhbSequence_beamformer,
    sampleAhbSequence_pI_succ, sampleAhbSequence_pO_succ]
  exact (optimalPowerPolicy_isOptimal sampleFullProblem sampleSurface sampleBeamformer
    .indoorFirst sampleFullProblem_eveGain_lt.1 sampleFullProblem_eveGain_lt.2).2.2.1

end Papers.arxiv_2111_02642

end
