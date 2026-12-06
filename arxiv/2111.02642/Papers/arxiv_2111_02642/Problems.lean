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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2111_02642.Signals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Full-CSI and Statistical-CSI Secrecy Optimization Problems

Formalization of the successive interference cancellation (SIC) decoding order constraint, the
full eavesdropping CSI minimum secrecy capacity maximization problem, the statistical
eavesdropping CSI maximum secrecy outage probability (SOP) minimization problem, and structural
finiteness and positivity properties of feasible solutions.

## Main declarations

- `Papers.arxiv_2111_02642.IsSicFeasible`, `Papers.arxiv_2111_02642.isSicFeasible_or_swap`,
  `Papers.arxiv_2111_02642.isSicFeasible_smul`: SIC power-ordering constraint at the BS.
- `Papers.arxiv_2111_02642.FullCsiProblem`, `Papers.arxiv_2111_02642.FullCsiCandidate`,
  `Papers.arxiv_2111_02642.IsFullCsiFeasible`, `Papers.arxiv_2111_02642.IsFullCsiOptimal`,
  `Papers.arxiv_2111_02642.IsJointOrderFullCsiOptimal`,
  `Papers.arxiv_2111_02642.isJointOrderFullCsiOptimal_of_orders`,
  `Papers.arxiv_2111_02642.fullCsiUpperBound`,
  `Papers.arxiv_2111_02642.minSecrecyCapacity_le_fullCsiUpperBound`: full-CSI secrecy
  maximization problem, two-order selection equivalence, and uniform objective upper bound.
- `Papers.arxiv_2111_02642.StatCsiProblem`, `Papers.arxiv_2111_02642.StatCsiProblem.sopI`,
  `Papers.arxiv_2111_02642.StatCsiProblem.sopO`,
  `Papers.arxiv_2111_02642.StatCsiProblem.maxSop`,
  `Papers.arxiv_2111_02642.IsStatCsiFeasible`,
  `Papers.arxiv_2111_02642.IsStatCsiFeasible.pos_powers_and_weights`,
  `Papers.arxiv_2111_02642.IsStatCsiOptimal`,
  `Papers.arxiv_2111_02642.IsJointOrderStatCsiOptimal`: statistical-CSI SOP minimization
  problem, invariance of legitimate SINRs with respect to the eavesdropper realization, and
  positivity of feasible powers and effective fading weights.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section II-A (`STAR_NOMA_PLS_arxiv.tex:166-188`, eqs. `(8a)`–`(8f)`): `IsSicFeasible`,
  `FullCsiProblem`, `FullCsiCandidate`, `IsFullCsiFeasible`, `IsFullCsiOptimal`,
  `IsJointOrderFullCsiOptimal`, `isJointOrderFullCsiOptimal_of_orders`.
- Section II-B & Remark 1 (`STAR_NOMA_PLS_arxiv.tex:189-210`, eqs. `(9)`, `(10a)`–`(10c)`):
  `StatCsiProblem`, `StatCsiProblem.sopI`, `StatCsiProblem.sopO`, `StatCsiProblem.maxSop`,
  `IsStatCsiFeasible`, `IsStatCsiOptimal`, `IsJointOrderStatCsiOptimal`.
- Appendix B (`STAR_NOMA_PLS_arxiv.tex:941`, finite upper bound over feasible set of `(8)`):
  `fullCsiUpperBound`, `minSecrecyCapacity_le_fullCsiUpperBound`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2111_02642

/-! ### SIC decoding order constraint and full-CSI optimization problem -/

/-- SIC decoding order power-ordering constraint at the base station:
when `order = .indoorFirst`, $P_{\mathrm{O}} |\mathbf{w}^H \mathbf{G}^H \bm{\Theta}^{\mathrm{r}}
\mathbf{h}_{\mathrm{O},\mathrm{S}}|^2 \le P_{\mathrm{I}} |\mathbf{w}^H \mathbf{G}^H
\bm{\Theta}^{\mathrm{t}} \mathbf{h}_{\mathrm{I},\mathrm{S}}|^2$; when `order = .outdoorFirst`,
the reverse inequality holds. -/
def IsSicFeasible {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) : Prop :=
  match order with
  | .indoorFirst => pO * legGainO C S w ≤ pI * legGainI C S w
  | .outdoorFirst => pI * legGainI C S w ≤ pO * legGainO C S w

/-- Definitional unfolding of `IsSicFeasible`. -/
theorem isSicFeasible_def {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    IsSicFeasible C S w order pI pO =
      match order with
      | .indoorFirst => pO * legGainO C S w ≤ pI * legGainI C S w
      | .outdoorFirst => pI * legGainI C S w ≤ pO * legGainO C S w := by rfl

/-- SIC feasibility characterization when decoding the indoor user first. -/
@[simp] theorem isSicFeasible_indoorFirst {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) :
    IsSicFeasible C S w .indoorFirst pI pO ↔ pO * legGainO C S w ≤ pI * legGainI C S w := by
  rw [isSicFeasible_def C S w .indoorFirst pI pO]

/-- SIC feasibility characterization when decoding the outdoor user first. -/
@[simp] theorem isSicFeasible_outdoorFirst {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (pI pO : ℝ) :
    IsSicFeasible C S w .outdoorFirst pI pO ↔ pI * legGainI C S w ≤ pO * legGainO C S w := by
  rw [isSicFeasible_def C S w .outdoorFirst pI pO]

/-- Zero transmit powers satisfy SIC feasibility under both decoding orders. -/
@[simp] theorem isSicFeasible_zero {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) :
    IsSicFeasible C S w order 0 0 := by
  cases order
  · simp [isSicFeasible_indoorFirst C S w 0 0]
  · simp [isSicFeasible_outdoorFirst C S w 0 0]

/-- At least one of the two SIC decoding orders (`order` or `order.swap`) is always SIC-feasible. -/
theorem isSicFeasible_or_swap {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    IsSicFeasible C S w order pI pO ∨ IsSicFeasible C S w order.swap pI pO := by
  cases order
  · simpa using le_total (pO * legGainO C S w) (pI * legGainI C S w)
  · simpa using le_total (pI * legGainI C S w) (pO * legGainO C S w)

/-- Scaling both transmit powers by a nonnegative scalar $c \ge 0$ preserves SIC feasibility. -/
theorem isSicFeasible_smul {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) {pI pO c : ℝ} (hc : 0 ≤ c)
    (h : IsSicFeasible C S w order pI pO) :
    IsSicFeasible C S w order (c * pI) (c * pO) := by
  cases order
  · rw [isSicFeasible_indoorFirst] at h ⊢
    calc
      c * pO * legGainO C S w = c * (pO * legGainO C S w) := by ring
      _ ≤ c * (pI * legGainI C S w) := mul_le_mul_of_nonneg_left h hc
      _ = c * pI * legGainI C S w := by ring
  · rw [isSicFeasible_outdoorFirst] at h ⊢
    calc
      c * pI * legGainI C S w = c * (pI * legGainI C S w) := by ring
      _ ≤ c * (pO * legGainO C S w) := mul_le_mul_of_nonneg_left h hc
      _ = c * pO * legGainO C S w := by ring

/-- Instantaneous full-CSI secrecy capacity maximization problem instance, bundling the baseband
channel realization and positive maximal transmit power budgets $P_{\mathrm{I},\max},
P_{\mathrm{O},\max} > 0$. -/
@[ext]
structure FullCsiProblem (M N : ℕ) where
  /-- Full instantaneous CSI channel realization. -/
  channel : StarRisChannel M N
  /-- Maximum transmit power budget $P_{\mathrm{I},\max}$ at the indoor user. -/
  pIMax : ℝ
  /-- Maximum transmit power budget $P_{\mathrm{O},\max}$ at the outdoor user. -/
  pOMax : ℝ
  /-- Strict positivity of the indoor user power budget. -/
  pIMax_pos : 0 < pIMax
  /-- Strict positivity of the outdoor user power budget. -/
  pOMax_pos : 0 < pOMax

/-- Decision variable $(P_{\mathrm{I}}, P_{\mathrm{O}}, \bm{\Theta}^{\mathrm{t}},
\bm{\Theta}^{\mathrm{r}}, \mathbf{w})$ for the secrecy beamforming optimization problems,
incorporating the unit-norm receive beamformer and STAR-RIS amplitude/phase constraints. -/
@[ext]
structure FullCsiCandidate (M N : ℕ) where
  /-- Transmit power $P_{\mathrm{I}}$ at the indoor user. -/
  pI : ℝ
  /-- Transmit power $P_{\mathrm{O}}$ at the outdoor user. -/
  pO : ℝ
  /-- Energy-splitting STAR-RIS amplitude and phase configuration. -/
  surface : StarRisSurface N
  /-- Unit-norm base-station receive beamformer. -/
  beamformer : ReceiveBeamformer M

/-- Feasibility predicate for the full-CSI optimization problem under a fixed SIC decoding order:
$0 \le P_{\mathrm{I}} \le P_{\mathrm{I},\max}$, $0 \le P_{\mathrm{O}} \le P_{\mathrm{O},\max}$,
and SIC decoding order constraint. -/
def IsFullCsiFeasible {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  0 ≤ cand.pI ∧ cand.pI ≤ prob.pIMax ∧
    0 ≤ cand.pO ∧ cand.pO ≤ prob.pOMax ∧
    IsSicFeasible prob.channel cand.surface cand.beamformer order cand.pI cand.pO

/-- Definitional unfolding of `IsFullCsiFeasible`. -/
theorem isFullCsiFeasible_def {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsFullCsiFeasible prob order cand =
      (0 ≤ cand.pI ∧ cand.pI ≤ prob.pIMax ∧ 0 ≤ cand.pO ∧ cand.pO ≤ prob.pOMax ∧
        IsSicFeasible prob.channel cand.surface cand.beamformer order cand.pI cand.pO) := by rfl

/-- Explicit finite upper bound on the minimum secrecy capacity achievable over the feasible set
of `prob`. -/
def fullCsiUpperBound {M N : ℕ} (prob : FullCsiProblem M N) : ℝ :=
  channelCapacity ((prob.pIMax *
    ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
      (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar) + 1

/-- Definitional unfolding of `fullCsiUpperBound`. -/
theorem fullCsiUpperBound_def {M N : ℕ} (prob : FullCsiProblem M N) :
    fullCsiUpperBound prob =
      channelCapacity ((prob.pIMax *
        ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
          (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar) + 1 := by rfl

/-- Strict positivity of `fullCsiUpperBound`. -/
theorem fullCsiUpperBound_pos {M N : ℕ} (prob : FullCsiProblem M N) :
    0 < fullCsiUpperBound prob := by
  rw [fullCsiUpperBound_def]
  have hcap : 0 ≤ channelCapacity ((prob.pIMax *
      ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
        (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar) := by
    refine channelCapacity_nonneg (div_nonneg (mul_nonneg prob.pIMax_pos.le ?_)
      prob.channel.noiseVar_nonneg)
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Every feasible candidate of `prob` has `minSecrecyCapacity` bounded above by the finite
positive constant `fullCsiUpperBound prob`. -/
theorem minSecrecyCapacity_le_fullCsiUpperBound {M N : ℕ} (prob : FullCsiProblem M N)
    (order : SicOrder) {cand : FullCsiCandidate M N} (hfeas : IsFullCsiFeasible prob order cand) :
    minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO ≤
      fullCsiUpperBound prob := by
  rw [isFullCsiFeasible_def] at hfeas
  rcases hfeas with ⟨hpI0, hpIMax, hpO0, _, _⟩
  have hsinr_nn : 0 ≤ sinrI prob.channel cand.surface cand.beamformer order cand.pI cand.pO :=
    sinrI_nonneg prob.channel cand.surface cand.beamformer order hpI0 hpO0
  have heve_nn : 0 ≤ eveSnrI prob.channel cand.surface cand.pI :=
    eveSnrI_nonneg prob.channel cand.surface hpI0
  have hsinr_le : sinrI prob.channel cand.surface cand.beamformer order cand.pI cand.pO ≤
      (prob.pIMax * ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
        (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar := by
    rw [sinrI_eq]
    have hden_ge : prob.channel.noiseVar ≤
        order.uI * cand.pO * legGainO prob.channel cand.surface cand.beamformer +
          prob.channel.noiseVar :=
      le_add_of_nonneg_left (mul_nonneg (mul_nonneg order.uI_nonneg hpO0)
        (legGainO_nonneg prob.channel cand.surface cand.beamformer))
    calc
      (cand.pI * legGainI prob.channel cand.surface cand.beamformer) /
          (order.uI * cand.pO * legGainO prob.channel cand.surface cand.beamformer +
            prob.channel.noiseVar)
        ≤ (cand.pI * legGainI prob.channel cand.surface cand.beamformer) /
            prob.channel.noiseVar :=
              div_le_div_of_nonneg_left
                (mul_nonneg hpI0 (legGainI_nonneg prob.channel cand.surface cand.beamformer))
                prob.channel.noiseVar_pos hden_ge
      _ ≤ (prob.pIMax * ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
            (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar := by
              refine div_le_div_of_nonneg_right ?_ prob.channel.noiseVar_nonneg
              exact mul_le_mul hpIMax
                (legGainI_le_channelBound prob.channel cand.surface cand.beamformer)
                (legGainI_nonneg prob.channel cand.surface cand.beamformer) prob.pIMax_pos.le
  calc
    minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO
      ≤ secrecyCapacityI prob.channel cand.surface cand.beamformer order cand.pI cand.pO :=
          minSecrecyCapacity_le_I _ _ _ _ _ _
    _ ≤ channelCapacity (sinrI prob.channel cand.surface cand.beamformer order cand.pI cand.pO) :=
          by rw [secrecyCapacityI_def]; exact secrecyCapacity_le_channelCapacity hsinr_nn heve_nn
    _ ≤ channelCapacity ((prob.pIMax *
          ((∑ m : Fin M, ∑ n : Fin N, ‖prob.channel.G n m‖ ^ 2) *
            (∑ n : Fin N, ‖prob.channel.hI n‖ ^ 2))) / prob.channel.noiseVar) :=
          channelCapacity_mono hsinr_nn hsinr_le
    _ ≤ fullCsiUpperBound prob := by rw [fullCsiUpperBound_def]; linarith

/-- Optimality predicate for the full-CSI optimization problem under a fixed SIC decoding order. -/
def IsFullCsiOptimal {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  IsFullCsiFeasible prob order cand ∧
    ∀ cand' : FullCsiCandidate M N, IsFullCsiFeasible prob order cand' →
      minSecrecyCapacity prob.channel cand'.surface cand'.beamformer order cand'.pI cand'.pO ≤
        minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO

/-- Definitional unfolding of `IsFullCsiOptimal`. -/
theorem isFullCsiOptimal_def {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsFullCsiOptimal prob order cand =
      (IsFullCsiFeasible prob order cand ∧
        ∀ cand' : FullCsiCandidate M N, IsFullCsiFeasible prob order cand' →
          minSecrecyCapacity prob.channel cand'.surface cand'.beamformer order cand'.pI cand'.pO ≤
            minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO) :=
  by rfl

/-- Joint optimality over both the SIC decoding order and the beamforming/power variables in the
full-CSI problem. -/
def IsJointOrderFullCsiOptimal {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  IsFullCsiFeasible prob order cand ∧
    ∀ (order' : SicOrder) (cand' : FullCsiCandidate M N), IsFullCsiFeasible prob order' cand' →
      minSecrecyCapacity prob.channel cand'.surface cand'.beamformer order' cand'.pI cand'.pO ≤
        minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO

/-- Definitional unfolding of `IsJointOrderFullCsiOptimal`. -/
theorem isJointOrderFullCsiOptimal_def {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsJointOrderFullCsiOptimal prob order cand =
      (IsFullCsiFeasible prob order cand ∧
        ∀ (order' : SicOrder) (cand' : FullCsiCandidate M N),
          IsFullCsiFeasible prob order' cand' →
            minSecrecyCapacity prob.channel cand'.surface cand'.beamformer order'
              cand'.pI cand'.pO ≤
            minSecrecyCapacity prob.channel cand.surface cand.beamformer order cand.pI cand.pO) :=
  by rfl

/-- Joint-order optimality implies fixed-order optimality for the chosen SIC decoding order. -/
theorem IsJointOrderFullCsiOptimal.isFullCsiOptimal {M N : ℕ} {prob : FullCsiProblem M N}
    {order : SicOrder} {cand : FullCsiCandidate M N}
    (h : IsJointOrderFullCsiOptimal prob order cand) : IsFullCsiOptimal prob order cand := by
  rw [isJointOrderFullCsiOptimal_def] at h
  rw [isFullCsiOptimal_def]
  exact ⟨h.1, fun cand' hfeas ↦ h.2 order cand' hfeas⟩

/-- Selecting the higher-secrecy-rate solution between fixed-order optima for `.indoorFirst` and
`.outdoorFirst` yields a joint-order optimal solution. -/
theorem isJointOrderFullCsiOptimal_of_orders {M N : ℕ} {prob : FullCsiProblem M N}
    {candI candO : FullCsiCandidate M N}
    (hI : IsFullCsiOptimal prob .indoorFirst candI)
    (hO : IsFullCsiOptimal prob .outdoorFirst candO) :
    (minSecrecyCapacity prob.channel candO.surface candO.beamformer .outdoorFirst candO.pI candO.pO
        ≤ minSecrecyCapacity prob.channel candI.surface candI.beamformer .indoorFirst
            candI.pI candI.pO →
      IsJointOrderFullCsiOptimal prob .indoorFirst candI) ∧
    (minSecrecyCapacity prob.channel candI.surface candI.beamformer .indoorFirst candI.pI candI.pO
        ≤ minSecrecyCapacity prob.channel candO.surface candO.beamformer .outdoorFirst
            candO.pI candO.pO →
      IsJointOrderFullCsiOptimal prob .outdoorFirst candO) := by
  rw [isFullCsiOptimal_def] at hI hO
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [isJointOrderFullCsiOptimal_def]
    refine ⟨hI.1, fun order' cand' hfeas ↦ ?_⟩
    cases order'
    · exact hI.2 cand' hfeas
    · exact (hO.2 cand' hfeas).trans hle
  · rw [isJointOrderFullCsiOptimal_def]
    refine ⟨hO.1, fun order' cand' hfeas ↦ ?_⟩
    cases order'
    · exact (hI.2 cand' hfeas).trans hle
    · exact hO.2 cand' hfeas

/-! ### Statistical-CSI SOP and optimization problem -/

/-- Statistical-CSI secrecy outage probability (SOP) minimization problem instance, carrying
deterministic legitimate channel components, path-loss factors $L_{\mathrm{E},\mathrm{S}},
L_{\mathrm{I},\mathrm{S}}, L_{\mathrm{O},\mathrm{S}} > 0$, noise variance $\sigma^2 > 0$,
power budgets, constant codeword/secrecy rates $0 \le R_{\mathrm{s},\rho} < R_{\mathrm{c},\rho}$,
and a probability measure on the small-scale eavesdropping channel vector
$\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \in \mathbb{C}^N$. -/
@[ext]
structure StatCsiProblem (M N : ℕ) where
  /-- Channel matrix $\mathbf{G} \in \mathbb{C}^{N \times M}$ from STAR-RIS to BS. -/
  G : Matrix (Fin N) (Fin M) ℂ
  /-- Small-scale channel vector $\tilde{\mathbf{h}}_{\mathrm{I},\mathrm{S}} \in \mathbb{C}^N$. -/
  hTildeI : Fin N → ℂ
  /-- Small-scale channel vector $\tilde{\mathbf{h}}_{\mathrm{O},\mathrm{S}} \in \mathbb{C}^N$. -/
  hTildeO : Fin N → ℂ
  /-- Large-scale path-loss factor $L_{\mathrm{E},\mathrm{S}} > 0$ for the eavesdropper link. -/
  pathLossE : ℝ
  /-- Large-scale path-loss factor $L_{\mathrm{I},\mathrm{S}} > 0$ for the indoor user link. -/
  pathLossI : ℝ
  /-- Large-scale path-loss factor $L_{\mathrm{O},\mathrm{S}} > 0$ for the outdoor user link. -/
  pathLossO : ℝ
  /-- Receiver noise variance $\sigma^2 > 0$. -/
  noiseVar : ℝ
  /-- Maximum transmit power budget $P_{\mathrm{I},\max} > 0$ at the indoor user. -/
  pIMax : ℝ
  /-- Maximum transmit power budget $P_{\mathrm{O},\max} > 0$ at the outdoor user. -/
  pOMax : ℝ
  /-- Constant codeword rate $R_{\mathrm{c},\mathrm{I}}$ for the indoor user. -/
  rcI : ℝ
  /-- Constant codeword rate $R_{\mathrm{c},\mathrm{O}}$ for the outdoor user. -/
  rcO : ℝ
  /-- Target secrecy rate $R_{\mathrm{s},\mathrm{I}}$ for the indoor user. -/
  rsI : ℝ
  /-- Target secrecy rate $R_{\mathrm{s},\mathrm{O}}$ for the outdoor user. -/
  rsO : ℝ
  /-- Probability distribution of $\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}}$. -/
  eveMeasure : Measure (Fin N → ℂ)
  /-- Positivity of $L_{\mathrm{E},\mathrm{S}}$. -/
  pathLossE_pos : 0 < pathLossE
  /-- Positivity of $L_{\mathrm{I},\mathrm{S}}$. -/
  pathLossI_pos : 0 < pathLossI
  /-- Positivity of $L_{\mathrm{O},\mathrm{S}}$. -/
  pathLossO_pos : 0 < pathLossO
  /-- Positivity of $\sigma^2$. -/
  noiseVar_pos : 0 < noiseVar
  /-- Positivity of $P_{\mathrm{I},\max}$. -/
  pIMax_pos : 0 < pIMax
  /-- Positivity of $P_{\mathrm{O},\max}$. -/
  pOMax_pos : 0 < pOMax
  /-- Nonnegativity of $R_{\mathrm{s},\mathrm{I}}$. -/
  rsI_nonneg : 0 ≤ rsI
  /-- Strict ordering $R_{\mathrm{s},\mathrm{I}} < R_{\mathrm{c},\mathrm{I}}$. -/
  rsI_lt_rcI : rsI < rcI
  /-- Nonnegativity of $R_{\mathrm{s},\mathrm{O}}$. -/
  rsO_nonneg : 0 ≤ rsO
  /-- Strict ordering $R_{\mathrm{s},\mathrm{O}} < R_{\mathrm{c},\mathrm{O}}$. -/
  rsO_lt_rcO : rsO < rcO
  /-- Probability measure instance witness on `eveMeasure`. -/
  isProb : IsProbabilityMeasure eveMeasure

namespace StatCsiProblem

/-- Probability measure instance on `prob.eveMeasure`. -/
instance instIsProbabilityMeasureEveMeasure {M N : ℕ} (prob : StatCsiProblem M N) :
    IsProbabilityMeasure prob.eveMeasure := prob.isProb

/-- Strict positivity of the indoor codeword rate $R_{\mathrm{c},\mathrm{I}} > 0$. -/
theorem rcI_pos {M N : ℕ} (prob : StatCsiProblem M N) : 0 < prob.rcI :=
  lt_of_le_of_lt prob.rsI_nonneg prob.rsI_lt_rcI

/-- Strict positivity of the outdoor codeword rate $R_{\mathrm{c},\mathrm{O}} > 0$. -/
theorem rcO_pos {M N : ℕ} (prob : StatCsiProblem M N) : 0 < prob.rcO :=
  lt_of_le_of_lt prob.rsO_nonneg prob.rsO_lt_rcO

/-- Instantaneous channel realization induced by a small-scale eavesdropper channel sample
$\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}}$, scaling $\tilde{\mathbf{h}}_{\mathrm{I},\mathrm{S}}$,
$\tilde{\mathbf{h}}_{\mathrm{O},\mathrm{S}}$, and $\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}}$ by
$L_{\mathrm{I},\mathrm{S}}$, $L_{\mathrm{O},\mathrm{S}}$, and $L_{\mathrm{E},\mathrm{S}}$. -/
def legChannel {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) : StarRisChannel M N where
  G := prob.G
  hI := (prob.pathLossI : ℂ) • prob.hTildeI
  hO := (prob.pathLossO : ℂ) • prob.hTildeO
  hE := (prob.pathLossE : ℂ) • hE
  noiseVar := prob.noiseVar
  noiseVar_pos := prob.noiseVar_pos

/-- Definitional unfolding of `StatCsiProblem.legChannel`. -/
theorem legChannel_def {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    prob.legChannel hE = {
      G := prob.G, hI := (prob.pathLossI : ℂ) • prob.hTildeI,
      hO := (prob.pathLossO : ℂ) • prob.hTildeO, hE := (prob.pathLossE : ℂ) • hE,
      noiseVar := prob.noiseVar, noiseVar_pos := prob.noiseVar_pos
    } := by rfl

@[simp] theorem legChannel_G {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    (prob.legChannel hE).G = prob.G := by rfl
@[simp] theorem legChannel_hI {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    (prob.legChannel hE).hI = (prob.pathLossI : ℂ) • prob.hTildeI := by rfl
@[simp] theorem legChannel_hO {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    (prob.legChannel hE).hO = (prob.pathLossO : ℂ) • prob.hTildeO := by rfl
@[simp] theorem legChannel_hE {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    (prob.legChannel hE).hE = (prob.pathLossE : ℂ) • hE := by rfl
@[simp] theorem legChannel_noiseVar {M N : ℕ} (prob : StatCsiProblem M N) (hE : Fin N → ℂ) :
    (prob.legChannel hE).noiseVar = prob.noiseVar := by rfl

/-- Secrecy outage event $\{ \tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \mid
R_{\mathrm{c},\mathrm{I}} - C_{\mathrm{E},\mathrm{I}} < R_{\mathrm{s},\mathrm{I}} \}$ for the
indoor user. -/
def sopEventI {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    Set (Fin N → ℂ) :=
  {hE | prob.rcI - channelCapacity (eveSnrI (prob.legChannel hE) S pI) < prob.rsI}

/-- Definitional unfolding of `StatCsiProblem.sopEventI`. -/
theorem sopEventI_def {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    prob.sopEventI S pI =
      {hE | prob.rcI - channelCapacity (eveSnrI (prob.legChannel hE) S pI) < prob.rsI} := by rfl

/-- Membership characterization for `StatCsiProblem.sopEventI`. -/
@[simp] theorem mem_sopEventI_iff {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (pI : ℝ) (hE : Fin N → ℂ) : hE ∈ prob.sopEventI S pI ↔
      prob.rcI - channelCapacity (eveSnrI (prob.legChannel hE) S pI) < prob.rsI := by
  rw [sopEventI_def prob S pI]; rfl

/-- Secrecy outage event $\{ \tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \mid
R_{\mathrm{c},\mathrm{O}} - C_{\mathrm{E},\mathrm{O}} < R_{\mathrm{s},\mathrm{O}} \}$ for the
outdoor user. -/
def sopEventO {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    Set (Fin N → ℂ) :=
  {hE | prob.rcO - channelCapacity (eveSnrO (prob.legChannel hE) S pO) < prob.rsO}

/-- Definitional unfolding of `StatCsiProblem.sopEventO`. -/
theorem sopEventO_def {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    prob.sopEventO S pO =
      {hE | prob.rcO - channelCapacity (eveSnrO (prob.legChannel hE) S pO) < prob.rsO} := by rfl

/-- Membership characterization for `StatCsiProblem.sopEventO`. -/
@[simp] theorem mem_sopEventO_iff {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (pO : ℝ) (hE : Fin N → ℂ) : hE ∈ prob.sopEventO S pO ↔
      prob.rcO - channelCapacity (eveSnrO (prob.legChannel hE) S pO) < prob.rsO := by
  rw [sopEventO_def prob S pO]; rfl

/-- Secrecy outage probability $P_{\mathrm{SOP},\mathrm{I}} =
\mathbb{P}(R_{\mathrm{c},\mathrm{I}} - C_{\mathrm{E},\mathrm{I}} < R_{\mathrm{s},\mathrm{I}})$
for the indoor user. -/
def sopI {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) : ℝ :=
  Measure.real prob.eveMeasure (prob.sopEventI S pI)

/-- Definitional unfolding of `StatCsiProblem.sopI`. -/
theorem sopI_def {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    prob.sopI S pI = Measure.real prob.eveMeasure (prob.sopEventI S pI) := by rfl

/-- Lower probability bound $0 \le P_{\mathrm{SOP},\mathrm{I}}$. -/
theorem sopI_nonneg {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    0 ≤ prob.sopI S pI := by
  rw [sopI_def prob S pI]
  exact measureReal_nonneg

/-- Upper probability bound $P_{\mathrm{SOP},\mathrm{I}} \le 1$. -/
theorem sopI_le_one {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    prob.sopI S pI ≤ 1 := by
  rw [sopI_def prob S pI]
  exact measureReal_le_one

/-- Unit-interval membership $P_{\mathrm{SOP},\mathrm{I}} \in [0, 1]$. -/
theorem sopI_mem_Icc {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    prob.sopI S pI ∈ Set.Icc 0 1 := ⟨prob.sopI_nonneg S pI, prob.sopI_le_one S pI⟩

/-- Secrecy outage probability $P_{\mathrm{SOP},\mathrm{O}} =
\mathbb{P}(R_{\mathrm{c},\mathrm{O}} - C_{\mathrm{E},\mathrm{O}} < R_{\mathrm{s},\mathrm{O}})$
for the outdoor user. -/
def sopO {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) : ℝ :=
  Measure.real prob.eveMeasure (prob.sopEventO S pO)

/-- Definitional unfolding of `StatCsiProblem.sopO`. -/
theorem sopO_def {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    prob.sopO S pO = Measure.real prob.eveMeasure (prob.sopEventO S pO) := by rfl

/-- Lower probability bound $0 \le P_{\mathrm{SOP},\mathrm{O}}$. -/
theorem sopO_nonneg {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    0 ≤ prob.sopO S pO := by
  rw [sopO_def prob S pO]
  exact measureReal_nonneg

/-- Upper probability bound $P_{\mathrm{SOP},\mathrm{O}} \le 1$. -/
theorem sopO_le_one {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    prob.sopO S pO ≤ 1 := by
  rw [sopO_def prob S pO]
  exact measureReal_le_one

/-- Unit-interval membership $P_{\mathrm{SOP},\mathrm{O}} \in [0, 1]$. -/
theorem sopO_mem_Icc {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    prob.sopO S pO ∈ Set.Icc 0 1 := ⟨prob.sopO_nonneg S pO, prob.sopO_le_one S pO⟩

/-- Worst-case secrecy outage probability
$\max(P_{\mathrm{SOP},\mathrm{I}}, P_{\mathrm{SOP},\mathrm{O}})$
minimized in the statistical-CSI problem. -/
def maxSop {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI pO : ℝ) : ℝ :=
  max (prob.sopI S pI) (prob.sopO S pO)

/-- Definitional unfolding of `StatCsiProblem.maxSop`. -/
theorem maxSop_def {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI pO : ℝ) :
    prob.maxSop S pI pO = max (prob.sopI S pI) (prob.sopO S pO) := by rfl

/-- Lower bound $0 \le \max(P_{\mathrm{SOP},\mathrm{I}}, P_{\mathrm{SOP},\mathrm{O}})$. -/
theorem maxSop_nonneg {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI pO : ℝ) :
    0 ≤ prob.maxSop S pI pO := by
  rw [maxSop_def]
  exact le_max_of_le_left (prob.sopI_nonneg S pI)

/-- Upper bound $\max(P_{\mathrm{SOP},\mathrm{I}}, P_{\mathrm{SOP},\mathrm{O}}) \le 1$. -/
theorem maxSop_le_one {M N : ℕ} (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI pO : ℝ) :
    prob.maxSop S pI pO ≤ 1 := by
  rw [maxSop_def]
  exact max_le (prob.sopI_le_one S pI) (prob.sopO_le_one S pO)

end StatCsiProblem

/-! #### Invariance of legitimate SINRs and SIC feasibility with respect to `hE` -/

section LegChannelInvariance

variable {M N : ℕ}

/-- The effective indoor legitimate channel vector is independent of `hE`. -/
theorem effChannelI_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) :
    effChannelI (prob.legChannel hE₁) S = effChannelI (prob.legChannel hE₂) S := by
  simp [effChannelI_def (prob.legChannel hE₁) S, effChannelI_def (prob.legChannel hE₂) S]

/-- The effective outdoor legitimate channel vector is independent of `hE`. -/
theorem effChannelO_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) :
    effChannelO (prob.legChannel hE₁) S = effChannelO (prob.legChannel hE₂) S := by
  simp [effChannelO_def (prob.legChannel hE₁) S, effChannelO_def (prob.legChannel hE₂) S]

/-- The indoor legitimate channel gain is independent of `hE`. -/
theorem legGainI_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    legGainI (prob.legChannel hE₁) S w = legGainI (prob.legChannel hE₂) S w := by
  simp [legGainI_def (prob.legChannel hE₁) S w, legGainI_def (prob.legChannel hE₂) S w,
    effChannelI_legChannel prob hE₁ hE₂ S]

/-- The outdoor legitimate channel gain is independent of `hE`. -/
theorem legGainO_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    legGainO (prob.legChannel hE₁) S w = legGainO (prob.legChannel hE₂) S w := by
  simp [legGainO_def (prob.legChannel hE₁) S w, legGainO_def (prob.legChannel hE₂) S w,
    effChannelO_legChannel prob hE₁ hE₂ S]

/-- The indoor legitimate SINR `sinrI` is independent of `hE`. -/
theorem sinrI_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    sinrI (prob.legChannel hE₁) S w order pI pO =
      sinrI (prob.legChannel hE₂) S w order pI pO := by
  simp only [sinrI_def, StatCsiProblem.legChannel_noiseVar,
    legGainI_legChannel prob hE₁ hE₂ S w, legGainO_legChannel prob hE₁ hE₂ S w]

/-- The outdoor legitimate SINR `sinrO` is independent of `hE`. -/
theorem sinrO_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    sinrO (prob.legChannel hE₁) S w order pI pO =
      sinrO (prob.legChannel hE₂) S w order pI pO := by
  simp only [sinrO_def, StatCsiProblem.legChannel_noiseVar,
    legGainI_legChannel prob hE₁ hE₂ S w, legGainO_legChannel prob hE₁ hE₂ S w]

/-- The SIC decoding order constraint `IsSicFeasible` is independent of `hE`. -/
theorem isSicFeasible_legChannel (prob : StatCsiProblem M N) (hE₁ hE₂ : Fin N → ℂ)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    IsSicFeasible (prob.legChannel hE₁) S w order pI pO ↔
      IsSicFeasible (prob.legChannel hE₂) S w order pI pO := by
  cases order <;>
    simp [legGainI_legChannel prob hE₁ hE₂ S w, legGainO_legChannel prob hE₁ hE₂ S w]

end LegChannelInvariance

/-- Feasibility predicate for the statistical-CSI SOP minimization problem: power budgets, SIC
decoding order constraint, and constant codeword rate constraints
$R_{\mathrm{c},\rho} \le \log_2(1 + \gamma_\rho)$ for $\rho \in \{\mathrm{I}, \mathrm{O}\}$. -/
def IsStatCsiFeasible {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  0 ≤ cand.pI ∧ cand.pI ≤ prob.pIMax ∧
    0 ≤ cand.pO ∧ cand.pO ≤ prob.pOMax ∧
    IsSicFeasible (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO ∧
    prob.rcI ≤ channelCapacity
      (sinrI (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO) ∧
    prob.rcO ≤ channelCapacity
      (sinrO (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO)

/-- Definitional unfolding of `IsStatCsiFeasible`. -/
theorem isStatCsiFeasible_def {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsStatCsiFeasible prob order cand =
      (0 ≤ cand.pI ∧ cand.pI ≤ prob.pIMax ∧ 0 ≤ cand.pO ∧ cand.pO ≤ prob.pOMax ∧
        IsSicFeasible (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO ∧
        prob.rcI ≤ channelCapacity
          (sinrI (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO) ∧
        prob.rcO ≤ channelCapacity
          (sinrO (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO)) := by rfl

/-- Equivalence showing `IsStatCsiFeasible` is invariant across all eavesdropper channel
realizations `hE : Fin N → ℂ`. -/
theorem isStatCsiFeasible_iff_forall_hE {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsStatCsiFeasible prob order cand ↔
      ∀ hE : Fin N → ℂ, 0 ≤ cand.pI ∧ cand.pI ≤ prob.pIMax ∧
        0 ≤ cand.pO ∧ cand.pO ≤ prob.pOMax ∧
        IsSicFeasible (prob.legChannel hE) cand.surface cand.beamformer order cand.pI cand.pO ∧
        prob.rcI ≤ channelCapacity
          (sinrI (prob.legChannel hE) cand.surface cand.beamformer order cand.pI cand.pO) ∧
        prob.rcO ≤ channelCapacity
          (sinrO (prob.legChannel hE) cand.surface cand.beamformer order cand.pI cand.pO) := by
  rw [isStatCsiFeasible_def]
  constructor
  · intro h hE
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_⟩
    · exact (isSicFeasible_legChannel prob 0 hE cand.surface cand.beamformer
        order cand.pI cand.pO).mp h.2.2.2.2.1
    · rw [← sinrI_legChannel prob 0 hE cand.surface cand.beamformer order cand.pI cand.pO]
      exact h.2.2.2.2.2.1
    · rw [← sinrO_legChannel prob 0 hE cand.surface cand.beamformer order cand.pI cand.pO]
      exact h.2.2.2.2.2.2
  · intro h
    exact h 0

/-- Every feasible statistical-CSI candidate has strictly positive transmit powers, strictly
positive legitimate effective gains, and strictly positive weighted small-scale channel norms. -/
theorem IsStatCsiFeasible.pos_powers_and_weights {M N : ℕ} {prob : StatCsiProblem M N}
    {order : SicOrder} {cand : FullCsiCandidate M N} (h : IsStatCsiFeasible prob order cand) :
    0 < cand.pI ∧ 0 < cand.pO ∧
      0 < legGainI (prob.legChannel 0) cand.surface cand.beamformer ∧
      0 < legGainO (prob.legChannel 0) cand.surface cand.beamformer ∧
      0 < (∑ n : Fin N, cand.surface.betaT n * ‖prob.hTildeI n‖ ^ 2) ∧
      0 < (∑ n : Fin N, cand.surface.betaR n * ‖prob.hTildeO n‖ ^ 2) := by
  rw [isStatCsiFeasible_def] at h
  rcases h with ⟨hpI0, _, hpO0, _, _, hrcI, hrcO⟩
  have hsinrI_nn := sinrI_nonneg (prob.legChannel 0) cand.surface cand.beamformer order hpI0 hpO0
  have hsinrO_nn := sinrO_nonneg (prob.legChannel 0) cand.surface cand.beamformer order hpI0 hpO0
  have hsinrI_pos :
      0 < sinrI (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO := by
    by_contra hle
    have hzero : sinrI (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO = 0 :=
      le_antisymm (not_lt.mp hle) hsinrI_nn
    rw [hzero, channelCapacity_zero] at hrcI
    linarith [prob.rcI_pos]
  have hsinrO_pos :
      0 < sinrO (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO := by
    by_contra hle
    have hzero : sinrO (prob.legChannel 0) cand.surface cand.beamformer order cand.pI cand.pO = 0 :=
      le_antisymm (not_lt.mp hle) hsinrO_nn
    rw [hzero, channelCapacity_zero] at hrcO
    linarith [prob.rcO_pos]
  rw [sinrI_eq] at hsinrI_pos
  rw [sinrO_eq] at hsinrO_pos
  have hdenI_pos : 0 < order.uI * cand.pO *
      legGainO (prob.legChannel 0) cand.surface cand.beamformer +
      (prob.legChannel 0).noiseVar := by
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg order.uI_nonneg hpO0) (legGainO_nonneg _ _ _)) prob.noiseVar_pos
  have hdenO_pos : 0 < order.uO * cand.pI *
      legGainI (prob.legChannel 0) cand.surface cand.beamformer +
      (prob.legChannel 0).noiseVar := by
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg order.uO_nonneg hpI0) (legGainI_nonneg _ _ _)) prob.noiseVar_pos
  have hnumI_pos : 0 < cand.pI * legGainI (prob.legChannel 0) cand.surface cand.beamformer :=
    (div_pos_iff_of_pos_right hdenI_pos).mp hsinrI_pos
  have hnumO_pos : 0 < cand.pO * legGainO (prob.legChannel 0) cand.surface cand.beamformer :=
    (div_pos_iff_of_pos_right hdenO_pos).mp hsinrO_pos
  have hpI_pos : 0 < cand.pI := pos_of_mul_pos_left hnumI_pos (legGainI_nonneg _ _ _)
  have hgI_pos : 0 < legGainI (prob.legChannel 0) cand.surface cand.beamformer :=
    pos_of_mul_pos_right hnumI_pos hpI0
  have hpO_pos : 0 < cand.pO := pos_of_mul_pos_left hnumO_pos (legGainO_nonneg _ _ _)
  have hgO_pos : 0 < legGainO (prob.legChannel 0) cand.surface cand.beamformer :=
    pos_of_mul_pos_right hnumO_pos hpO0
  have hwI_pos : 0 < (∑ n : Fin N, cand.surface.betaT n * ‖prob.hTildeI n‖ ^ 2) := by
    have hnn : ∀ n : Fin N, 0 ≤ cand.surface.betaT n * ‖prob.hTildeI n‖ ^ 2 :=
      fun n ↦ mul_nonneg (cand.surface.betaT_nonneg n) (sq_nonneg _)
    by_contra hle
    have hsum0 : (∑ n : Fin N, cand.surface.betaT n * ‖prob.hTildeI n‖ ^ 2) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun n _ ↦ hnn n)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ hnn n)).mp hsum0
    have hvec0 : cand.surface.matT *ᵥ (prob.legChannel 0).hI = 0 := by
      ext n
      have hn0 := hall0 n (Finset.mem_univ n)
      have hnorm : ‖cand.surface.vecT n * prob.hTildeI n‖ ^ 2 = 0 := by
        rw [norm_mul, mul_pow, cand.surface.normSq_vecT n]
        exact hn0
      have hmul0 : cand.surface.vecT n * prob.hTildeI n = 0 := by
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      simp only [StarRisSurface.matT_mulVec, StatCsiProblem.legChannel_hI, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      calc
        cand.surface.vecT n * ((prob.pathLossI : ℂ) * prob.hTildeI n)
          = (prob.pathLossI : ℂ) * (cand.surface.vecT n * prob.hTildeI n) := by ring
        _ = 0 := by rw [hmul0, mul_zero]
    have hg0 : legGainI (prob.legChannel 0) cand.surface cand.beamformer = 0 := by
      rw [legGainI_def, effChannelI_def, hvec0]; simp
    linarith
  have hwO_pos : 0 < (∑ n : Fin N, cand.surface.betaR n * ‖prob.hTildeO n‖ ^ 2) := by
    have hnn : ∀ n : Fin N, 0 ≤ cand.surface.betaR n * ‖prob.hTildeO n‖ ^ 2 :=
      fun n ↦ mul_nonneg (cand.surface.betaR_nonneg n) (sq_nonneg _)
    by_contra hle
    have hsum0 : (∑ n : Fin N, cand.surface.betaR n * ‖prob.hTildeO n‖ ^ 2) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun n _ ↦ hnn n)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ hnn n)).mp hsum0
    have hvec0 : cand.surface.matR *ᵥ (prob.legChannel 0).hO = 0 := by
      ext n
      have hn0 := hall0 n (Finset.mem_univ n)
      have hnorm : ‖cand.surface.vecR n * prob.hTildeO n‖ ^ 2 = 0 := by
        rw [norm_mul, mul_pow, cand.surface.normSq_vecR n]
        exact hn0
      have hmul0 : cand.surface.vecR n * prob.hTildeO n = 0 := by
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      simp only [StarRisSurface.matR_mulVec, StatCsiProblem.legChannel_hO, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      calc
        cand.surface.vecR n * ((prob.pathLossO : ℂ) * prob.hTildeO n)
          = (prob.pathLossO : ℂ) * (cand.surface.vecR n * prob.hTildeO n) := by ring
        _ = 0 := by rw [hmul0, mul_zero]
    have hg0 : legGainO (prob.legChannel 0) cand.surface cand.beamformer = 0 := by
      rw [legGainO_def, effChannelO_def, hvec0]; simp
    linarith
  exact ⟨hpI_pos, hpO_pos, hgI_pos, hgO_pos, hwI_pos, hwO_pos⟩

/-- Optimality predicate for the statistical-CSI SOP minimization problem under a fixed SIC
decoding order. -/
def IsStatCsiOptimal {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  IsStatCsiFeasible prob order cand ∧
    ∀ cand' : FullCsiCandidate M N, IsStatCsiFeasible prob order cand' →
      prob.maxSop cand.surface cand.pI cand.pO ≤
        prob.maxSop cand'.surface cand'.pI cand'.pO

/-- Definitional unfolding of `IsStatCsiOptimal`. -/
theorem isStatCsiOptimal_def {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsStatCsiOptimal prob order cand =
      (IsStatCsiFeasible prob order cand ∧
        ∀ cand' : FullCsiCandidate M N, IsStatCsiFeasible prob order cand' →
          prob.maxSop cand.surface cand.pI cand.pO ≤
            prob.maxSop cand'.surface cand'.pI cand'.pO) := by rfl

/-- Joint optimality over both the SIC decoding order and the beamforming/power variables in the
statistical-CSI SOP minimization problem. -/
def IsJointOrderStatCsiOptimal {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : Prop :=
  IsStatCsiFeasible prob order cand ∧
    ∀ (order' : SicOrder) (cand' : FullCsiCandidate M N), IsStatCsiFeasible prob order' cand' →
      prob.maxSop cand.surface cand.pI cand.pO ≤
        prob.maxSop cand'.surface cand'.pI cand'.pO

/-- Definitional unfolding of `IsJointOrderStatCsiOptimal`. -/
theorem isJointOrderStatCsiOptimal_def {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder)
    (cand : FullCsiCandidate M N) : IsJointOrderStatCsiOptimal prob order cand =
      (IsStatCsiFeasible prob order cand ∧
        ∀ (order' : SicOrder) (cand' : FullCsiCandidate M N),
          IsStatCsiFeasible prob order' cand' →
            prob.maxSop cand.surface cand.pI cand.pO ≤
              prob.maxSop cand'.surface cand'.pI cand'.pO) := by rfl

end Papers.arxiv_2111_02642

end
