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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_02642.Problems
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Closed-Form NOMA Transmit Power Policy under Full Eavesdropping CSI

Formalization of the fixed-beamforming transmit power optimization subproblem, partial derivatives
and monotonicity of the indoor and outdoor SNR ratios, and the closed-form globally optimal
transmit power allocation policy for both successive interference cancellation (SIC) decoding
orders under full eavesdropping CSI.

## Main declarations

- `Papers.arxiv_2111_02642.IsFullPowerFeasible`, `Papers.arxiv_2111_02642.snrRatioI`,
  `Papers.arxiv_2111_02642.snrRatioO`, `Papers.arxiv_2111_02642.minSnrRatio`,
  `Papers.arxiv_2111_02642.minSecrecyCapacity_eq_logb_minSnrRatio`,
  `Papers.arxiv_2111_02642.max_minSnrRatio_iff_max_minSecrecyCapacity`,
  `Papers.arxiv_2111_02642.powerRatioI`, `Papers.arxiv_2111_02642.powerRatioO`.
- `Papers.arxiv_2111_02642.hasDerivAt_powerRatioI_pI`,
  `Papers.arxiv_2111_02642.hasDerivAt_powerRatioI_pO`,
  `Papers.arxiv_2111_02642.deriv_powerRatioI_pO_neg`,
  `Papers.arxiv_2111_02642.strictAntiOn_powerRatioI_pO`,
  `Papers.arxiv_2111_02642.deriv_powerRatioI_pI_pos`,
  `Papers.arxiv_2111_02642.strictMonoOn_powerRatioI_pI`,
  `Papers.arxiv_2111_02642.strictMonoOn_powerRatioO`.
- `Papers.arxiv_2111_02642.powerDiscriminantO`, `Papers.arxiv_2111_02642.powerDiscriminantI`,
  `Papers.arxiv_2111_02642.positiveRootO`, `Papers.arxiv_2111_02642.positiveRootI`,
  `Papers.arxiv_2111_02642.positiveRootO_pos_and_unique`,
  `Papers.arxiv_2111_02642.optimalPowerIndoorFirst`,
  `Papers.arxiv_2111_02642.optimalPowerPolicy`,
  `Papers.arxiv_2111_02642.optimalPowerIndoorFirst_isOptimal`,
  `Papers.arxiv_2111_02642.optimalPowerPolicy_isOptimal`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):
- Section III-B (`STAR_NOMA_PLS_arxiv.tex:401-502`, eqs. `(25)`–`(31)`, Proposition 1, Footnote 2).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-! ### Fixed-beamforming power subproblem and SNR ratio objectives -/

section PowerFeasibility
variable {M N : ℕ} (prob : FullCsiProblem M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
  (order : SicOrder)

/-- Transmit power feasibility under fixed STAR-RIS configuration `S`, receive beamformer `w`, and
SIC decoding order `order`: $0 \le P_{\mathrm{I}} \le P_{\mathrm{I},\max}$,
$0 \le P_{\mathrm{O}} \le P_{\mathrm{O},\max}$, and the SIC power-ordering constraint. -/
def IsFullPowerFeasible (pI pO : ℝ) : Prop :=
  0 ≤ pI ∧ pI ≤ prob.pIMax ∧ 0 ≤ pO ∧ pO ≤ prob.pOMax ∧
    IsSicFeasible prob.channel S w order pI pO

theorem isFullPowerFeasible_def (pI pO : ℝ) : IsFullPowerFeasible prob S w order pI pO =
    (0 ≤ pI ∧ pI ≤ prob.pIMax ∧ 0 ≤ pO ∧ pO ≤ prob.pOMax ∧
      IsSicFeasible prob.channel S w order pI pO) := by rfl

/-- Equivalence between `IsFullPowerFeasible` and `IsFullCsiFeasible` on `⟨pI, pO, S, w⟩`. -/
theorem isFullPowerFeasible_iff_isFullCsiFeasible (pI pO : ℝ) :
    IsFullPowerFeasible prob S w order pI pO ↔ IsFullCsiFeasible prob order ⟨pI, pO, S, w⟩ := by
  rw [isFullPowerFeasible_def, isFullCsiFeasible_def]

@[simp] theorem isFullPowerFeasible_zero : IsFullPowerFeasible prob S w order 0 0 :=
  ⟨le_rfl, prob.pIMax_pos.le, le_rfl, prob.pOMax_pos.le,
    isSicFeasible_zero prob.channel S w order⟩

end PowerFeasibility

section ChannelRatios
variable {M N : ℕ} (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
  (order : SicOrder)

/-- Legitimate-to-wiretap SNR ratio
$(1 + \gamma_{\mathrm{I}}) / (1 + \gamma_{\mathrm{E},\mathrm{I}})$ for the indoor user. -/
def snrRatioI (pI pO : ℝ) : ℝ := (1 + sinrI C S w order pI pO) / (1 + eveSnrI C S pI)

theorem snrRatioI_def (pI pO : ℝ) :
    snrRatioI C S w order pI pO = (1 + sinrI C S w order pI pO) / (1 + eveSnrI C S pI) := by rfl

/-- Legitimate-to-wiretap SNR ratio
$(1 + \gamma_{\mathrm{O}}) / (1 + \gamma_{\mathrm{E},\mathrm{O}})$ for the outdoor user. -/
def snrRatioO (pI pO : ℝ) : ℝ := (1 + sinrO C S w order pI pO) / (1 + eveSnrO C S pO)

theorem snrRatioO_def (pI pO : ℝ) :
    snrRatioO C S w order pI pO = (1 + sinrO C S w order pI pO) / (1 + eveSnrO C S pO) := by rfl

/-- Minimum legitimate-to-wiretap SNR ratio across the indoor and outdoor users. -/
def minSnrRatio (pI pO : ℝ) : ℝ := min (snrRatioI C S w order pI pO) (snrRatioO C S w order pI pO)

theorem minSnrRatio_def (pI pO : ℝ) : minSnrRatio C S w order pI pO =
    min (snrRatioI C S w order pI pO) (snrRatioO C S w order pI pO) := by rfl

@[simp] theorem snrRatioI_zero : snrRatioI C S w order 0 0 = 1 := by simp [snrRatioI_def]
@[simp] theorem snrRatioO_zero : snrRatioO C S w order 0 0 = 1 := by simp [snrRatioO_def]
@[simp] theorem minSnrRatio_zero : minSnrRatio C S w order 0 0 = 1 := by simp [minSnrRatio_def]

/-- Strict positivity of `snrRatioI` for nonnegative transmit powers. -/
theorem snrRatioI_pos {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    0 < snrRatioI C S w order pI pO :=
  div_pos (by linarith [sinrI_nonneg C S w order hpI hpO]) (by linarith [eveSnrI_nonneg C S hpI])

/-- Strict positivity of `snrRatioO` for nonnegative transmit powers. -/
theorem snrRatioO_pos {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    0 < snrRatioO C S w order pI pO :=
  div_pos (by linarith [sinrO_nonneg C S w order hpI hpO]) (by linarith [eveSnrO_nonneg C S hpO])

/-- Strict positivity of `minSnrRatio` for nonnegative transmit powers. -/
theorem minSnrRatio_pos {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    0 < minSnrRatio C S w order pI pO :=
  lt_min (snrRatioI_pos C S w order hpI hpO) (snrRatioO_pos C S w order hpI hpO)

private lemma logb_two_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

private lemma logb_two_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x ≤ Real.logb 2 y ↔ x ≤ y :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ not_lt_of_ge h (logb_two_strictMono hy hgt),
    Real.logb_le_logb_of_le (by norm_num) hx⟩

private lemma min_max_zero_logb {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min (max (Real.logb 2 x) 0) (max (Real.logb 2 y) 0) = max (Real.logb 2 (min x y)) 0 := by
  rcases le_total x y with hxy | hyx
  · simp [min_eq_left hxy, min_eq_left (max_le_max_right 0 ((logb_two_le_iff hx hy).mpr hxy))]
  · simp [min_eq_right hyx, min_eq_right (max_le_max_right 0 ((logb_two_le_iff hy hx).mpr hyx))]

/-- Expresses `minSecrecyCapacity` as $\max(\log_2(\mathrm{minSnrRatio}), 0)$ for nonnegative
transmit powers $P_{\mathrm{I}}, P_{\mathrm{O}} \ge 0$. -/
theorem minSecrecyCapacity_eq_logb_minSnrRatio {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    minSecrecyCapacity C S w order pI pO =
      max (Real.logb 2 (minSnrRatio C S w order pI pO)) 0 := by
  rw [minSecrecyCapacity_def, secrecyCapacityI_def, secrecyCapacityO_def,
    secrecyCapacity_eq_logb_div (sinrI_nonneg C S w order hpI hpO) (eveSnrI_nonneg C S hpI),
    secrecyCapacity_eq_logb_div (sinrO_nonneg C S w order hpI hpO) (eveSnrO_nonneg C S hpO),
    ← snrRatioI_def, ← snrRatioO_def,
    min_max_zero_logb (snrRatioI_pos C S w order hpI hpO) (snrRatioO_pos C S w order hpI hpO),
    ← minSnrRatio_def]

/-- Monotonicity of `minSecrecyCapacity` with respect to `minSnrRatio` on nonnegative powers. -/
theorem minSecrecyCapacity_le_of_minSnrRatio_le {pI₁ pO₁ pI₂ pO₂ : ℝ}
    (hpI₁ : 0 ≤ pI₁) (hpO₁ : 0 ≤ pO₁) (hpI₂ : 0 ≤ pI₂) (hpO₂ : 0 ≤ pO₂)
    (hle : minSnrRatio C S w order pI₁ pO₁ ≤ minSnrRatio C S w order pI₂ pO₂) :
    minSecrecyCapacity C S w order pI₁ pO₁ ≤ minSecrecyCapacity C S w order pI₂ pO₂ := by
  rw [minSecrecyCapacity_eq_logb_minSnrRatio C S w order hpI₁ hpO₁,
    minSecrecyCapacity_eq_logb_minSnrRatio C S w order hpI₂ hpO₂]
  exact max_le_max_right 0
    (Real.logb_le_logb_of_le (by norm_num) (minSnrRatio_pos C S w order hpI₁ hpO₁) hle)

end ChannelRatios

/-- Equivalence between maximizing `minSnrRatio` and maximizing `minSecrecyCapacity` over
`IsFullPowerFeasible`. -/
theorem max_minSnrRatio_iff_max_minSecrecyCapacity {M N : ℕ} (prob : FullCsiProblem M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder) {pIStar pOStar : ℝ}
    (hfeas : IsFullPowerFeasible prob S w order pIStar pOStar) :
    (∀ pI pO, IsFullPowerFeasible prob S w order pI pO →
        minSnrRatio prob.channel S w order pI pO ≤
          minSnrRatio prob.channel S w order pIStar pOStar) ↔
      (1 ≤ minSnrRatio prob.channel S w order pIStar pOStar ∧
        ∀ pI pO, IsFullPowerFeasible prob S w order pI pO →
          minSecrecyCapacity prob.channel S w order pI pO ≤
            minSecrecyCapacity prob.channel S w order pIStar pOStar) := by
  rcases hfeas with ⟨hpIStar, _, hpOStar, _, _⟩
  refine ⟨fun hmax ↦ ⟨by simpa using hmax 0 0 (isFullPowerFeasible_zero prob S w order),
    fun pI pO hf ↦ minSecrecyCapacity_le_of_minSnrRatio_le prob.channel S w order
      hf.1 hf.2.2.1 hpIStar hpOStar (hmax pI pO hf)⟩, fun ⟨hone, hmax⟩ pI pO hf ↦ ?_⟩
  have hcap := hmax pI pO hf
  rw [minSecrecyCapacity_eq_logb_minSnrRatio prob.channel S w order hf.1 hf.2.2.1,
    minSecrecyCapacity_eq_logb_minSnrRatio prob.channel S w order hpIStar hpOStar,
    max_eq_left (Real.logb_nonneg (by norm_num) hone)] at hcap
  exact (logb_two_le_iff (minSnrRatio_pos prob.channel S w order hf.1 hf.2.2.1)
    (lt_of_lt_of_le one_pos hone)).mp ((le_max_left _ _).trans hcap)

/-! ### Explicit ratio functions, partial derivatives, and monotonicity -/

private lemma pos_lin {p z σ : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) (hσ : 0 < σ) : 0 < p * z + σ :=
  add_pos_of_nonneg_of_pos (mul_nonneg hp hz) hσ

/-- Explicit strong-user SNR ratio function $\mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I}},
P_{\mathrm{O}})$. -/
def powerRatioI (zI zO zEI σSq pI pO : ℝ) : ℝ :=
  ((pI * zI + pO * zO + σSq) * σSq) / ((pI * zEI + σSq) * (pO * zO + σSq))

theorem powerRatioI_def (zI zO zEI σSq pI pO : ℝ) : powerRatioI zI zO zEI σSq pI pO =
    ((pI * zI + pO * zO + σSq) * σSq) / ((pI * zEI + σSq) * (pO * zO + σSq)) := by rfl

/-- Explicit interference-free SNR ratio function $\mathfrak{O}_{\mathrm{O}}(P_{\mathrm{O}})$. -/
def powerRatioO (zO zEO σSq pO : ℝ) : ℝ := (pO * zO + σSq) / (pO * zEO + σSq)

theorem powerRatioO_def (zO zEO σSq pO : ℝ) :
    powerRatioO zO zEO σSq pO = (pO * zO + σSq) / (pO * zEO + σSq) := by rfl

/-- Under `order = .indoorFirst` and $P_{\mathrm{O}} \ge 0$, `snrRatioI` equals `powerRatioI`. -/
theorem snrRatioI_indoorFirst_eq_powerRatioI {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (pI : ℝ) {pO : ℝ} (hpO : 0 ≤ pO) :
    snrRatioI C S w .indoorFirst pI pO =
      powerRatioI (legGainI C S w) (legGainO C S w) (eveGainI C S) C.noiseVar pI pO := by
  rw [snrRatioI_def, sinrI_indoorFirst, eveSnrI_def, powerRatioI_def,
    one_add_div (pos_lin hpO (legGainO_nonneg C S w) C.noiseVar_pos).ne',
    one_add_div C.noiseVar_ne_zero, div_div_div_eq]; ring_nf

/-- Under `order = .indoorFirst`, `snrRatioO` equals `powerRatioO`. -/
theorem snrRatioO_indoorFirst_eq_powerRatioO {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (pI pO : ℝ) :
    snrRatioO C S w .indoorFirst pI pO =
      powerRatioO (legGainO C S w) (eveGainO C S) C.noiseVar pO := by
  rw [snrRatioO_def C S w .indoorFirst pI pO, sinrO_indoorFirst C S w pI pO, eveSnrO_def,
    powerRatioO_def, one_add_div C.noiseVar_ne_zero, one_add_div C.noiseVar_ne_zero,
    div_div_div_cancel_right₀ C.noiseVar_ne_zero]; ring_nf

private lemma snrRatioO_outdoorFirst_eq_powerRatioI {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) {pI : ℝ} (hpI : 0 ≤ pI) (pO : ℝ) :
    snrRatioO C S w .outdoorFirst pI pO =
      powerRatioI (legGainO C S w) (legGainI C S w) (eveGainO C S) C.noiseVar pO pI := by
  rw [snrRatioO_def, sinrO_outdoorFirst, eveSnrO_def, powerRatioI_def,
    one_add_div (pos_lin hpI (legGainI_nonneg C S w) C.noiseVar_pos).ne',
    one_add_div C.noiseVar_ne_zero, div_div_div_eq]; ring_nf

private lemma snrRatioI_outdoorFirst_eq_powerRatioO {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (pI pO : ℝ) :
    snrRatioI C S w .outdoorFirst pI pO =
      powerRatioO (legGainI C S w) (eveGainI C S) C.noiseVar pI := by
  rw [snrRatioI_def, sinrI_outdoorFirst, eveSnrI_def, powerRatioO_def,
    one_add_div C.noiseVar_ne_zero, one_add_div C.noiseVar_ne_zero,
    div_div_div_cancel_right₀ C.noiseVar_ne_zero]; ring_nf

/-- Partial derivative of $\mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I}}, P_{\mathrm{O}})$ in
$P_{\mathrm{I}}$. -/
theorem hasDerivAt_powerRatioI_pI {zI zO zEI σSq pI pO : ℝ}
    (hzEI : 0 ≤ zEI) (hzO : 0 ≤ zO) (hσ : 0 < σSq) (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    HasDerivAt (fun x ↦ powerRatioI zI zO zEI σSq x pO)
      (((zI * σSq - pO * zO * zEI - zEI * σSq) * σSq) /
        ((pI * zEI + σSq) ^ 2 * (pO * zO + σSq))) pI := by
  have hd₁ := pos_lin hpI hzEI hσ; have hd₂ := pos_lin hpO hzO hσ
  have hnum : HasDerivAt (fun x ↦ (x * zI + pO * zO + σSq) * σSq) (zI * σSq) pI := by
    simpa using ((((hasDerivAt_id pI).mul_const zI).add_const (pO * zO)).add_const σSq).mul_const
      σSq
  have hden : HasDerivAt (fun x ↦ (x * zEI + σSq) * (pO * zO + σSq))
      (zEI * (pO * zO + σSq)) pI := by
    simpa using (((hasDerivAt_id pI).mul_const zEI).add_const σSq).mul_const (pO * zO + σSq)
  refine (hnum.div hden (mul_pos hd₁ hd₂).ne').congr_deriv ?_
  have hd₁_ne := hd₁.ne'; have hd₂_ne := hd₂.ne'; field_simp [hd₁_ne, hd₂_ne]; ring

/-- Partial derivative of $\mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I}}, P_{\mathrm{O}})$ in
$P_{\mathrm{O}}$. -/
theorem hasDerivAt_powerRatioI_pO {zI zO zEI σSq pI pO : ℝ}
    (hzEI : 0 ≤ zEI) (hzO : 0 ≤ zO) (hσ : 0 < σSq) (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    HasDerivAt (fun y ↦ powerRatioI zI zO zEI σSq pI y)
      ((-pI * zI * zO * σSq) / ((pI * zEI + σSq) * (pO * zO + σSq) ^ 2)) pO := by
  have hd₁ := pos_lin hpI hzEI hσ; have hd₂ := pos_lin hpO hzO hσ
  have hnum : HasDerivAt (fun y ↦ (pI * zI + y * zO + σSq) * σSq) (zO * σSq) pO := by
    simpa using (((hasDerivAt_const pO (pI * zI)).add
      ((hasDerivAt_id pO).mul_const zO)).add_const σSq).mul_const σSq
  have hden : HasDerivAt (fun y ↦ (pI * zEI + σSq) * (y * zO + σSq))
      ((pI * zEI + σSq) * zO) pO := by
    simpa using (((hasDerivAt_id pO).mul_const zO).add_const σSq).const_mul (pI * zEI + σSq)
  refine (hnum.div hden (mul_pos hd₁ hd₂).ne').congr_deriv ?_
  have hd₁_ne := hd₁.ne'; have hd₂_ne := hd₂.ne'; field_simp [hd₁_ne, hd₂_ne]; ring

/-- Strict negativity of $\partial_{P_{\mathrm{O}}} \mathfrak{O}_{\mathrm{I}}$ for positive
$P_{\mathrm{I}}, Z_{\mathrm{I}}, Z_{\mathrm{O}}, \sigma^2$. -/
theorem deriv_powerRatioI_pO_neg {zI zO zEI σSq pI pO : ℝ}
    (hpI : 0 < pI) (hzI : 0 < zI) (hzO : 0 < zO) (hzEI : 0 ≤ zEI) (hσ : 0 < σSq) (hpO : 0 ≤ pO) :
    ((-pI * zI * zO * σSq) / ((pI * zEI + σSq) * (pO * zO + σSq) ^ 2)) < 0 := by
  have hpos : 0 < pI * zI * zO * σSq := by positivity
  exact div_neg_of_neg_of_pos (by linarith)
    (mul_pos (pos_lin hpI.le hzEI hσ) (sq_pos_of_pos (pos_lin hpO hzO.le hσ)))

/-- Strict antitonicity of $P_{\mathrm{O}} \mapsto \mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I}},
P_{\mathrm{O}})$ on $[0, \infty)$. -/
theorem strictAntiOn_powerRatioI_pO {zI zO zEI σSq pI : ℝ}
    (hpI : 0 < pI) (hzI : 0 < zI) (hzO : 0 < zO) (hzEI : 0 ≤ zEI) (hσ : 0 < σSq) :
    StrictAntiOn (fun y ↦ powerRatioI zI zO zEI σSq pI y) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt; dsimp only; rw [powerRatioI_def, powerRatioI_def]
  have hd₁ := pos_lin hpI.le hzEI hσ
  rw [div_lt_div_iff₀ (mul_pos hd₁ (pos_lin hy₂ hzO.le hσ)) (mul_pos hd₁ (pos_lin hy₁ hzO.le hσ))]
  have hdiff : ((pI * zI + y₁ * zO + σSq) * σSq) * ((pI * zEI + σSq) * (y₂ * zO + σSq)) -
      ((pI * zI + y₂ * zO + σSq) * σSq) * ((pI * zEI + σSq) * (y₁ * zO + σSq)) =
      (y₂ - y₁) * (pI * zI * zO * σSq * (pI * zEI + σSq)) := by ring
  have hpos : 0 < (y₂ - y₁) * (pI * zI * zO * σSq * (pI * zEI + σSq)) :=
    mul_pos (sub_pos.mpr hlt) (by positivity)
  linarith

/-- Strict positivity of $\partial_{P_{\mathrm{I}}} \mathfrak{O}_{\mathrm{I}}$ when
$P_{\mathrm{O}} Z_{\mathrm{O}} Z_{\mathrm{E},\mathrm{I}} + Z_{\mathrm{E},\mathrm{I}} \sigma^2 <
Z_{\mathrm{I}} \sigma^2$. -/
theorem deriv_powerRatioI_pI_pos {zI zO zEI σSq pI pO : ℝ}
    (hzEI : 0 ≤ zEI) (hzO : 0 ≤ zO) (hσ : 0 < σSq) (hpI : 0 ≤ pI) (hpO : 0 ≤ pO)
    (hcond : pO * zO * zEI + zEI * σSq < zI * σSq) :
    0 < (((zI * σSq - pO * zO * zEI - zEI * σSq) * σSq) /
      ((pI * zEI + σSq) ^ 2 * (pO * zO + σSq))) :=
  div_pos (mul_pos (by linarith) hσ)
    (mul_pos (sq_pos_of_pos (pos_lin hpI hzEI hσ)) (pos_lin hpO hzO hσ))

/-- Strict monotonicity of $P_{\mathrm{I}} \mapsto \mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I}},
P_{\mathrm{O}})$ on $[0, \infty)$ when $P_{\mathrm{O}} Z_{\mathrm{O}} Z_{\mathrm{E},\mathrm{I}} +
Z_{\mathrm{E},\mathrm{I}} \sigma^2 < Z_{\mathrm{I}} \sigma^2$. -/
theorem strictMonoOn_powerRatioI_pI {zI zO zEI σSq pO : ℝ}
    (hzEI : 0 ≤ zEI) (hzO : 0 ≤ zO) (hσ : 0 < σSq) (hpO : 0 ≤ pO)
    (hcond : pO * zO * zEI + zEI * σSq < zI * σSq) :
    StrictMonoOn (fun x ↦ powerRatioI zI zO zEI σSq x pO) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt; dsimp only; rw [powerRatioI_def, powerRatioI_def]
  have hd₂ := pos_lin hpO hzO hσ
  rw [div_lt_div_iff₀ (mul_pos (pos_lin hx₁ hzEI hσ) hd₂) (mul_pos (pos_lin hx₂ hzEI hσ) hd₂)]
  have hdiff : ((x₂ * zI + pO * zO + σSq) * σSq) * ((x₁ * zEI + σSq) * (pO * zO + σSq)) -
      ((x₁ * zI + pO * zO + σSq) * σSq) * ((x₂ * zEI + σSq) * (pO * zO + σSq)) =
      (x₂ - x₁) * (zI * σSq - pO * zO * zEI - zEI * σSq) * σSq * (pO * zO + σSq) := by ring
  have hpos : 0 < (x₂ - x₁) * (zI * σSq - pO * zO * zEI - zEI * σSq) * σSq * (pO * zO + σSq) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hlt) (by linarith)) hσ) hd₂
  linarith

/-- Strict monotonicity of $P_{\mathrm{O}} \mapsto \mathfrak{O}_{\mathrm{O}}(P_{\mathrm{O}})$ on
$[0, \infty)$ when $0 \le Z_{\mathrm{E},\mathrm{O}} < Z_{\mathrm{O}}$ and $\sigma^2 > 0$. -/
theorem strictMonoOn_powerRatioO {zO zEO σSq : ℝ}
    (hzEO : 0 ≤ zEO) (hzEO_lt : zEO < zO) (hσ : 0 < σSq) :
    StrictMonoOn (powerRatioO zO zEO σSq) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [powerRatioO_def, powerRatioO_def,
    div_lt_div_iff₀ (pos_lin hy₁ hzEO hσ) (pos_lin hy₂ hzEO hσ)]
  have hdiff : (y₂ * zO + σSq) * (y₁ * zEO + σSq) - (y₁ * zO + σSq) * (y₂ * zEO + σSq) =
      (y₂ - y₁) * (zO - zEO) * σSq := by ring
  have hpos : 0 < (y₂ - y₁) * (zO - zEO) * σSq :=
    mul_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hzEO_lt)) hσ
  linarith

/-! ### Closed-form optimal transmit power policy for both SIC decoding orders -/

/-- Discriminant $\Delta_{\mathrm{O}}$ of the indoor-first quadratic intersection equation. -/
def powerDiscriminantO (pIMax zI zO zEI zEO σSq : ℝ) : ℝ :=
  (2 * pIMax * zEI * zO * σSq - pIMax * zI * zEO * σSq + zO * σSq ^ 2 - zEO * σSq ^ 2) ^ 2 +
    4 * (pIMax * zEI * zO ^ 2 + zO ^ 2 * σSq - zEO * zO * σSq) *
      (pIMax * zI * σSq ^ 2 - pIMax * zEI * σSq ^ 2)

/-- Discriminant $\Delta_{\mathrm{I}}$ of the outdoor-first quadratic intersection equation. -/
def powerDiscriminantI (pOMax zI zO zEI zEO σSq : ℝ) : ℝ :=
  (2 * pOMax * zEO * zI * σSq - pOMax * zO * zEI * σSq + zI * σSq ^ 2 - zEI * σSq ^ 2) ^ 2 +
    4 * (pOMax * zEO * zI ^ 2 + zI ^ 2 * σSq - zEI * zI * σSq) *
      (pOMax * zO * σSq ^ 2 - pOMax * zEO * σSq ^ 2)

/-- Positive quadratic intersection root (minus branch) for the outdoor user power under the
indoor-first SIC decoding order. -/
def positiveRootO (pIMax zI zO zEI zEO σSq : ℝ) : ℝ :=
  max ((2 * pIMax * zEI * zO * σSq - pIMax * zI * zEO * σSq + zO * σSq ^ 2 - zEO * σSq ^ 2 -
      Real.sqrt (powerDiscriminantO pIMax zI zO zEI zEO σSq)) /
    (2 * (-pIMax * zEI * zO ^ 2 - zO ^ 2 * σSq + zEO * zO * σSq))) 0

/-- Positive quadratic intersection root (minus branch) for the indoor user power under the
outdoor-first SIC decoding order. -/
def positiveRootI (pOMax zI zO zEI zEO σSq : ℝ) : ℝ :=
  max ((2 * pOMax * zEO * zI * σSq - pOMax * zO * zEI * σSq + zI * σSq ^ 2 - zEI * σSq ^ 2 -
      Real.sqrt (powerDiscriminantI pOMax zI zO zEI zEO σSq)) /
    (2 * (-pOMax * zEO * zI ^ 2 - zI ^ 2 * σSq + zEI * zI * σSq))) 0

private def plusBranchO (pIMax zI zO zEI zEO σSq : ℝ) : ℝ :=
  (2 * pIMax * zEI * zO * σSq - pIMax * zI * zEO * σSq + zO * σSq ^ 2 - zEO * σSq ^ 2 +
      Real.sqrt (powerDiscriminantO pIMax zI zO zEI zEO σSq)) /
    (2 * (-pIMax * zEI * zO ^ 2 - zO ^ 2 * σSq + zEO * zO * σSq))

private lemma quad_factorization_O {pIMax zI zO zEI zEO σSq : ℝ}
    (hpIMax : 0 < pIMax) (hσ : 0 < σSq) (hzEI : 0 ≤ zEI) (hzEI_lt : zEI < zI)
    (hzEO : 0 ≤ zEO) (hzEO_lt : zEO < zO) :
    let A := -pIMax * zEI * zO ^ 2 - zO ^ 2 * σSq + zEO * zO * σSq
    A < 0 ∧ 0 < positiveRootO pIMax zI zO zEI zEO σSq ∧
      plusBranchO pIMax zI zO zEI zEO σSq < 0 ∧
      ∀ y : ℝ, (pIMax * zI + y * zO + σSq) * σSq * (y * zEO + σSq) -
        (pIMax * zEI + σSq) * (y * zO + σSq) ^ 2 =
        A * (y - positiveRootO pIMax zI zO zEI zEO σSq) *
          (y - plusBranchO pIMax zI zO zEI zEO σSq) := by
  intro A
  set NB := 2 * pIMax * zEI * zO * σSq - pIMax * zI * zEO * σSq + zO * σSq ^ 2 - zEO * σSq ^ 2
  set s := Real.sqrt (powerDiscriminantO pIMax zI zO zEI zEO σSq)
  have hzO : 0 < zO := lt_of_le_of_lt hzEO hzEO_lt
  have hA_neg : A < 0 := by
    have h1 : 0 ≤ pIMax * zEI * zO ^ 2 := by positivity
    have h2 : 0 < zO * (zO - zEO) * σSq := mul_pos (mul_pos hzO (sub_pos.mpr hzEO_lt)) hσ
    linarith [show A = -pIMax * zEI * zO ^ 2 - zO * (zO - zEO) * σSq by ring]
  have hC_pos : 0 < pIMax * zI * σSq ^ 2 - pIMax * zEI * σSq ^ 2 := by
    rw [show pIMax * zI * σSq ^ 2 - pIMax * zEI * σSq ^ 2 = pIMax * (zI - zEI) * σSq ^ 2 by ring]
    exact mul_pos (mul_pos hpIMax (sub_pos.mpr hzEI_lt)) (sq_pos_of_pos hσ)
  have hΔ_gt : NB ^ 2 < powerDiscriminantO pIMax zI zO zEI zEO σSq := by
    have hdiff : powerDiscriminantO pIMax zI zO zEI zEO σSq - NB ^ 2 =
        4 * (-A) * (pIMax * zI * σSq ^ 2 - pIMax * zEI * σSq ^ 2) := by
      rw [powerDiscriminantO]; ring
    linarith [mul_pos (show 0 < 4 * (-A) by linarith) hC_pos]
  have habs_lt : |NB| < s := (Real.sqrt_sq_eq_abs NB) ▸ Real.sqrt_lt_sqrt (sq_nonneg NB) hΔ_gt
  have hrMinus_pos : 0 < (NB - s) / (2 * A) :=
    div_pos_of_neg_of_neg (by linarith [le_abs_self NB]) (by linarith)
  have hrPlus_neg : plusBranchO pIMax zI zO zEI zEO σSq < 0 :=
    div_neg_of_pos_of_neg (by linarith [neg_abs_le NB]) (by linarith)
  have hroot_eq : positiveRootO pIMax zI zO zEI zEO σSq = (NB - s) / (2 * A) :=
    max_eq_left hrMinus_pos.le
  refine ⟨hA_neg, hroot_eq.symm ▸ hrMinus_pos, hrPlus_neg, fun y ↦ ?_⟩
  rw [hroot_eq]; change _ = A * (y - (NB - s) / (2 * A)) * (y - (NB + s) / (2 * A))
  have hs_sq : s ^ 2 = powerDiscriminantO pIMax zI zO zEI zEO σSq :=
    Real.sq_sqrt ((sq_nonneg NB).trans hΔ_gt.le)
  have hA_ne : A ≠ 0 := hA_neg.ne
  have hstep : A * (y - (NB - s) / (2 * A)) * (y - (NB + s) / (2 * A)) =
      ((2 * A * y - NB) ^ 2 - s ^ 2) / (4 * A) := by field_simp [hA_ne]; ring
  rw [hstep, hs_sq, powerDiscriminantO]; field_simp [hA_ne]; ring

/-- Under $P_{\mathrm{I},\max} > 0$, $\sigma^2 > 0$,
$0 \le Z_{\mathrm{E},\mathrm{I}} < Z_{\mathrm{I}}$, and
$0 \le Z_{\mathrm{E},\mathrm{O}} < Z_{\mathrm{O}}$, `positiveRootO` is strictly positive and is
the unique nonnegative solution to $\mathfrak{O}_{\mathrm{I}}(P_{\mathrm{I},\max}, P_{\mathrm{O}})
= \mathfrak{O}_{\mathrm{O}}(P_{\mathrm{O}})$, while the plus-branch root is strictly negative. -/
theorem positiveRootO_pos_and_unique {pIMax zI zO zEI zEO σSq : ℝ}
    (hpIMax : 0 < pIMax) (hσ : 0 < σSq) (hzEI : 0 ≤ zEI) (hzEI_lt : zEI < zI)
    (hzEO : 0 ≤ zEO) (hzEO_lt : zEO < zO) :
    0 < positiveRootO pIMax zI zO zEI zEO σSq ∧
      ((2 * pIMax * zEI * zO * σSq - pIMax * zI * zEO * σSq + zO * σSq ^ 2 - zEO * σSq ^ 2 +
          Real.sqrt (powerDiscriminantO pIMax zI zO zEI zEO σSq)) /
        (2 * (-pIMax * zEI * zO ^ 2 - zO ^ 2 * σSq + zEO * zO * σSq))) < 0 ∧
      ∀ pO : ℝ, 0 ≤ pO →
        (powerRatioI zI zO zEI σSq pIMax pO = powerRatioO zO zEO σSq pO ↔
          pO = positiveRootO pIMax zI zO zEI zEO σSq) := by
  obtain ⟨hA_neg, hr_pos, hrPlus_neg, hfac⟩ :=
    quad_factorization_O hpIMax hσ hzEI hzEI_lt hzEO hzEO_lt
  refine ⟨hr_pos, hrPlus_neg, fun pO hpO ↦ ?_⟩
  have hdenI := mul_pos (pos_lin hpIMax.le hzEI hσ)
    (pos_lin hpO (lt_of_le_of_lt hzEO hzEO_lt).le hσ)
  rw [powerRatioI_def, powerRatioO_def, div_eq_div_iff hdenI.ne' (pos_lin hpO hzEO hσ).ne']
  have hq := hfac pO
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp at hq; linarith⟩
  have hzero : (-pIMax * zEI * zO ^ 2 - zO ^ 2 * σSq + zEO * zO * σSq) *
      (pO - positiveRootO pIMax zI zO zEI zEO σSq) *
      (pO - plusBranchO pIMax zI zO zEI zEO σSq) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hmul | hplus
  · rcases mul_eq_zero.mp hmul with hA | hminus
    · exact absurd hA hA_neg.ne
    · linarith
  · linarith

private lemma scalar_power_opt {pMax1 pMax2 z1 z2 zE1 zE2 σSq : ℝ}
    (hp1 : 0 < pMax1) (hp2 : 0 < pMax2) (hσ : 0 < σSq)
    (hzE1 : 0 ≤ zE1) (h1 : zE1 < z1) (hzE2 : 0 ≤ zE2) (h2 : zE2 < z2) :
    let qStar := min (min (positiveRootO pMax1 z1 z2 zE1 zE2 σSq) ((pMax1 * z1) / z2)) pMax2
    0 < qStar ∧ qStar ≤ pMax2 ∧ qStar * z2 ≤ pMax1 * z1 ∧
      1 < min (powerRatioI z1 z2 zE1 σSq pMax1 qStar) (powerRatioO z2 zE2 σSq qStar) ∧
      ∀ p1 p2, 0 ≤ p1 → p1 ≤ pMax1 → 0 ≤ p2 → p2 ≤ pMax2 → p2 * z2 ≤ p1 * z1 →
        min (powerRatioI z1 z2 zE1 σSq p1 p2) (powerRatioO z2 zE2 σSq p2) ≤
          min (powerRatioI z1 z2 zE1 σSq pMax1 qStar) (powerRatioO z2 zE2 σSq qStar) := by
  obtain ⟨hA_neg, hr_pos, hrPlus_neg, hfac⟩ := quad_factorization_O hp1 hσ hzE1 h1 hzE2 h2
  have hz1 : 0 < z1 := lt_of_le_of_lt hzE1 h1; have hz2 : 0 < z2 := lt_of_le_of_lt hzE2 h2
  set rStar := positiveRootO pMax1 z1 z2 zE1 zE2 σSq
  set uBound := min ((pMax1 * z1) / z2) pMax2
  intro qStar
  have hq_eq : qStar = min rStar uBound := min_assoc rStar ((pMax1 * z1) / z2) pMax2
  have hq_pos : 0 < qStar := hq_eq ▸ lt_min hr_pos (lt_min (div_pos (mul_pos hp1 hz1) hz2) hp2)
  have hcmp : ∀ y, 0 ≤ y →
      (y ≤ rStar → powerRatioO z2 zE2 σSq y ≤ powerRatioI z1 z2 zE1 σSq pMax1 y) ∧
      (rStar ≤ y → powerRatioI z1 z2 zE1 σSq pMax1 y ≤ powerRatioO z2 zE2 σSq y) := fun y hy ↦ by
    have hdI := mul_pos (pos_lin hp1.le hzE1 hσ) (pos_lin hy hz2.le hσ)
    have hdO := pos_lin hy hzE2 hσ
    have hp_pos : 0 < y - plusBranchO pMax1 z1 z2 zE1 zE2 σSq := by linarith
    have hfy := hfac y
    refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
    · rw [powerRatioO_def, powerRatioI_def, div_le_div_iff₀ hdO hdI]
      linarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hA_neg.le (sub_nonpos.mpr hle))
        hp_pos.le]
    · rw [powerRatioI_def, powerRatioO_def, div_le_div_iff₀ hdI hdO]
      linarith [mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hA_neg.le (sub_nonneg.mpr hge)) hp_pos.le]
  have hgt1 : 1 < min (powerRatioI z1 z2 zE1 σSq pMax1 qStar) (powerRatioO z2 zE2 σSq qStar) := by
    have hO_gt : 1 < powerRatioO z2 zE2 σSq qStar := by
      have h0 : powerRatioO z2 zE2 σSq 0 = 1 := by simp [powerRatioO_def, hσ.ne']
      exact h0 ▸ strictMonoOn_powerRatioO hzE2 h2 hσ (Set.mem_Ici.mpr le_rfl) hq_pos.le hq_pos
    exact lt_min (lt_of_lt_of_le hO_gt ((hcmp qStar hq_pos.le).1 (hq_eq ▸ min_le_left _ _))) hO_gt
  refine ⟨hq_pos, min_le_right _ _,
    (le_div_iff₀ hz2).mp ((min_le_left _ _).trans (min_le_right _ _)), hgt1,
    fun p1 p2 hp1_0 hp1_m hp2_0 hp2_m hsic ↦ ?_⟩
  have hp2_u : p2 ≤ uBound :=
    le_min ((le_div_iff₀ hz2).mpr (hsic.trans (mul_le_mul_of_nonneg_right hp1_m hz1.le))) hp2_m
  rcases le_or_gt (powerRatioI z1 z2 zE1 σSq p1 p2) 1 with hle1 | hgt
  · exact (min_le_left _ _).trans (hle1.trans hgt1.le)
  · have hcond : p2 * z2 * zE1 + zE1 * σSq < z1 * σSq := by
      rw [powerRatioI_def] at hgt
      have hnum := (one_lt_div (mul_pos (pos_lin hp1_0 hzE1 hσ) (pos_lin hp2_0 hz2.le hσ))).mp hgt
      have hprod : 0 < p1 * (z1 * σSq - p2 * z2 * zE1 - zE1 * σSq) := by linarith
      rcases eq_or_lt_of_le hp1_0 with rfl | hp1_pos
      · simp at hprod
      · linarith [pos_of_mul_pos_right hprod hp1_pos.le]
    refine (min_le_min_right _ ((strictMonoOn_powerRatioI_pI hzE1 hz2.le hσ hp2_0
      hcond).monotoneOn hp1_0 hp1.le hp1_m)).trans ?_
    rcases le_or_gt p2 rStar with hp2_le | hp2_gt
    · rw [min_eq_right ((hcmp qStar hq_pos.le).1 (hq_eq ▸ min_le_left _ _))]
      exact (min_le_right _ _).trans
        ((strictMonoOn_powerRatioO hzE2 h2 hσ).monotoneOn hp2_0 hq_pos.le
          (hq_eq ▸ le_min hp2_le hp2_u))
    · rw [hq_eq.trans (min_eq_left (hp2_gt.le.trans hp2_u)),
        min_eq_left ((hcmp rStar hr_pos.le).2 le_rfl)]
      exact (min_le_left _ _).trans
        ((strictAntiOn_powerRatioI_pO hp1 hz1 hz2 hzE1 hσ).antitoneOn hr_pos.le hp2_0 hp2_gt.le)

section OptimalPolicy
variable {M N : ℕ} (prob : FullCsiProblem M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)

/-- Closed-form optimal transmit power pair $(P_{\mathrm{I}}^*, P_{\mathrm{O}}^*)$ under the
indoor-first SIC decoding order ($u_{\mathrm{I}} = 1, u_{\mathrm{O}} = 0$). -/
def optimalPowerIndoorFirst : ℝ × ℝ :=
  (prob.pIMax,
    min (min (positiveRootO prob.pIMax (legGainI prob.channel S w) (legGainO prob.channel S w)
        (eveGainI prob.channel S) (eveGainO prob.channel S) prob.channel.noiseVar)
      ((prob.pIMax * legGainI prob.channel S w) / legGainO prob.channel S w)) prob.pOMax)

/-- Closed-form optimal transmit power pair $(P_{\mathrm{I}}^*, P_{\mathrm{O}}^*)$ for an arbitrary
SIC decoding order, parameterized by the indicator weights $u_{\mathrm{I}}, u_{\mathrm{O}}$. -/
def optimalPowerPolicy (order : SicOrder) : ℝ × ℝ :=
  let C := prob.channel
  let zI := legGainI C S w
  let zO := legGainO C S w
  let zEI := eveGainI C S
  let zEO := eveGainO C S
  (order.uI * prob.pIMax +
      order.uO * min (min (positiveRootI prob.pOMax zI zO zEI zEO C.noiseVar)
        ((prob.pOMax * zO) / zI)) prob.pIMax,
    order.uO * prob.pOMax +
      order.uI * min (min (positiveRootO prob.pIMax zI zO zEI zEO C.noiseVar)
        ((prob.pIMax * zI) / zO)) prob.pOMax)

@[simp] theorem optimalPowerPolicy_indoorFirst :
    optimalPowerPolicy prob S w .indoorFirst = optimalPowerIndoorFirst prob S w := by
  simp [optimalPowerPolicy, optimalPowerIndoorFirst]

/-- Feasibility, strict secrecy-rate positivity, and global optimality of `optimalPowerPolicy`
over `IsFullPowerFeasible` for an arbitrary SIC decoding order under
$\mathrm{eveGainI} < \mathrm{legGainI}$ and $\mathrm{eveGainO} < \mathrm{legGainO}$. -/
theorem optimalPowerPolicy_isOptimal (order : SicOrder)
    (hI : eveGainI prob.channel S < legGainI prob.channel S w)
    (hO : eveGainO prob.channel S < legGainO prob.channel S w) :
    let pStar := optimalPowerPolicy prob S w order
    IsFullPowerFeasible prob S w order pStar.1 pStar.2 ∧
      1 < minSnrRatio prob.channel S w order pStar.1 pStar.2 ∧
      0 < minSecrecyCapacity prob.channel S w order pStar.1 pStar.2 ∧
      ∀ pI pO, IsFullPowerFeasible prob S w order pI pO →
        minSnrRatio prob.channel S w order pI pO ≤
          minSnrRatio prob.channel S w order pStar.1 pStar.2 ∧
        minSecrecyCapacity prob.channel S w order pI pO ≤
          minSecrecyCapacity prob.channel S w order pStar.1 pStar.2 := by
  let pStar := optimalPowerPolicy prob S w order
  have hcore : IsFullPowerFeasible prob S w order pStar.1 pStar.2 ∧
      1 < minSnrRatio prob.channel S w order pStar.1 pStar.2 ∧
      ∀ pI pO, IsFullPowerFeasible prob S w order pI pO →
        minSnrRatio prob.channel S w order pI pO ≤
          minSnrRatio prob.channel S w order pStar.1 pStar.2 := by
    cases order with
    | indoorFirst =>
        have hsc := scalar_power_opt prob.pIMax_pos prob.pOMax_pos prob.channel.noiseVar_pos
          (eveGainI_nonneg _ _) hI (eveGainO_nonneg _ _) hO
        dsimp only at hsc
        obtain ⟨hq_pos, hq_le, hq_sic, hgt1, hopt⟩ := hsc
        have hp1 : pStar.1 = prob.pIMax := by simp [pStar, optimalPowerIndoorFirst]
        have hp2 : pStar.2 = min (min (positiveRootO prob.pIMax (legGainI prob.channel S w)
            (legGainO prob.channel S w) (eveGainI prob.channel S) (eveGainO prob.channel S)
            prob.channel.noiseVar) ((prob.pIMax * legGainI prob.channel S w) /
            legGainO prob.channel S w)) prob.pOMax := by simp [pStar, optimalPowerIndoorFirst]
        have hreq : ∀ pI pO, 0 ≤ pO → minSnrRatio prob.channel S w .indoorFirst pI pO =
            min (powerRatioI (legGainI prob.channel S w) (legGainO prob.channel S w)
              (eveGainI prob.channel S) prob.channel.noiseVar pI pO)
              (powerRatioO (legGainO prob.channel S w) (eveGainO prob.channel S)
                prob.channel.noiseVar pO) := fun pI pO hpO ↦ by
          rw [minSnrRatio_def, snrRatioI_indoorFirst_eq_powerRatioI _ _ _ pI hpO,
            snrRatioO_indoorFirst_eq_powerRatioO]
        refine ⟨⟨hp1 ▸ prob.pIMax_pos.le, hp1 ▸ le_rfl, hp2 ▸ hq_pos.le, hp2 ▸ hq_le,
            (isSicFeasible_indoorFirst _ _ _ _ _).mpr (hp1 ▸ hp2 ▸ hq_sic)⟩,
          by rw [hreq pStar.1 pStar.2 (hp2 ▸ hq_pos.le), hp1, hp2]; exact hgt1, fun pI pO hf ↦ ?_⟩
        rw [hreq pI pO hf.2.2.1, hreq pStar.1 pStar.2 (hp2 ▸ hq_pos.le), hp1, hp2]
        exact hopt pI pO hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
          ((isSicFeasible_indoorFirst _ _ _ _ _).mp hf.2.2.2.2)
    | outdoorFirst =>
        have hsc := scalar_power_opt prob.pOMax_pos prob.pIMax_pos prob.channel.noiseVar_pos
          (eveGainO_nonneg _ _) hO (eveGainI_nonneg _ _) hI
        dsimp only at hsc
        obtain ⟨hq_pos, hq_le, hq_sic, hgt1, hopt⟩ := hsc
        have hp1 : pStar.1 = min (min (positiveRootO prob.pOMax (legGainO prob.channel S w)
            (legGainI prob.channel S w) (eveGainO prob.channel S) (eveGainI prob.channel S)
            prob.channel.noiseVar) ((prob.pOMax * legGainO prob.channel S w) /
            legGainI prob.channel S w)) prob.pIMax := by simp [pStar, optimalPowerPolicy]; rfl
        have hp2 : pStar.2 = prob.pOMax := by simp [pStar, optimalPowerPolicy]
        have hreq : ∀ pI pO, 0 ≤ pI → minSnrRatio prob.channel S w .outdoorFirst pI pO =
            min (powerRatioI (legGainO prob.channel S w) (legGainI prob.channel S w)
              (eveGainO prob.channel S) prob.channel.noiseVar pO pI)
              (powerRatioO (legGainI prob.channel S w) (eveGainI prob.channel S)
                prob.channel.noiseVar pI) := fun pI pO hpI ↦ by
          rw [minSnrRatio_def, snrRatioI_outdoorFirst_eq_powerRatioO,
            snrRatioO_outdoorFirst_eq_powerRatioI _ _ _ hpI pO, min_comm]
        refine ⟨⟨hp1 ▸ hq_pos.le, hp1 ▸ hq_le, hp2 ▸ prob.pOMax_pos.le, hp2 ▸ le_rfl,
            (isSicFeasible_outdoorFirst _ _ _ _ _).mpr (hp1 ▸ hp2 ▸ hq_sic)⟩,
          by rw [hreq pStar.1 pStar.2 (hp1 ▸ hq_pos.le), hp1, hp2]; exact hgt1, fun pI pO hf ↦ ?_⟩
        rw [hreq pI pO hf.1, hreq pStar.1 pStar.2 (hp1 ▸ hq_pos.le), hp1, hp2]
        exact hopt pO pI hf.2.2.1 hf.2.2.2.1 hf.1 hf.2.1
          ((isSicFeasible_outdoorFirst _ _ _ _ _).mp hf.2.2.2.2)
  rcases hcore with ⟨hfStar, hgt1, hmax⟩
  have hcap_max := ((max_minSnrRatio_iff_max_minSecrecyCapacity prob S w order hfStar).mp hmax).2
  have hcap_pos : 0 < minSecrecyCapacity prob.channel S w order pStar.1 pStar.2 := by
    rw [minSecrecyCapacity_eq_logb_minSnrRatio _ _ _ _ hfStar.1 hfStar.2.2.1]
    exact lt_of_lt_of_le (by simpa using logb_two_strictMono one_pos hgt1) (le_max_left _ _)
  exact ⟨hfStar, hgt1, hcap_pos, fun pI pO hf ↦ ⟨hmax pI pO hf, hcap_max pI pO hf⟩⟩

/-- Feasibility, strict secrecy-rate positivity, and global optimality of
`optimalPowerIndoorFirst` over `IsFullPowerFeasible` under $\mathrm{eveGainI} < \mathrm{legGainI}$
and $\mathrm{eveGainO} < \mathrm{legGainO}$. -/
theorem optimalPowerIndoorFirst_isOptimal
    (hI : eveGainI prob.channel S < legGainI prob.channel S w)
    (hO : eveGainO prob.channel S < legGainO prob.channel S w) :
    let pStar := optimalPowerIndoorFirst prob S w
    IsFullPowerFeasible prob S w .indoorFirst pStar.1 pStar.2 ∧
      1 < minSnrRatio prob.channel S w .indoorFirst pStar.1 pStar.2 ∧
      0 < minSecrecyCapacity prob.channel S w .indoorFirst pStar.1 pStar.2 ∧
      ∀ pI pO, IsFullPowerFeasible prob S w .indoorFirst pI pO →
        minSnrRatio prob.channel S w .indoorFirst pI pO ≤
          minSnrRatio prob.channel S w .indoorFirst pStar.1 pStar.2 ∧
        minSecrecyCapacity prob.channel S w .indoorFirst pI pO ≤
          minSecrecyCapacity prob.channel S w .indoorFirst pStar.1 pStar.2 := by
  simpa [optimalPowerPolicy_indoorFirst] using
    optimalPowerPolicy_isOptimal prob S w .indoorFirst hI hO

end OptimalPolicy

end Papers.arxiv_2111_02642

end
