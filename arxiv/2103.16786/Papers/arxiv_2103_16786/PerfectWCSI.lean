module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2103_16786.SystemModel

/-!
# Proposed Covert Transmission for Perfect Willie CSI

Formalization of the perfect Willie CSI (WCSI) covert beamforming design of Ma et al.
(`arXiv:2103.16786v1`, Section III-A and Appendix A): zero-KL covert beamforming formulation,
exact epigraph reformulation with SINR threshold $r_b$, semidefinite relaxation (SDR) and
rank-one exact recovery, concavity of the parametric SDR threshold function, and the bisection
search method with exact bracket preservation and geometric convergence.

## Main declarations

- `tauCarol`, `tauWillie`: baseline received signal powers $\tau_1, \tau_2$ under $\mathcal{H}_0$.
- `IsPerfectCovertFeasible`, `klDivReal_willie_eq_zero_iff`, `klDivReal_willie_eq_zero_iff_symm`:
  feasibility for the zero-KL covert beamforming problem and equivalence of forward/reverse zero
  KL divergence with Willie power matching.
- `IsPerfectEpigraphFeasible`, `isPerfectCovertFeasible_iff_exists_epigraph`,
  `rateBob_eq_logb_of_sinr_eq`, `isPerfectCovert_optimal_iff_epigraph`: epigraph reformulation
  and exact feasibility/optimality equivalence with the rate problem.
- `IsPerfectSdrFeasible`, `isPerfectEpigraphFeasible_implies_sdr`,
  `isPerfectSdrFeasible_rankOne_implies_epigraph`, `exists_perfectCovertAndSdrFeasible_witness`:
  semidefinite relaxation lift, rank-one beamformer reconstruction, and non-vacuity witness.
- `perfectSdrConstraintSet`, `bobSignalPower`, `bobInterfNoisePower`, `perfectSdrFeasibleSet`,
  `lemma1Obj`, `concaveOn_lemma1Obj`, `lemma1ExtendedObj`, `lemma1ExtendedObj_jensen`:
  parametric SDR feasibility monotonicity, feasible-set convexity, and concavity of the
  threshold objective (both real-valued on the feasible set and extended-real on $[0, \infty)$).
- `bisectionStep`, `bisectionRun`, `bisectionRun_preserves_bracket`, `bisectionRun_width`,
  `exists_bisectionRun_width_lt`: bisection search invariants, width contraction, and finite-step
  termination.

## Source correspondence

- `Robust_covert.tex`, Section III (`Robust_covert.tex:534-541`).
- `Robust_covert.tex`, Section III-A (`Robust_covert.tex:559-645`).
- `Robust_covert.tex`, Appendix A (`Robust_covert.tex:1272-1332`).
-/

public section

open scoped ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2103_16786

open MeasureTheory ProbabilityTheory InformationTheory Real

section PerfectCovertAndEpigraph

variable {N : ℕ}

/-- Baseline received signal power $\tau_1 = |\mathbf{h}_c^H \mathbf{w}_{c,0}|^2$ at Carol under
hypothesis $\mathcal{H}_0$. -/
@[expose] def tauCarol (hc wc0 : Fin N → ℂ) : ℝ :=
  channelGain hc wc0

/-- Definitional expansion of `tauCarol`. -/
lemma tauCarol_def (hc wc0 : Fin N → ℂ) :
    tauCarol hc wc0 = channelGain hc wc0 :=
  rfl

/-- `tauCarol` is nonnegative. -/
lemma tauCarol_nonneg (hc wc0 : Fin N → ℂ) : 0 ≤ tauCarol hc wc0 :=
  channelGain_nonneg hc wc0

/-- Baseline received signal power $\tau_2 = |\mathbf{h}_w^H \mathbf{w}_{c,0}|^2$ at Willie under
hypothesis $\mathcal{H}_0$. -/
@[expose] def tauWillie (hw wc0 : Fin N → ℂ) : ℝ :=
  channelGain hw wc0

/-- Definitional expansion of `tauWillie`. -/
lemma tauWillie_def (hw wc0 : Fin N → ℂ) :
    tauWillie hw wc0 = channelGain hw wc0 :=
  rfl

/-- `tauWillie` is nonnegative. -/
lemma tauWillie_nonneg (hw wc0 : Fin N → ℂ) : 0 ≤ tauWillie hw wc0 :=
  channelGain_nonneg hw wc0

/-- Feasibility predicate for the perfect-WCSI covert beamforming problem: Carol's rate matches
$R_{c,0}(\mathbf{w}_{c,0})$, Willie's KL divergence $D(p_0 \| p_1)$ vanishes, and total transmit
power does not exceed $P_{\mathrm{total}}$. -/
def IsPerfectCovertFeasible (hc hw wc0 wc1 wb : Fin N → ℂ)
    (σcSq σwSq pTotal : ℝ) : Prop :=
  rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq ∧
    klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) = 0 ∧
    vecNormSq wb + vecNormSq wc1 ≤ pTotal

/-- Vanishing forward KL divergence $D(p_0 \| p_1) = 0$ is equivalent to matching Willie's
received power $|\mathbf{h}_w^H \mathbf{w}_{c,1}|^2 + |\mathbf{h}_w^H \mathbf{w}_b|^2 = \tau_2$
when $\sigma_w^2 > 0$. -/
theorem klDivReal_willie_eq_zero_iff (hw wc0 wc1 wb : Fin N → ℂ) {σwSq : ℝ} (hσw : 0 < σwSq) :
    klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) = 0 ↔
      channelGain hw wc1 + channelGain hw wb = tauWillie hw wc0 := by
  rw [klDivReal_eq_zero_iff (willieVarH0_pos hw wc0 hσw) (willieVarH1_pos hw wc1 wb hσw),
    willieVarH1_def, willieVarH0_def, tauWillie_def]
  constructor <;> intro h <;> linarith

/-- Vanishing reverse KL divergence $D(p_1 \| p_0) = 0$ is equivalent to matching Willie's
received power $|\mathbf{h}_w^H \mathbf{w}_{c,1}|^2 + |\mathbf{h}_w^H \mathbf{w}_b|^2 = \tau_2$
when $\sigma_w^2 > 0$. -/
theorem klDivReal_willie_symm_eq_zero_iff (hw wc0 wc1 wb : Fin N → ℂ)
    {σwSq : ℝ} (hσw : 0 < σwSq) :
    klDivReal (willieVarH1 hw wc1 wb σwSq) (willieVarH0 hw wc0 σwSq) = 0 ↔
      channelGain hw wc1 + channelGain hw wb = tauWillie hw wc0 := by
  rw [klDivReal_eq_zero_iff (willieVarH1_pos hw wc1 wb hσw) (willieVarH0_pos hw wc0 hσw),
    willieVarH1_def, willieVarH0_def, tauWillie_def]
  constructor <;> intro h <;> linarith

/-- Forward and reverse zero-KL covertness constraints $D(p_0 \| p_1) = 0$ and
$D(p_1 \| p_0) = 0$ are equivalent when $\sigma_w^2 > 0$. -/
theorem klDivReal_willie_eq_zero_iff_symm (hw wc0 wc1 wb : Fin N → ℂ)
    {σwSq : ℝ} (hσw : 0 < σwSq) :
    klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) = 0 ↔
      klDivReal (willieVarH1 hw wc1 wb σwSq) (willieVarH0 hw wc0 σwSq) = 0 := by
  rw [klDivReal_willie_eq_zero_iff hw wc0 wc1 wb hσw,
    klDivReal_willie_symm_eq_zero_iff hw wc0 wc1 wb hσw]

/-- Feasibility predicate for the epigraph reformulation with auxiliary SINR threshold
$r_b \ge 0$. -/
def IsPerfectEpigraphFeasible (hb hc hw wc0 wc1 wb : Fin N → ℂ)
    (σbSq σcSq pTotal rb : ℝ) : Prop :=
  0 ≤ rb ∧
    channelGain hb wb / (channelGain hb wc1 + σbSq) ≥ rb ∧
    channelGain hc wc1 / (channelGain hc wb + σcSq) = tauCarol hc wc0 / σcSq ∧
    channelGain hw wc1 + channelGain hw wb = tauWillie hw wc0 ∧
    vecNormSq wb + vecNormSq wc1 ≤ pTotal

/-- Exact equivalence between feasibility of the rate-based perfect-WCSI problem and existence of
an auxiliary SINR threshold $r_b \ge 0$ in the epigraph reformulation. -/
theorem isPerfectCovertFeasible_iff_exists_epigraph (hb hc hw wc0 wc1 wb : Fin N → ℂ)
    {σbSq σcSq σwSq pTotal : ℝ} (hσb : 0 < σbSq) (hσc : 0 < σcSq) (hσw : 0 < σwSq) :
    IsPerfectCovertFeasible hc hw wc0 wc1 wb σcSq σwSq pTotal ↔
      ∃ rb : ℝ, IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb := by
  constructor
  · rintro ⟨hrc, hkl, hpow⟩
    refine ⟨channelGain hb wb / (channelGain hb wc1 + σbSq), ?_, le_rfl, ?_, ?_, hpow⟩
    · exact div_nonneg (channelGain_nonneg hb wb)
        (add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb).le
    · rw [tauCarol_def]
      exact (rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1 wb hσc).mp hrc
    · exact (klDivReal_willie_eq_zero_iff hw wc0 wc1 wb hσw).mp hkl
  · rintro ⟨rb, _, _, hrc, hkl, hpow⟩
    refine ⟨?_, ?_, hpow⟩
    · rw [rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1 wb hσc, ← tauCarol_def]
      exact hrc
    · exact (klDivReal_willie_eq_zero_iff hw wc0 wc1 wb hσw).mpr hkl

/-- At an active SINR constraint $\frac{|\mathbf{h}_b^H \mathbf{w}_b|^2}{
|\mathbf{h}_b^H \mathbf{w}_{c,1}|^2 + \sigma_b^2} = r_b$, Bob's achievable rate equals
$\log_2(1 + r_b)$. -/
theorem rateBob_eq_logb_of_sinr_eq (hb wc1 wb : Fin N → ℂ) {σbSq rb : ℝ}
    (hsinr : channelGain hb wb / (channelGain hb wc1 + σbSq) = rb) :
    rateBob hb wc1 wb σbSq = Real.logb 2 (1 + rb) := by
  rw [rateBob_def, hsinr]

/-- Any epigraph-feasible threshold $r_b$ satisfies $\log_2(1 + r_b) \le R_b(\mathbf{w}_{c,1},
\mathbf{w}_b)$. -/
theorem logb_one_add_le_rateBob_of_epigraph {hb hc hw wc0 wc1 wb : Fin N → ℂ}
    {σbSq σcSq pTotal rb : ℝ}
    (hfeas : IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb) :
    Real.logb 2 (1 + rb) ≤ rateBob hb wc1 wb σbSq := by
  obtain ⟨hrb, hsinr, _, _, _⟩ := hfeas
  rw [rateBob_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Bob's achievable rate is monotone in his SINR $\frac{|\mathbf{h}_b^H \mathbf{w}_b|^2}{
|\mathbf{h}_b^H \mathbf{w}_{c,1}|^2 + \sigma_b^2}$ when $\sigma_b^2 > 0$. -/
theorem rateBob_le_rateBob_iff_sinr_le (hb wc1 wb wc1' wb' : Fin N → ℂ)
    {σbSq : ℝ} (hσb : 0 < σbSq) :
    rateBob hb wc1 wb σbSq ≤ rateBob hb wc1' wb' σbSq ↔
      channelGain hb wb / (channelGain hb wc1 + σbSq) ≤
        channelGain hb wb' / (channelGain hb wc1' + σbSq) := by
  have h1 : 0 < 1 + channelGain hb wb / (channelGain hb wc1 + σbSq) := by
    have hd : 0 < channelGain hb wc1 + σbSq :=
      add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb
    linarith [div_nonneg (channelGain_nonneg hb wb) hd.le]
  have h2 : 0 < 1 + channelGain hb wb' / (channelGain hb wc1' + σbSq) := by
    have hd : 0 < channelGain hb wc1' + σbSq :=
      add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1') hσb
    linarith [div_nonneg (channelGain_nonneg hb wb') hd.le]
  rw [rateBob_def, rateBob_def, Real.logb, Real.logb,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)), Real.log_le_log_iff h1 h2]
  exact add_le_add_iff_left 1

/-- Optimality equivalence between the rate-maximization problem (`Robust_covert.tex:534-541`)
and its epigraph reformulation (`Robust_covert.tex:559-567`): a feasible pair
$(\mathbf{w}_{c,1}^*, \mathbf{w}_b^*)$ maximizes $R_b$ over the rate problem if and only if
$((\mathbf{w}_{c,1}^*, \mathbf{w}_b^*), r_b^*)$ with
$r_b^* = \frac{|\mathbf{h}_b^H \mathbf{w}_b^*|^2}{|\mathbf{h}_b^H \mathbf{w}_{c,1}^*|^2 +
\sigma_b^2}$ maximizes $r_b$ over the epigraph problem. -/
theorem isPerfectCovert_optimal_iff_epigraph {hb hc hw wc0 wc1Star wbStar : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal : ℝ} (hσb : 0 < σbSq) (hσc : 0 < σcSq) (hσw : 0 < σwSq) :
    let rbStar := channelGain hb wbStar / (channelGain hb wc1Star + σbSq)
    (IsPerfectCovertFeasible hc hw wc0 wc1Star wbStar σcSq σwSq pTotal ∧
      ∀ wc1 wb, IsPerfectCovertFeasible hc hw wc0 wc1 wb σcSq σwSq pTotal →
        rateBob hb wc1 wb σbSq ≤ rateBob hb wc1Star wbStar σbSq) ↔
    (IsPerfectEpigraphFeasible hb hc hw wc0 wc1Star wbStar σbSq σcSq pTotal rbStar ∧
      ∀ wc1 wb rb, IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb →
        rb ≤ rbStar) := by
  intro rbStar
  have hrb_nn : 0 ≤ rbStar :=
    div_nonneg (channelGain_nonneg hb wbStar)
      (add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1Star) hσb).le
  constructor
  · rintro ⟨hfeasStar, hopt⟩
    have hcarol := (rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1Star wbStar hσc).mp hfeasStar.1
    have hwillie := (klDivReal_willie_eq_zero_iff hw wc0 wc1Star wbStar hσw).mp hfeasStar.2.1
    refine ⟨⟨hrb_nn, le_rfl, by simpa [tauCarol_def] using hcarol, hwillie, hfeasStar.2.2⟩,
      fun wc1 wb rb hfeas ↦ ?_⟩
    have hcov : IsPerfectCovertFeasible hc hw wc0 wc1 wb σcSq σwSq pTotal :=
      (isPerfectCovertFeasible_iff_exists_epigraph hb hc hw wc0 wc1 wb hσb hσc hσw).mpr
        ⟨rb, hfeas⟩
    have hle := (rateBob_le_rateBob_iff_sinr_le hb wc1 wb wc1Star wbStar hσb).mp (hopt wc1 wb hcov)
    exact le_trans hfeas.2.1 hle
  · rintro ⟨hfeasStar, hopt⟩
    have hcovStar : IsPerfectCovertFeasible hc hw wc0 wc1Star wbStar σcSq σwSq pTotal :=
      (isPerfectCovertFeasible_iff_exists_epigraph hb hc hw wc0 wc1Star wbStar hσb hσc hσw).mpr
        ⟨rbStar, hfeasStar⟩
    refine ⟨hcovStar, fun wc1 wb hcov ↦ ?_⟩
    obtain ⟨rb, hfeas⟩ :=
      (isPerfectCovertFeasible_iff_exists_epigraph hb hc hw wc0 wc1 wb hσb hσc hσw).mp hcov
    have hsinr :
        channelGain hb wb / (channelGain hb wc1 + σbSq) ≤ rbStar := by
      have hsinr_feas :
          IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal
            (channelGain hb wb / (channelGain hb wc1 + σbSq)) :=
        ⟨div_nonneg (channelGain_nonneg hb wb)
          (add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb).le,
          le_rfl, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
      exact hopt wc1 wb _ hsinr_feas
    exact (rateBob_le_rateBob_iff_sinr_le hb wc1 wb wc1Star wbStar hσb).mpr hsinr

end PerfectCovertAndEpigraph

section SemidefiniteRelaxation

variable {N : ℕ}

/-- Feasibility predicate for the semidefinite relaxation (SDR) of the perfect-WCSI covert
beamforming problem on covariance matrices $\mathbf{W}_{c,1}, \mathbf{W}_b \succeq \mathbf{0}$
with SINR threshold $r_b \ge 0$. -/
def IsPerfectSdrFeasible (hb hc hw wc0 : Fin N → ℂ)
    (Wc1 Wb : Matrix (Fin N) (Fin N) ℂ) (σbSq σcSq pTotal rb : ℝ) : Prop :=
  0 ≤ rb ∧
    quadFormTrace hb Wb ≥ rb * (quadFormTrace hb Wc1 + σbSq) ∧
    σcSq * quadFormTrace hc Wc1 =
      tauCarol hc wc0 * quadFormTrace hc Wb + tauCarol hc wc0 * σcSq ∧
    quadFormTrace hw Wc1 + quadFormTrace hw Wb = tauWillie hw wc0 ∧
    Wc1.trace.re + Wb.trace.re ≤ pTotal ∧
    Wc1.PosSemidef ∧
    Wb.PosSemidef

/-- Lifting rank-one outer products $\mathbf{W}_{c,1} = \mathbf{w}_{c,1}\mathbf{w}_{c,1}^H$ and
$\mathbf{W}_b = \mathbf{w}_b\mathbf{w}_b^H$ preserves feasibility from the epigraph problem to
its semidefinite relaxation when $\sigma_b^2 > 0$ and $\sigma_c^2 > 0$. -/
theorem isPerfectEpigraphFeasible_implies_sdr {hb hc hw wc0 wc1 wb : Fin N → ℂ}
    {σbSq σcSq pTotal rb : ℝ} (hσb : 0 < σbSq) (hσc : 0 < σcSq)
    (hfeas : IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb) :
    IsPerfectSdrFeasible hb hc hw wc0
      (Matrix.vecMulVec wc1 (star wc1)) (Matrix.vecMulVec wb (star wb))
      σbSq σcSq pTotal rb := by
  obtain ⟨hrb, hsinr_b, hsinr_c, hwillie, hpow⟩ := hfeas
  have hden_b : 0 < channelGain hb wc1 + σbSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb
  have hden_c : 0 < channelGain hc wb + σcSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hc wb) hσc
  refine ⟨hrb, ?_, ?_, ?_, ?_,
    Matrix.posSemidef_vecMulVec_self_star wc1, Matrix.posSemidef_vecMulVec_self_star wb⟩
  · simp only [quadFormTrace_vecMulVec]
    exact (le_div_iff₀ hden_b).mp hsinr_b
  · simp only [quadFormTrace_vecMulVec]
    have hmul := (div_eq_div_iff hden_c.ne' hσc.ne').mp hsinr_c
    linarith
  · simp only [quadFormTrace_vecMulVec]
    exact hwillie
  · rw [trace_vecMulVec_self_star, trace_vecMulVec_self_star]
    linarith

/-- Exact rank-one recovery: if a semidefinite relaxation feasible pair $(\mathbf{W}_{c,1},
\mathbf{W}_b)$ satisfies $\mathrm{rank}(\mathbf{W}_{c,1}) = 1$ and
$\mathrm{rank}(\mathbf{W}_b) = 1$ with $\sigma_b^2 > 0$ and $\sigma_c^2 > 0$, then there exist
rank-one beamforming vectors $(\mathbf{w}_{c,1}, \mathbf{w}_b)$ feasible for the epigraph
problem at the same threshold $r_b$. -/
theorem isPerfectSdrFeasible_rankOne_implies_epigraph {hb hc hw wc0 : Fin N → ℂ}
    {Wc1 Wb : Matrix (Fin N) (Fin N) ℂ} {σbSq σcSq pTotal rb : ℝ}
    (hσb : 0 < σbSq) (hσc : 0 < σcSq)
    (hfeas : IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal rb)
    (hrank_c : Wc1.rank = 1) (hrank_b : Wb.rank = 1) :
    ∃ wc1 wb : Fin N → ℂ,
      Wc1 = Matrix.vecMulVec wc1 (star wc1) ∧
      Wb = Matrix.vecMulVec wb (star wb) ∧
      IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb := by
  obtain ⟨hrb, hsinr_b, hsinr_c, hwillie, hpow, hpsd_c, hpsd_b⟩ := hfeas
  obtain ⟨wc1, rfl⟩ := exists_vec_outerSelf_of_posSemidef_rank_one hpsd_c hrank_c
  obtain ⟨wb, rfl⟩ := exists_vec_outerSelf_of_posSemidef_rank_one hpsd_b hrank_b
  simp only [quadFormTrace_vecMulVec] at hsinr_b hsinr_c hwillie
  rw [trace_vecMulVec_self_star, trace_vecMulVec_self_star] at hpow
  have hden_b : 0 < channelGain hb wc1 + σbSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb
  have hden_c : 0 < channelGain hc wb + σcSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hc wb) hσc
  refine ⟨wc1, wb, rfl, rfl, hrb, ?_, ?_, hwillie, by linarith⟩
  · exact (le_div_iff₀ hden_b).mpr hsinr_b
  · rw [div_eq_div_iff hden_c.ne' hσc.ne']
    linarith

/-- Intended-domain joint non-vacuity witness on $N = 3$ antennas (`Robust_covert.tex:534-591`):
concrete channels and beamformers with nonzero cover and covert signal powers ($\tau_1 = 1$,
$\tau_2 = 1$, $R_b = 1 > 0$) satisfying `IsPerfectCovertFeasible`, `IsPerfectEpigraphFeasible`,
and `IsPerfectSdrFeasible`. -/
theorem exists_perfectCovertAndSdrFeasible_witness :
    ∃ (hb hc hw wc0 wc1 wb : Fin 3 → ℂ) (σbSq σcSq σwSq pTotal rb : ℝ),
      0 < σbSq ∧ 0 < σcSq ∧ 0 < σwSq ∧ 0 < pTotal ∧ 0 < rb ∧
      0 < tauCarol hc wc0 ∧ 0 < tauWillie hw wc0 ∧
      0 < rateBob hb wc1 wb σbSq ∧
      IsPerfectCovertFeasible hc hw wc0 wc1 wb σcSq σwSq pTotal ∧
      IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb σbSq σcSq pTotal rb ∧
      IsPerfectSdrFeasible hb hc hw wc0
        (Matrix.vecMulVec wc1 (star wc1)) (Matrix.vecMulVec wb (star wb))
        σbSq σcSq pTotal rb := by
  let hb : Fin 3 → ℂ := ![1, 0, 0]
  let hc : Fin 3 → ℂ := ![0, 1, 0]
  let hw : Fin 3 → ℂ := ![1, 1, 1]
  let wc0 : Fin 3 → ℂ := ![0, 1, 0]
  let wc1 : Fin 3 → ℂ := ![0, 1, 0]
  let wb : Fin 3 → ℂ := ![1, 0, -1]
  have hcarol_eq : rateCarolH1 hc wc1 wb 1 = rateCarolH0 hc wc0 1 := by
    norm_num [rateCarolH1_def, rateCarolH0_def, channelGain_def, channelInner_apply,
      Fin.sum_univ_three, hc, wc0, wc1, wb]
  have hkl0 : klDivReal (willieVarH0 hw wc0 1) (willieVarH1 hw wc1 wb 1) = 0 := by
    rw [klDivReal_willie_eq_zero_iff hw wc0 wc1 wb zero_lt_one]
    norm_num [channelGain_def, tauWillie_def, channelInner_apply, Fin.sum_univ_three,
      hw, wc0, wc1, wb]
  have hcov : IsPerfectCovertFeasible hc hw wc0 wc1 wb 1 1 4 := by
    refine ⟨hcarol_eq, hkl0, ?_⟩
    norm_num [vecNormSq_def, Fin.sum_univ_three, wc1, wb]
  have hepi : IsPerfectEpigraphFeasible hb hc hw wc0 wc1 wb 1 1 4 1 := by
    refine ⟨zero_le_one, ?_, ?_, ?_, hcov.2.2⟩
    · norm_num [channelGain_def, channelInner_apply, Fin.sum_univ_three, hb, wc1, wb]
    · norm_num [tauCarol_def, channelGain_def, channelInner_apply, Fin.sum_univ_three,
        hc, wc0, wc1, wb]
    · norm_num [tauWillie_def, channelGain_def, channelInner_apply, Fin.sum_univ_three,
        hw, wc0, wc1, wb]
  have hsdr := isPerfectEpigraphFeasible_implies_sdr zero_lt_one zero_lt_one hepi
  refine ⟨hb, hc, hw, wc0, wc1, wb, 1, 1, 1, 4, 1,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, ?_, ?_, ?_,
    hcov, hepi, hsdr⟩
  · norm_num [tauCarol_def, channelGain_def, channelInner_apply, Fin.sum_univ_three, hc, wc0]
  · norm_num [tauWillie_def, channelGain_def, channelInner_apply, Fin.sum_univ_three, hw, wc0]
  · rw [rateBob_def]
    apply Real.logb_pos (by norm_num)
    norm_num [channelGain_def, channelInner_apply, Fin.sum_univ_three, hb, wc1, wb]

end SemidefiniteRelaxation

section ParametricConcavity

variable {N : ℕ}

/-- Semidefinite constraint set $\mathcal{W}$ of pairs $(\mathbf{W}_b, \mathbf{W}_{c,1})$
satisfying Carol's QoS equality, Willie's covert power equality, the total power budget, and
positive semidefiniteness. -/
def perfectSdrConstraintSet (hc hw wc0 : Fin N → ℂ) (σcSq pTotal : ℝ) :
    Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  {W | σcSq * quadFormTrace hc W.snd =
        tauCarol hc wc0 * quadFormTrace hc W.fst + tauCarol hc wc0 * σcSq ∧
      quadFormTrace hw W.snd + quadFormTrace hw W.fst = tauWillie hw wc0 ∧
      W.snd.trace.re + W.fst.trace.re ≤ pTotal ∧
      W.snd.PosSemidef ∧
      W.fst.PosSemidef}

/-- Bob's useful signal power $\phi(\mathbf{W}_b) = \mathrm{Tr}(\mathbf{h}_b^H \mathbf{W}_b
\mathbf{h}_b)$. -/
@[expose] def bobSignalPower (hb : Fin N → ℂ) (Wb : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  quadFormTrace hb Wb

/-- Definitional expansion of `bobSignalPower`. -/
lemma bobSignalPower_def (hb : Fin N → ℂ) (Wb : Matrix (Fin N) (Fin N) ℂ) :
    bobSignalPower hb Wb = quadFormTrace hb Wb :=
  rfl

/-- Bob's interference-plus-noise power $\theta(\mathbf{W}_{c,1}) =
\mathrm{Tr}(\mathbf{h}_b^H \mathbf{W}_{c,1} \mathbf{h}_b) + \sigma_b^2$. -/
@[expose]
def bobInterfNoisePower (hb : Fin N → ℂ) (Wc1 : Matrix (Fin N) (Fin N) ℂ) (σbSq : ℝ) : ℝ :=
  quadFormTrace hb Wc1 + σbSq

/-- Definitional expansion of `bobInterfNoisePower`. -/
lemma bobInterfNoisePower_def (hb : Fin N → ℂ) (Wc1 : Matrix (Fin N) (Fin N) ℂ) (σbSq : ℝ) :
    bobInterfNoisePower hb Wc1 σbSq = quadFormTrace hb Wc1 + σbSq :=
  rfl

/-- Positivity $\theta(\mathbf{W}_{c,1}) > 0$ for any $\mathbf{W}_{c,1} \succeq \mathbf{0}$ and
$\sigma_b^2 > 0$. -/
lemma bobInterfNoisePower_pos (hb : Fin N → ℂ) {Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hWc1 : Wc1.PosSemidef) {σbSq : ℝ} (hσb : 0 < σbSq) :
    0 < bobInterfNoisePower hb Wc1 σbSq :=
  add_pos_of_nonneg_of_pos (quadFormTrace_nonneg hb hWc1) hσb

/-- Equivalence between `IsPerfectSdrFeasible` and membership in `perfectSdrConstraintSet` with
$\phi(\mathbf{W}_b) \ge r_b \theta(\mathbf{W}_{c,1})$. -/
lemma isPerfectSdrFeasible_iff_mem_constraintSet (hb hc hw wc0 : Fin N → ℂ)
    (Wc1 Wb : Matrix (Fin N) (Fin N) ℂ) (σbSq σcSq pTotal rb : ℝ) :
    IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal rb ↔
      0 ≤ rb ∧ (Wb, Wc1) ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal ∧
        rb * bobInterfNoisePower hb Wc1 σbSq ≤ bobSignalPower hb Wb := by
  simp only [IsPerfectSdrFeasible, perfectSdrConstraintSet, Set.mem_ofPred_eq,
    bobSignalPower_def, bobInterfNoisePower_def, ge_iff_le]
  tauto

/-- Downward-closed feasibility in $r_b \ge 0$: if the SDR problem is feasible at $r_2$ and
$0 \le r_1 \le r_2$, then it is feasible at $r_1$ with the same matrices. -/
theorem isPerfectSdrFeasible_anti_rb {hb hc hw wc0 : Fin N → ℂ}
    {Wc1 Wb : Matrix (Fin N) (Fin N) ℂ} {σbSq σcSq pTotal r1 r2 : ℝ}
    (hσb : 0 < σbSq) (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2)
    (hfeas : IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal r2) :
    IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal r1 := by
  rw [isPerfectSdrFeasible_iff_mem_constraintSet] at hfeas ⊢
  obtain ⟨_, hW, hsinr⟩ := hfeas
  have hθ_pos := bobInterfNoisePower_pos hb hW.2.2.2.1 hσb
  refine ⟨hr1, hW, ?_⟩
  calc r1 * bobInterfNoisePower hb Wc1 σbSq
      ≤ r2 * bobInterfNoisePower hb Wc1 σbSq := mul_le_mul_of_nonneg_right hr12 hθ_pos.le
    _ ≤ bobSignalPower hb Wb := hsinr

/-- Feasible SINR threshold set $\{r_b \ge 0 \mid \exists \mathbf{W} \in \mathcal{W},\;
\phi(\mathbf{W}_b) \ge r_b \theta(\mathbf{W}_{c,1})\}$ of the SDR problem. -/
def perfectSdrFeasibleSet (hb hc hw wc0 : Fin N → ℂ) (σbSq σcSq pTotal : ℝ) : Set ℝ :=
  {rb : ℝ | 0 ≤ rb ∧ ∃ W ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
    bobSignalPower hb W.fst ≥ rb * bobInterfNoisePower hb W.snd σbSq}

/-- The feasible SINR threshold set of the SDR problem is convex. -/
theorem convex_perfectSdrFeasibleSet (hb hc hw wc0 : Fin N → ℂ)
    {σbSq σcSq pTotal : ℝ} (hσb : 0 < σbSq) :
    Convex ℝ (perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal) := by
  intro r1 hr1 r2 hr2 a b ha hb_nonneg hab
  obtain ⟨hr1_nn, W1, hW1, hsinr1⟩ := hr1
  obtain ⟨hr2_nn, W2, hW2, hsinr2⟩ := hr2
  refine ⟨add_nonneg (mul_nonneg ha hr1_nn) (mul_nonneg hb_nonneg hr2_nn), ?_⟩
  rcases le_total r1 r2 with h12 | h21
  · refine ⟨W2, hW2, ?_⟩
    have hθ2_pos := bobInterfNoisePower_pos hb hW2.2.2.2.1 hσb
    have hcomb : a * r1 + b * r2 ≤ r2 := by
      calc a * r1 + b * r2 ≤ a * r2 + b * r2 := by nlinarith
        _ = (a + b) * r2 := by ring
        _ = r2 := by rw [hab, one_mul]
    calc (a * r1 + b * r2) * bobInterfNoisePower hb W2.snd σbSq
        ≤ r2 * bobInterfNoisePower hb W2.snd σbSq :=
          mul_le_mul_of_nonneg_right hcomb hθ2_pos.le
      _ ≤ bobSignalPower hb W2.fst := hsinr2
  · refine ⟨W1, hW1, ?_⟩
    have hθ1_pos := bobInterfNoisePower_pos hb hW1.2.2.2.1 hσb
    have hcomb : a * r1 + b * r2 ≤ r1 := by
      calc a * r1 + b * r2 ≤ a * r1 + b * r1 := by nlinarith
        _ = (a + b) * r1 := by ring
        _ = r1 := by rw [hab, one_mul]
    calc (a * r1 + b * r2) * bobInterfNoisePower hb W1.snd σbSq
        ≤ r1 * bobInterfNoisePower hb W1.snd σbSq :=
          mul_le_mul_of_nonneg_right hcomb hθ1_pos.le
      _ ≤ bobSignalPower hb W1.fst := hsinr1

/-- Parametric objective value $g(r_b) = \sup \{r_b \mid \mathbf{W} \in \mathcal{W},\;
\phi(\mathbf{W}_b) \ge r_b \theta(\mathbf{W}_{c,1})\}$ as a function of $r_b \ge 0$. -/
noncomputable def lemma1Obj (hb hc hw wc0 : Fin N → ℂ)
    (σbSq σcSq pTotal rb : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ W ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
    bobSignalPower hb W.fst ≥ rb * bobInterfNoisePower hb W.snd σbSq ∧ x = rb}

/-- On the feasible threshold set, `lemma1Obj` evaluates to $r_b$. -/
lemma lemma1Obj_eq_self_of_mem {hb hc hw wc0 : Fin N → ℂ}
    {σbSq σcSq pTotal rb : ℝ}
    (hrb : rb ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal) :
    lemma1Obj hb hc hw wc0 σbSq σcSq pTotal rb = rb := by
  obtain ⟨_, W, hW, hsinr⟩ := hrb
  have hset :
      {x : ℝ | ∃ W' ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
        bobSignalPower hb W'.fst ≥ rb * bobInterfNoisePower hb W'.snd σbSq ∧ x = rb} = {rb} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, hx⟩ ↦ hx, fun hx ↦ ⟨W, hW, hsinr, hx⟩⟩
  rw [lemma1Obj, hset, csSup_singleton]

/-- Jensen concavity inequality $\theta g(x_1) + (1 - \theta) g(x_2) \le
g(\theta x_1 + (1 - \theta) x_2)$ for $0 \le \theta \le 1$ on the feasible threshold set. -/
theorem lemma1_jensen_ineq (hb hc hw wc0 : Fin N → ℂ)
    {σbSq σcSq pTotal x1 x2 θ : ℝ} (hσb : 0 < σbSq)
    (hx1 : x1 ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal)
    (hx2 : x2 ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * lemma1Obj hb hc hw wc0 σbSq σcSq pTotal x1 +
      (1 - θ) * lemma1Obj hb hc hw wc0 σbSq σcSq pTotal x2 ≤
    lemma1Obj hb hc hw wc0 σbSq σcSq pTotal (θ * x1 + (1 - θ) * x2) := by
  have hconv := convex_perfectSdrFeasibleSet hb hc hw wc0 hσb hx1 hx2 hθ0
    (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
  simp only [smul_eq_mul] at hconv
  rw [lemma1Obj_eq_self_of_mem hx1, lemma1Obj_eq_self_of_mem hx2,
    lemma1Obj_eq_self_of_mem hconv]

/-- Concavity of $g(r_b)$ on the convex feasible SINR threshold set. -/
theorem concaveOn_lemma1Obj (hb hc hw wc0 : Fin N → ℂ)
    {σbSq σcSq pTotal : ℝ} (hσb : 0 < σbSq) :
    ConcaveOn ℝ (perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal)
      (lemma1Obj hb hc hw wc0 σbSq σcSq pTotal) :=
  (concaveOn_id (convex_perfectSdrFeasibleSet hb hc hw wc0 hσb)).congr
    fun _ hrb ↦ (lemma1Obj_eq_self_of_mem hrb).symm

/-- Extended-real parametric objective value
$g_{\mathrm{ext}}(r_b) = \sup \{r_b \in \mathbb{R} \cup \{\pm\infty\} \mid r_b \ge 0,\;
\mathbf{W} \in \mathcal{W},\; \phi(\mathbf{W}_b) \ge r_b \theta(\mathbf{W}_{c,1})\}$,
taking value $-\infty$ (`⊥ : EReal`) at infeasible thresholds
(`Robust_covert.tex:603-610`). -/
noncomputable def lemma1ExtendedObj (hb hc hw wc0 : Fin N → ℂ)
    (σbSq σcSq pTotal rb : ℝ) : EReal :=
  sSup {x : EReal | 0 ≤ rb ∧ ∃ W ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
    bobSignalPower hb W.fst ≥ rb * bobInterfNoisePower hb W.snd σbSq ∧ x = (rb : EReal)}

/-- On `perfectSdrFeasibleSet`, `lemma1ExtendedObj` equals `(lemma1Obj ... rb : EReal)`. -/
lemma lemma1ExtendedObj_eq_coe_of_mem {hb hc hw wc0 : Fin N → ℂ}
    {σbSq σcSq pTotal rb : ℝ}
    (hrb : rb ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal) :
    lemma1ExtendedObj hb hc hw wc0 σbSq σcSq pTotal rb =
      (lemma1Obj hb hc hw wc0 σbSq σcSq pTotal rb : EReal) := by
  rw [lemma1Obj_eq_self_of_mem hrb]
  obtain ⟨hrb_nn, W, hW, hsinr⟩ := hrb
  have hset :
      {x : EReal | 0 ≤ rb ∧ ∃ W' ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
        bobSignalPower hb W'.fst ≥ rb * bobInterfNoisePower hb W'.snd σbSq ∧ x = (rb : EReal)} =
      {(rb : EReal)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, hx⟩ ↦ hx, fun hx ↦ ⟨hrb_nn, W, hW, hsinr, hx⟩⟩
  rw [lemma1ExtendedObj, hset, csSup_singleton]

/-- Outside `perfectSdrFeasibleSet`, `lemma1ExtendedObj` equals `⊥` ($-\infty$). -/
lemma lemma1ExtendedObj_eq_bot_of_notMem {hb hc hw wc0 : Fin N → ℂ}
    {σbSq σcSq pTotal rb : ℝ}
    (hrb : rb ∉ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal) :
    lemma1ExtendedObj hb hc hw wc0 σbSq σcSq pTotal rb = ⊥ := by
  have hset :
      {x : EReal | 0 ≤ rb ∧ ∃ W' ∈ perfectSdrConstraintSet hc hw wc0 σcSq pTotal,
        bobSignalPower hb W'.fst ≥ rb * bobInterfNoisePower hb W'.snd σbSq ∧ x = (rb : EReal)} =
      ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hrb_nn, W, hW, hsinr, _⟩
    exact hrb ⟨hrb_nn, W, hW, hsinr⟩
  rw [lemma1ExtendedObj, hset]
  simp

/-- Extended-real Jensen concavity for Lemma 1 (`Robust_covert.tex:603-610`,
Appendix A `Robust_covert.tex:1272-1332`): for all $x_1, x_2 \in \mathbb{R}$ and
$0 \le \theta \le 1$ (in particular on $[0, \infty)$),
$\theta\,g_{\mathrm{ext}}(x_1) + (1-\theta)\,g_{\mathrm{ext}}(x_2) \le
g_{\mathrm{ext}}(\theta x_1 + (1-\theta)x_2)$. -/
theorem lemma1ExtendedObj_jensen (hb hc hw wc0 : Fin N → ℂ)
    {σbSq σcSq pTotal x1 x2 θ : ℝ} (hσb : 0 < σbSq) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (θ : EReal) * lemma1ExtendedObj hb hc hw wc0 σbSq σcSq pTotal x1 +
      ((1 - θ : ℝ) : EReal) * lemma1ExtendedObj hb hc hw wc0 σbSq σcSq pTotal x2 ≤
    lemma1ExtendedObj hb hc hw wc0 σbSq σcSq pTotal (θ * x1 + (1 - θ) * x2) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · simp
  by_cases h1 : x1 ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal
  · by_cases h2 : x2 ∈ perfectSdrFeasibleSet hb hc hw wc0 σbSq σcSq pTotal
    · have hconv := convex_perfectSdrFeasibleSet hb hc hw wc0 hσb h1 h2 hθ0
        (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
      simp only [smul_eq_mul] at hconv
      rw [lemma1ExtendedObj_eq_coe_of_mem h1, lemma1ExtendedObj_eq_coe_of_mem h2,
        lemma1ExtendedObj_eq_coe_of_mem hconv, lemma1Obj_eq_self_of_mem h1,
        lemma1Obj_eq_self_of_mem h2, lemma1Obj_eq_self_of_mem hconv]
      norm_cast
    · rw [lemma1ExtendedObj_eq_bot_of_notMem h2,
        EReal.coe_mul_bot_of_pos (sub_pos.mpr hθ_lt), EReal.add_bot]
      exact bot_le
  · rw [lemma1ExtendedObj_eq_bot_of_notMem h1, EReal.coe_mul_bot_of_pos hθ_pos, EReal.bot_add]
    exact bot_le

end ParametricConcavity

section BisectionMethod

/-- Single bisection iteration for a feasibility predicate $P$ on a bracket $[r_{b,l}, r_{b,u}]$:
evaluates $r_{\mathrm{mid}} = (r_{b,l} + r_{b,u}) / 2$ and updates $r_{b,l} \gets r_{\mathrm{mid}}$
when $P(r_{\mathrm{mid}})$ holds, or $r_{b,u} \gets r_{\mathrm{mid}}$ otherwise. -/
@[expose]
noncomputable def bisectionStep (P : ℝ → Prop) [DecidablePred P] (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let rmid := (bracket.fst + bracket.snd) / 2
  if P rmid then (rmid, bracket.snd) else (bracket.fst, rmid)

/-- Definitional expansion of `bisectionStep`. -/
lemma bisectionStep_apply (P : ℝ → Prop) [DecidablePred P] (bracket : ℝ × ℝ) :
    bisectionStep P bracket =
      let rmid := (bracket.fst + bracket.snd) / 2
      if P rmid then (rmid, bracket.snd) else (bracket.fst, rmid) :=
  rfl

/-- $n$-step bisection iteration starting from an initial bracket $[r_{b,l}, r_{b,u}]$. -/
@[expose]
noncomputable def bisectionRun (P : ℝ → Prop) [DecidablePred P] : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, bracket => bracket
  | n + 1, bracket => bisectionRun P n (bisectionStep P bracket)

/-- Base case of `bisectionRun`. -/
@[simp]
lemma bisectionRun_zero (P : ℝ → Prop) [DecidablePred P] (bracket : ℝ × ℝ) :
    bisectionRun P 0 bracket = bracket :=
  rfl

/-- Inductive step of `bisectionRun`. -/
@[simp]
lemma bisectionRun_succ (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (bracket : ℝ × ℝ) :
    bisectionRun P (n + 1) bracket = bisectionRun P n (bisectionStep P bracket) :=
  rfl

/-- A single bisection step preserves ordering $r_{b,l} \le r_{b,u}$ and stays inside the
previous bracket. -/
lemma bisectionStep_order_and_subset (P : ℝ → Prop) [DecidablePred P] {bracket : ℝ × ℝ}
    (hle : bracket.fst ≤ bracket.snd) :
    (bisectionStep P bracket).fst ≤ (bisectionStep P bracket).snd ∧
      bracket.fst ≤ (bisectionStep P bracket).fst ∧
      (bisectionStep P bracket).snd ≤ bracket.snd := by
  simp only [bisectionStep_apply]
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- A single bisection step preserves the feasibility/infeasibility bracket invariant
$P(r_{b,l}) \wedge \neg P(r_{b,u})$. -/
lemma bisectionStep_preserves_bracket (P : ℝ → Prop) [DecidablePred P] {bracket : ℝ × ℝ}
    (hinv : P bracket.fst ∧ ¬P bracket.snd) :
    P (bisectionStep P bracket).fst ∧ ¬P (bisectionStep P bracket).snd := by
  simp only [bisectionStep_apply]
  split_ifs with hmid
  · exact ⟨hmid, hinv.2⟩
  · exact ⟨hinv.1, hmid⟩

/-- After $n$ iterations, the bisection bracket remains nested inside the initial bracket and
preserves $P(r_{b,l}^{(n)}) \wedge \neg P(r_{b,u}^{(n)})$. -/
theorem bisectionRun_preserves_bracket (P : ℝ → Prop) [DecidablePred P] (n : ℕ)
    {bracket : ℝ × ℝ} (hle : bracket.fst ≤ bracket.snd)
    (hinv : P bracket.fst ∧ ¬P bracket.snd) :
    (bisectionRun P n bracket).fst ≤ (bisectionRun P n bracket).snd ∧
      bracket.fst ≤ (bisectionRun P n bracket).fst ∧
      (bisectionRun P n bracket).snd ≤ bracket.snd ∧
      P (bisectionRun P n bracket).fst ∧
      ¬P (bisectionRun P n bracket).snd := by
  induction n generalizing bracket with
  | zero =>
    exact ⟨hle, le_rfl, le_rfl, hinv⟩
  | succ n ih =>
    obtain ⟨hle', hsub1, hsub2⟩ := bisectionStep_order_and_subset P hle
    have hinv' := bisectionStep_preserves_bracket P hinv
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hle' hinv'
    exact ⟨h1, le_trans hsub1 h2, le_trans h3 hsub2, h4, h5⟩

/-- A single bisection step halves the bracket width. -/
lemma bisectionStep_width (P : ℝ → Prop) [DecidablePred P] (bracket : ℝ × ℝ) :
    (bisectionStep P bracket).snd - (bisectionStep P bracket).fst =
      (bracket.snd - bracket.fst) / 2 := by
  simp only [bisectionStep_apply]
  split_ifs <;> ring

/-- After $n$ iterations, the bracket width equals $(r_{b,u} - r_{b,l}) / 2^n$. -/
theorem bisectionRun_width (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (bracket : ℝ × ℝ) :
    (bisectionRun P n bracket).snd - (bisectionRun P n bracket).fst =
      (bracket.snd - bracket.fst) / (2 : ℝ) ^ n := by
  induction n generalizing bracket with
  | zero =>
    simp
  | succ n ih =>
    rw [bisectionRun_succ, ih, bisectionStep_width, div_div, pow_succ', mul_comm]

/-- For any tolerance $\zeta_1 > 0$ and initial bracket $[r_{b,l}, r_{b,u}]$, bisection
terminates in finitely many steps with width strictly below $\zeta_1$. -/
theorem exists_bisectionRun_width_lt (P : ℝ → Prop) [DecidablePred P] (bracket : ℝ × ℝ)
    {ζ₁ : ℝ} (hζ : 0 < ζ₁) :
    ∃ n : ℕ, (bisectionRun P n bracket).snd - (bisectionRun P n bracket).fst < ζ₁ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((bracket.snd - bracket.fst) / ζ₁) one_lt_two
  refine ⟨n, ?_⟩
  rw [bisectionRun_width, div_lt_iff₀ (pow_pos (by norm_num) n)]
  have hmul := (div_lt_iff₀ hζ).mp hn
  linarith

/-- Any SDR-feasible threshold $r_b^* \ge r_{b,l}^{(n)}$ lies inside the $n$-step bisection
bracket $[r_{b,l}^{(n)}, r_{b,u}^{(n)}]$ for the SDR feasibility predicate when
$\sigma_b^2 > 0$. -/
theorem bisectionRun_sdr_contains_feasible {N : ℕ} {hb hc hw wc0 : Fin N → ℂ}
    {σbSq σcSq pTotal rbu rbStar : ℝ} (hσb : 0 < σbSq) (hrbu : 0 ≤ rbu)
    (h0 : ∃ Wc1 Wb, IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal 0)
    (hu : ¬∃ Wc1 Wb, IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal rbu)
    (hstar : ∃ Wc1 Wb, IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal rbStar)
    (n : ℕ) :
    let P := fun r ↦ ∃ Wc1 Wb, IsPerfectSdrFeasible hb hc hw wc0 Wc1 Wb σbSq σcSq pTotal r
    have : DecidablePred P := Classical.decPred P
    let br := bisectionRun P n (0, rbu)
    (br.fst ≤ rbStar → rbStar ≤ br.snd) ∧ br.snd - br.fst = rbu / (2 : ℝ) ^ n := by
  intro P _ br
  obtain ⟨hle, h0le, _, _, hnot_u⟩ :=
    bisectionRun_preserves_bracket P n (bracket := (0, rbu)) hrbu ⟨h0, hu⟩
  refine ⟨fun hlow ↦ ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    obtain ⟨Wc1, Wb, hfeas_star⟩ := hstar
    have hupper_nonneg : 0 ≤ br.snd := le_trans h0le hle
    exact hnot_u ⟨Wc1, Wb, isPerfectSdrFeasible_anti_rb hσb hupper_nonneg hgt.le hfeas_star⟩
  · simpa [br] using bisectionRun_width P n (0, rbu)

end BisectionMethod

end Papers.arxiv_2103_16786
