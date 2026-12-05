module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang X. Vu, Symeon Chatzinotas, Van-Dinh
   Nguyen, Dinh Thai Hoang, Diep N. Nguyen, Marco Di Renzo, Bjorn Ottersten, "Machine
   Learning-Enabled Joint Antenna Selection and Precoding Design: From Offline Complexity to
   Online Performance", arXiv:2101.07004 (v1), https://arxiv.org/abs/2101.07004. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2101_07004.SDRFormulation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2101_07004.QuadraticOverLinear

/-!
# Difference-of-Convex (DC) Formulation, Errata Disproofs, Sharp Repair, and Algorithm 2

This module formalizes Section III-A2 of Vu et al. (`arXiv:2101.07004v1`):

- Problem `(OP:dc1)` (eqs. (11)–(11c)) and its exact equivalence with Problem `P1` (eq. (5)),
  including the algebraic rewriting `(eq:OP2 c1 equiv)` (eq. (12)).
- **Case-1 Source Discrepancies in `(eq:OP2 c1 app)` (eq. (13), lines 418–420 & 434)**:
  1. `erratum_paperDCLHS_nonreal_and_ne`: On a feasible `P1` system with $M = 2 \ge K = 2$,
     the printed LHS $\sum_{i \neq k} \mathbf{w}_{k,\mathcal{A}}^H \mathbf{H}_k
     \mathbf{w}_{i,\mathcal{A}} + \sigma^2$ has index $k$ instead of $i$ on the first factor,
     has nonzero imaginary part, and differs from $\sum_{i \neq k} |\mathbf{h}_{k,\mathcal{A}}
     \mathbf{w}_{i,\mathcal{A}}|^2 + \sigma^2$.
  2. `erratum_paperDCRHS_nonreal` and `erratum_paperDCRHS_violates_lower_bound`: On feasible
     `(OP:dc1)` points $(\hat{\mathbf{w}}, \hat{\mathbf{u}})$ with $M \ge K$, the printed RHS
     involving $\mathbf{H}_k \pm \mathbf{H}_k^T$ can be non-real, and even when purely real can
     strictly exceed $\frac{|\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}}|^2}{u_k}$
     (explicit feasible witness: $M = 2, K = 1$, $\mathbf{h} = [1, i]$,
     $\hat{\mathbf{w}} = [1, -i]^T$, $\hat{u} = 1$, $\mathbf{w} = [1, i]^T$, $u = 1/2$, where
     RHS $= 2 > 0$).
  3. `paperDCRHS_eq_repaired_of_real`: When $\mathbf{h}, \mathbf{w}, \hat{\mathbf{w}}$ are real,
     the printed RHS agrees identically with the sharp first-order Taylor lower bound.
- **Sharp Repair** (`repairedDCRHS`, `IsFeasibleP3`): Using the true real-Fréchet first-order
  Taylor expansion $\frac{2\,\mathrm{Re}(\mathbf{w}_k^H \mathbf{H}_k \hat{\mathbf{w}}_k)}
  {\hat{u}_k} - u_k \frac{|\mathbf{h}_k \hat{\mathbf{w}}_k|^2}{\hat{u}_k^2}$ (proved in
  `QuadraticOverLinear.lean`), we establish:
  - Concavity of the objective (`concaveOn_objDC`) and convexity of the feasible set of repaired
    `P3(ŵ, û)` (eq. (14), `convex_feasibleP3`).
  - Suboptimality / safe inner approximation relative to `(OP:dc1)` (`feasibleP3_imp_feasibleDC1`).
  - Compactness of repaired `P3(ŵ, û)` and global maximizer existence (`exists_maximizer_P3`).
  - Unconditional existence, monotonicity, convergence, and finite termination of **Algorithm 2**
    (`exists_algorithm2Sequence`, `algorithm2_monotone`, `algorithm2_converges`,
    `algorithm2_terminates`).
  - **Remark 4** (`remark4_p3_feasibility_equiv`, `remark4_init_feasible`): Equivalence of
    `(OP:P3 feasibility)` (eq. (15)) with `P1` feasibility and validity of initializing Algorithm 2
    from `(OP:SDR1 ini)` (eq. (10)).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07004

open Filter Matrix Topology
open scoped ComplexOrder

/-! ### Problem (OP:dc1) and Equivalence with P1 (Section III-A2) -/

/-- QoS SINR threshold $\bar{\eta}_k \triangleq 2^{\eta_k / \bar{B}} - 1$ (Section III-A2). -/
def etaBar (Bbar η_k : ℝ) : ℝ :=
  (2 : ℝ) ^ (η_k / Bbar) - 1

lemma etaBar_def (Bbar η_k : ℝ) : etaBar Bbar η_k = (2 : ℝ) ^ (η_k / Bbar) - 1 := by rfl

lemma etaBar_pos {Bbar η_k : ℝ} (hB : 0 < Bbar) (hη : 0 < η_k) : 0 < etaBar Bbar η_k := by
  rw [etaBar_def]
  exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hη hB))

/-- Objective function of `(OP:dc1)` and `P3`: $\bar{B} \sum_{k=1}^K \log_2(1 + u_k)$. -/
def objDC {K : ℕ} (Bbar : ℝ) (u : Fin K → ℝ) : ℝ :=
  Bbar * ∑ k : Fin K, Real.logb 2 (1 + u k)

lemma objDC_def {K : ℕ} (Bbar : ℝ) (u : Fin K → ℝ) :
    objDC Bbar u = Bbar * ∑ k : Fin K, Real.logb 2 (1 + u k) := by rfl

/-- Feasibility for Problem `(OP:dc1)` (eqs. (11a)–(11c)). -/
def IsFeasibleDC1 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (u : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, u k ≤ sinr hA w σ_sq k) ∧
  (∀ k : Fin K, etaBar Bbar (η k) ≤ u k) ∧
  (totalTransmitPower w ≤ P_tot)

lemma isFeasibleDC1_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA w : Fin K → Fin M → ℂ) (u : Fin K → ℝ) :
    IsFeasibleDC1 Bbar σ_sq P_tot η hA w u ↔
      (∀ k : Fin K, u k ≤ sinr hA w σ_sq k) ∧
      (∀ k : Fin K, etaBar Bbar (η k) ≤ u k) ∧
      (totalTransmitPower w ≤ P_tot) := by rfl

/-- Exact equivalence of the QoS rate constraint $R_k \ge \eta_k$ with $\mathrm{SINR}_k \ge
\bar{\eta}_k$ when $\bar{B} > 0$ and $\sigma^2 > 0$. -/
lemma effectiveRate_ge_iff_sinr_ge_etaBar {M K : ℕ} {Bbar σ_sq : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) (η_k : ℝ) (hA w : Fin K → Fin M → ℂ) (k : Fin K) :
    η_k ≤ effectiveRate Bbar hA w σ_sq k ↔ etaBar Bbar η_k ≤ sinr hA w σ_sq k := by
  rw [effectiveRate_def, etaBar_def]
  have hpos : 0 < 1 + sinr hA w σ_sq k := by linarith [sinr_nonneg hA w hσ k]
  constructor
  · intro h
    have hdiv : η_k / Bbar ≤ Real.logb 2 (1 + sinr hA w σ_sq k) := (div_le_iff₀' hB).mpr h
    have hrpow : (2 : ℝ) ^ (η_k / Bbar) ≤ (2 : ℝ) ^ (Real.logb 2 (1 + sinr hA w σ_sq k)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos] at hrpow
    linarith
  · intro h
    have h1 : (2 : ℝ) ^ (η_k / Bbar) ≤ 1 + sinr hA w σ_sq k := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) h1
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    exact (div_le_iff₀' hB).mp hlog

/-- **Equivalence between `(OP:dc1)` and `P1` (Section III-A2)**: Both problems have identical
optimal values (`sSup`), with equality in (eq:OP dc1 c1) at the optimum. -/
theorem optVal_DC1_eq_optValP1 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) (η : Fin K → ℝ) (hA : Fin K → Fin M → ℂ)
    (hfeas : ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w) :
    sSup {r : ℝ | ∃ w u, IsFeasibleDC1 Bbar σ_sq P_tot η hA w u ∧ r = objDC Bbar u} =
      optValP1 Bbar σ_sq P_tot η hA := by
  rw [optValP1_def]
  let S_dc := {r : ℝ | ∃ w u, IsFeasibleDC1 Bbar σ_sq P_tot η hA w u ∧ r = objDC Bbar u}
  let S_p1 :=
    {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧ r = effectiveSumRate Bbar hA w σ_sq}
  have hfwd : ∀ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w →
      IsFeasibleDC1 Bbar σ_sq P_tot η hA w (fun k => sinr hA w σ_sq k) ∧
      objDC Bbar (fun k => sinr hA w σ_sq k) = effectiveSumRate Bbar hA w σ_sq := by
    intro w hw
    have hw' := (isFeasibleP1_iff Bbar σ_sq P_tot η hA w).mp hw
    refine ⟨?_, ?_⟩
    · rw [isFeasibleDC1_iff]
      exact ⟨fun _ => le_rfl,
        fun k => (effectiveRate_ge_iff_sinr_ge_etaBar hB hσ (η k) hA w k).mp (hw'.1 k), hw'.2⟩
    · rw [objDC_def, effectiveSumRate_eq_mul_sum]
  have hbwd : ∀ w u, IsFeasibleDC1 Bbar σ_sq P_tot η hA w u →
      IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧
      objDC Bbar u ≤ effectiveSumRate Bbar hA w σ_sq := by
    intro w u hwu
    have hwu' := (isFeasibleDC1_iff Bbar σ_sq P_tot η hA w u).mp hwu
    refine ⟨(isFeasibleP1_iff Bbar σ_sq P_tot η hA w).mpr ⟨fun k => ?_, hwu'.2.2⟩, ?_⟩
    · exact (effectiveRate_ge_iff_sinr_ge_etaBar hB hσ (η k) hA w k).mpr
        ((hwu'.2.1 k).trans (hwu'.1 k))
    · rw [objDC_def, effectiveSumRate_eq_mul_sum]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hB)
      apply Finset.sum_le_sum; intro k _
      by_cases hu : -1 < u k
      · exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith [hwu'.1 k])
      · have hle0 : 1 + u k ≤ 0 := by linarith
        have hlog_le : Real.logb 2 (1 + u k) ≤ 0 := by
          by_cases hz : 1 + u k = 0
          · simp [hz]
          · have hlt : 1 + u k < 0 := lt_of_le_of_ne hle0 hz
            rw [Real.logb, ← Real.log_neg_eq_log]
            -- Note: if 1 + u k < -1 then log(-(1+uk)) > 0; avoid that via etaBar > -1!
            exfalso
            have hpow : 0 < (2 : ℝ) ^ (η k / Bbar) := Real.rpow_pos_of_pos (by norm_num) _
            have hge := hwu'.2.1 k
            rw [etaBar_def] at hge
            linarith
        exact hlog_le.trans (logb_two_one_add_sinr_nonneg hA w hσ k)
  have hSp1_ne : S_p1.Nonempty := by
    rcases hfeas with ⟨w, hw⟩; exact ⟨_, w, hw, rfl⟩
  have hSdc_ne : S_dc.Nonempty := by
    rcases hfeas with ⟨w, hw⟩
    exact ⟨_, w, fun k => sinr hA w σ_sq k, (hfwd w hw).1, rfl⟩
  have hSp1_bdd : BddAbove S_p1 := by
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot hA, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact effectiveSumRate_le_upperBound (le_of_lt hB) hσ hw
  have hSdc_bdd : BddAbove S_dc := by
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot hA, ?_⟩
    rintro r ⟨w, u, hwu, rfl⟩
    exact (hbwd w u hwu).2.trans (effectiveSumRate_le_upperBound (le_of_lt hB) hσ (hbwd w u hwu).1)
  apply le_antisymm
  · refine csSup_le hSdc_ne ?_
    rintro r ⟨w, u, hwu, rfl⟩
    exact (hbwd w u hwu).2.trans (le_csSup hSp1_bdd ⟨w, (hbwd w u hwu).1, rfl⟩)
  · refine csSup_le hSp1_ne ?_
    rintro r ⟨w, hw, rfl⟩
    rw [← (hfwd w hw).2]
    exact le_csSup hSdc_bdd ⟨w, fun k => sinr hA w σ_sq k, (hfwd w hw).1, rfl⟩

/-- **Algebraic Equivalence (eq:OP2 c1 equiv)**: For $\sigma^2 > 0$ and $u_k > 0$,
$\mathrm{SINR}_k \ge u_k \iff \sum_{i \neq k} |\mathbf{h}_k \mathbf{w}_i|^2 + \sigma^2 \le
\frac{|\mathbf{h}_k \mathbf{w}_k|^2}{u_k}$. -/
theorem sinr_ge_iff_interferencePlusNoise_le_div {M K : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (hA w : Fin K → Fin M → ℂ) {u_k : ℝ} (hu : 0 < u_k) (k : Fin K) :
    u_k ≤ sinr hA w σ_sq k ↔
      interferencePlusNoise hA w σ_sq k ≤ signalPower hA w k / u_k := by
  rw [sinr_def]
  have hden : 0 < interferencePlusNoise hA w σ_sq k := interferencePlusNoise_pos hA w hσ k
  rw [le_div_iff₀ hden, le_div_iff₀ hu, mul_comm]

/-- Specialization of `convexOn_quadOverLinComplex` to $\frac{|\mathbf{h}\mathbf{w}|^2}{u}$
(Section III-A2, p. 5). -/
theorem convexOn_signalPower_div {M : ℕ} (h : Fin M → ℂ) :
    ConvexOn ℝ {p : (Fin M → ℂ) × ℝ | 0 < p.2} (fun p => ‖channelProj h p.1‖ ^ 2 / p.2) := by
  have heq : (fun p : (Fin M → ℂ) × ℝ => ‖channelProj h p.1‖ ^ 2 / p.2) =
      fun p => quadOverLinComplex (channelMat h) p.1 p.2 := by
    ext ⟨w, u⟩
    rw [quadOverLinComplex_def]
    have hform : dotProduct (star w) ((channelMat h).mulVec w) =
        ((‖channelProj h w‖ ^ 2 : ℝ) : ℂ) := by
      have hcalc : dotProduct (star w) ((channelMat h).mulVec w) =
          star (channelProj h w) * channelProj h w := by
        rw [channelProj_def]
        simp only [dotProduct, mulVec, channelMat_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hcalc, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hform, Complex.ofReal_re]
  rw [heq]
  exact convexOn_quadOverLinComplex (channelMat_posSemidef h)

/-! ### Case-1 Errata Disproofs for Literal (eq:OP2 c1 app) (lines 418–420 & 434) -/

/-- The literal printed LHS of (eq:OP2 c1 app) (line 418):
$\sum_{i \neq k} \mathbf{w}_{k,\mathcal{A}}^H \mathbf{H}_k \mathbf{w}_{i,\mathcal{A}} + \sigma^2$,
which mistakenly writes $\mathbf{w}_{k,\mathcal{A}}^H$ in place of
$\mathbf{w}_{i,\mathcal{A}}^H$. -/
def paperDCLHS {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) : ℂ :=
  (∑ i ∈ Finset.univ.erase k,
    dotProduct (star (w k)) ((channelMat (hA k)).mulVec (w i))) + (σ_sq : ℂ)

/-- The literal printed RHS of (eq:OP2 c1 app) (lines 418–419):
$\frac{\mathbf{w}^H (\mathbf{H} + \mathbf{H}^T) \hat{\mathbf{w}}}{\hat{u}} -
 u \frac{\hat{\mathbf{w}}^H \mathbf{H} \hat{\mathbf{w}}}{\hat{u}^2} +
 \frac{\hat{\mathbf{w}}^H (\mathbf{H} - \mathbf{H}^T) \hat{\mathbf{w}}}{\hat{u}}$. -/
def paperDCRHS {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (w wHat : Fin M → ℂ) (u uHat : ℝ) : ℂ :=
  dotProduct (star w) ((H + Hᵀ).mulVec wHat) / (uHat : ℂ)
  - (u : ℂ) * dotProduct (star wHat) (H.mulVec wHat) / ((uHat : ℂ) ^ 2)
  + dotProduct (star wHat) ((H - Hᵀ).mulVec wHat) / (uHat : ℂ)

/-- **Erratum 1 (Index typo on LHS of eq. (13) / `eq:OP2 c1 app`, line 418)**: On a feasible
`P1` system with $M = 2 \ge K = 2$, positive $\bar{B}, \sigma^2, P_{\mathrm{tot}}, \eta_k$,
the literal printed LHS $\sum_{i \neq k} \mathbf{w}_k^H \mathbf{H}_k \mathbf{w}_i + \sigma^2$
has nonzero imaginary part and is not equal to the true interference-plus-noise power
$\sum_{i \neq k} |\mathbf{h}_k \mathbf{w}_i|^2 + \sigma^2$. -/
theorem erratum_paperDCLHS_nonreal_and_ne :
    ∃ (Bbar σ_sq P_tot : ℝ) (η : Fin 2 → ℝ) (hA w : Fin 2 → Fin 2 → ℂ),
      0 < Bbar ∧ 0 < σ_sq ∧ 0 < P_tot ∧ (∀ k, 0 < η k) ∧
      IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧
      (paperDCLHS hA w σ_sq 0).im ≠ 0 ∧
      paperDCLHS hA w σ_sq 0 ≠ (interferencePlusNoise hA w σ_sq 0 : ℂ) := by
  let hA : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  let w : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![Complex.I, 2]]
  let η : Fin 2 → ℝ := fun _ => 1
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hp00 : channelProj (hA 0) (w 0) = 2 := by
    rw [channelProj_def, Fin.sum_univ_two]; simp [hA, w]
  have hp01 : channelProj (hA 0) (w 1) = Complex.I := by
    rw [channelProj_def, Fin.sum_univ_two]; simp [hA, w]
  have hp10 : channelProj (hA 1) (w 0) = 0 := by
    rw [channelProj_def, Fin.sum_univ_two]; simp [hA, w]
  have hp11 : channelProj (hA 1) (w 1) = 2 := by
    rw [channelProj_def, Fin.sum_univ_two]; simp [hA, w]
  have hfeas : IsFeasibleP1 1 1 10 η hA w := by
    rw [isFeasibleP1_iff]
    refine ⟨fun k => ?_, ?_⟩
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hk with rfl | rfl
      · rw [effectiveRate_def, sinr_def, signalPower_def, interferencePlusNoise_def, her0]
        simp only [Finset.sum_singleton, hp00, hp01, one_mul, η]
        have hval : (1 : ℝ) + ‖(2 : ℂ)‖ ^ 2 / (‖Complex.I‖ ^ 2 + 1) = 3 := by norm_num
        rw [hval]
        have hlog : Real.logb 2 2 ≤ Real.logb 2 3 :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        rwa [Real.logb_self_eq_one (by norm_num)] at hlog
      · rw [effectiveRate_def, sinr_def, signalPower_def, interferencePlusNoise_def, her1]
        simp only [Finset.sum_singleton, hp10, hp11, one_mul, η]
        have hval : (1 : ℝ) + ‖(2 : ℂ)‖ ^ 2 / (‖(0 : ℂ)‖ ^ 2 + 1) = 5 := by norm_num
        rw [hval]
        have hlog : Real.logb 2 2 ≤ Real.logb 2 5 :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        rwa [Real.logb_self_eq_one (by norm_num)] at hlog
    · rw [totalTransmitPower_def, Fin.sum_univ_two, vecNormSq_def, vecNormSq_def,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [w]
      norm_num
  have him : (paperDCLHS hA w 1 0).im ≠ 0 := by
    simp [paperDCLHS, her0, dotProduct, mulVec, channelMat_apply, Fin.sum_univ_two, hA, w]
  refine ⟨1, 1, 10, η, hA, w, by norm_num, by norm_num, by norm_num, fun _ => by norm_num [η],
    hfeas, him, ?_⟩
  intro heq
  have him0 : (paperDCLHS hA w 1 0).im = 0 := by rw [heq]; simp
  exact him him0

/-- **Erratum 2a (Non-real RHS in eq. (13) / `eq:OP2 c1 app`, lines 418–419)**: On a feasible
`(OP:dc1)` point $(\hat{\mathbf{w}}, \hat{\mathbf{u}})$ with $M = 1 \ge K = 1$, positive
$\bar{B}, \sigma^2, P_{\mathrm{tot}}, \eta_k$, and $u > 0$, the literal printed RHS can have
nonzero imaginary part even for a real symmetric channel matrix $\mathbf{H} = [1]$. -/
theorem erratum_paperDCRHS_nonreal :
    ∃ (Bbar σ_sq P_tot : ℝ) (η : Fin 1 → ℝ) (hA wHat : Fin 1 → Fin 1 → ℂ)
      (uHat : Fin 1 → ℝ) (w : Fin 1 → ℂ) (u : ℝ),
      0 < Bbar ∧ 0 < σ_sq ∧ 0 < P_tot ∧ (∀ k, 0 < η k) ∧ 0 < u ∧
      IsFeasibleDC1 Bbar σ_sq P_tot η hA wHat uHat ∧
      (paperDCRHS (channelMat (hA 0)) w (wHat 0) u (uHat 0)).im ≠ 0 := by
  let hA : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
  let wHat : Fin 1 → Fin 1 → ℂ := fun _ _ => 2
  let uHat : Fin 1 → ℝ := fun _ => 1
  let η : Fin 1 → ℝ := fun _ => 1
  let w : Fin 1 → ℂ := fun _ => Complex.I
  have hdc : IsFeasibleDC1 1 1 4 η hA wHat uHat := by
    rw [isFeasibleDC1_iff]
    refine ⟨fun k => ?_, fun k => ?_, ?_⟩
    · fin_cases k
      rw [sinr_def, signalPower_def, interferencePlusNoise_def, channelProj_def]
      simp [hA, wHat, uHat]
    · rw [etaBar_def]; simp [η, uHat]; norm_num
    · rw [totalTransmitPower_def, Fin.sum_univ_one, vecNormSq_def]; simp [wHat]; norm_num
  refine ⟨1, 1, 4, η, hA, wHat, uHat, w, 1,
    by norm_num, by norm_num, by norm_num, fun _ => by norm_num [η], by norm_num, hdc, ?_⟩
  simp [paperDCRHS, dotProduct, mulVec, channelMat_apply, hA, wHat, uHat, w]

/-- **Erratum 2b (Failure of claimed lower bound on line 434)**: On a feasible `(OP:dc1)` point
$(\hat{\mathbf{w}}, \hat{\mathbf{u}})$ with $M = 2 \ge K = 1$, positive
$\bar{B}, \sigma^2, P_{\mathrm{tot}}, \eta_k$, channel $\mathbf{h} = [1, i]$, matched-filter
precoder $\hat{\mathbf{w}} = [1, -i]^T$ ($\hat{u} = 1$, $\mathrm{SINR} = 4 \ge 1$), and query
point $\mathbf{w} = [1, i]^T$, $u = 1/2$, the literal printed RHS of eq. (13) (`eq:OP2 c1 app`)
is purely real and equal to $2$, strictly exceeding the true value
$|\mathbf{h}\mathbf{w}|^2 / u = 0$. -/
theorem erratum_paperDCRHS_violates_lower_bound :
    ∃ (Bbar σ_sq P_tot : ℝ) (η : Fin 1 → ℝ) (hA wHat : Fin 1 → Fin 2 → ℂ)
      (uHat : Fin 1 → ℝ) (w : Fin 2 → ℂ) (u : ℝ),
      0 < Bbar ∧ 0 < σ_sq ∧ 0 < P_tot ∧ (∀ k, 0 < η k) ∧ 0 < u ∧
      IsFeasibleDC1 Bbar σ_sq P_tot η hA wHat uHat ∧
      (paperDCRHS (channelMat (hA 0)) w (wHat 0) u (uHat 0)).im = 0 ∧
      ‖channelProj (hA 0) w‖ ^ 2 / u <
        (paperDCRHS (channelMat (hA 0)) w (wHat 0) u (uHat 0)).re := by
  let h : Fin 2 → ℂ := ![1, Complex.I]
  let wHat0 : Fin 2 → ℂ := ![1, -Complex.I]
  let w : Fin 2 → ℂ := ![1, Complex.I]
  let hA : Fin 1 → Fin 2 → ℂ := fun _ => h
  let wHat : Fin 1 → Fin 2 → ℂ := fun _ => wHat0
  let uHat : Fin 1 → ℝ := fun _ => 1
  let η : Fin 1 → ℝ := fun _ => 1
  have hproj_hat : channelProj h wHat0 = 2 := by
    rw [channelProj_def, Fin.sum_univ_two]
    simp [h, wHat0]
    norm_num
  have hdc : IsFeasibleDC1 1 1 4 η hA wHat uHat := by
    rw [isFeasibleDC1_iff]
    refine ⟨fun k => ?_, fun k => ?_, ?_⟩
    · fin_cases k
      rw [sinr_def, signalPower_def, interferencePlusNoise_def]
      simp [hA, wHat, uHat, hproj_hat]
    · rw [etaBar_def]; simp [η, uHat]; norm_num
    · rw [totalTransmitPower_def, Fin.sum_univ_one, vecNormSq_def, Fin.sum_univ_two]
      simp [wHat, wHat0]
      norm_num
  have hrhs : paperDCRHS (channelMat h) w wHat0 (1 / 2) 1 = 2 := by
    apply Complex.ext
    · simp [paperDCRHS, dotProduct, mulVec, channelMat_apply, Fin.sum_univ_two, h, w, wHat0]
      norm_num
    · simp [paperDCRHS, dotProduct, mulVec, channelMat_apply, Fin.sum_univ_two, h, w, wHat0]
  have hproj_w : channelProj h w = 0 := by
    rw [channelProj_def, Fin.sum_univ_two]
    simp [h, w]
  refine ⟨1, 1, 4, η, hA, wHat, uHat, w, 1 / 2,
    by norm_num, by norm_num, by norm_num, fun _ => by norm_num [η], by norm_num, hdc, ?_, ?_⟩
  · change (paperDCRHS (channelMat h) w wHat0 (1 / 2) 1).im = 0
    rw [hrhs]; simp
  · change ‖channelProj h w‖ ^ 2 / (1 / 2 : ℝ) <
      (paperDCRHS (channelMat h) w wHat0 (1 / 2) 1).re
    rw [hproj_w, hrhs]; norm_num

/-! ### Sharp Repair of (eq:OP2 c1 app) and Repaired Problem P3(ŵ, û) -/

/-- **Sharp repair of the RHS of (eq:OP2 c1 app)**: The true real-Fréchet first-order Taylor
expansion of $(\mathbf{w}, u) \mapsto \frac{|\mathbf{h}\mathbf{w}|^2}{u}$ at
$(\hat{\mathbf{w}}, \hat{u})$:
$$\frac{2\,\mathrm{Re}(\mathbf{w}^H \mathbf{H} \hat{\mathbf{w}})}{\hat{u}} -
  u \frac{|\mathbf{h}\hat{\mathbf{w}}|^2}{\hat{u}^2}.$$ -/
def repairedDCRHS {M : ℕ} (h w wHat : Fin M → ℂ) (u uHat : ℝ) : ℝ :=
  2 * (dotProduct (star w) ((channelMat h).mulVec wHat)).re / uHat -
    u * ‖channelProj h wHat‖ ^ 2 / uHat ^ 2

lemma repairedDCRHS_def {M : ℕ} (h w wHat : Fin M → ℂ) (u uHat : ℝ) :
    repairedDCRHS h w wHat u uHat =
      2 * (dotProduct (star w) ((channelMat h).mulVec wHat)).re / uHat -
        u * ‖channelProj h wHat‖ ^ 2 / uHat ^ 2 := by rfl

lemma channelMat_quadForm_eq_norm_sq {M : ℕ} (h w : Fin M → ℂ) :
    dotProduct (star w) ((channelMat h).mulVec w) = ((‖channelProj h w‖ ^ 2 : ℝ) : ℂ) := by
  have hcalc : dotProduct (star w) ((channelMat h).mulVec w) =
      star (channelProj h w) * channelProj h w := by
    rw [channelProj_def]
    simp only [dotProduct, mulVec, channelMat_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcalc, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Agreement on real channels and precoders: when $\mathbf{h}, \mathbf{w}, \hat{\mathbf{w}}$ are
real-valued, the literal printed RHS of (eq:OP2 c1 app) coincides identically with
`repairedDCRHS`. -/
theorem paperDCRHS_eq_repaired_of_real {M : ℕ} (hR wR wHatR : Fin M → ℝ) {u uHat : ℝ} :
    let h : Fin M → ℂ := fun i => (hR i : ℂ)
    let w : Fin M → ℂ := fun i => (wR i : ℂ)
    let wHat : Fin M → ℂ := fun i => (wHatR i : ℂ)
    paperDCRHS (channelMat h) w wHat u uHat = (repairedDCRHS h w wHat u uHat : ℂ) := by
  intro h w wHat
  have hT : (channelMat h)ᵀ = channelMat h := by
    ext i j
    simp [Matrix.transpose_apply, channelMat_apply, h, mul_comm]
  let d : ℝ := (dotProduct (star w) ((channelMat h).mulVec wHat)).re
  have hreal_dot : dotProduct (star w) ((channelMat h).mulVec wHat) = (d : ℂ) := by
    have him : (dotProduct (star w) ((channelMat h).mulVec wHat)).im = 0 := by
      simp [dotProduct, mulVec, channelMat_apply, h, w, wHat, Complex.im_sum, Complex.mul_im]
    exact Complex.ext rfl (by simp [him])
  unfold paperDCRHS repairedDCRHS
  rw [hT, sub_self, Matrix.zero_mulVec, dotProduct_zero, zero_div, add_zero,
    channelMat_quadForm_eq_norm_sq h wHat]
  have h2 : dotProduct (star w) ((channelMat h + channelMat h).mulVec wHat) =
      2 * dotProduct (star w) ((channelMat h).mulVec wHat) := by
    rw [add_mulVec, dotProduct_add]; ring
  rw [h2, hreal_dot]
  change 2 * (d : ℂ) / (uHat : ℂ) -
      (u : ℂ) * ((‖channelProj h wHat‖ ^ 2 : ℝ) : ℂ) / (uHat : ℂ) ^ 2 =
    ((2 * d / uHat - u * ‖channelProj h wHat‖ ^ 2 / uHat ^ 2 : ℝ) : ℂ)
  push_cast
  ring

/-- Global lower-bound property of `repairedDCRHS` (repaired claim of line 434):
for all $\mathbf{w}, \hat{\mathbf{w}} \in \mathbb{C}^M$ and $u, \hat{u} > 0$,
`repairedDCRHS h w wHat u uHat ≤ ‖channelProj h w‖ ^ 2 / u`. -/
theorem repairedDCRHS_le_signalPower_div {M : ℕ} (h w wHat : Fin M → ℂ)
    {u uHat : ℝ} (hu : 0 < u) (huHat : 0 < uHat) :
    repairedDCRHS h w wHat u uHat ≤ ‖channelProj h w‖ ^ 2 / u := by
  have h1 := quadOverLinComplex_firstOrder_le (channelMat_posSemidef h) w wHat hu huHat
  rw [quadOverLinComplex_def, channelMat_quadForm_eq_norm_sq h w,
    channelMat_quadForm_eq_norm_sq h wHat, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact h1

/-- Tightness of `repairedDCRHS` at the expansion point $(\hat{\mathbf{w}}, \hat{u})$. -/
theorem repairedDCRHS_self {M : ℕ} (h wHat : Fin M → ℂ) {uHat : ℝ} (huHat : uHat ≠ 0) :
    repairedDCRHS h wHat wHat uHat uHat = ‖channelProj h wHat‖ ^ 2 / uHat := by
  unfold repairedDCRHS
  rw [channelMat_quadForm_eq_norm_sq h wHat, Complex.ofReal_re]
  field_simp [huHat]
  ring

/-- Feasibility for the repaired convex subproblem `P3(ŵ, û)` (eq:OP:2 app). -/
def IsFeasibleP3 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA wHat : Fin K → Fin M → ℂ) (uHat : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (u : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, etaBar Bbar (η k) ≤ u k) ∧
  (totalTransmitPower w ≤ P_tot) ∧
  (∀ k : Fin K, interferencePlusNoise hA w σ_sq k ≤
    repairedDCRHS (hA k) (w k) (wHat k) (u k) (uHat k))

lemma isFeasibleP3_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA wHat : Fin K → Fin M → ℂ) (uHat : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (u : Fin K → ℝ) :
    IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u ↔
      (∀ k : Fin K, etaBar Bbar (η k) ≤ u k) ∧
      (totalTransmitPower w ≤ P_tot) ∧
      (∀ k : Fin K, interferencePlusNoise hA w σ_sq k ≤
        repairedDCRHS (hA k) (w k) (wHat k) (u k) (uHat k)) := by rfl

/-- **Concavity of the objective of `P3` (Section III-A2, line 434)**: For $\bar{B} \ge 0$, the
objective $\bar{B} \sum_{k=1}^K \log_2(1 + u_k)$ is concave on $\{u \mid \forall k, -1 < u_k\}$. -/
theorem concaveOn_objDC {K : ℕ} {Bbar : ℝ} (hB : 0 ≤ Bbar) :
    ConcaveOn ℝ {u : Fin K → ℝ | ∀ k, -1 < u k} (objDC Bbar) := by
  refine ⟨?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab k
    change -1 < a * u₁ k + b * u₂ k
    have h1 : -1 < u₁ k := hu₁ k
    have h2 : -1 < u₂ k := hu₂ k
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    rw [objDC_def, objDC_def, objDC_def]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [smul_eq_mul]
    have hsum : a * ∑ k : Fin K, Real.logb 2 (1 + u₁ k) +
        b * ∑ k : Fin K, Real.logb 2 (1 + u₂ k) ≤
        ∑ k : Fin K, Real.logb 2 (1 + (a • u₁ + b • u₂) k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro k _
      have h1 : 0 < 1 + u₁ k := by linarith [hu₁ k]
      have h2 : 0 < 1 + u₂ k := by linarith [hu₂ k]
      have hlog := strictConcaveOn_log_Ioi.concaveOn.2 h1 h2 ha hb hab
      simp only [smul_eq_mul] at hlog
      have harg : a * (1 + u₁ k) + b * (1 + u₂ k) = 1 + (a * u₁ k + b * u₂ k) := by
        calc a * (1 + u₁ k) + b * (1 + u₂ k)
            = (a + b) + (a * u₁ k + b * u₂ k) := by ring
          _ = 1 + (a * u₁ k + b * u₂ k) := by rw [hab]
      rw [harg] at hlog
      change a * (Real.log (1 + u₁ k) / Real.log 2) + b * (Real.log (1 + u₂ k) / Real.log 2) ≤
        Real.log (1 + (a * u₁ k + b * u₂ k)) / Real.log 2
      have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
      linarith [show a * (Real.log (1 + u₁ k) / Real.log 2) +
          b * (Real.log (1 + u₂ k) / Real.log 2) =
          (a * Real.log (1 + u₁ k) + b * Real.log (1 + u₂ k)) / Real.log 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum hB
    linarith

private lemma norm_sq_convex_comb_le (z₁ z₂ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
  have h1 : ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ := by
    calc ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖
        ≤ ‖(a : ℂ) * z₁‖ + ‖(b : ℂ) * z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
          simp [Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
    have hdiff : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
        a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by
      calc a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2
          = (a + b) * (a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2) - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖z₁‖ - ‖z₂‖))]
  have hnn : 0 ≤ ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ := norm_nonneg _
  nlinarith

/-- **Convexity of the feasible set of repaired `P3(ŵ, û)` (Section III-A2, line 434)**:
For any fixed $(\hat{\mathbf{w}}, \hat{\mathbf{u}})$, the feasible set of `P3(ŵ, û)` is
convex in $(\mathbf{w}, \mathbf{u})$. -/
theorem convex_feasibleP3 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA wHat : Fin K → Fin M → ℂ) (uHat : Fin K → ℝ) :
    Convex ℝ {p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) |
      IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat p.1 p.2} := by
  rintro ⟨w₁, u₁⟩ hp ⟨w₂, u₂⟩ hq a b ha hb hab
  change IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w₁ u₁ at hp
  change IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w₂ u₂ at hq
  change IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat (a • w₁ + b • w₂) (a • u₁ + b • u₂)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h1 := hp.1 k
    have h2 := hq.1 k
    change etaBar Bbar (η k) ≤ a * u₁ k + b * u₂ k
    calc etaBar Bbar (η k) = (a + b) * etaBar Bbar (η k) := by rw [hab, one_mul]
      _ ≤ a * u₁ k + b * u₂ k := by nlinarith
  · rw [totalTransmitPower_def]
    have hle : ∑ k : Fin K, vecNormSq ((a • w₁ + b • w₂) k) ≤
        a * totalTransmitPower w₁ + b * totalTransmitPower w₂ := by
      rw [totalTransmitPower_def, totalTransmitPower_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro k _
      rw [vecNormSq_def, vecNormSq_def, vecNormSq_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro m _
      have hcoord : (a • w₁ + b • w₂) k m = (a : ℂ) * w₁ k m + (b : ℂ) * w₂ k m := by
        simp [Complex.real_smul]
      rw [hcoord]
      exact norm_sq_convex_comb_le (w₁ k m) (w₂ k m) ha hb hab
    have h1 := hp.2.1
    have h2 := hq.2.1
    calc ∑ k : Fin K, vecNormSq ((a • w₁ + b • w₂) k)
        ≤ a * totalTransmitPower w₁ + b * totalTransmitPower w₂ := hle
      _ ≤ (a + b) * P_tot := by nlinarith
      _ = P_tot := by rw [hab, one_mul]
  · intro k
    have hLHS : interferencePlusNoise hA (a • w₁ + b • w₂) σ_sq k ≤
        a * interferencePlusNoise hA w₁ σ_sq k + b * interferencePlusNoise hA w₂ σ_sq k := by
      rw [interferencePlusNoise_def, interferencePlusNoise_def, interferencePlusNoise_def]
      have hsum : ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) ((a • w₁ + b • w₂) i)‖ ^ 2 ≤
          a * (∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₁ i)‖ ^ 2) +
          b * (∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₂ i)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro i _
        have hlin : channelProj (hA k) ((a • w₁ + b • w₂) i) =
            (a : ℂ) * channelProj (hA k) (w₁ i) + (b : ℂ) * channelProj (hA k) (w₂ i) := by
          rw [channelProj_def, channelProj_def, channelProj_def,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
          ring
        rw [hlin]
        exact norm_sq_convex_comb_le _ _ ha hb hab
      calc (∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) ((a • w₁ + b • w₂) i)‖ ^ 2) + σ_sq
          ≤ (a * ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₁ i)‖ ^ 2 +
              b * ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₂ i)‖ ^ 2) + (a + b) * σ_sq := by
              rw [hab, one_mul]; linarith
        _ = a * ((∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₁ i)‖ ^ 2) + σ_sq) +
              b * ((∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w₂ i)‖ ^ 2) + σ_sq) := by ring
    have hRHS : repairedDCRHS (hA k) ((a • w₁ + b • w₂) k) (wHat k) ((a • u₁ + b • u₂) k)
          (uHat k) =
        a * repairedDCRHS (hA k) (w₁ k) (wHat k) (u₁ k) (uHat k) +
        b * repairedDCRHS (hA k) (w₂ k) (wHat k) (u₂ k) (uHat k) := by
      unfold repairedDCRHS
      have hdot : (dotProduct (star ((a • w₁ + b • w₂) k))
            ((channelMat (hA k)).mulVec (wHat k))).re =
          a * (dotProduct (star (w₁ k)) ((channelMat (hA k)).mulVec (wHat k))).re +
          b * (dotProduct (star (w₂ k)) ((channelMat (hA k)).mulVec (wHat k))).re := by
        have hst : star ((a • w₁ + b • w₂) k) =
            (a : ℂ) • star (w₁ k) + (b : ℂ) • star (w₂ k) := by
          ext m; simp [Complex.real_smul]
        rw [hst, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hdot]
      change 2 * (a * _ + b * _) / uHat k - (a * u₁ k + b * u₂ k) * _ / uHat k ^ 2 = _
      ring
    rw [hRHS]
    nlinarith [hp.2.2 k, hq.2.2 k]

/-- **Suboptimality / Safe Inner Approximation of Repaired `P3` (Section III-A2, line 434)**:
When $\bar{B} > 0$, $\sigma^2 > 0$, $\eta_k > 0$, and $\hat{u}_k > 0$, every feasible point of
repaired `P3(ŵ, û)` is feasible for `(OP:dc1)`. -/
theorem feasibleP3_imp_feasibleDC1 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA wHat : Fin K → Fin M → ℂ} {uHat : Fin K → ℝ} (huHat : ∀ k, 0 < uHat k)
    {w : Fin K → Fin M → ℂ} {u : Fin K → ℝ}
    (h : IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u) :
    IsFeasibleDC1 Bbar σ_sq P_tot η hA w u := by
  have h' := (isFeasibleP3_iff Bbar σ_sq P_tot η hA wHat uHat w u).mp h
  rw [isFeasibleDC1_iff]
  refine ⟨fun k => ?_, h'.1, h'.2.1⟩
  have huk : 0 < u k := lt_of_lt_of_le (etaBar_pos hB (hη k)) (h'.1 k)
  rw [sinr_ge_iff_interferencePlusNoise_le_div hσ hA w huk k, signalPower_def]
  exact (h'.2.2 k).trans (repairedDCRHS_le_signalPower_div (hA k) (w k) (wHat k) huk (huHat k))

/-- Any feasible point $(\hat{\mathbf{w}}, \hat{\mathbf{u}})$ of `(OP:dc1)` (with
$\hat{u}_k > 0$) is itself feasible for repaired `P3(ŵ, û)`. -/
theorem feasibleDC1_self_feasibleP3 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA wHat : Fin K → Fin M → ℂ} {uHat : Fin K → ℝ}
    (h : IsFeasibleDC1 Bbar σ_sq P_tot η hA wHat uHat) :
    IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat wHat uHat := by
  have h' := (isFeasibleDC1_iff Bbar σ_sq P_tot η hA wHat uHat).mp h
  rw [isFeasibleP3_iff]
  refine ⟨h'.2.1, h'.2.2, fun k => ?_⟩
  have huk : 0 < uHat k := lt_of_lt_of_le (etaBar_pos hB (hη k)) (h'.2.1 k)
  rw [repairedDCRHS_self (hA k) (wHat k) (ne_of_gt huk), ← signalPower_def]
  exact (sinr_ge_iff_interferencePlusNoise_le_div hσ hA wHat huk k).mp (h'.1 k)

/-! ### Compactness of Repaired `P3` and Algorithm 2 Monotonicity & Convergence -/

/-- Compactness of the feasible set of repaired `P3(ŵ, û)` when $\bar{B} > 0$, $\sigma^2 > 0$,
$\eta_k > 0$, and $\hat{u}_k > 0$. -/
theorem isCompact_feasibleP3 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    (hA wHat : Fin K → Fin M → ℂ) {uHat : Fin K → ℝ} (huHat : ∀ k, 0 < uHat k) :
    IsCompact {p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) |
      IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat p.1 p.2} := by
  let S := {p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) |
    IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat p.1 p.2}
  have hcont_ipn : ∀ k : Fin K,
      Continuous (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
        interferencePlusNoise hA p.1 σ_sq k) := by
    intro k
    have : (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => interferencePlusNoise hA p.1 σ_sq k) =
        fun p => (∑ i ∈ Finset.univ.erase k, ‖∑ m : Fin M, hA k m * p.1 i m‖ ^ 2) + σ_sq := by
      ext p; simp [interferencePlusNoise_def, channelProj_def]
    rw [this]; fun_prop
  have hcont_rhs : ∀ k : Fin K,
      Continuous (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
        repairedDCRHS (hA k) (p.1 k) (wHat k) (p.2 k) (uHat k)) := by
    intro k
    have : (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
        repairedDCRHS (hA k) (p.1 k) (wHat k) (p.2 k) (uHat k)) =
        fun p => 2 * (∑ m : Fin M, star (p.1 k m) * ((channelMat (hA k)).mulVec (wHat k) m)).re /
          uHat k - p.2 k * ‖channelProj (hA k) (wHat k)‖ ^ 2 / uHat k ^ 2 := by
      ext p; simp [repairedDCRHS_def, dotProduct]
    rw [this]; fun_prop
  have hcont_pwr : Continuous (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
      totalTransmitPower p.1) := by
    have : (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => totalTransmitPower p.1) =
        fun p => ∑ k : Fin K, ∑ m : Fin M, ‖p.1 k m‖ ^ 2 := by
      ext p; simp [totalTransmitPower_def, vecNormSq_def]
    rw [this]; fun_prop
  have hclosed : IsClosed S := by
    have hS_eq : S =
        (⋂ k : Fin K, {p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) | etaBar Bbar (η k) ≤ p.2 k}) ∩
        {p | totalTransmitPower p.1 ≤ P_tot} ∩
        (⋂ k : Fin K, {p | interferencePlusNoise hA p.1 σ_sq k ≤
          repairedDCRHS (hA k) (p.1 k) (wHat k) (p.2 k) (uHat k)}) := by
      ext ⟨w, u⟩
      simp only [S, IsFeasibleP3, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hS_eq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le hcont_pwr continuous_const
    · exact isClosed_iInter fun k => isClosed_le (hcont_ipn k) (hcont_rhs k)
  let rW : ℝ := Real.sqrt (max P_tot 0)
  let WBox : Set (Fin K → Fin M → ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) rW
  let UBox : Set (Fin K → ℝ) :=
    Set.univ.pi fun k => Set.Icc (etaBar Bbar (η k)) (P_tot * vecNormSq (hA k) / σ_sq)
  have hcomp_box : IsCompact (WBox ×ˢ UBox) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : S ⊆ WBox ×ˢ UBox := by
    rintro ⟨w, u⟩ hp
    change IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u at hp
    have hdc := feasibleP3_imp_feasibleDC1 hB hσ hη huHat hp
    have hdc' := (isFeasibleDC1_iff Bbar σ_sq P_tot η hA w u).mp hdc
    refine ⟨?_, ?_⟩
    · intro k _ m _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w k m‖ ^ 2 ≤ max P_tot 0 := by
        calc ‖w k m‖ ^ 2
            ≤ ∑ j : Fin M, ‖w k j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg ‖w k j‖) (Finset.mem_univ m)
          _ = vecNormSq (w k) := (vecNormSq_def (w k)).symm
          _ ≤ ∑ i : Fin K, vecNormSq (w i) :=
              Finset.single_le_sum (fun i _ => vecNormSq_nonneg (w i)) (Finset.mem_univ k)
          _ = totalTransmitPower w := (totalTransmitPower_def w).symm
          _ ≤ P_tot := hp.2.1
          _ ≤ max P_tot 0 := le_max_left _ _
      exact Real.le_sqrt_of_sq_le hsq
    · intro k _
      refine ⟨hp.1 k, ?_⟩
      have hw_le : vecNormSq (w k) ≤ P_tot := by
        calc vecNormSq (w k)
            ≤ ∑ j : Fin K, vecNormSq (w j) :=
              Finset.single_le_sum (fun j _ => vecNormSq_nonneg (w j)) (Finset.mem_univ k)
          _ = totalTransmitPower w := (totalTransmitPower_def w).symm
          _ ≤ P_tot := hp.2.1
      have hsig : signalPower hA w k ≤ P_tot * vecNormSq (hA k) := by
        rw [signalPower_def]
        calc ‖channelProj (hA k) (w k)‖ ^ 2
            ≤ vecNormSq (hA k) * vecNormSq (w k) := norm_channelProj_sq_le (hA k) (w k)
          _ ≤ vecNormSq (hA k) * P_tot := mul_le_mul_of_nonneg_left hw_le (vecNormSq_nonneg _)
          _ = P_tot * vecNormSq (hA k) := mul_comm _ _
      have hden : σ_sq ≤ interferencePlusNoise hA w σ_sq k := by
        rw [interferencePlusNoise_def]
        have : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w i)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      calc u k ≤ sinr hA w σ_sq k := hdc'.1 k
        _ = signalPower hA w k / interferencePlusNoise hA w σ_sq k := sinr_def hA w σ_sq k
        _ ≤ signalPower hA w k / σ_sq :=
            div_le_div_of_nonneg_left (signalPower_nonneg hA w k) hσ hden
        _ ≤ P_tot * vecNormSq (hA k) / σ_sq :=
            div_le_div_of_nonneg_right hsig (le_of_lt hσ)
  exact hcomp_box.of_isClosed_subset hclosed hsub

/-- Existence of a global maximizer of repaired `P3(ŵ, û)` whenever it is feasible. -/
theorem exists_maximizer_P3 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    (hA wHat : Fin K → Fin M → ℂ) {uHat : Fin K → ℝ} (huHat : ∀ k, 0 < uHat k)
    (hne : ∃ w u, IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u) :
    ∃ w u, IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u ∧
      ∀ w' u', IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w' u' →
        objDC Bbar u' ≤ objDC Bbar u := by
  let S := {p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) |
    IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat p.1 p.2}
  have hS_comp : IsCompact S := isCompact_feasibleP3 hB hσ hη hA wHat huHat
  have hS_ne : S.Nonempty := by rcases hne with ⟨w, u, h⟩; exact ⟨(w, u), h⟩
  have hcont : ContinuousOn (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => objDC Bbar p.2) S := by
    intro ⟨w, u⟩ hp
    change IsFeasibleP3 Bbar σ_sq P_tot η hA wHat uHat w u at hp
    have hcont_at : ContinuousAt (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => objDC Bbar p.2)
        (w, u) := by
      have heq : (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => objDC Bbar p.2) =
          fun p => Bbar * ∑ k : Fin K, Real.log (1 + p.2 k) / Real.log 2 := by
        ext p; simp [objDC_def, Real.logb]
      rw [heq]
      have hsum : ContinuousAt (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
          ∑ k : Fin K, Real.log (1 + p.2 k) / Real.log 2) (w, u) := by
        have hterm : ∀ k : Fin K, ContinuousAt
            (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => Real.log (1 + p.2 k) / Real.log 2)
            (w, u) := fun k => by
          have hne0 : 1 + u k ≠ 0 := by linarith [etaBar_pos hB (hη k), hp.1 k]
          have h1 : ContinuousAt (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) => 1 + p.2 k)
              (w, u) :=
            (continuous_const.add ((continuous_apply k).comp continuous_snd)).continuousAt
          have hlog : ContinuousAt (fun p : (Fin K → Fin M → ℂ) × (Fin K → ℝ) =>
              Real.log (1 + p.2 k)) (w, u) :=
            h1.log hne0
          exact hlog.div_const (Real.log 2)
        exact Finset.induction_on (Finset.univ : Finset (Fin K)) continuousAt_const
          fun k s hk ih => by
            convert (hterm k).add ih using 1
            ext p
            simp [Finset.sum_insert hk]
      exact continuousAt_const.mul hsum
    exact hcont_at.continuousWithinAt
  rcases hS_comp.exists_isMaxOn hS_ne hcont with ⟨⟨w, u⟩, hmem, hmax⟩
  exact ⟨w, u, hmem, fun w' u' h' => (isMaxOn_iff.mp hmax) (w', u') h'⟩

/-- An infinite sequence of iterates generated by Algorithm 2 (`algo:dc`) solving repaired
`P3(ŵ^(t), û^(t))` at each step $t$ and updating $(\hat{\mathbf{w}}^{(t+1)},
\hat{\mathbf{u}}^{(t+1)}) = (\mathbf{w}_\star^{(t)}, \mathbf{u}_\star^{(t)})$. -/
structure Algorithm2Sequence {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) where
  /-- Linearization precoding vectors $\hat{\mathbf{w}}^{(t)}$ at iteration $t$. -/
  wHat : ℕ → Fin K → Fin M → ℂ
  /-- Linearization SINR slack variables $\hat{\mathbf{u}}^{(t)}$ at iteration $t$. -/
  uHat : ℕ → Fin K → ℝ
  /-- Optimal precoding vectors $\mathbf{w}_\star^{(t)}$ of repaired `P3` at iteration $t$. -/
  w : ℕ → Fin K → Fin M → ℂ
  /-- Optimal SINR slack variables $\mathbf{u}_\star^{(t)}$ of repaired `P3` at iteration $t$. -/
  u : ℕ → Fin K → ℝ
  feasible : ∀ t, IsFeasibleP3 Bbar σ_sq P_tot η hA (wHat t) (uHat t) (w t) (u t)
  optimal : ∀ t w' u', IsFeasibleP3 Bbar σ_sq P_tot η hA (wHat t) (uHat t) w' u' →
    objDC Bbar u' ≤ objDC Bbar (u t)
  update_w : ∀ t, wHat (t + 1) = w t
  update_u : ∀ t, uHat (t + 1) = u t

/-- Objective value $\bar{B} \sum_{k=1}^K \log_2(1 + u_{\star k}^{(t)})$ at iteration $t$ of
Algorithm 2. -/
def Algorithm2Sequence.objVal {M K : ℕ} {Bbar σ_sq P_tot : ℝ} {η : Fin K → ℝ}
    {hA : Fin K → Fin M → ℂ} (seq : Algorithm2Sequence Bbar σ_sq P_tot η hA) (t : ℕ) : ℝ :=
  objDC Bbar (seq.u t)

/-- Existence of an infinite Algorithm 2 sequence starting from any feasible point
$(\hat{\mathbf{w}}^{(0)}, \hat{\mathbf{u}}^{(0)})$ of `(OP:dc1)`. -/
theorem exists_algorithm2Sequence {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    (hA w₀ : Fin K → Fin M → ℂ) (u₀ : Fin K → ℝ)
    (hinit : IsFeasibleDC1 Bbar σ_sq P_tot η hA w₀ u₀) :
    ∃ seq : Algorithm2Sequence Bbar σ_sq P_tot η hA, seq.wHat 0 = w₀ ∧ seq.uHat 0 = u₀ := by
  let State :=
    {s : (Fin K → Fin M → ℂ) × (Fin K → ℝ) × (Fin K → Fin M → ℂ) × (Fin K → ℝ) //
      (∀ k, 0 < s.2.1 k) ∧
      IsFeasibleP3 Bbar σ_sq P_tot η hA s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
      ∀ w' u', IsFeasibleP3 Bbar σ_sq P_tot η hA s.1 s.2.1 w' u' →
        objDC Bbar u' ≤ objDC Bbar s.2.2.2}
  have hu₀_pos : ∀ k, 0 < u₀ k := fun k =>
    lt_of_lt_of_le (etaBar_pos hB (hη k)) (((isFeasibleDC1_iff ..).mp hinit).2.1 k)
  have h0_feas : ∃ w u, IsFeasibleP3 Bbar σ_sq P_tot η hA w₀ u₀ w u :=
    ⟨w₀, u₀, feasibleDC1_self_feasibleP3 hB hσ hη hinit⟩
  have h0_ex := exists_maximizer_P3 hB hσ hη hA w₀ hu₀_pos h0_feas
  let s₀ : State :=
    ⟨(w₀, u₀, h0_ex.choose, h0_ex.choose_spec.choose),
      hu₀_pos, h0_ex.choose_spec.choose_spec⟩
  let step : State → State := fun s =>
    have hu_pos : ∀ k, 0 < s.1.2.2.2 k := fun k =>
      lt_of_lt_of_le (etaBar_pos hB (hη k)) (((isFeasibleP3_iff ..).mp s.2.2.1).1 k)
    have hdc : IsFeasibleDC1 Bbar σ_sq P_tot η hA s.1.2.2.1 s.1.2.2.2 :=
      feasibleP3_imp_feasibleDC1 hB hσ hη s.2.1 s.2.2.1
    have hnext_feas : ∃ w u, IsFeasibleP3 Bbar σ_sq P_tot η hA s.1.2.2.1 s.1.2.2.2 w u :=
      ⟨s.1.2.2.1, s.1.2.2.2, feasibleDC1_self_feasibleP3 hB hσ hη hdc⟩
    have hnext := exists_maximizer_P3 hB hσ hη hA s.1.2.2.1 hu_pos hnext_feas
    ⟨(s.1.2.2.1, s.1.2.2.2, hnext.choose, hnext.choose_spec.choose),
      hu_pos, hnext.choose_spec.choose_spec⟩
  let iter : ℕ → State := Nat.rec s₀ (fun _ s => step s)
  refine ⟨{
    wHat := fun t => (iter t).1.1
    uHat := fun t => (iter t).1.2.1
    w := fun t => (iter t).1.2.2.1
    u := fun t => (iter t).1.2.2.2
    feasible := fun t => (iter t).2.2.1
    optimal := fun t => (iter t).2.2.2
    update_w := fun _ => rfl
    update_u := fun _ => rfl
  }, rfl, rfl⟩

/-- **Monotonicity of Algorithm 2 (Section III-A2)**: The objective values generated by
Algorithm 2 (with repaired `P3`) form a non-decreasing sequence. -/
theorem algorithm2_monotone {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA : Fin K → Fin M → ℂ} (seq : Algorithm2Sequence Bbar σ_sq P_tot η hA)
    (hu₀ : ∀ k, 0 < seq.uHat 0 k) :
    Monotone seq.objVal := by
  have huHat_pos : ∀ t k, 0 < seq.uHat t k := by
    intro t
    induction t with
    | zero => exact hu₀
    | succ t _ =>
      intro k
      rw [seq.update_u t]
      exact lt_of_lt_of_le (etaBar_pos hB (hη k))
        (((isFeasibleP3_iff ..).mp (seq.feasible t)).1 k)
  refine monotone_nat_of_le_succ fun t => ?_
  have hdc := feasibleP3_imp_feasibleDC1 hB hσ hη (huHat_pos t) (seq.feasible t)
  have hself : IsFeasibleP3 Bbar σ_sq P_tot η hA (seq.wHat (t + 1)) (seq.uHat (t + 1))
      (seq.w t) (seq.u t) := by
    rw [seq.update_w t, seq.update_u t]
    exact feasibleDC1_self_feasibleP3 hB hσ hη hdc
  exact seq.optimal (t + 1) (seq.w t) (seq.u t) hself

/-- **Convergence of Algorithm 2**: The objective values of Algorithm 2 are non-decreasing and
bounded above, hence converge to a finite limit. -/
theorem algorithm2_converges {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA : Fin K → Fin M → ℂ} (seq : Algorithm2Sequence Bbar σ_sq P_tot η hA)
    (hu₀ : ∀ k, 0 < seq.uHat 0 k) :
    ∃ L : ℝ, Tendsto seq.objVal atTop (nhds L) := by
  have hmono := algorithm2_monotone hB hσ hη seq hu₀
  have huHat_pos : ∀ t k, 0 < seq.uHat t k := by
    intro t
    induction t with
    | zero => exact hu₀
    | succ t _ =>
      intro k
      rw [seq.update_u t]
      exact lt_of_lt_of_le (etaBar_pos hB (hη k))
        (((isFeasibleP3_iff ..).mp (seq.feasible t)).1 k)
  have hbdd : BddAbove (Set.range seq.objVal) := by
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot hA, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hdc := feasibleP3_imp_feasibleDC1 hB hσ hη (huHat_pos t) (seq.feasible t)
    have hdc' := (isFeasibleDC1_iff ..).mp hdc
    have hp1 : IsFeasibleP1 Bbar σ_sq P_tot η hA (seq.w t) :=
      (isFeasibleP1_iff ..).mpr ⟨fun k =>
        (effectiveRate_ge_iff_sinr_ge_etaBar hB hσ (η k) hA (seq.w t) k).mpr
          ((hdc'.2.1 k).trans (hdc'.1 k)), hdc'.2.2⟩
    have hle : seq.objVal t ≤ effectiveSumRate Bbar hA (seq.w t) σ_sq := by
      unfold Algorithm2Sequence.objVal
      rw [objDC_def, effectiveSumRate_eq_mul_sum]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hB)
      apply Finset.sum_le_sum; intro k _
      have huk : 0 < seq.u t k := lt_of_lt_of_le (etaBar_pos hB (hη k)) (hdc'.2.1 k)
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith [hdc'.1 k])
    exact hle.trans (effectiveSumRate_le_upperBound (le_of_lt hB) hσ hp1)
  exact ⟨⨆ t, seq.objVal t, tendsto_atTop_ciSup hmono hbdd⟩

/-- Finite termination of Algorithm 2 for any tolerance $\epsilon > 0$. -/
theorem algorithm2_terminates {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA : Fin K → Fin M → ℂ} (seq : Algorithm2Sequence Bbar σ_sq P_tot η hA)
    (hu₀ : ∀ k, 0 < seq.uHat 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, |seq.objVal (t + 1) - seq.objVal t| ≤ ε := by
  rcases algorithm2_converges hB hσ hη seq hu₀ with ⟨L, hL⟩
  have hdiff : Tendsto (fun t => seq.objVal (t + 1) - seq.objVal t) atTop (nhds 0) := by
    have hshift : Tendsto (fun t => seq.objVal (t + 1)) atTop (nhds L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    simpa using hshift.sub hL
  rcases (Metric.tendsto_atTop.mp hdiff) ε hε with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h := ht t le_rfl
  rw [Real.dist_eq, sub_zero] at h
  exact le_of_lt h

/-! ### Remark 4: Initialization of Algorithm 2 (eq:OP:P3 feasibility) -/

/-- **Remark 4 (Equivalence of (OP:P3 feasibility) with `P1` feasibility)**: For $\bar{B} > 0$,
$\sigma^2 > 0$, and $\eta_k > 0$, constraints (eq:p3 fea c1)–(eq:p3 fea c2) are equivalent to
`IsFeasibleP1`. -/
theorem remark4_p3_feasibility_equiv {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    (hA w : Fin K → Fin M → ℂ) :
    IsFeasibleP1 Bbar σ_sq P_tot η hA w ↔
      (∀ k : Fin K, interferencePlusNoise hA w σ_sq k ≤ signalPower hA w k / etaBar Bbar (η k)) ∧
      totalTransmitPower w ≤ P_tot := by
  rw [isFeasibleP1_iff]
  constructor
  · rintro ⟨hqos, hpwr⟩
    refine ⟨fun k => ?_, hpwr⟩
    have hsinr := (effectiveRate_ge_iff_sinr_ge_etaBar hB hσ (η k) hA w k).mp (hqos k)
    exact (sinr_ge_iff_interferencePlusNoise_le_div hσ hA w (etaBar_pos hB (hη k)) k).mp hsinr
  · rintro ⟨hfea, hpwr⟩
    refine ⟨fun k => ?_, hpwr⟩
    have hsinr := (sinr_ge_iff_interferencePlusNoise_le_div hσ hA w (etaBar_pos hB (hη k)) k).mpr
      (hfea k)
    exact (effectiveRate_ge_iff_sinr_ge_etaBar hB hσ (η k) hA w k).mpr hsinr

/-- **Remark 4 (Validity of Initialization from `(OP:SDR1 ini)`)**: Given a rank-1 factored
solution $\mathbf{W}_{\star k} = \mathbf{w}_{\star k} \mathbf{w}_{\star k}^H$ of
`(OP:SDR1 ini)`, assigning $\hat{\mathbf{w}}_k = \mathbf{w}_{\star k}$ and
$\hat{u}_k = \mathrm{SINR}_k(\mathbf{w}_\star)$ yields a feasible initial point for `(OP:dc1)`
and for repaired `P3(ŵ, û)`. -/
theorem remark4_init_feasible {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA wStar : Fin K → Fin M → ℂ}
    (hinit : IsFeasibleSDR1Init Bbar σ_sq P_tot η hA (fun k => precodingMat (wStar k))) :
    let uHat : Fin K → ℝ := fun k => sinr hA wStar σ_sq k
    IsFeasibleDC1 Bbar σ_sq P_tot η hA wStar uHat ∧
      IsFeasibleP3 Bbar σ_sq P_tot η hA wStar uHat wStar uHat := by
  intro uHat
  have hinit' := (isFeasibleSDR1Init_iff ..).mp hinit
  have hdc : IsFeasibleDC1 Bbar σ_sq P_tot η hA wStar uHat := by
    rw [isFeasibleDC1_iff]
    refine ⟨fun _ => le_rfl, fun k => ?_, ?_⟩
    · have hc := hinit'.2.1 k
      rw [sinr_ge_iff_interferencePlusNoise_le_div hσ hA wStar (etaBar_pos hB (hη k)) k]
      rw [interferencePlusNoise_def, signalPower_def, etaBar_def]
      simpa [sdrTrace_precodingMat] using hc
    · rw [totalTransmitPower_def]
      have htr : ∑ k : Fin K, vecNormSq (wStar k) =
          ∑ k : Fin K, (precodingMat (wStar k)).trace.re := by
        simp [trace_precodingMat]
      rw [htr]
      exact hinit'.2.2
  exact ⟨hdc, feasibleDC1_self_feasibleP3 hB hσ hη hdc⟩

end Papers.arxiv_2101_07004

end
