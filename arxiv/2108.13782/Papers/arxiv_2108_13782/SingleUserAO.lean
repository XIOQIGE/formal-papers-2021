module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13782.SingleUserSDR
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity

/-!
# Single-User BPSK Alternating Optimization (Section III.B, Lemma 2, Algorithm 1)

This module formalizes Section III.B (Eqs. (31)–(39), Lemma 2, and Algorithm 1) of Guangyang
Zhang, Chao Shen, Bo Ai, and Zhangdui Zhong, *Robust Symbol-Level Precoding and Passive
Beamforming for IRS-Aided Communications* (`arXiv:2108.13782v1`).

All Euclidean vector norms use Mathlib's canonical `EuclideanSpace` norm `‖WithLp.toLp 2 v‖`,
and all sequence convergence statements use Mathlib's `Filter.Tendsto`, `Monotone`, and `Antitone`.
All proofs use only standard Lean axioms.

## Main declarations

* `IsAONormalizedFeasible`, `isAONormalizedFeasible_of_simplified`,
  `isSingleUserBPSKSimplifiedFeasible_of_aoNormalized`, `isAONormalizedFeasible_mrtOptimal`,
  `mrtOptimalPower_le_of_isAONormalizedFeasible`:
  normalized alternating-optimization formulation (Problem (31)) and MRT optimality
  (Eqs. (32)–(33)).
* `complexSignalInner`, `dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner`,
  `unitPhase`, `norm_unitPhase`, `star_unitPhase_mul`, `unitPhase_eq_exp_arg`:
  real-to-complex phase-shift objective equivalence (Eqs. (35)–(36)) and unit-phase arithmetic.
* `phaseRotatedTheta`, `norm_phaseRotatedTheta`, `complexSignalInner_phaseRotatedTheta`,
  `lemma2_optimal_phase_real_and_eq_max`, `optimalPhaseShift`, `norm_optimalPhaseShift`,
  `complexSignalInner_optimalPhaseShift`, `re_complexSignalInner_le_sum_norm`,
  `dotProduct_bpskEffectiveChannel_le_optimalPhaseShift`:
  Lemma 2 (Eqs. (36)–(38)) and closed-form optimal phase-shift update (Eq. (39)).
* `erratum2_unconjugated_tildeTheta_counterexample`:
  concrete counterexample to the unconjugated realification in Section III.B and Algorithm 1
  step 6, contrasted with the consistent conjugated realification `tildeTheta`.
* `aoNextTheta`, `optimalPhaseShift_mrtBeamformer`, `aoNextTheta_unitModulus`,
  `ao_step_effectiveChannel_monotone`, `ao_step_power_antitone`, `aoIterTheta`,
  `aoIterChannelNorm`, `aoIterPower`, `aoIterChannelNorm_monotone`, `aoIterChannelNorm_le_bound`,
  `aoIterChannelNorm_tendsto`, `aoIterPower_antitone`, `aoIterPower_pos`, `aoIterPower_tendsto`,
  `singleUserAO_nondegenerate_witness`:
  Algorithm 1 iteration, monotonicity, boundedness, convergence, and a concrete non-degenerate
  witness on `Fin 2 × Fin 2`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2108_13782

/-! ### Private Helpers -/

private theorem norm_toLp_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ :=
  norm_pos_iff.mpr (fun h ↦ hv (congrArg WithLp.ofLp h))

private theorem dotProduct_le_norm_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProduct u v ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : @inner ℝ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  rw [← hinner]
  exact real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private theorem tildeTheta_conj_complexOfRealVec {N : Type*} (θ_tilde : N ⊕ N → ℝ) :
    tildeTheta (fun n ↦ star (complexOfRealVec θ_tilde n)) = θ_tilde := by
  ext (n | n) <;> simp

private theorem complexOfRealVec_smul {n : Type*} (c : ℝ) (v : n ⊕ n → ℝ) :
    complexOfRealVec (c • v) = fun i ↦ (c : ℂ) * complexOfRealVec v i := by
  funext i
  apply Complex.ext <;> simp

/-! ### 1. Normalized AO Formulation (Section III.B, Eqs. (31)–(34)) -/

/-- Feasibility predicate for the normalized single-user BPSK alternating-optimization problem
with $\bar{\mathbf{x}} = \tilde{\mathbf{x}} / P$ (Section III.B, Problem (31)). -/
def IsAONormalizedFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (P : ℝ) (x_bar : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  0 < P ∧
    ξ / P + 2 * δ * Real.sqrt (Fintype.card N) ≤
      dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_bar ∧
    (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) ∧
    ‖WithLp.toLp 2 x_bar‖ = 1

theorem isAONormalizedFeasible_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (P : ℝ) (x_bar : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsAONormalizedFeasible δ ξ H_bar P x_bar θ_tilde ↔
      0 < P ∧
        ξ / P + 2 * δ * Real.sqrt (Fintype.card N) ≤
          dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_bar ∧
        (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) ∧
        ‖WithLp.toLp 2 x_bar‖ = 1 :=
  Iff.rfl

/-- Forward conversion from Problem (23) to Problem (31): any nonzero feasible beamformer
$\tilde{\mathbf{x}}$ normalizes via $P = \|\tilde{\mathbf{x}}\|_2$ and
$\bar{\mathbf{x}} = \tilde{\mathbf{x}} / P$. -/
theorem isAONormalizedFeasible_of_simplified {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} {H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ}
    {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (hx : x_tilde ≠ 0)
    (hfeas : IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ x_tilde θ_tilde) :
    IsAONormalizedFeasible δ ξ H_bar ‖WithLp.toLp 2 x_tilde‖
      ((1 / ‖WithLp.toLp 2 x_tilde‖) • x_tilde) θ_tilde := by
  rcases (isSingleUserBPSKSimplifiedFeasible_def ..).mp hfeas with ⟨hineq, hθ⟩
  have hP : 0 < ‖WithLp.toLp 2 x_tilde‖ := norm_toLp_pos_of_ne_zero hx
  rw [bilinearForm_bpskD_eq_dotProduct] at hineq
  refine ⟨hP, ?_, hθ, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul]
    have hmul :
        (ξ / ‖WithLp.toLp 2 x_tilde‖ + 2 * δ * Real.sqrt (Fintype.card N)) *
          ‖WithLp.toLp 2 x_tilde‖ ≤
        (1 / ‖WithLp.toLp 2 x_tilde‖ *
          dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_tilde) *
          ‖WithLp.toLp 2 x_tilde‖ := by
      have hdiv₁ : ξ / ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 x_tilde‖ = ξ :=
        div_mul_cancel₀ ξ hP.ne'
      have hdiv₂ :
          1 / ‖WithLp.toLp 2 x_tilde‖ *
            dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_tilde *
            ‖WithLp.toLp 2 x_tilde‖ =
          dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_tilde := by
        field_simp [hP.ne']
      nlinarith
    exact le_of_mul_le_mul_right hmul hP
  · rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one hP.le), one_div, inv_mul_cancel₀ hP.ne']

/-- Backward conversion from Problem (31) to Problem (23): scaling a normalized feasible
beamformer by $P > 0$ via $\tilde{\mathbf{x}} = P \bar{\mathbf{x}}$ gives a feasible solution to
Problem (23) of Euclidean norm $P$. -/
theorem isSingleUserBPSKSimplifiedFeasible_of_aoNormalized {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] {δ ξ P : ℝ} {H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ}
    {x_bar : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (hfeas : IsAONormalizedFeasible δ ξ H_bar P x_bar θ_tilde) :
    IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ (P • x_bar) θ_tilde ∧
      ‖WithLp.toLp 2 (P • x_bar)‖ = P := by
  rcases (isAONormalizedFeasible_def ..).mp hfeas with ⟨hP, hineq, hθ, hxbar⟩
  have hnorm : ‖WithLp.toLp 2 (P • x_bar)‖ = P := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hP, hxbar, mul_one]
  refine ⟨(isSingleUserBPSKSimplifiedFeasible_def ..).mpr ⟨?_, hθ⟩, hnorm⟩
  rw [hnorm, bilinearForm_bpskD_eq_dotProduct, dotProduct_smul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hineq hP.le
  have hdiv : ξ / P * P = ξ := div_mul_cancel₀ ξ hP.ne'
  nlinarith

/-- For fixed unit-modulus $\tilde{\bm{\theta}}$ satisfying the strict feasibility gap, the MRT
unit beamformer and $P^\star(\tilde{\bm{\theta}})$ are feasible for Problem (31), attain equality
in the CIR constraint, and scale to the MRT beamformer of Eq. (33). -/
theorem isAONormalizedFeasible_mrtOptimal {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 < ξ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    IsAONormalizedFeasible δ ξ H_bar (mrtOptimalPower δ ξ H_bar θ_tilde)
        (mrtBeamformer 1 H_bar θ_tilde) θ_tilde ∧
      ξ / mrtOptimalPower δ ξ H_bar θ_tilde + 2 * δ * Real.sqrt (Fintype.card N) =
        dotProduct (bpskEffectiveChannel H_bar θ_tilde) (mrtBeamformer 1 H_bar θ_tilde) ∧
      mrtOptimalPower δ ξ H_bar θ_tilde • mrtBeamformer 1 H_bar θ_tilde =
        mrtBeamformer (mrtOptimalPower δ ξ H_bar θ_tilde) H_bar θ_tilde := by
  have hch_pos : 0 < ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ := by
    have hnn : 0 ≤ 2 * δ * Real.sqrt (Fintype.card N) := by positivity
    linarith
  have hch : bpskEffectiveChannel H_bar θ_tilde ≠ 0 := by
    intro hzero
    rw [hzero] at hch_pos
    simp at hch_pos
  have hdot :
      dotProduct (bpskEffectiveChannel H_bar θ_tilde) (mrtBeamformer 1 H_bar θ_tilde) =
        ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ := by
    rw [dotProduct_bpskEffectiveChannel_mrtBeamformer 1 H_bar θ_tilde hch, one_mul]
  have heq :
      ξ / mrtOptimalPower δ ξ H_bar θ_tilde + 2 * δ * Real.sqrt (Fintype.card N) =
        dotProduct (bpskEffectiveChannel H_bar θ_tilde) (mrtBeamformer 1 H_bar θ_tilde) := by
    rw [hdot, mrtOptimalPower_constraint_eq hξ H_bar θ_tilde hgap]
  have hscale :
      mrtOptimalPower δ ξ H_bar θ_tilde • mrtBeamformer 1 H_bar θ_tilde =
        mrtBeamformer (mrtOptimalPower δ ξ H_bar θ_tilde) H_bar θ_tilde := by
    rw [mrtBeamformer_def, mrtBeamformer_def, smul_smul, mul_one_div]
  refine ⟨⟨mrtOptimalPower_pos hξ H_bar θ_tilde hgap, heq.le, hθ,
    norm_mrtBeamformer zero_le_one H_bar θ_tilde hch⟩, heq, hscale⟩

/-- Optimality of $P^\star(\tilde{\bm{\theta}})$ in Problem (31) for fixed $\tilde{\bm{\theta}}$:
every normalized feasible $(P, \bar{\mathbf{x}}, \tilde{\bm{\theta}})$ satisfies
$P^\star(\tilde{\bm{\theta}}) \le P$. -/
theorem mrtOptimalPower_le_of_isAONormalizedFeasible {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] {δ ξ P : ℝ} (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {x_bar : M ⊕ M → ℝ} (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖)
    (hfeas : IsAONormalizedFeasible δ ξ H_bar P x_bar θ_tilde) :
    mrtOptimalPower δ ξ H_bar θ_tilde ≤ P := by
  rcases (isAONormalizedFeasible_def ..).mp hfeas with ⟨hP, hineq, hθ, hxbar⟩
  have hcs := dotProduct_le_norm_mul_norm (bpskEffectiveChannel H_bar θ_tilde) x_bar
  rw [hxbar, mul_one] at hcs
  exact mrtOptimalPower_le_of_isMRTFeasible H_bar θ_tilde hgap
    ((isMRTFeasible_def ..).mpr ⟨hP, hineq.trans hcs, hθ⟩)

/-! ### 2. Real-to-Complex Phase Shift Objective Equivalence (Section III.B, Eqs. (35)–(36)) -/

/-- Complex noise-free reflected signal $\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x}$
(Section III.B, Eqs. (35)–(37)). -/
def complexSignalInner {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ : N → ℂ) (x : M → ℂ) : ℂ :=
  ∑ n : N, star (θ n) * (H_hat.mulVec x) n

theorem complexSignalInner_def {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ : N → ℂ) (x : M → ℂ) :
    complexSignalInner H_hat θ x = ∑ n : N, star (θ n) * (H_hat.mulVec x) n := by
  rfl

/-- Equation (35): the realified BPSK effective-channel objective equals twice the real part of the
complex reflected signal $\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x}$. -/
theorem dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ : N → ℂ) (x : M → ℂ) :
    dotProduct (bpskEffectiveChannel (realMat H_hat) (tildeTheta θ)) (realVec x) =
      2 * (complexSignalInner H_hat θ x).re := by
  rw [bpskEffectiveChannel_def, bpskD_def, ← vecMul_thetaRealMat_eq_tildeTheta_cirMat,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, thetaRealMat_def,
    realMat_mulVec_realVec, realMat_mulVec_realVec]
  have hmul :
      (thetaRow θ).mulVec (H_hat.mulVec x) = fun _ : Unit ↦ complexSignalInner H_hat θ x := by
    ext ⟨⟩
    simp [Matrix.mulVec, dotProduct, complexSignalInner_def]
  rw [hmul, dotProduct, Fintype.sum_sum_type]
  simp

/-- Unit-modulus complex phase $e^{j \angle z}$ (with convention `unitPhase 0 = 1`). -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem unitPhase_def (z : ℂ) :
    unitPhase z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem unitPhase_zero : unitPhase 0 = 1 := by
  simp [unitPhase_def]

/-- Every `unitPhase z` lies on the unit circle. -/
@[simp, grind =]
theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase_def]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Multiplying a complex number by the conjugate of its unit phase recovers its modulus:
$\overline{e^{j \angle z}} z = |z|$. -/
@[grind =]
theorem star_unitPhase_mul (z : ℂ) : star (unitPhase z) * z = (‖z‖ : ℂ) := by
  rw [unitPhase_def]
  split_ifs with hz
  · simp [hz]
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', div_eq_iff hnorm_ne]
    ring

/-- Positive real scaling preserves `unitPhase`. -/
theorem unitPhase_real_mul {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitPhase ((c : ℂ) * z) = unitPhase z := by
  rw [unitPhase_def, unitPhase_def]
  by_cases hz : z = 0
  · simp [hz]
  · have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcz), ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne',
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

/-- For any nonzero $z \in \mathbb{C}$, `unitPhase z` agrees with the polar phase
$e^{i \arg(z)}$. -/
theorem unitPhase_eq_exp_arg {z : ℂ} (hz : z ≠ 0) :
    unitPhase z = Complex.exp (Complex.arg z * Complex.I) := by
  rw [unitPhase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
    div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-! ### 3. Lemma 2 and Closed-Form Phase Update (Section III.B, Eqs. (36)–(39)) -/

/-- Phase-rotated IRS phase-shift vector
$\bm{\theta}^\star = \bm{\theta} e^{j \angle (\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x})}$
used in the proof of Lemma 2 (Section III.B). -/
noncomputable def phaseRotatedTheta {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ : N → ℂ) : N → ℂ :=
  fun n ↦ θ n * unitPhase (complexSignalInner H_hat θ x)

theorem phaseRotatedTheta_def {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ : N → ℂ) :
    phaseRotatedTheta H_hat x θ = fun n ↦ θ n * unitPhase (complexSignalInner H_hat θ x) := by
  rfl

@[simp, grind =]
theorem phaseRotatedTheta_apply {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ : N → ℂ) (n : N) :
    phaseRotatedTheta H_hat x θ n = θ n * unitPhase (complexSignalInner H_hat θ x) := by
  rfl

/-- Common phase rotation preserves element-wise modulus. -/
@[grind =]
theorem norm_phaseRotatedTheta {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ : N → ℂ) (n : N) :
    ‖phaseRotatedTheta H_hat x θ n‖ = ‖θ n‖ := by
  rw [phaseRotatedTheta_apply, norm_mul, norm_unitPhase, mul_one]

/-- Equation (38): rotating $\bm{\theta}$ by the phase of
$\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x}$ rotates the complex reflected signal onto the
nonnegative real axis with value $|\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x}|$. -/
theorem complexSignalInner_phaseRotatedTheta {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ : N → ℂ) :
    complexSignalInner H_hat (phaseRotatedTheta H_hat x θ) x =
      (‖complexSignalInner H_hat θ x‖ : ℂ) := by
  rw [complexSignalInner_def]
  calc
    ∑ n : N, star (phaseRotatedTheta H_hat x θ n) * (H_hat.mulVec x) n =
        ∑ n : N, star (unitPhase (complexSignalInner H_hat θ x)) *
          (star (θ n) * (H_hat.mulVec x) n) := by
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [phaseRotatedTheta_apply, star_mul']
      ring
    _ = star (unitPhase (complexSignalInner H_hat θ x)) * complexSignalInner H_hat θ x := by
      rw [← Finset.mul_sum, complexSignalInner_def]
    _ = (‖complexSignalInner H_hat θ x‖ : ℂ) := star_unitPhase_mul _

/-- **Lemma 2** (Section III.B, Eqs. (36)–(38)): any unit-modulus maximizer $\bm{\theta}^*$ of
$\Re(\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x})$ produces a real nonnegative signal
$(\bm{\theta}^*)^H \hat{\mathbf{H}} \mathbf{x} = |(\bm{\theta}^*)^H \hat{\mathbf{H}} \mathbf{x}|$
and simultaneously maximizes $|\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x}|$ over all unit-modulus
$\bm{\theta}$. -/
theorem lemma2_optimal_phase_real_and_eq_max {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (θ_star : N → ℂ)
    (hθ_star : ∀ n : N, ‖θ_star n‖ = 1)
    (hmax : ∀ θ : N → ℂ, (∀ n : N, ‖θ n‖ = 1) →
      (complexSignalInner H_hat θ x).re ≤ (complexSignalInner H_hat θ_star x).re) :
    (complexSignalInner H_hat θ_star x).im = 0 ∧
      0 ≤ (complexSignalInner H_hat θ_star x).re ∧
      complexSignalInner H_hat θ_star x = (‖complexSignalInner H_hat θ_star x‖ : ℂ) ∧
      ∀ θ : N → ℂ, (∀ n : N, ‖θ n‖ = 1) →
        ‖complexSignalInner H_hat θ x‖ ≤ ‖complexSignalInner H_hat θ_star x‖ := by
  set z : ℂ := complexSignalInner H_hat θ_star x
  have hrot_unit : ∀ n : N, ‖phaseRotatedTheta H_hat x θ_star n‖ = 1 := by
    intro n
    rw [norm_phaseRotatedTheta, hθ_star n]
  have hle_norm : ‖z‖ ≤ z.re := by
    have h := hmax (phaseRotatedTheta H_hat x θ_star) hrot_unit
    rw [complexSignalInner_phaseRotatedTheta] at h
    simpa [z] using h
  have hre_nonneg : 0 ≤ z.re := (norm_nonneg z).trans hle_norm
  have hre_eq : z.re = ‖z‖ := le_antisymm (Complex.re_le_norm z) hle_norm
  have him_zero : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have him_sq : z.im ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp him_sq
  have hz_eq : z = (‖z‖ : ℂ) := by
    apply Complex.ext
    · simp [hre_eq]
    · simp [him_zero]
  refine ⟨him_zero, hre_nonneg, hz_eq, fun θ hθ ↦ ?_⟩
  have hθ_rot : ∀ n : N, ‖phaseRotatedTheta H_hat x θ n‖ = 1 := by
    intro n
    rw [norm_phaseRotatedTheta, hθ n]
  have h := hmax (phaseRotatedTheta H_hat x θ) hθ_rot
  rw [complexSignalInner_phaseRotatedTheta, Complex.ofReal_re] at h
  exact h.trans_eq hre_eq

/-- Closed-form optimal IRS phase-shift vector $\theta_n^* = e^{j \angle [\hat{\mathbf{H}}
\mathbf{x}]_n}$ (Section III.B, Eq. (39)). -/
noncomputable def optimalPhaseShift {N M : Type*} [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) : N → ℂ :=
  fun n ↦ unitPhase ((H_hat.mulVec x) n)

theorem optimalPhaseShift_def {N M : Type*} [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) :
    optimalPhaseShift H_hat x = fun n ↦ unitPhase ((H_hat.mulVec x) n) := by
  rfl

@[simp, grind =]
theorem optimalPhaseShift_apply {N M : Type*} [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) (n : N) :
    optimalPhaseShift H_hat x n = unitPhase ((H_hat.mulVec x) n) := by
  rfl

/-- Every coordinate of `optimalPhaseShift H_hat x` has unit modulus. -/
theorem norm_optimalPhaseShift {N M : Type*} [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) :
    ∀ n : N, ‖optimalPhaseShift H_hat x n‖ = 1 := by
  intro n
  rw [optimalPhaseShift_apply, norm_unitPhase]

/-- Exact signal value achieved by `optimalPhaseShift`:
$(\bm{\theta}^*)^H \hat{\mathbf{H}} \mathbf{x} = \sum_n |[\hat{\mathbf{H}}\mathbf{x}]_n|$. -/
theorem complexSignalInner_optimalPhaseShift {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (x : M → ℂ) :
    complexSignalInner H_hat (optimalPhaseShift H_hat x) x =
      ((∑ n : N, ‖(H_hat.mulVec x) n‖ : ℝ) : ℂ) := by
  rw [complexSignalInner_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [optimalPhaseShift_apply, star_unitPhase_mul]

/-- Upper bound on the magnitude of the reflected signal over all unit-modulus phase shifts. -/
theorem norm_complexSignalInner_le_sum_norm {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ : N → ℂ) (x : M → ℂ)
    (hθ : ∀ n : N, ‖θ n‖ = 1) :
    ‖complexSignalInner H_hat θ x‖ ≤ ∑ n : N, ‖(H_hat.mulVec x) n‖ := by
  rw [complexSignalInner_def]
  calc
    ‖∑ n : N, star (θ n) * (H_hat.mulVec x) n‖ ≤
        ∑ n : N, ‖star (θ n) * (H_hat.mulVec x) n‖ := norm_sum_le _ _
    _ = ∑ n : N, ‖(H_hat.mulVec x) n‖ := by
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [norm_mul, norm_star, hθ n, one_mul]

/-- Upper bound on the real part of the reflected signal over all unit-modulus phase shifts,
showing global optimality of `optimalPhaseShift` for Problem (36). -/
theorem re_complexSignalInner_le_sum_norm {N M : Type*} [Fintype N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ : N → ℂ) (x : M → ℂ)
    (hθ : ∀ n : N, ‖θ n‖ = 1) :
    (complexSignalInner H_hat θ x).re ≤ ∑ n : N, ‖(H_hat.mulVec x) n‖ :=
  (Complex.re_le_norm _).trans (norm_complexSignalInner_le_sum_norm H_hat θ x hθ)

/-- Global optimality of the realified `optimalPhaseShift` for Problem (34) over all real
unit-modulus vectors $\tilde{\bm{\theta}}$. -/
theorem dotProduct_bpskEffectiveChannel_le_optimalPhaseShift {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ) (x_tilde : M ⊕ M → ℝ)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    dotProduct (bpskEffectiveChannel (realMat H_hat) θ_tilde) x_tilde ≤
      dotProduct
        (bpskEffectiveChannel (realMat H_hat)
          (tildeTheta (optimalPhaseShift H_hat (complexOfRealVec x_tilde))))
        x_tilde := by
  set x : M → ℂ := complexOfRealVec x_tilde
  set θ : N → ℂ := fun n ↦ star (complexOfRealVec θ_tilde n)
  have hx : realVec x = x_tilde := realVec_complexOfRealVec x_tilde
  have hθ_eq : tildeTheta θ = θ_tilde := tildeTheta_conj_complexOfRealVec θ_tilde
  have hθ_unit : ∀ n : N, ‖θ n‖ = 1 := by
    intro n
    rw [← norm_modulusSelector_tildeTheta_eq_one_iff, hθ_eq]
    exact hθ n
  rw [← hx, ← hθ_eq, dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner,
    dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner,
    complexSignalInner_optimalPhaseShift, Complex.ofReal_re]
  linarith [re_complexSignalInner_le_sum_norm H_hat θ x hθ_unit]

/-! ### 4. Erratum 2 Counterexample (Section III.B and Algorithm 1 Step 6) -/

/-- Counterexample showing that the unconjugated realification
$[\Re(\bm{\theta}^*)^T, \Im(\bm{\theta}^*)^T]^T$ written after Eq. (39) and in Algorithm 1 step 6
is inconsistent with $\tilde{\bm{\theta}} = [\Re((\bm{\theta}^*)^H), \Im((\bm{\theta}^*)^H)]^T$
defined in Section II.C: for $N = M = 1$, $\hat{\mathbf{H}} = 1$, and $\mathbf{x} = i$, the
closed-form optimal phase is $\bm{\theta}^* = i$, whose unconjugated realification yields objective
$-2$ whereas the consistent conjugated realification `tildeTheta` yields the true maximum $+2$. -/
theorem erratum2_unconjugated_tildeTheta_counterexample :
    let H_hat : Matrix Unit Unit ℂ := 1
    let x : Unit → ℂ := fun _ ↦ Complex.I
    let θ_star : Unit → ℂ := optimalPhaseShift H_hat x
    θ_star = (fun _ ↦ Complex.I) ∧
      (∀ n : Unit, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (realVec θ_star))‖ = 1) ∧
      (∀ n : Unit, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta θ_star))‖ = 1) ∧
      dotProduct (bpskEffectiveChannel (realMat H_hat) (realVec θ_star)) (realVec x) = -2 ∧
      dotProduct (bpskEffectiveChannel (realMat H_hat) (tildeTheta θ_star)) (realVec x) = 2 ∧
      dotProduct (bpskEffectiveChannel (realMat H_hat) (realVec θ_star)) (realVec x) <
        dotProduct (bpskEffectiveChannel (realMat H_hat) (tildeTheta θ_star)) (realVec x) := by
  intro H_hat x θ_star
  have hθ_eq : θ_star = fun _ ↦ Complex.I := by
    ext ⟨⟩
    simp [θ_star, H_hat, x, unitPhase_def, Complex.I_ne_zero]
  have hreal_unit :
      ∀ n : Unit, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (realVec θ_star))‖ = 1 := by
    intro ⟨⟩
    have hsq : ‖WithLp.toLp 2 ((modulusSelector ()).mulVec (realVec θ_star))‖ ^ 2 = 1 := by
      rw [norm_sq_modulusSelector_mulVec, hθ_eq]
      simp
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h
  have htilde_unit :
      ∀ n : Unit, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta θ_star))‖ = 1 := by
    intro n
    rw [norm_modulusSelector_tildeTheta_eq_one_iff]
    exact norm_optimalPhaseShift H_hat x n
  have hbad :
      dotProduct (bpskEffectiveChannel (realMat H_hat) (realVec θ_star)) (realVec x) = -2 := by
    rw [hθ_eq]
    simp [H_hat, x, bpskEffectiveChannel_def, bpskD_def, dotProduct, Fintype.sum_sum_type]
  have hgood :
      dotProduct (bpskEffectiveChannel (realMat H_hat) (tildeTheta θ_star)) (realVec x) = 2 := by
    rw [dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner,
      complexSignalInner_optimalPhaseShift, Complex.ofReal_re]
    simp [H_hat, x]
  refine ⟨hθ_eq, hreal_unit, htilde_unit, hbad, hgood, ?_⟩
  linarith

/-! ### 5. Algorithm 1 Iteration, Monotonicity, and Convergence (Section III.B) -/

/-- One alternating-optimization phase-shift update (Algorithm 1, steps 4–6 with consistent
conjugated realification `tildeTheta`). Positive scaling of the MRT beamformer leaves the optimal
phase shift invariant. -/
noncomputable def aoNextTheta {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ) : N ⊕ N → ℝ :=
  tildeTheta
    (optimalPhaseShift H_hat (complexOfRealVec (bpskEffectiveChannel (realMat H_hat) θ_tilde)))

theorem aoNextTheta_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ) :
    aoNextTheta H_hat θ_tilde =
      tildeTheta
        (optimalPhaseShift H_hat
          (complexOfRealVec (bpskEffectiveChannel (realMat H_hat) θ_tilde))) := by
  rfl

/-- Scaling invariance of the Algorithm 1 phase update: substituting the MRT beamformer
$\tilde{\mathbf{x}}^* = (P / \|\mathbf{e}\|_2) \mathbf{e}$ with $P > 0$ and $\mathbf{e} \ne 0$
produces the exact same phase shift vector as $\mathbf{e}$. -/
theorem optimalPhaseShift_mrtBeamformer {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {P : ℝ} (hP : 0 < P) (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ)
    (hch : bpskEffectiveChannel (realMat H_hat) θ_tilde ≠ 0) :
    optimalPhaseShift H_hat (complexOfRealVec (mrtBeamformer P (realMat H_hat) θ_tilde)) =
      optimalPhaseShift H_hat
        (complexOfRealVec (bpskEffectiveChannel (realMat H_hat) θ_tilde)) := by
  have hc : 0 < P / ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖ :=
    div_pos hP (norm_toLp_pos_of_ne_zero hch)
  ext n
  rw [optimalPhaseShift_apply, optimalPhaseShift_apply, mrtBeamformer_def, complexOfRealVec_smul]
  have hmv :
      (H_hat.mulVec (fun i ↦
          ((P / ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖ : ℝ) : ℂ) *
            complexOfRealVec (bpskEffectiveChannel (realMat H_hat) θ_tilde) i)) n =
        ((P / ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖ : ℝ) : ℂ) *
          (H_hat.mulVec (complexOfRealVec (bpskEffectiveChannel (realMat H_hat) θ_tilde))) n := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ ↦ by ring)
  rw [hmv, unitPhase_real_mul hc]

/-- Every Algorithm 1 update satisfies the realified unit-modulus constraints. -/
theorem aoNextTheta_unitModulus {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ) :
    ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (aoNextTheta H_hat θ_tilde))‖ = 1 := by
  intro n
  rw [aoNextTheta_def, norm_modulusSelector_tildeTheta_eq_one_iff]
  exact norm_optimalPhaseShift _ _ n

/-- One-step monotonicity of the effective channel norm under Algorithm 1. -/
theorem ao_step_effectiveChannel_monotone {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖ ≤
      ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) (aoNextTheta H_hat θ_tilde))‖ := by
  set u : M ⊕ M → ℝ := bpskEffectiveChannel (realMat H_hat) θ_tilde
  set v : M ⊕ M → ℝ := bpskEffectiveChannel (realMat H_hat) (aoNextTheta H_hat θ_tilde)
  by_cases hu : u = 0
  · rw [hu]
    simp
  · have hpos : 0 < ‖WithLp.toLp 2 u‖ := norm_toLp_pos_of_ne_zero hu
    have hstep : dotProduct u u ≤ dotProduct v u := by
      simpa [u, v, aoNextTheta_def] using
        dotProduct_bpskEffectiveChannel_le_optimalPhaseShift H_hat θ_tilde u hθ
    have hcs : dotProduct v u ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
      dotProduct_le_norm_mul_norm v u
    have hmul : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
      calc
        ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 u‖ ^ 2 := (sq _).symm
        _ = dotProduct u u := norm_toLp_sq_eq_dotProduct u
        _ ≤ dotProduct v u := hstep
        _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := hcs
    exact le_of_mul_le_mul_right hmul hpos

/-- One-step power monotonicity of Algorithm 1: under $\xi > 0$, unit-modulus $\tilde{\bm{\theta}}$,
and the strict feasibility gap, the MRT optimal power does not increase. -/
theorem ao_step_power_antitone {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖) :
    mrtOptimalPower δ ξ (realMat H_hat) (aoNextTheta H_hat θ_tilde) ≤
      mrtOptimalPower δ ξ (realMat H_hat) θ_tilde := by
  have hle := ao_step_effectiveChannel_monotone H_hat θ_tilde hθ
  exact mrtOptimalPower_antitone_norm_sq hξ (realMat H_hat) hgap
    (pow_le_pow_left₀ (norm_nonneg _) hle 2)

/-- Iterated IRS phase-shift sequence $\tilde{\bm{\theta}}^t$ generated by Algorithm 1. -/
noncomputable def aoIterTheta {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) : ℕ → N ⊕ N → ℝ
  | 0 => θ₀
  | t + 1 => aoNextTheta H_hat (aoIterTheta H_hat θ₀ t)

@[simp, grind =]
theorem aoIterTheta_zero {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) :
    aoIterTheta H_hat θ₀ 0 = θ₀ := by
  rfl

@[simp, grind =]
theorem aoIterTheta_succ {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) (t : ℕ) :
    aoIterTheta H_hat θ₀ (t + 1) = aoNextTheta H_hat (aoIterTheta H_hat θ₀ t) := by
  rfl

/-- Effective channel norm sequence $\|\tilde{\bm{\theta}}^{t,T} \mathbf{D} \bar{\mathbf{H}}\|_2$
along Algorithm 1 iterates. -/
noncomputable def aoIterChannelNorm {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) (t : ℕ) : ℝ :=
  ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) (aoIterTheta H_hat θ₀ t))‖

theorem aoIterChannelNorm_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) (t : ℕ) :
    aoIterChannelNorm H_hat θ₀ t =
      ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) (aoIterTheta H_hat θ₀ t))‖ := by
  rfl

/-- Transmit power sequence $P^t = P^\star(\tilde{\bm{\theta}}^t)$ along Algorithm 1 iterates. -/
noncomputable def aoIterPower {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) (t : ℕ) : ℝ :=
  mrtOptimalPower δ ξ (realMat H_hat) (aoIterTheta H_hat θ₀ t)

theorem aoIterPower_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ) (t : ℕ) :
    aoIterPower δ ξ H_hat θ₀ t =
      mrtOptimalPower δ ξ (realMat H_hat) (aoIterTheta H_hat θ₀ t) := by
  rfl

/-- All iterates of Algorithm 1 remain unit-modulus whenever $\tilde{\bm{\theta}}^0$ is
unit-modulus. -/
theorem aoIterTheta_unitModulus {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1) (t : ℕ) :
    ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec (aoIterTheta H_hat θ₀ t))‖ = 1 := by
  cases t with
  | zero => exact hθ₀
  | succ t => exact aoNextTheta_unitModulus H_hat (aoIterTheta H_hat θ₀ t)

/-- The Algorithm 1 effective channel norm sequence is monotone non-decreasing. -/
theorem aoIterChannelNorm_monotone {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1) :
    Monotone (aoIterChannelNorm H_hat θ₀) := by
  refine monotone_nat_of_le_succ (fun t ↦ ?_)
  exact ao_step_effectiveChannel_monotone H_hat (aoIterTheta H_hat θ₀ t)
    (aoIterTheta_unitModulus H_hat θ₀ hθ₀ t)

/-- Sharp Frobenius upper bound on the effective channel norm for any unit-modulus
$\tilde{\bm{\theta}}$:
$\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2 \le 2 \sqrt{|N|} \|\hat{\mathbf{H}}\|_F$.
-/
theorem norm_bpskEffectiveChannel_le_bound {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ_tilde : N ⊕ N → ℝ)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ_tilde)‖ ≤
      2 * Real.sqrt (Fintype.card N) * ‖H_hat‖ := by
  set u : M ⊕ M → ℝ := bpskEffectiveChannel (realMat H_hat) θ_tilde
  by_cases hu : u = 0
  · rw [hu]
    simp only [WithLp.toLp_zero, norm_zero]
    positivity
  · have hpos : 0 < ‖WithLp.toLp 2 u‖ := norm_toLp_pos_of_ne_zero hu
    set x : M → ℂ := complexOfRealVec u
    set θ : N → ℂ := fun n ↦ star (complexOfRealVec θ_tilde n)
    have hx_norm : ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 u‖ := by
      rw [← norm_toLp_realVec, realVec_complexOfRealVec]
    have hθ_eq : tildeTheta θ = θ_tilde := tildeTheta_conj_complexOfRealVec θ_tilde
    have hθ_unit : ∀ n : N, ‖θ n‖ = 1 := by
      intro n
      rw [← norm_modulusSelector_tildeTheta_eq_one_iff, hθ_eq]
      exact hθ n
    have hdot : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 2 * ∑ n : N, ‖(H_hat.mulVec x) n‖ := by
      rw [norm_toLp_sq_eq_dotProduct]
      have hre :
          dotProduct u u = 2 * (complexSignalInner H_hat θ x).re := by
        simpa [u, x, hθ_eq, realVec_complexOfRealVec] using
          dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner H_hat θ x
      rw [hre]
      linarith [re_complexSignalInner_le_sum_norm H_hat θ x hθ_unit]
    have hrow : ∀ n : N,
        ‖(H_hat.mulVec x) n‖ ^ 2 ≤ (∑ m : M, ‖H_hat n m‖ ^ 2) * ‖WithLp.toLp 2 u‖ ^ 2 := by
      intro n
      have htri : ‖(H_hat.mulVec x) n‖ ≤ ∑ m : M, ‖H_hat n m‖ * ‖x m‖ := by
        calc
          ‖(H_hat.mulVec x) n‖ = ‖∑ m : M, H_hat n m * x m‖ := rfl
          _ ≤ ∑ m : M, ‖H_hat n m * x m‖ := norm_sum_le _ _
          _ = ∑ m : M, ‖H_hat n m‖ * ‖x m‖ := by
            refine Finset.sum_congr rfl (fun m _ ↦ norm_mul _ _)
      have hcs :
          (∑ m : M, ‖H_hat n m‖ * ‖x m‖) ^ 2 ≤
            (∑ m : M, ‖H_hat n m‖ ^ 2) * (∑ m : M, ‖x m‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖H_hat n m‖) (fun m ↦ ‖x m‖)
      have hx_sq : ∑ m : M, ‖x m‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
        rw [← hx_norm, norm_toLp_complex_sq_eq_sum]
        refine Finset.sum_congr rfl (fun m _ ↦ Complex.sq_norm (x m))
      rw [hx_sq] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hsum_sq :
        (∑ n : N, ‖(H_hat.mulVec x) n‖) ^ 2 ≤
          (Real.sqrt (Fintype.card N) * ‖H_hat‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
      have hcsN :
          (∑ n : N, (1 : ℝ) * ‖(H_hat.mulVec x) n‖) ^ 2 ≤
            (∑ _n : N, (1 : ℝ) ^ 2) * (∑ n : N, ‖(H_hat.mulVec x) n‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖(H_hat.mulVec x) n‖)
      have hsum_row :
          ∑ n : N, ‖(H_hat.mulVec x) n‖ ^ 2 ≤ ‖H_hat‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
        calc
          ∑ n : N, ‖(H_hat.mulVec x) n‖ ^ 2 ≤
              ∑ n : N, (∑ m : M, ‖H_hat n m‖ ^ 2) * ‖WithLp.toLp 2 u‖ ^ 2 :=
            Finset.sum_le_sum (fun n _ ↦ hrow n)
          _ = (∑ n : N, ∑ m : M, ‖H_hat n m‖ ^ 2) * ‖WithLp.toLp 2 u‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
          _ = ‖H_hat‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
            rw [frobenius_norm_sq_complex]
            congr 1
            refine Finset.sum_congr rfl (fun n _ ↦ Finset.sum_congr rfl (fun m _ ↦
              Complex.sq_norm (H_hat n m)))
      have hcard : (∑ _n : N, (1 : ℝ) ^ 2) = (Fintype.card N : ℝ) := by simp
      simp only [one_mul] at hcsN
      rw [hcard] at hcsN
      calc
        (∑ n : N, ‖(H_hat.mulVec x) n‖) ^ 2 ≤
            (Fintype.card N : ℝ) * (∑ n : N, ‖(H_hat.mulVec x) n‖ ^ 2) := hcsN
        _ ≤ (Fintype.card N : ℝ) * (‖H_hat‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_row (Nat.cast_nonneg _)
        _ = (Real.sqrt (Fintype.card N) * ‖H_hat‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
    have hsum_le :
        ∑ n : N, ‖(H_hat.mulVec x) n‖ ≤
          Real.sqrt (Fintype.card N) * ‖H_hat‖ * ‖WithLp.toLp 2 u‖ := by
      have h := Real.sqrt_le_sqrt hsum_sq
      rwa [Real.sqrt_sq (Finset.sum_nonneg (fun n _ ↦ norm_nonneg _)),
        Real.sqrt_sq (by positivity)] at h
    have hmul :
        ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ ≤
          (2 * Real.sqrt (Fintype.card N) * ‖H_hat‖) * ‖WithLp.toLp 2 u‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- Uniform upper bound on the Algorithm 1 effective channel norm sequence. -/
theorem aoIterChannelNorm_le_bound {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1) (t : ℕ) :
    aoIterChannelNorm H_hat θ₀ t ≤ 2 * Real.sqrt (Fintype.card N) * ‖H_hat‖ :=
  norm_bpskEffectiveChannel_le_bound H_hat (aoIterTheta H_hat θ₀ t)
    (aoIterTheta_unitModulus H_hat θ₀ hθ₀ t)

/-- Convergence of the Algorithm 1 effective channel norm sequence. -/
theorem aoIterChannelNorm_tendsto {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1) :
    ∃ L : ℝ, Filter.Tendsto (aoIterChannelNorm H_hat θ₀) Filter.atTop (nhds L) := by
  have hbdd : BddAbove (Set.range (aoIterChannelNorm H_hat θ₀)) := by
    refine ⟨2 * Real.sqrt (Fintype.card N) * ‖H_hat‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact aoIterChannelNorm_le_bound H_hat θ₀ hθ₀ t
  exact ⟨⨆ t, aoIterChannelNorm H_hat θ₀ t,
    tendsto_atTop_ciSup (aoIterChannelNorm_monotone H_hat θ₀ hθ₀) hbdd⟩

/-- Every iterate of Algorithm 1 stays strictly inside the feasible power region with $P^t > 0$. -/
theorem aoIterPower_pos {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1)
    (hgap₀ : 2 * δ * Real.sqrt (Fintype.card N) < aoIterChannelNorm H_hat θ₀ 0) (t : ℕ) :
    0 < aoIterPower δ ξ H_hat θ₀ t := by
  have hgap :
      2 * δ * Real.sqrt (Fintype.card N) <
        ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) (aoIterTheta H_hat θ₀ t))‖ :=
    hgap₀.trans_le (aoIterChannelNorm_monotone H_hat θ₀ hθ₀ (Nat.zero_le t))
  exact mrtOptimalPower_pos hξ (realMat H_hat) (aoIterTheta H_hat θ₀ t) hgap

/-- The Algorithm 1 transmit power sequence is monotone non-increasing (`Antitone`). -/
theorem aoIterPower_antitone {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1)
    (hgap₀ : 2 * δ * Real.sqrt (Fintype.card N) < aoIterChannelNorm H_hat θ₀ 0) :
    Antitone (aoIterPower δ ξ H_hat θ₀) := by
  refine antitone_nat_of_succ_le (fun t ↦ ?_)
  have hgap :
      2 * δ * Real.sqrt (Fintype.card N) <
        ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) (aoIterTheta H_hat θ₀ t))‖ :=
    hgap₀.trans_le (aoIterChannelNorm_monotone H_hat θ₀ hθ₀ (Nat.zero_le t))
  exact ao_step_power_antitone hξ H_hat (aoIterTheta H_hat θ₀ t)
    (aoIterTheta_unitModulus H_hat θ₀ hθ₀ t) hgap

/-- Convergence of the Algorithm 1 transmit power sequence: it is monotone non-increasing, bounded
below by $0$, and converges to a nonnegative limit $P_\infty \ge 0$. -/
theorem aoIterPower_tendsto {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_hat : Matrix N M ℂ) (θ₀ : N ⊕ N → ℝ)
    (hθ₀ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1)
    (hgap₀ : 2 * δ * Real.sqrt (Fintype.card N) < aoIterChannelNorm H_hat θ₀ 0) :
    ∃ P_inf : ℝ, 0 ≤ P_inf ∧
      Filter.Tendsto (aoIterPower δ ξ H_hat θ₀) Filter.atTop (nhds P_inf) := by
  have hbdd : BddBelow (Set.range (aoIterPower δ ξ H_hat θ₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (aoIterPower_pos hξ H_hat θ₀ hθ₀ hgap₀ t).le
  refine ⟨⨅ t, aoIterPower δ ξ H_hat θ₀ t, ?_,
    tendsto_atTop_ciInf (aoIterPower_antitone hξ H_hat θ₀ hθ₀ hgap₀) hbdd⟩
  exact Real.iInf_nonneg (fun t ↦ (aoIterPower_pos hξ H_hat θ₀ hθ₀ hgap₀ t).le)

/-- Concrete non-degenerate single-user BPSK witness on $N = M = 2$ with complex non-diagonal
channel $\hat{\mathbf{H}} = \begin{bmatrix} 1 & i \\ 0 & 1 \end{bmatrix}$, $\delta = 1/10$, and
$\xi = 1$, simultaneously instantiating Problem (23), Problem (31), and Algorithm 1 convergence. -/
theorem singleUserAO_nondegenerate_witness :
    let H_hat : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let θ₀ : Fin 2 ⊕ Fin 2 → ℝ := tildeTheta (fun _ : Fin 2 ↦ (1 : ℂ))
    let P₀ : ℝ := mrtOptimalPower (1 / 10) 1 (realMat H_hat) θ₀
    IsAONormalizedFeasible (1 / 10) 1 (realMat H_hat) P₀
        (mrtBeamformer 1 (realMat H_hat) θ₀) θ₀ ∧
      IsSingleUserBPSKSimplifiedFeasible (realMat H_hat) (1 / 10) 1
        (mrtBeamformer P₀ (realMat H_hat) θ₀) θ₀ ∧
      Antitone (aoIterPower (1 / 10) 1 H_hat θ₀) ∧
      ∃ P_inf : ℝ, 0 ≤ P_inf ∧
        Filter.Tendsto (aoIterPower (1 / 10) 1 H_hat θ₀) Filter.atTop (nhds P_inf) := by
  intro H_hat θ₀ P₀
  have hθ₀ : ∀ n : Fin 2, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₀)‖ = 1 := by
    intro n
    rw [norm_modulusSelector_tildeTheta_eq_one_iff]
    simp
  have hmulD : Matrix.vecMul θ₀ bpskD = Sum.elim (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ ↦ 0) := by
    ext (i | i) <;> simp [bpskD_def, θ₀]
  have hnorm_sq :
      ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ₀)‖ ^ 2 = 12 := by
    rw [norm_toLp_sq_eq_sum, bpskEffectiveChannel_def, hmulD]
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.vecMul, dotProduct, H_hat]
    norm_num
  have hgap₀ :
      2 * (1 / 10 : ℝ) * Real.sqrt (Fintype.card (Fin 2)) < aoIterChannelNorm H_hat θ₀ 0 := by
    rw [aoIterChannelNorm_def, aoIterTheta_zero]
    have hsq_lt :
        (2 * (1 / 10 : ℝ) * Real.sqrt (Fintype.card (Fin 2))) ^ 2 <
          ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ₀)‖ ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hgap :
      2 * (1 / 10 : ℝ) * Real.sqrt (Fintype.card (Fin 2)) <
        ‖WithLp.toLp 2 (bpskEffectiveChannel (realMat H_hat) θ₀)‖ := hgap₀
  have hmrt :=
    isAONormalizedFeasible_mrtOptimal (by norm_num : (0 : ℝ) ≤ 1 / 10) zero_lt_one
      (realMat H_hat) θ₀ hgap hθ₀
  have hsimp := (isSingleUserBPSKSimplifiedFeasible_of_aoNormalized hmrt.1).1
  rw [hmrt.2.2] at hsimp
  exact ⟨hmrt.1, hsimp,
    aoIterPower_antitone zero_lt_one H_hat θ₀ hθ₀ hgap₀,
    aoIterPower_tendsto zero_lt_one H_hat θ₀ hθ₀ hgap₀⟩

end Papers.arxiv_2108_13782
