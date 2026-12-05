module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulla Azamov, Gafurjan Ibragimov,
   Khudoyor Mamayusupov, Marks Ruziboev, "On the stability and null-controllability of an
   infinite system of linear differential equations", arXiv:2111.13045,
   https://arxiv.org/abs/2111.13045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13045.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Controllability Predicates and Asymptotic Stability in `ℓ²` and `ℓ∞`

Controllability definitions, Lyapunov and asymptotic stability predicates, backward-shift tail
decay, exact characterization of asymptotic stability in $\ell^2(\mathbb{N}, \mathbb{R})$ as
$\lambda \le -1$, counterexample to the claimed negative-time exponential norm bound, and the
$\ell^\infty(\mathbb{N}, \mathbb{R})$ separation between Lyapunov and asymptotic stability at
$\lambda = -1$ (`arXiv:2111.13045v1`, Sections 1–2):

* `IsAdmissibleControl`, `IsNullControllableFrom`, `IsLocallyNullControllable`,
  `IsGloballyNullControllable`: $L^2([0, T], \ell^2)$ admissibility and null-controllability
  predicates for the controlled system.
* `IsLyapunovStableLp`, `IsGloballyAsymptoticallyStable`, `IsAsymptoticallyStableLp`:
  Lyapunov stability and asymptotic stability predicates on $\ell^p(\mathbb{N}, \mathbb{R})$ and
  $\ell^2(\mathbb{N}, \mathbb{R})$.
* `tendsto_leftShiftL2_pow_norm`, `norm_expOp_systemOp_apply_le_of_nonneg`,
  `tendsto_expOp_systemOp_neg_one`, `tendsto_expOp_systemOp_of_le_neg_one`: tail decay of the
  unilateral backward shift on $\ell^2$ and asymptotic stability for $\lambda \le -1$.
* `thetaSeqL2`, `not_isGloballyAsymptoticallyStable_of_neg_one_lt`,
  `isGloballyAsymptoticallyStable_iff`, `isAsymptoticallyStable_iff`: geometric eigenvectors for
  $-1 < \lambda \le 0$, instability for $\lambda > -1$, and the sharp stability threshold
  $\lambda \le -1$ in $\ell^2$.
* `exists_norm_expOp_systemOp_gt_at_neg_time`: counterexample for every $t < 0$ and
  $\lambda \in \mathbb{R}$ showing that the estimate $\|e^{tA} \mathbf{y}_0\|_2 \le
  e^{(1+\lambda)t}\|\mathbf{y}_0\|_2$ fails at negative times.
* `allOnesLInfty`, `expOp_leftShiftLInfty_allOnes`, `expOp_systemOpLInfty_neg_one_allOnes`,
  `isLyapunovStable_systemOpLInfty_neg_one`, `not_isAsymptoticallyStable_systemOpLInfty_neg_one`:
  at $\lambda = -1$ in $\ell^\infty$, the trivial equilibrium is Lyapunov stable but not
  asymptotically stable.

## Main declarations

* `Papers.arxiv_2111_13045.IsAdmissibleControl`,
  `Papers.arxiv_2111_13045.IsNullControllableFrom`,
  `Papers.arxiv_2111_13045.IsLocallyNullControllable`,
  `Papers.arxiv_2111_13045.IsGloballyNullControllable`
* `Papers.arxiv_2111_13045.IsLyapunovStableLp`,
  `Papers.arxiv_2111_13045.IsGloballyAsymptoticallyStable`,
  `Papers.arxiv_2111_13045.IsAsymptoticallyStableLp`
* `Papers.arxiv_2111_13045.tendsto_leftShiftL2_pow_norm`,
  `Papers.arxiv_2111_13045.norm_expOp_systemOp_apply_le_of_nonneg`,
  `Papers.arxiv_2111_13045.tendsto_expOp_systemOp_neg_one`,
  `Papers.arxiv_2111_13045.tendsto_expOp_systemOp_of_le_neg_one`
* `Papers.arxiv_2111_13045.thetaSeqL2`,
  `Papers.arxiv_2111_13045.not_isGloballyAsymptoticallyStable_of_neg_one_lt`,
  `Papers.arxiv_2111_13045.isGloballyAsymptoticallyStable_iff`,
  `Papers.arxiv_2111_13045.isAsymptoticallyStable_iff`
* `Papers.arxiv_2111_13045.exists_norm_expOp_systemOp_gt_at_neg_time`
* `Papers.arxiv_2111_13045.allOnesLInfty`,
  `Papers.arxiv_2111_13045.expOp_leftShiftLInfty_allOnes`,
  `Papers.arxiv_2111_13045.expOp_systemOpLInfty_neg_one_allOnes`,
  `Papers.arxiv_2111_13045.isLyapunovStable_systemOpLInfty_neg_one`,
  `Papers.arxiv_2111_13045.not_isAsymptoticallyStable_systemOpLInfty_neg_one`

## Source correspondence

* `main.tex` (`arXiv:2111.13045v1`), Sections 1–2:
  - `` (admissible controls and null-controllability definitions) —
    `IsAdmissibleControl`, `IsNullControllableFrom`, `IsLocallyNullControllable`,
    `IsGloballyNullControllable`.
  - ``, `` — `IsLyapunovStableLp`,
    `IsGloballyAsymptoticallyStable`, `IsAsymptoticallyStableLp`,
    `tendsto_leftShiftL2_pow_norm`, `norm_expOp_systemOp_apply_le_of_nonneg`,
    `tendsto_expOp_systemOp_neg_one`, `tendsto_expOp_systemOp_of_le_neg_one`, `thetaSeqL2`,
    `not_isGloballyAsymptoticallyStable_of_neg_one_lt`, `isGloballyAsymptoticallyStable_iff`,
    `isAsymptoticallyStable_iff`.
  - Section 2.1, Remark 1 — `allOnesLInfty`, `expOp_leftShiftLInfty_allOnes`,
    `expOp_systemOpLInfty_neg_one_allOnes`, `isLyapunovStable_systemOpLInfty_neg_one`,
    `not_isAsymptoticallyStable_systemOpLInfty_neg_one`.

## Formalization Notes

* `` in `arXiv:2111.13045v1` states that
  $\|e^{tA}\mathbf{y}_0\|_2 \le e^{(1+\lambda)t}\|\mathbf{y}_0\|_2$ holds for every
  $t \in \mathbb{R}$. This fails for all $t < 0$ and all $\lambda \in \mathbb{R}$, as witnessed
  by $\mathbf{y}_0 = (1, 0, 0, \dots)$ in `exists_norm_expOp_systemOp_gt_at_neg_time` (the valid
  all-$t$ bound is $e^{\lambda t + |t|}\|\mathbf{y}_0\|_2$, reducing to $e^{(1+\lambda)t}$ for
  $t \ge 0$).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_13045

/-! ### Section 1: Controllability Predicates -/

/-- A control `f : ℝ → SeqL2` is `rho`-admissible on `[0, T]` if `f ∈ L²([0, T], ℓ²)` and
`∫ t in 0..T, ‖f t‖ ^ 2 ≤ rho ^ 2`. -/
@[expose] def IsAdmissibleControl (T rho : ℝ) (f : ℝ → SeqL2) : Prop :=
  MemLp f 2 (volume.restrict (Icc 0 T)) ∧ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 ≤ rho ^ 2

/-- Equational unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (T rho : ℝ) (f : ℝ → SeqL2) :
    IsAdmissibleControl T rho f =
      (MemLp f 2 (volume.restrict (Icc 0 T)) ∧ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 ≤ rho ^ 2) := rfl

/-- Logical characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff (T rho : ℝ) (f : ℝ → SeqL2) :
    IsAdmissibleControl T rho f ↔
      MemLp f 2 (volume.restrict (Icc 0 T)) ∧ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 ≤ rho ^ 2 := Iff.rfl

/-- The linear control system with parameter `lam` and budget `rho` is null-controllable from
`y₀ ∈ ℓ²` if there exist `T > 0` and a `rho`-admissible control `f` steering `y₀` to `0` at
time `T`. -/
@[expose] def IsNullControllableFrom (lam rho : ℝ) (y₀ : SeqL2) : Prop :=
  ∃ (T : ℝ) (f : ℝ → SeqL2), 0 < T ∧ IsAdmissibleControl T rho f ∧ mildSolution lam y₀ f T = 0

/-- Equational unfolding of `IsNullControllableFrom`. -/
theorem isNullControllableFrom_def (lam rho : ℝ) (y₀ : SeqL2) :
    IsNullControllableFrom lam rho y₀ =
      (∃ (T : ℝ) (f : ℝ → SeqL2),
        0 < T ∧ IsAdmissibleControl T rho f ∧ mildSolution lam y₀ f T = 0) := rfl

/-- Logical characterization of `IsNullControllableFrom`. -/
@[simp, grind =]
theorem isNullControllableFrom_iff (lam rho : ℝ) (y₀ : SeqL2) :
    IsNullControllableFrom lam rho y₀ ↔
      ∃ (T : ℝ) (f : ℝ → SeqL2),
        0 < T ∧ IsAdmissibleControl T rho f ∧ mildSolution lam y₀ f T = 0 := Iff.rfl

/-- The system with parameter `lam` and budget `rho` is locally null-controllable if there is a
radius `delta > 0` such that every `y₀ ∈ ℓ²` with `‖y₀‖ ≤ delta` is null-controllable. -/
@[expose] def IsLocallyNullControllable (lam rho : ℝ) : Prop :=
  ∃ delta > 0, ∀ y₀ : SeqL2, ‖y₀‖ ≤ delta → IsNullControllableFrom lam rho y₀

/-- Equational unfolding of `IsLocallyNullControllable`. -/
theorem isLocallyNullControllable_def (lam rho : ℝ) :
    IsLocallyNullControllable lam rho =
      (∃ delta > 0, ∀ y₀ : SeqL2, ‖y₀‖ ≤ delta → IsNullControllableFrom lam rho y₀) := rfl

/-- Logical characterization of `IsLocallyNullControllable`. -/
@[simp, grind =]
theorem isLocallyNullControllable_iff (lam rho : ℝ) :
    IsLocallyNullControllable lam rho ↔
      ∃ delta > 0, ∀ y₀ : SeqL2, ‖y₀‖ ≤ delta → IsNullControllableFrom lam rho y₀ := Iff.rfl

/-- The system with parameter `lam` and budget `rho` is globally null-controllable if it is
null-controllable from every initial state `y₀ ∈ ℓ²`. -/
@[expose] def IsGloballyNullControllable (lam rho : ℝ) : Prop :=
  ∀ y₀ : SeqL2, IsNullControllableFrom lam rho y₀

/-- Equational unfolding of `IsGloballyNullControllable`. -/
theorem isGloballyNullControllable_def (lam rho : ℝ) :
    IsGloballyNullControllable lam rho = (∀ y₀ : SeqL2, IsNullControllableFrom lam rho y₀) := rfl

/-- Logical characterization of `IsGloballyNullControllable`. -/
@[simp, grind =]
theorem isGloballyNullControllable_iff (lam rho : ℝ) :
    IsGloballyNullControllable lam rho ↔ ∀ y₀ : SeqL2, IsNullControllableFrom lam rho y₀ :=
  Iff.rfl

/-- Global null-controllability implies local null-controllability. -/
theorem IsGloballyNullControllable.isLocallyNullControllable {lam rho : ℝ}
    (h : IsGloballyNullControllable lam rho) : IsLocallyNullControllable lam rho :=
  ⟨1, zero_lt_one, fun y₀ _ ↦ h y₀⟩

/-! ### Section 2: Stability Predicates -/

/-- The trivial solution `0` of `y' = (λI + E) y` on `ℓ^p(ℕ, ℝ)` (`1 ≤ p ≤ ∞`) is Lyapunov
stable if for every `eps > 0` there exists `delta > 0` such that `‖y₀‖ ≤ delta` implies
`‖e^{tA} y₀‖ ≤ eps` for all `t ≥ 0`. -/
@[expose] def IsLyapunovStableLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p, ‖y₀‖ ≤ delta →
    ∀ t : ℝ, 0 ≤ t → ‖expOp (systemOpLp p lam) t y₀‖ ≤ eps

/-- Equational unfolding of `IsLyapunovStableLp`. -/
theorem isLyapunovStableLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    IsLyapunovStableLp p lam = (∀ eps > 0, ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p,
      ‖y₀‖ ≤ delta → ∀ t : ℝ, 0 ≤ t → ‖expOp (systemOpLp p lam) t y₀‖ ≤ eps) := rfl

/-- Logical characterization of `IsLyapunovStableLp`. -/
@[simp, grind =]
theorem isLyapunovStableLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    IsLyapunovStableLp p lam ↔ ∀ eps > 0, ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p,
      ‖y₀‖ ≤ delta → ∀ t : ℝ, 0 ≤ t → ‖expOp (systemOpLp p lam) t y₀‖ ≤ eps := Iff.rfl

/-- The homogeneous system `y' = (λI + E) y` on `ℓ²` is globally asymptotically stable if
`e^{tA} y₀ → 0` as `t → +∞` for every initial state `y₀ ∈ ℓ²`. -/
@[expose] def IsGloballyAsymptoticallyStable (lam : ℝ) : Prop :=
  ∀ y₀ : SeqL2, Tendsto (fun t : ℝ ↦ expOp (systemOp lam) t y₀) atTop (𝓝 0)

/-- Equational unfolding of `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_def (lam : ℝ) :
    IsGloballyAsymptoticallyStable lam =
      (∀ y₀ : SeqL2, Tendsto (fun t : ℝ ↦ expOp (systemOp lam) t y₀) atTop (𝓝 0)) := rfl

/-- Logical characterization of `IsGloballyAsymptoticallyStable`. -/
@[simp, grind =]
theorem isGloballyAsymptoticallyStable_iff_tendsto (lam : ℝ) :
    IsGloballyAsymptoticallyStable lam ↔
      ∀ y₀ : SeqL2, Tendsto (fun t : ℝ ↦ expOp (systemOp lam) t y₀) atTop (𝓝 0) := Iff.rfl

/-- The trivial solution `0` of `y' = (λI + E) y` on `ℓ^p(ℕ, ℝ)` (`1 ≤ p ≤ ∞`) is
asymptotically stable if it is Lyapunov stable and locally attractive (`e^{tA} y₀ → 0` for all
sufficiently small `y₀ ∈ ℓ^p`). -/
@[expose] def IsAsymptoticallyStableLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) : Prop :=
  IsLyapunovStableLp p lam ∧
    ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p, ‖y₀‖ ≤ delta →
      Tendsto (fun t : ℝ ↦ expOp (systemOpLp p lam) t y₀) atTop (𝓝 0)

/-- Equational unfolding of `IsAsymptoticallyStableLp`. -/
theorem isAsymptoticallyStableLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    IsAsymptoticallyStableLp p lam = (IsLyapunovStableLp p lam ∧
      ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p, ‖y₀‖ ≤ delta →
        Tendsto (fun t : ℝ ↦ expOp (systemOpLp p lam) t y₀) atTop (𝓝 0)) := rfl

/-- Logical characterization of `IsAsymptoticallyStableLp`. -/
@[simp, grind =]
theorem isAsymptoticallyStableLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    IsAsymptoticallyStableLp p lam ↔ IsLyapunovStableLp p lam ∧
      ∃ delta > 0, ∀ y₀ : lp (fun _ : ℕ ↦ ℝ) p, ‖y₀‖ ≤ delta →
        Tendsto (fun t : ℝ ↦ expOp (systemOpLp p lam) t y₀) atTop (𝓝 0) := Iff.rfl

/-! ### Section 3: Shift-Tail Decay and Asymptotic Stability for `λ ≤ -1` -/

/-- Strong stability (tail decay) of the backward shift on `ℓ²`: `‖E^j y₀‖ → 0` as `j → ∞`. -/
theorem tendsto_leftShiftL2_pow_norm (y₀ : SeqL2) :
    Tendsto (fun j : ℕ ↦ ‖(leftShiftL2 ^ j) y₀‖) atTop (𝓝 0) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htail : Tendsto (fun j : ℕ ↦ ∑' n : ℕ, ‖y₀ (n + j)‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun n ↦ ‖y₀ n‖ ^ (2 : ℝ)
  have hnorm (j : ℕ) :
      ‖(leftShiftL2 ^ j) y₀‖ = (∑' n : ℕ, ‖y₀ (n + j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [lp.norm_eq_tsum_rpow hp]
    simp only [ENNReal.toReal_ofNat, leftShiftLp_pow_apply]
  simp_rw [hnorm]
  have hcont : Continuous fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
    (hcont.tendsto 0).comp htail

/-- Forward-time norm bound `‖e^{tA} y₀‖ ≤ e^{(1 + λ)t} ‖y₀‖` for all `t ≥ 0` in `ℓ²`. -/
theorem norm_expOp_systemOp_apply_le_of_nonneg (lam : ℝ) (y₀ : SeqL2) {t : ℝ} (ht : 0 ≤ t) :
    ‖expOp (systemOp lam) t y₀‖ ≤ Real.exp ((1 + lam) * t) * ‖y₀‖ :=
  ((expOp (systemOp lam) t).le_opNorm y₀).trans
    (mul_le_mul_of_nonneg_right (norm_expOp_systemOpLp_le_of_nonneg 2 lam ht) (norm_nonneg y₀))

/-- Asymptotic decay `e^{tA} y₀ → 0` as `t → +∞` in `ℓ²` at the critical value `λ = -1`. -/
theorem tendsto_expOp_systemOp_neg_one (y₀ : SeqL2) :
    Tendsto (fun t : ℝ ↦ expOp (systemOp (-1)) t y₀) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hpow : Tendsto (fun j : ℕ ↦ ‖(leftShiftL2 ^ j) y₀‖) atTop (𝓝 0) :=
    tendsto_leftShiftL2_pow_norm y₀
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨N, hN⟩ := hpow (eps / 2) (half_pos heps)
  have hN_le : ∀ j : ℕ, N ≤ j → ‖(leftShiftL2 ^ j) y₀‖ ≤ eps / 2 := fun j hj ↦ by
    have h := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  let u : ℝ → ℕ → SeqL2 := fun t j ↦ (t ^ j / (Nat.factorial j : ℝ)) • ((leftShiftL2 ^ j) y₀)
  have hhasSum (t : ℝ) : HasSum (u t) (expOp leftShiftL2 t y₀) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • leftShiftL2)).mapL
      (ContinuousLinearMap.apply ℝ SeqL2 y₀)
    refine h0.congr_fun fun j ↦ ?_
    simp only [u, ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_pow,
      smul_smul, div_eq_mul_inv, mul_comm (t ^ j)]
  have hreal_exp (t : ℝ) :
      HasSum (fun m : ℕ ↦ t ^ m / (Nat.factorial m : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).congr_fun fun m ↦ by
      rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hfin_tendsto :
      Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range N, Real.exp (-t) * ‖u t j‖) atTop (𝓝 0) := by
    have hsum0 : ∑ _ ∈ Finset.range N, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← hsum0]
    refine tendsto_finsetSum (Finset.range N) fun j _ ↦ ?_
    have hterm : (fun t : ℝ ↦ Real.exp (-t) * ‖u t j‖) = fun t : ℝ ↦
        ((Nat.factorial j : ℝ)⁻¹ * ‖(leftShiftL2 ^ j) y₀‖) * |t ^ j * Real.exp (-t)| := by
      ext t
      simp only [u, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_mul,
        abs_of_pos (Real.exp_pos (-t))]
      ring
    rw [hterm]
    have htend : Tendsto (fun t : ℝ ↦ |t ^ j * Real.exp (-t)|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).abs
    simpa only [mul_zero] using htend.const_mul ((Nat.factorial j : ℝ)⁻¹ * ‖(leftShiftL2 ^ j) y₀‖)
  rw [Metric.tendsto_atTop] at hfin_tendsto
  obtain ⟨T₀, hT₀⟩ := hfin_tendsto (eps / 2) (half_pos heps)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hT₀_le : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hfin_lt : ∑ j ∈ Finset.range N, Real.exp (-t) * ‖u t j‖ < eps / 2 := by
    have hdist := hT₀ t hT₀_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))] at hdist
    exact hdist
  have hpow_le (j : ℕ) : ‖(leftShiftL2 ^ j) y₀‖ ≤ ‖y₀‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp]
      exact (leftShiftL2.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_leftShiftLp_le 2)).trans ih)
  have hsum_norm : Summable fun j : ℕ ↦ ‖u t j‖ := by
    refine ((hreal_exp t).summable.mul_left ‖y₀‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun j ↦ ?_
    simp only [u, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      abs_of_nonneg (pow_nonneg ht0 j)]
    rw [mul_comm ‖y₀‖]
    exact mul_le_mul_of_nonneg_left (hpow_le j)
      (div_nonneg (pow_nonneg ht0 j) (Nat.cast_nonneg _))
  have hsplit : expOp leftShiftL2 t y₀ =
      (∑ j ∈ Finset.range N, u t j) + ∑' k : ℕ, u t (k + N) := by
    rw [← (hhasSum t).tsum_eq, (hhasSum t).summable.sum_add_tsum_nat_add N]
  have htail_norm :
      ∑' k : ℕ, ‖u t (k + N)‖ ≤ (eps / 2) * Real.exp t := by
    have hsum_tail_shift : Summable fun k : ℕ ↦ ‖u t (k + N)‖ :=
      hsum_norm.comp_injective (add_left_injective N)
    have hsum_exp_shift :
        Summable fun k : ℕ ↦ (eps / 2) * (t ^ (k + N) / (Nat.factorial (k + N) : ℝ)) :=
      ((hreal_exp t).summable.comp_injective (add_left_injective N)).mul_left (eps / 2)
    have hle1 : ∑' k : ℕ, ‖u t (k + N)‖ ≤
        ∑' k : ℕ, (eps / 2) * (t ^ (k + N) / (Nat.factorial (k + N) : ℝ)) := by
      refine hsum_tail_shift.tsum_le_tsum (fun k ↦ ?_) hsum_exp_shift
      simp only [u, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast,
        abs_of_nonneg (pow_nonneg ht0 _)]
      rw [mul_comm (eps / 2)]
      exact mul_le_mul_of_nonneg_left (hN_le (k + N) (Nat.le_add_left N k))
        (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _))
    have hle2 : ∑' k : ℕ, (t ^ (k + N) / (Nat.factorial (k + N) : ℝ)) ≤ Real.exp t := by
      have hfull := (hreal_exp t).summable.sum_add_tsum_nat_add N
      rw [(hreal_exp t).tsum_eq] at hfull
      have hnn : 0 ≤ ∑ j ∈ Finset.range N, t ^ j / (Nat.factorial j : ℝ) :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg ht0 j) (Nat.cast_nonneg _)
      linarith
    calc ∑' k : ℕ, ‖u t (k + N)‖
        ≤ ∑' k : ℕ, (eps / 2) * (t ^ (k + N) / (Nat.factorial (k + N) : ℝ)) := hle1
      _ = (eps / 2) * ∑' k : ℕ, (t ^ (k + N) / (Nat.factorial (k + N) : ℝ)) := tsum_mul_left
      _ ≤ (eps / 2) * Real.exp t := mul_le_mul_of_nonneg_left hle2 (half_pos heps).le
  have hsys : expOp (systemOp (-1)) t y₀ = Real.exp (-t) • expOp leftShiftL2 t y₀ := by
    rw [expOp_systemOpLp 2 (-1) t, neg_one_mul, smul_apply]
  rw [dist_zero_right, hsys, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), hsplit]
  calc Real.exp (-t) * ‖(∑ j ∈ Finset.range N, u t j) + ∑' k : ℕ, u t (k + N)‖
      ≤ Real.exp (-t) * ((∑ j ∈ Finset.range N, ‖u t j‖) + ‖∑' k : ℕ, u t (k + N)‖) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sum_le _ _
    _ ≤ Real.exp (-t) * ((∑ j ∈ Finset.range N, ‖u t j‖) + ∑' k : ℕ, ‖u t (k + N)‖) := by
          gcongr
          exact norm_tsum_le_tsum_norm (hsum_norm.comp_injective (add_left_injective N))
    _ = (∑ j ∈ Finset.range N, Real.exp (-t) * ‖u t j‖) +
          Real.exp (-t) * ∑' k : ℕ, ‖u t (k + N)‖ := by
          rw [mul_add, Finset.mul_sum]
    _ ≤ (∑ j ∈ Finset.range N, Real.exp (-t) * ‖u t j‖) +
          Real.exp (-t) * ((eps / 2) * Real.exp t) := by
          gcongr
    _ = (∑ j ∈ Finset.range N, Real.exp (-t) * ‖u t j‖) + eps / 2 := by
          rw [← mul_assoc, mul_comm (Real.exp (-t)) (eps / 2), mul_assoc, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, mul_one]
    _ < eps / 2 + eps / 2 := by linarith
    _ = eps := add_halves eps

/-- Asymptotic decay `e^{tA} y₀ → 0` as `t → +∞` in `ℓ²` for every `λ ≤ -1`. -/
theorem tendsto_expOp_systemOp_of_le_neg_one {lam : ℝ} (hlam : lam ≤ -1) (y₀ : SeqL2) :
    Tendsto (fun t : ℝ ↦ expOp (systemOp lam) t y₀) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact tendsto_expOp_systemOp_neg_one y₀
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        norm_expOp_systemOp_apply_le_of_nonneg lam y₀ ht) ?_)
    have hneg : 1 + lam < 0 := by linarith
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((1 + lam) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    simpa only [zero_mul] using hexp.mul_const ‖y₀‖

/-! ### Section 4: Instability for `λ > -1` and Stability Characterization -/

/-- Geometric sequence `(1, θ, θ², …) ∈ ℓ²` for `0 ≤ θ < 1`. -/
@[expose] def thetaSeqL2 {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) : SeqL2 :=
  ⟨fun n : ℕ ↦ theta ^ n, memℓp_gen (by
    have hterm (n : ℕ) : ‖theta ^ n‖ ^ (2 : ℝ≥0∞).toReal = (theta ^ 2) ^ n := by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg htheta0 _), ← pow_mul, mul_comm n 2, pow_mul]
    simp_rw [hterm]
    exact summable_geometric_of_lt_one (sq_nonneg theta) (sq_lt_one_iff₀ htheta0 |>.mpr htheta1))⟩

/-- Pointwise evaluation of `thetaSeqL2`. -/
@[simp, grind =]
theorem thetaSeqL2_apply {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) (n : ℕ) :
    thetaSeqL2 htheta0 htheta1 n = theta ^ n := rfl

/-- The geometric vector `thetaSeqL2 htheta0 htheta1` is nonzero. -/
theorem thetaSeqL2_ne_zero {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) :
    thetaSeqL2 htheta0 htheta1 ≠ 0 := by
  intro h
  exact one_ne_zero (by
    simpa only [thetaSeqL2_apply, pow_zero, lp.coeFn_zero, Pi.zero_apply] using
      congrArg (fun x : SeqL2 ↦ x 0) h)

/-- `thetaSeqL2 htheta0 htheta1` is an eigenvector of `leftShiftL2` with eigenvalue `theta`. -/
theorem leftShiftL2_thetaSeqL2 {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) :
    leftShiftL2 (thetaSeqL2 htheta0 htheta1) = theta • thetaSeqL2 htheta0 htheta1 :=
  lp.ext <| funext fun n ↦ by
    rw [leftShiftLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, thetaSeqL2_apply,
      thetaSeqL2_apply, pow_succ']

/-- `e^{tE}` acts on `thetaSeqL2 htheta0 htheta1` by scaling by `e^{θt}`. -/
theorem expOp_leftShiftL2_thetaSeqL2 {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (t : ℝ) :
    expOp leftShiftL2 t (thetaSeqL2 htheta0 htheta1) =
      Real.exp (theta * t) • thetaSeqL2 htheta0 htheta1 := by
  have heig : (t • leftShiftL2) (thetaSeqL2 htheta0 htheta1) =
      (theta * t) • thetaSeqL2 htheta0 htheta1 := by
    rw [smul_apply, leftShiftL2_thetaSeqL2, smul_smul, mul_comm]
  rw [expOp_def, ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • leftShiftL2) heig,
    Real.exp_eq_exp_ℝ]

private lemma leftShiftL2_single_zero : leftShiftL2 (lp.single 2 0 (1 : ℝ)) = 0 :=
  lp.ext <| funext fun n ↦ by
    rw [leftShiftLp_apply, lp.coeFn_zero, Pi.zero_apply, lp.single_apply, Pi.single_apply]
    simp

/-- For `λ > -1`, the system in `ℓ²` is not globally asymptotically stable. -/
theorem not_isGloballyAsymptoticallyStable_of_neg_one_lt {lam : ℝ} (hlam : -1 < lam) :
    ¬ IsGloballyAsymptoticallyStable lam := by
  intro hgas
  by_cases hpos : 0 < lam
  · let y₀ : SeqL2 := lp.single 2 0 (1 : ℝ)
    have hexp0 (t : ℝ) : expOp leftShiftL2 t y₀ = y₀ := by
      rw [expOp_def]
      exact ContinuousLinearMap.exp_apply_of_apply_eq_zero
        (by rw [smul_apply, leftShiftL2_single_zero, smul_zero])
    have hnorm (t : ℝ) (ht : 0 ≤ t) : 1 ≤ ‖expOp (systemOp lam) t y₀‖ := by
      rw [expOp_systemOpLp 2 lam t, smul_apply, hexp0 t, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), lp.norm_single (by positivity), norm_one, mul_one]
      exact Real.one_le_exp (mul_nonneg hpos.le ht)
    have ht0 := tendsto_zero_iff_norm_tendsto_zero.mp (hgas y₀)
    have hcontra : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto ht0 (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnorm t ht)
    linarith
  · push Not at hpos
    let theta : ℝ := (1 - lam) / 2
    have htheta0 : 0 ≤ theta := by dsimp [theta]; linarith
    have htheta1 : theta < 1 := by dsimp [theta]; linarith
    let y₀ : SeqL2 := thetaSeqL2 htheta0 htheta1
    have hnorm_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr (thetaSeqL2_ne_zero htheta0 htheta1)
    have hgrowth : 0 < lam + theta := by dsimp [theta]; linarith
    have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖y₀‖ ≤ ‖expOp (systemOp lam) t y₀‖ := by
      have hexp : expOp (systemOp lam) t y₀ = Real.exp ((lam + theta) * t) • y₀ := by
        rw [expOp_systemOpLp 2 lam t, smul_apply, expOp_leftShiftL2_thetaSeqL2,
          smul_smul, ← Real.exp_add, add_mul]
      rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact le_mul_of_one_le_left hnorm_pos.le (Real.one_le_exp (mul_nonneg hgrowth.le ht))
    have ht0 := tendsto_zero_iff_norm_tendsto_zero.mp (hgas y₀)
    have hcontra : ‖y₀‖ ≤ 0 :=
      ge_of_tendsto ht0 (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnorm t ht)
    linarith

/-- Asymptotic stability in `ℓ²` implies global asymptotic stability in `ℓ²`. -/
theorem IsAsymptoticallyStableLp.isGloballyAsymptoticallyStable {lam : ℝ}
    (h : IsAsymptoticallyStableLp 2 lam) : IsGloballyAsymptoticallyStable lam := by
  obtain ⟨_, delta, hdelta, hattr⟩ := h
  intro y₀
  rcases eq_or_ne y₀ 0 with rfl | hy₀
  · simp
  · have hyn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    let z : SeqL2 := (delta / ‖y₀‖) • y₀
    have hz_norm : ‖z‖ ≤ delta := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hdelta hyn), div_mul_cancel₀ _ hyn.ne']
    have hz_tend := hattr z hz_norm
    have heq : (fun t : ℝ ↦ expOp (systemOp lam) t y₀) =
        fun t : ℝ ↦ (‖y₀‖ / delta) • expOp (systemOp lam) t z := by
      ext t
      rw [← map_smul, show (‖y₀‖ / delta) • z = y₀ by
        dsimp [z]; rw [smul_smul, div_mul_div_cancel₀ hdelta.ne', div_self hyn.ne', one_smul]]
    rw [heq]
    simpa only [smul_zero] using hz_tend.const_smul (‖y₀‖ / delta)

/-- The homogeneous system on `ℓ²` is globally asymptotically stable iff `λ ≤ -1`. -/
theorem isGloballyAsymptoticallyStable_iff (lam : ℝ) :
    IsGloballyAsymptoticallyStable lam ↔ lam ≤ -1 :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_isGloballyAsymptoticallyStable_of_neg_one_lt hlt h,
    fun hlam y₀ ↦ tendsto_expOp_systemOp_of_le_neg_one hlam y₀⟩

/-- The homogeneous system on `ℓ²` is asymptotically stable iff `λ ≤ -1`. -/
theorem isAsymptoticallyStable_iff (lam : ℝ) :
    IsAsymptoticallyStableLp 2 lam ↔ lam ≤ -1 := by
  refine ⟨fun h ↦ (isGloballyAsymptoticallyStable_iff lam).mp h.isGloballyAsymptoticallyStable,
    fun hlam ↦ ?_⟩
  refine ⟨fun eps heps ↦ ⟨eps, heps, fun y₀ hy₀ t ht ↦ ?_⟩,
    ⟨1, zero_lt_one, fun y₀ _ ↦ tendsto_expOp_systemOp_of_le_neg_one hlam y₀⟩⟩
  have h1lam : (1 + lam) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
  calc ‖expOp (systemOpLp 2 lam) t y₀‖
      ≤ Real.exp ((1 + lam) * t) * ‖y₀‖ := norm_expOp_systemOp_apply_le_of_nonneg lam y₀ ht
    _ ≤ 1 * eps := mul_le_mul (Real.exp_le_one_iff.mpr h1lam) hy₀ (norm_nonneg _) zero_le_one
    _ = eps := one_mul eps

/-! ### Section 5: Counterexample to the Negative-Time Bound (Erratum 1) -/

/-- For every `λ ∈ ℝ` and every negative time `t < 0`, there exists `y₀ ∈ ℓ²` such that
`e^{(1+λ)t} ‖y₀‖ < ‖e^{tA} y₀‖`. -/
theorem exists_norm_expOp_systemOp_gt_at_neg_time (lam : ℝ) {t : ℝ} (ht : t < 0) :
    ∃ y₀ : SeqL2, Real.exp ((1 + lam) * t) * ‖y₀‖ < ‖expOp (systemOp lam) t y₀‖ := by
  refine ⟨lp.single 2 0 (1 : ℝ), ?_⟩
  have hexp0 : expOp leftShiftL2 t (lp.single 2 0 (1 : ℝ)) = lp.single 2 0 (1 : ℝ) := by
    rw [expOp_def]
    exact ContinuousLinearMap.exp_apply_of_apply_eq_zero
      (by rw [smul_apply, leftShiftL2_single_zero, smul_zero])
  rw [expOp_systemOpLp 2 lam t, smul_apply, hexp0, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), lp.norm_single (by positivity), norm_one, mul_one,
    mul_one, Real.exp_lt_exp]
  linarith

/-! ### Section 6: Separation in `ℓ∞` at `λ = -1` (Remark 1) -/

/-- The constant-`1` sequence `(1, 1, 1, …) ∈ ℓ∞`. -/
@[expose] def allOnesLInfty : SeqLInfty :=
  ⟨fun _ : ℕ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

/-- Pointwise evaluation `allOnesLInfty n = 1`. -/
@[simp, grind =]
theorem allOnesLInfty_apply (n : ℕ) : allOnesLInfty n = 1 := rfl

/-- The `ℓ∞` norm of `allOnesLInfty` equals `1`. -/
theorem norm_allOnesLInfty : ‖allOnesLInfty‖ = 1 := by
  simp_rw [lp.norm_eq_ciSup, allOnesLInfty_apply, Real.norm_eq_abs, abs_one, ciSup_const]

/-- `allOnesLInfty` is fixed by `leftShiftLInfty`. -/
theorem leftShiftLInfty_allOnes : leftShiftLInfty allOnesLInfty = allOnesLInfty :=
  lp.ext <| funext fun n ↦ by rw [leftShiftLp_apply, allOnesLInfty_apply, allOnesLInfty_apply]

/-- `e^{tE} allOnesLInfty = e^t • allOnesLInfty` in `ℓ∞`. -/
theorem expOp_leftShiftLInfty_allOnes (t : ℝ) :
    expOp leftShiftLInfty t allOnesLInfty = Real.exp t • allOnesLInfty := by
  have heig : (t • leftShiftLInfty) allOnesLInfty = t • allOnesLInfty := by
    rw [smul_apply, leftShiftLInfty_allOnes]
  rw [expOp_def, ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • leftShiftLInfty) heig,
    Real.exp_eq_exp_ℝ]

/-- At `λ = -1`, `e^{tA}` fixes `allOnesLInfty` for every `t : ℝ`. -/
theorem expOp_systemOpLInfty_neg_one_allOnes (t : ℝ) :
    expOp (systemOpLInfty (-1)) t allOnesLInfty = allOnesLInfty := by
  rw [expOp_systemOpLp ⊤ (-1) t, smul_apply, expOp_leftShiftLInfty_allOnes,
    smul_smul, neg_one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- At `λ = -1`, the system in `ℓ∞` is Lyapunov stable. -/
theorem isLyapunovStable_systemOpLInfty_neg_one : IsLyapunovStableLp ⊤ (-1) := by
  intro eps heps
  refine ⟨eps, heps, fun y₀ hy₀ t ht ↦ ?_⟩
  have hle : ‖expOp (systemOpLInfty (-1)) t‖ ≤ 1 := by
    simpa only [add_neg_cancel, zero_mul, Real.exp_zero] using
      norm_expOp_systemOpLp_le_of_nonneg ⊤ (-1) ht
  calc ‖expOp (systemOpLInfty (-1)) t y₀‖
      ≤ ‖expOp (systemOpLInfty (-1)) t‖ * ‖y₀‖ := (expOp (systemOpLInfty (-1)) t).le_opNorm y₀
    _ ≤ 1 * eps := mul_le_mul hle hy₀ (norm_nonneg _) zero_le_one
    _ = eps := one_mul eps

/-- At `λ = -1`, the system in `ℓ∞` is not asymptotically stable. -/
theorem not_isAsymptoticallyStable_systemOpLInfty_neg_one :
    ¬ IsAsymptoticallyStableLp ⊤ (-1) := by
  rintro ⟨_, delta, hdelta, hattr⟩
  let y₀ : SeqLInfty := delta • allOnesLInfty
  have hy₀_norm : ‖y₀‖ = delta := by
    rw [norm_smul, Real.norm_of_nonneg hdelta.le, norm_allOnesLInfty, mul_one]
  have htend := hattr y₀ hy₀_norm.le
  have hconst : (fun t : ℝ ↦ expOp (systemOpLInfty (-1)) t y₀) = fun _ : ℝ ↦ y₀ := by
    ext t
    rw [map_smul, expOp_systemOpLInfty_neg_one_allOnes]
  rw [hconst] at htend
  have hy₀_zero : y₀ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  rw [hy₀_zero, norm_zero] at hy₀_norm
  linarith

end Papers.arxiv_2111_13045

end
