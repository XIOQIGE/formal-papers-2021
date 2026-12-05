module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_12332.NashEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning Dynamics, Stability Thresholds, and Bifurcations

Simultaneous Gradient Ascent (GA) and Best Response (BR) dynamical stability, flip-bifurcation
thresholds, explicit two-cycles, and asymmetric two-miner Best Response instability for
`arXiv:2106.12332v1` (*From Griefing to Stability in Blockchain Mining Economies* by Yun Kuen
Cheung, Stefanos Leonardos, Georgios Piliouras, and Shyam Sridhar), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2106_12332.gaCriticalStep`, `Papers.arxiv_2106_12332.gaSymmetricMap`,
  `Papers.arxiv_2106_12332.gradientAscentStep_symmetricAlloc`,
  `Papers.arxiv_2106_12332.hasDerivAt_gaSymmetricMap`,
  `Papers.arxiv_2106_12332.abs_deriv_gaSymmetricMap_lt_one_iff`,
  `Papers.arxiv_2106_12332.one_lt_abs_deriv_gaSymmetricMap_of_gt`,
  `Papers.arxiv_2106_12332.gaCriticalStep_lt_gaCriticalStep`,
  `Papers.arxiv_2106_12332.gaCriticalStep_two_one`,
  `Papers.arxiv_2106_12332.exists_ga_two_cycle_of_gt_critical`: symmetric Gradient Ascent
  critical step-size $\theta_{\mathrm{crit}}(n, c_0) = \frac{2(n - 1)}{n^2 c_0^2}$, linear
  stability characterization, benchmark values for $n \in \{2, 5, 10\}$, and an explicit rational
  2-cycle beyond $\theta_{\mathrm{crit}}$.
- `Papers.arxiv_2106_12332.brSymmetricMap`,
  `Papers.arxiv_2106_12332.bestResponseStep_symmetricAlloc`,
  `Papers.arxiv_2106_12332.brSymmetricMap_fixedPoint`,
  `Papers.arxiv_2106_12332.hasDerivAt_brSymmetricMap`,
  `Papers.arxiv_2106_12332.abs_deriv_brSymmetricMap_lt_one_iff`: symmetric Best Response scalar
  dynamics and proof that symmetric Best Response is linearly stable at $s^*$ iff $n < 4$
  (instability for all $n \ge 5$ even under homogeneous costs).
- `Papers.arxiv_2106_12332.brTwoMinerComposite`,
  `Papers.arxiv_2106_12332.hasDerivAt_brTwoMinerComposite`,
  `Papers.arxiv_2106_12332.abs_deriv_brTwoMinerComposite_lt_one_iff`: two-step Best Response
  composition for two asymmetric miners and exact flip-bifurcation threshold
  $(c_1 / c_0)^2 - 6(c_1 / c_0) + 1 = 0$.
-/

public section

open scoped Topology

namespace Papers.arxiv_2106_12332

variable {ι : Type*}

private lemma cast_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma cast_sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-! ### 1. Symmetric Gradient Ascent Linear-Stability Threshold and Two-Cycle -/

/-- Critical flip-bifurcation step-size
$\theta_{\mathrm{crit}}(n, c_0) = \frac{2(n - 1)}{n^2 c_0^2}$ for symmetric Gradient Ascent in an
$n$-miner homogeneous mining game. -/
noncomputable def gaCriticalStep (n : ℕ) (c₀ : ℝ) : ℝ :=
  2 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀ ^ 2)

theorem gaCriticalStep_def (n : ℕ) (c₀ : ℝ) :
    gaCriticalStep n c₀ = 2 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀ ^ 2) := by rfl

/-- Strict positivity of `gaCriticalStep n c₀` for $n \ge 2$ and $c_0 > 0$. -/
theorem gaCriticalStep_pos {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 < gaCriticalStep n c₀ := by
  rw [gaCriticalStep_def]
  exact div_pos (mul_pos two_pos (cast_sub_one_pos_of_two_le hn))
    (mul_pos (sq_pos_of_pos (cast_pos_of_two_le hn)) (sq_pos_of_pos hc₀))

/-- One-dimensional symmetric Gradient Ascent map
$g(s) = s + \theta \left(\frac{n - 1}{n^2 s} - c_0\right)$ governing homogeneous trajectories. -/
noncomputable def gaSymmetricMap (n : ℕ) (c₀ θ s : ℝ) : ℝ :=
  s + θ * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * s) - c₀)

theorem gaSymmetricMap_def (n : ℕ) (c₀ θ : ℝ) :
    gaSymmetricMap n c₀ θ = fun s ↦ s + θ * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * s) - c₀) := by rfl

@[simp]
theorem gaSymmetricMap_apply (n : ℕ) (c₀ θ s : ℝ) :
    gaSymmetricMap n c₀ θ s = s + θ * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * s) - c₀) := by rfl

/-- Equivariance of `gradientAscentStep` along symmetric profiles: homogeneous costs, step-sizes,
and positive efforts evolve according to the scalar map `gaSymmetricMap`. -/
theorem gradientAscentStep_symmetricAlloc [Fintype ι] [DecidableEq ι]
    (c₀ θ : ℝ) {s : ℝ} (hs : 0 < s) :
    gradientAscentStep (symmetricAlloc ι c₀) (symmetricAlloc ι θ) (symmetricAlloc ι s) =
      symmetricAlloc ι (gaSymmetricMap (Fintype.card ι) c₀ θ s) := by
  ext i
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hs_ne := hs.ne'
  rw [gradientAscentStep_def, symmetricAlloc_apply, symmetricAlloc_apply, symmetricAlloc_apply,
    symmetricAlloc_apply, otherAlloc_symmetricAlloc, totalAlloc_symmetricAlloc,
    gaSymmetricMap_apply]
  congr 2
  field_simp [hn_ne, hs_ne]

/-- The symmetric Nash equilibrium effort $s^* = \frac{n - 1}{n^2 c_0}$ is strictly positive and a
fixed point of `gaSymmetricMap`. -/
theorem gaSymmetricMap_fixedPoint {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) (θ : ℝ) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    0 < sStar ∧ gaSymmetricMap n c₀ θ sStar = sStar := by
  dsimp only
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  refine ⟨div_pos hn1_pos (mul_pos (sq_pos_of_pos hn_pos) hc₀), ?_⟩
  rw [gaSymmetricMap_apply]
  have hzero :
      ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀))) - c₀ = 0 := by
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [hzero, mul_zero, add_zero]

/-- Among positive efforts $s > 0$, $s^* = \frac{n - 1}{n^2 c_0}$ is the unique fixed point of
`gaSymmetricMap` for any nonzero learning rate $\theta \neq 0$. -/
theorem gaSymmetricMap_eq_self_iff {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} :
    (0 < s ∧ gaSymmetricMap n c₀ θ s = s) ↔ s = ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀) := by
  refine ⟨fun ⟨hs, hfp⟩ ↦ ?_, fun h ↦ h ▸ gaSymmetricMap_fixedPoint hn hc₀ θ⟩
  rw [gaSymmetricMap_apply] at hfp
  have hn_pos := cast_pos_of_two_le hn
  have hmul0 : θ * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * s) - c₀) = 0 := by linarith
  have hdiv_eq := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hθ)
  have hden_s : (n : ℝ) ^ 2 * s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn_pos.ne') hs.ne'
  have hden_c : (n : ℝ) ^ 2 * c₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn_pos.ne') hc₀.ne'
  have hlin : (n : ℝ) - 1 = c₀ * ((n : ℝ) ^ 2 * s) := (div_eq_iff hden_s).mp hdiv_eq
  rw [eq_div_iff hden_c]
  linarith

/-- Exact derivative $g'(s^*) = 1 - \frac{\theta n^2 c_0^2}{n - 1}$ of `gaSymmetricMap` at the
symmetric Nash equilibrium effort $s^* = \frac{n - 1}{n^2 c_0}$. -/
theorem hasDerivAt_gaSymmetricMap {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) (θ : ℝ) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    HasDerivAt (gaSymmetricMap n c₀ θ)
      (1 - θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1)) sStar := by
  intro sStar
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hsStar_pos : 0 < sStar := (gaSymmetricMap_fixedPoint hn hc₀ θ).1
  have hfun : gaSymmetricMap n c₀ θ =
      fun s ↦ s + θ * ((((n : ℝ) - 1) / (n : ℝ) ^ 2) * s⁻¹ - c₀) := by
    ext s; rw [gaSymmetricMap_apply, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hfun]
  have hd_inner := ((hasDerivAt_inv hsStar_pos.ne').const_mul
    (((n : ℝ) - 1) / (n : ℝ) ^ 2)).sub_const c₀
  have hd := (hasDerivAt_id sStar).add (hd_inner.const_mul θ)
  have hval : 1 + θ * ((((n : ℝ) - 1) / (n : ℝ) ^ 2) * (-(sStar ^ 2)⁻¹)) =
      1 - θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) := by
    dsimp [sStar]; field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']; ring
  rwa [hval] at hd

/-- Linear stability of the symmetric Gradient Ascent map at $s^*$: $|g'(s^*)| < 1$ holds if and
only if $0 < \theta < \theta_{\mathrm{crit}}(n, c_0)$. -/
theorem abs_deriv_gaSymmetricMap_lt_one_iff {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {θ : ℝ} :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    |deriv (gaSymmetricMap n c₀ θ) sStar| < 1 ↔ 0 < θ ∧ θ < gaCriticalStep n c₀ := by
  intro sStar
  rw [(hasDerivAt_gaSymmetricMap hn hc₀ θ).deriv, gaCriticalStep_def, abs_lt]
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hnc_pos : 0 < (n : ℝ) ^ 2 * c₀ ^ 2 := by positivity
  constructor
  · rintro ⟨hgt, hlt⟩
    have h1 : 0 < θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) := by linarith
    have h2 : θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) < 2 := by linarith
    rw [div_pos_iff_of_pos_right hn1_pos] at h1
    rw [div_lt_iff₀ hn1_pos] at h2
    exact ⟨by nlinarith, (lt_div_iff₀ hnc_pos).mpr (by linarith)⟩
  · rintro ⟨hθ_pos, hθ_lt⟩
    rw [lt_div_iff₀ hnc_pos] at hθ_lt
    have h1 : 0 < θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) :=
      (div_pos_iff_of_pos_right hn1_pos).mpr (by positivity)
    have h2 : θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) < 2 :=
      (div_lt_iff₀ hn1_pos).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Linear instability beyond the critical step-size: for
$\theta > \theta_{\mathrm{crit}}(n, c_0)$, $g'(s^*) < -1$ and hence $|g'(s^*)| > 1$. -/
theorem one_lt_abs_deriv_gaSymmetricMap_of_gt {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {θ : ℝ} (hθ : gaCriticalStep n c₀ < θ) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    1 < |deriv (gaSymmetricMap n c₀ θ) sStar| := by
  intro sStar
  rw [(hasDerivAt_gaSymmetricMap hn hc₀ θ).deriv]
  rw [gaCriticalStep_def] at hθ
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hnc_pos : 0 < (n : ℝ) ^ 2 * c₀ ^ 2 := by positivity
  rw [div_lt_iff₀ hnc_pos] at hθ
  have hgt2 : 2 < θ * (n : ℝ) ^ 2 * c₀ ^ 2 / ((n : ℝ) - 1) :=
    (lt_div_iff₀ hn1_pos).mpr (by linarith)
  rw [abs_of_neg (by linarith)]
  linarith

/-- Strict decrease of the critical step-size $\theta_{\mathrm{crit}}(n, c_0)$ in the number of
active miners $n$ for $2 \le m < n$, explaining why symmetric Gradient Ascent destabilizes at
increasingly smaller step-sizes as the network grows. -/
theorem gaCriticalStep_lt_gaCriticalStep {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    gaCriticalStep n c₀ < gaCriticalStep m c₀ := by
  rw [gaCriticalStep_def, gaCriticalStep_def]
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn_lt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpoly : ((m : ℝ) - 1) * (n : ℝ) ^ 2 - ((n : ℝ) - 1) * (m : ℝ) ^ 2 =
      ((n : ℝ) - (m : ℝ)) * (((m : ℝ) - 1) * ((n : ℝ) - 1) - 1) := by ring
  have hdiff_pos : 0 < ((m : ℝ) - 1) * (n : ℝ) ^ 2 - ((n : ℝ) - 1) * (m : ℝ) ^ 2 := by
    rw [hpoly]
    exact mul_pos (sub_pos.mpr hmn_lt) (by nlinarith)
  have hc_sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  nlinarith

/-- Exact critical step-sizes $\theta_{\mathrm{crit}}(n, 1)$ for $n \in \{2, 5, 10\}$ corresponding
to the bifurcation diagrams in Figure 1 ($1/2$, $8/25 = 0.32$, and $9/50 = 0.18$). -/
theorem gaCriticalStep_two_one :
    gaCriticalStep 2 1 = 1 / 2 ∧ gaCriticalStep 5 1 = 8 / 25 ∧ gaCriticalStep 10 1 = 9 / 50 := by
  simp only [gaCriticalStep_def]
  norm_num

/-- Explicit non-convergent rational two-cycle for simultaneous Gradient Ascent beyond
$\theta_{\mathrm{crit}}(2, 1) = 1 / 2$: at $\theta = 9 / 16$, iterating from $(3/8, 3/8)$
alternates strictly between $(3/8, 3/8)$ and $(3/16, 3/16)$ and never visits the Nash equilibrium
$(1/4, 1/4)$. -/
theorem exists_ga_two_cycle_of_gt_critical :
    let c := symmetricAlloc (Fin 2) 1
    let θ : ℝ := 9 / 16
    let step := gradientAscentStep c (symmetricAlloc (Fin 2) θ)
    let x₀ := symmetricAlloc (Fin 2) (3 / 8)
    let x₁ := symmetricAlloc (Fin 2) (3 / 16)
    gaCriticalStep 2 1 < θ ∧
      x₀ ≠ x₁ ∧
      (∀ k : ℕ, step^[2 * k] x₀ = x₀ ∧ step^[2 * k + 1] x₀ = x₁) ∧
      (∀ t : ℕ, step^[t] x₀ ≠ nashAlloc c) := by
  dsimp only
  have hstep₀ :
      gradientAscentStep (symmetricAlloc (Fin 2) 1) (symmetricAlloc (Fin 2) (9 / 16))
        (symmetricAlloc (Fin 2) (3 / 8)) = symmetricAlloc (Fin 2) (3 / 16) := by
    rw [gradientAscentStep_symmetricAlloc 1 (9 / 16) (by norm_num : (0 : ℝ) < 3 / 8),
      Fintype.card_fin, gaSymmetricMap_apply]
    congr 1; norm_num
  have hstep₁ :
      gradientAscentStep (symmetricAlloc (Fin 2) 1) (symmetricAlloc (Fin 2) (9 / 16))
        (symmetricAlloc (Fin 2) (3 / 16)) = symmetricAlloc (Fin 2) (3 / 8) := by
    rw [gradientAscentStep_symmetricAlloc 1 (9 / 16) (by norm_num : (0 : ℝ) < 3 / 16),
      Fintype.card_fin, gaSymmetricMap_apply]
    congr 1; norm_num
  have hcycle : ∀ k : ℕ,
      (gradientAscentStep (symmetricAlloc (Fin 2) 1) (symmetricAlloc (Fin 2) (9 / 16)))^[2 * k]
        (symmetricAlloc (Fin 2) (3 / 8)) = symmetricAlloc (Fin 2) (3 / 8) ∧
      (gradientAscentStep (symmetricAlloc (Fin 2) 1) (symmetricAlloc (Fin 2) (9 / 16)))^[2 * k + 1]
        (symmetricAlloc (Fin 2) (3 / 8)) = symmetricAlloc (Fin 2) (3 / 16) := by
    intro k
    induction k with
    | zero => simpa using hstep₀
    | succ k ih =>
      have heven :
          (gradientAscentStep (symmetricAlloc (Fin 2) 1)
            (symmetricAlloc (Fin 2) (9 / 16)))^[2 * (k + 1)]
            (symmetricAlloc (Fin 2) (3 / 8)) = symmetricAlloc (Fin 2) (3 / 8) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          ih.2, hstep₁]
      refine ⟨heven, ?_⟩
      rw [Function.iterate_succ_apply', heven, hstep₀]
  refine ⟨?_, ?_, hcycle, ?_⟩
  · rw [gaCriticalStep_def]; norm_num
  · intro h
    have h0 := congr_fun h 0
    simp only [symmetricAlloc_apply] at h0
    norm_num at h0
  · intro t h
    have h0 := congr_fun h 0
    rw [nashAlloc_symmetricAlloc (by decide : 2 ≤ Fintype.card (Fin 2)) zero_lt_one 0,
      Fintype.card_fin] at h0
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, (hcycle k).1, symmetricAlloc_apply] at h0
      norm_num at h0
    · rw [(hcycle k).2, symmetricAlloc_apply] at h0
      norm_num at h0

/-! ### 2. Best Response Linear Instability in Symmetric and Asymmetric Games -/

/-- One-dimensional symmetric Best Response map
$\beta(s) = \max\left(0, \sqrt{\frac{(n - 1) s}{c_0}} - (n - 1) s\right)$ governing homogeneous
Best Response trajectories. -/
noncomputable def brSymmetricMap (n : ℕ) (c₀ s : ℝ) : ℝ :=
  max 0 (Real.sqrt (((n : ℝ) - 1) * s / c₀) - ((n : ℝ) - 1) * s)

theorem brSymmetricMap_def (n : ℕ) (c₀ : ℝ) :
    brSymmetricMap n c₀ =
      fun s ↦ max 0 (Real.sqrt (((n : ℝ) - 1) * s / c₀) - ((n : ℝ) - 1) * s) := by rfl

@[simp]
theorem brSymmetricMap_apply (n : ℕ) (c₀ s : ℝ) :
    brSymmetricMap n c₀ s =
      max 0 (Real.sqrt (((n : ℝ) - 1) * s / c₀) - ((n : ℝ) - 1) * s) := by rfl

/-- Equivariance of `bestResponseStep` along symmetric profiles. -/
theorem bestResponseStep_symmetricAlloc [Fintype ι] [DecidableEq ι]
    (c₀ s : ℝ) :
    bestResponseStep (symmetricAlloc ι c₀) (symmetricAlloc ι s) =
      symmetricAlloc ι (brSymmetricMap (Fintype.card ι) c₀ s) := by
  ext i
  rw [bestResponseStep_def, rawBestResponseStep_def, symmetricAlloc_apply, symmetricAlloc_apply,
    otherAlloc_symmetricAlloc, brSymmetricMap_apply]

/-- The symmetric Nash equilibrium effort $s^* = \frac{n - 1}{n^2 c_0}$ is strictly positive and a
fixed point of `brSymmetricMap`. -/
theorem brSymmetricMap_fixedPoint {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    0 < sStar ∧ brSymmetricMap n c₀ sStar = sStar := by
  dsimp only
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hsStar_pos : 0 < ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀) :=
    div_pos hn1_pos (mul_pos (sq_pos_of_pos hn_pos) hc₀)
  refine ⟨hsStar_pos, ?_⟩
  rw [brSymmetricMap_apply]
  have harg :
      ((n : ℝ) - 1) * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)) / c₀ =
        (((n : ℝ) - 1) / ((n : ℝ) * c₀)) ^ 2 := by
    field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']
  rw [harg, Real.sqrt_sq (div_nonneg hn1_pos.le (mul_nonneg hn_pos.le hc₀.le))]
  have hsub :
      ((n : ℝ) - 1) / ((n : ℝ) * c₀) - ((n : ℝ) - 1) * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)) =
        ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']; ring
  rw [hsub]
  exact max_eq_right hsStar_pos.le

/-- Exact derivative $\beta'(s^*) = 1 - n / 2$ of `brSymmetricMap` at the symmetric Nash
equilibrium effort $s^* = \frac{n - 1}{n^2 c_0}$. -/
theorem hasDerivAt_brSymmetricMap {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    HasDerivAt (brSymmetricMap n c₀) (1 - (n : ℝ) / 2) sStar := by
  intro sStar
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hsStar_pos : 0 < sStar := (brSymmetricMap_fixedPoint hn hc₀).1
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (((n : ℝ) - 1) * s / c₀) - ((n : ℝ) - 1) * s
  have hg_val : g sStar = sStar := by
    have harg : ((n : ℝ) - 1) * sStar / c₀ = (((n : ℝ) - 1) / ((n : ℝ) * c₀)) ^ 2 := by
      dsimp [sStar]; field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']
    dsimp [g]
    rw [harg, Real.sqrt_sq (div_nonneg hn1_pos.le (mul_nonneg hn_pos.le hc₀.le))]
    dsimp [sStar]; field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']; ring
  have hg_cont : Continuous g :=
    (((continuous_const.mul continuous_id).div_const c₀).sqrt).sub
      (continuous_const.mul continuous_id)
  have hev : brSymmetricMap n c₀ =ᶠ[𝓝 sStar] g := by
    have hpos_ev : ∀ᶠ s in 𝓝 sStar, 0 < g s :=
      hg_cont.continuousAt.eventually (by rw [hg_val]; exact lt_mem_nhds hsStar_pos)
    filter_upwards [hpos_ev] with s hs
    rw [brSymmetricMap_apply, max_eq_right hs.le]
  have hu_pos : 0 < ((n : ℝ) - 1) * sStar / c₀ :=
    div_pos (mul_pos hn1_pos hsStar_pos) hc₀
  have hd_u : HasDerivAt (fun s ↦ ((n : ℝ) - 1) * s / c₀) (((n : ℝ) - 1) / c₀) sStar := by
    simpa [mul_div_assoc] using ((hasDerivAt_id sStar).const_mul ((n : ℝ) - 1)).div_const c₀
  have hd_g : HasDerivAt g
      ((((n : ℝ) - 1) / c₀) / (2 * Real.sqrt (((n : ℝ) - 1) * sStar / c₀)) -
        ((n : ℝ) - 1)) sStar :=
    (hd_u.sqrt hu_pos.ne').sub (by simpa using (hasDerivAt_id sStar).const_mul ((n : ℝ) - 1))
  have hsqrt_val : Real.sqrt (((n : ℝ) - 1) * sStar / c₀) = ((n : ℝ) - 1) / ((n : ℝ) * c₀) := by
    have harg : ((n : ℝ) - 1) * sStar / c₀ = (((n : ℝ) - 1) / ((n : ℝ) * c₀)) ^ 2 := by
      dsimp [sStar]; field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']
    rw [harg, Real.sqrt_sq (div_nonneg hn1_pos.le (mul_nonneg hn_pos.le hc₀.le))]
  have hval :
      (((n : ℝ) - 1) / c₀) / (2 * Real.sqrt (((n : ℝ) - 1) * sStar / c₀)) - ((n : ℝ) - 1) =
        1 - (n : ℝ) / 2 := by
    rw [hsqrt_val]; field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']; ring
  rw [hval] at hd_g
  exact hd_g.congr_of_eventuallyEq hev

/-- Linear stability of symmetric Best Response at $s^*$: $|\beta'(s^*)| < 1$ holds if and only
if $n < 4$, showing that for $n \ge 5$ symmetric Best Response is linearly unstable even under
zero cost asymmetry. -/
theorem abs_deriv_brSymmetricMap_lt_one_iff {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let sStar := ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * c₀)
    |deriv (brSymmetricMap n c₀) sStar| < 1 ↔ n < 4 := by
  intro sStar
  rw [(hasDerivAt_brSymmetricMap hn hc₀).deriv, abs_lt]
  have hn_pos := cast_pos_of_two_le hn
  constructor
  · rintro ⟨hgt, _⟩
    have hn_lt : (n : ℝ) < (4 : ℕ) := by push_cast; linarith
    exact_mod_cast hn_lt
  · intro hn4
    have hn_lt : (n : ℝ) < 4 := by exact_mod_cast hn4
    exact ⟨by linarith, by linarith⟩

/-- Two-step Best Response composition for two asymmetric miners with unit costs $c_0, c_1 > 0$. -/
noncomputable def brTwoMinerComposite (c₀ c₁ x₀ : ℝ) : ℝ :=
  max 0 (Real.sqrt (max 0 (Real.sqrt (x₀ / c₁) - x₀) / c₀) -
    max 0 (Real.sqrt (x₀ / c₁) - x₀))

theorem brTwoMinerComposite_def (c₀ c₁ : ℝ) :
    brTwoMinerComposite c₀ c₁ =
      fun x₀ ↦ max 0 (Real.sqrt (max 0 (Real.sqrt (x₀ / c₁) - x₀) / c₀) -
        max 0 (Real.sqrt (x₀ / c₁) - x₀)) := by rfl

@[simp]
theorem brTwoMinerComposite_apply (c₀ c₁ x₀ : ℝ) :
    brTwoMinerComposite c₀ c₁ x₀ =
      max 0 (Real.sqrt (max 0 (Real.sqrt (x₀ / c₁) - x₀) / c₀) -
        max 0 (Real.sqrt (x₀ / c₁) - x₀)) := by rfl

/-- Exact derivative of the two-miner Best Response composition at the Nash equilibrium effort
$x_0^* = \frac{c_1}{(c_0 + c_1)^2}$:
$(\beta_0 \circ \beta_1)'(x_0^*) = -\frac{(c_1 / c_0 - 1)^2}{4 (c_1 / c_0)}$. -/
theorem hasDerivAt_brTwoMinerComposite {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    let x₀Star := c₁ / (c₀ + c₁) ^ 2
    HasDerivAt (brTwoMinerComposite c₀ c₁)
      (-((c₁ / c₀ - 1) ^ 2) / (4 * (c₁ / c₀))) x₀Star := by
  intro x₀Star
  have hc01 : 0 < c₀ + c₁ := by linarith
  let x₁Star := c₀ / (c₀ + c₁) ^ 2
  have hx₀_pos : 0 < x₀Star := div_pos hc₁ (sq_pos_of_pos hc01)
  have hx₁_pos : 0 < x₁Star := div_pos hc₀ (sq_pos_of_pos hc01)
  let f₁ : ℝ → ℝ := fun x ↦ Real.sqrt (x / c₁) - x
  let f₀ : ℝ → ℝ := fun y ↦ Real.sqrt (y / c₀) - y
  have hsqrt₁ : Real.sqrt (x₀Star / c₁) = 1 / (c₀ + c₁) := by
    have harg : x₀Star / c₁ = (1 / (c₀ + c₁)) ^ 2 := by
      dsimp [x₀Star]; field_simp [hc₁.ne', hc01.ne']
    rw [harg, Real.sqrt_sq (one_div_nonneg.mpr hc01.le)]
  have hsqrt₀ : Real.sqrt (x₁Star / c₀) = 1 / (c₀ + c₁) := by
    have harg : x₁Star / c₀ = (1 / (c₀ + c₁)) ^ 2 := by
      dsimp [x₁Star]; field_simp [hc₀.ne', hc01.ne']
    rw [harg, Real.sqrt_sq (one_div_nonneg.mpr hc01.le)]
  have hf₁_val : f₁ x₀Star = x₁Star := by
    dsimp [f₁]; rw [hsqrt₁]; dsimp [x₀Star, x₁Star]; field_simp [hc01.ne']; ring
  have hf₀_val : f₀ x₁Star = x₀Star := by
    dsimp [f₀]; rw [hsqrt₀]; dsimp [x₀Star, x₁Star]; field_simp [hc01.ne']; ring
  have hf₁_cont : Continuous f₁ := ((continuous_id.div_const c₁).sqrt).sub continuous_id
  have hf₀_cont : Continuous f₀ := ((continuous_id.div_const c₀).sqrt).sub continuous_id
  have hev : brTwoMinerComposite c₀ c₁ =ᶠ[𝓝 x₀Star] f₀ ∘ f₁ := by
    have hev₁ : ∀ᶠ x in 𝓝 x₀Star, 0 < f₁ x :=
      hf₁_cont.continuousAt.eventually (by rw [hf₁_val]; exact lt_mem_nhds hx₁_pos)
    have hev₀ : ∀ᶠ x in 𝓝 x₀Star, 0 < f₀ (f₁ x) :=
      (hf₀_cont.comp hf₁_cont).continuousAt.eventually
        (by dsimp [Function.comp]; rw [hf₁_val, hf₀_val]; exact lt_mem_nhds hx₀_pos)
    filter_upwards [hev₁, hev₀] with x hx₁ hx₀
    rw [brTwoMinerComposite_apply]
    change max 0 (f₀ (max 0 (f₁ x))) = f₀ (f₁ x)
    rw [max_eq_right hx₁.le, max_eq_right hx₀.le]
  have hd₁ : HasDerivAt f₁ ((1 / c₁) / (2 * Real.sqrt (x₀Star / c₁)) - 1) x₀Star :=
    (((hasDerivAt_id x₀Star).div_const c₁).sqrt (div_pos hx₀_pos hc₁).ne').sub
      (hasDerivAt_id x₀Star)
  have hd₀ : HasDerivAt f₀ ((1 / c₀) / (2 * Real.sqrt (x₁Star / c₀)) - 1) (f₁ x₀Star) := by
    rw [hf₁_val]
    exact (((hasDerivAt_id x₁Star).div_const c₀).sqrt (div_pos hx₁_pos hc₀).ne').sub
      (hasDerivAt_id x₁Star)
  have hd_comp := hd₀.comp x₀Star hd₁
  have hval :
      ((1 / c₀) / (2 * Real.sqrt (x₁Star / c₀)) - 1) *
        ((1 / c₁) / (2 * Real.sqrt (x₀Star / c₁)) - 1) =
        -((c₁ / c₀ - 1) ^ 2) / (4 * (c₁ / c₀)) := by
    rw [hsqrt₀, hsqrt₁]
    field_simp [hc₀.ne', hc₁.ne', hc01.ne']
    ring
  rw [hval] at hd_comp
  exact hd_comp.congr_of_eventuallyEq hev

/-- Exact flip-bifurcation stability threshold for two asymmetric miners under Best Response:
$|(\beta_0 \circ \beta_1)'(x_0^*)| < 1$ holds if and only if
$(c_1 / c_0)^2 - 6(c_1 / c_0) + 1 < 0$ (i.e., $3 - 2\sqrt{2} < c_1 / c_0 < 3 + 2\sqrt{2}$). -/
theorem abs_deriv_brTwoMinerComposite_lt_one_iff {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    let x₀Star := c₁ / (c₀ + c₁) ^ 2
    |deriv (brTwoMinerComposite c₀ c₁) x₀Star| < 1 ↔
      (c₁ / c₀) ^ 2 - 6 * (c₁ / c₀) + 1 < 0 := by
  intro x₀Star
  rw [(hasDerivAt_brTwoMinerComposite hc₀ hc₁).deriv]
  set r := c₁ / c₀
  have hr_pos : 0 < r := div_pos hc₁ hc₀
  have hnonpos : -((r - 1) ^ 2) / (4 * r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [abs_of_nonpos hnonpos, neg_div, neg_neg, div_lt_one (by positivity), ← sub_lt_zero]
  have hring : (r - 1) ^ 2 - 4 * r = r ^ 2 - 6 * r + 1 := by ring
  rw [hring]

end Papers.arxiv_2106_12332
