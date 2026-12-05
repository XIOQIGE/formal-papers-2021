module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2111_01594.DriftBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Mean-Field ODE Flow, Simplex Invariance, Backward Transport, and Variational Equations

Construction and analysis of the smooth mean-field ODE flow $\boldsymbol{\phi}^{(n)}(\mathbf{x}, t)$
(`HeterogeneousPopulation.meanFieldFlow`) for Allmeier and Gast (`arXiv:2111.01594v1`), proved under
standard Lean axioms via a smooth compactly supported box cutoff (`coordCutoff`, `boxCutoff`,
`HeterogeneousPopulation.cutoffDrift`) equal to `M.drift` on $[-2, 2]^{n \times |\mathcal{S}|}$.

## Main declarations

* `coordCutoff`, `boxCutoff`, `HeterogeneousPopulation.cutoffDrift`: smooth plateau extension of
  `M.drift` equal to `M.drift` on `[-2, 2]^{n × |S|}` and vanishing outside `(-3, 3)^{n × |S|}`.
* `HeterogeneousPopulation.meanFieldFlow`, `meanFieldFlow_zero`, `meanFieldFlow_add_cutoff`,
  `contDiff_meanFieldFlow`, `contDiff_meanFieldFlow_uncurry`: global flow, semigroup law, and
  spatial and joint space-time `C^∞` smoothness.
* `HeterogeneousPopulation.meanFieldFlow_mem_simplexHull`, `hasDerivAt_meanFieldFlow`,
  `eq_meanFieldFlow_of_hasDerivAt`, `exists_ball_cutoffDrift_eq_drift`: forward invariance of
  `simplexHull n S` on `[0, ∞)`, exact polynomial ODE, uniqueness, and uniform ball agreement.
* `HeterogeneousPopulation.hasDerivAt_comp_meanFieldFlow`, `hasDerivAt_comp_meanFieldFlow_sub`,
  `hasDerivAt_meanFieldFlow_backward`: backward transport identities (Lemma 6.1, Footnote 3).
* `HeterogeneousPopulation.hasDerivAt_iteratedCoordPartial_meanFieldFlow` and explicit orders 1–4
  `hasDerivAt_coordPartial*_meanFieldFlow`: spatial variational ODEs (Appendix E.1, Lemma E.1).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Smooth Compactly Supported Cutoff Extension of `drift` -/

/-- One-dimensional smooth plateau cutoff equal to `1` on `[-2, 2]`, valued in `[0, 1]`, and `0`
outside `(-3, 3)`. -/
def coordCutoff (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 3) * Real.smoothTransition (3 - u)

theorem coordCutoff_def (u : ℝ) :
    coordCutoff u = Real.smoothTransition (u + 3) * Real.smoothTransition (3 - u) := rfl

theorem contDiff_coordCutoff : ContDiff ℝ ∞ coordCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem coordCutoff_nonneg (u : ℝ) : 0 ≤ coordCutoff u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem coordCutoff_le_one (u : ℝ) : coordCutoff u ≤ 1 := by
  rw [coordCutoff_def]
  nlinarith [Real.smoothTransition.le_one (u + 3), Real.smoothTransition.le_one (3 - u),
    Real.smoothTransition.nonneg (u + 3), Real.smoothTransition.nonneg (3 - u)]

theorem coordCutoff_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 2) : coordCutoff u = 1 := by
  rcases abs_le.mp hu with ⟨h1, h2⟩
  rw [coordCutoff_def, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem coordCutoff_eq_zero_of_le_abs {u : ℝ} (hu : 3 ≤ |u|) : coordCutoff u = 0 := by
  rcases le_abs.mp hu with h1 | h2
  · rw [coordCutoff_def, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - u ≤ 0), mul_zero]
  · rw [coordCutoff_def, Real.smoothTransition.zero_of_nonpos (by linarith : u + 3 ≤ 0), zero_mul]

/-- Product-box smooth plateau cutoff on `Fin n × S → ℝ` equal to `1` on `[-2, 2]^{n × |S|}` and
vanishing outside `(-3, 3)^{n × |S|}`. -/
def boxCutoff {n : ℕ} {S : Type*} [Fintype S] (x : Fin n × S → ℝ) : ℝ :=
  ∏ p : Fin n × S, coordCutoff (x p)

theorem boxCutoff_def {n : ℕ} {S : Type*} [Fintype S] (x : Fin n × S → ℝ) :
    boxCutoff x = ∏ p : Fin n × S, coordCutoff (x p) := rfl

theorem contDiff_boxCutoff {n : ℕ} {S : Type*} [Fintype S] :
    ContDiff ℝ ∞ (boxCutoff (n := n) (S := S)) :=
  contDiff_prod fun p _ ↦ contDiff_coordCutoff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) p)

theorem boxCutoff_nonneg {n : ℕ} {S : Type*} [Fintype S] (x : Fin n × S → ℝ) : 0 ≤ boxCutoff x :=
  Finset.prod_nonneg fun p _ ↦ coordCutoff_nonneg (x p)

theorem boxCutoff_le_one {n : ℕ} {S : Type*} [Fintype S] (x : Fin n × S → ℝ) : boxCutoff x ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ ↦ coordCutoff_nonneg (x p)) fun p _ ↦ coordCutoff_le_one (x p)

theorem boxCutoff_eq_one {n : ℕ} {S : Type*} [Fintype S] {x : Fin n × S → ℝ} (hx : ∀ p, |x p| ≤ 2) :
    boxCutoff x = 1 := Finset.prod_eq_one fun p _ ↦ coordCutoff_eq_one_of_abs_le (hx p)

theorem boxCutoff_eq_zero_of_lt_norm {n : ℕ} {S : Type*} [Fintype S] {x : Fin n × S → ℝ}
    (hx : 3 < ‖x‖) : boxCutoff x = 0 := by
  by_contra hne
  refine hx.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_)
  by_contra hp
  exact hne (Finset.prod_eq_zero (Finset.mem_univ p)
    (coordCutoff_eq_zero_of_le_abs (not_le.mp hp).le))

private theorem hasDerivAt_min_zero_sq (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (min r 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hp := (hasDerivAt_id' u).fun_pow 2
    rw [show ((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1 = 2 * u by push_cast; ring] at hp
    rw [min_eq_left hu.le]
    exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem (gt_mem_nhds hu) fun r hr ↦ by
      dsimp only; rw [min_eq_left (le_of_lt hr)])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun t ↦ ?_)
      ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, min_self, sq, zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv]
    rcases le_total t 0 with ht | ht
    · rw [min_eq_left ht]
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]
    · simp [min_eq_right ht]
  · rw [min_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (lt_mem_nhds hu) fun r hr ↦ by simp [min_eq_right hr.le])

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Smooth compactly supported extension of `M.drift` obtained by multiplying by `boxCutoff`. -/
def cutoffDrift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) : Fin n × S → ℝ :=
  boxCutoff x • M.drift x

theorem cutoffDrift_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) :
    M.cutoffDrift x = boxCutoff x • M.drift x := rfl

@[simp, grind =] theorem cutoffDrift_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (p : Fin n × S) :
    M.cutoffDrift x p = boxCutoff x * M.drift x p := rfl

theorem contDiff_cutoffDrift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) : ContDiff ℝ ∞ M.cutoffDrift :=
  contDiff_boxCutoff.smul M.contDiff_drift

theorem cutoffDrift_eq_drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : ∀ p, |x p| ≤ 2) :
    M.cutoffDrift x = M.drift x := by rw [cutoffDrift_def, boxCutoff_eq_one hx, one_smul]

theorem cutoffDrift_eq_drift_of_mem_simplexHull [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    M.cutoffDrift x = M.drift x :=
  M.cutoffDrift_eq_drift fun p ↦ (abs_apply_le_one_of_mem_simplexHull hx p).trans (by norm_num)

theorem cutoffDrift_eq_zero_of_lt_norm [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : 3 < ‖x‖) :
    M.cutoffDrift x = 0 := by rw [cutoffDrift_def, boxCutoff_eq_zero_of_lt_norm hx, zero_smul]

theorem sum_cutoffDrift_state_eq_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (k : Fin n) :
    ∑ s : S, M.cutoffDrift x (k, s) = 0 := by
  simp_rw [cutoffDrift_apply, ← Finset.mul_sum, M.sum_drift_state_eq_zero, mul_zero]

theorem cutoffDrift_nonneg_of_coord_eq_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : ∀ p, 0 ≤ x p)
    {k : Fin n} {s₀ : S} (hx0 : x (k, s₀) = 0) : 0 ≤ M.cutoffDrift x (k, s₀) :=
  mul_nonneg (boxCutoff_nonneg x) (M.drift_nonneg_of_coord_eq_zero hx hx0)

/-- Uniform global operator-norm bound on `fderiv ℝ M.cutoffDrift`. -/
theorem exists_norm_fderiv_cutoffDrift_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ M.cutoffDrift x‖ ≤ K := by
  have hcont : Continuous (fderiv ℝ M.cutoffDrift) :=
    (M.contDiff_cutoffDrift.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n × S → ℝ) 4).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 4
  · exact (hC x (by simpa using hx)).trans (le_max_left C 0)
  · push Not at hx
    have hzero : M.cutoffDrift =ᶠ[𝓝 x] fun _ ↦ (0 : Fin n × S → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (by linarith : 3 < ‖x‖)] with y hy using M.cutoffDrift_eq_zero_of_lt_norm hy
    rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right C 0

/-- Global Lipschitz continuity of `M.cutoffDrift`. -/
theorem exists_lipschitz_cutoffDrift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖M.cutoffDrift x - M.cutoffDrift y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := M.exists_norm_fderiv_cutoffDrift_le
  refine ⟨K, hK0, fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ M.contDiff_cutoffDrift.differentiable (by simp) z)
    (fun z _ ↦ hK z) (mem_univ y) (mem_univ x)⟩

/-! ### 2. Global Smooth Flow `meanFieldFlow` and Space-Time `C^∞` Regularity -/

/-- Mean-field ODE flow $\boldsymbol{\phi}^{(n)}(\mathbf{x}, t) \in
\mathbb{R}^{n \times |\mathcal{S}|}$ starting at initial state `x` at time `0`, defined globally via
`ODE.nonautFlowGlobal` on `M.cutoffDrift` and agreeing with the polynomial ODE
$\frac{d}{dt} \boldsymbol{\phi}^{(n)}(\mathbf{x}, t) =
f^{(n)}(\boldsymbol{\phi}^{(n)}(\mathbf{x}, t))$ for all `x ∈ simplexHull n S` and `0 ≤ t`
(Section 4.1, `draft.tex:477`). -/
def meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) : Fin n × S → ℝ :=
  ODE.nonautFlowGlobal (fun _ ↦ M.cutoffDrift) 0 x t

/-- Definitional expansion of `meanFieldFlow`. -/
theorem meanFieldFlow_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    M.meanFieldFlow x t = ODE.nonautFlowGlobal (fun _ ↦ M.cutoffDrift) 0 x t := rfl

@[simp, grind =] theorem meanFieldFlow_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) :
    M.meanFieldFlow x 0 = x :=
  ODE.nonautFlowGlobal_init (fun _ ↦ M.cutoffDrift) 0 x

private theorem continuous_uncurry_cutoffDrift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    Continuous (uncurry fun _ : ℝ ↦ M.cutoffDrift) :=
  M.contDiff_cutoffDrift.continuous.comp continuous_snd

private theorem meanFieldFlow_eq_nonautFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {a b t : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (ht : t ∈ Icc a b) (x : Fin n × S → ℝ) :
    M.meanFieldFlow x t = ODE.nonautFlow (fun _ ↦ M.cutoffDrift) a b 0 x t := by
  obtain ⟨K, _, hK⟩ := M.exists_lipschitz_cutoffDrift
  exact ODE.nonautFlowGlobal_eq_nonautFlow h0 ht
    M.continuous_uncurry_cutoffDrift.continuousOn (fun _ _ ↦ hK) x

/-- Time derivative of `M.meanFieldFlow` on all of `ℝ` with respect to `M.cutoffDrift`. -/
theorem hasDerivAt_meanFieldFlow_cutoff [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    HasDerivAt (M.meanFieldFlow x) (M.cutoffDrift (M.meanFieldFlow x t)) t := by
  obtain ⟨K, _, hK⟩ := M.exists_lipschitz_cutoffDrift
  exact ODE.hasDerivAt_nonautFlowGlobal M.continuous_uncurry_cutoffDrift
    (fun _ ↦ hK) 0 x t

/-- Coordinatewise time derivative of `t ↦ M.meanFieldFlow x t p` under `M.cutoffDrift`. -/
theorem hasDerivAt_meanFieldFlow_cutoff_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) (p : Fin n × S) :
    HasDerivAt (fun r ↦ M.meanFieldFlow x r p) (M.cutoffDrift (M.meanFieldFlow x t) p) t := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × S ↦ ℝ) p
  exact proj.hasFDerivAt.comp_hasDerivAt t (M.hasDerivAt_meanFieldFlow_cutoff x t)

/-- Autonomous semigroup (cocycle) identity `φ(φ(x, s), t) = φ(x, s + t)` for all `s, t : ℝ`. -/
theorem meanFieldFlow_add_cutoff [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (s t : ℝ) :
    M.meanFieldFlow (M.meanFieldFlow x s) t = M.meanFieldFlow x (s + t) := by
  obtain ⟨K, _, hK⟩ := M.exists_lipschitz_cutoffDrift
  symm
  refine ODE.eq_nonautFlowGlobal_of_hasDerivAt M.continuous_uncurry_cutoffDrift
    (fun _ ↦ hK) (γ := fun u ↦ M.meanFieldFlow x (s + u)) (by simp) (fun u ↦ ?_) t
  have hshift : HasDerivAt (fun r : ℝ ↦ s + r) 1 u := by
    simpa using (hasDerivAt_id' u).const_add s
  have hcomp := HasDerivAt.scomp u (M.hasDerivAt_meanFieldFlow_cutoff x (s + u)) hshift
  rw [one_smul] at hcomp
  exact hcomp

/-- Global exponential Lipschitz bound with respect to initial state. -/
theorem exists_lipschitz_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x y : Fin n × S → ℝ) (t : ℝ),
      ‖M.meanFieldFlow x t - M.meanFieldFlow y t‖ ≤ Real.exp (K * |t|) * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := M.exists_lipschitz_cutoffDrift
  refine ⟨K, hK0, fun x y t ↦ ?_⟩
  let a := min (0 : ℝ) t
  let b := max (0 : ℝ) t
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  rw [M.meanFieldFlow_eq_nonautFlow h0 ht x, M.meanFieldFlow_eq_nonautFlow h0 ht y, ← dist_eq_norm]
  have hd := ODE.dist_nonautFlow_self_le h0 ht
    M.continuous_uncurry_cutoffDrift.continuousOn (fun _ _ ↦ hK) x y
  rw [sub_zero, dist_eq_norm, mul_comm] at hd
  exact hd

/-- Joint space-time `C^∞` smoothness of `(x, t) ↦ M.meanFieldFlow x t` on
`(Fin n × S → ℝ) × ℝ` (via time-rescaled compactly supported suspension on `[0, 1]`). -/
theorem contDiff_meanFieldFlow_uncurry [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ M.meanFieldFlow p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨x₀, t₀⟩
  let R : ℝ := |t₀| + 4
  have hR4 : 4 ≤ R := by dsimp [R]; linarith [abs_nonneg t₀]
  let χ : ℝ → ℝ := fun r ↦ Real.smoothTransition (R + 1 - r) * Real.smoothTransition (r + R + 1)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const))
  let H : (Fin n × S → ℝ) × ℝ → (Fin n × S → ℝ) × ℝ :=
    fun q ↦ ((χ q.2 * q.2) • M.cutoffDrift q.1, 0)
  have hH_smooth : ContDiff ℝ ∞ H :=
    (((hχ_smooth.comp contDiff_snd).mul contDiff_snd).smul
      (M.contDiff_cutoffDrift.comp contDiff_fst)).prodMk contDiff_const
  have hH_supp : ∀ q, R + 2 < ‖q‖ → H q = 0 := fun q hq ↦ by
    rw [Prod.norm_def, lt_max_iff] at hq
    rcases hq with h1 | h2
    · simp [H, M.cutoffDrift_eq_zero_of_lt_norm (by linarith : 3 < ‖q.1‖)]
    · have h2' : R + 2 < |q.2| := by simpa [Real.norm_eq_abs] using h2
      have hχ0 : χ q.2 = 0 := by
        rcases lt_abs.mp h2' with hpos | hneg
        · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : R + 1 - q.2 ≤ 0)]
        · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : q.2 + R + 1 ≤ 0)]
      simp [H, hχ0]
  have hH_fderiv_cont : Continuous (fderiv ℝ H) :=
    (hH_smooth.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : (Fin n × S → ℝ) × ℝ) (R + 3)).exists_bound_of_continuousOn
      hH_fderiv_cont.continuousOn
  let L : ℝ := max B 0
  have hH_deriv : ∀ q, ‖fderiv ℝ H q‖ ≤ L := fun q ↦ by
    by_cases hq : ‖q‖ ≤ R + 3
    · exact (hB q (by simpa using hq)).trans (le_max_left B 0)
    · push Not at hq
      have hzero : H =ᶠ[𝓝 q] fun _ ↦ (0 : (Fin n × S → ℝ) × ℝ) := by
        have hopen : IsOpen {z : (Fin n × S → ℝ) × ℝ | R + 2 < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : R + 2 < ‖q‖)] with z hz using hH_supp z hz
      rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right B 0
  have hH_lip : ∀ q₁ q₂, ‖H q₁ - H q₂‖ ≤ L * ‖q₁ - q₂‖ := fun q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hH_smooth.differentiable (by simp) z) (fun z _ ↦ hH_deriv z)
      (mem_univ q₂) (mem_univ q₁)
  let F_H : ℝ → (Fin n × S → ℝ) × ℝ → (Fin n × S → ℝ) × ℝ := fun _ ↦ H
  have hFH_cont : Continuous (uncurry F_H) := hH_smooth.continuous.comp continuous_snd
  have hflow_smooth : ContDiff ℝ ∞
      (fun q : (Fin n × S → ℝ) × ℝ ↦ (ODE.nonautFlow F_H 0 1 0 q 1).1) :=
    contDiff_fst.comp (ODE.contDiff_infty_nonautFlow (a := 0) (b := 1) (t₀ := 0) (t := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (fun _ _ ↦ hH_smooth)
      (fun k ↦ ((hH_smooth.continuous_iteratedFDeriv
        (by simp : (k : WithTop ℕ∞) ≤ ∞)).comp continuous_snd).continuousOn)
      (fun _ _ ↦ hH_deriv))
  refine hflow_smooth.contDiffAt.congr_of_eventuallyEq ?_
  have hopen_t : IsOpen {q : (Fin n × S → ℝ) × ℝ | |q.2| < R} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  filter_upwards [hopen_t.mem_nhds (by dsimp [R]; linarith)] with ⟨x, t⟩ htR
  dsimp at htR ⊢
  have hχ1 : χ t = 1 := by
    rcases abs_lt.mp htR with ⟨ht1, ht2⟩
    simp [χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R + 1 - t),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + R + 1)]
  let γ : ℝ → (Fin n × S → ℝ) × ℝ := fun τ ↦ (M.meanFieldFlow x (τ * t), t)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (F_H τ (γ τ)) τ := fun τ ↦ by
    have hmul : HasDerivAt (fun r : ℝ ↦ r * t) t τ := by
      have hm := (hasDerivAt_id' τ).mul_const t
      rwa [one_mul] at hm
    have h1 : HasDerivAt (fun r ↦ M.meanFieldFlow x (r * t))
        (t • M.cutoffDrift (M.meanFieldFlow x (τ * t))) τ :=
      HasDerivAt.scomp τ (M.hasDerivAt_meanFieldFlow_cutoff x (τ * t)) hmul
    have h2 : HasDerivAt γ (t • M.cutoffDrift (M.meanFieldFlow x (τ * t)), 0) τ :=
      HasDerivAt.prodMk h1 (hasDerivAt_const τ t)
    have hval : F_H τ (γ τ) = (t • M.cutoffDrift (M.meanFieldFlow x (τ * t)), 0) := by
      simp [F_H, H, γ, hχ1]
    rwa [hval]
  have hγ0 : γ 0 = (x, t) := by simp [γ]
  have hγ_eq := ODE.eq_nonautFlow_of_hasDerivAt (F := F_H) (a := 0) (b := 1) (t₀ := 0) (K := L)
    (x₀ := (x, t)) (γ := γ) ⟨le_rfl, zero_le_one⟩ hFH_cont.continuousOn
    (fun _ _ ↦ hH_lip) (fun τ _ ↦ (hγ_deriv τ).continuousAt.continuousWithinAt)
    hγ0 (fun τ _ ↦ hγ_deriv τ) ⟨zero_le_one, le_rfl⟩
  have hγ1 : (γ 1).1 = M.meanFieldFlow x t := by simp [γ]
  rw [← hγ1, hγ_eq]

/-- Spatial `C^∞` smoothness of `x ↦ M.meanFieldFlow x t` for every fixed time `t : ℝ`. -/
theorem contDiff_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ M.meanFieldFlow x t) :=
  M.contDiff_meanFieldFlow_uncurry.comp (contDiff_id.prodMk contDiff_const)

/-- Spatial `C^∞` smoothness of each coordinate `x ↦ M.meanFieldFlow x t p`. -/
theorem contDiff_meanFieldFlow_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (t : ℝ) (p : Fin n × S) :
    ContDiff ℝ ∞ (fun x ↦ M.meanFieldFlow x t p) :=
  (contDiff_apply ℝ (fun _ ↦ ℝ) p).comp (M.contDiff_meanFieldFlow t)

/-- Joint continuity of `(x, t) ↦ M.meanFieldFlow x t`. -/
theorem continuous_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    Continuous (fun p : (Fin n × S → ℝ) × ℝ ↦ M.meanFieldFlow p.1 p.2) :=
  M.contDiff_meanFieldFlow_uncurry.continuous

/-- Joint space-time `C^∞` smoothness of each coordinate `(x, t) ↦ M.meanFieldFlow x t p`. -/
theorem contDiff_meanFieldFlow_apply_uncurry [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (p : Fin n × S) :
    ContDiff ℝ ∞ (fun q : (Fin n × S → ℝ) × ℝ ↦ M.meanFieldFlow q.1 q.2 p) :=
  (contDiff_apply ℝ (fun _ ↦ ℝ) p).comp M.contDiff_meanFieldFlow_uncurry

/-! ### 3. Forward Invariance of `simplexHull` and Exact Polynomial Mean-Field ODE -/

/-- State-sum conservation $\sum_{s \in \mathcal{S}} \phi_{(k, s)}(x, t) =
\sum_{s \in \mathcal{S}} x_{(k, s)}$ holds for all `x` and `t : ℝ`. -/
theorem sum_meanFieldFlow_state_eq [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) (k : Fin n) :
    ∑ s : S, M.meanFieldFlow x t (k, s) = ∑ s : S, x (k, s) := by
  let g : ℝ → ℝ := fun r ↦ ∑ s : S, M.meanFieldFlow x r (k, s)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hsum := HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦
      M.hasDerivAt_meanFieldFlow_cutoff_apply x r (k, s)
    rwa [M.sum_cutoffDrift_state_eq_zero] at hsum
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
      (fun r ↦ (hg_deriv r).deriv) t 0
  simpa [g] using hconst

/-- Probability-mass conservation $\sum_{s \in \mathcal{S}} \phi_{(k, s)}(x, t) = 1$ for every
`x ∈ simplexHull n S`, `t : ℝ`, and `k : Fin n` (`draft.tex:477`). -/
theorem sum_meanFieldFlow_state_eq_one [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (t : ℝ) (k : Fin n) :
    ∑ s : S, M.meanFieldFlow x t (k, s) = 1 := by
  rw [M.sum_meanFieldFlow_state_eq, hx.2 k]

/-- Nonnegativity $\phi_p(x, t) \ge 0$ for `x ∈ simplexHull n S` and `0 ≤ t` (`draft.tex:477`),
proved via a $C^1$ negative-part energy Grönwall estimate. -/
theorem meanFieldFlow_nonneg [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (p : Fin n × S) :
    0 ≤ M.meanFieldFlow x t p := by
  obtain ⟨K, hK0, hK⟩ := M.exists_lipschitz_cutoffDrift
  let E : ℝ → ℝ := fun r ↦ ∑ q : Fin n × S, (min (M.meanFieldFlow x r q) 0) ^ 2
  let C : ℝ := K * (1 + (Fintype.card (Fin n × S) : ℝ))
  have hE_deriv : ∀ r : ℝ, HasDerivAt E
      (∑ q : Fin n × S, 2 * min (M.meanFieldFlow x r q) 0 *
        M.cutoffDrift (M.meanFieldFlow x r) q) r := fun r ↦ by
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    exact (hasDerivAt_min_zero_sq (M.meanFieldFlow x r q)).comp r
      (M.hasDerivAt_meanFieldFlow_cutoff_apply x r q)
  have hE_bound : ∀ r : ℝ,
      (∑ q : Fin n × S, 2 * min (M.meanFieldFlow x r q) 0 *
        M.cutoffDrift (M.meanFieldFlow x r) q) ≤ C * E r := fun r ↦ by
    let y := M.meanFieldFlow x r
    let yPos : Fin n × S → ℝ := fun q ↦ max (y q) 0
    have hyPos_nn : ∀ q, 0 ≤ yPos q := fun q ↦ le_max_right _ _
    have hnorm_diff : ∀ a : Fin n × S, |y a - yPos a| = -min (y a) 0 := fun a ↦ by
      dsimp [yPos]
      rcases le_total (y a) 0 with hya | hya
      · rw [max_eq_right hya, min_eq_left hya, sub_zero, abs_of_nonpos hya]
      · rw [max_eq_left hya, min_eq_right hya, sub_self, abs_zero, neg_zero]
    have hterm : ∀ q : Fin n × S,
        2 * min (y q) 0 * M.cutoffDrift y q ≤
          2 * K * (-min (y q) 0) * ‖y - yPos‖ := fun q ↦ by
      rcases le_total (y q) 0 with hyq | hyq
      · have hyPos0 : yPos q = 0 := max_eq_right hyq
        have hdr_nn : 0 ≤ M.cutoffDrift yPos (q.1, q.2) :=
          M.cutoffDrift_nonneg_of_coord_eq_zero hyPos_nn hyPos0
        have hdiff_le : |M.cutoffDrift y q - M.cutoffDrift yPos q| ≤ K * ‖y - yPos‖ :=
          (norm_le_pi_norm (M.cutoffDrift y - M.cutoffDrift yPos) q).trans (hK y yPos)
        have hsub_le : M.cutoffDrift yPos q - M.cutoffDrift y q ≤ K * ‖y - yPos‖ :=
          (le_abs_self _).trans (by rwa [abs_sub_comm])
        have h1 : 2 * min (y q) 0 * M.cutoffDrift yPos q ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (y q) 0]) hdr_nn
        have h2 : 2 * (-min (y q) 0) * (M.cutoffDrift yPos q - M.cutoffDrift y q) ≤
            2 * (-min (y q) 0) * (K * ‖y - yPos‖) :=
          mul_le_mul_of_nonneg_left hsub_le (by linarith [min_le_right (y q) 0])
        linarith
      · rw [min_eq_right hyq, mul_zero, zero_mul, neg_zero, mul_zero, zero_mul]
    have hnorm_sq : ‖y - yPos‖ ^ 2 ≤ E r := by
      have hEnn : 0 ≤ E r := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
      have hle_sqrt : ‖y - yPos‖ ≤ Real.sqrt (E r) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a ↦ ?_
        have hsingle : (min (y a) 0) ^ 2 ≤ E r :=
          Finset.single_le_sum (f := fun b : Fin n × S ↦ (min (y b) 0) ^ 2)
            (fun b _ ↦ sq_nonneg _) (Finset.mem_univ a)
        have habs : |y a - yPos a| ^ 2 ≤ E r := by
          rw [hnorm_diff a, neg_sq]
          exact hsingle
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt habs
      calc ‖y - yPos‖ ^ 2 ≤ (Real.sqrt (E r)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
        _ = E r := Real.sq_sqrt hEnn
    calc ∑ q : Fin n × S, 2 * min (y q) 0 * M.cutoffDrift y q
        ≤ ∑ q : Fin n × S, 2 * K * (-min (y q) 0) * ‖y - yPos‖ :=
          Finset.sum_le_sum fun q _ ↦ hterm q
      _ ≤ ∑ q : Fin n × S, K * ((min (y q) 0) ^ 2 + ‖y - yPos‖ ^ 2) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have hq : 2 * (-min (y q) 0) * ‖y - yPos‖ ≤ (min (y q) 0) ^ 2 + ‖y - yPos‖ ^ 2 := by
            nlinarith [sq_nonneg ((-min (y q) 0) - ‖y - yPos‖)]
          linarith [mul_le_mul_of_nonneg_left hq hK0]
      _ = K * E r + K * ((Fintype.card (Fin n × S) : ℝ) * ‖y - yPos‖ ^ 2) := by
          simp [E, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ K * E r + K * ((Fintype.card (Fin n × S) : ℝ) * E r) := by gcongr
      _ = C * E r := by dsimp [C]; ring
  let W : ℝ → ℝ := fun r ↦ E r * Real.exp (-(C * r))
  have hW_deriv : ∀ r : ℝ,
      HasDerivAt W
        (((∑ q : Fin n × S, 2 * min (M.meanFieldFlow x r q) 0 *
          M.cutoffDrift (M.meanFieldFlow x r) q) - C * E r) * Real.exp (-(C * r))) r :=
    fun r ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ -(C * s)) (-C) r := by
        simpa using ((hasDerivAt_id' r).const_mul C).fun_neg
      convert (hE_deriv r).fun_mul hc.exp using 1; ring
  have hW_anti : AntitoneOn W (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun r _ ↦ (hW_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hW_deriv r).differentiableAt.differentiableWithinAt) fun r _ ↦ by
        rw [(hW_deriv r).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hE_bound r)) (Real.exp_pos _).le
  have hE0 : E 0 = 0 := by
    simp only [E, meanFieldFlow_zero]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [min_eq_right (mem_simplexHull_nonneg hx q), zero_pow two_ne_zero]
  have hWt : W t ≤ W 0 := hW_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [show W 0 = 0 by simp [W, hE0]] at hWt
  have hEt_np : E t ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos hpos (Real.exp_pos (-(C * t)))]
  have hsq_le : (min (M.meanFieldFlow x t p) 0) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun q : Fin n × S ↦ (min (M.meanFieldFlow x t q) 0) ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ p)).trans hEt_np
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- Forward invariance of `simplexHull n S` under `M.meanFieldFlow` for `0 ≤ t` (`draft.tex:477`).
-/
theorem meanFieldFlow_mem_simplexHull [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) : M.meanFieldFlow x t ∈ simplexHull n S :=
  ⟨fun k s ↦ M.meanFieldFlow_nonneg hx ht (k, s), M.sum_meanFieldFlow_state_eq_one hx t⟩

theorem meanFieldFlow_le_one [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (p : Fin n × S) : M.meanFieldFlow x t p ≤ 1 :=
  mem_simplexHull_le_one (M.meanFieldFlow_mem_simplexHull hx ht) p

/-- Exact polynomial mean-field ODE `(d/dt) φ(x, t) = f(φ(x, t))` for `x ∈ simplexHull n S` and
`0 ≤ t` (Section 4.1, `draft.tex:477`). -/
theorem hasDerivAt_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (M.meanFieldFlow x) (M.drift (M.meanFieldFlow x t)) t := by
  rw [← M.cutoffDrift_eq_drift_of_mem_simplexHull (M.meanFieldFlow_mem_simplexHull hx ht)]
  exact M.hasDerivAt_meanFieldFlow_cutoff x t

theorem hasDerivAt_meanFieldFlow_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (p : Fin n × S) :
    HasDerivAt (fun r ↦ M.meanFieldFlow x r p) (M.drift (M.meanFieldFlow x t) p) t := by
  rw [← M.cutoffDrift_eq_drift_of_mem_simplexHull (M.meanFieldFlow_mem_simplexHull hx ht)]
  exact M.hasDerivAt_meanFieldFlow_cutoff_apply x t p

/-- Uniqueness of `simplexHull`-valued solutions to the polynomial ODE on `[0, T]` (`0 ≤ T`). -/
theorem eq_meanFieldFlow_of_hasDerivAt [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Fin n × S → ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ0 : γ 0 = x)
    (hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ simplexHull n S)
    (hγ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt γ (M.drift (γ t)) t) :
    ∀ t ∈ Icc 0 T, γ t = M.meanFieldFlow x t := by
  obtain ⟨K, _, hK⟩ := M.exists_lipschitz_cutoffDrift
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  intro t ht
  rw [M.meanFieldFlow_eq_nonautFlow h0 ht x]
  refine ODE.eq_nonautFlow_of_hasDerivAt h0 M.continuous_uncurry_cutoffDrift.continuousOn
    (fun _ _ ↦ hK) hγ_cont hγ0 (fun s hs ↦ ?_) ht
  change HasDerivAt γ (M.cutoffDrift (γ s)) s
  rw [M.cutoffDrift_eq_drift_of_mem_simplexHull (hγ_mem s (Ioo_subset_Icc_self hs))]
  exact hγ_deriv s hs

theorem eq_meanFieldFlow_of_hasDerivWithinAt [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Fin n × S → ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ0 : γ 0 = x)
    (hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ simplexHull n S)
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (M.drift (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, γ t = M.meanFieldFlow x t :=
  M.eq_meanFieldFlow_of_hasDerivAt hT hγ_cont hγ0 hγ_mem fun t ht ↦
    (hγ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Uniform open-ball agreement: for `x ∈ simplexHull n S` and `T`, there exists `δ > 0` such that
for all `y ∈ ball x δ` and `s ∈ Icc 0 T`, `M.cutoffDrift (M.meanFieldFlow y s) = M.drift ...`. -/
theorem exists_ball_cutoffDrift_eq_drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (T : ℝ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ s ∈ Icc 0 T,
      (∀ p, |M.meanFieldFlow y s p| ≤ 2) ∧
        M.cutoffDrift (M.meanFieldFlow y s) = M.drift (M.meanFieldFlow y s) := by
  obtain ⟨K, hK0, hK⟩ := M.exists_lipschitz_meanFieldFlow
  let δ : ℝ := Real.exp (-(K * T))
  refine ⟨δ, Real.exp_pos _, fun y hy s hs ↦ ?_⟩
  have hyx : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have habs : |s| ≤ T := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hlip : ‖M.meanFieldFlow y s - M.meanFieldFlow x s‖ ≤ 1 := by
    calc ‖M.meanFieldFlow y s - M.meanFieldFlow x s‖
        ≤ Real.exp (K * |s|) * ‖y - x‖ := hK y x s
      _ ≤ Real.exp (K * T) * δ :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK0)) hyx.le
            (norm_nonneg _) (Real.exp_pos _).le
      _ = 1 := by dsimp [δ]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcoord : ∀ p, |M.meanFieldFlow y s p| ≤ 2 := fun p ↦ by
    have hxp := abs_apply_le_one_of_mem_simplexHull (M.meanFieldFlow_mem_simplexHull hx hs.1) p
    have hdiff : |M.meanFieldFlow y s p - M.meanFieldFlow x s p| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (M.meanFieldFlow y s - M.meanFieldFlow x s) p).trans hlip
    linarith [abs_sub_abs_le_abs_sub (M.meanFieldFlow y s p) (M.meanFieldFlow x s p)]
  exact ⟨hcoord, M.cutoffDrift_eq_drift hcoord⟩

/-! ### 4. Backward Kolmogorov / Transport Identity and Spatial Variational ODEs -/

/-- Backward Kolmogorov / transport identity (`x ∈ simplexHull n S`, Lemma 6.1 Footnote 3,
`draft.tex:917`): `(d/du) h(φ(x, u)) = ∑_j ∂_{x_j}(h ∘ φ(·, u))(x) f_j(x)`. -/
theorem hasDerivAt_comp_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ}
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {u : ℝ}
    (hh : DifferentiableAt ℝ h (M.meanFieldFlow x u)) :
    HasDerivAt (fun r ↦ h (M.meanFieldFlow x r))
      (∑ j : Fin n × S, coordPartial j (fun y ↦ h (M.meanFieldFlow y u)) x * M.drift x j) u := by
  let g : (Fin n × S → ℝ) → ℝ := fun y ↦ h (M.meanFieldFlow y u)
  have hg_diff : DifferentiableAt ℝ g x :=
    hh.comp x ((M.contDiff_meanFieldFlow u).differentiable (by simp) x)
  have hG : HasDerivAt (fun s : ℝ ↦ h (M.meanFieldFlow x (u + s)))
      (fderiv ℝ h (M.meanFieldFlow x u) (M.cutoffDrift (M.meanFieldFlow x u))) 0 := by
    have hshift : HasDerivAt (fun s : ℝ ↦ u + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add u
    have hflow0 : HasDerivAt (fun s : ℝ ↦ M.meanFieldFlow x (u + s))
        (M.cutoffDrift (M.meanFieldFlow x u)) 0 := by
      have hc := HasDerivAt.scomp (0 : ℝ) (M.hasDerivAt_meanFieldFlow_cutoff x (u + 0)) hshift
      rwa [one_smul, add_zero] at hc
    have hh0 : HasFDerivAt h (fderiv ℝ h (M.meanFieldFlow x u)) (M.meanFieldFlow x (u + 0)) := by
      simpa using hh.hasFDerivAt
    exact hh0.comp_hasDerivAt 0 hflow0
  have hH : HasDerivAt (fun s : ℝ ↦ g (M.meanFieldFlow x s))
      (fderiv ℝ g x (M.drift x)) 0 := by
    have h0 := M.hasDerivAt_meanFieldFlow hx le_rfl
    rw [M.meanFieldFlow_zero x] at h0
    have hg0 : HasFDerivAt g (fderiv ℝ g x) (M.meanFieldFlow x 0) := by
      simpa using hg_diff.hasFDerivAt
    exact hg0.comp_hasDerivAt 0 h0
  have hGH : (fun s : ℝ ↦ h (M.meanFieldFlow x (u + s))) = fun s ↦ g (M.meanFieldFlow x s) := by
    ext s; dsimp [g]; rw [M.meanFieldFlow_add_cutoff, add_comm]
  have heq : fderiv ℝ h (M.meanFieldFlow x u) (M.cutoffDrift (M.meanFieldFlow x u)) =
      fderiv ℝ g x (M.drift x) := hG.unique (hGH ▸ hH)
  have hmain : HasDerivAt (fun r ↦ h (M.meanFieldFlow x r))
      (fderiv ℝ h (M.meanFieldFlow x u) (M.cutoffDrift (M.meanFieldFlow x u))) u :=
    hh.hasFDerivAt.comp_hasDerivAt u (M.hasDerivAt_meanFieldFlow_cutoff x u)
  rwa [heq, fderiv_apply_eq_sum_coordPartial] at hmain

/-- Time-reversed backward transport identity for `τ ↦ h (M.meanFieldFlow x (t - τ))`
(`draft.tex:915–917`). -/
theorem hasDerivAt_comp_meanFieldFlow_sub [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ}
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) (t τ : ℝ)
    (hh : DifferentiableAt ℝ h (M.meanFieldFlow x (t - τ))) :
    HasDerivAt (fun r ↦ h (M.meanFieldFlow x (t - r)))
      (-(∑ j : Fin n × S,
        coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))) x * M.drift x j)) τ := by
  have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ := by
    simpa using (hasDerivAt_const τ t).fun_sub (hasDerivAt_id' τ)
  have hcomp := HasDerivAt.comp τ (M.hasDerivAt_comp_meanFieldFlow hx hh) hsub
  rwa [mul_neg_one] at hcomp

theorem hasDerivAt_meanFieldFlow_backward [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (u : ℝ) (p : Fin n × S) :
    HasDerivAt (fun r ↦ M.meanFieldFlow x r p)
      (∑ j : Fin n × S, coordPartial j (fun y ↦ M.meanFieldFlow y u p) x * M.drift x j) u :=
  M.hasDerivAt_comp_meanFieldFlow (h := fun z ↦ z p) hx
    (differentiableAt_pi.mp differentiableAt_id p)

theorem hasDerivAt_meanFieldFlow_sub_backward [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (t τ : ℝ) (p : Fin n × S) :
    HasDerivAt (fun r ↦ M.meanFieldFlow x (t - r) p)
      (-(∑ j : Fin n × S,
        coordPartial j (fun y ↦ M.meanFieldFlow y (t - τ) p) x * M.drift x j)) τ :=
  M.hasDerivAt_comp_meanFieldFlow_sub (h := fun z ↦ z p) hx t τ
    (differentiableAt_pi.mp differentiableAt_id p)

/-- Initial-time first spatial partial derivative `∂_{x_i} φ_p(x, 0) = δ_{p, i}`. -/
theorem coordPartial_meanFieldFlow_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (i p : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ M.meanFieldFlow y 0 p) x = if p = i then 1 else 0 := by
  simp [coordPartial_eval]

/-- Initial-time higher spatial partial derivatives (`|is| ≥ 2`) of `φ_p(x, 0)` vanish. -/
theorem iteratedCoordPartial_meanFieldFlow_zero_of_two_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {is : List (Fin n × S)} (his : 2 ≤ is.length)
    (p : Fin n × S) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y 0 p) x = 0 := by
  simp only [meanFieldFlow_zero]
  have hrev : 2 ≤ is.reverse.length := by simpa using his
  rcases hrev_eq : is.reverse with _ | ⟨i, _ | ⟨j, rest⟩⟩
  · simp [hrev_eq] at hrev
  · simp [hrev_eq] at hrev
  · have his_eq : is = rest.reverse ++ [j, i] := by
      simpa [List.reverse_append] using congrArg List.reverse hrev_eq
    rw [his_eq]
    have hstep : ∀ l : List (Fin n × S),
        iteratedCoordPartial (l ++ [j, i]) (fun y : Fin n × S → ℝ ↦ y p) = fun _ ↦ 0 := by
      intro l
      induction l with
      | nil =>
        ext z
        have hc : coordPartial i (fun y : Fin n × S → ℝ ↦ y p) =
            fun _ ↦ if p = i then (1 : ℝ) else 0 := funext (coordPartial_eval i p)
        simp [hc]
      | cons a l ih =>
        ext z
        simp [ih]
    exact congrFun (hstep rest.reverse) x

/-- General iterated spatial variational ODE: for `x ∈ simplexHull n S`, `0 ≤ t`, and any list of
coordinate indices `is`,
$\frac{d}{dt} \partial^{\mathrm{is}}_x \phi_p(x, t) =
\partial^{\mathrm{is}}_x (f_p \circ \boldsymbol{\phi}(\cdot, t))(x)$
(Appendix E.1, proof of Lemma E.1). -/
theorem hasDerivAt_iteratedCoordPartial_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (is : List (Fin n × S)) (p : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y r p) x)
      (iteratedCoordPartial is (fun y ↦ M.drift (M.meanFieldFlow y t) p) x) t := by
  have hcomm := hasDerivAt_iteratedCoordPartial_comm
    (Φ := fun y r ↦ M.meanFieldFlow y r p) (M.contDiff_meanFieldFlow_apply_uncurry p) is x t
  have hderiv_fn : (fun y ↦ deriv (fun r ↦ M.meanFieldFlow y r p) t) =
      fun y ↦ M.cutoffDrift (M.meanFieldFlow y t) p :=
    funext fun y ↦ (M.hasDerivAt_meanFieldFlow_cutoff_apply y t p).deriv
  rw [hderiv_fn] at hcomm
  obtain ⟨δ, hδ, hball⟩ := M.exists_ball_cutoffDrift_eq_drift hx t
  have hev : (fun y ↦ M.cutoffDrift (M.meanFieldFlow y t) p) =ᶠ[𝓝 x]
      fun y ↦ M.drift (M.meanFieldFlow y t) p := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    exact congrFun (hball y hy t ⟨ht, le_rfl⟩).2 p
  rwa [iteratedCoordPartial_eq_of_eventuallyEq hev] at hcomm

private theorem sum_pair [Fintype S] (f : (Fin n × S) × (Fin n × S) → ℝ) :
    (∑ a, f a) = ∑ u : Fin n × S, ∑ v : Fin n × S, f (u, v) :=
  Fintype.sum_prod_type f

private theorem sum_triple [Fintype S]
    (f : ((Fin n × S) × (Fin n × S)) × (Fin n × S) → ℝ) :
    (∑ a, f a) = ∑ u : Fin n × S, ∑ v : Fin n × S, ∑ o : Fin n × S, f ((u, v), o) := by
  rw [Fintype.sum_prod_type, sum_pair]

private theorem coordPartial_comp_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial i (fun y ↦ g (M.meanFieldFlow y t)) x =
      ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x :=
  coordPartial_comp i (hg.differentiable (by simp) _)
    fun u ↦ (M.contDiff_meanFieldFlow_apply t u).differentiable (by simp) x

private theorem coordPartial_sum_comp_flow_mul [Fintype S] [DecidableEq S]
    {ι : Type*} [Fintype ι] (M : HeterogeneousPopulation n S dMax)
    (g H : ι → (Fin n × S → ℝ) → ℝ)
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hH : ∀ a, ContDiff ℝ ∞ (H a))
    (l : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial l (fun y ↦ ∑ a : ι, g a (M.meanFieldFlow y t) * H a y) x =
      (∑ a : ι, ∑ q : Fin n × S,
        coordPartial q (g a) (M.meanFieldFlow x t) *
          (H a x * coordPartial l (fun y ↦ M.meanFieldFlow y t q) x)) +
      ∑ a : ι, g a (M.meanFieldFlow x t) * coordPartial l (H a) x := by
  have hdiff : ∀ a ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun y ↦ g a (M.meanFieldFlow y t) * H a y) x := fun a _ ↦
    (((hg a).comp (M.contDiff_meanFieldFlow t)).differentiable (by simp) x).mul
      ((hH a).differentiable (by simp) x)
  rw [coordPartial_sum l Finset.univ hdiff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hgφ : ContDiff ℝ ∞ (fun y ↦ g a (M.meanFieldFlow y t)) :=
    (hg a).comp (M.contDiff_meanFieldFlow t)
  rw [coordPartial_mul l (hgφ.differentiable (by simp) x) ((hH a).differentiable (by simp) x),
    M.coordPartial_comp_flow (hg a) l x t, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- First-order variational ODE (`draft.tex:1279`). -/
theorem hasDerivAt_coordPartial_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (i p : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ coordPartial i (fun y ↦ M.meanFieldFlow y r p) x)
      (∑ u : Fin n × S,
        coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x) t := by
  have h := M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i] p hx ht
  simpa only [iteratedCoordPartial_cons, iteratedCoordPartial_nil,
    M.coordPartial_comp_flow (M.contDiff_drift_apply p) i x t] using h

private theorem coordPartial2_comp_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (j i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial j (coordPartial i (fun y ↦ g (M.meanFieldFlow y t))) x =
      (∑ u : Fin n × S, ∑ v : Fin n × S,
        coordPartial v (coordPartial u g) (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x) +
      ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow x t) *
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x := by
  have hfn : coordPartial i (fun y ↦ g (M.meanFieldFlow y t)) =
      fun y ↦ ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow y t) *
          coordPartial i (fun z ↦ M.meanFieldFlow z t u) y :=
    funext fun y ↦ M.coordPartial_comp_flow hg i y t
  rw [hfn, M.coordPartial_sum_comp_flow_mul (fun u ↦ coordPartial u g)
    (fun u y ↦ coordPartial i (fun z ↦ M.meanFieldFlow z t u) y)
    (fun _ ↦ ContDiff.coordPartial hg)
    (fun u ↦ ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply t u)) j x t]
  simp only [← mul_assoc]

/-- Second-order variational ODE (`\label{eq:second_derivative_phi}`, `draft.tex:1329–1332`). -/
theorem hasDerivAt_coordPartial2_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (j i p : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y r p)) x)
      ((∑ u : Fin n × S, ∑ v : Fin n × S,
        coordPartial v (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x) +
      ∑ u : Fin n × S,
        coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) *
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x) t := by
  have h := M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [j, i] p hx ht
  simpa only [iteratedCoordPartial_cons, iteratedCoordPartial_nil,
    M.coordPartial2_comp_flow (M.contDiff_drift_apply p) j i x t] using h

private theorem coordPartial_mul3 [Fintype S] [DecidableEq S]
    {a b c : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (l : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial l (fun y ↦ a y * b y * c y) x =
      coordPartial l a x * b x * c x + a x * coordPartial l b x * c x +
        a x * b x * coordPartial l c x := by
  rw [coordPartial_mul l ((ha.mul hb).differentiable (by simp) x) (hc.differentiable (by simp) x),
    coordPartial_mul l (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  ring

private theorem coordPartial3_comp_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (w j i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial w (coordPartial j (coordPartial i (fun y ↦ g (M.meanFieldFlow y t)))) x =
      (∑ u, ∑ v, ∑ o,
        coordPartial o (coordPartial v (coordPartial u g)) (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
          coordPartial w (fun y ↦ M.meanFieldFlow y t o) x) +
      (∑ u, ∑ v,
        coordPartial v (coordPartial u g) (M.meanFieldFlow x t) *
          (coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x +
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t v) x)) +
      ∑ u, coordPartial u g (M.meanFieldFlow x t) *
        coordPartial w (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u))) x := by
  have hφ1 (a u) : ContDiff ℝ ∞ (coordPartial a (fun z ↦ M.meanFieldFlow z t u)) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply t u)
  have hφ2 (a b u) :
      ContDiff ℝ ∞ (coordPartial a (coordPartial b (fun z ↦ M.meanFieldFlow z t u))) :=
    ContDiff.coordPartial (hφ1 b u)
  let g2 (a : (Fin n × S) × (Fin n × S)) := coordPartial a.2 (coordPartial a.1 g)
  let H2 (a : (Fin n × S) × (Fin n × S)) (y : Fin n × S → ℝ) :=
    coordPartial i (fun z ↦ M.meanFieldFlow z t a.1) y *
      coordPartial j (fun z ↦ M.meanFieldFlow z t a.2) y
  have hg2 (a) : ContDiff ℝ ∞ (g2 a) := ContDiff.coordPartial (ContDiff.coordPartial hg)
  have hH2 (a) : ContDiff ℝ ∞ (H2 a) := (hφ1 i a.1).mul (hφ1 j a.2)
  have hfn : coordPartial j (coordPartial i (fun y ↦ g (M.meanFieldFlow y t))) =
      fun y ↦ (∑ a, g2 a (M.meanFieldFlow y t) * H2 a y) +
        ∑ u, coordPartial u g (M.meanFieldFlow y t) *
          coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u)) y := by
    ext y; rw [M.coordPartial2_comp_flow hg j i y t, sum_pair]; simp only [g2, H2, ← mul_assoc]
  have hsm1 : ContDiff ℝ ∞ (fun y ↦ ∑ a, g2 a (M.meanFieldFlow y t) * H2 a y) :=
    ContDiff.sum fun a _ ↦ ((hg2 a).comp (M.contDiff_meanFieldFlow t)).mul (hH2 a)
  have hsm2 : ContDiff ℝ ∞ (fun y ↦ ∑ u, coordPartial u g (M.meanFieldFlow y t) *
      coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u)) y) :=
    ContDiff.sum fun u _ ↦
      ((ContDiff.coordPartial hg).comp (M.contDiff_meanFieldFlow t)).mul (hφ2 j i u)
  rw [hfn, coordPartial_add w (hsm1.differentiable (by simp) x) (hsm2.differentiable (by simp) x),
    M.coordPartial_sum_comp_flow_mul g2 H2 hg2 hH2 w x t,
    M.coordPartial_sum_comp_flow_mul (fun u ↦ coordPartial u g)
      (fun u y ↦ coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u)) y)
      (fun _ ↦ ContDiff.coordPartial hg) (fun u ↦ hφ2 j i u) w x t]
  have hH2_d (a) : coordPartial w (H2 a) x =
      coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1)) x *
        coordPartial j (fun y ↦ M.meanFieldFlow y t a.2) x +
      coordPartial i (fun y ↦ M.meanFieldFlow y t a.1) x *
        coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t a.2)) x :=
    coordPartial_mul w ((hφ1 i a.1).differentiable (by simp) x)
      ((hφ1 j a.2).differentiable (by simp) x)
  simp_rw [hH2_d, sum_pair]
  dsimp only [g2, H2]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  abel

/-- Third-order variational ODE (`draft.tex:1383–1388`). -/
theorem hasDerivAt_coordPartial3_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (w j i p : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun r ↦ coordPartial w (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y r p))) x)
      ((∑ u, ∑ v, ∑ o,
        coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z p)))
          (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
          coordPartial w (fun y ↦ M.meanFieldFlow y t o) x) +
      (∑ u, ∑ v,
        coordPartial v (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
          (coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x +
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t v) x)) +
      ∑ u, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) *
        coordPartial w (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u))) x) t := by
  have h := M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [w, j, i] p hx ht
  simpa only [iteratedCoordPartial_cons, iteratedCoordPartial_nil,
    M.coordPartial3_comp_flow (M.contDiff_drift_apply p) w j i x t] using h

/-- Fourth-order variational ODE (`draft.tex:1391–1405`). -/
theorem hasDerivAt_coordPartial4_meanFieldFlow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (l w j i p : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun r ↦ coordPartial l (coordPartial w (coordPartial j (coordPartial i
        (fun y ↦ M.meanFieldFlow y r p)))) x)
      ((∑ u, ∑ v, ∑ o, ∑ q,
        coordPartial q (coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z p))))
          (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
          coordPartial w (fun y ↦ M.meanFieldFlow y t o) x *
          coordPartial l (fun y ↦ M.meanFieldFlow y t q) x) +
      (∑ u, ∑ v, ∑ o,
        coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z p)))
          (M.meanFieldFlow x t) *
          (coordPartial l (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t o) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial l (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t o) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
            coordPartial l (coordPartial w (fun y ↦ M.meanFieldFlow y t o)) x +
          coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x *
            coordPartial l (fun y ↦ M.meanFieldFlow y t o) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x *
            coordPartial l (fun y ↦ M.meanFieldFlow y t o) x +
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t v) x *
            coordPartial l (fun y ↦ M.meanFieldFlow y t o) x)) +
      (∑ u, ∑ v,
        coordPartial v (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
          (coordPartial l (coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t u))) x *
            coordPartial j (fun y ↦ M.meanFieldFlow y t v) x +
          coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial l (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x +
          coordPartial l (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t v)) x +
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
            coordPartial l (coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t v))) x +
          coordPartial l (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u))) x *
            coordPartial w (fun y ↦ M.meanFieldFlow y t v) x +
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x *
            coordPartial l (coordPartial w (fun y ↦ M.meanFieldFlow y t v)) x +
          coordPartial w (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u))) x *
            coordPartial l (fun y ↦ M.meanFieldFlow y t v) x)) +
      ∑ u, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) *
        coordPartial l (coordPartial w (coordPartial j (coordPartial i
          (fun y ↦ M.meanFieldFlow y t u)))) x) t := by
  let g : (Fin n × S → ℝ) → ℝ := fun z ↦ M.drift z p
  have hg : ContDiff ℝ ∞ g := M.contDiff_drift_apply p
  refine (M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [l, w, j, i] p hx ht).congr_deriv ?_
  have hφ1 (a u) : ContDiff ℝ ∞ (coordPartial a (fun z ↦ M.meanFieldFlow z t u)) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply t u)
  have hφ2 (a b u) :
      ContDiff ℝ ∞ (coordPartial a (coordPartial b (fun z ↦ M.meanFieldFlow z t u))) :=
    ContDiff.coordPartial (hφ1 b u)
  have hφ3 (a b c u) : ContDiff ℝ ∞
      (coordPartial a (coordPartial b (coordPartial c (fun z ↦ M.meanFieldFlow z t u)))) :=
    ContDiff.coordPartial (hφ2 b c u)
  let g3 (a : ((Fin n × S) × (Fin n × S)) × (Fin n × S)) :=
    coordPartial a.2 (coordPartial a.1.2 (coordPartial a.1.1 g))
  let H3 (a : ((Fin n × S) × (Fin n × S)) × (Fin n × S)) (y : Fin n × S → ℝ) :=
    coordPartial i (fun z ↦ M.meanFieldFlow z t a.1.1) y *
      coordPartial j (fun z ↦ M.meanFieldFlow z t a.1.2) y *
      coordPartial w (fun z ↦ M.meanFieldFlow z t a.2) y
  let g2 (a : (Fin n × S) × (Fin n × S)) := coordPartial a.2 (coordPartial a.1 g)
  let H2 (a : (Fin n × S) × (Fin n × S)) (y : Fin n × S → ℝ) :=
    coordPartial w (coordPartial i (fun z ↦ M.meanFieldFlow z t a.1)) y *
      coordPartial j (fun z ↦ M.meanFieldFlow z t a.2) y +
    coordPartial i (fun z ↦ M.meanFieldFlow z t a.1) y *
      coordPartial w (coordPartial j (fun z ↦ M.meanFieldFlow z t a.2)) y +
    coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t a.1)) y *
      coordPartial w (fun z ↦ M.meanFieldFlow z t a.2) y
  have hg3 (a) : ContDiff ℝ ∞ (g3 a) :=
    ContDiff.coordPartial (ContDiff.coordPartial (ContDiff.coordPartial hg))
  have hH3 (a) : ContDiff ℝ ∞ (H3 a) := ((hφ1 i a.1.1).mul (hφ1 j a.1.2)).mul (hφ1 w a.2)
  have hg2 (a) : ContDiff ℝ ∞ (g2 a) := ContDiff.coordPartial (ContDiff.coordPartial hg)
  have hH2 (a) : ContDiff ℝ ∞ (H2 a) :=
    (((hφ2 w i a.1).mul (hφ1 j a.2)).add ((hφ1 i a.1).mul (hφ2 w j a.2))).add
      ((hφ2 j i a.1).mul (hφ1 w a.2))
  have hfn : coordPartial w (coordPartial j (coordPartial i (fun y ↦ g (M.meanFieldFlow y t)))) =
      fun y ↦ (∑ a, g3 a (M.meanFieldFlow y t) * H3 a y) +
        (∑ a, g2 a (M.meanFieldFlow y t) * H2 a y) +
        ∑ u, coordPartial u g (M.meanFieldFlow y t) *
          coordPartial w (coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u))) y := by
    ext y; rw [M.coordPartial3_comp_flow hg w j i y t, sum_triple, sum_pair]
    simp only [g3, H3, g2, H2, ← mul_assoc]
  have hsm3 : ContDiff ℝ ∞ (fun y ↦ ∑ a, g3 a (M.meanFieldFlow y t) * H3 a y) :=
    ContDiff.sum fun a _ ↦ ((hg3 a).comp (M.contDiff_meanFieldFlow t)).mul (hH3 a)
  have hsm2 : ContDiff ℝ ∞ (fun y ↦ ∑ a, g2 a (M.meanFieldFlow y t) * H2 a y) :=
    ContDiff.sum fun a _ ↦ ((hg2 a).comp (M.contDiff_meanFieldFlow t)).mul (hH2 a)
  have hsm1 : ContDiff ℝ ∞ (fun y ↦ ∑ u, coordPartial u g (M.meanFieldFlow y t) *
      coordPartial w (coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u))) y) :=
    ContDiff.sum fun u _ ↦
      ((ContDiff.coordPartial hg).comp (M.contDiff_meanFieldFlow t)).mul (hφ3 w j i u)
  simp only [iteratedCoordPartial_cons, iteratedCoordPartial_nil]
  change coordPartial l (coordPartial w (coordPartial j (coordPartial i
    (fun y ↦ g (M.meanFieldFlow y t))))) x = _
  rw [hfn, coordPartial_add l ((hsm3.add hsm2).differentiable (by simp) x)
    (hsm1.differentiable (by simp) x),
    coordPartial_add l (hsm3.differentiable (by simp) x) (hsm2.differentiable (by simp) x),
    M.coordPartial_sum_comp_flow_mul g3 H3 hg3 hH3 l x t,
    M.coordPartial_sum_comp_flow_mul g2 H2 hg2 hH2 l x t,
    M.coordPartial_sum_comp_flow_mul (fun u ↦ coordPartial u g)
      (fun u y ↦ coordPartial w (coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z t u))) y)
      (fun _ ↦ ContDiff.coordPartial hg) (fun u ↦ hφ3 w j i u) l x t]
  have hH3_d (a : ((Fin n × S) × (Fin n × S)) × (Fin n × S)) :=
    coordPartial_mul3 (hφ1 i a.1.1) (hφ1 j a.1.2) (hφ1 w a.2) l x
  have hH2_d (a) : coordPartial l (H2 a) x =
      coordPartial l (coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1))) x *
        coordPartial j (fun y ↦ M.meanFieldFlow y t a.2) x +
      coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1)) x *
        coordPartial l (coordPartial j (fun y ↦ M.meanFieldFlow y t a.2)) x +
      coordPartial l (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1)) x *
        coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t a.2)) x +
      coordPartial i (fun y ↦ M.meanFieldFlow y t a.1) x *
        coordPartial l (coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y t a.2))) x +
      coordPartial l (coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1))) x *
        coordPartial w (fun y ↦ M.meanFieldFlow y t a.2) x +
      coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t a.1)) x *
        coordPartial l (coordPartial w (fun y ↦ M.meanFieldFlow y t a.2)) x := by
    dsimp only [H2]
    rw [coordPartial_add l
      ((((hφ2 w i a.1).mul (hφ1 j a.2)).add ((hφ1 i a.1).mul (hφ2 w j a.2))).differentiable
        (by simp) x)
      (((hφ2 j i a.1).mul (hφ1 w a.2)).differentiable (by simp) x),
      coordPartial_add l (((hφ2 w i a.1).mul (hφ1 j a.2)).differentiable (by simp) x)
        (((hφ1 i a.1).mul (hφ2 w j a.2)).differentiable (by simp) x),
      coordPartial_mul l ((hφ2 w i a.1).differentiable (by simp) x)
        ((hφ1 j a.2).differentiable (by simp) x),
      coordPartial_mul l ((hφ1 i a.1).differentiable (by simp) x)
        ((hφ2 w j a.2).differentiable (by simp) x),
      coordPartial_mul l ((hφ2 j i a.1).differentiable (by simp) x)
        ((hφ1 w a.2).differentiable (by simp) x)]
    ring
  simp_rw [show ∀ a, coordPartial l (H3 a) x = _ from hH3_d, hH2_d, sum_triple, sum_pair]
  dsimp only [g3, H3, g2, H2, g]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← mul_assoc]
  abel

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
