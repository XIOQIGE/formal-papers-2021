module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_05532.PoincareCharts

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Walcher Normal Form and Variable-Speed Lyapunov Chart Stability Engines

Cubic-quadratic center-manifold normal form `walcherJet` (`\eqref{nfim2d}`--`\eqref{nfim1d}`)
and variable-speed Lyapunov chart-transfer asymptotic stability engines for Poincaré sphere
equilibria in charts $U_1$ and $U_2$ (`arXiv:2101.05532v1`, Appendix B).

## Main declarations

* `Papers.arxiv_2101_05532.walcherJet`, `walcherJet_invariance_isBigO_iff`,
  `walcherJet_reduced_cubic_isBigO`: planar normal form on an invariant manifold up to degree $3$.
* `Papers.arxiv_2101_05532.isLocallyAsymptoticallyStable_zero_of_lyapunov`,
  `Papers.arxiv_2101_05532.isSphereAsymptoticallyStableOn_of_chart_lyapunov`:
  variable-speed Lyapunov stability engines in Euclidean charts and on `poincareSphere`.

## Source correspondence

* `openMM1.tex` Appendix B, `\eqref{nfim2d}`--`\eqref{nfim1d}` (lines 973--985): `walcherJet`,
  `walcherJet_invariance_isBigO_iff`, `walcherJet_reduced_cubic_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Walcher Normal Form on an Invariant Manifold and Local Stability Engines -/

lemma isBigO_mul_pow_nhds_zero {P : ℝ → ℝ} (hP : Continuous P) (k : ℕ) :
    (fun z ↦ P z * z ^ k) =O[𝓝 (0 : ℝ)] (fun z ↦ z ^ k) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hP.continuousOn
  refine IsBigO.of_bound (max C 0)
    (Filter.eventually_of_mem (closedBall_mem_nhds (0 : ℝ) one_pos) fun z hz ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left _ _)) (norm_nonneg (z ^ k))

private lemma eq_zero_of_mul_sq_isBigO_cube {a : ℝ}
    (h : (fun z : ℝ ↦ a * z ^ 2) =O[𝓝 (0 : ℝ)] (fun z : ℝ ↦ z ^ 3)) : a = 0 := by
  rw [isBigO_iff] at h; obtain ⟨C, hC⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  by_contra ha; have hpos : 0 < |a| := abs_pos.mpr ha
  let z : ℝ := min (δ / 2) (|a| / (2 * max C 1))
  have hz_pos : 0 < z := lt_min (half_pos hδ) (div_pos hpos (by positivity))
  have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
                       exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hz_pos] at hb
  have hCz : C * z ≤ |a| / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hz_pos.le).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [(by positivity : (0 : ℝ) < max C 1).ne']))
  nlinarith [pow_pos hz_pos 2, show z ^ 3 = z * z ^ 2 by ring]

/-- Planar cubic-quadratic polynomial jet $(z_1', z_2')$ with a single zero and a single nonzero
eigenvalue $\lambda$ at the origin, used for normal-form reduction on a center manifold. -/
def walcherJet (lam α111 α112 α122 γ1111 α211 α212 α222 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (α111 * z.1 ^ 2 + 2 * α112 * z.1 * z.2 + α122 * z.2 ^ 2 + γ1111 * z.1 ^ 3,
   lam * z.2 + α211 * z.1 ^ 2 + 2 * α212 * z.1 * z.2 + α222 * z.2 ^ 2)

theorem walcherJet_def (lam α111 α112 α122 γ1111 α211 α212 α222 : ℝ) (z : ℝ × ℝ) :
    walcherJet lam α111 α112 α122 γ1111 α211 α212 α222 z =
      (α111 * z.1 ^ 2 + 2 * α112 * z.1 * z.2 + α122 * z.2 ^ 2 + γ1111 * z.1 ^ 3,
       lam * z.2 + α211 * z.1 ^ 2 + 2 * α212 * z.1 * z.2 + α222 * z.2 ^ 2) := by rfl

@[simp, grind =]
theorem walcherJet_fst (lam α111 α112 α122 γ1111 α211 α212 α222 : ℝ) (z : ℝ × ℝ) :
    (walcherJet lam α111 α112 α122 γ1111 α211 α212 α222 z).1 =
      α111 * z.1 ^ 2 + 2 * α112 * z.1 * z.2 + α122 * z.2 ^ 2 + γ1111 * z.1 ^ 3 := by rfl

@[simp, grind =]
theorem walcherJet_snd (lam α111 α112 α122 γ1111 α211 α212 α222 : ℝ) (z : ℝ × ℝ) :
    (walcherJet lam α111 α112 α122 γ1111 α211 α212 α222 z).2 =
      lam * z.2 + α211 * z.1 ^ 2 + 2 * α212 * z.1 * z.2 + α222 * z.2 ^ 2 := by rfl

/-- Along a quadratic graph $z_2 = c_2 z_1^2$, the tangency defect
$z_2'(z_1, c_2 z_1^2) - 2 c_2 z_1 z_1'(z_1, c_2 z_1^2)$ equals $(\lambda c_2 + \alpha_{211}) z_1^2
+ O(z_1^3)$ as $z_1 \to 0$, and is $O(z_1^3)$ for $\lambda \neq 0$ if and only if
$c_2 = -\alpha_{211} / \lambda$. -/
theorem walcherJet_invariance_isBigO_iff {lam : ℝ} (hlam : lam ≠ 0)
    (α111 α112 α122 γ1111 α211 α212 α222 c₂ : ℝ) :
    let F := walcherJet lam α111 α112 α122 γ1111 α211 α212 α222
    let res : ℝ → ℝ := fun z₁ ↦ (F (z₁, c₂ * z₁ ^ 2)).2 - (2 * c₂ * z₁) * (F (z₁, c₂ * z₁ ^ 2)).1
    (fun z₁ ↦ res z₁ - (lam * c₂ + α211) * z₁ ^ 2) =O[𝓝 (0 : ℝ)] (fun z₁ ↦ z₁ ^ 3) ∧
      (res =O[𝓝 (0 : ℝ)] (fun z₁ ↦ z₁ ^ 3) ↔ c₂ = -α211 / lam) := by
  intro F res
  let P : ℝ → ℝ := fun z₁ ↦
    2 * c₂ * (α212 - α111) + (α222 * c₂ ^ 2 - 2 * c₂ * γ1111 - 4 * α112 * c₂ ^ 2) * z₁ -
      2 * α122 * c₂ ^ 3 * z₁ ^ 2
  have hrem : ∀ z₁ : ℝ, res z₁ - (lam * c₂ + α211) * z₁ ^ 2 = P z₁ * z₁ ^ 3 := fun z₁ ↦ by
    dsimp only [res, F, P]; simp only [walcherJet_fst, walcherJet_snd]; ring
  have hO : (fun z₁ ↦ res z₁ - (lam * c₂ + α211) * z₁ ^ 2) =O[𝓝 (0 : ℝ)] (fun z₁ ↦ z₁ ^ 3) := by
    simpa only [hrem] using isBigO_mul_pow_nhds_zero (by dsimp only [P]; fun_prop) 3
  refine ⟨hO, ⟨fun hres ↦ ?_, fun hc ↦ ?_⟩⟩
  · have h0 := eq_zero_of_mul_sq_isBigO_cube (by simpa only [sub_sub_cancel] using hres.sub hO)
    exact (eq_div_iff hlam).mpr (by linarith)
  · have h0 : lam * c₂ + α211 = 0 := by rw [hc, mul_div_cancel₀ _ hlam]; ring
    simpa [h0] using hO

/-- Substituting the quadratic center-manifold approximation $z_2 = -(\alpha_{211}/\lambda) z_1^2$
into the first component of `walcherJet` yields the cubic normal form
$\alpha_{111} z_1^2 + (\gamma_{1111} - 2 \alpha_{112} \alpha_{211} / \lambda) z_1^3 + O(z_1^4)$.
-/
theorem walcherJet_reduced_cubic_isBigO (lam α111 α112 α122 γ1111 α211 α212 α222 : ℝ) :
    let F := walcherJet lam α111 α112 α122 γ1111 α211 α212 α222
    (fun z₁ ↦ (F (z₁, -(α211 / lam) * z₁ ^ 2)).1 -
        (α111 * z₁ ^ 2 + (γ1111 - 2 * α112 * α211 / lam) * z₁ ^ 3))
      =O[𝓝 (0 : ℝ)] (fun z₁ ↦ z₁ ^ 4) := by
  intro F
  have h : (fun z₁ : ℝ ↦ (F (z₁, -(α211 / lam) * z₁ ^ 2)).1 -
      (α111 * z₁ ^ 2 + (γ1111 - 2 * α112 * α211 / lam) * z₁ ^ 3)) =
      fun z₁ ↦ (α122 * (α211 / lam) ^ 2) * z₁ ^ 4 := by
    funext z₁; dsimp only [F]; simp only [walcherJet_fst]; ring
  rw [h]; exact isBigO_mul_pow_nhds_zero continuous_const 4

/-! #### Private ODE, Lyapunov, Chetaev, and Chart-Transfer Helpers -/

lemma abs_pair_le {a b x y M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a * x + b * y| ≤ M * |x| + M * |y| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by assumption) (abs_nonneg _))

lemma abs_triple_le {a b c x y z M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) : |a * x + b * y + c * z| ≤ M * |x| + M * |y| + M * |z| :=
  (abs_add_le _ _).trans (add_le_add (abs_pair_le ha hb)
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hc (abs_nonneg _))))

lemma young_abs_mul_le {a b ε : ℝ} (hε : 0 < ε) :
    |a| * |b| ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 := by
  have hid : 4 * ε * (ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 - |a| * |b|) =
      (2 * ε * |a| - |b|) ^ 2 := by
    rw [← sq_abs a, ← sq_abs b]; field_simp [hε.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg (2 * ε * |a| - |b|))
    (by positivity : 0 < 4 * ε)]

lemma pow_le_of_nonneg_le_one {x r₀ : ℝ} (hx : 0 ≤ x) (hr : x ≤ r₀) (hr1 : r₀ ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → x ^ k ≤ r₀
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa
  | k + 2, _ => by
      rw [pow_succ']
      exact (mul_le_mul (hr.trans hr1) (pow_le_of_nonneg_le_one hx hr hr1 (k + 1)
        (Nat.succ_pos k)) (pow_nonneg hx _) zero_le_one).trans_eq (one_mul r₀)

lemma exists_abs_le_on_unit {P : ℝ → ℝ} (hP : Continuous P) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℝ, |z| ≤ 1 → |P z| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hP.continuousOn
  exact ⟨max C 1, le_max_right _ _, fun z hz ↦
    (hC z (by simpa [Real.dist_eq] using hz)).trans (le_max_left _ _)⟩

lemma normalForm_lyap_bound {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) {m : ℕ}
    {w dw f2 : ℝ × ℝ → ℝ} {Cw M L : ℝ} (hCw : 0 < Cw) (hM : 1 ≤ M) (hL : 0 < L)
    (hw_le : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 → |w u| ≤ Cw * ‖u‖)
    (hw_id : ∀ u : ℝ × ℝ, |u.2| ≤ 1 →
      |dw u + α * w u| ≤ M * (|w u| + |u.2|) * |w u| + M * |u.2| ^ (m + 2))
    (hz_id : ∀ u : ℝ × ℝ, |u.2| ≤ 1 →
      |f2 u + ν * u.2 ^ (m + 2)| ≤ L * |w u| * |u.2| + M * |u.2| ^ (m + 3)) :
    ∃ (κ r₀ : ℝ), 0 < κ ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ u : ℝ × ℝ, ‖u‖ ≤ r₀ →
        |w u * dw u + κ * u.2 ^ m * f2 u + (α * w u ^ 2 + κ * ν * u.2 ^ (2 * m + 2))| ≤
          (3 * α / 4) * w u ^ 2 + (κ * ν / 2) * u.2 ^ (2 * m + 2) := by
  let κ := α * ν / (4 * L ^ 2)
  have hκ : 0 < κ := div_pos (mul_pos hα hν) (by positivity)
  let r₀ := min 1 (min (α / (4 * M * (Cw + 1))) (κ * ν / (4 * (κ * M + M ^ 2 / α))))
  have hr₀ : 0 < r₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨κ, r₀, hκ, hr₀, min_le_left _ _, fun u hu ↦ ?_⟩
  have hr₀1 : r₀ ≤ 1 := min_le_left _ _
  have hu2 : |u.2| ≤ r₀ := (le_max_right |u.1| |u.2|).trans (by simpa [Prod.norm_def] using hu)
  have hz1 : |u.2| ≤ 1 := hu2.trans hr₀1
  have hw_r₀ : |w u| ≤ Cw * r₀ := (hw_le u (hu.trans hr₀1)).trans
    (mul_le_mul_of_nonneg_left hu hCw.le)
  have hpe : ∀ k : ℕ, |u.2| ^ (2 * k) = u.2 ^ (2 * k) := fun k ↦ Even.pow_abs ⟨k, by omega⟩ u.2
  have hnn_z : 0 ≤ u.2 ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, ← hpe (m + 1)]; positivity
  have h1 : |w u * (dw u + α * w u)| ≤ (α / 2) * w u ^ 2 + (M ^ 2 / α) * u.2 ^ (2 * m + 4) := by
    have hmul : |w u * (dw u + α * w u)| ≤
        M * (|w u| + |u.2|) * w u ^ 2 + |w u| * (M * |u.2| ^ (m + 2)) := by
      rw [abs_mul, ← sq_abs (w u)]
      exact (mul_le_mul_of_nonneg_left (hw_id u hz1) (abs_nonneg _)).trans_eq (by ring)
    have hc1 : M * (|w u| + |u.2|) ≤ α / 4 := by
      have hle : r₀ ≤ α / (4 * M * (Cw + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      calc M * (|w u| + |u.2|) ≤ M * ((Cw + 1) * r₀) := by nlinarith
        _ ≤ M * ((Cw + 1) * (α / (4 * M * (Cw + 1)))) := by gcongr
        _ = α / 4 := by field_simp [(by positivity : M ≠ 0), (by positivity : Cw + 1 ≠ 0)]
    have hy := young_abs_mul_le (a := w u) (b := M * |u.2| ^ (m + 2)) (ε := α / 4) (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ M * |u.2| ^ (m + 2))] at hy
    have hp : (|u.2| ^ (m + 2)) ^ 2 = u.2 ^ (2 * m + 4) := by
      rw [← pow_mul, show (m + 2) * 2 = 2 * (m + 2) by omega, hpe (m + 2),
        show 2 * (m + 2) = 2 * m + 4 by omega]
    have hy_rhs : 1 / (4 * (α / 4)) * (M * |u.2| ^ (m + 2)) ^ 2 =
        M ^ 2 / α * u.2 ^ (2 * m + 4) := by rw [mul_pow, hp]; field_simp [hα.ne']
    linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg (w u))]
  have h2 : |κ * u.2 ^ m * (f2 u + ν * u.2 ^ (m + 2))| ≤
      (α / 4) * w u ^ 2 + (κ * ν / 4) * u.2 ^ (2 * m + 2) +
        κ * M * |u.2| * u.2 ^ (2 * m + 2) := by
    have hmul : |κ * u.2 ^ m * (f2 u + ν * u.2 ^ (m + 2))| ≤
        |w u| * (κ * L * |u.2| ^ (m + 1)) + κ * M * |u.2| * u.2 ^ (2 * m + 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hκ, abs_pow]
      have hb := mul_le_mul_of_nonneg_left (hz_id u hz1)
        (mul_nonneg hκ.le (pow_nonneg (abs_nonneg u.2) m))
      have hp : |u.2| ^ m * |u.2| ^ (m + 3) = |u.2| * u.2 ^ (2 * m + 2) := by
        rw [← pow_add, show m + (m + 3) = 2 * (m + 1) + 1 by omega, pow_succ', hpe (m + 1),
          show 2 * (m + 1) = 2 * m + 2 by omega]
      calc κ * |u.2| ^ m * |f2 u + ν * u.2 ^ (m + 2)|
          ≤ κ * |u.2| ^ m * (L * |w u| * |u.2| + M * |u.2| ^ (m + 3)) := hb
        _ = |w u| * (κ * L * (|u.2| ^ m * |u.2|)) + κ * M * (|u.2| ^ m * |u.2| ^ (m + 3)) := by
            ring
        _ = _ := by rw [← pow_succ, hp]; ring
    have hy := young_abs_mul_le (a := w u) (b := κ * L * |u.2| ^ (m + 1)) (ε := α / 4)
      (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ κ * L * |u.2| ^ (m + 1))] at hy
    have hp : (|u.2| ^ (m + 1)) ^ 2 = u.2 ^ (2 * m + 2) := by
      rw [← pow_mul, show (m + 1) * 2 = 2 * (m + 1) by omega, hpe (m + 1),
        show 2 * (m + 1) = 2 * m + 2 by omega]
    have hy_rhs : 1 / (4 * (α / 4)) * (κ * L * |u.2| ^ (m + 1)) ^ 2 =
        κ * ν / 4 * u.2 ^ (2 * m + 2) := by
      dsimp only [κ]; rw [mul_pow, mul_pow, hp]; field_simp [hα.ne', hL.ne']
    linarith
  have h3 : κ * M * |u.2| + (M ^ 2 / α) * u.2 ^ 2 ≤ κ * ν / 4 := by
    have hz2 : u.2 ^ 2 ≤ r₀ :=
      (sq_abs u.2).symm.trans_le (pow_le_of_nonneg_le_one (abs_nonneg u.2) hu2 hr₀1 2 (by omega))
    have hle : r₀ ≤ κ * ν / (4 * (κ * M + M ^ 2 / α)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < κ * M + M ^ 2 / α := by positivity
    calc κ * M * |u.2| + (M ^ 2 / α) * u.2 ^ 2
        ≤ κ * M * r₀ + (M ^ 2 / α) * r₀ := add_le_add
          (mul_le_mul_of_nonneg_left hu2 (by positivity))
          (mul_le_mul_of_nonneg_left hz2 (by positivity))
      _ = (κ * M + M ^ 2 / α) * r₀ := by ring
      _ ≤ (κ * M + M ^ 2 / α) * (κ * ν / (4 * (κ * M + M ^ 2 / α))) :=
          mul_le_mul_of_nonneg_left hle hden.le
      _ = κ * ν / 4 := by field_simp [hden.ne']
  have hsplit : w u * dw u + κ * u.2 ^ m * f2 u + (α * w u ^ 2 + κ * ν * u.2 ^ (2 * m + 2)) =
      w u * (dw u + α * w u) + κ * u.2 ^ m * (f2 u + ν * u.2 ^ (m + 2)) := by
    have hp : u.2 ^ m * (ν * u.2 ^ (m + 2)) = ν * u.2 ^ (2 * m + 2) := by
      rw [mul_left_comm, ← pow_add, show m + (m + 2) = 2 * m + 2 by omega]
    linear_combination -κ * hp
  have hp2 : u.2 ^ (2 * m + 4) = u.2 ^ 2 * u.2 ^ (2 * m + 2) := by
    rw [← pow_add, show 2 + (2 * m + 2) = 2 * m + 4 by omega]
  rw [hsplit]
  have htri := abs_add_le (w u * (dw u + α * w u)) (κ * u.2 ^ m * (f2 u + ν * u.2 ^ (m + 2)))
  rw [hp2] at h1; linarith [mul_le_mul_of_nonneg_right h3 hnn_z, sq_nonneg (w u)]

lemma snd_sign_preserve_of_factored {J : Set ℝ} (hJc : J.OrdConnected)
    {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hf2 : ∀ x, (f x).2 = g x * x.2)
    {u : ℝ → ℝ × ℝ} (hu : ∀ t ∈ J, HasDerivWithinAt u (f (u t)) J t) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) :
    ((u s).2 = 0 → (u t).2 = 0) ∧ (0 < (u s).2 → 0 < (u t).2) ∧
    ((u s).2 < 0 → (u t).2 < 0) ∧ (0 ≤ (u s).2 → 0 ≤ (u t).2) := by
  have hq : ContinuousOn (fun r ↦ g (u r)) J :=
    hg.comp_continuousOn fun r hr ↦ (hu r hr).continuousWithinAt
  have hP : ∀ r ∈ J, HasDerivWithinAt (fun τ ↦ (u τ).2) (g (u r) • (u r).2) J r := fun r hr ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r
      (hu r hr)).congr_deriv (by simp [hf2, smul_eq_mul])
  have heq : (u t).2 = Real.exp (∫ r in s..t, g (u r)) * (u s).2 := by
    simpa [smul_eq_mul] using
      TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hq hP hs ht
  have hexp : 0 < Real.exp (∫ r in s..t, g (u r)) := Real.exp_pos _
  exact ⟨fun h ↦ by simp [heq, h], fun h ↦ heq ▸ mul_pos hexp h,
    fun h ↦ heq ▸ mul_neg_of_pos_of_neg hexp h, fun h ↦ heq ▸ mul_nonneg hexp.le h⟩

lemma existsUnique_globalSolution_neg_sphereField (r : ReactionRates)
    (X₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = X₀ ∧ (∀ t : ℝ, HasDerivAt γ (-r.sphereField (γ t)) t) := by
  obtain ⟨δ, hδ0, hδ, -, -⟩ := r.existsUnique_globalSolution_sphereField X₀
  exact ⟨fun t ↦ δ (-t), by simpa using hδ0, fun t ↦
    ((hδ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)⟩

lemma sphere_mem_of_deriv (r : ReactionRates) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t)
    (hγ0 : γ 0 ∈ poincareSphere) (t : ℝ) : γ t ∈ poincareSphere := by
  rw [poincareSphere_def, mem_sphere_zero_iff_norm] at hγ0 ⊢
  simpa [hγ0] using r.norm_eq_of_hasDerivAt_sphereField convex_univ (mem_univ 0)
    (fun s _ ↦ hγ s) t (mem_univ t)

lemma sphere_mem_of_neg_deriv (r : ReactionRates) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (-r.sphereField (γ t)) t)
    (hγ0 : γ 0 ∈ poincareSphere) (t : ℝ) : γ t ∈ poincareSphere := by
  simpa using sphere_mem_of_deriv r (γ := fun s ↦ γ (-s))
    (fun s ↦ ((hγ (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp))
    (by simpa using hγ0) (-t)

private lemma lyapunov_compact_min {S : Set (ℝ × ℝ)} (hS : IsClosed S) {V : ℝ × ℝ → ℝ}
    (hV : Continuous V) {r₀ : ℝ} (hVpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < V u)
    {ε : ℝ} (hε : 0 < ε) : ∃ m > 0, ∀ u ∈ S, ε ≤ ‖u‖ → ‖u‖ ≤ r₀ → m ≤ V u := by
  let K : Set (ℝ × ℝ) := S ∩ closedBall 0 r₀ ∩ {u | ε ≤ ‖u‖}
  have hK : IsCompact K := ((isCompact_closedBall (0 : ℝ × ℝ) r₀).inter_left hS).inter_right
    (isClosed_le continuous_const continuous_norm)
  by_cases hne : K.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hne hV.continuousOn
    have hu_ne : u₀ ≠ 0 := fun h0 ↦ by have hge : ε ≤ ‖u₀‖ := hu₀.2; simp [h0] at hge; linarith
    exact ⟨V u₀, hVpos u₀ hu₀.1.1 hu_ne (mem_closedBall_zero_iff.mp hu₀.1.2),
      fun u hu1 hu2 hu3 ↦ hmin ⟨⟨hu1, mem_closedBall_zero_iff.mpr hu3⟩, hu2⟩⟩
  · exact ⟨1, one_pos, fun u hu1 hu2 hu3 ↦
      False.elim (hne ⟨u, ⟨hu1, mem_closedBall_zero_iff.mpr hu3⟩, hu2⟩)⟩

lemma first_hit_closed_Icc {T : ℝ} {B : Set ℝ} (hB_cl : IsClosed B)
    (hB_sub : B ⊆ Icc 0 T) (h0 : 0 ∉ B) (hB_ne : B.Nonempty) :
    ∃ t₁ ∈ B, 0 < t₁ ∧ ∀ s ∈ Ico 0 t₁, s ∉ B := by
  have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ (hB_sub hs).1⟩
  have ht₁_mem : sInf B ∈ B := hB_cl.csInf_mem hB_ne hB_bdd
  exact ⟨sInf B, ht₁_mem, lt_of_le_of_ne (hB_sub ht₁_mem).1 fun h ↦ h0 (h ▸ ht₁_mem),
    fun s hs hsB ↦ not_lt_of_ge (csInf_le hB_bdd hsB) hs.2⟩

private lemma antitone_Icc_of_deriv_nonpos {T : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Icc 0 T) s)
    (hle : ∀ s ∈ Icc 0 T, g' s ≤ 0) : AntitoneOn g (Icc 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hle s (interior_subset hs))

lemma monotone_Icc_of_deriv_nonneg {T : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Icc 0 T) s)
    (hge : ∀ s ∈ Icc 0 T, 0 ≤ g' s) : MonotoneOn g (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hge s (interior_subset hs))

private lemma varSpeed_lyapunov_trap {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {f : ℝ × ℝ → ℝ × ℝ} {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hV0 : V 0 = 0) (hV : Continuous V) (hVd : ∀ u, HasFDerivAt V (V' u) u)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hVpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < V u)
    (hdec : ∀ u ∈ S, ‖u‖ ≤ r₀ → V' u (f u) ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < min ε (r₀ / 2) ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ {u : ℝ → ℝ × ℝ} {σ : ℝ → ℝ},
      (∀ t ∈ Icc 0 T, u t ∈ S) → (∀ t ∈ Icc 0 T, 0 ≤ σ t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (σ t • f (u t)) (Icc 0 T) t) →
      ‖u 0‖ < δ → ∀ t ∈ Icc 0 T, ‖u t‖ < min ε (r₀ / 2) := by
  let ε₁ := min (ε / 2) (r₀ / 4)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hε) (by positivity)
  have hε₁_lt : ε₁ < min ε (r₀ / 2) := lt_min
    ((min_le_left _ _).trans_lt (half_lt_self hε)) ((min_le_right _ _).trans_lt (by linarith))
  have hε₁_r₀ : ε₁ ≤ r₀ := (min_le_right _ _).trans (by linarith)
  obtain ⟨m, hm, hmin⟩ := lyapunov_compact_min hS hV hVpos hε₁
  obtain ⟨δ₀, hδ₀, hVlt⟩ := Metric.continuous_iff.mp hV 0 m hm
  refine ⟨min δ₀ ε₁, lt_min hδ₀ hε₁, (min_le_right _ _).trans_lt hε₁_lt,
    fun {T} _ {u σ} huS hσ hu hu0 t ht ↦ ?_⟩
  by_contra hnot
  have hcu : ContinuousOn (fun s ↦ ‖u s‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn fun s hs ↦ (hu s hs).continuousWithinAt
  obtain ⟨t₁, ht₁B, ht₁_pos, hlt⟩ := first_hit_closed_Icc
    (hcu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    (fun h ↦ not_lt_of_ge h.2 (hu0.trans_le (min_le_right _ _)))
    ⟨t, ht, hε₁_lt.le.trans (not_lt.mp hnot)⟩
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁B.1.2
  have ht₁_le : ‖u t₁‖ ≤ ε₁ := by
    have hnhds : Icc 0 T ∈ 𝓝[<] t₁ := mem_nhdsLT_iff_exists_Ioo_subset.mpr
      ⟨0, ht₁_pos, fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁B.1.2⟩⟩
    exact le_of_tendsto ((hcu t₁ ht₁B.1).mono_left (nhdsWithin_le_iff.mpr hnhds))
      (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
        fun s hs1 hs2 ↦ le_of_not_ge fun hge ↦ hlt s ⟨hs1.le, hs2⟩
          ⟨⟨hs1.le, hs2.le.trans ht₁B.1.2⟩, hge⟩)
  have hnorm_le : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ r₀ := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ ht₁_le.trans hε₁_r₀) fun hslt ↦
      (le_of_not_ge fun hge ↦ hlt s ⟨hs.1, hslt⟩ ⟨hsub hs, hge⟩).trans hε₁_r₀
  have hVd_on : ∀ s ∈ Icc 0 t₁, HasDerivWithinAt (fun τ ↦ V (u τ))
      (σ s * V' (u s) (f (u s))) (Icc 0 t₁) s := fun s hs ↦
    ((hVd (u s)).comp_hasDerivWithinAt s ((hu s (hsub hs)).mono hsub)).congr_deriv
      (by simp [map_smul, smul_eq_mul])
  have hV_t₁ := antitone_Icc_of_deriv_nonpos hVd_on (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
    (hσ s (hsub hs)) (hdec (u s) (huS s (hsub hs)) (hnorm_le s hs)))
    ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  have hd := hVlt (u 0) (by simpa [dist_zero_right] using hu0.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hV0, sub_zero] at hd
  linarith [hmin (u t₁) (huS t₁ ht₁B.1) ht₁B.2 (ht₁_le.trans hε₁_r₀), (le_abs_self _).trans_lt hd]

private lemma varSpeed_lyapunov_tendsto {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {f : ℝ × ℝ → ℝ × ℝ} {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hV0 : V 0 = 0) (hV : Continuous V) (hVd : ∀ u, HasFDerivAt V (V' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    (hVpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < V u)
    (hDpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u)
    (hdec : ∀ u ∈ S, ‖u‖ ≤ r₀ → V' u (f u) ≤ -D u)
    {u : ℝ → ℝ × ℝ} {σ : ℝ → ℝ} (huS : ∀ t ≥ 0, u t ∈ S)
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ r₀ / 2) (hσ : ∀ t ≥ 0, c₀ ≤ σ t)
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (σ t • f (u t)) (Ici 0) t) :
    Tendsto u atTop (𝓝 0) := by
  have hdec0 : ∀ y ∈ S, ‖y‖ ≤ r₀ → V' y (f y) ≤ 0 := fun y hyS hy ↦ by
    linarith [hdec y hyS hy, hD_nn y]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, -, htrap⟩ := varSpeed_lyapunov_trap hS hV0 hV hVd hr₀ hVpos hdec0 hε
  suffices hex : ∃ t₀ ≥ 0, ‖u t₀‖ < δ by
    obtain ⟨t₀, ht₀, hut₀⟩ := hex; refine ⟨t₀, fun t ht ↦ ?_⟩
    have hsh : ∀ s ∈ Icc 0 (t - t₀), HasDerivWithinAt (fun τ ↦ u (τ + t₀))
        (σ (s + t₀) • f (u (s + t₀))) (Icc 0 (t - t₀)) s := fun s hs ↦
      (((hu (s + t₀) (show 0 ≤ s + t₀ by linarith [hs.1])).scomp s ((hasDerivAt_id s).add_const
        t₀).hasDerivWithinAt (fun τ (hτ : τ ∈ Icc 0 (t - t₀)) ↦
          show 0 ≤ τ + t₀ by linarith [hτ.1]))).congr_deriv (by simp)
    have hlt := htrap (sub_nonneg.mpr ht) (fun s hs ↦ huS (s + t₀) (by linarith [hs.1]))
      (fun s hs ↦ hc₀.le.trans (hσ (s + t₀) (by linarith [hs.1]))) hsh
      (by simpa using hut₀) (t - t₀) ⟨sub_nonneg.mpr ht, le_rfl⟩
    simpa [dist_zero_right, sub_add_cancel] using hlt.trans_le (min_le_left _ _)
  by_contra hno; push Not at hno
  obtain ⟨η, hη, hDmin⟩ := lyapunov_compact_min hS hD hDpos hδ
  let T : ℝ := max (V (u 0)) 0 / (c₀ * η) + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  have hgd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ V (u τ) + c₀ * η * τ)
      (σ s * V' (u s) (f (u s)) + c₀ * η) (Icc 0 T) s := fun s hs ↦
    (((hVd (u s)).comp_hasDerivWithinAt s ((hu s hs.1).mono
      (fun τ (hτ : τ ∈ Icc 0 T) ↦ hτ.1))).congr_deriv (by simp [map_smul, smul_eq_mul])).add
      (((hasDerivAt_id s).const_mul (c₀ * η)).hasDerivWithinAt.congr_deriv (by ring))
  have hle := antitone_Icc_of_deriv_nonpos hgd (fun s hs ↦ by
    have hDs := hDmin (u s) (huS s hs.1) (hno s hs.1) ((hu_bd s hs.1).trans (by linarith))
    have hVs := (hdec (u s) (huS s hs.1) ((hu_bd s hs.1).trans (by linarith))).trans
      (neg_le_neg hDs)
    nlinarith [hσ s hs.1]) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have hVT : 0 ≤ V (u T) := by
    by_cases h0 : u T = 0
    · simp [h0, hV0]
    · exact (hVpos (u T) (huS T hT.le) h0 ((hu_bd T hT.le).trans (by linarith))).le
  have hmul : c₀ * η * T = max (V (u 0)) 0 + c₀ * η := by
    dsimp only [T]; field_simp [(mul_pos hc₀ hη).ne']
  dsimp only at hle; linarith [le_max_left (V (u 0)) 0, mul_pos hc₀ hη]

lemma isLocallyAsymptoticallyStable_zero_of_lyapunov
    {f : ℝ × ℝ → ℝ × ℝ} (hf0 : f 0 = 0)
    {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hV0 : V 0 = 0) (hV : Continuous V) (hVd : ∀ u, HasFDerivAt V (V' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hVpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < V u) (hDpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u)
    (hdec : ∀ u, ‖u‖ ≤ r₀ → V' u (f u) ≤ -D u) :
    ODE.IsLocallyAsymptoticallyStable f 0 := by
  have hdec0 : ∀ u ∈ (univ : Set (ℝ × ℝ)), ‖u‖ ≤ r₀ → V' u (f u) ≤ 0 := fun u _ hu ↦ by
    linarith [hdec u hu, hD_nn u]
  have hstab : ODE.IsLyapunovStable f 0 := by
    refine ODE.isLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, -, htrap⟩ := varSpeed_lyapunov_trap isClosed_univ hV0 hV hVd hr₀
      (fun u _ ↦ hVpos u) hdec0 hε
    refine ⟨δ, hδ, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hlt := htrap hT (fun _ _ ↦ mem_univ _) (fun _ _ ↦ zero_le_one)
      (fun s hs ↦ by simpa using hx.hasDerivWithinAt hs) (by simpa using hx0) t ht
    simpa using hlt.trans_le (min_le_left _ _)
  obtain ⟨δ, hδ, -, htrap⟩ := varSpeed_lyapunov_trap isClosed_univ hV0 hV hVd hr₀
    (fun u _ ↦ hVpos u) hdec0 (half_pos hr₀)
  refine ODE.isLocallyAsymptoticallyStable_iff.mpr ⟨hstab, δ, hδ, fun x hx hx0 ↦ ?_⟩
  have hbd : ∀ t ≥ 0, ‖x t‖ ≤ r₀ / 2 := fun t ht ↦
    (htrap ht (fun _ _ ↦ mem_univ _) (fun _ _ ↦ zero_le_one)
      (fun s hs ↦ by simpa using (hx.restrict_Icc ht).hasDerivWithinAt hs)
      (by simpa using hx0) t ⟨ht, le_rfl⟩).le.trans (min_le_left _ _)
  exact varSpeed_lyapunov_tendsto isClosed_univ hV0 hV hVd hD hD_nn hr₀ one_pos
    (fun u _ ↦ hVpos u) (fun u _ ↦ hDpos u) (fun u _ ↦ hdec u) (fun _ _ ↦ mem_univ _) hbd
    (fun _ _ ↦ le_rfl) (fun t ht ↦ by simpa using hx.hasDerivWithinAt ht)

lemma isSphereAsymptoticallyStableOn_of_chart_lyapunov
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {X₀ : EuclideanSpace ℝ (Fin 3)}
    {proj : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    {lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {coord : Fin 3} {u₀ : ℝ × ℝ}
    (hX₀ : X₀ ∈ Ω) (hFX₀ : F X₀ = 0) (hlift_u0 : lift u₀ = X₀) (hpos_c : 0 < X₀ coord)
    (hlift_cont : Continuous lift)
    (hproj_cont : ∀ X : EuclideanSpace ℝ (Fin 3), X coord ≠ 0 → ContinuousAt proj X)
    (hproj_X0 : proj X₀ = u₀)
    (hlift_proj : ∀ X ∈ poincareSphere, 0 < X coord → lift (proj X) = X)
    {S : Set (ℝ × ℝ)} (hS : IsClosed S) {f : ℝ × ℝ → ℝ × ℝ}
    (hsphere : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω →
      ∀ t, γ t ∈ poincareSphere)
    (hS_inv : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω →
      ∀ t ≥ 0, 0 < γ t coord → proj (γ t) - u₀ ∈ S)
    (hconj : ∀ {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t ∈ J, γ t ∈ poincareSphere) → (∀ t ∈ J, γ t coord ≠ 0) →
      (∀ t ∈ J, HasDerivWithinAt γ (F (γ t)) J t) →
      ∀ t ∈ J, HasDerivWithinAt (fun s ↦ proj (γ s) - u₀)
        ((γ t coord) • f (proj (γ t) - u₀)) J t)
    {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hV0 : V 0 = 0) (hV : Continuous V) (hVd : ∀ u, HasFDerivAt V (V' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hVpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < V u)
    (hDpos : ∀ u ∈ S, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u)
    (hdec : ∀ u ∈ S, ‖u‖ ≤ r₀ → V' u (f u) ≤ -D u) :
    IsSphereAsymptoticallyStableOn F Ω X₀ := by
  let c₀ : ℝ := X₀ coord / 2
  have hc₀ : 0 < c₀ := half_pos hpos_c
  have hlc : Continuous (fun v : ℝ × ℝ ↦ lift (v + u₀) coord) :=
    ((EuclideanSpace.proj coord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).comp
      (hlift_cont.comp (continuous_id.add continuous_const))
  obtain ⟨r₁, hr₁, hcoord_gt⟩ := Metric.continuous_iff.mp hlc 0 (X₀ coord / 2) hc₀
  have hdec0 : ∀ u ∈ S, ‖u‖ ≤ r₀ → V' u (f u) ≤ 0 := fun u huS hu ↦ by
    linarith [hdec u huS hu, hD_nn u]
  have hcore : ∀ ε_c > 0, ε_c ≤ min (r₀ / 2) (r₁ / 2) → ∃ δ_s > 0,
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω →
        ‖γ 0 - X₀‖ < δ_s → ∀ t ≥ 0, c₀ ≤ γ t coord ∧ ‖proj (γ t) - u₀‖ < ε_c := by
    intro ε_c hε_c hε_le
    obtain ⟨δ_c, hδ_c, hδ_lt, htrap⟩ := varSpeed_lyapunov_trap hS hV0 hV hVd hr₀ hVpos hdec0 hε_c
    obtain ⟨δ₁, hδ₁, hp_lt⟩ := Metric.continuousAt_iff.mp
      ((hproj_cont X₀ hpos_c.ne').sub
        (continuousAt_const : ContinuousAt (fun _ ↦ u₀) X₀)) δ_c hδ_c
    refine ⟨min δ₁ (X₀ coord / 2), lt_min hδ₁ hc₀, fun γ hγ hγ0 h0 t ht ↦ ?_⟩
    have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
    let πc : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj coord
    let O : Set (EuclideanSpace ℝ (Fin 3)) := {X | X₀ coord / 3 < X coord}
    have hO : IsOpen O := isOpen_lt continuous_const πc.continuous
    have hcontO : ContinuousOn (fun X ↦ ‖proj X - u₀‖) O := fun X hX ↦
      ((hproj_cont X (by linarith [show X₀ coord / 3 < X coord from hX])).sub
        continuousAt_const).norm.continuousWithinAt
    let U : Set (EuclideanSpace ℝ (Fin 3)) := O ∩ (fun X ↦ ‖proj X - u₀‖) ⁻¹' Iio ε_c
    have hU : IsOpen U := hcontO.isOpen_inter_preimage hO isOpen_Iio
    have hcoord_of_U : ∀ s, γ s ∈ U → c₀ < γ s coord := fun s hsU ↦ by
      have hspos : 0 < γ s coord := by linarith [show X₀ coord / 3 < γ s coord from hsU.1]
      have hlp : lift ((proj (γ s) - u₀) + u₀) = γ s := by
        simpa [sub_add_cancel] using hlift_proj (γ s) (hsphere γ hγ hγ0 s) hspos
      have hd := hcoord_gt (proj (γ s) - u₀) (by
        simpa [dist_zero_right] using hsU.2.trans_le (hε_le.trans
          ((min_le_right _ _).trans (by linarith))))
      dsimp only [hlc, c₀] at hd ⊢; rw [Real.dist_eq, zero_add, hlift_u0, hlp] at hd
      linarith [(abs_lt.mp hd).1]
    have hp0 : ‖proj (γ 0) - u₀‖ < δ_c := by
      simpa [hproj_X0, dist_eq_norm] using
        hp_lt (by simpa [dist_eq_norm] using h0.trans_le (min_le_left _ _))
    have h0U : γ 0 ∈ U := by
      have h0c : |γ 0 coord - X₀ coord| < X₀ coord / 2 :=
        (PiLp.norm_apply_le (γ 0 - X₀) coord).trans_lt (h0.trans_le (min_le_right _ _))
      exact ⟨show X₀ coord / 3 < γ 0 coord by
        have hsub : (γ 0 - X₀) coord = γ 0 coord - X₀ coord := rfl
        linarith [(abs_lt.mp (hsub ▸ h0c)).1], hp0.trans (hδ_lt.trans_le (min_le_left _ _))⟩
    suffices htU : γ t ∈ U from ⟨(hcoord_of_U t htU).le, htU.2⟩
    by_contra hnotU
    obtain ⟨t₁, ht₁B, ht₁_pos, hlt⟩ := first_hit_closed_Icc
      (isClosed_Icc.inter (hU.isClosed_compl.preimage hcγ)) inter_subset_left
      (fun h ↦ h.2 h0U) ⟨t, ⟨ht, le_rfl⟩, hnotU⟩
    have hc_on : ∀ s ∈ Ico 0 t₁, c₀ ≤ γ s coord := fun s hs ↦
      (hcoord_of_U s (by_contra fun hn ↦ hlt s hs ⟨⟨hs.1, hs.2.le.trans ht₁B.1.2⟩, hn⟩)).le
    have hc_t₁ : c₀ ≤ γ t₁ coord := ge_of_tendsto
      (((πc.continuous.comp hcγ).continuousAt).mono_left (nhdsWithin_le_nhds (s := Iio t₁)))
      (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
        fun s hs1 (hs2 : s < t₁) ↦ hc_on s ⟨hs1.le, hs2⟩)
    have hc_Icc : ∀ s ∈ Icc 0 t₁, c₀ ≤ γ s coord := fun s hs ↦
      (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hc_t₁) (fun h ↦ hc_on s ⟨hs.1, h⟩)
    have hlt_t₁ := htrap ht₁_pos.le
      (fun s hs ↦ hS_inv γ hγ hγ0 s hs.1 (hc₀.trans_le (hc_Icc s hs)))
      (fun s hs ↦ hc₀.le.trans (hc_Icc s hs))
      (hconj (fun s (_ : s ∈ Icc 0 t₁) ↦ hsphere γ hγ hγ0 s)
        (fun s hs ↦ (hc₀.trans_le (hc_Icc s hs)).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt))
      hp0 t₁ ⟨ht₁_pos.le, le_rfl⟩
    exact ht₁B.2 ⟨show X₀ coord / 3 < γ t₁ coord by dsimp only [c₀] at hc_t₁; linarith [hpos_c],
      hlt_t₁.trans_le (min_le_left _ _)⟩
  have hstab : IsSphereStableOn F Ω X₀ := by
    rw [isSphereStableOn_def]; refine ⟨hX₀, hFX₀, fun ε hε ↦ ?_⟩
    obtain ⟨η_c, hη_c, hlift_lt⟩ := Metric.continuous_iff.mp hlift_cont u₀ ε hε
    obtain ⟨δ_s, hδ_s, hrun⟩ := hcore (min η_c (min (r₀ / 2) (r₁ / 2)))
      (lt_min hη_c (lt_min (half_pos hr₀) (half_pos hr₁))) (min_le_right _ _)
    refine ⟨δ_s, hδ_s, fun γ hγ hγ0 h0 t ht ↦ ?_⟩
    obtain ⟨hct, hpt⟩ := hrun γ hγ hγ0 h0 t ht
    have hlp := hlift_proj (γ t) (hsphere γ hγ hγ0 t) (hc₀.trans_le hct)
    have hd := hlift_lt (proj (γ t)) (by rw [dist_eq_norm]; exact hpt.trans_le (min_le_left _ _))
    rwa [hlift_u0, hlp, dist_eq_norm] at hd
  obtain ⟨δ_attr, hδ_attr, hrun⟩ := hcore (min (r₀ / 2) (r₁ / 2))
    (lt_min (half_pos hr₀) (half_pos hr₁)) le_rfl
  rw [isSphereAsymptoticallyStableOn_def]
  refine ⟨hstab, δ_attr, hδ_attr, fun γ hγ hγ0 h0 ↦ ?_⟩
  have hrun' := hrun γ hγ hγ0 h0
  have htend := varSpeed_lyapunov_tendsto hS hV0 hV hVd hD hD_nn hr₀ hc₀ hVpos hDpos hdec
    (fun t ht ↦ hS_inv γ hγ hγ0 t ht (hc₀.trans_le (hrun' t ht).1))
    (fun t ht ↦ (hrun' t ht).2.le.trans (min_le_left _ _))
    (fun t ht ↦ (hrun' t ht).1)
    (hconj (fun s (_ : s ∈ Ici 0) ↦ hsphere γ hγ hγ0 s)
      (fun s hs ↦ (hc₀.trans_le (hrun' s hs).1).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt))
  have hptend : Tendsto (fun t ↦ proj (γ t)) atTop (𝓝 u₀) := by
    simpa [sub_add_cancel] using htend.add_const u₀
  exact (hlift_u0 ▸ (hlift_cont.tendsto u₀).comp hptend).congr'
    (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht ↦
      hlift_proj (γ t) (hsphere γ hγ hγ0 t) (hc₀.trans_le (hrun' t ht).1))


end Papers.arxiv_2101_05532
