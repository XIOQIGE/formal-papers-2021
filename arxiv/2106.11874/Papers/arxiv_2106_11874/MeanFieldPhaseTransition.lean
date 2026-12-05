module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11874.VariationalFunctional
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mean-Field Approximation and Phase Transition

Formalizes the mean-field (Curie–Weiss / van der Waals lattice gas) variational problem
$\lambda_{\mathrm{vdW}}(\rho,\beta) = \sup_{0\le x\le 1}\{\log\rho\cdot x + k\beta x^2 - I(x)\}$,
boundary exclusion, the stationary equation $\log\rho = -2k\beta x + \log(x/(1-x))$, uniqueness
in the subcritical/critical regime $0 \le \beta \le 2/k$, the first-order phase transition
between `vdwLowerRoot` and `vdwUpperRoot` for $\beta > 2/k$, the coexistence curve
$\log\rho + k\beta = 0$ via $\Delta = \tanh(\frac{1}{2}k\beta\Delta)$, the critical point
$(\exp(-2), 2/k)$, the coexistence strip where $x_1 < x_2$ strictly, and non-differentiability
of $\lambda_{\mathrm{vdW}}$ along the coexistence curve in both $\beta$ and $\rho$.

## Main declarations

* `Papers.arxiv_2106_11874.vdwObjective`, `lyapunovVdW`, `vdwObjective_eq_landauFunctional`,
  `vdwObjective_sub_one_sub`
* `Papers.arxiv_2106_11874.IsVdWStationary`, `vdwObjective_of_isVdWStationary`,
  `not_isMaxOn_zero_vdwObjective`, `not_isMaxOn_one_vdwObjective`
* `Papers.arxiv_2106_11874.vdwLowerRoot`, `vdwUpperRoot`, `isVdWStationary_vdwLowerRoot`,
  `isVdWStationary_vdwUpperRoot`
* `Papers.arxiv_2106_11874.existsUnique_isVdWStationary_of_mul_le_two`,
  `prop_CW_subcritical`, `prop_CW_supercritical_gt`, `prop_CW_supercritical_lt`
* `Papers.arxiv_2106_11874.vdwSpinodalLower`, `vdwSpinodalUpper`, `vdwStripHalfWidth`,
  `vdwLowerRoot_lt_vdwUpperRoot_iff`
* `Papers.arxiv_2106_11874.existsUnique_tanh_eq_of_two_lt`,
  `not_exists_tanh_eq_of_le_two`, `prop_CW_coexistence`
* `Papers.arxiv_2106_11874.critical_point_roots`, `critical_point_lyapunovVdW`
* `Papers.arxiv_2106_11874.continuous_lyapunovVdW`,
  `not_differentiableAt_lyapunovVdW_beta`, `not_differentiableAt_lyapunovVdW_rho`

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 4.3 (``, Proposition 8 ``, ``,
    ``)
  - Section 5 (``)

## Formalization Notes

* In Proposition 8(i) (``, `paper.tex:798-812`), the text writes $x_1 < x_2$ for
  the smallest and largest roots of `` for all $\beta > 2/k$. In fact, strict
  separation $x_1 < x_2$ holds precisely inside the closed spinodal strip
  $|\log\rho + k\beta| \le \theta_0(k\beta)$ (`vdwLowerRoot_lt_vdwUpperRoot_iff`, including along
  $\log\rho + k\beta = 0$), whereas outside this strip (`|log ρ + k β| > vdwStripHalfWidth (k β)`)
  there is a unique root $x_1 = x_2$.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2106_11874

section MeanFieldObjective

/-- Mean-field (van der Waals) variational objective
`x ↦ log ρ * x + k * β * x ^ 2 - ouEntropy x`. -/
def vdwObjective (k ρ β x : ℝ) : ℝ := Real.log ρ * x + k * β * x ^ 2 - ouEntropy x

theorem vdwObjective_def (k ρ β : ℝ) :
    vdwObjective k ρ β = fun x ↦ Real.log ρ * x + k * β * x ^ 2 - ouEntropy x := by
  unfold vdwObjective; rfl

@[simp]
theorem vdwObjective_apply (k ρ β x : ℝ) :
    vdwObjective k ρ β x = Real.log ρ * x + k * β * x ^ 2 - ouEntropy x := by
  unfold vdwObjective; rfl

@[fun_prop]
theorem continuous_vdwObjective (k ρ β : ℝ) : Continuous (vdwObjective k ρ β) := by
  rw [vdwObjective_def]; fun_prop

/-- Link between `vdwObjective` and `landauFunctional` evaluated on linear profiles `t ↦ x * t`
when `k = ∫ y in 0..1, ∫ z in 0..1, K y z`. -/
theorem vdwObjective_eq_landauFunctional {K : ℝ → ℝ → ℝ} {k : ℝ}
    (hk : k = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, K y z) (ρ β x : ℝ) :
    vdwObjective k ρ β x = landauFunctional K ρ β (fun t ↦ x * t) := by
  rw [vdwObjective_apply, landauFunctional_const_mul, ← hk]; ring

theorem vdwObjective_zero (k ρ β : ℝ) : vdwObjective k ρ β 0 = 0 := by
  simp [vdwObjective_apply]

theorem vdwObjective_one (k ρ β : ℝ) : vdwObjective k ρ β 1 = Real.log ρ + k * β := by
  simp [vdwObjective_apply]

/-- Reflection symmetry of `vdwObjective` around `x = 1 / 2`. -/
theorem vdwObjective_sub_one_sub (k ρ β x : ℝ) :
    vdwObjective k ρ β x - vdwObjective k ρ β (1 - x) =
      (2 * x - 1) * (Real.log ρ + k * β) := by
  simp only [vdwObjective_apply, ouEntropy_one_sub]; ring

/-- Mean-field (van der Waals) Lyapunov exponent
`λ_vdW(ρ, β) = sSup (vdwObjective k ρ β '' Icc 0 1)`. -/
def lyapunovVdW (k ρ β : ℝ) : ℝ := sSup (vdwObjective k ρ β '' Icc (0 : ℝ) 1)

theorem lyapunovVdW_def (k ρ β : ℝ) :
    lyapunovVdW k ρ β = sSup (vdwObjective k ρ β '' Icc (0 : ℝ) 1) := by unfold lyapunovVdW; rfl

theorem bddAbove_vdwObjective_Icc (k ρ β : ℝ) :
    BddAbove (vdwObjective k ρ β '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_vdwObjective k ρ β)).bddAbove

theorem exists_isMaxOn_vdwObjective (k ρ β : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x :=
  isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ (continuous_vdwObjective k ρ β).continuousOn

theorem vdwObjective_le_lyapunovVdW {k ρ β x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    vdwObjective k ρ β x ≤ lyapunovVdW k ρ β := by
  rw [lyapunovVdW_def]
  exact le_csSup (bddAbove_vdwObjective_Icc k ρ β) ⟨x, hx, rfl⟩

theorem lyapunovVdW_eq_of_isMaxOn {k ρ β x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x) :
    lyapunovVdW k ρ β = vdwObjective k ρ β x := by
  refine le_antisymm ?_ (vdwObjective_le_lyapunovVdW hx)
  rw [lyapunovVdW_def]
  exact csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

private theorem abs_lyapunovVdW_sub_le_beta (k ρ b₁ b₂ : ℝ) :
    |lyapunovVdW k ρ b₁ - lyapunovVdW k ρ b₂| ≤ |k| * |b₁ - b₂| := by
  have hhalf : ∀ u v : ℝ, lyapunovVdW k ρ u - lyapunovVdW k ρ v ≤ |k| * |u - v| := by
    intro u v
    obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ u
    have h1 := lyapunovVdW_eq_of_isMaxOn hx hmax
    have h2 := vdwObjective_le_lyapunovVdW (k := k) (ρ := ρ) (β := v) hx
    have hdiff : vdwObjective k ρ u x - vdwObjective k ρ v x = k * (u - v) * x ^ 2 := by
      simp [vdwObjective_apply]; ring
    have hbd : k * (u - v) * x ^ 2 ≤ |k| * |u - v| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith [hx.1, hx.2])
    linarith
  exact abs_sub_le_iff.mpr ⟨hhalf b₁ b₂, by simpa [abs_sub_comm] using hhalf b₂ b₁⟩

/-- `β ↦ lyapunovVdW k ρ β` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_lyapunovVdW (k ρ : ℝ) : Continuous (fun b ↦ lyapunovVdW k ρ b) := by
  refine continuous_iff_continuousAt.mpr fun b₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (|k| + 1), div_pos hε (by positivity), ?_⟩
  intro b hb
  rw [Real.dist_eq] at hb ⊢
  calc |lyapunovVdW k ρ b - lyapunovVdW k ρ b₀|
      ≤ |k| * |b - b₀| := abs_lyapunovVdW_sub_le_beta k ρ b b₀
    _ ≤ |k| * (ε / (|k| + 1)) := by gcongr
    _ < (|k| + 1) * (ε / (|k| + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- `ρ ↦ lyapunovVdW k ρ β` is continuous on `(0, ∞)`. -/
theorem continuousOn_lyapunovVdW_rho (k β : ℝ) :
    ContinuousOn (fun r ↦ lyapunovVdW k r β) (Ioi 0) := by
  have hhalf : ∀ u v : ℝ,
      lyapunovVdW k u β - lyapunovVdW k v β ≤ |Real.log u - Real.log v| := by
    intro u v
    obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k u β
    have h1 := lyapunovVdW_eq_of_isMaxOn hx hmax
    have h2 := vdwObjective_le_lyapunovVdW (k := k) (ρ := v) (β := β) hx
    have hdiff : vdwObjective k u β x - vdwObjective k v β x =
        (Real.log u - Real.log v) * x := by simp [vdwObjective_apply]; ring
    have hle : (Real.log u - Real.log v) * x ≤ |Real.log u - Real.log v| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2
    linarith
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log (ne_of_gt hr₀)) ε hε
  refine ⟨δ, hδ, fun r _ hr ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub_le_iff.mpr ⟨hhalf r r₀, by simpa [abs_sub_comm] using hhalf r₀ r⟩).trans_lt
    (by simpa [Real.dist_eq] using hδlog hr)

end MeanFieldObjective

section StationaryEquation

/-- Derivative of `ouEntropy` away from `0` and `1`. -/
theorem hasDerivAt_ouEntropy {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt ouEntropy (Real.log x - Real.log (1 - x)) x := by
  rw [ouEntropy_def]
  convert (Real.hasDerivAt_binEntropy hx0 hx1).neg using 1; ring

/-- Derivative of `vdwObjective k ρ β` on `(0, 1)`. -/
theorem hasDerivAt_vdwObjective (k ρ β : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (vdwObjective k ρ β)
      (Real.log ρ + 2 * k * β * x - Real.log (x / (1 - x))) x := by
  rw [vdwObjective_def]
  have h1 : HasDerivAt (fun t ↦ Real.log ρ * t) (Real.log ρ) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log ρ)
  have h2 : HasDerivAt (fun t ↦ k * β * t ^ 2) (2 * k * β * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (k * β) using 1; ring
  have h3 := hasDerivAt_ouEntropy hx.1.ne' hx.2.ne
  rw [(Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne').symm] at h3
  exact (h1.fun_add h2).fun_sub h3

/-- Stationary equation for `vdwObjective k ρ β` on `(0, 1)`:
`log ρ = -2 * k * β * x + log (x / (1 - x))`. -/
def IsVdWStationary (k ρ β x : ℝ) : Prop :=
  x ∈ Ioo (0 : ℝ) 1 ∧ Real.log ρ = -2 * k * β * x + Real.log (x / (1 - x))

theorem isVdWStationary_def (k ρ β x : ℝ) :
    IsVdWStationary k ρ β x =
      (x ∈ Ioo (0 : ℝ) 1 ∧ Real.log ρ = -2 * k * β * x + Real.log (x / (1 - x))) := by
  unfold IsVdWStationary; rfl

theorem isVdWStationary_iff (k ρ β x : ℝ) :
    IsVdWStationary k ρ β x ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ Real.log ρ = -2 * k * β * x + Real.log (x / (1 - x)) := by
  rw [isVdWStationary_def]

/-- Explicit value of `vdwObjective` at a stationary point. -/
theorem vdwObjective_of_isVdWStationary {k ρ β x : ℝ} (hx : IsVdWStationary k ρ β x) :
    vdwObjective k ρ β x = -k * β * x ^ 2 - Real.log (1 - x) := by
  obtain ⟨hx_ioo, hstat⟩ := (isVdWStationary_iff k ρ β x).mp hx
  rw [vdwObjective_apply, ouEntropy_eq, hstat,
    Real.log_div hx_ioo.1.ne' (sub_pos.mpr hx_ioo.2).ne']
  ring

theorem isVdWStationary_one_sub_iff {k ρ β x : ℝ} (hsum : Real.log ρ + k * β = 0) :
    IsVdWStationary k ρ β (1 - x) ↔ IsVdWStationary k ρ β x := by
  have hmem : (1 - x) ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo (0 : ℝ) 1 :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have heq : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := by rw [sub_sub_cancel, inv_div]
  rw [isVdWStationary_iff, isVdWStationary_iff, hmem, heq, Real.log_inv]
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩

/-- `0` never maximizes `vdwObjective k ρ β` on `[0, 1]`. -/
theorem not_isMaxOn_zero_vdwObjective (k ρ β : ℝ) :
    ¬ IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) 0 := by
  intro hmax
  set t := Real.exp (min (-1) (Real.log ρ - |k * β| - 1))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_lt : t < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hlog_t : Real.log t ≤ Real.log ρ - |k * β| - 1 := by
    dsimp [t]; rw [Real.log_exp]; exact min_le_right _ _
  have hk_bd : -|k * β| ≤ k * β * t := by nlinarith [abs_nonneg (k * β), neg_abs_le (k * β)]
  have hlog_1mt : Real.log (1 - t) < 0 := Real.log_neg (sub_pos.mpr ht_lt) (by linarith)
  have hval : 0 < vdwObjective k ρ β t := by
    rw [vdwObjective_apply, ouEntropy_eq]
    nlinarith [mul_pos ht_pos (by linarith : 0 < Real.log ρ + k * β * t - Real.log t)]
  have hle : vdwObjective k ρ β t ≤ 0 := vdwObjective_zero k ρ β ▸ hmax ⟨ht_pos.le, ht_lt.le⟩
  linarith

/-- `1` never maximizes `vdwObjective k ρ β` on `[0, 1]`. -/
theorem not_isMaxOn_one_vdwObjective (k ρ β : ℝ) :
    ¬ IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) 1 := by
  intro hmax
  set t := Real.exp (min (-1) (-Real.log ρ - 2 * k * β - |k * β| - 1))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_lt : t < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hlog_t : Real.log t ≤ -Real.log ρ - 2 * k * β - |k * β| - 1 := by
    dsimp [t]; rw [Real.log_exp]; exact min_le_right _ _
  have hk_bd : -|k * β| ≤ k * β * t := by nlinarith [abs_nonneg (k * β), neg_abs_le (k * β)]
  have hlog_1mt : Real.log (1 - t) < 0 := Real.log_neg (sub_pos.mpr ht_lt) (by linarith)
  have hdiff : vdwObjective k ρ β (1 - t) - vdwObjective k ρ β 1 =
      t * (-Real.log ρ - 2 * k * β + k * β * t - Real.log t) -
        (1 - t) * Real.log (1 - t) := by
    rw [vdwObjective_apply, vdwObjective_one, ouEntropy_one_sub, ouEntropy_eq]; ring
  have hpos : 0 < vdwObjective k ρ β (1 - t) - vdwObjective k ρ β 1 := by
    rw [hdiff]
    have hmul : 0 < t * (-Real.log ρ - 2 * k * β + k * β * t - Real.log t) :=
      mul_pos ht_pos (by linarith)
    nlinarith
  have hle : vdwObjective k ρ β (1 - t) ≤ vdwObjective k ρ β 1 := hmax ⟨by linarith, by linarith⟩
  linarith

theorem mem_Ioo_of_isMaxOn_vdwObjective {k ρ β x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x) :
    x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · rintro rfl; exact not_isMaxOn_zero_vdwObjective k ρ β hmax
  · rintro rfl; exact not_isMaxOn_one_vdwObjective k ρ β hmax

theorem isVdWStationary_of_isMaxOn {k ρ β x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x) :
    IsVdWStationary k ρ β x := by
  have hx_ioo := mem_Ioo_of_isMaxOn_vdwObjective hx hmax
  have hderiv := (hmax.isLocalMax (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).hasDerivAt_eq_zero
    (hasDerivAt_vdwObjective k ρ β hx_ioo)
  exact (isVdWStationary_iff k ρ β x).mpr ⟨hx_ioo, by linarith⟩

theorem nonempty_isVdWStationary (k ρ β : ℝ) :
    {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x}.Nonempty := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  exact ⟨x, mem_Ioo_of_isMaxOn_vdwObjective hx hmax, isVdWStationary_of_isMaxOn hx hmax⟩

/-- Smallest solution of the stationary equation `IsVdWStationary k ρ β` in `(0, 1)`. -/
def vdwLowerRoot (k ρ β : ℝ) : ℝ := sInf {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x}

theorem vdwLowerRoot_def (k ρ β : ℝ) :
    vdwLowerRoot k ρ β = sInf {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x} := by
  unfold vdwLowerRoot; rfl

/-- Largest solution of the stationary equation `IsVdWStationary k ρ β` in `(0, 1)`. -/
def vdwUpperRoot (k ρ β : ℝ) : ℝ := sSup {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x}

theorem vdwUpperRoot_def (k ρ β : ℝ) :
    vdwUpperRoot k ρ β = sSup {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x} := by
  unfold vdwUpperRoot; rfl

private def vdwStationaryFun (m x : ℝ) : ℝ := -2 * m * x + Real.log (x / (1 - x))

private lemma vdwStationaryFun_eq (m x : ℝ) :
    vdwStationaryFun m x = -2 * m * x + Real.log (x / (1 - x)) := rfl

private lemma vdwStationaryFun_one_sub (m x : ℝ) :
    vdwStationaryFun m (1 - x) = -2 * m - vdwStationaryFun m x := by
  have heq : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := by rw [sub_sub_cancel, inv_div]
  simp only [vdwStationaryFun_eq, heq, Real.log_inv]; ring

private lemma vdwStationaryFun_half (m : ℝ) : vdwStationaryFun m (1 / 2) = -m := by
  rw [vdwStationaryFun_eq, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one]; ring

private lemma continuousOn_vdwStationaryFun (m : ℝ) :
    ContinuousOn (vdwStationaryFun m) (Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.add (by fun_prop) ?_
  refine ContinuousOn.log ?_ fun x hx ↦ div_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'
  exact ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id)
    fun x hx ↦ (sub_pos.mpr hx.2).ne'

private lemma hasDerivAt_vdwStationaryFun (m : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (vdwStationaryFun m) ((1 - 2 * m * x * (1 - x)) / (x * (1 - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun t ↦ -2 * m * t) (-2 * m) x := by simpa using hid.const_mul (-2 * m)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hid
  have hq : HasDerivAt (fun t : ℝ ↦ t / (1 - t)) (1 / (1 - x) ^ 2) x := by
    convert hid.fun_div hden h1x using 1; ring
  have h2 : HasDerivAt (fun t ↦ Real.log (t / (1 - t))) (1 / (x * (1 - x))) x := by
    convert hq.log (div_ne_zero hx0 h1x) using 1; field_simp
  rw [show vdwStationaryFun m = fun t ↦ -2 * m * t + Real.log (t / (1 - t)) from rfl]
  convert h1.fun_add h2 using 1; field_simp; ring

private lemma isVdWStationary_iff_fun (k ρ β x : ℝ) :
    IsVdWStationary k ρ β x ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ vdwStationaryFun (k * β) x = Real.log ρ := by
  rw [isVdWStationary_iff, vdwStationaryFun_eq]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩⟩

private lemma vdwStationaryFun_lt_of_le_exp {m c x : ℝ} (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hx_exp : x ≤ Real.exp (c - 2 * |m| - 1) / 2) :
    vdwStationaryFun m x < c := by
  have hdiv : x / (1 - x) ≤ Real.exp (c - 2 * |m| - 1) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlog := (Real.log_le_log (div_pos hx0 (by linarith)) hdiv).trans_eq (Real.log_exp _)
  have hm_bd : -2 * m * x ≤ 2 * |m| := by nlinarith [abs_nonneg m, neg_le_abs m]
  rw [vdwStationaryFun_eq]; linarith

private lemma exists_vdwStationaryFun_lt {m c b : ℝ} (hb0 : 0 < b) :
    ∃ x ∈ Ioo (0 : ℝ) b, vdwStationaryFun m x < c := by
  set x := min (1 / 2) (min (b / 2) (Real.exp (c - 2 * |m| - 1) / 2))
  have hx_pos : 0 < x := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  exact ⟨x, ⟨hx_pos, (min_le_right _ _).trans (min_le_left _ _) |>.trans_lt (by linarith)⟩,
    vdwStationaryFun_lt_of_le_exp hx_pos (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_right _ _))⟩

private lemma exists_lt_vdwStationaryFun {m c a : ℝ} (ha1 : a < 1) :
    ∃ y ∈ Ioo a 1, c < vdwStationaryFun m y := by
  obtain ⟨x, hx, hlt⟩ :=
    exists_vdwStationaryFun_lt (m := m) (c := -2 * m - c) (b := 1 - a) (by linarith)
  exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    by rw [vdwStationaryFun_one_sub]; linarith⟩

theorem isCompact_isVdWStationary (k ρ β : ℝ) :
    IsCompact {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x} := by
  set m := k * β; set c := Real.log ρ
  set ε₁ := min (1 / 4 : ℝ) (Real.exp (c - 2 * |m| - 1) / 2)
  set ε₂ := min (1 / 4 : ℝ) (Real.exp (-2 * m - c - 2 * |m| - 1) / 2)
  set ε := min ε₁ ε₂
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hε_le : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hsub : {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x} ⊆ Icc ε (1 - ε) := by
    intro x ⟨hx_ioo, hx_st⟩
    have hfun := ((isVdWStationary_iff_fun k ρ β x).mp hx_st).2
    have hle1 : ε₁ ≤ x := by
      by_contra hlt; rw [not_le] at hlt
      have hbad := vdwStationaryFun_lt_of_le_exp (m := m) (c := c) hx_ioo.1
        (hlt.le.trans (min_le_left _ _) |>.trans (by norm_num)) (hlt.le.trans (min_le_right _ _))
      linarith
    have hle2 : ε₂ ≤ 1 - x := by
      by_contra hlt; rw [not_le] at hlt
      have hbad := vdwStationaryFun_lt_of_le_exp (m := m) (c := -2 * m - c)
        (sub_pos.mpr hx_ioo.2) (hlt.le.trans (min_le_left _ _) |>.trans (by norm_num))
        (hlt.le.trans (min_le_right _ _))
      rw [vdwStationaryFun_one_sub] at hbad; linarith
    exact ⟨(min_le_left _ _).trans hle1, by linarith [(min_le_right ε₁ ε₂).trans hle2]⟩
  have heq : {x ∈ Ioo (0 : ℝ) 1 | IsVdWStationary k ρ β x} =
      Icc ε (1 - ε) ∩ vdwStationaryFun m ⁻¹' {c} := by
    ext x; refine ⟨fun hx ↦ ⟨hsub hx, ((isVdWStationary_iff_fun k ρ β x).mp hx.2).2⟩, ?_⟩
    rintro ⟨hx_icc, hx_eq⟩
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos.trans_le hx_icc.1, hx_icc.2.trans_lt (by linarith)⟩
    exact ⟨hx_ioo, (isVdWStationary_iff_fun k ρ β x).mpr ⟨hx_ioo, hx_eq⟩⟩
  rw [heq]
  have hcont : ContinuousOn (vdwStationaryFun m) (Icc ε (1 - ε)) :=
    (continuousOn_vdwStationaryFun m).mono fun x hx ↦
      ⟨hε_pos.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left

theorem isVdWStationary_vdwLowerRoot (k ρ β : ℝ) :
    IsVdWStationary k ρ β (vdwLowerRoot k ρ β) := by
  have hc := isCompact_isVdWStationary k ρ β
  rw [vdwLowerRoot_def]
  exact (hc.isClosed.csInf_mem (nonempty_isVdWStationary k ρ β) hc.bddBelow).2

theorem isVdWStationary_vdwUpperRoot (k ρ β : ℝ) :
    IsVdWStationary k ρ β (vdwUpperRoot k ρ β) := by
  have hc := isCompact_isVdWStationary k ρ β
  rw [vdwUpperRoot_def]
  exact (hc.isClosed.csSup_mem (nonempty_isVdWStationary k ρ β) hc.bddAbove).2

theorem vdwLowerRoot_mem_Ioo (k ρ β : ℝ) : vdwLowerRoot k ρ β ∈ Ioo (0 : ℝ) 1 :=
  ((isVdWStationary_iff k ρ β _).mp (isVdWStationary_vdwLowerRoot k ρ β)).1

theorem vdwUpperRoot_mem_Ioo (k ρ β : ℝ) : vdwUpperRoot k ρ β ∈ Ioo (0 : ℝ) 1 :=
  ((isVdWStationary_iff k ρ β _).mp (isVdWStationary_vdwUpperRoot k ρ β)).1

theorem vdwLowerRoot_le_of_isVdWStationary {k ρ β x : ℝ} (hx : IsVdWStationary k ρ β x) :
    vdwLowerRoot k ρ β ≤ x := by
  rw [vdwLowerRoot_def]; exact csInf_le (isCompact_isVdWStationary k ρ β).bddBelow
    ⟨((isVdWStationary_iff k ρ β x).mp hx).1, hx⟩

theorem le_vdwUpperRoot_of_isVdWStationary {k ρ β x : ℝ} (hx : IsVdWStationary k ρ β x) :
    x ≤ vdwUpperRoot k ρ β := by
  rw [vdwUpperRoot_def]; exact le_csSup (isCompact_isVdWStationary k ρ β).bddAbove
    ⟨((isVdWStationary_iff k ρ β x).mp hx).1, hx⟩

theorem vdwLowerRoot_le_vdwUpperRoot (k ρ β : ℝ) :
    vdwLowerRoot k ρ β ≤ vdwUpperRoot k ρ β :=
  vdwLowerRoot_le_of_isVdWStationary (isVdWStationary_vdwUpperRoot k ρ β)

end StationaryEquation

section SubcriticalAndCritical

private lemma one_sub_two_mul_pos {m x : ℝ} (hm : m ≤ 2) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx_ne : x ≠ 1 / 2) :
    0 < 1 - 2 * m * x * (1 - x) := by
  rcases le_or_gt m 0 with hm0 | hm0
  · have h1 : 0 ≤ -2 * m := by linarith
    have h2 : 0 ≤ (-2 * m) * x * (1 - x) :=
      mul_nonneg (mul_nonneg h1 hx.1.le) (sub_pos.mpr hx.2).le
    linarith
  · have hid : 1 - 2 * m * x * (1 - x) = (1 - m / 2) + (m / 2) * (2 * x - 1) ^ 2 := by ring
    have hsq : 0 < (2 * x - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hx_ne; linarith)
    rw [hid]; nlinarith

private lemma strictMonoOn_vdwStationaryFun_of_le_two {m : ℝ} (hm : m ≤ 2) :
    StrictMonoOn (vdwStationaryFun m) (Ioo (0 : ℝ) 1) := by
  have hpiece : ∀ u v : ℝ, 0 < u → v < 1 → 1 / 2 ∉ Ioo u v →
      StrictMonoOn (vdwStationaryFun m) (Icc u v) := by
    intro u v hu hv hhalf
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
        ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans ht.1, ht.2.trans hv⟩
    rw [(hasDerivAt_vdwStationaryFun m ht_ioo).deriv]
    exact div_pos (one_sub_two_mul_pos hm ht_ioo (fun h ↦ hhalf (h ▸ ht)))
      (mul_pos ht_ioo.1 (sub_pos.mpr ht_ioo.2))
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 2) with hy_half | hy_half
  · exact hpiece x (1 / 2) hx.1 (by norm_num) (fun h ↦ by linarith [h.2])
      (left_mem_Icc.mpr (hxy.le.trans hy_half)) ⟨hxy.le, hy_half⟩ hxy
  · rcases le_or_gt (1 / 2) x with hx_half | hx_half
    · exact hpiece (1 / 2) y (by norm_num) hy.2 (fun h ↦ by linarith [h.1])
        ⟨hx_half, hxy.le⟩ (right_mem_Icc.mpr (hx_half.trans hxy.le)) hxy
    · exact (hpiece x (1 / 2) hx.1 (by norm_num) (fun h ↦ by linarith [h.2])
        (left_mem_Icc.mpr hx_half.le) (right_mem_Icc.mpr hx_half.le) hx_half).trans
        (hpiece (1 / 2) y (by norm_num) hy.2 (fun h ↦ by linarith [h.1])
          (left_mem_Icc.mpr hy_half.le) (right_mem_Icc.mpr hy_half.le) hy_half)

/-- Unique stationary solution when `k * β ≤ 2`. -/
theorem existsUnique_isVdWStationary_of_mul_le_two {k ρ β : ℝ} (hkb : k * β ≤ 2) :
    ∃! x, IsVdWStationary k ρ β x := by
  refine ⟨vdwLowerRoot k ρ β, isVdWStationary_vdwLowerRoot k ρ β, fun x hx ↦ ?_⟩
  have h1 := (isVdWStationary_iff_fun k ρ β x).mp hx
  have h2 := (isVdWStationary_iff_fun k ρ β (vdwLowerRoot k ρ β)).mp
    (isVdWStationary_vdwLowerRoot k ρ β)
  exact (strictMonoOn_vdwStationaryFun_of_le_two hkb).injOn h1.1 h2.1 (h1.2.trans h2.2.symm)

theorem vdwLowerRoot_eq_vdwUpperRoot_of_mul_le_two {k ρ β : ℝ} (hkb : k * β ≤ 2) :
    vdwLowerRoot k ρ β = vdwUpperRoot k ρ β := by
  obtain ⟨x, _, huniq⟩ := existsUnique_isVdWStationary_of_mul_le_two (ρ := ρ) hkb
  exact (huniq _ (isVdWStationary_vdwLowerRoot k ρ β)).trans
    (huniq _ (isVdWStationary_vdwUpperRoot k ρ β)).symm

/-- Global optimality of `vdwLowerRoot k ρ β` on `[0, 1]` when `k * β ≤ 2`. -/
theorem isMaxOn_vdwLowerRoot_of_mul_le_two {k ρ β : ℝ} (hkb : k * β ≤ 2) :
    IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwLowerRoot k ρ β) := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  obtain ⟨_, _, huniq⟩ := existsUnique_isVdWStationary_of_mul_le_two (ρ := ρ) hkb
  have heq : x = vdwLowerRoot k ρ β :=
    (huniq x (isVdWStationary_of_isMaxOn hx hmax)).trans
      (huniq _ (isVdWStationary_vdwLowerRoot k ρ β)).symm
  rwa [← heq]

/-- Equivalence between global maximality on `[0, 1]` and stationarity for `k * β ≤ 2`. -/
theorem isMaxOn_iff_isVdWStationary_of_mul_le_two {k ρ β x : ℝ} (hkb : k * β ≤ 2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x ↔ IsVdWStationary k ρ β x := by
  refine ⟨fun hmax ↦ isVdWStationary_of_isMaxOn hx hmax, fun hst ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isVdWStationary_of_mul_le_two (ρ := ρ) hkb
  have heq : x = vdwLowerRoot k ρ β :=
    (huniq x hst).trans (huniq _ (isVdWStationary_vdwLowerRoot k ρ β)).symm
  rw [heq]; exact isMaxOn_vdwLowerRoot_of_mul_le_two hkb

/-- Subcritical and critical mean-field regime (`0 < k`, `0 < ρ`, `β ≤ 2 / k`): unique stationary
solution `x_* ∈ (0, 1)` solving `ρ = (x_* / (1 - x_*)) * exp (-2 * k * β * x_*)`, unique global
maximizer on `[0, 1]`, and `lyapunovVdW k ρ β = -k * β * x_* ^ 2 - log (1 - x_*)`. -/
theorem prop_CW_subcritical {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hβ : β ≤ 2 / k) :
    (∃! x, IsVdWStationary k ρ β x) ∧
      ∀ x, IsVdWStationary k ρ β x →
        x ∈ Ioo (0 : ℝ) 1 ∧
        ρ = (x / (1 - x)) * Real.exp (-2 * k * β * x) ∧
        IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x ∧
        (∀ y ∈ Icc (0 : ℝ) 1, IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y → y = x) ∧
        lyapunovVdW k ρ β = -k * β * x ^ 2 - Real.log (1 - x) := by
  have hkb : k * β ≤ 2 := (le_div_iff₀' hk).mp hβ
  refine ⟨existsUnique_isVdWStationary_of_mul_le_two hkb, fun x hx ↦ ?_⟩
  obtain ⟨hx_ioo, hlog⟩ := (isVdWStationary_iff k ρ β x).mp hx
  have hρ_eq : ρ = (x / (1 - x)) * Real.exp (-2 * k * β * x) := by
    rw [← Real.exp_log hρ, hlog, Real.exp_add,
      Real.exp_log (div_pos hx_ioo.1 (sub_pos.mpr hx_ioo.2)), mul_comm]
  have hmax := (isMaxOn_iff_isVdWStationary_of_mul_le_two hkb ⟨hx_ioo.1.le, hx_ioo.2.le⟩).mpr hx
  refine ⟨hx_ioo, hρ_eq, hmax, fun y hy hym ↦ ?_, ?_⟩
  · obtain ⟨_, _, huniq⟩ := existsUnique_isVdWStationary_of_mul_le_two (ρ := ρ) hkb
    exact (huniq y (isVdWStationary_of_isMaxOn hy hym)).trans (huniq x hx).symm
  · rw [lyapunovVdW_eq_of_isMaxOn ⟨hx_ioo.1.le, hx_ioo.2.le⟩ hmax,
      vdwObjective_of_isVdWStationary hx]

end SubcriticalAndCritical

section SupercriticalAndPhaseTransition

/-- Lower spinodal point `x_- = (1 - √(1 - 2 / m)) / 2` where `g'(x) = 0` for `m > 2`. -/
def vdwSpinodalLower (m : ℝ) : ℝ := (1 - Real.sqrt (1 - 2 / m)) / 2

theorem vdwSpinodalLower_def (m : ℝ) :
    vdwSpinodalLower m = (1 - Real.sqrt (1 - 2 / m)) / 2 := by unfold vdwSpinodalLower; rfl

/-- Upper spinodal point `x_+ = (1 + √(1 - 2 / m)) / 2` where `g'(x) = 0` for `m > 2`. -/
def vdwSpinodalUpper (m : ℝ) : ℝ := (1 + Real.sqrt (1 - 2 / m)) / 2

theorem vdwSpinodalUpper_def (m : ℝ) :
    vdwSpinodalUpper m = (1 + Real.sqrt (1 - 2 / m)) / 2 := by unfold vdwSpinodalUpper; rfl

/-- Half-width `θ₀(m)` of the coexistence strip `|log ρ + k * β| ≤ θ₀(k * β)` for `m > 2`. -/
def vdwStripHalfWidth (m : ℝ) : ℝ :=
  -2 * m * vdwSpinodalLower m + Real.log (vdwSpinodalLower m / (1 - vdwSpinodalLower m)) + m

theorem vdwStripHalfWidth_def (m : ℝ) :
    vdwStripHalfWidth m = -2 * m * vdwSpinodalLower m +
      Real.log (vdwSpinodalLower m / (1 - vdwSpinodalLower m)) + m := by
  unfold vdwStripHalfWidth; rfl

private lemma vdwSpinodalUpper_eq_one_sub (m : ℝ) :
    vdwSpinodalUpper m = 1 - vdwSpinodalLower m := by
  rw [vdwSpinodalUpper_def, vdwSpinodalLower_def]; ring

private lemma vdwSpinodal_mem_Ioo {m : ℝ} (hm : 2 < m) :
    0 < vdwSpinodalLower m ∧ vdwSpinodalLower m < 1 / 2 ∧
      1 / 2 < vdwSpinodalUpper m ∧ vdwSpinodalUpper m < 1 := by
  have h2m_lt : 2 / m < 1 := (div_lt_one (by linarith)).mpr hm
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 / m) := Real.sqrt_pos.mpr (sub_pos.mpr h2m_lt)
  have hsqrt_lt : Real.sqrt (1 - 2 / m) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [div_pos (two_pos) (by linarith : 0 < m)]
  rw [vdwSpinodalLower_def, vdwSpinodalUpper_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma one_sub_two_mul_eq_spinodal {m : ℝ} (hm : 2 < m) (x : ℝ) :
    1 - 2 * m * x * (1 - x) = 2 * m * (x - vdwSpinodalLower m) * (x - vdwSpinodalUpper m) := by
  have hsq : Real.sqrt (1 - 2 / m) ^ 2 = 1 - 2 / m :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_lt_one (by linarith)).mpr hm).le)
  rw [vdwSpinodalLower_def, vdwSpinodalUpper_def]
  have hm0 : m ≠ 0 := by linarith
  calc 1 - 2 * m * x * (1 - x)
      = 2 * m * ((x - 1 / 2) ^ 2 - (1 - 2 / m) / 4) := by field_simp; ring
    _ = 2 * m * ((x - 1 / 2) ^ 2 - Real.sqrt (1 - 2 / m) ^ 2 / 4) := by rw [hsq]
    _ = 2 * m * (x - (1 - Real.sqrt (1 - 2 / m)) / 2) *
          (x - (1 + Real.sqrt (1 - 2 / m)) / 2) := by ring

private lemma strictMonoOn_vdwStationaryFun_lower {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (vdwStationaryFun m) (Ioc 0 (vdwSpinodalLower m)) := by
  have hsp := vdwSpinodal_mem_Ioo hm
  intro x hx y hy hxy
  refine strictMonoOn_of_deriv_pos (convex_Icc x (vdwSpinodalLower m))
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨hx.1.trans_le ht.1, ht.2.trans_lt (hsp.2.1.trans (by norm_num))⟩)
    (fun t ht ↦ ?_) (left_mem_Icc.mpr hx.2) ⟨hxy.le, hy.2⟩ hxy
  rw [interior_Icc] at ht
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans (hsp.2.1.trans (by norm_num))⟩
  rw [(hasDerivAt_vdwStationaryFun m ht_ioo).deriv, one_sub_two_mul_eq_spinodal hm]
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr ht.2))
    (sub_neg.mpr (ht.2.trans (hsp.2.1.trans hsp.2.2.1))))
    (mul_pos ht_ioo.1 (sub_pos.mpr ht_ioo.2))

private lemma strictAntiOn_vdwStationaryFun_mid {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (vdwStationaryFun m) (Icc (vdwSpinodalLower m) (vdwSpinodalUpper m)) := by
  have hsp := vdwSpinodal_mem_Ioo hm
  refine strictAntiOn_of_deriv_neg (convex_Icc (vdwSpinodalLower m) (vdwSpinodalUpper m))
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨hsp.1.trans_le ht.1, ht.2.trans_lt hsp.2.2.2⟩) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨hsp.1.trans ht.1, ht.2.trans hsp.2.2.2⟩
  rw [(hasDerivAt_vdwStationaryFun m ht_ioo).deriv, one_sub_two_mul_eq_spinodal hm]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.mpr ht.1)) (sub_neg.mpr ht.2))
    (mul_pos ht_ioo.1 (sub_pos.mpr ht_ioo.2))

private lemma strictMonoOn_vdwStationaryFun_upper {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (vdwStationaryFun m) (Ico (vdwSpinodalUpper m) 1) := by
  have hsp := vdwSpinodal_mem_Ioo hm
  intro x hx y hy hxy
  refine strictMonoOn_of_deriv_pos (convex_Icc (vdwSpinodalUpper m) y)
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨(hsp.1.trans hsp.2.1 |>.trans hsp.2.2.1).trans_le ht.1, ht.2.trans_lt hy.2⟩)
    (fun t ht ↦ ?_) ⟨hx.1, hxy.le⟩ (right_mem_Icc.mpr hy.1) hxy
  rw [interior_Icc] at ht
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hsp.1.trans hsp.2.1 |>.trans hsp.2.2.1).trans ht.1, ht.2.trans hy.2⟩
  rw [(hasDerivAt_vdwStationaryFun m ht_ioo).deriv, one_sub_two_mul_eq_spinodal hm]
  exact div_pos (mul_pos (mul_pos (by linarith)
    (sub_pos.mpr ((hsp.2.1.trans hsp.2.2.1).trans ht.1))) (sub_pos.mpr ht.1))
    (mul_pos ht_ioo.1 (sub_pos.mpr ht_ioo.2))

private lemma vdwStationaryFun_spinodalLower {m : ℝ} :
    vdwStationaryFun m (vdwSpinodalLower m) = vdwStripHalfWidth m - m := by
  rw [vdwStripHalfWidth_def, vdwStationaryFun_eq]; ring

private lemma vdwStationaryFun_spinodalUpper {m : ℝ} :
    vdwStationaryFun m (vdwSpinodalUpper m) = -m - vdwStripHalfWidth m := by
  rw [vdwSpinodalUpper_eq_one_sub, vdwStationaryFun_one_sub, vdwStationaryFun_spinodalLower]; ring

/-- Positivity `0 < vdwStripHalfWidth m` of the spinodal strip half-width for `m > 2`. -/
theorem vdwStripHalfWidth_pos {m : ℝ} (hm : 2 < m) : 0 < vdwStripHalfWidth m := by
  have hsp := vdwSpinodal_mem_Ioo hm
  have hanti := strictAntiOn_vdwStationaryFun_mid hm
    ⟨le_rfl, (hsp.2.1.trans hsp.2.2.1).le⟩ ⟨hsp.2.1.le, hsp.2.2.1.le⟩ hsp.2.1
  rw [vdwStationaryFun_half, vdwStationaryFun_spinodalLower] at hanti; linarith

private lemma mem_upper_of_gt_neg_mul {m c y : ℝ} (hm : 2 < m) (hc : -m ≤ c)
    (hy_half : 1 / 2 < y) (hy_fun : vdwStationaryFun m y = c) : vdwSpinodalUpper m < y := by
  have hsp := vdwSpinodal_mem_Ioo hm
  by_contra hle; rw [not_lt] at hle
  have hanti := strictAntiOn_vdwStationaryFun_mid hm
    ⟨hsp.2.1.le, hsp.2.2.1.le⟩ ⟨(hsp.2.1.trans hy_half).le, hle⟩ hy_half
  rw [vdwStationaryFun_half, hy_fun] at hanti; linarith

private lemma mem_lower_of_lt_neg_mul {m c y : ℝ} (hm : 2 < m) (hc : c ≤ -m)
    (hy_half : y < 1 / 2) (hy_fun : vdwStationaryFun m y = c) : y < vdwSpinodalLower m := by
  have hsp := vdwSpinodal_mem_Ioo hm
  by_contra hge; rw [not_lt] at hge
  have hanti := strictAntiOn_vdwStationaryFun_mid hm
    ⟨hge, (hy_half.trans hsp.2.2.1).le⟩ ⟨hsp.2.1.le, hsp.2.2.1.le⟩ hy_half
  rw [vdwStationaryFun_half, hy_fun] at hanti; linarith

private lemma isMaxOn_mem_upper_of_gt {k ρ β y : ℝ} (hm : 2 < k * β)
    (hgt : -k * β < Real.log ρ) (hy : y ∈ Icc (0 : ℝ) 1)
    (hym : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y) :
    y ∈ Ioo (vdwSpinodalUpper (k * β)) 1 := by
  have hy_ioo := mem_Ioo_of_isMaxOn_vdwObjective hy hym
  have hy_fun := ((isVdWStationary_iff_fun k ρ β y).mp (isVdWStationary_of_isMaxOn hy hym)).2
  have hy_not_lt : ¬ y < 1 / 2 := by
    intro hlt
    have hsub := vdwObjective_sub_one_sub k ρ β y
    have hle : vdwObjective k ρ β (1 - y) ≤ vdwObjective k ρ β y :=
      hym ⟨by linarith [hy_ioo.2], by linarith [hy_ioo.1]⟩
    nlinarith
  have hy_ne : y ≠ 1 / 2 := by intro h; rw [h, vdwStationaryFun_half] at hy_fun; linarith
  exact ⟨mem_upper_of_gt_neg_mul hm (by linarith)
    (lt_of_le_of_ne (not_lt.mp hy_not_lt) hy_ne.symm) hy_fun, hy_ioo.2⟩

private lemma isMaxOn_mem_lower_of_lt {k ρ β y : ℝ} (hm : 2 < k * β)
    (hlt : Real.log ρ < -k * β) (hy : y ∈ Icc (0 : ℝ) 1)
    (hym : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y) :
    y ∈ Ioo 0 (vdwSpinodalLower (k * β)) := by
  have hy_ioo := mem_Ioo_of_isMaxOn_vdwObjective hy hym
  have hy_fun := ((isVdWStationary_iff_fun k ρ β y).mp (isVdWStationary_of_isMaxOn hy hym)).2
  have hy_not_gt : ¬ 1 / 2 < y := by
    intro hgt
    have hsub := vdwObjective_sub_one_sub k ρ β y
    have hle : vdwObjective k ρ β (1 - y) ≤ vdwObjective k ρ β y :=
      hym ⟨by linarith [hy_ioo.2], by linarith [hy_ioo.1]⟩
    nlinarith
  have hy_ne : y ≠ 1 / 2 := by intro h; rw [h, vdwStationaryFun_half] at hy_fun; linarith
  exact ⟨hy_ioo.1, mem_lower_of_lt_neg_mul hm (by linarith)
    (lt_of_le_of_ne (not_lt.mp hy_not_gt) hy_ne) hy_fun⟩

private lemma vdwUpperRoot_eq_of_spinodalUpper_lt {k ρ β x : ℝ} (hm : 2 < k * β)
    (hx_st : IsVdWStationary k ρ β x) (hx_up : vdwSpinodalUpper (k * β) < x) :
    vdwUpperRoot k ρ β = x := by
  obtain ⟨hx_ioo, hx_fun⟩ := (isVdWStationary_iff_fun k ρ β x).mp hx_st
  refine le_antisymm ?_ (le_vdwUpperRoot_of_isVdWStationary hx_st)
  rw [vdwUpperRoot_def]
  refine csSup_le (nonempty_isVdWStationary k ρ β) fun y ⟨hy_ioo, hy_st⟩ ↦ ?_
  by_contra hlt; rw [not_le] at hlt
  have hy_fun := ((isVdWStationary_iff_fun k ρ β y).mp hy_st).2
  have hmono := strictMonoOn_vdwStationaryFun_upper hm
    ⟨hx_up.le, hx_ioo.2⟩ ⟨(hx_up.trans hlt).le, hy_ioo.2⟩ hlt
  linarith

private lemma vdwLowerRoot_eq_of_lt_spinodalLower {k ρ β x : ℝ} (hm : 2 < k * β)
    (hx_st : IsVdWStationary k ρ β x) (hx_lo : x < vdwSpinodalLower (k * β)) :
    vdwLowerRoot k ρ β = x := by
  obtain ⟨hx_ioo, hx_fun⟩ := (isVdWStationary_iff_fun k ρ β x).mp hx_st
  refine le_antisymm (vdwLowerRoot_le_of_isVdWStationary hx_st) ?_
  rw [vdwLowerRoot_def]
  refine le_csInf (nonempty_isVdWStationary k ρ β) fun y ⟨hy_ioo, hy_st⟩ ↦ ?_
  by_contra hgt; rw [not_le] at hgt
  have hy_fun := ((isVdWStationary_iff_fun k ρ β y).mp hy_st).2
  have hmono := strictMonoOn_vdwStationaryFun_lower hm
    ⟨hy_ioo.1, (hgt.trans hx_lo).le⟩ ⟨hx_ioo.1, hx_lo.le⟩ hgt
  linarith

/-- Supercritical mean-field branch `log ρ > -k * β` (`0 < k`, `0 < ρ`, `β > 2 / k`):
`vdwUpperRoot k ρ β ∈ (1/2, 1)` is the unique global maximizer of `vdwObjective k ρ β` on
`[0, 1]`. -/
theorem prop_CW_supercritical_gt {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hβ : 2 / k < β) (hgt : -k * β < Real.log ρ) :
    vdwUpperRoot k ρ β ∈ Ioo (1 / 2 : ℝ) 1 ∧
      ρ = (vdwUpperRoot k ρ β / (1 - vdwUpperRoot k ρ β)) *
        Real.exp (-2 * k * β * vdwUpperRoot k ρ β) ∧
      IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwUpperRoot k ρ β) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y → y = vdwUpperRoot k ρ β) ∧
      lyapunovVdW k ρ β =
        -k * β * vdwUpperRoot k ρ β ^ 2 - Real.log (1 - vdwUpperRoot k ρ β) := by
  have hm : 2 < k * β := (div_lt_iff₀' hk).mp hβ
  have hsp := vdwSpinodal_mem_Ioo hm
  have hmax_eq : ∀ y ∈ Icc (0 : ℝ) 1, IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y →
      y = vdwUpperRoot k ρ β := fun y hy hym ↦
    (vdwUpperRoot_eq_of_spinodalUpper_lt hm (isVdWStationary_of_isMaxOn hy hym)
      (isMaxOn_mem_upper_of_gt hm hgt hy hym).1).symm
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  have hx_eq := hmax_eq x hx hmax
  have hmax_up : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwUpperRoot k ρ β) := hx_eq ▸ hmax
  have hup_st := isVdWStationary_vdwUpperRoot k ρ β
  obtain ⟨hup_ioo, hup_log⟩ := (isVdWStationary_iff k ρ β (vdwUpperRoot k ρ β)).mp hup_st
  have hρ_eq : ρ = (vdwUpperRoot k ρ β / (1 - vdwUpperRoot k ρ β)) *
      Real.exp (-2 * k * β * vdwUpperRoot k ρ β) := by
    calc ρ = Real.exp (Real.log ρ) := (Real.exp_log hρ).symm
      _ = Real.exp (-2 * k * β * vdwUpperRoot k ρ β +
            Real.log (vdwUpperRoot k ρ β / (1 - vdwUpperRoot k ρ β))) := by rw [hup_log]
      _ = (vdwUpperRoot k ρ β / (1 - vdwUpperRoot k ρ β)) *
            Real.exp (-2 * k * β * vdwUpperRoot k ρ β) := by
          rw [Real.exp_add, Real.exp_log (div_pos hup_ioo.1 (sub_pos.mpr hup_ioo.2)), mul_comm]
  refine ⟨⟨hsp.2.2.1.trans (hx_eq ▸ (isMaxOn_mem_upper_of_gt hm hgt hx hmax).1),
      (vdwUpperRoot_mem_Ioo k ρ β).2⟩, hρ_eq, hmax_up, hmax_eq, ?_⟩
  rw [lyapunovVdW_eq_of_isMaxOn (hx_eq ▸ hx) hmax_up,
    vdwObjective_of_isVdWStationary hup_st]

/-- Supercritical mean-field branch `log ρ < -k * β` (`0 < k`, `0 < ρ`, `β > 2 / k`):
`vdwLowerRoot k ρ β ∈ (0, 1/2)` is the unique global maximizer of `vdwObjective k ρ β` on
`[0, 1]`. -/
theorem prop_CW_supercritical_lt {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hβ : 2 / k < β) (hlt : Real.log ρ < -k * β) :
    vdwLowerRoot k ρ β ∈ Ioo (0 : ℝ) (1 / 2) ∧
      ρ = (vdwLowerRoot k ρ β / (1 - vdwLowerRoot k ρ β)) *
        Real.exp (-2 * k * β * vdwLowerRoot k ρ β) ∧
      IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwLowerRoot k ρ β) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y → y = vdwLowerRoot k ρ β) ∧
      lyapunovVdW k ρ β =
        -k * β * vdwLowerRoot k ρ β ^ 2 - Real.log (1 - vdwLowerRoot k ρ β) := by
  have hm : 2 < k * β := (div_lt_iff₀' hk).mp hβ
  have hsp := vdwSpinodal_mem_Ioo hm
  have hmax_eq : ∀ y ∈ Icc (0 : ℝ) 1, IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) y →
      y = vdwLowerRoot k ρ β := fun y hy hym ↦
    (vdwLowerRoot_eq_of_lt_spinodalLower hm (isVdWStationary_of_isMaxOn hy hym)
      (isMaxOn_mem_lower_of_lt hm hlt hy hym).2).symm
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  have hx_eq := hmax_eq x hx hmax
  have hmax_lo : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwLowerRoot k ρ β) := hx_eq ▸ hmax
  have hlo_st := isVdWStationary_vdwLowerRoot k ρ β
  obtain ⟨hlo_ioo, hlo_log⟩ := (isVdWStationary_iff k ρ β (vdwLowerRoot k ρ β)).mp hlo_st
  have hρ_eq : ρ = (vdwLowerRoot k ρ β / (1 - vdwLowerRoot k ρ β)) *
      Real.exp (-2 * k * β * vdwLowerRoot k ρ β) := by
    calc ρ = Real.exp (Real.log ρ) := (Real.exp_log hρ).symm
      _ = Real.exp (-2 * k * β * vdwLowerRoot k ρ β +
            Real.log (vdwLowerRoot k ρ β / (1 - vdwLowerRoot k ρ β))) := by rw [hlo_log]
      _ = (vdwLowerRoot k ρ β / (1 - vdwLowerRoot k ρ β)) *
            Real.exp (-2 * k * β * vdwLowerRoot k ρ β) := by
          rw [Real.exp_add, Real.exp_log (div_pos hlo_ioo.1 (sub_pos.mpr hlo_ioo.2)), mul_comm]
  refine ⟨⟨(vdwLowerRoot_mem_Ioo k ρ β).1,
      (hx_eq ▸ (isMaxOn_mem_lower_of_lt hm hlt hx hmax).2).trans hsp.2.1⟩,
    hρ_eq, hmax_lo, hmax_eq, ?_⟩
  rw [lyapunovVdW_eq_of_isMaxOn (hx_eq ▸ hx) hmax_lo,
    vdwObjective_of_isVdWStationary hlo_st]

private lemma exists_root_lower_of_le {m c : ℝ} (hm : 2 < m)
    (hc : c ≤ vdwStationaryFun m (vdwSpinodalLower m)) :
    ∃ r ∈ Ioc (0 : ℝ) (vdwSpinodalLower m), vdwStationaryFun m r = c := by
  have hsp := vdwSpinodal_mem_Ioo hm
  obtain ⟨x_lo, hx_lo, hlt_lo⟩ :=
    exists_vdwStationaryFun_lt (m := m) (c := c) (b := vdwSpinodalLower m) hsp.1
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hx_lo.2.le
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨hx_lo.1.trans_le ht.1, ht.2.trans_lt (hsp.2.1.trans (by norm_num))⟩) ⟨hlt_lo.le, hc⟩
  exact ⟨r, ⟨hx_lo.1.trans_le hr_mem.1, hr_mem.2⟩, hr_eq⟩

private lemma exists_root_upper_of_ge {m c : ℝ} (hm : 2 < m)
    (hc : vdwStationaryFun m (vdwSpinodalUpper m) ≤ c) :
    ∃ r ∈ Ico (vdwSpinodalUpper m) 1, vdwStationaryFun m r = c := by
  have hsp := vdwSpinodal_mem_Ioo hm
  obtain ⟨x_hi, hx_hi, hgt_hi⟩ :=
    exists_lt_vdwStationaryFun (m := m) (c := c) (a := vdwSpinodalUpper m) hsp.2.2.2
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hx_hi.1.le
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨(hsp.1.trans hsp.2.1 |>.trans hsp.2.2.1).trans_le ht.1, ht.2.trans_lt hx_hi.2⟩)
    ⟨hc, hgt_hi.le⟩
  exact ⟨r, ⟨hr_mem.1, hr_mem.2.trans_lt hx_hi.2⟩, hr_eq⟩

/-- Exact characterization of the spinodal strip where `vdwLowerRoot < vdwUpperRoot` strictly:
for `0 < k`, `0 < ρ`, and `β > 2 / k`,
`vdwLowerRoot k ρ β < vdwUpperRoot k ρ β ↔ |log ρ + k * β| ≤ vdwStripHalfWidth (k * β)`. -/
theorem vdwLowerRoot_lt_vdwUpperRoot_iff {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hβ : 2 / k < β) :
    vdwLowerRoot k ρ β < vdwUpperRoot k ρ β ↔
      |Real.log ρ + k * β| ≤ vdwStripHalfWidth (k * β) := by
  have hm : 2 < k * β := (div_lt_iff₀' hk).mp hβ
  set m := k * β; set c := Real.log ρ; set θ := vdwStripHalfWidth m
  have hc_exp : Real.exp c = ρ := Real.exp_log hρ
  have hsp := vdwSpinodal_mem_Ioo hm
  have hlo_st := isVdWStationary_vdwLowerRoot k ρ β
  have hup_st := isVdWStationary_vdwUpperRoot k ρ β
  have hfun_eq : vdwStationaryFun m (vdwLowerRoot k ρ β) =
      vdwStationaryFun m (vdwUpperRoot k ρ β) :=
    ((isVdWStationary_iff_fun k ρ β _).mp hlo_st).2.trans
      ((isVdWStationary_iff_fun k ρ β _).mp hup_st).2.symm
  constructor
  · intro hlt; by_contra hnot; rw [not_le] at hnot
    have huniq : vdwLowerRoot k ρ β = vdwUpperRoot k ρ β := by
      rcases lt_trichotomy (c + m) 0 with hc | heq | hc
      · have hgt : θ < -(c + m) := by rwa [abs_of_neg hc] at hnot
        have hloc : ∀ y, IsVdWStationary k ρ β y → y ∈ Ioc (0 : ℝ) (vdwSpinodalLower m) := by
          intro y hy; have hy' := (isVdWStationary_iff_fun k ρ β y).mp hy
          refine ⟨hy'.1.1, ?_⟩; by_contra hgt_y; rw [not_le] at hgt_y
          rcases le_or_gt y (vdwSpinodalUpper m) with hy_up | hy_up
          · have hanti := (strictAntiOn_vdwStationaryFun_mid hm).antitoneOn
              ⟨hgt_y.le, hy_up⟩ ⟨(hsp.2.1.trans hsp.2.2.1).le, le_rfl⟩ hy_up
            rw [vdwStationaryFun_spinodalUpper, hy'.2] at hanti; linarith
          · have hmono := strictMonoOn_vdwStationaryFun_upper hm
              ⟨le_rfl, hsp.2.2.2⟩ ⟨hy_up.le, hy'.1.2⟩ hy_up
            rw [vdwStationaryFun_spinodalUpper, hy'.2] at hmono; linarith
        exact (strictMonoOn_vdwStationaryFun_lower hm).injOn
          (hloc _ hlo_st) (hloc _ hup_st) hfun_eq
      · rw [heq, abs_zero] at hnot; linarith [vdwStripHalfWidth_pos hm]
      · have hgt : θ < c + m := by rwa [abs_of_pos hc] at hnot
        have hloc : ∀ y, IsVdWStationary k ρ β y → y ∈ Ico (vdwSpinodalUpper m) 1 := by
          intro y hy; have hy' := (isVdWStationary_iff_fun k ρ β y).mp hy
          refine ⟨?_, hy'.1.2⟩; by_contra hlt_y; rw [not_le] at hlt_y
          rcases le_or_gt y (vdwSpinodalLower m) with hy_lo | hy_lo
          · have hmono := (strictMonoOn_vdwStationaryFun_lower hm).monotoneOn
              ⟨hy'.1.1, hy_lo⟩ ⟨hsp.1, le_rfl⟩ hy_lo
            rw [vdwStationaryFun_spinodalLower] at hmono; linarith [hy'.2]
          · have hanti := strictAntiOn_vdwStationaryFun_mid hm
              ⟨le_rfl, (hsp.2.1.trans hsp.2.2.1).le⟩ ⟨hy_lo.le, hlt_y.le⟩ hy_lo
            rw [vdwStationaryFun_spinodalLower] at hanti; linarith [hy'.2]
        exact (strictMonoOn_vdwStationaryFun_upper hm).injOn
          (hloc _ hlo_st) (hloc _ hup_st) hfun_eq
    linarith [hc_exp]
  · intro hstrip; rw [abs_le] at hstrip
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := exists_root_lower_of_le (c := c) hm
      (by rw [vdwStationaryFun_spinodalLower]; linarith)
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := exists_root_upper_of_ge (c := c) hm
      (by rw [vdwStationaryFun_spinodalUpper]; linarith)
    have hr₁_st : IsVdWStationary k ρ β r₁ := (isVdWStationary_iff_fun k ρ β r₁).mpr
      ⟨⟨hr₁_mem.1, hr₁_mem.2.trans_lt (hsp.2.1.trans (by norm_num))⟩, hr₁_eq⟩
    have hr₂_st : IsVdWStationary k ρ β r₂ := (isVdWStationary_iff_fun k ρ β r₂).mpr
      ⟨⟨(hsp.1.trans hsp.2.1 |>.trans hsp.2.2.1).trans_le hr₂_mem.1, hr₂_mem.2⟩, hr₂_eq⟩
    linarith [vdwLowerRoot_le_of_isVdWStationary hr₁_st,
      le_vdwUpperRoot_of_isVdWStationary hr₂_st, hr₁_mem.2, hr₂_mem.1, hsp.2.1, hsp.2.2.1, hc_exp]

/-- Strict separation inside the open spinodal strip `|log ρ + k * β| < vdwStripHalfWidth (k * β)`
for `0 < k`, `0 < ρ`, and `β > 2 / k`, with a third intermediate root between the spinodals. -/
theorem exists_three_roots_in_strip {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hβ : 2 / k < β)
    (hstrip : |Real.log ρ + k * β| < vdwStripHalfWidth (k * β)) :
    vdwLowerRoot k ρ β < vdwSpinodalLower (k * β) ∧
      (∃ x_mid ∈ Ioo (vdwSpinodalLower (k * β)) (vdwSpinodalUpper (k * β)),
        IsVdWStationary k ρ β x_mid ∧
          ρ = (x_mid / (1 - x_mid)) * Real.exp (-2 * k * β * x_mid)) ∧
      vdwSpinodalUpper (k * β) < vdwUpperRoot k ρ β := by
  have hm : 2 < k * β := (div_lt_iff₀' hk).mp hβ
  set m := k * β; set c := Real.log ρ
  have hsp := vdwSpinodal_mem_Ioo hm
  rw [abs_lt] at hstrip
  have hc_lt : c < vdwStationaryFun m (vdwSpinodalLower m) := by
    rw [vdwStationaryFun_spinodalLower]; linarith
  have hc_gt : vdwStationaryFun m (vdwSpinodalUpper m) < c := by
    rw [vdwStationaryFun_spinodalUpper]; linarith
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := exists_root_lower_of_le hm hc_lt.le
  have hr₁_lt : r₁ < vdwSpinodalLower m :=
    lt_of_le_of_ne hr₁_mem.2 fun heq ↦ by rw [heq] at hr₁_eq; linarith
  have hr₁_st : IsVdWStationary k ρ β r₁ := (isVdWStationary_iff_fun k ρ β r₁).mpr
    ⟨⟨hr₁_mem.1, hr₁_lt.trans (hsp.2.1.trans (by norm_num))⟩, hr₁_eq⟩
  obtain ⟨x_mid, hm_mem, hm_eq⟩ := intermediate_value_Icc' (hsp.2.1.trans hsp.2.2.1).le
    ((continuousOn_vdwStationaryFun m).mono fun t ht ↦
      ⟨hsp.1.trans_le ht.1, ht.2.trans_lt hsp.2.2.2⟩) ⟨hc_gt.le, hc_lt.le⟩
  have hm_ioo : x_mid ∈ Ioo (vdwSpinodalLower m) (vdwSpinodalUpper m) :=
    ⟨lt_of_le_of_ne hm_mem.1 fun h ↦ by rw [← h] at hm_eq; linarith,
      lt_of_le_of_ne hm_mem.2 fun h ↦ by rw [h] at hm_eq; linarith⟩
  have hm_st : IsVdWStationary k ρ β x_mid := (isVdWStationary_iff_fun k ρ β x_mid).mpr
    ⟨⟨hsp.1.trans hm_ioo.1, hm_ioo.2.trans hsp.2.2.2⟩, hm_eq⟩
  obtain ⟨hm_01, hm_log⟩ := (isVdWStationary_iff k ρ β x_mid).mp hm_st
  have hm_ρ : ρ = (x_mid / (1 - x_mid)) * Real.exp (-2 * k * β * x_mid) := by
    rw [← Real.exp_log hρ, hm_log, Real.exp_add,
      Real.exp_log (div_pos hm_01.1 (sub_pos.mpr hm_01.2)), mul_comm]
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := exists_root_upper_of_ge hm hc_gt.le
  have hr₂_gt : vdwSpinodalUpper m < r₂ :=
    lt_of_le_of_ne hr₂_mem.1 fun heq ↦ by rw [← heq] at hr₂_eq; linarith
  have hr₂_st : IsVdWStationary k ρ β r₂ := (isVdWStationary_iff_fun k ρ β r₂).mpr
    ⟨⟨(hsp.1.trans hsp.2.1 |>.trans hsp.2.2.1).trans hr₂_gt, hr₂_mem.2⟩, hr₂_eq⟩
  exact ⟨(vdwLowerRoot_le_of_isVdWStationary hr₁_st).trans_lt hr₁_lt,
    ⟨x_mid, hm_ioo, hm_st, hm_ρ⟩, hr₂_gt.trans_le (le_vdwUpperRoot_of_isVdWStationary hr₂_st)⟩

private lemma tanh_lt_one (u : ℝ) : Real.tanh u < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

private lemma tanh_nonpos_of_nonpos {u : ℝ} (hu : u ≤ 0) : Real.tanh u ≤ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hu) (Real.cosh_pos u).le

private lemma tanh_lt_self_of_pos {y : ℝ} (hy : 0 < y) : Real.tanh y < y := by
  have hmono : StrictMonoOn (fun t ↦ t - Real.tanh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    rw [(hid.fun_sub (Real.hasDerivAt_tanh t)).deriv, sub_pos,
      div_lt_one (sq_pos_of_pos (Real.cosh_pos t))]
    nlinarith [Real.one_lt_cosh.mpr ht.ne']
  have hlt := hmono (mem_Ici.mpr le_rfl) hy.le hy
  simp only [Real.tanh_zero, sub_zero] at hlt; linarith

/-- For `m ≤ 2`, the self-consistency equation `Δ = tanh ((1 / 2) * m * Δ)` has no positive
solution `Δ > 0`. -/
theorem not_exists_tanh_eq_of_le_two {m : ℝ} (hm2 : m ≤ 2) :
    ¬ ∃ Δ > 0, Δ = Real.tanh ((1 / 2 : ℝ) * m * Δ) := by
  rintro ⟨Δ, hΔ, heq⟩
  rcases le_or_gt m 0 with hm_le | hm_pos
  · have htanh := tanh_nonpos_of_nonpos (show (1 / 2 : ℝ) * m * Δ ≤ 0 by nlinarith)
    linarith
  · have htanh := tanh_lt_self_of_pos (show 0 < (1 / 2 : ℝ) * m * Δ by positivity)
    nlinarith

private lemma tanh_eq_iff_vdwStationaryFun {m Δ : ℝ} (hΔ : Δ ∈ Ioo (-1 : ℝ) 1) :
    Δ = Real.tanh ((1 / 2 : ℝ) * m * Δ) ↔ vdwStationaryFun m ((1 + Δ) / 2) = -m := by
  have hratio : ((1 + Δ) / 2) / (1 - (1 + Δ) / 2) = (1 + Δ) / (1 - Δ) := by field_simp; ring
  have hartanh := Real.artanh_eq_half_log (Ioo_subset_Icc_self hΔ)
  rw [vdwStationaryFun_eq, hratio, show Real.log ((1 + Δ) / (1 - Δ)) = 2 * Real.artanh Δ by
    linarith]
  refine ⟨fun heq ↦ ?_, fun hstat ↦ ?_⟩
  · have harg := congrArg Real.artanh heq; rw [Real.artanh_tanh] at harg; linarith
  · have ht := congrArg Real.tanh (show Real.artanh Δ = (1 / 2 : ℝ) * m * Δ by linarith)
    rwa [Real.tanh_artanh hΔ] at ht

/-- For `2 < m`, the self-consistency equation `Δ = tanh ((1 / 2) * m * Δ)` has a unique
positive solution `Δ > 0`, and that solution satisfies `Δ < 1`. -/
theorem existsUnique_tanh_eq_of_two_lt {m : ℝ} (hm : 2 < m) :
    ∃! Δ, 0 < Δ ∧ Δ = Real.tanh ((1 / 2 : ℝ) * m * Δ) := by
  have hsp := vdwSpinodal_mem_Ioo hm
  have hc_gt : vdwStationaryFun m (vdwSpinodalUpper m) < -m := by
    rw [vdwStationaryFun_spinodalUpper]; linarith [vdwStripHalfWidth_pos hm]
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := exists_root_upper_of_ge hm hc_gt.le
  have hx₂_gt : vdwSpinodalUpper m < x₂ :=
    lt_of_le_of_ne hx₂_mem.1 fun heq ↦ by rw [← heq] at hx₂_eq; linarith
  set Δ₂ := 2 * x₂ - 1
  have hΔ₂_pos : 0 < Δ₂ := by dsimp [Δ₂]; linarith [hsp.2.2.1.trans hx₂_gt]
  have hΔ₂_lt1 : Δ₂ < 1 := by dsimp [Δ₂]; linarith [hx₂_mem.2]
  have hΔ₂_eq : Δ₂ = Real.tanh ((1 / 2 : ℝ) * m * Δ₂) := by
    rw [tanh_eq_iff_vdwStationaryFun ⟨by linarith, hΔ₂_lt1⟩]
    simpa [Δ₂, show (1 + (2 * x₂ - 1)) / 2 = x₂ by ring] using hx₂_eq
  refine ⟨Δ₂, ⟨hΔ₂_pos, hΔ₂_eq⟩, fun Δ ⟨hΔ_pos, hΔ_eq⟩ ↦ ?_⟩
  have hΔ_lt1 : Δ < 1 := hΔ_eq.symm ▸ tanh_lt_one ((1 / 2 : ℝ) * m * Δ)
  have hx_eq := (tanh_eq_iff_vdwStationaryFun ⟨by linarith, hΔ_lt1⟩).mp hΔ_eq
  set x := (1 + Δ) / 2
  have hx_gt_up := mem_upper_of_gt_neg_mul hm le_rfl (by dsimp [x]; linarith) hx_eq
  have hx_x₂ : x = x₂ := (strictMonoOn_vdwStationaryFun_upper hm).injOn
    ⟨hx_gt_up.le, by dsimp [x]; linarith⟩ ⟨hx₂_gt.le, hx₂_mem.2⟩ (hx_eq.trans hx₂_eq.symm)
  dsimp [Δ₂, x] at hx_x₂ ⊢; linarith

/-- Mean-field coexistence curve `log ρ + k * β = 0` for `0 < k`, `0 < ρ`, and `β > 2 / k`:
`ρ = exp (-k * β)`, there is a unique positive solution `Δ > 0` of
`Δ = tanh ((1 / 2) * k * β * Δ)`, and that solution satisfies `Δ < 1`,
`vdwLowerRoot = (1 - Δ) / 2 < 1 / 2 < (1 + Δ) / 2 = vdwUpperRoot`, with both roots maximizing
`vdwObjective`. -/
theorem prop_CW_coexistence {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hβ : 2 / k < β) (hcurve : Real.log ρ + k * β = 0) :
    ρ = Real.exp (-k * β) ∧
    (∃! Δ, 0 < Δ ∧ Δ = Real.tanh ((1 / 2 : ℝ) * k * β * Δ)) ∧
    ∀ Δ, 0 < Δ → Δ = Real.tanh ((1 / 2 : ℝ) * k * β * Δ) →
      Δ < 1 ∧
      vdwLowerRoot k ρ β = (1 - Δ) / 2 ∧
      vdwUpperRoot k ρ β = (1 + Δ) / 2 ∧
      vdwLowerRoot k ρ β < 1 / 2 ∧ 1 / 2 < vdwUpperRoot k ρ β ∧
      IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwLowerRoot k ρ β) ∧
      IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) (vdwUpperRoot k ρ β) ∧
      lyapunovVdW k ρ β =
        -k * β * vdwLowerRoot k ρ β ^ 2 - Real.log (1 - vdwLowerRoot k ρ β) ∧
      lyapunovVdW k ρ β =
        -k * β * vdwUpperRoot k ρ β ^ 2 - Real.log (1 - vdwUpperRoot k ρ β) := by
  have hm : 2 < k * β := (div_lt_iff₀' hk).mp hβ
  have hsp := vdwSpinodal_mem_Ioo hm
  have hρ_eq : Real.log ρ = -k * β := by linarith
  have hρ_exp : ρ = Real.exp (-k * β) := by rw [← Real.exp_log hρ, hρ_eq]
  have hex_uniq : ∃! Δ, 0 < Δ ∧ Δ = Real.tanh ((1 / 2 : ℝ) * k * β * Δ) := by
    simpa only [mul_assoc] using existsUnique_tanh_eq_of_two_lt hm
  refine ⟨hρ_exp, hex_uniq, fun Δ hΔ_pos hΔ_eq ↦ ?_⟩
  have hΔ_lt1 : Δ < 1 := hΔ_eq.symm ▸ tanh_lt_one ((1 / 2 : ℝ) * k * β * Δ)
  set x₂ := (1 + Δ) / 2; set x₁ := (1 - Δ) / 2
  have hx₂_half : 1 / 2 < x₂ := by dsimp [x₂]; linarith
  have hx₂_lt1 : x₂ < 1 := by dsimp [x₂]; linarith
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith
  have hx₁_half : x₁ < 1 / 2 := by dsimp [x₁]; linarith
  have hx₂_fun : vdwStationaryFun (k * β) x₂ = -(k * β) :=
    (tanh_eq_iff_vdwStationaryFun ⟨by linarith, hΔ_lt1⟩).mp
      (by simpa [mul_assoc] using hΔ_eq)
  have hx₂_gt_up := mem_upper_of_gt_neg_mul hm le_rfl hx₂_half hx₂_fun
  have hx₂_st : IsVdWStationary k ρ β x₂ :=
    (isVdWStationary_iff_fun k ρ β x₂).mpr ⟨⟨by linarith, hx₂_lt1⟩, by linarith⟩
  have hx₁_eq : x₁ = 1 - x₂ := by dsimp [x₁, x₂]; ring
  have hx₁_st : IsVdWStationary k ρ β x₁ :=
    hx₁_eq ▸ (isVdWStationary_one_sub_iff hcurve).mpr hx₂_st
  have hup_eq : vdwUpperRoot k ρ β = x₂ := vdwUpperRoot_eq_of_spinodalUpper_lt hm hx₂_st hx₂_gt_up
  have hlo_eq : vdwLowerRoot k ρ β = x₁ := vdwLowerRoot_eq_of_lt_spinodalLower hm hx₁_st
    (by rw [hx₁_eq]; linarith [vdwSpinodalUpper_eq_one_sub (k * β)])
  have hobj_mono : StrictMonoOn (vdwObjective k ρ β) (Icc (1 / 2) x₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) x₂)
      (continuous_vdwObjective k ρ β).continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans ht.1, ht.2.trans hx₂_lt1⟩
    rw [(hasDerivAt_vdwObjective k ρ β ht_ioo).deriv]
    have hgt : vdwStationaryFun (k * β) t < -(k * β) := by
      rcases le_or_gt t (vdwSpinodalUpper (k * β)) with ht_up | ht_up
      · have hanti := strictAntiOn_vdwStationaryFun_mid hm
          ⟨hsp.2.1.le, hsp.2.2.1.le⟩ ⟨(hsp.2.1.trans ht.1).le, ht_up⟩ ht.1
        rw [vdwStationaryFun_half] at hanti; exact hanti
      · have hmono := strictMonoOn_vdwStationaryFun_upper hm
          ⟨ht_up.le, ht.2.trans hx₂_lt1⟩ ⟨hx₂_gt_up.le, hx₂_lt1⟩ ht.2
        linarith
    rw [vdwStationaryFun_eq] at hgt; linarith
  have hhalf_lt :=
    hobj_mono (left_mem_Icc.mpr hx₂_half.le) (right_mem_Icc.mpr hx₂_half.le) hx₂_half
  have hsymm : vdwObjective k ρ β x₁ = vdwObjective k ρ β x₂ := by
    have h := vdwObjective_sub_one_sub k ρ β x₂
    rw [hcurve, mul_zero, sub_eq_zero] at h; rw [hx₁_eq, h]
  have hmax_lo : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x₁ := by
    obtain ⟨z, hz, hz_max⟩ := exists_isMaxOn_vdwObjective k ρ β
    have hz_st := isVdWStationary_of_isMaxOn hz hz_max
    have hz_fun := ((isVdWStationary_iff_fun k ρ β z).mp hz_st).2
    have hz_ioo := ((isVdWStationary_iff k ρ β z).mp hz_st).1
    have hz_eq : vdwObjective k ρ β z = vdwObjective k ρ β x₁ := by
      rcases lt_trichotomy z (1 / 2) with hz_lt | rfl | hz_gt
      · have h1mz_fun := ((isVdWStationary_iff_fun k ρ β (1 - z)).mp
          ((isVdWStationary_one_sub_iff hcurve).mpr hz_st)).2
        have h1mz_up := mem_upper_of_gt_neg_mul hm (c := -(k * β)) le_rfl
          (show 1 / 2 < 1 - z by linarith) (by linarith)
        have h1mz_eq : 1 - z = x₂ := (strictMonoOn_vdwStationaryFun_upper hm).injOn
          ⟨h1mz_up.le, by linarith [hz_ioo.1]⟩ ⟨hx₂_gt_up.le, hx₂_lt1⟩ (by linarith)
        rw [show z = x₁ by linarith [hx₁_eq]]
      · have hle : vdwObjective k ρ β x₂ ≤ vdwObjective k ρ β (1 / 2) :=
          hz_max ⟨hx₂_half.le.trans' (by norm_num), hx₂_lt1.le⟩
        linarith
      · have hz_up := mem_upper_of_gt_neg_mul hm (c := -(k * β)) le_rfl hz_gt (by linarith)
        have hz_x₂ : z = x₂ := (strictMonoOn_vdwStationaryFun_upper hm).injOn
          ⟨hz_up.le, hz_ioo.2⟩ ⟨hx₂_gt_up.le, hx₂_lt1⟩ (by linarith)
        rw [hz_x₂, hsymm]
    exact fun y hy ↦ (hz_max hy).trans_eq hz_eq
  have hmax_up : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x₂ :=
    fun y hy ↦ (hmax_lo hy).trans_eq hsymm
  have hlyap1 : lyapunovVdW k ρ β = -k * β * x₁ ^ 2 - Real.log (1 - x₁) :=
    (lyapunovVdW_eq_of_isMaxOn ⟨hx₁_pos.le, hx₁_half.le.trans (by norm_num)⟩ hmax_lo).trans
      (vdwObjective_of_isVdWStationary hx₁_st)
  have hlyap2 : lyapunovVdW k ρ β = -k * β * x₂ ^ 2 - Real.log (1 - x₂) :=
    (lyapunovVdW_eq_of_isMaxOn ⟨hx₂_half.le.trans' (by norm_num), hx₂_lt1.le⟩ hmax_up).trans
      (vdwObjective_of_isVdWStationary hx₂_st)
  exact ⟨hΔ_lt1, hlo_eq, hup_eq, hlo_eq ▸ hx₁_half, hup_eq ▸ hx₂_half,
    hlo_eq ▸ hmax_lo, hup_eq ▸ hmax_up, hlo_eq ▸ hlyap1, hup_eq ▸ hlyap2⟩

/-- Equivalence `2 / k < -log ρ / k ↔ ρ < exp (-2)` characterizing the supercritical
coexistence regime `0 < ρ < exp (-2)` for `0 < k`. -/
theorem coexistence_beta_gt_critical_iff {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    2 / k < -Real.log ρ / k ↔ ρ < Real.exp (-2) := by
  rw [div_lt_div_iff_of_pos_right hk]
  refine ⟨fun h ↦ (Real.log_lt_log_iff hρ (Real.exp_pos (-2))).mp ?_, fun h ↦ ?_⟩
  · rw [Real.log_exp]; linarith
  · have hlog := Real.log_lt_log hρ h; rw [Real.log_exp] at hlog; linarith

private lemma critical_point_stationary {k : ℝ} (hk : 0 < k) :
    IsVdWStationary k (Real.exp (-2)) (2 / k) (1 / 2) := by
  rw [isVdWStationary_iff]; refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Real.log_exp, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one]
  field_simp; ring

/-- At the critical point `(exp (-2), 2 / k)`, `1 / 2` is the unique stationary solution. -/
theorem critical_point_roots {k : ℝ} (hk : 0 < k) :
    vdwLowerRoot k (Real.exp (-2)) (2 / k) = 1 / 2 ∧
      vdwUpperRoot k (Real.exp (-2)) (2 / k) = 1 / 2 := by
  have hkb : k * (2 / k) ≤ 2 := by rw [mul_div_cancel₀ _ hk.ne']
  have hst := critical_point_stationary hk
  obtain ⟨_, _, huniq⟩ := existsUnique_isVdWStationary_of_mul_le_two (ρ := Real.exp (-2)) hkb
  exact ⟨(huniq _ (isVdWStationary_vdwLowerRoot _ _ _)).trans (huniq _ hst).symm,
    (huniq _ (isVdWStationary_vdwUpperRoot _ _ _)).trans (huniq _ hst).symm⟩

/-- Evaluation `lyapunovVdW k (exp (-2)) (2 / k) = log 2 - 1 / 2` at the critical point. -/
theorem critical_point_lyapunovVdW {k : ℝ} (hk : 0 < k) :
    lyapunovVdW k (Real.exp (-2)) (2 / k) = Real.log 2 - 1 / 2 := by
  have hkb : k * (2 / k) ≤ 2 := by rw [mul_div_cancel₀ _ hk.ne']
  have hst := critical_point_stationary hk
  have hmax := (isMaxOn_iff_isVdWStationary_of_mul_le_two hkb ⟨by norm_num, by norm_num⟩).mpr hst
  rw [lyapunovVdW_eq_of_isMaxOn ⟨by norm_num, by norm_num⟩ hmax,
    vdwObjective_of_isVdWStationary hst, show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]
  field_simp; ring

/-- At the critical point `(exp (-2), 2 / k)`, `log ρ + k * β = 0`, `β_c = -log ρ_c / k`,
both stationary roots equal `1 / 2`, and `λ_vdW = log 2 - 1 / 2`. -/
theorem critical_point_coexistence {k : ℝ} (hk : 0 < k) :
    Real.log (Real.exp (-2)) + k * (2 / k) = 0 ∧ -Real.log (Real.exp (-2)) / k = 2 / k ∧
      vdwLowerRoot k (Real.exp (-2)) (2 / k) = 1 / 2 ∧
      vdwUpperRoot k (Real.exp (-2)) (2 / k) = 1 / 2 ∧
      lyapunovVdW k (Real.exp (-2)) (2 / k) = Real.log 2 - 1 / 2 :=
  ⟨by rw [Real.log_exp, mul_div_cancel₀ _ hk.ne']; ring, by rw [Real.log_exp]; ring,
    (critical_point_roots hk).1, (critical_point_roots hk).2, critical_point_lyapunovVdW hk⟩

private lemma coexistence_beta_props {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ_lt : ρ < Real.exp (-2)) :
    IsMaxOn (vdwObjective k ρ (-Real.log ρ / k)) (Icc (0 : ℝ) 1)
      (vdwLowerRoot k ρ (-Real.log ρ / k)) ∧
    IsMaxOn (vdwObjective k ρ (-Real.log ρ / k)) (Icc (0 : ℝ) 1)
      (vdwUpperRoot k ρ (-Real.log ρ / k)) ∧
    vdwLowerRoot k ρ (-Real.log ρ / k) < 1 / 2 ∧ 1 / 2 < vdwUpperRoot k ρ (-Real.log ρ / k) := by
  have hβ_gt : 2 / k < -Real.log ρ / k := (coexistence_beta_gt_critical_iff hk hρ).mpr hρ_lt
  have hcurve : Real.log ρ + k * (-Real.log ρ / k) = 0 := by rw [mul_div_cancel₀ _ hk.ne']; ring
  obtain ⟨_, ⟨Δ, ⟨hΔ_pos, hΔ_eq⟩, _⟩, hprops⟩ := prop_CW_coexistence hk hρ hβ_gt hcurve
  have h := hprops Δ hΔ_pos hΔ_eq
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma sub_lyapunovVdW_ge_of_isMaxOn {k ρ β b x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (vdwObjective k ρ β) (Icc (0 : ℝ) 1) x) :
    k * x ^ 2 * (b - β) ≤ lyapunovVdW k ρ b - lyapunovVdW k ρ β := by
  have h1 := lyapunovVdW_eq_of_isMaxOn hx hmax
  have h2 := vdwObjective_le_lyapunovVdW (k := k) (ρ := ρ) (β := b) hx
  have hdiff : vdwObjective k ρ b x - vdwObjective k ρ β x = k * x ^ 2 * (b - β) := by simp; ring
  linarith

/-- Left-hand secant upper bound on `b ↦ lyapunovVdW k ρ b` below the transition point
`β_cr = -log ρ / k`. -/
theorem slope_lyapunovVdW_beta_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ_lt : ρ < Real.exp (-2)) {b : ℝ} (hb : b < -Real.log ρ / k) :
    (lyapunovVdW k ρ b - lyapunovVdW k ρ (-Real.log ρ / k)) / (b - (-Real.log ρ / k)) ≤
      k * vdwLowerRoot k ρ (-Real.log ρ / k) ^ 2 := by
  have h := sub_lyapunovVdW_ge_of_isMaxOn (b := b)
    (Ioo_subset_Icc_self (vdwLowerRoot_mem_Ioo k ρ (-Real.log ρ / k)))
    (coexistence_beta_props hk hρ hρ_lt).1
  rw [div_le_iff_of_neg (sub_neg.mpr hb)]; linarith

/-- Right-hand secant lower bound on `b ↦ lyapunovVdW k ρ b` above the transition point
`β_cr = -log ρ / k`. -/
theorem le_slope_lyapunovVdW_beta {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ_lt : ρ < Real.exp (-2)) {b : ℝ} (hb : -Real.log ρ / k < b) :
    k * vdwUpperRoot k ρ (-Real.log ρ / k) ^ 2 ≤
      (lyapunovVdW k ρ b - lyapunovVdW k ρ (-Real.log ρ / k)) / (b - (-Real.log ρ / k)) := by
  have h := sub_lyapunovVdW_ge_of_isMaxOn (b := b)
    (Ioo_subset_Icc_self (vdwUpperRoot_mem_Ioo k ρ (-Real.log ρ / k)))
    (coexistence_beta_props hk hρ hρ_lt).2.1
  rw [le_div_iff₀ (sub_pos.mpr hb)]; linarith

/-- Failure of differentiability with respect to `β` at the phase-transition threshold
`β_cr = -log ρ / k` for `0 < k`, `0 < ρ < exp (-2)`. -/
theorem not_differentiableAt_lyapunovVdW_beta {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ_lt : ρ < Real.exp (-2)) :
    ¬ DifferentiableAt ℝ (fun b ↦ lyapunovVdW k ρ b) (-Real.log ρ / k) := by
  intro hdiff
  set β_cr := -Real.log ρ / k
  have hprops := coexistence_beta_props hk hρ hρ_lt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hge_deriv : k * vdwUpperRoot k ρ β_cr ^ 2 ≤ deriv (fun b ↦ lyapunovVdW k ρ b) β_cr := by
    refine ge_of_tendsto (hslope.mono_left (nhdsGT_le_nhdsNE β_cr)) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [slope_def_field]; exact le_slope_lyapunovVdW_beta hk hρ hρ_lt hb
  have hle_deriv : deriv (fun b ↦ lyapunovVdW k ρ b) β_cr ≤ k * vdwLowerRoot k ρ β_cr ^ 2 := by
    refine le_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE β_cr)) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [slope_def_field]; exact slope_lyapunovVdW_beta_le hk hρ hρ_lt hb
  have hx_sq_lt : vdwLowerRoot k ρ β_cr ^ 2 < vdwUpperRoot k ρ β_cr ^ 2 := by
    nlinarith [(vdwLowerRoot_mem_Ioo k ρ β_cr).1, hprops.2.2.1, hprops.2.2.2]
  nlinarith

/-- Failure of differentiability with respect to `ρ` along the coexistence curve
`ρ = exp (-k * β)` for `0 < k`, `β > 2 / k`. -/
theorem not_differentiableAt_lyapunovVdW_rho {k β : ℝ} (hk : 0 < k) (hβ : 2 / k < β) :
    ¬ DifferentiableAt ℝ (fun r ↦ lyapunovVdW k r β) (Real.exp (-k * β)) := by
  intro hdiff
  set r₀ := Real.exp (-k * β)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hcurve : Real.log r₀ + k * β = 0 := by dsimp [r₀]; rw [Real.log_exp]; ring
  obtain ⟨_, ⟨Δ, ⟨hΔ_pos, hΔ_eq⟩, _⟩, hprops⟩ := prop_CW_coexistence hk hr₀_pos hβ hcurve
  have hΔ := hprops Δ hΔ_pos hΔ_eq
  set x₁ := vdwLowerRoot k r₀ β; set x₂ := vdwUpperRoot k r₀ β
  have hx₁_mem := Ioo_subset_Icc_self (vdwLowerRoot_mem_Ioo k r₀ β)
  have hx₂_mem := Ioo_subset_Icc_self (vdwUpperRoot_mem_Ioo k r₀ β)
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, IsMaxOn (vdwObjective k r₀ β) (Icc (0 : ℝ) 1) x →
      ∀ r : ℝ, (Real.log r - Real.log r₀) * x ≤ lyapunovVdW k r β - lyapunovVdW k r₀ β := by
    intro x hx hmax r
    have h0 := lyapunovVdW_eq_of_isMaxOn hx hmax
    have hle_r := vdwObjective_le_lyapunovVdW (k := k) (ρ := r) (β := β) hx
    have hdiff_obj : vdwObjective k r β x - vdwObjective k r₀ β x =
        (Real.log r - Real.log r₀) * x := by simp; ring
    linarith
  have hslope_h := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hslope_log := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log hr₀_pos.ne')
  have hge_deriv : r₀⁻¹ * x₂ ≤ deriv (fun r ↦ lyapunovVdW k r β) r₀ := by
    refine le_of_tendsto_of_tendsto
      ((hslope_log.mono_left (nhdsGT_le_nhdsNE r₀)).mul_const x₂)
      (hslope_h.mono_left (nhdsGT_le_nhdsNE r₀)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [slope_def_field]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sub_pos.mpr hr)]
    linarith [hbound x₂ hx₂_mem hΔ.2.2.2.2.2.2.1 r]
  have hle_deriv : deriv (fun r ↦ lyapunovVdW k r β) r₀ ≤ r₀⁻¹ * x₁ := by
    refine le_of_tendsto_of_tendsto
      (hslope_h.mono_left (nhdsLT_le_nhdsNE r₀))
      ((hslope_log.mono_left (nhdsLT_le_nhdsNE r₀)).mul_const x₁) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [slope_def_field]
    rw [div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv]
    nlinarith [hbound x₁ hx₁_mem hΔ.2.2.2.2.2.1 r, inv_neg''.mpr (sub_neg.mpr hr)]
  nlinarith [hΔ.2.2.2.1, hΔ.2.2.2.2.1, inv_pos.mpr hr₀_pos]

end SupercriticalAndPhaseTransition

end Papers.arxiv_2106_11874
