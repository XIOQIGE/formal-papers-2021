module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.ODE.ExistUnique

/-!
# The Kurth Second-Order Scale ODE and Kepler Eccentric-Anomaly Parametrization

This module develops the ordinary differential equation theory for the Kurth scale factor
$\phi : \mathbb{R} \to \mathbb{R}$ solving $\ddot{\phi} = \alpha (-\phi^{-2} + \phi^{-3})$
and constructs the explicit periodic family $\phi_\varepsilon$ for $|\varepsilon| < 1$ via
Kepler's eccentric anomaly equation.

## Main declarations

* `Papers.«arxiv-2107.01541».IsKurthScaleODE`, `Papers.«arxiv-2107.01541».isKurthScaleODE_iff`,
  `Papers.«arxiv-2107.01541».isKurthScaleODE_iff_contDiff_two`: predicate and $C^2$/$C^\infty$
  characterization of solutions to $\ddot{\phi} = \alpha (-\phi^{-2} + \phi^{-3})$.
* `Papers.«arxiv-2107.01541».isKurthScaleODE_inv`: separation-of-variables reciprocal bridge
  showing that $t \mapsto a(t)^{-1}$ solves `IsKurthScaleODE α` when $2 \dot{a}^2 - a \ddot{a} =
  \alpha a^5 (a - 1)$.
* `Papers.«arxiv-2107.01541».IsKurthScaleODE.energy_const`: conservation of the mechanical
  energy $\frac{1}{2} \dot{\phi}^2 + \alpha (-\phi^{-1} + \frac{1}{2} \phi^{-2})$.
* `Papers.«arxiv-2107.01541».eq_of_isKurthScaleODE`: global initial-value uniqueness on
  $\mathbb{R}$ for positive solutions via Grönwall's inequality on the first-order phase-plane
  system.
* `Papers.«arxiv-2107.01541».kurthPeriod`, `Papers.«arxiv-2107.01541».keplerTimeMap`,
  `Papers.«arxiv-2107.01541».kurthAnomaly`: period
  $T_\varepsilon = 2\pi (1 - \varepsilon^2)^{-3/2}$, strictly monotone Kepler time map, and
  real-analytic eccentric anomaly inverse for $|\varepsilon| < 1$.
* `Papers.«arxiv-2107.01541».kurthScale`: explicit scale factor
  $\phi_\varepsilon(t) = (1 - \varepsilon \cos E(t)) / (1 - \varepsilon^2)$ for $|\varepsilon| < 1$
  (extended by $1$ outside), satisfying `IsKurthScaleODE 1`, $\phi_\varepsilon(0) = 1$,
  $\dot{\phi}_\varepsilon(0) = \varepsilon$, $T_\varepsilon$-periodicity, minimality of
  $T_\varepsilon$ for $0 < |\varepsilon| < 1$, and uniform convergence
  $\phi_\varepsilon(t) \to 1$ as $\varepsilon \to 0$.
* `Papers.«arxiv-2107.01541».kurthScale_half_witness`: concrete non-vacuity check at
  $\varepsilon = 1 / 2$.

## Source correspondence

Formalizes the scale ODE, its reciprocal change of variables, and the periodic family
$\phi_\varepsilon$ from Markus Kunze, *A second look at the Kurth solution in galactic dynamics*
(`arXiv:2107.01541`):
* Section 1 (Introduction, lines 164--173): `Papers.«arxiv-2107.01541».IsKurthScaleODE`,
  `Papers.«arxiv-2107.01541».kurthPeriod`, `Papers.«arxiv-2107.01541».kurthScale`, periodicity and
  initial data $\phi_\varepsilon(0) = 1$, $\dot{\phi}_\varepsilon(0) = \varepsilon$, and limit as
  $\varepsilon \to 0$.
* Section 2 (Proof of main result, lines 630--635):
  `Papers.«arxiv-2107.01541».isKurthScaleODE_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_01541

section ScaleODE

/-- `IsKurthScaleODE α φ` asserts that `φ : ℝ → ℝ` is nowhere vanishing, twice differentiable on
`ℝ`, and satisfies the second-order Kurth scale ODE `φ'' = α * (-φ⁻² + φ⁻³)`. -/
def IsKurthScaleODE (α : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, φ t ≠ 0 ∧ HasDerivAt φ (deriv φ t) t ∧
    HasDerivAt (deriv φ) (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3)) t

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».IsKurthScaleODE`. -/
theorem isKurthScaleODE_def (α : ℝ) (φ : ℝ → ℝ) :
    IsKurthScaleODE α φ ↔
      ∀ t : ℝ, φ t ≠ 0 ∧ HasDerivAt φ (deriv φ t) t ∧
        HasDerivAt (deriv φ) (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3)) t :=
  Iff.rfl

/-- Characterization of `Papers.«arxiv-2107.01541».IsKurthScaleODE`. -/
@[simp, grind =]
theorem isKurthScaleODE_iff (α : ℝ) (φ : ℝ → ℝ) :
    IsKurthScaleODE α φ ↔
      ∀ t : ℝ, φ t ≠ 0 ∧ HasDerivAt φ (deriv φ t) t ∧
        HasDerivAt (deriv φ) (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3)) t :=
  Iff.rfl

/-- A solution to `IsKurthScaleODE α` is nowhere vanishing. -/
theorem IsKurthScaleODE.ne_zero {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) (t : ℝ) :
    φ t ≠ 0 :=
  (hφ t).1

/-- A solution to `IsKurthScaleODE α` has derivative `deriv φ t` at every `t : ℝ`. -/
theorem IsKurthScaleODE.hasDerivAt {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) (t : ℝ) :
    HasDerivAt φ (deriv φ t) t :=
  (hφ t).2.1

/-- The derivative of a solution to `IsKurthScaleODE α` satisfies the Kurth acceleration formula. -/
theorem IsKurthScaleODE.hasDerivAt_deriv {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ)
    (t : ℝ) : HasDerivAt (deriv φ) (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3)) t :=
  (hφ t).2.2

/-- A solution to `IsKurthScaleODE α` satisfies `deriv (deriv φ) t = α * (-(φ t)⁻¹ ^ 2 +
(φ t)⁻¹ ^ 3)`. -/
theorem IsKurthScaleODE.deriv_deriv {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) (t : ℝ) :
    deriv (deriv φ) t = α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3) :=
  (hφ.hasDerivAt_deriv t).deriv

/-- A solution to `IsKurthScaleODE α` is differentiable on `ℝ`. -/
theorem IsKurthScaleODE.differentiable {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) :
    Differentiable ℝ φ := fun t ↦
  (hφ.hasDerivAt t).differentiableAt

/-- A solution to `IsKurthScaleODE α` is continuous on `ℝ`. -/
theorem IsKurthScaleODE.continuous {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) :
    Continuous φ :=
  hφ.differentiable.continuous

/-- The first derivative of a solution to `IsKurthScaleODE α` is differentiable on `ℝ`. -/
theorem IsKurthScaleODE.differentiable_deriv {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) :
    Differentiable ℝ (deriv φ) := fun t ↦
  (hφ.hasDerivAt_deriv t).differentiableAt

/-- A solution to `IsKurthScaleODE α` is `C^2` on `ℝ`. -/
theorem IsKurthScaleODE.contDiff_two {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) :
    ContDiff ℝ 2 φ := by
  have hdd : deriv (deriv φ) = fun t ↦ α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3) :=
    funext hφ.deriv_deriv
  have hcont_dd : Continuous (deriv (deriv φ)) := by
    rw [hdd]
    exact continuous_const.mul
      (((hφ.continuous.inv₀ hφ.ne_zero).pow 2).neg.add
        ((hφ.continuous.inv₀ hφ.ne_zero).pow 3))
  have hcd1 : ContDiff ℝ 1 (deriv φ) :=
    contDiff_one_iff_deriv.mpr ⟨hφ.differentiable_deriv, hcont_dd⟩
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) from rfl, contDiff_succ_iff_deriv]
  exact ⟨hφ.differentiable, by simp, hcd1⟩

/-- Every solution to `IsKurthScaleODE α` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem IsKurthScaleODE.contDiff_infty {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ) :
    ContDiff ℝ ∞ φ := by
  rw [_root_.contDiff_infty]
  have hstep : ∀ n : ℕ, ContDiff ℝ n φ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · exact contDiff_zero.mpr hφ.continuous
      · rcases n with _ | n
        · exact hφ.contDiff_two.of_le (by norm_num)
        · have hprev : ContDiff ℝ (n + 1 : ℕ) φ := ih (n + 1) (Nat.lt_succ_self _)
          have hdd_cd : ContDiff ℝ n (deriv (deriv φ)) := by
            have hdd : deriv (deriv φ) = fun t ↦ α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3) :=
              funext hφ.deriv_deriv
            rw [hdd]
            have hφn : ContDiff ℝ n φ := hprev.of_le (by norm_cast; omega)
            exact contDiff_const.mul
              (((hφn.inv hφ.ne_zero).pow 2).neg.add ((hφn.inv hφ.ne_zero).pow 3))
          have hd_cd : ContDiff ℝ (n + 1 : ℕ) (deriv φ) := by
            rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by norm_cast,
              contDiff_succ_iff_deriv]
            exact ⟨hφ.differentiable_deriv, by simp, hdd_cd⟩
          rw [show ((n + 1 + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 from by norm_cast,
            contDiff_succ_iff_deriv]
          exact ⟨hφ.differentiable, by simp, hd_cd⟩
  exact hstep

/-- Equivalence between `IsKurthScaleODE α φ` and `C^2` regularity together with nonvanishing and
the pointwise second-derivative identity. -/
theorem isKurthScaleODE_iff_contDiff_two (α : ℝ) (φ : ℝ → ℝ) :
    IsKurthScaleODE α φ ↔
      ContDiff ℝ 2 φ ∧ (∀ t : ℝ, φ t ≠ 0) ∧
        ∀ t : ℝ, deriv (deriv φ) t = α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3) := by
  refine ⟨fun h ↦ ⟨h.contDiff_two, h.ne_zero, h.deriv_deriv⟩, ?_⟩
  rintro ⟨hcd, hne, hode⟩ t
  refine ⟨hne t, (hcd.differentiable (by norm_num) t).hasDerivAt, ?_⟩
  rw [← hode t]
  exact (hcd.differentiable_deriv_two t).hasDerivAt

/-- A solution to `IsKurthScaleODE α` that is positive at `0` stays strictly positive on `ℝ`. -/
theorem IsKurthScaleODE.pos_of_pos_zero {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ)
    (h0 : 0 < φ 0) (t : ℝ) : 0 < φ t := by
  by_contra hle
  push Not at hle
  have hlt : φ t < 0 := lt_of_le_of_ne hle (hφ.ne_zero t)
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ht hφ.continuous.continuousOn
      ⟨hlt.le, h0.le⟩
    exact hφ.ne_zero c hc
  · obtain ⟨c, -, hc⟩ := intermediate_value_Icc ht.le hφ.continuous.continuousOn
      ⟨hlt.le, h0.le⟩
    exact hφ.ne_zero c hc

/-- **Separation-of-variables reciprocal bridge.** If `a : ℝ → ℝ` is nowhere zero, twice
differentiable on `ℝ`, and satisfies `2 * (deriv a t) ^ 2 - a t * deriv (deriv a) t = α * a t ^ 5
* (a t - 1)`, then its reciprocal `t ↦ (a t)⁻¹` satisfies `IsKurthScaleODE α`. -/
theorem isKurthScaleODE_inv {α : ℝ} {a : ℝ → ℝ}
    (ha_ne : ∀ t : ℝ, a t ≠ 0)
    (ha_d1 : ∀ t : ℝ, HasDerivAt a (deriv a t) t)
    (ha_d2 : ∀ t : ℝ, HasDerivAt (deriv a) (deriv (deriv a) t) t)
    (hsep : ∀ t : ℝ,
      2 * (deriv a t) ^ 2 - a t * deriv (deriv a) t = α * a t ^ 5 * (a t - 1)) :
    IsKurthScaleODE α (fun t ↦ (a t)⁻¹) := by
  have hd_inv : ∀ s : ℝ,
      HasDerivAt (fun t ↦ (a t)⁻¹) (-deriv a s / a s ^ 2) s := fun s ↦
    ((ha_d1 s).inv (ha_ne s)).congr_deriv (by ring)
  have hderiv_inv : deriv (fun t ↦ (a t)⁻¹) = fun s ↦ -deriv a s / a s ^ 2 :=
    funext fun s ↦ (hd_inv s).deriv
  intro t
  refine ⟨inv_ne_zero (ha_ne t), ?_, ?_⟩
  · rw [hderiv_inv]
    exact hd_inv t
  · rw [hderiv_inv]
    have hnum : HasDerivAt (fun s ↦ -deriv a s) (-deriv (deriv a) t) t := (ha_d2 t).neg
    have hden : HasDerivAt (fun s ↦ a s ^ 2) (2 * a t * deriv a t) t :=
      ((ha_d1 t).fun_pow 2).congr_deriv (by simp)
    have hq := hnum.div hden (pow_ne_zero 2 (ha_ne t))
    refine hq.congr_deriv ?_
    have hsep_t := hsep t
    have ha0 : a t ≠ 0 := ha_ne t
    field_simp
    calc
      -(deriv (deriv a) t * a t) - -(deriv a t ^ 2 * 2)
          = 2 * deriv a t ^ 2 - a t * deriv (deriv a) t := by ring
      _ = α * a t ^ 5 * (a t - 1) := hsep_t
      _ = a t ^ 5 * α * (-1 + a t) := by ring

/-- **Energy conservation.** Along any solution `φ` to `IsKurthScaleODE α`, the mechanical energy
`(deriv φ t) ^ 2 / 2 + α * (-(φ t)⁻¹ + (φ t)⁻¹ ^ 2 / 2)` is constant on `ℝ`. -/
theorem IsKurthScaleODE.energy_const {α : ℝ} {φ : ℝ → ℝ} (hφ : IsKurthScaleODE α φ)
    (t₁ t₂ : ℝ) :
    (deriv φ t₁) ^ 2 / 2 + α * (-(φ t₁)⁻¹ + (φ t₁)⁻¹ ^ 2 / 2) =
      (deriv φ t₂) ^ 2 / 2 + α * (-(φ t₂)⁻¹ + (φ t₂)⁻¹ ^ 2 / 2) := by
  let E : ℝ → ℝ := fun t ↦ (deriv φ t) ^ 2 / 2 + α * (-(φ t)⁻¹ + (φ t)⁻¹ ^ 2 / 2)
  have hE : ∀ t : ℝ, HasDerivAt E 0 t := by
    intro t
    have hne : φ t ≠ 0 := hφ.ne_zero t
    have hd1 : HasDerivAt φ (deriv φ t) t := hφ.hasDerivAt t
    have hd2 : HasDerivAt (deriv φ) (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3)) t :=
      hφ.hasDerivAt_deriv t
    have hkin : HasDerivAt (fun s ↦ (deriv φ s) ^ 2 / 2)
        (deriv φ t * (α * (-(φ t)⁻¹ ^ 2 + (φ t)⁻¹ ^ 3))) t := by
      have hp := (hd2.pow 2).div_const 2
      refine hp.congr_deriv ?_
      ring
    have hinv : HasDerivAt (fun s ↦ (φ s)⁻¹) (-deriv φ t / φ t ^ 2) t :=
      (hd1.inv hne).congr_deriv (by ring)
    have hinv2 : HasDerivAt (fun s ↦ (φ s)⁻¹ ^ 2 / 2)
        ((φ t)⁻¹ * (-deriv φ t / φ t ^ 2)) t := by
      have hp := (hinv.pow 2).div_const 2
      refine hp.congr_deriv ?_
      ring
    have hpot : HasDerivAt (fun s ↦ α * (-(φ s)⁻¹ + (φ s)⁻¹ ^ 2 / 2))
        (α * (-(-deriv φ t / φ t ^ 2) + (φ t)⁻¹ * (-deriv φ t / φ t ^ 2))) t :=
      (hinv.neg.add hinv2).const_mul α
    refine (hkin.add hpot).congr_deriv ?_
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t ↦ (hE t).differentiableAt) (fun t ↦ (hE t).deriv) t₁ t₂

private lemma lipschitzOnWith_kurthVec (α m : ℝ) (hm : 0 < m) :
    LipschitzOnWith
      ⟨max 1 (|α| * (2 / m ^ 3 + 3 / m ^ 4)), le_trans zero_le_one (le_max_left _ _)⟩
      (fun p : ℝ × ℝ ↦ (p.2, α * (-(p.1)⁻¹ ^ 2 + (p.1)⁻¹ ^ 3)))
      {p : ℝ × ℝ | m ≤ p.1} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have hp1 : m ≤ p.1 := hp
  have hq1 : m ≤ q.1 := hq
  have hp_pos : 0 < p.1 := hm.trans_le hp1
  have hq_pos : 0 < q.1 := hm.trans_le hq1
  have hp_ne : p.1 ≠ 0 := hp_pos.ne'
  have hq_ne : q.1 ≠ 0 := hq_pos.ne'
  have h2 : |q.1⁻¹ ^ 2 - p.1⁻¹ ^ 2| ≤ 2 / m ^ 3 * |p.1 - q.1| := by
    have heq : q.1⁻¹ ^ 2 - p.1⁻¹ ^ 2 = (p.1 + q.1) / (p.1 ^ 2 * q.1 ^ 2) * (p.1 - q.1) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsplit : (p.1 + q.1) / (p.1 ^ 2 * q.1 ^ 2) =
        (p.1 * q.1 ^ 2)⁻¹ + (p.1 ^ 2 * q.1)⁻¹ := by
      field_simp
    have hb1 : (p.1 * q.1 ^ 2)⁻¹ ≤ (m ^ 3)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      rw [show m ^ 3 = m * m ^ 2 by ring]
      gcongr
    have hb2 : (p.1 ^ 2 * q.1)⁻¹ ≤ (m ^ 3)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      rw [show m ^ 3 = m ^ 2 * m by ring]
      gcongr
    linarith [hsplit, show 2 / m ^ 3 = (m ^ 3)⁻¹ + (m ^ 3)⁻¹ by ring]
  have h3 : |p.1⁻¹ ^ 3 - q.1⁻¹ ^ 3| ≤ 3 / m ^ 4 * |p.1 - q.1| := by
    have heq : p.1⁻¹ ^ 3 - q.1⁻¹ ^ 3 =
        (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2) / (p.1 ^ 3 * q.1 ^ 3) * -(p.1 - q.1) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsplit : (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2) / (p.1 ^ 3 * q.1 ^ 3) =
        (p.1 * q.1 ^ 3)⁻¹ + (p.1 ^ 2 * q.1 ^ 2)⁻¹ + (p.1 ^ 3 * q.1)⁻¹ := by
      field_simp
    have hm4 : (0 : ℝ) < m ^ 4 := by positivity
    have hb1 : (p.1 * q.1 ^ 3)⁻¹ ≤ (m ^ 4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hm4]
      rw [show m ^ 4 = m * m ^ 3 by ring]
      gcongr
    have hb2 : (p.1 ^ 2 * q.1 ^ 2)⁻¹ ≤ (m ^ 4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hm4]
      rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]
      gcongr
    have hb3 : (p.1 ^ 3 * q.1)⁻¹ ≤ (m ^ 4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hm4]
      rw [show m ^ 4 = m ^ 3 * m by ring]
      gcongr
    linarith [hsplit, show 3 / m ^ 4 = (m ^ 4)⁻¹ + (m ^ 4)⁻¹ + (m ^ 4)⁻¹ by ring]
  have hdiff :
      |α * (-p.1⁻¹ ^ 2 + p.1⁻¹ ^ 3) - α * (-q.1⁻¹ ^ 2 + q.1⁻¹ ^ 3)| ≤
        |α| * (2 / m ^ 3 + 3 / m ^ 4) * |p.1 - q.1| := by
    have hfac : α * (-p.1⁻¹ ^ 2 + p.1⁻¹ ^ 3) - α * (-q.1⁻¹ ^ 2 + q.1⁻¹ ^ 3) =
        α * ((q.1⁻¹ ^ 2 - p.1⁻¹ ^ 2) + (p.1⁻¹ ^ 3 - q.1⁻¹ ^ 3)) := by ring
    rw [hfac, abs_mul]
    calc
      |α| * |(q.1⁻¹ ^ 2 - p.1⁻¹ ^ 2) + (p.1⁻¹ ^ 3 - q.1⁻¹ ^ 3)|
          ≤ |α| * (|q.1⁻¹ ^ 2 - p.1⁻¹ ^ 2| + |p.1⁻¹ ^ 3 - q.1⁻¹ ^ 3|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg α)
      _ ≤ |α| * (2 / m ^ 3 * |p.1 - q.1| + 3 / m ^ 4 * |p.1 - q.1|) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) (abs_nonneg α)
      _ = |α| * (2 / m ^ 3 + 3 / m ^ 4) * |p.1 - q.1| := by ring
  change max (dist p.2 q.2) (dist (α * (-p.1⁻¹ ^ 2 + p.1⁻¹ ^ 3)) (α * (-q.1⁻¹ ^ 2 + q.1⁻¹ ^ 3))) ≤
    max 1 (|α| * (2 / m ^ 3 + 3 / m ^ 4)) * max (dist p.1 q.1) (dist p.2 q.2)
  refine max_le ?_ ?_
  · exact le_trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))
      (le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) (le_max_left _ _))
  · rw [Real.dist_eq]
    calc
      |α * (-p.1⁻¹ ^ 2 + p.1⁻¹ ^ 3) - α * (-q.1⁻¹ ^ 2 + q.1⁻¹ ^ 3)|
          ≤ |α| * (2 / m ^ 3 + 3 / m ^ 4) * |p.1 - q.1| := hdiff
      _ ≤ max 1 (|α| * (2 / m ^ 3 + 3 / m ^ 4)) * max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← Real.dist_eq p.1 q.1]
        exact mul_le_mul (le_max_right _ _) (le_max_left _ _) dist_nonneg
          (le_trans zero_le_one (le_max_left _ _))

/-- **Initial-value uniqueness for the Kurth scale ODE.** Any two positive solutions to
`IsKurthScaleODE α` with identical position and velocity at `t = 0` agree identically on `ℝ`. -/
theorem eq_of_isKurthScaleODE {α : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsKurthScaleODE α φ₁) (h₂ : IsKurthScaleODE α φ₂)
    (hpos₁ : ∀ t : ℝ, 0 < φ₁ t) (hpos₂ : ∀ t : ℝ, 0 < φ₂ t)
    (h0 : φ₁ 0 = φ₂ 0) (hd0 : deriv φ₁ 0 = deriv φ₂ 0) :
    φ₁ = φ₂ := by
  ext t
  let a : ℝ := -(|t| + 1)
  let b : ℝ := |t| + 1
  have ha0 : a < 0 := by dsimp [a]; linarith [abs_nonneg t]
  have h0b : 0 < b := by dsimp [b]; linarith [abs_nonneg t]
  have hab : a ≤ b := (ha0.trans h0b).le
  have hcont_min : Continuous fun r : ℝ ↦ min (φ₁ r) (φ₂ r) :=
    h₁.continuous.min h₂.continuous
  obtain ⟨rₘ, hrₘ_mem, hrₘ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    hcont_min.continuousOn
  let m : ℝ := min (φ₁ rₘ) (φ₂ rₘ)
  have hm : 0 < m := lt_min (hpos₁ rₘ) (hpos₂ rₘ)
  let K : ℝ≥0 := ⟨max 1 (|α| * (2 / m ^ 3 + 3 / m ^ 4)), le_trans zero_le_one (le_max_left _ _)⟩
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (p.2, α * (-(p.1)⁻¹ ^ 2 + (p.1)⁻¹ ^ 3))
  let s : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | m ≤ p.1}
  let γ₁ : ℝ → ℝ × ℝ := fun r ↦ (φ₁ r, deriv φ₁ r)
  let γ₂ : ℝ → ℝ × ℝ := fun r ↦ (φ₂ r, deriv φ₂ r)
  have heq : EqOn γ₁ γ₂ (Icc a b) :=
    ODE_solution_unique_of_mem_Icc
      (fun _ _ ↦ lipschitzOnWith_kurthVec α m hm)
      ⟨ha0, h0b⟩
      (h₁.continuous.prodMk h₁.differentiable_deriv.continuous).continuousOn
      (fun r _ ↦ (h₁.hasDerivAt r).prodMk (h₁.hasDerivAt_deriv r))
      (fun r hr ↦ le_trans (hrₘ_min (Ioo_subset_Icc_self hr)) (min_le_left _ _))
      (h₂.continuous.prodMk h₂.differentiable_deriv.continuous).continuousOn
      (fun r _ ↦ (h₂.hasDerivAt r).prodMk (h₂.hasDerivAt_deriv r))
      (fun r hr ↦ le_trans (hrₘ_min (Ioo_subset_Icc_self hr)) (min_le_right _ _))
      (Prod.ext h0 hd0)
  have ht_mem : t ∈ Icc a b := by
    dsimp [a, b]
    exact ⟨neg_le.mp (neg_le_abs t |>.trans (by linarith)),
      le_abs_self t |>.trans (by linarith)⟩
  exact congrArg Prod.fst (heq ht_mem)

end ScaleODE

section KeplerParametrization

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma one_sub_sq_pos {ε : ℝ} (hε : |ε| < 1) : 0 < 1 - ε ^ 2 := by
  rw [abs_lt] at hε
  nlinarith

private lemma one_sub_sq_rpow_pos {ε : ℝ} (hε : |ε| < 1) : 0 < (1 - ε ^ 2) ^ (3 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (one_sub_sq_pos hε) _

/-- The Kurth oscillation period `T_ε = 2 * π / (1 - ε ^ 2) ^ (3 / 2)` (positive for `|ε| < 1`). -/
noncomputable def kurthPeriod (ε : ℝ) : ℝ :=
  2 * π / (1 - ε ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthPeriod`. -/
theorem kurthPeriod_def (ε : ℝ) :
    kurthPeriod ε = 2 * π / (1 - ε ^ 2) ^ (3 / 2 : ℝ) :=
  rfl

/-- For `|ε| < 1`, the Kurth oscillation period `kurthPeriod ε` is strictly positive. -/
theorem kurthPeriod_pos {ε : ℝ} (hε : |ε| < 1) : 0 < kurthPeriod ε := by
  rw [kurthPeriod_def]
  exact div_pos Real.two_pi_pos (one_sub_sq_rpow_pos hε)

/-- At `ε = 0`, the Kurth oscillation period equals `2 * π`. -/
@[simp, grind =]
theorem kurthPeriod_zero : kurthPeriod 0 = 2 * π := by
  simp [kurthPeriod_def]

/-- Kepler's eccentric-anomaly time map shifted so that `keplerTimeMap ε (Real.arccos ε) = 0`. -/
noncomputable def keplerTimeMap (ε E : ℝ) : ℝ :=
  E - Real.arccos ε - ε * (Real.sin E - √(1 - ε ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».keplerTimeMap`. -/
theorem keplerTimeMap_def (ε E : ℝ) :
    keplerTimeMap ε E = E - Real.arccos ε - ε * (Real.sin E - √(1 - ε ^ 2)) :=
  rfl

/-- At `ε = 0`, `keplerTimeMap 0 E` reduces to `E - π / 2`. -/
@[simp, grind =]
theorem keplerTimeMap_zero_left (E : ℝ) : keplerTimeMap 0 E = E - π / 2 := by
  simp [keplerTimeMap_def]

/-- `keplerTimeMap ε` vanishes at `E = Real.arccos ε`. -/
@[simp, grind =]
theorem keplerTimeMap_arccos {ε : ℝ} : keplerTimeMap ε (Real.arccos ε) = 0 := by
  simp [keplerTimeMap_def, Real.sin_arccos]

/-- Derivative of `keplerTimeMap ε` at any eccentric anomaly `E`. -/
theorem hasDerivAt_keplerTimeMap (ε E : ℝ) :
    HasDerivAt (keplerTimeMap ε) (1 - ε * Real.cos E) E := by
  have heq : keplerTimeMap ε = fun x ↦ x - Real.arccos ε - ε * (Real.sin x - √(1 - ε ^ 2)) :=
    funext (keplerTimeMap_def ε)
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ x - Real.arccos ε) 1 E :=
    (hasDerivAt_id E).sub_const _
  have h2 : HasDerivAt (fun x : ℝ ↦ ε * (Real.sin x - √(1 - ε ^ 2))) (ε * Real.cos E) E := by
    simpa using ((Real.hasDerivAt_sin E).sub_const _).const_mul ε
  exact h1.sub h2

/-- Uniform lower bound `1 - |ε| ≤ 1 - ε * Real.cos E`. -/
theorem one_sub_abs_le_one_sub_mul_cos (ε E : ℝ) : 1 - |ε| ≤ 1 - ε * Real.cos E := by
  have hle : ε * Real.cos E ≤ |ε| := by
    calc
      ε * Real.cos E ≤ |ε * Real.cos E| := le_abs_self _
      _ = |ε| * |Real.cos E| := abs_mul _ _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one E) (abs_nonneg _)
      _ = |ε| := mul_one _
  linarith

/-- Positivity of `1 - ε * Real.cos E` when `|ε| < 1`. -/
theorem one_sub_mul_cos_pos {ε : ℝ} (hε : |ε| < 1) (E : ℝ) : 0 < 1 - ε * Real.cos E :=
  lt_of_lt_of_le (sub_pos.mpr hε) (one_sub_abs_le_one_sub_mul_cos ε E)

/-- For `|ε| < 1`, `keplerTimeMap ε` is strictly increasing on `ℝ`. -/
theorem strictMono_keplerTimeMap {ε : ℝ} (hε : |ε| < 1) : StrictMono (keplerTimeMap ε) :=
  strictMono_of_deriv_pos (fun E ↦ by
    rw [(hasDerivAt_keplerTimeMap ε E).deriv]
    exact one_sub_mul_cos_pos hε E)

private lemma abs_mul_sin_sub_sqrt_le (ε E : ℝ) :
    |ε * (Real.sin E - √(1 - ε ^ 2))| ≤ |ε| * (1 + √(1 - ε ^ 2)) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
  calc
    |Real.sin E - √(1 - ε ^ 2)| ≤ |Real.sin E| + |√(1 - ε ^ 2)| := abs_sub _ _
    _ ≤ 1 + √(1 - ε ^ 2) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (Real.abs_sin_le_one E) le_rfl

private lemma keplerTimeMap_tendsto_atTop (ε : ℝ) :
    Tendsto (keplerTimeMap ε) atTop atTop := by
  let C : ℝ := |Real.arccos ε| + |ε| * (1 + √(1 - ε ^ 2))
  have hlb : ∀ E : ℝ, E - C ≤ keplerTimeMap ε E := by
    intro E
    have h1 : -Real.arccos ε ≥ -|Real.arccos ε| := neg_le_neg (le_abs_self _)
    have h3 := (abs_le.mp (abs_mul_sin_sub_sqrt_le ε E)).2
    rw [keplerTimeMap_def]
    dsimp [C]
    linarith
  exact tendsto_atTop_mono hlb (tendsto_id.atTop_add tendsto_const_nhds)

private lemma keplerTimeMap_tendsto_atBot (ε : ℝ) :
    Tendsto (keplerTimeMap ε) atBot atBot := by
  let C : ℝ := |Real.arccos ε| + |ε| * (1 + √(1 - ε ^ 2))
  have hub : ∀ E : ℝ, keplerTimeMap ε E ≤ E + C := by
    intro E
    have h1 : -Real.arccos ε ≤ |Real.arccos ε| := neg_le_abs _
    have h3 := (abs_le.mp (abs_mul_sin_sub_sqrt_le ε E)).1
    rw [keplerTimeMap_def]
    dsimp [C]
    linarith
  exact tendsto_atBot_mono hub (tendsto_id.atBot_add tendsto_const_nhds)

/-- For `|ε| < 1`, `keplerTimeMap ε` is a bijection from `ℝ` onto `ℝ`. -/
theorem bijective_keplerTimeMap {ε : ℝ} (hε : |ε| < 1) :
    Function.Bijective (keplerTimeMap ε) := by
  have hcont : Continuous (keplerTimeMap ε) :=
    continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_keplerTimeMap ε E).continuousAt
  exact ⟨(strictMono_keplerTimeMap hε).injective,
    hcont.surjective (keplerTimeMap_tendsto_atTop ε) (keplerTimeMap_tendsto_atBot ε)⟩

/-- Periodicity shift `keplerTimeMap ε (E + 2 * π) = keplerTimeMap ε E + 2 * π`. -/
theorem keplerTimeMap_add_two_pi (ε E : ℝ) :
    keplerTimeMap ε (E + 2 * π) = keplerTimeMap ε E + 2 * π := by
  simp only [keplerTimeMap_def, Real.sin_add_two_pi]
  ring

private noncomputable def keplerTimeHomeomorph {ε : ℝ} (hε : |ε| < 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_keplerTimeMap hε).orderIsoOfSurjective (keplerTimeMap ε)
    (bijective_keplerTimeMap hε).surjective).toHomeomorph

private lemma keplerTimeHomeomorph_symm_eq_invFun {ε : ℝ} (hε : |ε| < 1) (y : ℝ) :
    (keplerTimeHomeomorph hε).symm y = Function.invFun (keplerTimeMap ε) y := by
  apply (bijective_keplerTimeMap hε).injective
  rw [Function.rightInverse_invFun (bijective_keplerTimeMap hε).surjective y]
  exact (keplerTimeHomeomorph hε).apply_symm_apply y

/-- Eccentric anomaly `E_ε(t)` obtained by inverting `keplerTimeMap ε` at `(1 - ε ^ 2) ^ (3 / 2)
* t` for `|ε| < 1`, and extended by `0` outside `|ε| < 1`. -/
noncomputable def kurthAnomaly (ε t : ℝ) : ℝ :=
  if |ε| < 1 then Function.invFun (keplerTimeMap ε) ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) else 0

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthAnomaly`. -/
theorem kurthAnomaly_def (ε t : ℝ) :
    kurthAnomaly ε t =
      if |ε| < 1 then Function.invFun (keplerTimeMap ε) ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) else 0 :=
  rfl

/-- Evaluation of `Papers.«arxiv-2107.01541».kurthAnomaly` for `|ε| < 1`. -/
theorem kurthAnomaly_eq_of_abs_lt_one {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    kurthAnomaly ε t = Function.invFun (keplerTimeMap ε) ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) :=
  ite_eq_left hε

/-- Kepler equation satisfied by `kurthAnomaly ε t` when `|ε| < 1`. -/
@[simp, grind =]
theorem keplerTimeMap_kurthAnomaly {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    keplerTimeMap ε (kurthAnomaly ε t) = (1 - ε ^ 2) ^ (3 / 2 : ℝ) * t := by
  rw [kurthAnomaly_eq_of_abs_lt_one hε]
  exact Function.rightInverse_invFun (bijective_keplerTimeMap hε).surjective _

/-- At `t = 0` and `|ε| < 1`, `kurthAnomaly ε 0 = Real.arccos ε`. -/
@[simp, grind =]
theorem kurthAnomaly_zero {ε : ℝ} (hε : |ε| < 1) : kurthAnomaly ε 0 = Real.arccos ε := by
  apply (bijective_keplerTimeMap hε).injective
  simp [keplerTimeMap_kurthAnomaly hε]

/-- Strict monotonicity of `kurthAnomaly ε` for `|ε| < 1`. -/
theorem strictMono_kurthAnomaly {ε : ℝ} (hε : |ε| < 1) : StrictMono (kurthAnomaly ε) := by
  intro t₁ t₂ ht
  by_contra hle
  push Not at hle
  have hmap := (strictMono_keplerTimeMap hε).monotone hle
  rw [keplerTimeMap_kurthAnomaly hε, keplerTimeMap_kurthAnomaly hε] at hmap
  have hlt : (1 - ε ^ 2) ^ (3 / 2 : ℝ) * t₁ < (1 - ε ^ 2) ^ (3 / 2 : ℝ) * t₂ :=
    mul_lt_mul_of_pos_left ht (one_sub_sq_rpow_pos hε)
  linarith

/-- Quasi-periodicity of the eccentric anomaly over one Kurth period when `|ε| < 1`. -/
theorem kurthAnomaly_add_kurthPeriod {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    kurthAnomaly ε (t + kurthPeriod ε) = kurthAnomaly ε t + 2 * π := by
  apply (bijective_keplerTimeMap hε).injective
  rw [keplerTimeMap_kurthAnomaly hε, keplerTimeMap_add_two_pi, keplerTimeMap_kurthAnomaly hε,
    kurthPeriod_def]
  have hpos : (1 - ε ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (one_sub_sq_rpow_pos hε).ne'
  field_simp

/-- Explicit derivative of `kurthAnomaly ε` for `|ε| < 1`. -/
theorem hasDerivAt_kurthAnomaly {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    HasDerivAt (kurthAnomaly ε)
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t))) t := by
  let g : ℝ → ℝ := Function.invFun (keplerTimeMap ε)
  have hg_cont : ContinuousAt g ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) := by
    have heq : g = (keplerTimeHomeomorph hε).symm :=
      funext fun y ↦ (keplerTimeHomeomorph_symm_eq_invFun hε y).symm
    rw [heq]
    exact (keplerTimeHomeomorph hε).continuous_invFun.continuousAt
  have hg_inv : ∀ᶠ y in 𝓝 ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t), keplerTimeMap ε (g y) = y :=
    Filter.Eventually.of_forall
      (Function.rightInverse_invFun (bijective_keplerTimeMap hε).surjective)
  have hg_deriv : HasDerivAt g (1 - ε * Real.cos (kurthAnomaly ε t))⁻¹
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) := by
    refine HasDerivAt.of_local_left_inverse hg_cont ?_
      (one_sub_mul_cos_pos hε _).ne' hg_inv
    simpa only [g, ← kurthAnomaly_eq_of_abs_lt_one hε t] using
      hasDerivAt_keplerTimeMap ε (kurthAnomaly ε t)
  have hlin : HasDerivAt (fun s ↦ (1 - ε ^ 2) ^ (3 / 2 : ℝ) * s)
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul ((1 - ε ^ 2) ^ (3 / 2 : ℝ))
  have hcomp : HasDerivAt (fun s ↦ g ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * s))
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t))) t := by
    refine (hg_deriv.comp t hlin).congr_deriv ?_
    ring
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    kurthAnomaly_eq_of_abs_lt_one hε s)

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `kurthAnomaly ε` for `|ε| < 1`. -/
theorem contDiff_kurthAnomaly {ε : ℝ} (hε : |ε| < 1) :
    ContDiff ℝ ⊤ (kurthAnomaly ε) := by
  have hcd_map : ContDiff ℝ ⊤ (keplerTimeMap ε) := by
    have heq : keplerTimeMap ε = fun x ↦ x - Real.arccos ε - ε * (Real.sin x - √(1 - ε ^ 2)) :=
      funext (keplerTimeMap_def ε)
    rw [heq]
    exact (contDiff_id.sub contDiff_const).sub
      (contDiff_const.mul (Real.contDiff_sin.sub contDiff_const))
  have hsymm : ContDiff ℝ ⊤ ((keplerTimeHomeomorph hε).symm : ℝ → ℝ) :=
    (keplerTimeHomeomorph hε).contDiff_symm_deriv (fun E ↦ (one_sub_mul_cos_pos hε E).ne')
      (hasDerivAt_keplerTimeMap ε) hcd_map
  have hcomp : ContDiff ℝ ⊤ (fun t ↦ (keplerTimeHomeomorph hε).symm
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t)) :=
    hsymm.comp (contDiff_const.mul contDiff_id)
  have heq : kurthAnomaly ε = fun t ↦ (keplerTimeHomeomorph hε).symm
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) * t) :=
    funext fun t ↦ by rw [kurthAnomaly_eq_of_abs_lt_one hε, keplerTimeHomeomorph_symm_eq_invFun hε]
  rwa [heq]

end KeplerParametrization

section KurthScale

/-- The periodic Kurth scale factor `φ_ε(t) = (1 - ε * cos (kurthAnomaly ε t)) / (1 - ε ^ 2)` for
`|ε| < 1`, extended smoothly by `1` when `1 ≤ |ε|`. -/
noncomputable def kurthScale (ε t : ℝ) : ℝ :=
  if |ε| < 1 then (1 - ε * Real.cos (kurthAnomaly ε t)) / (1 - ε ^ 2) else 1

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthScale`. -/
theorem kurthScale_def (ε t : ℝ) :
    kurthScale ε t =
      if |ε| < 1 then (1 - ε * Real.cos (kurthAnomaly ε t)) / (1 - ε ^ 2) else 1 :=
  rfl

/-- Evaluation of `Papers.«arxiv-2107.01541».kurthScale` inside `|ε| < 1`. -/
theorem kurthScale_eq_of_abs_lt_one {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    kurthScale ε t = (1 - ε * Real.cos (kurthAnomaly ε t)) / (1 - ε ^ 2) :=
  ite_eq_left hε

/-- Lower bound `(1 + |ε|)⁻¹ ≤ kurthScale ε t` for `|ε| < 1`. -/
theorem inv_one_add_abs_le_kurthScale {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    (1 + |ε|)⁻¹ ≤ kurthScale ε t := by
  rw [kurthScale_eq_of_abs_lt_one hε]
  have h1 : 0 < 1 - |ε| := sub_pos.mpr hε
  have h2 : 0 < 1 + |ε| := by positivity
  have hfac : 1 - ε ^ 2 = (1 - |ε|) * (1 + |ε|) := by
    rw [← sq_abs ε]
    ring
  rw [hfac, div_eq_mul_inv, le_mul_inv_iff₀ (mul_pos h1 h2)]
  have hnum := one_sub_abs_le_one_sub_mul_cos ε (kurthAnomaly ε t)
  calc
    (1 + |ε|)⁻¹ * ((1 - |ε|) * (1 + |ε|)) = 1 - |ε| := by
      rw [mul_comm (1 - |ε|) (1 + |ε|), ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
    _ ≤ 1 - ε * Real.cos (kurthAnomaly ε t) := hnum

/-- Upper bound `kurthScale ε t ≤ (1 - |ε|)⁻¹` for `|ε| < 1`. -/
theorem kurthScale_le_inv_one_sub_abs {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    kurthScale ε t ≤ (1 - |ε|)⁻¹ := by
  rw [kurthScale_eq_of_abs_lt_one hε]
  have h1 : 0 < 1 - |ε| := sub_pos.mpr hε
  have h2 : 0 < 1 + |ε| := by positivity
  have hfac : 1 - ε ^ 2 = (1 - |ε|) * (1 + |ε|) := by
    rw [← sq_abs ε]
    ring
  rw [hfac, div_le_iff₀ (mul_pos h1 h2)]
  have hle : -(ε * Real.cos (kurthAnomaly ε t)) ≤ |ε| := by
    calc
      -(ε * Real.cos (kurthAnomaly ε t)) ≤ |ε * Real.cos (kurthAnomaly ε t)| := neg_le_abs _
      _ = |ε| * |Real.cos (kurthAnomaly ε t)| := abs_mul _ _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |ε| := mul_one _
  calc
    1 - ε * Real.cos (kurthAnomaly ε t) ≤ 1 + |ε| := by linarith
    _ = (1 - |ε|)⁻¹ * ((1 - |ε|) * (1 + |ε|)) := by
      rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]

/-- Strict positivity of `kurthScale ε t` for all `ε, t : ℝ`. -/
theorem kurthScale_pos (ε t : ℝ) : 0 < kurthScale ε t := by
  by_cases hε : |ε| < 1
  · exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) (inv_one_add_abs_le_kurthScale hε t)
  · rw [kurthScale_def, ite_eq_right hε]
    exact zero_lt_one

/-- Initial value `kurthScale ε 0 = 1`. -/
@[simp, grind =]
theorem kurthScale_zero (ε : ℝ) : kurthScale ε 0 = 1 := by
  by_cases hε : |ε| < 1
  · rw [kurthScale_eq_of_abs_lt_one hε, kurthAnomaly_zero hε]
    have hbd : -1 ≤ ε ∧ ε ≤ 1 := by
      rw [abs_lt] at hε
      exact ⟨hε.1.le, hε.2.le⟩
    rw [Real.cos_arccos hbd.1 hbd.2]
    have hpos : 1 - ε ^ 2 ≠ 0 := (one_sub_sq_pos hε).ne'
    field_simp
  · rw [kurthScale_def, ite_eq_right hε]

/-- At `ε = 0`, `kurthScale 0 t` is identically `1`. -/
@[simp, grind =]
theorem kurthScale_zero_eq_one (t : ℝ) : kurthScale 0 t = 1 := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  simp [kurthScale_eq_of_abs_lt_one h0]

/-- Explicit derivative of `kurthScale ε` for `|ε| < 1`. -/
theorem hasDerivAt_kurthScale {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    HasDerivAt (kurthScale ε)
      (ε * Real.sin (kurthAnomaly ε t) / (√(1 - ε ^ 2) * kurthScale ε t)) t := by
  have h1e : 0 < 1 - ε ^ 2 := one_sub_sq_pos hε
  have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr h1e
  have hφ_pos : 0 < kurthScale ε t := kurthScale_pos ε t
  have hE : HasDerivAt (kurthAnomaly ε)
      ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t))) t :=
    hasDerivAt_kurthAnomaly hε t
  have hcos : HasDerivAt (fun s ↦ Real.cos (kurthAnomaly ε s))
      (-Real.sin (kurthAnomaly ε t) *
        ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t)))) t :=
    (Real.hasDerivAt_cos (kurthAnomaly ε t)).comp t hE
  have hnum : HasDerivAt (fun s ↦ (1 - ε * Real.cos (kurthAnomaly ε s)) / (1 - ε ^ 2))
      ((-(ε * (-Real.sin (kurthAnomaly ε t) *
        ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t)))))) /
          (1 - ε ^ 2)) t :=
    ((hcos.const_mul ε).const_sub 1).div_const (1 - ε ^ 2)
  have hderiv : HasDerivAt (kurthScale ε)
      ((-(ε * (-Real.sin (kurthAnomaly ε t) *
        ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t)))))) /
          (1 - ε ^ 2)) t :=
    hnum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      kurthScale_eq_of_abs_lt_one hε s)
  refine hderiv.congr_deriv ?_
  have hφ_eq : 1 - ε * Real.cos (kurthAnomaly ε t) = (1 - ε ^ 2) * kurthScale ε t := by
    rw [kurthScale_eq_of_abs_lt_one hε]
    field_simp [h1e.ne']
  rw [rpow_three_div_two_eq_mul_sqrt h1e.le, hφ_eq]
  have hsq2 : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1e.le
  field_simp [h1e.ne', hsq_pos.ne', hφ_pos.ne']
  rw [hsq2]

/-- Initial velocity `deriv (kurthScale ε) 0 = ε` for `|ε| < 1`. -/
theorem deriv_kurthScale_zero {ε : ℝ} (hε : |ε| < 1) : deriv (kurthScale ε) 0 = ε := by
  rw [(hasDerivAt_kurthScale hε 0).deriv, kurthAnomaly_zero hε, kurthScale_zero, Real.sin_arccos]
  have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hε)
  field_simp [hsq_pos.ne']

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `kurthScale ε`. -/
theorem contDiff_kurthScale (ε : ℝ) : ContDiff ℝ ⊤ (kurthScale ε) := by
  by_cases hε : |ε| < 1
  · have hcd : ContDiff ℝ ⊤ (fun t ↦ (1 - ε * Real.cos (kurthAnomaly ε t)) / (1 - ε ^ 2)) :=
      (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_kurthAnomaly hε)))).div_const _
    have heq : kurthScale ε = fun t ↦ (1 - ε * Real.cos (kurthAnomaly ε t)) / (1 - ε ^ 2) :=
      funext (kurthScale_eq_of_abs_lt_one hε)
    rwa [heq]
  · have heq : kurthScale ε = fun _ : ℝ ↦ (1 : ℝ) :=
      funext fun t ↦ by rw [kurthScale_def, ite_eq_right hε]
    rw [heq]
    exact contDiff_const

/-- `kurthScale ε` solves `IsKurthScaleODE 1` for every `ε : ℝ`. -/
theorem isKurthScaleODE_kurthScale (ε : ℝ) : IsKurthScaleODE 1 (kurthScale ε) := by
  by_cases hε : |ε| < 1
  · have h1e : 0 < 1 - ε ^ 2 := one_sub_sq_pos hε
    have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr h1e
    have hd1 : ∀ s : ℝ, HasDerivAt (kurthScale ε)
        (ε * Real.sin (kurthAnomaly ε s) / (√(1 - ε ^ 2) * kurthScale ε s)) s :=
      hasDerivAt_kurthScale hε
    have hderiv_eq : deriv (kurthScale ε) =
        fun s ↦ ε * Real.sin (kurthAnomaly ε s) / (√(1 - ε ^ 2) * kurthScale ε s) :=
      funext fun s ↦ (hd1 s).deriv
    intro t
    have hφ_pos : 0 < kurthScale ε t := kurthScale_pos ε t
    refine ⟨hφ_pos.ne', ?_, ?_⟩
    · rw [hderiv_eq]
      exact hd1 t
    · rw [hderiv_eq]
      have hE : HasDerivAt (kurthAnomaly ε)
          ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t))) t :=
        hasDerivAt_kurthAnomaly hε t
      have hsin : HasDerivAt (fun s ↦ ε * Real.sin (kurthAnomaly ε s))
          (ε * (Real.cos (kurthAnomaly ε t) *
            ((1 - ε ^ 2) ^ (3 / 2 : ℝ) / (1 - ε * Real.cos (kurthAnomaly ε t))))) t :=
        ((Real.hasDerivAt_sin (kurthAnomaly ε t)).comp t hE).const_mul ε
      have hden : HasDerivAt (fun s ↦ √(1 - ε ^ 2) * kurthScale ε s)
          (√(1 - ε ^ 2) *
            (ε * Real.sin (kurthAnomaly ε t) / (√(1 - ε ^ 2) * kurthScale ε t))) t :=
        (hd1 t).const_mul _
      have hq := hsin.div hden (mul_pos hsq_pos hφ_pos).ne'
      refine hq.congr_deriv ?_
      set c := Real.cos (kurthAnomaly ε t)
      set s := Real.sin (kurthAnomaly ε t)
      set φ := kurthScale ε t
      have hφ_rel : ε * c = 1 - (1 - ε ^ 2) * φ := by
        have hdef : φ = (1 - ε * c) / (1 - ε ^ 2) := kurthScale_eq_of_abs_lt_one hε t
        field_simp [h1e.ne'] at hdef
        linarith
      have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have hsq2 : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1e.le
      have h1mc : 1 - ε * c = (1 - ε ^ 2) * φ := by linarith
      rw [rpow_three_div_two_eq_mul_sqrt h1e.le, h1mc]
      field_simp [h1e.ne', hsq_pos.ne', hφ_pos.ne']
      rw [hsq2]
      calc
        ε * (c * (1 - ε ^ 2) * φ - ε * s ^ 2)
            = (1 - (1 - ε ^ 2) * φ) * (1 - ε ^ 2) * φ - ε ^ 2 * (1 - c ^ 2) := by
          have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
          calc
            ε * (c * (1 - ε ^ 2) * φ - ε * s ^ 2)
                = (ε * c) * (1 - ε ^ 2) * φ - ε ^ 2 * s ^ 2 := by ring
            _ = (1 - (1 - ε ^ 2) * φ) * (1 - ε ^ 2) * φ - ε ^ 2 * (1 - c ^ 2) := by
              rw [hφ_rel, hs2]
        _ = (1 - (1 - ε ^ 2) * φ) * (1 - ε ^ 2) * φ - (ε ^ 2 - (ε * c) ^ 2) := by ring
        _ = (1 - (1 - ε ^ 2) * φ) * (1 - ε ^ 2) * φ -
              (ε ^ 2 - (1 - (1 - ε ^ 2) * φ) ^ 2) := by rw [hφ_rel]
        _ = (1 - ε ^ 2) * (-φ + 1) := by ring
  · have hconst : kurthScale ε = fun _ ↦ 1 :=
      funext fun t ↦ by rw [kurthScale_def, ite_eq_right hε]
    rw [hconst]
    intro t
    refine ⟨one_ne_zero, ?_, ?_⟩
    · simpa using hasDerivAt_const t (1 : ℝ)
    · have hdz : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hdz]
      simpa using hasDerivAt_const t (0 : ℝ)

/-- Exact energy identity `(deriv (kurthScale ε) t) ^ 2 / 2 - (kurthScale ε t)⁻¹ +
(kurthScale ε t)⁻¹ ^ 2 / 2 = (ε ^ 2 - 1) / 2` for `|ε| < 1`. -/
theorem kurthScale_energy {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    (deriv (kurthScale ε) t) ^ 2 / 2 - (kurthScale ε t)⁻¹ + (kurthScale ε t)⁻¹ ^ 2 / 2 =
      (ε ^ 2 - 1) / 2 := by
  have hc := (isKurthScaleODE_kurthScale ε).energy_const t 0
  rw [kurthScale_zero, deriv_kurthScale_zero hε] at hc
  linarith

/-- Periodicity `Function.Periodic (kurthScale ε) (kurthPeriod ε)` for all `ε : ℝ`. -/
theorem periodic_kurthScale (ε : ℝ) : Function.Periodic (kurthScale ε) (kurthPeriod ε) := by
  intro t
  by_cases hε : |ε| < 1
  · rw [kurthScale_eq_of_abs_lt_one hε, kurthScale_eq_of_abs_lt_one hε,
      kurthAnomaly_add_kurthPeriod hε, Real.cos_add_two_pi]
  · simp [kurthScale_def, hε]

/-- **Minimality of `kurthPeriod ε`.** For `0 < |ε|` and `|ε| < 1`, every positive period `T > 0`
of `kurthScale ε` satisfies `kurthPeriod ε ≤ T`. -/
theorem kurthPeriod_le_of_periodic {ε T : ℝ} (hε0 : 0 < |ε|) (hε1 : |ε| < 1)
    (hT_pos : 0 < T) (hT : Function.Periodic (kurthScale ε) T) :
    kurthPeriod ε ≤ T := by
  by_contra hlt
  push Not at hlt
  have hε_ne : ε ≠ 0 := abs_pos.mp hε0
  have h1e : 0 < 1 - ε ^ 2 := one_sub_sq_pos hε1
  have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr h1e
  have hscale_T : kurthScale ε T = kurthScale ε 0 := by simpa using hT 0
  have hcos : Real.cos (kurthAnomaly ε T) = Real.cos (kurthAnomaly ε 0) := by
    rw [kurthScale_eq_of_abs_lt_one hε1, kurthScale_eq_of_abs_lt_one hε1] at hscale_T
    have hnum := (div_left_inj₀ h1e.ne').mp hscale_T
    linarith [mul_left_cancel₀ hε_ne (by linarith : ε * Real.cos (kurthAnomaly ε T) =
      ε * Real.cos (kurthAnomaly ε 0))]
  have hderiv_T : deriv (kurthScale ε) T = deriv (kurthScale ε) 0 := by
    have hfun : (fun s ↦ kurthScale ε (s + T)) = kurthScale ε := funext hT
    have hcomp : deriv (fun s ↦ kurthScale ε (s + T)) 0 = deriv (kurthScale ε) T := by
      simpa using deriv_comp_add_const (kurthScale ε) T 0
    rw [← hcomp, hfun]
  have hsin : Real.sin (kurthAnomaly ε T) = Real.sin (kurthAnomaly ε 0) := by
    rw [(hasDerivAt_kurthScale hε1 T).deriv, (hasDerivAt_kurthScale hε1 0).deriv,
      hscale_T] at hderiv_T
    have hden_ne : √(1 - ε ^ 2) * kurthScale ε 0 ≠ 0 :=
      (mul_pos hsq_pos (kurthScale_pos ε 0)).ne'
    have hnum := (div_left_inj₀ hden_ne).mp hderiv_T
    exact mul_left_cancel₀ hε_ne hnum
  have hcos_sub : Real.cos (kurthAnomaly ε T - kurthAnomaly ε 0) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq (kurthAnomaly ε 0)
  have hE_gt : kurthAnomaly ε 0 < kurthAnomaly ε T :=
    strictMono_kurthAnomaly hε1 hT_pos
  have hE_lt : kurthAnomaly ε T < kurthAnomaly ε 0 + 2 * π := by
    have hper : kurthAnomaly ε (0 + kurthPeriod ε) = kurthAnomaly ε 0 + 2 * π :=
      kurthAnomaly_add_kurthPeriod hε1 0
    rw [zero_add] at hper
    rw [← hper]
    exact strictMono_kurthAnomaly hε1 hlt
  have hdiff_pos : 0 < kurthAnomaly ε T - kurthAnomaly ε 0 := sub_pos.mpr hE_gt
  have hdiff_lt : kurthAnomaly ε T - kurthAnomaly ε 0 < 2 * π := by linarith
  have h0 : kurthAnomaly ε T - kurthAnomaly ε 0 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hdiff_lt).mp hcos_sub
  linarith

/-- Uniform perturbation bound `|kurthScale ε t - 1| ≤ |ε| / (1 - |ε|)` for `|ε| < 1`. -/
theorem abs_kurthScale_sub_one_le {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    |kurthScale ε t - 1| ≤ |ε| / (1 - |ε|) := by
  have h1 : 0 < 1 - |ε| := sub_pos.mpr hε
  have h2 : 0 < 1 + |ε| := by positivity
  have hlo := inv_one_add_abs_le_kurthScale hε t
  have hhi := kurthScale_le_inv_one_sub_abs hε t
  have hsub_hi : kurthScale ε t - 1 ≤ |ε| / (1 - |ε|) := by
    have heq : (1 - |ε|)⁻¹ - 1 = |ε| / (1 - |ε|) := by
      field_simp [h1.ne']
      ring
    linarith
  have hsub_lo : -(|ε| / (1 - |ε|)) ≤ kurthScale ε t - 1 := by
    have heq : (1 + |ε|)⁻¹ - 1 = -(|ε| / (1 + |ε|)) := by
      field_simp [h2.ne']
      ring
    have hle : |ε| / (1 + |ε|) ≤ |ε| / (1 - |ε|) :=
      div_le_div_of_nonneg_left (abs_nonneg ε) h1 (by linarith [abs_nonneg ε])
    linarith
  exact abs_le.mpr ⟨hsub_lo, hsub_hi⟩

/-- Uniform convergence `kurthScale ε t → 1` as `ε → 0`. -/
theorem tendsto_kurthScale_one (t : ℝ) :
    Filter.Tendsto (fun ε ↦ kurthScale ε t) (𝓝 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun ε : ℝ ↦ 2 * |ε|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ 2 * |ε| := by fun_prop
    simpa using hc.tendsto 0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hε1 : |ε| < 1 := hε.trans (by norm_num)
  have hbd := abs_kurthScale_sub_one_le hε1 t
  have hhalf : (1 / 2 : ℝ) < 1 - |ε| := by linarith
  have hdiv : |ε| / (1 - |ε|) ≤ 2 * |ε| := by
    rw [div_le_iff₀ (sub_pos.mpr hε1)]
    nlinarith [abs_nonneg ε]
  simpa only [Real.norm_eq_abs] using hbd.trans hdiv

/-- Derivative bound `|deriv (kurthScale ε) t| ≤ |ε| * (1 + |ε|) / √(1 - ε ^ 2)` for `|ε| < 1`. -/
theorem abs_deriv_kurthScale_le {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    |deriv (kurthScale ε) t| ≤ |ε| * (1 + |ε|) / √(1 - ε ^ 2) := by
  have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hε)
  have hφ_pos : 0 < kurthScale ε t := kurthScale_pos ε t
  have hlo := inv_one_add_abs_le_kurthScale hε t
  rw [(hasDerivAt_kurthScale hε t).deriv, abs_div, abs_mul,
    abs_of_pos (mul_pos hsq_pos hφ_pos)]
  have hsin : |ε| * |Real.sin (kurthAnomaly ε t)| ≤ |ε| := by
    calc
      |ε| * |Real.sin (kurthAnomaly ε t)| ≤ |ε| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |ε| := mul_one _
  have hden : √(1 - ε ^ 2) * (1 + |ε|)⁻¹ ≤ √(1 - ε ^ 2) * kurthScale ε t :=
    mul_le_mul_of_nonneg_left hlo hsq_pos.le
  calc
    |ε| * |Real.sin (kurthAnomaly ε t)| / (√(1 - ε ^ 2) * kurthScale ε t)
        ≤ |ε| / (√(1 - ε ^ 2) * (1 + |ε|)⁻¹) :=
      div_le_div₀ (abs_nonneg _) hsin (mul_pos hsq_pos (inv_pos.mpr (by positivity))) hden
    _ = |ε| * (1 + |ε|) / √(1 - ε ^ 2) := by
      have h1e_pos : (0 : ℝ) < 1 + |ε| := by positivity
      field_simp [hsq_pos.ne', h1e_pos.ne']

/-- Concrete non-vacuity witness at `ε = 1 / 2` verifying `IsKurthScaleODE 1`, initial data,
and nontrivial periodicity. -/
theorem kurthScale_half_witness :
    IsKurthScaleODE 1 (kurthScale (1 / 2)) ∧
      kurthScale (1 / 2) 0 = 1 ∧
      deriv (kurthScale (1 / 2)) 0 = 1 / 2 ∧
      Function.Periodic (kurthScale (1 / 2)) (kurthPeriod (1 / 2)) ∧
      0 < kurthPeriod (1 / 2) := by
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  exact ⟨isKurthScaleODE_kurthScale (1 / 2), kurthScale_zero (1 / 2),
    deriv_kurthScale_zero hhalf, periodic_kurthScale (1 / 2), kurthPeriod_pos hhalf⟩

end KurthScale

end Papers.arxiv_2107_01541
