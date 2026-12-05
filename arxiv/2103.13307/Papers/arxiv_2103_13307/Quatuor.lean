module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_13307.AssociatedSeries

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Haddad's Quatuors of Function Sequences

This module formalizes the foundational theory of *quatuors* (`Les quatuors`) from Labib Haddad,
*"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`, lines 305–440):

1. **Quatuors and differential relations**: predicates `Real.IsQuatuorOn` and `Real.IsQuatuor`
   linking four $\mathbb{Z}$-indexed sequences $(F, G, H, K)$ of real functions on right
   neighborhoods $[0, \varepsilon)$ and $[0, \eta)$ via $K_k(x) = x^y H_k(x)$,
   $G_k(t) = H_k(t e^{-t})$, $F_k(t) = K_k(t e^{-t})$, and the differential equations `(1k)`,
   `(3k)`, `(5k)`, `(7k)`, together with the equivalence `(1k) ↔ (3k)` and interior $C^\infty$
   regularity on $(0, \varepsilon)$ and $(0, \eta)$.
2. **Integral relations for $y \ge 0$**: convergence and validity of the improper integral
   identities `(2k)`, `(4k)`, `(6k)`, and `(8k)` across $0 \le y$ (covering both $y > 0$ and the
   $y = 0$ boundary regime where $H_k(0) = 0$).
3. **Permanence**: closure of quatuors under linear operations and index shifts, bundled as the
   $\mathbb{R}$-submodule `Real.quatuorSubmodule` and the shift $\mathbb{R}$-linear equivalence
   `Real.quatuorShiftLinearEquiv`.
4. **Uniqueness from a single generator $K_{k_0}$**: unconditional uniqueness for $0 \le y$ from
   `(1k)` and `(2k)`, and uniqueness for all $y \in \mathbb{R}$ when each $H_k$ is $C^\infty$ on
   $[0, \varepsilon)$.

Serial quatuors, associated-series coefficient reciprocity, smooth flat non-serial witnesses, and
boundary counterexamples at $x = 0$ (both for $y \ge 0$ smoothness failure and for $y < 0$) are
formalized in `Papers.arxiv_2103_13307.SerialQuatuor` and `KolbergQuatuor`.

## Main declarations

* `Real.IsQuatuorOn`, `Real.IsQuatuor`: quatuors on explicit right neighborhoods $[0, \varepsilon)$
  and $[0, \eta)$ and at germ level.
* `Real.mul_deriv_K_eq_iff_mul_deriv_H_add_eq`: equivalence between `(1k)` and `(3k)` on
  $(0, \varepsilon)$.
* `Real.IsQuatuorOn.F_eq_rpow_mul_exp_mul_G`, `Real.IsQuatuorOn.mul_deriv_K`,
  `Real.IsQuatuorOn.mul_deriv_H_add`, `Real.IsQuatuorOn.div_mul_deriv_G_add`,
  `Real.IsQuatuorOn.deriv_F`: algebraic and differential relations `(1k)`, `(3k)`, `(5k)`, `(7k)`.
* `Real.IsQuatuorOn.contDiffOn_H_Ioo`, `Real.IsQuatuorOn.contDiffOn_K_Ioo`,
  `Real.IsQuatuorOn.contDiffOn_G_Ioo`, `Real.IsQuatuorOn.contDiffOn_F_Ioo`: interior $C^\infty$
  regularity on $(0, \varepsilon)$ and $(0, \eta)$.
* `Real.IsQuatuorOn.K_succ_eq_integral`, `Real.IsQuatuorOn.rpow_mul_H_succ_eq_integral`,
  `Real.IsQuatuorOn.rpow_mul_exp_mul_G_succ_eq_integral`, `Real.IsQuatuorOn.F_succ_eq_integral`:
  integral relations `(2k)`, `(4k)`, `(6k)`, `(8k)` for $0 \le y$.
* `Real.quatuorSubmodule`, `Real.quatuorShift`, `Real.quatuorShiftLinearEquiv`: permanence under
  linear combinations and $\mathbb{Z}$-shifts.
* `Real.IsQuatuorOn.eqOn_of_eqOn_gen_nonneg`, `Real.IsQuatuorOn.eqOn_of_eqOn_gen_of_contDiffOn`:
  uniqueness from a single generator $K_{k_0}$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Les quatuors — Définition` and relations `(1k)`–`(8k)` (lines 305–387):
    `Real.IsQuatuorOn`, `Real.IsQuatuor`, `Real.mul_deriv_K_eq_iff_mul_deriv_H_add_eq`,
    `Real.IsQuatuorOn.F_eq_rpow_mul_exp_mul_G`, `Real.IsQuatuorOn.mul_deriv_K`,
    `Real.IsQuatuorOn.K_succ_eq_integral`, `Real.IsQuatuorOn.mul_deriv_H_add`,
    `Real.IsQuatuorOn.rpow_mul_H_succ_eq_integral`, `Real.IsQuatuorOn.div_mul_deriv_G_add`,
    `Real.IsQuatuorOn.rpow_mul_exp_mul_G_succ_eq_integral`, `Real.IsQuatuorOn.deriv_F`,
    `Real.IsQuatuorOn.F_succ_eq_integral`.
  - `Pour ce qui est des dérivations !` (line 389):
    `Real.IsQuatuorOn.contDiffOn_H_Ioo`, `Real.IsQuatuorOn.contDiffOn_K_Ioo`,
    `Real.IsQuatuorOn.contDiffOn_G_Ioo`, `Real.IsQuatuorOn.contDiffOn_F_Ioo`.
  - `Unicité et conditions initiales` (lines 391–400):
    `Real.IsQuatuorOn.eqOn_of_eqOn_gen_nonneg`,
    `Real.IsQuatuorOn.eqOn_of_eqOn_gen_of_contDiffOn`.
  - `Permanence` and `Explicitons, s'il en est besoin` (lines 420–440):
    `Real.IsQuatuor_zero`, `Real.IsQuatuor.add`, `Real.IsQuatuor.neg`, `Real.IsQuatuor.sub`,
    `Real.IsQuatuor.smul`, `Real.IsQuatuor.sum`, `Real.quatuorSubmodule`,
    `Real.quatuorShift`, `Real.IsQuatuorOn.shift`, `Real.IsQuatuor.shift`,
    `Real.quatuorShiftLinearEquiv`.

## Formalization notes

* **Improper integral formulas `(2k)`, `(4k)`, `(6k)`, `(8k)` at $x = 0$ when $y < 0$**
  (`main.tex`, lines 345, 353, 362, 372, 392): the integral
  primitives from $0$ require nonnegativity $0 \le y$ (or vanishing of $H_k$ near $0$ to order
  $> -y$). For $0 \le y$, all four integral identities hold unconditionally
  (`Real.IsQuatuorOn.K_succ_eq_integral`, `Real.IsQuatuorOn.rpow_mul_H_succ_eq_integral`,
  `Real.IsQuatuorOn.rpow_mul_exp_mul_G_succ_eq_integral`, `Real.IsQuatuorOn.F_succ_eq_integral`);
  non-integrability at $y < 0$ is proved in `Papers.arxiv_2103_13307.SerialQuatuor`.
* **Higher differentiability at the boundary $x = 0$ for general $y \in \mathbb{R}$ and uniqueness
  from $K_0$ when $y < 0$** (`main.tex`, lines 389 and 391–395):
  on the open intervals $(0, \varepsilon)$ and $(0, \eta)$, first-order differentiability of every
  $H_k$ together with `(3k)` implies $C^\infty$ smoothness (`Real.IsQuatuorOn.contDiffOn_H_Ioo`).
  At the boundary $x = 0$, $C^\infty$ smoothness can fail across all $y \in \mathbb{R}$ (even for
  $y = 0$, via $(3/2)^{-k} x^{3/2}$, or non-integer $y > 0$ for $K_k = x^y H_k$; proved in
  `SerialQuatuor` and `KolbergQuatuor`). Uniqueness from a single generator $K_{k_0}$ holds
  unconditionally for $0 \le y$ (`Real.IsQuatuorOn.eqOn_of_eqOn_gen_nonneg`) and for all
  $y \in \mathbb{R}$ when each $H_k$ is $C^\infty$ on $[0, \varepsilon)$
  (`Real.IsQuatuorOn.eqOn_of_eqOn_gen_of_contDiffOn`), failing for $y < 0$ without $C^\infty$
  regularity at $0$ (`Real.isQuatuorOn_logQuatuor` in `SerialQuatuor`).
-/

public section

namespace Papers.arxiv_2103_13307

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Real

/-! ### 1. Quatuors and equivalence `(1k) ↔ (3k)` -/

section Defs

/-- A *quatuor* of parameter $y \in \mathbb{R}$ on the right neighborhoods $[0, \varepsilon)$ and
$[0, \eta)$ consists of four $\mathbb{Z}$-indexed function sequences $(F, G, H, K)$ such that
$0 < \varepsilon$, $0 < \eta < 1$, $t e^{-t} < \varepsilon$ on $[0, \eta)$, each $H_k$ is
differentiable on $[0, \varepsilon)$, $K_k(x) = x^y H_k(x)$ on $(0, \varepsilon)$ (and on
$[0, \varepsilon)$ when $y = 0$), $G_k(t) = H_k(t e^{-t})$ on $[0, \eta)$,
$F_k(t) = K_k(t e^{-t})$ on $(0, \eta)$ (and on $[0, \eta)$ when $y = 0$), `(1k)` holds on
$(0, \varepsilon)$, and `(3k)` holds on $[0, \varepsilon)$. -/
def IsQuatuorOn (y ε η : ℝ) (F G H K : ℤ → ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < η ∧ η < 1 ∧
    (∀ t ∈ Set.Ico 0 η, t * Real.exp (-t) < ε) ∧
    (∀ k : ℤ, DifferentiableOn ℝ (H k) (Set.Ico 0 ε)) ∧
    (∀ k : ℤ, ∀ x ∈ Set.Ioo 0 ε, K k x = x ^ y * H k x) ∧
    (y = 0 → ∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε, K k x = H k x) ∧
    (∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, G k t = H k (t * Real.exp (-t))) ∧
    (∀ k : ℤ, ∀ t ∈ Set.Ioo 0 η, F k t = K k (t * Real.exp (-t))) ∧
    (y = 0 → ∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, F k t = K k (t * Real.exp (-t))) ∧
    (∀ k : ℤ, ∀ x ∈ Set.Ioo 0 ε, x * deriv (K (k + 1)) x = K k x) ∧
    (∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε,
      x * derivWithin (H (k + 1)) (Set.Ico 0 ε) x + y * H (k + 1) x = H k x)

/-- Explicit unfolding of `Real.IsQuatuorOn`. -/
theorem IsQuatuorOn_def (y ε η : ℝ) (F G H K : ℤ → ℝ → ℝ) :
    IsQuatuorOn y ε η F G H K ↔
      0 < ε ∧ 0 < η ∧ η < 1 ∧
        (∀ t ∈ Set.Ico 0 η, t * Real.exp (-t) < ε) ∧
        (∀ k : ℤ, DifferentiableOn ℝ (H k) (Set.Ico 0 ε)) ∧
        (∀ k : ℤ, ∀ x ∈ Set.Ioo 0 ε, K k x = x ^ y * H k x) ∧
        (y = 0 → ∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε, K k x = H k x) ∧
        (∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, G k t = H k (t * Real.exp (-t))) ∧
        (∀ k : ℤ, ∀ t ∈ Set.Ioo 0 η, F k t = K k (t * Real.exp (-t))) ∧
        (y = 0 → ∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, F k t = K k (t * Real.exp (-t))) ∧
        (∀ k : ℤ, ∀ x ∈ Set.Ioo 0 ε, x * deriv (K (k + 1)) x = K k x) ∧
        (∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε,
          x * derivWithin (H (k + 1)) (Set.Ico 0 ε) x + y * H (k + 1) x = H k x) :=
  Iff.rfl

namespace IsQuatuorOn

variable {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}

/-- Positivity of $\varepsilon$ in `Real.IsQuatuorOn`. -/
theorem eps_pos (h : IsQuatuorOn y ε η F G H K) : 0 < ε := h.1

/-- Positivity of $\eta$ in `Real.IsQuatuorOn`. -/
theorem eta_pos (h : IsQuatuorOn y ε η F G H K) : 0 < η := h.2.1

/-- Upper bound $\eta < 1$ in `Real.IsQuatuorOn`. -/
theorem eta_lt_one (h : IsQuatuorOn y ε η F G H K) : η < 1 := h.2.2.1

/-- Image bound $t e^{-t} < \varepsilon$ for $t \in [0, \eta)$ in `Real.IsQuatuorOn`. -/
theorem mul_exp_neg_lt (h : IsQuatuorOn y ε η F G H K) {t : ℝ} (ht : t ∈ Set.Ico 0 η) :
    t * Real.exp (-t) < ε :=
  h.2.2.2.1 t ht

/-- Right-neighborhood differentiability of $H_k$ on $[0, \varepsilon)$. -/
theorem differentiableOn_H (h : IsQuatuorOn y ε η F G H K) (k : ℤ) :
    DifferentiableOn ℝ (H k) (Set.Ico 0 ε) :=
  h.2.2.2.2.1 k

/-- Relation $K_k(x) = x^y H_k(x)$ on $(0, \varepsilon)$. -/
theorem K_eq_rpow_mul_H (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo 0 ε) :
    K k x = x ^ y * H k x :=
  h.2.2.2.2.2.1 k x hx

/-- Relation $K_k(x) = H_k(x)$ on $[0, \varepsilon)$ when $y = 0$. -/
theorem K_eq_H_of_zero (h : IsQuatuorOn y ε η F G H K) (hy : y = 0) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 ε) : K k x = H k x :=
  h.2.2.2.2.2.2.1 hy k x hx

/-- Associated-function relation $G_k(t) = H_k(t e^{-t})$ on $[0, \eta)$. -/
theorem G_eq_H_comp (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ico 0 η) :
    G k t = H k (t * Real.exp (-t)) :=
  h.2.2.2.2.2.2.2.1 k t ht

/-- Associated-function relation $F_k(t) = K_k(t e^{-t})$ on $(0, \eta)$. -/
theorem F_eq_K_comp (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo 0 η) :
    F k t = K k (t * Real.exp (-t)) :=
  h.2.2.2.2.2.2.2.2.1 k t ht

/-- Associated-function relation $F_k(t) = K_k(t e^{-t})$ on $[0, \eta)$ when $y = 0$. -/
theorem F_eq_K_comp_of_zero (h : IsQuatuorOn y ε η F G H K) (hy : y = 0) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 η) : F k t = K k (t * Real.exp (-t)) :=
  h.2.2.2.2.2.2.2.2.2.1 hy k t ht

/-- Differential relation `(1k)`: $x K_{k+1}'(x) = K_k(x)$ for $x \in (0, \varepsilon)$. -/
theorem mul_deriv_K (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo 0 ε) :
    x * deriv (K (k + 1)) x = K k x :=
  h.2.2.2.2.2.2.2.2.2.2.1 k x hx

/-- Right-neighborhood differential relation `(3k)` on $[0, \varepsilon)$. -/
theorem mul_derivWithin_H_add (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 ε) :
    x * derivWithin (H (k + 1)) (Set.Ico 0 ε) x + y * H (k + 1) x = H k x :=
  h.2.2.2.2.2.2.2.2.2.2.2 k x hx

end IsQuatuorOn

/-- **Equivalence `(1k) ↔ (3k)` on $(0, \varepsilon)$**: when $K_k(x) = x^y H_k(x)$,
$K_{k+1}(z) = z^y H_{k+1}(z)$ on $(0, \varepsilon)$, and $H_{k+1}$ is differentiable at
$x \in (0, \varepsilon)$, we have
$x K_{k+1}'(x) = K_k(x) \iff x H_{k+1}'(x) + y H_{k+1}(x) = H_k(x)$. -/
theorem mul_deriv_K_eq_iff_mul_deriv_H_add_eq {y ε : ℝ} {H K : ℤ → ℝ → ℝ} {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) (hH : DifferentiableAt ℝ (H (k + 1)) x)
    (hK_succ : ∀ z ∈ Set.Ioo 0 ε, K (k + 1) z = z ^ y * H (k + 1) z)
    (hK : K k x = x ^ y * H k x) :
    x * deriv (K (k + 1)) x = K k x ↔ x * deriv (H (k + 1)) x + y * H (k + 1) x = H k x := by
  have hev : K (k + 1) =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ y * H (k + 1) z :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hK_succ z hz)
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ y * H (k + 1) z)
      (y * x ^ (y - 1) * H (k + 1) x + x ^ y * deriv (H (k + 1)) x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).mul hH.hasDerivAt
  rw [hev.deriv_eq, hd.deriv, hK]
  have hxpow : x * x ^ (y - 1) = x ^ y := by
    calc
      x * x ^ (y - 1) = x ^ (1 : ℝ) * x ^ (y - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (y - 1)) := (Real.rpow_add hx.1 1 (y - 1)).symm
      _ = x ^ y := by ring_nf
  have hlhs :
      x * (y * x ^ (y - 1) * H (k + 1) x + x ^ y * deriv (H (k + 1)) x) =
        x ^ y * (x * deriv (H (k + 1)) x + y * H (k + 1) x) := by
    calc
      x * (y * x ^ (y - 1) * H (k + 1) x + x ^ y * deriv (H (k + 1)) x) =
          y * (x * x ^ (y - 1)) * H (k + 1) x + x ^ y * (x * deriv (H (k + 1)) x) := by ring
      _ = y * x ^ y * H (k + 1) x + x ^ y * (x * deriv (H (k + 1)) x) := by rw [hxpow]
      _ = x ^ y * (x * deriv (H (k + 1)) x + y * H (k + 1) x) := by ring
  rw [hlhs, mul_right_inj' (Real.rpow_pos_of_pos hx.1 y).ne']

/-- Constructor for `Real.IsQuatuorOn` deriving `(1k)` on $(0, \varepsilon)$ automatically from
`(3k)` on $[0, \varepsilon)$ via `Real.mul_deriv_K_eq_iff_mul_deriv_H_add_eq`. -/
theorem IsQuatuorOn.of_derivWithin_H {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hmap : ∀ t ∈ Set.Ico 0 η, t * Real.exp (-t) < ε)
    (hH_diff : ∀ k : ℤ, DifferentiableOn ℝ (H k) (Set.Ico 0 ε))
    (hK_eq : ∀ k : ℤ, ∀ x ∈ Set.Ioo 0 ε, K k x = x ^ y * H k x)
    (hK_zero : y = 0 → ∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε, K k x = H k x)
    (hG_eq : ∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, G k t = H k (t * Real.exp (-t)))
    (hF_eq : ∀ k : ℤ, ∀ t ∈ Set.Ioo 0 η, F k t = K k (t * Real.exp (-t)))
    (hF_zero : y = 0 → ∀ k : ℤ, ∀ t ∈ Set.Ico 0 η, F k t = K k (t * Real.exp (-t)))
    (h3k : ∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε,
      x * derivWithin (H (k + 1)) (Set.Ico 0 ε) x + y * H (k + 1) x = H k x) :
    IsQuatuorOn y ε η F G H K := by
  refine ⟨hε, hη, hη1, hmap, hH_diff, hK_eq, hK_zero, hG_eq, hF_eq, hF_zero, ?_, h3k⟩
  intro k x hx
  have hx_nhds : Set.Ico 0 ε ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Ico_self
  have hH_at : DifferentiableAt ℝ (H (k + 1)) x :=
    (hH_diff (k + 1) x (Set.Ioo_subset_Ico_self hx)).differentiableAt hx_nhds
  rw [mul_deriv_K_eq_iff_mul_deriv_H_add_eq hx hH_at (hK_eq (k + 1)) (hK_eq k x hx)]
  have hd_eq : derivWithin (H (k + 1)) (Set.Ico 0 ε) x = deriv (H (k + 1)) x :=
    derivWithin_of_mem_nhds hx_nhds
  rw [← hd_eq]
  exact h3k k x (Set.Ioo_subset_Ico_self hx)

/-- Restricting a quatuor `IsQuatuorOn y ε η F G H K` to smaller right neighborhoods
$[0, \varepsilon') \subseteq [0, \varepsilon)$ and $[0, \eta') \subseteq [0, \eta)$ satisfying
$t e^{-t} < \varepsilon'$ on $[0, \eta')$ preserves `IsQuatuorOn`. -/
theorem IsQuatuorOn.mono {y ε η ε' η' : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) (hε' : 0 < ε') (hεle : ε' ≤ ε)
    (hη' : 0 < η') (hηle : η' ≤ η)
    (hmap' : ∀ t ∈ Set.Ico 0 η', t * Real.exp (-t) < ε') :
    IsQuatuorOn y ε' η' F G H K := by
  have hIco_x : Set.Ico 0 ε' ⊆ Set.Ico 0 ε := Set.Ico_subset_Ico_right hεle
  have hIoo_x : Set.Ioo 0 ε' ⊆ Set.Ioo 0 ε := Set.Ioo_subset_Ioo_right hεle
  have hIco_t : Set.Ico 0 η' ⊆ Set.Ico 0 η := Set.Ico_subset_Ico_right hηle
  have hIoo_t : Set.Ioo 0 η' ⊆ Set.Ioo 0 η := Set.Ioo_subset_Ioo_right hηle
  refine IsQuatuorOn.of_derivWithin_H hε' hη' (hηle.trans_lt h.eta_lt_one) hmap'
    (fun k ↦ (h.differentiableOn_H k).mono hIco_x)
    (fun k x hx ↦ h.K_eq_rpow_mul_H k (hIoo_x hx))
    (fun hy k x hx ↦ h.K_eq_H_of_zero hy k (hIco_x hx))
    (fun k t ht ↦ h.G_eq_H_comp k (hIco_t ht))
    (fun k t ht ↦ h.F_eq_K_comp k (hIoo_t ht))
    (fun hy k t ht ↦ h.F_eq_K_comp_of_zero hy k (hIco_t ht)) ?_
  intro k x hx
  have hset : Set.Ico 0 ε' =ᶠ[𝓝 x] Set.Ico 0 ε := by
    filter_upwards [Iio_mem_nhds hx.2] with z hz
    exact ⟨fun hz' ↦ ⟨hz'.1, hz'.2.trans_le hεle⟩, fun hz' ↦ ⟨hz'.1, hz⟩⟩
  rw [derivWithin_congr_set hset]
  exact h.mul_derivWithin_H_add k (hIco_x hx)

/-- A four-tuple $(F, G, H, K)$ of $\mathbb{Z}$-indexed real function sequences is a *quatuor* of
parameter $y \in \mathbb{R}$ if it satisfies `Real.IsQuatuorOn y ε η F G H K` on some right
neighborhoods $[0, \varepsilon)$ and $[0, \eta)$. -/
def IsQuatuor (y : ℝ) (F G H K : ℤ → ℝ → ℝ) : Prop :=
  ∃ ε η : ℝ, IsQuatuorOn y ε η F G H K

/-- Explicit existential definition of `Real.IsQuatuor`. -/
theorem IsQuatuor_def (y : ℝ) (F G H K : ℤ → ℝ → ℝ) :
    IsQuatuor y F G H K ↔ ∃ ε η : ℝ, IsQuatuorOn y ε η F G H K :=
  Iff.rfl

/-- Existential characterization of `Real.IsQuatuor`. -/
@[simp, grind =]
theorem isQuatuor_iff {y : ℝ} {F G H K : ℤ → ℝ → ℝ} :
    IsQuatuor y F G H K ↔ ∃ ε η : ℝ, IsQuatuorOn y ε η F G H K :=
  Iff.rfl

/-- Forgetful implication from `Real.IsQuatuorOn` to `Real.IsQuatuor`. -/
theorem IsQuatuorOn.isQuatuor {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) : IsQuatuor y F G H K :=
  ⟨ε, η, h⟩

end Defs

/-! ### 2. Eight quatuor relations `(1k)`–`(8k)` and interior $C^\infty$ smoothness -/

section Relations

private lemma hasDerivAt_mul_exp_neg (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z * Real.exp (-z)) ((1 - t) * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-t) * -1) t :=
    (hasDerivAt_id t).neg.exp
  convert h1.mul h2 using 1
  ring

private lemma mul_exp_neg_mem_Ioo {ε η t : ℝ}
    (hmap : ∀ {z : ℝ}, z ∈ Set.Ico 0 η → z * Real.exp (-z) < ε) (ht : t ∈ Set.Ioo 0 η) :
    t * Real.exp (-t) ∈ Set.Ioo 0 ε :=
  ⟨mul_pos ht.1 (Real.exp_pos (-t)), hmap (Set.Ioo_subset_Ico_self ht)⟩

private lemma mul_exp_neg_mem_Ico {ε η t : ℝ}
    (hmap : ∀ {z : ℝ}, z ∈ Set.Ico 0 η → z * Real.exp (-z) < ε) (ht : t ∈ Set.Ico 0 η) :
    t * Real.exp (-t) ∈ Set.Ico 0 ε :=
  ⟨mul_nonneg ht.1 (Real.exp_pos (-t)).le, hmap ht⟩

namespace IsQuatuorOn

variable {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}

/-- Algebraic link $F_k(t) = t^y e^{-yt} G_k(t)$ for $t \in (0, \eta)$. -/
theorem F_eq_rpow_mul_exp_mul_G (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) :
    F k t = t ^ y * Real.exp (-y * t) * G k t := by
  have hφ : t * Real.exp (-t) ∈ Set.Ioo 0 ε := mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht
  rw [h.F_eq_K_comp k ht, h.K_eq_rpow_mul_H k hφ, ← h.G_eq_H_comp k (Set.Ioo_subset_Ico_self ht),
    Real.mul_rpow ht.1.le (Real.exp_pos (-t)).le, ← Real.exp_mul]
  ring_nf

/-- Differentiability of $H_k$ at every interior point $x \in (0, \varepsilon)$. -/
theorem differentiableAt_H (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) : DifferentiableAt ℝ (H k) x :=
  (h.differentiableOn_H k x (Set.Ioo_subset_Ico_self hx)).differentiableAt
    (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Ico_self)

/-- Differentiability of $K_k$ at every interior point $x \in (0, \varepsilon)$. -/
theorem differentiableAt_K (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) : DifferentiableAt ℝ (K k) x := by
  have hev : K k =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ y * H k z :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ h.K_eq_rpow_mul_H k hz)
  exact ((Real.differentiableAt_rpow_const_of_ne y hx.1.ne').mul
    (h.differentiableAt_H k hx)).congr_of_eventuallyEq hev

/-- Interior differential relation `(3k)`:
$x H_{k+1}'(x) + y H_{k+1}(x) = H_k(x)$ for $x \in (0, \varepsilon)$. -/
theorem mul_deriv_H_add (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) :
    x * deriv (H (k + 1)) x + y * H (k + 1) x = H k x := by
  have hx_nhds : Set.Ico 0 ε ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Ico_self
  rw [← derivWithin_of_mem_nhds hx_nhds]
  exact h.mul_derivWithin_H_add k (Set.Ioo_subset_Ico_self hx)

/-- Differentiability of $G_k$ at every interior point $t \in (0, \eta)$. -/
theorem differentiableAt_G (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : DifferentiableAt ℝ (G k) t := by
  have hφ : t * Real.exp (-t) ∈ Set.Ioo 0 ε := mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht
  have hev : G k =ᶠ[𝓝 t] fun z : ℝ ↦ H k (z * Real.exp (-z)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun z hz ↦ h.G_eq_H_comp k (Set.Ioo_subset_Ico_self hz))
  exact ((h.differentiableAt_H k hφ).comp t
    (hasDerivAt_mul_exp_neg t).differentiableAt).congr_of_eventuallyEq hev

/-- Differentiability of $F_k$ at every interior point $t \in (0, \eta)$. -/
theorem differentiableAt_F (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : DifferentiableAt ℝ (F k) t := by
  have hφ : t * Real.exp (-t) ∈ Set.Ioo 0 ε := mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht
  have hev : F k =ᶠ[𝓝 t] fun z : ℝ ↦ K k (z * Real.exp (-z)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun z hz ↦ h.F_eq_K_comp k hz)
  exact ((h.differentiableAt_K k hφ).comp t
    (hasDerivAt_mul_exp_neg t).differentiableAt).congr_of_eventuallyEq hev

/-- Differential relation `(5k)`:
$\frac{t}{1 - t} G_{k+1}'(t) + y G_{k+1}(t) = G_k(t)$ for $t \in (0, \eta)$. -/
theorem div_mul_deriv_G_add (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) :
    (t / (1 - t)) * deriv (G (k + 1)) t + y * G (k + 1) t = G k t := by
  have hφ : t * Real.exp (-t) ∈ Set.Ioo 0 ε := mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans h.eta_lt_one).ne'
  have hev : G (k + 1) =ᶠ[𝓝 t] fun z : ℝ ↦ H (k + 1) (z * Real.exp (-z)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun z hz ↦ h.G_eq_H_comp (k + 1) (Set.Ioo_subset_Ico_self hz))
  have hd : HasDerivAt (fun z : ℝ ↦ H (k + 1) (z * Real.exp (-z)))
      (deriv (H (k + 1)) (t * Real.exp (-t)) * ((1 - t) * Real.exp (-t))) t :=
    (h.differentiableAt_H (k + 1) hφ).hasDerivAt.comp t (hasDerivAt_mul_exp_neg t)
  rw [hev.deriv_eq, hd.deriv, h.G_eq_H_comp (k + 1) (Set.Ioo_subset_Ico_self ht),
    h.G_eq_H_comp k (Set.Ioo_subset_Ico_self ht)]
  have hmul :
      (t / (1 - t)) * (deriv (H (k + 1)) (t * Real.exp (-t)) * ((1 - t) * Real.exp (-t))) =
        (t * Real.exp (-t)) * deriv (H (k + 1)) (t * Real.exp (-t)) := by
    field_simp [ht1]
  rw [hmul]
  exact h.mul_deriv_H_add k hφ

/-- Differential relation `(7k)`:
$F_{k+1}'(t) = \frac{1 - t}{t} F_k(t)$ for $t \in (0, \eta)$. -/
theorem deriv_F (h : IsQuatuorOn y ε η F G H K) (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo 0 η) :
    deriv (F (k + 1)) t = ((1 - t) / t) * F k t := by
  have hφ : t * Real.exp (-t) ∈ Set.Ioo 0 ε := mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht
  have ht0 : t ≠ 0 := ht.1.ne'
  have hev : F (k + 1) =ᶠ[𝓝 t] fun z : ℝ ↦ K (k + 1) (z * Real.exp (-z)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun z hz ↦ h.F_eq_K_comp (k + 1) hz)
  have hd : HasDerivAt (fun z : ℝ ↦ K (k + 1) (z * Real.exp (-z)))
      (deriv (K (k + 1)) (t * Real.exp (-t)) * ((1 - t) * Real.exp (-t))) t :=
    (h.differentiableAt_K (k + 1) hφ).hasDerivAt.comp t (hasDerivAt_mul_exp_neg t)
  rw [hev.deriv_eq, hd.deriv, h.F_eq_K_comp k ht, ← h.mul_deriv_K k hφ]
  field_simp [ht0]

/-- **Interior $C^\infty$ smoothness of $H_k$**: every $H_k$ is infinitely differentiable on the
open interval $(0, \varepsilon)$. -/
theorem contDiffOn_H_Ioo (h : IsQuatuorOn y ε η F G H K) (k : ℤ) :
    ContDiffOn ℝ ∞ (H k) (Set.Ioo 0 ε) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing k with
  | zero =>
    simpa using (h.differentiableOn_H k).continuousOn.mono Set.Ioo_subset_Ico_self
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (h.differentiableAt_H k hx).differentiableWithinAt,
      by simp, ?_⟩
    have hcongr : Set.EqOn (fun x : ℝ ↦ (H (k - 1) x - y * H k x) / x) (deriv (H k))
        (Set.Ioo 0 ε) := by
      intro x hx
      have hrel := h.mul_deriv_H_add (k - 1) hx
      rw [sub_add_cancel] at hrel
      have hx0 : x ≠ 0 := hx.1.ne'
      rw [div_eq_iff hx0]
      linarith
    exact (((ih (k - 1)).sub (contDiffOn_const.mul (ih k))).div contDiffOn_id
      (fun x hx ↦ hx.1.ne')).congr hcongr.symm

/-- **Interior $C^\infty$ smoothness of $K_k$**: every $K_k$ is infinitely differentiable on the
open interval $(0, \varepsilon)$. -/
theorem contDiffOn_K_Ioo (h : IsQuatuorOn y ε η F G H K) (k : ℤ) :
    ContDiffOn ℝ ∞ (K k) (Set.Ioo 0 ε) := by
  have hrpow : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ y) (Set.Ioo 0 ε) :=
    fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt
  exact (hrpow.mul (h.contDiffOn_H_Ioo k)).congr (fun x hx ↦ h.K_eq_rpow_mul_H k hx)

/-- **Interior $C^\infty$ smoothness of $G_k$**: every $G_k$ is infinitely differentiable on the
open interval $(0, \eta)$. -/
theorem contDiffOn_G_Ioo (h : IsQuatuorOn y ε η F G H K) (k : ℤ) :
    ContDiffOn ℝ ∞ (G k) (Set.Ioo 0 η) := by
  have hφ_smooth : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ioo 0 η) :=
    (contDiff_id.mul contDiff_id.neg.exp).contDiffOn
  exact ((h.contDiffOn_H_Ioo k).comp hφ_smooth
    (fun t ht ↦ mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht)).congr
    (fun t ht ↦ h.G_eq_H_comp k (Set.Ioo_subset_Ico_self ht))

/-- **Interior $C^\infty$ smoothness of $F_k$**: every $F_k$ is infinitely differentiable on the
open interval $(0, \eta)$. -/
theorem contDiffOn_F_Ioo (h : IsQuatuorOn y ε η F G H K) (k : ℤ) :
    ContDiffOn ℝ ∞ (F k) (Set.Ioo 0 η) := by
  have hφ_smooth : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ioo 0 η) :=
    (contDiff_id.mul contDiff_id.neg.exp).contDiffOn
  exact ((h.contDiffOn_K_Ioo k).comp hφ_smooth
    (fun t ht ↦ mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht)).congr
    (fun t ht ↦ h.F_eq_K_comp k ht)

/-! #### Integral relations `(2k)`, `(4k)`, `(6k)`, `(8k)` for $0 \le y$ -/

/-- When $y = 0$, evaluating `(3k)` at $x = 0$ forces $H_k(0) = 0$ (and hence $K_k(0) = 0$,
$G_k(0) = 0$, and $F_k(0) = 0$) for every $k \in \mathbb{Z}$. -/
theorem H_zero_of_zero (h : IsQuatuorOn y ε η F G H K) (hy : y = 0) (k : ℤ) :
    H k 0 = 0 ∧ K k 0 = 0 ∧ G k 0 = 0 ∧ F k 0 = 0 := by
  have h0_eps : (0 : ℝ) ∈ Set.Ico 0 ε := ⟨le_rfl, h.eps_pos⟩
  have h0_eta : (0 : ℝ) ∈ Set.Ico 0 η := ⟨le_rfl, h.eta_pos⟩
  have hH0 : H k 0 = 0 := by
    have h3 := h.mul_derivWithin_H_add k h0_eps
    simpa [hy] using h3.symm
  have hK0 : K k 0 = 0 := by rw [h.K_eq_H_of_zero hy k h0_eps, hH0]
  have hG0 : G k 0 = 0 := by simpa [hH0] using h.G_eq_H_comp k h0_eta
  have hF0 : F k 0 = 0 := by simpa [hK0] using h.F_eq_K_comp_of_zero hy k h0_eta
  exact ⟨hH0, hK0, hG0, hF0⟩

private lemma intervalIntegrable_div_of_differentiableWithinAt_zero {R a : ℝ} {f : ℝ → ℝ}
    (ha0 : 0 < a) (haR : a < R) (hf_diff : DifferentiableOn ℝ f (Set.Ico 0 R)) (hf0 : f 0 = 0) :
    IntervalIntegrable (fun z : ℝ ↦ f z / z) volume 0 a := by
  let d₀ : ℝ := derivWithin f (Set.Ico 0 R) 0
  let g : ℝ → ℝ := fun z ↦ if z = 0 then d₀ else f z / z
  have hg0 : g 0 = d₀ := by simp [g]
  have hg_cont : ContinuousOn g (Set.uIcc 0 a) := by
    rw [Set.uIcc_of_le ha0.le]
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · rw [ContinuousWithinAt, hg0]
      have hd : HasDerivWithinAt f d₀ (Set.Ico 0 R) 0 :=
        (hf_diff 0 ⟨le_rfl, ha0.trans haR⟩).hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hsub : Set.Icc 0 a \ {0} ⊆ Set.Ico 0 R \ {0} := fun w hw ↦
        ⟨⟨hw.1.1, hw.1.2.trans_lt haR⟩, hw.2⟩
      have hsl : Tendsto (slope f 0) (𝓝[Set.Icc 0 a \ {0}] 0) (𝓝 d₀) :=
        hd.mono_left (nhdsWithin_mono 0 hsub)
      have hsl_eq : Tendsto g (𝓝[Set.Icc 0 a \ {0}] 0) (𝓝 d₀) := by
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : w ≠ 0 := hw.2
        simp [g, hw0, slope_def_field, hf0, div_eq_inv_mul]
      have hsup : 𝓝[Set.Icc 0 a] (0 : ℝ) = 𝓝[Set.Icc 0 a \ {0}] 0 ⊔ pure 0 := by
        have hins : insert (0 : ℝ) (Set.Icc 0 a \ {0}) = Set.Icc 0 a := by
          ext w
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Icc]
          constructor
          · rintro (rfl | ⟨hw, _⟩)
            · exact ⟨le_rfl, ha0.le⟩
            · exact hw
          · intro hw
            exact (eq_or_ne w 0).imp_right fun hne ↦ ⟨hw, hne⟩
        calc
          𝓝[Set.Icc 0 a] (0 : ℝ) = 𝓝[insert (0 : ℝ) (Set.Icc 0 a \ {0})] 0 := by rw [hins]
          _ = pure 0 ⊔ 𝓝[Set.Icc 0 a \ {0}] 0 := nhdsWithin_insert 0 (Set.Icc 0 a \ {0})
          _ = 𝓝[Set.Icc 0 a \ {0}] 0 ⊔ pure 0 := sup_comm _ _
      rw [hsup, tendsto_sup]
      exact ⟨hsl_eq, hg0 ▸ tendsto_pure_nhds g 0⟩
    · have hcont_f : ContinuousWithinAt f (Set.Icc 0 a) z :=
        (hf_diff.continuousOn.mono (fun w (hw : w ∈ Set.Icc 0 a) ↦
          ⟨hw.1, hw.2.trans_lt haR⟩)) z hz
      have hcont_div : ContinuousWithinAt (fun w : ℝ ↦ f w / w) (Set.Icc 0 a) z :=
        hcont_f.div continuousWithinAt_id hz_pos.ne'
      refine hcont_div.congr_of_eventuallyEq ?_ (by simp [g, hz_pos.ne'])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz_pos)] with w hw
      simp [g, hw.ne']
  refine hg_cont.intervalIntegrable.congr ?_
  intro z hz
  rw [Set.uIoc_of_le ha0.le] at hz
  simp [g, hz.1.ne']

/-- Interval integrability on $0..x$ of the `(4k)` integrand $z \mapsto z^{y-1} H_k(z)$ for
$0 \le y$ and $x \in (0, \varepsilon)$. -/
theorem intervalIntegrable_rpow_sub_one_mul_H (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y)
    (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo 0 ε) :
    IntervalIntegrable (fun z : ℝ ↦ z ^ (y - 1) * H k z) volume 0 x := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hint := intervalIntegrable_div_of_differentiableWithinAt_zero hx.1 hx.2
      (h.differentiableOn_H k) (h.H_zero_of_zero rfl k).1
    refine hint.congr fun z hz ↦ ?_
    rw [zero_sub, Real.rpow_neg_one, div_eq_inv_mul]
  · have hH_cont : ContinuousOn (H k) (Set.uIcc 0 x) := by
      rw [Set.uIcc_of_le hx.1.le]
      exact (h.differentiableOn_H k).continuousOn.mono (fun z hz ↦ ⟨hz.1, hz.2.trans_lt hx.2⟩)
    have hrpow : IntervalIntegrable (fun z : ℝ ↦ z ^ (y - 1)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa only [mul_comm] using hrpow.continuousOn_mul hH_cont

/-- **Integral relation `(4k)`**: for $0 \le y$ and $x \in (0, \varepsilon)$,
$x^y H_{k+1}(x) = \int_0^x z^{y-1} H_k(z) \, dz$. -/
theorem rpow_mul_H_succ_eq_integral (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) (k : ℤ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ε) :
    x ^ y * H (k + 1) x = ∫ z in (0 : ℝ)..x, z ^ (y - 1) * H k z := by
  let P : ℝ → ℝ := fun z ↦ z ^ y * H (k + 1) z
  have hP0 : P 0 = 0 := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [P, (h.H_zero_of_zero rfl (k + 1)).1]
    · simp [P, Real.zero_rpow hy_pos.ne']
  have hP_cont : ContinuousOn P (Set.Icc 0 x) := by
    have hH_cont : ContinuousOn (H (k + 1)) (Set.Icc 0 x) :=
      (h.differentiableOn_H (k + 1)).continuousOn.mono (fun z hz ↦ ⟨hz.1, hz.2.trans_lt hx.2⟩)
    have hrpow_cont : ContinuousOn (fun z : ℝ ↦ z ^ y) (Set.Icc 0 x) := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simpa using continuousOn_const
      · exact (Real.continuous_rpow_const hy).continuousOn
    exact hrpow_cont.mul hH_cont
  have hP_deriv : ∀ z ∈ Set.Ioo 0 x, HasDerivAt P (z ^ (y - 1) * H k z) z := by
    intro z hz
    have hz_eps : z ∈ Set.Ioo 0 ε := ⟨hz.1, hz.2.trans hx.2⟩
    have hev : K (k + 1) =ᶠ[𝓝 z] P :=
      Filter.eventually_of_mem (Ioo_mem_nhds hz_eps.1 hz_eps.2)
        (fun w hw ↦ h.K_eq_rpow_mul_H (k + 1) hw)
    have hdK : HasDerivAt (K (k + 1)) (deriv (K (k + 1)) z) z :=
      (h.differentiableAt_K (k + 1) hz_eps).hasDerivAt
    have hdP : HasDerivAt P (deriv (K (k + 1)) z) z := hdK.congr_of_eventuallyEq hev.symm
    have hval : deriv (K (k + 1)) z = z ^ (y - 1) * H k z := by
      have h1 := h.mul_deriv_K k hz_eps
      rw [h.K_eq_rpow_mul_H k hz_eps] at h1
      have hz0 : z ≠ 0 := hz.1.ne'
      have hpow : z * z ^ (y - 1) = z ^ y := by
        calc
          z * z ^ (y - 1) = z ^ (1 : ℝ) * z ^ (y - 1) := by rw [Real.rpow_one]
          _ = z ^ (1 + (y - 1)) := (Real.rpow_add hz.1 1 (y - 1)).symm
          _ = z ^ y := by ring_nf
      apply mul_left_cancel₀ hz0
      rw [h1, ← mul_assoc, hpow]
    rwa [hval] at hdP
  have hint := h.intervalIntegrable_rpow_sub_one_mul_H hy k hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hP_cont hP_deriv hint
  linarith [hP0]

/-- Interval integrability on $0..x$ of the `(2k)` integrand $z \mapsto K_k(z) / z$ for $0 \le y$
and $x \in (0, \varepsilon)$. -/
theorem intervalIntegrable_K_div (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) :
    IntervalIntegrable (fun z : ℝ ↦ K k z / z) volume 0 x := by
  refine (h.intervalIntegrable_rpow_sub_one_mul_H hy k hx).congr fun z hz ↦ ?_
  rw [Set.uIoc_of_le hx.1.le] at hz
  have hz_eps : z ∈ Set.Ioo 0 ε := ⟨hz.1, hz.2.trans_lt hx.2⟩
  rw [h.K_eq_rpow_mul_H k hz_eps, mul_div_right_comm, ← Real.rpow_sub_one hz.1.ne']

/-- **Integral relation `(2k)`**: for $0 \le y$ and $x \in (0, \varepsilon)$,
$K_{k+1}(x) = \int_0^x \frac{K_k(z)}{z} \, dz$. -/
theorem K_succ_eq_integral (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ε) :
    K (k + 1) x = ∫ z in (0 : ℝ)..x, K k z / z := by
  rw [h.K_eq_rpow_mul_H (k + 1) hx, h.rpow_mul_H_succ_eq_integral hy k hx]
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun z hz ↦ ?_
  rw [Set.uIoc_of_le hx.1.le] at hz
  have hz_eps : z ∈ Set.Ioo 0 ε := ⟨hz.1, hz.2.trans_lt hx.2⟩
  rw [h.K_eq_rpow_mul_H k hz_eps, mul_div_right_comm, ← Real.rpow_sub_one hz.1.ne']

/-- Interval integrability on $0..t$ of the `(6k)` integrand
$z \mapsto \frac{1 - z}{z} z^y e^{-yz} G_k(z)$ for $0 \le y$ and $t \in (0, \eta)$. -/
theorem intervalIntegrable_one_sub_div_mul_G (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo 0 η) :
    IntervalIntegrable
      (fun z : ℝ ↦ ((1 - z) / z) * z ^ y * Real.exp (-y * z) * G k z) volume 0 t := by
  have hG_diff : DifferentiableOn ℝ (G k) (Set.Ico 0 η) := by
    have hφ_diff : DifferentiableOn ℝ (fun z : ℝ ↦ z * Real.exp (-z)) (Set.Ico 0 η) :=
      fun z _ ↦ (hasDerivAt_mul_exp_neg z).differentiableAt.differentiableWithinAt
    exact ((h.differentiableOn_H k).comp hφ_diff
      (fun z hz ↦ mul_exp_neg_mem_Ico h.mul_exp_neg_lt hz)).congr
      (fun z hz ↦ h.G_eq_H_comp k hz)
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hdiv := intervalIntegrable_div_of_differentiableWithinAt_zero ht.1 ht.2 hG_diff
      (h.H_zero_of_zero rfl k).2.2.1
    have h1sub : ContinuousOn (fun z : ℝ ↦ 1 - z) (Set.uIcc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    refine (hdiv.continuousOn_mul h1sub).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1.le] at hz
    simp only [Real.rpow_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    ring
  · have hcont : ContinuousOn (fun z : ℝ ↦ (1 - z) * Real.exp (-y * z) * G k z)
        (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1.le]
      have hG_cont : ContinuousOn (G k) (Set.Icc 0 t) :=
        hG_diff.continuousOn.mono (fun z hz ↦ ⟨hz.1, hz.2.trans_lt ht.2⟩)
      exact (((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).mul hG_cont
    have hrpow : IntervalIntegrable (fun z : ℝ ↦ z ^ (y - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine (hrpow.continuousOn_mul hcont).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1.le] at hz
    have hpow : z ^ (y - 1) = z ^ y / z := Real.rpow_sub_one hz.1.ne' y
    rw [hpow]
    ring

/-- **Integral relation `(6k)`**: for $0 \le y$ and $t \in (0, \eta)$,
$t^y e^{-yt} G_{k+1}(t) = \int_0^t \frac{1 - z}{z} z^y e^{-yz} G_k(z) \, dz$. -/
theorem rpow_mul_exp_mul_G_succ_eq_integral (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo 0 η) :
    t ^ y * Real.exp (-y * t) * G (k + 1) t =
      ∫ z in (0 : ℝ)..t, ((1 - z) / z) * z ^ y * Real.exp (-y * z) * G k z := by
  let Q : ℝ → ℝ := fun z ↦ z ^ y * Real.exp (-y * z) * G (k + 1) z
  have hQ0 : Q 0 = 0 := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [Q, (h.H_zero_of_zero rfl (k + 1)).2.2.1]
    · simp [Q, Real.zero_rpow hy_pos.ne']
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t) := by
    have hG_cont : ContinuousOn (G (k + 1)) (Set.Icc 0 t) := by
      have hφ_cont : ContinuousOn (fun z : ℝ ↦ z * Real.exp (-z)) (Set.Icc 0 t) :=
        (continuous_id.mul (Real.continuous_exp.comp continuous_id.neg)).continuousOn
      exact ((h.differentiableOn_H (k + 1)).continuousOn.comp hφ_cont
        (fun z hz ↦ mul_exp_neg_mem_Ico h.mul_exp_neg_lt ⟨hz.1, hz.2.trans_lt ht.2⟩)).congr
        (fun z hz ↦ h.G_eq_H_comp (k + 1) ⟨hz.1, hz.2.trans_lt ht.2⟩)
    have hrpow_cont : ContinuousOn (fun z : ℝ ↦ z ^ y) (Set.Icc 0 t) := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simpa using continuousOn_const
      · exact (Real.continuous_rpow_const hy).continuousOn
    exact (hrpow_cont.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hG_cont
  have hQ_deriv : ∀ z ∈ Set.Ioo 0 t,
      HasDerivAt Q (((1 - z) / z) * z ^ y * Real.exp (-y * z) * G k z) z := by
    intro z hz
    have hz_eta : z ∈ Set.Ioo 0 η := ⟨hz.1, hz.2.trans ht.2⟩
    have hev : F (k + 1) =ᶠ[𝓝 z] Q :=
      Filter.eventually_of_mem (Ioo_mem_nhds hz_eta.1 hz_eta.2)
        (fun w hw ↦ h.F_eq_rpow_mul_exp_mul_G (k + 1) hw)
    have hdF : HasDerivAt (F (k + 1)) (deriv (F (k + 1)) z) z :=
      (h.differentiableAt_F (k + 1) hz_eta).hasDerivAt
    have hdQ : HasDerivAt Q (deriv (F (k + 1)) z) z := hdF.congr_of_eventuallyEq hev.symm
    rw [h.deriv_F k hz_eta, h.F_eq_rpow_mul_exp_mul_G k hz_eta] at hdQ
    convert hdQ using 1
    ring
  have hint := h.intervalIntegrable_one_sub_div_mul_G hy k ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hQ_cont hQ_deriv hint
  linarith [hQ0]

/-- Interval integrability on $0..t$ of the `(8k)` integrand $z \mapsto \frac{1 - z}{z} F_k(z)$
for $0 \le y$ and $t \in (0, \eta)$. -/
theorem intervalIntegrable_one_sub_div_mul_F (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo 0 η) :
    IntervalIntegrable (fun z : ℝ ↦ ((1 - z) / z) * F k z) volume 0 t := by
  refine (h.intervalIntegrable_one_sub_div_mul_G hy k ht).congr fun z hz ↦ ?_
  rw [Set.uIoc_of_le ht.1.le] at hz
  have hz_eta : z ∈ Set.Ioo 0 η := ⟨hz.1, hz.2.trans_lt ht.2⟩
  rw [h.F_eq_rpow_mul_exp_mul_G k hz_eta]
  ring

/-- **Integral relation `(8k)`**: for $0 \le y$ and $t \in (0, \eta)$,
$F_{k+1}(t) = \int_0^t \frac{1 - z}{z} F_k(z) \, dz$. -/
theorem F_succ_eq_integral (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) :
    F (k + 1) t = ∫ z in (0 : ℝ)..t, ((1 - z) / z) * F k z := by
  rw [h.F_eq_rpow_mul_exp_mul_G (k + 1) ht, h.rpow_mul_exp_mul_G_succ_eq_integral hy k ht]
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun z hz ↦ ?_
  rw [Set.uIoc_of_le ht.1.le] at hz
  have hz_eta : z ∈ Set.Ioo 0 η := ⟨hz.1, hz.2.trans_lt ht.2⟩
  rw [h.F_eq_rpow_mul_exp_mul_G k hz_eta]
  ring

end IsQuatuorOn

end Relations

/-! ### 3. Permanence: submodule structure and index shifts -/

section Permanence

/-- The zero four-tuple of function sequences satisfies `Real.IsQuatuorOn y 1 (1 / 2)`. -/
theorem IsQuatuorOn_zero (y : ℝ) :
    IsQuatuorOn y 1 (1 / 2) 0 0 0 0 := by
  refine IsQuatuorOn.of_derivWithin_H zero_lt_one (by norm_num) (by norm_num) ?_
    (fun _ ↦ differentiableOn_const 0)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp)
  intro t ht
  have hlt := Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans (by norm_num))
  have hexp_le : (Real.exp 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  exact hlt.trans_le hexp_le

/-- Pointwise sum of two quatuors on the same neighborhoods $[0, \varepsilon)$ and $[0, \eta)$. -/
theorem IsQuatuorOn.add {y ε η : ℝ} {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuorOn y ε η F₁ G₁ H₁ K₁) (h₂ : IsQuatuorOn y ε η F₂ G₂ H₂ K₂) :
    IsQuatuorOn y ε η (F₁ + F₂) (G₁ + G₂) (H₁ + H₂) (K₁ + K₂) := by
  refine IsQuatuorOn.of_derivWithin_H h₁.eps_pos h₁.eta_pos h₁.eta_lt_one
    (fun _ ht ↦ h₁.mul_exp_neg_lt ht)
    (fun k ↦ (h₁.differentiableOn_H k).add (h₂.differentiableOn_H k))
    (fun k x hx ↦ by
      simp only [Pi.add_apply, h₁.K_eq_rpow_mul_H k hx, h₂.K_eq_rpow_mul_H k hx, mul_add])
    (fun hy k x hx ↦ by
      simp only [Pi.add_apply, h₁.K_eq_H_of_zero hy k hx, h₂.K_eq_H_of_zero hy k hx])
    (fun k t ht ↦ by
      simp only [Pi.add_apply, h₁.G_eq_H_comp k ht, h₂.G_eq_H_comp k ht])
    (fun k t ht ↦ by
      simp only [Pi.add_apply, h₁.F_eq_K_comp k ht, h₂.F_eq_K_comp k ht])
    (fun hy k t ht ↦ by
      simp only [Pi.add_apply, h₁.F_eq_K_comp_of_zero hy k ht, h₂.F_eq_K_comp_of_zero hy k ht])
    ?_
  intro k x hx
  have hd₁ := h₁.differentiableOn_H (k + 1) x hx
  have hd₂ := h₂.differentiableOn_H (k + 1) x hx
  change x * derivWithin (H₁ (k + 1) + H₂ (k + 1)) (Set.Ico 0 ε) x +
      y * (H₁ (k + 1) x + H₂ (k + 1) x) = H₁ k x + H₂ k x
  rw [derivWithin_add hd₁ hd₂]
  linarith [h₁.mul_derivWithin_H_add k hx, h₂.mul_derivWithin_H_add k hx]

/-- Scalar multiple of a quatuor on $[0, \varepsilon)$ and $[0, \eta)$. -/
theorem IsQuatuorOn.smul {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) (c : ℝ) :
    IsQuatuorOn y ε η (c • F) (c • G) (c • H) (c • K) := by
  refine IsQuatuorOn.of_derivWithin_H h.eps_pos h.eta_pos h.eta_lt_one
    (fun _ ht ↦ h.mul_exp_neg_lt ht)
    (fun k ↦ (h.differentiableOn_H k).const_smul c)
    (fun k x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h.K_eq_rpow_mul_H k hx]
      ring)
    (fun hy k x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h.K_eq_H_of_zero hy k hx])
    (fun k t ht ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h.G_eq_H_comp k ht])
    (fun k t ht ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h.F_eq_K_comp k ht])
    (fun hy k t ht ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h.F_eq_K_comp_of_zero hy k ht])
    ?_
  intro k x hx
  have hd := h.differentiableOn_H (k + 1) x hx
  change x * derivWithin (c • H (k + 1)) (Set.Ico 0 ε) x + y * (c * H (k + 1) x) = c * H k x
  rw [derivWithin_const_smul c hd, smul_eq_mul]
  linear_combination c * h.mul_derivWithin_H_add k hx

/-- Negation of a quatuor on $[0, \varepsilon)$ and $[0, \eta)$. -/
theorem IsQuatuorOn.neg {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) :
    IsQuatuorOn y ε η (-F) (-G) (-H) (-K) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Difference of two quatuors on the same neighborhoods $[0, \varepsilon)$ and $[0, \eta)$. -/
theorem IsQuatuorOn.sub {y ε η : ℝ} {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuorOn y ε η F₁ G₁ H₁ K₁) (h₂ : IsQuatuorOn y ε η F₂ G₂ H₂ K₂) :
    IsQuatuorOn y ε η (F₁ - F₂) (G₁ - G₂) (H₁ - H₂) (K₁ - K₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- The zero four-tuple of function sequences is a quatuor for every $y \in \mathbb{R}$. -/
theorem IsQuatuor_zero (y : ℝ) : IsQuatuor y 0 0 0 0 :=
  (IsQuatuorOn_zero y).isQuatuor

/-- Sum of two quatuors of parameter $y$ (intersecting their right neighborhoods). -/
theorem IsQuatuor.add {y : ℝ} {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuor y F₁ G₁ H₁ K₁) (h₂ : IsQuatuor y F₂ G₂ H₂ K₂) :
    IsQuatuor y (F₁ + F₂) (G₁ + G₂) (H₁ + H₂) (K₁ + K₂) := by
  rcases h₁ with ⟨ε₁, η₁, h₁⟩
  rcases h₂ with ⟨ε₂, η₂, h₂⟩
  have hmap : ∀ t ∈ Set.Ico 0 (min η₁ η₂), t * Real.exp (-t) < min ε₁ ε₂ := fun t ht ↦
    lt_min (h₁.mul_exp_neg_lt ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
      (h₂.mul_exp_neg_lt ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
  exact ⟨min ε₁ ε₂, min η₁ η₂,
    (h₁.mono (lt_min h₁.eps_pos h₂.eps_pos) (min_le_left _ _)
      (lt_min h₁.eta_pos h₂.eta_pos) (min_le_left _ _) hmap).add
    (h₂.mono (lt_min h₁.eps_pos h₂.eps_pos) (min_le_right _ _)
      (lt_min h₁.eta_pos h₂.eta_pos) (min_le_right _ _) hmap)⟩

/-- Scalar multiple of a quatuor of parameter $y$. -/
theorem IsQuatuor.smul {y : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuor y F G H K) (c : ℝ) :
    IsQuatuor y (c • F) (c • G) (c • H) (c • K) := by
  rcases h with ⟨ε, η, h⟩
  exact ⟨ε, η, h.smul c⟩

/-- Negation of a quatuor of parameter $y$. -/
theorem IsQuatuor.neg {y : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuor y F G H K) :
    IsQuatuor y (-F) (-G) (-H) (-K) := by
  rcases h with ⟨ε, η, h⟩
  exact ⟨ε, η, h.neg⟩

/-- Difference of two quatuors of parameter $y$. -/
theorem IsQuatuor.sub {y : ℝ} {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuor y F₁ G₁ H₁ K₁) (h₂ : IsQuatuor y F₂ G₂ H₂ K₂) :
    IsQuatuor y (F₁ - F₂) (G₁ - G₂) (H₁ - H₂) (K₁ - K₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Any finite linear combination of quatuors of parameter $y$ is a quatuor of parameter $y$. -/
theorem IsQuatuor.sum {ι : Type*} (s : Finset ι) {y : ℝ}
    {F G H K : ι → ℤ → ℝ → ℝ} (c : ι → ℝ)
    (h : ∀ i ∈ s, IsQuatuor y (F i) (G i) (H i) (K i)) :
    IsQuatuor y (∑ i ∈ s, c i • F i) (∑ i ∈ s, c i • G i)
      (∑ i ∈ s, c i • H i) (∑ i ∈ s, c i • K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsQuatuor_zero y
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).smul (c a)).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- The $\mathbb{R}$-submodule of quatuors of parameter $y$ inside the space of four-tuples
$(F, G, H, K)$ of $\mathbb{Z}$-indexed real function sequences. -/
def quatuorSubmodule (y : ℝ) :
    Submodule ℝ ((ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ)) where
  carrier := {q | IsQuatuor y q.1 q.2.1 q.2.2.1 q.2.2.2}
  zero_mem' := IsQuatuor_zero y
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- Carrier characterization of `Real.quatuorSubmodule`. -/
theorem quatuorSubmodule_def (y : ℝ) :
    (quatuorSubmodule y :
      Set ((ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ))) =
      {q | IsQuatuor y q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  rfl

/-- Membership characterization for `Real.quatuorSubmodule`. -/
@[simp, grind =]
theorem mem_quatuorSubmodule_iff {y : ℝ}
    {q : (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ)} :
    q ∈ quatuorSubmodule y ↔ IsQuatuor y q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  Iff.rfl

/-- Haddad's shift operator $f^{\to d}_k = f_{k+d}$ on $\mathbb{Z}$-indexed sequences. -/
def quatuorShift (d : ℤ) (f : ℤ → ℝ → ℝ) : ℤ → ℝ → ℝ :=
  fun k ↦ f (k + d)

/-- Explicit lambda definition of `Real.quatuorShift`. -/
theorem quatuorShift_def (d : ℤ) (f : ℤ → ℝ → ℝ) :
    quatuorShift d f = fun k ↦ f (k + d) := by
  rfl

/-- Evaluation of `Real.quatuorShift d f` at index `k`. -/
@[simp, grind =]
theorem quatuorShift_apply (d : ℤ) (f : ℤ → ℝ → ℝ) (k : ℤ) :
    quatuorShift d f k = f (k + d) := by
  rfl

/-- Shifting by `0` is the identity on $\mathbb{Z}$-indexed sequences. -/
@[simp]
theorem quatuorShift_zero (f : ℤ → ℝ → ℝ) : quatuorShift 0 f = f := by
  ext k x
  simp [quatuorShift]

/-- Composition law `(f^{\to d₁})^{\to d₂} = f^{\to (d₁ + d₂)}` for `Real.quatuorShift`. -/
theorem quatuorShift_add (d₁ d₂ : ℤ) (f : ℤ → ℝ → ℝ) :
    quatuorShift d₂ (quatuorShift d₁ f) = quatuorShift (d₁ + d₂) f := by
  ext k x
  simp [quatuorShift, add_assoc, add_comm d₁ d₂]

/-- Shifting all four sequences of `IsQuatuorOn y ε η F G H K` by $d \in \mathbb{Z}$ preserves
`IsQuatuorOn` on the same neighborhoods. -/
theorem IsQuatuorOn.shift {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) (d : ℤ) :
    IsQuatuorOn y ε η (quatuorShift d F) (quatuorShift d G)
      (quatuorShift d H) (quatuorShift d K) := by
  refine ⟨h.eps_pos, h.eta_pos, h.eta_lt_one, fun _ ht ↦ h.mul_exp_neg_lt ht,
    fun k ↦ h.differentiableOn_H (k + d),
    fun k x hx ↦ h.K_eq_rpow_mul_H (k + d) hx,
    fun hy k x hx ↦ h.K_eq_H_of_zero hy (k + d) hx,
    fun k t ht ↦ h.G_eq_H_comp (k + d) ht,
    fun k t ht ↦ h.F_eq_K_comp (k + d) ht,
    fun hy k t ht ↦ h.F_eq_K_comp_of_zero hy (k + d) ht,
    fun k x hx ↦ by
      simpa only [quatuorShift, Int.add_right_comm k 1 d] using h.mul_deriv_K (k + d) hx,
    fun k x hx ↦ by
      simpa only [quatuorShift, Int.add_right_comm k 1 d] using h.mul_derivWithin_H_add (k + d) hx⟩

/-- Shifting all four sequences of a quatuor $\mathcal{Q}$ by $d \in \mathbb{Z}$ yields the shifted
quatuor $\mathcal{Q}^{\to d}$. -/
theorem IsQuatuor.shift {y : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuor y F G H K) (d : ℤ) :
    IsQuatuor y (quatuorShift d F) (quatuorShift d G) (quatuorShift d H) (quatuorShift d K) := by
  rcases h with ⟨ε, η, h⟩
  exact ⟨ε, η, h.shift d⟩

/-- Bundled $\mathbb{R}$-linear equivalence $\mathcal{Q} \mapsto \mathcal{Q}^{\to d}$ on
`Real.quatuorSubmodule y` induced by index shift by $d \in \mathbb{Z}$. -/
def quatuorShiftLinearEquiv (y : ℝ) (d : ℤ) :
    quatuorSubmodule y ≃ₗ[ℝ] quatuorSubmodule y where
  toFun q :=
    ⟨(quatuorShift d q.1.1, quatuorShift d q.1.2.1,
      quatuorShift d q.1.2.2.1, quatuorShift d q.1.2.2.2), q.2.shift d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q :=
    ⟨(quatuorShift (-d) q.1.1, quatuorShift (-d) q.1.2.1,
      quatuorShift (-d) q.1.2.2.1, quatuorShift (-d) q.1.2.2.2), q.2.shift (-d)⟩
  left_inv q := by
    apply Subtype.ext
    ext <;> simp [quatuorShift]
  right_inv q := by
    apply Subtype.ext
    ext <;> simp [quatuorShift]

/-- Underlying four-tuple of `Real.quatuorShiftLinearEquiv y d q`. -/
@[simp, grind =]
theorem coe_quatuorShiftLinearEquiv_apply (y : ℝ) (d : ℤ) (q : quatuorSubmodule y) :
    ((quatuorShiftLinearEquiv y d q : quatuorSubmodule y) :
      (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ)) =
      (quatuorShift d q.1.1, quatuorShift d q.1.2.1,
        quatuorShift d q.1.2.2.1, quatuorShift d q.1.2.2.2) := by
  rfl

/-- Underlying four-tuple of `(Real.quatuorShiftLinearEquiv y d).symm q`. -/
@[simp, grind =]
theorem coe_quatuorShiftLinearEquiv_symm_apply (y : ℝ) (d : ℤ) (q : quatuorSubmodule y) :
    (((quatuorShiftLinearEquiv y d).symm q : quatuorSubmodule y) :
      (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ) × (ℤ → ℝ → ℝ)) =
      (quatuorShift (-d) q.1.1, quatuorShift (-d) q.1.2.1,
        quatuorShift (-d) q.1.2.2.1, quatuorShift (-d) q.1.2.2.2) := by
  rfl

/-- Shifting `Real.quatuorSubmodule y` by `0` is the identity linear equivalence. -/
@[simp]
theorem quatuorShiftLinearEquiv_zero (y : ℝ) :
    quatuorShiftLinearEquiv y 0 = LinearEquiv.refl ℝ (quatuorSubmodule y) := by
  ext1 q
  apply Subtype.ext
  simp

/-- Transitivity of `Real.quatuorShiftLinearEquiv` under addition of shifts. -/
theorem quatuorShiftLinearEquiv_trans (y : ℝ) (d₁ d₂ : ℤ) :
    (quatuorShiftLinearEquiv y d₁).trans (quatuorShiftLinearEquiv y d₂) =
      quatuorShiftLinearEquiv y (d₁ + d₂) := by
  ext1 q
  apply Subtype.ext
  simp [quatuorShift_add]

end Permanence

/-! ### 4. Uniqueness from a single generator $K_{k_0}$ -/

section Uniqueness

private lemma nhdsWithin_Ioo_zero_neBot {ε : ℝ} (hε : 0 < ε) :
    (𝓝[Set.Ioo 0 ε] (0 : ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hε.ne]
  exact ⟨le_rfl, hε.le⟩

private lemma eq_zero_of_K_eq_zero_on_Ioo {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) {k : ℤ}
    (hK : ∀ x ∈ Set.Ioo 0 ε, K k x = 0) :
    (∀ x ∈ Set.Ico 0 ε, H k x = 0) ∧
      (∀ t ∈ Set.Ico 0 η, G k t = 0) ∧
      (∀ t ∈ Set.Ioo 0 η, F k t = 0) := by
  have hH_Ioo : ∀ x ∈ Set.Ioo 0 ε, H k x = 0 := by
    intro x hx
    have h1 := h.K_eq_rpow_mul_H k hx
    rw [hK x hx] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Real.rpow_pos_of_pos hx.1 y).ne'
  have hH0 : H k 0 = 0 := by
    have hne : (𝓝[Set.Ioo 0 ε] (0 : ℝ)).NeBot := nhdsWithin_Ioo_zero_neBot h.eps_pos
    have hcont : ContinuousWithinAt (H k) (Set.Ico 0 ε) 0 :=
      (h.differentiableOn_H k).continuousOn 0 ⟨le_rfl, h.eps_pos⟩
    have htend1 : Tendsto (H k) (𝓝[Set.Ioo 0 ε] 0) (𝓝 (H k 0)) :=
      hcont.mono Set.Ioo_subset_Ico_self
    have htend0 : Tendsto (H k) (𝓝[Set.Ioo 0 ε] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hH_Ioo x hx).symm
    exact tendsto_nhds_unique htend1 htend0
  have hH_Ico : ∀ x ∈ Set.Ico 0 ε, H k x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact hH0
    · exact hH_Ioo x ⟨hx_pos, hx.2⟩
  refine ⟨hH_Ico, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [h.G_eq_H_comp k ht]
    exact hH_Ico _ (mul_exp_neg_mem_Ico h.mul_exp_neg_lt ht)
  · rw [h.F_eq_K_comp k ht]
    exact hK _ (mul_exp_neg_mem_Ioo h.mul_exp_neg_lt ht)

private lemma K_eq_zero_of_succ {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) {k : ℤ}
    (hsucc : ∀ x ∈ Set.Ioo 0 ε, K (k + 1) x = 0) :
    ∀ x ∈ Set.Ioo 0 ε, K k x = 0 := by
  intro x hx
  have hev : K (k + 1) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hsucc z hz)
  rw [← h.mul_deriv_K k hx, hev.deriv_eq, deriv_const, mul_zero]

private lemma eqOn_of_K_succ_zero_step {y ε η : ℝ} {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuorOn y ε η F₁ G₁ H₁ K₁) (h₂ : IsQuatuorOn y ε η F₂ G₂ H₂ K₂)
    (hstep : ∀ k : ℤ, (∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) k x = 0) →
      ∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) (k + 1) x = 0)
    {k₀ : ℤ} (hgen : Set.EqOn (K₁ k₀) (K₂ k₀) (Set.Ioo 0 ε)) (k : ℤ) :
    Set.EqOn (K₁ k) (K₂ k) (Set.Ioo 0 ε) ∧
      Set.EqOn (H₁ k) (H₂ k) (Set.Ico 0 ε) ∧
      Set.EqOn (G₁ k) (G₂ k) (Set.Ico 0 η) ∧
      Set.EqOn (F₁ k) (F₂ k) (Set.Ioo 0 η) := by
  have hsub := h₁.sub h₂
  have h0 : ∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) k₀ x = 0 := fun x hx ↦ sub_eq_zero.mpr (hgen hx)
  have hup : ∀ n : ℕ, ∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) (k₀ + n) x = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have heq : k₀ + ((n : ℤ) + 1) = (k₀ + n) + 1 := by ring
      simpa only [Nat.cast_succ, heq] using hstep (k₀ + n) ih
  have hdown : ∀ n : ℕ, ∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) (k₀ - n) x = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have heq : k₀ - ((n : ℤ) + 1) + 1 = k₀ - n := by ring
      exact K_eq_zero_of_succ hsub (by simpa [Nat.cast_succ, heq] using ih)
  have hK_all : ∀ x ∈ Set.Ioo 0 ε, (K₁ - K₂) k x = 0 := by
    by_cases hle : k₀ ≤ k
    · obtain ⟨n, rfl⟩ := Int.exists_add_of_le hle
      exact hup n
    · obtain ⟨n, hn⟩ := Int.exists_add_of_le (le_of_not_ge hle)
      have hk : k = k₀ - n := by omega
      exact hk ▸ hdown n
  obtain ⟨hH_all, hG_all, hF_all⟩ := eq_zero_of_K_eq_zero_on_Ioo hsub hK_all
  exact ⟨fun x hx ↦ sub_eq_zero.mp (hK_all x hx),
    fun x hx ↦ sub_eq_zero.mp (hH_all x hx),
    fun t ht ↦ sub_eq_zero.mp (hG_all t ht),
    fun t ht ↦ sub_eq_zero.mp (hF_all t ht)⟩

/-- **Uniqueness from a single generator $K_{k_0}$ for $0 \le y$**: if two quatuors of parameter
$y \ge 0$ on $[0, \varepsilon)$ and $[0, \eta)$ agree on $K_{k_0}$ across $(0, \varepsilon)$, then
they agree at every index $k \in \mathbb{Z}$ on $K_k$ across $(0, \varepsilon)$, $H_k$ across
$[0, \varepsilon)$, $G_k$ across $[0, \eta)$, and $F_k$ across $(0, \eta)$. -/
theorem IsQuatuorOn.eqOn_of_eqOn_gen_nonneg {y ε η : ℝ}
    {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ} (hy : 0 ≤ y)
    (h₁ : IsQuatuorOn y ε η F₁ G₁ H₁ K₁) (h₂ : IsQuatuorOn y ε η F₂ G₂ H₂ K₂)
    {k₀ : ℤ} (hgen : Set.EqOn (K₁ k₀) (K₂ k₀) (Set.Ioo 0 ε)) (k : ℤ) :
    Set.EqOn (K₁ k) (K₂ k) (Set.Ioo 0 ε) ∧
      Set.EqOn (H₁ k) (H₂ k) (Set.Ico 0 ε) ∧
      Set.EqOn (G₁ k) (G₂ k) (Set.Ico 0 η) ∧
      Set.EqOn (F₁ k) (F₂ k) (Set.Ioo 0 η) := by
  refine eqOn_of_K_succ_zero_step h₁ h₂ (fun m hm x hx ↦ ?_) hgen k
  rw [(h₁.sub h₂).K_succ_eq_integral hy m hx]
  have hzero : ∫ z in (0 : ℝ)..x, (K₁ - K₂) m z / z = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
    rw [Set.uIoc_of_le hx.1.le] at hz
    rw [hm z ⟨hz.1, hz.2.trans_lt hx.2⟩, zero_div]
  rw [hzero, intervalIntegral.integral_zero]

private lemma eq_zero_of_tendsto_mul_rpow_neg {A β ε L : ℝ} (hε : 0 < ε) (hβ : β < 0)
    (ht : Tendsto (fun x : ℝ ↦ A * x ^ β) (𝓝[Set.Ioo 0 ε] 0) (𝓝 L)) : A = 0 := by
  have hne : (𝓝[Set.Ioo 0 ε] (0 : ℝ)).NeBot := nhdsWithin_Ioo_zero_neBot hε
  have hpos : 0 < -β := neg_pos.mpr hβ
  have hrpow0 : Tendsto (fun x : ℝ ↦ x ^ (-β)) (𝓝[Set.Ioo 0 ε] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (-β)) 0 :=
      Real.continuous_rpow_const hpos.le |>.continuousAt
    simpa [Real.zero_rpow hpos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun x : ℝ ↦ (A * x ^ β) * x ^ (-β)) (𝓝[Set.Ioo 0 ε] 0) (𝓝 (L * 0)) :=
    ht.mul hrpow0
  have hconst : Tendsto (fun x : ℝ ↦ (A * x ^ β) * x ^ (-β)) (𝓝[Set.Ioo 0 ε] 0) (𝓝 A) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mul_assoc, ← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero, mul_one]
  simpa using tendsto_nhds_unique hconst hmul

private lemma iteratedDeriv_rpow_pos (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun z : ℝ ↦ z ^ α) x =
      (∏ j ∈ Finset.range n, (α - j)) * x ^ (α - n) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z : ℝ ↦ z ^ α) =ᶠ[𝓝 x]
        fun z : ℝ ↦ (∏ j ∈ Finset.range m, (α - j)) * z ^ (α - m) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun z hz ↦ ih hz)
    have hd : HasDerivAt (fun z : ℝ ↦ (∏ j ∈ Finset.range m, (α - j)) * z ^ (α - m))
        ((∏ j ∈ Finset.range m, (α - j)) * ((α - m) * x ^ (α - m - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [hev.deriv_eq, hd.deriv, Finset.prod_range_succ, Nat.cast_succ]
    have hexp : α - (m : ℝ) - 1 = α - ((m : ℝ) + 1) := by ring
    rw [hexp]
    ring

private noncomputable def logPolyAux (N : ℕ) (c d z : ℝ) : ℝ :=
  z ^ N * (c * Real.log z + d)

private lemma iteratedDeriv_logPolyAux (N : ℕ) (c d : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (N + 1) (logPolyAux N c d) x = (N.factorial : ℝ) * c / x := by
  induction N generalizing c d x with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    have hev : logPolyAux 0 c d =ᶠ[𝓝 x] fun z : ℝ ↦ c * Real.log z + d :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun z _ ↦ by simp [logPolyAux])
    have hd : HasDerivAt (fun z : ℝ ↦ c * Real.log z + d) (c * x⁻¹) x :=
      ((Real.hasDerivAt_log hx.ne').const_mul c).add_const d
    rw [hev.deriv_eq, hd.deriv]
    simp [div_eq_mul_inv]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv_pos : ∀ z > 0, deriv (logPolyAux (m + 1) c d) z =
        logPolyAux m (((m + 1 : ℕ) : ℝ) * c) (((m + 1 : ℕ) : ℝ) * d + c) z := by
      intro z hz
      have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * z ^ m) z := by
        simpa using (hasDerivAt_pow (m + 1) z)
      have hd2 : HasDerivAt (fun w : ℝ ↦ c * Real.log w + d) (c * z⁻¹) z :=
        ((Real.hasDerivAt_log hz.ne').const_mul c).add_const d
      have hmul := (hd1.mul hd2).deriv
      change deriv ((fun w : ℝ ↦ w ^ (m + 1)) * (fun w : ℝ ↦ c * Real.log w + d)) z = _
      rw [hmul]
      dsimp only [logPolyAux]
      have hz_pow : z ^ (m + 1) * (c * z⁻¹) = z ^ m * c := by
        rw [pow_succ]
        field_simp [hz.ne']
      linarith [hz_pow]
    have hev : iteratedDeriv (m + 1) (deriv (logPolyAux (m + 1) c d)) x =
        iteratedDeriv (m + 1)
          (logPolyAux m (((m + 1 : ℕ) : ℝ) * c) (((m + 1 : ℕ) : ℝ) * d + c)) x := by
      refine Filter.EventuallyEq.iteratedDeriv_eq (m + 1) ?_
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact hderiv_pos z hz
    rw [hev, ih (((m + 1 : ℕ) : ℝ) * c) (((m + 1 : ℕ) : ℝ) * d + c) hx,
      Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo {ε : ℝ} {f : ℝ → ℝ} (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n f (Set.Ico 0 ε)) (iteratedDeriv n f) (Set.Ioo 0 ε) := by
  induction n with
  | zero => intro _ _; simp
  | succ m ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hx_nhds : Set.Ico 0 ε ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Ico_self
    rw [derivWithin_of_mem_nhds hx_nhds]
    have hev : iteratedDerivWithin m f (Set.Ico 0 ε) =ᶠ[𝓝 x] iteratedDeriv m f :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ ih hz)
    exact hev.deriv_eq

private lemma K_succ_eq_zero_of_contDiffOn {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K)
    (hs : ∀ m : ℤ, ContDiffOn ℝ ∞ (H m) (Set.Ico 0 ε)) {k : ℤ}
    (hk : ∀ x ∈ Set.Ioo 0 ε, K k x = 0) :
    ∀ x ∈ Set.Ioo 0 ε, K (k + 1) x = 0 := by
  have hK_diff : DifferentiableOn ℝ (K (k + 1)) (Set.Ioo 0 ε) :=
    fun x hx ↦ (h.differentiableAt_K (k + 1) hx).differentiableWithinAt
  have hK_deriv : Set.EqOn (deriv (K (k + 1))) 0 (Set.Ioo 0 ε) := by
    intro x hx
    have h1 := h.mul_deriv_K k hx
    rw [hk x hx] at h1
    exact (mul_eq_zero.mp h1).resolve_left hx.1.ne'
  obtain ⟨c, hc⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hK_diff hK_deriv
  suffices hc0 : c = 0 by
    intro x hx
    rw [hc x hx, hc0]
  by_contra hc_ne
  have hH_succ : ∀ x ∈ Set.Ioo 0 ε, H (k + 1) x = c * x ^ (-y) := by
    intro x hx
    have h1 := h.K_eq_rpow_mul_H (k + 1) hx
    rw [hc x hx] at h1
    calc
      H (k + 1) x = x ^ (-y) * (x ^ y * H (k + 1) x) := by
        rw [← mul_assoc, ← Real.rpow_add hx.1, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = c * x ^ (-y) := by rw [← h1, mul_comm]
  by_cases hnat : ∃ N : ℕ, -y = (N : ℝ)
  · obtain ⟨N, hNy⟩ := hnat
    have hyN : y = -(N : ℝ) := by linarith
    have hK2_diff : DifferentiableOn ℝ (K (k + 2)) (Set.Ioo 0 ε) :=
      fun x hx ↦ (h.differentiableAt_K (k + 2) hx).differentiableWithinAt
    have hlog_diff : DifferentiableOn ℝ (fun x : ℝ ↦ c * Real.log x) (Set.Ioo 0 ε) :=
      fun x hx ↦ ((Real.differentiableAt_log hx.1.ne').const_mul c).differentiableWithinAt
    have hderiv_eq : Set.EqOn (deriv (K (k + 2))) (deriv (fun x : ℝ ↦ c * Real.log x))
        (Set.Ioo 0 ε) := by
      intro x hx
      have h1 := h.mul_deriv_K (k + 1) hx
      have hk2 : k + 1 + 1 = k + 2 := by ring
      rw [hc x hx, hk2] at h1
      have hdlog : deriv (fun z : ℝ ↦ c * Real.log z) x = c * x⁻¹ :=
        ((Real.hasDerivAt_log hx.1.ne').const_mul c).deriv
      rw [hdlog]
      apply mul_left_cancel₀ hx.1.ne'
      rw [h1]
      field_simp [hx.1.ne']
    obtain ⟨d, hd⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
      hK2_diff hlog_diff hderiv_eq
    have hH2_eq : ∀ x ∈ Set.Ioo 0 ε, H (k + 2) x = logPolyAux N c d x := by
      intro x hx
      have h1 := h.K_eq_rpow_mul_H (k + 2) hx
      have h2 : K (k + 2) x = c * Real.log x + d := hd hx
      rw [h2, hyN] at h1
      calc
        H (k + 2) x = x ^ (N : ℝ) * (x ^ (-(N : ℝ)) * H (k + 2) x) := by
          rw [← mul_assoc, ← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = logPolyAux N c d x := by
          rw [← h1, Real.rpow_natCast]
          rfl
    have hcont : ContinuousOn (iteratedDerivWithin (N + 1) (H (k + 2)) (Set.Ico 0 ε))
        (Set.Ico 0 ε) :=
      (hs (k + 2)).continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Ico 0 ε)
    have htend : Tendsto (iteratedDerivWithin (N + 1) (H (k + 2)) (Set.Ico 0 ε))
        (𝓝[Set.Ioo 0 ε] 0)
        (𝓝 (iteratedDerivWithin (N + 1) (H (k + 2)) (Set.Ico 0 ε) 0)) :=
      (hcont 0 ⟨le_rfl, h.eps_pos⟩).mono Set.Ioo_subset_Ico_self
    have htend' : Tendsto (fun x : ℝ ↦ ((N.factorial : ℝ) * c) * x ^ (-1 : ℝ))
        (𝓝[Set.Ioo 0 ε] 0)
        (𝓝 (iteratedDerivWithin (N + 1) (H (k + 2)) (Set.Ico 0 ε) 0)) := by
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo (N + 1) hx]
      have hev : iteratedDeriv (N + 1) (H (k + 2)) x =
          iteratedDeriv (N + 1) (logPolyAux N c d) x :=
        Filter.EventuallyEq.iteratedDeriv_eq (N + 1)
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hH2_eq z hz))
      rw [hev, iteratedDeriv_logPolyAux N c d hx.1, Real.rpow_neg_one, div_eq_mul_inv]
    have hzero := eq_zero_of_tendsto_mul_rpow_neg h.eps_pos (by norm_num : (-1 : ℝ) < 0) htend'
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) hc_ne hzero
  · push Not at hnat
    obtain ⟨n, hn⟩ := exists_nat_gt (-y)
    have hcont : ContinuousOn (iteratedDerivWithin n (H (k + 1)) (Set.Ico 0 ε)) (Set.Ico 0 ε) :=
      (hs (k + 1)).continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Ico 0 ε)
    have htend : Tendsto (iteratedDerivWithin n (H (k + 1)) (Set.Ico 0 ε))
        (𝓝[Set.Ioo 0 ε] 0)
        (𝓝 (iteratedDerivWithin n (H (k + 1)) (Set.Ico 0 ε) 0)) :=
      (hcont 0 ⟨le_rfl, h.eps_pos⟩).mono Set.Ioo_subset_Ico_self
    let P : ℝ := c * ∏ j ∈ Finset.range n, (-y - (j : ℝ))
    have htend' : Tendsto (fun x : ℝ ↦ P * x ^ (-y - (n : ℝ)))
        (𝓝[Set.Ioo 0 ε] 0)
        (𝓝 (iteratedDerivWithin n (H (k + 1)) (Set.Ico 0 ε) 0)) := by
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo n hx]
      have hev : iteratedDeriv n (H (k + 1)) x =
          iteratedDeriv n (fun z : ℝ ↦ c * z ^ (-y)) x :=
        Filter.EventuallyEq.iteratedDeriv_eq n
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hH_succ z hz))
      rw [hev, iteratedDeriv_const_mul_field, iteratedDeriv_rpow_pos (-y) n hx.1, mul_assoc]
    have hP0 : P = 0 :=
      eq_zero_of_tendsto_mul_rpow_neg h.eps_pos (by linarith : -y - (n : ℝ) < 0) htend'
    have hP_ne : P ≠ 0 :=
      mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hnat j))
    exact hP_ne hP0

/-- **Uniqueness from a single generator $K_{k_0}$ under right-neighborhood $C^\infty$
smoothness**: for *every* $y \in \mathbb{R}$, if two quatuors on $[0, \varepsilon)$ and
$[0, \eta)$ satisfy `ContDiffOn ℝ ∞ (Hᵢ k) (Set.Ico 0 ε)` for all $k \in \mathbb{Z}$ and agree on
$K_{k_0}$ across $(0, \varepsilon)$, then they agree at every index $k \in \mathbb{Z}$ on $K_k$
across $(0, \varepsilon)$, $H_k$ across $[0, \varepsilon)$, $G_k$ across $[0, \eta)$, and $F_k$
across $(0, \eta)$. -/
theorem IsQuatuorOn.eqOn_of_eqOn_gen_of_contDiffOn {y ε η : ℝ}
    {F₁ G₁ H₁ K₁ F₂ G₂ H₂ K₂ : ℤ → ℝ → ℝ}
    (h₁ : IsQuatuorOn y ε η F₁ G₁ H₁ K₁) (h₂ : IsQuatuorOn y ε η F₂ G₂ H₂ K₂)
    (hs₁ : ∀ k : ℤ, ContDiffOn ℝ ∞ (H₁ k) (Set.Ico 0 ε))
    (hs₂ : ∀ k : ℤ, ContDiffOn ℝ ∞ (H₂ k) (Set.Ico 0 ε))
    {k₀ : ℤ} (hgen : Set.EqOn (K₁ k₀) (K₂ k₀) (Set.Ioo 0 ε)) (k : ℤ) :
    Set.EqOn (K₁ k) (K₂ k) (Set.Ioo 0 ε) ∧
      Set.EqOn (H₁ k) (H₂ k) (Set.Ico 0 ε) ∧
      Set.EqOn (G₁ k) (G₂ k) (Set.Ico 0 η) ∧
      Set.EqOn (F₁ k) (F₂ k) (Set.Ioo 0 η) :=
  eqOn_of_K_succ_zero_step h₁ h₂
    (fun _ hm ↦ K_succ_eq_zero_of_contDiffOn (h₁.sub h₂) (fun j ↦ (hs₁ j).sub (hs₂ j)) hm)
    hgen k

end Uniqueness

end Real

end Papers.arxiv_2103_13307
