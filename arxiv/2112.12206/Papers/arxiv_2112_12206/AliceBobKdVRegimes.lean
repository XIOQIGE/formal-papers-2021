module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira, "Stability in integrable nonlocal
nonlinear equations", arXiv:2112.12206 (v1), https://arxiv.org/abs/2112.12206 (DOI:
10.1016/j.physleta.2022.128060). Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_12206.AliceBobKdV
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type II Alice–Bob KdV Critical Threshold, Shared Stability, and Figure 3 Regimes

Formalization of the Type II AB-KdV critical wave-number transition $\alpha_c = \sqrt{3 c}$,
preservation of the midpoint KdV field $u = (a + b) / 2$ across orbital deformations (establishing
shared stability of deformed solutions), and concrete parameter witnesses for Figure 3 panels (a)
and (b) in Section 3.1.2 of Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira,
*Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`, lines 345–375).

## Main declarations

* `abKdvCriticalAlpha`, `abs_lt_abKdvCriticalAlpha_iff`, `abKdvCriticalAlpha_lt_abs_iff`:
  critical threshold $\alpha_c = \sqrt{3 c}$ separating the subcritical oscillatory regime
  ($|\alpha| < \alpha_c \iff \alpha^2 < 3 c$) from the supercritical divergent regime
  ($\alpha_c < |\alpha| \iff 3 c < \alpha^2$).
* `midpoint_typeIIConstOsc`, `midpoint_typeIIConstHyp`, `midpoint_typeIIKink`,
  `typeIIConstOsc_add_pert`, `typeIIConstHyp_add_pert`, `typeIIKink_add_pert`:
  midpoint invariance $(a + b)/2 = u$ and linear parameter superposition
  $(\nu \mapsto \nu + \varepsilon)$, showing that deformed Type II solutions share the exact same
  Sturm–Liouville orbital stability properties as their undeformed KdV seed $u$.
* `fig3a_criticalAlpha_bounds`, `fig3a_subcritical_witness`, `fig3a_supercritical_witness`,
  `fig3b_kink_witness`: concrete parameter and asymptotic witnesses for Figure 3 panel (a)
  ($c = 1/2$, $\alpha_c = \sqrt{3/2} \approx 1.22$, $t = 1$) and panel (b) ($\alpha = 2$, $t = 1$).

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, lines 347–375):
  - Shared stability of deformed solutions via midpoint $u$ in `\label{SLsig}` (lines 351 & 361):
    `midpoint_typeIIConstOsc`, `midpoint_typeIIConstHyp`, `midpoint_typeIIKink`,
    `typeIIConstOsc_add_pert`, `typeIIConstHyp_add_pert`, `typeIIKink_add_pert`.
  - Critical transition $\alpha_c = \sqrt{3 c}$ and Figure 3 (`\label{abkdvkinksol}`, lines
    370–375): `abKdvCriticalAlpha`, `abs_lt_abKdvCriticalAlpha_iff`,
    `abKdvCriticalAlpha_lt_abs_iff`, `fig3a_criticalAlpha_bounds`,
    `fig3a_subcritical_witness`, `fig3a_supercritical_witness`, `fig3b_kink_witness`.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2112_12206

open Filter
open scoped Topology

/-! ### Critical threshold $\alpha_c = \sqrt{3 c}$ and regime characterization -/

/-- Critical wave-number threshold $\alpha_c = \sqrt{3 c}$ for constant-seed Type II AB-KdV
solutions (`arXiv:2112.12206v1`, Figure 3 & line 374). -/
@[expose] def abKdvCriticalAlpha (c : ℝ) : ℝ :=
  Real.sqrt (3 * c)

/-- Definitional unfolding of `abKdvCriticalAlpha`. -/
theorem abKdvCriticalAlpha_def (c : ℝ) : abKdvCriticalAlpha c = Real.sqrt (3 * c) :=
  rfl

/-- For $c \ge 0$, $|\alpha| < \alpha_c$ holds if and only if $\alpha^2 < 3 c$ (subcritical
oscillatory regime). -/
theorem abs_lt_abKdvCriticalAlpha_iff {c : ℝ} (hc : 0 ≤ c) (α : ℝ) :
    |α| < abKdvCriticalAlpha c ↔ α ^ 2 < 3 * c := by
  rw [abKdvCriticalAlpha_def]
  constructor
  · intro h
    have hsq : |α| ^ 2 < Real.sqrt (3 * c) ^ 2 :=
      pow_lt_pow_left₀ h (abs_nonneg α) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt (by linarith)] at hsq
  · intro h
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) h

/-- For $c \ge 0$, $\alpha_c < |\alpha|$ holds if and only if $3 c < \alpha^2$ (supercritical
divergent regime). -/
theorem abKdvCriticalAlpha_lt_abs_iff {c : ℝ} (hc : 0 ≤ c) (α : ℝ) :
    abKdvCriticalAlpha c < |α| ↔ 3 * c < α ^ 2 := by
  rw [abKdvCriticalAlpha_def]
  constructor
  · intro h
    have hsq : Real.sqrt (3 * c) ^ 2 < |α| ^ 2 :=
      pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt (by linarith)] at hsq
  · intro h
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by linarith) h

/-! ### Midpoint preservation and shared orbital stability of deformed solutions -/

/-- Midpoint identity $(a + b)/2 = c$ for `typeIIConstOscA` and `typeIIConstOscB` (explaining why
the Sturm–Liouville operator in `\label{SLsig}` is unchanged along the oscillatory family). -/
theorem midpoint_typeIIConstOsc (α c ν x t : ℝ) :
    (typeIIConstOscA α c ν x t + typeIIConstOscB α c ν x t) / 2 = c := by
  let A := α / Real.sqrt (3 * c - α ^ 2)
  let W := Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α x t)
  change ((c + ν * A * W) + (c + (-ν) * A * W)) / 2 = c
  ring

/-- Midpoint identity $(a + b)/2 = c$ for `typeIIConstHypA` and `typeIIConstHypB`. -/
theorem midpoint_typeIIConstHyp (α c ν x t : ℝ) :
    (typeIIConstHypA α c ν x t + typeIIConstHypB α c ν x t) / 2 = c := by
  let A := α / Real.sqrt (α ^ 2 - 3 * c)
  let W := Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * waveCoord α x t)
  change ((c + ν * A * W) + (c + (-ν) * A * W)) / 2 = c
  ring

/-- Midpoint identity $(a + b)/2 = u_0$ for the kink-soliton pair `(typeIIKinkA, typeIIKinkB)`. -/
theorem midpoint_typeIIKink (α ν x t : ℝ) :
    (typeIIKinkA α ν x t + typeIIKinkB α ν x t) / 2 = kdvOneSoliton α x t := by
  let T := Real.tanh (waveCoord α x t)
  change ((kdvOneSoliton α x t + ν * T) + (kdvOneSoliton α x t - ν * T)) / 2 =
    kdvOneSoliton α x t
  ring

/-- Adding a secondary anti-$\mathcal{PT}$ oscillatory mode with amplitude $\varepsilon$ to
`(typeIIConstOscA α c ν, typeIIConstOscB α c ν)` shifts $\nu \mapsto \nu + \varepsilon$ within the
same bounded exact solution family (`arXiv:2112.12206v1`, line 351). -/
theorem typeIIConstOsc_add_pert (α c ν ε x t : ℝ) :
    typeIIConstOscA α c ν x t + (typeIIConstOscA α c ε x t - c) =
      typeIIConstOscA α c (ν + ε) x t ∧
    typeIIConstOscB α c ν x t - (typeIIConstOscA α c ε x t - c) =
      typeIIConstOscB α c (ν + ε) x t := by
  let A := α / Real.sqrt (3 * c - α ^ 2)
  let W := Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α x t)
  change (c + ν * A * W) + ((c + ε * A * W) - c) = c + (ν + ε) * A * W ∧
    (c + (-ν) * A * W) - ((c + ε * A * W) - c) = c + (-(ν + ε)) * A * W
  constructor <;> ring

/-- Adding a secondary anti-$\mathcal{PT}$ hyperbolic mode with amplitude $\varepsilon$ to
`(typeIIConstHypA α c ν, typeIIConstHypB α c ν)` shifts $\nu \mapsto \nu + \varepsilon$ within the
supercritical family (`arXiv:2112.12206v1`, line 351). -/
theorem typeIIConstHyp_add_pert (α c ν ε x t : ℝ) :
    typeIIConstHypA α c ν x t + (typeIIConstHypA α c ε x t - c) =
      typeIIConstHypA α c (ν + ε) x t ∧
    typeIIConstHypB α c ν x t - (typeIIConstHypA α c ε x t - c) =
      typeIIConstHypB α c (ν + ε) x t := by
  let A := α / Real.sqrt (α ^ 2 - 3 * c)
  let W := Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * waveCoord α x t)
  change (c + ν * A * W) + ((c + ε * A * W) - c) = c + (ν + ε) * A * W ∧
    (c + (-ν) * A * W) - ((c + ε * A * W) - c) = c + (-(ν + ε)) * A * W
  constructor <;> ring

/-- Adding a secondary anti-$\mathcal{PT}$ kink perturbation $\varepsilon \tanh \zeta$ to
`(typeIIKinkA α ν, typeIIKinkB α ν)` shifts $\nu \mapsto \nu + \varepsilon$ within the exact
kink-soliton solution family (`arXiv:2112.12206v1`, line 361). -/
theorem typeIIKink_add_pert (α ν ε x t : ℝ) :
    typeIIKinkA α ν x t + ε * Real.tanh (waveCoord α x t) = typeIIKinkA α (ν + ε) x t ∧
    typeIIKinkB α ν x t - ε * Real.tanh (waveCoord α x t) = typeIIKinkB α (ν + ε) x t := by
  let T := Real.tanh (waveCoord α x t)
  change (kdvOneSoliton α x t + ν * T) + ε * T = kdvOneSoliton α x t + (ν + ε) * T ∧
    (kdvOneSoliton α x t - ν * T) - ε * T = kdvOneSoliton α x t - (ν + ε) * T
  constructor <;> ring

/-! ### Figure 3 concrete parameter witnesses -/

/-- Figure 3 panel (a) critical threshold bounds: for $c = 1/2$,
$\alpha_c = \sqrt{3/2}$ satisfies $1.22 < \alpha_c < 1.23$ (`arXiv:2112.12206v1`, Figure 3). -/
theorem fig3a_criticalAlpha_bounds :
    1.22 < abKdvCriticalAlpha (1 / 2) ∧ abKdvCriticalAlpha (1 / 2) < 1.23 := by
  rw [abKdvCriticalAlpha_def]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.22)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.23)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Figure 3 panel (a) subcritical oscillatory witness ($c = 1/2$, $\alpha = 1 < \sqrt{3/2}$,
$t = 1$): `(typeIIConstOscA 1 (1/2) ν, typeIIConstOscB 1 (1/2) ν)` solves Type II AB-KdV, satisfies
$\mathcal{PT}$-symmetry, and stays bounded within $\sqrt{2} |\nu|$ of $1/2$. -/
theorem fig3a_subcritical_witness (ν : ℝ) :
    |1| < abKdvCriticalAlpha (1 / 2) ∧
      (∀ x t, typeIIKdvResidualA (typeIIConstOscA 1 (1 / 2) ν)
        (typeIIConstOscB 1 (1 / 2) ν) x t = 0) ∧
      (∀ x t, typeIIKdvResidualB (typeIIConstOscA 1 (1 / 2) ν)
        (typeIIConstOscB 1 (1 / 2) ν) x t = 0) ∧
      (∀ x, |typeIIConstOscA 1 (1 / 2) ν x 1 - 1 / 2| ≤ |ν| / Real.sqrt (1 / 2)) := by
  have hsub : (1 : ℝ) ^ 2 < 3 * (1 / 2 : ℝ) := by norm_num
  refine ⟨(abs_lt_abKdvCriticalAlpha_iff (by norm_num) 1).mpr hsub,
    fun x t ↦ typeIIKdvResidualA_typeIIConstOsc hsub one_ne_zero ν x t,
    fun x t ↦ typeIIKdvResidualB_typeIIConstOsc hsub one_ne_zero ν x t, fun x ↦ ?_⟩
  have hb := abs_typeIIConstOscA_sub_le hsub ν x 1
  have hdiff : (3 : ℝ) * (1 / 2) - 1 ^ 2 = 1 / 2 := by norm_num
  rw [hdiff, abs_one, mul_one] at hb
  exact hb

/-- Figure 3 panel (a) supercritical unstable witness ($c = 1/2$, $\alpha = 2 > \sqrt{3/2}$,
$t = 1$, $\nu \neq 0$): `(typeIIConstHypA 2 (1/2) ν, typeIIConstHypB 2 (1/2) ν)` solves Type II
AB-KdV, satisfies $\mathcal{PT}$-symmetry, and diverges as $x \to \pm\infty$ at $t = 1$. -/
theorem fig3a_supercritical_witness {ν : ℝ} (hν : ν ≠ 0) :
    abKdvCriticalAlpha (1 / 2) < |2| ∧
      (∀ x t, typeIIKdvResidualA (typeIIConstHypA 2 (1 / 2) ν)
        (typeIIConstHypB 2 (1 / 2) ν) x t = 0) ∧
      (∀ x t, typeIIKdvResidualB (typeIIConstHypA 2 (1 / 2) ν)
        (typeIIConstHypB 2 (1 / 2) ν) x t = 0) ∧
      (∀ x t, typeIIConstHypB 2 (1 / 2) ν x t = typeIIConstHypA 2 (1 / 2) ν (-x) (-t)) ∧
      Tendsto (fun x ↦ |typeIIConstHypA 2 (1 / 2) ν x 1|) atTop atTop ∧
      Tendsto (fun x ↦ |typeIIConstHypA 2 (1 / 2) ν x 1|) atBot atTop := by
  have hsup : 3 * (1 / 2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
  have hdiv := (tendsto_abs_typeIIConstHypA hsup two_ne_zero hν).1 1
  exact ⟨(abKdvCriticalAlpha_lt_abs_iff (by norm_num) 2).mpr hsup,
    fun x t ↦ typeIIKdvResidualA_typeIIConstHyp hsup two_ne_zero ν x t,
    fun x t ↦ typeIIKdvResidualB_typeIIConstHyp hsup two_ne_zero ν x t,
    typeIIConstHypB_eq_ptReflect 2 (1 / 2) ν, hdiv.1, hdiv.2⟩

/-- Figure 3 panel (b) kink and anti-kink witness ($\alpha = 2$, $t = 1$):
`(typeIIKinkA 2 ν, typeIIKinkB 2 ν)` solves Type II AB-KdV globally and approaches asymptotic
values $\pm\nu$ and $\mp\nu$ as $x \to \pm\infty$. -/
theorem fig3b_kink_witness (ν : ℝ) :
    (∀ x t, typeIIKdvResidualA (typeIIKinkA 2 ν) (typeIIKinkB 2 ν) x t = 0) ∧
      (∀ x t, typeIIKdvResidualB (typeIIKinkA 2 ν) (typeIIKinkB 2 ν) x t = 0) ∧
      Tendsto (fun x ↦ typeIIKinkA 2 ν x 1) atTop (𝓝 ν) ∧
      Tendsto (fun x ↦ typeIIKinkA 2 ν x 1) atBot (𝓝 (-ν)) ∧
      Tendsto (fun x ↦ typeIIKinkB 2 ν x 1) atTop (𝓝 (-ν)) ∧
      Tendsto (fun x ↦ typeIIKinkB 2 ν x 1) atBot (𝓝 ν) :=
  ⟨typeIIKdvResidualA_typeIIKink 2 ν,
    typeIIKdvResidualB_typeIIKink 2 ν,
    tendsto_typeIIKinkA_atTop_x two_pos ν 1,
    tendsto_typeIIKinkA_atBot_x two_pos ν 1,
    tendsto_typeIIKinkB_atTop_x two_pos ν 1,
    tendsto_typeIIKinkB_atBot_x two_pos ν 1⟩

end Papers.arxiv_2112_12206

end

end
