module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2102_13083.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Loss Function Examples (Conditions C1 and C3)

This module formalizes all nine loss-profile families `(i)`–`(ix)` from Sections 2.1, 2.3.1,
and 3.1 of Hobbad, Marchand, and Ouassou (`arXiv:2102.13083`), verifying Condition **C1**
(`IsAdditiveLossFn`) for `(i)`–`(vii)` (and `2Φ(t) - 1`), Condition **C3**
(`IsCompositeLossFn`) for `(i)`–`(ix)`, and the Section 2.1 formalization counterexample
(`(1 + t / γ) ^ β ≠ 0` at `t = 0`, repaired as `(1 + t / γ) ^ β - 1`).

## Main declarations

- `Papers.arxiv_2102_13083.isAdditiveLossFn_one_sub_exp`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_one_sub_exp`: example `(i)` $1 - e^{-\alpha t}$
  ($\alpha > 0$).
- `Papers.arxiv_2102_13083.isAdditiveLossFn_log_one_add`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_log_one_add`: example `(ii)` $\log(1 + t)$.
- `Papers.arxiv_2102_13083.not_isAdditiveLossFn_one_add_div_rpow`,
  `Papers.arxiv_2102_13083.isAdditiveLossFn_one_add_div_rpow_sub_one`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_one_add_div_rpow_sub_one`: example `(iii)`
  $(1 + t / \gamma)^\beta - 1$ ($\gamma > 0$, $\beta \in (0, 1)$), plus disproof of unsubtracted
  $(1 + t / \gamma)^\beta$.
- `Papers.arxiv_2102_13083.isAdditiveLossFn_linear_rational`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_linear_rational`: example `(iv)` $r^2 t / (r t + 1)$
  ($r > 0$).
- `Papers.arxiv_2102_13083.isAdditiveLossFn_arctan`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_arctan`: example `(v)` $\arctan t$.
- `Papers.arxiv_2102_13083.isAdditiveLossFn_tanh`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_tanh`: example `(vi)` $\tanh t$.
- `Papers.arxiv_2102_13083.isAdditiveLossFn_of_antitone_density`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_of_antitone_density`,
  `Papers.arxiv_2102_13083.isAdditiveLossFn_of_antitone_density_Ici`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_of_antitone_density_Ici`,
  `Papers.arxiv_2102_13083.isAdditiveLossFn_cdf_exponential`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_cdf_exponential`: example `(vii)` CDF $G(t)$
  with nonincreasing positive density $g$ on $[0, \infty)$ (including one-sided regularity at `0`
  and the canonical exponential CDF `ProbabilityTheory.cdf (expMeasure r)`).
- `Papers.arxiv_2102_13083.isAdditiveLossFn_two_mul_cdf_gaussian_sub_one`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_two_mul_cdf_gaussian_sub_one`: explicit $2\Phi(t) -
  1$
  instance of `(vii)` from Sections 2.3.1 and 3.2.1.
- `Papers.arxiv_2102_13083.isCompositeLossFn_two_mul_cdf_sqrt_sub_one`,
  `Papers.arxiv_2102_13083.isCompositeLossFn_two_mul_cdf_gaussian_sqrt_sub_one`: example `(ix)`
  $2 Q(\sqrt{t}) - 1$ and its standard normal specialization.

## Source correspondence

- `manuscrit.tex`: Section 2.1 lines 150–152, Section 2.3.1
  lines 336–339, Section 3.1 lines 383–385.

## Formalization notes

- Section 2.1 line 151 prints `(1 + t / γ)^β` for example `(iii)`, which evaluates to `1 ≠ 0` at
  `t = 0`; `not_isAdditiveLossFn_one_add_div_rpow` disproves the printed formula, while
  `isAdditiveLossFn_one_add_div_rpow_sub_one` verifies the repaired `(1 + t / γ)^β - 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section LossProfileHelpers

/-- Helper builder for `IsAdditiveLossFn` from differentiability on `[0, ∞)` with `ρ 0 = 0`,
`deriv ρ` positive at `0` and on `(0, ∞)`, and `deriv ρ` antitone on `(0, ∞)`. -/
private lemma isAdditiveLossFn_of_deriv_antitone {ρ : ℝ → ℝ} (h0 : ρ 0 = 0)
    (hdiff : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ ρ t) (hd0 : 0 < deriv ρ 0)
    (hd_pos : ∀ t > 0, 0 < deriv ρ t) (hd_anti : AntitoneOn (deriv ρ) (Set.Ioi 0)) :
    IsAdditiveLossFn ρ := by
  have hcont_Ici : ContinuousOn ρ (Set.Ici 0) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hdiff_Ioi : DifferentiableOn ℝ ρ (Set.Ioi 0) :=
    fun t ht ↦ (hdiff t (mem_Ioi.mp ht).le).differentiableWithinAt
  have hconc : ConcaveOn ℝ (Set.Ici 0) ρ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont_Ici ?_ ?_
    · rw [interior_Ici]; exact hdiff_Ioi
    · rw [interior_Ici]; exact hd_anti
  have hhd0 : HasDerivWithinAt ρ (deriv ρ 0) (Set.Ici 0) 0 :=
    (hdiff 0 le_rfl).hasDerivAt.hasDerivWithinAt
  have hdv : derivWithin ρ (Set.Ici 0) 0 = deriv ρ 0 := hhd0.derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨h0, hconc, hdiff_Ioi, hdv.symm ▸ hhd0, hdv ▸ hd0, hd_pos⟩

/-- Specialization of `isAdditiveLossFn_of_deriv_antitone` from an explicit derivative `ρ'` that is
positive and antitone on `[0, ∞)`. -/
private lemma isAdditiveLossFn_of_hasDerivAt {ρ ρ' : ℝ → ℝ} (h0 : ρ 0 = 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ'_pos : ∀ t ≥ 0, 0 < ρ' t)
    (hρ'_anti : AntitoneOn ρ' (Set.Ici 0)) : IsAdditiveLossFn ρ := by
  have hdiff : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ ρ t :=
    fun t ht ↦ (hderiv t ht).differentiableAt
  have hd_eq : ∀ t ≥ 0, deriv ρ t = ρ' t := fun t ht ↦ (hderiv t ht).deriv
  have hd_pos0 : 0 < deriv ρ 0 := by rw [hd_eq 0 le_rfl]; exact hρ'_pos 0 le_rfl
  have hd_pos : ∀ t > 0, 0 < deriv ρ t := fun t ht ↦ by
    rw [hd_eq t ht.le]; exact hρ'_pos t ht.le
  have hd_anti : AntitoneOn (deriv ρ) (Set.Ioi 0) := by
    intro x hx y hy hxy
    rw [hd_eq x (mem_Ioi.mp hx).le, hd_eq y (mem_Ioi.mp hy).le]
    exact hρ'_anti (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy
  exact isAdditiveLossFn_of_deriv_antitone h0 hdiff hd_pos0 hd_pos hd_anti

/-- Helper builder for `IsCompositeLossFn` from continuity on `[0, ∞)`, `C^2` regularity on
`(0, ∞)`, and a positive antitone derivative `ρ'` on `(0, ∞)`. -/
private lemma isCompositeLossFn_of_hasDerivAt {ρ ρ' : ℝ → ℝ} (h0 : ρ 0 = 0)
    (hcont : ContinuousOn ρ (Set.Ici 0)) (hc2 : ContDiffOn ℝ 2 ρ (Set.Ioi 0))
    (hderiv : ∀ t > 0, HasDerivAt ρ (ρ' t) t) (hρ'_pos : ∀ t > 0, 0 < ρ' t)
    (hρ'_anti : AntitoneOn ρ' (Set.Ioi 0)) : IsCompositeLossFn ρ := by
  have hd_eq : ∀ t > 0, deriv ρ t = ρ' t := fun t ht ↦ (hderiv t ht).deriv
  have hconc : ConcaveOn ℝ (Set.Ici 0) ρ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hderiv t (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx y hy hxy
      rw [hd_eq x hx, hd_eq y hy]
      exact hρ'_anti hx hy hxy
  refine ⟨h0, hcont, hc2, fun t ht ↦ by rw [hd_eq t ht]; exact hρ'_pos t ht, hconc⟩

end LossProfileHelpers

/-! ### Examples (i)–(ix) from Sections 2.1, 2.3.1, and 3.1 -/

section ExamplesItoVI

/-- **Example (i) (`manuscrit.tex` line 150)**: $\rho(t) = 1 - e^{-\alpha t}$ ($\alpha > 0$)
satisfies Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_one_sub_exp {α : ℝ} (hα : 0 < α) :
    IsAdditiveLossFn (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) := by
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ α * Real.exp (-(α * t)))
    (by simp) (fun t _ ↦ ?_) (fun t _ ↦ by positivity) ?_
  · have hlin : HasDerivAt (fun x : ℝ ↦ -(α * x)) (-α) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      convert h1 using 1; ext x; ring
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
    have h3 : (fun x : ℝ ↦ 1 - Real.exp (-(α * x))) =
        (fun _ : ℝ ↦ (1 : ℝ)) - fun x ↦ Real.exp (-(α * x)) := rfl
    rw [h3]
    convert h2 using 1
    ring
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hα.le))) hα.le

/-- **Example (i) under C3**: $1 - e^{-\alpha t}$ ($\alpha > 0$) satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_one_sub_exp {α : ℝ} (hα : 0 < α) :
    IsCompositeLossFn (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) :=
  (isAdditiveLossFn_one_sub_exp hα).isCompositeLossFn (by fun_prop)

/-- **Example (ii) (`manuscrit.tex` line 151)**: $\rho(t) = \log(1 + t)$ satisfies Condition **C1**
(`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_log_one_add :
    IsAdditiveLossFn (fun t : ℝ ↦ Real.log (1 + t)) := by
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ (1 + t)⁻¹)
    (by simp) (fun t ht ↦ ?_) (fun t ht ↦ inv_pos.mpr (by linarith [show 0 ≤ t from ht])) ?_
  · have hpos : (1 + t : ℝ) ≠ 0 := by linarith [show 0 ≤ t from ht]
    simpa using ((hasDerivAt_id t).const_add 1).log hpos
  · intro x hx y _ hxy
    exact inv_anti₀ (by linarith [mem_Ici.mp hx]) (by linarith)

/-- **Example (ii) under C3**: $\log(1 + t)$ satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_log_one_add :
    IsCompositeLossFn (fun t : ℝ ↦ Real.log (1 + t)) :=
  isAdditiveLossFn_log_one_add.isCompositeLossFn
    (ContDiffOn.log (contDiff_const.add contDiff_id).contDiffOn
      fun t ht ↦ by linarith [mem_Ioi.mp ht])

/-- **Section 2.1 Formalization Counterexample (`manuscrit.tex` line 151)**: the printed formula
$\rho(t) = (1 + t / \gamma)^\beta$ evaluates to `1 ≠ 0` at `t = 0` and fails `IsAdditiveLossFn`.
-/
theorem not_isAdditiveLossFn_one_add_div_rpow (γ β : ℝ) :
    ¬ IsAdditiveLossFn (fun t : ℝ ↦ (1 + t / γ) ^ β) := by
  intro h
  have h0 := h.zero
  simp only [zero_div, add_zero, Real.one_rpow] at h0
  norm_num at h0

/-- **Example (iii) (repaired, `manuscrit.tex` line 151)**:
$\rho(t) = (1 + t / \gamma)^\beta - 1$ with $\gamma > 0$ and $\beta \in (0, 1)$ satisfies
Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_one_add_div_rpow_sub_one {γ β : ℝ} (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsAdditiveLossFn (fun t : ℝ ↦ (1 + t / γ) ^ β - 1) := by
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ (β / γ) * (1 + t / γ) ^ (β - 1))
    (by simp) (fun t ht ↦ ?_) ?_ ?_
  · have hpos : 0 < 1 + t / γ := by have : 0 ≤ t := ht; positivity
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x / γ) (1 / γ) t := by
      simpa using ((hasDerivAt_id t).div_const γ).const_add 1
    have hpow := (hinner.rpow_const (p := β) (Or.inl hpos.ne')).sub_const (1 : ℝ)
    refine hpow.congr_deriv ?_
    ring
  · intro t ht
    have hpos : 0 < 1 + t / γ := by have : 0 ≤ t := ht; positivity
    exact mul_pos (div_pos hβ0 hγ) (Real.rpow_pos_of_pos hpos _)
  · intro x hx y _ hxy
    have hxpos : 0 < 1 + x / γ := by have : 0 ≤ x := hx; positivity
    have hle : 1 + x / γ ≤ 1 + y / γ := by gcongr
    have hexp : β - 1 ≤ 0 := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hβ0 hγ).le
    rw [← neg_neg (β - 1), Real.rpow_neg hxpos.le, Real.rpow_neg (hxpos.trans_le hle).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hxpos _)
      (Real.rpow_le_rpow hxpos.le hle (neg_nonneg.mpr hexp))

/-- **Example (iii) under C3 (repaired)**: $(1 + t / \gamma)^\beta - 1$ ($\gamma > 0$,
$\beta \in (0, 1)$) satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_one_add_div_rpow_sub_one {γ β : ℝ} (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsCompositeLossFn (fun t : ℝ ↦ (1 + t / γ) ^ β - 1) := by
  refine (isAdditiveLossFn_one_add_div_rpow_sub_one hγ hβ0 hβ1).isCompositeLossFn ?_
  have hc : ContDiffOn ℝ 2 (fun t : ℝ ↦ (1 + t / γ) ^ β) (Set.Ioi 0) :=
    fun t ht ↦ ((Real.contDiffAt_rpow_const_of_ne
      (by have : 0 < t := ht; positivity : (1 + t / γ) ≠ 0)).comp t
      ((contDiff_const.add (contDiff_id.div_const γ)).contDiffAt)).contDiffWithinAt
  exact hc.sub contDiffOn_const

/-- **Example (iv) (`manuscrit.tex` line 151)**: $\rho(t) = r^2 t / (r t + 1)$ ($r > 0$)
satisfies Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_linear_rational {r : ℝ} (hr : 0 < r) :
    IsAdditiveLossFn (fun t : ℝ ↦ r ^ 2 * t / (r * t + 1)) := by
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ r ^ 2 / (r * t + 1) ^ 2)
    (by simp) (fun t ht ↦ ?_) ?_ ?_
  · have hpos : 0 < r * t + 1 := by have : 0 ≤ t := ht; positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ r ^ 2 * x) (r ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (r ^ 2)
    have hden : HasDerivAt (fun x : ℝ ↦ r * x + 1) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_add 1
    refine (hnum.div hden hpos.ne').congr_deriv ?_
    ring
  · intro t ht; have : 0 ≤ t := ht; positivity
  · intro x hx y _ hxy
    have hxpos : 0 < r * x + 1 := by have : 0 ≤ x := hx; positivity
    exact div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hxpos)
      (pow_le_pow_left₀ hxpos.le (by gcongr) 2)

/-- **Example (iv) under C3**: $r^2 t / (r t + 1)$ ($r > 0$) satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_linear_rational {r : ℝ} (hr : 0 < r) :
    IsCompositeLossFn (fun t : ℝ ↦ r ^ 2 * t / (r * t + 1)) := by
  refine (isAdditiveLossFn_linear_rational hr).isCompositeLossFn ?_
  exact (contDiffOn_const.mul contDiffOn_id).div
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
    fun t ht ↦ by have : 0 < t := ht; positivity

/-- **Example (v) (`manuscrit.tex` line 151)**: $\rho(t) = \arctan t$ satisfies Condition **C1**
(`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_arctan : IsAdditiveLossFn Real.arctan := by
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ 1 / (1 + t ^ 2))
    Real.arctan_zero (fun t _ ↦ Real.hasDerivAt_arctan t) (fun t _ ↦ by positivity) ?_
  intro x hx y _ hxy
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by nlinarith [mem_Ici.mp hx])

/-- **Example (v) under C3**: $\arctan t$ satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_arctan : IsCompositeLossFn Real.arctan :=
  isAdditiveLossFn_arctan.isCompositeLossFn Real.contDiff_arctan.contDiffOn

/-- **Example (vi) (`manuscrit.tex` line 151)**: $\rho(t) = \tanh t$ satisfies Condition **C1**
(`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_tanh : IsAdditiveLossFn Real.tanh := by
  have htanh_eq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  have htanh_deriv : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := fun t ↦ by
    rw [htanh_eq]
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
    refine hdiv.congr_deriv ?_
    have hsq : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      have := Real.cosh_sq_sub_sinh_sq t; linarith
    rw [hsq, one_div]
  refine isAdditiveLossFn_of_hasDerivAt (ρ' := fun t ↦ (Real.cosh t ^ 2)⁻¹)
    Real.tanh_zero (fun t _ ↦ htanh_deriv t) (fun t _ ↦ by positivity) ?_
  intro x hx y hy hxy
  have hcosh_le : Real.cosh x ≤ Real.cosh y :=
    Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)]; exact hxy)
  exact inv_anti₀ (sq_pos_of_pos (Real.cosh_pos x))
    (pow_le_pow_left₀ (Real.cosh_pos x).le hcosh_le 2)

/-- **Example (vi) under C3**: $\tanh t$ satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_tanh : IsCompositeLossFn Real.tanh := by
  refine isAdditiveLossFn_tanh.isCompositeLossFn ?_
  rw [show Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.contDiffOn.div Real.contDiff_cosh.contDiffOn
    fun t _ ↦ (Real.cosh_pos t).ne'

end ExamplesItoVI

/-! ### Examples (vii) and (ix): CDF Loss Families and $2 \Phi(t) - 1$ -/

section ExamplesVIIandIX

/-- **Example (vii) (`manuscrit.tex` line 152)**: if `G : ℝ → ℝ` has `G 0 = 0` and positive
antitone derivative `g` on `[0, ∞)` (e.g., the CDF on `(0, ∞)` of a distribution with nonincreasing
positive density `g`), then `G` satisfies Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_of_antitone_density {G g : ℝ → ℝ} (hG0 : G 0 = 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt G (g t) t) (hg_pos : ∀ t ≥ 0, 0 < g t)
    (hg_anti : AntitoneOn g (Set.Ici 0)) : IsAdditiveLossFn G :=
  isAdditiveLossFn_of_hasDerivAt hG0 hderiv hg_pos hg_anti

/-- **Example (vii) under C3 (`manuscrit.tex` lines 152 & 384)**: if `G : ℝ → ℝ` has `G 0 = 0` and
a `C^1` positive antitone derivative `g` on `[0, ∞)` (e.g., the CDF on `(0, ∞)` of a distribution
with `C^1` nonincreasing positive density `g`), then `G` satisfies Condition **C3**
(`IsCompositeLossFn`). -/
theorem isCompositeLossFn_of_antitone_density {G g : ℝ → ℝ} (hG0 : G 0 = 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt G (g t) t) (hg_c1 : ContDiffOn ℝ 1 g (Set.Ioi 0))
    (hg_pos : ∀ t ≥ 0, 0 < g t) (hg_anti : AntitoneOn g (Set.Ici 0)) : IsCompositeLossFn G := by
  refine (isAdditiveLossFn_of_antitone_density hG0 hderiv hg_pos hg_anti).isCompositeLossFn ?_
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hderiv t (mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hg_c1.congr fun t ht ↦ (hderiv t (mem_Ioi.mp ht).le).deriv

/-- **Example (vii) on `[0, ∞)` (`manuscrit.tex` line 152)**: if `G : ℝ → ℝ` has `G 0 = 0`, is
right-continuous at `0`, and has a positive antitone derivative `g` on `(0, ∞)` with `0 < g 0`
and `g` antitone on `[0, ∞)` (such as a CDF vanishing for `t ≤ 0` with nonincreasing positive
density `g`), then `G` satisfies Condition **C1** (`IsAdditiveLossFn`) — right-differentiability
at `0` is deduced from concavity and the Mean Value Theorem. -/
theorem isAdditiveLossFn_of_antitone_density_Ici {G g : ℝ → ℝ} (hG0 : G 0 = 0)
    (hG_cont : ContinuousWithinAt G (Set.Ici 0) 0)
    (hderiv : ∀ t > 0, HasDerivAt G (g t) t) (hg_pos : ∀ t ≥ 0, 0 < g t)
    (hg_anti : AntitoneOn g (Set.Ici 0)) : IsAdditiveLossFn G := by
  have hcont_Ici : ContinuousOn G (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
    · exact hG_cont
    · exact (hderiv t htpos).continuousAt.continuousWithinAt
  have hdiff_Ioi : DifferentiableOn ℝ G (Set.Ioi 0) :=
    fun t ht ↦ (hderiv t (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
  have hd_eq : ∀ t > 0, deriv G t = g t := fun t ht ↦ (hderiv t ht).deriv
  have hconc : ConcaveOn ℝ (Set.Ici 0) G := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont_Ici ?_ ?_
    · rw [interior_Ici]; exact hdiff_Ioi
    · rw [interior_Ici]
      intro x hx y hy hxy
      rw [hd_eq x (mem_Ioi.mp hx), hd_eq y (mem_Ioi.mp hy)]
      exact hg_anti (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy
  have hslope_anti : AntitoneOn (slope G 0) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have h := hconc.neg.secant_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le (mem_Ioi.mp hx).ne' (mem_Ioi.mp hy).ne' hxy
    simp only [Pi.neg_apply, slope_def_field] at h ⊢
    linarith [
      show (-G x - -G 0) / (x - 0) = -((G x - G 0) / (x - 0)) by ring,
      show (-G y - -G 0) / (y - 0) = -((G y - G 0) / (y - 0)) by ring]
  have hmvt : ∀ t > 0, ∃ c ∈ Set.Ioo 0 t, g c = slope G 0 t := fun t ht ↦ by
    have hcont_Icc : ContinuousOn G (Set.Icc 0 t) := hcont_Ici.mono Icc_subset_Ici_self
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope G g ht hcont_Icc
      fun c hc ↦ hderiv c hc.1
    exact ⟨c, hc, by simpa [slope_def_field] using hceq⟩
  have hbdd : BddAbove (slope G 0 '' Set.Ioi 0) := by
    refine ⟨g 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc, hceq⟩ := hmvt t ht
    rw [← hceq]
    exact hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hc.1.le hc.1.le
  let L : ℝ := sSup (slope G 0 '' Set.Ioi 0)
  have htend : Tendsto (slope G 0) (𝓝[>] 0) (𝓝 L) := hslope_anti.tendsto_nhdsGT hbdd
  have hd0 : HasDerivWithinAt G L (Set.Ici 0) 0 :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr htend).Ici_of_Ioi
  have hdv : derivWithin G (Set.Ici 0) 0 = L := hd0.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hL_pos : 0 < L := by
    obtain ⟨c, hc, hceq⟩ := hmvt 1 zero_lt_one
    have hc_pos : 0 < slope G 0 1 := hceq ▸ hg_pos c hc.1.le
    exact hc_pos.trans_le (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  refine ⟨hG0, hconc, hdiff_Ioi, hdv.symm ▸ hd0, hdv ▸ hL_pos, fun t ht ↦ ?_⟩
  rw [hd_eq t ht]; exact hg_pos t ht.le

/-- **Example (vii) under C3 on `[0, ∞)` (`manuscrit.tex` lines 152 & 384)**: if `G : ℝ → ℝ` has
`G 0 = 0`, is right-continuous at `0`, and has a `C^1` positive antitone derivative `g` on `(0, ∞)`
with `0 < g 0` and `g` antitone on `[0, ∞)` (such as a CDF vanishing for `t ≤ 0` with `C^1`
nonincreasing positive density `g`), then `G` satisfies Condition **C3** (`IsCompositeLossFn`). -/
theorem isCompositeLossFn_of_antitone_density_Ici {G g : ℝ → ℝ} (hG0 : G 0 = 0)
    (hG_cont : ContinuousWithinAt G (Set.Ici 0) 0)
    (hderiv : ∀ t > 0, HasDerivAt G (g t) t) (hg_c1 : ContDiffOn ℝ 1 g (Set.Ioi 0))
    (hg_pos : ∀ t ≥ 0, 0 < g t) (hg_anti : AntitoneOn g (Set.Ici 0)) : IsCompositeLossFn G := by
  refine (isAdditiveLossFn_of_antitone_density_Ici hG0 hG_cont hderiv hg_pos
    hg_anti).isCompositeLossFn ?_
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hderiv t (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hg_c1.congr fun t ht ↦ (hderiv t (mem_Ioi.mp ht)).deriv

/-- Concrete **Example (vii)** instance under Condition **C1** (`manuscrit.tex` line 152): the
canonical Mathlib exponential CDF `t ↦ ProbabilityTheory.cdf (expMeasure r) t` (`0 < r`), which
vanishes for `t < 0` and has only a right-derivative at `0`, satisfies `IsAdditiveLossFn`. -/
theorem isAdditiveLossFn_cdf_exponential {r : ℝ} (hr : 0 < r) :
    IsAdditiveLossFn (fun t : ℝ ↦ ProbabilityTheory.cdf (expMeasure r) t) := by
  let G : ℝ → ℝ := fun t ↦ ProbabilityTheory.cdf (expMeasure r) t
  let g : ℝ → ℝ := fun t ↦ r * Real.exp (-(r * t))
  have hG_eq : ∀ t ≥ 0, G t = 1 - Real.exp (-(r * t)) := fun t ht ↦ by
    dsimp [G]
    rw [cdf_expMeasure_eq hr t, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  refine isAdditiveLossFn_of_antitone_density_Ici (g := g) ?_ ?_ ?_ (fun t _ ↦ ?_) ?_
  · simpa [G] using hG_eq 0 le_rfl
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ 1 - Real.exp (-(r * t))) (Set.Ici 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - Real.exp (-(r * t))).continuousWithinAt
    exact hcont.congr (fun t ht ↦ hG_eq t ht) (hG_eq 0 le_rfl)
  · intro t ht
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have hev : G =ᶠ[𝓝 t] fun x : ℝ ↦ 1 - Real.exp (-(r * x)) :=
      Filter.eventually_of_mem hnhds fun x hx ↦ hG_eq x (mem_Ioi.mp hx).le
    have hder : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(r * x))) (g t) t := by
      have h := (hasDerivAt_neg_exp_mul_exp (r := r) (x := t)).const_add (1 : ℝ)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    exact hder.congr_of_eventuallyEq hev
  · dsimp [g]; positivity
  · intro x _ y _ hxy
    dsimp [g]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hr.le))) hr.le

/-- Concrete **Example (vii)** instance under Condition **C3** (`manuscrit.tex` lines 152 & 384):
the canonical Mathlib exponential CDF `t ↦ ProbabilityTheory.cdf (expMeasure r) t` (`0 < r`)
satisfies `IsCompositeLossFn`. -/
theorem isCompositeLossFn_cdf_exponential {r : ℝ} (hr : 0 < r) :
    IsCompositeLossFn (fun t : ℝ ↦ ProbabilityTheory.cdf (expMeasure r) t) := by
  let G : ℝ → ℝ := fun t ↦ ProbabilityTheory.cdf (expMeasure r) t
  let g : ℝ → ℝ := fun t ↦ r * Real.exp (-(r * t))
  have hG_eq : ∀ t ≥ 0, G t = 1 - Real.exp (-(r * t)) := fun t ht ↦ by
    dsimp [G]
    rw [cdf_expMeasure_eq hr t, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  refine isCompositeLossFn_of_antitone_density_Ici (g := g) ?_ ?_ ?_ ?_ (fun t _ ↦ ?_) ?_
  · simpa [G] using hG_eq 0 le_rfl
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ 1 - Real.exp (-(r * t))) (Set.Ici 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - Real.exp (-(r * t))).continuousWithinAt
    exact hcont.congr (fun t ht ↦ hG_eq t ht) (hG_eq 0 le_rfl)
  · intro t ht
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have hev : G =ᶠ[𝓝 t] fun x : ℝ ↦ 1 - Real.exp (-(r * x)) :=
      Filter.eventually_of_mem hnhds fun x hx ↦ hG_eq x (mem_Ioi.mp hx).le
    have hder : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(r * x))) (g t) t := by
      have h := (hasDerivAt_neg_exp_mul_exp (r := r) (x := t)).const_add (1 : ℝ)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    exact hder.congr_of_eventuallyEq hev
  · exact (by fun_prop : ContDiff ℝ 1 g).contDiffOn
  · dsimp [g]; positivity
  · intro x _ y _ hxy
    dsimp [g]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hr.le))) hr.le

/-- Explicit **C1** verification for the half-normal CDF loss $\rho(t) = 2\Phi(t) - 1$ featured in
Section 2.3.1 (`manuscrit.tex` line 336). -/
theorem isAdditiveLossFn_two_mul_cdf_gaussian_sub_one :
    IsAdditiveLossFn (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) := by
  refine isAdditiveLossFn_of_antitone_density
    (g := fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t) ?_ (fun t _ ↦ ?_) (fun t _ ↦ ?_) ?_
  · have h0 := TauCeti.Probability.cdf_gaussianReal_self (0 : ℝ) one_ne_zero
    linarith
  · simpa using ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_mul
      2).sub_const 1
  · exact mul_pos two_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  · intro x hx y _ hxy
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    gcongr

/-- **Section 3.2.1 loss (`manuscrit.tex` line 461)**: $2\Phi(t) - 1$ satisfies Condition **C3**
(`IsCompositeLossFn`). -/
theorem isCompositeLossFn_two_mul_cdf_gaussian_sub_one :
    IsCompositeLossFn (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) := by
  have hρ := isAdditiveLossFn_two_mul_cdf_gaussian_sub_one
  refine hρ.isCompositeLossFn ?_
  have hderiv : (fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t) = fun t : ℝ ↦
      2 * ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(t ^ 2 / 2))) := by
    ext t
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_div]
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t) := by
    rw [hderiv]; fun_prop
  have hhas : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) x - 1)
      (2 * gaussianPDFReal 0 1 t) t := fun t ↦ by
    simpa using ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_mul
      2).sub_const 1
  have hd_eq : deriv (fun x : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) x - 1) =
      fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t := funext fun t ↦ (hhas t).deriv
  have hc2 : ContDiff ℝ 2 (fun x : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) x - 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv, hd_eq]
    refine ⟨fun t ↦ (hhas t).differentiableAt, ?_, hc1⟩
    simp
  exact hc2.contDiffOn

/-- **Example (ix) (`manuscrit.tex` line 384)**: for a CDF $Q : \mathbb{R} \to \mathbb{R}$ with
$Q(0) = 1/2$ and a positive $C^1$ unimodal density $q = Q'$ on $(0, \infty)$ (antitone on
$(0, \infty)$), the intrinsic loss $\ell(t) = 2 Q(\sqrt{t}) - 1$ satisfies Condition **C3**
(`IsCompositeLossFn`). -/
theorem isCompositeLossFn_two_mul_cdf_sqrt_sub_one {Q q : ℝ → ℝ} (hQ0 : Q 0 = 1 / 2)
    (hQcont : ContinuousWithinAt Q (Set.Ici 0) 0)
    (hQderiv : ∀ u > 0, HasDerivAt Q (q u) u) (hq_cont : ContDiffOn ℝ 1 q (Set.Ioi 0))
    (hq_pos : ∀ u > 0, 0 < q u) (hq_anti : AntitoneOn q (Set.Ioi 0)) :
    IsCompositeLossFn (fun t : ℝ ↦ 2 * Q √t - 1) := by
  let ℓ : ℝ → ℝ := fun t ↦ 2 * Q √t - 1
  have h0 : ℓ 0 = 0 := by simp [ℓ, hQ0]
  have hcont_Ici : ContinuousOn ℓ (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
    · have hsq : ContinuousWithinAt (fun x : ℝ ↦ √x) (Set.Ici 0) 0 :=
        Real.continuous_sqrt.continuousWithinAt
      have hmap : MapsTo (fun x : ℝ ↦ √x) (Set.Ici 0) (Set.Ici 0) :=
        fun x _ ↦ Real.sqrt_nonneg x
      have hQcont' : ContinuousWithinAt Q (Set.Ici 0) √0 := by simpa using hQcont
      have hQcomp : ContinuousWithinAt (fun x : ℝ ↦ Q √x) (Set.Ici 0) 0 :=
        ContinuousWithinAt.comp hQcont' hsq hmap
      exact (continuousWithinAt_const.mul hQcomp).sub continuousWithinAt_const
    · have hQat : ContinuousAt Q √t := (hQderiv √t (Real.sqrt_pos.mpr htpos)).continuousAt
      have hc : ContinuousAt (fun x : ℝ ↦ 2 * Q √x - 1) t :=
        ((hQat.comp Real.continuous_sqrt.continuousAt).const_mul 2).sub_const 1
      exact hc.continuousWithinAt
  have hderiv : ∀ t > 0, HasDerivAt ℓ (q √t / √t) t := fun t ht ↦ by
    have hsq := Real.hasDerivAt_sqrt ht.ne'
    have hQ := hQderiv √t (Real.sqrt_pos.mpr ht)
    have hcomp := ((hQ.comp t hsq).const_mul 2).sub_const (1 : ℝ)
    refine hcomp.congr_deriv ?_
    have hsne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsne]
  have hanti : AntitoneOn (fun t : ℝ ↦ q √t / √t) (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    have hs1 : 0 < √t₁ := Real.sqrt_pos.mpr (mem_Ioi.mp ht₁)
    have hs2 : 0 < √t₂ := Real.sqrt_pos.mpr (mem_Ioi.mp ht₂)
    have hsle : √t₁ ≤ √t₂ := Real.sqrt_le_sqrt hle
    exact div_le_div₀ (hq_pos _ hs1).le (hq_anti hs1 hs2 hsle) hs1 hsle
  have hc2 : ContDiffOn ℝ 2 ℓ (Set.Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have hdeq : Set.EqOn (deriv ℓ) (fun t : ℝ ↦ q √t / √t) (Set.Ioi 0) :=
      fun t ht ↦ (hderiv t ht).deriv
    refine ⟨by simp, ContDiffOn.congr ?_ hdeq⟩
    have hsqrt_c1 : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi 0) := fun t ht ↦
      (ContDiffAt.sqrt contDiffAt_id (mem_Ioi.mp ht).ne').contDiffWithinAt
    have hqcomp : ContDiffOn ℝ 1 (fun t : ℝ ↦ q √t) (Set.Ioi 0) :=
      hq_cont.comp hsqrt_c1 fun t ht ↦ Real.sqrt_pos.mpr (mem_Ioi.mp ht)
    exact hqcomp.div hsqrt_c1 fun t ht ↦ (Real.sqrt_pos.mpr (mem_Ioi.mp ht)).ne'
  exact isCompositeLossFn_of_hasDerivAt h0 hcont_Ici hc2 hderiv
    (fun t ht ↦ div_pos (hq_pos _ (Real.sqrt_pos.mpr ht)) (Real.sqrt_pos.mpr ht)) hanti

/-- Concrete Gaussian instance of **Example (ix)**: $\ell(t) = 2\Phi(\sqrt{t}) - 1$ satisfies
Condition **C3** (`IsCompositeLossFn`). -/
theorem isCompositeLossFn_two_mul_cdf_gaussian_sqrt_sub_one :
    IsCompositeLossFn (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) √t - 1) := by
  refine isCompositeLossFn_two_mul_cdf_sqrt_sub_one
    (Q := ProbabilityTheory.cdf (gaussianReal 0 1)) (q := gaussianPDFReal 0 1) ?_ ?_
    (fun u _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u) ?_
    (fun u _ ↦ gaussianPDFReal_pos 0 1 u one_ne_zero) ?_
  · exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  · exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      0).continuousAt.continuousWithinAt
  · simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact ContDiff.contDiffOn (by fun_prop)
  · intro x hx y _ hxy
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    gcongr
    nlinarith [mem_Ioi.mp hx]

end ExamplesVIIandIX

end Papers.arxiv_2102_13083
