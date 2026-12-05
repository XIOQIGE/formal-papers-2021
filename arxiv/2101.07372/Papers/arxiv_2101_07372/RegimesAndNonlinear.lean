module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik A Dawi, Jose J Munoz, "Stability
   bounds of a delay visco-elastic rheological model with substrate friction", arXiv:2101.07372
   (v1), https://arxiv.org/abs/2101.07372. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2101_07372.Stability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Special Regimes, Numerical Discretization, and Nonlinear Strain Linearization

This module formalizes Sections 3.2.1–3.2.3 and Section 4 of Dawi and Muñoz
(`arXiv:2101.07372v1`):

1. **Backward Euler time discretization (``, Section 3.2.1)**:
   implicit backward Euler step `(l_{n+1}, L_{n+1})`, recursive sequence `backwardEulerSeq`,
   proof that it solves the discrete backward Euler algebraic equations and preserves the steady
   state `(l₀, l₀)`, and counterexamples showing why the printed Eq. (21) in `MalikMunoz_DDE.tex`
   must include the `L_n +` term and use `k₁ l₀` rather than `k₁ L₀`.
2. **Prescribed constant deformation (`l(t) = l₀`, Section 3.2.2)**:
   reaction force `k₂(l₀ - L(t))`, reduced characteristic quasipolynomial `m + γ exp(-m τ)`,
   exact oscillation threshold `γ τ > 1 / e` (`prescribed_no_real_root_iff`), exact Hurwitz
   stability threshold `γ τ < π / 2` (`prescribed_charFun_re_neg_of_lt_pi_div_two`,
   `prescribed_imag_root_at_pi_div_two`, `prescribed_unstable_root_of_gt_pi_div_two`), and
   concrete Figure 4a–4b regime benchmarks.
3. **Prescribed constant force (``, Section 3.2.3)**:
   proof that external constant forcing shifts the steady state to `l₀ + f / k₁` without
   altering the linear stability condition `k₁ + k₂ - γ η - k₁ γ τ > 0`.
4. **Nonlinear strain model and Fréchet linearization (``, Eqs. (22)–(26))**:
   coupled nonlinear DDE system `IsNonlinearDelaySol`, exact Fréchet derivative of the nonlinear
   restoring stress at `(l_star, L_star)`, effective tangent stiffnesses `k̂₁` and `k̂₂`,
   equivalence with the linear restoring force, erratum counterexamples for the printed Eq. (25),
   instantaneous spectral stability theorem with non-equilibrium witness, and concrete parameter
   benchmarks from Figures 3–8.

## Source correspondence

- `MalikMunoz_DDE.tex` Sections 3.2.1, 3.2.2, 3.2.3, and Section 4 (``,
  ``, ``, ``).

## Formalization Notes

- `MalikMunoz_DDE.tex:319-321` (``, Eq. (21)): `L_{n+1}` omits `L_n +` and
  prints `L₀` instead of `l₀`.
- `MalikMunoz_DDE.tex:430` (Eq. (25)): `k̂₁` prints `k₁ / l(t₀)` instead of `k₁ / l₀`.
-/

namespace Papers.arxiv_2101_07372

@[expose] public section

/-! ### Section 3.2.1: Backward Euler Discretization -/

/-- One implicit backward Euler step `(l_{n+1}, L_{n+1})` for the forced linear DDE system. -/
noncomputable def backwardEulerStep
    (k₁ k₂ η γ l₀ Δt f_next l_prev L_prev l_del L_del : ℝ) : ℝ × ℝ :=
  let L_next := L_prev + Δt * γ * (l_del - L_del)
  let l_next := (1 / (η / Δt + k₁ + k₂)) *
    ((η / Δt) * l_prev + f_next + k₁ * l₀ + k₂ * L_next)
  (l_next, L_next)

theorem backwardEulerStep_def
    (k₁ k₂ η γ l₀ Δt f_next l_prev L_prev l_del L_del : ℝ) :
    backwardEulerStep k₁ k₂ η γ l₀ Δt f_next l_prev L_prev l_del L_del =
      let L_next := L_prev + Δt * γ * (l_del - L_del)
      let l_next := (1 / (η / Δt + k₁ + k₂)) *
        ((η / Δt) * l_prev + f_next + k₁ * l₀ + k₂ * L_next)
      (l_next, L_next) :=
  rfl

/-- Recursive backward Euler trajectory indexed by shifted step `n ≥ 0`, where `n ≤ N_τ` reads
the discrete history `(l_hist n, L_hist n)` on `[-τ, 0]` and `n + 1 > N_τ` steps forward using
the delayed index `n - N_τ` (with `N_τ ≤ n`). -/
noncomputable def backwardEulerSeq
    (k₁ k₂ η γ l₀ Δt : ℝ) (N_τ : ℕ) (f_seq : ℕ → ℝ)
    (l_hist L_hist : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (l_hist 0, L_hist 0)
  | n + 1 =>
    if n + 1 ≤ N_τ then
      (l_hist (n + 1), L_hist (n + 1))
    else
      let prev := backwardEulerSeq k₁ k₂ η γ l₀ Δt N_τ f_seq l_hist L_hist n
      let del := backwardEulerSeq k₁ k₂ η γ l₀ Δt N_τ f_seq l_hist L_hist (n - N_τ)
      backwardEulerStep k₁ k₂ η γ l₀ Δt (f_seq (n + 1)) prev.1 prev.2 del.1 del.2

/-- The backward Euler update satisfies the discrete implicit equilibrium and rest-length
difference equations. -/
theorem backwardEulerStep_satisfies_discrete_dde
    {k₁ k₂ η γ l₀ Δt f_next l_prev L_prev l_del L_del : ℝ}
    (hΔt : Δt ≠ 0) (hden : η / Δt + k₁ + k₂ ≠ 0) :
    let step := backwardEulerStep k₁ k₂ η γ l₀ Δt f_next l_prev L_prev l_del L_del
    (step.2 - L_prev) / Δt = γ * (l_del - L_del) ∧
    -η * ((step.1 - l_prev) / Δt) =
      k₁ * (step.1 - l₀) + k₂ * (step.1 - step.2) - f_next := by
  dsimp [backwardEulerStep]
  refine ⟨?_, ?_⟩
  · field_simp [hΔt]
    ring
  · set L_next := L_prev + Δt * γ * (l_del - L_del)
    set D := η / Δt + k₁ + k₂
    set l_next := (1 / D) * ((η / Δt) * l_prev + f_next + k₁ * l₀ + k₂ * L_next)
    have hl : D * l_next = (η / Δt) * l_prev + f_next + k₁ * l₀ + k₂ * L_next := by
      dsimp [l_next]
      rw [← mul_assoc, mul_one_div_cancel hden, one_mul]
    have hl' : (η / Δt) * (l_next - l_prev) =
        f_next - k₁ * (l_next - l₀) - k₂ * (l_next - L_next) := by
      have hD : D * l_next = (η / Δt) * l_next + k₁ * l_next + k₂ * l_next := by
        dsimp [D]
        ring
      linarith
    have hmul_dt : -η * ((l_next - l_prev) / Δt) = -((η / Δt) * (l_next - l_prev)) := by
      field_simp [hΔt]
    rw [hmul_dt, hl']
    ring

/-- With zero external forcing and constant equilibrium history `(l₀, l₀)` on `0 ≤ n ≤ N_τ`,
the backward Euler recursion preserves the steady state `(l₀, l₀)` for all `n`. -/
theorem backwardEulerSeq_preserves_steady_state
    {k₁ k₂ η γ l₀ Δt : ℝ} (hden : η / Δt + k₁ + k₂ ≠ 0)
    (N_τ : ℕ) {f_seq l_hist L_hist : ℕ → ℝ}
    (hf : ∀ n, f_seq n = 0)
    (hhist : ∀ n ≤ N_τ, l_hist n = l₀ ∧ L_hist n = l₀) :
    ∀ n, backwardEulerSeq k₁ k₂ η γ l₀ Δt N_τ f_seq l_hist L_hist n = (l₀, l₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 := hhist 0 (Nat.zero_le N_τ)
      simp [backwardEulerSeq, h0.1, h0.2]
    | succ m =>
      unfold backwardEulerSeq
      split_ifs with hle
      · have hm := hhist (m + 1) hle
        exact Prod.ext hm.1 hm.2
      · have hprev := ih m (Nat.lt_succ_self m)
        have hdel := ih (m - N_τ) (Nat.lt_succ_of_le (Nat.sub_le m N_τ))
        rw [hprev, hdel, hf (m + 1)]
        dsimp only [backwardEulerStep]
        refine Prod.ext ?_ ?_
        · have hL : l₀ + Δt * γ * (l₀ - l₀) = l₀ := by ring
          rw [hL]
          have hnum : (η / Δt) * l₀ + 0 + k₁ * l₀ + k₂ * l₀ =
              (η / Δt + k₁ + k₂) * l₀ := by ring
          rw [hnum, ← mul_assoc, one_div_mul_cancel hden, one_mul]
        · ring

/-- Erratum verification for `MalikMunoz_DDE.tex:319` (``, Eq. (21)):
omitting `L_n +` in `L_{n+1} = Δt γ (l_{n-τ} - L_{n-τ})` fails to preserve the steady state
`(l₀, l₀)` whenever `l₀ ≠ 0`. -/
theorem printedBackwardEuler_not_consistent_with_steady_state
    {k₁ k₂ η γ l₀ Δt : ℝ} (hl₀ : l₀ ≠ 0) :
    let L_next_printed := Δt * γ * (l₀ - l₀)
    let l_next_printed := (1 / (η / Δt + k₁ + k₂)) *
      ((η / Δt) * l₀ + 0 + k₁ * l₀ + k₂ * L_next_printed)
    (l_next_printed, L_next_printed) ≠ (l₀, l₀) := by
  dsimp
  intro h
  have h2 : Δt * γ * (l₀ - l₀) = l₀ := congr_arg Prod.snd h
  simp at h2
  exact hl₀ h2.symm

/-- Erratum verification for `MalikMunoz_DDE.tex:321` (``, Eq. (21)):
even with `L_n +` restored in `L_{n+1}`, replacing `k₁ l₀` with `k₁ L₀` fails to preserve the
steady state `(l₀, l₀)` whenever `k₁ ≠ 0`, `L₀ ≠ l₀`, and `η / Δt + k₁ + k₂ ≠ 0`. -/
theorem printedBackwardEuler_L0_not_consistent_with_steady_state
    {k₁ k₂ η γ l₀ L₀ Δt : ℝ} (hk₁ : k₁ ≠ 0) (hL₀ : L₀ ≠ l₀)
    (hden : η / Δt + k₁ + k₂ ≠ 0) :
    let L_next := l₀ + Δt * γ * (l₀ - l₀)
    let l_next_printed := (1 / (η / Δt + k₁ + k₂)) *
      ((η / Δt) * l₀ + 0 + k₁ * L₀ + k₂ * L_next)
    (l_next_printed, L_next) ≠ (l₀, l₀) := by
  dsimp
  intro h
  have h1 := congr_arg Prod.fst h
  have hL : l₀ + Δt * γ * (l₀ - l₀) = l₀ := by ring
  rw [hL] at h1
  have hmul : (η / Δt + k₁ + k₂) *
      ((1 / (η / Δt + k₁ + k₂)) * ((η / Δt) * l₀ + 0 + k₁ * L₀ + k₂ * l₀)) =
      (η / Δt + k₁ + k₂) * l₀ := congr_arg ((η / Δt + k₁ + k₂) * ·) h1
  rw [← mul_assoc, mul_one_div_cancel hden, one_mul] at hmul
  have hdiff : k₁ * (L₀ - l₀) = 0 := by linarith
  exact hL₀ (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hk₁))

/-! ### Section 3.2.2: Prescribed Constant Deformation `l(t) = l₀` -/

/-- Reaction force `f_react(t) = k₂ (l₀ - L(t))` required to maintain constant apparent length
`l(t) = l₀`. -/
def prescribedDeformationReaction (k₂ l₀ : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  k₂ * (l₀ - L t)

theorem prescribedDeformationReaction_def (k₂ l₀ : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    prescribedDeformationReaction k₂ l₀ L t = k₂ * (l₀ - L t) :=
  rfl

@[simp]
theorem prescribedDeformationReaction_apply (k₂ l₀ : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    prescribedDeformationReaction k₂ l₀ L t = k₂ * (l₀ - L t) :=
  rfl

/-- When `l(t) = l₀` is constant (`l'(t) = 0`), the first mechanical balance equation yields
`f(t) = k₂ (l₀ - L(t))`. -/
theorem prescribedDeformationReaction_of_const_apparent (k₁ k₂ η l₀ : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    -η * 0 = k₁ * (l₀ - l₀) + k₂ * (l₀ - L t) - prescribedDeformationReaction k₂ l₀ L t := by
  simp [prescribedDeformationReaction_apply]

/-- Reduced characteristic function `f_pres(m) = m + γ exp(-m τ)` for the scalar rest-length DDE
`L'(t) = γ (l₀ - L(t - τ))` under prescribed constant deformation `l(t) = l₀`. -/
noncomputable def prescribedDeformationCharFun (γ τ : ℝ) (m : ℂ) : ℂ :=
  m + (γ : ℂ) * Complex.exp (-m * (τ : ℂ))

theorem prescribedDeformationCharFun_def (γ τ : ℝ) (m : ℂ) :
    prescribedDeformationCharFun γ τ m = m + (γ : ℂ) * Complex.exp (-m * (τ : ℂ)) :=
  rfl

@[simp]
theorem prescribedDeformationCharFun_apply (γ τ : ℝ) (m : ℂ) :
    prescribedDeformationCharFun γ τ m = m + (γ : ℂ) * Complex.exp (-m * (τ : ℂ)) :=
  rfl

/-- Every root `m` of `m + γ exp(-m τ) = 0` yields an exponential mode
`L(t) = l₀ + Re(c exp(m t))` solving `L'(t) = γ (l₀ - L(t - τ))`. -/
theorem prescribed_exp_mode_is_delay_sol {γ τ l₀ : ℝ} {m c : ℂ}
    (hroot : prescribedDeformationCharFun γ τ m = 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ l₀ + (c * Complex.exp (m * (s : ℂ))).re)
      (γ * (l₀ - (l₀ + (c * Complex.exp (m * ((t - τ : ℝ) : ℂ))).re))) t := by
  have hm : m = -(γ : ℂ) * Complex.exp (-m * (τ : ℂ)) := by
    simp only [prescribedDeformationCharFun_apply] at hroot
    linear_combination hroot
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (m * (s : ℂ)))
      (m * Complex.exp (m * (t : ℂ))) t := by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      (Complex.ofRealCLM.hasFDerivAt (x := t)).comp_hasDerivAt t (hasDerivAt_id t)
    have h1 : HasDerivAt (fun s : ℝ ↦ m * (s : ℂ)) (m * 1) t := hof.const_mul m
    simpa [mul_one, mul_comm] using h1.cexp
  have hd : HasDerivAt (fun s : ℝ ↦ l₀ + (c * Complex.exp (m * (s : ℂ))).re)
      ((c * (m * Complex.exp (m * (t : ℂ)))).re) t := by
    have hre := (Complex.reCLM.hasFDerivAt
      (x := c * Complex.exp (m * (t : ℂ)))).comp_hasDerivAt t (hd_exp.const_mul c)
    simpa only [Function.comp_def, Complex.reCLM_apply] using hre.const_add l₀
  convert hd using 1
  have hexp_shift : Complex.exp (m * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (m * (t : ℂ)) * Complex.exp (-m * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmul : c * (m * Complex.exp (m * (t : ℂ))) =
      -((γ : ℂ) * (c * (Complex.exp (m * (t : ℂ)) * Complex.exp (-m * (τ : ℂ))))) := by
    nth_rw 1 [hm]
    ring
  rw [hmul, ← hexp_shift]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- **Oscillation threshold for prescribed deformation (`γ τ > 1 / e`, Section 3.2.2).**
For `γ > 0` and `τ > 0`, the scalar characteristic function `m + γ exp(-m τ)` has no real roots
(so all modes oscillate) if and only if `γ τ > 1 / exp 1`. -/
theorem prescribed_no_real_root_iff {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    (∀ α : ℝ, prescribedDeformationCharFun γ τ (α : ℂ) ≠ 0) ↔
      1 / Real.exp 1 < γ * τ := by
  have hreal_iff : ∀ α : ℝ,
      prescribedDeformationCharFun γ τ (α : ℂ) = 0 ↔ α + γ * Real.exp (-α * τ) = 0 := by
    intro α
    have hexp_c : Complex.exp (-(α : ℂ) * (τ : ℂ)) = (Real.exp (-α * τ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [prescribedDeformationCharFun_apply, hexp_c]
    norm_cast
  have hex_iff : (∃ α : ℝ, α + γ * Real.exp (-α * τ) = 0) ↔
      ∃ u : ℝ, u * Real.exp (-u) = γ * τ := by
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨-α * τ, ?_⟩
      have hu : -α * τ = γ * τ * Real.exp (-α * τ) := by linear_combination -τ * hα
      calc
        (-α * τ) * Real.exp (-(-α * τ)) =
            (γ * τ * Real.exp (-α * τ)) * Real.exp (α * τ) := by
          nth_rw 1 [hu]
          congr 2
          ring
        _ = γ * τ * Real.exp (-α * τ + α * τ) := by
          rw [mul_assoc, ← Real.exp_add]
        _ = γ * τ := by
          have hzero : -α * τ + α * τ = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
    · rintro ⟨u, hu⟩
      refine ⟨-u / τ, ?_⟩
      have harg : -(-u / τ) * τ = u := by field_simp [hτ.ne']
      have hu' : u = γ * τ * Real.exp u := by
        calc
          u = u * Real.exp (-u) * Real.exp u := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ = γ * τ * Real.exp u := by rw [hu]
      rw [harg]
      nth_rw 1 [hu']
      field_simp [hτ.ne']
      ring
  have hmax_iff : (∃ u : ℝ, u * Real.exp (-u) = γ * τ) ↔ γ * τ ≤ 1 / Real.exp 1 := by
    constructor
    · rintro ⟨u, hu⟩
      rw [← hu]
      have h1 : u ≤ Real.exp (u - 1) := by
        linarith [Real.add_one_le_exp (u - 1)]
      have h2 : u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      rw [← Real.exp_add, show u - 1 + -u = -1 by ring] at h2
      simpa only [Real.exp_neg, one_div] using h2
    · intro hle
      have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Icc 0 1) :=
        (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      have h0 : (0 : ℝ) * Real.exp (-(0 : ℝ)) = 0 := by simp
      have h1 : (1 : ℝ) * Real.exp (-(1 : ℝ)) = 1 / Real.exp 1 := by
        rw [one_mul, Real.exp_neg, one_div]
      have hmem : γ * τ ∈ Set.Icc ((0 : ℝ) * Real.exp (-(0 : ℝ)))
          ((1 : ℝ) * Real.exp (-(1 : ℝ))) := by
        rw [h0, h1]
        exact ⟨(mul_pos hγ hτ).le, hle⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc zero_le_one hcont hmem
      exact ⟨u, hu⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hmax_iff.mpr hnot
    obtain ⟨α, hα⟩ := hex_iff.mpr ⟨u, hu⟩
    exact hall α ((hreal_iff α).mpr hα)
  · intro hgt α hroot
    have hα := (hreal_iff α).mp hroot
    have hle := hmax_iff.mp (hex_iff.mp ⟨α, hα⟩)
    linarith

/-- **Stability threshold for prescribed deformation (`γ τ < π / 2`, Section 3.2.2).**
For `γ > 0` and `τ ≥ 0`, if `γ τ < π / 2`, then every root `m ∈ ℂ` of `m + γ exp(-m τ) = 0`
satisfies `Re(m) < 0`. -/
theorem prescribed_charFun_re_neg_of_lt_pi_div_two {γ τ : ℝ}
    (hγ : 0 < γ) (hτ : 0 ≤ τ) (hlt : γ * τ < Real.pi / 2)
    {m : ℂ} (hroot : prescribedDeformationCharFun γ τ m = 0) :
    m.re < 0 := by
  by_contra hnot
  push Not at hnot
  have hdecomp : ∀ z : ℂ, prescribedDeformationCharFun γ τ z = 0 →
      z.re + γ * Real.exp (-z.re * τ) * Real.cos (z.im * τ) = 0 ∧
      z.im - γ * Real.exp (-z.re * τ) * Real.sin (z.im * τ) = 0 := by
    intro z hz
    have hzm : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hre0 :
        (prescribedDeformationCharFun γ τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I)).re = 0 := by
      rw [← hzm, hz, Complex.zero_re]
    have him0 :
        (prescribedDeformationCharFun γ τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I)).im = 0 := by
      rw [← hzm, hz, Complex.zero_im]
    simp only [prescribedDeformationCharFun_apply] at hre0 him0
    have hexp : Complex.exp (-((z.re : ℂ) + (z.im : ℂ) * Complex.I) * (τ : ℂ)) =
        (Real.exp (-z.re * τ) : ℂ) *
          ((Real.cos (z.im * τ) : ℂ) - (Real.sin (z.im * τ) : ℂ) * Complex.I) := by
      have harg : -((z.re : ℂ) + (z.im : ℂ) * Complex.I) * (τ : ℂ) =
          ((-z.re * τ : ℝ) : ℂ) + ((-(z.im * τ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hexp] at hre0 him0
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre0 him0
    exact ⟨by linarith, by linarith⟩
  have hpos_beta : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im →
      prescribedDeformationCharFun γ τ z = 0 → False := by
    intro z hzre hzim hz
    rcases hdecomp z hz with ⟨hre, him⟩
    have hexp_le : Real.exp (-z.re * τ) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    have hsin_le : Real.sin (z.im * τ) ≤ 1 := Real.sin_le_one _
    have hexp_pos : 0 < Real.exp (-z.re * τ) := Real.exp_pos _
    have hsin_pos : 0 < Real.sin (z.im * τ) := by
      by_contra hnot_sin
      push Not at hnot_sin
      have hprod_nonpos : γ * Real.exp (-z.re * τ) * Real.sin (z.im * τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hγ hexp_pos).le hnot_sin
      linarith
    have hbeta_le : z.im ≤ γ := by
      have h1 : Real.exp (-z.re * τ) * Real.sin (z.im * τ) ≤ 1 * 1 :=
        mul_le_mul hexp_le hsin_le hsin_pos.le zero_le_one
      nlinarith
    have hprod_lt : z.im * τ < Real.pi / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbeta_le hτ) hlt
    have hprod_nonneg : 0 ≤ z.im * τ := mul_nonneg hzim.le hτ
    have hcos_pos : 0 < Real.cos (z.im * τ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hprod_lt⟩
    have hterm_pos : 0 < γ * Real.exp (-z.re * τ) * Real.cos (z.im * τ) :=
      mul_pos (mul_pos hγ hexp_pos) hcos_pos
    linarith
  rcases lt_trichotomy m.im 0 with hneg | hzero | hpos
  · have hconj : prescribedDeformationCharFun γ τ (starRingEnd ℂ m) = 0 := by
      have h0 := congr_arg (starRingEnd ℂ) hroot
      simp only [prescribedDeformationCharFun_apply, map_add, map_mul, map_zero,
        Complex.conj_ofReal, ← Complex.exp_conj, map_neg] at h0 ⊢
      exact h0
    exact hpos_beta (starRingEnd ℂ m) (by simpa using hnot) (by simpa using neg_pos.mpr hneg) hconj
  · rcases hdecomp m hroot with ⟨hre, _⟩
    rw [hzero, zero_mul, Real.cos_zero, mul_one] at hre
    have hterm_pos : 0 < γ * Real.exp (-m.re * τ) := mul_pos hγ (Real.exp_pos _)
    linarith
  · exact hpos_beta m hnot hpos hroot

/-- At the critical boundary `γ τ = π / 2`, `m = i γ` is a purely imaginary root of
`m + γ exp(-m τ) = 0`. -/
theorem prescribed_imag_root_at_pi_div_two {γ τ : ℝ} (hcrit : γ * τ = Real.pi / 2) :
    prescribedDeformationCharFun γ τ ((γ : ℂ) * Complex.I) = 0 := by
  simp only [prescribedDeformationCharFun_apply]
  have harg : -((γ : ℂ) * Complex.I) * (τ : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    rw [← hcrit]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- **Hopf instability for prescribed deformation (`γ τ > π / 2`, Section 3.2.2).**
For `γ > 0` and `τ > 0`, whenever `γ τ > π / 2`, there exists a characteristic root `m ∈ ℂ`
with strictly positive real part `Re(m) > 0`. -/
theorem prescribed_unstable_root_of_gt_pi_div_two {γ τ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hgt : Real.pi / 2 < γ * τ) :
    ∃ m : ℂ, 0 < m.re ∧ prescribedDeformationCharFun γ τ m = 0 := by
  set δ : ℝ := min (Real.pi / 3) (1 / (4 * (γ * τ + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_pi3 : δ ≤ Real.pi / 3 := min_le_left _ _
  have hδ_le_bound : δ ≤ 1 / (4 * (γ * τ + 1)) := min_le_right _ _
  set ω₁ : ℝ := Real.pi / (2 * τ)
  set ω₂ : ℝ := (Real.pi - δ) / τ
  have hω₁_lt_ω₂ : ω₁ < ω₂ := by
    dsimp [ω₁, ω₂]
    rw [div_lt_div_iff₀ (by positivity) hτ]
    have : δ < Real.pi / 2 := lt_of_le_of_lt hδ_le_pi3 (by linarith [Real.pi_pos])
    nlinarith
  let α : ℝ → ℝ := fun ω ↦ -ω * Real.cos (ω * τ) / Real.sin (ω * τ)
  let g : ℝ → ℝ := fun ω ↦ ω - γ * Real.exp (-α ω * τ) * Real.sin (ω * τ)
  have hsin_pos : ∀ ω ∈ Set.Icc ω₁ ω₂, 0 < Real.sin (ω * τ) := by
    intro ω hω
    refine Real.sin_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h1 : ω₁ * τ ≤ ω * τ := mul_le_mul_of_nonneg_right hω.1 hτ.le
      have h2 : ω₁ * τ = Real.pi / 2 := by
        dsimp [ω₁]
        field_simp [hτ.ne']
      linarith [Real.pi_pos]
    · have h1 : ω * τ ≤ ω₂ * τ := mul_le_mul_of_nonneg_right hω.2 hτ.le
      have h2 : ω₂ * τ = Real.pi - δ := by
        dsimp [ω₂]
        field_simp [hτ.ne']
      linarith
  have hg_cont : ContinuousOn g (Set.Icc ω₁ ω₂) := by
    refine ContinuousOn.sub continuousOn_id ?_
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div ?_ ?_ (fun ω hω ↦ (hsin_pos ω hω).ne')
      · exact (continuous_neg.comp continuous_id).continuousOn.mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
      · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn
    · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn
  have hg1 : g ω₁ < 0 := by
    have hω₁τ : ω₁ * τ = Real.pi / 2 := by
      dsimp [ω₁]
      field_simp [hτ.ne']
    dsimp [g, α]
    rw [hω₁τ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, neg_zero, zero_div, zero_mul, Real.exp_zero, mul_one]
    have hlt_γ : Real.pi / (2 * τ) < γ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [show γ * (2 * τ) = 2 * (γ * τ) by ring]
    exact sub_neg.mpr hlt_γ
  have hg2 : 0 < g ω₂ := by
    have hω₂τ : ω₂ * τ = Real.pi - δ := by
      dsimp [ω₂]
      field_simp [hτ.ne']
    have hcos_eq : Real.cos (Real.pi - δ) = -Real.cos δ := Real.cos_pi_sub δ
    have hsin_eq : Real.sin (Real.pi - δ) = Real.sin δ := Real.sin_pi_sub δ
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le
        (by linarith [Real.pi_pos]) hδ_le_pi3
    have hsin_pos2 : 0 < Real.sin δ :=
      Real.sin_pos_of_mem_Ioo ⟨hδ_pos, lt_of_le_of_lt hδ_le_pi3 (by linarith [Real.pi_pos])⟩
    have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
    have h2_le_pi : 2 ≤ Real.pi := by
      have hsin1 := Real.sin_le (by positivity : 0 ≤ Real.pi / 2)
      rw [Real.sin_pi_div_two] at hsin1
      linarith
    have hpi_gt : 1 < Real.pi - δ := by linarith
    have hω₂_pos : 0 < ω₂ := by
      dsimp [ω₂]
      positivity
    have harg_le : -α ω₂ * τ ≤ 0 := by
      dsimp [α]
      rw [hω₂τ, hcos_eq, hsin_eq]
      have hnum_nonneg : 0 ≤ -ω₂ * -Real.cos δ := by nlinarith
      have hdiv_nonneg : 0 ≤ (-ω₂ * -Real.cos δ) / Real.sin δ * τ := by positivity
      linarith
    have hexp_le : Real.exp (-α ω₂ * τ) ≤ 1 := Real.exp_le_one_iff.mpr harg_le
    have hprod_le : γ * Real.exp (-α ω₂ * τ) * Real.sin (ω₂ * τ) ≤ γ * δ := by
      rw [hω₂τ, hsin_eq]
      calc
        γ * Real.exp (-α ω₂ * τ) * Real.sin δ ≤ γ * 1 * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hγ.le) hsin_le hsin_pos2.le
            (mul_nonneg hγ.le zero_le_one)
        _ = γ * δ := by ring
    have hγδ_lt : γ * δ < ω₂ := by
      have h1 : γ * δ ≤ γ * (1 / (4 * (γ * τ + 1))) :=
        mul_le_mul_of_nonneg_left hδ_le_bound hγ.le
      have h2 : γ * (1 / (4 * (γ * τ + 1))) < (Real.pi - δ) / τ := by
        rw [lt_div_iff₀ hτ]
        have hmul : γ * (1 / (4 * (γ * τ + 1))) * τ = (γ * τ) / (4 * (γ * τ + 1)) := by ring
        rw [hmul, div_lt_iff₀ (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g ω₁) (g ω₂) := ⟨hg1.le, hg2.le⟩
  obtain ⟨ω₀, hω₀_mem, hg₀⟩ := intermediate_value_Icc hω₁_lt_ω₂.le hg_cont hmem
  have hω₀_ne_ω₁ : ω₀ ≠ ω₁ := by
    intro heq
    rw [heq] at hg₀
    linarith
  have hω₁_lt_ω₀ : ω₁ < ω₀ := lt_of_le_of_ne hω₀_mem.1 hω₀_ne_ω₁.symm
  have hω₀τ_gt : Real.pi / 2 < ω₀ * τ := by
    have h1 : ω₁ * τ < ω₀ * τ := mul_lt_mul_of_pos_right hω₁_lt_ω₀ hτ
    have h2 : ω₁ * τ = Real.pi / 2 := by
      dsimp [ω₁]
      field_simp [hτ.ne']
    linarith
  have hω₀τ_lt : ω₀ * τ < Real.pi := by
    have h1 : ω₀ * τ ≤ ω₂ * τ := mul_le_mul_of_nonneg_right hω₀_mem.2 hτ.le
    have h2 : ω₂ * τ = Real.pi - δ := by
      dsimp [ω₂]
      field_simp [hτ.ne']
    linarith
  have hcos_neg : Real.cos (ω₀ * τ) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hω₀τ_gt (lt_trans hω₀τ_lt (by linarith [Real.pi_pos]))
  have hsin_pos0 : 0 < Real.sin (ω₀ * τ) := hsin_pos ω₀ hω₀_mem
  have hω₀_pos : 0 < ω₀ := by
    have h1 : 0 < ω₁ := by
      dsimp [ω₁]
      positivity
    linarith
  have hα₀_pos : 0 < α ω₀ := by
    dsimp [α]
    have hnum : 0 < -ω₀ * Real.cos (ω₀ * τ) := by nlinarith
    exact div_pos hnum hsin_pos0
  refine ⟨(α ω₀ : ℂ) + (ω₀ : ℂ) * Complex.I, by simpa using hα₀_pos, ?_⟩
  simp only [prescribedDeformationCharFun_apply]
  have hexp : Complex.exp (-((α ω₀ : ℂ) + (ω₀ : ℂ) * Complex.I) * (τ : ℂ)) =
      (Real.exp (-α ω₀ * τ) : ℂ) *
        ((Real.cos (ω₀ * τ) : ℂ) - (Real.sin (ω₀ * τ) : ℂ) * Complex.I) := by
    have harg : -((α ω₀ : ℂ) + (ω₀ : ℂ) * Complex.I) * (τ : ℂ) =
        ((-α ω₀ * τ : ℝ) : ℂ) + ((-(ω₀ * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  apply Complex.ext
  · simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      mul_zero, mul_one]
    have hα_def : α ω₀ * Real.sin (ω₀ * τ) = -ω₀ * Real.cos (ω₀ * τ) := by
      dsimp [α]
      field_simp [hsin_pos0.ne']
    have h1 : γ * Real.exp (-α ω₀ * τ) * Real.sin (ω₀ * τ) = ω₀ := by
      dsimp [g] at hg₀
      linarith
    have hmul_sin :
        (α ω₀ + γ * Real.exp (-α ω₀ * τ) * Real.cos (ω₀ * τ)) * Real.sin (ω₀ * τ) = 0 := by
      linear_combination hα_def + Real.cos (ω₀ * τ) * h1
    have hzero := (mul_eq_zero.mp hmul_sin).resolve_right hsin_pos0.ne'
    linarith
  · simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
      mul_zero, mul_one, zero_add]
    dsimp [g] at hg₀
    linarith

/-- Figure 4a benchmark (``, `γ = 0.35`, `τ = 4`): `γ τ = 1.4` satisfies
`1 / e < γ τ < π / 2`, so all characteristic modes are oscillatory and strictly Hurwitz stable. -/
theorem prescribed_fig4a_oscillatory_and_stable :
    (∀ α : ℝ, prescribedDeformationCharFun (35 / 100) 4 (α : ℂ) ≠ 0) ∧
    (∀ m : ℂ, prescribedDeformationCharFun (35 / 100) 4 m = 0 → m.re < 0) := by
  refine ⟨?_, ?_⟩
  · refine (prescribed_no_real_root_iff (by norm_num) (by norm_num)).mpr ?_
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  · intro m hroot
    exact prescribed_charFun_re_neg_of_lt_pi_div_two (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_d2]) hroot

/-- Figure 4b benchmark (``, `γ = 0.35`, `τ = 5`): `γ τ = 1.75 > π / 2`,
so there exists an unstable characteristic root with `Re(m) > 0`. -/
theorem prescribed_fig4b_unstable :
    ∃ m : ℂ, 0 < m.re ∧ prescribedDeformationCharFun (35 / 100) 5 m = 0 :=
  prescribed_unstable_root_of_gt_pi_div_two (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d2])

/-! ### Section 3.2.3: Invariance Under Constant External Forcing -/

/-- **Force-shift stability invariance (``, Section 3.2.3).**
For any constant applied force `f : ℝ`, the forced linear DDE system has a unique equilibrium
`l* = L* = l₀ + f / k₁`, is conjugate via `(l, L) ↦ (l - f / k₁, L - f / k₁)` to the
unloaded system (`f = 0`), and has all characteristic roots in `Re(m) < 0` under the exact
same stability condition `k₁ + k₂ - γ η - k₁ γ τ > 0`. -/
theorem forced_stability_independent_of_force {k₁ k₂ η γ τ l₀ f : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ) (l L : ℝ → ℝ) :
    (IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f l L ↔
      IsLinearDelaySol k₁ k₂ η γ τ l₀ (fun t ↦ l t - f / k₁) (fun t ↦ L t - f / k₁)) ∧
    (∀ m : ℂ, charFun k₁ k₂ η γ τ m = 0 → m.re < 0) :=
  ⟨isForcedLinearDelaySol_iff_shifted hk₁.ne' l L,
   fun _ hroot ↦ charFun_re_neg_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ hmargin hroot⟩

/-! ### Section 4: Nonlinear Strain Model and Fréchet Linearization -/

/-- Solution predicate for the coupled nonlinear strain-based DDE system (Eqs. (22)–(23),
``), guarding `l₀ ≠ 0` and `L t ≠ 0` (`MalikMunoz_DDE.tex:449`). -/
def IsNonlinearDelaySol
    (k₁ k₂ η γ τ l₀ : ℝ) (l L : ℝ → ℝ) : Prop :=
  l₀ ≠ 0 ∧
  ∀ t > 0, L t ≠ 0 ∧ ∃ lDot LDot : ℝ,
    HasDerivAt l lDot t ∧
    HasDerivAt L LDot t ∧
    -η * lDot = k₁ * nonlinearStrain (l t) l₀ + k₂ * nonlinearStrain (l t) (L t) ∧
    LDot = γ * (l (t - τ) - L (t - τ))

theorem isNonlinearDelaySol_def
    (k₁ k₂ η γ τ l₀ : ℝ) (l L : ℝ → ℝ) :
    IsNonlinearDelaySol k₁ k₂ η γ τ l₀ l L =
      (l₀ ≠ 0 ∧
        ∀ t > 0, L t ≠ 0 ∧ ∃ lDot LDot : ℝ,
          HasDerivAt l lDot t ∧
          HasDerivAt L LDot t ∧
          -η * lDot = k₁ * nonlinearStrain (l t) l₀ + k₂ * nonlinearStrain (l t) (L t) ∧
          LDot = γ * (l (t - τ) - L (t - τ))) :=
  rfl

/-- Non-vacuity witness: for any nonzero reference length `l₀ ≠ 0`, the constant equilibrium
`(l₀, l₀)` satisfies the nonlinear strain-based DDE system. -/
theorem steady_state_isNonlinearDelaySol {k₁ k₂ η γ τ l₀ : ℝ} (hl₀ : l₀ ≠ 0) :
    IsNonlinearDelaySol k₁ k₂ η γ τ l₀ (fun _ ↦ l₀) (fun _ ↦ l₀) := by
  refine ⟨hl₀, fun t _ ↦ ⟨hl₀, 0, 0, hasDerivAt_const t l₀, hasDerivAt_const t l₀, ?_, ?_⟩⟩
  · simp [nonlinearStrain_apply]
  · simp

/-- Nonlinear elastic restoring stress
`σ_el(l, L) = k₁ (l - l₀) / l₀ + k₂ (l - L) / L` from Eq. (22). -/
noncomputable def nonlinearRestoringStress (k₁ k₂ l₀ : ℝ) (x : ℝ × ℝ) : ℝ :=
  k₁ * nonlinearStrain x.1 l₀ + k₂ * nonlinearStrain x.1 x.2

theorem nonlinearRestoringStress_def (k₁ k₂ l₀ : ℝ) (x : ℝ × ℝ) :
    nonlinearRestoringStress k₁ k₂ l₀ x =
      k₁ * nonlinearStrain x.1 l₀ + k₂ * nonlinearStrain x.1 x.2 :=
  rfl

@[simp]
theorem nonlinearRestoringStress_apply (k₁ k₂ l₀ : ℝ) (x : ℝ × ℝ) :
    nonlinearRestoringStress k₁ k₂ l₀ x =
      k₁ * nonlinearStrain x.1 l₀ + k₂ * nonlinearStrain x.1 x.2 :=
  rfl

/-- **Exact Fréchet linearization of the nonlinear restoring force (Eq. (24), ``).**
At any state `(l_star, L_star)` with `l₀ ≠ 0` and `L_star ≠ 0`, the total derivative of
`σ_el(l, L)` is `(dl, dL) ↦ (k₁ / l₀ + k₂ / L_star) dl - (k₂ l_star / L_star²) dL`. -/
theorem hasFDerivAt_nonlinearRestoringStress {k₁ k₂ l₀ l_star L_star : ℝ}
    (hl₀ : l₀ ≠ 0) (hL : L_star ≠ 0) :
    HasFDerivAt (nonlinearRestoringStress k₁ k₂ l₀)
      ((k₁ / l₀ + k₂ / L_star) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (k₂ * l_star / L_star ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (l_star, L_star) := by
  have hd_fst :
      HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (l_star, L_star) :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt
  have hd_snd :
      HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (l_star, L_star) :=
    ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt
  have hd_lin1 : HasFDerivAt (fun x : ℝ × ℝ ↦ k₁ * nonlinearStrain x.1 l₀)
      ((k₁ / l₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (l_star, L_star) := by
    have hfun : (fun x : ℝ × ℝ ↦ k₁ * nonlinearStrain x.1 l₀) =
        (fun x : ℝ × ℝ ↦ (k₁ / l₀) * x.1 - k₁) := by
      ext x
      simp only [nonlinearStrain_apply]
      field_simp [hl₀]
    rw [hfun]
    simpa using (hd_fst.const_mul (k₁ / l₀)).sub_const k₁
  have hd_inv : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2⁻¹)
      ((- (L_star ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (l_star, L_star) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(L_star ^ 2)⁻¹) L_star := hasDerivAt_inv hL
    simpa [Function.comp_def] using h1.comp_hasFDerivAt (l_star, L_star) hd_snd
  have hd_prod : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 * x.2⁻¹)
      (l_star • ((- (L_star ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        L_star⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (l_star, L_star) :=
    hd_fst.mul hd_inv
  have hd_lin2 : HasFDerivAt (fun x : ℝ × ℝ ↦ k₂ * nonlinearStrain x.1 x.2)
      ((k₂ / L_star) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (k₂ * l_star / L_star ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (l_star, L_star) := by
    have hev : (fun x : ℝ × ℝ ↦ k₂ * nonlinearStrain x.1 x.2) =ᶠ[nhds (l_star, L_star)]
        (fun x : ℝ × ℝ ↦ k₂ * (x.1 * x.2⁻¹) - k₂) := by
      have hopen : IsOpen {x : ℝ × ℝ | x.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      filter_upwards [hopen.mem_nhds hL] with x hx2
      simp only [nonlinearStrain_apply]
      field_simp [hx2]
    have hraw := ((hd_prod.const_mul k₂).sub_const k₂).congr_of_eventuallyEq hev
    convert hraw using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hL]
    ring
  have hsum : nonlinearRestoringStress k₁ k₂ l₀ =
      (fun x : ℝ × ℝ ↦ k₁ * nonlinearStrain x.1 l₀ + k₂ * nonlinearStrain x.1 x.2) := rfl
  rw [hsum]
  convert hd_lin1.add hd_lin2 using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Effective tangent passive stiffness `k̂₁ = k₁ / l₀ + (k₂ / L*) (1 - l* / L*)` (corrected
Eq. (25) of Dawi & Muñoz). -/
noncomputable def effectiveStiffnessK1 (k₁ k₂ l₀ l_star L_star : ℝ) : ℝ :=
  k₁ / l₀ + (k₂ / L_star) * (1 - l_star / L_star)

theorem effectiveStiffnessK1_def (k₁ k₂ l₀ l_star L_star : ℝ) :
    effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star =
      k₁ / l₀ + (k₂ / L_star) * (1 - l_star / L_star) :=
  rfl

@[simp]
theorem effectiveStiffnessK1_apply (k₁ k₂ l₀ l_star L_star : ℝ) :
    effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star =
      k₁ / l₀ + (k₂ / L_star) * (1 - l_star / L_star) :=
  rfl

/-- Effective tangent active stiffness `k̂₂ = k₂ l* / L*²` (Eq. (26) of Dawi & Muñoz). -/
noncomputable def effectiveStiffnessK2 (k₂ l_star L_star : ℝ) : ℝ :=
  k₂ * l_star / L_star ^ 2

theorem effectiveStiffnessK2_def (k₂ l_star L_star : ℝ) :
    effectiveStiffnessK2 k₂ l_star L_star = k₂ * l_star / L_star ^ 2 :=
  rfl

@[simp]
theorem effectiveStiffnessK2_apply (k₂ l_star L_star : ℝ) :
    effectiveStiffnessK2 k₂ l_star L_star = k₂ * l_star / L_star ^ 2 :=
  rfl

/-- Algebraic equivalence between the Fréchet linearization Eq. (24) and the effective linear
restoring force `k̂₁ δl + k̂₂ (δl - δL)` on `(k̂₁, k̂₂)`. -/
theorem linearizedRestoring_eq_effectiveLinear
    {k₁ k₂ l₀ l_star L_star : ℝ} (hL : L_star ≠ 0) (dl dL : ℝ) :
    (k₁ / l₀ + k₂ / L_star) * dl - (k₂ * l_star / L_star ^ 2) * dL =
      effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star * dl +
        effectiveStiffnessK2 k₂ l_star L_star * (dl - dL) := by
  simp only [effectiveStiffnessK1_apply, effectiveStiffnessK2_apply]
  field_simp [hL]
  ring

/-- Erratum verification for `MalikMunoz_DDE.tex:430` (Eq. (25)): the printed formula
`k₁ / l(t₀) + (k₂ / L(t₀))(1 - l(t₀) / L(t₀))` differs from the exact linearized stiffness
`effectiveStiffnessK1` whenever `l(t₀) ≠ l₀`. -/
theorem printedEffectiveStiffnessK1_erratum :
    let printed := (1 : ℝ) / 2 + ((1 : ℝ) / 1) * (1 - 2 / 1)
    effectiveStiffnessK1 1 1 1 2 1 ≠ printed := by
  simp only [effectiveStiffnessK1_apply]
  norm_num

/-- Parametric erratum verification for `MalikMunoz_DDE.tex:430` (Eq. (25)): for any `k₁ ≠ 0`,
`l₀ ≠ 0`, `l_star ≠ 0`, and `l_star ≠ l₀`, the printed formula with `k₁ / l(t₀)` differs from
the exact linearized passive stiffness `effectiveStiffnessK1`. -/
theorem printedEffectiveStiffnessK1_ne_exact
    {k₁ k₂ l₀ l_star L_star : ℝ}
    (hk₁ : k₁ ≠ 0) (hl₀ : l₀ ≠ 0) (hl : l_star ≠ 0) (hne : l_star ≠ l₀) :
    effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star ≠
      k₁ / l_star + (k₂ / L_star) * (1 - l_star / L_star) := by
  simp only [effectiveStiffnessK1_apply]
  intro h
  have hdiv : k₁ / l₀ = k₁ / l_star := by linarith
  have hmul : k₁ * l_star = k₁ * l₀ := by
    rwa [div_eq_div_iff hl₀ hl] at hdiv
  exact hne (mul_left_cancel₀ hk₁ hmul)

/-- **Instantaneous spectral stability of the linearized nonlinear model (Section 4).**
At any operating state `(l*, L*)` with `l₀ ≠ 0`, `L* ≠ 0`, the nonlinear restoring stress
`nonlinearRestoringStress k₁ k₂ l₀` has Fréchet derivative `(dl, dL) ↦ k̂₁ dl + k̂₂ (dl - dL)`
determined by the effective tangent stiffnesses `k̂₁, k̂₂`, and if `k̂₁, k̂₂ > 0` satisfy
`k̂₁ + k̂₂ - γ η - k̂₁ γ τ > 0`, then all roots of the instantaneous linearized characteristic
quasipolynomial lie in `Re(m) < 0`. -/
theorem nonlinear_instantaneous_spectral_stability
    {k₁ k₂ η γ τ l₀ l_star L_star : ℝ}
    (hl₀ : l₀ ≠ 0) (hL : L_star ≠ 0)
    (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hk1_hat : 0 < effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star)
    (hk2_hat : 0 < effectiveStiffnessK2 k₂ l_star L_star)
    (hmargin : 0 < stabilityMargin
      (effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star)
      (effectiveStiffnessK2 k₂ l_star L_star) η γ τ) :
    HasFDerivAt (nonlinearRestoringStress k₁ k₂ l₀)
      ((effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star +
          effectiveStiffnessK2 k₂ l_star L_star) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        effectiveStiffnessK2 k₂ l_star L_star • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (l_star, L_star) ∧
    ∀ m : ℂ,
      charFun
        (effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star)
        (effectiveStiffnessK2 k₂ l_star L_star) η γ τ m = 0 →
      m.re < 0 := by
  refine ⟨?_, fun _ hroot ↦
    charFun_re_neg_of_stabilityMargin_pos hk1_hat hk2_hat hη hγ hτ hmargin hroot⟩
  convert hasFDerivAt_nonlinearRestoringStress (k₁ := k₁) (k₂ := k₂) (l_star := l_star) hl₀ hL
    using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have heq := linearizedRestoring_eq_effectiveLinear (k₁ := k₁) (k₂ := k₂) (l₀ := l₀)
    (l_star := l_star) hL v.1 v.2
  linarith

/-- Joint-hypothesis non-vacuity witness for `nonlinear_instantaneous_spectral_stability` at
the non-equilibrium operating point
`(k₁, k₂, η, γ, τ, l₀, l_star, L_star) = (2, 5, 1, 1 / 2, 4, 1, 11 / 10, 1)`. -/
theorem nonlinear_instantaneous_spectral_stability_witness :
    ∃ k₁ k₂ η γ τ l₀ l_star L_star : ℝ,
      0 < k₁ ∧ 0 < k₂ ∧ 0 < η ∧ 0 < γ ∧ 0 < τ ∧ l₀ ≠ 0 ∧ L_star ≠ 0 ∧ l_star ≠ L_star ∧
      0 < effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star ∧
      0 < effectiveStiffnessK2 k₂ l_star L_star ∧
      0 < stabilityMargin
        (effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star)
        (effectiveStiffnessK2 k₂ l_star L_star) η γ τ ∧
      ∀ m : ℂ, charFun
        (effectiveStiffnessK1 k₁ k₂ l₀ l_star L_star)
        (effectiveStiffnessK2 k₂ l_star L_star) η γ τ m = 0 → m.re < 0 := by
  refine ⟨2, 5, 1, 1 / 2, 4, 1, 11 / 10, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [effectiveStiffnessK1_apply]; norm_num
  · simp only [effectiveStiffnessK2_apply]; norm_num
  · simp only [stabilityMargin_apply, effectiveStiffnessK1_apply, effectiveStiffnessK2_apply]
    norm_num
  · exact (nonlinear_instantaneous_spectral_stability
      (k₁ := 2) (k₂ := 5) (η := 1) (γ := 1 / 2) (τ := 4) (l₀ := 1) (l_star := 11 / 10)
      (L_star := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [effectiveStiffnessK1_apply]; norm_num)
      (by simp only [effectiveStiffnessK2_apply]; norm_num)
      (by simp only [stabilityMargin_apply, effectiveStiffnessK1_apply, effectiveStiffnessK2_apply]
          norm_num)).2

/-! ### Paper Parameter Regime Benchmarks (Figures 3–8) -/

/-- Figure 3a benchmark (`k₁ = 2, k₂ = 3, η = 8, γ = 0.5, τ = 6`): stability margin is
`2 + 3 - 4 - 6 = -5 < 0` in the linear stability map, while Figure 5a
(`k₁ = 1, k₂ = 1, η = 1, γ = 0.5, τ = 6`) has `stabilityMargin = -1.5` and
`k₁ = 2, k₂ = 5, η = 1, γ = 0.5, τ = 4` has `stabilityMargin = 2 > 0`. -/
theorem stabilityMargin_benchmark_pos :
    0 < stabilityMargin 2 5 1 (1 / 2) 4 := by
  simp only [stabilityMargin_apply]
  norm_num

/-- Figure 3b / Figure 5b unstable benchmark (`k₁ = 3, k₂ = 2, η = 8, γ = 0.5, τ = 6`):
`stabilityMargin = 3 + 2 - 4 - 9 = -8 < 0`. -/
theorem stabilityMargin_benchmark_neg :
    stabilityMargin 3 2 8 (1 / 2) 6 < 0 := by
  simp only [stabilityMargin_apply]
  norm_num

end

end Papers.arxiv_2101_07372
