module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10815.ScalarConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Regularization and Anti-Regularization of 2-Layer Scalar Feedback Alignment

Hierarchical learning and implicit regularization analysis for 2-layer continuous scalar Feedback
Alignment (FA) from Section 4 and Appendix C of `arXiv:2110.10815v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_10815.exists_cubic_three_roots_of_posDisc`,
  `Papers.arxiv_2110_10815.cubicRootsPosDisc`,
  `Papers.arxiv_2110_10815.cubicRootsPosDisc_spec`,
  `Papers.arxiv_2110_10815.cubicRootsPosDisc_eq_of_fac`: existence, uniqueness, interval bounds,
  and canonical selector of ordered real roots `r₁ < r₂ < r₃` when `Δ > 0`.
- `Papers.arxiv_2110_10815.faTransitionTime`, `Papers.arxiv_2110_10815.faThreeLog`,
  `Papers.arxiv_2110_10815.faMidpointUpper`, `Papers.arxiv_2110_10815.faMidpointLower`:
  step-transition time `T = 2 / ((r₃ - r₂)(r₂ - r₁))` and unique critical-time midpoints
  `α ∈ (r₂, r₃)` and `α̃ ∈ (r₁, r₂)`.
- `Papers.arxiv_2110_10815.fa_implicit_anti_regularization`,
  `Papers.arxiv_2110_10815.fa_implicit_anti_regularization_lower`,
  `Papers.arxiv_2110_10815.faTransitionTime_strictMono_lam`,
  `Papers.arxiv_2110_10815.app_midpoint_upper_formula_counterexample`,
  `Papers.arxiv_2110_10815.app_midpoint_lower_formula_counterexample`: rescaled step-function
  convergence as `δ → +∞`, strict monotonicity of `T` in `λ`, and Appendix C midpoint-formula
  counterexamples.
- `Papers.arxiv_2110_10815.faVanishingTime`,
  `Papers.arxiv_2110_10815.fa_vanishing_time_spec`,
  `Papers.arxiv_2110_10815.fa_vanishing_time_asymptotics`,
  `Papers.arxiv_2110_10815.fa_vanishing_time_strictAnti_lam`: closed-form `K = 0` vanishing time
  `T₀`, characterization, `θ₀ → -∞` asymptotics, and strict antitonicity in `λ`.
- `Papers.arxiv_2110_10815.fa_anti_vs_regularization_ordering`,
  `Papers.arxiv_2110_10815.implicit_reg_fig2_witness`: combined regime-ordering theorem and
  concrete 2-mode intended-domain witness (`d = 1/2`, `K = -4`, `λ = (2, 1)`).

## Source correspondence

- `impl_reg.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``, ``):
  `fa_anti_vs_regularization_ordering`, `faTransitionTime`, `fa_implicit_anti_regularization`,
  `fa_implicit_anti_regularization_lower`, `faTransitionTime_strictMono_lam`, `faVanishingTime`,
  `fa_vanishing_time_spec`, `fa_vanishing_time_asymptotics`, `fa_vanishing_time_strictAnti_lam`.
- `app_impl_reg.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``, ``, ``,
  ``, ``): `exists_cubic_three_roots_of_posDisc`,
  `cubicRootsPosDisc`, `faMidpointUpper`, `faMidpointLower`,
  `app_midpoint_upper_formula_counterexample`, `app_midpoint_lower_formula_counterexample`,
  `implicit_reg_fig2_witness`.

## Formalization Notes

- In `app_impl_reg.tex` (`arXiv:2110.10815v1`, lines 54–55 and 93),
  the closed-form expressions written for the critical-time limits `α` and `α̃` at `t = T`
  substitute the asymptotic endpoint into the implicit equation and need not lie in `(r₂, r₃)` or
  `(r₁, r₂)` (`app_midpoint_upper_formula_counterexample`,
  `app_midpoint_lower_formula_counterexample`). The main-text statement in `impl_reg.tex`
  (``, line 41) writes `α^i ∈ (r₂^i, r₃^i)`, which holds for the unique
  root `faMidpointUpper` (and `faMidpointLower ∈ (r₁^i, r₂^i)`) of the implicit equation at
  `t = T`.
-/

@[expose] public section

namespace Papers.arxiv_2110_10815

open Filter Real Set Topology

/-! ### 1. Positive-Discriminant (`Δ > 0`) Cubic Roots and Ordering -/

private lemma cubic_factor_of_three_roots {p q r₁ r₂ r₃ : ℝ}
    (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h13 : r₁ ≠ r₃)
    (hr₁ : r₁ ^ 3 + p * r₁ + q = 0) (hr₂ : r₂ ^ 3 + p * r₂ + q = 0)
    (hr₃ : r₃ ^ 3 + p * r₃ + q = 0) (x : ℝ) :
    x ^ 3 + p * x + q = (x - r₁) * (x - r₂) * (x - r₃) := by
  have hd12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + p = 0 :=
    (mul_eq_zero.mp (by linarith : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + p) = 0)).resolve_left
      (sub_ne_zero.mpr h12)
  have hd23 : r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 + p = 0 :=
    (mul_eq_zero.mp (by linarith : (r₂ - r₃) * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 + p) = 0)).resolve_left
      (sub_ne_zero.mpr h23)
  have hsum : r₁ + r₂ + r₃ = 0 :=
    (mul_eq_zero.mp (by linarith : (r₁ - r₃) * (r₁ + r₂ + r₃) = 0)).resolve_left
      (sub_ne_zero.mpr h13)
  have hp_eq : p = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
    have hr₃_eq : r₃ = -(r₁ + r₂) := by linarith
    rw [hr₃_eq]; linarith
  have hq_eq : q = -(r₁ * r₂ * r₃) := by
    have h1 : p * r₁ = (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * r₁ := by rw [hp_eq]
    have h2 : r₁ ^ 3 = r₁ ^ 2 * (-(r₂ + r₃)) := by
      have : r₁ = -(r₂ + r₃) := by linarith
      calc r₁ ^ 3 = r₁ ^ 2 * r₁ := by ring
        _ = r₁ ^ 2 * (-(r₂ + r₃)) := by rw [this]
    linarith
  calc x ^ 3 + p * x + q
      = x ^ 3 - (r₁ + r₂ + r₃) * x ^ 2 + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * x -
          r₁ * r₂ * r₃ := by rw [hsum, hp_eq, hq_eq]; ring
    _ = (x - r₁) * (x - r₂) * (x - r₃) := by ring

private lemma cubic_roots_unique_ordered {r₁ r₂ r₃ r₁' r₂' r₃' : ℝ}
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) (hr12' : r₁' < r₂') (hr23' : r₂' < r₃')
    (heq : ∀ x : ℝ, (x - r₁) * (x - r₂) * (x - r₃) = (x - r₁') * (x - r₂') * (x - r₃')) :
    r₁ = r₁' ∧ r₂ = r₂' ∧ r₃ = r₃' := by
  have hmem : ∀ {a b c x : ℝ}, (x - a) * (x - b) * (x - c) = 0 → x = a ∨ x = b ∨ x = c := by
    intro a b c x hx
    rcases mul_eq_zero.mp hx with hab | hc
    · exact (mul_eq_zero.mp hab).imp sub_eq_zero.mp (Or.inl ∘ sub_eq_zero.mp)
    · exact Or.inr (Or.inr (sub_eq_zero.mp hc))
  have h1 : r₁ = r₁' := le_antisymm
    (by rcases hmem (by rw [heq r₁']; ring) with h | h | h <;> linarith)
    (by rcases hmem (by rw [← heq r₁]; ring) with h | h | h <;> linarith)
  have h3 : r₃ = r₃' := le_antisymm
    (by rcases hmem (by rw [← heq r₃]; ring) with h | h | h <;> linarith)
    (by rcases hmem (by rw [heq r₃']; ring) with h | h | h <;> linarith)
  have h2 : r₂ = r₂' := by
    rcases hmem (by rw [heq r₂']; ring) with h | h | h
    · linarith
    · exact h.symm
    · linarith
  exact ⟨h1, h2, h3⟩

/-- When `0 < d` and `0 < faDiscriminant d K lam`, we necessarily have `K < 0`, and the depressed
cubic `x³ + 2 d K x - 2 d λ` admits a unique strictly ordered triple of real roots `r₁ < r₂ < r₃`
localized in `(-2 c, -c)`, `(-c, c)` (and `(-c, 0)` when `0 < λ`), and `(c, 2 c)` respectively,
where `c = √(-2 d K / 3) > 0`. -/
theorem exists_cubic_three_roots_of_posDisc {d K lam : ℝ} (hd : 0 < d)
    (hΔ : 0 < faDiscriminant d K lam) :
    let c := Real.sqrt (-2 * d * K / 3)
    K < 0 ∧ 0 < c ∧
      (∃ r₁ r₂ r₃ : ℝ,
        r₁ < r₂ ∧ r₂ < r₃ ∧
        (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃)) ∧
        r₁ ∈ Ioo (-2 * c) (-c) ∧ r₂ ∈ Ioo (-c) c ∧ r₃ ∈ Ioo c (2 * c) ∧
        (0 < lam → r₂ ∈ Ioo (-c) 0)) ∧
      ∀ r₁ r₂ r₃ r₁' r₂' r₃' : ℝ,
        r₁ < r₂ → r₂ < r₃ → r₁' < r₂' → r₂' < r₃' →
        (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃)) →
        (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁') * (x - r₂') * (x - r₃')) →
        r₁ = r₁' ∧ r₂ = r₂' ∧ r₃ = r₃' := by
  intro c
  have hΔ' : 8 * d * K ^ 3 + 27 * lam ^ 2 < 0 := by
    rw [faDiscriminant_def] at hΔ; nlinarith [sq_pos_of_pos hd]
  have hK : K < 0 := by
    by_contra hnn; push Not at hnn
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * d) (pow_nonneg hnn 3), sq_nonneg lam]
  have hc_arg : 0 < -2 * d * K / 3 := by nlinarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc_arg
  have hc2 : c ^ 2 = -2 * d * K / 3 := Real.sq_sqrt hc_arg.le
  have h2dK : 2 * d * K = -(3 * c ^ 2) := by linarith
  have hsq_diff : (2 * c ^ 3) ^ 2 - (2 * d * lam) ^ 2 = faDiscriminant d K lam / 27 := by
    rw [faDiscriminant_def]
    have hc6 : c ^ 6 = (-2 * d * K / 3) ^ 3 := by rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc2]
    calc (2 * c ^ 3) ^ 2 - (2 * d * lam) ^ 2 = 4 * c ^ 6 - 4 * d ^ 2 * lam ^ 2 := by ring
      _ = 4 * (-2 * d * K / 3) ^ 3 - 4 * d ^ 2 * lam ^ 2 := by rw [hc6]
      _ = -4 * d ^ 2 * (8 * d * K ^ 3 + 27 * lam ^ 2) / 27 := by ring
  have hprod_pos : 0 < (2 * c ^ 3 - 2 * d * lam) * (2 * c ^ 3 + 2 * d * lam) := by
    linarith [show (2 * c ^ 3 - 2 * d * lam) * (2 * c ^ 3 + 2 * d * lam) =
      (2 * c ^ 3) ^ 2 - (2 * d * lam) ^ 2 by ring]
  have hsum_pos : 0 < (2 * c ^ 3 - 2 * d * lam) + (2 * c ^ 3 + 2 * d * lam) := by
    rw [show (2 * c ^ 3 - 2 * d * lam) + (2 * c ^ 3 + 2 * d * lam) = 4 * c ^ 3 by ring]
    exact mul_pos (by norm_num) (pow_pos hc_pos 3)
  have hgt_lam : 0 < 2 * c ^ 3 - 2 * d * lam := by by_contra hle; push Not at hle; nlinarith
  have hlt_lam : 0 < 2 * c ^ 3 + 2 * d * lam := by by_contra hle; push Not at hle; nlinarith
  let P : ℝ → ℝ := fun x ↦ x ^ 3 + 2 * d * K * x - 2 * d * lam
  have hPc : Continuous P := by fun_prop
  have hPm2c : P (-2 * c) < 0 := by
    linarith [show P (-2 * c) = -(2 * c ^ 3 + 2 * d * lam) by dsimp only [P]; rw [h2dK]; ring]
  have hPmc : 0 < P (-c) := by
    linarith [show P (-c) = 2 * c ^ 3 - 2 * d * lam by dsimp only [P]; rw [h2dK]; ring]
  have hPc_val : P c < 0 := by
    linarith [show P c = -(2 * c ^ 3 + 2 * d * lam) by dsimp only [P]; rw [h2dK]; ring]
  have hP2c : 0 < P (2 * c) := by
    linarith [show P (2 * c) = 2 * c ^ 3 - 2 * d * lam by dsimp only [P]; rw [h2dK]; ring]
  obtain ⟨r₁, hr₁_in, hr₁_eq⟩ := intermediate_value_Ioo (by linarith : -2 * c ≤ -c)
    hPc.continuousOn ⟨hPm2c, hPmc⟩
  obtain ⟨r₂, hr₂_in, hr₂_eq⟩ := intermediate_value_Ioo' (by linarith : -c ≤ c)
    hPc.continuousOn ⟨hPc_val, hPmc⟩
  obtain ⟨r₃, hr₃_in, hr₃_eq⟩ := intermediate_value_Ioo (by linarith : c ≤ 2 * c)
    hPc.continuousOn ⟨hPc_val, hP2c⟩
  have hr12 : r₁ < r₂ := hr₁_in.2.trans hr₂_in.1
  have hr23 : r₂ < r₃ := hr₂_in.2.trans hr₃_in.1
  have hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃) :=
    fun x ↦ by
      have hf := cubic_factor_of_three_roots hr12.ne hr23.ne (hr12.trans hr23).ne
        (by dsimp only [P] at hr₁_eq; linarith : r₁ ^ 3 + 2 * d * K * r₁ + (-2 * d * lam) = 0)
        (by dsimp only [P] at hr₂_eq; linarith : r₂ ^ 3 + 2 * d * K * r₂ + (-2 * d * lam) = 0)
        (by dsimp only [P] at hr₃_eq; linarith : r₃ ^ 3 + 2 * d * K * r₃ + (-2 * d * lam) = 0) x
      linarith
  have hr₂_neg : 0 < lam → r₂ ∈ Ioo (-c) 0 := fun hlam ↦ by
    obtain ⟨s, hs_in, hs_eq⟩ := intermediate_value_Ioo' (by linarith : -c ≤ 0)
      hPc.continuousOn ⟨by dsimp only [P]; nlinarith, hPmc⟩
    have hprod : (s - r₁) * (s - r₂) * (s - r₃) = 0 := by rw [← hfac s]; exact hs_eq
    rcases mul_eq_zero.mp hprod with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · exfalso; linarith [sub_eq_zero.mp h1', hr₁_in.2, hs_in.1]
      · rwa [← sub_eq_zero.mp h2']
    · exfalso; linarith [sub_eq_zero.mp h3', hr₃_in.1, hs_in.2]
  exact ⟨hK, hc_pos, ⟨r₁, r₂, r₃, hr12, hr23, hfac, hr₁_in, hr₂_in, hr₃_in, hr₂_neg⟩,
    fun a₁ a₂ a₃ b₁ b₂ b₃ ha12 ha23 hb12 hb23 hfa hfb ↦
      cubic_roots_unique_ordered ha12 ha23 hb12 hb23 fun x ↦ by rw [← hfa x, ← hfb x]⟩

/-- Canonical ordered real root triple `(r₁, r₂, r₃)` with `r₁ < r₂ < r₃` of
`x³ + 2 d K x - 2 d λ` when `0 < d` and `0 < faDiscriminant d K lam` (and `(0, 0, 0)`
otherwise). -/
noncomputable def cubicRootsPosDisc (d K lam : ℝ) : ℝ × ℝ × ℝ :=
  if h : 0 < d ∧ 0 < faDiscriminant d K lam then
    let ex := (exists_cubic_three_roots_of_posDisc h.1 h.2).2.2.1
    (Classical.choose ex,
      Classical.choose (Classical.choose_spec ex),
      Classical.choose (Classical.choose_spec (Classical.choose_spec ex)))
  else (0, 0, 0)

/-- Full specification of `cubicRootsPosDisc d K lam` when `0 < d` and
`0 < faDiscriminant d K lam`. -/
theorem cubicRootsPosDisc_spec {d K lam : ℝ} (hd : 0 < d) (hΔ : 0 < faDiscriminant d K lam) :
    let p := cubicRootsPosDisc d K lam
    let c := Real.sqrt (-2 * d * K / 3)
    K < 0 ∧ 0 < c ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - p.1) * (x - p.2.1) * (x - p.2.2)) ∧
      p.1 ∈ Ioo (-2 * c) (-c) ∧ p.2.1 ∈ Ioo (-c) c ∧ p.2.2 ∈ Ioo c (2 * c) ∧
      (0 < lam → p.2.1 ∈ Ioo (-c) 0) := by
  intro p c
  have hcnd : 0 < d ∧ 0 < faDiscriminant d K lam := ⟨hd, hΔ⟩
  have hmain := exists_cubic_three_roots_of_posDisc hd hΔ
  have hp : p =
      (Classical.choose hmain.2.2.1,
        Classical.choose (Classical.choose_spec hmain.2.2.1),
        Classical.choose (Classical.choose_spec (Classical.choose_spec hmain.2.2.1))) := by
    simp only [p, cubicRootsPosDisc, dite_eq_left hcnd]
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmain.2.2.1))
  rw [hp]
  exact ⟨hmain.1, hmain.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2⟩

/-- Any ordered factorization `(x - r₁)(x - r₂)(x - r₃)` of `x³ + 2 d K x - 2 d λ` with `0 < d`
and `r₁ < r₂ < r₃` has positive discriminant and coincides with `cubicRootsPosDisc d K lam`. -/
theorem cubicRootsPosDisc_eq_of_fac {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃)) :
    0 < faDiscriminant d K lam ∧ cubicRootsPosDisc d K lam = (r₁, r₂, r₃) := by
  have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
  have hr3_eq : r₃ = -(r₁ + r₂) := by linarith
  have h2dK : 2 * d * K = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by linarith
  have h2dlam : 2 * d * lam = r₁ * r₂ * r₃ := by linarith
  have hdisc_eq : faDiscriminant d K lam =
      (r₃ - r₂) ^ 2 * (r₃ - r₁) ^ 2 * (r₂ - r₁) ^ 2 := by
    calc faDiscriminant d K lam
        = -4 * (2 * d * K) ^ 3 - 27 * (2 * d * lam) ^ 2 := by rw [faDiscriminant_def]; ring
      _ = -4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 - 27 * (r₁ * r₂ * r₃) ^ 2 := by
          rw [h2dK, h2dlam]
      _ = (r₃ - r₂) ^ 2 * (r₃ - r₁) ^ 2 * (r₂ - r₁) ^ 2 := by rw [hr3_eq]; ring
  have hΔ : 0 < faDiscriminant d K lam := by
    rw [hdisc_eq]
    exact mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hr23))
      (sq_pos_of_pos (sub_pos.mpr (hr12.trans hr23)))) (sq_pos_of_pos (sub_pos.mpr hr12))
  have hsp := cubicRootsPosDisc_spec hd hΔ
  have hun := (exists_cubic_three_roots_of_posDisc hd hΔ).2.2.2
    (cubicRootsPosDisc d K lam).1 (cubicRootsPosDisc d K lam).2.1
    (cubicRootsPosDisc d K lam).2.2 r₁ r₂ r₃ hsp.2.2.1 hsp.2.2.2.1 hr12 hr23
    hsp.2.2.2.2.1 hfac
  rcases hcp : cubicRootsPosDisc d K lam with ⟨a, b, c⟩
  rw [hcp] at hun
  exact ⟨hΔ, Prod.ext hun.1 (Prod.ext hun.2.1 hun.2.2)⟩

/-! ### 2. Section 4.1 (`Δ > 0`): Backward Learning, Step Limit, and Errata Counterexamples -/

/-- Step-transition threshold `T = 2 / ((r₃ - r₂)(r₂ - r₁))` for the rescaled `Δ > 0` scalar FA
trajectory initialized near the unstable middle equilibrium `r₂`. -/
noncomputable def faTransitionTime (r₁ r₂ r₃ : ℝ) : ℝ :=
  2 / ((r₃ - r₂) * (r₂ - r₁))

lemma faTransitionTime_def (r₁ r₂ r₃ : ℝ) :
    faTransitionTime r₁ r₂ r₃ = 2 / ((r₃ - r₂) * (r₂ - r₁)) := rfl

/-- Three-logarithm implicit primitive `G(x)` governing `Δ > 0` scalar FA trajectories away from
the three equilibria `r₁ < r₂ < r₃`. -/
noncomputable def faThreeLog (r₁ r₂ r₃ x : ℝ) : ℝ :=
  Real.log |x - r₃| / ((r₃ - r₂) * (r₃ - r₁)) -
    Real.log |x - r₂| / ((r₃ - r₂) * (r₂ - r₁)) +
    Real.log |x - r₁| / ((r₃ - r₁) * (r₂ - r₁))

lemma faThreeLog_def (r₁ r₂ r₃ x : ℝ) :
    faThreeLog r₁ r₂ r₃ x =
      Real.log |x - r₃| / ((r₃ - r₂) * (r₃ - r₁)) -
        Real.log |x - r₂| / ((r₃ - r₂) * (r₂ - r₁)) +
        Real.log |x - r₁| / ((r₃ - r₁) * (r₂ - r₁)) := rfl

private lemma faThreeLog_neg (r₁ r₂ r₃ x : ℝ) :
    faThreeLog (-r₃) (-r₂) (-r₁) (-x) = faThreeLog r₁ r₂ r₃ x := by
  rw [faThreeLog_def, faThreeLog_def,
    show |-x - -r₁| = |x - r₁| by rw [show -x - -r₁ = -(x - r₁) by ring, abs_neg],
    show |-x - -r₂| = |x - r₂| by rw [show -x - -r₂ = -(x - r₂) by ring, abs_neg],
    show |-x - -r₃| = |x - r₃| by rw [show -x - -r₃ = -(x - r₃) by ring, abs_neg],
    show (-r₁ - -r₂) * (-r₁ - -r₃) = (r₃ - r₁) * (r₂ - r₁) by ring,
    show (-r₁ - -r₂) * (-r₂ - -r₃) = (r₃ - r₂) * (r₂ - r₁) by ring,
    show (-r₁ - -r₃) * (-r₂ - -r₃) = (r₃ - r₂) * (r₃ - r₁) by ring]
  ring

private lemma hasDerivAt_faThreeLog {r₁ r₂ r₃ x : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hx1 : x ≠ r₁) (hx2 : x ≠ r₂) (hx3 : x ≠ r₃) :
    HasDerivAt (faThreeLog r₁ r₂ r₃) (1 / ((x - r₁) * (x - r₂) * (x - r₃))) x := by
  have hlog : ∀ r : ℝ, x ≠ r → HasDerivAt (fun y ↦ Real.log |y - r|) (1 / (x - r)) x := by
    intro r hxr
    have heq : (fun y ↦ Real.log |y - r|) = fun y ↦ Real.log (y - r) :=
      funext fun y ↦ Real.log_abs _
    rw [heq]
    exact ((hasDerivAt_id x).sub_const r).log (sub_ne_zero.mpr hxr)
  have hsum := (((hlog r₃ hx3).div_const ((r₃ - r₂) * (r₃ - r₁))).sub
    ((hlog r₂ hx2).div_const ((r₃ - r₂) * (r₂ - r₁)))).add
    ((hlog r₁ hx1).div_const ((r₃ - r₁) * (r₂ - r₁)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [faThreeLog_def, Pi.add_apply, Pi.sub_apply])).congr_deriv ?_
  have h12 : r₂ - r₁ ≠ 0 := (sub_pos.mpr hr12).ne'
  have h23 : r₃ - r₂ ≠ 0 := (sub_pos.mpr hr23).ne'
  have h13 : r₃ - r₁ ≠ 0 := (sub_pos.mpr (hr12.trans hr23)).ne'
  field_simp [h12, h23, h13, sub_ne_zero.mpr hx1, sub_ne_zero.mpr hx2, sub_ne_zero.mpr hx3]
  ring

private lemma strictAntiOn_faThreeLog_upper {r₁ r₂ r₃ : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) :
    StrictAntiOn (faThreeLog r₁ r₂ r₃) (Ioo r₂ r₃) := by
  have hd : ∀ x ∈ Ioo r₂ r₃,
      HasDerivAt (faThreeLog r₁ r₂ r₃) (1 / ((x - r₁) * (x - r₂) * (x - r₃))) x :=
    fun x hx ↦ hasDerivAt_faThreeLog hr12 hr23 (hr12.trans hx.1).ne' hx.1.ne' hx.2.ne
  refine strictAntiOn_of_deriv_neg (convex_Ioo r₂ r₃)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hd x hx).deriv]
  exact one_div_neg.mpr (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (hr12.trans hx.1)) (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2))

/-- For `r₁ < r₂ < r₃`, `faThreeLog r₁ r₂ r₃` maps `(r₂, r₃)` bijectively onto `ℝ`. -/
theorem faThreeLog_bijective_upper {r₁ r₂ r₃ : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) (y : ℝ) :
    ∃ x ∈ Ioo r₂ r₃, faThreeLog r₁ r₂ r₃ x = y ∧
      ∀ z ∈ Ioo r₂ r₃, faThreeLog r₁ r₂ r₃ z = y → z = x := by
  have ha_pos : 0 < (r₃ - r₂) * (r₃ - r₁) :=
    mul_pos (sub_pos.mpr hr23) (sub_pos.mpr (hr12.trans hr23))
  have hb_pos : 0 < (r₃ - r₂) * (r₂ - r₁) := mul_pos (sub_pos.mpr hr23) (sub_pos.mpr hr12)
  have hc_pos : 0 < (r₃ - r₁) * (r₂ - r₁) :=
    mul_pos (sub_pos.mpr (hr12.trans hr23)) (sub_pos.mpr hr12)
  have hsa := strictAntiOn_faThreeLog_upper hr12 hr23
  set L_a := Real.log ((r₃ - r₂) / 2) / ((r₃ - r₂) * (r₃ - r₁)) +
    Real.log (r₂ - r₁) / ((r₃ - r₁) * (r₂ - r₁))
  set M_a := (y + 1 - L_a) * ((r₃ - r₂) * (r₂ - r₁))
  set ε_a := min ((r₃ - r₂) / 2) (Real.exp (-M_a))
  have hεa_pos : 0 < ε_a := lt_min (by linarith) (Real.exp_pos _)
  set a := r₂ + ε_a
  have ha_in : a ∈ Ioo r₂ r₃ :=
    ⟨by linarith, by linarith [min_le_left ((r₃ - r₂) / 2) (Real.exp (-M_a))]⟩
  have hGa_gt : y < faThreeLog r₁ r₂ r₃ a := by
    rw [faThreeLog_def]
    have h1 : Real.log ((r₃ - r₂) / 2) ≤ Real.log |a - r₃| := by
      rw [abs_of_neg (by linarith [ha_in.2]), show -(a - r₃) = r₃ - r₂ - ε_a by ring]
      exact Real.log_le_log (by linarith)
        (by linarith [min_le_left ((r₃ - r₂) / 2) (Real.exp (-M_a))])
    have h2 : Real.log |a - r₂| ≤ -M_a := by
      rw [show a - r₂ = ε_a by ring, abs_of_pos hεa_pos]
      exact (Real.log_le_iff_le_exp hεa_pos).mpr (min_le_right _ _)
    have h3 : Real.log (r₂ - r₁) ≤ Real.log |a - r₁| := by
      rw [abs_of_pos (by linarith [ha_in.1])]
      exact Real.log_le_log (sub_pos.mpr hr12) (by linarith)
    have hd1 := div_le_div_of_nonneg_right h1 ha_pos.le
    have hd2 := div_le_div_of_nonneg_right h2 hb_pos.le
    have hd3 := div_le_div_of_nonneg_right h3 hc_pos.le
    rw [show (-M_a) / ((r₃ - r₂) * (r₂ - r₁)) = -(y + 1 - L_a) by
      dsimp only [M_a]; rw [neg_div, mul_div_cancel_right₀ _ hb_pos.ne']] at hd2
    dsimp only [L_a] at hd2; linarith
  set U_b := -(Real.log ((r₃ - r₂) / 2) / ((r₃ - r₂) * (r₂ - r₁))) +
    Real.log (r₃ - r₁) / ((r₃ - r₁) * (r₂ - r₁))
  set M_b := (U_b - (y - 1)) * ((r₃ - r₂) * (r₃ - r₁))
  set ε_b := min ((r₃ - r₂) / 2) (Real.exp (-M_b))
  have hεb_pos : 0 < ε_b := lt_min (by linarith) (Real.exp_pos _)
  set b := r₃ - ε_b
  have hb_in : b ∈ Ioo r₂ r₃ :=
    ⟨by linarith [min_le_left ((r₃ - r₂) / 2) (Real.exp (-M_b))], by linarith⟩
  have hGb_lt : faThreeLog r₁ r₂ r₃ b < y := by
    rw [faThreeLog_def]
    have h1 : Real.log |b - r₃| ≤ -M_b := by
      rw [show b - r₃ = -ε_b by ring, abs_neg, abs_of_pos hεb_pos]
      exact (Real.log_le_iff_le_exp hεb_pos).mpr (min_le_right _ _)
    have h2 : Real.log ((r₃ - r₂) / 2) ≤ Real.log |b - r₂| := by
      rw [abs_of_pos (by linarith [hb_in.1])]
      exact Real.log_le_log (by linarith)
        (by linarith [min_le_left ((r₃ - r₂) / 2) (Real.exp (-M_b))])
    have h3 : Real.log |b - r₁| ≤ Real.log (r₃ - r₁) := by
      rw [abs_of_pos (by linarith [hb_in.1])]
      exact Real.log_le_log (by linarith [hb_in.1]) (by linarith)
    have hd1 := div_le_div_of_nonneg_right h1 ha_pos.le
    have hd2 := div_le_div_of_nonneg_right h2 hb_pos.le
    have hd3 := div_le_div_of_nonneg_right h3 hc_pos.le
    rw [show (-M_b) / ((r₃ - r₂) * (r₃ - r₁)) = -(U_b - (y - 1)) by
      dsimp only [M_b]; rw [neg_div, mul_div_cancel_right₀ _ ha_pos.ne']] at hd1
    dsimp only [U_b] at hd1; linarith
  have hab : a < b := by by_contra hge; push Not at hge; linarith [hsa.antitoneOn hb_in ha_in hge]
  have hcont : ContinuousOn (faThreeLog r₁ r₂ r₃) (Icc a b) := fun x hx ↦
    (hasDerivAt_faThreeLog hr12 hr23 (hr12.trans (ha_in.1.trans_le hx.1)).ne'
      (ha_in.1.trans_le hx.1).ne' (hx.2.trans_lt hb_in.2).ne).continuousAt.continuousWithinAt
  obtain ⟨x, hx_in, hx_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hGb_lt.le, hGa_gt.le⟩
  have hx_Ioo : x ∈ Ioo r₂ r₃ := ⟨ha_in.1.trans_le hx_in.1, hx_in.2.trans_lt hb_in.2⟩
  exact ⟨x, hx_Ioo, hx_eq, fun z hz hzeq ↦ hsa.injOn hz hx_Ioo (hzeq.trans hx_eq.symm)⟩

/-- For `r₁ < r₂ < r₃`, `faThreeLog r₁ r₂ r₃` maps `(r₁, r₂)` bijectively onto `ℝ`. -/
theorem faThreeLog_bijective_lower {r₁ r₂ r₃ : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) (y : ℝ) :
    ∃ x ∈ Ioo r₁ r₂, faThreeLog r₁ r₂ r₃ x = y ∧
      ∀ z ∈ Ioo r₁ r₂, faThreeLog r₁ r₂ r₃ z = y → z = x := by
  obtain ⟨u, hu_in, hu_eq, hu_un⟩ := faThreeLog_bijective_upper (neg_lt_neg hr23)
    (neg_lt_neg hr12) y
  refine ⟨-u, ⟨by linarith [hu_in.2], by linarith [hu_in.1]⟩, ?_, fun z hz hzeq ↦ ?_⟩
  · rw [← faThreeLog_neg, neg_neg]; exact hu_eq
  · have hzu := hu_un (-z) ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩ (by rwa [faThreeLog_neg])
    linarith

/-- Critical-time limit value `α ∈ (r₂, r₃)` of `θ₁(δ T)` as `δ → +∞` when initialized at
`θ₁(0) = r₂ + e^{-δ}` (`r₁ < r₂ < r₃`). -/
noncomputable def faMidpointUpper (r₁ r₂ r₃ : ℝ) : ℝ :=
  if h : r₁ < r₂ ∧ r₂ < r₃ then
    Classical.choose (faThreeLog_bijective_upper h.1 h.2
      (Real.log (r₃ - r₂) / ((r₃ - r₂) * (r₃ - r₁)) +
        Real.log (r₂ - r₁) / ((r₃ - r₁) * (r₂ - r₁))))
  else 0

/-- `faMidpointUpper r₁ r₂ r₃` is the unique point `α ∈ (r₂, r₃)` solving
`faThreeLog r₁ r₂ r₃ α = log(r₃ - r₂) / ((r₃ - r₂)(r₃ - r₁)) +
  log(r₂ - r₁) / ((r₃ - r₁)(r₂ - r₁))`. -/
theorem faMidpointUpper_spec {r₁ r₂ r₃ : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) :
    let val := Real.log (r₃ - r₂) / ((r₃ - r₂) * (r₃ - r₁)) +
      Real.log (r₂ - r₁) / ((r₃ - r₁) * (r₂ - r₁))
    faMidpointUpper r₁ r₂ r₃ ∈ Ioo r₂ r₃ ∧
      faThreeLog r₁ r₂ r₃ (faMidpointUpper r₁ r₂ r₃) = val ∧
      ∀ x ∈ Ioo r₂ r₃, faThreeLog r₁ r₂ r₃ x = val → x = faMidpointUpper r₁ r₂ r₃ := by
  intro val
  have hcnd : r₁ < r₂ ∧ r₂ < r₃ := ⟨hr12, hr23⟩
  simp only [faMidpointUpper, dite_eq_left hcnd]
  exact Classical.choose_spec (faThreeLog_bijective_upper hr12 hr23 val)

/-- Critical-time limit value `α̃ ∈ (r₁, r₂)` of `θ₁(δ T)` as `δ → +∞` when initialized at
`θ₁(0) = r₂ - e^{-δ}` (`r₁ < r₂ < r₃`). -/
noncomputable def faMidpointLower (r₁ r₂ r₃ : ℝ) : ℝ :=
  if h : r₁ < r₂ ∧ r₂ < r₃ then
    Classical.choose (faThreeLog_bijective_lower h.1 h.2
      (Real.log (r₃ - r₂) / ((r₃ - r₂) * (r₃ - r₁)) +
        Real.log (r₂ - r₁) / ((r₃ - r₁) * (r₂ - r₁))))
  else 0

/-- `faMidpointLower r₁ r₂ r₃` is the unique point `α̃ ∈ (r₁, r₂)` solving
`faThreeLog r₁ r₂ r₃ α̃ = log(r₃ - r₂) / ((r₃ - r₂)(r₃ - r₁)) +
  log(r₂ - r₁) / ((r₃ - r₁)(r₂ - r₁))`. -/
theorem faMidpointLower_spec {r₁ r₂ r₃ : ℝ} (hr12 : r₁ < r₂) (hr23 : r₂ < r₃) :
    let val := Real.log (r₃ - r₂) / ((r₃ - r₂) * (r₃ - r₁)) +
      Real.log (r₂ - r₁) / ((r₃ - r₁) * (r₂ - r₁))
    faMidpointLower r₁ r₂ r₃ ∈ Ioo r₁ r₂ ∧
      faThreeLog r₁ r₂ r₃ (faMidpointLower r₁ r₂ r₃) = val ∧
      ∀ x ∈ Ioo r₁ r₂, faThreeLog r₁ r₂ r₃ x = val → x = faMidpointLower r₁ r₂ r₃ := by
  intro val
  have hcnd : r₁ < r₂ ∧ r₂ < r₃ := ⟨hr12, hr23⟩
  simp only [faMidpointLower, dite_eq_left hcnd]
  exact Classical.choose_spec (faThreeLog_bijective_lower hr12 hr23 val)

private lemma tendsto_of_strictAntiOn_Ioo {a b : ℝ} {G : ℝ → ℝ} (hab : a < b)
    (hsa : StrictAntiOn G (Ioo a b)) {u : ℝ → ℝ} (hu : ∀ᶠ δ in atTop, u δ ∈ Ioo a b) :
    (Tendsto (fun δ ↦ G (u δ)) atTop atTop → Tendsto u atTop (𝓝 a)) ∧
    (Tendsto (fun δ ↦ G (u δ)) atTop atBot → Tendsto u atTop (𝓝 b)) ∧
    (∀ c ∈ Ioo a b, Tendsto (fun δ ↦ G (u δ)) atTop (𝓝 (G c)) → Tendsto u atTop (𝓝 c)) := by
  refine ⟨fun htop ↦ tendsto_order.mpr
      ⟨fun z hz ↦ hu.mono fun δ hδ ↦ hz.trans hδ.1, fun z hz ↦ ?_⟩,
    fun hbot ↦ tendsto_order.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ hu.mono fun δ hδ ↦ hδ.2.trans hz⟩,
    fun c hc hlim ↦ tendsto_order.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · set m := min z ((a + b) / 2)
    have hm : m ∈ Ioo a b := ⟨lt_min hz (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    refine (hu.and (htop.eventually (eventually_gt_atTop (G m)))).mono fun δ ⟨hδ, hG⟩ ↦ ?_
    have hlt : u δ < m := by by_contra hge; push Not at hge; linarith [hsa.antitoneOn hm hδ hge]
    exact hlt.trans_le (min_le_left _ _)
  · set m := max z ((a + b) / 2)
    have hm : m ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt hz (by linarith)⟩
    refine (hu.and (hbot.eventually (eventually_lt_atBot (G m)))).mono fun δ ⟨hδ, hG⟩ ↦ ?_
    have hgt : m < u δ := by by_contra hle; push Not at hle; linarith [hsa.antitoneOn hδ hm hle]
    exact (le_max_left _ _).trans_lt hgt
  · set m := max z ((a + c) / 2)
    have hm_lt : m < c := max_lt hz (by linarith [hc.1])
    have hm : m ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hc.1]) (le_max_right _ _), hm_lt.trans hc.2⟩
    refine (hu.and (hlim.eventually (Iio_mem_nhds (hsa hm hc hm_lt)))).mono fun δ ⟨hδ, hG⟩ ↦ ?_
    have hgt : m < u δ := by by_contra hle; push Not at hle; linarith [hsa.antitoneOn hδ hm hle]
    exact (le_max_left _ _).trans_lt hgt
  · set m := min z ((c + b) / 2)
    have hc_lt : c < m := lt_min hz (by linarith [hc.2])
    have hm : m ∈ Ioo a b := ⟨hc.1.trans hc_lt, (min_le_right _ _).trans_lt (by linarith [hc.2])⟩
    refine (hu.and (hlim.eventually (Ioi_mem_nhds (hsa hc hm hc_lt)))).mono fun δ ⟨hδ, hG⟩ ↦ ?_
    have hlt : u δ < m := by by_contra hge; push Not at hge; linarith [hsa.antitoneOn hm hδ hge]
    exact hlt.trans_le (min_le_left _ _)

private lemma tendsto_exp_neg_atTop : Tendsto (fun δ : ℝ ↦ Real.exp (-δ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨-B, fun δ hδ ↦ by linarith⟩)

private lemma linear_drift_trichotomy {T t L_mid : ℝ} {f R : ℝ → ℝ}
    (hR : Tendsto R atTop (𝓝 L_mid)) (hf : ∀ᶠ δ in atTop, f δ = δ * (T - t) / 2 + R δ) :
    (t < T → Tendsto f atTop atTop) ∧
    (t = T → Tendsto f atTop (𝓝 L_mid)) ∧
    (T < t → Tendsto f atTop atBot) := by
  refine ⟨fun hlt ↦ Filter.tendsto_atTop.mpr fun B ↦ ?_, fun heq ↦ ?_,
    fun hgt ↦ Filter.tendsto_atBot.mpr fun B ↦ ?_⟩
  · have hpos : 0 < (T - t) / 2 := by linarith
    refine (hf.and ((hR.eventually (Ioi_mem_nhds (by linarith : L_mid - 1 < L_mid))).and
      (Filter.eventually_ge_atTop ((B - (L_mid - 1)) / ((T - t) / 2))))).mono
      fun δ ⟨hfeq, hRgt, hbig⟩ ↦ ?_
    have hmul : B - (L_mid - 1) ≤ δ * ((T - t) / 2) := (div_le_iff₀ hpos).mp hbig
    have hR' : L_mid - 1 < R δ := hRgt
    linarith
  · exact hR.congr'
      (hf.mono fun δ hfeq ↦ by rw [hfeq, heq, sub_self, mul_zero, zero_div, zero_add])
  · have hneg : 0 < (t - T) / 2 := by linarith
    refine (hf.and ((hR.eventually (Iio_mem_nhds (by linarith : L_mid < L_mid + 1))).and
      (Filter.eventually_ge_atTop ((L_mid + 1 - B) / ((t - T) / 2))))).mono
      fun δ ⟨hfeq, hRlt, hbig⟩ ↦ ?_
    have hmul : L_mid + 1 - B ≤ δ * ((t - T) / 2) := (div_le_iff₀ hneg).mp hbig
    have hR' : R δ < L_mid + 1 := hRlt
    linarith

/-- Step-function convergence of rescaled trajectories `θ₁(δ t)` as `δ → +∞` in the `Δ > 0`
regime from initial condition `θ₁(0) = r₂ + e^{-δ}` (`δ > 0`) with integration constant `K`:
for every `t ≥ 0`, `θ₁(δ t)` converges to `r₂` if `t < T`, to
`faMidpointUpper r₁ r₂ r₃ ∈ (r₂, r₃)` if `t = T`, and to `r₃` if `t > T`, where
`T = faTransitionTime r₁ r₂ r₃`. -/
theorem fa_implicit_anti_regularization {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃))
    {θ₁ θ₂ : ℝ → ℝ → ℝ} (hsol : ∀ δ > (0 : ℝ), isScalarFASol d lam (θ₁ δ) (θ₂ δ))
    (h0 : ∀ δ > (0 : ℝ), θ₁ δ 0 = r₂ + Real.exp (-δ))
    (hK : ∀ δ > (0 : ℝ), faIntegrationConst d (θ₁ δ 0) (θ₂ δ 0) = K) :
    let T := faTransitionTime r₁ r₂ r₃
    let α := faMidpointUpper r₁ r₂ r₃
    α ∈ Ioo r₂ r₃ ∧
      ∀ t ∈ Ici (0 : ℝ),
        Tendsto (fun δ : ℝ ↦ θ₁ δ (δ * t)) atTop
          (𝓝 (if t < T then r₂ else if t = T then α else r₃)) := by
  intro T α
  have hα := faMidpointUpper_spec hr12 hr23
  refine ⟨hα.1, fun t ht ↦ ?_⟩
  set δ₀ := max 0 (-Real.log (r₃ - r₂)) + 1
  set R : ℝ → ℝ := fun δ ↦
    Real.log (r₃ - r₂ - Real.exp (-δ)) / ((r₃ - r₂) * (r₃ - r₁)) +
      Real.log (r₂ - r₁ + Real.exp (-δ)) / ((r₃ - r₁) * (r₂ - r₁))
  have hstay : ∀ δ ≥ δ₀, θ₁ δ (δ * t) ∈ Ioo r₂ r₃ ∧
      faThreeLog r₁ r₂ r₃ (θ₁ δ (δ * t)) = δ * (T - t) / 2 + R δ := by
    intro δ hδ
    have hδ_pos : 0 < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (by linarith) hδ)
    have hlog_lt : -δ < Real.log (r₃ - r₂) := by
      linarith [lt_of_le_of_lt (le_max_right 0 (-Real.log (r₃ - r₂)))
        (lt_of_lt_of_le (by linarith) hδ)]
    have hexp_lt : Real.exp (-δ) < r₃ - r₂ :=
      (Real.exp_lt_exp.mpr hlog_lt).trans_eq (Real.exp_log (sub_pos.mpr hr23))
    have h0_in : θ₁ δ 0 ∈ Ioo r₂ r₃ := by
      rw [h0 δ hδ_pos]; exact ⟨by linarith [Real.exp_pos (-δ)], by linarith⟩
    have hsm := ((prop_t1_k_monotone hd hr12 hr23 hfac (hsol δ hδ_pos) (hK δ hδ_pos)).2
      (Or.inr h0_in)).2
    have himp := scalarFA_implicit_eq_posDisc hd hr12 hr23 hfac (hsol δ hδ_pos) (hK δ hδ_pos)
      (hr12.trans h0_in.1).ne' h0_in.1.ne' h0_in.2.ne
    have hτ_nn : δ * t ∈ Ici (0 : ℝ) := mul_nonneg hδ_pos.le ht
    have hlt3 : θ₁ δ (δ * t) < r₃ := by
      by_contra hge; push Not at hge
      have hfc : ContinuousOn (θ₁ δ) (Icc 0 (δ * t)) := fun s hs ↦
        (((isScalarFASol_def _ _ _ _).mp (hsol δ hδ_pos) s hs.1).1.mono
          Icc_subset_Ici_self).continuousWithinAt
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hτ_nn hfc ⟨h0_in.2.le, hge⟩
      have habs := (himp.1 s hs.1).2.2
      rw [hse, sub_self, abs_zero] at habs; exact lt_irrefl 0 habs
    refine ⟨⟨lt_of_lt_of_le h0_in.1 (hsm.monotoneOn self_mem_Ici hτ_nn hτ_nn), hlt3⟩, ?_⟩
    have heq := himp.2 (δ * t) hτ_nn
    have hG0 : faThreeLog r₁ r₂ r₃ (θ₁ δ 0) = δ * T / 2 + R δ := by
      rw [faThreeLog_def, h0 δ hδ_pos,
        show |r₂ + Real.exp (-δ) - r₃| = r₃ - r₂ - Real.exp (-δ) by
          rw [abs_of_neg (by linarith), neg_sub]; ring,
        show |r₂ + Real.exp (-δ) - r₂| = Real.exp (-δ) by
          rw [add_sub_cancel_left, abs_of_pos (Real.exp_pos _)], Real.log_exp,
        show |r₂ + Real.exp (-δ) - r₁| = r₂ - r₁ + Real.exp (-δ) by
          rw [abs_of_pos (by linarith [Real.exp_pos (-δ)])]; ring]
      dsimp only [T, faTransitionTime, R]
      have hb_ne : (r₃ - r₂) * (r₂ - r₁) ≠ 0 :=
        mul_ne_zero (sub_pos.mpr hr23).ne' (sub_pos.mpr hr12).ne'
      field_simp [hb_ne]; ring
    change faThreeLog r₁ r₂ r₃ (θ₁ δ (δ * t)) - faThreeLog r₁ r₂ r₃ (θ₁ δ 0) =
      -(δ * t / 2) at heq
    rw [hG0] at heq; linarith
  have hR_lim : Tendsto R atTop (𝓝 (faThreeLog r₁ r₂ r₃ α)) := by
    rw [hα.2.1]
    have h1 : Tendsto (fun δ ↦ r₃ - r₂ - Real.exp (-δ)) atTop (𝓝 (r₃ - r₂)) := by
      have hc := (tendsto_const_nhds (x := r₃ - r₂)).sub tendsto_exp_neg_atTop
      rwa [sub_zero] at hc
    have h2 : Tendsto (fun δ ↦ r₂ - r₁ + Real.exp (-δ)) atTop (𝓝 (r₂ - r₁)) := by
      have hc := (tendsto_const_nhds (x := r₂ - r₁)).add tendsto_exp_neg_atTop
      rwa [add_zero] at hc
    exact (((Real.continuousAt_log (sub_pos.mpr hr23).ne').tendsto.comp h1).div_const _).add
      (((Real.continuousAt_log (sub_pos.mpr hr12).ne').tendsto.comp h2).div_const _)
  have hinv := tendsto_of_strictAntiOn_Ioo hr23 (strictAntiOn_faThreeLog_upper hr12 hr23)
    (Filter.eventually_atTop.mpr ⟨δ₀, fun δ hδ ↦ (hstay δ hδ).1⟩)
  have htri := linear_drift_trichotomy hR_lim
    (Filter.eventually_atTop.mpr ⟨δ₀, fun δ hδ ↦ (hstay δ hδ).2⟩)
  rcases lt_trichotomy t T with hlt | heq | hgt
  · rw [ite_eq_left hlt]; exact hinv.1 (htri.1 hlt)
  · rw [ite_eq_right (heq ▸ lt_irrefl T), ite_eq_left heq]; exact hinv.2.2 α hα.1 (htri.2.1 heq)
  · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']; exact hinv.2.1 (htri.2.2 hgt)

/-- Lower-branch step-function convergence of rescaled trajectories `θ₁(δ t)` as `δ → +∞` in the
`Δ > 0` regime from initial condition `θ₁(0) = r₂ - e^{-δ}` (`δ > 0`) with integration constant
`K`: for every `t ≥ 0`, `θ₁(δ t)` converges to `r₂` if `t < T`, to
`faMidpointLower r₁ r₂ r₃ ∈ (r₁, r₂)` if `t = T`, and to `r₁` if `t > T`. -/
theorem fa_implicit_anti_regularization_lower {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃))
    {θ₁ θ₂ : ℝ → ℝ → ℝ} (hsol : ∀ δ > (0 : ℝ), isScalarFASol d lam (θ₁ δ) (θ₂ δ))
    (h0 : ∀ δ > (0 : ℝ), θ₁ δ 0 = r₂ - Real.exp (-δ))
    (hK : ∀ δ > (0 : ℝ), faIntegrationConst d (θ₁ δ 0) (θ₂ δ 0) = K) :
    let T := faTransitionTime r₁ r₂ r₃
    let α_lo := faMidpointLower r₁ r₂ r₃
    α_lo ∈ Ioo r₁ r₂ ∧
      ∀ t ∈ Ici (0 : ℝ),
        Tendsto (fun δ : ℝ ↦ θ₁ δ (δ * t)) atTop
          (𝓝 (if t < T then r₂ else if t = T then α_lo else r₁)) := by
  intro T α_lo
  have hlo := faMidpointLower_spec hr12 hr23
  have hs12 : -r₃ < -r₂ := neg_lt_neg hr23
  have hs23 : -r₂ < -r₁ := neg_lt_neg hr12
  have hfac' : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * (-lam) =
      (x - -r₃) * (x - -r₂) * (x - -r₁) := fun x ↦ by
    have h := hfac (-x)
    linarith [show (-x) ^ 3 + 2 * d * K * (-x) - 2 * d * lam =
        -(x ^ 3 + 2 * d * K * x - 2 * d * (-lam)) by ring,
      show (-x - r₁) * (-x - r₂) * (-x - r₃) = -((x - -r₃) * (x - -r₂) * (x - -r₁)) by ring]
  let φ₁ : ℝ → ℝ → ℝ := fun δ τ ↦ -θ₁ δ τ
  have hsol' : ∀ δ > (0 : ℝ), isScalarFASol d (-lam) (φ₁ δ) (θ₂ δ) := fun δ hδ ↦ by
    rw [isScalarFASol_def]
    intro τ hτ
    obtain ⟨hd1, hd2⟩ := (isScalarFASol_def _ _ _ _).mp (hsol δ hδ) τ hτ
    exact ⟨hd1.neg.congr_deriv (by dsimp only [φ₁]; ring),
      hd2.congr_deriv (by dsimp only [φ₁]; ring)⟩
  have h0' : ∀ δ > (0 : ℝ), φ₁ δ 0 = -r₂ + Real.exp (-δ) := fun δ hδ ↦ by
    dsimp only [φ₁]; rw [h0 δ hδ]; ring
  have hK' : ∀ δ > (0 : ℝ), faIntegrationConst d (φ₁ δ 0) (θ₂ δ 0) = K := fun δ hδ ↦ by
    rw [faIntegrationConst_def, show (φ₁ δ 0) ^ 2 = (θ₁ δ 0) ^ 2 by dsimp only [φ₁]; ring,
      ← faIntegrationConst_def, hK δ hδ]
  have hup := fa_implicit_anti_regularization hd hs12 hs23 hfac' hsol' h0' hK'
  have hT_eq : faTransitionTime (-r₃) (-r₂) (-r₁) = T := by
    simp only [T, faTransitionTime_def]
    rw [show (-r₁ - -r₂) * (-r₂ - -r₃) = (r₃ - r₂) * (r₂ - r₁) by ring]
  have hmid_eq : -faMidpointUpper (-r₃) (-r₂) (-r₁) = α_lo := by
    have hup_sp := faMidpointUpper_spec hs12 hs23
    refine hlo.2.2 (-faMidpointUpper (-r₃) (-r₂) (-r₁))
      ⟨by linarith [hup_sp.1.2], by linarith [hup_sp.1.1]⟩ ?_
    rw [← faThreeLog_neg, neg_neg, hup_sp.2.1,
      show (-r₁ - -r₂) * (-r₁ - -r₃) = (r₃ - r₁) * (r₂ - r₁) by ring,
      show (-r₁ - -r₃) * (-r₂ - -r₃) = (r₃ - r₂) * (r₃ - r₁) by ring,
      show -r₁ - -r₂ = r₂ - r₁ by ring, show -r₂ - -r₃ = r₃ - r₂ by ring]
    ring
  refine ⟨hlo.1, fun t ht ↦ ?_⟩
  have hlim := (hup.2 t ht).neg
  dsimp only [φ₁] at hlim
  rw [hT_eq] at hlim
  have hval_eq : -(if t < T then -r₂ else if t = T then
        faMidpointUpper (-r₃) (-r₂) (-r₁) else -r₁) =
      (if t < T then r₂ else if t = T then α_lo else r₁) := by
    split_ifs <;> linarith [hmid_eq]
  rw [hval_eq] at hlim
  exact hlim.congr fun δ ↦ neg_neg _

/-- Strict monotonicity of the step-transition threshold `T` with respect to `λ > 0` in the
`Δ > 0` regime: if `0 < d`, `0 < λ < λ'`, and `0 < faDiscriminant d K λ'`, then automatically
`0 < faDiscriminant d K λ` and `T_λ < T_{λ'}`; consequently for any strictly decreasing positive
spectrum `λ¹ > ⋯ > λ^k > 0` with `0 < faDiscriminant d K λ¹`, the transition times satisfy
`T¹ > ⋯ > T^k`. -/
theorem faTransitionTime_strictMono_lam {d K : ℝ} (hd : 0 < d) :
    (∀ {lam lam' : ℝ}, 0 < lam → lam < lam' → 0 < faDiscriminant d K lam' →
      0 < faDiscriminant d K lam ∧
        let p := cubicRootsPosDisc d K lam
        let p' := cubicRootsPosDisc d K lam'
        faTransitionTime p.1 p.2.1 p.2.2 < faTransitionTime p'.1 p'.2.1 p'.2.2) ∧
    (∀ {k : ℕ} (hk : 0 < k) {lam : Fin k → ℝ}, StrictAnti lam → (∀ i, 0 < lam i) →
      0 < faDiscriminant d K (lam ⟨0, hk⟩) →
      StrictAnti fun i : Fin k ↦
        let p := cubicRootsPosDisc d K (lam i)
        faTransitionTime p.1 p.2.1 p.2.2) := by
  have hpair : ∀ {lam lam' : ℝ}, 0 < lam → lam < lam' → 0 < faDiscriminant d K lam' →
      0 < faDiscriminant d K lam ∧
        let p := cubicRootsPosDisc d K lam
        let p' := cubicRootsPosDisc d K lam'
        faTransitionTime p.1 p.2.1 p.2.2 < faTransitionTime p'.1 p'.2.1 p'.2.2 := by
    intro lam lam' hlam hlt hΔ'
    have hΔ_diff : faDiscriminant d K lam - faDiscriminant d K lam' =
        108 * d ^ 2 * (lam' ^ 2 - lam ^ 2) := by
      rw [faDiscriminant_def, faDiscriminant_def]; ring
    have hΔ : 0 < faDiscriminant d K lam := by
      have hsq : lam ^ 2 < lam' ^ 2 := sq_lt_sq.mpr <| by
        rw [abs_of_pos hlam, abs_of_pos (hlam.trans hlt)]
        exact hlt
      nlinarith [sq_pos_of_pos hd]
    refine ⟨hΔ, ?_⟩
    intro p p'
    have hp := cubicRootsPosDisc_spec hd hΔ
    have hp' := cubicRootsPosDisc_spec hd hΔ'
    set c := Real.sqrt (-2 * d * K / 3)
    have hc2 : 2 * d * K = -(3 * c ^ 2) := by
      have hc_arg : 0 < -2 * d * K / 3 := by nlinarith [hp.1]
      linarith [Real.sq_sqrt hc_arg.le]
    have hr₂_in : p.2.1 ∈ Ioo (-c) 0 := hp.2.2.2.2.2.2.2.2 hlam
    have hr₂'_in : p'.2.1 ∈ Ioo (-c) 0 := hp'.2.2.2.2.2.2.2.2 (hlam.trans hlt)
    have hr₂_eq : p.2.1 ^ 3 - 3 * c ^ 2 * p.2.1 = 2 * d * lam := by
      have h0 := hp.2.2.2.2.1 p.2.1
      rw [sub_self, mul_zero, zero_mul, show 2 * d * K * p.2.1 = -(3 * c ^ 2 * p.2.1) by
        rw [hc2]; ring] at h0
      linarith
    have hr₂'_eq : p'.2.1 ^ 3 - 3 * c ^ 2 * p'.2.1 = 2 * d * lam' := by
      have h0 := hp'.2.2.2.2.1 p'.2.1
      rw [sub_self, mul_zero, zero_mul, show 2 * d * K * p'.2.1 = -(3 * c ^ 2 * p'.2.1) by
        rw [hc2]; ring] at h0
      linarith
    have hr₂'_lt : p'.2.1 < p.2.1 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heq] at hr₂_eq; nlinarith
      · have h1 : p.2.1 ^ 2 < c ^ 2 := by nlinarith [hr₂_in.1, hr₂_in.2]
        have h2 : p'.2.1 ^ 2 < c ^ 2 := by nlinarith [hr₂'_in.1, hr₂'_in.2]
        have h3 : p.2.1 * p'.2.1 < c ^ 2 := by
          nlinarith [hr₂_in.1, hr₂_in.2, hr₂'_in.1, hr₂'_in.2]
        have hdiff : (p'.2.1 ^ 3 - 3 * c ^ 2 * p'.2.1) - (p.2.1 ^ 3 - 3 * c ^ 2 * p.2.1) =
            (p'.2.1 - p.2.1) * (p'.2.1 ^ 2 + p.2.1 * p'.2.1 + p.2.1 ^ 2 - 3 * c ^ 2) := by ring
        have hneg : (p'.2.1 - p.2.1) *
            (p'.2.1 ^ 2 + p.2.1 * p'.2.1 + p.2.1 ^ 2 - 3 * c ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (by linarith)
        nlinarith
    have hgap : ∀ {a b g L : ℝ},
        (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * L = (x - a) * (x - b) * (x - g)) →
        (g - b) * (b - a) = -2 * d * K - 3 * b ^ 2 := by
      intro a b g L hf
      have hf0 := hf 0; have hf1 := hf 1; have hfm1 := hf (-1)
      have hg_eq : g = -(a + b) := by linarith
      have hk_eq : 2 * d * K = a * b + a * g + b * g := by linarith
      rw [hg_eq] at hk_eq ⊢
      linarith [show (-(a + b) - b) * (b - a) = a ^ 2 + a * b - 2 * b ^ 2 by ring,
        show a * b + a * -(a + b) + b * -(a + b) = -(a ^ 2 + a * b + b ^ 2) by ring]
    have hden : (p.2.2 - p.2.1) * (p.2.1 - p.1) = -2 * d * K - 3 * p.2.1 ^ 2 :=
      hgap hp.2.2.2.2.1
    have hden' : (p'.2.2 - p'.2.1) * (p'.2.1 - p'.1) = -2 * d * K - 3 * p'.2.1 ^ 2 :=
      hgap hp'.2.2.2.2.1
    have hden'_pos : 0 < (p'.2.2 - p'.2.1) * (p'.2.1 - p'.1) :=
      mul_pos (sub_pos.mpr hp'.2.2.2.1) (sub_pos.mpr hp'.2.2.1)
    have hsq_lt : p.2.1 ^ 2 < p'.2.1 ^ 2 := by nlinarith [hr₂'_lt, hr₂_in.2]
    rw [faTransitionTime_def, faTransitionTime_def]
    exact div_lt_div_of_pos_left (by norm_num) hden'_pos (by linarith)
  refine ⟨hpair, ?_⟩
  intro k hk lam hanti hpos hΔ0 i j hij
  have hΔi : 0 < faDiscriminant d K (lam i) := by
    by_cases hi0 : i = ⟨0, hk⟩
    · rwa [hi0]
    · exact (hpair (hpos i) (hanti (Fin.lt_def.mpr
        (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)))) hΔ0).1
  exact (hpair (hpos j) (hanti hij) hΔi).2

/-- Concrete positive-discriminant counterexample (`d = 1/2`, `K = -7`, `λ = 6`, roots
`r₁ = -2 < r₂ = -1 < r₃ = 3`) showing that the candidate closed-form expression `α_app` evaluates
to `-2221 / 625 < r₂`, so `θ₁(δ T)` does not converge to `α_app` as `δ → +∞`. -/
theorem app_midpoint_upper_formula_counterexample :
    let d : ℝ := 1 / 2
    let K : ℝ := -7
    let lam : ℝ := 6
    let r₁ : ℝ := -2
    let r₂ : ℝ := -1
    let r₃ : ℝ := 3
    let T := faTransitionTime r₁ r₂ r₃
    let α_app := r₃ - Real.exp ((1 + (r₃ - r₁) / (r₂ - r₁)) * Real.log (r₃ - r₂) +
      ((r₃ - r₂) / (r₂ - r₁)) * Real.log ((r₂ - r₁) / (r₃ - r₁)))
    0 < d ∧ 0 < lam ∧ 0 < faDiscriminant d K lam ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃)) ∧
      α_app = -2221 / 625 ∧ α_app < r₂ ∧
      ¬ Tendsto
        (fun δ : ℝ ↦ (scalarFASol d lam (r₂ + Real.exp (-δ))
          ((r₂ + Real.exp (-δ)) ^ 2 / (2 * d) + K)).1 (δ * T))
        atTop (𝓝 α_app) := by
  intro d K lam r₁ r₂ r₃ T α_app
  have hd : 0 < d := by norm_num [d]
  have hlam : 0 < lam := by norm_num [lam]
  have hΔ : 0 < faDiscriminant d K lam := by rw [faDiscriminant_def]; norm_num [d, K, lam]
  have hr12 : r₁ < r₂ := by norm_num [r₁, r₂]
  have hr23 : r₂ < r₃ := by norm_num [r₂, r₃]
  have hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃) := by
    intro x; dsimp only [d, K, lam, r₁, r₂, r₃]; ring
  have hα_val : α_app = -2221 / 625 := by
    have hc1 : 1 + (r₃ - r₁) / (r₂ - r₁) = (6 : ℝ) := by norm_num [r₁, r₂, r₃]
    have hc2 : r₃ - r₂ = (4 : ℝ) := by norm_num [r₂, r₃]
    have hc3 : (r₃ - r₂) / (r₂ - r₁) = (4 : ℝ) := by norm_num [r₁, r₂, r₃]
    have hc4 : (r₂ - r₁) / (r₃ - r₁) = (5 : ℝ)⁻¹ := by norm_num [r₁, r₂, r₃]
    have hexp_arg : (1 + (r₃ - r₁) / (r₂ - r₁)) * Real.log (r₃ - r₂) +
        ((r₃ - r₂) / (r₂ - r₁)) * Real.log ((r₂ - r₁) / (r₃ - r₁)) =
        Real.log (4096 / 625 : ℝ) := by
      rw [hc1, hc3, hc4, hc2, Real.log_inv]
      have h1 : (6 : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ 6) := by rw [Real.log_pow]; norm_num
      have h2 : (4 : ℝ) * -Real.log 5 = Real.log (((5 : ℝ) ^ 4)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]; push_cast; ring
      rw [h1, h2, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    dsimp only [α_app]; rw [hexp_arg, Real.exp_log (by norm_num)]; norm_num [r₃]
  have hα_lt : α_app < r₂ := by rw [hα_val]; norm_num [r₂]
  refine ⟨hd, hlam, hΔ, hr12, hr23, hfac, hα_val, hα_lt, fun hlim ↦ ?_⟩
  let θ := fun δ : ℝ ↦
    scalarFASol d lam (r₂ + Real.exp (-δ)) ((r₂ + Real.exp (-δ)) ^ 2 / (2 * d) + K)
  have hthm := fa_implicit_anti_regularization hd hr12 hr23 hfac
    (θ₁ := fun δ ↦ (θ δ).1) (θ₂ := fun δ ↦ (θ δ).2)
    (fun δ _ ↦ scalarFASol_isScalarFASol hd lam _ _) (fun δ _ ↦ (scalarFASol_zero hd lam _ _).1)
    (fun δ _ ↦ by
      have hz := scalarFASol_zero hd lam (r₂ + Real.exp (-δ))
        ((r₂ + Real.exp (-δ)) ^ 2 / (2 * d) + K)
      change faIntegrationConst d ((θ δ).1 0) ((θ δ).2 0) = K
      rw [hz.1, hz.2, faIntegrationConst_def]; ring)
  have hlim_true := hthm.2 T (by dsimp only [T, faTransitionTime, r₁, r₂, r₃]; norm_num)
  rw [ite_eq_right (lt_irrefl T), ite_eq_left rfl] at hlim_true
  linarith [tendsto_nhds_unique hlim hlim_true, hthm.1.1, hα_lt]

/-- Concrete positive-discriminant counterexample (`d = 1/2`, `K = -21`, `λ = 20`, roots
`r₁ = -4 < r₂ = -1 < r₃ = 5`) showing that the candidate lower-branch closed-form expression
`α_lo_app` satisfies `r₂ < α_lo_app`, so `θ₁(δ T)` from `θ₁(0) = r₂ - e^{-δ}` does not converge to
`α_lo_app` as `δ → +∞`. -/
theorem app_midpoint_lower_formula_counterexample :
    let d : ℝ := 1 / 2
    let K : ℝ := -21
    let lam : ℝ := 20
    let r₁ : ℝ := -4
    let r₂ : ℝ := -1
    let r₃ : ℝ := 5
    let T := faTransitionTime r₁ r₂ r₃
    let α_lo_app := r₁ + Real.exp ((1 + (r₃ - r₁) / (r₃ - r₂)) * Real.log (r₂ - r₁) +
      ((r₂ - r₁) / (r₃ - r₂)) * Real.log ((r₃ - r₂) / (r₃ - r₁)))
    0 < d ∧ 0 < lam ∧ 0 < faDiscriminant d K lam ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃)) ∧
      r₂ < α_lo_app ∧
      ¬ Tendsto
        (fun δ : ℝ ↦ (scalarFASol d lam (r₂ - Real.exp (-δ))
          ((r₂ - Real.exp (-δ)) ^ 2 / (2 * d) + K)).1 (δ * T))
        atTop (𝓝 α_lo_app) := by
  intro d K lam r₁ r₂ r₃ T α_lo_app
  have hd : 0 < d := by norm_num [d]
  have hlam : 0 < lam := by norm_num [lam]
  have hΔ : 0 < faDiscriminant d K lam := by rw [faDiscriminant_def]; norm_num [d, K, lam]
  have hr12 : r₁ < r₂ := by norm_num [r₁, r₂]
  have hr23 : r₂ < r₃ := by norm_num [r₂, r₃]
  have hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃) := by
    intro x; dsimp only [d, K, lam, r₁, r₂, r₃]; ring
  have hα_gt : r₂ < α_lo_app := by
    have hc1 : 1 + (r₃ - r₁) / (r₃ - r₂) = (5 / 2 : ℝ) := by norm_num [r₁, r₂, r₃]
    have hc2 : r₂ - r₁ = (3 : ℝ) := by norm_num [r₁, r₂]
    have hc3 : (r₂ - r₁) / (r₃ - r₂) = (1 / 2 : ℝ) := by norm_num [r₁, r₂, r₃]
    have hc4 : (r₃ - r₂) / (r₃ - r₁) = (2 / 3 : ℝ) := by norm_num [r₁, r₂, r₃]
    have hexp_arg : (1 + (r₃ - r₁) / (r₃ - r₂)) * Real.log (r₂ - r₁) +
        ((r₂ - r₁) / (r₃ - r₂)) * Real.log ((r₃ - r₂) / (r₃ - r₁)) =
        (1 / 2 : ℝ) * Real.log 162 := by
      rw [hc1, hc3, hc4, hc2]
      have h2 : (5 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 5) := by rw [Real.log_pow]; norm_num
      calc (5 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (2 / 3 : ℝ)
          = (1 / 2 : ℝ) * ((5 : ℝ) * Real.log 3 + Real.log (2 / 3 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * Real.log ((3 : ℝ) ^ 5 * (2 / 3 : ℝ)) := by
            rw [h2, ← Real.log_mul (by norm_num) (by norm_num)]
        _ = (1 / 2 : ℝ) * Real.log 162 := by norm_num
    have hlog9 : Real.log 9 < (1 / 2 : ℝ) * Real.log 162 := by
      have h9 : Real.log 9 = (1 / 2 : ℝ) * Real.log 81 := by
        rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rw [h9]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
    have hexp9 : (9 : ℝ) < Real.exp ((1 / 2 : ℝ) * Real.log 162) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 9)).symm.trans_lt (Real.exp_lt_exp.mpr hlog9)
    dsimp only [α_lo_app]; rw [hexp_arg]; dsimp only [r₁, r₂]; linarith
  refine ⟨hd, hlam, hΔ, hr12, hr23, hfac, hα_gt, fun hlim ↦ ?_⟩
  let θ := fun δ : ℝ ↦
    scalarFASol d lam (r₂ - Real.exp (-δ)) ((r₂ - Real.exp (-δ)) ^ 2 / (2 * d) + K)
  have hthm := fa_implicit_anti_regularization_lower hd hr12 hr23 hfac
    (θ₁ := fun δ ↦ (θ δ).1) (θ₂ := fun δ ↦ (θ δ).2)
    (fun δ _ ↦ scalarFASol_isScalarFASol hd lam _ _) (fun δ _ ↦ (scalarFASol_zero hd lam _ _).1)
    (fun δ _ ↦ by
      have hz := scalarFASol_zero hd lam (r₂ - Real.exp (-δ))
        ((r₂ - Real.exp (-δ)) ^ 2 / (2 * d) + K)
      change faIntegrationConst d ((θ δ).1 0) ((θ δ).2 0) = K
      rw [hz.1, hz.2, faIntegrationConst_def]; ring)
  have hlim_true := hthm.2 T (by dsimp only [T, faTransitionTime, r₁, r₂, r₃]; norm_num)
  rw [ite_eq_right (lt_irrefl T), ite_eq_left rfl] at hlim_true
  linarith [tendsto_nhds_unique hlim hlim_true, hthm.1.2, hα_gt]

/-! ### 3. Section 4.2 (`K = 0`): Vanishing Time `T₀`, Asymptotics, and Regularization Ordering -/

/-- Closed-form vanishing time `T₀` for the zero-integration-constant (`K = 0`) scalar FA
trajectory initialized at `θ₁(0) = θ₀ < 0`, `θ₂(0) = θ₀² / (2 d)`, with `r = (2 d λ)^{1/3}`. -/
noncomputable def faVanishingTime (d lam θ₀ : ℝ) : ℝ :=
  let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  Real.pi / (r ^ 2 * (3 * Real.sqrt 3)) +
    (1 / (3 * r ^ 2)) * Real.log ((r - θ₀) ^ 2 / (θ₀ ^ 2 + r * θ₀ + r ^ 2)) -
    (2 / (r ^ 2 * Real.sqrt 3)) * Real.arctan ((2 * θ₀ + r) / (r * Real.sqrt 3))

lemma faVanishingTime_def (d lam θ₀ : ℝ) :
    faVanishingTime d lam θ₀ =
      let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
      Real.pi / (r ^ 2 * (3 * Real.sqrt 3)) +
        (1 / (3 * r ^ 2)) * Real.log ((r - θ₀) ^ 2 / (θ₀ ^ 2 + r * θ₀ + r ^ 2)) -
        (2 / (r ^ 2 * Real.sqrt 3)) * Real.arctan ((2 * θ₀ + r) / (r * Real.sqrt 3)) := rfl

private noncomputable def zeroKPrim (r x : ℝ) : ℝ :=
  -(2 / (3 * r ^ 2)) * Real.log |x - r| +
    (1 / (3 * r ^ 2)) * Real.log (x ^ 2 + r * x + r ^ 2) +
    (2 / (r ^ 2 * Real.sqrt 3)) * Real.arctan ((2 * x + r) / (r * Real.sqrt 3))

private lemma quad_pos_of_pos_root {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < x ^ 2 + r * x + r ^ 2 := by
  nlinarith [sq_nonneg (x + r / 2), sq_pos_of_pos hr]

private lemma hasDerivAt_zeroKPrim {r x : ℝ} (hr : 0 < r) (hxr : x ≠ r) :
    HasDerivAt (zeroKPrim r) (2 / (r ^ 3 - x ^ 3)) x := by
  have h1 : HasDerivAt (fun y ↦ Real.log |y - r|) (1 / (x - r)) x := by
    have heq : (fun y ↦ Real.log |y - r|) = fun y ↦ Real.log (y - r) :=
      funext fun y ↦ Real.log_abs _
    rw [heq]
    exact ((hasDerivAt_id x).sub_const r).log (sub_ne_zero.mpr hxr)
  have h2 : HasDerivAt (fun y ↦ Real.log (y ^ 2 + r * y + r ^ 2))
      ((2 * x + r) / (x ^ 2 + r * x + r ^ 2)) x := by
    have hq0 := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul r)).add_const (r ^ 2)
    have hq : HasDerivAt (fun y ↦ y ^ 2 + r * y + r ^ 2) (2 * x + r) x :=
      (hq0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)).congr_deriv
        (by push_cast; ring)
    exact hq.log (quad_pos_of_pos_root hr x).ne'
  have h3 : HasDerivAt (fun y ↦ Real.arctan ((2 * y + r) / (r * Real.sqrt 3)))
      ((2 / (r * Real.sqrt 3)) / (1 + ((2 * x + r) / (r * Real.sqrt 3)) ^ 2)) x := by
    have ha0 := (((hasDerivAt_id x).const_mul 2).add_const r).div_const (r * Real.sqrt 3)
    have ha : HasDerivAt (fun y ↦ (2 * y + r) / (r * Real.sqrt 3)) (2 / (r * Real.sqrt 3)) x :=
      (ha0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)).congr_deriv
        (by ring)
    exact ((Real.hasDerivAt_arctan _).comp x ha).congr_deriv (by ring)
  have hsum := ((h1.const_mul (-(2 / (3 * r ^ 2)))).add (h2.const_mul (1 / (3 * r ^ 2)))).add
    (h3.const_mul (2 / (r ^ 2 * Real.sqrt 3)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [zeroKPrim, Pi.add_apply])).congr_deriv ?_
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  set q := x ^ 2 + r * x + r ^ 2
  have hq_ne : q ≠ 0 := (quad_pos_of_pos_root hr x).ne'
  have hxr_ne : x - r ≠ 0 := sub_ne_zero.mpr hxr
  have hden : 1 + ((2 * x + r) / (r * Real.sqrt 3)) ^ 2 = 4 * q / (3 * r ^ 2) := by
    dsimp only [q]; rw [div_pow, mul_pow, hsq3]; field_simp [hr_ne]; ring
  have h3t : 2 / (r ^ 2 * Real.sqrt 3) * (2 / (r * Real.sqrt 3) / (4 * q / (3 * r ^ 2))) =
      1 / (r * q) := by
    calc 2 / (r ^ 2 * Real.sqrt 3) * (2 / (r * Real.sqrt 3) / (4 * q / (3 * r ^ 2)))
        = (3 / Real.sqrt 3 ^ 2) * (1 / (r * q)) := by field_simp [hr_ne, hsq3_ne, hq_ne]; ring
      _ = 1 / (r * q) := by rw [hsq3]; field_simp [hr_ne, hq_ne]
  have hcub_fac : r ^ 3 - x ^ 3 = -(x - r) * q := by dsimp only [q]; ring
  rw [hden, h3t, hcub_fac, eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hxr_ne) hq_ne)]
  calc (-(2 / (3 * r ^ 2)) * (1 / (x - r)) + 1 / (3 * r ^ 2) * ((2 * x + r) / q) +
        1 / (r * q)) * (-(x - r) * q)
      = (2 * q - (2 * x + r) * (x - r) - 3 * r * (x - r)) / (3 * r ^ 2) := by
        field_simp [hr_ne, hxr_ne, hq_ne]; ring
    _ = 2 := by dsimp only [q]; field_simp [hr_ne]; ring

private lemma zeroKPrim_zero_sub_eq_faVanishingTime {d lam θ₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hθ₀ : θ₀ ≠ (2 * d * lam) ^ ((1 : ℝ) / 3)) :
    let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
    zeroKPrim r 0 - zeroKPrim r θ₀ = faVanishingTime d lam θ₀ := by
  intro r
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_ne : r ≠ 0 := hr.ne'
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have harc : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hF0 : zeroKPrim r 0 = Real.pi / (r ^ 2 * (3 * Real.sqrt 3)) := by
    rw [zeroKPrim, zero_sub, abs_neg, abs_of_pos hr,
      show (0 : ℝ) ^ 2 + r * 0 + r ^ 2 = r ^ 2 by ring, Real.log_pow,
      show (2 * (0 : ℝ) + r) / (r * Real.sqrt 3) = 1 / Real.sqrt 3 by field_simp [hr_ne]; ring,
      harc]
    field_simp [hr_ne, hsq3_ne]; ring
  have hlog_div : Real.log ((r - θ₀) ^ 2 / (θ₀ ^ 2 + r * θ₀ + r ^ 2)) =
      2 * Real.log |θ₀ - r| - Real.log (θ₀ ^ 2 + r * θ₀ + r ^ 2) := by
    rw [Real.log_div (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ₀.symm)).ne'
      (quad_pos_of_pos_root hr θ₀).ne',
      show (r - θ₀) ^ 2 = |θ₀ - r| ^ 2 by rw [sq_abs]; ring, Real.log_pow]
    push_cast; ring
  rw [faVanishingTime_def]; dsimp only
  change zeroKPrim r 0 - zeroKPrim r θ₀ =
    Real.pi / (r ^ 2 * (3 * Real.sqrt 3)) +
      (1 / (3 * r ^ 2)) * Real.log ((r - θ₀) ^ 2 / (θ₀ ^ 2 + r * θ₀ + r ^ 2)) -
      (2 / (r ^ 2 * Real.sqrt 3)) * Real.arctan ((2 * θ₀ + r) / (r * Real.sqrt 3))
  rw [hF0, zeroKPrim, hlog_div]; ring

/-- Complete characterization of the vanishing time `T₀ = faVanishingTime d lam θ₀` in the
`K = 0` regime (`0 < d`, `0 < λ`, `θ₁(0) = θ₀`, `θ₂(0) = θ₀² / (2 d)`): a positive time `T₀ > 0`
with `θ₁(T₀) = 0` (equivalently `θ₁(T₀) θ₂(T₀) = 0`) exists if and only if `θ₀ < 0`, in which
case `T₀ = faVanishingTime d lam θ₀ > 0` is the unique zero of `θ₁(t) θ₂(t)` on `[0, ∞)`, with
`θ₁(t) θ₂(t) < 0` on `[0, T₀)` and `0 < θ₁(t) θ₂(t)` on `(T₀, ∞)`. -/
theorem fa_vanishing_time_spec {d lam θ₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    ((∃ t > (0 : ℝ), θ₁ t = 0) ↔ θ₀ < 0) ∧
    ((∃ t > (0 : ℝ), θ₁ t * θ₂ t = 0) ↔ θ₀ < 0) ∧
    (θ₀ < 0 →
      let T₀ := faVanishingTime d lam θ₀
      0 < T₀ ∧ θ₁ T₀ = 0 ∧ θ₁ T₀ * θ₂ T₀ = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), θ₁ t * θ₂ t = 0 ↔ t = T₀) ∧
      (∀ t ∈ Ico (0 : ℝ) T₀, θ₁ t * θ₂ t < 0) ∧
      (∀ t > T₀, 0 < θ₁ t * θ₂ t)) := by
  set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr3 : r ^ 3 = 2 * d * lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcons := scalarFA_conservation hd hsol
  have hK0 : faIntegrationConst d (θ₁ 0) (θ₂ 0) = 0 := by
    rw [h0₁, h0₂, faIntegrationConst_zero_scheme]
  have hprod : ∀ t ∈ Ici (0 : ℝ), θ₁ t * θ₂ t = θ₁ t ^ 3 / (2 * d) := fun t ht ↦ by
    rw [hcons.1 t ht, hK0, add_zero]; ring
  have hprod_zero_iff : ∀ t ∈ Ici (0 : ℝ), θ₁ t * θ₂ t = 0 ↔ θ₁ t = 0 := fun t ht ↦ by
    rw [hprod t ht, div_eq_zero_iff, pow_eq_zero_iff (by decide : 3 ≠ 0)]
    exact ⟨fun h ↦ h.resolve_right (by positivity), fun h ↦ Or.inl h⟩
  have hpm := prop_t1_monotone hd hlam hsol h0₁ h0₂
  have hno_zero_of_nonneg : 0 ≤ θ₀ → ∀ t > (0 : ℝ), θ₁ t ≠ 0 := by
    intro hnn t ht
    rcases lt_trichotomy θ₀ r with hlt | heq | hgt
    · exact (lt_of_le_of_lt (hnn.trans_eq h0₁.symm) ((hpm.2 hlt).2.2 self_mem_Ici ht.le ht)).ne'
    · have hconst_sol : isScalarFASol d lam (fun _ ↦ r) (fun _ ↦ r ^ 2 / (2 * d)) := by
        rw [isScalarFASol_def]
        intro τ _
        have hzero : lam - r ^ 2 / (2 * d) * r = 0 := by field_simp [hd.ne']; linarith
        rw [hzero, mul_zero, zero_mul]
        exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
      have hu := scalarFA_unique_on_Ici hd hsol hconst_sol (h0₁.trans heq)
        (h0₂.trans (by rw [heq]))
      rw [hu.1 ht.le]; exact hr_pos.ne'
    · exact (hr_pos.trans ((hpm.1 hgt).1 t ht.le)).ne'
  have hex_of_neg : θ₀ < 0 →
      let T₀ := faVanishingTime d lam θ₀
      0 < T₀ ∧ θ₁ T₀ = 0 ∧ θ₁ T₀ * θ₂ T₀ = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), θ₁ t * θ₂ t = 0 ↔ t = T₀) ∧
      (∀ t ∈ Ico (0 : ℝ) T₀, θ₁ t * θ₂ t < 0) ∧
      (∀ t > T₀, 0 < θ₁ t * θ₂ t) := by
    intro hneg T₀
    have hlt_r : θ₀ < r := hneg.trans hr_pos
    have hsm := (hpm.2 hlt_r).2.2
    have hu := scalarFASol_unique_on_Ici hd hsol
    have hlim_p : Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 lam) :=
      (scalarFASol_bounded_and_tendsto hd lam (θ₁ 0) (θ₂ 0)).2.congr'
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by dsimp only; rw [hu.1 ht, hu.2 ht]⟩)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim_p.eventually (Ioi_mem_nhds hlam))
    set t₁ := max M 1
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hθ_pos : 0 < θ₁ t₁ := by
      have hp_pos : 0 < θ₁ t₁ * θ₂ t₁ := by rw [mul_comm]; exact hM t₁ (le_max_left _ _)
      rw [hprod t₁ ht₁_pos.le] at hp_pos
      have hc_pos : 0 < θ₁ t₁ ^ 3 := (div_pos_iff_of_pos_right (by positivity)).mp hp_pos
      by_contra hle; push Not at hle
      linarith [(Odd.pow_nonpos_iff (by decide : Odd 3)).mpr hle]
    have hfc : ContinuousOn θ₁ (Icc 0 t₁) := fun s hs ↦
      (((isScalarFASol_def _ _ _ _).mp hsol s hs.1).1.mono
        Icc_subset_Ici_self).continuousWithinAt
    obtain ⟨t₀, ht₀_in, ht₀_eq⟩ := intermediate_value_Ioo ht₁_pos.le hfc ⟨by rwa [h0₁], hθ_pos⟩
    have himp := scalarFA_implicit_eq_zeroK hd hr_pos.ne' hr3 hlt_r.ne hsol h0₁ h0₂
    have heq_t₀ := himp.2 t₀ ht₀_in.1.le
    dsimp only at heq_t₀
    have hF_eq : ∀ x : ℝ,
        -(2 / (3 * r ^ 2)) * Real.log |x - r| +
          (1 / (3 * r ^ 2)) * Real.log (x ^ 2 + r * x + r ^ 2) +
          (2 * (if 0 < r then 1 else -1) / (r ^ 2 * Real.sqrt 3)) *
            Real.arctan ((2 * x + r) / (|r| * Real.sqrt 3)) = zeroKPrim r x := fun x ↦ by
      rw [ite_eq_left hr_pos, abs_of_pos hr_pos, mul_one, zeroKPrim]
    rw [hF_eq (θ₁ t₀), hF_eq θ₀, ht₀_eq,
      zeroKPrim_zero_sub_eq_faVanishingTime hd hlam hlt_r.ne] at heq_t₀
    have hT₀_eq : T₀ = t₀ := heq_t₀
    have hT₀_pos : 0 < T₀ := hT₀_eq ▸ ht₀_in.1
    have hθT₀ : θ₁ T₀ = 0 := hT₀_eq ▸ ht₀_eq
    refine ⟨hT₀_pos, hθT₀, (hprod_zero_iff T₀ hT₀_pos.le).mpr hθT₀, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hprod_zero_iff t ht]
      exact ⟨fun h0t ↦ hsm.injOn ht hT₀_pos.le (h0t.trans hθT₀.symm), fun h ↦ h ▸ hθT₀⟩
    · rw [hprod t ht.1]
      have hlt0 : θ₁ t < 0 := hθT₀ ▸ hsm ht.1 hT₀_pos.le ht.2
      have hlt3 : θ₁ t ^ 3 < 0 := by
        have hp := Odd.strictMono_pow (by decide : Odd 3) hlt0
        dsimp only at hp
        rwa [zero_pow (by decide : 3 ≠ 0)] at hp
      exact div_neg_of_neg_of_pos hlt3 (by positivity)
    · rw [hprod t (hT₀_pos.trans ht).le]
      exact div_pos (pow_pos (hθT₀ ▸ hsm hT₀_pos.le (hT₀_pos.trans ht).le ht) 3) (by positivity)
  exact ⟨⟨fun ⟨t, ht, h0t⟩ ↦ by
        by_contra hge; push Not at hge; exact hno_zero_of_nonneg hge t ht h0t,
      fun hneg ↦ ⟨faVanishingTime d lam θ₀, (hex_of_neg hneg).1, (hex_of_neg hneg).2.1⟩⟩,
    ⟨fun ⟨t, ht, h0p⟩ ↦ by
      by_contra hge; push Not at hge
      exact hno_zero_of_nonneg hge t ht ((hprod_zero_iff t ht.le).mp h0p),
     fun hneg ↦ ⟨faVanishingTime d lam θ₀, (hex_of_neg hneg).1, (hex_of_neg hneg).2.2.1⟩⟩,
    hex_of_neg⟩

/-- Sharp global error bounds and `θ₀ → -∞` asymptotics of `faVanishingTime d lam θ₀`: for every
`0 < d`, `0 < λ`, and `θ₀ < 0`, with `r = (2 d λ)^{1/3}`,
`0 < faVanishingTime d lam θ₀ - (4 π / (3 r² √3) - 1 / θ₀²) ≤ 2 r³ / (5 |θ₀|⁵)`, yielding both
the two-term `O(1 / |θ₀|³)` and leading-term `O(1 / θ₀²)` asymptotic expansions as `θ₀ → -∞`. -/
theorem fa_vanishing_time_asymptotics {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
    (∀ θ₀ < (0 : ℝ),
      0 < faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) ∧
        faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) ≤
          2 * r ^ 3 / (5 * |θ₀| ^ 5)) ∧
    (∃ C > 0, ∀ θ₀ ≤ (-1 : ℝ),
      |faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2)| ≤
        C / |θ₀| ^ 3) ∧
    (∃ C > 0, ∀ θ₀ ≤ (-1 : ℝ),
      |faVanishingTime d lam θ₀ - 4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3)| ≤
        C / θ₀ ^ 2) := by
  intro r
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_ne : r ≠ 0 := hr.ne'
  have hr3_pos : 0 < r ^ 3 := pow_pos hr 3
  have hr6_pos : 0 < r ^ 6 := pow_pos hr 6
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  let g : ℝ → ℝ := fun u ↦
    faVanishingTime d lam (-u) - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / u ^ 2)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun u : ℝ ↦ r / u) atTop (𝓝 0) := by
      have hc := (tendsto_const_nhds (x := r)).mul tendsto_inv_atTop_zero
      rw [mul_zero] at hc
      exact hc.congr fun u ↦ (div_eq_mul_inv r u).symm
    have hrat : Tendsto (fun u : ℝ ↦ (r - (-u)) ^ 2 / ((-u) ^ 2 + r * (-u) + r ^ 2))
        atTop (𝓝 1) := by
      have hnum : Tendsto (fun u : ℝ ↦ (1 + r / u) ^ 2) atTop (𝓝 1) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv0).pow 2
        norm_num at h1; exact h1
      have hden : Tendsto (fun u : ℝ ↦ 1 - r / u + (r / u) ^ 2) atTop (𝓝 1) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).add (hinv0.pow 2)
        norm_num at h1; exact h1
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩)
      have hu_ne : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
      dsimp only [Pi.div_apply]; field_simp [hu_ne]; ring
    have hlog0 : Tendsto (fun u : ℝ ↦
        (1 / (3 * r ^ 2)) * Real.log ((r - (-u)) ^ 2 / ((-u) ^ 2 + r * (-u) + r ^ 2)))
        atTop (𝓝 0) := by
      have hc := ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).const_mul
        (1 / (3 * r ^ 2))
      rwa [Real.log_one, mul_zero] at hc
    have harc_bot : Tendsto (fun u : ℝ ↦ (2 * (-u) + r) / (r * Real.sqrt 3)) atTop atBot :=
      Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr
        ⟨(r - B * (r * Real.sqrt 3)) / 2, fun u hu ↦ by
          rw [div_le_iff₀ (mul_pos hr hsq3_pos)]; linarith⟩
    have harc : Tendsto (fun u : ℝ ↦ Real.arctan ((2 * (-u) + r) / (r * Real.sqrt 3)))
        atTop (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harc_bot
    have hvan : Tendsto (fun u : ℝ ↦ faVanishingTime d lam (-u))
        atTop (𝓝 (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3))) := by
      have hsub :=
        ((tendsto_const_nhds (x := Real.pi / (r ^ 2 * (3 * Real.sqrt 3)))).add hlog0).sub
          (harc.const_mul (2 / (r ^ 2 * Real.sqrt 3)))
      rw [show Real.pi / (r ^ 2 * (3 * Real.sqrt 3)) + 0 -
          (2 / (r ^ 2 * Real.sqrt 3)) * -(Real.pi / 2) =
          4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) by field_simp [hr_ne, hsq3_ne]; ring] at hsub
      exact hsub.congr fun u ↦ by dsimp only [faVanishingTime_def, r, Pi.add_apply, Pi.sub_apply]
    have hu2_0 : Tendsto (fun u : ℝ ↦ 1 / u ^ 2) atTop (𝓝 0) := by
      have hc := (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ))).pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at hc
      exact hc.congr fun u ↦ by rw [inv_pow, one_div]
    have htot := hvan.sub
      ((tendsto_const_nhds (x := 4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3))).sub hu2_0)
    rwa [show 4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) -
      (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 0) = 0 by ring] at htot
  have hg_deriv : ∀ u > (0 : ℝ), HasDerivAt g (-2 * r ^ 3 / (u ^ 3 * (r ^ 3 + u ^ 3))) u := by
    intro u hu
    have hvan_eq : ∀ᶠ v in 𝓝 u, faVanishingTime d lam (-v) = zeroKPrim r 0 - zeroKPrim r (-v) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v (hv : 0 < v) ↦
        (zeroKPrim_zero_sub_eq_faVanishingTime hd hlam (by linarith : -v ≠ r)).symm
    have hd_van : HasDerivAt (fun v ↦ faVanishingTime d lam (-v)) (2 / (r ^ 3 + u ^ 3)) u := by
      have hcomp := (hasDerivAt_zeroKPrim hr (by linarith : -u ≠ r)).comp u (hasDerivAt_id u).neg
      exact (((hasDerivAt_const u (zeroKPrim r 0)).sub hcomp).congr_of_eventuallyEq
        hvan_eq).congr_deriv (by ring)
    have hd_u2 : HasDerivAt (fun v : ℝ ↦ 1 / v ^ 2) (-2 / u ^ 3) u := by
      have hp := (hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu.ne')
      exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
        simp only [one_div, Pi.inv_apply])).congr_deriv (by push_cast; field_simp [hu.ne'])
    have hd_rhs := (hasDerivAt_const u (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3))).sub hd_u2
    refine ((hd_van.sub hd_rhs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hden_ne : r ^ 3 + u ^ 3 ≠ 0 := (add_pos hr3_pos (pow_pos hu 3)).ne'
    field_simp [hu.ne', hden_ne]; ring
  have hg_anti : StrictAntiOn g (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioi] at hu; rw [(hg_deriv u hu).deriv]
      exact div_neg_of_neg_of_pos (by linarith)
        (mul_pos (pow_pos hu 3) (add_pos hr3_pos (pow_pos hu 3)))
  let h : ℝ → ℝ := fun u ↦ g u - 2 * r ^ 3 / (5 * u ^ 5)
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have hu5_0 : Tendsto (fun u : ℝ ↦ 2 * r ^ 3 / (5 * u ^ 5)) atTop (𝓝 0) := by
      have hc :=
        ((tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ))).pow 5).const_mul
          (2 * r ^ 3 / 5)
      rw [zero_pow (by decide : 5 ≠ 0), mul_zero] at hc
      exact hc.congr fun u ↦ by rw [inv_pow]; ring
    have hsub := hg_lim.sub hu5_0; rwa [sub_zero] at hsub
  have hh_deriv : ∀ u > (0 : ℝ), HasDerivAt h (2 * r ^ 6 / (u ^ 6 * (r ^ 3 + u ^ 3))) u := by
    intro u hu
    have hd_u5 : HasDerivAt (fun v : ℝ ↦ 2 * r ^ 3 / (5 * v ^ 5)) (-2 * r ^ 3 / u ^ 6) u := by
      have hp := ((hasDerivAt_pow 5 u).inv (pow_ne_zero 5 hu.ne')).const_mul (2 * r ^ 3 / 5)
      refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
        simp only [Pi.inv_apply]; ring)).congr_deriv ?_
      push_cast; field_simp [hu.ne']
    refine ((hg_deriv u hu).sub hd_u5).congr_deriv ?_
    have hden_ne : r ^ 3 + u ^ 3 ≠ 0 := (add_pos hr3_pos (pow_pos hu 3)).ne'
    field_simp [hu.ne', hden_ne]; ring
  have hh_mono : StrictMonoOn h (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioi] at hu; rw [(hh_deriv u hu).deriv]
      exact div_pos (mul_pos (by norm_num) hr6_pos)
        (mul_pos (pow_pos hu 6) (add_pos hr3_pos (pow_pos hu 3)))
  have hbounds : ∀ θ₀ < (0 : ℝ),
      0 < faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) ∧
        faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) ≤
          2 * r ^ 3 / (5 * |θ₀| ^ 5) := by
    intro θ₀ hθ₀
    set u := -θ₀
    have hu : 0 < u := neg_pos.mpr hθ₀
    have hgu_eq : g u =
        faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) := by
      dsimp only [g, u]; rw [neg_neg, neg_sq]
    have hg_pos : 0 < g u := by
      by_contra hle; push Not at hle
      have hlt1 : g (u + 1) < 0 :=
        lt_of_lt_of_le (hg_anti hu (by linarith : 0 < u + 1) (by linarith)) hle
      have hge0 : g (u + 1) ≥ 0 := le_of_tendsto hg_lim
        (Filter.eventually_atTop.mpr ⟨u + 1, fun v hv ↦
          hg_anti.antitoneOn (by linarith : 0 < u + 1) (by linarith : 0 < v) hv⟩)
      linarith
    have hh_nonpos : h u ≤ 0 := ge_of_tendsto hh_lim
      (Filter.eventually_atTop.mpr ⟨u, fun v hv ↦
        hh_mono.monotoneOn hu (lt_of_lt_of_le hu hv) hv⟩)
    rw [← hgu_eq, abs_of_neg hθ₀]
    exact ⟨hg_pos, by dsimp only [h] at hh_nonpos; linarith⟩
  have hc_pos : 0 < 2 * r ^ 3 / 5 := div_pos (mul_pos (by norm_num) hr3_pos) (by norm_num)
  refine ⟨hbounds, ⟨2 * r ^ 3 / 5, hc_pos, fun θ₀ hθ₀ ↦ ?_⟩,
    ⟨1 + 2 * r ^ 3 / 5, add_pos zero_lt_one hc_pos, fun θ₀ hθ₀ ↦ ?_⟩⟩
  · have hneg : θ₀ < 0 := lt_of_le_of_lt hθ₀ (by norm_num)
    obtain ⟨h1, h2⟩ := hbounds θ₀ hneg
    have habs1 : 1 ≤ |θ₀| := by rw [abs_of_neg hneg]; linarith
    have hp35 : |θ₀| ^ 3 ≤ |θ₀| ^ 5 := by
      calc |θ₀| ^ 3 = |θ₀| ^ 3 * 1 ^ 2 := by ring
        _ ≤ |θ₀| ^ 3 * |θ₀| ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one habs1 2) (by positivity)
        _ = |θ₀| ^ 5 := by ring
    rw [abs_of_pos h1]
    calc faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2)
        ≤ 2 * r ^ 3 / (5 * |θ₀| ^ 5) := h2
      _ = (2 * r ^ 3 / 5) / |θ₀| ^ 5 := by ring
      _ ≤ (2 * r ^ 3 / 5) / |θ₀| ^ 3 := div_le_div_of_nonneg_left hc_pos.le (by positivity) hp35
  · have hneg : θ₀ < 0 := lt_of_le_of_lt hθ₀ (by norm_num)
    obtain ⟨h1, h2⟩ := hbounds θ₀ hneg
    have habs1 : 1 ≤ |θ₀| := by rw [abs_of_neg hneg]; linarith
    have hp25 : θ₀ ^ 2 ≤ |θ₀| ^ 5 := by
      calc θ₀ ^ 2 = |θ₀| ^ 2 * 1 ^ 3 := by rw [sq_abs]; ring
        _ ≤ |θ₀| ^ 2 * |θ₀| ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one habs1 3) (by positivity)
        _ = |θ₀| ^ 5 := by ring
    have hrem : faVanishingTime d lam θ₀ -
        (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2) ≤ (2 * r ^ 3 / 5) / θ₀ ^ 2 := by
      calc faVanishingTime d lam θ₀ - (4 * Real.pi / (3 * r ^ 2 * Real.sqrt 3) - 1 / θ₀ ^ 2)
          ≤ 2 * r ^ 3 / (5 * |θ₀| ^ 5) := h2
        _ = (2 * r ^ 3 / 5) / |θ₀| ^ 5 := by ring
        _ ≤ (2 * r ^ 3 / 5) / θ₀ ^ 2 :=
            div_le_div_of_nonneg_left hc_pos.le (sq_pos_of_ne_zero hneg.ne) hp25
    have hnn_rem : 0 ≤ (2 * r ^ 3 / 5) / θ₀ ^ 2 :=
      div_nonneg hc_pos.le (sq_nonneg θ₀)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [show -((1 + 2 * r ^ 3 / 5) / θ₀ ^ 2) =
        -(1 / θ₀ ^ 2) - (2 * r ^ 3 / 5) / θ₀ ^ 2 by ring]
      linarith
    · rw [show (1 + 2 * r ^ 3 / 5) / θ₀ ^ 2 = 1 / θ₀ ^ 2 + (2 * r ^ 3 / 5) / θ₀ ^ 2 by ring]
      linarith [one_div_pos.mpr (sq_pos_of_ne_zero hneg.ne)]

/-- Strict antitonicity of the vanishing time `T₀ = faVanishingTime d lam θ₀` with respect to
`λ > 0` for any fixed `d > 0` and `θ₀ < 0`: if `0 < λ' < λ`, then `T_{0, λ} < T_{0, λ'}`;
consequently for `λ¹ > ⋯ > λ^k > 0`, the vanishing times satisfy `T₀¹ < ⋯ < T₀^k`. -/
theorem fa_vanishing_time_strictAnti_lam {d θ₀ : ℝ} (hd : 0 < d) (hθ₀ : θ₀ < 0) :
    (∀ {lam' lam : ℝ}, 0 < lam' → lam' < lam →
      faVanishingTime d lam θ₀ < faVanishingTime d lam' θ₀) ∧
    (∀ {k : ℕ} {lam : Fin k → ℝ}, StrictAnti lam → (∀ i, 0 < lam i) →
      StrictMono fun i : Fin k ↦ faVanishingTime d (lam i) θ₀) := by
  have hpair : ∀ {lam' lam : ℝ}, 0 < lam' → lam' < lam →
      faVanishingTime d lam θ₀ < faVanishingTime d lam' θ₀ := by
    intro lam' lam hlam' hlt
    have hlam : 0 < lam := hlam'.trans hlt
    set r' := (2 * d * lam') ^ ((1 : ℝ) / 3)
    set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
    have hr' : 0 < r' := Real.rpow_pos_of_pos (by positivity) _
    have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hr'_lt : r' < r := Real.rpow_lt_rpow (by positivity) (by nlinarith) (by norm_num)
    have hr3_lt : r' ^ 3 < r ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hr'_lt
    let H : ℝ → ℝ := fun x ↦ zeroKPrim r x - zeroKPrim r' x
    have hHd : ∀ x ∈ Icc θ₀ 0,
        HasDerivAt H (2 / (r ^ 3 - x ^ 3) - 2 / (r' ^ 3 - x ^ 3)) x := fun x hx ↦
      (hasDerivAt_zeroKPrim hr (hx.2.trans_lt hr).ne).sub
        (hasDerivAt_zeroKPrim hr' (hx.2.trans_lt hr').ne)
    have hsa : StrictAntiOn H (Icc θ₀ 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc θ₀ 0)
        (fun x hx ↦ (hHd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hHd x (Ioo_subset_Icc_self hx)).deriv]
        have hx3_nonpos : x ^ 3 ≤ 0 := (Odd.pow_nonpos_iff (by decide : Odd 3)).mpr hx.2.le
        have hden' : 0 < r' ^ 3 - x ^ 3 := by linarith [pow_pos hr' 3]
        have hlt_d : r' ^ 3 - x ^ 3 < r ^ 3 - x ^ 3 := by linarith
        linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hden' hlt_d]
    have hH_lt : H 0 < H θ₀ := hsa ⟨le_rfl, hθ₀.le⟩ ⟨hθ₀.le, le_rfl⟩ hθ₀
    rw [← zeroKPrim_zero_sub_eq_faVanishingTime hd hlam (hθ₀.trans hr).ne,
      ← zeroKPrim_zero_sub_eq_faVanishingTime hd hlam' (hθ₀.trans hr').ne]
    dsimp only [H] at hH_lt; linarith
  exact ⟨hpair, fun hanti hpos i j hij ↦ hpair (hpos j) (hanti hij)⟩

/-! ### 4. Combined Anti-Regularization vs. Regularization Ordering and Non-Vacuity -/

/-- Opposite learning-time orderings across positive singular-value spectra `λ¹ > ⋯ > λ^k > 0` for
any `0 < d`:
1. **Anti-regularization (`Δ > 0`)**: there exists `K < 0` with `0 < faDiscriminant d K (λ i)` for
   all `i` such that the rescaled trajectories initialized at `θ₁^i(0) = r₂^i + e^{-δ}` converge
   as `δ → +∞` to the step function jumping at `T^i = faTransitionTime r₁^i r₂^i r₃^i`, and
   `T¹ > ⋯ > T^k` (`StrictAnti T`).
2. **Regularization (`K = 0`)**: for every `θ₀ < 0`, the zero-integration-constant trajectories
   initialized at `(θ₀, θ₀² / (2 d))` converge exponentially to `λ^i` and cross zero at the unique
   vanishing times `T₀^i = faVanishingTime d (λ i) θ₀ > 0`, which satisfy `T₀¹ < ⋯ < T₀^k`
   (`StrictMono T₀`). -/
theorem fa_anti_vs_regularization_ordering {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d)
    {lam : Fin k → ℝ} (hanti : StrictAnti lam) (hpos : ∀ i, 0 < lam i) :
    (∃ K < (0 : ℝ),
      (∀ i : Fin k, 0 < faDiscriminant d K (lam i)) ∧
      let T : Fin k → ℝ := fun i ↦
        let p := cubicRootsPosDisc d K (lam i)
        faTransitionTime p.1 p.2.1 p.2.2
      StrictAnti T ∧
      ∀ (i : Fin k) (t : ℝ), t ∈ Ici (0 : ℝ) →
        let p := cubicRootsPosDisc d K (lam i)
        let α := faMidpointUpper p.1 p.2.1 p.2.2
        α ∈ Ioo p.2.1 p.2.2 ∧
          Tendsto
            (fun δ : ℝ ↦
              (scalarFASol d (lam i) (p.2.1 + Real.exp (-δ))
                ((p.2.1 + Real.exp (-δ)) ^ 2 / (2 * d) + K)).1 (δ * t))
            atTop (𝓝 (if t < T i then p.2.1 else if t = T i then α else p.2.2))) ∧
    (∀ θ₀ < (0 : ℝ),
      let T₀ : Fin k → ℝ := fun i ↦ faVanishingTime d (lam i) θ₀
      StrictMono T₀ ∧
      ∀ i : Fin k,
        let θ := scalarFASol d (lam i) θ₀ (θ₀ ^ 2 / (2 * d))
        0 < T₀ i ∧ θ.1 (T₀ i) * θ.2 (T₀ i) = 0 ∧
        (∀ t ∈ Ico (0 : ℝ) (T₀ i), θ.1 t * θ.2 t < 0) ∧
        (∀ t > T₀ i, 0 < θ.1 t * θ.2 t) ∧
        ∃ C > 0, ∀ t ∈ Ici (0 : ℝ),
          |θ.2 t * θ.1 t - lam i| <
            C * Real.exp (-(3 / 2 : ℝ) * (d * lam i) ^ ((2 : ℝ) / 3) * t)) := by
  refine ⟨?_, fun θ₀ hθ₀ ↦ ?_⟩
  · set M := max 1 (27 * lam ⟨0, hk⟩ ^ 2 / (8 * d) + 1)
    set K := -M
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_gt : 27 * lam ⟨0, hk⟩ ^ 2 / (8 * d) < M :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hM3 : M ≤ M ^ 3 := by
      calc M = M * 1 ^ 2 := by ring
        _ ≤ M * M ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hM1 2)
            (zero_le_one.trans hM1)
        _ = M ^ 3 := by ring
    have hΔ0 : 0 < faDiscriminant d K (lam ⟨0, hk⟩) := by
      rw [faDiscriminant_def]
      have h8d : 27 * lam ⟨0, hk⟩ ^ 2 < 8 * d * M ^ 3 :=
        (div_lt_iff₀ (by positivity : 0 < 8 * d)).mp (lt_of_lt_of_le hM_gt hM3) |>
          fun h ↦ by linarith
      rw [show K ^ 3 = -M ^ 3 by dsimp only [K]; ring]
      nlinarith [sq_pos_of_pos hd]
    have hΔ_all : ∀ i : Fin k, 0 < faDiscriminant d K (lam i) := fun i ↦ by
      by_cases hi0 : i = ⟨0, hk⟩
      · rwa [hi0]
      · exact ((faTransitionTime_strictMono_lam hd).1 (hpos i)
          (hanti (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)))) hΔ0).1
    refine ⟨K, by dsimp only [K]; linarith, hΔ_all,
      (faTransitionTime_strictMono_lam hd).2 hk hanti hpos hΔ0, fun i t ht ↦ ?_⟩
    have hsp := cubicRootsPosDisc_spec hd (hΔ_all i)
    set p := cubicRootsPosDisc d K (lam i)
    let θ := fun δ : ℝ ↦
      scalarFASol d (lam i) (p.2.1 + Real.exp (-δ))
        ((p.2.1 + Real.exp (-δ)) ^ 2 / (2 * d) + K)
    have hthm := fa_implicit_anti_regularization hd hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
      (θ₁ := fun δ ↦ (θ δ).1) (θ₂ := fun δ ↦ (θ δ).2)
      (fun δ _ ↦ scalarFASol_isScalarFASol hd (lam i) _ _)
      (fun δ _ ↦ (scalarFASol_zero hd (lam i) _ _).1)
      (fun δ _ ↦ by
        have hz := scalarFASol_zero hd (lam i) (p.2.1 + Real.exp (-δ))
          ((p.2.1 + Real.exp (-δ)) ^ 2 / (2 * d) + K)
        change faIntegrationConst d ((θ δ).1 0) ((θ δ).2 0) = K
        rw [hz.1, hz.2, faIntegrationConst_def]; ring)
    exact ⟨hthm.1, hthm.2 t ht⟩
  · refine ⟨(fa_vanishing_time_strictAnti_lam hd hθ₀).2 hanti hpos, fun i ↦ ?_⟩
    let θ := scalarFASol d (lam i) θ₀ (θ₀ ^ 2 / (2 * d))
    have hsol := scalarFASol_isScalarFASol hd (lam i) θ₀ (θ₀ ^ 2 / (2 * d))
    have hz := scalarFASol_zero hd (lam i) θ₀ (θ₀ ^ 2 / (2 * d))
    have hv := (fa_vanishing_time_spec hd (hpos i) hsol hz.1 hz.2).2.2 hθ₀
    exact ⟨hv.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
      (fa_conv_scalar hd (hpos i) hsol hz.1 hz.2).2⟩

/-- Concrete 2-component intended-domain witness (`d = 1/2`, `K = -4`, `λ = (2, 1)`): both
discriminants are strictly positive (`Δ = 148` and `Δ = 229`), the `Δ > 0` step-transition times
satisfy `0 < T₂ < T₁` (smaller singular value jumps earlier), and under `K = 0` with `θ₀ = -1`
the vanishing times satisfy `0 < T_{0,1} < T_{0,2}` (larger singular value crosses zero
earlier). -/
theorem implicit_reg_fig2_witness :
    let d : ℝ := 1 / 2
    let K : ℝ := -4
    let lam : Fin 2 → ℝ := ![2, 1]
    let T : Fin 2 → ℝ := fun i ↦
      let p := cubicRootsPosDisc d K (lam i)
      faTransitionTime p.1 p.2.1 p.2.2
    let T₀ : Fin 2 → ℝ := fun i ↦ faVanishingTime d (lam i) (-1)
    faDiscriminant d K (lam 0) = 148 ∧
      faDiscriminant d K (lam 1) = 229 ∧
      0 < T 1 ∧ T 1 < T 0 ∧
      0 < T₀ 0 ∧ T₀ 0 < T₀ 1 := by
  intro d K lam T T₀
  have hd : 0 < d := by norm_num [d]
  have hΔ0 : faDiscriminant d K (lam 0) = 148 := by
    rw [faDiscriminant_def]; norm_num [d, K, lam]
  have hΔ1 : faDiscriminant d K (lam 1) = 229 := by
    rw [faDiscriminant_def]; norm_num [d, K, lam]
  have hanti : StrictAnti lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpos : ∀ i : Fin 2, 0 < lam i := by
    intro i; fin_cases i <;> norm_num [lam]
  have hT_anti : StrictAnti T :=
    (faTransitionTime_strictMono_lam hd).2 (by decide : 0 < 2) hanti hpos
      (by change 0 < faDiscriminant d K (lam 0); rw [hΔ0]; norm_num)
  have hT1_pos : 0 < T 1 := by
    have hsp := cubicRootsPosDisc_spec hd (by rw [hΔ1]; norm_num : 0 < faDiscriminant d K (lam 1))
    dsimp only [T, faTransitionTime]
    exact div_pos (by norm_num) (mul_pos (sub_pos.mpr hsp.2.2.2.1) (sub_pos.mpr hsp.2.2.1))
  have hT₀_mono : StrictMono T₀ :=
    (fa_vanishing_time_strictAnti_lam hd (by norm_num : (-1 : ℝ) < 0)).2 hanti hpos
  have hT₀0_pos : 0 < T₀ 0 := by
    have hsol := scalarFASol_isScalarFASol hd (lam 0) (-1) ((-1 : ℝ) ^ 2 / (2 * d))
    have hz := scalarFASol_zero hd (lam 0) (-1) ((-1 : ℝ) ^ 2 / (2 * d))
    exact ((fa_vanishing_time_spec hd (hpos 0) hsol hz.1 hz.2).2.2 (by norm_num)).1
  exact ⟨hΔ0, hΔ1, hT1_pos, hT_anti (by decide : (0 : Fin 2) < 1),
    hT₀0_pos, hT₀_mono (by decide : (0 : Fin 2) < 1)⟩

end Papers.arxiv_2110_10815
