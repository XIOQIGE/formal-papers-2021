module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej, "Inverted
   solutions of KdV-type and Gardner equations", arXiv:2107.14237,
   https://arxiv.org/abs/2107.14237, DOI: https://doi.org/10.12693/APhysPolA.140.445. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14237.KdVThreeSolitonSolutions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Three-Soliton Inversion Symmetry and Complexification

Formalization of the positivity, non-constancy, moving-frame KdV property, wave inversion
symmetry, counterexample to printed $\alpha' = \alpha$, and unified complex principal-square-root
representation of the three-soliton solution from Section 1.1 (``--``,
`main.tex:125-145`) of Anna Karczewska and Piotr Rozmej, *"Inverted solutions of KdV-type and
Gardner equations"* (`arXiv:2107.14237v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_14237

private lemma threeSoliton_wavenumber_order {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    0 < Real.sqrt ((3 * α / (4 * β)) * A₁) ∧
      Real.sqrt ((3 * α / (4 * β)) * A₁) < Real.sqrt ((3 * α / (4 * β)) * A₂) ∧
      Real.sqrt ((3 * α / (4 * β)) * A₂) < Real.sqrt ((3 * α / (4 * β)) * A₃) := by
  have hA₂ : 0 < A₂ := hA₁.trans hA₁₂
  have hA₃ : 0 < A₃ := hA₂.trans hA₂₃
  exact ⟨Real.sqrt_pos.2 (by positivity),
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hA₁₂ (by positivity)),
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hA₂₃ (by positivity))⟩

private lemma threeSoliton_coeff_pos {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃) :
    0 < (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁) ∧
      0 < (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁) ∧
      0 < (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁) ∧
      0 < (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁) :=
  ⟨mul_pos (mul_pos (by linarith) (by linarith)) (by linarith),
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith),
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith),
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩

private lemma threeSoliton_tau_log_deriv_id (c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ φ₁ φ₂ φ₃ φ₄ : ℝ) :
    (c₁ * Real.cosh φ₁ + c₂ * Real.cosh φ₂ + c₃ * Real.cosh φ₃ + c₄ * Real.cosh φ₄) *
        (c₁ * p₁ ^ 2 * Real.cosh φ₁ + c₂ * p₂ ^ 2 * Real.cosh φ₂ +
          c₃ * p₃ ^ 2 * Real.cosh φ₃ + c₄ * p₄ ^ 2 * Real.cosh φ₄) -
      (c₁ * p₁ * Real.sinh φ₁ + c₂ * p₂ * Real.sinh φ₂ +
        c₃ * p₃ * Real.sinh φ₃ + c₄ * p₄ * Real.sinh φ₄) ^ 2 =
      c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 +
        c₁ * c₂ * (((p₁ - p₂) ^ 2 / 2) * Real.cosh (φ₁ + φ₂) +
          ((p₁ + p₂) ^ 2 / 2) * Real.cosh (φ₁ - φ₂)) +
        c₁ * c₃ * (((p₁ - p₃) ^ 2 / 2) * Real.cosh (φ₁ + φ₃) +
          ((p₁ + p₃) ^ 2 / 2) * Real.cosh (φ₁ - φ₃)) +
        c₁ * c₄ * (((p₁ - p₄) ^ 2 / 2) * Real.cosh (φ₁ + φ₄) +
          ((p₁ + p₄) ^ 2 / 2) * Real.cosh (φ₁ - φ₄)) +
        c₂ * c₃ * (((p₂ - p₃) ^ 2 / 2) * Real.cosh (φ₂ + φ₃) +
          ((p₂ + p₃) ^ 2 / 2) * Real.cosh (φ₂ - φ₃)) +
        c₂ * c₄ * (((p₂ - p₄) ^ 2 / 2) * Real.cosh (φ₂ + φ₄) +
          ((p₂ + p₄) ^ 2 / 2) * Real.cosh (φ₂ - φ₄)) +
        c₃ * c₄ * (((p₃ - p₄) ^ 2 / 2) * Real.cosh (φ₃ + φ₄) +
          ((p₃ + p₄) ^ 2 / 2) * Real.cosh (φ₃ - φ₄)) := by
  have hpair : ∀ (a b u v : ℝ),
      (a ^ 2 + b ^ 2) * Real.cosh u * Real.cosh v - 2 * a * b * Real.sinh u * Real.sinh v =
        ((a - b) ^ 2 / 2) * Real.cosh (u + v) + ((a + b) ^ 2 / 2) * Real.cosh (u - v) := by
    intro a b u v; rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [← hpair p₁ p₂ φ₁ φ₂, ← hpair p₁ p₃ φ₁ φ₃, ← hpair p₁ p₄ φ₁ φ₄,
    ← hpair p₂ p₃ φ₂ φ₃, ← hpair p₂ p₄ φ₂ φ₄, ← hpair p₃ p₄ φ₃ φ₄]
  linear_combination
    c₁ ^ 2 * p₁ ^ 2 * Real.cosh_sq_sub_sinh_sq φ₁ +
    c₂ ^ 2 * p₂ ^ 2 * Real.cosh_sq_sub_sinh_sq φ₂ +
    c₃ ^ 2 * p₃ ^ 2 * Real.cosh_sq_sub_sinh_sq φ₃ +
    c₄ ^ 2 * p₄ ^ 2 * Real.cosh_sq_sub_sinh_sq φ₄

private lemma threeSoliton_tau_log_deriv_pos (k₁ k₂ k₃ θ₁ θ₂ θ₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)
    let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)
    let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let p₁ := k₁ + k₂ + k₃; let p₂ := k₁ + k₂ - k₃
    let p₃ := k₁ - k₂ + k₃; let p₄ := -k₁ + k₂ + k₃
    let φ₁ := θ₁ + θ₂ + θ₃; let φ₂ := θ₁ + θ₂ - θ₃
    let φ₃ := θ₁ - θ₂ + θ₃; let φ₄ := -θ₁ + θ₂ + θ₃
    let τ := c₁ * Real.cosh φ₁ + c₂ * Real.cosh φ₂ + c₃ * Real.cosh φ₃ + c₄ * Real.cosh φ₄
    let τ₁ := c₁ * p₁ * Real.sinh φ₁ + c₂ * p₂ * Real.sinh φ₂ +
      c₃ * p₃ * Real.sinh φ₃ + c₄ * p₄ * Real.sinh φ₄
    let τ₂ := c₁ * p₁ ^ 2 * Real.cosh φ₁ + c₂ * p₂ ^ 2 * Real.cosh φ₂ +
      c₃ * p₃ ^ 2 * Real.cosh φ₃ + c₄ * p₄ ^ 2 * Real.cosh φ₄
    0 < τ * τ₂ - τ₁ ^ 2 := by
  dsimp only
  rcases threeSoliton_coeff_pos hk₁ hk₁₂ hk₂₃ with ⟨hc₁, hc₂, hc₃, hc₄⟩
  have hp₁ : 0 < k₁ + k₂ + k₃ := by linarith
  rw [threeSoliton_tau_log_deriv_id]
  have hnonneg : ∀ (a b c d u v : ℝ), 0 ≤ a → 0 ≤ b →
      0 ≤ a * b * ((c ^ 2 / 2) * Real.cosh u + (d ^ 2 / 2) * Real.cosh v) :=
    fun a b c d u v ha hb ↦ mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (mul_nonneg (by positivity) (Real.cosh_pos u).le)
        (mul_nonneg (by positivity) (Real.cosh_pos v).le))
  refine add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg
                (add_pos_of_pos_of_nonneg
                  (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
                  (by positivity))
                (by positivity))
              (hnonneg _ _ _ _ _ _ hc₁.le hc₂.le))
            (hnonneg _ _ _ _ _ _ hc₁.le hc₃.le))
          (hnonneg _ _ _ _ _ _ hc₁.le hc₄.le))
        (hnonneg _ _ _ _ _ _ hc₂.le hc₃.le))
      (hnonneg _ _ _ _ _ _ hc₂.le hc₄.le))
    (hnonneg _ _ _ _ _ _ hc₃.le hc₄.le)

private lemma kdvThreeSolitonSmooth_pos {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    0 < kdvThreeSolitonSmooth α β A₁ A₂ A₃ x t := by
  set k₁ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  set k₃ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  rcases threeSoliton_wavenumber_order hα hβ hA₁ hA₁₂ hA₂₃ with ⟨hk₁, hk₁₂, hk₂₃⟩
  have hnum := threeSoliton_tau_log_deriv_pos k₁ k₂ k₃
    (solitonTheta α β A₁ x t) (solitonTheta α β A₂ x t) (solitonTheta α β A₃ x t) hk₁ hk₁₂ hk₂₃
  dsimp only at hnum
  rcases threeSoliton_coeff_pos hk₁ hk₁₂ hk₂₃ with ⟨hc₁, hc₂, hc₃, hc₄⟩
  have hτ_pos : 0 < (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁) *
      Real.cosh (solitonTheta α β A₁ x t + solitonTheta α β A₂ x t + solitonTheta α β A₃ x t) +
    (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁) *
      Real.cosh (solitonTheta α β A₁ x t + solitonTheta α β A₂ x t - solitonTheta α β A₃ x t) +
    (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁) *
      Real.cosh (solitonTheta α β A₁ x t - solitonTheta α β A₂ x t + solitonTheta α β A₃ x t) +
    (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁) *
      Real.cosh (-solitonTheta α β A₁ x t + solitonTheta α β A₂ x t + solitonTheta α β A₃ x t) :=
    add_pos
      (add_pos (add_pos (mul_pos hc₁ (Real.cosh_pos _)) (mul_pos hc₂ (Real.cosh_pos _)))
        (mul_pos hc₃ (Real.cosh_pos _)))
      (mul_pos hc₄ (Real.cosh_pos _))
  rw [kdvThreeSolitonSmooth_def]
  dsimp only
  exact mul_pos (by positivity) (div_pos hnum (sq_pos_of_pos hτ_pos))

private lemma threeSoliton_num_le_exp {c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ E : ℝ}
    {a₁₂ b₁₂ a₁₃ b₁₃ a₁₄ b₁₄ a₂₃ b₂₃ a₂₄ b₂₄ a₃₄ b₃₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hE : 1 ≤ E)
    (ha₁₂ : a₁₂ ≤ E) (hb₁₂ : b₁₂ ≤ E) (ha₁₃ : a₁₃ ≤ E) (hb₁₃ : b₁₃ ≤ E)
    (ha₁₄ : a₁₄ ≤ E) (hb₁₄ : b₁₄ ≤ E) (ha₂₃ : a₂₃ ≤ E) (hb₂₃ : b₂₃ ≤ E)
    (ha₂₄ : a₂₄ ≤ E) (hb₂₄ : b₂₄ ≤ E) (ha₃₄ : a₃₄ ≤ E) (hb₃₄ : b₃₄ ≤ E) :
    c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 +
        c₁ * c₂ * (((p₁ - p₂) ^ 2 / 2) * a₁₂ + ((p₁ + p₂) ^ 2 / 2) * b₁₂) +
        c₁ * c₃ * (((p₁ - p₃) ^ 2 / 2) * a₁₃ + ((p₁ + p₃) ^ 2 / 2) * b₁₃) +
        c₁ * c₄ * (((p₁ - p₄) ^ 2 / 2) * a₁₄ + ((p₁ + p₄) ^ 2 / 2) * b₁₄) +
        c₂ * c₃ * (((p₂ - p₃) ^ 2 / 2) * a₂₃ + ((p₂ + p₃) ^ 2 / 2) * b₂₃) +
        c₂ * c₄ * (((p₂ - p₄) ^ 2 / 2) * a₂₄ + ((p₂ + p₄) ^ 2 / 2) * b₂₄) +
        c₃ * c₄ * (((p₃ - p₄) ^ 2 / 2) * a₃₄ + ((p₃ + p₄) ^ 2 / 2) * b₃₄) ≤
      (1 + c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 +
        c₁ * c₂ * ((p₁ - p₂) ^ 2 / 2 + (p₁ + p₂) ^ 2 / 2) +
        c₁ * c₃ * ((p₁ - p₃) ^ 2 / 2 + (p₁ + p₃) ^ 2 / 2) +
        c₁ * c₄ * ((p₁ - p₄) ^ 2 / 2 + (p₁ + p₄) ^ 2 / 2) +
        c₂ * c₃ * ((p₂ - p₃) ^ 2 / 2 + (p₂ + p₃) ^ 2 / 2) +
        c₂ * c₄ * ((p₂ - p₄) ^ 2 / 2 + (p₂ + p₄) ^ 2 / 2) +
        c₃ * c₄ * ((p₃ - p₄) ^ 2 / 2 + (p₃ + p₄) ^ 2 / 2)) * E := by
  have h0 : c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 ≤
      (1 + c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2) * E := by
    have hnn : 0 ≤ c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 := by
      positivity
    linarith [mul_le_mul_of_nonneg_left hE hnn]
  have hpair : ∀ {ci cj pi pj ai bi : ℝ}, 0 ≤ ci → 0 ≤ cj → ai ≤ E → bi ≤ E →
      ci * cj * (((pi - pj) ^ 2 / 2) * ai + ((pi + pj) ^ 2 / 2) * bi) ≤
        ci * cj * ((pi - pj) ^ 2 / 2 + (pi + pj) ^ 2 / 2) * E :=
    fun {ci cj pi pj ai bi} hci hcj hai hbi ↦ by
      have ha : ci * cj * ((pi - pj) ^ 2 / 2) * ai ≤ ci * cj * ((pi - pj) ^ 2 / 2) * E :=
        mul_le_mul_of_nonneg_left hai (by positivity)
      have hb : ci * cj * ((pi + pj) ^ 2 / 2) * bi ≤ ci * cj * ((pi + pj) ^ 2 / 2) * E :=
        mul_le_mul_of_nonneg_left hbi (by positivity)
      linarith
  have h12 := hpair (pi := p₁) (pj := p₂) hc₁ hc₂ ha₁₂ hb₁₂
  have h13 := hpair (pi := p₁) (pj := p₃) hc₁ hc₃ ha₁₃ hb₁₃
  have h14 := hpair (pi := p₁) (pj := p₄) hc₁ hc₄ ha₁₄ hb₁₄
  have h23 := hpair (pi := p₂) (pj := p₃) hc₂ hc₃ ha₂₃ hb₂₃
  have h24 := hpair (pi := p₂) (pj := p₄) hc₂ hc₄ ha₂₄ hb₂₄
  have h34 := hpair (pi := p₃) (pj := p₄) hc₃ hc₄ ha₃₄ hb₃₄
  linarith

private lemma threeSoliton_exp_tail_lt {c M c₁ u₀ k₁ x : ℝ}
    (hc₁ : c₁ ≠ 0) (hu₀ : 0 < u₀) (hk₁ : 0 < k₁)
    (hx2 : 4 * c * M / (c₁ ^ 2 * u₀ * (2 * k₁)) + 1 ≤ x) :
    4 * c * M / (c₁ ^ 2 * Real.exp (2 * k₁ * x)) < u₀ := by
  rw [div_lt_iff₀ (by positivity)]
  have hpos_denom : 0 < c₁ ^ 2 * u₀ * (2 * k₁) := by positivity
  have h1 : 4 * c * M / (c₁ ^ 2 * u₀ * (2 * k₁)) < x := by linarith only [hx2]
  have h2 := (div_lt_iff₀ hpos_denom).1 h1
  have hexp_lin : 2 * k₁ * x ≤ Real.exp (2 * k₁ * x) := by
    linarith only [Real.add_one_le_exp (2 * k₁ * x)]
  have hmul : 4 * c * M < u₀ * c₁ ^ 2 * (2 * k₁ * x) := by linarith only [h2]
  have hle_exp : u₀ * c₁ ^ 2 * (2 * k₁ * x) ≤ u₀ * c₁ ^ 2 * Real.exp (2 * k₁ * x) :=
    mul_le_mul_of_nonneg_left hexp_lin (by positivity)
  linarith only [hmul, hle_exp]

private noncomputable def threeSolitonBoundM (c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ : ℝ) : ℝ :=
  1 + c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 +
    c₁ * c₂ * ((p₁ - p₂) ^ 2 / 2 + (p₁ + p₂) ^ 2 / 2) +
    c₁ * c₃ * ((p₁ - p₃) ^ 2 / 2 + (p₁ + p₃) ^ 2 / 2) +
    c₁ * c₄ * ((p₁ - p₄) ^ 2 / 2 + (p₁ + p₄) ^ 2 / 2) +
    c₂ * c₃ * ((p₂ - p₃) ^ 2 / 2 + (p₂ + p₃) ^ 2 / 2) +
    c₂ * c₄ * ((p₂ - p₄) ^ 2 / 2 + (p₂ + p₄) ^ 2 / 2) +
    c₃ * c₄ * ((p₃ - p₄) ^ 2 / 2 + (p₃ + p₄) ^ 2 / 2)

private lemma threeSolitonBoundM_pos (c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) :
    0 < threeSolitonBoundM c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ := by
  unfold threeSolitonBoundM; positivity

private lemma threeSoliton_profile_lt_of_large {c k₁ k₂ k₃ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ u₀ : ℝ}
    (hc_pos : 0 < c) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hu₀ : 0 < u₀) :
    ∃ x : ℝ, 0 < x ∧
      let τx := c₁ * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
        c₂ * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        c₃ * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        c₄ * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)
      let τ₁x := c₁ * p₁ * Real.sinh (k₁ * x + k₂ * x + k₃ * x) +
        c₂ * p₂ * Real.sinh (k₁ * x + k₂ * x - k₃ * x) +
        c₃ * p₃ * Real.sinh (k₁ * x - k₂ * x + k₃ * x) +
        c₄ * p₄ * Real.sinh (-k₁ * x + k₂ * x + k₃ * x)
      let τ₂x := c₁ * p₁ ^ 2 * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
        c₂ * p₂ ^ 2 * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        c₃ * p₃ ^ 2 * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        c₄ * p₄ ^ 2 * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)
      c * ((τx * τ₂x - τ₁x ^ 2) / τx ^ 2) < u₀ := by
  have hk₂ : 0 < k₂ := hk₁.trans hk₁₂
  have hk₃ : 0 < k₃ := hk₂.trans hk₂₃
  let K := k₂ + k₃
  have hK : 0 < K := by dsimp only [K]; linarith only [hk₂, hk₃]
  let M := threeSolitonBoundM c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
  have hM : 0 < M := threeSolitonBoundM_pos c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ hc₁ hc₂ hc₃ hc₄
  obtain ⟨x, hx_pos, hx2⟩ : ∃ x : ℝ,
      0 < x ∧ 4 * c * M / (c₁ ^ 2 * u₀ * (2 * k₁)) + 1 ≤ x :=
    ⟨max 1 (4 * c * M / (c₁ ^ 2 * u₀ * (2 * k₁)) + 1),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _⟩
  refine ⟨x, hx_pos, ?_⟩
  dsimp only
  set τx := c₁ * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
    c₂ * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
    c₃ * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
    c₄ * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)
  set τ₁x := c₁ * p₁ * Real.sinh (k₁ * x + k₂ * x + k₃ * x) +
    c₂ * p₂ * Real.sinh (k₁ * x + k₂ * x - k₃ * x) +
    c₃ * p₃ * Real.sinh (k₁ * x - k₂ * x + k₃ * x) +
    c₄ * p₄ * Real.sinh (-k₁ * x + k₂ * x + k₃ * x)
  set τ₂x := c₁ * p₁ ^ 2 * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
    c₂ * p₂ ^ 2 * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
    c₃ * p₃ ^ 2 * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
    c₄ * p₄ ^ 2 * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)
  have hτx_lb : (c₁ / 2) * Real.exp ((k₁ + k₂ + k₃) * x) ≤ τx := by
    have hcosh1 : Real.exp ((k₁ + k₂ + k₃) * x) / 2 ≤
        Real.cosh (k₁ * x + k₂ * x + k₃ * x) := by
      rw [Real.cosh_eq, show k₁ * x + k₂ * x + k₃ * x = (k₁ + k₂ + k₃) * x by ring]
      linarith only [Real.exp_pos (-((k₁ + k₂ + k₃) * x))]
    have hpos234 : 0 ≤ c₂ * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        c₃ * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        c₄ * Real.cosh (-k₁ * x + k₂ * x + k₃ * x) :=
      add_nonneg (add_nonneg (mul_nonneg hc₂.le (Real.cosh_pos _).le)
        (mul_nonneg hc₃.le (Real.cosh_pos _).le)) (mul_nonneg hc₄.le (Real.cosh_pos _).le)
    have hmul1 : (c₁ / 2) * Real.exp ((k₁ + k₂ + k₃) * x) ≤
        c₁ * Real.cosh (k₁ * x + k₂ * x + k₃ * x) := by
      linarith only [mul_le_mul_of_nonneg_left hcosh1 hc₁.le]
    dsimp only [τx]; linarith only [hmul1, hpos234]
  have hden_lb : (c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x) ≤ τx ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) hτx_lb
    have hexp2 : Real.exp ((k₁ + k₂ + k₃) * x) * Real.exp ((k₁ + k₂ + k₃) * x) =
        Real.exp (2 * (k₁ + k₂ + k₃) * x) := by rw [← Real.exp_add]; congr 1; ring
    have hsq_eq : (c₁ / 2 * Real.exp ((k₁ + k₂ + k₃) * x)) *
        (c₁ / 2 * Real.exp ((k₁ + k₂ + k₃) * x)) =
        (c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x) := by
      calc (c₁ / 2 * Real.exp ((k₁ + k₂ + k₃) * x)) *
            (c₁ / 2 * Real.exp ((k₁ + k₂ + k₃) * x))
          = (c₁ ^ 2 / 4) *
              (Real.exp ((k₁ + k₂ + k₃) * x) * Real.exp ((k₁ + k₂ + k₃) * x)) := by ring
        _ = (c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x) := by rw [hexp2]
    rw [hsq_eq, ← sq] at hsq; exact hsq
  have hnum_eq : τx * τ₂x - τ₁x ^ 2 =
      c₁ ^ 2 * p₁ ^ 2 + c₂ ^ 2 * p₂ ^ 2 + c₃ ^ 2 * p₃ ^ 2 + c₄ ^ 2 * p₄ ^ 2 +
        c₁ * c₂ * (((p₁ - p₂) ^ 2 / 2) * Real.cosh ((2 * k₁ + 2 * k₂) * x) +
          ((p₁ + p₂) ^ 2 / 2) * Real.cosh ((2 * k₃) * x)) +
        c₁ * c₃ * (((p₁ - p₃) ^ 2 / 2) * Real.cosh ((2 * k₁ + 2 * k₃) * x) +
          ((p₁ + p₃) ^ 2 / 2) * Real.cosh ((2 * k₂) * x)) +
        c₁ * c₄ * (((p₁ - p₄) ^ 2 / 2) * Real.cosh ((2 * k₂ + 2 * k₃) * x) +
          ((p₁ + p₄) ^ 2 / 2) * Real.cosh ((2 * k₁) * x)) +
        c₂ * c₃ * (((p₂ - p₃) ^ 2 / 2) * Real.cosh ((2 * k₁) * x) +
          ((p₂ + p₃) ^ 2 / 2) * Real.cosh ((2 * k₂ - 2 * k₃) * x)) +
        c₂ * c₄ * (((p₂ - p₄) ^ 2 / 2) * Real.cosh ((2 * k₂) * x) +
          ((p₂ + p₄) ^ 2 / 2) * Real.cosh ((2 * k₁ - 2 * k₃) * x)) +
        c₃ * c₄ * (((p₃ - p₄) ^ 2 / 2) * Real.cosh ((2 * k₃) * x) +
          ((p₃ + p₄) ^ 2 / 2) * Real.cosh ((2 * k₁ - 2 * k₂) * x)) := by
    dsimp only [τx, τ₁x, τ₂x]
    rw [threeSoliton_tau_log_deriv_id,
      show (k₁ * x + k₂ * x + k₃ * x) + (k₁ * x + k₂ * x - k₃ * x) = (2 * k₁ + 2 * k₂) * x by ring,
      show (k₁ * x + k₂ * x + k₃ * x) - (k₁ * x + k₂ * x - k₃ * x) = (2 * k₃) * x by ring,
      show (k₁ * x + k₂ * x + k₃ * x) + (k₁ * x - k₂ * x + k₃ * x) = (2 * k₁ + 2 * k₃) * x by ring,
      show (k₁ * x + k₂ * x + k₃ * x) - (k₁ * x - k₂ * x + k₃ * x) = (2 * k₂) * x by ring,
      show (k₁ * x + k₂ * x + k₃ * x) + (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₂ + 2 * k₃) * x by ring,
      show (k₁ * x + k₂ * x + k₃ * x) - (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₁) * x by ring,
      show (k₁ * x + k₂ * x - k₃ * x) + (k₁ * x - k₂ * x + k₃ * x) = (2 * k₁) * x by ring,
      show (k₁ * x + k₂ * x - k₃ * x) - (k₁ * x - k₂ * x + k₃ * x) = (2 * k₂ - 2 * k₃) * x by ring,
      show (k₁ * x + k₂ * x - k₃ * x) + (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₂) * x by ring,
      show (k₁ * x + k₂ * x - k₃ * x) - (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₁ - 2 * k₃) * x by ring,
      show (k₁ * x - k₂ * x + k₃ * x) + (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₃) * x by ring,
      show (k₁ * x - k₂ * x + k₃ * x) - (-k₁ * x + k₂ * x + k₃ * x) = (2 * k₁ - 2 * k₂) * x by ring]
  have hcosh_K : ∀ w : ℝ, |w| ≤ 2 * K → Real.cosh (w * x) ≤ Real.exp (2 * K * x) := fun w hw ↦ by
    have h1 : Real.cosh (w * x) ≤ Real.exp |w * x| := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_le_exp.2 (le_abs_self (w * x)),
        Real.exp_le_exp.2 (neg_le_abs (w * x))]
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [abs_mul, abs_of_pos hx_pos]; exact mul_le_mul_of_nonneg_right hw hx_pos.le
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * K * x) := Real.one_le_exp (by positivity)
  have hnum_le : τx * τ₂x - τ₁x ^ 2 ≤ M * Real.exp (2 * K * x) := by
    rw [hnum_eq]
    dsimp only [M]
    rw [threeSolitonBoundM]
    have hK_eq : 2 * K = 2 * k₂ + 2 * k₃ := by dsimp only [K]; ring
    have hb1 : Real.cosh ((2 * k₁ + 2 * k₂) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₁, hk₂]), hK_eq]; linarith only [hk₁, hk₃,
        hk₁₂, hk₂₃])
    have hb2 : Real.cosh ((2 * k₃) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₃]), hK_eq]; linarith only [hk₂])
    have hb3 : Real.cosh ((2 * k₁ + 2 * k₃) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₁, hk₃]), hK_eq]; linarith only [hk₁₂])
    have hb4 : Real.cosh ((2 * k₂) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₂]), hK_eq]; linarith only [hk₃])
    have hb5 : Real.cosh ((2 * k₂ + 2 * k₃) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₂, hk₃]), hK_eq])
    have hb6 : Real.cosh ((2 * k₁) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_pos (by linarith only [hk₁]), hK_eq]; linarith only [hk₁₂, hk₂, hk₃])
    have hb7 : Real.cosh ((2 * k₂ - 2 * k₃) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_neg (by linarith only [hk₂₃]), hK_eq]; linarith only [hk₂, hk₃])
    have hb8 : Real.cosh ((2 * k₁ - 2 * k₃) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_neg (by linarith only [hk₁₂, hk₂₃]), hK_eq]; linarith only [hk₁, hk₂,
        hk₃])
    have hb9 : Real.cosh ((2 * k₁ - 2 * k₂) * x) ≤ Real.exp (2 * K * x) :=
      hcosh_K _ (by rw [abs_of_neg (by linarith only [hk₁₂]), hK_eq]; linarith only [hk₁, hk₂, hk₃])
    exact threeSoliton_num_le_exp hc₁.le hc₂.le hc₃.le hc₄.le hexp_ge1
      hb1 hb2 hb3 hb4 hb5 hb6 hb6 hb7 hb4 hb8 hb2 hb9
  have hexp_split : Real.exp (2 * (k₁ + k₂ + k₃) * x) =
      Real.exp (2 * k₁ * x) * Real.exp (2 * K * x) := by
    rw [← Real.exp_add]; congr 1; dsimp only [K]; ring
  have hupper : c * ((τx * τ₂x - τ₁x ^ 2) / τx ^ 2) ≤
      4 * c * M / (c₁ ^ 2 * Real.exp (2 * k₁ * x)) := by
    have hden_pos : 0 < (c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x) := by positivity
    have hdiv : (τx * τ₂x - τ₁x ^ 2) / τx ^ 2 ≤
        (M * Real.exp (2 * K * x)) / ((c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x)) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_lb
    have hsimp : c * ((M * Real.exp (2 * K * x)) /
        ((c₁ ^ 2 / 4) * Real.exp (2 * (k₁ + k₂ + k₃) * x))) =
        4 * c * M / (c₁ ^ 2 * Real.exp (2 * k₁ * x)) := by
      rw [hexp_split]
      have heK : Real.exp (2 * K * x) ≠ 0 := (Real.exp_pos _).ne'
      have he1 : Real.exp (2 * k₁ * x) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hc₁.ne', heK, he1]
    exact (mul_le_mul_of_nonneg_left hdiv hc_pos.le).trans_eq hsimp
  exact lt_of_le_of_lt hupper (threeSoliton_exp_tail_lt hc₁.ne' hu₀ hk₁ hx2)

/-- Non-constancy of `kdvThreeSolitonSmooth`: since $u(0, 0) > 0$ while $u(x, 0) \to 0$ as
$x \to +\infty$, there exists $x \in \mathbb{R}$ with $u(0, 0) \neq u(x, 0)$. -/
theorem kdvThreeSolitonSmooth_nonconstant {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    ∃ x : ℝ, kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 ≠ kdvThreeSolitonSmooth α β A₁ A₂ A₃ x 0 := by
  have hu00 : 0 < kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 :=
    kdvThreeSolitonSmooth_pos hα hβ hA₁ hA₁₂ hA₂₃
  set c := 4 * β / (3 * α)
  set k₁ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  set k₃ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  have hc_pos : 0 < c := by positivity
  rcases threeSoliton_wavenumber_order hα hβ hA₁ hA₁₂ hA₂₃ with ⟨hk₁, hk₁₂, hk₂₃⟩
  rcases threeSoliton_coeff_pos hk₁ hk₁₂ hk₂₃ with ⟨hc₁, hc₂, hc₃, hc₄⟩
  rcases threeSoliton_profile_lt_of_large (p₁ := k₁ + k₂ + k₃) (p₂ := k₁ + k₂ - k₃)
      (p₃ := k₁ - k₂ + k₃) (p₄ := -k₁ + k₂ + k₃)
      hc_pos hk₁ hk₁₂ hk₂₃ hc₁ hc₂ hc₃ hc₄ hu00 with ⟨x, _, hlt⟩
  refine ⟨x, fun heq ↦ ?_⟩
  have hθ₁ : solitonTheta α β A₁ x 0 = k₁ * x := by simp [solitonTheta_def, k₁]
  have hθ₂ : solitonTheta α β A₂ x 0 = k₂ * x := by simp [solitonTheta_def, k₂]
  have hθ₃ : solitonTheta α β A₃ x 0 = k₃ * x := by simp [solitonTheta_def, k₃]
  have hux_eq : kdvThreeSolitonSmooth α β A₁ A₂ A₃ x 0 =
      c * (((((k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)) * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
        ((k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)) * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        ((k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)) * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        ((k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)) * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)) *
      (((k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)) * (k₁ + k₂ + k₃) ^ 2 *
          Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
        ((k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)) * (k₁ + k₂ - k₃) ^ 2 *
          Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        ((k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)) * (k₁ - k₂ + k₃) ^ 2 *
          Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        ((k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)) * (-k₁ + k₂ + k₃) ^ 2 *
          Real.cosh (-k₁ * x + k₂ * x + k₃ * x)) -
      (((k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)) * (k₁ + k₂ + k₃) *
          Real.sinh (k₁ * x + k₂ * x + k₃ * x) +
        ((k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)) * (k₁ + k₂ - k₃) *
          Real.sinh (k₁ * x + k₂ * x - k₃ * x) +
        ((k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)) * (k₁ - k₂ + k₃) *
          Real.sinh (k₁ * x - k₂ * x + k₃ * x) +
        ((k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)) * (-k₁ + k₂ + k₃) *
          Real.sinh (-k₁ * x + k₂ * x + k₃ * x)) ^ 2) /
      (((k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)) * Real.cosh (k₁ * x + k₂ * x + k₃ * x) +
        ((k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)) * Real.cosh (k₁ * x + k₂ * x - k₃ * x) +
        ((k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)) * Real.cosh (k₁ * x - k₂ * x + k₃ * x) +
        ((k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)) * Real.cosh (-k₁ * x + k₂ * x + k₃ * x)) ^ 2) := by
    rw [kdvThreeSolitonSmooth_def]; dsimp only; rw [hθ₁, hθ₂, hθ₃]; simp only [neg_mul]; rfl
  rw [hux_eq] at heq; linarith only [heq, hlt]

private lemma differentiable_kdvThreeSolitonSmooth_uncurry {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    Differentiable ℝ (Function.uncurry (kdvThreeSolitonSmooth α β A₁ A₂ A₃)) := by
  set k₁ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  set k₃ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  rcases threeSoliton_wavenumber_order hα hβ hA₁ hA₁₂ hA₂₃ with ⟨hk₁, hk₁₂, hk₂₃⟩
  set c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)
  set c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
  set c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)
  set c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
  rcases threeSoliton_coeff_pos hk₁ hk₁₂ hk₂₃ with ⟨hc₁, hc₂, hc₃, hc₄⟩
  have h1 := differentiable_solitonTheta_uncurry α β A₁
  have h2 := differentiable_solitonTheta_uncurry α β A₂
  have h3 := differentiable_solitonTheta_uncurry α β A₃
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦
    Function.uncurry (solitonTheta α β A₁) p + Function.uncurry (solitonTheta α β A₂) p +
      Function.uncurry (solitonTheta α β A₃) p
  let φ₂ : ℝ × ℝ → ℝ := fun p ↦
    Function.uncurry (solitonTheta α β A₁) p + Function.uncurry (solitonTheta α β A₂) p -
      Function.uncurry (solitonTheta α β A₃) p
  let φ₃ : ℝ × ℝ → ℝ := fun p ↦
    Function.uncurry (solitonTheta α β A₁) p - Function.uncurry (solitonTheta α β A₂) p +
      Function.uncurry (solitonTheta α β A₃) p
  let φ₄ : ℝ × ℝ → ℝ := fun p ↦
    -Function.uncurry (solitonTheta α β A₁) p + Function.uncurry (solitonTheta α β A₂) p +
      Function.uncurry (solitonTheta α β A₃) p
  have hφ₁ : Differentiable ℝ φ₁ := by dsimp only [φ₁]; fun_prop
  have hφ₂ : Differentiable ℝ φ₂ := by dsimp only [φ₂]; fun_prop
  have hφ₃ : Differentiable ℝ φ₃ := by dsimp only [φ₃]; fun_prop
  have hφ₄ : Differentiable ℝ φ₄ := by dsimp only [φ₄]; fun_prop
  set p₁ := k₁ + k₂ + k₃; set p₂ := k₁ + k₂ - k₃
  set p₃ := k₁ - k₂ + k₃; set p₄ := -k₁ + k₂ + k₃
  let τ : ℝ × ℝ → ℝ := fun p ↦
    c₁ * Real.cosh (φ₁ p) + c₂ * Real.cosh (φ₂ p) +
      c₃ * Real.cosh (φ₃ p) + c₄ * Real.cosh (φ₄ p)
  let τ₁ : ℝ × ℝ → ℝ := fun p ↦
    c₁ * p₁ * Real.sinh (φ₁ p) + c₂ * p₂ * Real.sinh (φ₂ p) +
      c₃ * p₃ * Real.sinh (φ₃ p) + c₄ * p₄ * Real.sinh (φ₄ p)
  let τ₂ : ℝ × ℝ → ℝ := fun p ↦
    c₁ * p₁ ^ 2 * Real.cosh (φ₁ p) + c₂ * p₂ ^ 2 * Real.cosh (φ₂ p) +
      c₃ * p₃ ^ 2 * Real.cosh (φ₃ p) + c₄ * p₄ ^ 2 * Real.cosh (φ₄ p)
  have hτ : Differentiable ℝ τ := by dsimp only [τ]; fun_prop
  have hτ₁ : Differentiable ℝ τ₁ := by dsimp only [τ₁]; fun_prop
  have hτ₂ : Differentiable ℝ τ₂ := by dsimp only [τ₂]; fun_prop
  have hnum : Differentiable ℝ (fun p : ℝ × ℝ ↦ τ p * τ₂ p - τ₁ p ^ 2) := by fun_prop
  have hden : Differentiable ℝ (fun p : ℝ × ℝ ↦ τ p ^ 2) := by fun_prop
  have hfn : Function.uncurry (kdvThreeSolitonSmooth α β A₁ A₂ A₃) = fun p : ℝ × ℝ ↦
      (4 * β / (3 * α)) * ((τ p * τ₂ p - τ₁ p ^ 2) * (τ p ^ 2)⁻¹) := by
    ext ⟨x, t⟩
    simp only [Function.uncurry, kdvThreeSolitonSmooth_def, τ, τ₁, τ₂, φ₁, φ₂, φ₃, φ₄,
      k₁, k₂, k₃, c₁, c₂, c₃, c₄, p₁, p₂, p₃, p₄, div_eq_mul_inv]
  rw [hfn]
  have hinv : Differentiable ℝ (fun p : ℝ × ℝ ↦ (τ p ^ 2)⁻¹) := by
    refine hden.inv fun p ↦ ?_
    have hτ_pos : 0 < τ p :=
      add_pos
        (add_pos (add_pos (mul_pos hc₁ (Real.cosh_pos _)) (mul_pos hc₂ (Real.cosh_pos _)))
          (mul_pos hc₃ (Real.cosh_pos _)))
        (mul_pos hc₄ (Real.cosh_pos _))
    exact pow_ne_zero 2 hτ_pos.ne'
  exact (hnum.mul hinv).const_mul (4 * β / (3 * α))

/-- Moving-frame KdV solution property (``) for
`toMovingFrame (kdvThreeSolitonSmooth ...)`. -/
theorem isKdVMovingSolution_kdvThreeSolitonSmooth {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVMovingSolution α β (toMovingFrame (kdvThreeSolitonSmooth α β A₁ A₂ A₃)) :=
  (isKdVMovingSolution_toMovingFrame_iff
    (differentiable_kdvThreeSolitonSmooth_uncurry hα hβ hA₁ hA₁₂ hA₂₃)).2
    (isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)

/-- Unconditional wave inversion symmetry (``, `main.tex:145`, correcting printed
$\alpha' = \alpha$): `-kdvThreeSolitonSmooth α β A₁ A₂ A₃` solves the fixed-frame KdV equation
with parameter $-\alpha$. -/
theorem isKdVSolution_invertWave_threeSolSmooth {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVSolution (-α) β (invertWave (kdvThreeSolitonSmooth α β A₁ A₂ A₃)) :=
  isKdVSolution_invertWave (isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)

/-- Moving-frame wave inversion symmetry (``, `main.tex:145, 147`):
`-toMovingFrame (kdvThreeSolitonSmooth α β A₁ A₂ A₃)` solves the moving-frame KdV equation
with parameter $-\alpha$. -/
theorem isKdVMovingSolution_invertWave_threeSolSmooth {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVMovingSolution (-α) β
      (invertWave (toMovingFrame (kdvThreeSolitonSmooth α β A₁ A₂ A₃))) :=
  isKdVMovingSolution_invertWave (isKdVMovingSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)

/-- Constant-velocity moving-frame KdV solution property (`main.tex:52, 90`) for
`toMovingFrameVel c (kdvThreeSolitonSmooth α β A₁ A₂ A₃)`. -/
theorem isKdVVelMovingSolution_kdvThreeSolitonSmooth {c α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c (kdvThreeSolitonSmooth α β A₁ A₂ A₃)) :=
  (isKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_kdvThreeSolitonSmooth_uncurry hα hβ hA₁ hA₁₂ hA₂₃)).2
    (isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)

/-- Constant-velocity moving-frame wave inversion symmetry (`main.tex:52, 90, 145, 147`):
`-toMovingFrameVel c (kdvThreeSolitonSmooth α β A₁ A₂ A₃)` solves the moving-frame KdV equation
with parameter $-\alpha$. -/
theorem isKdVVelMovingSolution_invertWave_threeSolSmooth {c α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVVelMovingSolution c (-α) β
      (invertWave (toMovingFrameVel c (kdvThreeSolitonSmooth α β A₁ A₂ A₃))) :=
  isKdVVelMovingSolution_invertWave
    (isKdVVelMovingSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)

/-- Constant-velocity moving-frame Hirota inversion symmetry (`main.tex:52, 147`): if a jointly
differentiable Hirota quotient satisfies the Hirota bilinear hypotheses, then in any frame moving
with constant velocity $c$, its $(-\alpha)$-inversion solves the moving-frame KdV equation with
parameter $-\alpha$. -/
theorem isKdVVelMovingSolution_hirota_tau_invertWave {c α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {τ τ₁ τ₂ τ₃ τ₄ τt τ₁t τ₂t : ℝ → ℝ → ℝ}
    (hτ_ne : ∀ x t, τ x t ≠ 0)
    (hτx : ∀ x t, HasDerivAt (fun y ↦ τ y t) (τ₁ x t) x)
    (hτ₁x : ∀ x t, HasDerivAt (fun y ↦ τ₁ y t) (τ₂ x t) x)
    (hτ₂x : ∀ x t, HasDerivAt (fun y ↦ τ₂ y t) (τ₃ x t) x)
    (hτ₃x : ∀ x t, HasDerivAt (fun y ↦ τ₃ y t) (τ₄ x t) x)
    (hτ_t : ∀ x t, HasDerivAt (fun s ↦ τ x s) (τt x t) t)
    (hτ₁_t : ∀ x t, HasDerivAt (fun s ↦ τ₁ x s) (τ₁t x t) t)
    (hτ₂_t : ∀ x t, HasDerivAt (fun s ↦ τ₂ x s) (τ₂t x t) t)
    (hτtx : ∀ x t, HasDerivAt (fun y ↦ τt y t) (τ₁t x t) x)
    (hτ₁tx : ∀ x t, HasDerivAt (fun y ↦ τ₁t y t) (τ₂t x t) x)
    (hτt_cont : ∀ t, Continuous (fun y ↦ τt y t))
    (hτ₁t_cont : ∀ t, Continuous (fun y ↦ τ₁t y t))
    (hτ₂t_cont : ∀ t, Continuous (fun y ↦ τ₂t y t))
    (hH : ∀ x t, τ x t * (τ₁t x t + τ₂ x t) - τ₁ x t * (τt x t + τ₁ x t) +
      (β / 6) * (τ x t * τ₄ x t - 4 * τ₁ x t * τ₃ x t + 3 * τ₂ x t ^ 2) = 0)
    (hdiff : Differentiable ℝ (Function.uncurry
      (fun x t ↦ (4 * β / (3 * α)) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2)))) :
    IsKdVVelMovingSolution c (-α) β (toMovingFrameVel c
      (fun x t ↦ (4 * β / (3 * (-α))) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2))) := by
  rw [← hirota_tau_invertWave, toMovingFrameVel_invertWave]
  exact isKdVVelMovingSolution_invertWave
    ((isKdVVelMovingSolution_toMovingFrameVel_iff hdiff).2
      (isKdVSolution_hirota_tau hα hβ hτ_ne hτx hτ₁x hτ₂x hτ₃x hτ_t hτ₁_t hτ₂_t
        hτtx hτ₁tx hτt_cont hτ₁t_cont hτ₂t_cont hH))

/-- Source-note counterexample for `main.tex:145` on the three-soliton solution itself: for any
$0 < \alpha$, $0 < \beta$, $0 < A_1 < A_2 < A_3$, the inverted three-soliton wave
`-kdvThreeSolitonSmooth α β A₁ A₂ A₃` does NOT solve the fixed-frame KdV equation with the
un-negated parameter $\alpha' = \alpha$. -/
theorem not_isKdVSolution_invertWave_threeSolSmooth_same_alpha {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    ¬ IsKdVSolution α β (invertWave (kdvThreeSolitonSmooth α β A₁ A₂ A₃)) := by
  intro hsame
  have hsol := isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃
  rcases kdvThreeSolitonSmooth_nonconstant hα hβ hA₁ hA₁₂ hA₂₃ with ⟨x₀, hne⟩
  have hu0_pos : 0 < kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 :=
    kdvThreeSolitonSmooth_pos hα hβ hA₁ hA₁₂ hA₂₃
  have hux_pos : 0 < kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₀ 0 :=
    kdvThreeSolitonSmooth_pos hα hβ hA₁ hA₁₂ hA₂₃
  have hc3 : ContDiff ℝ 3 (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) :=
    (isKdVSolution_iff.1 hsol).2.1 0
  have hdiff : Differentiable ℝ (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) :=
    hc3.differentiable (by decide)
  have hderiv_sq : ∀ y : ℝ, deriv (fun z ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ z 0 ^ 2) y = 0 := by
    intro y
    have hd : HasDerivAt (fun z ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ z 0 ^ 2)
        (2 * kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0 *
          spaceDeriv (kdvThreeSolitonSmooth α β A₁ A₂ A₃) y 0) y := by
      rw [spaceDeriv_def]
      exact ((hdiff y).hasDerivAt.pow 2).congr_deriv (by ring)
    rw [hd.deriv]
    have hres := (isKdVSolution_iff.1 hsame).2.2 y 0
    rw [kdvResidual_invertWave_same_alpha hsol y 0] at hres
    have hprod : kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0 *
        spaceDeriv (kdvThreeSolitonSmooth α β A₁ A₂ A₃) y 0 = 0 := by
      have h3α : 3 * α ≠ 0 := by positivity
      apply mul_left_cancel₀ h3α
      linarith
    linarith
  have hsq_eq : kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₀ 0 ^ 2 =
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 ^ 2 :=
    is_const_of_deriv_eq_zero (differentiable_id.fun_pow 2 |>.comp hdiff) hderiv_sq x₀ 0
  have heq : kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₀ 0 =
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 := by
    nlinarith
  exact hne heq.symm

/-! #### Unified complex three-soliton inversion
(``--``, `main.tex:125-145`) -/

/-- Complexified $X_1$ using principal square roots $(2A_i)^{1/2}$. -/
noncomputable def kdvThreeSolitonComplexX1 (α β A₁ A₂ x t : ℝ) : ℂ :=
  -(2 * ((A₁ - A₂ : ℝ) : ℂ) * ((A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 +
      (A₂ : ℂ) * Complex.csch (solitonTheta α β A₂ x t : ℂ) ^ 2)) /
    (((2 * A₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) -
      ((2 * A₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.coth (solitonTheta α β A₂ x t : ℂ)) ^ 2

/-- Complexified $X_2$ using principal square roots $(2A_i)^{1/2}$. -/
noncomputable def kdvThreeSolitonComplexX2 (α β A₁ A₃ x t : ℝ) : ℂ :=
  (2 * ((-A₁ + A₃ : ℝ) : ℂ) * (-(A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 +
      (A₃ : ℂ) * Complex.sech (solitonTheta α β A₃ x t : ℂ) ^ 2)) /
    (-((2 * A₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) +
      ((2 * A₃ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₃ x t : ℂ)) ^ 2

/-- Complexified $X_3$ using principal square roots $(2A_i)^{1/2}$. -/
noncomputable def kdvThreeSolitonComplexX3 (α β A₁ A₂ x t : ℝ) : ℂ :=
  (2 * ((A₁ - A₂ : ℝ) : ℂ)) /
    (((2 * A₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) -
      ((2 * A₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.coth (solitonTheta α β A₂ x t : ℂ))

/-- Complexified $X_4$ using principal square roots $(2A_i)^{1/2}$. -/
noncomputable def kdvThreeSolitonComplexX4 (α β A₁ A₃ x t : ℝ) : ℂ :=
  (2 * ((-A₁ + A₃ : ℝ) : ℂ)) /
    (-((2 * A₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) +
      ((2 * A₃ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₃ x t : ℂ))

/-- Unified complex three-soliton formula (``--``, `main.tex:125-145`). -/
noncomputable def kdvThreeSolitonComplex (α β A₁ A₂ A₃ x t : ℝ) : ℂ :=
  (A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 -
    2 * ((A₂ - A₃ : ℝ) : ℂ) *
      ((kdvThreeSolitonComplexX1 α β A₁ A₂ x t + kdvThreeSolitonComplexX2 α β A₁ A₃ x t) /
        (kdvThreeSolitonComplexX3 α β A₁ A₂ x t - kdvThreeSolitonComplexX4 α β A₁ A₃ x t) ^ 2)

theorem kdvThreeSolitonComplex_def (α β A₁ A₂ A₃ x t : ℝ) :
    kdvThreeSolitonComplex α β A₁ A₂ A₃ x t =
      (A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 -
        2 * ((A₂ - A₃ : ℝ) : ℂ) *
          ((kdvThreeSolitonComplexX1 α β A₁ A₂ x t + kdvThreeSolitonComplexX2 α β A₁ A₃ x t) /
            (kdvThreeSolitonComplexX3 α β A₁ A₂ x t -
              kdvThreeSolitonComplexX4 α β A₁ A₃ x t) ^ 2) := by rfl

/-- For $A_1, A_2, A_3 \ge 0$, `kdvThreeSolitonComplex` coincides with `kdvThreeSoliton`. -/
theorem kdvThreeSolitonComplex_of_nonneg {A₁ A₂ A₃ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (α β x t : ℝ) :
    kdvThreeSolitonComplex α β A₁ A₂ A₃ x t = (kdvThreeSoliton α β A₁ A₂ A₃ x t : ℂ) := by
  rw [kdvThreeSolitonComplex_def, kdvThreeSoliton_def, kdvThreeSolitonX1_def,
    kdvThreeSolitonX2_def, kdvThreeSolitonX3_def, kdvThreeSolitonX4_def]
  unfold kdvThreeSolitonComplexX1 kdvThreeSolitonComplexX2 kdvThreeSolitonComplexX3
    kdvThreeSolitonComplexX4
  rw [cpow_ofReal_half (by linarith), cpow_ofReal_half (by linarith),
    cpow_ofReal_half (by linarith), ← Complex.ofReal_sech, ← Complex.ofReal_sech,
    ← Complex.ofReal_csch, complex_tanh_ofReal, complex_tanh_ofReal, Complex.coth_ofReal]
  push_cast; rfl

/-- Under $(A_1, A_2, A_3, \alpha) \mapsto (-A_1, -A_2, -A_3, -\alpha)$, `kdvThreeSolitonComplex`
negates (`main.tex:145`). -/
theorem kdvThreeSolitonComplex_neg {A₁ A₂ A₃ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (α β x t : ℝ) :
    kdvThreeSolitonComplex (-α) β (-A₁) (-A₂) (-A₃) x t =
      -(kdvThreeSoliton α β A₁ A₂ A₃ x t : ℂ) := by
  have hs : ∀ {A : ℝ}, 0 < A →
      ((2 * (-A) : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (2 * A) : ℂ) := fun {A} h ↦ by
    simpa [mul_neg] using cpow_neg_ofReal_half (by linarith : 0 < 2 * A)
  have hX1 : kdvThreeSolitonComplexX1 (-α) β (-A₁) (-A₂) x t =
      -(kdvThreeSolitonX1 α β A₁ A₂ x t : ℂ) := by
    unfold kdvThreeSolitonComplexX1
    rw [kdvThreeSolitonX1_def, solitonTheta_neg, solitonTheta_neg, hs hA₁, hs hA₂,
      ← Complex.ofReal_sech, ← Complex.ofReal_csch, complex_tanh_ofReal, Complex.coth_ofReal,
      mul_assoc Complex.I, mul_assoc Complex.I, sq_I_mul_sub, div_neg]
    push_cast; congr 2; ring
  have hX2 : kdvThreeSolitonComplexX2 (-α) β (-A₁) (-A₃) x t =
      -(kdvThreeSolitonX2 α β A₁ A₃ x t : ℂ) := by
    unfold kdvThreeSolitonComplexX2
    rw [kdvThreeSolitonX2_def, solitonTheta_neg, solitonTheta_neg, hs hA₁, hs hA₃,
      ← Complex.ofReal_sech, ← Complex.ofReal_sech, complex_tanh_ofReal, complex_tanh_ofReal,
      sq_neg_I_mul_add, div_neg]
    push_cast; congr 2; ring
  have hX3 : kdvThreeSolitonComplexX3 (-α) β (-A₁) (-A₂) x t =
      Complex.I * (kdvThreeSolitonX3 α β A₁ A₂ x t : ℂ) := by
    unfold kdvThreeSolitonComplexX3
    rw [kdvThreeSolitonX3_def, solitonTheta_neg, solitonTheta_neg, hs hA₁, hs hA₂,
      complex_tanh_ofReal, Complex.coth_ofReal,
      show 2 * ((-A₁ - -A₂ : ℝ) : ℂ) = -(2 * ((A₁ - A₂ : ℝ) : ℂ)) by push_cast; ring,
      mul_assoc Complex.I, mul_assoc Complex.I, ← mul_sub, div_I_mul]
    push_cast; rfl
  have hX4 : kdvThreeSolitonComplexX4 (-α) β (-A₁) (-A₃) x t =
      Complex.I * (kdvThreeSolitonX4 α β A₁ A₃ x t : ℂ) := by
    unfold kdvThreeSolitonComplexX4
    rw [kdvThreeSolitonX4_def, solitonTheta_neg, solitonTheta_neg, hs hA₁, hs hA₃,
      complex_tanh_ofReal, complex_tanh_ofReal,
      show 2 * ((- -A₁ + -A₃ : ℝ) : ℂ) = -(2 * ((-A₁ + A₃ : ℝ) : ℂ)) by push_cast; ring,
      show -(Complex.I * (Real.sqrt (2 * A₁) : ℂ)) * (Real.tanh (solitonTheta α β A₁ x t) : ℂ) +
        Complex.I * (Real.sqrt (2 * A₃) : ℂ) * (Real.tanh (solitonTheta α β A₃ x t) : ℂ) =
        Complex.I * (-(Real.sqrt (2 * A₁) : ℂ) * (Real.tanh (solitonTheta α β A₁ x t) : ℂ) +
          (Real.sqrt (2 * A₃) : ℂ) * (Real.tanh (solitonTheta α β A₃ x t) : ℂ)) by ring,
      div_I_mul]
    push_cast; rfl
  rw [kdvThreeSolitonComplex_def, kdvThreeSoliton_def, solitonTheta_neg, ← Complex.ofReal_sech,
    hX1, hX2, hX3, hX4, sq_I_mul_sub, div_neg]
  push_cast; ring

private lemma kdvMovingResidual_eq_of_eqOn_nhds (α β : ℝ) {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hxt : (x, t) ∈ U)
    (hEq : ∀ p ∈ U, u p.1 p.2 = v p.1 p.2) :
    kdvMovingResidual α β u x t = kdvMovingResidual α β v x t := by
  have hval : u x t = v x t := hEq (x, t) hxt
  have hU_t : {s : ℝ | (x, s) ∈ U} ∈ nhds t :=
    (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxt
  have hU_x : {y : ℝ | (y, t) ∈ U} ∈ nhds x :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
  have hev_t : (fun s ↦ u x s) =ᶠ[nhds t] (fun s ↦ v x s) :=
    Filter.eventually_of_mem hU_t fun s hs ↦ hEq (x, s) hs
  have hev_x : (fun y ↦ u y t) =ᶠ[nhds x] (fun y ↦ v y t) :=
    Filter.eventually_of_mem hU_x fun y hy ↦ hEq (y, t) hy
  rw [kdvMovingResidual_def, kdvMovingResidual_def, hval, timeDeriv_def, timeDeriv_def,
    hev_t.deriv_eq, spaceDeriv_def, spaceDeriv_def, hev_x.deriv_eq,
    spaceIteratedDeriv_def, spaceIteratedDeriv_def, hev_x.iteratedDeriv_eq 3]

/-- Non-emptiness of the three-soliton regular locus: for $\alpha > 0$, $\beta > 0$,
$0 < A_1 < A_2 < A_3$, and $x > 0$, both $\Theta_2(x, 0) \neq 0$ and
$-\sqrt{2A_1}\tanh\Theta_1(x, 0) + \sqrt{2A_3}\tanh\Theta_3(x, 0) \neq 0$. -/
theorem kdvThreeSoliton_regular_of_pos {α β A₁ A₂ A₃ x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) (hx : 0 < x) :
    solitonTheta α β A₂ x 0 ≠ 0 ∧
      -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x 0) +
        Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x 0) ≠ 0 := by
  rcases threeSoliton_wavenumber_order hα hβ hA₁ hA₁₂ hA₂₃ with ⟨hk₁, hk₁₂, hk₂₃⟩
  have hk₂ : 0 < Real.sqrt ((3 * α / (4 * β)) * A₂) := hk₁.trans hk₁₂
  have hθ₁_eq : solitonTheta α β A₁ x 0 = Real.sqrt ((3 * α / (4 * β)) * A₁) * x := by
    simp [solitonTheta_def]
  have hθ₂_eq : solitonTheta α β A₂ x 0 = Real.sqrt ((3 * α / (4 * β)) * A₂) * x := by
    simp [solitonTheta_def]
  have hθ₃_eq : solitonTheta α β A₃ x 0 = Real.sqrt ((3 * α / (4 * β)) * A₃) * x := by
    simp [solitonTheta_def]
  refine ⟨by rw [hθ₂_eq]; exact mul_ne_zero hk₂.ne' hx.ne', ?_⟩
  set θ₁ := solitonTheta α β A₁ x 0
  set θ₃ := solitonTheta α β A₃ x 0
  have hθ₁_pos : 0 < θ₁ := by rw [hθ₁_eq]; exact mul_pos hk₁ hx
  have hθ₁₃ : θ₁ < θ₃ := by
    rw [hθ₁_eq, hθ₃_eq]
    exact mul_lt_mul_of_pos_right (hk₁₂.trans hk₂₃) hx
  have htanh₁_pos : 0 < Real.tanh θ₁ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hθ₁_pos) (Real.cosh_pos θ₁)
  have htanh_lt : Real.tanh θ₁ < Real.tanh θ₃ := by
    rw [← sub_pos, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have hch₁ : 0 < Real.cosh θ₁ := Real.cosh_pos θ₁
    have hch₃ : 0 < Real.cosh θ₃ := Real.cosh_pos θ₃
    have hnum : Real.sinh θ₃ * Real.cosh θ₁ - Real.cosh θ₃ * Real.sinh θ₁ =
        Real.sinh (θ₃ - θ₁) := by
      rw [Real.sinh_sub]
    rw [div_sub_div _ _ hch₃.ne' hch₁.ne', hnum]
    exact div_pos (Real.sinh_pos_iff.2 (sub_pos.2 hθ₁₃)) (mul_pos hch₃ hch₁)
  have hsqrt_lt : Real.sqrt (2 * A₁) < Real.sqrt (2 * A₃) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hprod_lt : Real.sqrt (2 * A₁) * Real.tanh θ₁ < Real.sqrt (2 * A₃) * Real.tanh θ₃ :=
    mul_lt_mul hsqrt_lt htanh_lt.le htanh₁_pos (Real.sqrt_nonneg _)
  linarith

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2 < A_3$, at every regular point
$(x, t)$ where $\Theta_2(x, t) \neq 0$ and
$-\sqrt{2A_1}\tanh\Theta_1(x, t) + \sqrt{2A_3}\tanh\Theta_3(x, t) \neq 0$, `kdvThreeSoliton`
agrees with `kdvThreeSolitonSmooth` on an open neighborhood and satisfies the fixed-frame KdV
equation (``, ``, `main.tex:142-143`). -/
theorem kdvResidual_kdvThreeSoliton_eq_zero {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t) ≠ 0) :
    kdvResidual α β (kdvThreeSoliton α β A₁ A₂ A₃) x t = 0 := by
  rcases kdvThreeSoliton_eq_smooth_on_nhds hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂ with ⟨U, hU, hxt, hEq⟩
  rw [kdvResidual_eq_of_eqOn_nhds α β hU hxt hEq]
  exact (isKdVSolution_iff.1
    (isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)).2.2 x t

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2 < A_3$, at every regular point
$(x, t)$, the inverted three-soliton wave `-kdvThreeSoliton α β A₁ A₂ A₃` satisfies the
fixed-frame KdV equation with parameter $-\alpha$ (``, `main.tex:145`). -/
theorem kdvResidual_invertWave_kdvThreeSoliton_eq_zero {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t) ≠ 0) :
    kdvResidual (-α) β (invertWave (kdvThreeSoliton α β A₁ A₂ A₃)) x t = 0 := by
  rw [kdvResidual_invertWave,
    kdvResidual_kdvThreeSoliton_eq_zero hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂, neg_zero]

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2 < A_3$, at every moving-frame
regular point $(\hat{x}, \hat{t})$, `toMovingFrame (kdvThreeSoliton α β A₁ A₂ A₃)` satisfies
the moving-frame KdV equation (``, `main.tex:90, 142-143`). -/
theorem kdvMovingResidual_toMovingFrame_kdvThreeSoliton_eq_zero
    {α β A₁ A₂ A₃ xHat tHat : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ (xHat + tHat) tHat ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ (xHat + tHat) tHat) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ (xHat + tHat) tHat) ≠ 0) :
    kdvMovingResidual α β (toMovingFrame (kdvThreeSoliton α β A₁ A₂ A₃)) xHat tHat = 0 := by
  rcases kdvThreeSoliton_eq_smooth_on_nhds hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂ with ⟨U, hU, hxt, hEq⟩
  let V : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) ⁻¹' U
  have hV : IsOpen V := hU.preimage ((continuous_fst.add continuous_snd).prodMk continuous_snd)
  have hVxt : (xHat, tHat) ∈ V := hxt
  have hVEq : ∀ p ∈ V, toMovingFrame (kdvThreeSoliton α β A₁ A₂ A₃) p.1 p.2 =
      toMovingFrame (kdvThreeSolitonSmooth α β A₁ A₂ A₃) p.1 p.2 := fun p hp ↦ by
    simpa only [toMovingFrame_apply] using hEq (p.1 + p.2, p.2) hp
  rw [kdvMovingResidual_eq_of_eqOn_nhds α β hV hVxt hVEq]
  exact (isKdVMovingSolution_iff.1
    (isKdVMovingSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃)).2.2 xHat tHat

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2 < A_3$, at every moving-frame
regular point $(\hat{x}, \hat{t})$, `-toMovingFrame (kdvThreeSoliton α β A₁ A₂ A₃)` satisfies
the moving-frame KdV equation with parameter $-\alpha$ (``, `main.tex:90, 145, 147`).
-/
theorem kdvMovingResidual_invertWave_toMovingFrame_kdvThreeSoliton_eq_zero
    {α β A₁ A₂ A₃ xHat tHat : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ (xHat + tHat) tHat ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ (xHat + tHat) tHat) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ (xHat + tHat) tHat) ≠ 0) :
    kdvMovingResidual (-α) β
      (invertWave (toMovingFrame (kdvThreeSoliton α β A₁ A₂ A₃))) xHat tHat = 0 := by
  rw [kdvMovingResidual_invertWave,
    kdvMovingResidual_toMovingFrame_kdvThreeSoliton_eq_zero hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂,
    neg_zero]

private lemma kdvThreeSolitonSmooth_even_zero (α β A₁ A₂ A₃ x : ℝ) :
    kdvThreeSolitonSmooth α β A₁ A₂ A₃ (-x) 0 =
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ x 0 := by
  rw [kdvThreeSolitonSmooth_def, kdvThreeSolitonSmooth_def]
  dsimp only
  have hθ : ∀ A : ℝ, solitonTheta α β A (-x) 0 = -solitonTheta α β A x 0 := fun A ↦ by
    simp [solitonTheta_def]
  simp only [hθ]
  rw [show -solitonTheta α β A₁ x 0 + -solitonTheta α β A₂ x 0 + -solitonTheta α β A₃ x 0 =
      -(solitonTheta α β A₁ x 0 + solitonTheta α β A₂ x 0 + solitonTheta α β A₃ x 0) by ring,
    show -solitonTheta α β A₁ x 0 + -solitonTheta α β A₂ x 0 - -solitonTheta α β A₃ x 0 =
      -(solitonTheta α β A₁ x 0 + solitonTheta α β A₂ x 0 - solitonTheta α β A₃ x 0) by ring,
    show -solitonTheta α β A₁ x 0 - -solitonTheta α β A₂ x 0 + -solitonTheta α β A₃ x 0 =
      -(solitonTheta α β A₁ x 0 - solitonTheta α β A₂ x 0 + solitonTheta α β A₃ x 0) by ring,
    show - -solitonTheta α β A₁ x 0 + -solitonTheta α β A₂ x 0 + -solitonTheta α β A₃ x 0 =
      -(-solitonTheta α β A₁ x 0 + solitonTheta α β A₂ x 0 + solitonTheta α β A₃ x 0) by ring,
    Real.cosh_neg, Real.cosh_neg, Real.cosh_neg, Real.cosh_neg,
    Real.sinh_neg, Real.sinh_neg, Real.sinh_neg, Real.sinh_neg]
  congr 2; ring

/-- Source note (`main.tex:145`): on `kdvThreeSoliton` itself, there exists a positive regular
point $x > 0$ at $t = 0$ where the inverted three-soliton wave `-kdvThreeSoliton α β A₁ A₂ A₃`
has nonzero fixed-frame KdV residual with the un-negated parameter $\alpha' = \alpha$. -/
theorem exists_kdvResidual_invertWave_threeSol_same_alpha_ne_zero {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    ∃ x : ℝ, 0 < x ∧ kdvResidual α β (invertWave (kdvThreeSoliton α β A₁ A₂ A₃)) x 0 ≠ 0 := by
  have hsol := isKdVSolution_kdvThreeSolitonSmooth hα hβ hA₁ hA₁₂ hA₂₃
  rcases kdvThreeSolitonSmooth_nonconstant hα hβ hA₁ hA₁₂ hA₂₃ with ⟨x₀, hne⟩
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; exact hne rfl
  have habs_pos : 0 < |x₀| := abs_pos.2 hx₀_ne
  have hval_abs : kdvThreeSolitonSmooth α β A₁ A₂ A₃ |x₀| 0 =
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₀ 0 := by
    rcases le_total 0 x₀ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, kdvThreeSolitonSmooth_even_zero]
  have hne_abs : kdvThreeSolitonSmooth α β A₁ A₂ A₃ 0 0 ≠
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ |x₀| 0 := by
    rw [hval_abs]; exact hne
  have hc3 : ContDiff ℝ 3 (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) :=
    (isKdVSolution_iff.1 hsol).2.1 0
  have hcont : Continuous (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) := hc3.continuous
  have hdiff : Differentiable ℝ (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) :=
    hc3.differentiable (by decide)
  have hU_nhds : {y : ℝ | kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0 ≠
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ |x₀| 0} ∈ nhds (0 : ℝ) :=
    (isOpen_compl_singleton.preimage hcont).mem_nhds hne_abs
  rcases Metric.mem_nhds_iff.1 hU_nhds with ⟨δ, hδ_pos, hδ_sub⟩
  let x₁ : ℝ := min (|x₀| / 2) (δ / 2)
  have hx₁_pos : 0 < x₁ := lt_min (by positivity) (by positivity)
  have hx₁_lt : x₁ < |x₀| := lt_of_le_of_lt (min_le_left _ _) (half_lt_self habs_pos)
  have hx₁_ne : kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₁ 0 ≠
      kdvThreeSolitonSmooth α β A₁ A₂ A₃ |x₀| 0 := by
    apply hδ_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx₁_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  obtain ⟨x₂, hx₂_mem, hderiv_eq⟩ := exists_deriv_eq_slope
    (fun y ↦ kdvThreeSolitonSmooth α β A₁ A₂ A₃ y 0) hx₁_lt hcont.continuousOn
    hdiff.differentiableOn
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx₂_mem.1
  have hderiv_ne : spaceDeriv (kdvThreeSolitonSmooth α β A₁ A₂ A₃) x₂ 0 ≠ 0 := by
    rw [spaceDeriv_def, hderiv_eq]
    exact div_ne_zero (sub_ne_zero.2 hx₁_ne.symm) (sub_ne_zero.2 hx₁_lt.ne')
  rcases kdvThreeSoliton_regular_of_pos hα hβ hA₁ hA₁₂ hA₂₃ hx₂_pos with ⟨hθ₂, hden₂⟩
  rcases kdvThreeSoliton_eq_smooth_on_nhds hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂ with
    ⟨U, hU, hx₂U, hEq⟩
  have hEq_inv : ∀ p ∈ U, invertWave (kdvThreeSoliton α β A₁ A₂ A₃) p.1 p.2 =
      invertWave (kdvThreeSolitonSmooth α β A₁ A₂ A₃) p.1 p.2 := fun p hp ↦ by
    simp only [invertWave_apply, hEq p hp]
  refine ⟨x₂, hx₂_pos, ?_⟩
  rw [kdvResidual_eq_of_eqOn_nhds α β hU hx₂U hEq_inv, kdvResidual_invertWave_same_alpha hsol x₂ 0]
  have hu_pos : 0 < kdvThreeSolitonSmooth α β A₁ A₂ A₃ x₂ 0 :=
    kdvThreeSolitonSmooth_pos hα hβ hA₁ hA₁₂ hA₂₃
  exact mul_ne_zero (mul_ne_zero (by positivity) hu_pos.ne') hderiv_ne

end Papers.arxiv_2107_14237
