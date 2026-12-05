module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xenia Fisenko, Sotiris Konstantinou-Rizos,
   Pavlos Xenitidis, "A discrete Darboux-Lax scheme for integrable difference equations",
   arXiv:2109.10372 (v1), https://arxiv.org/abs/2109.10372, DOI:
   https://doi.org/10.1016/j.chaos.2022.112059. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10372.AdlerYamilovBacklund
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One- and Two-Soliton Solutions of the Adler-Yamilov System

Formalization of Subsection 4.2 (``, equations `\eqref{eq:sol-0}` through
`\eqref{eq:sol-6}`) of Fisenko, Konstantinou-Rizos, and Xenitidis (`arXiv:2109.10372v1`).

## Main declarations

- `Papers.arxiv_2109_10372.aySeedP`, `Papers.arxiv_2109_10372.aySeedQ`: seed solution
  `p_{00} = 0, q_{00} = α⁻ⁿ β⁻ᵐ` (`\eqref{eq:sol-0}`).
- `Papers.arxiv_2109_10372.aySeed_from_zero_backlund2`,
  `Papers.arxiv_2109_10372.aySeed_isSolution`: derivation of `\eqref{eq:sol-0}` from `(0, 0)`
  via the second Darboux/Bäcklund transformation at `ε = 0` and verification that it solves
  `\eqref{Adler-Yamilov}`.
- `Papers.arxiv_2109_10372.ayRiccatiLinearSystem`,
  `Papers.arxiv_2109_10372.ayRiccatiPotential`: Riccati linearization `\eqref{eq:sol-1}` and
  potential `g_{00}` (`\eqref{eq:sol-2}`).
- `Papers.arxiv_2109_10372.ayOneSolitonP`, `Papers.arxiv_2109_10372.ayOneSolitonQ`,
  `Papers.arxiv_2109_10372.ayOneSoliton_isBacklund1`,
  `Papers.arxiv_2109_10372.ayOneSoliton_isSolution`: two-parameter one-soliton family
  `\eqref{eq:sol-3}` (`\eqref{eq:sol-3a}`, `\eqref{eq:sol-3b}`).
- `Papers.arxiv_2109_10372.ayTwoSolitonP`, `Papers.arxiv_2109_10372.ayTwoSolitonQ`,
  `Papers.arxiv_2109_10372.ayTwoSoliton_from_bianchi`,
  `Papers.arxiv_2109_10372.ayTwoSoliton_isBacklund1_right`,
  `Papers.arxiv_2109_10372.ayTwoSoliton_isBacklund1_left`,
  `Papers.arxiv_2109_10372.ayTwoSoliton_isSolution`: four-parameter two-soliton family
  `\eqref{eq:sol-5}`–`\eqref{eq:sol-6}` via Bianchi superposition `\eqref{BT-1-Bianchi}`.
- `Papers.arxiv_2109_10372.ayOneSoliton_fig1_isSolution`,
  `Papers.arxiv_2109_10372.ayTwoSoliton_fig2_isSolution`: non-singular real realizations for
  Figure `\ref{fig:kink}` (`(8, 4, 1, -2)`) and Figure `\ref{fig:2sol}` (`(8, 4, 1, -2, 3, 8)`).

## Source correspondence

- `FKX_2021.tex` (`arXiv:2109.10372v1`), Subsection 4.2
  (``): equations `\eqref{eq:sol-0}`, `\eqref{eq:sol-1}`, `\eqref{eq:sol-2}`,
  `\eqref{eq:sol-3}` (`\eqref{eq:sol-3a}`, `\eqref{eq:sol-3b}`), `\eqref{eq:sol-5}`,
  `\eqref{eq:sol-6}` (`\eqref{eq:sol-6a}`, `\eqref{eq:sol-6b}`), and Figures `\ref{fig:kink}` and
  `\ref{fig:2sol}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_10372

section SeedAndRiccati

variable {𝕜 : Type*} [Field 𝕜]

/-- First component `p_{00} = 0` of the seed solution `\eqref{eq:sol-0}` (Subsection 4.2,
line 441). -/
def aySeedP (_x : ℤ × ℤ) : 𝕜 :=
  0

/-- Second component `q_{00} = α⁻ⁿ β⁻ᵐ` of the seed solution `\eqref{eq:sol-0}` (Subsection 4.2,
line 441). -/
def aySeedQ (α β : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  α ^ (-x.1) * β ^ (-x.2)

/-- Footnote 2 (Subsection 4.2, line 439): starting from the trivial zero solution `(0, 0)` and
applying the second Darboux/Bäcklund transformation (`IsAYBacklund1Inv` with `(p, q)` and
`(p̃, q̃)` interchanged) at `ε = 0` with initial values `p̃(0, 0) = 0` and `q̃(0, 0) = 1` yields
`p̃(n, m) = 0` and `q̃(n, m) = α⁻ⁿ β⁻ᵐ`. -/
theorem aySeed_from_zero_backlund2 (α β : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1Inv α β 0 ptilde qtilde (fun _ ↦ 0) (fun _ ↦ 0))
    (hq0 : qtilde (0, 0) = 1) :
    (∀ n m : ℤ, ptilde (n, m) = aySeedP (n, m)) ∧
    (∀ n m : ℤ, qtilde (n, m) = aySeedQ α β (n, m)) := by
  rcases hBT with ⟨_, hIn, hIm⟩
  have hp : ∀ n m : ℤ, ptilde (n, m) = 0 := by
    intro n m
    have h := (hIn n m).2
    simpa [sub_zero, zero_mul] using h
  have hqn_step : ∀ n m : ℤ, qtilde (n + 1, m) = α⁻¹ * qtilde (n, m) := by
    intro n m
    have h := (hIn n m).1
    simp only [sub_zero, zero_mul] at h
    rw [h, div_eq_inv_mul]
  have hqm_step : ∀ n m : ℤ, qtilde (n, m + 1) = β⁻¹ * qtilde (n, m) := by
    intro n m
    have h := (hIm n m).1
    simp only [sub_zero, zero_mul] at h
    rw [h, div_eq_inv_mul]
  have hqn : ∀ n m : ℤ, qtilde (n, m) = α ^ (-n) * qtilde (0, m) := by
    intro n m
    induction n using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [hqn_step, ih, neg_add, zpow_add₀ hα, zpow_neg_one]
      ring
    | pred a ih =>
      have ha : (-(a : ℤ)) = (-(a : ℤ) - 1) + 1 := by ring
      have hs := hqn_step (-(a : ℤ) - 1) m
      rw [← ha] at hs
      have hinv : α * qtilde (-(a : ℤ), m) = qtilde (-(a : ℤ) - 1, m) := by
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
      rw [← hinv, ih]
      have hexp : (-(-(a : ℤ) - 1)) = (1 : ℤ) + (-(-(a : ℤ))) := by ring
      have hpow : α * α ^ (-(-(a : ℤ))) = α ^ (-(-(a : ℤ) - 1)) := by
        rw [hexp, zpow_add₀ hα, zpow_one]
      rw [← mul_assoc, hpow]
  have hqm : ∀ m : ℤ, qtilde (0, m) = β ^ (-m) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [hq0]
    | succ a ih =>
      rw [hqm_step, ih, neg_add, zpow_add₀ hβ, zpow_neg_one]
      ring
    | pred a ih =>
      have ha : (-(a : ℤ)) = (-(a : ℤ) - 1) + 1 := by ring
      have hs := hqm_step 0 (-(a : ℤ) - 1)
      rw [← ha] at hs
      have hinv : β * qtilde (0, -(a : ℤ)) = qtilde (0, -(a : ℤ) - 1) := by
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
      rw [← hinv, ih]
      have hexp : (-(-(a : ℤ) - 1)) = (1 : ℤ) + (-(-(a : ℤ))) := by ring
      have hpow : β * β ^ (-(-(a : ℤ))) = β ^ (-(-(a : ℤ) - 1)) := by
        rw [hexp, zpow_add₀ hβ, zpow_one]
      exact hpow
  exact ⟨fun n m ↦ hp n m, fun n m ↦ by rw [hqn n m, hqm m]; rfl⟩

/-- The seed pair `(p_{00}, q_{00}) = (0, α⁻ⁿ β⁻ᵐ)` solves the Adler-Yamilov system
`\eqref{Adler-Yamilov}` for any nonzero parameters `α, β ≠ 0` (Subsection 4.2, line 439). -/
theorem aySeed_isSolution (α β : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsAdlerYamilovSolution α β aySeedP (aySeedQ α β) := by
  refine ⟨fun n m ↦ by simp [aySeedP], fun n m ↦ by simp [aySeedP], fun n m ↦ ?_⟩
  simp only [aySeedP, aySeedQ, zero_mul, add_zero, div_one]
  have h1 : α ^ (-(n + 1)) = α⁻¹ * α ^ (-n) := by
    rw [neg_add, zpow_add₀ hα, zpow_neg_one, mul_comm]
  have h2 : β ^ (-(m + 1)) = β⁻¹ * β ^ (-m) := by
    rw [neg_add, zpow_add₀ hβ, zpow_neg_one, mul_comm]
  rw [h1, h2]
  field_simp [hα, hβ]
  ring

/-- Linearized system `(α - ε) g_{10} = α g_{00} + 1` and `(β - ε) g_{01} = β g_{00} + 1`
obtained via `p̃_{00} = αⁿ βᵐ / g_{00}` (Subsection 4.2, line 449). -/
def ayRiccatiLinearSystem (α β ε : 𝕜) (g : ℤ × ℤ → 𝕜) : Prop :=
  (∀ n m : ℤ, (α - ε) * g (n + 1, m) = α * g (n, m) + 1) ∧
  (∀ n m : ℤ, (β - ε) * g (n, m + 1) = β * g (n, m) + 1)

/-- Linearization of the Riccati equations `\eqref{eq:sol-1}` via `p̃_{00} = αⁿ βᵐ / g_{00}`
(Subsection 4.2, lines 444-450). -/
theorem ayRiccati_linearize_iff (α β ε : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (g : ℤ × ℤ → 𝕜) (hg : ∀ n m : ℤ, g (n, m) ≠ 0)
    (hnd : ∀ n m : ℤ, 1 + (α ^ n * β ^ m / g (n, m)) * (α ^ (-n - 1) * β ^ (-m)) ≠ 0 ∧
      1 + (α ^ n * β ^ m / g (n, m)) * (α ^ (-n) * β ^ (-m - 1)) ≠ 0) :
    (∀ n m : ℤ,
      α ^ (n + 1) * β ^ m / g (n + 1, m) =
        (α - ε) / (1 + (α ^ n * β ^ m / g (n, m)) * (α ^ (-n - 1) * β ^ (-m))) *
          (α ^ n * β ^ m / g (n, m)) ∧
      α ^ n * β ^ (m + 1) / g (n, m + 1) =
        (β - ε) / (1 + (α ^ n * β ^ m / g (n, m)) * (α ^ (-n) * β ^ (-m - 1))) *
          (α ^ n * β ^ m / g (n, m))) ↔
      ayRiccatiLinearSystem α β ε g := by
  have hcancelN : ∀ n m : ℤ,
      (α ^ n * β ^ m / g (n, m)) * (α ^ (-n - 1) * β ^ (-m)) = (α * g (n, m))⁻¹ := by
    intro n m
    have ha : α ^ n * α ^ (-n - 1) = α⁻¹ := by
      rw [← zpow_add₀ hα, show n + (-n - 1) = -1 by ring, zpow_neg_one]
    have hb : β ^ m * β ^ (-m) = 1 := by
      rw [← zpow_add₀ hβ, add_neg_cancel, zpow_zero]
    calc
      (α ^ n * β ^ m / g (n, m)) * (α ^ (-n - 1) * β ^ (-m))
        = (α ^ n * α ^ (-n - 1)) * (β ^ m * β ^ (-m)) / g (n, m) := by ring
      _ = α⁻¹ * 1 / g (n, m) := by rw [ha, hb]
      _ = (α * g (n, m))⁻¹ := by rw [mul_one, div_eq_inv_mul, mul_inv, mul_comm]
  have hcancelM : ∀ n m : ℤ,
      (α ^ n * β ^ m / g (n, m)) * (α ^ (-n) * β ^ (-m - 1)) = (β * g (n, m))⁻¹ := by
    intro n m
    have ha : α ^ n * α ^ (-n) = 1 := by
      rw [← zpow_add₀ hα, add_neg_cancel, zpow_zero]
    have hb : β ^ m * β ^ (-m - 1) = β⁻¹ := by
      rw [← zpow_add₀ hβ, show m + (-m - 1) = -1 by ring, zpow_neg_one]
    calc
      (α ^ n * β ^ m / g (n, m)) * (α ^ (-n) * β ^ (-m - 1))
        = (α ^ n * α ^ (-n)) * (β ^ m * β ^ (-m - 1)) / g (n, m) := by ring
      _ = 1 * β⁻¹ / g (n, m) := by rw [ha, hb]
      _ = (β * g (n, m))⁻¹ := by rw [one_mul, div_eq_inv_mul, mul_inv, mul_comm]
  have hrelN : ∀ n m : ℤ,
      (1 + (α * g (n, m))⁻¹) * (α * g (n, m)) = α * g (n, m) + 1 := by
    intro n m
    rw [add_mul, one_mul, inv_mul_cancel₀ (mul_ne_zero hα (hg n m)), add_comm]
  have hrelM : ∀ n m : ℤ,
      (1 + (β * g (n, m))⁻¹) * (β * g (n, m)) = β * g (n, m) + 1 := by
    intro n m
    rw [add_mul, one_mul, inv_mul_cancel₀ (mul_ne_zero hβ (hg n m)), add_comm]
  constructor
  · intro hric
    refine ⟨fun n m ↦ ?_, fun n m ↦ ?_⟩
    · have d1 := (hnd n m).1
      rw [hcancelN] at d1
      have h1 := (hric n m).1
      rw [hcancelN, zpow_add₀ hα, zpow_one] at h1
      have hgn := hg n m
      have hgn1 := hg (n + 1) m
      have hmul1 := congrArg (· * (g (n + 1, m) * (α * g (n, m) + 1))) h1
      have hL :
          α ^ n * α * β ^ m / g (n + 1, m) * (g (n + 1, m) * (α * g (n, m) + 1)) =
            (α ^ n * β ^ m * α) * (α * g (n, m) + 1) := by
        calc
          α ^ n * α * β ^ m / g (n + 1, m) * (g (n + 1, m) * (α * g (n, m) + 1))
            = (α ^ n * α * β ^ m / g (n + 1, m) * g (n + 1, m)) * (α * g (n, m) + 1) := by ring
          _ = (α ^ n * α * β ^ m) * (α * g (n, m) + 1) := by rw [div_mul_cancel₀ _ hgn1]
          _ = (α ^ n * β ^ m * α) * (α * g (n, m) + 1) := by ring
      have hR :
          (α - ε) / (1 + (α * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n + 1, m) * (α * g (n, m) + 1)) =
            (α ^ n * β ^ m * α) * ((α - ε) * g (n + 1, m)) := by
        rw [← hrelN n m]
        calc
          (α - ε) / (1 + (α * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n + 1, m) * ((1 + (α * g (n, m))⁻¹) * (α * g (n, m))))
            = ((α - ε) / (1 + (α * g (n, m))⁻¹) * (1 + (α * g (n, m))⁻¹)) *
                ((α ^ n * β ^ m / g (n, m)) * g (n, m)) * α * g (n + 1, m) := by ring
          _ = (α - ε) * (α ^ n * β ^ m) * α * g (n + 1, m) := by
                rw [div_mul_cancel₀ _ d1, div_mul_cancel₀ _ hgn]
          _ = (α ^ n * β ^ m * α) * ((α - ε) * g (n + 1, m)) := by ring
      rw [hL, hR] at hmul1
      have hne : α ^ n * β ^ m * α ≠ 0 :=
        mul_ne_zero (mul_ne_zero (zpow_ne_zero n hα) (zpow_ne_zero m hβ)) hα
      exact (mul_left_cancel₀ hne hmul1).symm
    · have d2 := (hnd n m).2
      rw [hcancelM] at d2
      have h2 := (hric n m).2
      rw [hcancelM, zpow_add₀ hβ, zpow_one] at h2
      have hgn := hg n m
      have hgn1 := hg n (m + 1)
      have hmul2 := congrArg (· * (g (n, m + 1) * (β * g (n, m) + 1))) h2
      have hL :
          α ^ n * (β ^ m * β) / g (n, m + 1) * (g (n, m + 1) * (β * g (n, m) + 1)) =
            (α ^ n * β ^ m * β) * (β * g (n, m) + 1) := by
        calc
          α ^ n * (β ^ m * β) / g (n, m + 1) * (g (n, m + 1) * (β * g (n, m) + 1))
            = (α ^ n * (β ^ m * β) / g (n, m + 1) * g (n, m + 1)) * (β * g (n, m) + 1) := by ring
          _ = (α ^ n * (β ^ m * β)) * (β * g (n, m) + 1) := by rw [div_mul_cancel₀ _ hgn1]
          _ = (α ^ n * β ^ m * β) * (β * g (n, m) + 1) := by ring
      have hR :
          (β - ε) / (1 + (β * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n, m + 1) * (β * g (n, m) + 1)) =
            (α ^ n * β ^ m * β) * ((β - ε) * g (n, m + 1)) := by
        rw [← hrelM n m]
        calc
          (β - ε) / (1 + (β * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n, m + 1) * ((1 + (β * g (n, m))⁻¹) * (β * g (n, m))))
            = ((β - ε) / (1 + (β * g (n, m))⁻¹) * (1 + (β * g (n, m))⁻¹)) *
                ((α ^ n * β ^ m / g (n, m)) * g (n, m)) * β * g (n, m + 1) := by ring
          _ = (β - ε) * (α ^ n * β ^ m) * β * g (n, m + 1) := by
                rw [div_mul_cancel₀ _ d2, div_mul_cancel₀ _ hgn]
          _ = (α ^ n * β ^ m * β) * ((β - ε) * g (n, m + 1)) := by ring
      rw [hL, hR] at hmul2
      have hne : α ^ n * β ^ m * β ≠ 0 :=
        mul_ne_zero (mul_ne_zero (zpow_ne_zero n hα) (zpow_ne_zero m hβ)) hβ
      exact (mul_left_cancel₀ hne hmul2).symm
  · rintro ⟨hln, hlm⟩ n m
    have d1 := (hnd n m).1
    rw [hcancelN] at d1
    have d2 := (hnd n m).2
    rw [hcancelM] at d2
    have hgn := hg n m
    have hgn1 := hg (n + 1) m
    have hgm1 := hg n (m + 1)
    have hden1_ne : α * g (n, m) + 1 ≠ 0 := by
      rw [← hrelN n m]
      exact mul_ne_zero d1 (mul_ne_zero hα hgn)
    have hden2_ne : β * g (n, m) + 1 ≠ 0 := by
      rw [← hrelM n m]
      exact mul_ne_zero d2 (mul_ne_zero hβ hgn)
    refine ⟨?_, ?_⟩
    · rw [hcancelN, zpow_add₀ hα, zpow_one]
      apply mul_right_cancel₀ (mul_ne_zero hgn1 hden1_ne)
      have hL :
          α ^ n * α * β ^ m / g (n + 1, m) * (g (n + 1, m) * (α * g (n, m) + 1)) =
            (α ^ n * β ^ m * α) * (α * g (n, m) + 1) := by
        calc
          α ^ n * α * β ^ m / g (n + 1, m) * (g (n + 1, m) * (α * g (n, m) + 1))
            = (α ^ n * α * β ^ m / g (n + 1, m) * g (n + 1, m)) * (α * g (n, m) + 1) := by ring
          _ = (α ^ n * α * β ^ m) * (α * g (n, m) + 1) := by rw [div_mul_cancel₀ _ hgn1]
          _ = (α ^ n * β ^ m * α) * (α * g (n, m) + 1) := by ring
      have hR :
          (α - ε) / (1 + (α * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n + 1, m) * (α * g (n, m) + 1)) =
            (α ^ n * β ^ m * α) * ((α - ε) * g (n + 1, m)) := by
        rw [← hrelN n m]
        calc
          (α - ε) / (1 + (α * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n + 1, m) * ((1 + (α * g (n, m))⁻¹) * (α * g (n, m))))
            = ((α - ε) / (1 + (α * g (n, m))⁻¹) * (1 + (α * g (n, m))⁻¹)) *
                ((α ^ n * β ^ m / g (n, m)) * g (n, m)) * α * g (n + 1, m) := by ring
          _ = (α - ε) * (α ^ n * β ^ m) * α * g (n + 1, m) := by
                rw [div_mul_cancel₀ _ d1, div_mul_cancel₀ _ hgn]
          _ = (α ^ n * β ^ m * α) * ((α - ε) * g (n + 1, m)) := by ring
      rw [hL, hR, hln n m]
    · rw [hcancelM, zpow_add₀ hβ, zpow_one]
      apply mul_right_cancel₀ (mul_ne_zero hgm1 hden2_ne)
      have hL :
          α ^ n * (β ^ m * β) / g (n, m + 1) * (g (n, m + 1) * (β * g (n, m) + 1)) =
            (α ^ n * β ^ m * β) * (β * g (n, m) + 1) := by
        calc
          α ^ n * (β ^ m * β) / g (n, m + 1) * (g (n, m + 1) * (β * g (n, m) + 1))
            = (α ^ n * (β ^ m * β) / g (n, m + 1) * g (n, m + 1)) * (β * g (n, m) + 1) := by ring
          _ = (α ^ n * (β ^ m * β)) * (β * g (n, m) + 1) := by rw [div_mul_cancel₀ _ hgm1]
          _ = (α ^ n * β ^ m * β) * (β * g (n, m) + 1) := by ring
      have hR :
          (β - ε) / (1 + (β * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n, m + 1) * (β * g (n, m) + 1)) =
            (α ^ n * β ^ m * β) * ((β - ε) * g (n, m + 1)) := by
        rw [← hrelM n m]
        calc
          (β - ε) / (1 + (β * g (n, m))⁻¹) * (α ^ n * β ^ m / g (n, m)) *
              (g (n, m + 1) * ((1 + (β * g (n, m))⁻¹) * (β * g (n, m))))
            = ((β - ε) / (1 + (β * g (n, m))⁻¹) * (1 + (β * g (n, m))⁻¹)) *
                ((α ^ n * β ^ m / g (n, m)) * g (n, m)) * β * g (n, m + 1) := by ring
          _ = (β - ε) * (α ^ n * β ^ m) * β * g (n, m + 1) := by
                rw [div_mul_cancel₀ _ d2, div_mul_cancel₀ _ hgn]
          _ = (α ^ n * β ^ m * β) * ((β - ε) * g (n, m + 1)) := by ring
      rw [hL, hR, hlm n m]

/-- General potential solution `g_{00} = (αⁿ / (α - ε)ⁿ)(βᵐ / (β - ε)ᵐ) c - 1 / ε` from
equation `\eqref{eq:sol-2}` (Subsection 4.2, line 452). -/
def ayRiccatiPotential (α β ε c : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (α ^ x.1 / (α - ε) ^ x.1) * (β ^ x.2 / (β - ε) ^ x.2) * c - 1 / ε

/-- The potential `\eqref{eq:sol-2}` solves the linearized system `ayRiccatiLinearSystem`
(Subsection 4.2, lines 449-453). -/
theorem ayRiccatiPotential_solves_linear (α β ε c : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαε : α ≠ ε) (hβε : β ≠ ε) (hε : ε ≠ 0) :
    ayRiccatiLinearSystem α β ε (ayRiccatiPotential α β ε c) := by
  have hαε' : α - ε ≠ 0 := sub_ne_zero.mpr hαε
  have hβε' : β - ε ≠ 0 := sub_ne_zero.mpr hβε
  refine ⟨fun n m ↦ ?_, fun n m ↦ ?_⟩
  · simp only [ayRiccatiPotential, zpow_add₀ hα, zpow_add₀ hαε', zpow_one]
    have hp1 : (α - ε) ^ n ≠ 0 := zpow_ne_zero n hαε'
    have hp2 : (β - ε) ^ m ≠ 0 := zpow_ne_zero m hβε'
    field_simp [hαε', hε, hp1, hp2]
    ring
  · simp only [ayRiccatiPotential, zpow_add₀ hβ, zpow_add₀ hβε', zpow_one]
    have hp1 : (α - ε) ^ n ≠ 0 := zpow_ne_zero n hαε'
    have hp2 : (β - ε) ^ m ≠ 0 := zpow_ne_zero m hβε'
    field_simp [hβε', hε, hp1, hp2]
    ring

end SeedAndRiccati

section OneAndTwoSolitons

variable {𝕜 : Type*} [Field 𝕜]

/-- Denominator `c ε αⁿ βᵐ - (α - ε)ⁿ (β - ε)ᵐ` of the one-soliton solution
`\eqref{eq:sol-3}` (Subsection 4.2, lines 457-462). -/
def ayOneSolitonDenom (α β ε c : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  c * ε * α ^ x.1 * β ^ x.2 - (α - ε) ^ x.1 * (β - ε) ^ x.2

/-- First component `p̃_{00}` of the two-parameter one-soliton family `\eqref{eq:sol-3a}`
(Subsection 4.2, line 457). -/
def ayOneSolitonP (α β ε c : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (ε * α ^ x.1 * β ^ x.2 * (α - ε) ^ x.1 * (β - ε) ^ x.2) / ayOneSolitonDenom α β ε c x

/-- Second component `q̃_{00}` of the two-parameter one-soliton family `\eqref{eq:sol-3b}`
(Subsection 4.2, line 461). -/
def ayOneSolitonQ (α β ε c : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (c * ε ^ 2) / ayOneSolitonDenom α β ε c x

/-- Relation `p̃_{00} = αⁿ βᵐ / g_{00}` connecting `\eqref{eq:sol-2}` and `\eqref{eq:sol-3a}`
(Subsection 4.2, lines 448-458). -/
theorem ayOneSolitonP_eq_div_potential (α β ε c : 𝕜) (hαε : α ≠ ε) (hβε : β ≠ ε) (hε : ε ≠ 0)
    (n m : ℤ) (hden : ayOneSolitonDenom α β ε c (n, m) ≠ 0) :
    ayOneSolitonP α β ε c (n, m) = α ^ n * β ^ m / ayRiccatiPotential α β ε c (n, m) := by
  have hαε' : α - ε ≠ 0 := sub_ne_zero.mpr hαε
  have hβε' : β - ε ≠ 0 := sub_ne_zero.mpr hβε
  have hp1 : (α - ε) ^ n ≠ 0 := zpow_ne_zero n hαε'
  have hp2 : (β - ε) ^ m ≠ 0 := zpow_ne_zero m hβε'
  have hpot : ayRiccatiPotential α β ε c (n, m) ≠ 0 := by
    intro h0
    simp only [ayRiccatiPotential] at h0
    field_simp [hp1, hp2, hε] at h0
    apply hden
    simp only [ayOneSolitonDenom]
    linear_combination h0
  simp only [ayOneSolitonP, ayOneSolitonDenom, ayRiccatiPotential] at hden hpot ⊢
  field_simp [hden, hpot, hp1, hp2, hε]

private theorem zpow_mul_neg_shift (x : 𝕜) (hx : x ≠ 0) (k : ℤ) :
    x ^ k * x ^ (-k - 1) = x⁻¹ := by
  rw [← zpow_add₀ hx, show k + (-k - 1) = -1 by ring, zpow_neg_one]

private theorem zpow_mul_neg_self (x : 𝕜) (hx : x ≠ 0) (k : ℤ) :
    x ^ k * x ^ (-k) = 1 := by
  rw [← zpow_add₀ hx, add_neg_cancel, zpow_zero]

private theorem ayOneSoliton_step_poly (α ε c A B U : 𝕜)
    (hα : α ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD0 : c * ε * A * B - U ≠ 0)
    (hDn : c * ε * (A * α) * B - (α - ε) * U ≠ 0)
    (hden : 1 + ε * A * B * U / (c * ε * A * B - U) * (α⁻¹ * A⁻¹ * B⁻¹) ≠ 0) :
    let D0 := c * ε * A * B - U
    let Dn := c * ε * (A * α) * B - (α - ε) * U
    let den := 1 + ε * A * B * U / D0 * (α⁻¹ * A⁻¹ * B⁻¹)
    (ε * (A * α) * B * ((α - ε) * U) / Dn =
      (α - ε) / den * (ε * A * B * U / D0)) ∧
    (c * ε ^ 2 / Dn = A⁻¹ * B⁻¹ - (α - ε) / den * (α⁻¹ * A⁻¹ * B⁻¹)) := by
  intro D0 Dn den
  have hden_id : den * (α * D0) = Dn := by
    calc
      den * (α * D0)
        = α * D0 + α * (ε * A * B * U / D0 * D0) * (α⁻¹ * A⁻¹ * B⁻¹) := by
            dsimp only [den]; ring
      _ = α * D0 + α * (ε * A * B * U) * (α⁻¹ * A⁻¹ * B⁻¹) := by
            rw [div_mul_cancel₀ _ hD0]
      _ = α * D0 + ε * (α * α⁻¹) * (A * A⁻¹) * (B * B⁻¹) * U := by ring
      _ = α * D0 + ε * 1 * 1 * 1 * U := by
            rw [mul_inv_cancel₀ hα, mul_inv_cancel₀ hA, mul_inv_cancel₀ hB]
      _ = Dn := by dsimp only [D0, Dn]; ring
  refine ⟨?_, ?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hDn hden) hD0)
    have hL :
        (ε * (A * α) * B * ((α - ε) * U) / Dn) * (Dn * den * D0) =
          ε * A * B * (α - ε) * U * (den * (α * D0)) := by
      have hsub : (ε * (A * α) * B * ((α - ε) * U) / Dn) * Dn =
          ε * (A * α) * B * ((α - ε) * U) := div_mul_cancel₀ _ hDn
      calc
        (ε * (A * α) * B * ((α - ε) * U) / Dn) * (Dn * den * D0)
          = ((ε * (A * α) * B * ((α - ε) * U) / Dn) * Dn) * (den * D0) := by ring
        _ = ε * (A * α) * B * ((α - ε) * U) * (den * D0) := by rw [hsub]
        _ = _ := by ring
    have hR :
        ((α - ε) / den * (ε * A * B * U / D0)) * (Dn * den * D0) =
          ε * A * B * (α - ε) * U * Dn := by
      have h1 : ((α - ε) / den) * den = α - ε := div_mul_cancel₀ _ hden
      have h2 : (ε * A * B * U / D0) * D0 = ε * A * B * U := div_mul_cancel₀ _ hD0
      calc
        ((α - ε) / den * (ε * A * B * U / D0)) * (Dn * den * D0)
          = (((α - ε) / den) * den) * ((ε * A * B * U / D0) * D0) * Dn := by ring
        _ = (α - ε) * (ε * A * B * U) * Dn := by rw [h1, h2]
        _ = _ := by ring
    rw [hL, hR, hden_id]
  · apply mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero hDn hden) (mul_ne_zero hα (mul_ne_zero hA hB)))
    have hL :
        (c * ε ^ 2 / Dn) * (Dn * den * (α * A * B)) =
          c * ε ^ 2 * (den * α) * (A * B) := by
      have hsub : (c * ε ^ 2 / Dn) * Dn = c * ε ^ 2 := div_mul_cancel₀ _ hDn
      calc
        (c * ε ^ 2 / Dn) * (Dn * den * (α * A * B))
          = ((c * ε ^ 2 / Dn) * Dn) * (den * α) * (A * B) := by ring
        _ = c * ε ^ 2 * (den * α) * (A * B) := by rw [hsub]
    have hR :
        (A⁻¹ * B⁻¹ - (α - ε) / den * (α⁻¹ * A⁻¹ * B⁻¹)) * (Dn * den * (α * A * B)) =
          (α * den - (α - ε)) * Dn := by
      have hsub : ((α - ε) / den) * den = α - ε := div_mul_cancel₀ _ hden
      calc
        (A⁻¹ * B⁻¹ - (α - ε) / den * (α⁻¹ * A⁻¹ * B⁻¹)) * (Dn * den * (α * A * B))
          = (A * A⁻¹) * (B * B⁻¹) * (α * den) * Dn -
              (((α - ε) / den) * den) * (α * α⁻¹) * (A * A⁻¹) * (B * B⁻¹) * Dn := by ring
        _ = 1 * 1 * (α * den) * Dn - (α - ε) * 1 * 1 * 1 * Dn := by
            rw [mul_inv_cancel₀ hA, mul_inv_cancel₀ hB, mul_inv_cancel₀ hα, hsub]
        _ = (α * den - (α - ε)) * Dn := by ring
    apply mul_right_cancel₀ hD0
    dsimp only [Dn] at hL hR
    have hL' :
        (c * ε ^ 2 / (c * ε * (A * α) * B - (α - ε) * U)) *
            ((c * ε * (A * α) * B - (α - ε) * U) * den * (α * A * B)) * D0 =
          c * ε ^ 2 * (A * B) * (den * (α * D0)) := by
      rw [hL]; ring
    have hR' :
        (A⁻¹ * B⁻¹ - (α - ε) / den * (α⁻¹ * A⁻¹ * B⁻¹)) *
            ((c * ε * (A * α) * B - (α - ε) * U) * den * (α * A * B)) * D0 =
          (den * (α * D0) - (α - ε) * D0) * (c * ε * (A * α) * B - (α - ε) * U) := by
      rw [hR]; ring
    dsimp only [D0, Dn, den] at hL' hR' hden_id ⊢
    rw [← mul_assoc α A B, hL', hR', hden_id]
    ring

/-- The one-soliton pair `\eqref{eq:sol-3}` satisfies the auto-Bäcklund transformation
`\eqref{BT-1}` from the seed solution `\eqref{eq:sol-0}` (Subsection 4.2, lines 455-463). -/
theorem ayOneSoliton_isBacklund1 (α β ε c : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαε : α ≠ ε) (hβε : β ≠ ε)
    (hden : ∀ n m : ℤ, ayOneSolitonDenom α β ε c (n, m) ≠ 0) :
    IsAYBacklund1 α β ε aySeedP (aySeedQ α β)
      (ayOneSolitonP α β ε c) (ayOneSolitonQ α β ε c) := by
  have hαε' : α - ε ≠ 0 := sub_ne_zero.mpr hαε
  have hβε' : β - ε ≠ 0 := sub_ne_zero.mpr hβε
  have hnondeg : IsAYBacklund1Nondeg (aySeedQ α β) (ayOneSolitonP α β ε c) := by
    intro n m
    have d0 := hden n m
    have dn := hden (n + 1) m
    have dm := hden n (m + 1)
    refine ⟨?_, ?_⟩
    · simp only [aySeedQ, ayOneSolitonP, ayOneSolitonDenom] at d0 dn ⊢
      have ha : α ^ n * α ^ (-(n + 1)) = α⁻¹ := by
        rw [show -(n + 1) = -n - 1 by ring]; exact zpow_mul_neg_shift α hα n
      have hb : β ^ m * β ^ (-m) = 1 := zpow_mul_neg_self β hβ m
      have h1 :
          1 + ε * α ^ n * β ^ m * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
              (α ^ (-(n + 1)) * β ^ (-m)) =
            (c * ε * α ^ (n + 1) * β ^ m - (α - ε) ^ (n + 1) * (β - ε) ^ m) /
              (α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) := by
        calc
          1 + ε * α ^ n * β ^ m * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
              (α ^ (-(n + 1)) * β ^ (-m))
            = 1 + ε * (α ^ n * α ^ (-(n + 1))) * (β ^ m * β ^ (-m)) *
                (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) := by ring
          _ = 1 + ε * α⁻¹ * 1 * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) := by rw [ha, hb]
          _ = (c * ε * α ^ (n + 1) * β ^ m - (α - ε) ^ (n + 1) * (β - ε) ^ m) /
                (α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) := by
              rw [zpow_add₀ hα, zpow_one, zpow_add₀ hαε', zpow_one]
              apply mul_right_cancel₀ (mul_ne_zero hα d0)
              have hsub1 := div_mul_cancel₀ (ε * α⁻¹ * 1 * (α - ε) ^ n * (β - ε) ^ m) d0
              have hsub2 := div_mul_cancel₀
                (c * ε * (α ^ n * α) * β ^ m - (α - ε) ^ n * (α - ε) * (β - ε) ^ m)
                (mul_ne_zero hα d0)
              calc
                (1 + ε * α⁻¹ * 1 * (α - ε) ^ n * (β - ε) ^ m /
                    (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) *
                    (α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m))
                  = α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      (ε * α⁻¹ * 1 * (α - ε) ^ n * (β - ε) ^ m /
                        (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
                        (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) * α := by ring
                _ = α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      ε * (α⁻¹ * α) * (α - ε) ^ n * (β - ε) ^ m := by rw [hsub1]; ring
                _ = α * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      ε * 1 * (α - ε) ^ n * (β - ε) ^ m := by rw [inv_mul_cancel₀ hα]
                _ = c * ε * (α ^ n * α) * β ^ m - (α - ε) ^ n * (α - ε) * (β - ε) ^ m := by ring
                _ = _ := hsub2.symm
      rw [h1]
      exact div_ne_zero dn (mul_ne_zero hα d0)
    · simp only [aySeedQ, ayOneSolitonP, ayOneSolitonDenom] at d0 dm ⊢
      have ha : α ^ n * α ^ (-n) = 1 := zpow_mul_neg_self α hα n
      have hb : β ^ m * β ^ (-(m + 1)) = β⁻¹ := by
        rw [show -(m + 1) = -m - 1 by ring]; exact zpow_mul_neg_shift β hβ m
      have h2 :
          1 + ε * α ^ n * β ^ m * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
              (α ^ (-n) * β ^ (-(m + 1))) =
            (c * ε * α ^ n * β ^ (m + 1) - (α - ε) ^ n * (β - ε) ^ (m + 1)) /
              (β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) := by
        calc
          1 + ε * α ^ n * β ^ m * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
              (α ^ (-n) * β ^ (-(m + 1)))
            = 1 + ε * (α ^ n * α ^ (-n)) * (β ^ m * β ^ (-(m + 1))) *
                (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) := by ring
          _ = 1 + ε * 1 * β⁻¹ * (α - ε) ^ n * (β - ε) ^ m /
                (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) := by rw [ha, hb]
          _ = (c * ε * α ^ n * β ^ (m + 1) - (α - ε) ^ n * (β - ε) ^ (m + 1)) /
                (β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) := by
              rw [zpow_add₀ hβ, zpow_one, zpow_add₀ hβε', zpow_one]
              apply mul_right_cancel₀ (mul_ne_zero hβ d0)
              have hsub1 := div_mul_cancel₀ (ε * 1 * β⁻¹ * (α - ε) ^ n * (β - ε) ^ m) d0
              have hsub2 := div_mul_cancel₀
                (c * ε * α ^ n * (β ^ m * β) - (α - ε) ^ n * ((β - ε) ^ m * (β - ε)))
                (mul_ne_zero hβ d0)
              calc
                (1 + ε * 1 * β⁻¹ * (α - ε) ^ n * (β - ε) ^ m /
                    (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) *
                    (β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m))
                  = β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      (ε * 1 * β⁻¹ * (α - ε) ^ n * (β - ε) ^ m /
                        (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) *
                        (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m)) * β := by ring
                _ = β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      ε * (β⁻¹ * β) * (α - ε) ^ n * (β - ε) ^ m := by rw [hsub1]; ring
                _ = β * (c * ε * α ^ n * β ^ m - (α - ε) ^ n * (β - ε) ^ m) +
                      ε * 1 * (α - ε) ^ n * (β - ε) ^ m := by rw [inv_mul_cancel₀ hβ]
                _ = c * ε * α ^ n * (β ^ m * β) - (α - ε) ^ n * ((β - ε) ^ m * (β - ε)) := by ring
                _ = _ := hsub2.symm
      rw [h2]
      exact div_ne_zero dm (mul_ne_zero hβ d0)
  refine ⟨hnondeg, fun n m ↦ ?_, fun n m ↦ ?_⟩
  · have d0 := hden n m
    have dn := hden (n + 1) m
    have hd1 := (hnondeg n m).1
    have ha : α ^ (-(n + 1)) = α⁻¹ * α ^ (-n) := by
      rw [neg_add, zpow_add₀ hα, zpow_neg_one, mul_comm]
    simp only [aySeedP, aySeedQ, ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom,
      zpow_add₀ hα, zpow_add₀ hαε', zpow_one, ha] at d0 dn hd1 ⊢
    have hinv : α ^ (-n) = (α ^ n)⁻¹ := zpow_neg α n
    have hinvb : β ^ (-m) = (β ^ m)⁻¹ := zpow_neg β m
    rw [hinv, hinvb] at hd1 ⊢
    have hD0' : c * ε * (α ^ n) * (β ^ m) - (α - ε) ^ n * (β - ε) ^ m ≠ 0 := d0
    have hDn' : c * ε * ((α ^ n) * α) * (β ^ m) - (α - ε) * ((α - ε) ^ n * (β - ε) ^ m) ≠ 0 := by
      convert dn using 1; ring
    have hden' :
        1 + ε * (α ^ n) * (β ^ m) * ((α - ε) ^ n * (β - ε) ^ m) /
              (c * ε * (α ^ n) * (β ^ m) - (α - ε) ^ n * (β - ε) ^ m) *
            (α⁻¹ * (α ^ n)⁻¹ * (β ^ m)⁻¹) ≠ 0 := by
      convert hd1 using 1; ring
    have hs := ayOneSoliton_step_poly α ε c (α ^ n) (β ^ m) ((α - ε) ^ n * (β - ε) ^ m)
      hα (zpow_ne_zero n hα) (zpow_ne_zero m hβ) hD0' hDn' hden'
    refine ⟨?_, ?_⟩
    · rw [zero_add]; convert hs.1 using 2 <;> ring
    · convert hs.2 using 2 <;> ring
  · have d0 := hden n m
    have dm := hden n (m + 1)
    have hd2 := (hnondeg n m).2
    have hb : β ^ (-(m + 1)) = β⁻¹ * β ^ (-m) := by
      rw [neg_add, zpow_add₀ hβ, zpow_neg_one, mul_comm]
    simp only [aySeedP, aySeedQ, ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom,
      zpow_add₀ hβ, zpow_add₀ hβε', zpow_one, hb] at d0 dm hd2 ⊢
    have hinv : α ^ (-n) = (α ^ n)⁻¹ := zpow_neg α n
    have hinvb : β ^ (-m) = (β ^ m)⁻¹ := zpow_neg β m
    rw [hinv, hinvb] at hd2 ⊢
    have hD0' : c * ε * (β ^ m) * (α ^ n) - (α - ε) ^ n * (β - ε) ^ m ≠ 0 := by
      convert d0 using 1; ring
    have hDm' : c * ε * ((β ^ m) * β) * (α ^ n) - (β - ε) * ((α - ε) ^ n * (β - ε) ^ m) ≠ 0 := by
      convert dm using 1; ring
    have hden' :
        1 + ε * (β ^ m) * (α ^ n) * ((α - ε) ^ n * (β - ε) ^ m) /
              (c * ε * (β ^ m) * (α ^ n) - (α - ε) ^ n * (β - ε) ^ m) *
            (β⁻¹ * (β ^ m)⁻¹ * (α ^ n)⁻¹) ≠ 0 := by
      convert hd2 using 1; ring
    have hs := ayOneSoliton_step_poly β ε c (β ^ m) (α ^ n) ((α - ε) ^ n * (β - ε) ^ m)
      hβ (zpow_ne_zero m hβ) (zpow_ne_zero n hα) hD0' hDm' hden'
    refine ⟨?_, ?_⟩
    · rw [zero_add]; convert hs.1 using 2 <;> ring
    · convert hs.2 using 2 <;> ring

/-- The two-parameter one-soliton family `\eqref{eq:sol-3}` solves the Adler-Yamilov system
`\eqref{Adler-Yamilov}` (Subsection 4.2, lines 455-465). -/
theorem ayOneSoliton_isSolution (α β ε c : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαε : α ≠ ε) (hβε : β ≠ ε)
    (hden : ∀ n m : ℤ, ayOneSolitonDenom α β ε c (n, m) ≠ 0)
    (hnd : IsAdlerYamilovNondeg (ayOneSolitonP α β ε c) (ayOneSolitonQ α β ε c)) :
    IsAdlerYamilovSolution α β (ayOneSolitonP α β ε c) (ayOneSolitonQ α β ε c) :=
  isAdlerYamilovSolution_of_backlund1 α β ε aySeedP (aySeedQ α β)
    (ayOneSolitonP α β ε c) (ayOneSolitonQ α β ε c)
    (aySeed_isSolution α β hα hβ)
    (ayOneSoliton_isBacklund1 α β ε c hα hβ hαε hβε hden)
    hnd

/-- Shorthand factor `δ₀ = αⁿ βᵐ` (Subsection 4.2, line 473). -/
def ayDelta0 (α β : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  α ^ x.1 * β ^ x.2

/-- Shorthand factor `δᵢ = (α - εᵢ)ⁿ (β - εᵢ)ᵐ` (Subsection 4.2, line 473). -/
def ayDelta1 (α β εᵢ : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (α - εᵢ) ^ x.1 * (β - εᵢ) ^ x.2

/-- Common denominator `c₁ c₂ ε₁ ε₂ (ε₁ - ε₂) δ₀ - c₁ ε₁² δ₂ + c₂ ε₂² δ₁` of the two-soliton
solution `\eqref{eq:sol-6}` (Subsection 4.2, lines 482-487). -/
def ayTwoSolitonDenom (α β ε₁ c₁ ε₂ c₂ : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * ayDelta0 α β x -
    c₁ * ε₁ ^ 2 * ayDelta1 α β ε₂ x + c₂ * ε₂ ^ 2 * ayDelta1 α β ε₁ x

/-- First component `p̂̃_{00}` of the four-parameter two-soliton family `\eqref{eq:sol-6a}`
(Subsection 4.2, line 482). -/
def ayTwoSolitonP (α β ε₁ c₁ ε₂ c₂ : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (ε₁ * ε₂ * ayDelta0 α β x * (c₁ * ayDelta1 α β ε₂ x - c₂ * ayDelta1 α β ε₁ x) +
      (ε₁ - ε₂) * ayDelta1 α β ε₁ x * ayDelta1 α β ε₂ x) /
    ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ x

/-- Second component `q̂̃_{00}` of the four-parameter two-soliton family `\eqref{eq:sol-6b}`
(Subsection 4.2, line 486). -/
def ayTwoSolitonQ (α β ε₁ c₁ ε₂ c₂ : 𝕜) (x : ℤ × ℤ) : 𝕜 :=
  (c₁ * c₂ * ε₁ ^ 2 * ε₂ ^ 2 * (ε₁ - ε₂)) / ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ x

private theorem ayTwoSoliton_bianchi_poly (ε₁ c₁ ε₂ c₂ A B δ₁ δ₂ : 𝕜)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hd1 : c₁ * ε₁ * (A * B) - δ₁ ≠ 0)
    (hd2 : c₂ * ε₂ * (A * B) - δ₂ ≠ 0)
    (hD : c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (A * B) - c₁ * ε₁ ^ 2 * δ₂ + c₂ * ε₂ ^ 2 * δ₁ ≠ 0) :
    let δ₀ := A * B
    let d₁ := c₁ * ε₁ * δ₀ - δ₁
    let d₂ := c₂ * ε₂ * δ₀ - δ₂
    let D := c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * δ₀ - c₁ * ε₁ ^ 2 * δ₂ + c₂ * ε₂ ^ 2 * δ₁
    let pt := ε₁ * δ₀ * δ₁ / d₁
    let qt := c₁ * ε₁ ^ 2 / d₁
    let ph := ε₂ * δ₀ * δ₂ / d₂
    let qh := c₂ * ε₂ ^ 2 / d₂
    let q₀ := A⁻¹ * B⁻¹
    let P := (ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂) / D
    ε₁ - ε₂ + (pt - ph) * q₀ = (δ₀ * D) / (d₁ * d₂) ∧
    (ε₁ - ε₂ + (pt - ph) * q₀ ≠ 0) ∧
    P = -((pt - ph) / (ε₁ - ε₂ + (pt - ph) * q₀)) ∧
    qt - qh = (ε₁ - ε₂ + (pt - ph) * q₀) * q₀ := by
  intro δ₀ d₁ d₂ D pt qt ph qh q₀ P
  have hδ₀ : δ₀ ≠ 0 := mul_ne_zero hA hB
  have hden_eq : ε₁ - ε₂ + (pt - ph) * q₀ = (δ₀ * D) / (d₁ * d₂) := by
    apply mul_right_cancel₀ (mul_ne_zero hd1 hd2)
    have h1 : pt * d₁ = ε₁ * δ₀ * δ₁ := by dsimp only [pt]; exact div_mul_cancel₀ _ hd1
    have h2 : ph * d₂ = ε₂ * δ₀ * δ₂ := by dsimp only [ph]; exact div_mul_cancel₀ _ hd2
    have hL : (ε₁ - ε₂ + (pt - ph) * q₀) * (d₁ * d₂) =
        (ε₁ - ε₂) * (d₁ * d₂) + ((pt * d₁) * d₂ - (ph * d₂) * d₁) * q₀ := by ring
    rw [hL, h1, h2]
    have hq₀ : (ε₁ * δ₀ * δ₁ * d₂ - ε₂ * δ₀ * δ₂ * d₁) * q₀ = ε₁ * δ₁ * d₂ - ε₂ * δ₂ * d₁ := by
      dsimp only [δ₀, q₀]
      calc
        (ε₁ * (A * B) * δ₁ * d₂ - ε₂ * (A * B) * δ₂ * d₁) * (A⁻¹ * B⁻¹)
          = (A * A⁻¹) * (B * B⁻¹) * (ε₁ * δ₁ * d₂ - ε₂ * δ₂ * d₁) := by ring
        _ = 1 * 1 * (ε₁ * δ₁ * d₂ - ε₂ * δ₂ * d₁) := by
            rw [mul_inv_cancel₀ hA, mul_inv_cancel₀ hB]
        _ = _ := by ring
    rw [hq₀, div_mul_cancel₀ _ (mul_ne_zero hd1 hd2)]
    dsimp only [d₁, d₂, D]
    dsimp only [δ₀]
    ring
  have hden_ne : ε₁ - ε₂ + (pt - ph) * q₀ ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (mul_ne_zero hδ₀ hD) (mul_ne_zero hd1 hd2)
  refine ⟨hden_eq, hden_ne, ?_, ?_⟩
  · rw [hden_eq]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hδ₀ hD) (mul_ne_zero hd1 hd2))
    have hP : P * D = ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂ := by
      dsimp only [P]; exact div_mul_cancel₀ _ hD
    have h1 : pt * d₁ = ε₁ * δ₀ * δ₁ := by dsimp only [pt]; exact div_mul_cancel₀ _ hd1
    have h2 : ph * d₂ = ε₂ * δ₀ * δ₂ := by dsimp only [ph]; exact div_mul_cancel₀ _ hd2
    have hL : P * ((δ₀ * D) * (d₁ * d₂)) = δ₀ * (P * D) * (d₁ * d₂) := by ring
    have hR : -((pt - ph) / ((δ₀ * D) / (d₁ * d₂))) * ((δ₀ * D) * (d₁ * d₂)) =
        -((pt * d₁) * d₂ - (ph * d₂) * d₁) * (d₁ * d₂) := by
      have hdiv : ((δ₀ * D) / (d₁ * d₂))⁻¹ * ((δ₀ * D) * (d₁ * d₂)) = (d₁ * d₂) * (d₁ * d₂) := by
        rw [inv_div]
        have heq : (d₁ * d₂ / (δ₀ * D)) * ((δ₀ * D) * (d₁ * d₂)) =
            (d₁ * d₂ / (δ₀ * D) * (δ₀ * D)) * (d₁ * d₂) := by ring
        rw [heq, div_mul_cancel₀ _ (mul_ne_zero hδ₀ hD)]
      calc
        -((pt - ph) / ((δ₀ * D) / (d₁ * d₂))) * ((δ₀ * D) * (d₁ * d₂))
          = -((pt - ph) * (((δ₀ * D) / (d₁ * d₂))⁻¹ * ((δ₀ * D) * (d₁ * d₂)))) := by
              rw [div_eq_mul_inv]; ring
        _ = -((pt - ph) * ((d₁ * d₂) * (d₁ * d₂))) := by rw [hdiv]
        _ = -((pt * d₁) * d₂ - (ph * d₂) * d₁) * (d₁ * d₂) := by ring
    rw [hL, hR, hP, h1, h2]
    dsimp only [d₁, d₂]
    dsimp only [δ₀]
    ring
  · rw [hden_eq]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero hA hB))
    have h1 : qt * d₁ = c₁ * ε₁ ^ 2 := by dsimp only [qt]; exact div_mul_cancel₀ _ hd1
    have h2 : qh * d₂ = c₂ * ε₂ ^ 2 := by dsimp only [qh]; exact div_mul_cancel₀ _ hd2
    have hL : (qt - qh) * (d₁ * d₂ * (A * B)) = ((qt * d₁) * d₂ - (qh * d₂) * d₁) * δ₀ := by
      dsimp only [δ₀]; ring
    have hR : ((δ₀ * D) / (d₁ * d₂) * q₀) * (d₁ * d₂ * (A * B)) = D * (A * B) := by
      calc
        ((δ₀ * D) / (d₁ * d₂) * q₀) * (d₁ * d₂ * (A * B))
          = ((δ₀ * D) / (d₁ * d₂) * (d₁ * d₂)) * (A * A⁻¹) * (B * B⁻¹) := by
              dsimp only [q₀]; ring
        _ = (δ₀ * D) * 1 * 1 := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hd1 hd2), mul_inv_cancel₀ hA, mul_inv_cancel₀ hB]
        _ = D * (A * B) := by dsimp only [δ₀]; ring
    rw [hL, hR, h1, h2]
    dsimp only [d₁, d₂, D]
    dsimp only [δ₀]
    ring

/-- Bianchi superposition derivation of `\eqref{eq:sol-6a}` and `\eqref{BT-1-Bianchi}` from the
two one-soliton solutions `\eqref{eq:sol-5}` (Subsection 4.2, lines 475-483). -/
theorem ayTwoSoliton_from_bianchi (α β ε₁ c₁ ε₂ c₂ : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (n m : ℤ)
    (hd1 : ayOneSolitonDenom α β ε₁ c₁ (n, m) ≠ 0)
    (hd2 : ayOneSolitonDenom α β ε₂ c₂ (n, m) ≠ 0)
    (hd12 : ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ (n, m) ≠ 0) :
    let ptilde := ayOneSolitonP α β ε₁ c₁ (n, m)
    let qtilde := ayOneSolitonQ α β ε₁ c₁ (n, m)
    let phat := ayOneSolitonP α β ε₂ c₂ (n, m)
    let qhat := ayOneSolitonQ α β ε₂ c₂ (n, m)
    let q₀₀ := aySeedQ α β (n, m)
    ε₁ - ε₂ + (ptilde - phat) * q₀₀ ≠ 0 ∧
    ayTwoSolitonP α β ε₁ c₁ ε₂ c₂ (n, m) =
      -((ptilde - phat) / (ε₁ - ε₂ + (ptilde - phat) * q₀₀)) ∧
    qtilde - qhat = (ε₁ - ε₂ + (ptilde - phat) * q₀₀) * q₀₀ := by
  have han0 : α ^ n ≠ 0 := zpow_ne_zero n hα
  have hbm0 : β ^ m ≠ 0 := zpow_ne_zero m hβ
  have hd1' : c₁ * ε₁ * (α ^ n * β ^ m) - (α - ε₁) ^ n * (β - ε₁) ^ m ≠ 0 := by
    simpa only [ayOneSolitonDenom, mul_assoc] using hd1
  have hd2' : c₂ * ε₂ * (α ^ n * β ^ m) - (α - ε₂) ^ n * (β - ε₂) ^ m ≠ 0 := by
    simpa only [ayOneSolitonDenom, mul_assoc] using hd2
  have hD' :
      c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α ^ n * β ^ m) -
        c₁ * ε₁ ^ 2 * ((α - ε₂) ^ n * (β - ε₂) ^ m) +
        c₂ * ε₂ ^ 2 * ((α - ε₁) ^ n * (β - ε₁) ^ m) ≠ 0 := hd12
  have hp := ayTwoSoliton_bianchi_poly ε₁ c₁ ε₂ c₂ (α ^ n) (β ^ m)
    ((α - ε₁) ^ n * (β - ε₁) ^ m) ((α - ε₂) ^ n * (β - ε₂) ^ m)
    han0 hbm0 hd1' hd2' hD'
  have hinv_a : α ^ (-n) = (α ^ n)⁻¹ := zpow_neg α n
  have hinv_b : β ^ (-m) = (β ^ m)⁻¹ := zpow_neg β m
  dsimp only
  simp only [ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom, aySeedQ, ayTwoSolitonP,
    ayTwoSolitonDenom, ayDelta0, ayDelta1, hinv_a, hinv_b]
  refine ⟨?_, ?_, ?_⟩
  · convert hp.2.1 using 2; ring
  · convert hp.2.2.1 using 2; ring
  · convert hp.2.2.2 using 2 <;> ring

private theorem ayTwoSoliton_step_poly (α ε₁ c₁ ε₂ c₂ δ₀ δ₁ δ₂ : 𝕜)
    (hd0 : c₁ * ε₁ * δ₀ - δ₁ ≠ 0)
    (hdn : c₁ * ε₁ * (α * δ₀) - (α - ε₁) * δ₁ ≠ 0)
    (hD0 : c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * δ₀ - c₁ * ε₁ ^ 2 * δ₂ + c₂ * ε₂ ^ 2 * δ₁ ≠ 0)
    (hDn : c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α * δ₀) - c₁ * ε₁ ^ 2 * ((α - ε₂) * δ₂) +
      c₂ * ε₂ ^ 2 * ((α - ε₁) * δ₁) ≠ 0) :
    let d0 := c₁ * ε₁ * δ₀ - δ₁
    let dn := c₁ * ε₁ * (α * δ₀) - (α - ε₁) * δ₁
    let D0 := c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * δ₀ - c₁ * ε₁ ^ 2 * δ₂ + c₂ * ε₂ ^ 2 * δ₁
    let Dn := c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α * δ₀) - c₁ * ε₁ ^ 2 * ((α - ε₂) * δ₂) +
      c₂ * ε₂ ^ 2 * ((α - ε₁) * δ₁)
    let δ₀' := α * δ₀
    let δ₁' := (α - ε₁) * δ₁
    let δ₂' := (α - ε₂) * δ₂
    let pt := (ε₁ * δ₀ * δ₁) / d0
    let qt := (c₁ * ε₁ ^ 2) / d0
    let qt_n := (c₁ * ε₁ ^ 2) / dn
    let P := (ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂) / D0
    let Pn := (ε₁ * ε₂ * δ₀' * (c₁ * δ₂' - c₂ * δ₁') + (ε₁ - ε₂) * δ₁' * δ₂') / Dn
    let Qn := (c₁ * c₂ * ε₁ ^ 2 * ε₂ ^ 2 * (ε₁ - ε₂)) / Dn
    1 + P * qt_n ≠ 0 →
    Pn = pt + (α - ε₂) / (1 + P * qt_n) * P ∧
    Qn = qt - (α - ε₂) / (1 + P * qt_n) * qt_n := by
  intro d0 dn D0 Dn δ₀' δ₁' δ₂' pt qt qt_n P Pn Qn hb
  set den := 1 + P * qt_n
  have hden_poly : den * D0 * dn = Dn * d0 := by
    have hPa : P * D0 = ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂ := by
      dsimp only [P]; exact div_mul_cancel₀ _ hD0
    have hqna : qt_n * dn = c₁ * ε₁ ^ 2 := by dsimp only [qt_n]; exact div_mul_cancel₀ _ hdn
    calc
      den * D0 * dn = D0 * dn + (P * D0) * (qt_n * dn) := by dsimp only [den]; ring
      _ = D0 * dn + (ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂) *
            (c₁ * ε₁ ^ 2) := by rw [hPa, hqna]
      _ = Dn * d0 := by dsimp only [d0, dn, D0, Dn]; ring
  have h1 :
      Pn * (den * D0 * dn) = (pt + (α - ε₂) / den * P) * (den * D0 * dn) := by
    have hL2 : Pn * (den * D0 * dn) =
        (ε₁ * ε₂ * δ₀' * (c₁ * δ₂' - c₂ * δ₁') + (ε₁ - ε₂) * δ₁' * δ₂') * d0 := by
      have hPna : Pn * Dn = ε₁ * ε₂ * δ₀' * (c₁ * δ₂' - c₂ * δ₁') + (ε₁ - ε₂) * δ₁' * δ₂' := by
        dsimp only [Pn]; exact div_mul_cancel₀ _ hDn
      rw [hden_poly]
      calc
        Pn * (Dn * d0) = (Pn * Dn) * d0 := by ring
        _ = _ := by rw [hPna]
    have hR2 :
        (pt + (α - ε₂) / den * P) * (den * D0 * dn) =
          (ε₁ * δ₀ * δ₁) * Dn + (α - ε₂) *
            (ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂) * dn := by
      have hpa : pt * d0 = ε₁ * δ₀ * δ₁ := by dsimp only [pt]; exact div_mul_cancel₀ _ hd0
      have hPa : P * D0 = ε₁ * ε₂ * δ₀ * (c₁ * δ₂ - c₂ * δ₁) + (ε₁ - ε₂) * δ₁ * δ₂ := by
        dsimp only [P]; exact div_mul_cancel₀ _ hD0
      calc
        (pt + (α - ε₂) / den * P) * (den * D0 * dn)
          = pt * (den * D0 * dn) + (α - ε₂) * (P * D0) * dn * (den / den) := by ring
        _ = pt * (Dn * d0) + (α - ε₂) * (P * D0) * dn * 1 := by rw [hden_poly, div_self hb]
        _ = (pt * d0) * Dn + (α - ε₂) * (P * D0) * dn := by ring
        _ = _ := by rw [hpa, hPa]
    rw [hL2, hR2]
    dsimp only [d0, dn, D0, Dn, δ₀', δ₁', δ₂']
    ring
  have h2 :
      Qn * (den * D0 * dn) = (qt - (α - ε₂) / den * qt_n) * (den * D0 * dn) := by
    have hL2 : Qn * (den * D0 * dn) = (c₁ * c₂ * ε₁ ^ 2 * ε₂ ^ 2 * (ε₁ - ε₂)) * d0 := by
      have hQna : Qn * Dn = c₁ * c₂ * ε₁ ^ 2 * ε₂ ^ 2 * (ε₁ - ε₂) := by
        dsimp only [Qn]; exact div_mul_cancel₀ _ hDn
      rw [hden_poly]
      calc
        Qn * (Dn * d0) = (Qn * Dn) * d0 := by ring
        _ = _ := by rw [hQna]
    have hR2 : (qt - (α - ε₂) / den * qt_n) * (den * D0 * dn) =
        (c₁ * ε₁ ^ 2) * Dn - (α - ε₂) * (c₁ * ε₁ ^ 2) * D0 := by
      have hqa : qt * d0 = c₁ * ε₁ ^ 2 := by dsimp only [qt]; exact div_mul_cancel₀ _ hd0
      have hqna : qt_n * dn = c₁ * ε₁ ^ 2 := by dsimp only [qt_n]; exact div_mul_cancel₀ _ hdn
      calc
        (qt - (α - ε₂) / den * qt_n) * (den * D0 * dn)
          = qt * (den * D0 * dn) - (α - ε₂) * (qt_n * dn) * D0 * (den / den) := by ring
        _ = qt * (Dn * d0) - (α - ε₂) * (qt_n * dn) * D0 * 1 := by rw [hden_poly, div_self hb]
        _ = (qt * d0) * Dn - (α - ε₂) * (qt_n * dn) * D0 := by ring
        _ = _ := by rw [hqa, hqna]
    rw [hL2, hR2]
    dsimp only [d0, D0, Dn]
    ring
  have hden_ne : den * D0 * dn ≠ 0 := mul_ne_zero (mul_ne_zero hb hD0) hdn
  exact ⟨mul_right_cancel₀ hden_ne h1, mul_right_cancel₀ hden_ne h2⟩

/-- The two-soliton pair `\eqref{eq:sol-6}` satisfies the auto-Bäcklund transformation
`\eqref{BT-1}` from the first one-soliton solution `(p̃, q̃)` with parameter `ε₂`
(Subsection 4.2, lines 484-488). -/
theorem ayTwoSoliton_isBacklund1_right (α β ε₁ c₁ ε₂ c₂ : 𝕜)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαε₁ : α ≠ ε₁) (hβε₁ : β ≠ ε₁)
    (hαε₂ : α ≠ ε₂) (hβε₂ : β ≠ ε₂)
    (hd1 : ∀ n m : ℤ, ayOneSolitonDenom α β ε₁ c₁ (n, m) ≠ 0)
    (hd12 : ∀ n m : ℤ, ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ (n, m) ≠ 0)
    (hnd : IsAYBacklund1Nondeg (ayOneSolitonQ α β ε₁ c₁) (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂)) :
    IsAYBacklund1 α β ε₂ (ayOneSolitonP α β ε₁ c₁) (ayOneSolitonQ α β ε₁ c₁)
      (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂) (ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂) := by
  have hαε₁' : α - ε₁ ≠ 0 := sub_ne_zero.mpr hαε₁
  have hβε₁' : β - ε₁ ≠ 0 := sub_ne_zero.mpr hβε₁
  have hαε₂' : α - ε₂ ≠ 0 := sub_ne_zero.mpr hαε₂
  have hβε₂' : β - ε₂ ≠ 0 := sub_ne_zero.mpr hβε₂
  refine ⟨hnd, fun n m ↦ ?_, fun n m ↦ ?_⟩
  · have d0 := hd1 n m
    have dn := hd1 (n + 1) m
    have D0 := hd12 n m
    have Dn := hd12 (n + 1) m
    have hb := (hnd n m).1
    simp only [ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom, ayTwoSolitonP, ayTwoSolitonQ,
      ayTwoSolitonDenom, ayDelta0, ayDelta1] at d0 dn D0 Dn hb ⊢
    simp only [zpow_add₀ hα, zpow_one, zpow_add₀ hαε₁', zpow_add₀ hαε₂'] at hb dn Dn ⊢
    have d0' : c₁ * ε₁ * (α ^ n * β ^ m) - (α - ε₁) ^ n * (β - ε₁) ^ m ≠ 0 := by
      simpa only [mul_assoc] using d0
    have dn' : c₁ * ε₁ * (α * (α ^ n * β ^ m)) - (α - ε₁) * ((α - ε₁) ^ n * (β - ε₁) ^ m) ≠ 0 := by
      convert dn using 1; ring
    have D0' :
        c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α ^ n * β ^ m) -
          c₁ * ε₁ ^ 2 * ((α - ε₂) ^ n * (β - ε₂) ^ m) +
          c₂ * ε₂ ^ 2 * ((α - ε₁) ^ n * (β - ε₁) ^ m) ≠ 0 := D0
    have Dn' :
        c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α * (α ^ n * β ^ m)) -
          c₁ * ε₁ ^ 2 * ((α - ε₂) * ((α - ε₂) ^ n * (β - ε₂) ^ m)) +
          c₂ * ε₂ ^ 2 * ((α - ε₁) * ((α - ε₁) ^ n * (β - ε₁) ^ m)) ≠ 0 := by
      convert Dn using 1; ring
    have hs := ayTwoSoliton_step_poly α ε₁ c₁ ε₂ c₂
      (α ^ n * β ^ m) ((α - ε₁) ^ n * (β - ε₁) ^ m) ((α - ε₂) ^ n * (β - ε₂) ^ m)
      d0' dn' D0' Dn'
    convert hs (by convert hb using 1; ring) using 2 <;> ring
  · have d0 := hd1 n m
    have dm := hd1 n (m + 1)
    have D0 := hd12 n m
    have Dm := hd12 n (m + 1)
    have hb := (hnd n m).2
    simp only [ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom, ayTwoSolitonP, ayTwoSolitonQ,
      ayTwoSolitonDenom, ayDelta0, ayDelta1] at d0 dm D0 Dm hb ⊢
    simp only [zpow_add₀ hβ, zpow_one, zpow_add₀ (sub_ne_zero.mpr hβε₁),
      zpow_add₀ (sub_ne_zero.mpr hβε₂)] at hb dm Dm ⊢
    have d0' : c₁ * ε₁ * (α ^ n * β ^ m) - (α - ε₁) ^ n * (β - ε₁) ^ m ≠ 0 := by
      simpa only [mul_assoc] using d0
    have dm' : c₁ * ε₁ * (β * (α ^ n * β ^ m)) - (β - ε₁) * ((α - ε₁) ^ n * (β - ε₁) ^ m) ≠ 0 := by
      convert dm using 1; ring
    have D0' :
        c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (α ^ n * β ^ m) -
          c₁ * ε₁ ^ 2 * ((α - ε₂) ^ n * (β - ε₂) ^ m) +
          c₂ * ε₂ ^ 2 * ((α - ε₁) ^ n * (β - ε₁) ^ m) ≠ 0 := D0
    have Dm' :
        c₁ * c₂ * ε₁ * ε₂ * (ε₁ - ε₂) * (β * (α ^ n * β ^ m)) -
          c₁ * ε₁ ^ 2 * ((β - ε₂) * ((α - ε₂) ^ n * (β - ε₂) ^ m)) +
          c₂ * ε₂ ^ 2 * ((β - ε₁) * ((α - ε₁) ^ n * (β - ε₁) ^ m)) ≠ 0 := by
      convert Dm using 1; ring
    have hs := ayTwoSoliton_step_poly β ε₁ c₁ ε₂ c₂
      (α ^ n * β ^ m) ((α - ε₁) ^ n * (β - ε₁) ^ m) ((α - ε₂) ^ n * (β - ε₂) ^ m)
      d0' dm' D0' Dm'
    convert hs (by convert hb using 1; ring) using 2 <;> ring

/-- Symmetry of the two-soliton formulas `\eqref{eq:sol-6}` under interchanging
`(ε₁, c₁) ↔ (ε₂, c₂)` (Subsection 4.2, line 484). -/
theorem ayTwoSoliton_swap_params (α β ε₁ c₁ ε₂ c₂ : 𝕜) (x : ℤ × ℤ) :
    ayTwoSolitonP α β ε₂ c₂ ε₁ c₁ x = ayTwoSolitonP α β ε₁ c₁ ε₂ c₂ x ∧
    ayTwoSolitonQ α β ε₂ c₂ ε₁ c₁ x = ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂ x := by
  have hden :
      ayTwoSolitonDenom α β ε₂ c₂ ε₁ c₁ x = -ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ x := by
    simp only [ayTwoSolitonDenom]; ring
  refine ⟨?_, ?_⟩
  · simp only [ayTwoSolitonP, hden]
    rw [div_neg, ← neg_div]
    congr 1
    ring
  · simp only [ayTwoSolitonQ, hden]
    rw [div_neg, ← neg_div]
    congr 1
    ring

/-- The two-soliton pair `\eqref{eq:sol-6}` also satisfies the auto-Bäcklund transformation
`\eqref{BT-1}` from the second one-soliton solution `(p̂, q̂)` with parameter `ε₁`
(Subsection 4.2, line 484). -/
theorem ayTwoSoliton_isBacklund1_left (α β ε₁ c₁ ε₂ c₂ : 𝕜)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαε₁ : α ≠ ε₁) (hβε₁ : β ≠ ε₁)
    (hαε₂ : α ≠ ε₂) (hβε₂ : β ≠ ε₂)
    (hd2 : ∀ n m : ℤ, ayOneSolitonDenom α β ε₂ c₂ (n, m) ≠ 0)
    (hd12 : ∀ n m : ℤ, ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ (n, m) ≠ 0)
    (hnd : IsAYBacklund1Nondeg (ayOneSolitonQ α β ε₂ c₂) (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂)) :
    IsAYBacklund1 α β ε₁ (ayOneSolitonP α β ε₂ c₂) (ayOneSolitonQ α β ε₂ c₂)
      (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂) (ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂) := by
  have hd12' : ∀ n m : ℤ, ayTwoSolitonDenom α β ε₂ c₂ ε₁ c₁ (n, m) ≠ 0 := by
    intro n m
    have hden :
        ayTwoSolitonDenom α β ε₂ c₂ ε₁ c₁ (n, m) = -ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ (n, m) := by
      simp only [ayTwoSolitonDenom]; ring
    rw [hden]
    exact neg_ne_zero.mpr (hd12 n m)
  have hnd' : IsAYBacklund1Nondeg (ayOneSolitonQ α β ε₂ c₂) (ayTwoSolitonP α β ε₂ c₂ ε₁ c₁) := by
    intro n m
    rw [(ayTwoSoliton_swap_params α β ε₁ c₁ ε₂ c₂ (n, m)).1]
    exact hnd n m
  have hBT := ayTwoSoliton_isBacklund1_right α β ε₂ c₂ ε₁ c₁ hα hβ
    hαε₂ hβε₂ hαε₁ hβε₁ hd2 hd12' hnd'
  have hP : ayTwoSolitonP α β ε₂ c₂ ε₁ c₁ = ayTwoSolitonP α β ε₁ c₁ ε₂ c₂ :=
    funext fun x ↦ (ayTwoSoliton_swap_params α β ε₁ c₁ ε₂ c₂ x).1
  have hQ : ayTwoSolitonQ α β ε₂ c₂ ε₁ c₁ = ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂ :=
    funext fun x ↦ (ayTwoSoliton_swap_params α β ε₁ c₁ ε₂ c₂ x).2
  rwa [hP, hQ] at hBT

/-- The four-parameter two-soliton family `\eqref{eq:sol-6}` solves the Adler-Yamilov system
`\eqref{Adler-Yamilov}` (Subsection 4.2, lines 480-490). -/
theorem ayTwoSoliton_isSolution (α β ε₁ c₁ ε₂ c₂ : 𝕜) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαε₁ : α ≠ ε₁) (hβε₁ : β ≠ ε₁) (hαε₂ : α ≠ ε₂) (hβε₂ : β ≠ ε₂)
    (hd1 : ∀ n m : ℤ, ayOneSolitonDenom α β ε₁ c₁ (n, m) ≠ 0)
    (hnd1 : IsAdlerYamilovNondeg (ayOneSolitonP α β ε₁ c₁) (ayOneSolitonQ α β ε₁ c₁))
    (hd12 : ∀ n m : ℤ, ayTwoSolitonDenom α β ε₁ c₁ ε₂ c₂ (n, m) ≠ 0)
    (hndB : IsAYBacklund1Nondeg (ayOneSolitonQ α β ε₁ c₁) (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂))
    (hnd12 : IsAdlerYamilovNondeg (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂)
      (ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂)) :
    IsAdlerYamilovSolution α β (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂)
      (ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂) :=
  isAdlerYamilovSolution_of_backlund1 α β ε₂
    (ayOneSolitonP α β ε₁ c₁) (ayOneSolitonQ α β ε₁ c₁)
    (ayTwoSolitonP α β ε₁ c₁ ε₂ c₂) (ayTwoSolitonQ α β ε₁ c₁ ε₂ c₂)
    (ayOneSoliton_isSolution α β ε₁ c₁ hα hβ hαε₁ hβε₁ hd1 hnd1)
    (ayTwoSoliton_isBacklund1_right α β ε₁ c₁ ε₂ c₂ hα hβ
      hαε₁ hβε₁ hαε₂ hβε₂ hd1 hd12 hndB)
    hnd12

private theorem one_add_div_mul_div_ne_zero {a b c d : ℝ}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : b * d + a * c ≠ 0) :
    1 + a / b * (c / d) ≠ 0 := by
  have heq : 1 + a / b * (c / d) = (b * d + a * c) / (b * d) := by
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    calc
      (1 + a / b * (c / d)) * (b * d)
        = b * d + (a / b * b) * (c / d * d) := by ring
      _ = b * d + a * c := by rw [div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hd]
      _ = (b * d + a * c) / (b * d) * (b * d) :=
          (div_mul_cancel₀ _ (mul_ne_zero hb hd)).symm
  rw [heq]
  exact div_ne_zero h (mul_ne_zero hb hd)

private theorem ayOneSoliton_fig1_denom_neg (n m : ℤ) :
    ayOneSolitonDenom (8 : ℝ) 4 1 (-2) (n, m) < 0 := by
  simp only [ayOneSolitonDenom]
  norm_num
  have h1 : (0 : ℝ) < (8 : ℝ) ^ n * (4 : ℝ) ^ m :=
    mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
  have h2 : (0 : ℝ) < (7 : ℝ) ^ n * (3 : ℝ) ^ m :=
    mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
  linarith

/-- Non-vacuity and global regularity on `ℝ` for the Figure `\ref{fig:kink}` parameter values
`α = 8, β = 4, ε = 1, c = -2` (Subsection 4.2, line 436): the denominator
`-2 · 8ⁿ · 4ᵐ - 7ⁿ · 3ᵐ` is strictly negative at every lattice site `(n, m) ∈ ℤ × ℤ`, and the
resulting one-soliton pair `(p̃, q̃)` is an everywhere-defined real solution of
`\eqref{Adler-Yamilov}`. -/
theorem ayOneSoliton_fig1_isSolution :
    IsAdlerYamilovSolution (8 : ℝ) 4
      (ayOneSolitonP (8 : ℝ) 4 1 (-2)) (ayOneSolitonQ (8 : ℝ) 4 1 (-2)) := by
  have hden : ∀ n m : ℤ, ayOneSolitonDenom (8 : ℝ) 4 1 (-2) (n, m) ≠ 0 :=
    fun n m ↦ ne_of_lt (ayOneSoliton_fig1_denom_neg n m)
  have hnd : IsAdlerYamilovNondeg
      (ayOneSolitonP (8 : ℝ) 4 1 (-2)) (ayOneSolitonQ (8 : ℝ) 4 1 (-2)) := by
    intro n m
    simp only [ayOneSolitonP, ayOneSolitonQ, ayOneSolitonDenom]
    norm_num
    rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    set A := (8 : ℝ) ^ n * (4 : ℝ) ^ m
    set B := (7 : ℝ) ^ n * (3 : ℝ) ^ m
    have hA : 0 < A := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hB : 0 < B := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hD0 : -(2 * A + B) < 0 := by linarith
    have hD1 : -(64 * A + 21 * B) < 0 := by linarith
    apply one_add_div_mul_div_ne_zero
    · convert ne_of_lt hD0 using 1; dsimp only [A, B]; ring
    · convert ne_of_lt hD1 using 1; dsimp only [A, B]; ring
    · have hpos : 0 < (2 * A + B) * (64 * A + 21 * B) - 2 * A * B := by nlinarith
      convert ne_of_gt hpos using 1; dsimp only [A, B]; ring
  exact ayOneSoliton_isSolution (8 : ℝ) 4 1 (-2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hden hnd

private theorem ayTwoSoliton_fig2_denom_pos (n m : ℤ) :
    (0 : ℝ) < 96 * ((8 : ℝ) ^ n * (4 : ℝ) ^ m) + 2 * (5 : ℝ) ^ n +
      72 * ((7 : ℝ) ^ n * (3 : ℝ) ^ m) := by
  have h1 : (0 : ℝ) < (8 : ℝ) ^ n * (4 : ℝ) ^ m :=
    mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
  have h2 : (0 : ℝ) < (5 : ℝ) ^ n := zpow_pos (by norm_num) n
  have h3 : (0 : ℝ) < (7 : ℝ) ^ n * (3 : ℝ) ^ m :=
    mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
  linarith

/-- Non-vacuity and global regularity on `ℝ` for the Figure `\ref{fig:2sol}` parameter values
`α = 8, β = 4, ε₁ = 1, c₁ = -2, ε₂ = 3, c₂ = 8` (Subsection 4.2, line 469): all denominators are
strictly nonvanishing on `ℤ × ℤ`, and `\eqref{eq:sol-6}` yields an everywhere-defined real
two-soliton solution of `\eqref{Adler-Yamilov}`. -/
theorem ayTwoSoliton_fig2_isSolution :
    IsAdlerYamilovSolution (8 : ℝ) 4
      (ayTwoSolitonP (8 : ℝ) 4 1 (-2) 3 8) (ayTwoSolitonQ (8 : ℝ) 4 1 (-2) 3 8) := by
  have hden1 : ∀ n m : ℤ, ayOneSolitonDenom (8 : ℝ) 4 1 (-2) (n, m) ≠ 0 :=
    fun n m ↦ ne_of_lt (ayOneSoliton_fig1_denom_neg n m)
  have hnd1 : IsAdlerYamilovNondeg
      (ayOneSolitonP (8 : ℝ) 4 1 (-2)) (ayOneSolitonQ (8 : ℝ) 4 1 (-2)) :=
    ayOneSoliton_fig1_isSolution.1
  have hden12_eq : ∀ n m : ℤ,
      ayTwoSolitonDenom (8 : ℝ) 4 1 (-2) 3 8 (n, m) =
        96 * ((8 : ℝ) ^ n * (4 : ℝ) ^ m) + 2 * (5 : ℝ) ^ n +
          72 * ((7 : ℝ) ^ n * (3 : ℝ) ^ m) := by
    intro n m
    simp only [ayTwoSolitonDenom, ayDelta0, ayDelta1]
    norm_num
  have hden12 : ∀ n m : ℤ, ayTwoSolitonDenom (8 : ℝ) 4 1 (-2) 3 8 (n, m) ≠ 0 := by
    intro n m
    rw [hden12_eq]
    exact ne_of_gt (ayTwoSoliton_fig2_denom_pos n m)
  have hndB : IsAYBacklund1Nondeg
      (ayOneSolitonQ (8 : ℝ) 4 1 (-2)) (ayTwoSolitonP (8 : ℝ) 4 1 (-2) 3 8) := by
    intro n m
    simp only [ayOneSolitonQ, ayTwoSolitonP, ayTwoSolitonDenom, ayDelta0, ayDelta1,
      ayOneSolitonDenom]
    norm_num
    set A := (8 : ℝ) ^ n * (4 : ℝ) ^ m
    set B := (5 : ℝ) ^ n
    set C := (7 : ℝ) ^ n * (3 : ℝ) ^ m
    have hA : 0 < A := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hB : 0 < B := zpow_pos (by norm_num) n
    have hC : 0 < C := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hD0_pos : 0 < 96 * A + 2 * B + 72 * C := by linarith
    refine ⟨?_, ?_⟩
    · rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one,
        zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), zpow_one]
      have hn_neg : -(16 * A + 7 * C) < 0 := by linarith
      apply one_add_div_mul_div_ne_zero
      · exact ne_of_gt hD0_pos
      · convert ne_of_lt hn_neg using 1; dsimp only [A, C]; ring
      · have hpos : 0 < (96 * A + 2 * B + 72 * C) * (16 * A + 7 * C) -
            (12 * A * B + 48 * A * C + 4 * B * C) := by nlinarith
        have hneg : -((96 * A + 2 * B + 72 * C) * (16 * A + 7 * C) -
            (12 * A * B + 48 * A * C + 4 * B * C)) < 0 := by linarith
        convert ne_of_lt hneg using 1; dsimp only [A, B, C]; ring
    · rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one,
        zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
      have hm_neg : -(8 * A + 3 * C) < 0 := by linarith
      apply one_add_div_mul_div_ne_zero
      · exact ne_of_gt hD0_pos
      · convert ne_of_lt hm_neg using 1; dsimp only [A, C]; ring
      · have hpos : 0 < (96 * A + 2 * B + 72 * C) * (8 * A + 3 * C) -
            (12 * A * B + 48 * A * C + 4 * B * C) := by nlinarith
        have hneg : -((96 * A + 2 * B + 72 * C) * (8 * A + 3 * C) -
            (12 * A * B + 48 * A * C + 4 * B * C)) < 0 := by linarith
        convert ne_of_lt hneg using 1; dsimp only [A, B, C]; ring
  have hnd12 : IsAdlerYamilovNondeg
      (ayTwoSolitonP (8 : ℝ) 4 1 (-2) 3 8) (ayTwoSolitonQ (8 : ℝ) 4 1 (-2) 3 8) := by
    intro n m
    simp only [ayTwoSolitonP, ayTwoSolitonQ, ayTwoSolitonDenom, ayDelta0, ayDelta1]
    norm_num
    rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (5 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    set A := (8 : ℝ) ^ n * (4 : ℝ) ^ m
    set B := (5 : ℝ) ^ n
    set C := (7 : ℝ) ^ n * (3 : ℝ) ^ m
    have hA : 0 < A := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hB : 0 < B := zpow_pos (by norm_num) n
    have hC : 0 < C := mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)
    have hD0_pos : 0 < 96 * A + 2 * B + 72 * C := by linarith
    have hD11_pos : 0 < 3072 * A + 10 * B + 1512 * C := by linarith
    apply one_add_div_mul_div_ne_zero
    · exact ne_of_gt hD0_pos
    · convert ne_of_gt hD11_pos using 1; dsimp only [A, B, C]; ring
    · have hpos_num : (0 : ℝ) <
          (96 * A + 2 * B + 72 * C) * (3072 * A + 10 * B + 1512 * C) -
            (1728 * A * B + 6912 * A * C + 576 * B * C) := by nlinarith
      convert ne_of_gt hpos_num using 1; dsimp only [A, B, C]; ring
  exact ayTwoSoliton_isSolution (8 : ℝ) 4 1 (-2) 3 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hden1 hnd1 hden12 hndB hnd12

end OneAndTwoSolitons

end Papers.arxiv_2109_10372
