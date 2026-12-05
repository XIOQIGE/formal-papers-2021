module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.FirstOrderSolvability
public import Papers.arxiv_2107_10530.Equivalence
public import PaperLib.Analysis.ODE.SingularFirstOrder.Estimates

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Characteristic Slopes and Profile Regularity at `α` for `α ≥ γ`

Characteristic roots `charRootAlphaPlus` (`s_+(c)`) and `charRootAlphaMinus` (`s_-(c)`), the
extended-real degenerate-slope bracket `degenSlopeVal` (`[Q]_{-∞}`), one-sided extended-real
profile-slope and mean-value bridges, and the regularity classification of wavefront profiles at
level `α` in the cases `γ < α` and `α = γ` for Diego Berti, Andrea Corli, and Luisa Malaguti,
*Diffusion-convection reaction equations with sign-changing diffusivity and bistable reaction
term* (`arXiv:2107.10530v1`, Appendix A). All declarations are proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Characteristic roots and degenerate-slope bracket**: `charRootAlphaPlus`,
  `charRootAlphaMinus`, `degenSlopeVal`, Vieta/quotient identities, and strict ordering
  `degenSlopeVal_lt_coe_div_charRootAlphaPlus`.
* **Extended-real one-sided slope and flux-ratio bridges**: `tendsto_ereal_slope_nhdsGT_coe_iff`,
  `tendsto_ereal_slope_nhdsLT_coe_iff`, `tendsto_ereal_slope_nhdsGT_bot_iff`,
  `tendsto_ereal_slope_nhdsLT_bot_iff`, `not_differentiableAt_of_ereal_slopes_ne`,
  `isSharpTWAt_of_not_differentiableAt_alpha`, `wavefront_right_slope_of_flux_ratio`,
  `wavefront_left_slope_of_flux_ratio`, `tendsto_flux_div_D_degenSlopeVal_of_pos`.
* **Regularity at `α` when `γ < α` and `α = γ`**: `prop_reg_alpha_gt`, `alphaPlateauLeft`,
  `alphaPlateauRight`, `alphaPlateau_bounds`, `leftBranch_tendsto_div_sub_of_le`,
  `prop_reg_alpha_eq`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Appendix A (`L1882–1929`, `` parts `(a)` and `(b)`,
  ``): `charRootAlphaPlus`, `charRootAlphaMinus`, `degenSlopeVal`,
  `alphaPlateauLeft`, `alphaPlateauRight`, `prop_reg_alpha_gt`, `prop_reg_alpha_eq`.

## Formalization Notes

In `L1885`, the printed formula `2 s_±(c) := h(α) ± c - √((h(α) - c)^2 - 4 D'(α) g(α))` places
`±` on `c` instead of on the radical; the roots of `s^2 - (h(α) - c) s + D'(α) g(α) = 0` with
`s_-(c) ≤ s_+(c)` are `((h(α) - c) ± √((h(α) - c)^2 - 4 D'(α) g(α))) / 2`, formalized here as
`charRootAlphaPlus` and `charRootAlphaMinus` (see `README.md#formalization-notes` and the
counterexample in `Appendix.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_10530

/-! ### 1. Characteristic Roots `s_±(c)` and Degenerate-Slope Bracket `[Q]_{-∞}` -/

section CharacteristicRoots

/-- Repaired larger characteristic root
`s_+(c) = ((h(α) - c) + √((h(α) - c)^2 - 4 D'(α) g(α))) / 2` at the degeneracy point `α`. -/
def charRootAlphaPlus (f D g : ℝ → ℝ) (α c : ℝ) : ℝ :=
  ((derivWithin f (Icc 0 1) α - c) +
    Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2

theorem charRootAlphaPlus_def (f D g : ℝ → ℝ) (α : ℝ) :
    charRootAlphaPlus f D g α = fun c ↦
      ((derivWithin f (Icc 0 1) α - c) +
        Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2 := by rfl

@[simp, grind =]
theorem charRootAlphaPlus_apply (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaPlus f D g α c =
      ((derivWithin f (Icc 0 1) α - c) +
        Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2 := by rfl

/-- Repaired smaller characteristic root
`s_-(c) = ((h(α) - c) - √((h(α) - c)^2 - 4 D'(α) g(α))) / 2` at the degeneracy point `α`. -/
def charRootAlphaMinus (f D g : ℝ → ℝ) (α c : ℝ) : ℝ :=
  ((derivWithin f (Icc 0 1) α - c) -
    Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2

theorem charRootAlphaMinus_def (f D g : ℝ → ℝ) (α : ℝ) :
    charRootAlphaMinus f D g α = fun c ↦
      ((derivWithin f (Icc 0 1) α - c) -
        Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2 := by rfl

@[simp, grind =]
theorem charRootAlphaMinus_apply (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaMinus f D g α c =
      ((derivWithin f (Icc 0 1) α - c) -
        Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2 := by rfl

/-- Extended-real degenerate-slope bracket `[Q]_{-∞}`, equal to `(Q : EReal)` when `deriv D α < 0`
and `⊥` (`-∞`) otherwise (in particular when `deriv D α = 0` under standing hypothesis `(D)`). -/
def degenSlopeVal (D : ℝ → ℝ) (α Q : ℝ) : EReal :=
  if deriv D α < 0 then (Q : EReal) else ⊥

theorem degenSlopeVal_def (D : ℝ → ℝ) (α : ℝ) :
    degenSlopeVal D α = fun Q : ℝ ↦ if deriv D α < 0 then (Q : EReal) else ⊥ := by rfl

@[simp, grind =]
theorem degenSlopeVal_apply (D : ℝ → ℝ) (α Q : ℝ) :
    degenSlopeVal D α Q = if deriv D α < 0 then (Q : EReal) else ⊥ := by rfl

theorem degenSlopeVal_of_lt {D : ℝ → ℝ} {α : ℝ} (h : deriv D α < 0) (Q : ℝ) :
    degenSlopeVal D α Q = (Q : EReal) := by simp [h]

theorem degenSlopeVal_of_nonneg {D : ℝ → ℝ} {α : ℝ} (h : 0 ≤ deriv D α) (Q : ℝ) :
    degenSlopeVal D α Q = ⊥ := by simp [not_lt.mpr h]

theorem degenSlopeVal_of_eq_zero {D : ℝ → ℝ} {α : ℝ} (h : deriv D α = 0) (Q : ℝ) :
    degenSlopeVal D α Q = ⊥ := by simp [h]

/-- Identification of `charRootAlphaPlus` with `ODE.charSlopePlus`. -/
theorem charRootAlphaPlus_eq_charSlopePlus (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaPlus f D g α c =
      ODE.charSlopePlus (-derivWithin f (Icc 0 1) α) (deriv D α * g α) (-c) := by
  rw [charRootAlphaPlus_apply, ODE.charSlopePlus_apply]
  congr 2; · ring
  congr 1; ring

/-- Identification of `charRootAlphaMinus` with `ODE.charSlopeMinus`. -/
theorem charRootAlphaMinus_eq_charSlopeMinus (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaMinus f D g α c =
      ODE.charSlopeMinus (-derivWithin f (Icc 0 1) α) (deriv D α * g α) (-c) := by
  rw [charRootAlphaMinus_apply, ODE.charSlopeMinus_apply]
  congr 2; · ring
  congr 1; ring

/-- Vieta sum identity `s_+(c) + s_-(c) = h(α) - c`. -/
theorem charRootAlphaPlus_add_charRootAlphaMinus (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaPlus f D g α c + charRootAlphaMinus f D g α c =
      derivWithin f (Icc 0 1) α - c := by
  rw [charRootAlphaPlus_apply, charRootAlphaMinus_apply]; ring

/-- Vieta product identity `s_+(c) * s_-(c) = D'(α) * g(α)` when the discriminant is nonnegative. -/
theorem charRootAlphaPlus_mul_charRootAlphaMinus {f D g : ℝ → ℝ} {α c : ℝ}
    (hdisc : 4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2) :
    charRootAlphaPlus f D g α c * charRootAlphaMinus f D g α c = deriv D α * g α := by
  rw [charRootAlphaPlus_eq_charSlopePlus, charRootAlphaMinus_eq_charSlopeMinus]
  exact ODE.charSlopePlus_mul_charSlopeMinus (by linarith)

/-- Ordering `s_-(c) ≤ s_+(c)`. -/
theorem charRootAlphaMinus_le_charRootAlphaPlus (f D g : ℝ → ℝ) (α c : ℝ) :
    charRootAlphaMinus f D g α c ≤ charRootAlphaPlus f D g α c := by
  rw [charRootAlphaPlus_eq_charSlopePlus, charRootAlphaMinus_eq_charSlopeMinus]
  exact ODE.charSlopeMinus_le_charSlopePlus _ _ _

/-- Strict ordering `s_-(c) < s_+(c)` under positive discriminant. -/
theorem charRootAlphaMinus_lt_charRootAlphaPlus_of_lt {f D g : ℝ → ℝ} {α c : ℝ}
    (hdisc : 4 * deriv D α * g α < (derivWithin f (Icc 0 1) α - c) ^ 2) :
    charRootAlphaMinus f D g α c < charRootAlphaPlus f D g α c := by
  rw [charRootAlphaPlus_eq_charSlopePlus, charRootAlphaMinus_eq_charSlopeMinus]
  exact ODE.charSlopeMinus_lt_charSlopePlus_of_lt (by linarith)

/-- In the saddle regime `D'(α) < 0` and `0 < g(α)` (`γ < α`), `s_-(c) < 0 < s_+(c)` and
`s_+(c) / D'(α) = g(α) / s_-(c)`. -/
theorem charRootAlpha_saddle_pos_neg_and_div {f D g : ℝ → ℝ} {α c : ℝ}
    (hd : deriv D α < 0) (hg : 0 < g α) :
    charRootAlphaMinus f D g α c < 0 ∧ 0 < charRootAlphaPlus f D g α c ∧
      charRootAlphaPlus f D g α c / deriv D α = g α / charRootAlphaMinus f D g α c := by
  let Δ := derivWithin f (Icc 0 1) α - c
  have hprod_neg : deriv D α * g α < 0 := mul_neg_of_neg_of_pos hd hg
  have hsq_lt : Δ ^ 2 < Δ ^ 2 - 4 * deriv D α * g α := by linarith
  have habs_lt : |Δ| < Real.sqrt (Δ ^ 2 - 4 * deriv D α * g α) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Δ) hsq_lt
  have hminus : charRootAlphaMinus f D g α c < 0 := by
    rw [charRootAlphaMinus_apply]; linarith [le_abs_self Δ]
  have hplus : 0 < charRootAlphaPlus f D g α c := by
    rw [charRootAlphaPlus_apply]; linarith [neg_le_abs Δ]
  have hvieta := charRootAlphaPlus_mul_charRootAlphaMinus (f := f) (D := D) (g := g) (α := α)
    (c := c) (by linarith [sq_nonneg Δ])
  refine ⟨hminus, hplus, ?_⟩
  rw [div_eq_div_iff hd.ne hminus.ne]
  linarith

/-- In the nodal regime `D'(α) < 0`, `g(α) < 0` (`α < γ`), and `2 √(D'(α) g(α)) ≤ h(α) - c`,
both characteristic roots are strictly positive and satisfy
`s_+(c) / D'(α) = g(α) / s_-(c)` and `s_-(c) / D'(α) = g(α) / s_+(c)`. -/
theorem charRootAlpha_nodal_pos_and_div {f D g : ℝ → ℝ} {α c : ℝ}
    (hd : deriv D α < 0) (hg : g α < 0)
    (h2 : 2 * Real.sqrt (deriv D α * g α) ≤ derivWithin f (Icc 0 1) α - c) :
    0 < charRootAlphaMinus f D g α c ∧ 0 < charRootAlphaPlus f D g α c ∧
      charRootAlphaPlus f D g α c / deriv D α = g α / charRootAlphaMinus f D g α c ∧
      charRootAlphaMinus f D g α c / deriv D α = g α / charRootAlphaPlus f D g α c := by
  have ha_pos : 0 < deriv D α * g α := mul_pos_of_neg_of_neg hd hg
  have hdisc : 4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2 := by
    have hsq : (2 * Real.sqrt (deriv D α * g α)) ^ 2 ≤ (derivWithin f (Icc 0 1) α - c) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (deriv D α * g α)]
    rwa [mul_pow, Real.sq_sqrt ha_pos.le,
      show (2 : ℝ) ^ 2 * (deriv D α * g α) = 4 * deriv D α * g α by ring] at hsq
  have hnn : 0 ≤ charRootAlphaMinus f D g α c := by
    rw [charRootAlphaMinus_eq_charSlopeMinus]
    exact ODE.charSlopeMinus_nonneg ha_pos.le (by linarith)
  have hvieta := charRootAlphaPlus_mul_charRootAlphaMinus hdisc
  have hm_ne : charRootAlphaMinus f D g α c ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hvieta; exact ha_pos.ne hvieta
  have hm_pos : 0 < charRootAlphaMinus f D g α c := lt_of_le_of_ne hnn hm_ne.symm
  have hp_pos : 0 < charRootAlphaPlus f D g α c :=
    hm_pos.trans_le (charRootAlphaMinus_le_charRootAlphaPlus f D g α c)
  refine ⟨hm_pos, hp_pos, ?_, ?_⟩
  · rw [div_eq_div_iff hd.ne hm_pos.ne']; linarith
  · rw [div_eq_div_iff hd.ne hp_pos.ne']; linarith

/-- Strict slope separation `[g(α) / s_-(c)]_{-∞} < g(α) / s_+(c)` when `g(α) < 0`, `D'(α) ≤ 0`,
`0 ≤ h(α) - c`, and `4 D'(α) g(α) < (h(α) - c)^2`. -/
theorem degenSlopeVal_lt_coe_div_charRootAlphaPlus {f D g : ℝ → ℝ} {α c : ℝ}
    (hd : deriv D α ≤ 0) (hg : g α < 0) (hc : 0 ≤ derivWithin f (Icc 0 1) α - c)
    (hdisc : 4 * deriv D α * g α < (derivWithin f (Icc 0 1) α - c) ^ 2) :
    degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) <
      ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal) := by
  rcases lt_or_eq_of_le hd with hd_lt | hd_eq
  · rw [degenSlopeVal_of_lt hd_lt, EReal.coe_lt_coe_iff]
    have ha_pos : 0 < deriv D α * g α := mul_pos_of_neg_of_neg hd_lt hg
    have h2 : 2 * Real.sqrt (deriv D α * g α) ≤ derivWithin f (Icc 0 1) α - c := by
      by_contra hlt; push Not at hlt
      have hsq : (derivWithin f (Icc 0 1) α - c) ^ 2 < (2 * Real.sqrt (deriv D α * g α)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (deriv D α * g α)]
      rw [mul_pow, Real.sq_sqrt ha_pos.le] at hsq; linarith
    obtain ⟨hm_pos, hp_pos, _, _⟩ := charRootAlpha_nodal_pos_and_div hd_lt hg h2
    have hsep := charRootAlphaMinus_lt_charRootAlphaPlus_of_lt hdisc
    have hinv : (charRootAlphaPlus f D g α c)⁻¹ < (charRootAlphaMinus f D g α c)⁻¹ :=
      inv_strictAnti₀ hm_pos hsep
    simpa [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv hg
  · rw [degenSlopeVal_of_eq_zero hd_eq]
    exact EReal.bot_lt_coe _

end CharacteristicRoots

/-! ### 2. One-Sided `EReal` Slope Limits, Sharpness, and Mean-Value Flux-Ratio Bridges -/

section SlopeBridges

/-- Coercion bridge between `ℝ` convergence and `EReal` convergence to `(m : EReal)`. -/
theorem tendsto_coe_ereal_iff_nhds {ι : Type*} {l : Filter ι} {F : ι → ℝ} {m : ℝ} :
    Tendsto (fun x ↦ (F x : EReal)) l (𝓝 (m : EReal)) ↔ Tendsto F l (𝓝 m) := by
  refine ⟨fun h ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    fun h ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [h.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))] with x hx
    exact EReal.coe_lt_coe_iff.mp hx
  · filter_upwards [h.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))] with x hx
    exact EReal.coe_lt_coe_iff.mp hx
  · induction a using EReal.rec with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe a₀ =>
      exact (h.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp ha))).mono
        fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx
  · induction b using EReal.rec with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe b₀ =>
      exact (h.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hb))).mono
        fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx

/-- Coercion bridge between `atBot` divergence in `ℝ` and `EReal` convergence to `⊥`. -/
theorem tendsto_coe_ereal_iff_atBot {ι : Type*} {l : Filter ι} {F : ι → ℝ} :
    Tendsto (fun x ↦ (F x : EReal)) l (𝓝 (⊥ : EReal)) ↔ Tendsto F l atBot := by
  refine ⟨fun h ↦ tendsto_atBot.2 fun b ↦ ?_, fun h ↦ EReal.tendsto_coe_atBot.comp h⟩
  filter_upwards [h.eventually (Iio_mem_nhds (EReal.bot_lt_coe b))] with x hx
  exact (EReal.coe_lt_coe_iff.mp hx).le

/-- Finite right-hand `EReal` profile slope `(m : EReal)` is equivalent to
`HasDerivWithinAt φ m (Ici ξ₀) ξ₀`. -/
theorem tendsto_ereal_slope_nhdsGT_coe_iff {φ : ℝ → ℝ} {ξ₀ m : ℝ} :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 (m : EReal)) ↔
      HasDerivWithinAt φ m (Ici ξ₀) ξ₀ := by
  rw [tendsto_coe_ereal_iff_nhds, hasDerivWithinAt_iff_tendsto_slope,
    show Ici ξ₀ \ {ξ₀} = Ioi ξ₀ by
      ext x; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩]
  exact Filter.tendsto_congr fun _ ↦ by simp [slope_def_field]

/-- Finite left-hand `EReal` profile slope `(m : EReal)` is equivalent to
`HasDerivWithinAt φ m (Iic ξ₀) ξ₀`. -/
theorem tendsto_ereal_slope_nhdsLT_coe_iff {φ : ℝ → ℝ} {ξ₀ m : ℝ} :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 (m : EReal)) ↔
      HasDerivWithinAt φ m (Iic ξ₀) ξ₀ := by
  rw [tendsto_coe_ereal_iff_nhds, hasDerivWithinAt_iff_tendsto_slope,
    show Iic ξ₀ \ {ξ₀} = Iio ξ₀ by
      ext x; simp only [Set.mem_sdiff, mem_Iic, mem_singleton_iff, mem_Iio]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2, fun h ↦ ⟨h.le, h.ne⟩⟩]
  exact Filter.tendsto_congr fun _ ↦ by simp [slope_def_field]

/-- Matching finite left- and right-hand `EReal` slopes at `ξ₀` are equivalent to
`HasDerivAt φ m ξ₀`. -/
theorem tendsto_ereal_slopes_coe_iff_hasDerivAt {φ : ℝ → ℝ} {ξ₀ m : ℝ} :
    (Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 (m : EReal)) ∧
      Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 (m : EReal))) ↔
      HasDerivAt φ m ξ₀ := by
  rw [tendsto_ereal_slope_nhdsGT_coe_iff, tendsto_ereal_slope_nhdsLT_coe_iff]
  refine ⟨fun ⟨hR, hL⟩ ↦ ?_, fun h ↦ ⟨h.hasDerivWithinAt, h.hasDerivWithinAt⟩⟩
  simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

/-- Infinite right-hand `EReal` slope `⊥` is equivalent to
`Tendsto (slope φ ξ₀) (𝓝[>] ξ₀) atBot`. -/
theorem tendsto_ereal_slope_nhdsGT_bot_iff {φ : ℝ → ℝ} {ξ₀ : ℝ} :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 (⊥ : EReal)) ↔
      Tendsto (slope φ ξ₀) (𝓝[>] ξ₀) atBot := by
  rw [tendsto_coe_ereal_iff_atBot]
  exact Filter.tendsto_congr fun _ ↦ by simp [slope_def_field]

/-- Infinite left-hand `EReal` slope `⊥` is equivalent to
`Tendsto (slope φ ξ₀) (𝓝[<] ξ₀) atBot`. -/
theorem tendsto_ereal_slope_nhdsLT_bot_iff {φ : ℝ → ℝ} {ξ₀ : ℝ} :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 (⊥ : EReal)) ↔
      Tendsto (slope φ ξ₀) (𝓝[<] ξ₀) atBot := by
  rw [tendsto_coe_ereal_iff_atBot]
  exact Filter.tendsto_congr fun _ ↦ by simp [slope_def_field]

/-- Both left- and right-hand `EReal` slopes equal `⊥` iff
`Tendsto (slope φ ξ₀) (𝓝[≠] ξ₀) atBot`. -/
theorem tendsto_ereal_slopes_bot_iff_punctured {φ : ℝ → ℝ} {ξ₀ : ℝ} :
    (Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 (⊥ : EReal)) ∧
      Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 (⊥ : EReal))) ↔
      Tendsto (slope φ ξ₀) (𝓝[≠] ξ₀) atBot := by
  rw [tendsto_ereal_slope_nhdsGT_bot_iff, tendsto_ereal_slope_nhdsLT_bot_iff,
    ← Iio_union_Ioi, nhdsWithin_union, Filter.tendsto_sup, and_comm]

/-- An infinite right-hand `EReal` slope `⊥` precludes differentiability at `ξ₀`. -/
theorem not_differentiableAt_of_ereal_slope_nhdsGT_bot {φ : ℝ → ℝ} {ξ₀ : ℝ}
    (h : Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 (⊥ : EReal))) :
    ¬ DifferentiableAt ℝ φ ξ₀ := fun hd ↦
  EReal.coe_ne_bot (deriv φ ξ₀) <| tendsto_nhds_unique
    (tendsto_ereal_slope_nhdsGT_coe_iff.mpr hd.hasDerivAt.hasDerivWithinAt) h

/-- An infinite left-hand `EReal` slope `⊥` precludes differentiability at `ξ₀`. -/
theorem not_differentiableAt_of_ereal_slope_nhdsLT_bot {φ : ℝ → ℝ} {ξ₀ : ℝ}
    (h : Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 (⊥ : EReal))) :
    ¬ DifferentiableAt ℝ φ ξ₀ := fun hd ↦
  EReal.coe_ne_bot (deriv φ ξ₀) <| tendsto_nhds_unique
    (tendsto_ereal_slope_nhdsLT_coe_iff.mpr hd.hasDerivAt.hasDerivWithinAt) h

/-- Distinct left- and right-hand `EReal` slopes at `ξ₀` preclude differentiability at `ξ₀`. -/
theorem not_differentiableAt_of_ereal_slopes_ne {φ : ℝ → ℝ} {ξ₀ : ℝ} {L₁ L₂ : EReal}
    (hR : Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 L₁))
    (hL : Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 L₂))
    (hne : L₁ ≠ L₂) : ¬ DifferentiableAt ℝ φ ξ₀ := fun hd ↦
  hne <| (tendsto_nhds_unique hR
    (tendsto_ereal_slope_nhdsGT_coe_iff.mpr hd.hasDerivAt.hasDerivWithinAt)).trans
    (tendsto_nhds_unique
      (tendsto_ereal_slope_nhdsLT_coe_iff.mpr hd.hasDerivAt.hasDerivWithinAt) hL)

/-- When `α ≠ γ` and `φ` is not differentiable at its unique `α`-crossing `ξ_α`, `φ` is sharp at
level `α` on `{ξ | φ ξ ∈ Ioo 0 1}` unconditionally, and on `univ` whenever `0 < D 0` and
`D 1 < 0`. -/
theorem isSharpTWAt_of_not_differentiableAt_alpha {f D g : ℝ → ℝ} {α γ c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hwf : IsWavefront f D g c φ) (hξ_α : φ ξ_α = α) (hnd : ¬ DifferentiableAt ℝ φ ξ_α) :
    IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α ∧
      (0 < D 0 → D 1 < 0 → IsSharpTWAt f D g univ c φ α) := by
  obtain ⟨ξ₀, _, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hne hwf
  have hξ_eq : ξ_α = ξ₀ := huniq ξ_α hξ_α
  have hI_open : IsOpen {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage hwf.continuous
  have hD_ne_Ioo : ∀ ρ ∈ Ioo (0 : ℝ) 1, ρ ≠ α → D ρ ≠ 0 := fun ρ hρ hρα ↦
    (lt_or_gt_of_ne hρα).elim (fun h ↦ (hs.diffusivity.pos_left ⟨hρ.1, h⟩).ne')
      (fun h ↦ (hs.diffusivity.neg_right ⟨h, hρ.2⟩).ne)
  have hmem_I : ξ_α ∈ {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} := by
    change φ ξ_α ∈ Ioo 0 1; rw [hξ_α]; exact hs.diffusivity.alpha_mem
  refine ⟨⟨ξ_α, hmem_I, hξ_α,
    isClassicalTWOn_of_isTravelingWave_ne_zero hs.convection.contDiffOn
      hs.diffusivity.contDiffOn hs.reaction.continuousOn
      (hwf.globalTW.mono (hI_open.sdiff isClosed_singleton) (subset_univ _))
      (fun ξ hξ ↦ hD_ne_Ioo (φ ξ) hξ.1 fun hα ↦ hξ.2 (huniq ξ hα ▸ hξ_eq.symm)), hnd⟩,
    fun hD0 hD1 ↦ ⟨ξ_α, mem_univ ξ_α, hξ_α,
      isClassicalTWOn_of_isTravelingWave_ne_zero hs.convection.contDiffOn
        hs.diffusivity.contDiffOn hs.reaction.continuousOn
        (hwf.globalTW.mono (isOpen_univ.sdiff isClosed_singleton) (subset_univ _))
        (fun ξ hξ ↦ by
          have hm := hwf.range_subset_Icc ξ
          rcases eq_or_lt_of_le hm.1 with h0 | hp
          · exact h0 ▸ hD0.ne'
          · rcases eq_or_lt_of_le hm.2 with h1 | hlt1
            · exact h1 ▸ hD1.ne
            · exact hD_ne_Ioo (φ ξ) ⟨hp, hlt1⟩ fun hα ↦ hξ.2 (huniq ξ hα ▸ hξ_eq.symm)), hnd⟩⟩

/-- Mean-value bridge from a left-hand `EReal` limit at `u₀` to a right-hand `EReal` profile slope
at `ξ₀`. -/
theorem tendsto_ereal_right_slope_of_deriv {φ F : ℝ → ℝ} {ξ₀ u₀ δ : ℝ} {L : EReal}
    (hδ : 0 < δ) (hcont : ContinuousAt φ ξ₀) (hu₀ : φ ξ₀ = u₀)
    (hlt : ∀ ξ ∈ Ioo ξ₀ (ξ₀ + δ), φ ξ < u₀ ∧ HasDerivAt φ (F (φ ξ)) ξ)
    (hF : Tendsto (fun ρ ↦ (F ρ : EReal)) (𝓝[<] u₀) (𝓝 L)) :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 L) := by
  have hφ_icc : ∀ ξ ∈ Ioo ξ₀ (ξ₀ + δ), ContinuousOn φ (Icc ξ₀ ξ) := fun ξ hξ x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact hcont.continuousWithinAt
    · exact (hlt x ⟨hgt, hx.2.trans_lt hξ.2⟩).2.continuousAt.continuousWithinAt
  refine Filter.tendsto_def.mpr fun S hS ↦ ?_
  obtain ⟨ε, _, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hF hS)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Ioi_mem_nhds (show u₀ - ε < φ ξ₀ by rw [hu₀]; linarith)))
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right ξ₀ hδ)
    (lt_add_of_pos_right ξ₀ hδ₁))) fun ξ hξ ↦ ?_
  have hξ_δ : ξ ∈ Ioo ξ₀ (ξ₀ + δ) := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨θ, hθ, hsl⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ F (φ t)) hξ.1
    (hφ_icc ξ hξ_δ) fun t ht ↦ (hlt t ⟨ht.1, ht.2.trans hξ_δ.2⟩).2
  have hθ_lt : φ θ < u₀ := (hlt θ ⟨hθ.1, hθ.2.trans hξ_δ.2⟩).1
  have hθ_gt : u₀ - ε < φ θ := hδ₁_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
    linarith [hθ.2, hξ.2.trans_le (min_le_right _ _)])
  change (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal) ∈ S
  rw [← hsl]
  exact hε_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt)]; linarith, hθ_lt⟩

/-- Mean-value bridge from a right-hand `EReal` limit at `u₀` to a left-hand `EReal` profile slope
at `ξ₀`. -/
theorem tendsto_ereal_left_slope_of_deriv {φ F : ℝ → ℝ} {ξ₀ u₀ δ : ℝ} {L : EReal}
    (hδ : 0 < δ) (hcont : ContinuousAt φ ξ₀) (hu₀ : φ ξ₀ = u₀)
    (hgt : ∀ ξ ∈ Ioo (ξ₀ - δ) ξ₀, u₀ < φ ξ ∧ HasDerivAt φ (F (φ ξ)) ξ)
    (hF : Tendsto (fun ρ ↦ (F ρ : EReal)) (𝓝[>] u₀) (𝓝 L)) :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 L) := by
  let ψ : ℝ → ℝ := fun t ↦ -φ (-t)
  have hψ_cont : ContinuousAt ψ (-ξ₀) := by
    have hc : ContinuousAt φ (- -ξ₀) := by rw [neg_neg]; exact hcont
    exact (hc.comp (f := fun t : ℝ ↦ -t) continuous_neg.continuousAt).neg
  have hF_neg : Tendsto (fun ρ ↦ (F (-ρ) : EReal)) (𝓝[<] (-u₀)) (𝓝 L) := by
    refine hF.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun r : ℝ ↦ -r) ?_ ?_)
    · exact ((continuous_neg.tendsto (-u₀)).mono_left nhdsWithin_le_nhds).trans_eq
        (congrArg nhds (neg_neg u₀))
    · exact eventually_mem_nhdsWithin.mono fun _ hr ↦ lt_neg.mpr (mem_Iio.mp hr)
  have hright := tendsto_ereal_right_slope_of_deriv (φ := ψ) (F := fun r ↦ F (-r))
    (ξ₀ := -ξ₀) (u₀ := -u₀) hδ hψ_cont (by simp [ψ, hu₀])
    (fun t ht ↦ ⟨by dsimp [ψ]; linarith [(hgt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1],
      (((hgt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.comp t
        (hasDerivAt_id t).neg).neg).congr_deriv (by simp [ψ])⟩) hF_neg
  have hmap : Tendsto (fun ξ : ℝ ↦ -ξ) (𝓝[<] ξ₀) (𝓝[>] (-ξ₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun ξ : ℝ ↦ -ξ)
      ((continuous_neg (G := ℝ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hξ ↦ neg_lt_neg (mem_Iio.mp hξ))
  refine (hright.comp hmap).congr fun ξ ↦ ?_
  simp only [Function.comp_apply, ψ, neg_neg]
  congr 1
  rw [show -φ ξ - -φ ξ₀ = -(φ ξ - φ ξ₀) by ring,
    show -ξ - -ξ₀ = -(ξ - ξ₀) by ring, neg_div_neg_eq]

/-- Right-hand `EReal` slope of a wavefront `φ` at an `α`-crossing `ξ₀` (`φ ξ < α` for `ξ > ξ₀`)
from the left-hand `EReal` limit of `z(ρ) / D(ρ)` as `ρ → α⁻`. -/
theorem wavefront_right_slope_of_flux_ratio {f D g z : ℝ → ℝ} {α γ c ξ₀ : ℝ} {φ : ℝ → ℝ}
    {L : EReal} (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    (hξ₀ : φ ξ₀ = α) (hlt : ∀ ξ > ξ₀, φ ξ < α)
    (hlim : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α) (𝓝 L)) :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[>] ξ₀) (𝓝 L) := by
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhds_iff.mp
    (hwf.continuous.continuousAt.eventually (Ioi_mem_nhds (hξ₀ ▸ hs.diffusivity.alpha_pos)))
  have hopen_Dne : IsOpen {t : ℝ | D (φ t) ≠ 0} := isOpen_ne_fun
    (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
    continuous_const
  refine tendsto_ereal_right_slope_of_deriv hδ hwf.continuous.continuousAt hξ₀
    (fun ξ hξ ↦ ⟨hlt ξ hξ.1, ?_⟩) hlim
  have hφ_pos : 0 < φ ξ := hδ_pos (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2])
  have hD_ne : D (φ ξ) ≠ 0 := (hs.diffusivity.pos_left ⟨hφ_pos, hlt ξ hξ.1⟩).ne'
  obtain ⟨hd, _⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero hs.convection.contDiffOn
    hs.diffusivity.contDiffOn hs.reaction.continuousOn
    (hwf.globalTW.mono hopen_Dne (subset_univ _)) (fun _ ht ↦ ht) hD_ne
  exact hd.hasDerivAt.congr_deriv ((eq_div_iff hD_ne).mpr (mul_comm (deriv φ ξ) (D (φ ξ)) ▸
    (hflux ξ hD_ne).symm))

/-- Left-hand `EReal` slope of a wavefront `φ` at an `α`-crossing `ξ₀` (`α < φ ξ` for `ξ < ξ₀`)
from the right-hand `EReal` limit of `z(ρ) / D(ρ)` as `ρ → α⁺`. -/
theorem wavefront_left_slope_of_flux_ratio {f D g z : ℝ → ℝ} {α γ c ξ₀ : ℝ} {φ : ℝ → ℝ}
    {L : EReal} (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    (hξ₀ : φ ξ₀ = α) (hgt : ∀ ξ < ξ₀, α < φ ξ)
    (hlim : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α) (𝓝 L)) :
    Tendsto (fun ξ ↦ (((φ ξ - φ ξ₀) / (ξ - ξ₀) : ℝ) : EReal)) (𝓝[<] ξ₀) (𝓝 L) := by
  obtain ⟨δ, hδ, hδ_lt1⟩ := Metric.mem_nhds_iff.mp
    (hwf.continuous.continuousAt.eventually (Iio_mem_nhds (hξ₀ ▸ hs.diffusivity.alpha_lt_one)))
  have hopen_Dne : IsOpen {t : ℝ | D (φ t) ≠ 0} := isOpen_ne_fun
    (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
    continuous_const
  refine tendsto_ereal_left_slope_of_deriv hδ hwf.continuous.continuousAt hξ₀
    (fun ξ hξ ↦ ⟨hgt ξ hξ.2, ?_⟩) hlim
  have hφ_lt1 : φ ξ < 1 := hδ_lt1 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]; linarith [hξ.1])
  have hD_ne : D (φ ξ) ≠ 0 := (hs.diffusivity.neg_right ⟨hgt ξ hξ.2, hφ_lt1⟩).ne
  obtain ⟨hd, _⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero hs.convection.contDiffOn
    hs.diffusivity.contDiffOn hs.reaction.continuousOn
    (hwf.globalTW.mono hopen_Dne (subset_univ _)) (fun _ ht ↦ ht) hD_ne
  exact hd.hasDerivAt.congr_deriv ((eq_div_iff hD_ne).mpr (mul_comm (deriv φ ξ) (D (φ ξ)) ▸
    (hflux ξ hD_ne).symm))

/-- Interior differentiability of `D` on `(0, 1)` under `(D)`. -/
theorem hasDerivAt_D_on_Ioo {D : ℝ → ℝ} {α ρ : ℝ}
    (hD : IsSignChangingDiffusivity D α) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt D (deriv D ρ) ρ :=
  ((hD.contDiffOn.differentiableOn one_ne_zero ρ (Ioo_subset_Icc_self hρ)).differentiableAt
    (Icc_mem_nhds hρ.1 hρ.2)).hasDerivAt

/-- Continuity of `deriv D` at `α ∈ (0, 1)` under `(D)`. -/
theorem continuousAt_deriv_D_alpha {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : ContinuousAt (deriv D) α :=
  ((hD.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).continuousAt
    (Icc_mem_nhds hD.alpha_pos hD.alpha_lt_one)).congr
    (eventually_of_mem (Ioo_mem_nhds hD.alpha_pos hD.alpha_lt_one) fun ρ hρ ↦
      (hasDerivAt_D_on_Ioo hD hρ).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one ρ (Ioo_subset_Icc_self hρ)))

/-- Punctured difference-quotient limit `D(ρ) / (ρ - α) → deriv D α` under `(D)`. -/
theorem tendsto_D_div_sub_punctured {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) :
    Tendsto (fun ρ ↦ D ρ / (ρ - α)) (𝓝[≠] α) (𝓝 (deriv D α)) :=
  (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_D_on_Ioo hD hD.alpha_mem)).congr'
    (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp [slope_def_field, hD.apply_alpha])

private lemma tendsto_Dg_div_sub_punctured {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    Tendsto (fun ρ ↦ D ρ * g ρ / (ρ - α)) (𝓝[≠] α) (𝓝 (deriv D α * g α)) :=
  (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Dg_alpha hs)).congr'
    (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp [slope_def_field, hs.diffusivity.apply_alpha])

/-- Universal quotient bridge at `α`: whenever `z(ρ) / (ρ - α) → S > 0` along `𝓝[<] α` or
`𝓝[>] α`, `(z(ρ) / D(ρ) : EReal) → degenSlopeVal D α (S / deriv D α)`. -/
theorem tendsto_flux_div_D_degenSlopeVal_of_pos {D z : ℝ → ℝ} {α S : ℝ}
    (hD : IsSignChangingDiffusivity D α) (hS : 0 < S) :
    (Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 S) →
      Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α)
        (𝓝 (degenSlopeVal D α (S / deriv D α)))) ∧
    (Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α) (𝓝 S) →
      Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α)
        (𝓝 (degenSlopeVal D α (S / deriv D α)))) := by
  have hmain : ∀ {s : Set ℝ}, s ⊆ {α}ᶜ →
      (∀ᶠ ρ in 𝓝[s] α, D ρ / (ρ - α) < 0) →
      Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[s] α) (𝓝 S) →
      Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[s] α)
        (𝓝 (degenSlopeVal D α (S / deriv D α))) := fun {s} hs_sub hD_neg hz_lim ↦ by
    have hD_lim := (tendsto_D_div_sub_punctured hD).mono_left (nhdsWithin_mono α hs_sub)
    have hcongr : ∀ᶠ ρ in 𝓝[s] α,
        z ρ / D ρ = (z ρ / (ρ - α)) / (D ρ / (ρ - α)) := by
      filter_upwards [hD_neg, self_mem_nhdsWithin] with ρ hneg hρs
      have hne : ρ - α ≠ 0 := sub_ne_zero.mpr (hs_sub hρs)
      have hDne : D ρ ≠ 0 := fun h0 ↦ by simp [h0] at hneg
      field_simp [hne, hDne]
    rcases lt_or_eq_of_le hD.deriv_alpha_nonpos with hd_lt | hd_eq
    · rw [degenSlopeVal_of_lt hd_lt, tendsto_coe_ereal_iff_nhds]
      exact (hz_lim.div hD_lim hd_lt.ne).congr' (hcongr.mono fun _ h ↦ h.symm)
    · rw [degenSlopeVal_of_eq_zero hd_eq, tendsto_coe_ereal_iff_atBot]
      refine (tendsto_atBot.2 fun B ↦ ?_).congr' (hcongr.mono fun _ h ↦ h.symm)
      let M := max (-B) 0 + 1
      have hM : 0 < M := by positivity
      have hε : 0 < S / (2 * M) := div_pos hS (by positivity)
      filter_upwards [hz_lim.eventually (Ioi_mem_nhds (half_lt_self hS)),
        hD_lim.eventually (Metric.ball_mem_nhds _ hε), hD_neg] with ρ hz_gt hD_ball hD_lt
      have hD_abs : -(D ρ / (ρ - α)) < S / (2 * M) := by
        have hd_dist : dist (D ρ / (ρ - α)) (deriv D α) < S / (2 * M) := hD_ball
        rwa [hd_eq, Real.dist_0_eq_abs, abs_of_neg hD_lt] at hd_dist
      have hu_pos : 0 < -(D ρ / (ρ - α)) := neg_pos.mpr hD_lt
      have h1 : M < (z ρ / (ρ - α)) / (-(D ρ / (ρ - α))) := by
        rw [lt_div_iff₀ hu_pos]
        have := mul_lt_mul_of_pos_left hD_abs hM
        rw [show M * (S / (2 * M)) = S / 2 by field_simp [hM.ne']] at this
        linarith
      rw [show (z ρ / (ρ - α)) / (D ρ / (ρ - α)) = -((z ρ / (ρ - α)) / -(D ρ / (ρ - α))) by
        rw [div_neg, neg_neg]]
      linarith [le_max_left (-B) 0]
  refine ⟨hmain (fun _ h ↦ (mem_Iio.mp h).ne) ?_, hmain (fun _ h ↦ (mem_Ioi.mp h).ne') ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hD.alpha_pos] with ρ hρ
    exact div_neg_of_pos_of_neg (hD.pos_left hρ) (sub_neg.mpr hρ.2)
  · filter_upwards [Ioo_mem_nhdsGT hD.alpha_lt_one] with ρ hρ
    exact div_neg_of_neg_of_pos (hD.neg_right hρ) (sub_pos.mpr hρ.1)

end SlopeBridges

/-! ### 3. Shared Barrier Comparison Lemmas and Proposition A.1 `(a)` (`γ < α`) -/

section CaseAlphaGtGamma

/-- Right-endpoint lower barrier principle: if `u` is continuous on `[a, b]` with `0 ≤ u b` and
`deriv u t < 0` wherever `u t < 0` on `(a, b)`, then `0 ≤ u` on `(a, b)`. -/
theorem nonneg_on_Ioo_of_right_nonneg {a b : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hub : 0 ≤ u b)
    (hderiv : ∀ t ∈ Ioo a b, u t < 0 → DifferentiableAt ℝ u t ∧ deriv u t < 0) :
    ∀ t ∈ Ioo a b, 0 ≤ u t := by
  intro t₀ ht₀; by_contra hlt; push Not at hlt
  let S := Icc t₀ b ∩ u ⁻¹' Ici 0
  have hS_closed : IsClosed S :=
    (hu_cont.mono (Icc_subset_Icc_left ht₀.1.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr ht₀.2.le, hub⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hx ↦ hx.1.1⟩
  let t₂ := sInf S
  have ht₂_mem : t₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hu₂ : 0 ≤ u t₂ := ht₂_mem.2
  have ht₀_lt : t₀ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ hlt.not_ge (h ▸ hu₂)
  have hu_neg : ∀ t ∈ Ioo t₀ t₂, u t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₂_mem.1.2⟩, hge⟩)
  obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope u ht₀_lt
    (hu_cont.mono (Icc_subset_Icc ht₀.1.le ht₂_mem.1.2)) fun t ht ↦
      (hderiv t ⟨ht₀.1.trans ht.1, ht.2.trans_le ht₂_mem.1.2⟩
        (hu_neg t ht)).1.differentiableWithinAt
  have hpos : 0 < (u t₂ - u t₀) / (t₂ - t₀) := div_pos (by linarith) (sub_pos.mpr ht₀_lt)
  linarith [hsl, hpos, (hderiv θ ⟨ht₀.1.trans hθ.1, hθ.2.trans_le ht₂_mem.1.2⟩ (hu_neg θ hθ)).2]

/-- Right-endpoint upper barrier principle on `(a, b)`. -/
theorem nonpos_on_Ioo_of_right_nonpos {a b : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hub : u b ≤ 0)
    (hderiv : ∀ t ∈ Ioo a b, 0 < u t → DifferentiableAt ℝ u t ∧ 0 < deriv u t) :
    ∀ t ∈ Ioo a b, u t ≤ 0 := fun t ht ↦ by
  have h := nonneg_on_Ioo_of_right_nonneg (u := fun x ↦ -u x) hu_cont.neg (by simpa using hub)
    (fun x hx hneg ↦ by
      obtain ⟨hd, hp⟩ := hderiv x hx (neg_lt_zero.mp hneg)
      exact ⟨hd.neg, hd.hasDerivAt.neg.deriv ▸ neg_lt_zero.mpr hp⟩) t ht
  linarith

/-- Left-endpoint lower barrier principle on `(a, b)`. -/
theorem nonneg_on_Ioo_of_left_nonneg {a b : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hua : 0 ≤ u a)
    (hderiv : ∀ t ∈ Ioo a b, u t < 0 → DifferentiableAt ℝ u t ∧ 0 < deriv u t) :
    ∀ t ∈ Ioo a b, 0 ≤ u t := fun t ht ↦ by
  have h := nonneg_on_Ioo_of_right_nonneg (a := a) (b := b) (u := fun x ↦ u (a + b - x))
    (hu_cont.comp (by continuity : Continuous fun x : ℝ ↦ a + b - x).continuousOn
      fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by simpa using hua) (fun x hx hneg ↦ by
      have hm : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨hd, hp⟩ := hderiv (a + b - x) hm hneg
      have hc : HasDerivAt (fun y ↦ u (a + b - y)) (-deriv u (a + b - x)) x :=
        (hd.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub (a + b))).congr_deriv (by ring)
      exact ⟨hc.differentiableAt, hc.deriv ▸ neg_lt_zero.mpr hp⟩)
    (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using h

/-- Left-endpoint upper barrier principle on `(a, b)`. -/
theorem nonpos_on_Ioo_of_left_nonpos {a b : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hua : u a ≤ 0)
    (hderiv : ∀ t ∈ Ioo a b, 0 < u t → DifferentiableAt ℝ u t ∧ deriv u t < 0) :
    ∀ t ∈ Ioo a b, u t ≤ 0 := fun t ht ↦ by
  have h := nonneg_on_Ioo_of_left_nonneg (u := fun x ↦ -u x) hu_cont.neg (by simpa using hua)
    (fun x hx hneg ↦ by
      obtain ⟨hd, hp⟩ := hderiv x hx (neg_lt_zero.mp hneg)
      exact ⟨hd.neg, hd.hasDerivAt.neg.deriv ▸ neg_pos.mpr hp⟩) t ht
  linarith

private lemma saddle_tendsto_div_sub_alpha_gt {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) (hd : deriv D α < 0)
    (hz : IsFirstOrderRedSol f D g α c z) :
    Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 (charRootAlphaPlus f D g α c)) ∧
      Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α) (𝓝 (charRootAlphaPlus f D g α c)) := by
  obtain ⟨hz_c, hz_neg, hz_pos, _, hzα, _, hz_ode⟩ := isFirstOrderRedSol_iff.mp hz
  have hgα : 0 < g α := hs.reaction.pos_right ⟨hαγ, hs.diffusivity.alpha_lt_one⟩
  obtain ⟨hm_neg, hp_pos, _⟩ := charRootAlpha_saddle_pos_neg_and_div (f := f) (c := c) hd hgα
  have hdisc : 4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2 := by
    have : deriv D α * g α < 0 := mul_neg_of_neg_of_pos hd hgα
    nlinarith [sq_nonneg (derivWithin f (Icc 0 1) α - c)]
  have hquad : ∀ K : ℝ, 0 < K →
      ((derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K - K) * K =
        -(K - charRootAlphaMinus f D g α c) * (K - charRootAlphaPlus f D g α c) := fun K hK ↦ by
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne',
      ← charRootAlphaPlus_add_charRootAlphaMinus f D g α c,
      ← charRootAlphaPlus_mul_charRootAlphaMinus hdisc]; ring
  have hh_cont := hs.convection.continuousOn_derivWithin.continuousAt
    (Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one)
  have hF_lim : ∀ K : ℝ, 0 < K →
      Tendsto (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - (D ρ * g ρ / (ρ - α)) / K) (𝓝[≠] α)
        (𝓝 ((derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K)) := fun K _ ↦
    ((hh_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).sub
      ((tendsto_Dg_div_sub_punctured hs).div_const K)
  have hu_ode : ∀ K ρ : ℝ, ρ ∈ Ioo (0 : ℝ) 1 → ρ ≠ α →
      HasDerivAt (fun t ↦ z t - K * (t - α))
        (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - K) ρ := fun K ρ hρ hne ↦
    (hz_ode ρ ⟨hρ, hne⟩).sub (((hasDerivAt_id' ρ).sub_const α).const_mul K |>.congr_deriv (by ring))
  have hu_cont : ∀ K a b : ℝ, 0 ≤ a → b ≤ 1 →
      ContinuousOn (fun ρ ↦ z ρ - K * (ρ - α)) (Icc a b) := fun _ _ _ ha hb ↦
    (hz_c.mono (Icc_subset_Icc ha hb)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  constructor
  · refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · rcases le_or_gt l 0 with hl0 | hl_pos
      · filter_upwards [Ioo_mem_nhdsLT hs.diffusivity.alpha_pos] with ρ hρ
        exact hl0.trans_lt (div_pos_of_neg_of_neg (hz_neg ρ hρ) (sub_neg.mpr hρ.2))
      · let K := (l + charRootAlphaPlus f D g α c) / 2
        have hK_pos : 0 < K := by dsimp [K]; linarith
        have hK_gt : K < (derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K := by
          have := mul_pos_of_neg_of_neg (show K - charRootAlphaPlus f D g α c < 0 by
            dsimp [K]; linarith) (show -(K - charRootAlphaMinus f D g α c) < 0 by
            dsimp [K]; linarith)
          nlinarith [hquad K hK_pos]
        obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hF_lim K hK_pos).eventually (Ioi_mem_nhds hK_gt))
        let ρ₀ := max γ (α - δ / 2); have hρ₀_lt : ρ₀ < α := max_lt hαγ (by linarith)
        have hu_le := nonpos_on_Ioo_of_right_nonpos
          (hu_cont K ρ₀ α (hs.reaction.gamma_pos.le.trans (le_max_left _ _))
            hs.diffusivity.alpha_lt_one.le) (by simp [hzα]) fun ρ hρ hu_pos ↦ by
            have hργ : ρ ∈ Ioo γ α := ⟨(le_max_left _ _).trans_lt hρ.1, hρ.2⟩
            have hd_u := hu_ode K ρ ⟨hs.reaction.gamma_pos.trans hργ.1,
              hργ.2.trans hs.diffusivity.alpha_lt_one⟩ hργ.2.ne
            refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
            have hDg : 0 < D ρ * g ρ := Dg_pos_mid_gt hs ρ hργ
            have hz_neg_ρ := hz_neg ρ ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2⟩
            have h1 : D ρ * g ρ / (K * (α - ρ)) ≤ D ρ * g ρ / (-z ρ) :=
              div_le_div_of_nonneg_left hDg.le (neg_pos.mpr hz_neg_ρ) (by linarith)
            have h2 : D ρ * g ρ / (K * (α - ρ)) = -((D ρ * g ρ / (ρ - α)) / K) := by
              field_simp [hK_pos.ne', (sub_neg.mpr hρ.2).ne, (sub_pos.mpr hρ.2).ne']; ring
            have h3 : D ρ * g ρ / (-z ρ) = -(D ρ * g ρ / z ρ) := by rw [div_neg]
            have hb := mem_Ioi.mp (hδ_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
              linarith [hρ.1, le_max_right γ (α - δ / 2)], hρ.2.ne⟩)
            linarith
        filter_upwards [Ioo_mem_nhdsLT hρ₀_lt] with ρ hρ
        have hge := (le_div_iff_of_neg (sub_neg.mpr hρ.2)).mpr (by linarith [hu_le ρ hρ] :
          z ρ ≤ K * (ρ - α))
        dsimp [K] at hge; linarith
    · let K := (charRootAlphaPlus f D g α c + r) / 2
      have hK_pos : 0 < K := by dsimp [K]; linarith
      have hK_lt : (derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K < K := by
        have := mul_neg_of_neg_of_pos (show -(K - charRootAlphaMinus f D g α c) < 0 by
          dsimp [K]; linarith) (show 0 < K - charRootAlphaPlus f D g α c by dsimp [K]; linarith)
        nlinarith [hquad K hK_pos]
      obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hF_lim K hK_pos).eventually (Iio_mem_nhds hK_lt))
      let ρ₀ := max γ (α - δ / 2); have hρ₀_lt : ρ₀ < α := max_lt hαγ (by linarith)
      have hu_ge := nonneg_on_Ioo_of_right_nonneg
        (hu_cont K ρ₀ α (hs.reaction.gamma_pos.le.trans (le_max_left _ _))
          hs.diffusivity.alpha_lt_one.le) (by simp [hzα]) fun ρ hρ hu_neg ↦ by
          have hργ : ρ ∈ Ioo γ α := ⟨(le_max_left _ _).trans_lt hρ.1, hρ.2⟩
          have hd_u := hu_ode K ρ ⟨hs.reaction.gamma_pos.trans hργ.1,
            hργ.2.trans hs.diffusivity.alpha_lt_one⟩ hργ.2.ne
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hDg : 0 < D ρ * g ρ := Dg_pos_mid_gt hs ρ hργ
          have h1 : D ρ * g ρ / (-z ρ) ≤ D ρ * g ρ / (K * (α - ρ)) :=
            div_le_div_of_nonneg_left hDg.le (mul_pos hK_pos (sub_pos.mpr hρ.2)) (by linarith)
          have h2 : D ρ * g ρ / (K * (α - ρ)) = -((D ρ * g ρ / (ρ - α)) / K) := by
            field_simp [hK_pos.ne', (sub_neg.mpr hρ.2).ne, (sub_pos.mpr hρ.2).ne']; ring
          have h3 : D ρ * g ρ / (-z ρ) = -(D ρ * g ρ / z ρ) := by rw [div_neg]
          have hb := mem_Iio.mp (hδ_sub ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
            linarith [hρ.1, le_max_right γ (α - δ / 2)], hρ.2.ne⟩)
          linarith
      filter_upwards [Ioo_mem_nhdsLT hρ₀_lt] with ρ hρ
      have hle := (div_le_iff_of_neg (sub_neg.mpr hρ.2)).mpr (by linarith [hu_ge ρ hρ] :
        K * (ρ - α) ≤ z ρ)
      dsimp [K] at hle; linarith
  · refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · rcases le_or_gt l 0 with hl0 | hl_pos
      · filter_upwards [Ioo_mem_nhdsGT hs.diffusivity.alpha_lt_one] with ρ hρ
        exact hl0.trans_lt (div_pos (hz_pos ρ hρ) (sub_pos.mpr hρ.1))
      · let K := (l + charRootAlphaPlus f D g α c) / 2
        have hK_pos : 0 < K := by dsimp [K]; linarith
        have hK_gt : K < (derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K := by
          have := mul_pos_of_neg_of_neg (show K - charRootAlphaPlus f D g α c < 0 by
            dsimp [K]; linarith) (show -(K - charRootAlphaMinus f D g α c) < 0 by
            dsimp [K]; linarith)
          nlinarith [hquad K hK_pos]
        obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hF_lim K hK_pos).eventually (Ioi_mem_nhds hK_gt))
        let ρ₁ := min 1 (α + δ / 2)
        have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
        have hu_ge := nonneg_on_Ioo_of_left_nonneg
          (hu_cont K α ρ₁ hs.diffusivity.alpha_pos.le (min_le_left _ _)) (by simp [hzα])
          fun ρ hρ hu_neg ↦ by
            have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
            have hd_u := hu_ode K ρ ⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩ hρ1.1.ne'
            refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
            have hDg_neg : D ρ * g ρ < 0 := mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ1)
              (hs.reaction.pos_right ⟨hαγ.trans hρ1.1, hρ1.2⟩)
            have h1 : (-(D ρ * g ρ)) / (K * (ρ - α)) ≤ (-(D ρ * g ρ)) / z ρ :=
              div_le_div_of_nonneg_left (neg_pos.mpr hDg_neg).le (hz_pos ρ hρ1) (by linarith)
            have h2 : (-(D ρ * g ρ)) / (K * (ρ - α)) = -((D ρ * g ρ / (ρ - α)) / K) := by
              field_simp [hK_pos.ne', (sub_pos.mpr hρ.1).ne']
            have h3 : (-(D ρ * g ρ)) / z ρ = -(D ρ * g ρ / z ρ) := by rw [neg_div]
            have hb := mem_Ioi.mp (hδ_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
              linarith [hρ.2, min_le_right 1 (α + δ / 2)], hρ.1.ne'⟩)
            linarith
        filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
        have hge := (le_div_iff₀ (sub_pos.mpr hρ.1)).mpr (by linarith [hu_ge ρ hρ] :
          K * (ρ - α) ≤ z ρ)
        dsimp [K] at hge; linarith
    · let K := (charRootAlphaPlus f D g α c + r) / 2
      have hK_pos : 0 < K := by dsimp [K]; linarith
      have hK_lt : (derivWithin f (Icc 0 1) α - c) - (deriv D α * g α) / K < K := by
        have := mul_neg_of_neg_of_pos (show -(K - charRootAlphaMinus f D g α c) < 0 by
          dsimp [K]; linarith) (show 0 < K - charRootAlphaPlus f D g α c by dsimp [K]; linarith)
        nlinarith [hquad K hK_pos]
      obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hF_lim K hK_pos).eventually (Iio_mem_nhds hK_lt))
      let ρ₁ := min 1 (α + δ / 2)
      have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
      have hu_le := nonpos_on_Ioo_of_left_nonpos
        (hu_cont K α ρ₁ hs.diffusivity.alpha_pos.le (min_le_left _ _)) (by simp [hzα])
        fun ρ hρ hu_pos ↦ by
          have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
          have hd_u := hu_ode K ρ ⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩ hρ1.1.ne'
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hDg_neg : D ρ * g ρ < 0 := mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ1)
            (hs.reaction.pos_right ⟨hαγ.trans hρ1.1, hρ1.2⟩)
          have h1 : (-(D ρ * g ρ)) / z ρ ≤ (-(D ρ * g ρ)) / (K * (ρ - α)) :=
            div_le_div_of_nonneg_left (neg_pos.mpr hDg_neg).le
              (mul_pos hK_pos (sub_pos.mpr hρ.1)) (by linarith)
          have h2 : (-(D ρ * g ρ)) / (K * (ρ - α)) = -((D ρ * g ρ / (ρ - α)) / K) := by
            field_simp [hK_pos.ne', (sub_pos.mpr hρ.1).ne']
          have h3 : (-(D ρ * g ρ)) / z ρ = -(D ρ * g ρ / z ρ) := by rw [neg_div]
          have hb := mem_Iio.mp (hδ_sub ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
            linarith [hρ.2, min_le_right 1 (α + δ / 2)], hρ.1.ne'⟩)
          linarith
      filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
      have hle := (div_le_iff₀ (sub_pos.mpr hρ.1)).mpr (by linarith [hu_le ρ hρ] :
        z ρ ≤ K * (ρ - α))
      dsimp [K] at hle; linarith

private lemma degen_flux_div_D_bounds_alpha_gt {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) (hd0 : deriv D α = 0)
    (hz : IsFirstOrderRedSol f D g α c z) :
    (∀ L : ℝ, L < 0 → 0 < (derivWithin f (Icc 0 1) α - c) - g α / L →
      (∀ᶠ ρ in 𝓝[<] α, z ρ / D ρ ≤ L) ∧ (∀ᶠ ρ in 𝓝[>] α, z ρ / D ρ ≤ L)) ∧
    (∀ L : ℝ, L < 0 → (derivWithin f (Icc 0 1) α - c) - g α / L < 0 →
      (∀ᶠ ρ in 𝓝[<] α, L ≤ z ρ / D ρ) ∧ (∀ᶠ ρ in 𝓝[>] α, L ≤ z ρ / D ρ)) := by
  obtain ⟨hz_c, hz_neg, hz_pos, _, hzα, _, hz_ode⟩ := isFirstOrderRedSol_iff.mp hz
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
  have hg_at := hs.reaction.continuousOn.continuousAt hm_nhds
  have hD'_at := continuousAt_deriv_D_alpha hs.diffusivity
  have hG_at : ∀ L : ℝ, ContinuousAt
      (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - g ρ / L - L * deriv D ρ) α := fun L ↦
    ((hh_at.sub continuousAt_const).sub (hg_at.div_const L)).sub
      (continuousAt_const.mul hD'_at)
  have hu_ode : ∀ L ρ : ℝ, ρ ∈ Ioo (0 : ℝ) 1 → ρ ≠ α →
      HasDerivAt (fun t ↦ z t - L * D t)
        (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - L * deriv D ρ) ρ := fun L ρ hρ hne ↦
    (hz_ode ρ ⟨hρ, hne⟩).sub ((hasDerivAt_D_on_Ioo hs.diffusivity hρ).const_mul L)
  have hu_cont_sub : ∀ L a b : ℝ, 0 ≤ a → b ≤ 1 →
      ContinuousOn (fun ρ ↦ z ρ - L * D ρ) (Icc a b) := fun _ _ _ ha hb ↦
    (hz_c.mono (Icc_subset_Icc ha hb)).sub
      (continuousOn_const.mul (hs.diffusivity.continuousOn.mono (Icc_subset_Icc ha hb)))
  refine ⟨fun L hL hpos ↦ ?_, fun L hL hneg ↦ ?_⟩
  · have hpos' : 0 < (derivWithin f (Icc 0 1) α - c) - g α / L - L * deriv D α := by
      rw [hd0, mul_zero, sub_zero]; exact hpos
    obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhds_iff.mp ((hG_at L).eventually (Ioi_mem_nhds hpos'))
    constructor
    · let ρ₀ := max γ (α - δ / 2); have hρ₀_lt : ρ₀ < α := max_lt hαγ (by linarith)
      have hu_le := nonpos_on_Ioo_of_right_nonpos
        (hu_cont_sub L ρ₀ α (hs.reaction.gamma_pos.le.trans (le_max_left _ _))
          hs.diffusivity.alpha_lt_one.le)
        (by simp [hzα, hs.diffusivity.apply_alpha]) fun ρ hρ hu_pos ↦ by
          have hργ : ρ ∈ Ioo γ α := ⟨(le_max_left _ _).trans_lt hρ.1, hρ.2⟩
          have hd_u := hu_ode L ρ
            ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2.trans hs.diffusivity.alpha_lt_one⟩ hργ.2.ne
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hD_pos := hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2⟩
          have hg_pos := hs.reaction.pos_right ⟨hργ.1, hργ.2.trans hs.diffusivity.alpha_lt_one⟩
          have h1 : D ρ * g ρ / ((-L) * D ρ) ≤ D ρ * g ρ / (-z ρ) :=
            div_le_div_of_nonneg_left (mul_pos hD_pos hg_pos).le
              (neg_pos.mpr (hz_neg ρ ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2⟩)) (by linarith)
          have h2 : D ρ * g ρ / ((-L) * D ρ) = -(g ρ / L) := by field_simp [hD_pos.ne', hL.ne]
          have h3 : D ρ * g ρ / (-z ρ) = -(D ρ * g ρ / z ρ) := by rw [div_neg]
          have hb := mem_Ioi.mp (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
            linarith [hρ.1, le_max_right γ (α - δ / 2)]))
          linarith
      filter_upwards [Ioo_mem_nhdsLT hρ₀_lt] with ρ hρ
      exact (div_le_iff₀ (hs.diffusivity.pos_left
        ⟨hs.reaction.gamma_pos.trans ((le_max_left _ _).trans_lt hρ.1), hρ.2⟩)).mpr
        (by linarith [hu_le ρ hρ])
    · let ρ₁ := min 1 (α + δ / 2)
      have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
      have hu_ge := nonneg_on_Ioo_of_left_nonneg
        (hu_cont_sub L α ρ₁ hs.diffusivity.alpha_pos.le (min_le_left _ _))
        (by simp [hzα, hs.diffusivity.apply_alpha]) fun ρ hρ hu_neg ↦ by
          have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
          have hd_u := hu_ode L ρ ⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩ hρ1.1.ne'
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hD_neg := hs.diffusivity.neg_right hρ1
          have hg_pos := hs.reaction.pos_right ⟨hαγ.trans hρ1.1, hρ1.2⟩
          have h1 : (-D ρ) * g ρ / (L * D ρ) ≤ (-D ρ) * g ρ / z ρ :=
            div_le_div_of_nonneg_left (mul_pos (neg_pos.mpr hD_neg) hg_pos).le
              (hz_pos ρ hρ1) (by linarith)
          have h2 : (-D ρ) * g ρ / (L * D ρ) = -(g ρ / L) := by field_simp [hD_neg.ne, hL.ne]
          have h3 : (-D ρ) * g ρ / z ρ = -(D ρ * g ρ / z ρ) := by ring
          have hb := mem_Ioi.mp (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
            linarith [hρ.2, min_le_right 1 (α + δ / 2)]))
          linarith
      filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
      exact (div_le_iff_of_neg (hs.diffusivity.neg_right
        ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩)).mpr (by linarith [hu_ge ρ hρ])
  · have hneg' : (derivWithin f (Icc 0 1) α - c) - g α / L - L * deriv D α < 0 := by
      rw [hd0, mul_zero, sub_zero]; exact hneg
    obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhds_iff.mp ((hG_at L).eventually (Iio_mem_nhds hneg'))
    constructor
    · let ρ₀ := max γ (α - δ / 2); have hρ₀_lt : ρ₀ < α := max_lt hαγ (by linarith)
      have hu_ge := nonneg_on_Ioo_of_right_nonneg
        (hu_cont_sub L ρ₀ α (hs.reaction.gamma_pos.le.trans (le_max_left _ _))
          hs.diffusivity.alpha_lt_one.le)
        (by simp [hzα, hs.diffusivity.apply_alpha]) fun ρ hρ hu_neg ↦ by
          have hργ : ρ ∈ Ioo γ α := ⟨(le_max_left _ _).trans_lt hρ.1, hρ.2⟩
          have hd_u := hu_ode L ρ
            ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2.trans hs.diffusivity.alpha_lt_one⟩ hργ.2.ne
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hD_pos := hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos.trans hργ.1, hργ.2⟩
          have hg_pos := hs.reaction.pos_right ⟨hργ.1, hργ.2.trans hs.diffusivity.alpha_lt_one⟩
          have h1 : D ρ * g ρ / (-z ρ) ≤ D ρ * g ρ / ((-L) * D ρ) :=
            div_le_div_of_nonneg_left (mul_pos hD_pos hg_pos).le
              (mul_pos (neg_pos.mpr hL) hD_pos) (by linarith)
          have h2 : D ρ * g ρ / ((-L) * D ρ) = -(g ρ / L) := by field_simp [hD_pos.ne', hL.ne]
          have h3 : D ρ * g ρ / (-z ρ) = -(D ρ * g ρ / z ρ) := by rw [div_neg]
          have hb := mem_Iio.mp (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
            linarith [hρ.1, le_max_right γ (α - δ / 2)]))
          linarith
      filter_upwards [Ioo_mem_nhdsLT hρ₀_lt] with ρ hρ
      exact (le_div_iff₀ (hs.diffusivity.pos_left
        ⟨hs.reaction.gamma_pos.trans ((le_max_left _ _).trans_lt hρ.1), hρ.2⟩)).mpr
        (by linarith [hu_ge ρ hρ])
    · let ρ₁ := min 1 (α + δ / 2)
      have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
      have hu_le := nonpos_on_Ioo_of_left_nonpos
        (hu_cont_sub L α ρ₁ hs.diffusivity.alpha_pos.le (min_le_left _ _))
        (by simp [hzα, hs.diffusivity.apply_alpha]) fun ρ hρ hu_pos ↦ by
          have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
          have hd_u := hu_ode L ρ ⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩ hρ1.1.ne'
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hD_neg := hs.diffusivity.neg_right hρ1
          have hg_pos := hs.reaction.pos_right ⟨hαγ.trans hρ1.1, hρ1.2⟩
          have h1 : (-D ρ) * g ρ / z ρ ≤ (-D ρ) * g ρ / (L * D ρ) :=
            div_le_div_of_nonneg_left (mul_pos (neg_pos.mpr hD_neg) hg_pos).le
              (mul_pos_of_neg_of_neg hL hD_neg) (by linarith)
          have h2 : (-D ρ) * g ρ / (L * D ρ) = -(g ρ / L) := by field_simp [hD_neg.ne, hL.ne]
          have h3 : (-D ρ) * g ρ / z ρ = -(D ρ * g ρ / z ρ) := by ring
          have hb := mem_Iio.mp (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
            linarith [hρ.2, min_le_right 1 (α + δ / 2)]))
          linarith
      filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
      exact (le_div_iff_of_neg (hs.diffusivity.neg_right
        ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩)).mpr (by linarith [hu_le ρ hρ])

/-- **Regularity at `α` for `γ < α`**: at the unique `α`-crossing `ξ_α` of a wavefront `φ`,
if `D'(α) < 0` or `h(α) < c` then `φ` is classically differentiable at `ξ_α` with derivative
`g(α) / s_-(c)`, whereas if `D'(α) = 0` and `c ≤ h(α)` then both one-sided slopes equal `-∞`
(`Tendsto (slope φ ξ_α) (𝓝[≠] ξ_α) atBot`) and `φ` is sharp at `α`. -/
theorem prop_reg_alpha_gt {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) (hwf : IsWavefront f D g c φ) :
    (∃! ξ_α : ℝ, φ ξ_α = α) ∧
      ∀ ξ_α : ℝ, φ ξ_α = α →
        ((deriv D α < 0 ∨ derivWithin f (Icc 0 1) α < c) →
          HasDerivAt φ (g α / charRootAlphaMinus f D g α c) ξ_α ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 ((g α / charRootAlphaMinus f D g α c : ℝ) : EReal)) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 ((g α / charRootAlphaMinus f D g α c : ℝ) : EReal))) ∧
        ((deriv D α = 0 ∧ c ≤ derivWithin f (Icc 0 1) α) →
          Tendsto (slope φ ξ_α) (𝓝[≠] ξ_α) atBot ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 (⊥ : EReal)) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 (⊥ : EReal)) ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α ∧
            (0 < D 0 → D 1 < 0 → IsSharpTWAt f D g univ c φ α)) := by
  have hexu := existsUnique_eq_alpha_of_wavefront hs hαγ.ne' hwf
  obtain ⟨z, hz, hflux⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le hwf
  have hgα : 0 < g α := hs.reaction.pos_right ⟨hαγ, hs.diffusivity.alpha_lt_one⟩
  refine ⟨hexu, fun ξ_α hξ_α ↦ ?_⟩
  obtain ⟨ξ₀, _, huniq⟩ := hexu
  have hstrict_gt : ∀ ξ < ξ_α, α < φ ξ := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne ((huniq ξ h.symm).trans (huniq ξ_α hξ_α).symm)
  have hstrict_lt : ∀ ξ > ξ_α, φ ξ < α := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne' ((huniq ξ h).trans (huniq ξ_α hξ_α).symm)
  refine ⟨fun hreg ↦ ?_, fun ⟨hd0, hcle⟩ ↦ ?_⟩
  · rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
    · obtain ⟨_, hp_pos, hdiv⟩ := charRootAlpha_saddle_pos_neg_and_div (f := f) (c := c) hd_lt hgα
      obtain ⟨hL_z, hR_z⟩ := saddle_tendsto_div_sub_alpha_gt hs hαγ hd_lt hz
      obtain ⟨hbridge_L, hbridge_R⟩ :=
        tendsto_flux_div_D_degenSlopeVal_of_pos (z := z) hs.diffusivity hp_pos
      have h1 := hbridge_L hL_z; have h2 := hbridge_R hR_z
      rw [degenSlopeVal_of_lt hd_lt, hdiv] at h1 h2
      have hR_sl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt h1
      have hL_sl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt h2
      exact ⟨tendsto_ereal_slopes_coe_iff_hasDerivAt.mp ⟨hR_sl, hL_sl⟩, hR_sl, hL_sl⟩
    · have hc_gt : derivWithin f (Icc 0 1) α < c := hreg.resolve_left hd_eq.not_lt
      have hm_eq : charRootAlphaMinus f D g α c = derivWithin f (Icc 0 1) α - c := by
        rw [charRootAlphaMinus_apply, hd_eq, mul_zero, zero_mul, sub_zero,
          Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hc_gt)]; ring
      let m₀ := g α / (derivWithin f (Icc 0 1) α - c)
      have hm₀_neg : m₀ < 0 := div_neg_of_pos_of_neg hgα (sub_neg.mpr hc_gt)
      obtain ⟨hub, hlb⟩ := degen_flux_div_D_bounds_alpha_gt hs hαγ hd_eq hz
      have hlim_both : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α) (𝓝 (m₀ : EReal)) ∧
          Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α) (𝓝 (m₀ : EReal)) := by
        rw [tendsto_coe_ereal_iff_nhds, tendsto_coe_ereal_iff_nhds]
        have hord : ∀ l r : ℝ, l < m₀ → m₀ < r →
            (∀ᶠ ρ in 𝓝[<] α, l < z ρ / D ρ ∧ z ρ / D ρ < r) ∧
              (∀ᶠ ρ in 𝓝[>] α, l < z ρ / D ρ ∧ z ρ / D ρ < r) := fun l r hl hr ↦ by
          let L₁ := (l + m₀) / 2
          have hL₁_gt : l < L₁ := by dsimp [L₁]; linarith
          have hL₁_lt : L₁ < m₀ := by dsimp [L₁]; linarith
          have hL₁_neg : L₁ < 0 := hL₁_lt.trans hm₀_neg
          have h1 : (derivWithin f (Icc 0 1) α - c) - g α / L₁ < 0 := by
            have hinv : 1 / m₀ < 1 / L₁ := (one_div_lt_one_div_of_neg hm₀_neg hL₁_neg).mpr hL₁_lt
            have hmul := mul_lt_mul_of_pos_left hinv hgα
            rw [show g α * (1 / m₀) = derivWithin f (Icc 0 1) α - c by
              dsimp [m₀]; field_simp [(sub_neg.mpr hc_gt).ne], mul_one_div] at hmul
            linarith
          let L₂ := (m₀ + min r (m₀ / 2)) / 2
          have hL₂_gt : m₀ < L₂ := by
            have : m₀ < min r (m₀ / 2) := lt_min hr (by linarith)
            dsimp [L₂]; linarith
          have hL₂_neg : L₂ < 0 := by
            have : min r (m₀ / 2) ≤ m₀ / 2 := min_le_right _ _
            dsimp [L₂]; linarith
          have hL₂_lt_r : L₂ < r := by
            have : min r (m₀ / 2) ≤ r := min_le_left _ _
            dsimp [L₂]; linarith
          have h2 : 0 < (derivWithin f (Icc 0 1) α - c) - g α / L₂ := by
            have hinv : 1 / L₂ < 1 / m₀ := (one_div_lt_one_div_of_neg hL₂_neg hm₀_neg).mpr hL₂_gt
            have hmul := mul_lt_mul_of_pos_left hinv hgα
            rw [show g α * (1 / m₀) = derivWithin f (Icc 0 1) α - c by
              dsimp [m₀]; field_simp [(sub_neg.mpr hc_gt).ne], mul_one_div] at hmul
            linarith
          obtain ⟨hloL, hloR⟩ := hlb L₁ hL₁_neg h1
          obtain ⟨hhiL, hhiR⟩ := hub L₂ hL₂_neg h2
          exact ⟨(hloL.and hhiL).mono fun _ ⟨a1, a2⟩ ↦ ⟨hL₁_gt.trans_le a1, a2.trans_lt hL₂_lt_r⟩,
            (hloR.and hhiR).mono fun _ ⟨a1, a2⟩ ↦ ⟨hL₁_gt.trans_le a1, a2.trans_lt hL₂_lt_r⟩⟩
        exact ⟨tendsto_order.2
            ⟨fun l hl ↦ ((hord l (m₀ + 1) hl (by linarith)).1).mono fun _ h ↦ h.1,
             fun r hr ↦ ((hord (m₀ - 1) r (by linarith) hr).1).mono fun _ h ↦ h.2⟩,
          tendsto_order.2
            ⟨fun l hl ↦ ((hord l (m₀ + 1) hl (by linarith)).2).mono fun _ h ↦ h.1,
             fun r hr ↦ ((hord (m₀ - 1) r (by linarith) hr).2).mono fun _ h ↦ h.2⟩⟩
      have hR_sl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hlim_both.1
      have hL_sl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hlim_both.2
      rw [show m₀ = g α / charRootAlphaMinus f D g α c by rw [hm_eq]] at hR_sl hL_sl
      exact ⟨tendsto_ereal_slopes_coe_iff_hasDerivAt.mp ⟨hR_sl, hL_sl⟩, hR_sl, hL_sl⟩
  · obtain ⟨hub, _⟩ := degen_flux_div_D_bounds_alpha_gt hs hαγ hd0 hz
    have hbnd : ∀ B : ℝ, (∀ᶠ ρ in 𝓝[<] α, z ρ / D ρ ≤ B) ∧ (∀ᶠ ρ in 𝓝[>] α, z ρ / D ρ ≤ B) :=
      fun B ↦ by
        let L := min B (-1); have hL : L < 0 := (min_le_right B (-1)).trans_lt (by norm_num)
        have hpos : 0 < (derivWithin f (Icc 0 1) α - c) - g α / L := by
          have : -(g α / L) = g α / (-L) := by ring
          linarith [div_pos hgα (neg_pos.mpr hL)]
        exact ⟨((hub L hL hpos).1).mono fun _ h ↦ h.trans (min_le_left _ _),
          ((hub L hL hpos).2).mono fun _ h ↦ h.trans (min_le_left _ _)⟩
    have hbot_L := tendsto_coe_ereal_iff_atBot.mpr (tendsto_atBot.2 fun B ↦ (hbnd B).1)
    have hbot_R := tendsto_coe_ereal_iff_atBot.mpr (tendsto_atBot.2 fun B ↦ (hbnd B).2)
    have hR_sl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hbot_L
    have hL_sl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hbot_R
    have hpunc := tendsto_ereal_slopes_bot_iff_punctured.mp ⟨hR_sl, hL_sl⟩
    have hsharp := isSharpTWAt_of_not_differentiableAt_alpha hs hαγ.ne' hwf hξ_α
      (not_differentiableAt_of_ereal_slope_nhdsGT_bot hR_sl)
    exact ⟨hpunc, hR_sl, hL_sl, hsharp.1, hsharp.2⟩

end CaseAlphaGtGamma

/-! ### 4. Plateau Endpoints and Proposition A.1 `(b)` (`α = γ`) -/

section CaseAlphaEqGamma

/-- Left endpoint `ξ_α^1 := sup {ξ : φ(ξ) > α}` of the `α`-level set of a profile `φ`. -/
def alphaPlateauLeft (φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup (φ ⁻¹' Ioi α)

theorem alphaPlateauLeft_def (φ : ℝ → ℝ) :
    alphaPlateauLeft φ = fun α ↦ sSup (φ ⁻¹' Ioi α) := by rfl

@[simp, grind =]
theorem alphaPlateauLeft_apply (φ : ℝ → ℝ) (α : ℝ) :
    alphaPlateauLeft φ α = sSup (φ ⁻¹' Ioi α) := by rfl

/-- Right endpoint `ξ_α^2 := inf {ξ : φ(ξ) < α}` of the `α`-level set of a profile `φ`. -/
def alphaPlateauRight (φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf (φ ⁻¹' Iio α)

theorem alphaPlateauRight_def (φ : ℝ → ℝ) :
    alphaPlateauRight φ = fun α ↦ sInf (φ ⁻¹' Iio α) := by rfl

@[simp, grind =]
theorem alphaPlateauRight_apply (φ : ℝ → ℝ) (α : ℝ) :
    alphaPlateauRight φ α = sInf (φ ⁻¹' Iio α) := by rfl

/-- Level-set characterization of `[alphaPlateauLeft φ α, alphaPlateauRight φ α]` for any
wavefront `φ` and `α ∈ (0, 1)`. -/
theorem alphaPlateau_bounds {f D g : ℝ → ℝ} {c α : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront f D g c φ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    alphaPlateauLeft φ α ≤ alphaPlateauRight φ α ∧
      (∀ ξ < alphaPlateauLeft φ α, α < φ ξ) ∧
      (∀ ξ ∈ Icc (alphaPlateauLeft φ α) (alphaPlateauRight φ α), φ ξ = α) ∧
      (∀ ξ > alphaPlateauRight φ α, φ ξ < α) := by
  obtain ⟨a, b, hab, hgt_a, hIcc, hlt_b⟩ := wavefront_level_bounds_eq hwf hα
  have hpreL : φ ⁻¹' Ioi α = Iio a := by
    ext ξ; simp only [mem_preimage, mem_Ioi, mem_Iio]
    refine ⟨fun h ↦ lt_of_not_ge fun hge ↦ h.not_ge ?_, hgt_a ξ⟩
    rw [← hIcc a ⟨le_rfl, hab⟩]; exact hwf.antitone hge
  have hpreR : φ ⁻¹' Iio α = Ioi b := by
    ext ξ; simp only [mem_preimage, mem_Iio, mem_Ioi]
    refine ⟨fun h ↦ lt_of_not_ge fun hle ↦ h.not_ge ?_, hlt_b ξ⟩
    rw [← hIcc b ⟨hab, le_rfl⟩]; exact hwf.antitone hle
  have hL : alphaPlateauLeft φ α = a := by rw [alphaPlateauLeft_apply, hpreL, csSup_Iio]
  have hR : alphaPlateauRight φ α = b := by rw [alphaPlateauRight_apply, hpreR, csInf_Ioi]
  rw [hL, hR]; exact ⟨hab, hgt_a, hIcc, hlt_b⟩

/-- Reusable left-branch asymptotics on `(0, α)` when `α ≤ γ`: maps `ODE.rightZeroSol` asymptotics
at `(1 - α)⁺` to `z(ρ) / (ρ - α)` as `ρ → α⁻`. -/
theorem leftBranch_tendsto_div_sub_of_le {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hz : LeftBranchSol f D g α c z) :
    ((c : EReal) < critSpeedC11 f D g α γ →
      Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 (charRootAlphaMinus f D g α c))) ∧
    ((c : EReal) = critSpeedC11 f D g α γ →
      Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 (charRootAlphaPlus f D g α c))) := by
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ
  have hq0 : negReflFun (fun φ ↦ D φ * g φ) (1 - α) = 0 := by
    simp [negReflFun_apply, hs.diffusivity.apply_alpha]
  have hq_deriv : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ)
      (deriv D α * g α) (Ici (1 - α)) (1 - α) :=
    (((hasDerivAt_Dg_alpha hs).comp_of_eq (1 - α) ((hasDerivAt_id' (1 - α)).const_sub 1)
      (sub_sub_cancel 1 α).symm).neg.congr_deriv (by ring)).hasDerivWithinAt.congr
      (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
  have heq := ODE.eqOn_rightZeroSol_of_right_zero hhL hqL hqLp
    ((reflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨hz.1, hz.2.1, hz.2.2.2.2⟩)
    (by simp [reflFun_apply, hz.2.2.1])
  have hmap : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] α) (𝓝[>] (1 - α)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hρ ↦ by
        have hlt : _ < α := mem_Iio.mp hρ; change 1 - α < 1 - _; linarith)
  have hcongr : ∀ᶠ ρ in 𝓝[<] α,
      -(ODE.rightZeroSol (negReflFun fun φ ↦ D φ * g φ)
          (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 (-c) (1 - ρ) /
          ((1 - ρ) - (1 - α))) = z ρ / (ρ - α) := by
    filter_upwards [Ioo_mem_nhdsLT hs.diffusivity.alpha_pos] with ρ hρ
    have hpt := heq (x := 1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    rw [reflFun_apply, sub_sub_cancel] at hpt
    rw [← hpt, show (1 - ρ) - (1 - α) = -(ρ - α) by ring, div_neg, neg_neg]
  have hh0 : negReflFun (derivWithin f (Icc 0 1)) (1 - α) = -derivWithin f (Icc 0 1) α := by
    simp [negReflFun_apply]
  constructor
  · intro hlt
    have hth_lt : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 < ((-c : ℝ) : EReal) := by
      rw [critSpeedC11_apply, max_reflPt_of_le hαγ,
        show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff] at hlt
      exact hlt
    have hlim := ((ODE.tendsto_rightZeroSol_div_sub_of_shootingThreshold_lt h1α hhL hqL hqLp
      hq0 hq_deriv hth_lt).comp hmap).neg
    rw [hh0, neg_neg, ← charRootAlphaMinus_eq_charSlopeMinus] at hlim
    exact hlim.congr' hcongr
  · intro heq_c
    have hth_eq : ((-c : ℝ) : EReal) = ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 := by
      have hneg := congrArg Neg.neg heq_c
      rw [critSpeedC11_apply, max_reflPt_of_le hαγ, neg_neg] at hneg
      rwa [EReal.coe_neg]
    have hlim := ((ODE.tendsto_rightZeroSol_div_sub_of_eq_shootingThreshold h1α hhL hqL hqLp
      hq0 hq_deriv hth_eq).comp hmap).neg
    rw [hh0, neg_neg, ← charRootAlphaPlus_eq_charSlopePlus] at hlim
    exact hlim.congr' hcongr

private lemma leftBranch_tendsto_div_D_zero_alpha_eq {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hlt : (c : EReal) < critSpeedC11 f D g α γ) (hz : IsFirstOrderRedSol f D g α c z) :
    Tendsto (fun ρ ↦ z ρ / D ρ) (𝓝[<] α) (𝓝 0) := by
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ.le
  have hth_lt : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
      (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 < ((-c : ℝ) : EReal) := by
    rw [critSpeedC11_apply, max_reflPt_of_le hαγ.le,
      show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff] at hlt
    exact hlt
  have hc_lt_hα : 0 < derivWithin f (Icc 0 1) α - c := by
    have hle := (ODE.coe_apply_left_le_shootingThreshold h1α hhL hqL hqLp).trans_lt hth_lt
    rw [negReflFun_apply, sub_sub_cancel, EReal.coe_lt_coe_iff] at hle; linarith
  have hgα0 : g α = 0 := hαγ ▸ hs.reaction.map_gamma
  have hm0 : charRootAlphaMinus f D g α c = 0 := by
    rw [charRootAlphaMinus_apply, hgα0, mul_zero, sub_zero,
      Real.sqrt_sq_eq_abs, abs_of_pos hc_lt_hα]; ring
  have hz_sub : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 0) :=
    hm0 ▸ (leftBranch_tendsto_div_sub_of_le hs hαγ.le (redSol_extract_left hs hz)).1 hlt
  rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
  · have hD_lim := (tendsto_D_div_sub_punctured hs.diffusivity).mono_left
      (nhdsWithin_mono α fun _ h ↦ (mem_Iio.mp h).ne)
    have hdiv : Tendsto (fun ρ ↦ (z ρ / (ρ - α)) / (D ρ / (ρ - α))) (𝓝[<] α) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hz_sub.div hD_lim hd_lt.ne
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.diffusivity.alpha_pos] with ρ hρ
    field_simp [(sub_neg.mpr hρ.2).ne, (hs.diffusivity.pos_left hρ).ne']
  · obtain ⟨hz_c, hz_neg, _, _, hzα, _, hz_ode⟩ := isFirstOrderRedSol_iff.mp hz
    have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
    have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
    have hg_at := hs.reaction.continuousOn.continuousAt hm_nhds
    have hD'_at := continuousAt_deriv_D_alpha hs.diffusivity
    refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · let ε := -l / 2; have hε : 0 < ε := by dsimp [ε]; linarith
      let Δ := derivWithin f (Icc 0 1) α - c
      have hG_at : ContinuousAt
          (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) + g ρ / ε + ε * deriv D ρ) α :=
        ((hh_at.sub continuousAt_const).add (hg_at.div_const ε)).add
          (continuousAt_const.mul hD'_at)
      have hG_pos : 0 < (derivWithin f (Icc 0 1) α - c) + g α / ε + ε * deriv D α := by
        rw [hgα0, hd_eq, zero_div, mul_zero, add_zero, add_zero]; exact hc_lt_hα
      have hev1 : ∀ᶠ ρ in 𝓝[<] α,
          0 < (derivWithin f (Icc 0 1) ρ - c) + g ρ / ε + ε * deriv D ρ ∧
            Δ * (3 / 4) < derivWithin f (Icc 0 1) ρ - c ∧
            -g ρ < ε * (Δ / 2) ∧ z ρ / (ρ - α) < Δ / 4 := by
        have hg_ev : ∀ᶠ ρ in 𝓝 α, -g ρ < ε * (Δ / 2) :=
          (continuous_neg.continuousAt.comp hg_at).eventually
            (Iio_mem_nhds (by change -g α < _; rw [hgα0, neg_zero]; positivity))
        have hh_ev : ∀ᶠ ρ in 𝓝 α, Δ * (3 / 4) < derivWithin f (Icc 0 1) ρ - c :=
          (hh_at.sub continuousAt_const).eventually (Ioi_mem_nhds (by dsimp [Δ]; linarith))
        have h3 := (hG_at.eventually (Ioi_mem_nhds hG_pos)).and (hh_ev.and hg_ev)
        exact ((h3.filter_mono nhdsWithin_le_nhds).and
          (hz_sub.eventually (Iio_mem_nhds (by dsimp [Δ]; linarith)))).mono
          fun _ ⟨⟨a1, a2, a3⟩, a4⟩ ↦ ⟨a1, a2, a3, a4⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev1
      let ρ₀ := max (α / 2) (α - δ / 2)
      have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (half_pos hs.diffusivity.alpha_pos) (le_max_left _ _)
      have hρ₀_lt : ρ₀ < α := max_lt (half_lt_self hs.diffusivity.alpha_pos) (by linarith)
      have hsub_ball : ∀ ρ ∈ Ico ρ₀ α, ρ ∈ Metric.ball α δ ∩ Iio α := fun ρ hρ ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
        linarith [hρ.1, le_max_right (α / 2) (α - δ / 2)], hρ.2⟩
      obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope z hρ₀_lt
        (hz_c.mono (Icc_subset_Icc hρ₀_pos.le hs.diffusivity.alpha_lt_one.le))
        fun ρ hρ ↦ (hz_ode ρ ⟨⟨hρ₀_pos.trans hρ.1, hρ.2.trans hs.diffusivity.alpha_lt_one⟩,
          hρ.2.ne⟩).differentiableAt.differentiableWithinAt
      have hθ_01 : θ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hρ₀_pos.trans hθ.1, hθ.2.trans hs.diffusivity.alpha_lt_one⟩
      have hθ_prop := hδ_sub (hsub_ball θ (Ioo_subset_Ico_self hθ))
      have hρ₀_prop := hδ_sub (hsub_ball ρ₀ ⟨le_rfl, hρ₀_lt⟩)
      rw [hzα, zero_sub, show α - ρ₀ = -(ρ₀ - α) by ring, neg_div_neg_eq,
        (hz_ode θ ⟨hθ_01, hθ.2.ne⟩).deriv] at hsl
      have hquot_gt : Δ / 2 < D θ * (-g θ) / (-z θ) := by
        rw [show D θ * (-g θ) / (-z θ) = D θ * g θ / z θ by rw [mul_neg, neg_div_neg_eq]]
        linarith [hθ_prop.2.1, hρ₀_prop.2.2.2]
      have hzθ_neg : 0 < -z θ := neg_pos.mpr (hz_neg θ ⟨hθ_01.1, hθ.2⟩)
      have hDθ_pos : 0 < D θ := hs.diffusivity.pos_left ⟨hθ_01.1, hθ.2⟩
      have huθ_pos : 0 ≤ z θ + ε * D θ := by
        have h1 := (lt_div_iff₀ hzθ_neg).mp hquot_gt
        have h2 := mul_lt_mul_of_pos_left hθ_prop.2.2.1 hDθ_pos
        have hΔ2 : 0 < Δ / 2 := by dsimp [Δ]; linarith
        have h3 : (-z θ) * (Δ / 2) < (ε * D θ) * (Δ / 2) := by linarith
        linarith [lt_of_mul_lt_mul_right h3 hΔ2.le]
      have hu_nn := nonneg_on_Ioo_of_left_nonneg (a := θ) (b := α) (u := fun ρ ↦ z ρ + ε * D ρ)
        ((hz_c.mono (Icc_subset_Icc hθ_01.1.le hs.diffusivity.alpha_lt_one.le)).add
          (continuousOn_const.mul (hs.diffusivity.continuousOn.mono
            (Icc_subset_Icc hθ_01.1.le hs.diffusivity.alpha_lt_one.le))))
        huθ_pos fun ρ hρ hu_neg ↦ by
          have hρ01 : ρ ∈ Ioo (0 : ℝ) 1 :=
            ⟨hθ_01.1.trans hρ.1, hρ.2.trans hs.diffusivity.alpha_lt_one⟩
          have hd_u : HasDerivAt (fun t ↦ z t + ε * D t)
              (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ + ε * deriv D ρ) ρ :=
            (hz_ode ρ ⟨hρ01, hρ.2.ne⟩).add ((hasDerivAt_D_on_Ioo hs.diffusivity hρ01).const_mul ε)
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hD_pos := hs.diffusivity.pos_left ⟨hρ01.1, hρ.2⟩
          have hg_neg := hs.reaction.neg_left ⟨hρ01.1, hαγ ▸ hρ.2⟩
          have hq_le : D ρ * g ρ / z ρ ≤ (-g ρ) / ε := by
            have h1 : D ρ * (-g ρ) / (-z ρ) ≤ D ρ * (-g ρ) / (ε * D ρ) :=
              div_le_div_of_nonneg_left (mul_pos hD_pos (neg_pos.mpr hg_neg)).le
                (mul_pos hε hD_pos) (by linarith)
            rw [mul_comm ε (D ρ), mul_div_mul_left _ _ hD_pos.ne',
              show D ρ * (-g ρ) / (-z ρ) = D ρ * g ρ / z ρ by rw [mul_neg, neg_div_neg_eq]] at h1
            exact h1
          have hp := (hδ_sub (hsub_ball ρ ⟨hθ.1.le.trans hρ.1.le, hρ.2⟩)).1
          have hrew : (-g ρ) / ε = -(g ρ / ε) := by ring
          linarith
      filter_upwards [Ioo_mem_nhdsLT hθ.2] with ρ hρ
      have hD_pos := hs.diffusivity.pos_left ⟨hθ_01.1.trans hρ.1, hρ.2⟩
      have hge := (le_div_iff₀ hD_pos).mpr (by linarith [hu_nn ρ hρ] : -ε * D ρ ≤ z ρ)
      dsimp [ε] at hge; linarith
    · filter_upwards [Ioo_mem_nhdsLT hs.diffusivity.alpha_pos] with ρ hρ
      exact (div_neg_of_neg_of_pos (hz_neg ρ hρ) (hs.diffusivity.pos_left hρ)).trans hr

private lemma rightBranch_tendsto_div_sub_alpha_eq {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hc : c ≤ derivWithin f (Icc 0 1) α) (hz : IsFirstOrderRedSol f D g α c z) :
    Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α) (𝓝 (derivWithin f (Icc 0 1) α - c)) := by
  obtain ⟨hz_c, _, hz_pos, _, hzα, _, hz_ode⟩ := isFirstOrderRedSol_iff.mp hz
  have hgα0 : g α = 0 := hαγ ▸ hs.reaction.map_gamma
  have hq_punc : Tendsto (fun ρ ↦ D ρ * g ρ / (ρ - α)) (𝓝[≠] α) (𝓝 0) := by
    simpa [hgα0] using tendsto_Dg_div_sub_punctured hs
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt
    (Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one)
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
  · rcases le_or_gt l 0 with hl0 | hl_pos
    · filter_upwards [Ioo_mem_nhdsGT hs.diffusivity.alpha_lt_one] with ρ hρ
      exact hl0.trans_lt (div_pos (hz_pos ρ hρ) (sub_pos.mpr hρ.1))
    · let K := (l + (derivWithin f (Icc 0 1) α - c)) / 2
      have hK_gt : K < derivWithin f (Icc 0 1) α - c := by dsimp [K]; linarith
      obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        ((hh_at.sub continuousAt_const).eventually (Ioi_mem_nhds hK_gt))
      let ρ₁ := min 1 (α + δ / 2)
      have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
      have hu_ge := nonneg_on_Ioo_of_left_nonneg (a := α) (b := ρ₁)
        (u := fun ρ ↦ z ρ - K * (ρ - α))
        ((hz_c.mono (Icc_subset_Icc hs.diffusivity.alpha_pos.le (min_le_left _ _))).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (by simp [hzα]) fun ρ hρ _ ↦ by
          have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
          have hd_u : HasDerivAt (fun t ↦ z t - K * (t - α))
              (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - K) ρ :=
            (hz_ode ρ ⟨⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩, hρ1.1.ne'⟩).sub
              (((hasDerivAt_id' ρ).sub_const α).const_mul K |>.congr_deriv (by ring))
          refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
          have hDg_neg : D ρ * g ρ < 0 := mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ1)
            (hs.reaction.pos_right ⟨hαγ ▸ hρ1.1, hρ1.2⟩)
          have hq_neg : D ρ * g ρ / z ρ < 0 := div_neg_of_neg_of_pos hDg_neg (hz_pos ρ hρ1)
          have hb : K < derivWithin f (Icc 0 1) ρ - c := mem_Ioi.mp (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
            linarith [hρ.2, min_le_right 1 (α + δ / 2)]))
          linarith
      filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
      have hge : K ≤ z ρ / (ρ - α) :=
        (le_div_iff₀ (sub_pos.mpr hρ.1)).mpr (by linarith [hu_ge ρ hρ])
      dsimp [K] at hge; linarith
  · let K := ((derivWithin f (Icc 0 1) α - c) + r) / 2
    have hK_pos : 0 < K := by dsimp [K]; linarith
    have hF_lim : Tendsto
        (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - (D ρ * g ρ / (ρ - α)) / K) (𝓝[≠] α)
        (𝓝 (derivWithin f (Icc 0 1) α - c)) := by
      simpa using ((hh_at.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).sub
        (hq_punc.div_const K)
    obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hF_lim.eventually
      (Iio_mem_nhds (show derivWithin f (Icc 0 1) α - c < K by dsimp [K]; linarith)))
    let ρ₁ := min 1 (α + δ / 2)
    have hρ₁_gt : α < ρ₁ := lt_min hs.diffusivity.alpha_lt_one (by linarith)
    have hu_le := nonpos_on_Ioo_of_left_nonpos (a := α) (b := ρ₁)
      (u := fun ρ ↦ z ρ - K * (ρ - α))
      ((hz_c.mono (Icc_subset_Icc hs.diffusivity.alpha_pos.le (min_le_left _ _))).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (by simp [hzα]) fun ρ hρ hu_pos ↦ by
        have hρ1 : ρ ∈ Ioo α 1 := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
        have hd_u : HasDerivAt (fun t ↦ z t - K * (t - α))
            (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - K) ρ :=
          (hz_ode ρ ⟨⟨hs.diffusivity.alpha_pos.trans hρ1.1, hρ1.2⟩, hρ1.1.ne'⟩).sub
            (((hasDerivAt_id' ρ).sub_const α).const_mul K |>.congr_deriv (by ring))
        refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
        have hDg_neg : D ρ * g ρ < 0 := mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ1)
          (hs.reaction.pos_right ⟨hαγ ▸ hρ1.1, hρ1.2⟩)
        have hq_ge : (D ρ * g ρ / (ρ - α)) / K ≤ D ρ * g ρ / z ρ := by
          have h1 : (-(D ρ * g ρ)) / z ρ ≤ (-(D ρ * g ρ)) / (K * (ρ - α)) :=
            div_le_div_of_nonneg_left (neg_pos.mpr hDg_neg).le
              (mul_pos hK_pos (sub_pos.mpr hρ.1)) (by linarith)
          have h2 : (-(D ρ * g ρ)) / (K * (ρ - α)) = -((D ρ * g ρ / (ρ - α)) / K) := by
            field_simp [hK_pos.ne', (sub_pos.mpr hρ.1).ne']
          rw [neg_div] at h1; linarith
        have hb := mem_Iio.mp (hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
          linarith [hρ.2, min_le_right 1 (α + δ / 2)], hρ.1.ne'⟩)
        linarith
    filter_upwards [Ioo_mem_nhdsGT hρ₁_gt] with ρ hρ
    have hle : z ρ / (ρ - α) ≤ K :=
      (div_le_iff₀ (sub_pos.mpr hρ.1)).mpr (by linarith [hu_le ρ hρ])
    dsimp [K] at hle; linarith

/-- **Regularity at `α` for `α = γ`**: characterizes the plateau
`[alphaPlateauLeft φ α, alphaPlateauRight φ α]` and all four one-sided derivative regimes
`(i)`–`(iv)` at `ξ_α^2 = alphaPlateauRight φ α` and `ξ_α^1 = alphaPlateauLeft φ α`. -/
theorem prop_reg_alpha_eq {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) (hwf : IsWavefront f D g c φ) :
    let ξ₁ := alphaPlateauLeft φ α
    let ξ₂ := alphaPlateauRight φ α
    ξ₁ ≤ ξ₂ ∧ (∀ ξ < ξ₁, α < φ ξ) ∧ (∀ ξ ∈ Icc ξ₁ ξ₂, φ ξ = α) ∧ (∀ ξ > ξ₂, φ ξ < α) ∧
      ((c : EReal) < critSpeedC11 f D g α γ →
        HasDerivWithinAt φ 0 (Ici ξ₂) ξ₂ ∧
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ₂) / (ξ - ξ₂) : ℝ) : EReal)) (𝓝[>] ξ₂)
            (𝓝 ((0 : ℝ) : EReal))) ∧
      ((c : EReal) = critSpeedC11 f D g α γ → c < derivWithin f (Icc 0 1) α →
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ₂) / (ξ - ξ₂) : ℝ) : EReal)) (𝓝[>] ξ₂)
          (𝓝 (degenSlopeVal D α ((derivWithin f (Icc 0 1) α - c) / deriv D α)))) ∧
      (c = derivWithin f (Icc 0 1) α → deriv D α < 0 →
        HasDerivWithinAt φ 0 (Iic ξ₁) ξ₁ ∧
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ₁) / (ξ - ξ₁) : ℝ) : EReal)) (𝓝[<] ξ₁)
            (𝓝 ((0 : ℝ) : EReal))) ∧
      (c < derivWithin f (Icc 0 1) α →
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ₁) / (ξ - ξ₁) : ℝ) : EReal)) (𝓝[<] ξ₁)
          (𝓝 (degenSlopeVal D α ((derivWithin f (Icc 0 1) α - c) / deriv D α)))) := by
  intro ξ₁ ξ₂
  obtain ⟨hle, hgt₁, hIcc, hlt₂⟩ := alphaPlateau_bounds hwf hs.diffusivity.alpha_mem
  obtain ⟨z, hz, hflux⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf
  have hφ₁ : φ ξ₁ = α := hIcc ξ₁ ⟨le_rfl, hle⟩
  have hφ₂ : φ ξ₂ = α := hIcc ξ₂ ⟨hle, le_rfl⟩
  have hgα0 : g α = 0 := hαγ ▸ hs.reaction.map_gamma
  refine ⟨hle, hgt₁, hIcc, hlt₂, ?_, ?_, ?_, ?_⟩
  · intro hc_lt
    have hlim0 := tendsto_coe_ereal_iff_nhds.mpr
      (leftBranch_tendsto_div_D_zero_alpha_eq hs hαγ hc_lt hz)
    have hsl := wavefront_right_slope_of_flux_ratio hs hwf hflux hφ₂ hlt₂ hlim0
    exact ⟨tendsto_ereal_slope_nhdsGT_coe_iff.mp hsl, hsl⟩
  · intro hc_eq hc_lt_hα
    have hp_eq : charRootAlphaPlus f D g α c = derivWithin f (Icc 0 1) α - c := by
      rw [charRootAlphaPlus_apply, hgα0, mul_zero, sub_zero,
        Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hc_lt_hα)]; ring
    have hz_sub := hp_eq ▸
      (leftBranch_tendsto_div_sub_of_le hs hαγ.le (redSol_extract_left hs hz)).2 hc_eq
    have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos (z := z) hs.diffusivity
      (sub_pos.mpr hc_lt_hα)).1 hz_sub
    exact wavefront_right_slope_of_flux_ratio hs hwf hflux hφ₂ hlt₂ hlim
  · intro hc_eq hd_lt
    have hz_sub := rightBranch_tendsto_div_sub_alpha_eq hs hαγ hc_eq.le hz
    rw [hc_eq, sub_self] at hz_sub
    have hD_lim := (tendsto_D_div_sub_punctured hs.diffusivity).mono_left
      (nhdsWithin_mono α fun _ h ↦ (mem_Ioi.mp h).ne')
    have hquot : Tendsto (fun ρ ↦ (z ρ / (ρ - α)) / (D ρ / (ρ - α))) (𝓝[>] α) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hz_sub.div hD_lim hd_lt.ne
    have hdiv0 : Tendsto (fun ρ ↦ z ρ / D ρ) (𝓝[>] α) (𝓝 0) :=
      hquot.congr' (eventually_of_mem (Ioo_mem_nhdsGT hs.diffusivity.alpha_lt_one) fun ρ hρ ↦ by
        field_simp [(sub_pos.mpr hρ.1).ne', (hs.diffusivity.neg_right hρ).ne])
    have hsl := wavefront_left_slope_of_flux_ratio hs hwf hflux hφ₁ hgt₁
      (tendsto_coe_ereal_iff_nhds.mpr hdiv0)
    exact ⟨tendsto_ereal_slope_nhdsLT_coe_iff.mp hsl, hsl⟩
  · intro hc_lt_hα
    have hz_sub := rightBranch_tendsto_div_sub_alpha_eq hs hαγ hc_lt_hα.le hz
    have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos (z := z) hs.diffusivity
      (sub_pos.mpr hc_lt_hα)).2 hz_sub
    exact wavefront_left_slope_of_flux_ratio hs hwf hflux hφ₁ hgt₁ hlim

end CaseAlphaEqGamma

end Papers.arxiv_2107_10530

end
