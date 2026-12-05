module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2108_06416.DimensionRunawayCounterexample

/-!
# Narrowing-Channel Planar Vector Field and Jacobian API (`arXiv:2108.06416v8`)

Defines the `C¹` planar narrowing-channel vector field `narrowingChannelField` together with its
Hermite cubic ramp `narrowingChannelEta`, channel bump `narrowingChannelPsi`, exact spatial
Fréchet derivative `narrowingChannelJac`, joint continuity, tail `-id` reduction, and polynomial
radial operator-norm bound `narrowingChannelJacBound`.

## Main declarations

* `Papers.«arxiv-2108.06416».narrowingChannelEta`,
  `Papers.«arxiv-2108.06416».narrowingChannelPsi`,
  `Papers.«arxiv-2108.06416».narrowingChannelField`:
  `C¹` planar narrowing-channel vector field and its `C¹` cutoff components.
* `Papers.«arxiv-2108.06416».narrowingChannelJac`,
  `Papers.«arxiv-2108.06416».hasFDerivAt_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».fderiv_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».narrowingChannelJac_of_le_one`,
  `Papers.«arxiv-2108.06416».continuous_narrowingChannelJac`,
  `Papers.«arxiv-2108.06416».narrowingChannelJacBound`,
  `Papers.«arxiv-2108.06416».norm_narrowingChannelJac_le`,
  `Papers.«arxiv-2108.06416».continuous_uncurry_narrowingChannelField`:
  spatial Fréchet derivative, continuity, `-id` tail identity, and radial norm bound.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Section 3 (`\label{inyectividad}`, `\label{auxiliar-G}`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section NarrowingChannelField

private lemma euc_single_self {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma euc_single_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
  simp [h]

private lemma norm_euc_single {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

private lemma abs_apply_le_norm {n : ℕ} (x : Euc n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Smooth `C¹` ramp `η(s) = 1 - bnnmycCutoff s`: `0` on `(-∞, 1]`, `1` on `[2, +∞)`. -/
noncomputable def narrowingChannelEta (s : ℝ) : ℝ := 1 - bnnmycCutoff s

/-- Definitional unfolding of `narrowingChannelEta`. -/
theorem narrowingChannelEta_def (s : ℝ) :
    narrowingChannelEta s = 1 - bnnmycCutoff s := by
  unfold narrowingChannelEta; rfl

/-- `narrowingChannelEta` vanishes on `(-∞, 1]`. -/
@[simp] theorem narrowingChannelEta_of_le_one {s : ℝ} (hs : s ≤ 1) :
    narrowingChannelEta s = 0 := by
  simp [narrowingChannelEta, bnnmycCutoff_of_le_one hs]

/-- `narrowingChannelEta` equals `1` on `[2, +∞)`. -/
@[simp] theorem narrowingChannelEta_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    narrowingChannelEta s = 1 := by
  simp [narrowingChannelEta, bnnmycCutoff_of_two_le hs]

/-- `narrowingChannelEta` is everywhere nonnegative. -/
theorem narrowingChannelEta_nonneg (s : ℝ) : 0 ≤ narrowingChannelEta s := by
  dsimp only [narrowingChannelEta]; linarith [bnnmycCutoff_le_one s]

/-- `narrowingChannelEta` is bounded above by `1`. -/
theorem narrowingChannelEta_le_one (s : ℝ) : narrowingChannelEta s ≤ 1 := by
  dsimp only [narrowingChannelEta]; linarith [bnnmycCutoff_nonneg s]

/-- Smooth `C¹` bump `ψ(s) = bnnmycCutoff (s²)`: `1` at `0`, `0` whenever `s² ≥ 2`. -/
noncomputable def narrowingChannelPsi (s : ℝ) : ℝ := bnnmycCutoff (s ^ 2)

/-- Definitional unfolding of `narrowingChannelPsi`. -/
theorem narrowingChannelPsi_def (s : ℝ) :
    narrowingChannelPsi s = bnnmycCutoff (s ^ 2) := by
  unfold narrowingChannelPsi; rfl

/-- `narrowingChannelPsi` evaluates to `1` at `0`. -/
@[simp] theorem narrowingChannelPsi_zero : narrowingChannelPsi 0 = 1 := by
  simp [narrowingChannelPsi]

/-- `narrowingChannelPsi` vanishes whenever `s² ≥ 2`. -/
@[simp] theorem narrowingChannelPsi_of_two_le_sq {s : ℝ} (hs : 2 ≤ s ^ 2) :
    narrowingChannelPsi s = 0 := by
  simp [narrowingChannelPsi, bnnmycCutoff_of_two_le hs]

/-- `narrowingChannelPsi` is everywhere nonnegative. -/
theorem narrowingChannelPsi_nonneg (s : ℝ) : 0 ≤ narrowingChannelPsi s :=
  bnnmycCutoff_nonneg (s ^ 2)

/-- `narrowingChannelPsi` is bounded above by `1`. -/
theorem narrowingChannelPsi_le_one (s : ℝ) : narrowingChannelPsi s ≤ 1 :=
  bnnmycCutoff_le_one (s ^ 2)

/-- Smooth planar narrowing-channel vector field
`f(t, x₀, x₁) = (-x₀ + x₀² η(e^{-t} x₀) ψ((1 + x₀⁴)(x₁ - 1)), -x₁)`. -/
noncomputable def narrowingChannelField (t : ℝ) (x : Euc 2) : Euc 2 :=
  (-x 0 + (x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
      narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1))) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (-x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `narrowingChannelField`. -/
theorem narrowingChannelField_def (t : ℝ) (x : Euc 2) :
    narrowingChannelField t x =
      (-x 0 + (x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
          narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  unfold narrowingChannelField; rfl

/-- Coordinate `0` value of `narrowingChannelField`. -/
@[simp, grind =] theorem narrowingChannelField_apply_zero (t : ℝ) (x : Euc 2) :
    narrowingChannelField t x 0 =
      -x 0 + (x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
        narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) := by
  simp [narrowingChannelField]

/-- Coordinate `1` value of `narrowingChannelField`. -/
@[simp, grind =] theorem narrowingChannelField_apply_one (t : ℝ) (x : Euc 2) :
    narrowingChannelField t x 1 = -x 1 := by
  simp [narrowingChannelField]

private def narrowingChannelEtaDeriv (s : ℝ) : ℝ := -bnnmycCutoffDeriv s

private lemma continuous_narrowingChannelEtaDeriv : Continuous narrowingChannelEtaDeriv :=
  continuous_bnnmycCutoffDeriv.neg

private lemma narrowingChannelEtaDeriv_of_le_one {s : ℝ} (hs : s ≤ 1) :
    narrowingChannelEtaDeriv s = 0 := by
  simp [narrowingChannelEtaDeriv, bnnmycCutoffDeriv_of_le_one hs]

private lemma abs_narrowingChannelEtaDeriv_le (s : ℝ) :
    |narrowingChannelEtaDeriv s| ≤ 3 / 2 := by
  rw [narrowingChannelEtaDeriv, abs_neg]; exact abs_bnnmycCutoffDeriv_le s

private lemma hasDerivAt_narrowingChannelEta (s : ℝ) :
    HasDerivAt narrowingChannelEta (narrowingChannelEtaDeriv s) s :=
  (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_bnnmycCutoff s) |>.congr_deriv (by
    simp [narrowingChannelEtaDeriv])

private lemma continuous_narrowingChannelEta : Continuous narrowingChannelEta :=
  Differentiable.continuous fun s ↦ (hasDerivAt_narrowingChannelEta s).differentiableAt

private def narrowingChannelPsiDeriv (s : ℝ) : ℝ := bnnmycCutoffDeriv (s ^ 2) * (2 * s)

private lemma continuous_narrowingChannelPsiDeriv : Continuous narrowingChannelPsiDeriv :=
  (continuous_bnnmycCutoffDeriv.comp (continuous_pow 2)).mul (continuous_const.mul continuous_id)

private lemma abs_narrowingChannelPsiDeriv_le (s : ℝ) :
    |narrowingChannelPsiDeriv s| ≤ 6 := by
  by_cases hs2 : 2 ≤ s ^ 2
  · simp [narrowingChannelPsiDeriv, bnnmycCutoffDeriv_of_two_le hs2]
  · have hs_lt : s ^ 2 < 2 := not_le.mp hs2
    have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcd := abs_bnnmycCutoffDeriv_le (s ^ 2)
    rw [narrowingChannelPsiDeriv, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |bnnmycCutoffDeriv (s ^ 2)| * (2 * |s|)
      _ ≤ (3 / 2) * (2 * 2) := by gcongr
      _ = 6 := by norm_num

private lemma hasDerivAt_narrowingChannelPsi (s : ℝ) :
    HasDerivAt narrowingChannelPsi (narrowingChannelPsiDeriv s) s := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  exact (hasDerivAt_bnnmycCutoff (s ^ 2)).comp s hsq

private lemma continuous_narrowingChannelPsi : Continuous narrowingChannelPsi :=
  Differentiable.continuous fun s ↦ (hasDerivAt_narrowingChannelPsi s).differentiableAt

/-- Explicit spatial Fréchet derivative linear map of `narrowingChannelField t` at `x`. -/
noncomputable def narrowingChannelJac (t : ℝ) (x : Euc 2) : Op 2 :=
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let c₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let a : ℝ := (x 0) ^ 2
  let a' : Euc 2 →L[ℝ] ℝ := (2 * x 0) • c₀
  let b : ℝ := narrowingChannelEta (Real.exp (-t) * x 0)
  let b' : Euc 2 →L[ℝ] ℝ := (narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t)) • c₀
  let u : ℝ := (1 + (x 0) ^ 4) * (x 1 - 1)
  let u' : Euc 2 →L[ℝ] ℝ := (4 * (x 0) ^ 3 * (x 1 - 1)) • c₀ + (1 + (x 0) ^ 4) • c₁
  let c : ℝ := narrowingChannelPsi u
  let c' : Euc 2 →L[ℝ] ℝ := narrowingChannelPsiDeriv u • u'
  (-c₀ + (a * b) • c' + c • (a • b' + b • a')).smulRight e₀ + (-c₁).smulRight e₁

/-- `narrowingChannelField t` has Fréchet derivative `narrowingChannelJac t x` at every `x`. -/
theorem hasFDerivAt_narrowingChannelField (t : ℝ) (x : Euc 2) :
    HasFDerivAt (narrowingChannelField t) (narrowingChannelJac t x) x := by
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let c₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have ha : HasFDerivAt (fun y : Euc 2 ↦ (y 0) ^ 2) ((2 * x 0) • c₀) x := by
    refine ((c₀.hasFDerivAt).pow 2).congr_fderiv ?_
    ext v; simp [c₀, smul_eq_mul]
  have hb_arg : HasFDerivAt (fun y : Euc 2 ↦ Real.exp (-t) * y 0) (Real.exp (-t) • c₀) x :=
    c₀.hasFDerivAt.const_mul (Real.exp (-t))
  have hb : HasFDerivAt (fun y : Euc 2 ↦ narrowingChannelEta (Real.exp (-t) * y 0))
      ((narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t)) • c₀) x := by
    refine ((hasDerivAt_narrowingChannelEta _).hasFDerivAt.comp x hb_arg).congr_fderiv ?_
    ext v; simp [c₀, smul_eq_mul]; ring
  have hu1 : HasFDerivAt (fun y : Euc 2 ↦ 1 + (y 0) ^ 4) ((4 * (x 0) ^ 3) • c₀) x := by
    refine ((hasDerivAt_pow 4 (x 0)).hasFDerivAt.comp x c₀.hasFDerivAt |>.const_add 1).congr_fderiv
      ?_
    ext v; simp [c₀, smul_eq_mul]; ring
  have hu2 : HasFDerivAt (fun y : Euc 2 ↦ y 1 - 1) c₁ x := c₁.hasFDerivAt.sub_const 1
  have hu : HasFDerivAt (fun y : Euc 2 ↦ (1 + (y 0) ^ 4) * (y 1 - 1))
      ((4 * (x 0) ^ 3 * (x 1 - 1)) • c₀ + (1 + (x 0) ^ 4) • c₁) x := by
    refine (hu1.mul hu2).congr_fderiv ?_
    ext v; simp [c₀, c₁, smul_eq_mul]; ring
  have hc : HasFDerivAt (fun y : Euc 2 ↦ narrowingChannelPsi ((1 + (y 0) ^ 4) * (y 1 - 1)))
      (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) •
        ((4 * (x 0) ^ 3 * (x 1 - 1)) • c₀ + (1 + (x 0) ^ 4) • c₁)) x := by
    refine ((hasDerivAt_narrowingChannelPsi _).hasFDerivAt.comp x hu).congr_fderiv ?_
    ext v; simp [c₀, c₁, smul_eq_mul]; ring
  have habc : HasFDerivAt
      (fun y : Euc 2 ↦ (y 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * y 0) *
        narrowingChannelPsi ((1 + (y 0) ^ 4) * (y 1 - 1)))
      (((x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0)) •
          (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) •
            ((4 * (x 0) ^ 3 * (x 1 - 1)) • c₀ + (1 + (x 0) ^ 4) • c₁)) +
        narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) •
          ((x 0) ^ 2 • ((narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t)) • c₀) +
            narrowingChannelEta (Real.exp (-t) * x 0) • ((2 * x 0) • c₀))) x :=
    (ha.mul hb).mul hc
  have hfirst : HasFDerivAt
      (fun y : Euc 2 ↦ -y 0 + (y 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * y 0) *
        narrowingChannelPsi ((1 + (y 0) ^ 4) * (y 1 - 1)))
      (-c₀ +
        ((x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0)) •
          (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) •
            ((4 * (x 0) ^ 3 * (x 1 - 1)) • c₀ + (1 + (x 0) ^ 4) • c₁)) +
        narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) •
          ((x 0) ^ 2 • ((narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t)) • c₀) +
            narrowingChannelEta (Real.exp (-t) * x 0) • ((2 * x 0) • c₀))) x := by
    have hadd := c₀.hasFDerivAt.neg.add habc
    refine hadd.congr_fderiv ?_
    ext v
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  exact (hfirst.smul_const e₀).add (c₁.hasFDerivAt.neg.smul_const e₁)

/-- Exact formula for `fderiv ℝ (narrowingChannelField t) x`. -/
theorem fderiv_narrowingChannelField (t : ℝ) (x : Euc 2) :
    fderiv ℝ (narrowingChannelField t) x = narrowingChannelJac t x :=
  (hasFDerivAt_narrowingChannelField t x).fderiv

/-- When `exp (-t) * x 0 ≤ 1`, `narrowingChannelJac t x` reduces to `-id`. -/
theorem narrowingChannelJac_of_le_one {t : ℝ} {x : Euc 2}
    (hs : Real.exp (-t) * x 0 ≤ 1) :
    narrowingChannelJac t x = (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) := by
  dsimp only [narrowingChannelJac]
  rw [narrowingChannelEta_of_le_one hs, narrowingChannelEtaDeriv_of_le_one hs]
  simp only [mul_zero, zero_smul, add_zero]
  ext v i; fin_cases i <;> simp

/-- Joint continuity of `(t, x) ↦ narrowingChannelJac t x` on `ℝ × Euc 2`. -/
theorem continuous_narrowingChannelJac :
    Continuous fun p : ℝ × Euc 2 ↦ narrowingChannelJac p.1 p.2 := by
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let c₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hx0 : Continuous fun p : ℝ × Euc 2 ↦ p.2 0 := c₀.continuous.comp continuous_snd
  have hx1 : Continuous fun p : ℝ × Euc 2 ↦ p.2 1 := c₁.continuous.comp continuous_snd
  have hexp : Continuous fun p : ℝ × Euc 2 ↦ Real.exp (-p.1) :=
    Real.continuous_exp.comp continuous_fst.neg
  have harg_eta : Continuous fun p : ℝ × Euc 2 ↦ Real.exp (-p.1) * p.2 0 := hexp.mul hx0
  have harg_psi : Continuous fun p : ℝ × Euc 2 ↦ (1 + (p.2 0) ^ 4) * (p.2 1 - 1) :=
    (continuous_const.add (hx0.pow 4)).mul (hx1.sub continuous_const)
  have hL0 : Continuous fun p : ℝ × Euc 2 ↦
      (p.2 0) ^ 2 * narrowingChannelEta (Real.exp (-p.1) * p.2 0) *
        narrowingChannelPsiDeriv ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) *
        (4 * (p.2 0) ^ 3 * (p.2 1 - 1)) :=
    ((hx0.pow 2).mul (continuous_narrowingChannelEta.comp harg_eta)).mul
      (continuous_narrowingChannelPsiDeriv.comp harg_psi) |>.mul
      ((continuous_const.mul (hx0.pow 3)).mul (hx1.sub continuous_const))
  have hL1 : Continuous fun p : ℝ × Euc 2 ↦
      (p.2 0) ^ 2 * narrowingChannelEta (Real.exp (-p.1) * p.2 0) *
        narrowingChannelPsiDeriv ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) * (1 + (p.2 0) ^ 4) :=
    ((hx0.pow 2).mul (continuous_narrowingChannelEta.comp harg_eta)).mul
      (continuous_narrowingChannelPsiDeriv.comp harg_psi) |>.mul
      (continuous_const.add (hx0.pow 4))
  have hL2 : Continuous fun p : ℝ × Euc 2 ↦
      narrowingChannelPsi ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) *
        ((p.2 0) ^ 2 * (narrowingChannelEtaDeriv (Real.exp (-p.1) * p.2 0) * Real.exp (-p.1)) +
          narrowingChannelEta (Real.exp (-p.1) * p.2 0) * (2 * p.2 0)) :=
    (continuous_narrowingChannelPsi.comp harg_psi).mul
      (((hx0.pow 2).mul ((continuous_narrowingChannelEtaDeriv.comp harg_eta).mul hexp)).add
        ((continuous_narrowingChannelEta.comp harg_eta).mul (continuous_const.mul hx0)))
  have hsr : Continuous fun f : Euc 2 →L[ℝ] ℝ ↦ f.smulRight e₀ :=
    ((ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2)).flip e₀).continuous
  have hfun : (fun p : ℝ × Euc 2 ↦ narrowingChannelJac p.1 p.2) = fun p ↦
      ((-1 + (p.2 0) ^ 2 * narrowingChannelEta (Real.exp (-p.1) * p.2 0) *
          narrowingChannelPsiDeriv ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) *
          (4 * (p.2 0) ^ 3 * (p.2 1 - 1)) +
        narrowingChannelPsi ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) *
          ((p.2 0) ^ 2 * (narrowingChannelEtaDeriv (Real.exp (-p.1) * p.2 0) * Real.exp (-p.1)) +
            narrowingChannelEta (Real.exp (-p.1) * p.2 0) * (2 * p.2 0))) • c₀ +
      ((p.2 0) ^ 2 * narrowingChannelEta (Real.exp (-p.1) * p.2 0) *
          narrowingChannelPsiDeriv ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) *
          (1 + (p.2 0) ^ 4)) • c₁).smulRight e₀ + (-c₁).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    ext p v i
    change ((narrowingChannelJac p.1 p.2) v) i = _
    simp only [narrowingChannelJac, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    dsimp only [c₀, c₁, e₀, EuclideanSpace.proj, PiLp.proj]
    ring
  rw [hfun]
  refine (hsr.comp (((continuous_const.add hL0).add hL2).smul continuous_const |>.add
    (hL1.smul continuous_const))).add continuous_const

/-- Polynomial radial bound on `‖narrowingChannelJac t x‖` for `t ≥ 0` and `‖x‖ ≤ R`. -/
noncomputable def narrowingChannelJacBound (R : ℝ) : ℝ :=
  2 + R ^ 2 * (6 * (4 * R ^ 3 * (R + 1) + (1 + R ^ 4))) + (R ^ 2 * 2 + 2 * R)

/-- Definitional unfolding of `narrowingChannelJacBound`. -/
theorem narrowingChannelJacBound_def (R : ℝ) :
    narrowingChannelJacBound R =
      2 + R ^ 2 * (6 * (4 * R ^ 3 * (R + 1) + (1 + R ^ 4))) + (R ^ 2 * 2 + 2 * R) := by
  unfold narrowingChannelJacBound; rfl

/-- `narrowingChannelJacBound R` is nonnegative whenever `R ≥ 0`. -/
theorem narrowingChannelJacBound_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ narrowingChannelJacBound R := by
  dsimp only [narrowingChannelJacBound]; positivity

/-- Operator norm bound `‖narrowingChannelJac t x‖ ≤ narrowingChannelJacBound R` for `t ≥ 0`
and `‖x‖ ≤ R`. -/
theorem norm_narrowingChannelJac_le {R t : ℝ} {x : Euc 2} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hx : ‖x‖ ≤ R) : ‖narrowingChannelJac t x‖ ≤ narrowingChannelJacBound R := by
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euc_single 0
  have he₁ : ‖e₁‖ = 1 := norm_euc_single 1
  have hx0 : |x 0| ≤ R := (abs_apply_le_norm x 0).trans hx
  have hx1 : |x 1| ≤ R := (abs_apply_le_norm x 1).trans hx
  have hx1_sub : |x 1 - 1| ≤ R + 1 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hexp : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  have heta : |narrowingChannelEta (Real.exp (-t) * x 0)| ≤ 1 :=
    (abs_of_nonneg (narrowingChannelEta_nonneg _)).trans_le (narrowingChannelEta_le_one _)
  have heta' : |narrowingChannelEtaDeriv (Real.exp (-t) * x 0)| ≤ 2 :=
    (abs_narrowingChannelEtaDeriv_le _).trans (by norm_num)
  have hpsi : |narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1))| ≤ 1 :=
    (abs_of_nonneg (narrowingChannelPsi_nonneg _)).trans_le (narrowingChannelPsi_le_one _)
  have hpsi' : |narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1))| ≤ 6 :=
    abs_narrowingChannelPsiDeriv_le _
  have hx0_sq : (x 0) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
  have hx0_3 : |x 0| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx0 3
  have hx0_4 : (x 0) ^ 4 ≤ R ^ 4 := by
    have h4 : (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 := by ring
    have hR4 : R ^ 4 = (R ^ 2) ^ 2 := by ring
    rw [h4, hR4]
    exact pow_le_pow_left₀ (sq_nonneg _) hx0_sq 2
  refine ContinuousLinearMap.opNorm_le_bound _ (narrowingChannelJacBound_nonneg hR) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := abs_apply_le_norm v 0
  have hv1 : |v 1| ≤ ‖v‖ := abs_apply_le_norm v 1
  let s0 : ℝ := -v 0 + (x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
      (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        (4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1)) +
      narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        ((x 0) ^ 2 * (narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t) * v 0) +
          narrowingChannelEta (Real.exp (-t) * x 0) * (2 * x 0 * v 0))
  have hv_eq : narrowingChannelJac t x v = s0 • e₀ + (-v 1) • e₁ := by
    dsimp only [narrowingChannelJac, s0]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, smul_eq_mul]
    congr 2
  have hu' : |4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1| ≤
      (4 * R ^ 3 * (R + 1) + (1 + R ^ 4)) * ‖v‖ := by
    have h1 : |4 * (x 0) ^ 3 * (x 1 - 1) * v 0| ≤ 4 * R ^ 3 * (R + 1) * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      calc 4 * |x 0| ^ 3 * |x 1 - 1| * |v 0|
        _ ≤ 4 * R ^ 3 * (R + 1) * ‖v‖ := by gcongr
    have h2 : |(1 + (x 0) ^ 4) * v 1| ≤ (1 + R ^ 4) * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) hv1 (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  have hterm1 : |(x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
      (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        (4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1))| ≤
      R ^ 2 * (6 * (4 * R ^ 3 * (R + 1) + (1 + R ^ 4))) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (x 0) ^ 2 * |narrowingChannelEta _| *
          (|narrowingChannelPsiDeriv _| *
            |4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1|)
      _ ≤ R ^ 2 * 1 * (6 * ((4 * R ^ 3 * (R + 1) + (1 + R ^ 4)) * ‖v‖)) := by gcongr
      _ = R ^ 2 * (6 * (4 * R ^ 3 * (R + 1) + (1 + R ^ 4))) * ‖v‖ := by ring
  have hterm2 : |narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) *
      ((x 0) ^ 2 * (narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t) * v 0) +
        narrowingChannelEta (Real.exp (-t) * x 0) * (2 * x 0 * v 0))| ≤
      (R ^ 2 * 2 + 2 * R) * ‖v‖ := by
    have ha : |(x 0) ^ 2 *
        (narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t) * v 0)| ≤
        R ^ 2 * 2 * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (x 0) ^ 2 * (|narrowingChannelEtaDeriv _| * |Real.exp (-t)| * |v 0|)
        _ ≤ R ^ 2 * (2 * 1 * ‖v‖) := by gcongr
        _ = R ^ 2 * 2 * ‖v‖ := by ring
    have hb : |narrowingChannelEta (Real.exp (-t) * x 0) * (2 * x 0 * v 0)| ≤ 2 * R * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |narrowingChannelEta _| * (2 * |x 0| * |v 0|)
        _ ≤ 1 * (2 * R * ‖v‖) := by gcongr
        _ = 2 * R * ‖v‖ := by ring
    rw [abs_mul]
    calc |narrowingChannelPsi _| * |_|
      _ ≤ 1 * (R ^ 2 * 2 * ‖v‖ + 2 * R * ‖v‖) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add ha hb)
      _ = (R ^ 2 * 2 + 2 * R) * ‖v‖ := by ring
  have hneg_v0 : |-v 0| ≤ ‖v‖ := by rw [abs_neg]; exact hv0
  have hs0_abs : |s0| ≤ (1 + R ^ 2 * (6 * (4 * R ^ 3 * (R + 1) + (1 + R ^ 4))) +
      (R ^ 2 * 2 + 2 * R)) * ‖v‖ := by
    dsimp only [s0]
    have h1 := abs_add_le (-v 0 + (x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
      (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        (4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1)))
      (narrowingChannelPsi ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        ((x 0) ^ 2 * (narrowingChannelEtaDeriv (Real.exp (-t) * x 0) * Real.exp (-t) * v 0) +
          narrowingChannelEta (Real.exp (-t) * x 0) * (2 * x 0 * v 0)))
    have h2 := abs_add_le (-v 0) ((x 0) ^ 2 * narrowingChannelEta (Real.exp (-t) * x 0) *
      (narrowingChannelPsiDeriv ((1 + (x 0) ^ 4) * (x 1 - 1)) *
        (4 * (x 0) ^ 3 * (x 1 - 1) * v 0 + (1 + (x 0) ^ 4) * v 1)))
    linarith
  rw [hv_eq]
  calc ‖s0 • e₀ + (-v 1) • e₁‖
    _ ≤ ‖s0 • e₀‖ + ‖(-v 1) • e₁‖ := norm_add_le _ _
    _ = |s0| + |v 1| := by
        rw [norm_smul, norm_smul, he₀, he₁, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, mul_one, mul_one]
    _ ≤ narrowingChannelJacBound R * ‖v‖ := by
        dsimp only [narrowingChannelJacBound]; linarith

/-- Joint continuity of `(t, x) ↦ narrowingChannelField t x` on `ℝ × Euc 2`. -/
theorem continuous_uncurry_narrowingChannelField :
    Continuous (uncurry narrowingChannelField) := by
  let c₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hx0 : Continuous fun p : ℝ × Euc 2 ↦ p.2 0 := c₀.continuous.comp continuous_snd
  have hx1 : Continuous fun p : ℝ × Euc 2 ↦ p.2 1 := c₁.continuous.comp continuous_snd
  have harg_eta : Continuous fun p : ℝ × Euc 2 ↦ Real.exp (-p.1) * p.2 0 :=
    (Real.continuous_exp.comp continuous_fst.neg).mul hx0
  have harg_psi : Continuous fun p : ℝ × Euc 2 ↦ (1 + (p.2 0) ^ 4) * (p.2 1 - 1) :=
    (continuous_const.add (hx0.pow 4)).mul (hx1.sub continuous_const)
  have hfirst : Continuous fun p : ℝ × Euc 2 ↦
      -p.2 0 + (p.2 0) ^ 2 * narrowingChannelEta (Real.exp (-p.1) * p.2 0) *
        narrowingChannelPsi ((1 + (p.2 0) ^ 4) * (p.2 1 - 1)) :=
    hx0.neg.add (((hx0.pow 2).mul (continuous_narrowingChannelEta.comp harg_eta)).mul
      (continuous_narrowingChannelPsi.comp harg_psi))
  exact (hfirst.smul continuous_const).add (hx1.neg.smul continuous_const)

end NarrowingChannelField

end Papers.arxiv_2108_06416
