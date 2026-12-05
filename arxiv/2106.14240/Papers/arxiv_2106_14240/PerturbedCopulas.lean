module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Maazouz, Ahmed Sani, "New
   copulas and their applications to symmetrizations of bivariate copulas", arXiv:2106.14240,
   https://arxiv.org/abs/2106.14240. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14240.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Asymmetric and Radially Asymmetric Perturbations of the Independence Copula

This module formalizes Section 3 of El Maazouz and Sani (`arXiv:2106.14240`), constructing
asymmetric and radially asymmetric perturbations of the independence copula `Π` and resolving the
symmetrization and radial-symmetrization inverse problems for `M`, `W`, and `Π`:
- `perturbationP` (`P(u, v) = (u - v) min(u, v) min(1 - u, 1 - v)`), `perturbedIndepP θ hθ`
  (`Π + θ P`, `θ ∈ [-1, 1]`), Theorem 3.1 (`isCopula_perturbedIndepP`, `perturbedCopulaP`),
  asymmetry (`not_mem_symmetricSet_perturbedCopulaP`), Remark 3.5(1) (`symmetrize_perturbedIndepP`),
  and piecewise partial derivatives on the lower and upper triangles,
- Proposition 3.2 (`eq_frechetUpper_of_symmetrize_eq`, `eq_frechetLower_of_symmetrize_eq`,
  `infinite_symmetrize_eq_indep`),
- `perturbationQ` (`Q(u, v) = (u + v - 1) min(1 - u, v) min(u, 1 - v)`), `perturbedIndepQ θ hθ`
  (`Π + θ Q`, `θ ∈ [-1, 1]`), Theorem 3.3 (`isCopula_perturbedIndepQ`, `perturbedCopulaQ`),
  radial asymmetry (`not_mem_radiallySymmetricSet_perturbedCopulaQ`), Remark 3.5(2)
  (`radialSymmetrize_perturbedIndepQ`), and piecewise partial derivatives on the lower and upper
  anti-triangles, and
- Proposition 3.4 (`eq_frechetUpper_of_radialSymmetrize_eq`,
  `eq_frechetLower_of_radialSymmetrize_eq`, `infinite_radialSymmetrize_eq_indep`).

## Main declarations

* `Papers.arxiv_2106_14240.perturbationP`, `Papers.arxiv_2106_14240.perturbedIndepP`,
  `Papers.arxiv_2106_14240.perturbedCopulaP`,
  `Papers.arxiv_2106_14240.isCopula_perturbedIndepP`,
  `Papers.arxiv_2106_14240.not_mem_symmetricSet_perturbedCopulaP`,
  `Papers.arxiv_2106_14240.symmetrize_perturbedIndepP`: asymmetric perturbation `Π + θ P`.
* `Papers.arxiv_2106_14240.eq_frechetUpper_of_symmetrize_eq`,
  `Papers.arxiv_2106_14240.eq_frechetLower_of_symmetrize_eq`,
  `Papers.arxiv_2106_14240.infinite_symmetrize_eq_indep`: symmetrization inverse problem.
* `Papers.arxiv_2106_14240.perturbationQ`, `Papers.arxiv_2106_14240.perturbedIndepQ`,
  `Papers.arxiv_2106_14240.perturbedCopulaQ`,
  `Papers.arxiv_2106_14240.isCopula_perturbedIndepQ`,
  `Papers.arxiv_2106_14240.not_mem_radiallySymmetricSet_perturbedCopulaQ`,
  `Papers.arxiv_2106_14240.radialSymmetrize_perturbedIndepQ`: radially asymmetric `Π + θ Q`.
* `Papers.arxiv_2106_14240.eq_frechetUpper_of_radialSymmetrize_eq`,
  `Papers.arxiv_2106_14240.eq_frechetLower_of_radialSymmetrize_eq`,
  `Papers.arxiv_2106_14240.infinite_radialSymmetrize_eq_indep`: radial inverse problem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14240`, Section 3):
* Theorem 3.1 (`\label{newcopula}`, `main.tex:421-463`): `perturbationP`,
  `isCopula_perturbedIndepP`, `perturbedCopulaP`, `not_mem_symmetricSet_perturbedCopulaP`,
  `hasDerivAt_perturbedCopulaP_*`.
* Proposition 3.2 (`main.tex:474-489`): `eq_frechetUpper_of_symmetrize_eq`,
  `eq_frechetLower_of_symmetrize_eq`, `infinite_symmetrize_eq_indep`.
* Theorem 3.3 (`\label{newcopula}`, `main.tex:492-533`): `perturbationQ`,
  `isCopula_perturbedIndepQ`, `perturbedCopulaQ`, `not_mem_radiallySymmetricSet_perturbedCopulaQ`,
  `hasDerivAt_perturbedCopulaQ_*`.
* Proposition 3.4 (`main.tex:547-562`): `eq_frechetUpper_of_radialSymmetrize_eq`,
  `eq_frechetLower_of_radialSymmetrize_eq`, `infinite_radialSymmetrize_eq_indep`.
* Remark 3.5 (`main.tex:563-570`): `perturbedIndepP`, `symmetrize_perturbedIndepP`,
  `perturbedIndepQ`, `radialSymmetrize_perturbedIndepQ`.

## Formalization Notes

In `main.tex:459-461` (proof of Theorem 3.1), three of the four partial derivatives of `Π + P`
contain algebraic typos (the `u`-derivative on `Δ⁺` was copied from the `Ω⁺` formula of `Π + Q`):
the true partial derivatives on `Δ⁻` (`v < u`) are `∂₁C = v(2 - 2u + v)` and
`∂₂C = 2u - 2v + 2uv - u²`, and on `Δ⁺` (`u < v`) are `∂₁C = 2u - 2uv + v²` and
`∂₂C = 2uv - u²`. The exact formulas are proved in `hasDerivAt_perturbedCopulaP_*`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2106_14240

/-! ### Asymmetric Perturbation Kernel `P` and Theorem 3.1 -/

/-- The asymmetric perturbation kernel `P(u, v) = (u - v) min(u, v) min(1 - u, 1 - v)` on
`[0, 1]²`. -/
@[expose] def perturbationP (u v : unitInterval) : ℝ :=
  ((u : ℝ) - v) * min (u : ℝ) v * min (1 - (u : ℝ)) (1 - v)

/-- Definitional unfolding of `perturbationP`. -/
theorem perturbationP_def :
    perturbationP = fun u v : unitInterval ↦
      ((u : ℝ) - v) * min (u : ℝ) v * min (1 - (u : ℝ)) (1 - v) := rfl

/-- Pointwise evaluation of `perturbationP`. -/
@[simp]
theorem perturbationP_apply (u v : unitInterval) :
    perturbationP u v = ((u : ℝ) - v) * min (u : ℝ) v * min (1 - (u : ℝ)) (1 - v) := rfl

/-- Skew-symmetry `P(v, u) = -P(u, v)` of the perturbation kernel `P`. -/
theorem perturbationP_swap (u v : unitInterval) : perturbationP v u = -perturbationP u v := by
  simp only [perturbationP_apply, min_comm]; ring

/-- Groundedness `P(0, v) = 0` along the left edge. -/
theorem perturbationP_zero_left (v : unitInterval) : perturbationP 0 v = 0 := by
  simp [min_eq_left v.2.1]

/-- Groundedness `P(u, 0) = 0` along the bottom edge. -/
theorem perturbationP_zero_right (u : unitInterval) : perturbationP u 0 = 0 := by
  simp [min_eq_right u.2.1]

/-- Vanishing `P(1, v) = 0` along the right edge. -/
theorem perturbationP_one_left (v : unitInterval) : perturbationP 1 v = 0 := by
  simp [min_eq_left (sub_nonneg.mpr v.2.2)]

/-- Vanishing `P(u, 1) = 0` along the top edge. -/
theorem perturbationP_one_right (u : unitInterval) : perturbationP u 1 = 0 := by
  simp [min_eq_right (sub_nonneg.mpr u.2.2)]

private def rectDiff (g : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  g u₂ v₂ - g u₂ v₁ - g u₁ v₂ + g u₁ v₁

private lemma rectDiff_split_fst (g : ℝ → ℝ → ℝ) (u₁ u' u₂ v₁ v₂ : ℝ) :
    rectDiff g u₁ u₂ v₁ v₂ = rectDiff g u₁ u' v₁ v₂ + rectDiff g u' u₂ v₁ v₂ := by
  simp only [rectDiff]; ring

private lemma rectDiff_split_snd (g : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v' v₂ : ℝ) :
    rectDiff g u₁ u₂ v₁ v₂ = rectDiff g u₁ u₂ v₁ v' + rectDiff g u₁ u₂ v' v₂ := by
  simp only [rectDiff]; ring

private def pReal (u v : ℝ) : ℝ := (u - v) * min u v * min (1 - u) (1 - v)

private lemma pReal_swap (u v : ℝ) : pReal v u = -pReal u v := by simp only [pReal, min_comm]; ring

private lemma pReal_of_le {u v : ℝ} (hvu : v ≤ u) : pReal u v = (u - v) * v * (1 - u) := by
  simp only [pReal, min_eq_right hvu, min_eq_left (by linarith : 1 - u ≤ 1 - v)]

private lemma abs_rectDiff_pReal_lower {u₁ u₂ v₁ v₂ : ℝ}
    (hv0 : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hvu : v₂ ≤ u₁) (hu : u₁ ≤ u₂) (hu1 : u₂ ≤ 1) :
    |rectDiff pReal u₁ u₂ v₁ v₂| ≤ (u₂ - u₁) * (v₂ - v₁) := by
  have hvol : rectDiff pReal u₁ u₂ v₁ v₂ =
      (u₂ - u₁) * (v₂ - v₁) * (1 - u₁ - u₂ + v₁ + v₂) := by
    simp only [rectDiff, pReal_of_le (hv.trans hvu), pReal_of_le hvu,
      pReal_of_le ((hv.trans hvu).trans hu), pReal_of_le (hvu.trans hu)]; ring
  rw [hvol, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))]
  have habs : |1 - u₁ - u₂ + v₁ + v₂| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

private lemma abs_rectDiff_pReal_upper {u₁ u₂ v₁ v₂ : ℝ}
    (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) (huv : u₂ ≤ v₁) (hv : v₁ ≤ v₂) (hv1 : v₂ ≤ 1) :
    |rectDiff pReal u₁ u₂ v₁ v₂| ≤ (u₂ - u₁) * (v₂ - v₁) := by
  have hsymm : rectDiff pReal u₁ u₂ v₁ v₂ = -rectDiff pReal v₁ v₂ u₁ u₂ := by
    simp only [rectDiff]
    rw [pReal_swap u₂ v₂, pReal_swap u₂ v₁, pReal_swap u₁ v₂, pReal_swap u₁ v₁]; ring
  rw [hsymm, abs_neg, mul_comm]; exact abs_rectDiff_pReal_lower hu0 hu huv hv hv1

private lemma abs_rectDiff_pReal_diag {a b : ℝ} :
    |rectDiff pReal a b a b| ≤ (b - a) * (b - a) := by
  have h0 : rectDiff pReal a b a b = 0 := by
    simp only [rectDiff]; rw [pReal_swap b a]; simp only [pReal, sub_self, zero_mul]; ring
  rw [h0, abs_zero]; exact mul_self_nonneg (b - a)

private lemma min_max_le_of_lt {x y z : ℝ} (h : x < min z (max x y)) : min z (max x y) ≤ y := by
  have hlt : x < max x y := h.trans_le (min_le_right _ _)
  exact (min_le_right _ _).trans (max_eq_right (le_of_not_ge fun hle ↦ by
    rw [max_eq_left hle] at hlt; exact lt_irrefl _ hlt)).le

private lemma le_min_max_of_lt {x y z : ℝ} (h : min z (max x y) < z) : y ≤ min z (max x y) := by
  have hlt : max x y < z := by
    by_contra hge; rw [not_lt] at hge; have : min z (max x y) = z := min_eq_left hge; linarith
  exact (le_max_right x y).trans (min_eq_right hlt.le).ge

private lemma abs_rectDiff_pReal_le {u₁ u₂ v₁ v₂ : ℝ}
    (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hu1 : u₂ ≤ 1)
    (hv0 : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hv1 : v₂ ≤ 1) :
    |rectDiff pReal u₁ u₂ v₁ v₂| ≤ (u₂ - u₁) * (v₂ - v₁) := by
  let a : ℝ := min u₂ (max u₁ v₁)
  let b : ℝ := min u₂ (max u₁ v₂)
  have hu₁a : u₁ ≤ a := le_min hu (le_max_left u₁ v₁)
  have hab : a ≤ b := min_le_min_left u₂ (max_le_max_left u₁ hv)
  have hbu₂ : b ≤ u₂ := min_le_left _ _
  have h1 : |rectDiff pReal u₁ a v₁ v₂| ≤ (a - u₁) * (v₂ - v₁) := by
    rcases eq_or_lt_of_le hu₁a with h_eq | h_lt
    · simp [rectDiff, ← h_eq]
    · exact abs_rectDiff_pReal_upper hu0 hu₁a (min_max_le_of_lt h_lt) hv hv1
  have h3 : |rectDiff pReal b u₂ v₁ v₂| ≤ (u₂ - b) * (v₂ - v₁) := by
    rcases eq_or_lt_of_le hbu₂ with h_eq | h_lt
    · simp [rectDiff, ← h_eq]
    · exact abs_rectDiff_pReal_lower hv0 hv (le_min_max_of_lt h_lt) hbu₂ hu1
  have h2 : |rectDiff pReal a b v₁ v₂| ≤ (b - a) * (v₂ - v₁) := by
    rcases eq_or_lt_of_le hab with h_eq | h_lt
    · simp [rectDiff, ← h_eq]
    · rw [rectDiff_split_snd pReal a b v₁ a v₂, rectDiff_split_snd pReal a b a b v₂]
      have h2a := abs_rectDiff_pReal_lower hv0
        (le_min_max_of_lt (h_lt.trans_le hbu₂)) le_rfl hab (hbu₂.trans hu1)
      have h2b := abs_rectDiff_pReal_diag (a := a) (b := b)
      have h2c := abs_rectDiff_pReal_upper
        (hu0.trans hu₁a) hab le_rfl (min_max_le_of_lt (hu₁a.trans_lt h_lt)) hv1
      calc |rectDiff pReal a b v₁ a + (rectDiff pReal a b a b + rectDiff pReal a b b v₂)|
          ≤ |rectDiff pReal a b v₁ a| + (|rectDiff pReal a b a b| + |rectDiff pReal a b b v₂|) :=
            (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ (b - a) * (a - v₁) + ((b - a) * (b - a) + (b - a) * (v₂ - b)) := by gcongr
        _ = (b - a) * (v₂ - v₁) := by ring
  rw [rectDiff_split_fst pReal u₁ a u₂ v₁ v₂, rectDiff_split_fst pReal a b u₂ v₁ v₂]
  calc |rectDiff pReal u₁ a v₁ v₂ + (rectDiff pReal a b v₁ v₂ + rectDiff pReal b u₂ v₁ v₂)|
      ≤ |rectDiff pReal u₁ a v₁ v₂| + (|rectDiff pReal a b v₁ v₂| + |rectDiff pReal b u₂ v₁ v₂|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (a - u₁) * (v₂ - v₁) + ((b - a) * (v₂ - v₁) + (u₂ - b) * (v₂ - v₁)) := by gcongr
    _ = (u₂ - u₁) * (v₂ - v₁) := by ring

/-- **Theorem 3.1 & Remark 3.5(1)**: For every `θ ∈ [-1, 1]`, the perturbed independence
bifunction `(u, v) ↦ u v + θ P(u, v)` is a bivariate copula. -/
theorem isCopula_perturbedIndepP {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCopula (fun u v : unitInterval ↦ (u : ℝ) * v + θ * perturbationP u v) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ by rw [perturbationP_zero_right]; simp,
    fun v ↦ by rw [perturbationP_zero_left]; simp,
    fun u ↦ by rw [perturbationP_one_right]; simp,
    fun v ↦ by rw [perturbationP_one_left]; simp, ?_⟩
  intro u₁ u₂ v₁ v₂ hu hv
  have hp : ∀ a b : unitInterval, perturbationP a b = pReal a b := fun _ _ ↦ rfl
  have hvol :
      ((u₂ : ℝ) * v₂ + θ * perturbationP u₂ v₂) - ((u₂ : ℝ) * v₁ + θ * perturbationP u₂ v₁) -
        ((u₁ : ℝ) * v₂ + θ * perturbationP u₁ v₂) + ((u₁ : ℝ) * v₁ + θ * perturbationP u₁ v₁) =
        ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) + θ * rectDiff pReal u₁ u₂ v₁ v₂ := by
    simp only [hp, rectDiff]; ring
  rw [hvol]
  have habs_p := abs_rectDiff_pReal_le u₁.2.1 hu u₂.2.2 v₁.2.1 hv v₂.2.2
  have habs_θ : |θ| ≤ 1 := abs_le.mpr hθ
  have hbound : |θ * rectDiff pReal u₁ u₂ v₁ v₂| ≤ ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) := by
    rw [abs_mul]; nlinarith [abs_nonneg θ, abs_nonneg (rectDiff pReal u₁ u₂ v₁ v₂)]
  linarith [(abs_le.mp hbound).1]

/-- The one-parameter family `Π + θ P` (`θ ∈ [-1, 1]`) of asymmetric perturbed copulas. -/
@[expose] def perturbedIndepP (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  Copula.ofIsCopula _ (isCopula_perturbedIndepP hθ)

/-- Pointwise evaluation of `perturbedIndepP θ hθ`. -/
@[simp] theorem perturbedIndepP_apply (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    perturbedIndepP θ hθ u v = (u : ℝ) * v + θ * perturbationP u v :=
  Copula.ofIsCopula_apply _ (isCopula_perturbedIndepP hθ) u v

/-- The asymmetric perturbed copula `C = Π + P` of Theorem 3.1. -/
@[expose] def perturbedCopulaP : Copula := perturbedIndepP 1 ⟨by norm_num, le_rfl⟩

/-- Pointwise evaluation of `perturbedCopulaP`. -/
@[simp] theorem perturbedCopulaP_apply (u v : unitInterval) :
    perturbedCopulaP u v = (u : ℝ) * v + perturbationP u v :=
  (perturbedIndepP_apply 1 ⟨by norm_num, le_rfl⟩ u v).trans (by ring)

/-- The perturbed copula `Π + P` is not symmetric (`Π + P ∉ 𝒮`). -/
theorem not_mem_symmetricSet_perturbedCopulaP : perturbedCopulaP ∉ symmetricSet := by
  rw [mem_symmetricSet_iff, Copula.isExchangeable_iff_forall]
  intro h
  let u₀ : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let v₀ : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  have heval := h u₀ v₀
  simp only [perturbedCopulaP_apply, perturbationP_apply, u₀, v₀] at heval; norm_num at heval

/-- **Remark 3.5(1)**: For every `θ ∈ [-1, 1]`, the symmetrization of `Π + θ P` is `Π`. -/
theorem symmetrize_perturbedIndepP {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    symmetrize (perturbedIndepP θ hθ) = Copula.indep := by
  ext u v
  simp only [symmetrize_apply, perturbedIndepP_apply, Copula.indep_apply]
  rw [perturbationP_swap v u]; ring

/-- Injectivity of the parameterization `θ ↦ Π + θ P` on `[-1, 1]`. -/
theorem perturbedIndepP_inj {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1)
    (h : perturbedIndepP θ₁ hθ₁ = perturbedIndepP θ₂ hθ₂) : θ₁ = θ₂ := by
  let u₀ : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let v₀ : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  have heval : perturbedIndepP θ₁ hθ₁ u₀ v₀ = perturbedIndepP θ₂ hθ₂ u₀ v₀ := h ▸ rfl
  simp only [perturbedIndepP_apply, perturbationP_apply, u₀, v₀] at heval; norm_num at heval
  linarith

/-- Explicit formula for `Π + P` on the lower triangle `Δ⁻` (`v ≤ u`). -/
theorem perturbedCopulaP_apply_of_le {u v : unitInterval} (hvu : v ≤ u) :
    perturbedCopulaP u v = (u : ℝ) * v + (v : ℝ) * (1 - u) * ((u : ℝ) - v) := by
  have hvu' : (v : ℝ) ≤ u := hvu
  have hle : 1 - (u : ℝ) ≤ 1 - v := by linarith
  simp only [perturbedCopulaP_apply, perturbationP_apply, min_eq_right hvu', min_eq_left hle]; ring

/-- Explicit formula for `Π + P` on the upper triangle `Δ⁺` (`u ≤ v`). -/
theorem perturbedCopulaP_apply_of_ge {u v : unitInterval} (huv : u ≤ v) :
    perturbedCopulaP u v = (u : ℝ) * v + (u : ℝ) * (1 - v) * ((u : ℝ) - v) := by
  have huv' : (u : ℝ) ≤ v := huv
  have hle : 1 - (v : ℝ) ≤ 1 - u := by linarith
  simp only [perturbedCopulaP_apply, perturbationP_apply, min_eq_left huv', min_eq_right hle]; ring

/-- First partial derivative of `Π + P` on the open lower triangle `0 < v < u < 1`. -/
theorem hasDerivAt_perturbedCopulaP_fst_lower {u v : ℝ}
    (hv0 : 0 < v) (hvu : v < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ perturbedCopulaP.cdf x v) (v * (2 - 2 * u + v)) u := by
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0.le, (hvu.trans hu1).le⟩
  have hpoly : HasDerivAt (fun x : ℝ ↦ x * v + v * (1 - x) * (x - v)) (v * (2 - 2 * u + v)) u :=
    (((hasDerivAt_id u).mul_const v).add ((((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul v).mul
      ((hasDerivAt_id u).sub_const v))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hvu hu1] with x hx
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(hv0.trans hx.1).le, hx.2.le⟩
  rw [perturbedCopulaP.cdf_of_mem_Icc hx_mem hv_mem,
    perturbedCopulaP_apply_of_le (Subtype.mk_le_mk.mpr hx.1.le)]

/-- Second partial derivative of `Π + P` on the open lower triangle `0 < v < u < 1`. -/
theorem hasDerivAt_perturbedCopulaP_snd_lower {u v : ℝ}
    (hv0 : 0 < v) (hvu : v < u) (hu1 : u < 1) :
    HasDerivAt (fun y : ℝ ↦ perturbedCopulaP.cdf u y) (2 * u - 2 * v + 2 * u * v - u ^ 2) v := by
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨(hv0.trans hvu).le, hu1.le⟩
  have hpoly : HasDerivAt (fun y : ℝ ↦ u * y + y * (1 - u) * (u - y))
      (2 * u - 2 * v + 2 * u * v - u ^ 2) v :=
    (((hasDerivAt_id v).const_mul u).add (((hasDerivAt_id v).mul_const (1 - u)).mul
      ((hasDerivAt_id v).const_sub u))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv0 hvu] with y hy
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, (hy.2.trans hu1).le⟩
  rw [perturbedCopulaP.cdf_of_mem_Icc hu_mem hy_mem,
    perturbedCopulaP_apply_of_le (Subtype.mk_le_mk.mpr hy.2.le)]

/-- First partial derivative of `Π + P` on the open upper triangle `0 < u < v < 1`. -/
theorem hasDerivAt_perturbedCopulaP_fst_upper {u v : ℝ}
    (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1) :
    HasDerivAt (fun x : ℝ ↦ perturbedCopulaP.cdf x v) (2 * u - 2 * u * v + v ^ 2) u := by
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨(hu0.trans huv).le, hv1.le⟩
  have hpoly : HasDerivAt (fun x : ℝ ↦ x * v + x * (1 - v) * (x - v))
      (2 * u - 2 * u * v + v ^ 2) u :=
    (((hasDerivAt_id u).mul_const v).add (((hasDerivAt_id u).mul_const (1 - v)).mul
      ((hasDerivAt_id u).sub_const v))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu0 huv] with x hx
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, (hx.2.trans hv1).le⟩
  rw [perturbedCopulaP.cdf_of_mem_Icc hx_mem hv_mem,
    perturbedCopulaP_apply_of_ge (Subtype.mk_le_mk.mpr hx.2.le)]

/-- Second partial derivative of `Π + P` on the open upper triangle `0 < u < v < 1`. -/
theorem hasDerivAt_perturbedCopulaP_snd_upper {u v : ℝ}
    (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1) :
    HasDerivAt (fun y : ℝ ↦ perturbedCopulaP.cdf u y) (2 * u * v - u ^ 2) v := by
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, (huv.trans hv1).le⟩
  have hpoly : HasDerivAt (fun y : ℝ ↦ u * y + u * (1 - y) * (u - y)) (2 * u * v - u ^ 2) v :=
    (((hasDerivAt_id v).const_mul u).add ((((hasDerivAt_id v).const_sub (1 : ℝ)).const_mul u).mul
      ((hasDerivAt_id v).const_sub u))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds huv hv1] with y hy
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(hu0.trans hy.1).le, hy.2.le⟩
  rw [perturbedCopulaP.cdf_of_mem_Icc hu_mem hy_mem,
    perturbedCopulaP_apply_of_ge (Subtype.mk_le_mk.mpr hy.1.le)]

/-! ### Symmetrization Inverse Problem (Proposition 3.2) -/

/-- **Proposition 3.2(1)**: `M` is the unique copula `C` satisfying `C_S = M`. -/
theorem eq_frechetUpper_of_symmetrize_eq {C : Copula}
    (h : symmetrize C = Copula.frechetUpper) : C = Copula.frechetUpper := by
  ext u v
  have heval : symmetrize C u v = Copula.frechetUpper u v := h ▸ rfl
  simp only [symmetrize_apply, Copula.frechetUpper_apply] at heval ⊢
  have h1 : C u v ≤ min (u : ℝ) v := C.le_frechetUpper u v
  have h2 : C v u ≤ min (u : ℝ) v := by rw [min_comm]; exact C.le_frechetUpper v u
  linarith

/-- **Proposition 3.2(2)**: `W` is the unique copula `C` satisfying `C_S = W`. -/
theorem eq_frechetLower_of_symmetrize_eq {C : Copula}
    (h : symmetrize C = Copula.frechetLower) : C = Copula.frechetLower := by
  ext u v
  have heval : symmetrize C u v = Copula.frechetLower u v := h ▸ rfl
  simp only [symmetrize_apply, Copula.frechetLower_apply] at heval ⊢
  have h1 : max ((u : ℝ) + v - 1) 0 ≤ C u v := C.frechetLower_le u v
  have h2 : max ((u : ℝ) + v - 1) 0 ≤ C v u := by
    have hvu := C.frechetLower_le v u; rwa [add_comm (v : ℝ) (u : ℝ)] at hvu
  linarith

/-- **Proposition 3.2(3)**: Infinitely many copulas `C` satisfy `C_S = Π`. -/
theorem infinite_symmetrize_eq_indep :
    Set.Infinite {C : Copula | symmetrize C = Copula.indep} := by
  let f : Set.Icc (-1 : ℝ) 1 → Copula := fun x ↦ perturbedIndepP x.1 x.2
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (perturbedIndepP_inj x.2 y.2 hxy)
  have hf_sub : Set.range f ⊆ {C : Copula | symmetrize C = Copula.indep} := by
    rintro _ ⟨x, rfl⟩; exact symmetrize_perturbedIndepP x.2
  have : Infinite (Set.Icc (-1 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  exact (Set.infinite_range_of_injective hf_inj).mono hf_sub

/-! ### Radially Asymmetric Perturbation Kernel `Q` and Theorem 3.3 -/

/-- The radially asymmetric perturbation kernel `Q(u, v) = (u + v - 1) min(1 - u, v) min(u, 1 - v)`
on `[0, 1]²`. -/
@[expose] def perturbationQ (u v : unitInterval) : ℝ :=
  ((u : ℝ) + v - 1) * min (1 - (u : ℝ)) v * min (u : ℝ) (1 - v)

/-- Definitional unfolding of `perturbationQ`. -/
theorem perturbationQ_def :
    perturbationQ = fun u v : unitInterval ↦
      ((u : ℝ) + v - 1) * min (1 - (u : ℝ)) v * min (u : ℝ) (1 - v) := rfl

/-- Pointwise evaluation of `perturbationQ`. -/
@[simp]
theorem perturbationQ_apply (u v : unitInterval) :
    perturbationQ u v = ((u : ℝ) + v - 1) * min (1 - (u : ℝ)) v * min (u : ℝ) (1 - v) := rfl

/-- Relation `Q(u, v) = P(u, 1 - v)` linking `Q` and `P` by vertical reflection. -/
theorem perturbationQ_eq_perturbationP_symm (u v : unitInterval) :
    perturbationQ u v = perturbationP u (unitInterval.symm v) := by
  simp only [perturbationQ_apply, perturbationP_apply, unitInterval.coe_symm_eq, sub_sub_cancel]
  ring

/-- Radial skew-symmetry `Q(1 - u, 1 - v) = -Q(u, v)` of the perturbation kernel `Q`. -/
theorem perturbationQ_survival (u v : unitInterval) :
    perturbationQ (unitInterval.symm u) (unitInterval.symm v) = -perturbationQ u v := by
  simp only [perturbationQ_apply, unitInterval.coe_symm_eq, sub_sub_cancel, min_comm]; ring

/-- Groundedness `Q(0, v) = 0` along the left edge. -/
theorem perturbationQ_zero_left (v : unitInterval) : perturbationQ 0 v = 0 := by
  rw [perturbationQ_eq_perturbationP_symm, perturbationP_zero_left]

/-- Groundedness `Q(u, 0) = 0` along the bottom edge. -/
theorem perturbationQ_zero_right (u : unitInterval) : perturbationQ u 0 = 0 := by
  rw [perturbationQ_eq_perturbationP_symm, unitInterval.symm_zero, perturbationP_one_right]

/-- Vanishing `Q(1, v) = 0` along the right edge. -/
theorem perturbationQ_one_left (v : unitInterval) : perturbationQ 1 v = 0 := by
  rw [perturbationQ_eq_perturbationP_symm, perturbationP_one_left]

/-- Vanishing `Q(u, 1) = 0` along the top edge. -/
theorem perturbationQ_one_right (u : unitInterval) : perturbationQ u 1 = 0 := by
  rw [perturbationQ_eq_perturbationP_symm, unitInterval.symm_one, perturbationP_zero_right]

/-- **Theorem 3.3 & Remark 3.5(2)**: For every `θ ∈ [-1, 1]`, the radially perturbed independence
bifunction `(u, v) ↦ u v + θ Q(u, v)` is a bivariate copula. -/
theorem isCopula_perturbedIndepQ {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCopula (fun u v : unitInterval ↦ (u : ℝ) * v + θ * perturbationQ u v) := by
  have hneg : -θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hfun : (fun u v : unitInterval ↦ (u : ℝ) * v + θ * perturbationQ u v) =
      ⇑(perturbedIndepP (-θ) hneg).reflectSnd := by
    ext u v
    simp only [Copula.reflectSnd_apply, perturbedIndepP_apply, unitInterval.coe_symm_eq,
      perturbationQ_eq_perturbationP_symm]; ring
  rw [hfun]; exact (perturbedIndepP (-θ) hneg).reflectSnd.isCopula

/-- The one-parameter family `Π + θ Q` (`θ ∈ [-1, 1]`) of radially asymmetric perturbed
copulas. -/
@[expose] def perturbedIndepQ (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  Copula.ofIsCopula _ (isCopula_perturbedIndepQ hθ)

/-- Pointwise evaluation of `perturbedIndepQ θ hθ`. -/
@[simp] theorem perturbedIndepQ_apply (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    perturbedIndepQ θ hθ u v = (u : ℝ) * v + θ * perturbationQ u v :=
  Copula.ofIsCopula_apply _ (isCopula_perturbedIndepQ hθ) u v

/-- The radially asymmetric perturbed copula `C = Π + Q` of Theorem 3.3. -/
@[expose] def perturbedCopulaQ : Copula := perturbedIndepQ 1 ⟨by norm_num, le_rfl⟩

/-- Pointwise evaluation of `perturbedCopulaQ`. -/
@[simp] theorem perturbedCopulaQ_apply (u v : unitInterval) :
    perturbedCopulaQ u v = (u : ℝ) * v + perturbationQ u v :=
  (perturbedIndepQ_apply 1 ⟨by norm_num, le_rfl⟩ u v).trans (by ring)

/-- The perturbed copula `Π + Q` is not radially symmetric (`Π + Q ∉ ℛ`). -/
theorem not_mem_radiallySymmetricSet_perturbedCopulaQ :
    perturbedCopulaQ ∉ radiallySymmetricSet := by
  rw [mem_radiallySymmetricSet_iff, Copula.isRadiallySymmetric_iff_forall]
  intro h
  let u₀ : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let v₀ : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  have heval := h u₀ v₀
  simp only [Copula.survival_apply, perturbedCopulaQ_apply, perturbationQ_apply,
    unitInterval.coe_symm_eq, u₀, v₀] at heval
  norm_num at heval

/-- **Remark 3.5(2)**: For every `θ ∈ [-1, 1]`, the radial symmetrization of `Π + θ Q` is `Π`. -/
theorem radialSymmetrize_perturbedIndepQ {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    radialSymmetrize (perturbedIndepQ θ hθ) = Copula.indep := by
  ext u v
  simp only [radialSymmetrize_apply, Copula.survival_apply, perturbedIndepQ_apply,
    unitInterval.coe_symm_eq, Copula.indep_apply]
  rw [perturbationQ_survival u v]; ring

/-- Injectivity of the parameterization `θ ↦ Π + θ Q` on `[-1, 1]`. -/
theorem perturbedIndepQ_inj {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1)
    (h : perturbedIndepQ θ₁ hθ₁ = perturbedIndepQ θ₂ hθ₂) : θ₁ = θ₂ := by
  let u₀ : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let v₀ : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  have heval : perturbedIndepQ θ₁ hθ₁ u₀ v₀ = perturbedIndepQ θ₂ hθ₂ u₀ v₀ := h ▸ rfl
  simp only [perturbedIndepQ_apply, perturbationQ_apply, u₀, v₀] at heval; norm_num at heval
  linarith

/-- Explicit formula for `Π + Q` on the lower anti-triangle `Ω⁻` (`u + v ≤ 1`). -/
theorem perturbedCopulaQ_apply_of_add_le_one {u v : unitInterval} (huv : (u : ℝ) + v ≤ 1) :
    perturbedCopulaQ u v = (u : ℝ) * v * ((u : ℝ) + v) := by
  have h1 : (v : ℝ) ≤ 1 - u := by linarith
  have h2 : (u : ℝ) ≤ 1 - v := by linarith
  simp only [perturbedCopulaQ_apply, perturbationQ_apply, min_eq_right h1, min_eq_left h2]; ring

/-- Explicit formula for `Π + Q` on the upper anti-triangle `Ω⁺` (`1 ≤ u + v`). -/
theorem perturbedCopulaQ_apply_of_one_le_add {u v : unitInterval} (huv : 1 ≤ (u : ℝ) + v) :
    perturbedCopulaQ u v = (u : ℝ) * v + (1 - (u : ℝ)) * (1 - v) * ((u : ℝ) + v - 1) := by
  have h1 : 1 - (u : ℝ) ≤ v := by linarith
  have h2 : 1 - (v : ℝ) ≤ u := by linarith
  simp only [perturbedCopulaQ_apply, perturbationQ_apply, min_eq_left h1, min_eq_right h2]; ring

/-- First partial derivative of `Π + Q` on the open lower anti-triangle
(`u, v > 0`, `u + v < 1`). -/
theorem hasDerivAt_perturbedCopulaQ_fst_lower {u v : ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1) :
    HasDerivAt (fun x : ℝ ↦ perturbedCopulaQ.cdf x v) (v * (2 * u + v)) u := by
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0.le, by linarith⟩
  have hpoly : HasDerivAt (fun x : ℝ ↦ x * v * (x + v)) (v * (2 * u + v)) u :=
    (((hasDerivAt_id u).mul_const v).mul ((hasDerivAt_id u).add_const v)).congr_deriv
      (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu0 (by linarith : u < 1 - v)] with x hx
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
  rw [perturbedCopulaQ.cdf_of_mem_Icc hx_mem hv_mem,
    perturbedCopulaQ_apply_of_add_le_one (by dsimp; linarith [hx.2])]

/-- Second partial derivative of `Π + Q` on the open lower anti-triangle
(`u, v > 0`, `u + v < 1`). -/
theorem hasDerivAt_perturbedCopulaQ_snd_lower {u v : ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1) :
    HasDerivAt (fun y : ℝ ↦ perturbedCopulaQ.cdf u y) (u * (u + 2 * v)) v := by
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, by linarith⟩
  have hpoly : HasDerivAt (fun y : ℝ ↦ u * y * (u + y)) (u * (u + 2 * v)) v :=
    (((hasDerivAt_id v).const_mul u).mul ((hasDerivAt_id v).const_add u)).congr_deriv
      (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv0 (by linarith : v < 1 - u)] with y hy
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2]⟩
  rw [perturbedCopulaQ.cdf_of_mem_Icc hu_mem hy_mem,
    perturbedCopulaQ_apply_of_add_le_one (by dsimp; linarith [hy.2])]

/-- First partial derivative of `Π + Q` on the open upper anti-triangle
(`u, v < 1`, `1 < u + v`). -/
theorem hasDerivAt_perturbedCopulaQ_fst_upper {u v : ℝ}
    (hu1 : u < 1) (hv1 : v < 1) (huv : 1 < u + v) :
    HasDerivAt (fun x : ℝ ↦ perturbedCopulaQ.cdf x v)
      (2 - 2 * u - 2 * v + 2 * u * v + v ^ 2) u := by
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hv1.le⟩
  have hpoly : HasDerivAt (fun x : ℝ ↦ x * v + (1 - x) * (1 - v) * (x + v - 1))
      (2 - 2 * u - 2 * v + 2 * u * v + v ^ 2) u :=
    (((hasDerivAt_id u).mul_const v).add
      ((((hasDerivAt_id u).const_sub (1 : ℝ)).mul_const (1 - v)).mul
        (((hasDerivAt_id u).add_const v).sub_const 1))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : 1 - v < u) hu1] with x hx
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
  rw [perturbedCopulaQ.cdf_of_mem_Icc hx_mem hv_mem,
    perturbedCopulaQ_apply_of_one_le_add (by dsimp; linarith [hx.1])]

/-- Second partial derivative of `Π + Q` on the open upper anti-triangle
(`u, v < 1`, `1 < u + v`). -/
theorem hasDerivAt_perturbedCopulaQ_snd_upper {u v : ℝ}
    (hu1 : u < 1) (hv1 : v < 1) (huv : 1 < u + v) :
    HasDerivAt (fun y : ℝ ↦ perturbedCopulaQ.cdf u y)
      (2 - 2 * u - 2 * v + 2 * u * v + u ^ 2) v := by
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hu1.le⟩
  have hpoly : HasDerivAt (fun y : ℝ ↦ u * y + (1 - u) * (1 - y) * (u + y - 1))
      (2 - 2 * u - 2 * v + 2 * u * v + u ^ 2) v :=
    (((hasDerivAt_id v).const_mul u).add
      ((((hasDerivAt_id v).const_sub (1 : ℝ)).const_mul (1 - u)).mul
        (((hasDerivAt_id v).const_add u).sub_const 1))).congr_deriv (by simp only [id_eq]; ring)
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : 1 - u < v) hv1] with y hy
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.le⟩
  rw [perturbedCopulaQ.cdf_of_mem_Icc hu_mem hy_mem,
    perturbedCopulaQ_apply_of_one_le_add (by dsimp; linarith [hy.1])]

/-! ### Radial Symmetrization Inverse Problem (Proposition 3.4) -/

/-- **Proposition 3.4(1)**: `M` is the unique copula `C` satisfying `C_R = M`. -/
theorem eq_frechetUpper_of_radialSymmetrize_eq {C : Copula}
    (h : radialSymmetrize C = Copula.frechetUpper) : C = Copula.frechetUpper := by
  ext u v
  have heval : radialSymmetrize C u v = Copula.frechetUpper u v := h ▸ rfl
  simp only [radialSymmetrize_apply, Copula.frechetUpper_apply] at heval ⊢
  have h1 : C u v ≤ min (u : ℝ) v := C.le_frechetUpper u v
  have h2 : C.survival u v ≤ min (u : ℝ) v := C.survival.le_frechetUpper u v
  linarith

/-- **Proposition 3.4(2)**: `W` is the unique copula `C` satisfying `C_R = W`. -/
theorem eq_frechetLower_of_radialSymmetrize_eq {C : Copula}
    (h : radialSymmetrize C = Copula.frechetLower) : C = Copula.frechetLower := by
  ext u v
  have heval : radialSymmetrize C u v = Copula.frechetLower u v := h ▸ rfl
  simp only [radialSymmetrize_apply, Copula.frechetLower_apply] at heval ⊢
  have h1 : max ((u : ℝ) + v - 1) 0 ≤ C u v := C.frechetLower_le u v
  have h2 : max ((u : ℝ) + v - 1) 0 ≤ C.survival u v := C.survival.frechetLower_le u v
  linarith

/-- **Proposition 3.4(3)**: Infinitely many copulas `C` satisfy `C_R = Π`. -/
theorem infinite_radialSymmetrize_eq_indep :
    Set.Infinite {C : Copula | radialSymmetrize C = Copula.indep} := by
  let f : Set.Icc (-1 : ℝ) 1 → Copula := fun x ↦ perturbedIndepQ x.1 x.2
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (perturbedIndepQ_inj x.2 y.2 hxy)
  have hf_sub : Set.range f ⊆ {C : Copula | radialSymmetrize C = Copula.indep} := by
    rintro _ ⟨x, rfl⟩; exact radialSymmetrize_perturbedIndepQ x.2
  have : Infinite (Set.Icc (-1 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  exact (Set.infinite_range_of_injective hf_inj).mono hf_sub

end Papers.arxiv_2106_14240
