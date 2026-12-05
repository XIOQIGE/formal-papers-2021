/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusDistortion.Basic
public import PaperLib.Dynamics.Meromorphic.OrderBounds

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Cones, Power Desingularization, and Tract Containment (Section 5.1–5.2)

This module formalizes the geometric setup of Section 5.1–5.2 of Volker Mayer and Mariusz
Urbański, *The exact value of Hausdorff dimension of escaping sets of class $\mathcal{B}$
meromorphic functions* (`main.tex`), together with the Section 5.2
convexity erratum witness and `< π` cone repair:

1. Open planar cones `openCone`, exterior cones `openExteriorCone`, simple
   connectivity (`isSimplyConnected_openExteriorCone`), and five-cone (`π / 2`) /
   two-cone (`3π / 2`) coverings of `ℂ \ {0}`.
2. Power desingularization `desingPow` (`ξ ↦ ξ⁻¹ ^ M`) and explicit holomorphic inverse
   branch `desingInv`, biholomorphy onto `openExteriorCone`, and convexity of
   `desingInv '' openExteriorCone θ₁ θ₂ R` whenever `(θ₂ - θ₁) / M ≤ π`
   (`desingInv_image_openExteriorCone_props`).
3. **Section 5.2 convexity erratum**: `not_convex_inv_image_seven_pi_div_four` and
   `not_convex_desingInv_seven_pi_div_four` show that for `M = 1` the `7π / 4` padded cone
   is non-convex after inversion, whereas `convex_desingInv_repaired_cone_one` repairs
   `M = 1` with a `3π / 4 < π` padded cone.
4. **Lemmas 5.1 and 5.2**: `exists_divergence_openCone` and
   `poleTract_subset_openExteriorCone`.

## Main declarations

* `openCone`, `openExteriorCone`, `desingPow`, `desingInv`
* `desingInv_image_openExteriorCone_props`
* `not_convex_inv_image_seven_pi_div_four`,
  `not_convex_desingInv_seven_pi_div_four`, `convex_desingInv_repaired_cone_one`
* `exists_divergence_openCone`, `poleTract_subset_openExteriorCone`

## Source correspondence

Corresponds to `main.tex` Sections 5.1–5.2 (`\label{s51}`,
`\label{s52}`, Lemmas `\ref{28}` and `\ref{29}`).

## Formalization notes

* **Section 5.2 (`main.tex:1012, 1046-1047`)**: the padded cone
  $\hat{\Omega} = \mathcal{C}_{R_2}(\alpha - \pi/8, \alpha + 13\pi/8)$ has angular width
  $7\pi / 4$. When $M = 1$, $u_*^{-1}(\hat{\Omega})$ has angular width $7\pi / 4 > \pi$ and
  fails convexity (`not_convex_desingInv_seven_pi_div_four`), violating Bowen's formula;
  for $M = 1$ we repair this using a $3\pi / 4 < \pi$ cone
  (`convex_desingInv_repaired_cone_one`).
-/

@[expose] public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric Set Topology ValueDistribution
open scoped ENNReal NNReal Real

/-! ### Section 1: Open Cones, Desingularization, Convexity, and Erratum Witness -/

section ConesAndDesingularization

/-- Open planar cone $\mathcal{C}(\theta_1, \theta_2) := \exp(\{z \in \mathbb{C} \mid
\theta_1 < \mathrm{Im}\, z < \theta_2\})$. -/
noncomputable def openCone (θ₁ θ₂ : ℝ) : Set ℂ :=
  Complex.exp '' {z : ℂ | θ₁ < z.im ∧ z.im < θ₂}

/-- Definitional formula for `openCone`. -/
theorem openCone_def (θ₁ θ₂ : ℝ) :
    openCone θ₁ θ₂ = Complex.exp '' {z : ℂ | θ₁ < z.im ∧ z.im < θ₂} := rfl

/-- Membership characterization for `openCone`. -/
@[simp, grind =]
theorem mem_openCone_iff {θ₁ θ₂ : ℝ} {w : ℂ} :
    w ∈ openCone θ₁ θ₂ ↔ ∃ z : ℂ, θ₁ < z.im ∧ z.im < θ₂ ∧ Complex.exp z = w := by
  simp only [openCone_def, mem_image, mem_ofPred, and_assoc]

/-- Exterior truncated open cone $\mathcal{C}_R(\theta_1, \theta_2) :=
\mathcal{C}(\theta_1, \theta_2) \cap \{w \in \mathbb{C} \mid R < \|w\|\}$. -/
noncomputable def openExteriorCone (θ₁ θ₂ R : ℝ) : Set ℂ :=
  openCone θ₁ θ₂ ∩ {w : ℂ | R < ‖w‖}

/-- Definitional formula for `openExteriorCone`. -/
theorem openExteriorCone_def (θ₁ θ₂ R : ℝ) :
    openExteriorCone θ₁ θ₂ R = openCone θ₁ θ₂ ∩ {w : ℂ | R < ‖w‖} := rfl

/-- Membership characterization for `openExteriorCone`. -/
@[simp, grind =]
theorem mem_openExteriorCone_iff {θ₁ θ₂ R : ℝ} {w : ℂ} :
    w ∈ openExteriorCone θ₁ θ₂ R ↔ w ∈ openCone θ₁ θ₂ ∧ R < ‖w‖ := Iff.rfl

/-- `0` never belongs to `openCone θ₁ θ₂`. -/
theorem zero_notMem_openCone (θ₁ θ₂ : ℝ) : (0 : ℂ) ∉ openCone θ₁ θ₂ := by
  rintro ⟨z, _, hz⟩; exact Complex.exp_ne_zero z hz

/-- Monotonicity of `openCone` in the angle interval. -/
theorem openCone_mono {θ₁ θ₂ θ₁' θ₂' : ℝ} (h₁ : θ₁' ≤ θ₁) (h₂ : θ₂ ≤ θ₂') :
    openCone θ₁ θ₂ ⊆ openCone θ₁' θ₂' := by
  rintro w ⟨z, hz, rfl⟩
  exact ⟨z, ⟨h₁.trans_lt hz.1, hz.2.trans_le h₂⟩, rfl⟩

/-- Monotonicity of `openExteriorCone` in the angle interval and inner radius. -/
theorem openExteriorCone_mono {θ₁ θ₂ θ₁' θ₂' R R' : ℝ} (h₁ : θ₁' ≤ θ₁) (h₂ : θ₂ ≤ θ₂')
    (hR : R' ≤ R) : openExteriorCone θ₁ θ₂ R ⊆ openExteriorCone θ₁' θ₂' R' := by
  rintro w ⟨hwC, hwR⟩
  exact ⟨openCone_mono h₁ h₂ hwC, hR.trans_lt hwR⟩

private lemma exp_injOn_strip {θ₁ θ₂ : ℝ} (hle : θ₂ - θ₁ ≤ 2 * π) :
    InjOn Complex.exp {z : ℂ | θ₁ < z.im ∧ z.im < θ₂} := by
  intro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : z₁.im = z₂.im + k * (2 * π) := by
    have h := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using h
  have hk_zero : k = 0 := by
    by_contra hkne
    rcases Int.lt_or_gt_of_ne hkne with hk_neg | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith [Real.pi_pos, hz₁.1, hz₂.2]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      nlinarith [Real.pi_pos, hz₁.2, hz₂.1]
  subst hk_zero
  simpa using hk

private lemma openExteriorCone_eq_image_halfStrip {θ₁ θ₂ R : ℝ} (hR : 0 < R) :
    openExteriorCone θ₁ θ₂ R =
      Complex.exp '' {z : ℂ | Real.log R < z.re ∧ θ₁ < z.im ∧ z.im < θ₂} := by
  ext w; simp only [mem_openExteriorCone_iff, mem_openCone_iff, mem_image, mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz1, hz2, rfl⟩, hwR⟩
    have hlog : Real.log R < z.re := by
      rw [Complex.norm_exp] at hwR
      exact (Real.log_lt_iff_lt_exp hR).mpr hwR
    exact ⟨z, ⟨hlog, hz1, hz2⟩, rfl⟩
  · rintro ⟨z, ⟨hlog, hz1, hz2⟩, rfl⟩
    refine ⟨⟨z, hz1, hz2, rfl⟩, ?_⟩
    rw [Complex.norm_exp, ← Real.exp_log hR]
    exact Real.exp_lt_exp.mpr hlog

private lemma isOpen_halfStrip (θ₁ θ₂ c : ℝ) :
    IsOpen {z : ℂ | c < z.re ∧ θ₁ < z.im ∧ z.im < θ₂} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private lemma convex_halfStrip (θ₁ θ₂ c : ℝ) :
    Convex ℝ {z : ℂ | c < z.re ∧ θ₁ < z.im ∧ z.im < θ₂} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
  have hcomb : ∀ {u v l : ℝ}, l < u → l < v → l < a * u + b * v := fun {u v l} hu hv ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hv
    · have h1 : a * l < a * u := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * l ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      linarith [show a * l + b * l = l by linear_combination l * hab]
  have hcomb_lt : ∀ {u v u0 : ℝ}, u < u0 → v < u0 → a * u + b * v < u0 := fun {u v u0} hu hv ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hv
    · have h1 : a * u < a * u0 := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * v ≤ b * u0 := mul_le_mul_of_nonneg_left hv.le hb
      linarith [show a * u0 + b * u0 = u0 by linear_combination u0 * hab]
  exact ⟨hcomb hx.1 hy.1, hcomb hx.2.1 hy.2.1, hcomb_lt hx.2.2 hy.2.2⟩

/-- Every exterior cone `openExteriorCone θ₁ θ₂ R` with `θ₂ - θ₁ ≤ 2 * π` and `0 < R` is open. -/
theorem isOpen_openExteriorCone {θ₁ θ₂ R : ℝ} (hle : θ₂ - θ₁ ≤ 2 * π) (hR : 0 < R) :
    IsOpen (openExteriorCone θ₁ θ₂ R) := by
  rw [openExteriorCone_eq_image_halfStrip hR]
  exact TauCeti.isOpen_image_of_differentiableOn_of_injOn (isOpen_halfStrip θ₁ θ₂ (Real.log R))
    Complex.differentiable_exp.differentiableOn
    ((exp_injOn_strip hle).mono fun _ hz ↦ hz.2)

/-- Every exterior cone `openExteriorCone θ₁ θ₂ R` with `θ₁ < θ₂` and `0 < R` is nonempty. -/
theorem nonempty_openExteriorCone {θ₁ θ₂ R : ℝ} (hθ : θ₁ < θ₂) (hR : 0 < R) :
    (openExteriorCone θ₁ θ₂ R).Nonempty := by
  rw [openExteriorCone_eq_image_halfStrip hR]
  exact ⟨Complex.exp (↑(Real.log R + 1) + ↑((θ₁ + θ₂) / 2) * Complex.I),
    ⟨↑(Real.log R + 1) + ↑((θ₁ + θ₂) / 2) * Complex.I,
      ⟨by simp, by simp; linarith, by simp; linarith⟩, rfl⟩⟩

/-- Every exterior cone `openExteriorCone θ₁ θ₂ R` with `θ₁ < θ₂`, `θ₂ - θ₁ ≤ 2 * π`, and `0 < R`
is simply connected. -/
theorem isSimplyConnected_openExteriorCone {θ₁ θ₂ R : ℝ} (hθ : θ₁ < θ₂) (hle : θ₂ - θ₁ ≤ 2 * π)
    (hR : 0 < R) : IsSimplyConnected (openExteriorCone θ₁ θ₂ R) := by
  rw [openExteriorCone_eq_image_halfStrip hR]
  let H := {z : ℂ | Real.log R < z.re ∧ θ₁ < z.im ∧ z.im < θ₂}
  have hH_ne : H.Nonempty :=
    ⟨↑(Real.log R + 1) + ↑((θ₁ + θ₂) / 2) * Complex.I, by simp [H]; constructor <;> linarith⟩
  have hH_sc : IsSimplyConnected H := by
    have : ContractibleSpace H :=
      Convex.contractibleSpace (convex_halfStrip θ₁ θ₂ (Real.log R)) hH_ne
    exact SimplyConnectedSpace.ofContractible H
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    (isOpen_halfStrip θ₁ θ₂ (Real.log R)) hH_sc Complex.differentiable_exp.differentiableOn
    ((exp_injOn_strip hle).mono fun _ hz ↦ hz.2)

private lemma mem_openCone_of_polar {z : ℂ} (hz : z ≠ 0) {θ₁ θ₂ y : ℝ}
    (hy₁ : θ₁ < y) (hy₂ : y < θ₂) (hcos : Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I)) :
    z ∈ openCone θ₁ θ₂ := by
  rw [mem_openCone_iff]
  refine ⟨↑(Real.log ‖z‖) + ↑y * Complex.I, ?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact hy₁
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact hy₂
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz), hcos]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Five open cones of angular width `π / 2` cover `ℂ \ {0}`. -/
theorem iUnion_five_openCone_eq :
    (⋃ k : Fin 5, openCone (2 * π * (k : ℝ) / 5) (2 * π * (k : ℝ) / 5 + π / 2)) =
      ({(0 : ℂ)}ᶜ : Set ℂ) := by
  refine Subset.antisymm (iUnion_subset fun _ z hz ↦ by
      rw [mem_compl_singleton_iff]
      intro h0; exact zero_notMem_openCone _ _ (h0 ▸ hz))
    fun z hz ↦ ?_
  rw [mem_compl_singleton_iff] at hz
  rw [mem_iUnion]
  let t : ℝ := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * π
  have harg := Complex.arg_mem_Ioc z
  have ht_pos : 0 < t := by
    dsimp [t]; split_ifs with h
    · exact h
    · linarith [harg.1]
  have ht_le : t ≤ 2 * π := by
    dsimp [t]; split_ifs with h
    · linarith [harg.2]
    · linarith
  have hexp_t : Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    dsimp [t]; split_ifs with h
    · rfl
    · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  by_cases h0 : t < π / 2
  · exact ⟨0, mem_openCone_of_polar hz (by simpa using ht_pos) (by simpa using h0) hexp_t⟩
  · push Not at h0
    by_cases h1 : t < 9 * π / 10
    · refine ⟨1, mem_openCone_of_polar hz ?_ ?_ hexp_t⟩ <;> simp <;> linarith
    · push Not at h1
      by_cases h2 : t < 13 * π / 10
      · refine ⟨2, mem_openCone_of_polar hz ?_ ?_ hexp_t⟩ <;> simp <;> linarith
      · push Not at h2
        by_cases h3 : t < 17 * π / 10
        · refine ⟨3, mem_openCone_of_polar hz ?_ ?_ hexp_t⟩ <;> simp <;> linarith
        · push Not at h3
          refine ⟨4, mem_openCone_of_polar hz ?_ ?_ hexp_t⟩ <;> simp <;> linarith

/-- Two open cones of angular width `3 * π / 2` containing `openCone β (β + π / 2)` cover
`ℂ \ {0}`. -/
theorem two_openCone_union_eq (β : ℝ) :
    openCone β (β + 3 * π / 2) ∪ openCone (β - π) (β + π / 2) = ({(0 : ℂ)}ᶜ : Set ℂ) := by
  refine Subset.antisymm
    (union_subset (fun _ h he ↦ zero_notMem_openCone _ _ (he ▸ h))
      (fun _ h he ↦ zero_notMem_openCone _ _ (he ▸ h))) fun z hz ↦ ?_
  rw [mem_compl_singleton_iff] at hz
  let n : ℤ := ⌊(Complex.arg z - β) / (2 * π)⌋
  let y : ℝ := Complex.arg z - (n : ℝ) * (2 * π)
  have h2pi : 0 < 2 * π := by positivity
  have hy_ge : β ≤ y := by
    have h := Int.floor_le ((Complex.arg z - β) / (2 * π))
    have h' := mul_le_mul_of_nonneg_right h h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at h'
    dsimp [y, n]; linarith
  have hy_lt : y < β + 2 * π := by
    have h := Int.lt_floor_add_one ((Complex.arg z - β) / (2 * π))
    have h' := mul_lt_mul_of_pos_right h h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at h'
    dsimp [y, n]; linarith
  have hexp_y : Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    dsimp [y]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_assoc, show (↑(2 * π) : ℂ) * Complex.I = 2 * ↑π * Complex.I by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  by_cases hy_mid : β < y ∧ y < β + 3 * π / 2
  · exact Or.inl (mem_openCone_of_polar hz hy_mid.1 hy_mid.2 hexp_y)
  · right
    rcases eq_or_lt_of_le hy_ge with hβy | hy_gt
    · exact mem_openCone_of_polar hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hexp_y
    · have hy_ge2 : β + 3 * π / 2 ≤ y := not_lt.mp fun hlt ↦ hy_mid ⟨hy_gt, hlt⟩
      have hexp_y' : Complex.exp (((y - 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
        rw [← hexp_y, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show (↑(2 * π) : ℂ) * Complex.I = 2 * ↑π * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, div_one]
      exact mem_openCone_of_polar hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hexp_y'

/-- Forward desingularization map $u(\xi) = \xi^{-M}$. -/
noncomputable def desingPow (M : ℕ) (ξ : ℂ) : ℂ := (ξ ^ M)⁻¹

/-- Definitional formula for `desingPow`. -/
theorem desingPow_def (M : ℕ) (ξ : ℂ) : desingPow M ξ = (ξ ^ M)⁻¹ := rfl

/-- Evaluation formula for `desingPow`. -/
@[simp, grind =]
theorem desingPow_apply (M : ℕ) (ξ : ℂ) : desingPow M ξ = (ξ ^ M)⁻¹ := rfl

/-- Explicit inverse branch $u_*^{-1}(w) = \exp(-(\log(w e^{-i\theta_0}) + i\theta_0)/M)$
centered at ray angle $\theta_0$. -/
noncomputable def desingInv (θ₀ : ℝ) (M : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-(Complex.log (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
    (θ₀ : ℂ) * Complex.I) / (M : ℂ))

/-- Definitional formula for `desingInv`. -/
theorem desingInv_def (θ₀ : ℝ) (M : ℕ) (w : ℂ) :
    desingInv θ₀ M w = Complex.exp (-(Complex.log (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
      (θ₀ : ℂ) * Complex.I) / (M : ℂ)) := rfl

/-- Evaluation formula for `desingInv`. -/
@[simp, grind =]
theorem desingInv_apply (θ₀ : ℝ) (M : ℕ) (w : ℂ) :
    desingInv θ₀ M w = Complex.exp (-(Complex.log (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
      (θ₀ : ℂ) * Complex.I) / (M : ℂ)) := rfl

private lemma exp_ofReal_mul_I_mem_slitPlane {t : ℝ} (ht1 : -π < t) (ht2 : t < π)
    {x : ℝ} : Complex.exp ((x : ℂ) + (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he : 0 < Real.exp x := Real.exp_pos x
  have hrew : ↑(Real.exp x) * (↑(Real.cos t) + ↑(Real.sin t) * Complex.I) =
      ↑(Real.exp x * Real.cos t) + ↑(Real.exp x * Real.sin t) * Complex.I := by
    push_cast; ring
  rw [hrew]
  have hre : (↑(Real.exp x * Real.cos t) + ↑(Real.exp x * Real.sin t) * Complex.I).re =
      Real.exp x * Real.cos t := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him' : (↑(Real.exp x * Real.cos t) + ↑(Real.exp x * Real.sin t) * Complex.I).im =
      Real.exp x * Real.sin t := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, him']
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · right; exact mul_ne_zero he.ne' (Real.sin_neg_of_neg_of_neg_pi_lt hneg ht1).ne
  · left; simpa using he
  · right; exact mul_ne_zero he.ne' (Real.sin_pos_of_pos_of_lt_pi hpos ht2).ne'

private lemma desingInv_eq_exp_on_cone {θ₁ θ₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ}
    {x y : ℝ} (hy₁ : θ₁ < y) (hy₂ : y < θ₂) :
    desingInv ((θ₁ + θ₂) / 2) M (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I) / (M : ℂ)) := by
  let θ₀ := (θ₁ + θ₂) / 2
  have hdiff1 : -π < y - θ₀ := by dsimp [θ₀]; linarith
  have hdiff2 : y - θ₀ < π := by dsimp [θ₀]; linarith
  have hprod : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
      Complex.exp ((x : ℂ) + ((y - θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hlog : Complex.log (Complex.exp ((x : ℂ) + ((y - θ₀ : ℝ) : ℂ) * Complex.I)) =
      (x : ℂ) + ((y - θ₀ : ℝ) : ℂ) * Complex.I := by
    have him_eq : ((x : ℂ) + ((y - θ₀ : ℝ) : ℂ) * Complex.I).im = y - θ₀ := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    refine Complex.log_exp ?_ ?_
    · rw [him_eq]; exact hdiff1
    · rw [him_eq]; exact hdiff2.le
  rw [desingInv_apply]
  dsimp only [θ₀] at hprod hlog ⊢
  rw [hprod, hlog]
  congr 2; push_cast; ring

/-- On any open cone `openCone θ₁ θ₂` of angular width `< 2 * π`, `desingInv ((θ₁ + θ₂) / 2) M` is
analytic. -/
theorem analyticOnNhd_desingInv_openCone {θ₁ θ₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π) (M : ℕ) :
    AnalyticOnNhd ℂ (desingInv ((θ₁ + θ₂) / 2) M) (openCone θ₁ θ₂) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hw
  let θ₀ := (θ₁ + θ₂) / 2
  have hrot_slit : Complex.exp z * Complex.exp (-((θ₀ : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
    have harg1 : -π < z.im - θ₀ := by dsimp [θ₀]; linarith [hz.1]
    have harg2 : z.im - θ₀ < π := by dsimp [θ₀]; linarith [hz.2]
    have hrew : Complex.exp z * Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
        Complex.exp ((z.re : ℂ) + ((z.im - θ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      conv_lhs => rw [hz_eq]
      push_cast; ring
    rw [hrew]; exact exp_ofReal_mul_I_mem_slitPlane harg1 harg2
  have han_mul : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ * Complex.exp (-((θ₀ : ℂ) * Complex.I)))
      (Complex.exp z) := analyticAt_id.mul analyticAt_const
  have han_log : AnalyticAt ℂ
      (fun ζ : ℂ ↦ Complex.log (ζ * Complex.exp (-((θ₀ : ℂ) * Complex.I))))
      (Complex.exp z) :=
    (analyticAt_clog hrot_slit).comp_of_eq han_mul rfl
  have han_in : AnalyticAt ℂ
      (fun ζ : ℂ ↦ -(Complex.log (ζ * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
        (θ₀ : ℂ) * Complex.I) * ((M : ℂ)⁻¹)) (Complex.exp z) :=
    (han_log.add analyticAt_const).neg.mul analyticAt_const
  have han_exp := (Complex.differentiable_exp.analyticAt _).comp_of_eq han_in rfl
  refine han_exp.congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [θ₀]
  simp only [desingInv_apply, Function.comp_apply, div_eq_mul_inv]

/-- Right-inverse identity `desingPow M (desingInv ((θ₁ + θ₂) / 2) M w) = w` on `openCone θ₁ θ₂`
for `1 ≤ M` and `θ₂ - θ₁ < 2 * π`. -/
theorem desingPow_desingInv_eq {θ₁ θ₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ} (hM : 1 ≤ M)
    {w : ℂ} (hw : w ∈ openCone θ₁ θ₂) :
    desingPow M (desingInv ((θ₁ + θ₂) / 2) M w) = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hz_eq, desingInv_eq_exp_on_cone hlt hz.1 hz.2, desingPow_apply, ← Complex.exp_nat_mul]
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (M : ℂ) * (-((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (M : ℂ)) =
      -((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    field_simp [hMc]
  rw [hmul, Complex.exp_neg, inv_inv]


/-- Left-inverse identity `desingInv ((θ₁ + θ₂) / 2) M (desingPow M ξ) = ξ` on
`desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R` for `1 ≤ M` and `θ₂ - θ₁ < 2 * π`. -/
theorem desingInv_desingPow_eq {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ} (hM : 1 ≤ M)
    {ξ : ℂ} (hξ : ξ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R) :
    desingInv ((θ₁ + θ₂) / 2) M (desingPow M ξ) = ξ := by
  rcases hξ with ⟨w, hw, rfl⟩
  rw [desingPow_desingInv_eq hlt hM hw.1]

/-- Explicit image characterization of `desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R`
for `1 ≤ M`, `θ₂ - θ₁ < 2 * π`, and `0 < R`. -/
theorem desingInv_image_openExteriorCone_eq {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    {M : ℕ} (hM : 1 ≤ M) (hR : 0 < R) :
    desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R =
      openCone (-θ₂ / (M : ℝ)) (-θ₁ / (M : ℝ)) ∩ Metric.ball 0 (R ^ (-1 / (M : ℝ))) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ξ; simp only [mem_image, mem_openExteriorCone_iff, mem_openCone_iff, mem_inter_iff,
    mem_ball_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨⟨z, hz1, hz2, hw_eq⟩, hwR⟩, hξ_eq⟩
    subst hw_eq; subst hξ_eq
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [hz_eq, desingInv_eq_exp_on_cone hlt hz1 hz2]
    have hre : (-((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (M : ℂ)).re = -z.re / (M : ℝ) := by
      simp
    have him : (-((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (M : ℂ)).im = -z.im / (M : ℝ) := by
      simp
    refine ⟨⟨_, by rw [him]; exact div_lt_div_of_pos_right (neg_lt_neg hz2) hM_pos,
      by rw [him]; exact div_lt_div_of_pos_right (neg_lt_neg hz1) hM_pos, rfl⟩, ?_⟩
    rw [Complex.norm_exp, hre]
    rw [Complex.norm_exp, ← Real.exp_log hR] at hwR
    have hlog : Real.log R < z.re := Real.exp_lt_exp.mp hwR
    rw [Real.rpow_def_of_pos hR]
    refine Real.exp_lt_exp.mpr ?_
    have hdiv := div_lt_div_of_pos_right hlog hM_pos
    calc -z.re / (M : ℝ) = -(z.re / (M : ℝ)) := by ring
      _ < -(Real.log R / (M : ℝ)) := neg_lt_neg hdiv
      _ = Real.log R * (-1 / (M : ℝ)) := by ring
  · rintro ⟨⟨ζ, hζ1, hζ2, hξ_eq⟩, hball⟩
    subst hξ_eq
    let z : ℂ := -((M : ℂ) * ζ)
    have hzim1 : θ₁ < z.im := by
      have him : z.im = -(M : ℝ) * ζ.im := by simp [z]
      rw [him]; have hmul := (lt_div_iff₀ hM_pos).mp hζ2; linarith
    have hzim2 : z.im < θ₂ := by
      have him : z.im = -(M : ℝ) * ζ.im := by simp [z]
      rw [him]; have hmul := (div_lt_iff₀ hM_pos).mp hζ1; linarith
    have hz_norm : R < ‖Complex.exp z‖ := by
      rw [Complex.norm_exp] at hball ⊢
      rw [Real.rpow_def_of_pos hR, mul_comm (Real.log R)] at hball
      have hre_lt : ζ.re < -1 / (M : ℝ) * Real.log R := Real.exp_lt_exp.mp hball
      have hlog_lt : Real.log R < z.re := by
        have hre : z.re = -(M : ℝ) * ζ.re := by simp [z]
        rw [hre]
        have hmul := mul_lt_mul_of_pos_left hre_lt hM_pos
        have hm_eq : (M : ℝ) * (-1 / (M : ℝ) * Real.log R) = -Real.log R := by
          field_simp [hM_pos.ne']
        linarith
      simpa [Real.exp_log hR] using Real.exp_lt_exp.mpr hlog_lt
    refine ⟨Complex.exp z, ⟨⟨z, hzim1, hzim2, rfl⟩, hz_norm⟩, ?_⟩
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [hz_eq, desingInv_eq_exp_on_cone hlt hzim1 hzim2, ← hz_eq]
    congr 1; dsimp [z]; field_simp [hMc]

/-- `desingPow M` and `desingInv ((θ₁ + θ₂) / 2) M` form a planar biholomorphism between
`desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R` and `openExteriorCone θ₁ θ₂ R` whenever
`1 ≤ M`, `θ₂ - θ₁ < 2 * π`, and `0 < R`. -/
theorem isBiholomorphicOn_desingPow_openExteriorCone {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    {M : ℕ} (hM : 1 ≤ M) (hR : 0 < R) :
    Complex.IsBiholomorphicOn (desingPow M)
      (desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R) (openExteriorCone θ₁ θ₂ R) := by
  let Ω := desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R
  let Ω_hat := openExteriorCone θ₁ θ₂ R
  have hΩ_eq : Ω = openCone (-θ₂ / (M : ℝ)) (-θ₁ / (M : ℝ)) ∩
      Metric.ball 0 (R ^ (-1 / (M : ℝ))) :=
    desingInv_image_openExteriorCone_eq hlt hM hR
  have h0_not_Ω : (0 : ℂ) ∉ Ω := fun h0 ↦ by
    rw [hΩ_eq] at h0; exact zero_notMem_openCone _ _ h0.1
  have hpow_diff : DifferentiableOn ℂ (desingPow M) Ω := fun ξ hξ ↦ by
    have hξ0 : ξ ≠ 0 := fun heq ↦ h0_not_Ω (heq ▸ hξ)
    exact ((differentiableAt_id.pow M).inv (pow_ne_zero M hξ0)).differentiableWithinAt
  have hinv_diff : DifferentiableOn ℂ (desingInv ((θ₁ + θ₂) / 2) M) Ω_hat :=
    (analyticOnNhd_desingInv_openCone hlt M).differentiableOn.mono inter_subset_left
  refine Complex.IsBiholomorphicOn.of_inv (g := desingInv ((θ₁ + θ₂) / 2) M) hpow_diff hinv_diff
    ?_ (mapsTo_image _ _) ?_ (fun w hw ↦ desingPow_desingInv_eq hlt hM hw.1)
  · rintro ξ ⟨w, hw, rfl⟩
    rwa [desingPow_desingInv_eq hlt hM hw.1]
  · rintro ξ ⟨w, hw, rfl⟩
    rw [desingPow_desingInv_eq hlt hM hw.1]

/-- Characterization of an open symmetric angular cone `openCone (-α) α` (`0 < α ≤ π / 2`) as
the intersection of two open real half-planes. -/
private lemma openCone_symm_eq_halfPlanes {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ π / 2) :
    openCone (-α) α =
      {z : ℂ | 0 < Real.sin α * z.re - Real.cos α * z.im ∧
        0 < Real.sin α * z.re + Real.cos α * z.im} := by
  ext z; simp only [mem_openCone_iff, mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw1, hw2, rfl⟩
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rw [hw_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    have hrew : ↑(Real.exp w.re) * (↑(Real.cos w.im) + ↑(Real.sin w.im) * Complex.I) =
        ↑(Real.exp w.re * Real.cos w.im) + ↑(Real.exp w.re * Real.sin w.im) * Complex.I := by
      push_cast; ring
    rw [hrew]
    have hre : (↑(Real.exp w.re * Real.cos w.im) +
        ↑(Real.exp w.re * Real.sin w.im) * Complex.I).re = Real.exp w.re * Real.cos w.im := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : (↑(Real.exp w.re * Real.cos w.im) +
        ↑(Real.exp w.re * Real.sin w.im) * Complex.I).im = Real.exp w.re * Real.sin w.im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre, him]
    have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
    have hs1 : 0 < Real.sin (α - w.im) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (α + w.im) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs1
    rw [Real.sin_add] at hs2
    refine ⟨?_, ?_⟩
    · calc 0 < Real.exp w.re * (Real.sin α * Real.cos w.im - Real.cos α * Real.sin w.im) :=
            mul_pos hexp_pos hs1
        _ = Real.sin α * (Real.exp w.re * Real.cos w.im) -
              Real.cos α * (Real.exp w.re * Real.sin w.im) := by ring
    · calc 0 < Real.exp w.re * (Real.sin α * Real.cos w.im + Real.cos α * Real.sin w.im) :=
            mul_pos hexp_pos hs2
        _ = Real.sin α * (Real.exp w.re * Real.cos w.im) +
              Real.cos α * (Real.exp w.re * Real.sin w.im) := by ring
  · rintro ⟨h1, h2⟩
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
    have hzre_pos : 0 < z.re := by nlinarith
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hzre_pos
    have harg_lt : |Complex.arg z| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre_pos)
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg_eq : ↑‖z‖ * (↑(Real.cos (Complex.arg z)) + ↑(Real.sin (Complex.arg z)) * Complex.I) =
        z := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hrew : ↑‖z‖ * (↑(Real.cos (Complex.arg z)) + ↑(Real.sin (Complex.arg z)) * Complex.I) =
        ↑(‖z‖ * Real.cos (Complex.arg z)) + ↑(‖z‖ * Real.sin (Complex.arg z)) * Complex.I := by
      push_cast; ring
    rw [hrew] at harg_eq
    have hzre_eq : z.re = ‖z‖ * Real.cos (Complex.arg z) := by
      have h := congrArg Complex.re harg_eq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at h
      linarith
    have hzim_eq : z.im = ‖z‖ * Real.sin (Complex.arg z) := by
      have h := congrArg Complex.im harg_eq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im] at h
      linarith
    have hsin_sub : 0 < Real.sin (α - Complex.arg z) := by
      rw [Real.sin_sub]
      have hnorm_eq : Real.sin α * Real.cos (Complex.arg z) -
          Real.cos α * Real.sin (Complex.arg z) =
          (Real.sin α * z.re - Real.cos α * z.im) / ‖z‖ := by
        rw [hzre_eq, hzim_eq]; field_simp [hnorm_pos.ne']
      rw [hnorm_eq]; exact div_pos h1 hnorm_pos
    have hsin_add : 0 < Real.sin (α + Complex.arg z) := by
      rw [Real.sin_add]
      have hnorm_eq : Real.sin α * Real.cos (Complex.arg z) +
          Real.cos α * Real.sin (Complex.arg z) =
          (Real.sin α * z.re + Real.cos α * z.im) / ‖z‖ := by
        rw [hzre_eq, hzim_eq]; field_simp [hnorm_pos.ne']
      rw [hnorm_eq]; exact div_pos h2 hnorm_pos
    have harg_gt : -α < Complex.arg z := by
      by_contra hle; push Not at hle
      have hnonneg : -π ≤ α + Complex.arg z := by linarith [(abs_lt.mp harg_lt).1]
      exact hsin_add.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hnonneg)
    have harg_lt' : Complex.arg z < α := by
      by_contra hle; push Not at hle
      have hnonneg : -π ≤ α - Complex.arg z := by linarith [(abs_lt.mp harg_lt).2]
      exact hsin_sub.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hnonneg)
    simpa only [mem_openCone_iff] using mem_openCone_of_polar hz0 harg_gt harg_lt' rfl

private lemma convex_openCone_of_width_le_pi {φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂) (hle : φ₂ - φ₁ ≤ π) :
    Convex ℝ (openCone φ₁ φ₂) := by
  let φ₀ := (φ₁ + φ₂) / 2
  let α := (φ₂ - φ₁) / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαpi : α ≤ π / 2 := by dsimp [α]; linarith
  let rot : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ Complex.exp (-((φ₀ : ℂ) * Complex.I)) * z,
      map_add' := mul_add _,
      map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring }
  have hpre : openCone φ₁ φ₂ = rot ⁻¹' openCone (-α) α := by
    ext z; simp only [mem_preimage, mem_openCone_iff, LinearMap.coe_mk, AddHom.coe_mk, rot]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw1, hw2, rfl⟩
      refine ⟨w - (φ₀ : ℂ) * Complex.I, ?_, ?_, ?_⟩
      · simp [φ₀, α]; linarith
      · simp [φ₀, α]; linarith
      · rw [Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, mul_comm]
    · rintro ⟨w, hw1, hw2, hweq⟩
      refine ⟨w + (φ₀ : ℂ) * Complex.I, ?_, ?_, ?_⟩
      · simp [φ₀, α] at hw1 ⊢; linarith
      · simp [φ₀, α] at hw2 ⊢; linarith
      · rw [Complex.exp_add, hweq, mul_comm (Complex.exp (-(↑φ₀ * Complex.I))) z,
          mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hpre, openCone_symm_eq_halfPlanes hα0 hαpi]
  have hc1 : Convex ℝ {z : ℂ | 0 < Real.sin α * z.re - Real.cos α * z.im} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab
      simpa only [zero_mul, zero_add, one_mul] using hy
    · nlinarith
  have hc2 : Convex ℝ {z : ℂ | 0 < Real.sin α * z.re + Real.cos α * z.im} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab
      simpa only [zero_mul, zero_add, one_mul] using hy
    · nlinarith
  exact (hc1.inter hc2).linear_preimage rot

/-- **Convexity of desingularized exterior cones**: whenever `1 ≤ M`, `0 < θ₂ - θ₁ < 2 * π`,
`θ₂ - θ₁ ≤ M * π`, and `0 < R`, the desingularized sector
`Ω := desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R` is open, nonempty, bounded, and
convex. -/
theorem desingInv_image_openExteriorCone_props {θ₁ θ₂ R : ℝ} (hθ : θ₁ < θ₂)
    (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ} (hM : 1 ≤ M) (hwidth : θ₂ - θ₁ ≤ (M : ℝ) * π)
    (hR : 0 < R) :
    IsOpen (desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R) ∧
      (desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R).Nonempty ∧
      Bornology.IsBounded (desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R) ∧
      Convex ℝ (desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΩ_eq : desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R =
      openCone (-θ₂ / (M : ℝ)) (-θ₁ / (M : ℝ)) ∩ Metric.ball 0 (R ^ (-1 / (M : ℝ))) :=
    desingInv_image_openExteriorCone_eq hlt hM hR
  have hdiff : (-θ₁ / (M : ℝ)) - (-θ₂ / (M : ℝ)) = (θ₂ - θ₁) / (M : ℝ) := by ring
  have hcone_lt : -θ₂ / (M : ℝ) < -θ₁ / (M : ℝ) :=
    div_lt_div_of_pos_right (neg_lt_neg hθ) hM_pos
  have hcone_le : (-θ₁ / (M : ℝ)) - (-θ₂ / (M : ℝ)) ≤ π := by
    rw [hdiff]; exact (div_le_iff₀ hM_pos).mpr (by linarith)
  refine ⟨?_, (nonempty_openExteriorCone hθ hR).image _, ?_, ?_⟩
  · exact (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR).isOpen_iff.mpr
      (isOpen_openExteriorCone hlt.le hR)
  · rw [hΩ_eq]; exact isBounded_ball.subset inter_subset_right
  · rw [hΩ_eq]
    exact (convex_openCone_of_width_le_pi hcone_lt hcone_le).inter (convex_ball _ _)

/-- **Section 5.2 Erratum Witness (explicit inversion form)**: for `M = 1`, every choice of
angle `α : ℝ` and radius `R > 0`, the image `(fun w : ℂ ↦ w⁻¹) '' openExteriorCone (α - π / 8)
(α + 13 * π / 8) R` of the paper's `7 * π / 4` cone is **not** convex. -/
theorem not_convex_inv_image_seven_pi_div_four (α : ℝ) {R : ℝ} (hR : 0 < R) :
    ¬ Convex ℝ ((fun w : ℂ ↦ w⁻¹) '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R) := by
  intro hconv
  let S := (fun w : ℂ ↦ w⁻¹) '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R
  let r : ℝ := (2 * R)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  let θ₀ : ℝ := -(α + 3 * π / 4)
  let ξ₁ : ℂ := (r : ℂ) * Complex.exp (((θ₀ - 3 * π / 4 : ℝ) : ℂ) * Complex.I)
  let ξ₂ : ℂ := (r : ℂ) * Complex.exp (((θ₀ + 3 * π / 4 : ℝ) : ℂ) * Complex.I)
  have hξ_mem : ∀ {φ : ℝ}, -(α + 13 * π / 8) < φ → φ < -(α - π / 8) →
      (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ S := by
    intro φ hφ1 hφ2
    let w : ℂ := (2 * R : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))
    refine ⟨w, ⟨⟨↑(Real.log (2 * R)) + ↑(-φ) * Complex.I,
      ⟨by simp; linarith, by simp; linarith⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
      simp [w]
    · dsimp [w]
      rw [norm_mul, show (2 * (R : ℂ)) = ((2 * R : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    · dsimp [w, r]
      rw [mul_inv, ← Complex.exp_neg, neg_neg, Complex.ofReal_inv]
      push_cast; rfl
  have hξ₁ : ξ₁ ∈ S := hξ_mem (by dsimp [θ₀]; linarith [Real.pi_pos])
    (by dsimp [θ₀]; linarith [Real.pi_pos])
  have hξ₂ : ξ₂ ∈ S := hξ_mem (by dsimp [θ₀]; linarith [Real.pi_pos])
    (by dsimp [θ₀]; linarith [Real.pi_pos])
  have hmid := hconv hξ₁ hξ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂ =
      ((Real.cos (3 * π / 4) * r : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    dsimp [ξ₁, ξ₂]
    have h1 : Complex.exp (((θ₀ - 3 * π / 4 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ₀ : ℂ) * Complex.I) *
          Complex.exp (-(((3 * π / 4 : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((θ₀ + 3 * π / 4 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
    have hcos_eq : (Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((3 * π / 4 : ℝ) : ℂ) * Complex.I))) / 2 =
        (Real.cos (3 * π / 4) : ℂ) := by
      rw [Complex.exp_mul_I,
        show -(((3 * π / 4 : ℝ) : ℂ) * Complex.I) = (((-(3 * π / 4) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    calc ((1 / 2 : ℝ) : ℂ) * (↑r * (Complex.exp (↑θ₀ * Complex.I) *
            Complex.exp (-(↑(3 * π / 4) * Complex.I)))) +
          ((1 / 2 : ℝ) : ℂ) * (↑r * (Complex.exp (↑θ₀ * Complex.I) *
            Complex.exp (↑(3 * π / 4) * Complex.I)))
        = ↑r * Complex.exp (↑θ₀ * Complex.I) *
            ((Complex.exp (↑(3 * π / 4) * Complex.I) +
              Complex.exp (-(↑(3 * π / 4) * Complex.I))) / 2) := by push_cast; ring
      _ = ↑r * Complex.exp (↑θ₀ * Complex.I) * (Real.cos (3 * π / 4) : ℂ) := by rw [hcos_eq]
      _ = ((Real.cos (3 * π / 4) * r : ℝ) : ℂ) * Complex.exp (↑θ₀ * Complex.I) := by
          push_cast; ring
  rw [hmid_eq] at hmid
  obtain ⟨w, ⟨⟨z, hz, hw_eq⟩, hwR⟩, hweq⟩ := hmid
  subst hw_eq
  have hcos_neg : Real.cos (3 * π / 4) = -Real.sqrt 2 / 2 := by
    have hpi : 3 * π / 4 = π - π / 4 := by ring
    rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hcoeff_neg : Real.cos (3 * π / 4) * r < 0 := by
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [hcos_neg]; nlinarith
  have hexp_neg_z : (Complex.exp z)⁻¹ =
      ((-Real.cos (3 * π / 4) * r : ℝ) : ℂ) * Complex.exp (((θ₀ + π : ℝ) : ℂ) * Complex.I) := by
    change (fun w : ℂ ↦ w⁻¹) (Complex.exp z) = _ at hweq
    dsimp only at hweq
    rw [hweq, show ((θ₀ + π : ℝ) : ℂ) * Complex.I = (θ₀ : ℂ) * Complex.I + π * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast; ring
  have hnorm_eq : Real.exp (-z.re) = -Real.cos (3 * π / 4) * r := by
    have h := congrArg norm hexp_neg_z
    rw [norm_inv, Complex.norm_exp, ← Real.exp_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one] at h
    exact h
  have hunit_eq : Complex.exp (((-z.im : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ₀ + π : ℝ) : ℂ) * Complex.I) := by
    have h1 : (Complex.exp z)⁻¹ = ((Real.exp (-z.re) : ℝ) : ℂ) *
        Complex.exp (((-z.im : ℝ) : ℂ) * Complex.I) := by
      have hneg_z : -z = ((-z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [← Complex.exp_neg, hneg_z, Complex.exp_add, ← Complex.ofReal_exp]
    rw [h1, hnorm_eq] at hexp_neg_z
    have hne : ((-Real.cos (3 * π / 4) * r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    exact mul_left_cancel₀ hne hexp_neg_z
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hunit_eq
  have him : -z.im = θ₀ + π + (k : ℝ) * (2 * π) := by
    have h := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using h
  have hbound : -(7 * π / 8) < -z.im - θ₀ ∧ -z.im - θ₀ < 7 * π / 8 := by
    dsimp [θ₀]; constructor <;> linarith [hz.1, hz.2]
  rw [him] at hbound
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [Real.pi_pos, hbound.2]
  · have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith [Real.pi_pos, hbound.1]

/-- **Section 5.2 Erratum Witness (`desingInv` form)**: for `M = 1`, every `α : ℝ`, and `R > 0`,
`desingInv (α + 3 * π / 4) 1 '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R` is not convex. -/
theorem not_convex_desingInv_seven_pi_div_four (α : ℝ) {R : ℝ} (hR : 0 < R) :
    ¬ Convex ℝ (desingInv (α + 3 * π / 4) 1 ''
      openExteriorCone (α - π / 8) (α + 13 * π / 8) R) := by
  have heq : desingInv (α + 3 * π / 4) 1 '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R =
      (fun w : ℂ ↦ w⁻¹) '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R := by
    have havg : ((α - π / 8) + (α + 13 * π / 8)) / 2 = α + 3 * π / 4 := by ring
    ext ξ; simp only [mem_image]
    have hpt : ∀ {w : ℂ}, w ∈ openCone (α - π / 8) (α + 13 * π / 8) →
        desingInv (α + 3 * π / 4) 1 w = w⁻¹ := fun {w} hw ↦ by
      have hpow := desingPow_desingInv_eq (θ₁ := α - π / 8) (θ₂ := α + 13 * π / 8)
        (by linarith [Real.pi_pos]) le_rfl hw
      rw [havg, desingPow_apply, pow_one] at hpow
      exact inv_eq_iff_eq_inv.mp hpow
    exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w, hw, (hpt hw.1).symm.trans heq⟩,
      fun ⟨w, hw, heq⟩ ↦ ⟨w, hw, (hpt hw.1).trans heq⟩⟩
  rw [heq]; exact not_convex_inv_image_seven_pi_div_four α hR

/-- **Repaired `< π` cone convexity for `M = 1`**: replacing the `3π / 2` cone by a `π / 2` cone
padded by `π / 8` on each side (total width `3π / 4 < π`) produces an open, nonempty, bounded,
convex domain `Ω` under `desingInv _ 1`. -/
theorem convex_desingInv_repaired_cone_one (α : ℝ) {R : ℝ} (hR : 0 < R) :
    let Ω := desingInv (α + π / 4) 1 '' openExteriorCone (α - π / 8) (α + 5 * π / 8) R
    IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω := by
  have havg : ((α - π / 8) + (α + 5 * π / 8)) / 2 = α + π / 4 := by ring
  simpa only [havg] using desingInv_image_openExteriorCone_props (θ₁ := α - π / 8)
    (θ₂ := α + 5 * π / 8) (M := 1) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    le_rfl (by push_cast; linarith [Real.pi_pos]) hR

end ConesAndDesingularization

/-! ### Section 2: Lemma 5.1 (Divergence Cone) and Lemma 5.2 (Tract Containment) -/

section ConeSelectionAndTractContainment

private lemma not_poleSeriesSummable_union {f : ℂ → ℂ} {S₁ S₂ : Set ℂ} {μ : ℕ} {t : ℝ}
    (h : ¬ poleSeriesSummable f (S₁ ∪ S₂) μ t) :
    ¬ poleSeriesSummable f S₁ μ t ∨ ¬ poleSeriesSummable f S₂ μ t := by
  by_contra hboth; push Not at hboth
  let g : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
  have h1 : Summable ((S₁ \ {0}).indicator g) :=
    summable_subtype_iff_indicator.mp (poleSeriesSummable_iff.mp hboth.1)
  have h2 : Summable ((S₂ \ {0}).indicator g) :=
    summable_subtype_iff_indicator.mp (poleSeriesSummable_iff.mp hboth.2)
  have hg_nn : ∀ a : ℂ, 0 ≤ g a := fun a ↦
    Real.rpow_nonneg (div_nonneg (poleScale_nonneg f a) (Real.rpow_nonneg (norm_nonneg a) _)) t
  have h12 : Summable (((S₁ \ {0}) ∪ (S₂ \ {0})).indicator g) := by
    refine Summable.of_nonneg_of_le (fun a ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) a) (fun a ↦ ?_)
      (h1.add h2)
    by_cases ha1 : a ∈ S₁ \ {0} <;> by_cases ha2 : a ∈ S₂ \ {0} <;>
      simp [ha1, ha2, hg_nn a]
  rw [← union_sdiff_distrib] at h12
  exact h (poleSeriesSummable_iff.mpr (summable_subtype_iff_indicator.mpr h12))

private lemma not_poleSeriesSummable_biUnion_finset {ι : Type*} {f : ℂ → ℂ}
    {U : Finset ι} {A : ι → Set ℂ} {μ : ℕ} {t : ℝ}
    (h : ¬ poleSeriesSummable f (⋃ i ∈ U, A i) μ t) :
    ∃ i ∈ U, ¬ poleSeriesSummable f (A i) μ t := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exfalso; apply h; rw [poleSeriesSummable_iff]
    have hempty : (⋃ i ∈ (∅ : Finset ι), A i) \ {0} = ∅ := by ext x; simp
    rw [hempty]; exact summable_empty
  | insert j U hj ih =>
    have hunion : (⋃ i ∈ insert j U, A i) = A j ∪ ⋃ i ∈ U, A i := by
      ext x; simp
    rw [hunion] at h
    rcases not_poleSeriesSummable_union h with hj_ns | hU_ns
    · exact ⟨j, Finset.mem_insert_self j U, hj_ns⟩
    · obtain ⟨i, hiU, hi_ns⟩ := ih hU_ns
      exact ⟨i, Finset.mem_insert_of_mem hiU, hi_ns⟩

private lemma exists_divergence_of_finset_cover {ι : Type*} (U : Finset ι) (hU : U.Nonempty)
    {f : ℂ → ℂ} {A : ι → Set ℂ} {μ : ℕ} {δ : ℝ}
    (hdiv : ∀ t ∈ Set.Ico 0 δ, ¬ poleSeriesSummable f (⋃ i ∈ U, A i) μ t) :
    ∃ i ∈ U, ∀ t ∈ Set.Ico 0 δ, ¬ poleSeriesSummable f (A i) μ t := by
  classical
  by_contra hnone; push Not at hnone
  have hex : ∀ i : ι, ∃ t : ℝ, i ∈ U → t ∈ Set.Ico 0 δ ∧ poleSeriesSummable f (A i) μ t := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨t, ht1, ht2⟩ := hnone i hi
      exact ⟨t, fun _ ↦ ⟨ht1, ht2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose t ht using hex
  let tmax : ℝ := U.sup' hU t
  have htmax_mem : tmax ∈ Set.Ico 0 δ := by
    obtain ⟨i₀, hi₀U, hi₀⟩ := Finset.exists_mem_eq_sup' hU t
    dsimp [tmax]; rw [hi₀]; exact (ht i₀ hi₀U).1
  have hsum_all : ∀ i ∈ U, poleSeriesSummable f (A i) μ tmax := fun i hiU ↦ by
    have hle : t i ≤ tmax := Finset.le_sup' t hiU
    rcases eq_or_lt_of_le (ht i hiU).1.1 with ht0 | ht_pos
    · have hfin : (A i).Finite := by
        by_contra hinf
        exact not_poleSeriesSummable_zero_of_infinite f (Set.not_finite.mp hinf) μ
          (ht0 ▸ (ht i hiU).2)
      rw [poleSeriesSummable_iff]
      refine summable_of_hasFiniteSupport
        ((Set.finite_univ_iff.mpr (hfin.subset sdiff_subset).to_subtype).subset (Set.subset_univ _))
    · exact poleSeriesSummable_mono_exponent ht_pos hle (ht i hiU).2
  apply hdiv tmax htmax_mem
  by_contra hns
  obtain ⟨i, hiU, hi⟩ := not_poleSeriesSummable_biUnion_finset hns
  exact hi (hsum_all i hiU)

private lemma infinite_inter_openCone_of_five {P : Set ℂ} (hP : P.Infinite) (h0 : (0 : ℂ) ∉ P) :
    ∃ k : Fin 5, (P ∩ openCone (2 * π * (k : ℝ) / 5) (2 * π * (k : ℝ) / 5 + π / 2)).Infinite := by
  by_contra hnone; push Not at hnone
  have hfin_uni : (⋃ k : Fin 5, P ∩ openCone (2 * π * (k : ℝ) / 5)
      (2 * π * (k : ℝ) / 5 + π / 2)).Finite :=
    finite_iUnion fun k ↦ hnone k
  have hP_eq : P = ⋃ k : Fin 5, P ∩ openCone (2 * π * (k : ℝ) / 5)
      (2 * π * (k : ℝ) / 5 + π / 2) := by
    rw [← inter_iUnion, iUnion_five_openCone_eq]
    refine (inter_eq_self_of_subset_left fun z hz ↦ ?_).symm
    rw [mem_compl_singleton_iff]
    rintro rfl; exact h0 hz
  exact hP (hP_eq ▸ hfin_uni)

/-- **Lemma 5.1 (Cone selection, repaired for `M = 1` and preserving convexity for all `M ≥ 1`)**:
for `f ∈ B`, `S ⊆ meromorphicPoles f` infinite, `M ≥ 1` with `{a ∈ S | M < poleMultiplicity f a}`
finite and `{a ∈ S | poleMultiplicity f a = M}` infinite, and
`0 < poleSeriesCriticalExponentOn f S M`, there exist `θ₁ < θ₂` with `θ₂ - θ₁ < 2 * π` and
`(θ₂ - θ₁) + π / 4 ≤ M * π` such that `openCone θ₁ θ₂` contains infinitely many poles in `S` of
multiplicity `M` and the cone-restricted series diverges for all
`t ∈ Set.Ico 0 (poleSeriesCriticalExponentOn f S M)`. -/
theorem exists_divergence_openCone {f : ℂ → ℂ} (hfB : InClassB f) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {M : ℕ} (hM : 1 ≤ M)
    (hM_fin : {a ∈ S | M < poleMultiplicity f a}.Finite)
    (hM_inf : {a ∈ S | poleMultiplicity f a = M}.Infinite)
    (hδ_pos : 0 < poleSeriesCriticalExponentOn f S M) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ - θ₁ < 2 * π ∧ (θ₂ - θ₁) + π / 4 < 2 * π ∧
      (θ₂ - θ₁) + π / 4 ≤ (M : ℝ) * π ∧
      ({a ∈ S | poleMultiplicity f a = M} ∩ openCone θ₁ θ₂).Infinite ∧
      ∀ t ∈ Set.Ico 0 (poleSeriesCriticalExponentOn f S M),
        ¬ poleSeriesSummable f (S ∩ openCone θ₁ θ₂) M t := by
  let δ := poleSeriesCriticalExponentOn f S M
  let P_M := {a ∈ S | poleMultiplicity f a = M}
  have hdiv_all : ∀ t ∈ Set.Ico 0 δ, ¬ poleSeriesSummable f (S \ {0}) M t := fun t ht ↦ by
    have hnot := not_poleSeriesSummable_of_lt_criticalExponentOn hfB hS_sub hS_inf hM ht.2
    intro hsum; apply hnot
    rw [poleSeriesSummable_iff, sdiff_idem] at hsum
    exact poleSeriesSummable_iff.mpr hsum
  rcases eq_or_lt_of_le hM with rfl | hM_ge2
  · -- Case `M = 1`: 5 cones of width `π / 2` (padded width `3π / 4 < π`)
    let Ck : Fin 5 → Set ℂ := fun k ↦
      openCone (2 * π * (k : ℝ) / 5) (2 * π * (k : ℝ) / 5 + π / 2)
    have hS0_eq : S \ {0} = ⋃ k ∈ (Finset.univ : Finset (Fin 5)), S ∩ Ck k := by
      ext x; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_univ, mem_inter_iff]
      constructor
      · rintro ⟨hxS, hx0⟩
        have hx_uni : x ∈ ⋃ k : Fin 5, Ck k := by rw [iUnion_five_openCone_eq]; exact hx0
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx_uni
        exact ⟨k, trivial, hxS, hk⟩
      · rintro ⟨k, _, hxS, hxk⟩
        exact ⟨hxS, fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hxk)⟩
    obtain ⟨k₀, _, hk₀_div⟩ := exists_divergence_of_finset_cover Finset.univ Finset.univ_nonempty
      (hS0_eq ▸ hdiv_all)
    have hinf_k₀ : (S ∩ Ck k₀).Infinite := by
      by_contra hfin
      apply hk₀_div 0 ⟨le_rfl, hδ_pos⟩
      rw [poleSeriesSummable_iff]
      refine summable_of_hasFiniteSupport
        ((Set.finite_univ_iff.mpr
          ((Set.not_infinite.mp hfin).subset sdiff_subset).to_subtype).subset (Set.subset_univ _))
    have hP_M_inf : (P_M ∩ Ck k₀).Infinite := by
      have hsub : (S ∩ Ck k₀) \ {a ∈ S | 1 < poleMultiplicity f a} ⊆ P_M ∩ Ck k₀ := by
        rintro a ⟨⟨haS, haC⟩, hnot⟩
        have hpos : 0 < poleMultiplicity f a := mem_meromorphicPoles_iff.mp (hS_sub haS)
        have hle : poleMultiplicity f a ≤ 1 := not_lt.mp fun hgt ↦ hnot ⟨haS, hgt⟩
        exact ⟨⟨haS, by omega⟩, haC⟩
      exact (hinf_k₀.sdiff hM_fin).mono hsub
    refine ⟨2 * π * (k₀ : ℝ) / 5, 2 * π * (k₀ : ℝ) / 5 + π / 2,
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by push_cast; linarith [Real.pi_pos], hP_M_inf, hk₀_div⟩
  · -- Case `M ≥ 2`: pick `C₀` of width `π / 2` with infinitely many poles of mult `M`, then cover
    -- by `C₁, C₂` of width `3π / 2` both containing `C₀` (padded width `7π / 4 ≤ 2π ≤ Mπ`)
    have hP_M_no0 : (0 : ℂ) ∉ P_M \ {0} := fun h ↦ h.2 rfl
    obtain ⟨k₀, hk₀⟩ := infinite_inter_openCone_of_five (hM_inf.sdiff (finite_singleton 0)) hP_M_no0
    let β := 2 * π * (k₀ : ℝ) / 5
    let C₀ := openCone β (β + π / 2)
    let C₁ := openCone β (β + 3 * π / 2)
    let C₂ := openCone (β - π) (β + π / 2)
    have hC₀_C₁ : C₀ ⊆ C₁ := openCone_mono le_rfl (by linarith [Real.pi_pos])
    have hC₀_C₂ : C₀ ⊆ C₂ := openCone_mono (by linarith [Real.pi_pos]) le_rfl
    have hP_M_C₀ : (P_M ∩ C₀).Infinite := hk₀.mono (inter_subset_inter_left _ sdiff_subset)
    have hS0_eq : S \ {0} = ⋃ b ∈ (Finset.univ : Finset Bool), S ∩ if b then C₁ else C₂ := by
      ext x; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_univ, mem_inter_iff]
      constructor
      · rintro ⟨hxS, hx0⟩
        have hx_uni : x ∈ C₁ ∪ C₂ := by rw [two_openCone_union_eq]; exact hx0
        rcases hx_uni with hx1 | hx2
        · exact ⟨true, trivial, hxS, hx1⟩
        · exact ⟨false, trivial, hxS, hx2⟩
      · rintro ⟨b, _, hxS, hxb⟩
        refine ⟨hxS, fun h0 ↦ ?_⟩
        cases b
        · exact zero_notMem_openCone _ _ (h0 ▸ hxb)
        · exact zero_notMem_openCone _ _ (h0 ▸ hxb)
    obtain ⟨b₀, _, hb₀_div⟩ := exists_divergence_of_finset_cover Finset.univ Finset.univ_nonempty
      (hS0_eq ▸ hdiv_all)
    have hM2_r : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    cases b₀
    · refine ⟨β - π, β + π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], by nlinarith [Real.pi_pos],
        hP_M_C₀.mono (inter_subset_inter_right _ hC₀_C₂),
        fun t ht ↦ by simpa using hb₀_div t ht⟩
    · refine ⟨β, β + 3 * π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], by nlinarith [Real.pi_pos],
        hP_M_C₀.mono (inter_subset_inter_right _ hC₀_C₁),
        fun t ht ↦ by simpa using hb₀_div t ht⟩

/-- **Single-exponent cone divergence selection**: for `S ⊆ meromorphicPoles f`, `M ≥ 1` with
`{a ∈ S | M < poleMultiplicity f a}` finite and `{a ∈ S | poleMultiplicity f a = M}` infinite,
and any single `t : ℝ` at which `poleSeriesSummable f S M t` fails, there exist `θ₁ < θ₂` with
`θ₂ - θ₁ < 2 * π` and `(θ₂ - θ₁) + π / 4 ≤ M * π` such that `openCone θ₁ θ₂` contains
infinitely many poles in `S` of multiplicity `M` and
`¬ poleSeriesSummable f (S ∩ openCone θ₁ θ₂) M t`. -/
theorem exists_divergence_openCone_at {f : ℂ → ℂ} {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) {M : ℕ} (hM : 1 ≤ M)
    (hM_fin : {a ∈ S | M < poleMultiplicity f a}.Finite)
    (hM_inf : {a ∈ S | poleMultiplicity f a = M}.Infinite)
    {t : ℝ} (hdiv : ¬ poleSeriesSummable f S M t) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ - θ₁ < 2 * π ∧ (θ₂ - θ₁) + π / 4 < 2 * π ∧
      (θ₂ - θ₁) + π / 4 ≤ (M : ℝ) * π ∧
      ({a ∈ S | poleMultiplicity f a = M} ∩ openCone θ₁ θ₂).Infinite ∧
      ¬ poleSeriesSummable f (S ∩ openCone θ₁ θ₂) M t := by
  let P_M := {a ∈ S | poleMultiplicity f a = M}
  have hdiv_all : ¬ poleSeriesSummable f (S \ {0}) M t := fun hsum ↦ by
    apply hdiv
    rw [poleSeriesSummable_iff, sdiff_idem] at hsum
    exact poleSeriesSummable_iff.mpr hsum
  rcases eq_or_lt_of_le hM with rfl | hM_ge2
  · let Ck : Fin 5 → Set ℂ := fun k ↦
      openCone (2 * π * (k : ℝ) / 5) (2 * π * (k : ℝ) / 5 + π / 2)
    have hS0_eq : S \ {0} = ⋃ k ∈ (Finset.univ : Finset (Fin 5)), S ∩ Ck k := by
      ext x; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_univ, mem_inter_iff]
      constructor
      · rintro ⟨hxS, hx0⟩
        have hx_uni : x ∈ ⋃ k : Fin 5, Ck k := by rw [iUnion_five_openCone_eq]; exact hx0
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx_uni
        exact ⟨k, trivial, hxS, hk⟩
      · rintro ⟨k, _, hxS, hxk⟩
        exact ⟨hxS, fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hxk)⟩
    obtain ⟨k₀, _, hk₀_div⟩ := not_poleSeriesSummable_biUnion_finset (hS0_eq ▸ hdiv_all)
    have hinf_k₀ : (S ∩ Ck k₀).Infinite := by
      by_contra hfin
      apply hk₀_div
      rw [poleSeriesSummable_iff]
      have : Finite ↥((S ∩ Ck k₀) \ {0}) :=
        ((Set.not_infinite.mp hfin).subset sdiff_subset).to_subtype
      exact Summable.of_finite
    have hP_M_inf : (P_M ∩ Ck k₀).Infinite := by
      have hsub : (S ∩ Ck k₀) \ {a ∈ S | 1 < poleMultiplicity f a} ⊆ P_M ∩ Ck k₀ := by
        rintro a ⟨⟨haS, haC⟩, hnot⟩
        have hpos : 0 < poleMultiplicity f a := mem_meromorphicPoles_iff.mp (hS_sub haS)
        have hle : poleMultiplicity f a ≤ 1 := not_lt.mp fun hgt ↦ hnot ⟨haS, hgt⟩
        exact ⟨⟨haS, by omega⟩, haC⟩
      exact (hinf_k₀.sdiff hM_fin).mono hsub
    refine ⟨2 * π * (k₀ : ℝ) / 5, 2 * π * (k₀ : ℝ) / 5 + π / 2,
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by push_cast; linarith [Real.pi_pos], hP_M_inf, hk₀_div⟩
  · have hP_M_no0 : (0 : ℂ) ∉ P_M \ {0} := fun h ↦ h.2 rfl
    obtain ⟨k₀, hk₀⟩ := infinite_inter_openCone_of_five (hM_inf.sdiff (finite_singleton 0)) hP_M_no0
    let β := 2 * π * (k₀ : ℝ) / 5
    let C₀ := openCone β (β + π / 2)
    let C₁ := openCone β (β + 3 * π / 2)
    let C₂ := openCone (β - π) (β + π / 2)
    have hC₀_C₁ : C₀ ⊆ C₁ := openCone_mono le_rfl (by linarith [Real.pi_pos])
    have hC₀_C₂ : C₀ ⊆ C₂ := openCone_mono (by linarith [Real.pi_pos]) le_rfl
    have hP_M_C₀ : (P_M ∩ C₀).Infinite := hk₀.mono (inter_subset_inter_left _ sdiff_subset)
    have hS0_eq : S \ {0} = (S ∩ C₁) ∪ (S ∩ C₂) := by
      ext x; simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hxS, hx0⟩
        have hx_uni : x ∈ C₁ ∪ C₂ := by rw [two_openCone_union_eq]; exact hx0
        rcases hx_uni with hx1 | hx2
        · exact Or.inl ⟨hxS, hx1⟩
        · exact Or.inr ⟨hxS, hx2⟩
      · rintro (⟨hxS, hx1⟩ | ⟨hxS, hx2⟩)
        · exact ⟨hxS, fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hx1)⟩
        · exact ⟨hxS, fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hx2)⟩
    have hM2_r : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    rcases not_poleSeriesSummable_union (hS0_eq ▸ hdiv_all) with h1_div | h2_div
    · refine ⟨β, β + 3 * π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], by nlinarith [Real.pi_pos],
        hP_M_C₀.mono (inter_subset_inter_right _ hC₀_C₁), h1_div⟩
    · refine ⟨β - π, β + π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], by nlinarith [Real.pi_pos],
        hP_M_C₀.mono (inter_subset_inter_right _ hC₀_C₂), h2_div⟩

private lemma sin_pi_div_eight_gt_quarter : (1 / 4 : ℝ) < Real.sin (π / 8) := by
  have hcos_lt : Real.cos (π / 4) < 3 / 4 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsin_sq : Real.sin (π / 8) ^ 2 = (1 - Real.cos (π / 4)) / 2 := by
    have h := Real.cos_two_mul (π / 8)
    rw [show 2 * (π / 8) = π / 4 by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (π / 8)
    linarith
  have hsq_gt : (1 / 4 : ℝ) ^ 2 < Real.sin (π / 8) ^ 2 := by linarith
  have hpos : 0 < Real.sin (π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith

/-- **Lemma 5.2 (Pole-tract containment inside padded exterior cone)**: when `R' ≥ 2^M * Rz`
with `16 * (Rz / R') ^ (1 / M) ≤ 1 / 5` and `a ∈ meromorphicPolesLE f M ∩ openCone θ₁ θ₂` with
`R₂ < (4 / 5) * ‖a‖`, every point of `poleTract f a R'` lies in
`openExteriorCone (θ₁ - π / 8) (θ₂ + π / 8) R₂`. -/
theorem poleTract_subset_openExteriorCone {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ}
    {R' R₂ θ₁ θ₂ : ℝ} (hR' : (2 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R')
    (hη : 16 * (zeroAvoidanceThreshold f R₀ / R') ^ (1 / (M : ℝ)) ≤ 1 / 5)
    {a : ℂ} (ha : a ∈ meromorphicPolesLE f M) (ha_cone : a ∈ openCone θ₁ θ₂)
    (ha_norm : R₂ < (4 / 5) * ‖a‖) :
    poleTract f a R' ⊆ openExteriorCone (θ₁ - π / 8) (θ₂ + π / 8) R₂ := by
  have ha0 : a ≠ 0 := fun h0 ↦ zero_notMem_openCone θ₁ θ₂ (h0 ▸ ha_cone)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  intro z hz
  have hsub := (norm_sub_le_of_mem_poleTract_le hfB hR₀ hS ha ha0 hR' hz).trans
    (mul_le_mul_of_nonneg_right hη (norm_nonneg a))
  let w : ℂ := (z - a) / a
  have hw_le : ‖w‖ ≤ 1 / 5 := by
    dsimp [w]; rw [norm_div]; exact (div_le_iff₀ ha_pos).mpr hsub
  have hz_norm_gt : R₂ < ‖z‖ := by
    have htri := norm_sub_norm_le a (a - z)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    linarith
  have h1w_re : (4 / 5 : ℝ) ≤ (1 + w).re := by
    have h1 := Complex.abs_re_le_norm w
    have h2 : |w.re| ≤ 1 / 5 := h1.trans hw_le
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp h2).1]
  have h1w_pos : 0 < (1 + w).re := by linarith
  have h1w_norm : (4 / 5 : ℝ) ≤ ‖1 + w‖ := h1w_re.trans (Complex.re_le_norm _)
  have harg_abs_lt_half : |Complex.arg (1 + w)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1w_pos)
  have hsin_lt : |Real.sin (Complex.arg (1 + w))| < Real.sin (π / 8) := by
    have hsin_arg : Real.sin (Complex.arg (1 + w)) = (1 + w).im / ‖1 + w‖ :=
      Complex.sin_arg (1 + w)
    rw [hsin_arg, abs_div, abs_norm]
    have him_le : |(1 + w).im| ≤ 1 / 5 := by
      simp only [Complex.add_im, Complex.one_im, zero_add]
      exact (Complex.abs_im_le_norm w).trans hw_le
    have hquot_le : |(1 + w).im| / ‖1 + w‖ ≤ 1 / 4 := by
      calc |(1 + w).im| / ‖1 + w‖ ≤ (1 / 5) / (4 / 5) :=
            div_le_div₀ (by norm_num) him_le (by norm_num) h1w_norm
        _ = 1 / 4 := by norm_num
    exact hquot_le.trans_lt sin_pi_div_eight_gt_quarter
  have harg_lt : |Complex.arg (1 + w)| < π / 8 := by
    by_contra hge; push Not at hge
    have hpi8_mem : π / 8 ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hneg_pi8_mem : -(π / 8) ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg_mem : Complex.arg (1 + w) ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [(abs_lt.mp harg_abs_lt_half).1],
        by linarith [(abs_lt.mp harg_abs_lt_half).2]⟩
    rcases le_or_gt 0 (Complex.arg (1 + w)) with hnonneg | hneg
    · have hge' : π / 8 ≤ (1 + w).arg := by rwa [abs_of_nonneg hnonneg] at hge
      have hmono := Real.strictMonoOn_sin.monotoneOn hpi8_mem harg_mem hge'
      have hsin_nn : 0 ≤ Real.sin (1 + w).arg :=
        Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith [harg_mem.2])
      rw [abs_of_nonneg hsin_nn] at hsin_lt
      linarith
    · have hge' : (1 + w).arg ≤ -(π / 8) := by
        have := abs_of_neg hneg; linarith
      have hmono := Real.strictMonoOn_sin.monotoneOn harg_mem hneg_pi8_mem hge'
      rw [Real.sin_neg] at hmono
      have hsin_np : Real.sin (1 + w).arg ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg.le (by linarith [harg_mem.1])
      rw [abs_of_nonpos hsin_np] at hsin_lt
      linarith
  rw [mem_openCone_iff] at ha_cone
  obtain ⟨ζa, hζa1, hζa2, hζa_eq⟩ := ha_cone
  have hz_eq : z = a * (1 + w) := by dsimp [w]; field_simp [ha0]; ring
  have h1w_eq : 1 + w = Complex.exp (↑(Real.log ‖1 + w‖) + ↑(Complex.arg (1 + w)) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith),
      Complex.norm_mul_exp_arg_mul_I]
  refine ⟨?_, hz_norm_gt⟩
  rw [mem_openCone_iff]
  refine ⟨ζa + (↑(Real.log ‖1 + w‖) + ↑(Complex.arg (1 + w)) * Complex.I), ?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    linarith [hζa1, (abs_lt.mp harg_lt).1]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    linarith [hζa2, (abs_lt.mp harg_lt).2]
  · rw [Complex.exp_add, hζa_eq, ← h1w_eq, ← hz_eq]

end ConeSelectionAndTractContainment

end Papers.arxiv_2103_02254
