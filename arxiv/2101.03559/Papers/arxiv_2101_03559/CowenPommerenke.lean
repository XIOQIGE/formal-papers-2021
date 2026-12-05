/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03559.BoundaryCayley
public import Papers.arxiv_2101_03559.IteratedQuotientJet
public import Papers.arxiv_2101_03559.TwoPointJulia

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Cowen–Pommerenke Inequalities and Multipoint Fixed-Point Estimates

Formalizes Proposition 3.11 / Theorem 1.8 (`\label{th:1.CPtrue}`, `\label{eq:1.CPu}`,
`\label{th:0.CPtrue}`), Proposition 4.10 (`\label{th:2.CP}`), Proposition 4.11 (`\label{th:2.CPn}`),
Theorem 4.12 / Theorem 1.9 (`\label{th:2.CPgenz}`, `\label{th:0.CPgenz}`), Corollary 4.13 /
Corollary 1.10 (`\label{th:2.CPgen}`, `\label{th:0.CPgen}`), the `k = 1` reduction, and
intended-domain witnesses from Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`),
proved under standard Lean axioms.

## Main declarations

* `cowen_pommerenke_zero_re`, `cowen_pommerenke_zero_norm`,
  `cowen_pommerenke_zero_re_eq_exists_iff`, `cowen_pommerenke_zero_re_eq_forall_iff`,
  `cowen_pommerenke_zero_norm_eq_exists_iff`, `cowen_pommerenke_zero_norm_eq_forall_iff`,
  `cowen_pommerenke`, `cowen_pommerenke_eq_iff`.
* `nontangentialVal_iterHypDiffQuot_two_zero_of_map_zero`,
  `boundaryDilationVal_iterHypDiffQuot_two_zero_of_map_zero`, `three_point_julia_zero_ne`,
  `three_point_julia_zero_deriv`, `three_point_julia_zero_eq_exists_iff`,
  `three_point_julia_zero_eq_forall_iff`, `three_point_julia_zero_eq_at_one_iff_forall`.
* `boundaryDilation_iterHypDiffQuot_replicate_zero_lt_top`,
  `nontangentialVal_iterHypDiffQuot_replicate_zero`,
  `boundaryDilationVal_iterHypDiffQuot_replicate_zero`, `multipoint_julia_zero_ne`,
  `multipoint_julia_zero_deriv`, `multipoint_julia_zero_eq_exists_iff`,
  `multipoint_julia_zero_eq_forall_iff`, `multipoint_julia_zero_eq_at_one_iff_forall`.
* `boundaryDilation_iterHypDiffQuot_replicate_fixedPt_lt_top`,
  `boundaryDilationVal_iterHypDiffQuot_replicate_fixedPt`,
  `nontangentialVal_iterHypDiffQuot_replicate_fixedPt`,
  `nontangentialVal_iterHypDiffQuot_replicate_fixedPt_eq_one_iff`,
  `cowen_pommerenke_multipoint_denom_pos`, `cowen_pommerenke_multipoint_re`,
  `cowen_pommerenke_multipoint_re_eq_exists_iff`, `cowen_pommerenke_multipoint_re_eq_forall_iff`,
  `cowen_pommerenke_multipoint`, `cowen_pommerenke_multipoint_eq_iff`,
  `fixedPt_boundary_condition_one`.
* `cowen_pommerenke_multipoint_zero`, `cowen_pommerenke_multipoint_zero_eq_iff`,
  `nonvacuous_cowen_pommerenke_multipoint_equality`,
  `nonvacuous_cowen_pommerenke_multipoint_strict`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 0: Shared Sphere/Disc Algebraic Helpers -/

section SharedHelpers

private lemma sphere_mul_conj {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : u * starRingEnd ℂ u = 1 := by
  rw [Complex.mul_conj', mem_sphere_zero_iff_norm.mp hu]; norm_num

private lemma sphere_ne_zero {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)

private lemma sub_ne_zero_of_sphere_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : σ - z ≠ 0 := fun h ↦ by
  have h1 := mem_ball_zero_iff.mp hz; have h2 := mem_sphere_zero_iff_norm.mp hσ
  rw [sub_eq_zero.mp h] at h2; linarith

private lemma one_sub_conj_mul_sphere_ne_zero {u w : ℂ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ w * u ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_sphere_zero_iff_norm.mp hu).le (mem_ball_zero_iff.mp hw)

private lemma mem_ball_replicate {m : ℕ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ∀ u ∈ List.replicate m z₀, u ∈ ball (0 : ℂ) 1 := fun _ hu ↦ by
  simp only [List.mem_replicate] at hu; rw [hu.2]; exact hz₀

private lemma mem_ball_two_zero : ∀ u ∈ ([0, 0] : List ℂ), u ∈ ball (0 : ℂ) 1 := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact mem_ball_self one_pos

private lemma norm_sub_sq_div_norm_sub_sq_of_sphere {σ τ z₀ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ‖σ - z₀‖ ^ 2 / ‖τ - z₀‖ ^ 2 =
      1 + 2 * (((τ - σ) * starRingEnd ℂ z₀) / ((‖τ - z₀‖ ^ 2 : ℝ) : ℂ)).re := by
  have hτz_pos : 0 < ‖τ - z₀‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball hτ hz₀)) 2
  have hsq : ∀ u ∈ sphere (0 : ℂ) 1, u.re ^ 2 + u.im ^ 2 = 1 := fun u hu ↦ by
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hu)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h; nlinarith
  have hdiff : ‖σ - z₀‖ ^ 2 - ‖τ - z₀‖ ^ 2 = 2 * ((τ - σ) * starRingEnd ℂ z₀).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith [hsq σ hσ, hsq τ hτ]
  have hre : (((τ - σ) * starRingEnd ℂ z₀) / ((‖τ - z₀‖ ^ 2 : ℝ) : ℂ)).re =
      ((τ - σ) * starRingEnd ℂ z₀).re / ‖τ - z₀‖ ^ 2 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv,
      mul_comm]
  rw [hre, div_eq_iff hτz_pos.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hτz_pos.ne']
  linarith

end SharedHelpers

/-! ### Section 1: Cowen–Pommerenke Inequality (`\label{th:1.CPtrue}`, `\label{eq:1.CPu}`) -/

section CowenPommerenkeClassical

private lemma hypDiffQuot_fixedPt_boundary_data {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix₀ : f z₀ = z₀)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    (hfix : nontangentialVal f σ = σ) :
    boundaryDilation (fun z ↦ hypDiffQuot f z z₀) σ < ⊤ ∧
      boundaryDilationVal (fun z ↦ hypDiffQuot f z z₀) σ =
        (boundaryDilationVal f σ - 1) * ((1 - ‖z₀‖ ^ 2) / ‖σ - z₀‖ ^ 2) ∧
      Complex.HasNontangentialLimit (fun z ↦ hypDiffQuot f z z₀) σ 1 := by
  obtain ⟨_, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  rw [hfix] at hlim
  refine ⟨(forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ z₀ hz₀, ?_,
    ?_⟩
  · rw [boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hz₀, hypBoundaryDilationVal_def,
      hfix₀, hfix]; ring
  · have hq := hasNontangentialLimit_hypDiffQuot hσ hz₀ (hmaps hz₀) hσ hlim
    rwa [hfix₀, div_self (div_ne_zero (sub_ne_zero_of_sphere_ball hσ hz₀)
      (one_sub_conj_mul_sphere_ne_zero hσ hz₀))] at hq

private lemma hypDiffQuot_zero_boundary_data {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
    (hf0 : f 0 = 0) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    (hfix : nontangentialVal f σ = σ) :
    boundaryDilation (fun z ↦ hypDiffQuot f z 0) σ < ⊤ ∧
      boundaryDilationVal (fun z ↦ hypDiffQuot f z 0) σ = boundaryDilationVal f σ - 1 ∧
      Complex.HasNontangentialLimit (fun z ↦ hypDiffQuot f z 0) σ 1 := by
  obtain ⟨h1, h2, h3⟩ :=
    hypDiffQuot_fixedPt_boundary_data hf hmaps hnotAut (mem_ball_self one_pos) hf0 hσ hβ hfix
  exact ⟨h1, by simpa [mem_sphere_zero_iff_norm.mp hσ] using h2, h3⟩

private lemma isBlaschkeOfDegree_hypDiffQuot_zero_iff {n : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z 0) n ↔ IsBlaschkeOfDegree f (n + 1) :=
  ⟨fun hB ↦ (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (Nat.succ_pos n)).mpr
      ⟨0, mem_ball_self one_pos, by simpa using hB⟩,
    fun hB ↦ by simpa using (isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps
      (Nat.succ_pos n)).mp hB 0 (mem_ball_self one_pos)⟩

section CPZero
variable {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f) (hf0 : f 0 = 0)
  {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
  (hβ : ∀ j, boundaryDilation f (σ j) < ⊤) (hfix : ∀ j, nontangentialVal f (σ j) = σ j)
include hf hmaps hnotAut hf0 hσ_inj hσ_mem hβ hfix

/-- **Cowen–Pommerenke interior inequality at `0` (real-part form, `\label{eq:1.CPu}`)**: for
all `z ∈ Metric.ball (0 : ℂ) 1`,
`∑ j, (β_f(σ j) - 1)⁻¹ * ((σ j + z) / (σ j - z)).re ≤ ((1 + q z) / (1 - q z)).re`, where
`q z = f z / z` for `z ≠ 0` and `deriv f 0` at `z = 0`. -/
theorem cowen_pommerenke_zero_re {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((σ j + z) / (σ j - z)).re ≤
      ((1 + (if z = 0 then deriv f 0 else f z / z)) /
        (1 - (if z = 0 then deriv f 0 else f z / z))).re := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  have h := re_cayley_ge_sum_of_boundary_one
    (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
    (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2) z hz
  rw [hypDiffQuot_zero_of_map_zero hf0 z] at h; simpa only [fun j ↦ (hd j).2.1] using h

/-- **Cowen–Pommerenke interior inequality at `0` (norm-squared form, `\label{eq:1.CPu}`)**:
norm-squared version of `cowen_pommerenke_zero_re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem cowen_pommerenke_zero_norm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2) ≤
      (1 - ‖if z = 0 then deriv f 0 else f z / z‖ ^ 2) /
        ‖1 - (if z = 0 then deriv f 0 else f z / z)‖ ^ 2 := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  have h := cayley_norm_ge_sum_of_boundary_one
    (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
    (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2) z hz
  rw [hypDiffQuot_zero_of_map_zero hf0 z] at h; simpa only [fun j ↦ (hd j).2.1] using h

/-- **Pointwise equality rigidity for `cowen_pommerenke_zero_re`**: equality holds at some
`z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + 1)`. -/
theorem cowen_pommerenke_zero_re_eq_exists_iff :
    (∃ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((σ j + z) / (σ j - z)).re) =
        ((1 + (if z = 0 then deriv f 0 else f z / z)) /
          (1 - (if z = 0 then deriv f 0 else f z / z))).re) ↔
      IsBlaschkeOfDegree f (n + 1) := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  rw [← isBlaschkeOfDegree_hypDiffQuot_zero_iff hf hmaps,
    ← re_cayley_eq_exists_iff_isBlaschkeOfDegree
      (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
      (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ by
    rw [hypDiffQuot_zero_of_map_zero hf0 z]; simp only [fun j ↦ (hd j).2.1]

/-- **Global equality rigidity for `cowen_pommerenke_zero_re`**: equality holds for all
`z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + 1)`. -/
theorem cowen_pommerenke_zero_re_eq_forall_iff :
    (∀ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((σ j + z) / (σ j - z)).re) =
        ((1 + (if z = 0 then deriv f 0 else f z / z)) /
          (1 - (if z = 0 then deriv f 0 else f z / z))).re) ↔
      IsBlaschkeOfDegree f (n + 1) := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  rw [← isBlaschkeOfDegree_hypDiffQuot_zero_iff hf hmaps,
    ← re_cayley_eq_forall_iff_isBlaschkeOfDegree
      (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
      (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)]
  exact forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
    rw [hypDiffQuot_zero_of_map_zero hf0 z]; simp only [fun j ↦ (hd j).2.1]

/-- **Pointwise equality rigidity for `cowen_pommerenke_zero_norm`**: equality holds at some
`z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + 1)`. -/
theorem cowen_pommerenke_zero_norm_eq_exists_iff :
    (∃ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2)) =
        (1 - ‖if z = 0 then deriv f 0 else f z / z‖ ^ 2) /
          ‖1 - (if z = 0 then deriv f 0 else f z / z)‖ ^ 2) ↔
      IsBlaschkeOfDegree f (n + 1) := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  rw [← isBlaschkeOfDegree_hypDiffQuot_zero_iff hf hmaps,
    ← cayley_eq_exists_iff_isBlaschkeOfDegree
      (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
      (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ by
    rw [hypDiffQuot_zero_of_map_zero hf0 z]; simp only [fun j ↦ (hd j).2.1]

/-- **Global equality rigidity for `cowen_pommerenke_zero_norm`**: equality holds for all
`z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + 1)`. -/
theorem cowen_pommerenke_zero_norm_eq_forall_iff :
    (∀ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2)) =
        (1 - ‖if z = 0 then deriv f 0 else f z / z‖ ^ 2) /
          ‖1 - (if z = 0 then deriv f 0 else f z / z)‖ ^ 2) ↔
      IsBlaschkeOfDegree f (n + 1) := by
  have hd := fun j ↦ hypDiffQuot_zero_boundary_data hf hmaps hnotAut hf0 (hσ_mem j) (hβ j) (hfix j)
  rw [← isBlaschkeOfDegree_hypDiffQuot_zero_iff hf hmaps,
    ← cayley_eq_forall_iff_isBlaschkeOfDegree
      (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
      (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos)) hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)]
  exact forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
    rw [hypDiffQuot_zero_of_map_zero hf0 z]; simp only [fun j ↦ (hd j).2.1]

end CPZero

section CPGeneral
variable {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
  {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix₀ : f z₀ = z₀)
  {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
  (hβ : ∀ j, boundaryDilation f (σ j) < ⊤) (hfix : ∀ j, nontangentialVal f (σ j) = σ j)
include hf hmaps hnotAut hz₀ hfix₀ hσ_inj hσ_mem hβ hfix

omit hσ_inj in
private lemma cowen_pommerenke_term_cancel (j : Fin n) :
    (boundaryDilationVal (fun z ↦ hypDiffQuot f z z₀) (σ j))⁻¹ *
        ((1 - ‖z₀‖ ^ 2) / ‖σ j - z₀‖ ^ 2) =
      (boundaryDilationVal f (σ j) - 1)⁻¹ := by
  have hbd := (hypDiffQuot_fixedPt_boundary_data hf hmaps hnotAut hz₀ hfix₀ (hσ_mem j) (hβ j)
    (hfix j)).2.1
  have hfac := div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball (hσ_mem j) hz₀)) 2)
  rw [hbd, mul_inv, mul_assoc, inv_mul_cancel₀ hfac.ne', mul_one]

omit hf hmaps hnotAut hσ_inj hσ_mem hβ hfix in
private lemma hypDiffQuot_self_eq_deriv_of_fix : hypDiffQuot f z₀ z₀ = deriv f z₀ := by
  rw [hypDiffQuot_self, hypDeriv_def, hfix₀,
    div_self (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)).ne',
    Complex.ofReal_one, mul_one]

/-- **Cowen–Pommerenke inequality (`\label{th:1.CPtrue}`, `\label{eq:1.CPtrue}`)**: for a
non-automorphism holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` with interior fixed point
`z₀` and `n` distinct boundary fixed points `σ j` of finite boundary dilation,
`∑ j, (boundaryDilationVal f (σ j) - 1)⁻¹ ≤ (1 - ‖deriv f z₀‖ ^ 2) / ‖1 - deriv f z₀‖ ^ 2`. -/
theorem cowen_pommerenke :
    ∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ ≤
      (1 - ‖deriv f z₀‖ ^ 2) / ‖1 - deriv f z₀‖ ^ 2 := by
  have hd := fun j ↦ hypDiffQuot_fixedPt_boundary_data hf hmaps hnotAut hz₀ hfix₀
    (hσ_mem j) (hβ j) (hfix j)
  have h := cayley_norm_ge_sum_of_boundary_one (differentiableOn_hypDiffQuot hf hmaps hz₀)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hz₀) hσ_inj hσ_mem
    (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2) z₀ hz₀
  rw [hypDiffQuot_self_eq_deriv_of_fix hz₀ hfix₀] at h
  simpa only [cowen_pommerenke_term_cancel hf hmaps hnotAut hz₀ hfix₀ hσ_mem hβ hfix] using h

/-- **Blaschke-degree rigidity for the Cowen–Pommerenke inequality (`\label{th:1.CPtrue}`)**:
equality holds in `cowen_pommerenke` iff `IsBlaschkeOfDegree f (n + 1)`. -/
theorem cowen_pommerenke_eq_iff :
    (∑ j : Fin n, (boundaryDilationVal f (σ j) - 1)⁻¹ =
        (1 - ‖deriv f z₀‖ ^ 2) / ‖1 - deriv f z₀‖ ^ 2) ↔
      IsBlaschkeOfDegree f (n + 1) := by
  have hd := fun j ↦ hypDiffQuot_fixedPt_boundary_data hf hmaps hnotAut hz₀ hfix₀
    (hσ_mem j) (hβ j) (hfix j)
  have hg_diff := differentiableOn_hypDiffQuot hf hmaps hz₀
  have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut hz₀
  have ht := cowen_pommerenke_term_cancel hf hmaps hnotAut hz₀ hfix₀ hσ_mem hβ hfix
  have hself := hypDiffQuot_self_eq_deriv_of_fix hz₀ hfix₀
  constructor
  · intro heq
    have hB := (cayley_eq_exists_iff_isBlaschkeOfDegree hg_diff hg_maps hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)).mp
      ⟨z₀, hz₀, by simpa only [ht, hself] using heq⟩
    exact (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (Nat.succ_pos n)).mpr
      ⟨z₀, hz₀, by simpa using hB⟩
  · intro hfB
    have hB : IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z z₀) n := by
      simpa using (isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (Nat.succ_pos n)).mp
        hfB z₀ hz₀
    have heq := (cayley_eq_forall_iff_isBlaschkeOfDegree hg_diff hg_maps hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.2)).mpr hB z₀ hz₀
    simpa only [ht, hself] using heq

end CPGeneral
end CowenPommerenkeClassical

/-! ### Section 2: Origin-Fixing Three-Point Julia Lemma (`\label{th:2.CP}`) -/

section ThreePointJuliaZero
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d)
  {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0)
include hf hmaps hnotB hσ hβ hf0

private lemma iterHypDiffQuot_two_zero_boundary_data :
    boundaryDilation (iterHypDiffQuot f [0, 0]) σ < ⊤ ∧
      nontangentialVal (iterHypDiffQuot f [0, 0]) σ =
        (starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
          (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) ∧
      boundaryDilationVal (iterHypDiffQuot f [0, 0]) σ =
        ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
          (boundaryDilationVal f σ - 1) - 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnotAut : ¬ IsDiscAut f := by
    rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 (by decide)
  have hg₁_diff := differentiableOn_hypDiffQuot hf hmaps h0
  have hg₁_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut h0
  have hg₁_notAut : ¬ IsDiscAut (fun z ↦ hypDiffQuot f z 0) := fun hAut ↦
    hnotB 2 le_rfl ((isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mpr
      ⟨0, h0, isBlaschkeOfDegree_one_iff_isDiscAut.mpr hAut⟩)
  have hg₁_0 : hypDiffQuot f 0 0 = deriv f 0 := hypDiffQuot_zero_zero_of_map_zero hf0
  have hg₁_β : boundaryDilation (fun z ↦ hypDiffQuot f z 0) σ < ⊤ :=
    (forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ 0 h0
  obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have hg₁_nt : nontangentialVal (fun z ↦ hypDiffQuot f z 0) σ = nontangentialVal f σ / σ := by
    rw [← hypDiffQuotBoundary_def, hypDiffQuotBoundary_eq hσ h0 (hmaps h0) hτ hlim, hf0]; simp
  have hg₁_bd : boundaryDilationVal (fun z ↦ hypDiffQuot f z 0) σ = boundaryDilationVal f σ - 1 :=
    by rw [boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ h0, hypBoundaryDilationVal_def,
      hf0]; simp [mem_sphere_zero_iff_norm.mp hτ, mem_sphere_zero_iff_norm.mp hσ]
  obtain ⟨hτ₁, hlim₁, _⟩ := hasNontangentialLimit_nontangentialVal hg₁_diff hg₁_maps hσ hg₁_β
  rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]
  refine ⟨(forall_boundaryDilation_hypDiffQuot_lt_top_iff hg₁_diff hg₁_maps hg₁_notAut hσ).mpr
    hg₁_β 0 h0, ?_, ?_⟩
  · rw [← hypDiffQuotBoundary_def,
      hypDiffQuotBoundary_eq (f := fun z ↦ hypDiffQuot f z 0) hσ h0 (hg₁_maps h0) hτ₁ hlim₁,
      hg₁_0, hg₁_nt]
    simp only [map_zero, zero_mul, sub_zero, div_one]
    rw [div_eq_mul_inv (nontangentialVal f σ), div_eq_mul_inv _ σ,
      inv_eq_of_mul_eq_one_right (sphere_mul_conj hσ)]; ring
  · rw [boundaryDilationVal_hypDiffQuot_eq hg₁_diff hg₁_maps hg₁_notAut hσ hg₁_β h0,
      hypBoundaryDilationVal_def, hg₁_0, hg₁_nt, hg₁_bd]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one, mul_comm]

/-- Nontangential boundary value of `iterHypDiffQuot f [0, 0]` at `σ ∈ sphere 0 1` when `f 0 = 0`
and `f` has no Blaschke degree `≤ 2`. -/
theorem nontangentialVal_iterHypDiffQuot_two_zero_of_map_zero :
    nontangentialVal (iterHypDiffQuot f [0, 0]) σ =
      (starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
        (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) :=
  (iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0).2.1

/-- Boundary dilation coefficient of `iterHypDiffQuot f [0, 0]` at `σ ∈ sphere 0 1` when `f 0 = 0`
and `f` has no Blaschke degree `≤ 2`. -/
theorem boundaryDilationVal_iterHypDiffQuot_two_zero_of_map_zero :
    boundaryDilationVal (iterHypDiffQuot f [0, 0]) σ =
      ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
        (boundaryDilationVal f σ - 1) - 1 :=
  (iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0).2.2

/-- **Origin-fixing three-point Julia inequality off `0` (`\label{th:2.CP}`, `\label{eq:2.Jz}`)**:
three-point horocyclic inequality for all `z ∈ Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem three_point_julia_zero_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
          (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
        ((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2 /
      (1 - ‖((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2) ≤
      (((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
        (boundaryDilationVal f σ - 1) - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨hβ₂, hnt₂, hbd₂⟩ := iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0
  have hj := julia_ineq_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB mem_ball_two_zero (by decide))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB mem_ball_two_zero (by decide)) hσ hβ₂ z hz
  rwa [hnt₂, hbd₂, iterHypDiffQuot_two_zero_ne_of_map_zero hf0 hz0] at hj

/-- **Origin-fixing three-point Julia inequality at `0` (`\label{th:2.CP}`, `\label{eq:2.Jzz}`)**:
second-derivative specialization of `three_point_julia_zero_ne` at `z = 0`. -/
theorem three_point_julia_zero_deriv :
    ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
          (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
        iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 /
      (1 - ‖iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2) ≤
      ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
        (boundaryDilationVal f σ - 1) - 1 := by
  obtain ⟨hβ₂, hnt₂, hbd₂⟩ := iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0
  have hj := julia_ineq_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB mem_ball_two_zero (by decide))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB mem_ball_two_zero (by decide))
    hσ hβ₂ 0 (mem_ball_self one_pos)
  rw [hnt₂, hbd₂, iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0] at hj
  simpa [mem_sphere_zero_iff_norm.mp hσ] using hj

/-- **Existential equality rigidity for Proposition 4.10 (`\label{th:2.CP}`)**: equality occurs
in `\label{eq:2.Jz}` at some `z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0}` or in `\label{eq:2.Jzz}` iff
`IsBlaschkeOfDegree f 3`. -/
theorem three_point_julia_zero_eq_exists_iff :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
        ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
              (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
            ((f z₀ / z₀ - deriv f 0) / z₀) / (1 - starRingEnd ℂ (deriv f 0) * (f z₀ / z₀))‖ ^ 2 /
          (1 - ‖((f z₀ / z₀ - deriv f 0) / z₀) /
              (1 - starRingEnd ℂ (deriv f 0) * (f z₀ / z₀))‖ ^ 2) =
          (((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
            (boundaryDilationVal f σ - 1) - 1) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
      ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
            (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
          iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 /
        (1 - ‖iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2) =
        ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
          (boundaryDilationVal f σ - 1) - 1) ↔
      IsBlaschkeOfDegree f 3 := by
  obtain ⟨hβ₂, hnt₂, hbd₂⟩ := iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0
  have hg_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB mem_ball_two_zero (by decide)
  have hg_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB mem_ball_two_zero (by decide)
  have hB3 : (∃ z₀ ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal (iterHypDiffQuot f [0, 0]) σ - iterHypDiffQuot f [0, 0] z₀‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f [0, 0] z₀‖ ^ 2) =
        boundaryDilationVal (iterHypDiffQuot f [0, 0]) σ * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      IsBlaschkeOfDegree f 3 := by
    rw [julia_eq_at_one_iff_forall hg_diff hg_maps hσ hβ₂,
      julia_eq_iff_bijOn hg_diff hg_maps hσ hβ₂,
      show (3 : ℕ) = 1 + ([0, 0] : List ℂ).length by decide,
      ← isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB mem_ball_two_zero (by decide) 1,
      isBlaschkeOfDegree_one_iff_isDiscAut, isDiscAut_iff]
    exact ⟨fun hbij ↦ ⟨hg_diff, hbij⟩, fun h ↦ h.2⟩
  rw [← hB3, hnt₂, hbd₂]
  constructor
  · rintro (⟨z₀, ⟨hz₀, hz₀_ne⟩, heq⟩ | heq)
    · exact ⟨z₀, hz₀, by rwa [iterHypDiffQuot_two_zero_ne_of_map_zero hf0 hz₀_ne]⟩
    · refine ⟨0, mem_ball_self one_pos, ?_⟩
      rw [iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0]
      simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
  · rintro ⟨z₀, hz₀, heq⟩; by_cases hz₀_ne : z₀ = 0
    · subst hz₀_ne; right; rw [iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0] at heq
      simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
    · left; exact ⟨z₀, ⟨hz₀, hz₀_ne⟩, by rwa [← iterHypDiffQuot_two_zero_ne_of_map_zero hf0 hz₀_ne]⟩

/-- **Universal equality rigidity for Proposition 4.10 (`\label{th:2.CP}`)**: equality holds
for all `z ∈ Metric.ball (0 : ℂ) 1 \ {0}` in `\label{eq:2.Jz}` and in `\label{eq:2.Jzz}` iff
`IsBlaschkeOfDegree f 3`. -/
theorem three_point_julia_zero_eq_forall_iff :
    ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
              (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
            ((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2 /
          (1 - ‖((f z / z - deriv f 0) / z) /
              (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2) =
          (((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
            (boundaryDilationVal f σ - 1) - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
      ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
            (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
          iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 /
        (1 - ‖iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2) =
        ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
          (boundaryDilationVal f σ - 1) - 1) ↔
      IsBlaschkeOfDegree f 3 := by
  obtain ⟨hβ₂, hnt₂, hbd₂⟩ := iterHypDiffQuot_two_zero_boundary_data hf hmaps hnotB hσ hβ hf0
  have hg_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB mem_ball_two_zero (by decide)
  have hg_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB mem_ball_two_zero (by decide)
  refine ⟨fun ⟨_, h0⟩ ↦ (three_point_julia_zero_eq_exists_iff hf hmaps hnotB hσ hβ hf0).mp
    (Or.inr h0), fun hf3 ↦ ?_⟩
  have hB1 := (isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB mem_ball_two_zero
    (by decide) 1).mpr hf3
  have hall := (julia_eq_iff_bijOn hg_diff hg_maps hσ hβ₂).mpr
    (isDiscAut_iff.mp (isBlaschkeOfDegree_one_iff_isDiscAut.mp hB1)).2
  refine ⟨fun z ⟨hz, hz_ne⟩ ↦ ?_, ?_⟩
  · have h := hall z hz; rwa [hnt₂, hbd₂, iterHypDiffQuot_two_zero_ne_of_map_zero hf0 hz_ne] at h
  · have h := hall 0 (mem_ball_self one_pos)
    rw [hnt₂, hbd₂, iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0] at h
    simpa [mem_sphere_zero_iff_norm.mp hσ] using h

/-- **Pointwise vs. universal equality equivalence for Proposition 4.10 (`\label{th:2.CP}`)**:
equality occurs at one point (or in `\label{eq:2.Jzz}`) iff it occurs everywhere. -/
theorem three_point_julia_zero_eq_at_one_iff_forall :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
        ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
              (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
            ((f z₀ / z₀ - deriv f 0) / z₀) / (1 - starRingEnd ℂ (deriv f 0) * (f z₀ / z₀))‖ ^ 2 /
          (1 - ‖((f z₀ / z₀ - deriv f 0) / z₀) /
              (1 - starRingEnd ℂ (deriv f 0) * (f z₀ / z₀))‖ ^ 2) =
          (((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
            (boundaryDilationVal f σ - 1) - 1) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
      ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
            (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
          iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 /
        (1 - ‖iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2) =
        ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
          (boundaryDilationVal f σ - 1) - 1) ↔
      ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
              (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
            ((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2 /
          (1 - ‖((f z / z - deriv f 0) / z) /
              (1 - starRingEnd ℂ (deriv f 0) * (f z / z))‖ ^ 2) =
          (((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
            (boundaryDilationVal f σ - 1) - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
      ‖(starRingEnd ℂ σ * (nontangentialVal f σ * starRingEnd ℂ σ - deriv f 0)) /
            (1 - starRingEnd ℂ (deriv f 0) * nontangentialVal f σ * starRingEnd ℂ σ) -
          iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 /
        (1 - ‖iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))‖ ^ 2) =
        ((1 - ‖deriv f 0‖ ^ 2) / ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2) *
          (boundaryDilationVal f σ - 1) - 1) :=
  (three_point_julia_zero_eq_exists_iff hf hmaps hnotB hσ hβ hf0).trans
    (three_point_julia_zero_eq_forall_iff hf hmaps hnotB hσ hβ hf0).symm

end ThreePointJuliaZero

/-! ### Section 3: Order-`k` Origin-Vanishing Multipoint Julia Lemma (`\label{th:2.CPn}`) -/

section MultipointJuliaZero

private lemma iterHypDiffQuot_replicate_zero_boundary_data :
    ∀ k : ℕ, ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
      (∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) → (∀ j < k, iteratedDeriv j f 0 = 0) →
      ∀ {σ : ℂ}, σ ∈ sphere (0 : ℂ) 1 → boundaryDilation f σ < ⊤ →
        boundaryDilation (iterHypDiffQuot f (List.replicate k 0)) σ < ⊤ ∧
          nontangentialVal (iterHypDiffQuot f (List.replicate k 0)) σ =
            nontangentialVal f σ / σ ^ k ∧
          boundaryDilationVal (iterHypDiffQuot f (List.replicate k 0)) σ =
            boundaryDilationVal f σ - (k : ℝ)
  | 0, _, _, _, _, _, _, _, hβ => by simp [hβ]
  | m + 1, f, hf, hmaps, hnotB, hzero, σ, hσ, hβ => by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hmem := mem_ball_replicate (m := m) h0
    obtain ⟨hβₘ, hntₘ, hbdₘ⟩ := iterHypDiffQuot_replicate_zero_boundary_data m hf hmaps
      (fun d hd ↦ hnotB d (Nat.le_succ_of_le hd))
      (fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj)) hσ hβ
    have hgₘ_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
    have hgₘ_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)
    have hgₘ_notAut := not_isDiscAut_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
    have hgₘ_0 : iterHypDiffQuot f (List.replicate m 0) 0 = 0 := by
      rw [iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero m hf
        (fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj)) 0]; simp [hzero m (Nat.lt_succ_self m)]
    obtain ⟨hτₘ, hlimₘ, _⟩ := hasNontangentialLimit_nontangentialVal hgₘ_diff hgₘ_maps hσ hβₘ
    rw [List.replicate_succ, iterHypDiffQuot_cons]
    refine ⟨(forall_boundaryDilation_hypDiffQuot_lt_top_iff hgₘ_diff hgₘ_maps hgₘ_notAut hσ).mpr
      hβₘ 0 h0, ?_, ?_⟩
    · rw [← hypDiffQuotBoundary_def, hypDiffQuotBoundary_eq hσ h0 (hgₘ_maps h0) hτₘ hlimₘ, hgₘ_0]
      simp only [sub_zero, map_zero, zero_mul, div_one]; rw [hntₘ, div_div, pow_succ]
    · rw [boundaryDilationVal_hypDiffQuot_eq hgₘ_diff hgₘ_maps hgₘ_notAut hσ hβₘ h0,
        hypBoundaryDilationVal_def, hgₘ_0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        mem_sphere_zero_iff_norm.mp hτₘ, one_pow, div_one, mul_one,
        mem_sphere_zero_iff_norm.mp hσ]
      rw [hbdₘ]; push_cast; ring

section MPZeroShared
variable {k : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) (hzero : ∀ j < k, iteratedDeriv j f 0 = 0)
  {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
include hf hmaps hnotB hzero hσ hβ

/-- Finiteness of `boundaryDilation (iterHypDiffQuot f (List.replicate k 0)) σ` under order-`k`
vanishing at `0` and no Blaschke degree `≤ k`. -/
theorem boundaryDilation_iterHypDiffQuot_replicate_zero_lt_top :
    boundaryDilation (iterHypDiffQuot f (List.replicate k 0)) σ < ⊤ :=
  (iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero hσ hβ).1

/-- Nontangential boundary value `nontangentialVal (iterHypDiffQuot f (List.replicate k 0)) σ =`
`nontangentialVal f σ / σ ^ k` under order-`k` vanishing at `0`. -/
theorem nontangentialVal_iterHypDiffQuot_replicate_zero :
    nontangentialVal (iterHypDiffQuot f (List.replicate k 0)) σ =
      nontangentialVal f σ / σ ^ k :=
  (iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero hσ hβ).2.1

/-- Boundary dilation `boundaryDilationVal (iterHypDiffQuot f (List.replicate k 0)) σ =`
`boundaryDilationVal f σ - k` under order-`k` vanishing at `0`. -/
theorem boundaryDilationVal_iterHypDiffQuot_replicate_zero :
    boundaryDilationVal (iterHypDiffQuot f (List.replicate k 0)) σ =
      boundaryDilationVal f σ - (k : ℝ) :=
  (iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero hσ hβ).2.2

/-- **Order-`k` origin-vanishing multipoint Julia inequality off `0` (`\label{th:2.CPn}`,
`\label{eq:2.Jzk}`)**: for `k : ℕ` and `z ∈ Metric.ball (0 : ℂ) 1 \ {0}`,
`‖f(σ) / σ^k - f(z) / z^k‖^2 / (1 - ‖f(z) / z^k‖^2) ≤ (β_f(σ) - k) * (‖σ - z‖^2 / (1 - ‖z‖^2))`.
-/
theorem multipoint_julia_zero_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖nontangentialVal f σ / σ ^ k - f z / z ^ k‖ ^ 2 / (1 - ‖f z / z ^ k‖ ^ 2) ≤
      (boundaryDilationVal f σ - (k : ℝ)) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hmem := mem_ball_replicate (m := k) (mem_ball_self one_pos)
  obtain ⟨hβk, hntk, hbdk⟩ := iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero
    hσ hβ
  have hj := julia_ineq_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)) hσ hβk z hz
  rwa [hntk, hbdk, iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero z,
    ite_eq_right_iff.mpr fun h ↦ absurd h hz0] at hj

/-- **Order-`k` origin-vanishing multipoint Julia inequality at `0` (`\label{th:2.CPn}`,
`\label{eq:2.Jzzk}`)**: `k`-th derivative specialization of `multipoint_julia_zero_ne` at `z = 0`.
-/
theorem multipoint_julia_zero_deriv :
    ‖nontangentialVal f σ / σ ^ k - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 /
        (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) ≤
      boundaryDilationVal f σ - (k : ℝ) := by
  have hmem := mem_ball_replicate (m := k) (mem_ball_self one_pos)
  obtain ⟨hβk, hntk, hbdk⟩ := iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero
    hσ hβ
  have hj := julia_ineq_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)) hσ hβk 0 (mem_ball_self one_pos)
  rw [hntk, hbdk, iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero 0] at hj
  simpa [mem_sphere_zero_iff_norm.mp hσ] using hj

/-- **Existential equality rigidity for Proposition 4.11 (`\label{th:2.CPn}`)**: equality holds
in `\label{eq:2.Jzk}` at some `z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0}` or in `\label{eq:2.Jzzk}` iff
`IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_julia_zero_eq_exists_iff :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
        ‖nontangentialVal f σ / σ ^ k - f z₀ / z₀ ^ k‖ ^ 2 / (1 - ‖f z₀ / z₀ ^ k‖ ^ 2) =
          (boundaryDilationVal f σ - (k : ℝ)) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
      ‖nontangentialVal f σ / σ ^ k - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 /
          (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) =
        boundaryDilationVal f σ - (k : ℝ)) ↔
      IsBlaschkeOfDegree f (k + 1) := by
  have hmem := mem_ball_replicate (m := k) (mem_ball_self one_pos)
  obtain ⟨hβk, hntk, hbdk⟩ := iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero
    hσ hβ
  have hg_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
  have hg_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)
  have hBk : (∃ z₀ ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal (iterHypDiffQuot f (List.replicate k 0)) σ -
          iterHypDiffQuot f (List.replicate k 0) z₀‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate k 0) z₀‖ ^ 2) =
        boundaryDilationVal (iterHypDiffQuot f (List.replicate k 0)) σ *
          (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔ IsBlaschkeOfDegree f (k + 1) := by
    rw [julia_eq_at_one_iff_forall hg_diff hg_maps hσ hβk,
      julia_eq_iff_bijOn hg_diff hg_maps hσ hβk,
      show k + 1 = 1 + (List.replicate k (0 : ℂ)).length by simp [add_comm],
      ← isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB hmem (by simp) 1,
      isBlaschkeOfDegree_one_iff_isDiscAut, isDiscAut_iff]
    exact ⟨fun hbij ↦ ⟨hg_diff, hbij⟩, fun h ↦ h.2⟩
  rw [← hBk, hntk, hbdk]
  constructor
  · rintro (⟨z₀, ⟨hz₀, hz₀_ne⟩, heq⟩ | heq)
    · have hne : z₀ ≠ 0 := hz₀_ne
      refine ⟨z₀, hz₀, ?_⟩
      rwa [iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero z₀,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · refine ⟨0, mem_ball_self one_pos, ?_⟩
      rw [iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero 0]
      simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
  · rintro ⟨z₀, hz₀, heq⟩
    rw [iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero z₀] at heq
    by_cases hz₀_ne : z₀ = 0
    · subst hz₀_ne; right; simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
    · left; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz₀_ne] at heq; exact ⟨z₀, ⟨hz₀, hz₀_ne⟩, heq⟩

/-- **Universal equality rigidity for Proposition 4.11 (`\label{th:2.CPn}`)**: equality holds
for all `z ∈ Metric.ball (0 : ℂ) 1 \ {0}` in `\label{eq:2.Jzk}` and in `\label{eq:2.Jzzk}` iff
`IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_julia_zero_eq_forall_iff :
    ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ‖nontangentialVal f σ / σ ^ k - f z / z ^ k‖ ^ 2 / (1 - ‖f z / z ^ k‖ ^ 2) =
          (boundaryDilationVal f σ - (k : ℝ)) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
      ‖nontangentialVal f σ / σ ^ k - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 /
          (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) =
        boundaryDilationVal f σ - (k : ℝ)) ↔
      IsBlaschkeOfDegree f (k + 1) := by
  have hmem := mem_ball_replicate (m := k) (mem_ball_self one_pos)
  obtain ⟨hβk, hntk, hbdk⟩ := iterHypDiffQuot_replicate_zero_boundary_data k hf hmaps hnotB hzero
    hσ hβ
  have hg_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
  have hg_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)
  refine ⟨fun ⟨_, h0⟩ ↦ (multipoint_julia_zero_eq_exists_iff hf hmaps hnotB hzero hσ hβ).mp
    (Or.inr h0), fun hfB ↦ ?_⟩
  have hB1 := (isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB hmem (by simp) 1).mpr
    (by simpa [add_comm] using hfB)
  have hall := (julia_eq_iff_bijOn hg_diff hg_maps hσ hβk).mpr
    (isDiscAut_iff.mp (isBlaschkeOfDegree_one_iff_isDiscAut.mp hB1)).2
  refine ⟨fun z ⟨hz, hz_ne⟩ ↦ ?_, ?_⟩
  · have hne : z ≠ 0 := hz_ne; have h := hall z hz
    rwa [hntk, hbdk, iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero z,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne] at h
  · have h := hall 0 (mem_ball_self one_pos)
    rw [hntk, hbdk, iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero 0] at h
    simpa [mem_sphere_zero_iff_norm.mp hσ] using h

/-- **Pointwise vs. universal equality equivalence for Proposition 4.11 (`\label{th:2.CPn}`)**:
equality occurs at one point (or in `\label{eq:2.Jzzk}`) iff it occurs everywhere. -/
theorem multipoint_julia_zero_eq_at_one_iff_forall :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
        ‖nontangentialVal f σ / σ ^ k - f z₀ / z₀ ^ k‖ ^ 2 / (1 - ‖f z₀ / z₀ ^ k‖ ^ 2) =
          (boundaryDilationVal f σ - (k : ℝ)) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
      ‖nontangentialVal f σ / σ ^ k - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 /
          (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) =
        boundaryDilationVal f σ - (k : ℝ)) ↔
      ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ‖nontangentialVal f σ / σ ^ k - f z / z ^ k‖ ^ 2 / (1 - ‖f z / z ^ k‖ ^ 2) =
          (boundaryDilationVal f σ - (k : ℝ)) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
      ‖nontangentialVal f σ / σ ^ k - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 /
          (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) =
        boundaryDilationVal f σ - (k : ℝ)) :=
  (multipoint_julia_zero_eq_exists_iff hf hmaps hnotB hzero hσ hβ).trans
    (multipoint_julia_zero_eq_forall_iff hf hmaps hnotB hzero hσ hβ).symm

end MPZeroShared
end MultipointJuliaZero

/-! ### Section 4: General Multiplicity-`k` Cowen–Pommerenke Theorem (`\label{th:2.CPgenz}`) -/

section CowenPommerenkeMultipoint

section FixedPtBoundaryHelpers
variable {k h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h ≤ k) {f : ℂ → ℂ}
  (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
  {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix₀ : f z₀ = z₀)
  (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0)
  {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
include hh₁ hh₂ hf hmaps hnotB hz₀ hfix₀ hzero hσ hβ

private lemma iterHypDiffQuot_replicate_fixedPt_boundary_data :
    boundaryDilation (iterHypDiffQuot f (List.replicate h z₀)) σ < ⊤ ∧
      boundaryDilationVal (iterHypDiffQuot f (List.replicate h z₀)) σ =
        ((1 - ‖z₀‖ ^ 2) / ‖σ - z₀‖ ^ 2) *
          ((1 + 2 * (((nontangentialVal f σ - σ) * starRingEnd ℂ z₀) /
            ((‖nontangentialVal f σ - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
              boundaryDilationVal f σ - (h : ℝ)) ∧
      nontangentialVal (iterHypDiffQuot f (List.replicate h z₀)) σ =
        starRingEnd ℂ (nontangentialVal f σ) * σ ^ h *
          ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h *
          ((nontangentialVal f σ - z₀) /
            (starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ z₀)) := by
  induction h, hh₁ using Nat.le_induction with
  | base =>
    have hnotAut : ¬ IsDiscAut f := by
      rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 hh₂
    obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
    rw [List.replicate_one, iterHypDiffQuot_singleton]
    refine ⟨(forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ z₀ hz₀,
      ?_, ?_⟩
    · rw [boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hz₀,
        hypBoundaryDilationVal_def, hfix₀, ← norm_sub_sq_div_norm_sub_sq_of_sphere hσ hτ hz₀]
      have hσz := (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball hσ hz₀)) 2).ne'
      push_cast; rw [mul_sub, mul_one, ← mul_assoc, div_mul_div_cancel₀ hσz]; ring
    · rw [← hypDiffQuotBoundary_def, hypDiffQuotBoundary_eq_conj hσ hz₀ (hmaps hz₀) hτ hlim,
        hfix₀]; simp only [pow_one]; ring
  | succ m hm ih =>
    obtain ⟨hβₘ, hbdₘ, hntₘ⟩ := ih (Nat.le_of_succ_le hh₂)
    have hmem := mem_ball_replicate (m := m) hz₀
    have hgₘ_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp; omega)
    have hgₘ_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp; omega)
    have hgₘ_notAut := not_isDiscAut_iterHypDiffQuot hf hmaps hnotB hmem (by simp; omega)
    have hgₘ_z₀ : iterHypDiffQuot f (List.replicate m z₀) z₀ = 0 :=
      iterHypDiffQuot_replicate_apply_self_eq_zero hm (by omega : m < k) hf hmaps hz₀ hfix₀ hzero
    obtain ⟨hτₘ, hlimₘ, _⟩ := hasNontangentialLimit_nontangentialVal hgₘ_diff hgₘ_maps hσ hβₘ
    rw [List.replicate_succ, iterHypDiffQuot_cons]
    refine ⟨(forall_boundaryDilation_hypDiffQuot_lt_top_iff hgₘ_diff hgₘ_maps hgₘ_notAut hσ).mpr
      hβₘ z₀ hz₀, ?_, ?_⟩
    · rw [boundaryDilationVal_hypDiffQuot_eq hgₘ_diff hgₘ_maps hgₘ_notAut hσ hβₘ hz₀,
        hypBoundaryDilationVal_def, hgₘ_z₀]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        mem_sphere_zero_iff_norm.mp hτₘ, one_pow, div_one, mul_one]
      rw [hbdₘ]; push_cast; ring
    · rw [← hypDiffQuotBoundary_def, hypDiffQuotBoundary_eq hσ hz₀ (hgₘ_maps hz₀) hτₘ hlimₘ,
        hgₘ_z₀]
      simp only [sub_zero, map_zero, zero_mul, div_one]
      have hfac : 1 - starRingEnd ℂ z₀ * σ = σ * (starRingEnd ℂ σ - starRingEnd ℂ z₀) := by
        linear_combination -(sphere_mul_conj hσ)
      rw [hntₘ, div_div_eq_mul_div, hfac, pow_succ, pow_succ]; ring

/-- Finiteness of `boundaryDilation (iterHypDiffQuot f (List.replicate h z₀)) σ` (`1 ≤ h ≤ k`)
at a multiplicity-`k` interior fixed point `z₀`. -/
theorem boundaryDilation_iterHypDiffQuot_replicate_fixedPt_lt_top :
    boundaryDilation (iterHypDiffQuot f (List.replicate h z₀)) σ < ⊤ :=
  (iterHypDiffQuot_replicate_fixedPt_boundary_data hh₁ hh₂ hf hmaps hnotB hz₀ hfix₀ hzero
    hσ hβ).1

/-- Boundary dilation formula `\label{eq:2.CPzdue}` for `iterHypDiffQuot f (List.replicate h z₀)`
(`1 ≤ h ≤ k`) at a multiplicity-`k` interior fixed point `z₀`. -/
theorem boundaryDilationVal_iterHypDiffQuot_replicate_fixedPt :
    boundaryDilationVal (iterHypDiffQuot f (List.replicate h z₀)) σ =
      ((1 - ‖z₀‖ ^ 2) / ‖σ - z₀‖ ^ 2) *
        ((1 + 2 * (((nontangentialVal f σ - σ) * starRingEnd ℂ z₀) /
          ((‖nontangentialVal f σ - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
            boundaryDilationVal f σ - (h : ℝ)) :=
  (iterHypDiffQuot_replicate_fixedPt_boundary_data hh₁ hh₂ hf hmaps hnotB hz₀ hfix₀ hzero
    hσ hβ).2.1

/-- Boundary value formula `\label{eq:2.Dhs}` for `iterHypDiffQuot f (List.replicate h z₀)`
(`1 ≤ h ≤ k`) at a multiplicity-`k` interior fixed point `z₀`. -/
theorem nontangentialVal_iterHypDiffQuot_replicate_fixedPt :
    nontangentialVal (iterHypDiffQuot f (List.replicate h z₀)) σ =
      starRingEnd ℂ (nontangentialVal f σ) * σ ^ h *
        ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h *
        ((nontangentialVal f σ - z₀) /
          (starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ z₀)) :=
  (iterHypDiffQuot_replicate_fixedPt_boundary_data hh₁ hh₂ hf hmaps hnotB hz₀ hfix₀ hzero
    hσ hβ).2.2

/-- Equivalence between `nontangentialVal (iterHypDiffQuot f (List.replicate h z₀)) σ = 1` and
the boundary condition `\label{eq:2.Dksigma}` at a multiplicity-`k` interior fixed point `z₀`. -/
theorem nontangentialVal_iterHypDiffQuot_replicate_fixedPt_eq_one_iff :
    nontangentialVal (iterHypDiffQuot f (List.replicate h z₀)) σ = 1 ↔
      nontangentialVal f σ =
        (((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ h + z₀) /
          (1 + starRingEnd ℂ z₀ * ((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ h) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  rw [nontangentialVal_iterHypDiffQuot_replicate_fixedPt hh₁ hh₂ hf hmaps hnotB hz₀ hfix₀ hzero
    hσ hβ]
  set τ := nontangentialVal f σ; set u : ℂ := ((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ h
  have h1τ := one_sub_conj_mul_sphere_ne_zero hτ hz₀
  have hτ_conj_ne : starRingEnd ℂ τ - starRingEnd ℂ z₀ ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).mpr (sub_ne_zero_of_sphere_ball hτ hz₀)
  have hu_norm : ‖u‖ = 1 := by
    have hbf : ‖(σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)‖ = 1 := by
      simpa [Complex.blaschkeFactor_def] using
        Complex.norm_blaschkeFactor_eq_one (mem_ball_zero_iff.mp hz₀) hσ
    dsimp only [u]; rw [norm_pow, hbf, one_pow]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  have hneg := one_sub_conj_mul_sphere_ne_zero
    (mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hu_norm])) hz₀
  have h1u : 1 + starRingEnd ℂ z₀ * u ≠ 0 := by simpa [mul_neg, sub_neg_eq_add] using hneg
  have hpow_fac : σ ^ h * ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h = u⁻¹ := by
    have h1 : σ * (starRingEnd ℂ σ - starRingEnd ℂ z₀) = 1 - starRingEnd ℂ z₀ * σ := by
      linear_combination sphere_mul_conj hσ
    rw [← mul_pow, ← mul_div_assoc, h1]; dsimp only [u]; rw [← inv_pow, inv_div]
  have hτ_fac : starRingEnd ℂ τ * ((τ - z₀) / (starRingEnd ℂ τ - starRingEnd ℂ z₀)) =
      (τ - z₀) / (1 - starRingEnd ℂ z₀ * τ) := by
    have h1 : τ * (starRingEnd ℂ τ - starRingEnd ℂ z₀) = 1 - starRingEnd ℂ z₀ * τ := by
      linear_combination sphere_mul_conj hτ
    have hτ_mul := sphere_mul_conj hτ
    rw [← h1]; field_simp [hτ_conj_ne, sphere_ne_zero hτ]; linear_combination (τ - z₀) * hτ_mul
  have hlhs : starRingEnd ℂ τ * σ ^ h * ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h *
      ((τ - z₀) / (starRingEnd ℂ τ - starRingEnd ℂ z₀)) =
      ((τ - z₀) / (1 - starRingEnd ℂ z₀ * τ)) / u := by
    calc starRingEnd ℂ τ * σ ^ h * ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h *
            ((τ - z₀) / (starRingEnd ℂ τ - starRingEnd ℂ z₀))
        = (starRingEnd ℂ τ * ((τ - z₀) / (starRingEnd ℂ τ - starRingEnd ℂ z₀))) *
            (σ ^ h * ((starRingEnd ℂ σ - starRingEnd ℂ z₀) / (σ - z₀)) ^ h) := by ring
      _ = ((τ - z₀) / (1 - starRingEnd ℂ z₀ * τ)) / u := by rw [hτ_fac, hpow_fac, ← div_eq_mul_inv]
  rw [hlhs, div_eq_one_iff_eq hu_ne, div_eq_iff h1τ, eq_div_iff h1u]
  constructor <;> intro heq <;> linear_combination heq

end FixedPtBoundaryHelpers

section FixedPtKHelpers
variable {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
  {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix₀ : f z₀ = z₀)
  (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0)
  {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
include hk hf hmaps hnotB hz₀ hfix₀ hzero hσ hβ

/-- Strict positivity of the bracketed denominator in Theorem 4.12 (`\label{eq:2.CPzz}`). -/
theorem cowen_pommerenke_multipoint_denom_pos :
    0 < (1 + 2 * (((nontangentialVal f σ - σ) * starRingEnd ℂ z₀) /
        ((‖nontangentialVal f σ - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
      boundaryDilationVal f σ - (k : ℝ) := by
  have hmem := mem_ball_replicate (m := k) hz₀
  obtain ⟨hβk, hbd, _⟩ := iterHypDiffQuot_replicate_fixedPt_boundary_data hk le_rfl hf hmaps hnotB
    hz₀ hfix₀ hzero hσ hβ
  have hpos := boundaryDilationVal_pos
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)) hσ hβk
  rw [hbd] at hpos
  exact (mul_pos_iff_of_pos_left (div_pos
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball hσ hz₀)) 2))).mp hpos

private lemma multipoint_fixedPt_g_boundary_one
    (hbdy : nontangentialVal f σ =
      (((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ k + z₀) /
        (1 + starRingEnd ℂ z₀ * ((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ k)) :
    boundaryDilation (iterHypDiffQuot f (List.replicate k z₀)) σ < ⊤ ∧
      Complex.HasNontangentialLimit (iterHypDiffQuot f (List.replicate k z₀)) σ 1 ∧
      (boundaryDilationVal (iterHypDiffQuot f (List.replicate k z₀)) σ)⁻¹ =
        (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2)) *
          ((1 + 2 * (((nontangentialVal f σ - σ) * starRingEnd ℂ z₀) /
            ((‖nontangentialVal f σ - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
              boundaryDilationVal f σ - (k : ℝ))⁻¹ := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hβk := boundaryDilation_iterHypDiffQuot_replicate_fixedPt_lt_top hk le_rfl hf hmaps hnotB
    hz₀ hfix₀ hzero hσ hβ
  have hnt1 := (nontangentialVal_iterHypDiffQuot_replicate_fixedPt_eq_one_iff hk le_rfl hf hmaps
    hnotB hz₀ hfix₀ hzero hσ hβ).mpr hbdy
  obtain ⟨_, hlim, _⟩ := hasNontangentialLimit_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)) hσ hβk
  rw [hnt1] at hlim
  exact ⟨hβk, hlim, by
    rw [boundaryDilationVal_iterHypDiffQuot_replicate_fixedPt hk le_rfl hf hmaps hnotB hz₀ hfix₀
      hzero hσ hβ, mul_inv, inv_div]⟩

private lemma multipoint_fixedPt_term_cancel :
    (boundaryDilationVal (iterHypDiffQuot f (List.replicate k z₀)) σ)⁻¹ *
        ((1 - ‖z₀‖ ^ 2) / ‖σ - z₀‖ ^ 2) =
      ((1 + 2 * (((nontangentialVal f σ - σ) * starRingEnd ℂ z₀) /
        ((‖nontangentialVal f σ - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
          boundaryDilationVal f σ - (k : ℝ))⁻¹ := by
  have hbd := boundaryDilationVal_iterHypDiffQuot_replicate_fixedPt hk le_rfl hf hmaps hnotB
    hz₀ hfix₀ hzero hσ hβ
  have hfac := div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball hσ hz₀)) 2)
  rw [hbd, mul_inv, mul_comm ((1 - ‖z₀‖ ^ 2) / ‖σ - z₀‖ ^ 2)⁻¹, mul_assoc,
    inv_mul_cancel₀ hfac.ne', mul_one]

end FixedPtKHelpers

section CPMultipointMain
variable {k n : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
  {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix₀ : f z₀ = z₀)
  (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0)
  {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
  (hβ : ∀ j, boundaryDilation f (σ j) < ⊤)
  (hbdy : ∀ j, nontangentialVal f (σ j) =
    (((σ j - z₀) / (1 - starRingEnd ℂ z₀ * σ j)) ^ k + z₀) /
      (1 + starRingEnd ℂ z₀ * ((σ j - z₀) / (1 - starRingEnd ℂ z₀ * σ j)) ^ k))
include hk hf hmaps hnotB hz₀ hfix₀ hzero hσ_inj hσ_mem hβ hbdy

/-- **Multipoint Cowen–Pommerenke interior inequality (`\label{eq:2.CPzqua}`)**: real-part
Herglotz–Cayley inequality for `iterHypDiffQuot f (List.replicate k z₀)` at every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem cowen_pommerenke_multipoint_re {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin n, (‖σ j - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2)) *
        ((1 + 2 * (((nontangentialVal f (σ j) - σ j) * starRingEnd ℂ z₀) /
          ((‖nontangentialVal f (σ j) - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
            boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ * ((σ j + z) / (σ j - z)).re ≤
      ((1 + iterHypDiffQuot f (List.replicate k z₀) z) /
        (1 - iterHypDiffQuot f (List.replicate k z₀) z)).re := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hd := fun j ↦ multipoint_fixedPt_g_boundary_one hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j) (hbdy j)
  have h := re_cayley_ge_sum_of_boundary_one
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp))
    hσ_inj hσ_mem (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1) z hz
  simpa only [fun j ↦ (hd j).2.2] using h

/-- **Pointwise equality rigidity for `cowen_pommerenke_multipoint_re` (`\label{eq:2.CPzqua}`)**:
equality holds at some `z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + k)`. -/
theorem cowen_pommerenke_multipoint_re_eq_exists_iff :
    (∃ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (‖σ j - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2)) *
          ((1 + 2 * (((nontangentialVal f (σ j) - σ j) * starRingEnd ℂ z₀) /
            ((‖nontangentialVal f (σ j) - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
              boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ * ((σ j + z) / (σ j - z)).re) =
        ((1 + iterHypDiffQuot f (List.replicate k z₀) z) /
          (1 - iterHypDiffQuot f (List.replicate k z₀) z)).re) ↔
      IsBlaschkeOfDegree f (n + k) := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hd := fun j ↦ multipoint_fixedPt_g_boundary_one hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j) (hbdy j)
  have hdeg : IsBlaschkeOfDegree (iterHypDiffQuot f (List.replicate k z₀)) n ↔
      IsBlaschkeOfDegree f (n + k) := by
    simpa using isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB hmem (by simp) n
  rw [← hdeg, ← re_cayley_eq_exists_iff_isBlaschkeOfDegree
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp))
    hσ_inj hσ_mem (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1)]
  simp only [fun j ↦ (hd j).2.2]

/-- **Global equality rigidity for `cowen_pommerenke_multipoint_re` (`\label{eq:2.CPzqua}`)**:
equality holds for all `z ∈ Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (n + k)`. -/
theorem cowen_pommerenke_multipoint_re_eq_forall_iff :
    (∀ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (‖σ j - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2)) *
          ((1 + 2 * (((nontangentialVal f (σ j) - σ j) * starRingEnd ℂ z₀) /
            ((‖nontangentialVal f (σ j) - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
              boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ * ((σ j + z) / (σ j - z)).re) =
        ((1 + iterHypDiffQuot f (List.replicate k z₀) z) /
          (1 - iterHypDiffQuot f (List.replicate k z₀) z)).re) ↔
      IsBlaschkeOfDegree f (n + k) := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hd := fun j ↦ multipoint_fixedPt_g_boundary_one hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j) (hbdy j)
  have hdeg : IsBlaschkeOfDegree (iterHypDiffQuot f (List.replicate k z₀)) n ↔
      IsBlaschkeOfDegree f (n + k) := by
    simpa using isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB hmem (by simp) n
  rw [← hdeg, ← re_cayley_eq_forall_iff_isBlaschkeOfDegree
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp))
    hσ_inj hσ_mem (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1)]
  simp only [fun j ↦ (hd j).2.2]

/-- **Multipoint Cowen–Pommerenke inequality (`\label{th:2.CPgenz}`, `\label{eq:2.CPzz}`,
`\label{th:0.CPgenz}`)**: for `k ≥ 1`, a holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` not a
Blaschke product of degree `≤ k`, an interior fixed point `z₀ ∈ ball 0 1` of multiplicity at least
`k`, and `n` distinct boundary points `σ j` of finite boundary dilation satisfying
`\label{eq:2.Dksigma}`, the multipoint fixed-point bound holds at `z₀`. -/
theorem cowen_pommerenke_multipoint :
    ∑ j : Fin n,
        ((1 + 2 * (((nontangentialVal f (σ j) - σ j) * starRingEnd ℂ z₀) /
          ((‖nontangentialVal f (σ j) - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
            boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ ≤
      (1 - ‖(iteratedDeriv k f z₀ / (k.factorial : ℂ)) *
          (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ)‖ ^ 2) /
        ‖1 - (iteratedDeriv k f z₀ / (k.factorial : ℂ)) *
          (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ)‖ ^ 2 := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hd := fun j ↦ multipoint_fixedPt_g_boundary_one hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j) (hbdy j)
  have h := cayley_norm_ge_sum_of_boundary_one
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp))
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp))
    hσ_inj hσ_mem (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1) z₀ hz₀
  rw [iterHypDiffQuot_replicate_apply_self hk hf hmaps hz₀ hfix₀ hzero] at h
  simpa only [fun j ↦ multipoint_fixedPt_term_cancel hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j)] using h

/-- **Blaschke-degree rigidity for the multipoint Cowen–Pommerenke inequality
(`\label{th:2.CPgenz}`, `\label{th:0.CPgenz}`)**: equality holds in `cowen_pommerenke_multipoint`
iff `IsBlaschkeOfDegree f (n + k)`. -/
theorem cowen_pommerenke_multipoint_eq_iff :
    (∑ j : Fin n,
        ((1 + 2 * (((nontangentialVal f (σ j) - σ j) * starRingEnd ℂ z₀) /
          ((‖nontangentialVal f (σ j) - z₀‖ ^ 2 : ℝ) : ℂ)).re) *
            boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ =
      (1 - ‖(iteratedDeriv k f z₀ / (k.factorial : ℂ)) *
          (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ)‖ ^ 2) /
        ‖1 - (iteratedDeriv k f z₀ / (k.factorial : ℂ)) *
          (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ)‖ ^ 2) ↔
      IsBlaschkeOfDegree f (n + k) := by
  have hmem := mem_ball_replicate (m := k) hz₀
  have hd := fun j ↦ multipoint_fixedPt_g_boundary_one hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j) (hbdy j)
  have hg_diff := differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
  have hg_maps := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem (by simp)
  have ht := fun j ↦ multipoint_fixedPt_term_cancel hk hf hmaps hnotB hz₀ hfix₀ hzero
    (hσ_mem j) (hβ j)
  have hself := iterHypDiffQuot_replicate_apply_self hk hf hmaps hz₀ hfix₀ hzero
  have hdeg : IsBlaschkeOfDegree (iterHypDiffQuot f (List.replicate k z₀)) n ↔
      IsBlaschkeOfDegree f (n + k) := by
    simpa using isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB hmem (by simp) n
  exact ⟨fun heq ↦ hdeg.mp ((cayley_eq_exists_iff_isBlaschkeOfDegree hg_diff hg_maps hσ_inj hσ_mem
      (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1)).mp ⟨z₀, hz₀, by simpa only [ht, hself] using heq⟩),
    fun hfB ↦ by
      have heq := (cayley_eq_forall_iff_isBlaschkeOfDegree hg_diff hg_maps hσ_inj hσ_mem
        (fun j ↦ (hd j).1) (fun j ↦ (hd j).2.1)).mpr (hdeg.mpr hfB) z₀ hz₀
      simpa only [ht, hself] using heq⟩

end CPMultipointMain

/-- Verification that for `k = 1`, the boundary condition `\label{eq:2.Dksigma}` simplifies
identically to `σ` for every `σ ∈ Metric.sphere (0 : ℂ) 1` and `z₀ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem fixedPt_boundary_condition_one {σ z₀ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ 1 + z₀) /
        (1 + starRingEnd ℂ z₀ * ((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) ^ 1) = σ := by
  have h1σ := one_sub_conj_mul_sphere_ne_zero hσ hz₀
  have h1z : (1 : ℂ) - starRingEnd ℂ z₀ * z₀ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₀ hz₀
  have hnum : (σ - z₀) / (1 - starRingEnd ℂ z₀ * σ) + z₀ =
      σ * (1 - starRingEnd ℂ z₀ * z₀) / (1 - starRingEnd ℂ z₀ * σ) := by
    rw [div_add' _ _ _ h1σ]; congr 1; ring
  have hden : 1 + starRingEnd ℂ z₀ * ((σ - z₀) / (1 - starRingEnd ℂ z₀ * σ)) =
      (1 - starRingEnd ℂ z₀ * z₀) / (1 - starRingEnd ℂ z₀ * σ) := by
    rw [mul_div_assoc', add_div' _ _ _ h1σ]; congr 1; ring
  rw [pow_one, hnum, hden, div_div_div_cancel_right₀ h1σ, mul_div_cancel_right₀ σ h1z]

end CowenPommerenkeMultipoint

/-! ### Section 5: Origin Specialization (`\label{th:2.CPgen}`, `\label{th:0.CPgen}`) -/

section CowenPommerenkeMultipointZero
variable {k n : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
  (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) (hzero : ∀ j < k, iteratedDeriv j f 0 = 0)
  {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
  (hβ : ∀ j, boundaryDilation f (σ j) < ⊤) (hbdy : ∀ j, nontangentialVal f (σ j) = σ j ^ k)
include hk hf hmaps hnotB hzero hσ_inj hσ_mem hβ hbdy

/-- **Origin-vanishing multipoint Cowen–Pommerenke inequality (`\label{th:2.CPgen}`,
`\label{th:0.CPgen}`)**: specialization of `cowen_pommerenke_multipoint` at `z₀ = 0`. -/
theorem cowen_pommerenke_multipoint_zero :
    ∑ j : Fin n, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ ≤
      (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
        ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 := by
  have hf0 : f 0 = 0 := by simpa using hzero 0 (by omega)
  simpa using cowen_pommerenke_multipoint hk hf hmaps hnotB (mem_ball_self one_pos) hf0
    (fun j _ hj ↦ hzero j hj) hσ_inj hσ_mem hβ (fun j ↦ by simpa using hbdy j)

/-- **Blaschke-degree rigidity for Corollary 4.13 (`\label{th:2.CPgen}`, `\label{th:0.CPgen}`)**:
equality holds in `cowen_pommerenke_multipoint_zero` iff `IsBlaschkeOfDegree f (n + k)`. -/
theorem cowen_pommerenke_multipoint_zero_eq_iff :
    (∑ j : Fin n, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ =
        (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
          ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) ↔
      IsBlaschkeOfDegree f (n + k) := by
  have hf0 : f 0 = 0 := by simpa using hzero 0 (by omega)
  simpa using cowen_pommerenke_multipoint_eq_iff hk hf hmaps hnotB (mem_ball_self one_pos) hf0
    (fun j _ hj ↦ hzero j hj) hσ_inj hσ_mem hβ (fun j ↦ by simpa using hbdy j)

end CowenPommerenkeMultipointZero

/-! ### Section 6: Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma boundary_data_at_one_of_hasDerivAt {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf1 : f 1 = 1) (hd : HasDerivAt f (c : ℂ) 1) :
    boundaryDilation f 1 < ⊤ ∧ nontangentialVal f 1 = 1 ∧ boundaryDilationVal f 1 = c := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hdiv : Complex.HasNontangentialLimit (fun z ↦ (1 - f z) / (1 - z)) 1 (c : ℂ) := by
    rw [Complex.hasNontangentialLimit_iff]; intro M _
    have hne : ∀ z ∈ Complex.stolzRegion (1 : ℂ) M, z ≠ 1 := fun z hz heq ↦ by
      have h := mem_ball_zero_iff.mp (Complex.stolzRegion_subset_ball 1 M hz)
      rw [heq, norm_one] at h; exact lt_irrefl 1 h
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 hne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne := hne z hz
    rw [slope_def_field, hf1]; field_simp [sub_ne_zero.mpr hzne, sub_ne_zero.mpr hzne.symm]; ring
  obtain ⟨hpair_lt, hbd_eq, hL_eq, hlim, _⟩ :=
    julia_wolff_caratheodory_of_hasNontangentialLimit_div hf hmaps h1 h1 hdiv
  exact ⟨hbd_eq ▸ hpair_lt, nontangentialVal_eq_of_hasNontangentialLimit h1 hlim,
    Complex.ofReal_injective (by simpa using hL_eq.symm)⟩

private lemma iteratedDeriv_pow_at_zero (m j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ z ^ m) 0 = if j = m then (m.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_pow]; by_cases hjm : j = m
  · subst hjm; simp [Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [zero_pow (by omega : m - j ≠ 0), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

/-- **Intended-domain equality witness for `cowen_pommerenke_multipoint_zero`**: for every `k ≥ 1`,
`f z = z ^ (k + 1)` with `n = 1` and `σ 0 = 1` satisfies all hypotheses of Corollary 4.13 and
attains equality (`1 = 1`) with `IsBlaschkeOfDegree f (1 + k)`. -/
theorem nonvacuous_cowen_pommerenke_multipoint_equality {k : ℕ} (hk : 1 ≤ k) :
    let f : ℂ → ℂ := fun z ↦ z ^ (k + 1); let σ : Fin 1 → ℂ := fun _ ↦ 1
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) ∧ (∀ j < k, iteratedDeriv j f 0 = 0) ∧
      Function.Injective σ ∧ (∀ j, σ j ∈ sphere (0 : ℂ) 1) ∧
      (∀ j, boundaryDilation f (σ j) < ⊤) ∧ (∀ j, nontangentialVal f (σ j) = σ j ^ k) ∧
      IsBlaschkeOfDegree f (1 + k) ∧
      (∑ j : Fin 1, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ =
        (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
          ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z ^ (k + 1); let σ : Fin 1 → ℂ := fun _ ↦ 1
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by fun_prop
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    simp only [f, norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero k)
  have hfB : IsBlaschkeOfDegree f (1 + k) := by
    have hB := isBlaschkeOfDegree_blaschkeProduct (1 : Circle)
      (Complex.isUnitDiscBlaschkeZeros_replicate (1 + k) (by simp : ‖(0 : ℂ)‖ < 1))
    rw [Multiset.card_replicate] at hB
    exact hB.congr fun z _ ↦ by
      rw [Complex.blaschkeProduct_replicate, Complex.blaschkeFactor_zero, Circle.coe_one, one_mul,
        add_comm]
  have hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d := fun d hd hBd ↦ by
    have heq := hfB.eq_of_isBlaschkeOfDegree hBd; omega
  have hzero : ∀ j < k, iteratedDeriv j f 0 = 0 := fun j hj ↦ by
    dsimp only [f]; rw [iteratedDeriv_pow_at_zero, ite_eq_right_iff.mpr (by omega)]
  have hσ_inj : Function.Injective σ := fun i j _ ↦ Subsingleton.elim i j
  have hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1 := fun _ ↦ by simp [σ]
  have hd : HasDerivAt f (((k + 1 : ℝ) : ℂ)) 1 := by simpa [f] using hasDerivAt_pow (k + 1) (1 : ℂ)
  obtain ⟨hβ1, hnt1, _⟩ := boundary_data_at_one_of_hasDerivAt hf hmaps (by simp [f]) hd
  have hβ : ∀ j, boundaryDilation f (σ j) < ⊤ := fun _ ↦ hβ1
  have hbdy : ∀ j, nontangentialVal f (σ j) = σ j ^ k := fun _ ↦ by simpa [σ] using hnt1
  exact ⟨hf, hmaps, hnotB, hzero, hσ_inj, hσ_mem, hβ, hbdy, hfB,
    (cowen_pommerenke_multipoint_zero_eq_iff hk hf hmaps hnotB hzero hσ_inj hσ_mem hβ hbdy).mpr
      hfB⟩

/-- **Intended-domain strict-inequality witness for `cowen_pommerenke_multipoint_zero`**: for every
`k ≥ 1`, `f z = z ^ k * ((1 + z) / 2)` with `n = 1` and `σ 0 = 1` satisfies all hypotheses of
Corollary 4.13, is not a finite Blaschke product, and attains strict inequality (`2 < 3`). -/
theorem nonvacuous_cowen_pommerenke_multipoint_strict {k : ℕ} (hk : 1 ≤ k) :
    let f : ℂ → ℂ := fun z ↦ z ^ k * ((1 + z) / 2); let σ : Fin 1 → ℂ := fun _ ↦ 1
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ¬ IsFiniteBlaschke f ∧ (∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) ∧
      (∀ j < k, iteratedDeriv j f 0 = 0) ∧
      Function.Injective σ ∧ (∀ j, σ j ∈ sphere (0 : ℂ) 1) ∧
      (∀ j, boundaryDilation f (σ j) < ⊤) ∧ (∀ j, nontangentialVal f (σ j) = σ j ^ k) ∧
      (∑ j : Fin 1, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ = 2) ∧
      ((1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
          ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 = 3) ∧
      (∑ j : Fin 1, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ <
        (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
          ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z ^ k * ((1 + z) / 2); let σ : Fin 1 → ℂ := fun _ ↦ 1
  have hf_all : Differentiable ℂ f := by fun_prop
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf_all.differentiableOn
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 : ‖z ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
    have h2 : ‖(1 + z) / 2‖ < 1 := by
      have hle : ‖(1 : ℂ) + z‖ ≤ 1 + ‖z‖ := by simpa using norm_add_le (1 : ℂ) z
      rw [norm_div, Complex.norm_ofNat]; linarith
    dsimp only [f]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)).trans_lt (by simpa using h1)
  have hnotFB : ¬ IsFiniteBlaschke f := fun hB ↦ by
    obtain ⟨η, ⟨hη_lim, hη_sph⟩, _⟩ :=
      hB.existsUnique_hasNontangentialLimit (by simp : (-1 : ℂ) ∈ sphere 0 1)
    have hcont : Complex.HasNontangentialLimit f (-1) 0 := Complex.hasNontangentialLimit_iff.mpr
      fun M _ ↦ (by simp [f] : f (-1 : ℂ) = 0) ▸
        (hf_all.continuous.tendsto (-1 : ℂ)).mono_left nhdsWithin_le_nhds
    have h0_eq : (0 : ℂ) = η := hcont.unique (by simp) hη_lim
    rw [← h0_eq, mem_sphere_zero_iff_norm, norm_zero] at hη_sph; norm_num at hη_sph
  have hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d := fun d _ hBd ↦
    hnotFB (isFiniteBlaschke_iff.mpr ⟨d, hBd⟩)
  have hf_sum : f = fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ k + (1 / 2 : ℂ) * z ^ (k + 1) := by
    ext z; dsimp only [f]; rw [pow_succ]; ring
  have hiter : ∀ j : ℕ, iteratedDeriv j f 0 =
      (1 / 2 : ℂ) * (if j = k then (k.factorial : ℂ) else 0) +
        (1 / 2 : ℂ) * (if j = k + 1 then ((k + 1).factorial : ℂ) else 0) := fun j ↦ by
    rw [hf_sum, iteratedDeriv_fun_add (contDiffAt_const.mul (contDiffAt_id.pow k))
      (contDiffAt_const.mul (contDiffAt_id.pow (k + 1))),
      iteratedDeriv_const_mul _ (contDiffAt_id.pow k),
      iteratedDeriv_const_mul _ (contDiffAt_id.pow (k + 1)),
      iteratedDeriv_pow_at_zero, iteratedDeriv_pow_at_zero]
  have hzero : ∀ j < k, iteratedDeriv j f 0 = 0 := fun j hj ↦ by
    rw [hiter j, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  have hk_val : iteratedDeriv k f 0 / (k.factorial : ℂ) = 1 / 2 := by
    rw [hiter k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (by omega)]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]; ring
  have hd : HasDerivAt f (((k : ℝ) + 1 / 2 : ℝ) : ℂ) 1 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 + z) / 2) (1 / 2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_add 1).div_const 2
    convert (hasDerivAt_pow k (1 : ℂ)).mul h2 using 1; push_cast; ring
  obtain ⟨hβ1, hnt1, hbd1⟩ := boundary_data_at_one_of_hasDerivAt hf hmaps (by norm_num [f]) hd
  have hlhs : ∑ j : Fin 1, (boundaryDilationVal f (σ j) - (k : ℝ))⁻¹ = 2 := by
    simp only [Fin.sum_univ_one, σ, hbd1]; norm_num
  have hrhs : (1 - ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2) /
      ‖1 - iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 = 3 := by
    rw [hk_val, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  refine ⟨hf, hmaps, hnotFB, hnotB, hzero, fun i j _ ↦ Subsingleton.elim i j,
    fun _ ↦ by simp, fun _ ↦ hβ1, fun _ ↦ by simpa [σ] using hnt1, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2101_03559
