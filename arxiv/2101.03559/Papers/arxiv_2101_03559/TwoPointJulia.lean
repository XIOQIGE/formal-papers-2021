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

public import Papers.arxiv_2101_03559.ClassicalJulia
public import Papers.arxiv_2101_03559.HyperbolicQuotient

/-!
# Two-Point Julia Lemma, Boundary Limits, and Applications

Formalizes Section 3 (`\label{sec:2}`) of Marco Abate, *Multipoint Julia theorems*
(`arXiv:2101.03559`), under standard Lean axioms, leaving Proposition 3.11
(`\label{th:1.CPtrue}`) to `CowenPommerenke.lean`.

## Main declarations

* `hypDiffQuotBoundary`, `hasNontangentialLimit_hypDiffQuot`,
  `hypDiffQuotBoundary_eq`, `hypDiffQuotBoundary_eq_conj`,
  `hypDiffQuotBoundary_mem_sphere`,
  `norm_hypDiffQuotBoundary_eq_one`,
  `hasNontangentialLimit_hypDiffQuot_snd`,
  `hasNontangentialLimit_hypDiffQuotBoundary`.
* `hypBoundaryDilationVal`, `hypBoundaryDilation`,
  `lowerDilationLim_hypDiffQuot_eq`, `liminf_hypDiffQuot_eq`,
  `hypBoundaryDilationVal_eq_factored`,
  `boundaryDilation_hypDiffQuot_eq`,
  `boundaryDilationVal_hypDiffQuot_eq`,
  `boundaryDilation_hypDiffQuot_eq_hypBoundaryDilation`,
  `exists_boundaryDilation_hypDiffQuot_lt_top_iff`,
  `forall_boundaryDilation_hypDiffQuot_lt_top_iff`,
  `exists_lowerDilationLim_hypDiffQuot_lt_top_iff`,
  `forall_lowerDilationLim_hypDiffQuot_lt_top_iff`,
  `exists_hypBoundaryDilationVal_eq_zero_iff_isDiscAut`,
  `forall_hypBoundaryDilationVal_eq_zero_iff_isDiscAut`.
* `boundaryDilationVal_mul_ge_of_ne_zero`,
  `osserman_boundaryDilationVal_ge`, `two_point_julia`,
  `two_point_julia_eq_exists_iff`, `two_point_julia_eq_forall_iff`,
  `mercerCenter`, `mercerRadius`,
  `norm_sub_mercerCenter_le`, `norm_sub_mercerCenter_lt`,
  `mercer_printed_center_counterexample`, `two_point_jwc_quotient`,
  `two_point_jwc_deriv`, `two_point_julia_zero_ne`,
  `two_point_julia_zero_deriv`, `two_point_julia_zero_fixed`,
  `two_point_julia_zero_eq_exists_iff`,
  `two_point_julia_zero_eq_forall_iff`,
  `two_point_julia_zero_eq_at_one_iff_forall`.

## Source correspondence

Section 1 (`\label{th:0.main}`) and Section 3 (`\label{sec:2}`, lines 635–868) of
`arXiv:2101.03559`: `\label{th:1.f*bound}`–`\label{rem:1.f*sigma}` (Sec. 1);
`\label{th:1.beta}`–`\label{def:1.beta*}`, `\label{th:0.main}` (Sec. 2);
`\label{th:1.basso}`, `\label{eq:1.Oss}` (Sec. 3); `\label{th:1.2pJulia}` (Sec. 4);
`\label{rem:1.Mercer}` (Sec. 5); `\label{th:1.2pJWC}`, `\label{th:1.CP}` (Sec. 6).

## Formalization notes

* `\label{rem:1.Mercer}` (`arXiv:2101.03559`, lines 798–804): the printed center `c_w(z)`
  contains two spurious factors of `conj (f(σ))` (from `f(σ) = 1`), and strict `<` is claimed
  for all `f ∈ Hol(𝔻, 𝔻)` and `z ∈ 𝔻` (failing at `z = w` where `r_w(w) = 0`, and becoming `=`
  for degree-`1` or `2` Blaschke products). Omitting both spurious factors yields `mercerCenter`
  (`norm_sub_mercerCenter_le`, `norm_sub_mercerCenter_lt`); the printed center is refuted on
  `f(z) = -z ^ 3` at `σ = 1`, `w = 1 / 2`, `z = 49 / 100` (`mercer_printed_center_counterexample`).
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 1: Boundary Nontangential Limits of `hypDiffQuot` -/

section BoundaryLimit

private lemma sphere_mul_conj_self {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    u * starRingEnd ℂ u = 1 := by
  rw [mul_comm, Complex.conj_mul', mem_sphere_zero_iff_norm.mp hu]; norm_num

private lemma sphere_ne_zero {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)

private lemma sub_ne_zero_of_sphere_of_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : σ - z ≠ 0 := fun h ↦ by
  have h1 := mem_ball_zero_iff.mp hz; have h2 := mem_sphere_zero_iff_norm.mp hσ
  rw [sub_eq_zero.mp h] at h2; linarith

private lemma one_sub_conj_mul_sphere_ne_zero {u w : ℂ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ w * u ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_sphere_zero_iff_norm.mp hu).le (mem_ball_zero_iff.mp hw)

private lemma one_sub_sphere_conj_mul_ne_zero {u z : ℂ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ u * z ≠ 0 := fun h0 ↦
  one_sub_conj_mul_sphere_ne_zero hu hz (by
    have hc : starRingEnd ℂ (1 - starRingEnd ℂ u * z) = 1 - starRingEnd ℂ z * u := by
      simp [mul_comm]
    rw [← hc, h0, map_zero])

private lemma sphere_div_one_sub_conj_mul {u z : ℂ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hden : 1 - starRingEnd ℂ u * z ≠ 0) : (z - u) / (1 - starRingEnd ℂ u * z) = -u :=
  (div_eq_iff hden).mpr (by
    rw [neg_mul, mul_sub, mul_one, ← mul_assoc, sphere_mul_conj_self hu, one_mul]; ring)

private lemma norm_one_sub_conj_mul_sphere_eq {u w : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    ‖1 - starRingEnd ℂ w * u‖ = ‖u - w‖ := by
  have h1 : 1 - starRingEnd ℂ w * u = u * (starRingEnd ℂ u - starRingEnd ℂ w) := by
    linear_combination -(sphere_mul_conj_self hu)
  rw [h1, norm_mul, mem_sphere_zero_iff_norm.mp hu, one_mul, ← map_sub, Complex.norm_conj]

private lemma eventually_ne_of_stolzRegion {σ w : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (M : ℝ) : ∀ᶠ z in 𝓝[Complex.stolzRegion σ M] σ, z ≠ w :=
  nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds
    (sub_ne_zero.mp (sub_ne_zero_of_sphere_of_ball hσ hw)))

/-- Canonical nontangential boundary value `f^*(σ, w)` of `z ↦ hypDiffQuot f z w` at `σ`. -/
noncomputable def hypDiffQuotBoundary (f : ℂ → ℂ) (σ w : ℂ) : ℂ :=
  nontangentialVal (fun z ↦ hypDiffQuot f z w) σ

/-- Defining formula for `hypDiffQuotBoundary`. -/
theorem hypDiffQuotBoundary_def (f : ℂ → ℂ) (σ w : ℂ) :
    hypDiffQuotBoundary f σ w = nontangentialVal (fun z ↦ hypDiffQuot f z w) σ := by rfl

/-- `hypDiffQuotBoundary` depends only on `EqOn f g (ball 0 1)` when
`w ∈ ball 0 1`. -/
theorem hypDiffQuotBoundary_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    (σ : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hypDiffQuotBoundary f σ w = hypDiffQuotBoundary g σ w :=
  nontangentialVal_congr (fun _ hz ↦ hypDiffQuot_congr hfg hz hw) σ

/-- Nontangential limit of `z ↦ hypDiffQuot f z w` at `σ ∈ sphere 0 1`. -/
theorem hasNontangentialLimit_hypDiffQuot {f : ℂ → ℂ} {σ w τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hlim : Complex.HasNontangentialLimit f σ τ) :
    Complex.HasNontangentialLimit (fun z ↦ hypDiffQuot f z w) σ
      (((τ - f w) / (1 - starRingEnd ℂ (f w) * τ)) / ((σ - w) / (1 - starRingEnd ℂ w * σ))) := by
  rw [Complex.hasNontangentialLimit_iff] at hlim ⊢; intro M hM
  have hid := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[Complex.stolzRegion σ M] σ ≤ 𝓝 σ)
  have hnum := ((hlim M hM).sub (tendsto_const_nhds (x := f w))).div ((tendsto_const_nhds
    (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := starRingEnd ℂ (f w))).mul (hlim M hM)))
    (one_sub_conj_mul_sphere_ne_zero hτ hfw)
  have hden := (hid.sub (tendsto_const_nhds (x := w))).div ((tendsto_const_nhds
    (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := starRingEnd ℂ w)).mul hid))
    (one_sub_conj_mul_sphere_ne_zero hσ hw)
  refine (hnum.div hden (div_ne_zero (sub_ne_zero_of_sphere_of_ball hσ hw)
    (one_sub_conj_mul_sphere_ne_zero hσ hw))).congr' ?_
  filter_upwards [eventually_ne_of_stolzRegion hσ hw M] with z hzw
  exact (hypDiffQuot_of_ne f hzw).symm

/-- First algebraic formula for `hypDiffQuotBoundary f σ w`. -/
theorem hypDiffQuotBoundary_eq {f : ℂ → ℂ} {σ w τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hlim : Complex.HasNontangentialLimit f σ τ) :
    hypDiffQuotBoundary f σ w =
      ((τ - f w) / (1 - starRingEnd ℂ (f w) * τ)) / ((σ - w) / (1 - starRingEnd ℂ w * σ)) :=
  nontangentialVal_eq_of_hasNontangentialLimit hσ
    (hasNontangentialLimit_hypDiffQuot hσ hw hfw hτ hlim)

/-- Conjugate-quotient algebraic formula for `hypDiffQuotBoundary f σ w`. -/
theorem hypDiffQuotBoundary_eq_conj {f : ℂ → ℂ} {σ w τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hlim : Complex.HasNontangentialLimit f σ τ) :
    hypDiffQuotBoundary f σ w =
      starRingEnd ℂ τ * σ * ((τ - f w) / (starRingEnd ℂ τ - starRingEnd ℂ (f w))) *
        ((starRingEnd ℂ σ - starRingEnd ℂ w) / (σ - w)) := by
  rw [hypDiffQuotBoundary_eq hσ hw hfw hτ hlim,
    show 1 - starRingEnd ℂ (f w) * τ = τ * (starRingEnd ℂ τ - starRingEnd ℂ (f w)) by
      linear_combination -(sphere_mul_conj_self hτ),
    show 1 - starRingEnd ℂ w * σ = σ * (starRingEnd ℂ σ - starRingEnd ℂ w) by
      linear_combination -(sphere_mul_conj_self hσ)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [inv_eq_of_mul_eq_one_right (sphere_mul_conj_self hτ)]; ring

/-- `hypDiffQuotBoundary f σ w` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem hypDiffQuotBoundary_mem_sphere {f : ℂ → ℂ} {σ w τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hlim : Complex.HasNontangentialLimit f σ τ) :
    hypDiffQuotBoundary f σ w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, hypDiffQuotBoundary_eq_conj hσ hw hfw hτ hlim]
  have h1 : ‖(τ - f w) / (starRingEnd ℂ τ - starRingEnd ℂ (f w))‖ = 1 := by
    rw [norm_div, ← map_sub, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ hfw))]
  have h2 : ‖(starRingEnd ℂ σ - starRingEnd ℂ w) / (σ - w)‖ = 1 := by
    rw [norm_div, ← map_sub, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hw))]
  simp only [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hτ,
    mem_sphere_zero_iff_norm.mp hσ, h1, h2, mul_one]

/-- Unimodularity `‖hypDiffQuotBoundary f σ w‖ = 1`. -/
theorem norm_hypDiffQuotBoundary_eq_one {f : ℂ → ℂ} {σ w τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hlim : Complex.HasNontangentialLimit f σ τ) : ‖hypDiffQuotBoundary f σ w‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (hypDiffQuotBoundary_mem_sphere hσ hw hfw hτ hlim)

/-- Nontangential limit of `hypDiffQuot f z w` as `w → σ` for fixed `z ∈ ball 0 1`. -/
theorem hasNontangentialLimit_hypDiffQuot_snd {f : ℂ → ℂ} {z σ τ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hlim : Complex.HasNontangentialLimit f σ τ) :
    Complex.HasNontangentialLimit (fun w ↦ hypDiffQuot f z w) σ (τ * starRingEnd ℂ σ) := by
  rw [Complex.hasNontangentialLimit_iff] at hlim ⊢; intro M hM
  have hid := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[Complex.stolzRegion σ M] σ ≤ 𝓝 σ)
  have hnum_den := one_sub_sphere_conj_mul_ne_zero hτ (hmaps hz)
  have hden_den := one_sub_sphere_conj_mul_ne_zero hσ hz
  have hnum := ((tendsto_const_nhds (x := f z)).sub (hlim M hM)).div ((tendsto_const_nhds
    (x := (1 : ℂ))).sub (((Complex.continuous_conj.tendsto τ).comp (hlim M hM)).mul_const (f z)))
    hnum_den
  have hden := ((tendsto_const_nhds (x := z)).sub hid).div ((tendsto_const_nhds
    (x := (1 : ℂ))).sub (((Complex.continuous_conj.tendsto σ).comp hid).mul_const z)) hden_den
  have hval : ((f z - τ) / (1 - starRingEnd ℂ τ * f z)) /
      ((z - σ) / (1 - starRingEnd ℂ σ * z)) = τ * starRingEnd ℂ σ := by
    rw [sphere_div_one_sub_conj_mul hτ hnum_den, sphere_div_one_sub_conj_mul hσ hden_den,
      neg_div_neg_eq, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (sphere_mul_conj_self hσ)]
  refine (hval ▸ hnum.div hden (div_ne_zero (fun h ↦ sub_ne_zero_of_sphere_of_ball hσ hz
    (by linear_combination -h)) hden_den)).congr' ?_
  filter_upwards [eventually_ne_of_stolzRegion hσ hz M] with w hwz
  exact (hypDiffQuot_of_ne f hwz.symm).symm

/-- Nontangential limit of `w ↦ hypDiffQuotBoundary f σ w` as `w → σ`. -/
theorem hasNontangentialLimit_hypDiffQuotBoundary {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    Complex.HasNontangentialLimit (fun w ↦ hypDiffQuotBoundary f σ w) σ
      (nontangentialVal f σ * starRingEnd ℂ σ) := by
  obtain ⟨hτ, hlim, hpair_eq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have hjwc := julia_wolff_caratheodory_of_lt_top hf hmaps hσ hτ (hpair_eq ▸ hβ)
  have hβ_pos := boundaryDilationVal_pos hf hmaps hσ hβ
  set τ := nontangentialVal f σ; set c := τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ)
  have hc_conj : starRingEnd ℂ c = starRingEnd ℂ τ * σ * (boundaryDilationVal f σ : ℂ) := by
    simp [c, map_mul, Complex.conj_ofReal]
  have hc_ne : starRingEnd ℂ c ≠ 0 := hc_conj ▸ mul_ne_zero (mul_ne_zero
    ((map_ne_zero _).mpr (sphere_ne_zero hτ)) (sphere_ne_zero hσ))
    (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
  have hval : starRingEnd ℂ τ * σ * (c / starRingEnd ℂ c) = τ * starRingEnd ℂ σ := by
    rw [hc_conj]; simp only [c]; field_simp [Complex.ofReal_ne_zero.mpr hβ_pos.ne',
      (map_ne_zero _).mpr (sphere_ne_zero hτ), sphere_ne_zero hσ]
  rw [Complex.hasNontangentialLimit_iff]; intro M hM
  have hq : Tendsto (fun w ↦ (τ - f w) / (σ - w)) (𝓝[Complex.stolzRegion σ M] σ) (𝓝 c) :=
    Complex.hasNontangentialLimit_iff.mp hjwc.2.2.1 M hM
  have hqc : Tendsto (fun w ↦ (starRingEnd ℂ τ - starRingEnd ℂ (f w)) /
      (starRingEnd ℂ σ - starRingEnd ℂ w)) (𝓝[Complex.stolzRegion σ M] σ)
      (𝓝 (starRingEnd ℂ c)) :=
    ((Complex.continuous_conj.tendsto c).comp hq).congr fun w ↦ by simp [map_div₀, map_sub]
  refine (hval ▸ ((hq.div hqc hc_ne).const_mul (starRingEnd ℂ τ * σ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_ball := Complex.stolzRegion_subset_ball σ M hw
  rw [hypDiffQuotBoundary_eq_conj hσ hw_ball (hmaps hw_ball) hτ hlim]
  have h1 := sub_ne_zero_of_sphere_of_ball hσ hw_ball
  have h2 : starRingEnd ℂ τ - starRingEnd ℂ (f w) ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps hw_ball))
  have h3 : starRingEnd ℂ σ - starRingEnd ℂ w ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr h1
  dsimp only [Pi.div_apply]; field_simp [h1, h2, h3]

end BoundaryLimit

/-! ### Section 2: Boundary Dilation of `hypDiffQuot` -/

section HypBoundaryDilation

/-- Real value of the boundary dilation coefficient of `z ↦ hypDiffQuot f z w` at `σ`. -/
noncomputable def hypBoundaryDilationVal (f : ℂ → ℂ) (σ w : ℂ) : ℝ :=
  boundaryDilationVal f σ * ((1 - ‖f w‖ ^ 2) / ‖nontangentialVal f σ - f w‖ ^ 2) -
    (1 - ‖w‖ ^ 2) / ‖σ - w‖ ^ 2

/-- Defining formula for `hypBoundaryDilationVal`. -/
theorem hypBoundaryDilationVal_def (f : ℂ → ℂ) (σ w : ℂ) :
    hypBoundaryDilationVal f σ w =
      boundaryDilationVal f σ * ((1 - ‖f w‖ ^ 2) / ‖nontangentialVal f σ - f w‖ ^ 2) -
        (1 - ‖w‖ ^ 2) / ‖σ - w‖ ^ 2 := by rfl

/-- `hypBoundaryDilationVal` depends only on `EqOn f g (ball 0 1)` when
`w ∈ ball 0 1`. -/
theorem hypBoundaryDilationVal_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    (σ : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hypBoundaryDilationVal f σ w = hypBoundaryDilationVal g σ w := by
  rw [hypBoundaryDilationVal_def, hypBoundaryDilationVal_def,
    boundaryDilationVal_congr hfg σ, nontangentialVal_congr hfg σ, hfg hw]

/-- Extended-real boundary dilation coefficient of `z ↦ hypDiffQuot f z w` at `σ`. -/
noncomputable def hypBoundaryDilation (f : ℂ → ℂ) (σ w : ℂ) : EReal :=
  if boundaryDilation f σ = ⊤ then ⊤ else (hypBoundaryDilationVal f σ w : EReal)

/-- Defining formula for `hypBoundaryDilation`. -/
theorem hypBoundaryDilation_def (f : ℂ → ℂ) (σ w : ℂ) :
    hypBoundaryDilation f σ w =
      if boundaryDilation f σ = ⊤ then ⊤ else (hypBoundaryDilationVal f σ w : EReal) := by rfl

/-- `hypBoundaryDilation` depends only on `EqOn f g (ball 0 1)` when
`w ∈ ball 0 1`. -/
theorem hypBoundaryDilation_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    (σ : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hypBoundaryDilation f σ w = hypBoundaryDilation g σ w := by
  rw [hypBoundaryDilation_def, hypBoundaryDilation_def, boundaryDilation_congr hfg σ,
    hypBoundaryDilationVal_congr hfg σ hw]

section HypShared
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

/-- Factored form of `hypBoundaryDilationVal`. -/
theorem hypBoundaryDilationVal_eq_factored {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hypBoundaryDilationVal f σ w =
      ((1 - ‖f w‖ ^ 2) / ‖nontangentialVal f σ - f w‖ ^ 2) *
        (boundaryDilationVal f σ -
          (‖nontangentialVal f σ - f w‖ ^ 2 / (1 - ‖f w‖ ^ 2)) /
            (‖σ - w‖ ^ 2 / (1 - ‖w‖ ^ 2))) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have h1fw := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))).ne'
  have h1w := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne'
  have hτfw := norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps hw))
  have hσw := norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hw)
  rw [hypBoundaryDilationVal_def, div_eq_mul_inv (‖nontangentialVal f σ - f w‖ ^ 2 / _), inv_div]
  field_simp [h1fw, h1w, hτfw, hσw]

private lemma hypBoundaryDilationVal_eq_zero_iff_julia_eq {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hypBoundaryDilationVal f σ w = 0 ↔
      ‖nontangentialVal f σ - f w‖ ^ 2 / (1 - ‖f w‖ ^ 2) =
        boundaryDilationVal f σ * (‖σ - w‖ ^ 2 / (1 - ‖w‖ ^ 2)) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have h1fw := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))
  have h1w := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  have hτfw := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps hw))) 2
  have hσw := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hw)) 2
  rw [hypBoundaryDilationVal_eq_factored hf hmaps hσ hβ hw, mul_eq_zero,
    or_iff_right (div_pos h1fw hτfw).ne', sub_eq_zero, eq_comm, div_eq_iff (div_pos hσw h1w).ne']

private lemma tendsto_radial_hypDiffQuot_sq_dilation {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ (1 - ‖hypDiffQuot f ((r : ℂ) * σ) w‖ ^ 2) / (1 - r ^ 2)) (𝓝[<] 1)
      (𝓝 (hypBoundaryDilationVal f σ w)) := by
  obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ; have hw_lt := mem_ball_zero_iff.mp hw
  have hσ_rad : Tendsto (fun r : ℝ ↦ (r : ℂ) * σ) (𝓝[<] 1) (𝓝 σ) := by
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const σ
  have hden_f : Tendsto (fun r : ℝ ↦ ‖1 - starRingEnd ℂ (f w) * f ((r : ℂ) * σ)‖ ^ 2)
      (𝓝[<] 1) (𝓝 (‖nontangentialVal f σ - f w‖ ^ 2)) := by
    rw [← norm_one_sub_conj_mul_sphere_eq (w := f w) hτ]
    exact Tendsto.pow (Tendsto.norm ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := starRingEnd ℂ (f w))).mul (hlim.tendsto_radial hσ_norm)))) 2
  have hden_w : Tendsto (fun r : ℝ ↦ ‖1 - starRingEnd ℂ w * ((r : ℂ) * σ)‖ ^ 2)
      (𝓝[<] 1) (𝓝 (‖σ - w‖ ^ 2)) := by
    rw [← norm_one_sub_conj_mul_sphere_eq (w := w) hσ]
    exact Tendsto.pow (Tendsto.norm ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := starRingEnd ℂ w)).mul hσ_rad))) 2
  have hbf : Tendsto (fun r : ℝ ↦ ‖Complex.blaschkeFactor w ((r : ℂ) * σ)‖ ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have hlim_bf : Tendsto (fun r : ℝ ↦ Complex.blaschkeFactor w ((r : ℂ) * σ)) (𝓝[<] 1)
        (𝓝 (Complex.blaschkeFactor w σ)) := by
      simp only [Complex.blaschkeFactor_def]
      convert (hσ_rad.sub (tendsto_const_nhds (x := w))).div ((tendsto_const_nhds
        (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := starRingEnd ℂ w)).mul hσ_rad))
        (one_sub_conj_mul_sphere_ne_zero hσ hw) using 1
    simpa [Complex.norm_blaschkeFactor_eq_one hw_lt hσ] using Tendsto.pow (Tendsto.norm hlim_bf) 2
  have hA := ((tendsto_const_nhds (x := 1 - ‖f w‖ ^ 2)).div hden_f (pow_ne_zero 2
    (norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps hw))))).mul
    (tendsto_radial_sq_dilation_eq_boundaryDilationVal hf hmaps hσ hβ)
  have hB := (tendsto_const_nhds (x := 1 - ‖w‖ ^ 2)).div hden_w
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hw)))
  have hquot : Tendsto (fun r : ℝ ↦
      (((1 - ‖f w‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * f ((r : ℂ) * σ)‖ ^ 2) *
          ((1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2)) -
        (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * ((r : ℂ) * σ)‖ ^ 2) /
        ‖Complex.blaschkeFactor w ((r : ℂ) * σ)‖ ^ 2) (𝓝[<] 1)
      (𝓝 (hypBoundaryDilationVal f σ w)) := by
    rw [hypBoundaryDilationVal_def, mul_comm (boundaryDilationVal f σ)]
    convert (hA.sub hB).div hbf one_ne_zero using 1; simp
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show max 0 ‖w‖ < 1 from max_lt one_pos hw_lt)] with r hr
  have hr0 := (le_max_left 0 ‖w‖).trans hr.1.le
  have hrz : ‖(r : ℂ) * σ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hσ_norm, mul_one]
  have hne : (r : ℂ) * σ ≠ w := fun h ↦ by
    linarith [congrArg norm h, hrz, (le_max_right 0 ‖w‖).trans_lt hr.1]
  rw [one_sub_norm_hypDiffQuot_sq hmaps (by rw [mem_ball_zero_iff, hrz]; exact hr.2) hw hne, hrz]
  field_simp [(by nlinarith [hr0, hr.2] : 1 - r ^ 2 ≠ 0)]

/-- Boundary lower dilation limit of `z ↦ hypDiffQuot f z w` at `σ`, valid for all holomorphic
self-maps `f` of `Metric.ball (0 : ℂ) 1` when `boundaryDilation f σ < ⊤`. -/
theorem lowerDilationLim_hypDiffQuot_eq {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.lowerDilationLim (fun z ↦ hypDiffQuot f z w) σ =
      (hypBoundaryDilationVal f σ w : EReal) := by
  by_cases hAut : IsDiscAut f
  · have hnorm1 := (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut
    have hlow : Complex.lowerDilationLim (fun z ↦ hypDiffQuot f z w) σ = 0 := by
      rw [Complex.lowerDilationLim_def]
      have hnb : (𝓝[ball (0 : ℂ) 1] σ).NeBot :=
        (Complex.stolzRegion_nhdsWithin_neBot (mem_sphere_zero_iff_norm.mp hσ) one_lt_two).mono
          (nhdsWithin_mono σ (Complex.stolzRegion_subset_ball σ 2))
      have hev : (fun z ↦ (((1 - ‖hypDiffQuot f z w‖) / (1 - ‖z‖) : ℝ) : EReal)) =ᶠ[𝓝[ball 0 1]
          σ] fun _ ↦ (0 : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with z hz; simp [hnorm1 z hz w hw]
      rw [liminf_congr hev, liminf_const]
    have hj := julia_eq_forall_of_bijOn hf (isDiscAut_iff.mp hAut).2 hσ w hw
    rw [hlow, (hypBoundaryDilationVal_eq_zero_iff_julia_eq hf hmaps hσ hβ hw).mpr hj,
      EReal.coe_zero]
  · have hg_diff := differentiableOn_hypDiffQuot hf hmaps hw
    have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hAut hw
    rw [← boundaryDilation_eq_lowerDilationLim hg_diff hg_maps hσ]
    exact tendsto_nhds_unique (tendsto_radial_sq_dilation_eq_boundaryDilation hg_diff hg_maps hσ)
      ((continuous_coe_real_ereal.tendsto _).comp
        (tendsto_radial_hypDiffQuot_sq_dilation hf hmaps hσ hβ hw))

/-- Liminf characterization of `hypBoundaryDilationVal`. -/
theorem liminf_hypDiffQuot_eq {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    liminf (fun z ↦ (((1 - ‖hypDiffQuot f z w‖) / (1 - ‖z‖) : ℝ) : EReal))
        (𝓝[ball (0 : ℂ) 1] σ) = (hypBoundaryDilationVal f σ w : EReal) := by
  rw [← Complex.lowerDilationLim_def]; exact lowerDilationLim_hypDiffQuot_eq hf hmaps hσ hβ hw

/-- Boundary dilation of `hypDiffQuot f · w` at `σ` when `¬ IsDiscAut f` and
`boundaryDilation f σ < ⊤`. -/
theorem boundaryDilation_hypDiffQuot_eq (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    boundaryDilation (fun z ↦ hypDiffQuot f z w) σ = (hypBoundaryDilationVal f σ w : EReal) := by
  rw [boundaryDilation_eq_lowerDilationLim (differentiableOn_hypDiffQuot hf hmaps hw)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw) hσ]
  exact lowerDilationLim_hypDiffQuot_eq hf hmaps hσ hβ hw

/-- Real-valued boundary dilation of `hypDiffQuot f · w` at `σ` when `¬ IsDiscAut f` and
`boundaryDilation f σ < ⊤`. -/
theorem boundaryDilationVal_hypDiffQuot_eq (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    boundaryDilationVal (fun z ↦ hypDiffQuot f z w) σ = hypBoundaryDilationVal f σ w := by
  rw [boundaryDilationVal_def, boundaryDilation_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw,
    EReal.toReal_coe]

private lemma boundaryDilation_lt_top_of_hypDiffQuot (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1)
    (hfin : boundaryDilation (fun z ↦ hypDiffQuot f z w₀) σ < ⊤) :
    boundaryDilation f σ < ⊤ := by
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hw₀_lt := mem_ball_zero_iff.mp hw₀; have hfw₀_lt := mem_ball_zero_iff.mp (hmaps hw₀)
  have hg_rad := tendsto_radial_sq_dilation_eq_boundaryDilationVal
    (differentiableOn_hypDiffQuot hf hmaps hw₀) (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw₀)
    hσ hfin
  set C := boundaryDilationVal (fun z ↦ hypDiffQuot f z w₀) σ + 1
  have hA_pos : 0 < (1 - ‖f w₀‖ ^ 2) / 4 :=
    div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfw₀_lt) (by norm_num)
  set B := (1 - ‖w₀‖ ^ 2) / (1 - ‖w₀‖) ^ 2; set K := (max C 0 + B) / ((1 - ‖f w₀‖ ^ 2) / 4)
  refine (le_of_tendsto (tendsto_radial_sq_dilation_eq_boundaryDilation hf hmaps hσ) ?_).trans_lt
    (EReal.coe_lt_top K)
  filter_upwards [Metric.tendsto_nhds.mp hg_rad 1 one_pos,
    Ioo_mem_nhdsLT (show max 0 ‖w₀‖ < 1 from max_lt one_pos hw₀_lt)] with r hr_dist hr
  have hC : (1 - ‖hypDiffQuot f ((r : ℂ) * σ) w₀‖ ^ 2) / (1 - r ^ 2) ≤ max C 0 :=
    (by rw [Real.dist_eq, abs_lt] at hr_dist; linarith : _ ≤ C).trans (le_max_left C 0)
  have hr0 := (le_max_left 0 ‖w₀‖).trans hr.1.le
  have hrz : ‖(r : ℂ) * σ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hσ_norm, mul_one]
  have hrz_ball : (r : ℂ) * σ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hrz]; exact hr.2
  have hne : (r : ℂ) * σ ≠ w₀ := fun h ↦ by
    linarith [congrArg norm h, hrz, (le_max_right 0 ‖w₀‖).trans_lt hr.1]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
  have hid := one_sub_norm_hypDiffQuot_sq hmaps hrz_ball hw₀ hne; rw [hrz] at hid
  have hD_pos : 0 < ‖Complex.blaschkeFactor w₀ ((r : ℂ) * σ)‖ ^ 2 := by
    rw [Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr]
    exact pow_pos (lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) fun h0 ↦
      hne ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hrz_ball hw₀).mp h0.symm)) 2
  have hD_le : ‖Complex.blaschkeFactor w₀ ((r : ℂ) * σ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr]
    exact pow_le_one₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hrz_ball hw₀).le
  rw [show (1 - ‖hypDiffQuot f ((r : ℂ) * σ) w₀‖ ^ 2) / (1 - r ^ 2) =
      (((1 - ‖f w₀‖ ^ 2) / ‖1 - starRingEnd ℂ (f w₀) * f ((r : ℂ) * σ)‖ ^ 2) *
        ((1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2)) -
      (1 - ‖w₀‖ ^ 2) / ‖1 - starRingEnd ℂ w₀ * ((r : ℂ) * σ)‖ ^ 2) /
      ‖Complex.blaschkeFactor w₀ ((r : ℂ) * σ)‖ ^ 2 by rw [hid]; field_simp [h1r2.ne'],
    div_le_iff₀ hD_pos] at hC
  have hmul_D := hC.trans (mul_le_of_le_one_right (le_max_right C 0) hD_le)
  have hden_f_le : ‖1 - starRingEnd ℂ (f w₀) * f ((r : ℂ) * σ)‖ ≤ 2 := by
    have hf1 := mem_ball_zero_iff.mp (hmaps hrz_ball)
    calc ‖(1 : ℂ) - starRingEnd ℂ (f w₀) * f ((r : ℂ) * σ)‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (f w₀) * f ((r : ℂ) * σ)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp; nlinarith [norm_nonneg (f w₀), norm_nonneg (f ((r : ℂ) * σ))]
  have hden_f_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp (hmaps hrz_ball)).le hfw₀_lt
  have hA_le := div_le_div_of_nonneg_left (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfw₀_lt).le
    (pow_pos hden_f_pos 2)
    (by nlinarith [hden_f_pos] : ‖1 - starRingEnd ℂ (f w₀) * f ((r : ℂ) * σ)‖ ^ 2 ≤ 4)
  have hden_w_ge : 1 - ‖w₀‖ ≤ ‖1 - starRingEnd ℂ w₀ * ((r : ℂ) * σ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w₀ * ((r : ℂ) * σ))
    have hm : ‖starRingEnd ℂ w₀ * ((r : ℂ) * σ)‖ ≤ ‖w₀‖ := by
      rw [norm_mul, Complex.norm_conj, hrz]; exact mul_le_of_le_one_right (norm_nonneg _) hr.2.le
    simp only [norm_one] at htri; linarith
  have h1w0 : 0 < 1 - ‖w₀‖ := sub_pos.mpr hw₀_lt
  have hB_le := div_le_div_of_nonneg_left (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw₀_lt).le
    (pow_pos h1w0 2) (pow_le_pow_left₀ h1w0.le hden_w_ge 2)
  have hmul_low := mul_le_mul_of_nonneg_right hA_le (div_nonneg
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hrz_ball))).le
    h1r2.le)
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀' hA_pos).mpr (by linarith))

/-- Finiteness of `boundaryDilation (hypDiffQuot f · w₀) σ` at some `w₀ ∈ ball 0 1` is
equivalent to finiteness of `boundaryDilation f σ` when `¬ IsDiscAut f`. -/
theorem exists_boundaryDilation_hypDiffQuot_lt_top_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (∃ w₀ ∈ ball (0 : ℂ) 1, boundaryDilation (fun z ↦ hypDiffQuot f z w₀) σ < ⊤) ↔
      boundaryDilation f σ < ⊤ :=
  ⟨fun ⟨w₀, hw₀, hfin⟩ ↦ boundaryDilation_lt_top_of_hypDiffQuot hf hmaps hnotAut hσ hw₀ hfin,
    fun hβ ↦ ⟨0, mem_ball_self one_pos, by
      rw [boundaryDilation_hypDiffQuot_eq hf hmaps hnotAut hσ hβ (mem_ball_self one_pos)]
      exact EReal.coe_lt_top _⟩⟩

/-- Finiteness of `boundaryDilation (hypDiffQuot f · w) σ` for all `w ∈ ball 0 1` is equivalent
to finiteness of `boundaryDilation f σ` when `¬ IsDiscAut f`. -/
theorem forall_boundaryDilation_hypDiffQuot_lt_top_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (∀ w ∈ ball (0 : ℂ) 1, boundaryDilation (fun z ↦ hypDiffQuot f z w) σ < ⊤) ↔
      boundaryDilation f σ < ⊤ :=
  ⟨fun hall ↦ (exists_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mp
      ⟨0, mem_ball_self one_pos, hall 0 (mem_ball_self one_pos)⟩,
    fun hβ w hw ↦ by
      rw [boundaryDilation_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw]; exact EReal.coe_lt_top _⟩

/-- Full `EReal` identification
`boundaryDilation (hypDiffQuot f · w) σ = hypBoundaryDilation f σ w`. -/
theorem boundaryDilation_hypDiffQuot_eq_hypBoundaryDilation (hnotAut : ¬ IsDiscAut f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    boundaryDilation (fun z ↦ hypDiffQuot f z w) σ = hypBoundaryDilation f σ w := by
  rw [hypBoundaryDilation_def]
  by_cases hβ : boundaryDilation f σ < ⊤
  · simp only [hβ.ne, ↓reduceIte]
    exact boundaryDilation_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw
  · have htop : boundaryDilation f σ = ⊤ := le_top.lt_or_eq.resolve_left hβ
    simp only [htop, ↓reduceIte]; by_contra hlt
    exact hβ ((exists_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mp
      ⟨w, hw, lt_top_iff_ne_top.mpr hlt⟩)

/-- Finiteness of `Complex.lowerDilationLim (hypDiffQuot f · w₀) σ` at some `w₀ ∈ ball 0 1` is
equivalent to finiteness of `boundaryDilation f σ` for every holomorphic self-map `f`. -/
theorem exists_lowerDilationLim_hypDiffQuot_lt_top_iff {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (∃ w₀ ∈ ball (0 : ℂ) 1, Complex.lowerDilationLim (fun z ↦ hypDiffQuot f z w₀) σ < ⊤) ↔
      boundaryDilation f σ < ⊤ := by
  by_cases hAut : IsDiscAut f
  · have hβ := boundaryDilation_lt_top_of_bijOn hf (isDiscAut_iff.mp hAut).2 hσ
    exact iff_of_true ⟨0, mem_ball_self one_pos, by
      rw [lowerDilationLim_hypDiffQuot_eq hf hmaps hσ hβ (mem_ball_self one_pos)]
      exact EReal.coe_lt_top _⟩ hβ
  · have hcongr : ∀ w ∈ ball (0 : ℂ) 1,
        Complex.lowerDilationLim (fun z ↦ hypDiffQuot f z w) σ =
          boundaryDilation (fun z ↦ hypDiffQuot f z w) σ := fun w hw ↦
      (boundaryDilation_eq_lowerDilationLim (differentiableOn_hypDiffQuot hf hmaps hw)
        (mapsTo_hypDiffQuot_ball hf hmaps hAut hw) hσ).symm
    constructor
    · rintro ⟨w, hw, hlt⟩; rw [hcongr w hw] at hlt
      exact (exists_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hAut hσ).mp ⟨w, hw, hlt⟩
    · intro h
      obtain ⟨w, hw, hlt⟩ := (exists_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hAut hσ).mpr h
      exact ⟨w, hw, (hcongr w hw).symm ▸ hlt⟩

/-- Finiteness of `Complex.lowerDilationLim (hypDiffQuot f · w) σ` for all `w ∈ ball 0 1` is
equivalent to finiteness of `boundaryDilation f σ` for every holomorphic self-map `f`. -/
theorem forall_lowerDilationLim_hypDiffQuot_lt_top_iff {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (∀ w ∈ ball (0 : ℂ) 1, Complex.lowerDilationLim (fun z ↦ hypDiffQuot f z w) σ < ⊤) ↔
      boundaryDilation f σ < ⊤ :=
  ⟨fun hall ↦ (exists_lowerDilationLim_hypDiffQuot_lt_top_iff hf hmaps hσ).mp
      ⟨0, mem_ball_self one_pos, hall 0 (mem_ball_self one_pos)⟩,
    fun hβ w hw ↦ by
      rw [lowerDilationLim_hypDiffQuot_eq hf hmaps hσ hβ hw]; exact EReal.coe_lt_top _⟩

/-- Nonnegativity of `hypBoundaryDilationVal`. -/
theorem hypBoundaryDilationVal_nonneg {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 ≤ hypBoundaryDilationVal f σ w := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have h1fw := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))
  have h1w := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  have hτfw := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps hw))) 2
  have hσw := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hw)) 2
  rw [hypBoundaryDilationVal_eq_factored hf hmaps hσ hβ hw]
  exact mul_nonneg (div_pos h1fw hτfw).le
    (sub_nonneg.mpr ((div_le_iff₀ (div_pos hσw h1w)).mpr
      (julia_ineq_nontangentialVal hf hmaps hσ hβ w hw)))

/-- Strict positivity of `hypBoundaryDilationVal` for non-automorphisms. -/
theorem hypBoundaryDilationVal_pos_of_not_isDiscAut (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < hypBoundaryDilationVal f σ w := by
  rw [← boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw]
  exact boundaryDilationVal_pos (differentiableOn_hypDiffQuot hf hmaps hw)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw) hσ
    ((forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ w hw)

/-- `hypBoundaryDilationVal f σ w₀ = 0` holds at some `w₀ ∈ ball 0 1` iff `IsDiscAut f`. -/
theorem exists_hypBoundaryDilationVal_eq_zero_iff_isDiscAut {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∃ w₀ ∈ ball (0 : ℂ) 1, hypBoundaryDilationVal f σ w₀ = 0) ↔ IsDiscAut f := by
  have heq : (∃ w₀ ∈ ball (0 : ℂ) 1, hypBoundaryDilationVal f σ w₀ = 0) ↔
      (∃ w₀ ∈ ball (0 : ℂ) 1, ‖nontangentialVal f σ - f w₀‖ ^ 2 / (1 - ‖f w₀‖ ^ 2) =
        boundaryDilationVal f σ * (‖σ - w₀‖ ^ 2 / (1 - ‖w₀‖ ^ 2))) :=
    exists_congr fun _ ↦ and_congr_right fun hw ↦
      hypBoundaryDilationVal_eq_zero_iff_julia_eq hf hmaps hσ hβ hw
  rw [heq, julia_eq_at_one_iff_forall hf hmaps hσ hβ, julia_eq_iff_bijOn hf hmaps hσ hβ]
  exact ⟨fun hbij ↦ isDiscAut_iff.mpr ⟨hf, hbij⟩, fun hAut ↦ (isDiscAut_iff.mp hAut).2⟩

/-- `hypBoundaryDilationVal f σ w = 0` holds for all `w ∈ ball 0 1` iff `IsDiscAut f`. -/
theorem forall_hypBoundaryDilationVal_eq_zero_iff_isDiscAut {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∀ w ∈ ball (0 : ℂ) 1, hypBoundaryDilationVal f σ w = 0) ↔ IsDiscAut f :=
  ⟨fun hall ↦ (exists_hypBoundaryDilationVal_eq_zero_iff_isDiscAut hf hmaps hσ hβ).mp
      ⟨0, mem_ball_self one_pos, hall 0 (mem_ball_self one_pos)⟩,
    fun hAut w hw ↦ (hypBoundaryDilationVal_eq_zero_iff_julia_eq hf hmaps hσ hβ hw).mpr
      (julia_eq_forall_of_bijOn hf (isDiscAut_iff.mp hAut).2 hσ w hw)⟩

/-! ### Section 3: Osserman-Type Lower Bounds -/

private lemma dilation_quotient_at_zero_le_hypBoundaryDilationVal {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖hypDiffQuot f 0 w‖) / (1 + ‖hypDiffQuot f 0 w‖) ≤ hypBoundaryDilationVal f σ w := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hAut : IsDiscAut f
  · rw [(forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut 0 h0 w hw,
      (forall_hypBoundaryDilationVal_eq_zero_iff_isDiscAut hf hmaps hσ hβ).mpr hAut w hw]; norm_num
  · have hle := le_boundaryDilationVal (differentiableOn_hypDiffQuot hf hmaps hw)
      (mapsTo_hypDiffQuot_ball hf hmaps hAut hw) hσ
      ((forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hAut hσ).mpr hβ w hw)
    rwa [boundaryDilationVal_hypDiffQuot_eq hf hmaps hAut hσ hβ hw] at hle

/-- Pointwise lower bound on `boundaryDilationVal f σ` in terms of `f w` and `w ≠ 0`. -/
theorem boundaryDilationVal_mul_ge_of_ne_zero {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    ((‖w‖ - ‖(f w - f 0) / (1 - starRingEnd ℂ (f w) * f 0)‖) /
        (‖w‖ + ‖(f w - f 0) / (1 - starRingEnd ℂ (f w) * f 0)‖)) +
      (1 - ‖w‖ ^ 2) / ‖σ - w‖ ^ 2 ≤
      boundaryDilationVal f σ * ((1 - ‖f w‖ ^ 2) / ‖nontangentialVal f σ - f w‖ ^ 2) := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hhyp0 : ‖hypDiffQuot f 0 w‖ = ‖(f w - f 0) / (1 - starRingEnd ℂ (f w) * f 0)‖ / ‖w‖ := by
    rw [hypDiffQuot_of_ne f hw0.symm]
    simp only [zero_sub, mul_zero, sub_zero, div_one, norm_div, norm_neg, norm_sub_rev (f 0) (f w)]
  have hfrac : (1 - ‖hypDiffQuot f 0 w‖) / (1 + ‖hypDiffQuot f 0 w‖) =
      (‖w‖ - ‖(f w - f 0) / (1 - starRingEnd ℂ (f w) * f 0)‖) /
        (‖w‖ + ‖(f w - f 0) / (1 - starRingEnd ℂ (f w) * f 0)‖) := by
    rw [hhyp0]; field_simp [hnw.ne']
  have hbd := dilation_quotient_at_zero_le_hypBoundaryDilationVal hf hmaps hσ hβ hw
  rw [← hfrac]; linarith [hypBoundaryDilationVal_def f σ w]

/-- **Osserman-type lower bound** on `boundaryDilationVal f σ` using `‖hypDeriv f 0‖` and `f 0`. -/
theorem osserman_boundaryDilationVal_ge {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (2 / (1 + ‖hypDeriv f 0‖)) * ((1 - ‖f 0‖) / (1 + ‖f 0‖)) ≤
        (2 / (1 + ‖hypDeriv f 0‖)) * (‖nontangentialVal f σ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) ∧
      (2 / (1 + ‖hypDeriv f 0‖)) * (‖nontangentialVal f σ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) ≤
        boundaryDilationVal f σ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have hf0_lt := mem_ball_zero_iff.mp (hmaps h0)
  have h1f0_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hf0_lt
  have hden_pos : 0 < 1 + ‖hypDeriv f 0‖ := by positivity
  have h1 : (1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ ‖nontangentialVal f σ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2) := by
    have hsub : 1 - ‖f 0‖ ≤ ‖nontangentialVal f σ - f 0‖ := by
      simpa [mem_sphere_zero_iff_norm.mp hτ] using norm_sub_norm_le (nontangentialVal f σ) (f 0)
    rw [show (1 - ‖f 0‖) / (1 + ‖f 0‖) = (1 - ‖f 0‖) ^ 2 / (1 - ‖f 0‖ ^ 2) by
      rw [show 1 - ‖f 0‖ ^ 2 = (1 - ‖f 0‖) * (1 + ‖f 0‖) by ring]
      field_simp [(sub_pos.mpr hf0_lt).ne', (by positivity : 0 < 1 + ‖f 0‖).ne']]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hf0_lt.le) hsub 2)
      h1f0_pos.le
  refine ⟨mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hden_pos.le), ?_⟩
  have h0bd := dilation_quotient_at_zero_le_hypBoundaryDilationVal hf hmaps hσ hβ h0
  rw [hypDiffQuot_self, hypBoundaryDilationVal_def] at h0bd
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one] at h0bd
  have h2 : (1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖) + 1 = 2 / (1 + ‖hypDeriv f 0‖) := by
    field_simp [hden_pos.ne']; ring
  have hstep : 2 / (1 + ‖hypDeriv f 0‖) ≤
      boundaryDilationVal f σ * ((1 - ‖f 0‖ ^ 2) / ‖nontangentialVal f σ - f 0‖ ^ 2) := by
    linarith
  have hτf0_pos := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps h0))) 2
  rw [mul_div_assoc', div_le_iff₀ h1f0_pos]; rw [mul_div_assoc', le_div_iff₀ hτf0_pos] at hstep
  linarith

/-! ### Section 4: Two-Point Julia Lemma -/

/-- **Two-point Julia lemma**: `z ↦ hypDiffQuot f z w` satisfies Julia's horocyclic inequality
with boundary value `hypDiffQuotBoundary f σ w` and dilation `hypBoundaryDilationVal f σ w`. -/
theorem two_point_julia (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2 / (1 - ‖hypDiffQuot f z w‖ ^ 2) ≤
      hypBoundaryDilationVal f σ w * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hg := julia_ineq_nontangentialVal (differentiableOn_hypDiffQuot hf hmaps hw)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw) hσ
    ((forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ w hw) z hz
  rwa [← hypDiffQuotBoundary_def, boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw]
    at hg

private lemma two_point_julia_eq_of_isBlaschkeOfDegree_two (hnotAut : ¬ IsDiscAut f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    (hf2 : IsBlaschkeOfDegree f 2) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2 / (1 - ‖hypDiffQuot f z w‖ ^ 2) =
      hypBoundaryDilationVal f σ w * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hB1 := (isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mp hf2 w hw
  rw [isBlaschkeOfDegree_one_iff_isDiscAut] at hB1
  have hj := julia_eq_forall_of_bijOn hB1.differentiableOn (isDiscAut_iff.mp hB1).2 hσ z hz
  rwa [← hypDiffQuotBoundary_def, boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw]
    at hj

/-- Equality holds in the two-point Julia lemma at some `(z₀, w₀)` iff `IsBlaschkeOfDegree f 2`. -/
theorem two_point_julia_eq_exists_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w₀ ∈ ball (0 : ℂ) 1,
        ‖hypDiffQuotBoundary f σ w₀ - hypDiffQuot f z₀ w₀‖ ^ 2 /
            (1 - ‖hypDiffQuot f z₀ w₀‖ ^ 2) =
          hypBoundaryDilationVal f σ w₀ * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      IsBlaschkeOfDegree f 2 := by
  constructor
  · rintro ⟨z₀, hz₀, w₀, hw₀, heq⟩
    have hg_diff := differentiableOn_hypDiffQuot hf hmaps hw₀
    have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw₀
    have hg_fin := (forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ
      w₀ hw₀
    rw [hypDiffQuotBoundary_def,
      ← boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw₀] at heq
    have hbij := (julia_eq_iff_bijOn hg_diff hg_maps hσ hg_fin).mp
      ((julia_eq_at_one_iff_forall hg_diff hg_maps hσ hg_fin).mp ⟨z₀, hz₀, heq⟩)
    exact (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mpr
      ⟨w₀, hw₀, isBlaschkeOfDegree_one_iff_isDiscAut.mpr (isDiscAut_iff.mpr ⟨hg_diff, hbij⟩)⟩
  · intro hf2; have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    exact ⟨0, h0, 0, h0,
      two_point_julia_eq_of_isBlaschkeOfDegree_two hf hmaps hnotAut hσ hβ hf2 h0 h0⟩

/-- Equality holds in the two-point Julia lemma for all `z, w ∈ ball 0 1` iff
`IsBlaschkeOfDegree f 2`. -/
theorem two_point_julia_eq_forall_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2 /
            (1 - ‖hypDiffQuot f z w‖ ^ 2) =
          hypBoundaryDilationVal f σ w * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ↔
      IsBlaschkeOfDegree f 2 :=
  ⟨fun hall ↦ (two_point_julia_eq_exists_iff hf hmaps hnotAut hσ hβ).mp
      ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos,
        hall 0 (mem_ball_self one_pos) 0 (mem_ball_self one_pos)⟩,
    fun hf2 _ hz _ hw ↦
      two_point_julia_eq_of_isBlaschkeOfDegree_two hf hmaps hnotAut hσ hβ hf2 hz hw⟩

end HypShared
end HypBoundaryDilation

/-! ### Section 5: Mercer's Euclidean Disk Formulation -/

section MercerDisk

/-- Corrected Euclidean center `c_w(z)` in Mercer's disk formulation, omitting the spurious
`conj (f(σ))` factors. -/
noncomputable def mercerCenter (f : ℂ → ℂ) (σ w z : ℂ) : ℂ :=
  let φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
  let Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2
  let βhat := hypBoundaryDilationVal f σ w; let fsw := hypDiffQuotBoundary f σ w
  let L := (1 - ‖starRingEnd ℂ (f w) * φ w z‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2
  fsw * φ w z * (((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (f w) * fsw * φ w z) ^ 2) *
      ((βhat / (βhat * L + Λ) : ℝ) : ℂ) + φ (f w) (fsw * φ w z)

/-- Defining formula for `mercerCenter`. -/
theorem mercerCenter_def (f : ℂ → ℂ) (σ w z : ℂ) :
    mercerCenter f σ w z =
      let φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
      let Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2
      let βhat := hypBoundaryDilationVal f σ w; let fsw := hypDiffQuotBoundary f σ w
      let L := (1 - ‖starRingEnd ℂ (f w) * φ w z‖ ^ 2) /
        ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2
      fsw * φ w z * (((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (f w) * fsw * φ w z) ^ 2) *
          ((βhat / (βhat * L + Λ) : ℝ) : ℂ) + φ (f w) (fsw * φ w z) := by rfl

/-- `mercerCenter` depends only on `EqOn f g (ball 0 1)` when `w ∈ ball 0 1`. -/
theorem mercerCenter_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) (σ : ℂ)
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : mercerCenter f σ w z = mercerCenter g σ w z := by
  rw [mercerCenter_def, mercerCenter_def, hfg hw,
    hypBoundaryDilationVal_congr hfg σ hw, hypDiffQuotBoundary_congr hfg σ hw]

/-- Euclidean radius `r_w(z)` in Mercer's disk formulation of the two-point Julia lemma. -/
noncomputable def mercerRadius (f : ℂ → ℂ) (σ w z : ℂ) : ℝ :=
  let φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
  let Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2
  let βhat := hypBoundaryDilationVal f σ w; let fsw := hypDiffQuotBoundary f σ w
  let L := (1 - ‖starRingEnd ℂ (f w) * φ w z‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2
  ‖φ w z‖ * ((1 - ‖f w‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2) *
    (βhat / (βhat * L + Λ))

/-- Defining formula for `mercerRadius`. -/
theorem mercerRadius_def (f : ℂ → ℂ) (σ w z : ℂ) :
    mercerRadius f σ w z =
      let φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
      let Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2
      let βhat := hypBoundaryDilationVal f σ w; let fsw := hypDiffQuotBoundary f σ w
      let L := (1 - ‖starRingEnd ℂ (f w) * φ w z‖ ^ 2) /
        ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2
      ‖φ w z‖ * ((1 - ‖f w‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * fsw * φ w z‖ ^ 2) *
        (βhat / (βhat * L + Λ)) := by rfl

/-- `mercerRadius` depends only on `EqOn f g (ball 0 1)` when `w ∈ ball 0 1`. -/
theorem mercerRadius_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) (σ : ℂ)
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : mercerRadius f σ w z = mercerRadius g σ w z := by
  rw [mercerRadius_def, mercerRadius_def, hfg hw,
    hypBoundaryDilationVal_congr hfg σ hw, hypDiffQuotBoundary_congr hfg σ hw]

private lemma coe_norm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  rw [← Complex.mul_conj']

private lemma horocycle_disk_diff_identity {u τ₀ : ℂ} (hτ₀ : ‖τ₀‖ = 1)
    {βhat Λ : ℝ} (hsum : βhat + Λ ≠ 0) :
    (βhat / (βhat + Λ)) ^ 2 - ‖u - ((Λ / (βhat + Λ) : ℝ) : ℂ) * τ₀‖ ^ 2 =
      (βhat * (1 - ‖u‖ ^ 2) - Λ * ‖τ₀ - u‖ ^ 2) / (βhat + Λ) := by
  have hτc : τ₀ * starRingEnd ℂ τ₀ = 1 := by rw [← coe_norm_sq, hτ₀]; norm_num
  have hsum_c : (βhat : ℂ) + (Λ : ℂ) ≠ 0 := by exact_mod_cast hsum
  apply Complex.ofReal_injective; push_cast
  rw [coe_norm_sq (u - _), coe_norm_sq u, coe_norm_sq (τ₀ - u)]
  simp only [map_sub, map_mul, map_div₀, map_add, Complex.conj_ofReal]
  field_simp [hsum_c]; linear_combination ((βhat : ℂ) * (Λ : ℂ)) * hτc

private lemma moebius_image_disk_identity {a v α : ℂ} {ρ : ℝ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1)
    (hD_ne : ‖1 - starRingEnd ℂ a * α‖ ^ 2 - ‖a‖ ^ 2 * ρ ^ 2 ≠ 0) :
    let φ : ℂ → ℂ := fun ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
    let p := a - α; let r := 1 - starRingEnd ℂ a * α; let D := ‖r‖ ^ 2 - ‖a‖ ^ 2 * ρ ^ 2
    let C := (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ)) / (D : ℂ)
    let R := |ρ| * (1 - ‖a‖ ^ 2) / D
    R ^ 2 - ‖φ v - C‖ ^ 2 =
      ((1 - ‖a‖ ^ 2) ^ 2 / (D * ‖1 - starRingEnd ℂ a * v‖ ^ 2)) * (ρ ^ 2 - ‖v - α‖ ^ 2) := by
  intro φ p r D C R; set w := φ v
  have hden_v := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv.le ha
  have ha2 : 1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have hw1 : 1 - starRingEnd ℂ a * w = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * v) := by
    dsimp only [w, φ]; rw [← ha2]; field_simp [hden_v]; ring
  have hw2 : p - r * w = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (v - α) / (1 - starRingEnd ℂ a * v) := by
    dsimp only [p, r, w, φ]; rw [← ha2]; field_simp [hden_v]; ring
  set N := ρ ^ 2 * ‖1 - starRingEnd ℂ a * w‖ ^ 2 - ‖p - r * w‖ ^ 2
  have hN_eq : N = ((1 - ‖a‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ a * v‖ ^ 2) * (ρ ^ 2 - ‖v - α‖ ^ 2) := by
    dsimp only [N]; rw [hw1, hw2, norm_div, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le]
    field_simp [(pow_pos (norm_pos_iff.mpr hden_v) 2).ne']
  have hDN : D * N = ρ ^ 2 * (1 - ‖a‖ ^ 2) ^ 2 -
      ‖(D : ℂ) * w - (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ))‖ ^ 2 := by
    apply Complex.ofReal_injective; dsimp only [N, D, p, r]; push_cast
    rw [coe_norm_sq (1 - _), coe_norm_sq (a - _ - _), coe_norm_sq (1 - _), coe_norm_sq a,
      coe_norm_sq (_ * w - _)]
    simp only [map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hwC : ‖w - C‖ ^ 2 =
      ‖(D : ℂ) * w - (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ))‖ ^ 2 / D ^ 2 := by
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
    have hsub : w - C = ((D : ℂ) * w - (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ))) / (D : ℂ) := by
      dsimp only [C]; rw [eq_div_iff hD_c, sub_mul, div_mul_cancel₀ _ hD_c]; ring
    rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [hwC]; dsimp only [R]; rw [div_pow, mul_pow, sq_abs]
  have hdiv := congrArg (· / D ^ 2) hDN
  rw [show D * N / D ^ 2 = N / D by field_simp [hD_ne]] at hdiv
  rw [← sub_div, ← hdiv, hN_eq, div_mul_eq_mul_div, div_div, mul_comm _ D]; ring

private lemma mercer_algebraic_identity {a b : ℂ} {βhat Λ : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hβhat : 0 ≤ βhat) (hΛ : 0 < Λ) :
    let t := Λ / (βhat + Λ); let s := βhat / (βhat + Λ)
    let α := (t : ℂ) * b; let ρ := s * ‖b‖
    let p := a - α; let r := 1 - starRingEnd ℂ a * α; let D := ‖r‖ ^ 2 - ‖a‖ ^ 2 * ρ ^ 2
    let L := (1 - ‖starRingEnd ℂ a * b‖ ^ 2) / ‖1 - starRingEnd ℂ a * b‖ ^ 2
    0 < D ∧
      (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ)) / (D : ℂ) =
        b * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * b) ^ 2) *
          ((βhat / (βhat * L + Λ) : ℝ) : ℂ) + (a - b) / (1 - starRingEnd ℂ a * b) ∧
      |ρ| * (1 - ‖a‖ ^ 2) / D =
        ‖b‖ * ((1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * b‖ ^ 2) * (βhat / (βhat * L + Λ)) := by
  intro t s α ρ p r D L
  have hsum_pos : 0 < βhat + Λ := add_pos_of_nonneg_of_pos hβhat hΛ
  have hden_ab := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb.le ha
  have hden_ab_pos : 0 < ‖1 - starRingEnd ℂ a * b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hden_ab) 2
  have hL_pos : 0 < L := by
    dsimp only [L]; refine div_pos ?_ hden_ab_pos
    rw [norm_mul, Complex.norm_conj, sub_pos, mul_pow]
    have : ‖a‖ ^ 2 < 1 := by nlinarith [ha, norm_nonneg a]
    have : ‖b‖ ^ 2 < 1 := by nlinarith [hb, norm_nonneg b]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have hdenL_pos : 0 < βhat * L + Λ := add_pos_of_nonneg_of_pos (mul_nonneg hβhat hL_pos.le) hΛ
  have hden_ab_c : 1 - a * starRingEnd ℂ b ≠ 0 := by
    have hc : 1 - a * starRingEnd ℂ b = starRingEnd ℂ (1 - starRingEnd ℂ a * b) := by simp
    exact hc ▸ (map_ne_zero _).mpr hden_ab
  have hden_ba : 1 - b * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using hden_ab
  have hsum_c : (βhat : ℂ) + (Λ : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
  have hM_ne : (βhat : ℂ) * (L : ℂ) + (Λ : ℂ) ≠ 0 := by exact_mod_cast hdenL_pos.ne'
  have hsq_ab : (‖1 - starRingEnd ℂ a * b‖ : ℂ) ^ 2 =
      (1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b) := by rw [coe_norm_sq]; simp
  have hLM : (1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b) * (L : ℂ) =
      1 - starRingEnd ℂ a * a * (b * starRingEnd ℂ b) := by
    dsimp only [L]; rw [norm_mul, Complex.norm_conj, mul_pow]; push_cast
    rw [coe_norm_sq, coe_norm_sq, hsq_ab]; field_simp [hden_ab, hden_ab_c]
  have hDM_eq : (1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b) *
      (((βhat : ℂ) * (L : ℂ) + (Λ : ℂ)) / ((βhat : ℂ) + (Λ : ℂ))) =
      ((βhat : ℂ) * (1 - starRingEnd ℂ a * a * (b * starRingEnd ℂ b)) +
        (Λ : ℂ) * ((1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b))) /
        ((βhat : ℂ) + (Λ : ℂ)) := by rw [← hLM]; field_simp [hsum_c]
  have hD_c : (D : ℂ) = (1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b) *
      (((βhat : ℂ) * (L : ℂ) + (Λ : ℂ)) / ((βhat : ℂ) + (Λ : ℂ))) := by
    dsimp only [D, r, α, ρ]; push_cast
    rw [coe_norm_sq (1 - _), mul_pow, coe_norm_sq a, coe_norm_sq b]
    simp only [map_sub, map_mul, map_one, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [show (t : ℂ) = (Λ : ℂ) / ((βhat : ℂ) + (Λ : ℂ)) by dsimp only [t]; push_cast; rfl,
      show (s : ℂ) = (βhat : ℂ) / ((βhat : ℂ) + (Λ : ℂ)) by dsimp only [s]; push_cast; rfl,
      hDM_eq]
    field_simp [hsum_c]; ring
  have hD_eq : D = ‖1 - starRingEnd ℂ a * b‖ ^ 2 * ((βhat * L + Λ) / (βhat + Λ)) := by
    apply Complex.ofReal_injective; rw [hD_c]; push_cast; rw [hsq_ab]
  have hD_pos : 0 < D := by rw [hD_eq]; exact mul_pos hden_ab_pos (div_pos hdenL_pos hsum_pos)
  refine ⟨hD_pos, ?_, ?_⟩
  · have hmul : (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ)) * (1 - starRingEnd ℂ a * b) =
        (b * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * b) ^ 2) *
            ((βhat / (βhat * L + Λ) : ℝ) : ℂ) + (a - b) / (1 - starRingEnd ℂ a * b)) *
          (D : ℂ) * (1 - starRingEnd ℂ a * b) := by
      have ht1 : b * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * b) ^ 2) *
            ((βhat / (βhat * L + Λ) : ℝ) : ℂ) * (D : ℂ) * (1 - starRingEnd ℂ a * b) =
          b * (1 - starRingEnd ℂ a * a) * (1 - a * starRingEnd ℂ b) * (βhat : ℂ) /
            ((βhat : ℂ) + (Λ : ℂ)) := by
        rw [hD_c]; push_cast; rw [coe_norm_sq]; field_simp [hden_ab, hden_ba, hM_ne, hsum_c]
      have ht2 : (a - b) / (1 - starRingEnd ℂ a * b) * (D : ℂ) * (1 - starRingEnd ℂ a * b) =
          (a - b) * ((βhat : ℂ) * (1 - starRingEnd ℂ a * a * (b * starRingEnd ℂ b)) +
            (Λ : ℂ) * ((1 - starRingEnd ℂ a * b) * (1 - a * starRingEnd ℂ b))) /
            ((βhat : ℂ) + (Λ : ℂ)) := by
        rw [hD_c, hDM_eq]; field_simp [hden_ab, hden_ba, hsum_c]
      rw [add_mul, add_mul, ht1, ht2]
      dsimp only [p, r, α, ρ]; push_cast; rw [mul_pow, coe_norm_sq b]
      simp only [map_sub, map_mul, map_one, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [show (t : ℂ) = (Λ : ℂ) / ((βhat : ℂ) + (Λ : ℂ)) by dsimp only [t]; push_cast; rfl,
        show (s : ℂ) = (βhat : ℂ) / ((βhat : ℂ) + (Λ : ℂ)) by dsimp only [s]; push_cast; rfl]
      field_simp [hsum_c]; ring
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hD_pos.ne')]
    exact mul_right_cancel₀ hden_ab hmul
  · rw [hD_eq, abs_of_nonneg (mul_nonneg (div_nonneg hβhat hsum_pos.le) (norm_nonneg b))]
    field_simp [hsum_pos.ne', hden_ab_pos.ne', hdenL_pos.ne']

private lemma mercer_radius_sq_sub_norm_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ D : ℝ, 0 < D ∧ 0 ≤ mercerRadius f σ w z ∧
      (mercerRadius f σ w z) ^ 2 - ‖f z - mercerCenter f σ w z‖ ^ 2 =
        ((1 - ‖f w‖ ^ 2) ^ 2 /
            (D * ‖1 - starRingEnd ℂ (f w) * ((w - z) / (1 - starRingEnd ℂ w * z) *
              hypDiffQuot f z w)‖ ^ 2)) *
          ‖(w - z) / (1 - starRingEnd ℂ w * z)‖ ^ 2 *
          ((hypBoundaryDilationVal f σ w * (1 - ‖hypDiffQuot f z w‖ ^ 2) -
              ((1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2) *
                ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2) /
            (hypBoundaryDilationVal f σ w + (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2)) := by
  obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have hτ₀_norm := norm_hypDiffQuotBoundary_eq_one hσ hw (hmaps hw) hτ hlim
  set φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
  set ζ := φ w z; set a := f w; set τ₀ := hypDiffQuotBoundary f σ w
  set u := hypDiffQuot f z w; set b := τ₀ * ζ
  set Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2; set βhat := hypBoundaryDilationVal f σ w
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps hw)
  have hζ_lt : ‖ζ‖ < 1 := by
    dsimp only [ζ, φ]; rw [← norm_neg, ← neg_div, neg_sub, ← TauCeti.pseudoHyperbolicExpr_def]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
  have hb : ‖b‖ < 1 := by simpa [b, norm_mul, hτ₀_norm] using hζ_lt
  have hβhat := hypBoundaryDilationVal_nonneg hf hmaps hσ hβ hw
  have hΛ : 0 < Λ := div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)
  have hsum_pos : 0 < βhat + Λ := add_pos_of_nonneg_of_pos hβhat hΛ
  set v := ζ * u
  have hv_lt : ‖v‖ < 1 := by
    by_cases hAut : IsDiscAut f
    · dsimp only [v]; rw [norm_mul,
        (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut z hz w hw, mul_one]
      exact hζ_lt
    · have hu_lt := norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hAut hz hw
      have h1 : ‖ζ‖ * ‖u‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg _)
      dsimp only [v]; rw [norm_mul]; exact h1.trans_lt (by simpa using hζ_lt)
  have hφ_eq : φ a v = f z := by
    have hmul : v = φ a (f z) := by
      have hbf := blaschkeFactor_mul_hypDiffQuot f hz hw
      rw [Complex.blaschkeFactor_def, Complex.blaschkeFactor_def] at hbf
      dsimp only [v, ζ, u, φ, a]; linear_combination -hbf
    have hden_fz := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hz)).le ha
    have hden_fz_rev : 1 - f z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using hden_fz
    have ha2_ne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
    have h1 : a - (a - f z) / (1 - starRingEnd ℂ a * f z) =
        f z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * f z) := by
      field_simp [hden_fz, hden_fz_rev]; ring
    have h2 : 1 - starRingEnd ℂ a * ((a - f z) / (1 - starRingEnd ℂ a * f z)) =
        (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * f z) := by
      field_simp [hden_fz, hden_fz_rev]; ring
    rw [hmul]; dsimp only [φ]; rw [h1, h2, div_div_div_cancel_right₀ hden_fz,
      mul_div_cancel_right₀ _ ha2_ne]
  obtain ⟨hD_pos, hC_eq, hR_eq⟩ := mercer_algebraic_identity ha hb hβhat hΛ
  set t := Λ / (βhat + Λ); set s := βhat / (βhat + Λ)
  set α := (t : ℂ) * b; set ρ := s * ‖b‖
  set p := a - α; set r := 1 - starRingEnd ℂ a * α; set D := ‖r‖ ^ 2 - ‖a‖ ^ 2 * ρ ^ 2
  have hmc : mercerCenter f σ w z = (p * starRingEnd ℂ r - a * (ρ ^ 2 : ℂ)) / (D : ℂ) := by
    rw [hC_eq, mercerCenter_def]
    simp only [b, τ₀, ζ, φ, a, Λ, norm_mul, Complex.norm_conj, hτ₀_norm, one_mul, mul_assoc]
  have hmr : mercerRadius f σ w z = |ρ| * (1 - ‖a‖ ^ 2) / D := by
    rw [hR_eq, mercerRadius_def]
    simp only [b, τ₀, ζ, φ, a, Λ, norm_mul, Complex.norm_conj, hτ₀_norm, one_mul, mul_assoc]
  have hmr_nn : 0 ≤ mercerRadius f σ w z := by
    rw [hmr]; exact div_nonneg (mul_nonneg (abs_nonneg _)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le) hD_pos.le
  have hid := moebius_image_disk_identity ha hv_lt hD_pos.ne'; dsimp only at hid
  have hρv : ρ ^ 2 - ‖v - α‖ ^ 2 = ‖ζ‖ ^ 2 *
      ((βhat * (1 - ‖u‖ ^ 2) - Λ * ‖τ₀ - u‖ ^ 2) / (βhat + Λ)) := by
    rw [← horocycle_disk_diff_identity hτ₀_norm hsum_pos.ne']
    have hvα : v - α = ζ * (u - ((Λ / (βhat + Λ) : ℝ) : ℂ) * τ₀) := by dsimp only [v, α, b, t]; ring
    have hρ_eq : ρ = ‖ζ‖ * (βhat / (βhat + Λ)) := by
      dsimp only [ρ, b, s]; rw [norm_mul, hτ₀_norm, one_mul, mul_comm]
    rw [hvα, hρ_eq, norm_mul, mul_pow, mul_pow]; ring
  refine ⟨D, hD_pos, hmr_nn, ?_⟩
  rw [← hφ_eq, hmc, hmr, hid, hρv]; ring

private lemma hypDiffQuotBoundary_eq_of_isDiscAut {f : ℂ → ℂ} (hf : IsDiscAut f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : hypDiffQuotBoundary f σ w = hypDiffQuot f z w := by
  obtain ⟨u, a, ha, hfa⟩ := isDiscAut_iff_exists_blaschkeProduct.mp hf
  set c := (u : ℂ) * (1 - a * starRingEnd ℂ w) / (1 - starRingEnd ℂ a * w)
  have hconst : EqOn (fun x ↦ hypDiffQuot f x w) (fun _ ↦ c) (ball (0 : ℂ) 1) := fun x hx ↦ by
    dsimp only; rw [hypDiffQuot_congr hfa hx hw, hypDiffQuot_blaschkeProduct_singleton u ha hx hw]
  have hlim : Complex.HasNontangentialLimit (fun x ↦ hypDiffQuot f x w) σ c := by
    rw [Complex.hasNontangentialLimit_iff]; intro M _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hconst (Complex.stolzRegion_subset_ball σ M hx)).symm
  rw [hypDiffQuotBoundary_def, nontangentialVal_eq_of_hasNontangentialLimit hσ hlim]
  exact (hconst hz).symm

private lemma mercer_julia_cancel {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (βhat u : ℝ) :
    ((1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2) * (βhat * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * u) = βhat * u := by
  have h1z := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne'
  have hσz := norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)
  field_simp [h1z, hσz]

/-- **Repaired Mercer Euclidean disk inequality**: for every holomorphic self-map `f` of
`Metric.ball (0 : ℂ) 1` with `boundaryDilation f σ < ⊤`,
`‖f z - mercerCenter f σ w z‖ ≤ mercerRadius f σ w z`. -/
theorem norm_sub_mercerCenter_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖f z - mercerCenter f σ w z‖ ≤ mercerRadius f σ w z := by
  obtain ⟨D, hD, hmr_nn, hsq⟩ := mercer_radius_sq_sub_norm_sq hf hmaps hσ hβ hz hw
  have hβhat := hypBoundaryDilationVal_nonneg hf hmaps hσ hβ hw
  have hΛ : 0 < (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 := div_pos
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)
  have hnum_nn : 0 ≤ hypBoundaryDilationVal f σ w * (1 - ‖hypDiffQuot f z w‖ ^ 2) -
      ((1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2) * ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2 := by
    by_cases hAut : IsDiscAut f
    · rw [(forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut z hz w hw,
        hypDiffQuotBoundary_eq_of_isDiscAut hAut hσ hz hw]; simp
    · have h1u := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hAut hz hw)
      have hj' := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ h1u).mp (two_point_julia hf hmaps hAut hσ hβ hz hw)) hΛ.le
      rw [mercer_julia_cancel hσ hz] at hj'; linarith
  have hdiff_nn : 0 ≤ (mercerRadius f σ w z) ^ 2 - ‖f z - mercerCenter f σ w z‖ ^ 2 := by
    rw [hsq]; exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg hD.le (sq_nonneg _))) (sq_nonneg _)) (div_nonneg hnum_nn (by linarith))
  exact (sq_le_sq₀ (norm_nonneg _) hmr_nn).mp (by linarith)

/-- **Strict Mercer Euclidean disk inequality**: when `f` is not a Blaschke product of degree `1`
or `2` and `z ≠ w`, `‖f z - mercerCenter f σ w z‖ < mercerRadius f σ w z`. -/
theorem norm_sub_mercerCenter_lt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnot1 : ¬ IsBlaschkeOfDegree f 1) (hnot2 : ¬ IsBlaschkeOfDegree f 2)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hne : z ≠ w) :
    ‖f z - mercerCenter f σ w z‖ < mercerRadius f σ w z := by
  have hnotAut : ¬ IsDiscAut f := by rwa [← isBlaschkeOfDegree_one_iff_isDiscAut]
  obtain ⟨D, hD, hmr_nn, hsq⟩ := mercer_radius_sq_sub_norm_sq hf hmaps hσ hβ hz hw
  have hβhat := hypBoundaryDilationVal_nonneg hf hmaps hσ hβ hw
  have hΛ : 0 < (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 := div_pos
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)
  have hu_lt := norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut hz hw
  have h1u := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu_lt
  have hj_lt := (two_point_julia hf hmaps hnotAut hσ hβ hz hw).lt_of_ne fun heq ↦
    hnot2 ((two_point_julia_eq_exists_iff hf hmaps hnotAut hσ hβ).mp ⟨z, hz, w, hw, heq⟩)
  have hnum_pos : 0 < hypBoundaryDilationVal f σ w * (1 - ‖hypDiffQuot f z w‖ ^ 2) -
      ((1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2) * ‖hypDiffQuotBoundary f σ w - hypDiffQuot f z w‖ ^ 2 := by
    have hj' := mul_lt_mul_of_pos_left ((div_lt_iff₀ h1u).mp hj_lt) hΛ
    rw [mercer_julia_cancel hσ hz] at hj'; linarith
  have hζ_pos : 0 < ‖(w - z) / (1 - starRingEnd ℂ w * z)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm)
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw))) 2
  have hden_v : 1 - starRingEnd ℂ (f w) *
      ((w - z) / (1 - starRingEnd ℂ w * z) * hypDiffQuot f z w) ≠ 0 := by
    have hv_lt : ‖(w - z) / (1 - starRingEnd ℂ w * z) * hypDiffQuot f z w‖ < 1 := by
      rw [norm_mul, ← norm_neg ((w - z) / _), ← neg_div, neg_sub]
      have h1 : ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ < 1 := by
        rw [← TauCeti.pseudoHyperbolicExpr_def]
        exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
      calc ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ * ‖hypDiffQuot f z w‖
          ≤ ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ * 1 :=
            mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg _)
        _ < 1 := by simpa using h1
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv_lt.le
      (mem_ball_zero_iff.mp (hmaps hw))
  have h1fw_pos := pow_pos
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))) 2
  have hdiff_pos : 0 < (mercerRadius f σ w z) ^ 2 - ‖f z - mercerCenter f σ w z‖ ^ 2 := by
    rw [hsq]; exact mul_pos (mul_pos (div_pos h1fw_pos
      (mul_pos hD (pow_pos (norm_pos_iff.mpr hden_v) 2))) hζ_pos) (div_pos hnum_pos (by linarith))
  exact (sq_lt_sq₀ (norm_nonneg _) hmr_nn).mp (by linarith)

/-- **Counterexample to the printed center and strict `z = w` claim in `\label{rem:1.Mercer}`**:
for `f z = -z ^ 3`, `σ = 1`, `w = 1 / 2`, and `z = 49 / 100 ≠ w`, `mercerRadius f 1 w w = 0` and
the literal center `cPrinted` printed in lines 801–802 violates
`‖f z - cPrinted‖ ≤ mercerRadius`. -/
theorem mercer_printed_center_counterexample :
    let f : ℂ → ℂ := fun z ↦ -z ^ 3
    let σ : ℂ := 1; let w : ℂ := 1 / 2; let z : ℂ := 49 / 100
    let φ : ℂ → ℂ → ℂ := fun a ζ ↦ (a - ζ) / (1 - starRingEnd ℂ a * ζ)
    let Λ := (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2; let βhat := hypBoundaryDilationVal f σ w
    let L := (1 - ‖starRingEnd ℂ (f w) * φ w z‖ ^ 2) /
      ‖1 - starRingEnd ℂ (f w) * hypDiffQuotBoundary f σ w * φ w z‖ ^ 2
    let cPrinted : ℂ :=
      starRingEnd ℂ (nontangentialVal f σ) * hypDiffQuotBoundary f σ w * φ w z *
          (((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) /
            (1 - starRingEnd ℂ (f w) * hypDiffQuotBoundary f σ w * φ w z) ^ 2) *
          ((βhat / (βhat * L + Λ) : ℝ) : ℂ) +
        starRingEnd ℂ (nontangentialVal f σ) * φ (f w) (hypDiffQuotBoundary f σ w * φ w z)
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ¬ IsDiscAut f ∧ ¬ IsBlaschkeOfDegree f 2 ∧ σ ∈ sphere (0 : ℂ) 1 ∧
      boundaryDilation f σ < ⊤ ∧ w ∈ ball (0 : ℂ) 1 ∧ z ∈ ball (0 : ℂ) 1 ∧ z ≠ w ∧
      mercerRadius f σ w w = 0 ∧ ¬ ‖f z - cPrinted‖ ≤ mercerRadius f σ w z := by
  let f : ℂ → ℂ := fun z ↦ -z ^ 3; let σ : ℂ := 1; let w : ℂ := 1 / 2; let z : ℂ := 49 / 100
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by fun_prop
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢; simp only [f, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hfB3 : IsBlaschkeOfDegree f 3 := by
    have hB := isBlaschkeOfDegree_blaschkeProduct (-1)
      (Complex.isUnitDiscBlaschkeZeros_replicate 3 (by simp : ‖(0 : ℂ)‖ < 1))
    rw [Multiset.card_replicate] at hB
    exact hB.congr fun x _ ↦ by
      rw [Complex.blaschkeProduct_replicate, Complex.blaschkeFactor_zero, Circle.coe_neg,
        Circle.coe_one]; simp [f]
  have hnotAut : ¬ IsDiscAut f := fun hAut ↦ by
    have heq := hfB3.eq_of_isBlaschkeOfDegree (isBlaschkeOfDegree_one_iff_isDiscAut.mpr hAut); omega
  have hnot2 : ¬ IsBlaschkeOfDegree f 2 := fun h2 ↦ by
    have heq := hfB3.eq_of_isBlaschkeOfDegree h2; omega
  have hσ : σ ∈ sphere (0 : ℂ) 1 := by simp [σ]
  have hw : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_div]; norm_num
  have hz : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_div]; norm_num
  have hdiv : Complex.HasNontangentialLimit (fun x ↦ ((-1 : ℂ) - f x) / (σ - x)) σ (-3) := by
    rw [Complex.hasNontangentialLimit_iff]; intro M _
    have hlim := ((by fun_prop : ContinuousAt (fun x : ℂ ↦ -(1 + x + x ^ 2)) σ).tendsto).mono_left
      (nhdsWithin_le_nhds : 𝓝[Complex.stolzRegion σ M] σ ≤ 𝓝 σ)
    rw [show -(1 + σ + σ ^ 2) = -3 by norm_num [σ]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne := sub_ne_zero_of_sphere_of_ball hσ (Complex.stolzRegion_subset_ball σ M hx)
    dsimp only [f, σ] at hne ⊢; field_simp [hne]; ring
  obtain ⟨hpair_lt, _, hL_eq, hlim1, _⟩ := julia_wolff_caratheodory_of_hasNontangentialLimit_div
    hf hmaps hσ (by simp : (-1 : ℂ) ∈ sphere (0 : ℂ) 1) hdiv
  have hβ_lt : boundaryDilation f σ < ⊤ := by
    rw [boundaryDilation_def]
    exact (sInf_le (mem_image_of_mem _ (by simp : (-1 : ℂ) ∈ sphere (0 : ℂ) 1))).trans_lt hpair_lt
  have hnt_val : nontangentialVal f σ = -1 := nontangentialVal_eq_of_hasNontangentialLimit hσ hlim1
  have hbd_val : boundaryDilationVal f σ = 3 := by
    have hre := congrArg Complex.re hL_eq
    simp only [σ, map_one, mul_one, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re,
      Complex.re_ofNat] at hre
    linarith
  have hfw : f w = -1 / 8 := by norm_num [f, w]
  have hfsw : hypDiffQuotBoundary f σ w = -1 := by
    rw [hypDiffQuotBoundary_eq hσ hw (hmaps hw) (by simp : (-1 : ℂ) ∈ sphere 0 1) hlim1, hfw]
    have h1 : starRingEnd ℂ (-1 / 8 : ℂ) = -1 / 8 := by
      simp only [map_div₀, map_neg, map_one, map_ofNat]
    have h2 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp only [map_div₀, map_one, map_ofNat]
    dsimp only [σ, w]; rw [h1, h2]; norm_num
  have hβhat : hypBoundaryDilationVal f σ w = 6 / 7 := by
    rw [hypBoundaryDilationVal_def, hbd_val, hnt_val, hfw]; norm_num [σ, w]
  refine ⟨hf, hmaps, hnotAut, hnot2, hσ, hβ_lt, hw, hz, by norm_num [z, w], ?_, ?_⟩
  · rw [mercerRadius_def]; simp
  · rw [mercerRadius_def]; dsimp only; rw [hnt_val, hfsw, hβhat]
    have hfw' : -(1 / 2 : ℂ) ^ 3 = -1 / 8 := by norm_num
    have hcw : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp only [map_div₀, map_one, map_ofNat]
    have hc1 : starRingEnd ℂ (-1 : ℂ) = -1 := by simp
    have hcfw : starRingEnd ℂ (-1 / 8 : ℂ) = -1 / 8 := by
      simp only [map_div₀, map_neg, map_one, map_ofNat]
    rw [hfw', hcw, hc1, hcfw]
    simp only [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
    norm_num

end MercerDisk

/-! ### Section 6: Two-Point Julia–Wolff–Carathéodory and Origin-Fixing Corollary -/

section TwoPointJWCAndOrigin

private lemma hypDiffQuot_zero_of_map_zero_ne {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    hypDiffQuot f z 0 = f z / z := by rw [hypDiffQuot_of_ne f hz, hf0]; simp

private lemma hypDiffQuot_zero_of_map_zero_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    hypDiffQuot f 0 0 = deriv f 0 := by rw [hypDiffQuot_self, hypDeriv_def, hf0]; simp

section JWCShared
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

private lemma two_point_jwc_aux (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.HasNontangentialLimit
        (fun z ↦ (hypDiffQuotBoundary f σ w - hypDiffQuot f z w) / (σ - z)) σ
        (hypDiffQuotBoundary f σ w * starRingEnd ℂ σ * (hypBoundaryDilationVal f σ w : ℂ)) ∧
      Complex.HasNontangentialLimit (deriv (fun z ↦ hypDiffQuot f z w)) σ
        (hypDiffQuotBoundary f σ w * starRingEnd ℂ σ * (hypBoundaryDilationVal f σ w : ℂ)) := by
  have hg_diff := differentiableOn_hypDiffQuot hf hmaps hw
  have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut hw
  have hg_fin := (forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ w hw
  obtain ⟨hτg, _, hpair_eq⟩ := hasNontangentialLimit_nontangentialVal hg_diff hg_maps hσ hg_fin
  have hjwc := julia_wolff_caratheodory_of_lt_top hg_diff hg_maps hσ hτg (hpair_eq ▸ hg_fin)
  rw [← hypDiffQuotBoundary_def,
    boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ hw] at hjwc
  exact ⟨hjwc.2.2.1, hjwc.2.2.2.2⟩

/-- **Two-point Julia–Wolff–Carathéodory theorem (difference quotient)**. -/
theorem two_point_jwc_quotient (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.HasNontangentialLimit
        (fun z ↦ (hypDiffQuotBoundary f σ w - hypDiffQuot f z w) / (σ - z)) σ
        (hypDiffQuotBoundary f σ w * starRingEnd ℂ σ * (hypBoundaryDilationVal f σ w : ℂ)) :=
  (two_point_jwc_aux hf hmaps hnotAut hσ hβ hw).1

/-- **Two-point Julia–Wolff–Carathéodory theorem (derivative)**. -/
theorem two_point_jwc_deriv (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.HasNontangentialLimit (deriv (fun z ↦ hypDiffQuot f z w)) σ
      (hypDiffQuotBoundary f σ w * starRingEnd ℂ σ * (hypBoundaryDilationVal f σ w : ℂ)) :=
  (two_point_jwc_aux hf hmaps hnotAut hσ hβ hw).2

private lemma hypDiffQuotBoundary_zero_of_map_zero {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    hypDiffQuotBoundary f σ 0 = nontangentialVal f σ / σ := by
  obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [hypDiffQuotBoundary_eq hσ h0 (hmaps h0) hτ hlim, hf0]; simp

private lemma hypBoundaryDilationVal_zero_of_map_zero {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    hypBoundaryDilationVal f σ 0 = boundaryDilationVal f σ - 1 := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  rw [hypBoundaryDilationVal_def, hf0]
  simp [mem_sphere_zero_iff_norm.mp hτ, mem_sphere_zero_iff_norm.mp hσ]

/-- Origin-fixing two-point Julia inequality off `z = 0`. -/
theorem two_point_julia_zero_ne (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    ‖nontangentialVal f σ / σ - f z / z‖ ^ 2 / (1 - ‖f z / z‖ ^ 2) ≤
      (boundaryDilationVal f σ - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have h := two_point_julia hf hmaps hnotAut hσ hβ hz (mem_ball_self one_pos)
  rwa [hypDiffQuot_zero_of_map_zero_ne hf0 hz0,
    hypDiffQuotBoundary_zero_of_map_zero hf hmaps hσ hβ hf0,
    hypBoundaryDilationVal_zero_of_map_zero hf hmaps hσ hβ hf0] at h

/-- Origin-fixing two-point Julia inequality at `z = 0`. -/
theorem two_point_julia_zero_deriv (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) ≤
      boundaryDilationVal f σ - 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h := two_point_julia hf hmaps hnotAut hσ hβ h0 h0
  rw [hypDiffQuot_zero_of_map_zero_zero hf0,
    hypDiffQuotBoundary_zero_of_map_zero hf hmaps hσ hβ hf0,
    hypBoundaryDilationVal_zero_of_map_zero hf hmaps hσ hβ hf0] at h
  simpa [mem_sphere_zero_iff_norm.mp hσ] using h

/-- Origin-fixing two-point Julia inequality at a boundary fixed point
`nontangentialVal f σ = σ`. -/
theorem two_point_julia_zero_fixed (hnotAut : ¬ IsDiscAut f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) (hfix : nontangentialVal f σ = σ) :
    ‖1 - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) ≤ boundaryDilationVal f σ - 1 := by
  have h := two_point_julia_zero_deriv hf hmaps hnotAut hσ hβ hf0
  rwa [hfix, div_self (sphere_ne_zero hσ)] at h

/-- Existential equality characterization for the origin-fixing two-point Julia inequalities. -/
theorem two_point_julia_zero_eq_exists_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
          ‖nontangentialVal f σ / σ - f z₀ / z₀‖ ^ 2 / (1 - ‖f z₀ / z₀‖ ^ 2) =
            (boundaryDilationVal f σ - 1) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
        ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) =
          boundaryDilationVal f σ - 1) ↔
      IsBlaschkeOfDegree f 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_diff := differentiableOn_hypDiffQuot hf hmaps h0
  have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut h0
  have hg_fin := (forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ 0 h0
  have hrewrite :
      ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
          ‖nontangentialVal f σ / σ - f z₀ / z₀‖ ^ 2 / (1 - ‖f z₀ / z₀‖ ^ 2) =
            (boundaryDilationVal f σ - 1) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
        ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) =
          boundaryDilationVal f σ - 1) ↔
      (∃ z₀ ∈ ball (0 : ℂ) 1,
        ‖nontangentialVal (fun z ↦ hypDiffQuot f z 0) σ - hypDiffQuot f z₀ 0‖ ^ 2 /
            (1 - ‖hypDiffQuot f z₀ 0‖ ^ 2) =
          boundaryDilationVal (fun z ↦ hypDiffQuot f z 0) σ *
            (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) := by
    rw [← hypDiffQuotBoundary_def, hypDiffQuotBoundary_zero_of_map_zero hf hmaps hσ hβ hf0,
      boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ h0,
      hypBoundaryDilationVal_zero_of_map_zero hf hmaps hσ hβ hf0]
    constructor
    · rintro (⟨z₀, ⟨hz₀, hz₀_ne⟩, heq⟩ | heq)
      · refine ⟨z₀, hz₀, ?_⟩; rwa [hypDiffQuot_zero_of_map_zero_ne hf0 hz₀_ne]
      · refine ⟨0, h0, ?_⟩
        rw [hypDiffQuot_zero_of_map_zero_zero hf0]
        simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
    · rintro ⟨z₀, hz₀, heq⟩
      by_cases hz₀_ne : z₀ = 0
      · subst hz₀_ne; right; rw [hypDiffQuot_zero_of_map_zero_zero hf0] at heq
        simpa [mem_sphere_zero_iff_norm.mp hσ] using heq
      · left; refine ⟨z₀, ⟨hz₀, hz₀_ne⟩, ?_⟩; rwa [← hypDiffQuot_zero_of_map_zero_ne hf0 hz₀_ne]
  rw [hrewrite, julia_eq_at_one_iff_forall hg_diff hg_maps hσ hg_fin,
    julia_eq_iff_bijOn hg_diff hg_maps hσ hg_fin]
  exact ⟨fun hbij ↦ (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mpr
      ⟨0, h0, isBlaschkeOfDegree_one_iff_isDiscAut.mpr (isDiscAut_iff.mpr ⟨hg_diff, hbij⟩)⟩,
    fun hf2 ↦ (isDiscAut_iff.mp (isBlaschkeOfDegree_one_iff_isDiscAut.mp
      ((isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mp hf2 0 h0))).2⟩

/-- Universal equality characterization for the origin-fixing two-point Julia inequalities. -/
theorem two_point_julia_zero_eq_forall_iff (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
          ‖nontangentialVal f σ / σ - f z / z‖ ^ 2 / (1 - ‖f z / z‖ ^ 2) =
            (boundaryDilationVal f σ - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
        ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) =
          boundaryDilationVal f σ - 1) ↔
      IsBlaschkeOfDegree f 2 := by
  constructor
  · rintro ⟨_, heq0⟩
    exact (two_point_julia_zero_eq_exists_iff hf hmaps hnotAut hσ hβ hf0).mp (Or.inr heq0)
  · intro hf2; have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    refine ⟨fun z ⟨hz, hz_ne⟩ ↦ ?_, ?_⟩
    · have h := two_point_julia_eq_of_isBlaschkeOfDegree_two hf hmaps hnotAut hσ hβ hf2 hz h0
      rwa [hypDiffQuot_zero_of_map_zero_ne hf0 hz_ne,
        hypDiffQuotBoundary_zero_of_map_zero hf hmaps hσ hβ hf0,
        hypBoundaryDilationVal_zero_of_map_zero hf hmaps hσ hβ hf0] at h
    · have h := two_point_julia_eq_of_isBlaschkeOfDegree_two hf hmaps hnotAut hσ hβ hf2 h0 h0
      rw [hypDiffQuot_zero_of_map_zero_zero hf0,
        hypDiffQuotBoundary_zero_of_map_zero hf hmaps hσ hβ hf0,
        hypBoundaryDilationVal_zero_of_map_zero hf hmaps hσ hβ hf0] at h
      simpa [mem_sphere_zero_iff_norm.mp hσ] using h

/-- Equivalence between pointwise and universal equality in the origin-fixing two-point Julia
inequalities. -/
theorem two_point_julia_zero_eq_at_one_iff_forall (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    ((∃ z₀ ∈ ball (0 : ℂ) 1 \ {0},
          ‖nontangentialVal f σ / σ - f z₀ / z₀‖ ^ 2 / (1 - ‖f z₀ / z₀‖ ^ 2) =
            (boundaryDilationVal f σ - 1) * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ∨
        ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) =
          boundaryDilationVal f σ - 1) ↔
      ((∀ z ∈ ball (0 : ℂ) 1 \ {0},
          ‖nontangentialVal f σ / σ - f z / z‖ ^ 2 / (1 - ‖f z / z‖ ^ 2) =
            (boundaryDilationVal f σ - 1) * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
        ‖nontangentialVal f σ / σ - deriv f 0‖ ^ 2 / (1 - ‖deriv f 0‖ ^ 2) =
          boundaryDilationVal f σ - 1) :=
  (two_point_julia_zero_eq_exists_iff hf hmaps hnotAut hσ hβ hf0).trans
    (two_point_julia_zero_eq_forall_iff hf hmaps hnotAut hσ hβ hf0).symm

end JWCShared
end TwoPointJWCAndOrigin

end Papers.arxiv_2101_03559
