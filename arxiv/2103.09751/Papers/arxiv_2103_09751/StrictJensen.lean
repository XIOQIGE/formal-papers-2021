module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chnag-Jian Zhao (Chang-Jian Zhao),
   "Orlicz version of the mixed width integrals", arXiv:2103.09751 (v1),
   https://arxiv.org/abs/2103.09751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import Mathlib.Analysis.Convex.Integral

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strict Jensen Inequalities and Spherical Support Principles

This module provides the analytical strict-Jensen foundation under standard Lean axioms for
*Orlicz version of the mixed width integrals* (`arXiv:2103.09751v1`):

- **One-dimensional strict Jensen inequalities**: `integral_mem_of_convex`, `jensen_inequality`,
  and `jensen_eq_iff_ae_const` over any convex subset $I \subseteq \mathbb{R}$ without requiring
  continuity at endpoints.
- **Multivariable positive-orthant strict Jensen inequalities**: `jensen_orthant_inequality` and
  `jensen_orthant_eq_iff_ae_const` on compact boxes $[r, R]^m \subseteq (0, \infty)^m$.
- **Spherical full-support principle**: `eq_of_ae_toSphere_eq` on the unit sphere $S^{n-1}$.

## Main declarations

- `integral_mem_of_convex`, `jensen_inequality`, `jensen_eq_iff_ae_const`.
- `jensen_orthant_inequality`, `jensen_orthant_eq_iff_ae_const`.
- `eq_of_ae_toSphere_eq`.

## Source correspondence

- `main.tex`, Section 5, Lemma 5.2, eq. (5.2) (lines 612–620):
  `integral_mem_of_convex`, `jensen_inequality`, `jensen_eq_iff_ae_const`,
  `jensen_orthant_inequality`, `jensen_orthant_eq_iff_ae_const`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2103_09751

private lemma exists_supporting_line_convexOn {I : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ I ψ) {c : ℝ} (hcI : c ∈ I)
    (hleft : ∃ y₁ ∈ I, y₁ < c) (hright : ∃ y₂ ∈ I, c < y₂) :
    ∃ m : ℝ, ∀ y ∈ I, ψ c + m * (y - c) ≤ ψ y := by
  obtain ⟨y₁, hy₁I, hy₁c⟩ := hleft
  obtain ⟨y₂, hy₂I, hcy₂⟩ := hright
  let S : Set ℝ := (fun z ↦ (ψ z - ψ c) / (z - c)) '' {z ∈ I | c < z}
  have hSne : S.Nonempty := ⟨(ψ y₂ - ψ c) / (y₂ - c), ⟨y₂, ⟨hy₂I, hcy₂⟩, rfl⟩⟩
  have hSbdd : BddBelow S := ⟨(ψ y₁ - ψ c) / (y₁ - c), by
    rintro _ ⟨z, ⟨hzI, hcz⟩, rfl⟩
    exact hψ.secant_mono hcI hy₁I hzI hy₁c.ne hcz.ne' (hy₁c.trans hcz).le⟩
  refine ⟨sInf S, fun y hyI ↦ ?_⟩
  rcases lt_trichotomy y c with hyc | rfl | hcy
  · have hle : (ψ y - ψ c) / (y - c) ≤ sInf S := le_csInf hSne <| by
      rintro _ ⟨z, ⟨hzI, hcz⟩, rfl⟩
      exact hψ.secant_mono hcI hyI hzI hyc.ne hcz.ne' (hyc.trans hcz).le
    have hneg : y - c < 0 := sub_neg.mpr hyc
    have hmul := mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
  · simp
  · have hle : sInf S ≤ (ψ y - ψ c) / (y - c) := csInf_le hSbdd ⟨y, ⟨hyI, hcy⟩, rfl⟩
    have hpos : 0 < y - c := sub_pos.mpr hcy
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

private lemma exists_strict_supporting_line_strictConvexOn {I : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : StrictConvexOn ℝ I ψ) {c : ℝ} (hcI : c ∈ I)
    (hleft : ∃ y₁ ∈ I, y₁ < c) (hright : ∃ y₂ ∈ I, c < y₂) :
    ∃ m : ℝ, (∀ y ∈ I, ψ c + m * (y - c) ≤ ψ y) ∧
      (∀ y ∈ I, y ≠ c → ψ c + m * (y - c) < ψ y) := by
  obtain ⟨y₁, hy₁I, hy₁c⟩ := hleft
  obtain ⟨y₂, hy₂I, hcy₂⟩ := hright
  let S : Set ℝ := (fun z ↦ (ψ z - ψ c) / (z - c)) '' {z ∈ I | c < z}
  have hSne : S.Nonempty := ⟨(ψ y₂ - ψ c) / (y₂ - c), ⟨y₂, ⟨hy₂I, hcy₂⟩, rfl⟩⟩
  have hSbdd : BddBelow S := ⟨(ψ y₁ - ψ c) / (y₁ - c), by
    rintro _ ⟨z, ⟨hzI, hcz⟩, rfl⟩
    exact hψ.convexOn.secant_mono hcI hy₁I hzI hy₁c.ne hcz.ne' (hy₁c.trans hcz).le⟩
  let m : ℝ := sInf S
  have hns : ∀ y ∈ I, ψ c + m * (y - c) ≤ ψ y := fun y hyI ↦ by
    rcases lt_trichotomy y c with hyc | rfl | hcy
    · have hle : (ψ y - ψ c) / (y - c) ≤ m := le_csInf hSne <| by
        rintro _ ⟨z, ⟨hzI, hcz⟩, rfl⟩
        exact hψ.convexOn.secant_mono hcI hyI hzI hyc.ne hcz.ne' (hyc.trans hcz).le
      have hneg : y - c < 0 := sub_neg.mpr hyc
      have hmul := mul_le_mul_of_nonpos_right hle hneg.le
      rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
    · simp
    · have hle : m ≤ (ψ y - ψ c) / (y - c) := csInf_le hSbdd ⟨y, ⟨hyI, hcy⟩, rfl⟩
      have hpos : 0 < y - c := sub_pos.mpr hcy
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  refine ⟨m, hns, fun y hyI hyne ↦ ?_⟩
  let w : ℝ := (c + y) / 2
  have hwI : w ∈ I := by
    have h1 := hψ.1 hcI hyI (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert h1 using 1; simp [w]; ring
  rcases lt_or_gt_of_ne hyne with hyc | hcy
  · have h1 : (ψ y - ψ c) / (y - c) < (ψ w - ψ c) / (w - c) :=
      hψ.secant_strict_mono hcI hyI hwI hyc.ne (by dsimp [w]; linarith) (by dsimp [w]; linarith)
    have h2 : (ψ w - ψ c) / (w - c) ≤ m := le_csInf hSne <| by
      rintro _ ⟨z, ⟨hzI, hcz⟩, rfl⟩
      exact hψ.convexOn.secant_mono hcI hwI hzI (by dsimp [w]; linarith) hcz.ne'
        (by dsimp [w]; linarith)
    have hneg : y - c < 0 := sub_neg.mpr hyc
    have hmul := mul_lt_mul_of_neg_right (h1.trans_le h2) hneg
    rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
  · have h1 : m ≤ (ψ w - ψ c) / (w - c) := csInf_le hSbdd ⟨w, ⟨hwI, by dsimp [w]; linarith⟩, rfl⟩
    have h2 : (ψ w - ψ c) / (w - c) < (ψ y - ψ c) / (y - c) :=
      hψ.secant_strict_mono hcI hwI hyI (by dsimp [w]; linarith) hcy.ne' (by dsimp [w]; linarith)
    have hpos : 0 < y - c := sub_pos.mpr hcy
    have hmul := mul_lt_mul_of_pos_right (h1.trans_lt h2) hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

private lemma ae_eq_const_of_one_sided {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {I : Set ℝ} {g : X → ℝ}
    (hg_int : Integrable g μ) (hg_mem : ∀ᵐ x ∂μ, g x ∈ I)
    (hside : ¬ ((∃ y₁ ∈ I, y₁ < ∫ x, g x ∂μ) ∧ (∃ y₂ ∈ I, ∫ x, g x ∂μ < y₂))) :
    g =ᵐ[μ] Function.const X (∫ x, g x ∂μ) := by
  set c : ℝ := ∫ x, g x ∂μ
  rcases not_and_or.mp hside with hnleft | hnright
  · push Not at hnleft
    have hae_nn : 0 ≤ᵐ[μ] fun x ↦ g x - c :=
      hg_mem.mono fun x hx ↦ sub_nonneg.mpr (hnleft (g x) hx)
    have hint_zero : ∫ x, (g x - c) ∂μ = 0 := by
      rw [integral_sub hg_int (integrable_const c), integral_const, probReal_univ, one_smul,
        sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hae_nn (hg_int.sub (integrable_const c))).mp
      hint_zero).mono fun x hx ↦ sub_eq_zero.mp hx
  · push Not at hnright
    have hae_nn : 0 ≤ᵐ[μ] fun x ↦ c - g x :=
      hg_mem.mono fun x hx ↦ sub_nonneg.mpr (hnright (g x) hx)
    have hint_zero : ∫ x, (c - g x) ∂μ = 0 := by
      rw [integral_sub (integrable_const c) hg_int, integral_const, probReal_univ, one_smul,
        sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hae_nn ((integrable_const c).sub hg_int)).mp
      hint_zero).mono fun x hx ↦ (sub_eq_zero.mp hx).symm

/-- For a probability measure $\mu$ and an integrable real-valued function $g$ taking values almost
everywhere in a convex subset $I \subseteq \mathbb{R}$, $\int g \, d\mu \in I$. -/
theorem integral_mem_of_convex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : X → ℝ}
    (hg_int : Integrable g μ) (hg_mem : ∀ᵐ x ∂μ, g x ∈ I) :
    ∫ x, g x ∂μ ∈ I := by
  by_cases hboth : (∃ y₁ ∈ I, y₁ < ∫ x, g x ∂μ) ∧ (∃ y₂ ∈ I, ∫ x, g x ∂μ < y₂)
  · obtain ⟨⟨y₁, hy₁I, hy₁c⟩, ⟨y₂, hy₂I, hcy₂⟩⟩ := hboth
    exact hI.ordConnected.out hy₁I hy₂I ⟨hy₁c.le, hcy₂.le⟩
  · have hae := ae_eq_const_of_one_sided hg_int hg_mem hboth
    obtain ⟨x₀, hx₀I, hx₀eq⟩ := (hg_mem.and hae).exists
    change g x₀ = ∫ x, g x ∂μ at hx₀eq
    exact hx₀eq ▸ hx₀I

/-- **One-dimensional Jensen's inequality**: for a probability measure $\mu$, a convex subset
$I \subseteq \mathbb{R}$, an integrable function $g : X \to \mathbb{R}$ with $g(x) \in I$ almost
everywhere, and a convex function $\psi : \mathbb{R} \to \mathbb{R}$ on $I$ with $\psi \circ g$
integrable, $\psi\left(\int g \, d\mu\right) \le \int \psi(g) \, d\mu$. -/
theorem jensen_inequality {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : X → ℝ}
    (hg_int : Integrable g μ) (hg_mem : ∀ᵐ x ∂μ, g x ∈ I) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ I ψ) (hψ_int : Integrable (fun x ↦ ψ (g x)) μ) :
    ψ (∫ x, g x ∂μ) ≤ ∫ x, ψ (g x) ∂μ := by
  set c : ℝ := ∫ x, g x ∂μ
  have hcI : c ∈ I := integral_mem_of_convex hI hg_int hg_mem
  by_cases hboth : (∃ y₁ ∈ I, y₁ < c) ∧ (∃ y₂ ∈ I, c < y₂)
  · obtain ⟨m, hm⟩ := exists_supporting_line_convexOn hψ hcI hboth.1 hboth.2
    have hsub_int : Integrable (fun x ↦ g x - c) μ := hg_int.sub (integrable_const c)
    have hlin_int : Integrable (fun x ↦ ψ c + m * (g x - c)) μ :=
      (integrable_const (ψ c)).add (hsub_int.const_mul m)
    have hmono : ∫ x, (ψ c + m * (g x - c)) ∂μ ≤ ∫ x, ψ (g x) ∂μ :=
      integral_mono_ae hlin_int hψ_int (hg_mem.mono fun x hx ↦ hm (g x) hx)
    have hlin_eval : ∫ x, (ψ c + m * (g x - c)) ∂μ = ψ c := by
      rw [integral_add (integrable_const (ψ c)) (hsub_int.const_mul m),
        integral_const_mul, integral_sub hg_int (integrable_const c), integral_const,
        integral_const, probReal_univ, one_smul, one_smul]
      change ψ c + m * (c - c) = ψ c; ring
    exact hlin_eval ▸ hmono
  · have hae := ae_eq_const_of_one_sided hg_int hg_mem hboth
    have hψ_ae : (fun x ↦ ψ (g x)) =ᵐ[μ] fun _ ↦ ψ c := hae.mono fun x hx ↦ congrArg ψ hx
    rw [integral_congr_ae hψ_ae, integral_const, probReal_univ, one_smul]

/-- **Equality in one-dimensional strict Jensen's inequality**: for a probability measure $\mu$ and
$\psi$ strictly convex on a convex subset $I \subseteq \mathbb{R}$,
$\int \psi(g) \, d\mu = \psi\left(\int g \, d\mu\right)$ holds if and only if $g$ is almost
everywhere equal to a constant. -/
theorem jensen_eq_iff_ae_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : X → ℝ}
    (hg_int : Integrable g μ) (hg_mem : ∀ᵐ x ∂μ, g x ∈ I) {ψ : ℝ → ℝ}
    (hψ : StrictConvexOn ℝ I ψ) (hψ_int : Integrable (fun x ↦ ψ (g x)) μ) :
    (∫ x, ψ (g x) ∂μ = ψ (∫ x, g x ∂μ)) ↔ ∃ c : ℝ, g =ᵐ[μ] Function.const X c := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · set c : ℝ := ∫ x, g x ∂μ
    refine ⟨c, ?_⟩
    have hcI : c ∈ I := integral_mem_of_convex hI hg_int hg_mem
    by_cases hboth : (∃ y₁ ∈ I, y₁ < c) ∧ (∃ y₂ ∈ I, c < y₂)
    · obtain ⟨m, hm_le, hm_lt⟩ :=
        exists_strict_supporting_line_strictConvexOn hψ hcI hboth.1 hboth.2
      have hsub_int : Integrable (fun x ↦ g x - c) μ := hg_int.sub (integrable_const c)
      have hlin_int : Integrable (fun x ↦ ψ c + m * (g x - c)) μ :=
        (integrable_const (ψ c)).add (hsub_int.const_mul m)
      let Δ : X → ℝ := fun x ↦ ψ (g x) - (ψ c + m * (g x - c))
      have hΔ_nn : 0 ≤ᵐ[μ] Δ := hg_mem.mono fun x hx ↦ sub_nonneg.mpr (hm_le (g x) hx)
      have hlin_eval : ∫ x, (ψ c + m * (g x - c)) ∂μ = ψ c := by
        rw [integral_add (integrable_const (ψ c)) (hsub_int.const_mul m),
          integral_const_mul, integral_sub hg_int (integrable_const c), integral_const,
          integral_const, probReal_univ, one_smul, one_smul]
        change ψ c + m * (c - c) = ψ c; ring
      have hΔ_zero : ∫ x, Δ x ∂μ = 0 := by
        rw [integral_sub hψ_int hlin_int, hlin_eval, heq, sub_self]
      have hΔ_ae : Δ =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hΔ_nn (hψ_int.sub hlin_int)).mp hΔ_zero
      refine (hg_mem.and hΔ_ae).mono fun x ⟨hxI, hx0⟩ ↦ ?_
      by_contra hne
      have hlt := hm_lt (g x) hxI hne
      dsimp only [Δ, Pi.zero_apply] at hx0; linarith
    · exact ae_eq_const_of_one_sided hg_int hg_mem hboth
  · have hc' : g =ᵐ[μ] fun _ ↦ c := hc
    have hg_eval : ∫ x, g x ∂μ = c := by
      rw [integral_congr_ae hc', integral_const, probReal_univ, one_smul]
    have hψ_ae : (fun x ↦ ψ (g x)) =ᵐ[μ] fun _ ↦ ψ c := hc'.mono fun x hx ↦ congrArg ψ hx
    rw [integral_congr_ae hψ_ae, integral_const, probReal_univ, one_smul, hg_eval]

private lemma isOpen_posOrthant (m : ℕ) : IsOpen {x : Fin m → ℝ | ∀ j, 0 < x j} := by
  have heq : {x : Fin m → ℝ | ∀ j, 0 < x j} = ⋂ j : Fin m, {x : Fin m → ℝ | 0 < x j} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

private lemma isClosed_box (m : ℕ) (r R : ℝ) :
    IsClosed {x : Fin m → ℝ | ∀ j, x j ∈ Icc r R} := by
  have heq : {x : Fin m → ℝ | ∀ j, x j ∈ Icc r R} =
      ⋂ j : Fin m, {x : Fin m → ℝ | r ≤ x j ∧ x j ≤ R} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_Icc]
  rw [heq]
  exact isClosed_iInter fun j ↦
    (isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (continuous_apply j) continuous_const)

private lemma isCompact_box (m : ℕ) (r R : ℝ) :
    IsCompact {x : Fin m → ℝ | ∀ j, x j ∈ Icc r R} := by
  have heq : {x : Fin m → ℝ | ∀ j, x j ∈ Icc r R} = univ.pi (fun _ : Fin m ↦ Icc r R) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_univ_pi]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma convex_box (m : ℕ) (r R : ℝ) :
    Convex ℝ {x : Fin m → ℝ | ∀ j, x j ∈ Icc r R} := fun _ hx _ hy _ _ ha hb hab j ↦
  convex_Icc r R (hx j) (hy j) ha hb hab

/-- **Multivariable positive-orthant Jensen's inequality**: for a probability measure $\mu$, with
$0 < r$, an integrable map $G : X \to (\mathrm{Fin}\, m \to \mathbb{R})$ taking values almost
everywhere in $[r, R]^m$, and $\varphi$ convex on $(0, \infty)^m$ with $\varphi \circ G$ integrable,
$\varphi\left(\int G \, d\mu\right) \le \int \varphi(G) \, d\mu$. -/
theorem jensen_orthant_inequality {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℕ} {r R : ℝ} (hr : 0 < r)
    {G : X → (Fin m → ℝ)} (hG_int : Integrable G μ)
    (hG_mem : ∀ᵐ x ∂μ, ∀ j, G x j ∈ Icc r R)
    {φ : (Fin m → ℝ) → ℝ} (hφ : ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ)
    (hφ_int : Integrable (fun x ↦ φ (G x)) μ) :
    φ (∫ x, G x ∂μ) ≤ ∫ x, φ (G x) ∂μ := by
  let B : Set (Fin m → ℝ) := {x | ∀ j, x j ∈ Icc r R}
  have hB_sub : B ⊆ {x : Fin m → ℝ | ∀ j, 0 < x j} :=
    fun x hx j ↦ lt_of_lt_of_le hr (hx j).1
  have hφ_cont : ContinuousOn φ B :=
    (ConvexOn.continuousOn (isOpen_posOrthant m) hφ).mono hB_sub
  exact (hφ.subset hB_sub (convex_box m r R)).map_integral_le
    hφ_cont (isClosed_box m r R) hG_mem hG_int hφ_int

/-- **Equality in multivariable positive-orthant strict Jensen's inequality**: when $\varphi$ is
strictly convex on $(0, \infty)^m$ and $G$ takes values almost everywhere in $[r, R]^m$ ($0 < r$),
$\int \varphi(G) \, d\mu = \varphi\left(\int G \, d\mu\right)$ holds if and only if $G$ is almost
everywhere constant. -/
theorem jensen_orthant_eq_iff_ae_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℕ} {r R : ℝ} (hr : 0 < r)
    {G : X → (Fin m → ℝ)} (hG_int : Integrable G μ)
    (hG_mem : ∀ᵐ x ∂μ, ∀ j, G x j ∈ Icc r R)
    {φ : (Fin m → ℝ) → ℝ} (hφ : StrictConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ)
    (hφ_int : Integrable (fun x ↦ φ (G x)) μ) :
    (∫ x, φ (G x) ∂μ = φ (∫ x, G x ∂μ)) ↔
      ∃ c : Fin m → ℝ, G =ᵐ[μ] Function.const X c := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let B : Set (Fin m → ℝ) := {x | ∀ j, x j ∈ Icc r R}
    have hB_sub : B ⊆ {x : Fin m → ℝ | ∀ j, 0 < x j} :=
      fun x hx j ↦ lt_of_lt_of_le hr (hx j).1
    have hB_cl : IsClosed B := isClosed_box m r R
    have hφ_cont : ContinuousOn φ B :=
      (ConvexOn.continuousOn (isOpen_posOrthant m) hφ.convexOn).mono hB_sub
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ B, ‖φ z‖ ≤ M :=
      (isCompact_box m r R).exists_bound_of_continuousOn hφ_cont
    have hG1_int : Integrable (fun p : X × X ↦ G p.1) (μ.prod μ) := hG_int.comp_fst μ
    have hG2_int : Integrable (fun p : X × X ↦ G p.2) (μ.prod μ) := hG_int.comp_snd μ
    let H : X × X → (Fin m → ℝ) := fun p ↦ (1 / 2 : ℝ) • G p.1 + (1 / 2 : ℝ) • G p.2
    have hH_int : Integrable H (μ.prod μ) :=
      (hG1_int.smul (1 / 2 : ℝ)).add (hG2_int.smul (1 / 2 : ℝ))
    have hprod_mem : ∀ᵐ p : X × X ∂μ.prod μ, G p.1 ∈ B ∧ G p.2 ∈ B :=
      (Measure.quasiMeasurePreserving_fst.ae hG_mem).and
        (Measure.quasiMeasurePreserving_snd.ae hG_mem)
    have hH_mem : ∀ᵐ p : X × X ∂μ.prod μ, ∀ j, H p j ∈ Icc r R :=
      hprod_mem.mono fun p ⟨hp1, hp2⟩ j ↦
        convex_box m r R hp1 hp2 (by norm_num) (by norm_num) (by norm_num) j
    have hφH_meas : AEStronglyMeasurable (fun p : X × X ↦ φ (H p)) (μ.prod μ) := by
      classical
      let φ₀ : (Fin m → ℝ) → ℝ := B.piecewise φ (fun _ ↦ 0)
      have hφ₀_meas : Measurable φ₀ :=
        hφ_cont.measurable_piecewise continuousOn_const hB_cl.measurableSet
      have h1 : AEStronglyMeasurable (fun p : X × X ↦ φ₀ (H p)) (μ.prod μ) :=
        (hφ₀_meas.comp_aemeasurable hH_int.aemeasurable).aestronglyMeasurable
      exact h1.congr (hH_mem.mono fun p hp ↦ Set.piecewise_eq_of_mem B φ _ hp)
    have hφH_int : Integrable (fun p : X × X ↦ φ (H p)) (μ.prod μ) :=
      Integrable.of_bound hφH_meas M (hH_mem.mono fun p hp ↦ hM (H p) hp)
    have hH_eval : ∫ p, H p ∂μ.prod μ = ∫ x, G x ∂μ := by
      have hadd := integral_add (hG1_int.smul (1 / 2 : ℝ)) (hG2_int.smul (1 / 2 : ℝ))
      dsimp only [Pi.smul_apply] at hadd
      change ∫ p : X × X, ((1 / 2 : ℝ) • G p.1 + (1 / 2 : ℝ) • G p.2) ∂μ.prod μ = ∫ x, G x ∂μ
      rw [hadd, integral_smul, integral_smul]
      have h1 : ∫ p : X × X, G p.1 ∂μ.prod μ = ∫ x, G x ∂μ := by
        rw [integral_prod _ hG1_int]; simp [integral_const, probReal_univ]
      have h2 : ∫ p : X × X, G p.2 ∂μ.prod μ = ∫ x, G x ∂μ := by
        rw [integral_prod _ hG2_int]; simp [integral_const, probReal_univ]
      rw [h1, h2, ← add_smul]; norm_num
    have hjens_H : φ (∫ x, G x ∂μ) ≤ ∫ p, φ (H p) ∂μ.prod μ := by
      rw [← hH_eval]; exact jensen_orthant_inequality hr hH_int hH_mem hφ.convexOn hφH_int
    have hφ1_int : Integrable (fun p : X × X ↦ φ (G p.1)) (μ.prod μ) := hφ_int.comp_fst μ
    have hφ2_int : Integrable (fun p : X × X ↦ φ (G p.2)) (μ.prod μ) := hφ_int.comp_snd μ
    have havg_int : Integrable (fun p : X × X ↦ (1 / 2 : ℝ) * φ (G p.1) +
        (1 / 2 : ℝ) * φ (G p.2)) (μ.prod μ) :=
      (hφ1_int.const_mul _).add (hφ2_int.const_mul _)
    have havg_eval : ∫ p : X × X, ((1 / 2 : ℝ) * φ (G p.1) + (1 / 2 : ℝ) * φ (G p.2)) ∂μ.prod μ =
        ∫ x, φ (G x) ∂μ := by
      rw [integral_add (hφ1_int.const_mul _) (hφ2_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have h1 : ∫ p : X × X, φ (G p.1) ∂μ.prod μ = ∫ x, φ (G x) ∂μ := by
        rw [integral_prod _ hφ1_int]; simp [integral_const, probReal_univ]
      have h2 : ∫ p : X × X, φ (G p.2) ∂μ.prod μ = ∫ x, φ (G x) ∂μ := by
        rw [integral_prod _ hφ2_int]; simp [integral_const, probReal_univ]
      rw [h1, h2]; ring
    let D : X × X → ℝ := fun p ↦
      ((1 / 2 : ℝ) * φ (G p.1) + (1 / 2 : ℝ) * φ (G p.2)) - φ (H p)
    have hD_nn : 0 ≤ᵐ[μ.prod μ] D := hprod_mem.mono fun p ⟨hp1, hp2⟩ ↦
      sub_nonneg.mpr (hφ.convexOn.2 (hB_sub hp1) (hB_sub hp2) (by norm_num) (by norm_num)
        (by norm_num))
    have hD_zero : ∫ p, D p ∂μ.prod μ = 0 :=
      le_antisymm (by rw [integral_sub havg_int hφH_int, havg_eval, heq]; linarith)
        (integral_nonneg_of_ae hD_nn)
    have hD_ae : D =ᵐ[μ.prod μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hD_nn (havg_int.sub hφH_int)).mp hD_zero
    have hpair_eq : ∀ᵐ p : X × X ∂μ.prod μ, G p.1 = G p.2 := by
      refine (hprod_mem.and hD_ae).mono fun p ⟨⟨hp1, hp2⟩, hp0⟩ ↦ ?_
      by_contra hne
      have hlt := hφ.2 (hB_sub hp1) (hB_sub hp2) hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      dsimp only [D, H, Pi.zero_apply, smul_eq_mul] at hp0 hlt; linarith
    obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hpair_eq).exists
    exact ⟨G x₀, hx₀.mono fun _ hy ↦ hy.symm⟩
  · have hc' : G =ᵐ[μ] fun _ ↦ c := hc
    have hG_eval : ∫ x, G x ∂μ = c := by
      rw [integral_congr_ae hc', integral_const, probReal_univ, one_smul]
    have hφ_ae : (fun x ↦ φ (G x)) =ᵐ[μ] fun _ ↦ φ c := hc'.mono fun x hx ↦ congrArg φ hx
    rw [integral_congr_ae hφ_ae, integral_const, probReal_univ, one_smul, hG_eval]

/-- Two continuous real-valued functions on the Euclidean unit sphere $S^{n-1}$ that agree almost
everywhere with respect to `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere` are equal
everywhere on $S^{n-1}$ (for every dimension $n \in \mathbb{N}$). -/
theorem eq_of_ae_toSphere_eq {n : ℕ}
    {f₁ f₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hae : f₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] f₂) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f₁ u = f₂ u := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · intro u
    have h1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
    have h0 : u.1 = 0 := Subsingleton.elim _ _
    simp [h0] at h1
  · exact congrFun (hf₁.ae_eq_iff_eq _ hf₂ |>.mp hae)

end Papers.arxiv_2103_09751
