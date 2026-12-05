module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2109_03001.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2109_03001.JointRangeConvexity
import Papers.arxiv_2109_03001.NonconvexNormalForm

/-!
# Unified Alternative Lemma (U-Lemma) and Specializations

This module formalizes the unified theorem of the alternative (`U-lemma`) of Yang, Xia, and Wang
(`arXiv:2109.03001v1`), unifying the nonlinear extended Farkas lemma and Yakubovich's
inhomogeneous $\mathcal{S}$-lemma, proved under standard Lean axioms:

1. **Unified alternative lemma (`u_lemma`, `u_lemma_rn`, `u_lemma_one`)**:
   for real quadratic functions `quadFun A a p` and `quadFun B b q` on `n → ℝ` and convex
   functions `q₀, q₁` and `q_rest i` (`i : ι` finite) on a convex set `Ω` satisfying Slater's
   condition `∃ x₀ z₀, z₀ ∈ intrinsicInterior ℝ Ω ∧ quadFun B b q x₀ + q₁ z₀ < 0 ∧`
   `∀ i, q_rest i z₀ < 0`,
   the mixed quadratic-convex inequality system
   `z ∈ Ω ∧ quadFun A a p x + q₀ z < 0 ∧ quadFun B b q x + q₁ z ≤ 0 ∧ ∀ i, q_rest i z ≤ 0`
   is unsolvable if and only if there exist nonnegative multipliers `μ₁ ≥ 0` and `μ_rest i ≥ 0`
   such that
   `0 ≤ quadFun A a p x + μ₁ * quadFun B b q x + q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z`
   for all `x : n → ℝ` and `z ∈ Ω`.
2. **Recovery of the classical $\mathcal{S}$-lemma and extended Farkas lemma**:
   setting `q₀ = 0`, `q₁ = 0`, and `ι = Empty` recovers Yakubovich's inhomogeneous
   $\mathcal{S}$-lemma (`s_lemma_of_u_lemma`), while setting `A = 0, a = 0, p = 0` and
   `B = 0, b = 0, q = -1` recovers the extended Farkas lemma (`extended_farkas_lemma_of_u_lemma`).

## Main declarations

- `Papers.arxiv_2109_03001.u_lemma`: unified theorem of the alternative over any real topological
  module domain `Ω : Set E`.
- `Papers.arxiv_2109_03001.u_lemma_rn`: Euclidean specialization over `Ω : Set (n → ℝ)`.
- `Papers.arxiv_2109_03001.u_lemma_one`: single-constraint (`m = 1`) specialization used in
  Section 4 applications.
- `Papers.arxiv_2109_03001.s_lemma_of_u_lemma`: deduction of the inhomogeneous $\mathcal{S}$-lemma
  from `u_lemma`.
- `Papers.arxiv_2109_03001.extended_farkas_lemma_of_u_lemma`: deduction of the extended Farkas
  lemma from `u_lemma`.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 3, U-lemma (`\label{Ulem}`, lines 234–248, proof lines 249–363):
  `u_lemma`, `u_lemma_rn`, `u_lemma_one`.
- Section 3, Remark (lines 365–367):
  `s_lemma_of_u_lemma`, `extended_farkas_lemma_of_u_lemma`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

private lemma convexOn_Ici_zero_affine_sub_abs_sqrt (c d k : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ c * w - |d| * Real.sqrt w + k) := by
  have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ c * w + k) :=
    ((c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0)).add_const k
  have hsqrt : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ -(|d| * Real.sqrt w)) := by
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx0 : 0 ≤ x := hx
      have hy0 : 0 ≤ y := hy
      have hcomb0 : 0 ≤ a * x + b * y := by positivity
      have hsq_le : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤
          Real.sqrt (a * x + b * y) ^ 2 := by
        rw [Real.sq_sqrt hcomb0]
        have hid : (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) -
            (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
            a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
        rw [hab, one_mul, Real.sq_sqrt hx0, Real.sq_sqrt hy0] at hid
        have hnn : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
        linarith
      simp only [smul_eq_mul]
      nlinarith [Real.sqrt_nonneg (a * x + b * y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ |d| * (-Real.sqrt w)) :=
      ConvexOn.smul (abs_nonneg d) (ConcaveOn.neg hconc)
    convert h1 using 1
    ext w
    simp [mul_neg]
  convert hlin.add hsqrt using 1
  ext w
  simp only [Pi.add_apply]
  ring

private lemma u_lemma_of_convex_jointRange {n E ι : Type*} [Fintype n]
    [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    {Ω : Set E} (hΩ : Convex ℝ Ω)
    {q₀ q₁ : E → ℝ} (hq₀ : ConvexOn ℝ Ω q₀) (hq₁ : ConvexOn ℝ Ω q₁)
    {q_rest : ι → E → ℝ} (hq_rest : ∀ i, ConvexOn ℝ Ω (q_rest i))
    (hM : Convex ℝ (jointRange (quadFun A a p) (quadFun B b q)))
    (hSlater : ∃ (x₀ : n → ℝ) (z₀ : E),
      z₀ ∈ Ω ∧
      quadFun B b q x₀ + q₁ z₀ < 0 ∧
      ∀ i, q_rest i z₀ < 0)
    (hInfeas : ¬ ∃ (x : n → ℝ) (z : E),
      z ∈ Ω ∧
      quadFun A a p x + q₀ z < 0 ∧
      quadFun B b q x + q₁ z ≤ 0 ∧
      ∀ i, q_rest i z ≤ 0) :
    ∃ (μ₁ : ℝ) (μ_rest : ι → ℝ),
      0 ≤ μ₁ ∧
      (∀ i, 0 ≤ μ_rest i) ∧
      ∀ (x : n → ℝ) (z : E), z ∈ Ω →
        0 ≤ quadFun A a p x + μ₁ * quadFun B b q x +
          q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z := by
  let M : Set (ℝ × ℝ) := jointRange (quadFun A a p) (quadFun B b q)
  let S : Set ((ℝ × ℝ) × E) := M ×ˢ Ω
  have hS : Convex ℝ S := hM.prod hΩ
  let fS : (ℝ × ℝ) × E → ℝ := fun w ↦ w.1.1 + q₀ w.2
  let gS : Option ι → (ℝ × ℝ) × E → ℝ := fun o w ↦ o.elim (w.1.2 + q₁ w.2) (fun i ↦ q_rest i w.2)
  have hfS : ConvexOn ℝ S fS := by
    have h1 : ConvexOn ℝ S (fun w : (ℝ × ℝ) × E ↦ w.1.1) :=
      (LinearMap.fst ℝ ℝ ℝ |>.comp (LinearMap.fst ℝ (ℝ × ℝ) E)).convexOn hS
    have h2 : ConvexOn ℝ S (fun w : (ℝ × ℝ) × E ↦ q₀ w.2) := by
      refine ⟨hS, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
      simpa using hq₀.2 hw₁.2 hw₂.2 ha hb hab
    exact h1.add h2
  have hgS : ∀ o : Option ι, ConvexOn ℝ S (gS o) := fun o ↦ by
    cases o with
    | none =>
      have h1 : ConvexOn ℝ S (fun w : (ℝ × ℝ) × E ↦ w.1.2) :=
        (LinearMap.snd ℝ ℝ ℝ |>.comp (LinearMap.fst ℝ (ℝ × ℝ) E)).convexOn hS
      have h2 : ConvexOn ℝ S (fun w : (ℝ × ℝ) × E ↦ q₁ w.2) := by
        refine ⟨hS, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
        simpa using hq₁.2 hw₁.2 hw₂.2 ha hb hab
      exact h1.add h2
    | some i =>
      refine ⟨hS, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
      simpa [gS] using (hq_rest i).2 hw₁.2 hw₂.2 ha hb hab
  have hSlaterS : ∃ w₀ ∈ S, ∀ o : Option ι, gS o w₀ < 0 := by
    obtain ⟨x₀, z₀, hz₀Ω, hg₁, hgr⟩ := hSlater
    refine ⟨((quadFun A a p x₀, quadFun B b q x₀), z₀), ⟨⟨x₀, rfl⟩, hz₀Ω⟩, fun o ↦ ?_⟩
    cases o with
    | none => exact hg₁
    | some i => exact hgr i
  have hInfeasS : ¬ ∃ w ∈ S, fS w < 0 ∧ ∀ o : Option ι, gS o w ≤ 0 := by
    rintro ⟨⟨⟨v₁, v₂⟩, z⟩, ⟨⟨x, hx⟩, hzΩ⟩, hf, hg⟩
    simp only [Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    exact hInfeas ⟨x, z, hzΩ, hf, hg none, fun i ↦ hg (some i)⟩
  obtain ⟨lam, hlam, hdom⟩ := (extended_farkas_lemma_of_mem hS hfS hgS hSlaterS).mp hInfeasS
  refine ⟨lam none, fun i ↦ lam (some i), hlam none, fun i ↦ hlam (some i), fun x z hzΩ ↦ ?_⟩
  have h1 := hdom ((quadFun A a p x, quadFun B b q x), z) ⟨⟨x, rfl⟩, hzΩ⟩
  rw [Fintype.sum_option] at h1
  dsimp [fS, gS] at h1 ⊢
  linarith

private lemma u_lemma_of_parabolic_normal_form {n E ι : Type*} [Fintype n]
    [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    {Ω : Set E} (hΩ : Convex ℝ Ω)
    {q₀ q₁ : E → ℝ} (hq₀ : ConvexOn ℝ Ω q₀) (hq₁ : ConvexOn ℝ Ω q₁)
    {q_rest : ι → E → ℝ} (hq_rest : ∀ i, ConvexOn ℝ Ω (q_rest i))
    {d₁ d₂ e₁ e₂ k₁ k₂ : ℝ} (hd : d₁ ≠ 0 ∨ d₂ ≠ 0)
    (hsurj : ∀ y : ℝ, ∃ x : n → ℝ,
      quadFun A a p x = -d₁ * y ^ 2 + e₁ * y + k₁ ∧
      quadFun B b q x = -d₂ * y ^ 2 + e₂ * y + k₂)
    (hcoord : ∀ x : n → ℝ, ∃ y : ℝ,
      quadFun A a p x = -d₁ * y ^ 2 + e₁ * y + k₁ ∧
      quadFun B b q x = -d₂ * y ^ 2 + e₂ * y + k₂)
    (hSlater : ∃ (x₀ : n → ℝ) (z₀ : E),
      z₀ ∈ Ω ∧
      quadFun B b q x₀ + q₁ z₀ < 0 ∧
      ∀ i, q_rest i z₀ < 0)
    (hInfeas : ¬ ∃ (x : n → ℝ) (z : E),
      z ∈ Ω ∧
      quadFun A a p x + q₀ z < 0 ∧
      quadFun B b q x + q₁ z ≤ 0 ∧
      ∀ i, q_rest i z ≤ 0) :
    ∃ (μ₁ : ℝ) (μ_rest : ι → ℝ),
      0 ≤ μ₁ ∧
      (∀ i, 0 ≤ μ_rest i) ∧
      ∀ (x : n → ℝ) (z : E), z ∈ Ω →
        0 ≤ quadFun A a p x + μ₁ * quadFun B b q x +
          q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z := by
  let S : Set (ℝ × E) := Set.Ici (0 : ℝ) ×ˢ Ω
  have hS : Convex ℝ S := (convex_Ici 0).prod hΩ
  by_cases hd₁ : d₁ ≠ 0
  · let y_sh : ℝ := e₁ / (2 * d₁)
    let k₁' : ℝ := k₁ + e₁ ^ 2 / (4 * d₁)
    let e₂' : ℝ := e₂ - d₂ * e₁ / d₁
    let k₂' : ℝ := -d₂ * y_sh ^ 2 + e₂ * y_sh + k₂
    have hshift : ∀ y : ℝ,
        -d₁ * y ^ 2 + e₁ * y + k₁ = -d₁ * (y - y_sh) ^ 2 + k₁' ∧
        -d₂ * y ^ 2 + e₂ * y + k₂ = -d₂ * (y - y_sh) ^ 2 + e₂' * (y - y_sh) + k₂' := fun y ↦ by
      dsimp [y_sh, k₁', e₂', k₂']
      refine ⟨?_, ?_⟩ <;> field_simp [hd₁] <;> ring
    let fS : ℝ × E → ℝ := fun u ↦ (-d₁ * u.1 + k₁') + q₀ u.2
    let gS : Option ι → ℝ × E → ℝ := fun o u ↦
      o.elim ((-d₂ * u.1 - |e₂'| * Real.sqrt u.1 + k₂') + q₁ u.2) (fun i ↦ q_rest i u.2)
    have hfS : ConvexOn ℝ S fS := by
      have h1 : ConvexOn ℝ S (fun u : ℝ × E ↦ -d₁ * u.1 + k₁') := by
        have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ -d₁ * w + k₁') :=
          (((-d₁) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0)).add_const k₁'
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa using hlin.2 hu₁.1 hu₂.1 ha hb hab
      have h2 : ConvexOn ℝ S (fun u : ℝ × E ↦ q₀ u.2) := by
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa using hq₀.2 hu₁.2 hu₂.2 ha hb hab
      exact h1.add h2
    have hgS : ∀ o : Option ι, ConvexOn ℝ S (gS o) := fun o ↦ by
      cases o with
      | none =>
        have h1 : ConvexOn ℝ S (fun u : ℝ × E ↦ -d₂ * u.1 - |e₂'| * Real.sqrt u.1 + k₂') := by
          have hc := convexOn_Ici_zero_affine_sub_abs_sqrt (-d₂) e₂' k₂'
          refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
          simpa using hc.2 hu₁.1 hu₂.1 ha hb hab
        have h2 : ConvexOn ℝ S (fun u : ℝ × E ↦ q₁ u.2) := by
          refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
          simpa using hq₁.2 hu₁.2 hu₂.2 ha hb hab
        exact h1.add h2
      | some i =>
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa [gS] using (hq_rest i).2 hu₁.2 hu₂.2 ha hb hab
    have hSlaterS : ∃ u₀ ∈ S, ∀ o : Option ι, gS o u₀ < 0 := by
      obtain ⟨x₀, z₀, hz₀Ω, hg₁, hgr⟩ := hSlater
      obtain ⟨y₀, _, hgx₀⟩ := hcoord x₀
      let yt₀ : ℝ := y₀ - y_sh
      let w₀ : ℝ := yt₀ ^ 2
      have hw₀_nn : 0 ≤ w₀ := sq_nonneg yt₀
      refine ⟨(w₀, z₀), ⟨hw₀_nn, hz₀Ω⟩, fun o ↦ ?_⟩
      cases o with
      | none =>
        dsimp [gS]
        have hsqrt : Real.sqrt w₀ = |yt₀| := Real.sqrt_sq_eq_abs yt₀
        have hle_g : -d₂ * w₀ - |e₂'| * Real.sqrt w₀ + k₂' ≤ quadFun B b q x₀ := by
          rw [hgx₀, (hshift y₀).2, hsqrt]
          dsimp [w₀, yt₀]
          have h1 : -(|e₂'| * |y₀ - y_sh|) ≤ e₂' * (y₀ - y_sh) := by
            rw [← abs_mul]; exact neg_abs_le _
          linarith
        linarith
      | some i => exact hgr i
    have hInfeasS : ¬ ∃ u ∈ S, fS u < 0 ∧ ∀ o : Option ι, gS o u ≤ 0 := by
      rintro ⟨⟨w, z⟩, ⟨hw_nn, hzΩ⟩, hf, hg⟩
      let yt : ℝ := -realSign e₂' * Real.sqrt w
      have hyt_sq : yt ^ 2 = w := by
        calc yt ^ 2 = (realSign e₂' ^ 2) * (Real.sqrt w ^ 2) := by dsimp [yt]; ring
          _ = w := by rw [realSign_sq, Real.sq_sqrt hw_nn]; ring
      obtain ⟨x, hfx, hgx⟩ := hsurj (yt + y_sh)
      have hsub : (yt + y_sh) - y_sh = yt := add_sub_cancel_right yt y_sh
      rw [(hshift (yt + y_sh)).1, hsub, hyt_sq] at hfx
      rw [(hshift (yt + y_sh)).2, hsub, hyt_sq] at hgx
      have he_term : e₂' * yt = -|e₂'| * Real.sqrt w := by
        calc e₂' * yt = (-realSign e₂' * e₂') * Real.sqrt w := by dsimp [yt]; ring
          _ = -|e₂'| * Real.sqrt w := by rw [neg_realSign_mul_eq_neg_abs]
      rw [he_term] at hgx
      have hf' : quadFun A a p x + q₀ z < 0 := by
        dsimp [fS] at hf; linarith
      have hg₁' : quadFun B b q x + q₁ z ≤ 0 := by
        have h0 := hg none; dsimp [gS] at h0; linarith
      exact hInfeas ⟨x, z, hzΩ, hf', hg₁', fun i ↦ hg (some i)⟩
    obtain ⟨lam, hlam, hdom⟩ := (extended_farkas_lemma_of_mem hS hfS hgS hSlaterS).mp hInfeasS
    refine ⟨lam none, fun i ↦ lam (some i), hlam none, fun i ↦ hlam (some i), fun x z hzΩ ↦ ?_⟩
    obtain ⟨y, hfx, hgx⟩ := hcoord x
    let yt : ℝ := y - y_sh
    let w : ℝ := yt ^ 2
    have h1 := hdom (w, z) ⟨sq_nonneg yt, hzΩ⟩
    rw [Fintype.sum_option] at h1
    dsimp [fS, gS] at h1
    have hsqrt : Real.sqrt w = |yt| := Real.sqrt_sq_eq_abs yt
    have hfx_eq : quadFun A a p x = -d₁ * w + k₁' := by
      rw [hfx, (hshift y).1]
    have hgx_ge : -d₂ * w - |e₂'| * Real.sqrt w + k₂' ≤ quadFun B b q x := by
      rw [hgx, (hshift y).2, hsqrt]
      dsimp [w, yt]
      have habs : -(|e₂'| * |y - y_sh|) ≤ e₂' * (y - y_sh) := by
        rw [← abs_mul]; exact neg_abs_le _
      linarith
    have hmul_ge : lam none * (-d₂ * w - |e₂'| * Real.sqrt w + k₂') ≤
        lam none * quadFun B b q x :=
      mul_le_mul_of_nonneg_left hgx_ge (hlam none)
    linarith
  · push Not at hd₁
    have hd₂ : d₂ ≠ 0 := hd.resolve_left (not_not.mpr hd₁)
    let y_sh : ℝ := e₂ / (2 * d₂)
    let k₁' : ℝ := e₁ * y_sh + k₁
    let k₂' : ℝ := k₂ + e₂ ^ 2 / (4 * d₂)
    have hshift : ∀ y : ℝ,
        -d₁ * y ^ 2 + e₁ * y + k₁ = e₁ * (y - y_sh) + k₁' ∧
        -d₂ * y ^ 2 + e₂ * y + k₂ = -d₂ * (y - y_sh) ^ 2 + k₂' := fun y ↦ by
      dsimp [y_sh, k₁', k₂']
      refine ⟨?_, ?_⟩
      · rw [hd₁]; ring
      · field_simp [hd₂]; ring
    let fS : ℝ × E → ℝ := fun u ↦ (-|e₁| * Real.sqrt u.1 + k₁') + q₀ u.2
    let gS : Option ι → ℝ × E → ℝ := fun o u ↦
      o.elim ((-d₂ * u.1 + k₂') + q₁ u.2) (fun i ↦ q_rest i u.2)
    have hfS : ConvexOn ℝ S fS := by
      have h1 : ConvexOn ℝ S (fun u : ℝ × E ↦ -|e₁| * Real.sqrt u.1 + k₁') := by
        have hc := convexOn_Ici_zero_affine_sub_abs_sqrt 0 e₁ k₁'
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa using hc.2 hu₁.1 hu₂.1 ha hb hab
      have h2 : ConvexOn ℝ S (fun u : ℝ × E ↦ q₀ u.2) := by
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa using hq₀.2 hu₁.2 hu₂.2 ha hb hab
      exact h1.add h2
    have hgS : ∀ o : Option ι, ConvexOn ℝ S (gS o) := fun o ↦ by
      cases o with
      | none =>
        have h1 : ConvexOn ℝ S (fun u : ℝ × E ↦ -d₂ * u.1 + k₂') := by
          have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ -d₂ * w + k₂') :=
            (((-d₂) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0)).add_const k₂'
          refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
          simpa using hlin.2 hu₁.1 hu₂.1 ha hb hab
        have h2 : ConvexOn ℝ S (fun u : ℝ × E ↦ q₁ u.2) := by
          refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
          simpa using hq₁.2 hu₁.2 hu₂.2 ha hb hab
        exact h1.add h2
      | some i =>
        refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
        simpa [gS] using (hq_rest i).2 hu₁.2 hu₂.2 ha hb hab
    have hSlaterS : ∃ u₀ ∈ S, ∀ o : Option ι, gS o u₀ < 0 := by
      obtain ⟨x₀, z₀, hz₀Ω, hg₁, hgr⟩ := hSlater
      obtain ⟨y₀, _, hgx₀⟩ := hcoord x₀
      let yt₀ : ℝ := y₀ - y_sh
      refine ⟨(yt₀ ^ 2, z₀), ⟨sq_nonneg yt₀, hz₀Ω⟩, fun o ↦ ?_⟩
      cases o with
      | none =>
        dsimp [gS, yt₀]
        have hgx_eq : quadFun B b q x₀ = -d₂ * (y₀ - y_sh) ^ 2 + k₂' := by
          rw [hgx₀, (hshift y₀).2]
        linarith
      | some i => exact hgr i
    have hInfeasS : ¬ ∃ u ∈ S, fS u < 0 ∧ ∀ o : Option ι, gS o u ≤ 0 := by
      rintro ⟨⟨w, z⟩, ⟨hw_nn, hzΩ⟩, hf, hg⟩
      let yt : ℝ := -realSign e₁ * Real.sqrt w
      have hyt_sq : yt ^ 2 = w := by
        calc yt ^ 2 = (realSign e₁ ^ 2) * (Real.sqrt w ^ 2) := by dsimp [yt]; ring
          _ = w := by rw [realSign_sq, Real.sq_sqrt hw_nn]; ring
      obtain ⟨x, hfx, hgx⟩ := hsurj (yt + y_sh)
      have hsub : (yt + y_sh) - y_sh = yt := add_sub_cancel_right yt y_sh
      rw [(hshift (yt + y_sh)).1, hsub] at hfx
      rw [(hshift (yt + y_sh)).2, hsub, hyt_sq] at hgx
      have he_term : e₁ * yt = -|e₁| * Real.sqrt w := by
        calc e₁ * yt = (-realSign e₁ * e₁) * Real.sqrt w := by dsimp [yt]; ring
          _ = -|e₁| * Real.sqrt w := by rw [neg_realSign_mul_eq_neg_abs]
      rw [he_term] at hfx
      have hf' : quadFun A a p x + q₀ z < 0 := by
        dsimp [fS] at hf
        linarith
      have hg₁' : quadFun B b q x + q₁ z ≤ 0 := by
        have h0 := hg none
        dsimp [gS] at h0
        linarith
      exact hInfeas ⟨x, z, hzΩ, hf', hg₁', fun i ↦ hg (some i)⟩
    obtain ⟨lam, hlam, hdom⟩ := (extended_farkas_lemma_of_mem hS hfS hgS hSlaterS).mp hInfeasS
    refine ⟨lam none, fun i ↦ lam (some i), hlam none, fun i ↦ hlam (some i), fun x z hzΩ ↦ ?_⟩
    obtain ⟨y, hfx, hgx⟩ := hcoord x
    let yt : ℝ := y - y_sh
    have h1 := hdom (yt ^ 2, z) ⟨sq_nonneg yt, hzΩ⟩
    rw [Fintype.sum_option] at h1
    dsimp [fS, gS] at h1 ⊢
    have hsqrt : Real.sqrt (yt ^ 2) = |yt| := Real.sqrt_sq_eq_abs yt
    have hfx_ge : -|e₁| * Real.sqrt (yt ^ 2) + k₁' ≤ quadFun A a p x := by
      rw [hfx, (hshift y).1, hsqrt]
      dsimp [yt]
      have habs : -(|e₁| * |y - y_sh|) ≤ e₁ * (y - y_sh) := by
        rw [← abs_mul]; exact neg_abs_le _
      linarith
    have hgx_eq : quadFun B b q x = -d₂ * yt ^ 2 + k₂' := by
      rw [hgx, (hshift y).2]
    rw [← hgx_eq] at h1
    simp only [quadFun_apply] at *
    linarith

/-- **Unified alternative lemma (U-lemma)**: for real quadratic functions `quadFun A a p` and
`quadFun B b q` on `n → ℝ` and convex functions `q₀, q₁` and `q_rest i` (`i : ι` finite) on a
convex set `Ω ⊆ E` satisfying Slater's strict feasibility condition on `intrinsicInterior ℝ Ω`,
the mixed quadratic-convex inequality system
`z ∈ Ω ∧ quadFun A a p x + q₀ z < 0 ∧ quadFun B b q x + q₁ z ≤ 0 ∧ ∀ i, q_rest i z ≤ 0`
has no solution `(x, z)` if and only if there exist nonnegative multipliers `μ₁ ≥ 0` and
`μ_rest i ≥ 0` such that
`0 ≤ quadFun A a p x + μ₁ * quadFun B b q x + q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z`
for all `x : n → ℝ` and `z ∈ Ω`. -/
theorem u_lemma {n E ι : Type*} [Fintype n]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Fintype ι]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    {Ω : Set E} (hΩ : Convex ℝ Ω)
    {q₀ q₁ : E → ℝ} (hq₀ : ConvexOn ℝ Ω q₀) (hq₁ : ConvexOn ℝ Ω q₁)
    {q_rest : ι → E → ℝ} (hq_rest : ∀ i, ConvexOn ℝ Ω (q_rest i))
    (hSlater : ∃ (x₀ : n → ℝ) (z₀ : E),
      z₀ ∈ intrinsicInterior ℝ Ω ∧
      quadFun B b q x₀ + q₁ z₀ < 0 ∧
      ∀ i, q_rest i z₀ < 0) :
    (¬ ∃ (x : n → ℝ) (z : E),
      z ∈ Ω ∧
      quadFun A a p x + q₀ z < 0 ∧
      quadFun B b q x + q₁ z ≤ 0 ∧
      ∀ i, q_rest i z ≤ 0) ↔
    ∃ (μ₁ : ℝ) (μ_rest : ι → ℝ),
      0 ≤ μ₁ ∧
      (∀ i, 0 ≤ μ_rest i) ∧
      ∀ (x : n → ℝ) (z : E), z ∈ Ω →
        0 ≤ quadFun A a p x + μ₁ * quadFun B b q x +
          q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z := by
  refine ⟨fun hInfeas ↦ ?_, fun ⟨μ₁, μ_rest, hμ₁, hμr, hdom⟩ ⟨x, z, hzΩ, hf, hg₁, hgr⟩ ↦ ?_⟩
  · obtain ⟨x₀, z₀, hz₀_int, hg₁₀, hgr₀⟩ := hSlater
    have hSlater_mem : ∃ (x₀ : n → ℝ) (z₀ : E),
        z₀ ∈ Ω ∧ quadFun B b q x₀ + q₁ z₀ < 0 ∧ ∀ i, q_rest i z₀ < 0 :=
      ⟨x₀, z₀, intrinsicInterior_subset hz₀_int, hg₁₀, hgr₀⟩
    by_cases hconv : Convex ℝ (jointRange (quadFun A a p) (quadFun B b q))
    · exact u_lemma_of_convex_jointRange A B a b p q hΩ hq₀ hq₁ hq_rest hconv hSlater_mem hInfeas
    · have hEqA : quadFun (symmPart A) a p = quadFun A a p := funext (quadFun_symmPart A a p)
      have hEqB : quadFun (symmPart B) b q = quadFun B b q := funext (quadFun_symmPart B b q)
      have hnc_symm :
          ¬ Convex ℝ (jointRange (quadFun (symmPart A) a p) (quadFun (symmPart B) b q)) := by
        rwa [hEqA, hEqB]
      rcases not_convex_jointRange_dichotomy (isSymm_symmPart A) (isSymm_symmPart B)
          a b p q hnc_symm with
        ⟨d₁, d₂, e₁, e₂, k₁, k₂, hd, _, hsurj, hcoord⟩ | hunb
      · simp_rw [hEqA, hEqB] at hsurj hcoord
        exact u_lemma_of_parabolic_normal_form A B a b p q hΩ hq₀ hq₁ hq_rest hd
          hsurj hcoord hSlater_mem hInfeas
      · exfalso
        obtain ⟨x, hfx, hgx⟩ := hunb (-q₀ z₀) (-q₁ z₀)
        rw [hEqA] at hfx
        rw [hEqB] at hgx
        exact hInfeas ⟨x, z₀, intrinsicInterior_subset hz₀_int, by linarith, by linarith,
          fun i ↦ (hgr₀ i).le⟩
  · have h1 : μ₁ * (quadFun B b q x + q₁ z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ₁ hg₁
    have h2 : ∑ i, μ_rest i * q_rest i z ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμr i) (hgr i)
    linarith [hdom x z hzΩ]

/-- Euclidean specialization of `u_lemma` for a convex subset `Ω ⊆ (n → ℝ)`. -/
theorem u_lemma_rn {n ι : Type*} [Fintype n] [Fintype ι]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    {Ω : Set (n → ℝ)} (hΩ : Convex ℝ Ω)
    {q₀ q₁ : (n → ℝ) → ℝ} (hq₀ : ConvexOn ℝ Ω q₀) (hq₁ : ConvexOn ℝ Ω q₁)
    {q_rest : ι → (n → ℝ) → ℝ} (hq_rest : ∀ i, ConvexOn ℝ Ω (q_rest i))
    (hSlater : ∃ (x₀ z₀ : n → ℝ),
      z₀ ∈ intrinsicInterior ℝ Ω ∧
      quadFun B b q x₀ + q₁ z₀ < 0 ∧
      ∀ i, q_rest i z₀ < 0) :
    (¬ ∃ (x z : n → ℝ),
      z ∈ Ω ∧
      quadFun A a p x + q₀ z < 0 ∧
      quadFun B b q x + q₁ z ≤ 0 ∧
      ∀ i, q_rest i z ≤ 0) ↔
    ∃ (μ₁ : ℝ) (μ_rest : ι → ℝ),
      0 ≤ μ₁ ∧
      (∀ i, 0 ≤ μ_rest i) ∧
      ∀ (x z : n → ℝ), z ∈ Ω →
        0 ≤ quadFun A a p x + μ₁ * quadFun B b q x +
          q₀ z + μ₁ * q₁ z + ∑ i, μ_rest i * q_rest i z :=
  u_lemma A B a b p q hΩ hq₀ hq₁ hq_rest hSlater

/-- Single-constraint (`m = 1`) specialization of `u_lemma` with one quadratic-plus-convex
inequality `quadFun B b q x + q₁ z ≤ 0`. -/
theorem u_lemma_one {n E : Type*} [Fintype n]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    {Ω : Set E} (hΩ : Convex ℝ Ω)
    {q₀ q₁ : E → ℝ} (hq₀ : ConvexOn ℝ Ω q₀) (hq₁ : ConvexOn ℝ Ω q₁)
    (hSlater : ∃ (x₀ : n → ℝ) (z₀ : E),
      z₀ ∈ intrinsicInterior ℝ Ω ∧ quadFun B b q x₀ + q₁ z₀ < 0) :
    (¬ ∃ (x : n → ℝ) (z : E),
      z ∈ Ω ∧ quadFun A a p x + q₀ z < 0 ∧ quadFun B b q x + q₁ z ≤ 0) ↔
    ∃ μ₁ : ℝ, 0 ≤ μ₁ ∧
      ∀ (x : n → ℝ) (z : E), z ∈ Ω →
        0 ≤ quadFun A a p x + μ₁ * quadFun B b q x + q₀ z + μ₁ * q₁ z := by
  obtain ⟨x₀, z₀, hz₀, hg₀⟩ := hSlater
  have hiff := u_lemma (ι := Empty) A B a b p q hΩ hq₀ hq₁
    (q_rest := Empty.elim) (fun i ↦ i.elim) ⟨x₀, z₀, hz₀, hg₀, fun i ↦ i.elim⟩
  simp only [IsEmpty.forall_iff, and_true, true_and, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, exists_const] at hiff
  exact hiff

/-! ### Recovery of the Classical S-Lemma and Extended Farkas Lemma -/

/-- **Reduction of U-lemma to the classical $\mathcal{S}$-lemma**: setting `q₀ = 0`, `q₁ = 0`,
`ι = Empty`, and `Ω = Set.Ici 0` in `u_lemma` recovers Yakubovich's inhomogeneous
$\mathcal{S}$-lemma. -/
theorem s_lemma_of_u_lemma {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    (hSlater : ∃ x₀ : n → ℝ, quadFun B b q x₀ < 0) :
    (¬ ∃ x : n → ℝ, quadFun A a p x < 0 ∧ quadFun B b q x ≤ 0) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x : n → ℝ, 0 ≤ quadFun A a p x + μ * quadFun B b q x := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hz₀ : (1 : ℝ) ∈ intrinsicInterior ℝ (Set.Ici (0 : ℝ)) :=
    mem_intrinsicInterior_Ici_zero zero_lt_one
  have hiff := u_lemma_one A B a b p q (convex_Ici 0)
    (convexOn_const 0 (convex_Ici 0)) (convexOn_const 0 (convex_Ici 0))
    ⟨x₀, (1 : ℝ), hz₀, by simpa using hx₀⟩
  simp only [add_zero, mul_zero] at hiff
  refine ⟨fun hInfeas ↦ ?_, fun ⟨μ, hμ, hdom⟩ ⟨x, hfx, hgx⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ, hdom⟩ := hiff.mp fun ⟨x, _, _, hfx, hgx⟩ ↦ hInfeas ⟨x, hfx, hgx⟩
    exact ⟨μ, hμ, fun x ↦ hdom x 1 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)⟩
  · have := mul_nonpos_of_nonneg_of_nonpos hμ hgx
    linarith [hdom x]

/-- **Reduction of U-lemma to the extended Farkas lemma**: setting `A = 0, a = 0, p = 0` and
`B = 0, b = 0, q = -1` in `u_lemma` recovers the extended Farkas lemma for convex inequality
systems on `Ω`. -/
theorem extended_farkas_lemma_of_u_lemma {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Fintype ι] {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℝ}
    (hf : ConvexOn ℝ Ω f) {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (g i))
    (hSlater : ∃ x₀ ∈ intrinsicInterior ℝ Ω, ∀ i, g i x₀ < 0) :
    (¬ ∃ x ∈ Ω, f x < 0 ∧ ∀ i, g i x ≤ 0) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ Ω, 0 ≤ f x + ∑ i, lam i * g i x := by
  obtain ⟨x₀, hx₀, hgx₀⟩ := hSlater
  have hiff := u_lemma (n := Empty) (A := 0) (B := 0) (a := 0) (b := 0) (p := 0) (q := -1)
    hΩ hf (convexOn_const 0 hΩ) hg
    ⟨Empty.elim, x₀, hx₀, by simp, hgx₀⟩
  dsimp only [quadFun_apply] at hiff
  refine ⟨fun hInfeas ↦ ?_, fun ⟨lam, hlam, hdom⟩ ⟨x, hxΩ, hfx, hgx⟩ ↦ ?_⟩
  · have hInfeas' : ¬ ∃ (x : Empty → ℝ) (z : E),
        z ∈ Ω ∧
        (x ⬝ᵥ (0 : Matrix Empty Empty ℝ) *ᵥ x + (0 : Empty → ℝ) ⬝ᵥ x + 0) + f z < 0 ∧
        (x ⬝ᵥ (0 : Matrix Empty Empty ℝ) *ᵥ x + (0 : Empty → ℝ) ⬝ᵥ x + -1) + 0 ≤ 0 ∧
        ∀ i, g i z ≤ 0 := by
      rintro ⟨_, z, hzΩ, hfz, _, hgz⟩
      simp only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, zero_add, add_zero] at hfz
      exact hInfeas ⟨z, hzΩ, hfz, hgz⟩
    obtain ⟨μ₁, lam, hμ₁, hlam, hdom⟩ := hiff.mp hInfeas'
    refine ⟨lam, hlam, fun z hzΩ ↦ ?_⟩
    have h1 := hdom Empty.elim z hzΩ
    simp only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, zero_add, add_zero,
      mul_zero] at h1
    linarith
  · have hsum : ∑ i, lam i * g i x ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hgx i)
    linarith [hdom x hxΩ]

end Papers.arxiv_2109_03001

end
