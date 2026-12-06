module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Slerp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2102_02692.MobiSpace

/-!
# Unique-Geodesic Mobi Spaces, Hyperbolic Space, and Open Hemispheres

This module formalizes the first part of Section 7 of Fatelo and
Martins-Ferreira, *Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`):
- the unified trigonometric/hyperbolic function family `(f, g)` (Equation (38))
  satisfying identities (39)–(43) and its instantiations for
  `(sinh, cosh)`, `(sin, cos)`, and `(id, 1)`;
- Proposition 7.1: any subset `X ⊆ {x ∈ V | ⟨x, x⟩ = -α²}` (`α² ≠ 0`) closed
  under non-negative linear combinations remaining in `{x ∈ V | ⟨x, x⟩ = -α²}` and equipped with
  a unique geodesic distance `θ : X × X → I` satisfying `⟨x, y⟩ = -α² g(θ(x, y))` (Equation (44))
  and `θ(x, y) = 0 ↔ y = x` carries a `unitInterval`-mobi space structure via the generalized
  SLERP formula (Equation (45));
- specializations to one sheet of the two-sheeted hyperbolic `n`-space `Hⁿ` (`HyperbolicSpace n`)
  and to any open hemisphere `Metric.openHemisphere q` of `Sⁿ`, together with the identification
  with `Metric.slerp`.

## Main declarations

- `Papers.arxiv_2102_02692.TrigHyperbolicPair`: unified identities (39)–(43) for Equation (38).
- `Papers.arxiv_2102_02692.trigHyperbolicPair_sinh_cosh`,
  `Papers.arxiv_2102_02692.trigHyperbolicPair_sin_cos`,
  `Papers.arxiv_2102_02692.trigHyperbolicPair_linear`: the three parameter regimes `α = 1`,
  `α = i`, and `α → 0`.
- `Papers.arxiv_2102_02692.slerpMobiOp`,
  `Papers.arxiv_2102_02692.mobiSpaceOfUniqueGeodesic`: Proposition 7.1.
- `Papers.arxiv_2102_02692.lorentzBilin`, `Papers.arxiv_2102_02692.HyperbolicSpace`,
  `Papers.arxiv_2102_02692.mobiSpaceHyperbolic`: `unitInterval`-mobi space structure on `Hⁿ`.
- `Papers.arxiv_2102_02692.mobiSpaceOpenHemisphere`,
  `Papers.arxiv_2102_02692.mobiSpaceOpenHemisphere_q_eq_slerp`: `unitInterval`-mobi space
  structure on `Metric.openHemisphere q` agreeing with `Metric.slerp`.

## Source correspondence

- Equations (38)–(43)
- Proposition 7.1 (Equations (44)–(45))
- Applications to `Hⁿ` and open hemispheres of `Sⁿ` (Section 7)
-/

public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace
open scoped RealInnerProductSpace

section TrigHyperbolicFamily

/-- Unified trigonometric/hyperbolic identities (39)–(43) for the
function family in Equation (38) with parameter square `αSq : ℝ` (`αSq = 1` for
`α = 1`, `αSq = -1` for `α = i`, and `αSq = 0` for `α → 0`). -/
structure TrigHyperbolicPair (αSq : ℝ) (f g : ℝ → ℝ) : Prop where
  norm_sq : ∀ a : ℝ, -αSq * f a ^ 2 + g a ^ 2 = 1
  f_add : ∀ a b : ℝ, f a * g b + f b * g a = f (a + b)
  g_add : ∀ a b : ℝ, αSq * f a * f b + g a * g b = g (a + b)
  f_neg : ∀ a : ℝ, f (-a) = -f a
  g_neg : ∀ a : ℝ, g (-a) = g a
  f_zero : f 0 = 0
  g_zero : g 0 = 1

lemma TrigHyperbolicPair.f_sub {αSq : ℝ} {f g : ℝ → ℝ} (h : TrigHyperbolicPair αSq f g)
    (a b : ℝ) : f (a - b) = f a * g b - f b * g a := by
  have h1 := h.f_add a (-b)
  rw [← sub_eq_add_neg, h.f_neg, h.g_neg] at h1
  linarith

lemma TrigHyperbolicPair.g_sub {αSq : ℝ} {f g : ℝ → ℝ} (h : TrigHyperbolicPair αSq f g)
    (a b : ℝ) : g (a - b) = g a * g b - αSq * f a * f b := by
  have h1 := h.g_add a (-b)
  rw [← sub_eq_add_neg, h.f_neg, h.g_neg] at h1
  linarith

lemma TrigHyperbolicPair.f_two_mul {αSq : ℝ} {f g : ℝ → ℝ} (h : TrigHyperbolicPair αSq f g)
    (a : ℝ) : f (2 * a) = 2 * f a * g a := by
  have h1 := h.f_add a a
  rw [← two_mul a] at h1
  linear_combination -h1

lemma TrigHyperbolicPair.one_add_g_two_mul {αSq : ℝ} {f g : ℝ → ℝ} (h : TrigHyperbolicPair αSq f g)
    (a : ℝ) : 1 + g (2 * a) = 2 * g a ^ 2 := by
  have h1 := h.g_add a a
  have h2 := h.norm_sq a
  rw [← two_mul] at h1
  linarith

/-- Hyperbolic instantiation (`α = 1`, `αSq = 1`): `f = Real.sinh`, `g = Real.cosh`. -/
theorem trigHyperbolicPair_sinh_cosh : TrigHyperbolicPair 1 Real.sinh Real.cosh where
  norm_sq a := by
    have h := Real.cosh_sq_sub_sinh_sq a
    linarith
  f_add a b := by
    rw [Real.sinh_add]
    ring
  g_add a b := by
    rw [Real.cosh_add]
    ring
  f_neg := Real.sinh_neg
  g_neg := Real.cosh_neg
  f_zero := Real.sinh_zero
  g_zero := Real.cosh_zero

/-- Trigonometric instantiation (`α = i`, `αSq = -1`): `f = Real.sin`, `g = Real.cos`. -/
theorem trigHyperbolicPair_sin_cos : TrigHyperbolicPair (-1) Real.sin Real.cos where
  norm_sq a := by
    have h := Real.sin_sq_add_cos_sq a
    linarith
  f_add a b := by
    rw [Real.sin_add]
    ring
  g_add a b := by
    rw [Real.cos_add]
    ring
  f_neg := Real.sin_neg
  g_neg := Real.cos_neg
  f_zero := Real.sin_zero
  g_zero := Real.cos_zero

/-- Euclidean/linear limit instantiation (`α → 0`, `αSq = 0`): `f(a) = a`, `g(a) = 1`. -/
theorem trigHyperbolicPair_linear : TrigHyperbolicPair 0 (fun a ↦ a) (fun _ ↦ 1) where
  norm_sq a := by ring
  f_add a b := by ring
  g_add a b := by ring
  f_neg a := by ring
  g_neg a := rfl
  f_zero := rfl
  g_zero := rfl

end TrigHyperbolicFamily

section PropositionSlerp1

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma slerpMobi_bilin_comb
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {αSq : ℝ} {f g : ℝ → ℝ} (hfg : TrigHyperbolicPair αSq f g)
    {x y : V} (hx : B x x = -αSq) (hy : B y y = -αSq)
    {Ω : ℝ} (hxy : B x y = -αSq * g Ω) (hfΩ : f Ω ≠ 0) (t : ℝ) :
    B ((f (Ω * (1 - t)) / f Ω) • x + (f (Ω * t) / f Ω) • y)
      ((f (Ω * (1 - t)) / f Ω) • x + (f (Ω * t) / f Ω) • y) = -αSq := by
  set c₀ := f (Ω * (1 - t)) / f Ω
  set c₁ := f (Ω * t) / f Ω
  have hbilin : B (c₀ • x + c₁ • y) (c₀ • x + c₁ • y) =
      c₀ ^ 2 * B x x + c₁ ^ 2 * B y y + 2 * c₀ * c₁ * B x y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB y x]
    ring
  rw [hbilin, hx, hy, hxy]
  have hf_sub : f (Ω * (1 - t)) = f Ω * g (Ω * t) - f (Ω * t) * g Ω := by
    rw [show Ω * (1 - t) = Ω - Ω * t by ring]
    exact hfg.f_sub Ω (Ω * t)
  have hnorm_Ω := hfg.norm_sq Ω
  have hnorm_Ωt := hfg.norm_sq (Ω * t)
  dsimp [c₀, c₁]
  field_simp [hfΩ]
  rw [hf_sub]
  linear_combination (-αSq * f Ω ^ 2) * hnorm_Ωt + (αSq * f (Ω * t) ^ 2) * hnorm_Ω

lemma convex_mul_mem_of_zero_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {Ω t : ℝ} (hΩ : Ω ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Ω * t ∈ I := by
  have h := hI h0 hΩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa [smul_eq_mul, mul_comm Ω t] using h

lemma f_div_nonneg_of_continuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hf_cont : ContinuousOn f I)
    (hf_zero : ∀ a ∈ I, f a = 0 ↔ a = 0)
    {Ω : ℝ} (hΩ : Ω ∈ I) (hΩ_ne : Ω ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ f (Ω * t) / f Ω := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [mul_zero, (hf_zero 0 h0).mpr rfl, zero_div]
  · by_contra hneg
    push Not at hneg
    let φ : ℝ → ℝ := fun s ↦ f (Ω * s)
    have hφ_cont : ContinuousOn φ (Set.Icc t 1) :=
      hf_cont.comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs ↦ convex_mul_mem_of_zero_mem hI h0 hΩ ⟨ht_pos.le.trans hs.1, hs.2⟩)
    have hφ_ne : ∀ s ∈ Set.Icc t 1, φ s ≠ 0 := by
      intro s hs hf0
      have hs_pos : 0 < s := ht_pos.trans_le hs.1
      have hmem : Ω * s ∈ I :=
        convex_mul_mem_of_zero_mem hI h0 hΩ ⟨hs_pos.le, hs.2⟩
      exact mul_ne_zero hΩ_ne hs_pos.ne' ((hf_zero (Ω * s) hmem).mp hf0)
    have h1_ne : f Ω ≠ 0 := fun hf0 ↦ hΩ_ne ((hf_zero Ω hΩ).mp hf0)
    rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos
    · have hft_pos : 0 < f (Ω * t) := by
        rcases div_neg_iff.mp hneg with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exfalso; linarith
      have hmem_iv : (0 : ℝ) ∈ Set.Icc (φ 1) (φ t) := by
        dsimp [φ]; rw [mul_one]; exact ⟨h1_neg.le, hft_pos.le⟩
      rcases intermediate_value_Icc' ht.2 hφ_cont hmem_iv with ⟨s, hs, hs0⟩
      exact hφ_ne s hs hs0
    · have hft_neg : f (Ω * t) < 0 := by
        rcases div_neg_iff.mp hneg with ⟨_, h⟩ | ⟨h, _⟩
        · exfalso; linarith
        · exact h
      have hmem_iv : (0 : ℝ) ∈ Set.Icc (φ t) (φ 1) := by
        dsimp [φ]; rw [mul_one]; exact ⟨hft_neg.le, h1_pos.le⟩
      rcases intermediate_value_Icc ht.2 hφ_cont hmem_iv with ⟨s, hs, hs0⟩
      exact hφ_ne s hs hs0

/-- Generalized SLERP ternary operation (Equation (45)) of Proposition 7.1. -/
@[nolint defsWithUnderscore]
noncomputable def slerpMobiOp
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {αSq : ℝ} {f g : ℝ → ℝ} (hfg : TrigHyperbolicPair αSq f g)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_zero : (0 : ℝ) ∈ I)
    (hf_cont : ContinuousOn f I) (hf_zero : ∀ a ∈ I, f a = 0 ↔ a = 0)
    {X : Set V} (hX_norm : ∀ x ∈ X, B x x = -αSq)
    (hX_comb : ∀ x ∈ X, ∀ y ∈ X, ∀ u v : ℝ,
      0 ≤ u → 0 ≤ v → B (u • x + v • y) (u • x + v • y) = -αSq → u • x + v • y ∈ X)
    (θ : X → X → ℝ) (hθ_mem : ∀ x y, θ x y ∈ I)
    (hθ_inner : ∀ x y, B x.1 y.1 = -αSq * g (θ x y))
    (hθ_zero : ∀ x y, θ x y = 0 ↔ y = x)
    (x : X) (t : unitInterval) (y : X) : X :=
  @dite _ (y = x) (Classical.propDecidable _) (fun _ ↦ x) (fun h ↦
    ⟨(f (θ x y * (1 - (t : ℝ))) / f (θ x y)) • x.1 +
        (f (θ x y * (t : ℝ)) / f (θ x y)) • y.1,
      hX_comb x.1 x.2 y.1 y.2 _ _
        (f_div_nonneg_of_continuousOn hI_conv hI_zero hf_cont hf_zero (hθ_mem x y)
          (fun h0 ↦ h ((hθ_zero x y).mp h0)) ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩)
        (f_div_nonneg_of_continuousOn hI_conv hI_zero hf_cont hf_zero (hθ_mem x y)
          (fun h0 ↦ h ((hθ_zero x y).mp h0)) t.2)
        (slerpMobi_bilin_comb B hB hfg (hX_norm x.1 x.2) (hX_norm y.1 y.2) (hθ_inner x y)
          (fun hf0 ↦ h ((hθ_zero x y).mp ((hf_zero _ (hθ_mem x y)).mp hf0))) (t : ℝ))⟩)

/-- Proposition 7.1: under the unique-geodesic hypotheses on `(f, g, I, X, θ)`,
`slerpMobiOp` makes `X` into a `unitInterval`-mobi space. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def mobiSpaceOfUniqueGeodesic
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {αSq : ℝ} (hαSq : αSq ≠ 0) {f g : ℝ → ℝ} (hfg : TrigHyperbolicPair αSq f g)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_zero : (0 : ℝ) ∈ I) (hg_inj : Set.InjOn g I)
    (hf_cont : ContinuousOn f I) (hf_zero : ∀ a ∈ I, f a = 0 ↔ a = 0)
    {X : Set V} (hX_norm : ∀ x ∈ X, B x x = -αSq)
    (hX_comb : ∀ x ∈ X, ∀ y ∈ X, ∀ u v : ℝ,
      0 ≤ u → 0 ≤ v → B (u • x + v • y) (u • x + v • y) = -αSq → u • x + v • y ∈ X)
    (θ : X → X → ℝ) (hθ_mem : ∀ x y, θ x y ∈ I)
    (hθ_inner : ∀ x y, B x.1 y.1 = -αSq * g (θ x y))
    (hθ_zero : ∀ x y, θ x y = 0 ↔ y = x) : MobiSpace unitInterval X where
  q := slerpMobiOp B hB hfg hI_conv hI_zero hf_cont hf_zero hX_norm hX_comb θ hθ_mem hθ_inner
    hθ_zero
  space_0 x y := by
    dsimp [slerpMobiOp]
    split_ifs with h
    · rfl
    · apply Subtype.ext
      have hfΩ : f (θ x y) ≠ 0 :=
        fun hf0 ↦ h ((hθ_zero x y).mp ((hf_zero _ (hθ_mem x y)).mp hf0))
      change (f (θ x y * (1 - (0 : ℝ))) / f (θ x y)) • x.1 +
        (f (θ x y * (0 : ℝ)) / f (θ x y)) • y.1 = x.1
      rw [sub_zero, mul_one, mul_zero, hfg.f_zero, zero_div, div_self hfΩ,
        one_smul, zero_smul, add_zero]
  space_1 x y := by
    dsimp [slerpMobiOp]
    split_ifs with h
    · exact h.symm
    · apply Subtype.ext
      have hfΩ : f (θ x y) ≠ 0 :=
        fun hf0 ↦ h ((hθ_zero x y).mp ((hf_zero _ (hθ_mem x y)).mp hf0))
      change (f (θ x y * (1 - (1 : ℝ))) / f (θ x y)) • x.1 +
        (f (θ x y * (1 : ℝ)) / f (θ x y)) • y.1 = y.1
      rw [sub_self, mul_zero, mul_one, hfg.f_zero, zero_div, div_self hfΩ,
        zero_smul, one_smul, zero_add]
  space_idem x a := by
    dsimp [slerpMobiOp]
    rw [dite_eq_left rfl]
  space_cancel {x y₁ y₂} heq := by
    dsimp [slerpMobiOp] at heq
    by_cases hy₁ : x = y₁
    · subst hy₁
      rw [dite_eq_left rfl] at heq
      by_cases hy₂ : y₂ = x
      · exact hy₂.symm
      · exfalso
        rw [dite_eq_right hy₂] at heq
        set Ω' := θ x y₂
        have hfΩ' : f Ω' ≠ 0 :=
          fun hf0 ↦ hy₂ ((hθ_zero x y₂).mp ((hf_zero _ (hθ_mem x y₂)).mp hf0))
        have hvec := congrArg Subtype.val heq
        dsimp at hvec
        rw [show Ω' * (1 - (1 / 2 : ℝ)) = Ω' / 2 by ring,
          show Ω' * (1 / 2 : ℝ) = Ω' / 2 by ring] at hvec
        have hB_x := congrArg (B x.1) hvec
        simp only [map_add, map_smul, smul_eq_mul] at hB_x
        rw [hX_norm x.1 x.2, hθ_inner x y₂] at hB_x
        have hf_dbl : f Ω' = 2 * f (Ω' / 2) * g (Ω' / 2) := by
          have := hfg.f_two_mul (Ω' / 2)
          rwa [show 2 * (Ω' / 2) = Ω' by ring] at this
        have hg_dbl : 1 + g Ω' = 2 * g (Ω' / 2) ^ 2 := by
          have := hfg.one_add_g_two_mul (Ω' / 2)
          rwa [show 2 * (Ω' / 2) = Ω' by ring] at this
        have hf_half_ne : f (Ω' / 2) ≠ 0 :=
          fun h0 ↦ hfΩ' (by rw [hf_dbl, h0, mul_zero, zero_mul])
        have hg_half_ne : g (Ω' / 2) ≠ 0 :=
          fun hg0 ↦ hfΩ' (by rw [hf_dbl, hg0, mul_zero])
        have hg_half_eq : g (Ω' / 2) = 1 := by
          rw [hf_dbl] at hB_x
          field_simp [hfΩ', hf_half_ne, hg_half_ne] at hB_x
          change -(2 * g (Ω' / 2)) = -1 + -g Ω' at hB_x
          have hquad : g (Ω' / 2) * (g (Ω' / 2) - 1) = 0 := by linarith [hg_dbl]
          rcases mul_eq_zero.mp hquad with hg0 | hsub
          · exact False.elim (hg_half_ne hg0)
          · exact sub_eq_zero.mp hsub
        have hg_Ω' : g Ω' = 1 := by
          rw [hg_half_eq] at hg_dbl
          linarith
        have hΩ'_0 : Ω' = 0 := by
          have hxx_eq : θ x x = 0 := (hθ_zero x x).mpr rfl
          refine hg_inj (hθ_mem x y₂) (hxx_eq ▸ hθ_mem x x) (hg_Ω'.trans ?_)
          have hxx := hθ_inner x x
          rw [hX_norm x.1 x.2, hxx_eq] at hxx
          exact (mul_left_cancel₀ (neg_ne_zero.mpr hαSq) (by linarith)).symm
        exact hy₂ ((hθ_zero x y₂).mp hΩ'_0)
    · have hy₁' : y₁ ≠ x := Ne.symm hy₁
      by_cases hy₂ : x = y₂
      · subst hy₂
        rw [dite_eq_right hy₁', dite_eq_left rfl] at heq
        set Ω := θ x y₁
        have hfΩ : f Ω ≠ 0 :=
          fun hf0 ↦ hy₁' ((hθ_zero x y₁).mp ((hf_zero _ (hθ_mem x y₁)).mp hf0))
        have hvec := congrArg Subtype.val heq
        dsimp at hvec
        rw [show Ω * (1 - (1 / 2 : ℝ)) = Ω / 2 by ring,
          show Ω * (1 / 2 : ℝ) = Ω / 2 by ring] at hvec
        have hB_x := congrArg (B x.1) hvec
        simp only [map_add, map_smul, smul_eq_mul] at hB_x
        rw [hX_norm x.1 x.2, hθ_inner x y₁] at hB_x
        have hf_dbl : f Ω = 2 * f (Ω / 2) * g (Ω / 2) := by
          have := hfg.f_two_mul (Ω / 2)
          rwa [show 2 * (Ω / 2) = Ω by ring] at this
        have hg_dbl : 1 + g Ω = 2 * g (Ω / 2) ^ 2 := by
          have := hfg.one_add_g_two_mul (Ω / 2)
          rwa [show 2 * (Ω / 2) = Ω by ring] at this
        have hf_half_ne : f (Ω / 2) ≠ 0 :=
          fun h0 ↦ hfΩ (by rw [hf_dbl, h0, mul_zero, zero_mul])
        have hg_half_ne : g (Ω / 2) ≠ 0 :=
          fun hg0 ↦ hfΩ (by rw [hf_dbl, hg0, mul_zero])
        have hg_half_eq : g (Ω / 2) = 1 := by
          rw [hf_dbl] at hB_x
          field_simp [hfΩ, hf_half_ne, hg_half_ne] at hB_x
          change -1 + -g Ω = -(2 * g (Ω / 2)) at hB_x
          have hquad : g (Ω / 2) * (g (Ω / 2) - 1) = 0 := by linarith [hg_dbl]
          rcases mul_eq_zero.mp hquad with hg0 | hsub
          · exact False.elim (hg_half_ne hg0)
          · exact sub_eq_zero.mp hsub
        have hg_Ω : g Ω = 1 := by
          rw [hg_half_eq] at hg_dbl
          linarith
        have hΩ_0 : Ω = 0 := by
          have hxx_eq : θ x x = 0 := (hθ_zero x x).mpr rfl
          refine hg_inj (hθ_mem x y₁) (hxx_eq ▸ hθ_mem x x) (hg_Ω.trans ?_)
          have hxx := hθ_inner x x
          rw [hX_norm x.1 x.2, hxx_eq] at hxx
          exact (mul_left_cancel₀ (neg_ne_zero.mpr hαSq) (by linarith)).symm
        exact False.elim (hy₁' ((hθ_zero x y₁).mp hΩ_0))
      · have hy₂' : y₂ ≠ x := Ne.symm hy₂
        rw [dite_eq_right hy₁', dite_eq_right hy₂'] at heq
        set Ω := θ x y₁
        set Ω' := θ x y₂
        have hfΩ : f Ω ≠ 0 :=
          fun hf0 ↦ hy₁' ((hθ_zero x y₁).mp ((hf_zero _ (hθ_mem x y₁)).mp hf0))
        have hfΩ' : f Ω' ≠ 0 :=
          fun hf0 ↦ hy₂' ((hθ_zero x y₂).mp ((hf_zero _ (hθ_mem x y₂)).mp hf0))
        have hvec := congrArg Subtype.val heq
        dsimp at hvec
        rw [show Ω * (1 - (1 / 2 : ℝ)) = Ω / 2 by ring,
          show Ω * (1 / 2 : ℝ) = Ω / 2 by ring,
          show Ω' * (1 - (1 / 2 : ℝ)) = Ω' / 2 by ring,
          show Ω' * (1 / 2 : ℝ) = Ω' / 2 by ring] at hvec
        have hf_dbl : f Ω = 2 * f (Ω / 2) * g (Ω / 2) := by
          have := hfg.f_two_mul (Ω / 2)
          rwa [show 2 * (Ω / 2) = Ω by ring] at this
        have hf_dbl' : f Ω' = 2 * f (Ω' / 2) * g (Ω' / 2) := by
          have := hfg.f_two_mul (Ω' / 2)
          rwa [show 2 * (Ω' / 2) = Ω' by ring] at this
        have hf_half_ne : f (Ω / 2) ≠ 0 :=
          fun h0 ↦ hfΩ (by rw [hf_dbl, h0, mul_zero, zero_mul])
        have hf_half'_ne : f (Ω' / 2) ≠ 0 :=
          fun h0 ↦ hfΩ' (by rw [hf_dbl', h0, mul_zero, zero_mul])
        have hg_half_ne : g (Ω / 2) ≠ 0 :=
          fun hg0 ↦ hfΩ (by rw [hf_dbl, hg0, mul_zero])
        have hg_half'_ne : g (Ω' / 2) ≠ 0 :=
          fun hg0 ↦ hfΩ' (by rw [hf_dbl', hg0, mul_zero])
        have hB_x := congrArg (B x.1) hvec
        simp only [map_add, map_smul, smul_eq_mul] at hB_x
        rw [hX_norm x.1 x.2, hθ_inner x y₁, hθ_inner x y₂] at hB_x
        have hg_dbl : 1 + g Ω = 2 * g (Ω / 2) ^ 2 := by
          have := hfg.one_add_g_two_mul (Ω / 2)
          rwa [show 2 * (Ω / 2) = Ω by ring] at this
        have hg_dbl' : 1 + g Ω' = 2 * g (Ω' / 2) ^ 2 := by
          have := hfg.one_add_g_two_mul (Ω' / 2)
          rwa [show 2 * (Ω' / 2) = Ω' by ring] at this
        have hg_eq : g (Ω / 2) = g (Ω' / 2) := by
          rw [hf_dbl, hf_dbl'] at hB_x
          field_simp [hfΩ, hfΩ', hf_half_ne, hf_half'_ne, hg_half_ne, hg_half'_ne] at hB_x
          change (-1 + -g Ω) * g (Ω' / 2) = g (Ω / 2) * (-1 + -g Ω') at hB_x
          rw [show (-1 : ℝ) + -g Ω = -(1 + g Ω) by ring,
            show (-1 : ℝ) + -g Ω' = -(1 + g Ω') by ring, hg_dbl, hg_dbl'] at hB_x
          have hfac : g (Ω / 2) * g (Ω' / 2) * (g (Ω / 2) - g (Ω' / 2)) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h0 | hdiff
          · rcases mul_eq_zero.mp h0 with h1 | h2
            · exact False.elim (hg_half_ne h1)
            · exact False.elim (hg_half'_ne h2)
          · exact sub_eq_zero.mp hdiff
        have hratio_eq : f (Ω / 2) / f Ω = f (Ω' / 2) / f Ω' := by
          rw [hf_dbl, hf_dbl', hg_eq]
          field_simp [hfΩ, hfΩ', hf_half_ne, hf_half'_ne, hg_half'_ne]
        have hratio_ne : f (Ω' / 2) / f Ω' ≠ 0 :=
          div_ne_zero hf_half'_ne hfΩ'
        change (f (Ω / 2) / f Ω) • x.1 + (f (Ω / 2) / f Ω) • y₁.1 =
          (f (Ω' / 2) / f Ω') • x.1 + (f (Ω' / 2) / f Ω') • y₂.1 at hvec
        rw [hratio_eq, ← smul_add, ← smul_add] at hvec
        have hsum_eq : x.1 + y₁.1 = x.1 + y₂.1 := smul_right_injective V hratio_ne hvec
        exact Subtype.ext (add_left_cancel hsum_eq)
  space_homo x y a b c := by
    set q := slerpMobiOp B hB hfg hI_conv hI_zero hf_cont hf_zero hX_norm hX_comb θ hθ_mem hθ_inner
      hθ_zero
    by_cases hxy : y = x
    · subst hxy
      simp [q, slerpMobiOp]
    · set Ω := θ x y
      have hfΩ : f Ω ≠ 0 :=
        fun hf0 ↦ hxy ((hθ_zero x y).mp ((hf_zero _ (hθ_mem x y)).mp hf0))
      have hqaqc_g : g (θ (q x a y) (q x c y)) = g (Ω * ((c : ℝ) - (a : ℝ))) := by
        have hB_q : B (q x a y).1 (q x c y).1 = -αSq * g (Ω * ((c : ℝ) - (a : ℝ))) := by
          have hqa : (q x a y).1 =
              (f (Ω * (1 - (a : ℝ))) / f Ω) • x.1 + (f (Ω * (a : ℝ)) / f Ω) • y.1 := by
            dsimp [q, slerpMobiOp, Ω]; rw [dite_eq_right hxy]
          have hqc : (q x c y).1 =
              (f (Ω * (1 - (c : ℝ))) / f Ω) • x.1 + (f (Ω * (c : ℝ)) / f Ω) • y.1 := by
            dsimp [q, slerpMobiOp, Ω]; rw [dite_eq_right hxy]
          rw [hqa, hqc]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [hB y.1 x.1, hX_norm x.1 x.2, hX_norm y.1 y.2, hθ_inner x y]
          have hfa : f (Ω * (1 - (a : ℝ))) = f Ω * g (Ω * (a : ℝ)) - f (Ω * (a : ℝ)) * g Ω := by
            rw [show Ω * (1 - (a : ℝ)) = Ω - Ω * (a : ℝ) by ring]
            exact hfg.f_sub Ω (Ω * (a : ℝ))
          have hfc : f (Ω * (1 - (c : ℝ))) = f Ω * g (Ω * (c : ℝ)) - f (Ω * (c : ℝ)) * g Ω := by
            rw [show Ω * (1 - (c : ℝ)) = Ω - Ω * (c : ℝ) by ring]
            exact hfg.f_sub Ω (Ω * (c : ℝ))
          have hg_sub : g (Ω * ((c : ℝ) - (a : ℝ))) =
              g (Ω * (c : ℝ)) * g (Ω * (a : ℝ)) - αSq * f (Ω * (c : ℝ)) * f (Ω * (a : ℝ)) := by
            rw [show Ω * ((c : ℝ) - (a : ℝ)) = Ω * (c : ℝ) - Ω * (a : ℝ) by ring]
            exact hfg.g_sub (Ω * (c : ℝ)) (Ω * (a : ℝ))
          have hnorm_Ω := hfg.norm_sq Ω
          field_simp [hfΩ]
          rw [hfa, hfc, hg_sub]
          linear_combination (f (Ω * (c : ℝ)) * f (Ω * (a : ℝ))) * hnorm_Ω
        have h1 := hθ_inner (q x a y) (q x c y)
        exact mul_left_cancel₀ (neg_ne_zero.mpr hαSq) (h1.symm.trans hB_q)
      have hθ_eq_abs : θ (q x a y) (q x c y) = Ω * |(c : ℝ) - (a : ℝ)| := by
        have habs_mem : |(c : ℝ) - (a : ℝ)| ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [a.2.1, a.2.2, c.2.1, c.2.2]
        have hg_abs : g (Ω * |(c : ℝ) - (a : ℝ)|) = g (Ω * ((c : ℝ) - (a : ℝ))) := by
          rcases le_total (a : ℝ) (c : ℝ) with hac | hca
          · rw [abs_of_nonneg (sub_nonneg.mpr hac)]
          · rw [abs_of_nonpos (sub_nonpos.mpr hca),
              show Ω * -((c : ℝ) - (a : ℝ)) = -(Ω * ((c : ℝ) - (a : ℝ))) by ring, hfg.g_neg]
        exact hg_inj (hθ_mem _ _) (convex_mul_mem_of_zero_mem hI_conv hI_zero (hθ_mem x y) habs_mem)
          (hqaqc_g.trans hg_abs.symm)
      by_cases hca_eq : (c : ℝ) = (a : ℝ)
      · have hqa_eq_qc : q x c y = q x a y := by
          have hc_eq_a : c = a := Subtype.ext hca_eq
          rw [hc_eq_a]
        rw [hqa_eq_qc]
        have hlhs : q (q x a y) b (q x a y) = q x a y := by
          dsimp [q, slerpMobiOp]
          exact dite_eq_left rfl
        have hp_eq : p a b c = a := by
          apply Subtype.ext
          rw [unitInterval_mobiP_val, hca_eq]
          ring
        rw [hlhs, hp_eq]
      · have hne_q : q x c y ≠ q x a y := by
          intro heq_q
          have h0 : θ (q x a y) (q x c y) = 0 := (hθ_zero _ _).mpr heq_q
          rw [hθ_eq_abs, mul_eq_zero, abs_eq_zero, sub_eq_zero] at h0
          rcases h0 with hΩ0 | hca
          · exact hfΩ (hΩ0 ▸ hfg.f_zero)
          · exact hca_eq hca
        have hf_diff_ne : f (Ω * ((c : ℝ) - (a : ℝ))) ≠ 0 := by
          intro hf0
          have h0 : θ (q x a y) (q x c y) = 0 := by
            refine (hf_zero _ (hθ_mem _ _)).mp ?_
            rw [hθ_eq_abs]
            rcases le_total (a : ℝ) (c : ℝ) with hac | hca
            · rwa [abs_of_nonneg (sub_nonneg.mpr hac)]
            · rw [abs_of_nonpos (sub_nonpos.mpr hca),
                show Ω * -((c : ℝ) - (a : ℝ)) = -(Ω * ((c : ℝ) - (a : ℝ))) by ring,
                hfg.f_neg, neg_eq_zero]
              exact hf0
          exact hne_q ((hθ_zero _ _).mp h0)
        have hratio_b :
            f (θ (q x a y) (q x c y) * (b : ℝ)) / f (θ (q x a y) (q x c y)) =
              f (Ω * ((c : ℝ) - (a : ℝ)) * (b : ℝ)) / f (Ω * ((c : ℝ) - (a : ℝ))) := by
          rw [hθ_eq_abs]
          rcases le_total (a : ℝ) (c : ℝ) with hac | hca
          · rw [abs_of_nonneg (sub_nonneg.mpr hac)]
          · rw [abs_of_nonpos (sub_nonpos.mpr hca),
              show Ω * -((c : ℝ) - (a : ℝ)) * (b : ℝ) =
                -(Ω * ((c : ℝ) - (a : ℝ)) * (b : ℝ)) by ring,
              show Ω * -((c : ℝ) - (a : ℝ)) = -(Ω * ((c : ℝ) - (a : ℝ))) by ring,
              hfg.f_neg, hfg.f_neg, neg_div_neg_eq]
        have hratio_1b :
            f (θ (q x a y) (q x c y) * (1 - (b : ℝ))) / f (θ (q x a y) (q x c y)) =
              f (Ω * ((c : ℝ) - (a : ℝ)) * (1 - (b : ℝ))) / f (Ω * ((c : ℝ) - (a : ℝ))) := by
          rw [hθ_eq_abs]
          rcases le_total (a : ℝ) (c : ℝ) with hac | hca
          · rw [abs_of_nonneg (sub_nonneg.mpr hac)]
          · rw [abs_of_nonpos (sub_nonpos.mpr hca),
              show Ω * -((c : ℝ) - (a : ℝ)) * (1 - (b : ℝ)) =
                -(Ω * ((c : ℝ) - (a : ℝ)) * (1 - (b : ℝ))) by ring,
              show Ω * -((c : ℝ) - (a : ℝ)) = -(Ω * ((c : ℝ) - (a : ℝ))) by ring,
              hfg.f_neg, hfg.f_neg, neg_div_neg_eq]
        apply Subtype.ext
        have hlhs : (q (q x a y) b (q x c y)).1 =
            (f (θ (q x a y) (q x c y) * (1 - (b : ℝ))) / f (θ (q x a y) (q x c y))) • (q x a y).1 +
              (f (θ (q x a y) (q x c y) * (b : ℝ)) / f (θ (q x a y) (q x c y))) • (q x c y).1 := by
          change (slerpMobiOp B hB hfg hI_conv hI_zero hf_cont hf_zero hX_norm hX_comb θ hθ_mem
            hθ_inner hθ_zero (q x a y) b (q x c y)).1 = _
          rw [slerpMobiOp, dite_eq_right hne_q]
        have hrhs : (q x (p a b c) y).1 =
            (f (Ω * (1 - ((p a b c : unitInterval) : ℝ))) / f Ω) • x.1 +
              (f (Ω * ((p a b c : unitInterval) : ℝ)) / f Ω) • y.1 := by
          dsimp [q, Ω]; rw [slerpMobiOp, dite_eq_right hxy]; rfl
        have hqa : (q x a y).1 =
            (f (Ω * (1 - (a : ℝ))) / f Ω) • x.1 + (f (Ω * (a : ℝ)) / f Ω) • y.1 := by
          dsimp [q, Ω]; rw [slerpMobiOp, dite_eq_right hxy]
        have hqc : (q x c y).1 =
            (f (Ω * (1 - (c : ℝ))) / f Ω) • x.1 + (f (Ω * (c : ℝ)) / f Ω) • y.1 := by
          dsimp [q, Ω]; rw [slerpMobiOp, dite_eq_right hxy]
        rw [hlhs, hrhs, hratio_1b, hratio_b, hqa, hqc, unitInterval_mobiP_val]
        simp only [smul_add, smul_smul]
        rw [add_add_add_comm, ← add_smul, ← add_smul]
        set d := (c : ℝ) - (a : ℝ)
        have hx_coeff :
            (f (Ω * d * (1 - (b : ℝ))) / f (Ω * d)) * (f (Ω * (1 - (a : ℝ))) / f Ω) +
              (f (Ω * d * (b : ℝ)) / f (Ω * d)) * (f (Ω * (1 - (c : ℝ))) / f Ω) =
            f (Ω * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)))) / f Ω := by
          have hf1 : f (Ω * d * (1 - (b : ℝ))) =
              f (Ω * d) * g (Ω * d * (b : ℝ)) - f (Ω * d * (b : ℝ)) * g (Ω * d) := by
            rw [show Ω * d * (1 - (b : ℝ)) = Ω * d - Ω * d * (b : ℝ) by ring]
            exact hfg.f_sub (Ω * d) (Ω * d * (b : ℝ))
          have hf2 : f (Ω * (1 - (c : ℝ))) =
              f (Ω * (1 - (a : ℝ))) * g (Ω * d) - f (Ω * d) * g (Ω * (1 - (a : ℝ))) := by
            rw [show Ω * (1 - (c : ℝ)) = Ω * (1 - (a : ℝ)) - Ω * d by dsimp [d]; ring]
            exact hfg.f_sub (Ω * (1 - (a : ℝ))) (Ω * d)
          have hf3 : f (Ω * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)))) =
              f (Ω * (1 - (a : ℝ))) * g (Ω * d * (b : ℝ)) -
                f (Ω * d * (b : ℝ)) * g (Ω * (1 - (a : ℝ))) := by
            rw [show Ω * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) =
              Ω * (1 - (a : ℝ)) - Ω * d * (b : ℝ) by dsimp [d]; ring]
            exact hfg.f_sub (Ω * (1 - (a : ℝ))) (Ω * d * (b : ℝ))
          field_simp [hf_diff_ne, hfΩ]
          rw [hf1, hf2, hf3]
          ring
        have hy_coeff :
            (f (Ω * d * (1 - (b : ℝ))) / f (Ω * d)) * (f (Ω * (a : ℝ)) / f Ω) +
              (f (Ω * d * (b : ℝ)) / f (Ω * d)) * (f (Ω * (c : ℝ)) / f Ω) =
            f (Ω * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) / f Ω := by
          have hf1 : f (Ω * d * (1 - (b : ℝ))) =
              f (Ω * d) * g (Ω * d * (b : ℝ)) - f (Ω * d * (b : ℝ)) * g (Ω * d) := by
            rw [show Ω * d * (1 - (b : ℝ)) = Ω * d - Ω * d * (b : ℝ) by ring]
            exact hfg.f_sub (Ω * d) (Ω * d * (b : ℝ))
          have hf2 : f (Ω * (c : ℝ)) =
              f (Ω * (a : ℝ)) * g (Ω * d) + f (Ω * d) * g (Ω * (a : ℝ)) := by
            rw [show Ω * (c : ℝ) = Ω * (a : ℝ) + Ω * d by dsimp [d]; ring]
            exact (hfg.f_add (Ω * (a : ℝ)) (Ω * d)).symm
          have hf3 : f (Ω * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) =
              f (Ω * (a : ℝ)) * g (Ω * d * (b : ℝ)) +
                f (Ω * d * (b : ℝ)) * g (Ω * (a : ℝ)) := by
            rw [show Ω * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) =
              Ω * (a : ℝ) + Ω * d * (b : ℝ) by dsimp [d]; ring]
            exact (hfg.f_add (Ω * (a : ℝ)) (Ω * d * (b : ℝ))).symm
          field_simp [hf_diff_ne, hfΩ]
          rw [hf1, hf2, hf3]
          ring
        rw [hx_coeff, hy_coeff]

end PropositionSlerp1

section HyperbolicAndHemisphere

/-- Lorentzian bilinear form `⟨x, y⟩_L = -x₀ y₀ + ∑ᵢ x_{i+1} y_{i+1}` on
`EuclideanSpace ℝ (Fin (n + 1))` (Section 7). -/
@[nolint defsWithUnderscore]
noncomputable def lorentzBilin {n : ℕ} :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ -(x 0 * y 0) + ∑ i : Fin n, x i.succ * y i.succ)
    (fun x₁ x₂ y ↦ by
      simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
      ring)

lemma lorentzBilin_symm {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzBilin x y = lorentzBilin y x := by
  dsimp [lorentzBilin]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Upper sheet of the two-sheeted hyperbolic `n`-space
`Hⁿ = {x ∈ ℝ^{n+1} | ⟨x, x⟩_L = -1, x₀ > 0}` (Section 7). -/
@[nolint defsWithUnderscore]
abbrev HyperbolicSpace (n : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin (n + 1)) // lorentzBilin x x = -1 ∧ 0 < x 0}

lemma lorentzBilin_hyperbolic_le_neg_one {n : ℕ} (x y : HyperbolicSpace n) :
    1 ≤ -lorentzBilin x.1 y.1 := by
  have hx0 : x.1 0 ^ 2 = 1 + ∑ i : Fin n, x.1 i.succ ^ 2 := by
    have h := x.2.1
    dsimp [lorentzBilin] at h
    simp only [← sq] at h
    linear_combination -h
  have hy0 : y.1 0 ^ 2 = 1 + ∑ i : Fin n, y.1 i.succ ^ 2 := by
    have h := y.2.1
    dsimp [lorentzBilin] at h
    simp only [← sq] at h
    linear_combination -h
  have hcs : (∑ i : Fin n, x.1 i.succ * y.1 i.succ) ^ 2 ≤
      (∑ i : Fin n, x.1 i.succ ^ 2) * (∑ i : Fin n, y.1 i.succ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ x.1 i.succ) (fun i : Fin n ↦ y.1 i.succ)
  have hprod_lt : (∑ i : Fin n, x.1 i.succ * y.1 i.succ) ^ 2 < (x.1 0 * y.1 0) ^ 2 := by
    have hx_nn : 0 ≤ ∑ i : Fin n, x.1 i.succ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hy_nn : 0 ≤ ∑ i : Fin n, y.1 i.succ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hxy_pos : 0 < x.1 0 * y.1 0 := mul_pos x.2.2 y.2.2
  have habs_lt : |∑ i : Fin n, x.1 i.succ * y.1 i.succ| < x.1 0 * y.1 0 :=
    abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hle_diff : (1 : ℝ) ≤ (x.1 0 * y.1 0 - ∑ i : Fin n, x.1 i.succ * y.1 i.succ) ^ 2 := by
    have h1 : (x.1 0 * y.1 0) ^ 2 - (∑ i : Fin n, x.1 i.succ * y.1 i.succ) ^ 2 ≥
        1 + ∑ i : Fin n, x.1 i.succ ^ 2 + ∑ i : Fin n, y.1 i.succ ^ 2 := by
      nlinarith
    have h2 : (∑ i : Fin n, (x.1 i.succ - y.1 i.succ) ^ 2) ≥ 0 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_id : ∑ i : Fin n, (x.1 i.succ - y.1 i.succ) ^ 2 =
        ∑ i : Fin n, x.1 i.succ ^ 2 + ∑ i : Fin n, y.1 i.succ ^ 2 -
          2 * ∑ i : Fin n, x.1 i.succ * y.1 i.succ := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      ring
    have hdiff_pos : 0 ≤ x.1 0 * y.1 0 - ∑ i : Fin n, x.1 i.succ * y.1 i.succ := by
      linarith [(abs_lt.mp habs_lt).2]
    nlinarith [sq_nonneg (x.1 0 - y.1 0)]
  have hdiff_nonneg : 0 ≤ x.1 0 * y.1 0 - ∑ i : Fin n, x.1 i.succ * y.1 i.succ := by
    linarith [(abs_lt.mp habs_lt).2]
  have hge1 : 1 ≤ x.1 0 * y.1 0 - ∑ i : Fin n, x.1 i.succ * y.1 i.succ := by
    nlinarith
  dsimp [lorentzBilin]
  linarith

lemma lorentzBilin_hyperbolic_eq_neg_one_iff {n : ℕ} (x y : HyperbolicSpace n) :
    -lorentzBilin x.1 y.1 = 1 ↔ y = x := by
  constructor
  · intro heq
    have hx0 : x.1 0 ^ 2 = 1 + ∑ i : Fin n, x.1 i.succ ^ 2 := by
      have h := x.2.1; dsimp [lorentzBilin] at h; simp only [← sq] at h; linear_combination -h
    have hy0 : y.1 0 ^ 2 = 1 + ∑ i : Fin n, y.1 i.succ ^ 2 := by
      have h := y.2.1; dsimp [lorentzBilin] at h; simp only [← sq] at h; linear_combination -h
    have hxy : x.1 0 * y.1 0 - ∑ i : Fin n, x.1 i.succ * y.1 i.succ = 1 := by
      dsimp [lorentzBilin] at heq; linarith
    have hdiff_sq : (x.1 0 - y.1 0) ^ 2 - ∑ i : Fin n, (x.1 i.succ - y.1 i.succ) ^ 2 = 0 := by
      have hsum_id : ∑ i : Fin n, (x.1 i.succ - y.1 i.succ) ^ 2 =
          ∑ i : Fin n, x.1 i.succ ^ 2 + ∑ i : Fin n, y.1 i.succ ^ 2 -
            2 * ∑ i : Fin n, x.1 i.succ * y.1 i.succ := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum]
        ring
      linarith
    have hcs : (∑ i : Fin n, x.1 i.succ * y.1 i.succ) ^ 2 ≤
        (∑ i : Fin n, x.1 i.succ ^ 2) * (∑ i : Fin n, y.1 i.succ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin n ↦ x.1 i.succ) (fun i : Fin n ↦ y.1 i.succ)
    have h_eq0 : x.1 0 = y.1 0 := by
      have hsq_le : (x.1 0 - y.1 0) ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
    have hsum_zero : ∑ i : Fin n, (x.1 i.succ - y.1 i.succ) ^ 2 = 0 := by
      rw [h_eq0, sub_self, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hdiff_sq
      exact hdiff_sq
    have hcoord_eq : ∀ i : Fin (n + 1), y.1 i = x.1 i := by
      intro i
      refine Fin.cases h_eq0.symm (fun j ↦ ?_) i
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ sq_nonneg (x.1 k.succ - y.1 k.succ))).mp hsum_zero j (Finset.mem_univ j)
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm
    apply Subtype.ext
    ext i
    exact hcoord_eq i
  · rintro rfl
    have h := y.2.1
    linarith

lemma cosh_injOn_Ici : Set.InjOn Real.cosh (Set.Ici (0 : ℝ)) :=
  fun _ ha _ hb hab ↦ by rw [← Real.arcosh_cosh ha, ← Real.arcosh_cosh hb, hab]

/-- Hyperbolic `n`-space `Hⁿ` is a `unitInterval`-mobi space via Proposition 7.1 with
`f = Real.sinh`, `g = Real.cosh`, and `θ(x, y) = Real.arcosh (-⟨x, y⟩_L)` (Section 7). -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def mobiSpaceHyperbolic (n : ℕ) : MobiSpace unitInterval (HyperbolicSpace n) :=
  mobiSpaceOfUniqueGeodesic
    (X := {x : EuclideanSpace ℝ (Fin (n + 1)) | lorentzBilin x x = -1 ∧ 0 < x 0})
    lorentzBilin lorentzBilin_symm one_ne_zero
    trigHyperbolicPair_sinh_cosh (convex_Ici (0 : ℝ)) le_rfl cosh_injOn_Ici
    Real.continuous_sinh.continuousOn
    (fun a _ ↦ Real.sinh_eq_zero)
    (fun _ hx ↦ hx.1)
    (fun x hx y hy u v hu hv huv ↦ by
      refine ⟨huv, ?_⟩
      have h0_ne : (u • x + v • y) 0 ≠ 0 := by
        intro h0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        have hbilin : lorentzBilin (u • x + v • y) (u • x + v • y) =
            ∑ i : Fin n, (u • x + v • y) i.succ ^ 2 := by
          dsimp [lorentzBilin]
          rw [h0]
          simp [sq]
        have hnonneg : 0 ≤ ∑ i : Fin n, (u • x + v • y) i.succ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        linarith
      have h0_nonneg : 0 ≤ (u • x + v • y) 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hu hx.2.le) (mul_nonneg hv hy.2.le)
      exact lt_of_le_of_ne h0_nonneg h0_ne.symm)
    (fun x y ↦ Real.arcosh (-lorentzBilin x.1 y.1))
    (fun x y ↦ Real.arcosh_nonneg (lorentzBilin_hyperbolic_le_neg_one x y))
    (fun x y ↦ by
      rw [Real.cosh_arcosh (lorentzBilin_hyperbolic_le_neg_one x y)]
      ring)
    (fun x y ↦ by
      rw [Real.arcosh_eq_zero_iff (lorentzBilin_hyperbolic_le_neg_one x y)]
      exact lorentzBilin_hyperbolic_eq_neg_one_iff x y)

/-- The real inner product on `E` packaged as a symmetric bilinear map `E →ₗ[ℝ] E →ₗ[ℝ] ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def innerBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : E ↦ ⟪x, y⟫)
    (fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y)
    (fun c x y ↦ real_inner_smul_left x y c)
    (fun x y₁ y₂ ↦ inner_add_right x y₁ y₂)
    (fun c x y ↦ real_inner_smul_right x y c)

lemma openHemisphere_ne_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q₀ : E} (x y : Metric.openHemisphere q₀) : x.1 ≠ -y.1 := by
  intro h
  have hx : 0 < ⟪(x.1 : E), q₀⟫ := Metric.mem_openHemisphere.mp x.2
  have hy : 0 < ⟪(y.1 : E), q₀⟫ := Metric.mem_openHemisphere.mp y.2
  have hneg : (x.1 : E) = -(y.1 : E) := by simpa using congrArg Subtype.val h
  rw [hneg, inner_neg_left] at hx
  linarith

/-- Ambient-space subtype of the open hemisphere `{x : E | ‖x‖ = 1 ∧ 0 < ⟪x, q₀⟫}`. -/
@[nolint defsWithUnderscore]
abbrev OpenHemisphereAmbient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q₀ : E) : Set E :=
  {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, q₀⟫}

/-- Equivalence between `Metric.openHemisphere q₀` and `OpenHemisphereAmbient q₀`. -/
@[nolint defsWithUnderscore]
def openHemisphereAmbientEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q₀ : E) : Metric.openHemisphere q₀ ≃ OpenHemisphereAmbient q₀ where
  toFun x := ⟨x.1.1, norm_eq_of_mem_sphere x.1, Metric.mem_openHemisphere.mp x.2⟩
  invFun x := ⟨⟨x.1, mem_sphere_zero_iff_norm.mpr x.2.1⟩, Metric.mem_openHemisphere.mpr x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Any open hemisphere `Metric.openHemisphere q₀` of the unit sphere `Sⁿ` is a
`unitInterval`-mobi space via Proposition 7.1 with `f = Real.sin`, `g = Real.cos`, and
`θ(x, y) = Real.arccos ⟪x, y⟫` (Section 7). -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def mobiSpaceOpenHemisphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q₀ : E) : MobiSpace unitInterval (Metric.openHemisphere q₀) :=
  let e := openHemisphereAmbientEquiv q₀
  let instAmbient : MobiSpace unitInterval (OpenHemisphereAmbient q₀) :=
    mobiSpaceOfUniqueGeodesic (innerBilin E) (fun x y ↦ real_inner_comm y x)
      (by norm_num : (-1 : ℝ) ≠ 0)
      trigHyperbolicPair_sin_cos
      (convex_Ico 0 Real.pi) ⟨le_rfl, Real.pi_pos⟩
      (Real.injOn_cos.mono Set.Ico_subset_Icc_self)
      Real.continuous_sin.continuousOn
      (fun a ha ↦ ⟨fun hsin ↦ by
        rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
        · rfl
        · exfalso
          exact (Real.sin_pos_of_pos_of_lt_pi ha_pos ha.2).ne' hsin,
        fun h0 ↦ by rw [h0, Real.sin_zero]⟩)
      (fun x hx ↦ by
        change ⟪x, x⟫ = -(-1 : ℝ)
        rw [real_inner_self_eq_norm_sq, hx.1]
        norm_num)
      (fun x hx y hy u v hu hv huv ↦ by
        have hnorm_sq : ‖u • x + v • y‖ ^ 2 = 1 := by
          have h1 : ⟪u • x + v • y, u • x + v • y⟫ = 1 := by
            change innerBilin E (u • x + v • y) (u • x + v • y) = 1
            linarith
          rwa [real_inner_self_eq_norm_sq] at h1
        have hnorm1 : ‖u • x + v • y‖ = 1 :=
          (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)
        refine ⟨hnorm1, ?_⟩
        have hne0 : u • x + v • y ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hnorm1
          exact zero_ne_one hnorm1
        have hpos_uv : 0 < u ∨ 0 < v := by
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · rcases eq_or_lt_of_le hv with rfl | hv_pos
            · exfalso; apply hne0; simp
            · exact Or.inr hv_pos
          · exact Or.inl hu_pos
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases hpos_uv with hu_pos | hv_pos
        · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx.2) (mul_nonneg hv hy.2.le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.2.le) (mul_pos hv_pos hy.2))
      (fun x y ↦ Real.arccos ⟪(e.symm x).1.1, (e.symm y).1.1⟫)
      (fun x y ↦ Metric.arccos_inner_mem_Ico_of_ne_neg
        (openHemisphere_ne_neg (e.symm x) (e.symm y)))
      (fun x y ↦ by
        have hmem := Metric.inner_unitSphere_mem_Icc (e.symm x).1 (e.symm y).1
        change ⟪x.1, y.1⟫ = -(-1 : ℝ) * Real.cos (Real.arccos ⟪(e.symm x).1.1, (e.symm y).1.1⟫)
        rw [Real.cos_arccos hmem.1 hmem.2]
        change ⟪x.1, y.1⟫ = -(-1 : ℝ) * ⟪x.1, y.1⟫
        ring)
      (fun x y ↦ by
        rw [Metric.arccos_inner_eq_zero_iff, ← Subtype.ext_iff,
          e.symm.injective.eq_iff, eq_comm])
  { q := fun x a y ↦ e.symm (instAmbient.q (e x) a (e y))
    space_0 := fun x y ↦ by
      have h := instAmbient.space_0 (e x) (e y)
      exact e.injective (by simp [h])
    space_1 := fun x y ↦ by
      have h := instAmbient.space_1 (e x) (e y)
      exact e.injective (by simp [h])
    space_idem := fun x a ↦ by
      apply e.injective
      simp only [Equiv.apply_symm_apply]
      exact instAmbient.space_idem (e x) a
    space_cancel := fun {x y₁ y₂} h ↦ by
      have h' := congrArg e h
      simp only [Equiv.apply_symm_apply] at h'
      exact e.injective (instAmbient.space_cancel h')
    space_homo := fun x y a b c ↦ by
      apply e.injective
      simp only [Equiv.apply_symm_apply]
      exact instAmbient.space_homo (e x) (e y) a b c }

/-- On `Metric.openHemisphere q₀`, `mobiSpaceOpenHemisphere` agrees with `Metric.slerp`
(Section 7). -/
theorem mobiSpaceOpenHemisphere_q_eq_slerp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q₀ : E) (x y : Metric.openHemisphere q₀) (t : unitInterval) :
    ((mobiSpaceOpenHemisphere q₀).q x t y : Metric.sphere (0 : E) 1) =
      Metric.slerp x.1 y.1 (t : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    rw [Metric.slerp_self]
    exact congrArg Subtype.val ((mobiSpaceOpenHemisphere q₀).space_idem x t)
  · apply Subtype.ext
    have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    rw [Metric.coe_slerp_of_ne_of_ne_neg hxy1 (openHemisphere_ne_neg x y)]
    have hne' : openHemisphereAmbientEquiv q₀ y ≠ openHemisphereAmbientEquiv q₀ x := by
      intro h
      apply hxy1
      exact Subtype.ext (congrArg (Subtype.val : OpenHemisphereAmbient q₀ → E) h).symm
    change ((@dite _ (openHemisphereAmbientEquiv q₀ y = openHemisphereAmbientEquiv q₀ x)
      (Classical.propDecidable _) (fun _ ↦ openHemisphereAmbientEquiv q₀ x) (fun _ ↦
        ⟨(Real.sin (Real.arccos ⟪(x.1 : E), (y.1 : E)⟫ * (1 - (t : ℝ))) /
            Real.sin (Real.arccos ⟪(x.1 : E), (y.1 : E)⟫)) • (x.1 : E) +
          (Real.sin (Real.arccos ⟪(x.1 : E), (y.1 : E)⟫ * (t : ℝ)) /
            Real.sin (Real.arccos ⟪(x.1 : E), (y.1 : E)⟫)) • (y.1 : E), _⟩)).1 : E) = _
    rw [dite_eq_right hne']
    dsimp only
    rw [mul_comm (Real.arccos _) (1 - (t : ℝ)), mul_comm (Real.arccos _) (t : ℝ)]

end HyperbolicAndHemisphere

end Papers.arxiv_2102_02692

end
