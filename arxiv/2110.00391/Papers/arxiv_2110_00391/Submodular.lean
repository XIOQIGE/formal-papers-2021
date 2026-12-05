module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Kim Thang, Christoph Durr, "Online
   Primal-Dual Algorithms with Predictions for Packing Problems", arXiv:2110.00391,
   https://arxiv.org/abs/2110.00391. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Papers.arxiv_2110_00391.Defs
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear and Submodular Smoothness and Scaling Bounds

Formalization of the linear-objective identities (`main.tex:270-272, 773-775`),
Lemma 4 (`lem:sub-max-locally-smooth`, `main.tex:790-815`), gradient anti-monotonicity
(`main.tex:786-788`), and the submodular scaling bound `r(η) ≥ 1 / (1 + η) ≥ 1 - η`
(`main.tex:832-858`) from Nguyen Kim Thang and Christoph Durr, *Online Primal-Dual Algorithms with
Predictions for Packing Problems* (`arXiv:2110.00391`).

## Main results

* `isSubmodular_iff_tauCeti`: equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
  and `TauCeti.IsSubmodular` on `Finset E`.
* `multilinearExt_modularSum`, `isLocallySmooth_modularSum`, `scalingRatio_modularSum`: linear
  objective multilinear extension, `(1, 1)`-local smoothness, and exact scaling ratio `1 / (1 + η)`.
* `isLocallySmooth_of_monotone_submodular` (**Lemma 4**, `lem:sub-max-locally-smooth`): the
  multilinear extension of any non-negative monotone submodular function is `(1, 1)`-locally-smooth.
* `partialDeriv_multilinearExt_antitone_of_submodular`: coordinatewise anti-monotonicity of the
  gradient of a monotone submodular multilinear extension.
* `multilinearExt_div_one_add_ge_of_submodular`, `one_sub_le_scalingRatio_of_submodular`:
  concavity-along-rays bound `F(u / (1 + η)) ≥ (1 / (1 + η)) * F(u) ≥ (1 - η) * F(u)` and
  `r(η) ≥ 1 - η`.
-/

public section

namespace Papers.arxiv_2110_00391

section SubmodularBridge

/-- Equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `TauCeti.IsSubmodular`
on `Finset E`. -/
theorem isSubmodular_iff_tauCeti {E : Type*} [DecidableEq E] (f : Finset E → ℝ) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular f ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  rfl

end SubmodularBridge

section LinearObjectives

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For a linear (modular) set function `f(S) = ∑ e ∈ S, w e`, the multilinear extension equals
`∑ e, w e * x e` (`main.tex:272`). -/
theorem multilinearExt_modularSum (w : E → ℝ) (x : E → ℝ) :
    multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w) x = ∑ e : E, w e * x e := by
  rw [multilinearExt_eq_sum]
  calc ∑ S : Finset E, prodDist x S * ∑ e ∈ S, w e
      = ∑ S : Finset E, ∑ e ∈ S, prodDist x S * w e :=
        Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum S w (prodDist x S)
    _ = ∑ S : Finset E, ∑ e : E, if e ∈ S then prodDist x S * w e else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.sum_filter]; simp
    _ = ∑ e : E, ∑ S : Finset E, if e ∈ S then prodDist x S * w e else 0 := Finset.sum_comm
    _ = ∑ e : E, (∑ S : Finset E with e ∈ S, prodDist x S) * w e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ e : E, w e * x e := by
        refine Finset.sum_congr rfl fun e _ ↦ by rw [sum_prodDist_mem_eq, mul_comm]

/-- Partial derivative of the multilinear extension of `modularSum w` is constantly `w e`. -/
theorem partialDeriv_multilinearExt_modularSum (w : E → ℝ) (x : E → ℝ) (e : E) :
    partialDeriv (multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w)) x e = w e := by
  rw [partialDeriv_multilinearExt, multilinearExt_modularSum, multilinearExt_modularSum,
    ← Finset.sum_sub_distrib]
  have hsingle : ∀ e' : E,
      w e' * Function.update x e 1 e' - w e' * Function.update x e 0 e' =
        if e' = e then w e else 0 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  simp [hsingle]

/-- A non-negative linear function has a `(1, 0)`-locally-smooth multilinear extension. -/
theorem isLocallySmooth_modularSum_zero {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsLocallySmooth (multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w)) 1 0 := by
  refine ⟨by norm_num, le_rfl, differentiable_multilinearExt _, ?_, ?_⟩
  · intro x hx
    rw [multilinearExt_modularSum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (hx e).1
  · intro S x _
    simp only [one_mul, zero_mul, sub_zero, multilinearExt_indicatorVec,
      Cslib.Algorithms.Lean.Submodular.modularSum, partialDeriv_multilinearExt_modularSum, le_refl]

/-- A non-negative linear function has a `(1, 1)`-locally-smooth multilinear extension
(`main.tex:239, 270-271, 774-775`). -/
theorem isLocallySmooth_modularSum {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsLocallySmooth (multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w)) 1 1 := by
  have h0 := isLocallySmooth_modularSum_zero hw
  refine ⟨by norm_num, by norm_num, h0.differentiable, h0.nonneg, fun S x hx ↦ ?_⟩
  have hnn : 0 ≤ multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w) x :=
    h0.nonneg x hx
  have hineq := h0.smooth_ineq S x hx
  linarith

/-- Scaling linearity of a linear multilinear extension (`main.tex:775`). -/
theorem multilinearExt_modularSum_scale (w : E → ℝ) (u : E → ℝ) (η : ℝ) :
    multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w) (fun e ↦ u e / (1 + η)) =
      (1 / (1 + η)) * multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w) u := by
  rw [multilinearExt_modularSum, multilinearExt_modularSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Exact scaling ratio `r(η) = 1 / (1 + η)` for any non-zero non-negative linear objective
(`main.tex:271, 775`). -/
theorem scalingRatio_modularSum {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hpos : ∃ e, 0 < w e)
    {η : ℝ} (hη : 0 < η) :
    scalingRatio (multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w)) η =
      1 / (1 + η) := by
  obtain ⟨e₀, he₀⟩ := hpos
  have hFpos : 0 < multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w)
      (indicatorVec {e₀}) := by
    rw [multilinearExt_indicatorVec, Cslib.Algorithms.Lean.Submodular.modularSum,
      Finset.sum_singleton]
    exact he₀
  refine le_antisymm ?_ ?_
  · have hle := scalingRatio_le
      (F := multilinearExt (Cslib.Algorithms.Lean.Submodular.modularSum w))
      (fun u hu ↦ by
        rw [multilinearExt_modularSum]
        exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (hu e).1)
      hη (indicatorVec_mem_Icc {e₀}) hFpos
    rw [multilinearExt_modularSum_scale, mul_div_cancel_right₀ _ hFpos.ne'] at hle
    exact hle
  · refine le_scalingRatio ⟨indicatorVec {e₀}, indicatorVec_mem_Icc {e₀}, hFpos⟩ ?_
    intro u _ huF
    rw [multilinearExt_modularSum_scale, mul_div_cancel_right₀ _ huF.ne']

end LinearObjectives

section SubmodularObjectives

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Lemma 4** (`lem:sub-max-locally-smooth`, `main.tex:790-815`): the multilinear extension `F`
of any non-negative monotone submodular function `f` is `(1, 1)`-locally-smooth. -/
theorem isLocallySmooth_of_monotone_submodular {f : Finset E → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f) :
    IsLocallySmooth (multilinearExt f) 1 1 := by
  refine ⟨by norm_num, by norm_num, differentiable_multilinearExt f,
    fun x hx ↦ multilinearExt_nonneg hf0 hx, ?_⟩
  intro S x hx
  have h1 : ∑ e ∈ S, (1 - x e) * partialDeriv (multilinearExt f) x e ≤
      ∑ e ∈ S, partialDeriv (multilinearExt f) x e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hpd : 0 ≤ partialDeriv (multilinearExt f) x e :=
      partialDeriv_multilinearExt_nonneg hmono hx e
    have h1x : 1 - x e ≤ 1 := by linarith [(hx e).1]
    nlinarith
  have h2 : ∑ e ∈ S, (1 - x e) * partialDeriv (multilinearExt f) x e =
      ∑ R : Finset E, prodDist x R *
        ∑ e ∈ S, Cslib.Algorithms.Lean.Submodular.marginalGain f R e := by
    calc ∑ e ∈ S, (1 - x e) * partialDeriv (multilinearExt f) x e
        = ∑ e ∈ S, ∑ R : Finset E, prodDist x R * (f (insert e R) - f R) :=
          Finset.sum_congr rfl fun e _ ↦ one_sub_mul_partialDeriv_multilinearExt f x e
      _ = ∑ R : Finset E, ∑ e ∈ S, prodDist x R * (f (insert e R) - f R) := Finset.sum_comm
      _ = ∑ R : Finset E, prodDist x R *
            ∑ e ∈ S, Cslib.Algorithms.Lean.Submodular.marginalGain f R e := by
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          rw [Finset.mul_sum]
          rfl
  have h3 : ∑ R : Finset E, prodDist x R * (f S - f R) ≤
      ∑ R : Finset E, prodDist x R *
        ∑ e ∈ S, Cslib.Algorithms.Lean.Submodular.marginalGain f R e := by
    refine Finset.sum_le_sum fun R _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hsub.sub_le_sum_marginalGain_full_of_monotone hmono R S) (prodDist_nonneg hx R)
  have h4 : ∑ R : Finset E, prodDist x R * (f S - f R) =
      1 * multilinearExt f (indicatorVec S) - 1 * multilinearExt f x := by
    rw [multilinearExt_indicatorVec, multilinearExt_eq_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prodDist_eq_one, one_mul]
  linarith

private theorem partialDeriv_multilinearExt_eq_multilinearExt_marginal (f : Finset E → ℝ)
    (x : E → ℝ) (e : E) :
    partialDeriv (multilinearExt f) x e =
      multilinearExt (fun R ↦ Cslib.Algorithms.Lean.Submodular.marginalGain f R e)
        (Function.update x e 0) := by
  rw [partialDeriv_multilinearExt_eq_sum, multilinearExt_expand_coord _ _ e]
  simp only [Function.update_self, sub_zero, one_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRsub := Finset.mem_powerset.mp hR
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun e' he' ↦
        (Function.update_of_ne (Finset.mem_erase.mp (hRsub he')).1 0 x).symm
    · refine Finset.prod_congr rfl fun e' he' ↦ ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp he').1).1
      rw [Function.update_of_ne hne 0 x]

/-- Property (ii) (`main.tex:786-788`): the gradient of the multilinear extension of a monotone
submodular function is coordinatewise non-increasing on `[0, 1]^E`. -/
theorem partialDeriv_multilinearExt_antitone_of_submodular {f : Finset E → ℝ}
    (hmono : Monotone f) (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f)
    {x y : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1)
    (hxy : ∀ e, x e ≤ y e) (e : E) :
    partialDeriv (multilinearExt f) y e ≤ partialDeriv (multilinearExt f) x e := by
  let g : Finset E → ℝ := fun R ↦ -Cslib.Algorithms.Lean.Submodular.marginalGain f R e
  have hg_mono : Monotone g := by
    intro A B hAB
    exact neg_le_neg (hsub.marginalGain_le_of_monotone hmono e hAB)
  have hx0 : ∀ e', Function.update x e 0 e' ∈ Set.Icc (0 : ℝ) 1 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · simp [Function.update_of_ne h, hx e']
  have hy0 : ∀ e', Function.update y e 0 e' ∈ Set.Icc (0 : ℝ) 1 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · simp [Function.update_of_ne h, hy e']
  have hxy0 : ∀ e', Function.update x e 0 e' ≤ Function.update y e 0 e' := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · simp [Function.update_of_ne h, hxy e']
  have hmon := multilinearExt_monotone hg_mono hx0 hy0 hxy0
  have hneg (z : E → ℝ) :
      multilinearExt g z =
        -multilinearExt (fun R ↦ Cslib.Algorithms.Lean.Submodular.marginalGain f R e) z := by
    rw [multilinearExt_eq_sum, multilinearExt_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ by simp [g]
  rw [partialDeriv_multilinearExt_eq_multilinearExt_marginal,
    partialDeriv_multilinearExt_eq_multilinearExt_marginal]
  rw [hneg, hneg] at hmon
  linarith

/-- Concavity-along-positive-rays scaling inequality (`main.tex:832-858`, proof of
`prop:max-submodular`): for any non-negative monotone submodular `f`, `0 < η`, and
`u ∈ [0, 1]^E`, `F(u / (1 + η)) ≥ (1 / (1 + η)) * F(u)`. -/
theorem multilinearExt_div_one_add_ge_of_submodular {f : Finset E → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f)
    {η : ℝ} (hη : 0 < η) {u : E → ℝ} (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (1 + η)) * multilinearExt f u ≤ multilinearExt f (fun e ↦ u e / (1 + η)) := by
  let θ : ℝ := 1 / (1 + η)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  let φ : ℝ → ℝ := fun t ↦ multilinearExt f (fun e ↦ t * u e)
  let φ' : ℝ → ℝ := fun t ↦ ∑ e : E, u e * partialDeriv (multilinearExt f) (fun e' ↦ t * u e') e
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    refine hasDerivAt_multilinearExt_comp f (fun e s ↦ s * u e) u fun e ↦ ?_
    simpa using (hasDerivAt_id t).mul_const (u e)
  have hray_icc : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ e, t * u e ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht e
    exact ⟨mul_nonneg ht.1 (hu e).1, by nlinarith [ht.1, ht.2, (hu e).1, (hu e).2]⟩
  have hφ'_anti : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      φ' t ≤ φ' s := by
    intro s t hs ht hst
    refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (hu e).1
    exact partialDeriv_multilinearExt_antitone_of_submodular hmono hsub
      (hray_icc hs) (hray_icc ht) (fun e' ↦ mul_le_mul_of_nonneg_right hst (hu e').1) e
  have hcont : Continuous φ :=
    (differentiable_multilinearExt f).continuous.comp
      (continuous_pi fun e ↦ continuous_id.mul continuous_const)
  -- Tangent inequality (eq:max-sub-2): φ(θ) ≥ φ(0) + θ * φ'(θ) ≥ θ * φ'(θ)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hθ_pos
    hcont.continuousOn (fun x _ ↦ hderiv x)
  have hc₁_icc : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₁.1.le, hc₁.2.le.trans hθ_lt.le⟩
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_pos.le, hθ_lt.le⟩
  have hle₁ : φ' θ ≤ (φ θ - φ 0) / (θ - 0) :=
    (hφ'_anti hc₁_icc hθ_icc hc₁.2.le).trans hslope₁.le
  have hφ0_nonneg : 0 ≤ φ 0 := multilinearExt_nonneg hf0 (hray_icc ⟨le_rfl, zero_le_one⟩)
  have hineq2 : θ * φ' θ ≤ φ θ := by
    have hmul : φ' θ * θ ≤ φ θ - φ 0 := by
      rw [sub_zero] at hle₁
      exact (le_div_iff₀ hθ_pos).mp hle₁
    linarith
  -- Tangent inequality (eq:max-sub-1): φ(1) - φ(θ) ≤ (1 - θ) * φ'(θ)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hθ_lt
    hcont.continuousOn (fun x _ ↦ hderiv x)
  have hc₂_icc : c₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_pos.le.trans hc₂.1.le, hc₂.2.le⟩
  have hle₂ : (φ 1 - φ θ) / (1 - θ) ≤ φ' θ :=
    hslope₂.symm.le.trans (hφ'_anti hθ_icc hc₂_icc hc₂.1.le)
  have hineq1 : φ 1 - φ θ ≤ (1 - θ) * φ' θ := by
    have hmul : φ 1 - φ θ ≤ φ' θ * (1 - θ) := (div_le_iff₀ (by linarith)).mp hle₂
    linarith
  have hcomb : θ * φ 1 ≤ φ θ := by
    nlinarith
  have hφ1 : φ 1 = multilinearExt f u := by
    simp [φ]
  have hφθ : φ θ = multilinearExt f (fun e ↦ u e / (1 + η)) := by
    simp only [φ]
    congr 1
    ext e
    simp [θ, div_eq_inv_mul]
  rw [← hφ1, ← hφθ]
  exact hcomb

/-- Corollary (`main.tex:856`): `F(u / (1 + η)) ≥ (1 - η) * F(u)` for non-negative monotone
submodular `f`. -/
theorem one_sub_mul_le_multilinearExt_div_of_submodular {f : Finset E → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f)
    {η : ℝ} (hη : 0 < η) {u : E → ℝ} (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) :
    (1 - η) * multilinearExt f u ≤ multilinearExt f (fun e ↦ u e / (1 + η)) := by
  have hge := multilinearExt_div_one_add_ge_of_submodular hf0 hmono hsub hη hu
  have hF0 : 0 ≤ multilinearExt f u := multilinearExt_nonneg hf0 hu
  have hratio : 1 - η ≤ 1 / (1 + η) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hratio hF0).trans hge

/-- Lower bound `r(η) ≥ 1 / (1 + η)` on the scaling ratio of a non-negative monotone submodular
multilinear extension (`main.tex:858`). -/
theorem inv_one_add_le_scalingRatio_of_submodular {f : Finset E → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f)
    (hpos : ∃ S : Finset E, 0 < f S) {η : ℝ} (hη : 0 < η) :
    1 / (1 + η) ≤ scalingRatio (multilinearExt f) η := by
  obtain ⟨S, hS⟩ := hpos
  refine le_scalingRatio ⟨indicatorVec S, indicatorVec_mem_Icc S, ?_⟩ ?_
  · rwa [multilinearExt_indicatorVec]
  · intro u hu huF
    rw [le_div_iff₀ huF]
    exact multilinearExt_div_one_add_ge_of_submodular hf0 hmono hsub hη hu

/-- Lower bound `r(η) ≥ 1 - η` on the scaling ratio of a non-negative monotone submodular
multilinear extension (`main.tex:858`). -/
theorem one_sub_le_scalingRatio_of_submodular {f : Finset E → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f)
    (hpos : ∃ S : Finset E, 0 < f S) {η : ℝ} (hη : 0 < η) :
    1 - η ≤ scalingRatio (multilinearExt f) η := by
  have hratio : 1 - η ≤ 1 / (1 + η) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact hratio.trans (inv_one_add_le_scalingRatio_of_submodular hf0 hmono hsub hpos hη)

end SubmodularObjectives

end Papers.arxiv_2110_00391
