/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Bosonic ladder identities, dilations, and Hermite oscillator moments

This module formalizes the Hermite number-state ladder identities, canonical commutation
relations, dilation intertwinings, and spatial moments on complex Schwartz space `𝓢(ℝ, ℂ)` from
Section 2.1 (`eq:ann1`, L193–207) of Pierre Delplace, *Berry-Chern monopoles and spectral flows*
(`arXiv:2110.13024v1`, CC BY 4.0).

## Main results

* `annihilOp_hermiteSchwartzC`, `createOp_hermiteSchwartzC`,
  `createOp_comp_annihilOp_hermiteSchwartzC`, `annihilOp_pow_hermiteSchwartzC`,
  `createOp_pow_hermiteSchwartzC`: bosonic ladder actions and powers on `hermiteSchwartzC n`.
* `scaledAnnihilOp_comp_scaledCreateOp_sub`, `annihilOp_comp_createOp_sub`: canonical bosonic
  commutation relations `[a_ℓ, a_ℓ†] = Id` and `[a, a†] = Id` on `𝓢(ℝ, ℂ)`.
* `dilatedHermiteSchwartzR`, `dilatedHermiteSchwartzC`,
  `scaledAnnihilOp_comp_dilateSchwartzCLE`, `scaledCreateOp_comp_dilateSchwartzCLE`:
  `L²`-normalized dilated Hermite states and ladder intertwining under spatial scaling `x / ℓ`.
* `integral_mul_hermiteFunction_sq`, `integral_sq_mul_hermiteFunction_sq`: first and second
  position moments `⟨x⟩_n = 0` and `⟨x²⟩_n = n + 1 / 2`.
-/

public section

noncomputable section

open Complex MeasureTheory SchwartzMap

namespace Papers.arxiv_2110_13024

/-! ### Bosonic ladder identities on `𝓢(ℝ, ℂ)` -/

private lemma deriv_hermiteSchwartzC (n : ℕ) (x : ℝ) :
    deriv (hermiteSchwartzC n) x = Complex.ofReal (deriv (TauCeti.hermiteFunction n) x) := by
  have hd := (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp
  rw [show (hermiteSchwartzC n : ℝ → ℂ) = fun y ↦ (TauCeti.hermiteFunction n y : ℂ) from
    funext (hermiteSchwartzC_apply n), hd.deriv, TauCeti.deriv_hermiteFunction]

private lemma ladder_coeff_div (a t : ℝ) :
    (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt (2 * a) * t : ℝ) : ℂ) = (Real.sqrt a : ℂ) * (t : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; field_simp

/-- The bosonic annihilation operator lowers the Hermite mode:
`a (hermiteSchwartzC n) = √n • hermiteSchwartzC (n - 1)`. -/
theorem annihilOp_hermiteSchwartzC (n : ℕ) :
    annihilOp (hermiteSchwartzC n) = (Real.sqrt (n : ℝ) : ℂ) • hermiteSchwartzC (n - 1) := by
  ext x; rw [annihilOp_apply, smul_apply, hermiteSchwartzC_apply, hermiteSchwartzC_apply,
    deriv_hermiteSchwartzC, smul_eq_mul,
    show (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) +
      Complex.ofReal (deriv (TauCeti.hermiteFunction n) x) =
      ((Real.sqrt (2 * (n : ℝ)) * TauCeti.hermiteFunction (n - 1) x : ℝ) : ℂ) from by
      exact_mod_cast TauCeti.mul_add_deriv_hermiteFunction n x, ladder_coeff_div]

/-- The ground state `hermiteSchwartzC 0` is annihilated by `annihilOp`. -/
@[simp] theorem annihilOp_hermiteSchwartzC_zero : annihilOp (hermiteSchwartzC 0) = 0 := by
  simp [annihilOp_hermiteSchwartzC]

/-- The bosonic creation operator raises the Hermite mode:
`a† (hermiteSchwartzC n) = √(n + 1) • hermiteSchwartzC (n + 1)`. -/
theorem createOp_hermiteSchwartzC (n : ℕ) :
    createOp (hermiteSchwartzC n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSchwartzC (n + 1) := by
  ext x; rw [createOp_apply, smul_apply, hermiteSchwartzC_apply, hermiteSchwartzC_apply,
    deriv_hermiteSchwartzC, smul_eq_mul,
    show (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) -
      Complex.ofReal (deriv (TauCeti.hermiteFunction n) x) =
      ((Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x : ℝ) : ℂ) from by
      exact_mod_cast TauCeti.mul_sub_deriv_hermiteFunction n x, ladder_coeff_div]

/-- The number operator `a† a` has eigenvalue `n` on `hermiteSchwartzC n`. -/
theorem createOp_comp_annihilOp_hermiteSchwartzC (n : ℕ) :
    createOp (annihilOp (hermiteSchwartzC n)) = (n : ℂ) • hermiteSchwartzC n := by
  rcases n with _ | m
  · simp
  · rw [annihilOp_hermiteSchwartzC, map_smul, createOp_hermiteSchwartzC, smul_smul,
      Nat.add_sub_cancel, ← Complex.ofReal_mul, Nat.cast_succ,
      Real.mul_self_sqrt (by positivity)]; push_cast; rfl

/-- Iterated bosonic annihilation on `hermiteSchwartzC n`:
`a^k |n⟩ = √(∏_{r < k} (n - r)) |n - k⟩` for all `k, n : ℕ`. -/
theorem annihilOp_pow_hermiteSchwartzC (k n : ℕ) :
    (annihilOp ^ k) (hermiteSchwartzC n) =
      (Real.sqrt (∏ r ∈ Finset.range k, ((n : ℝ) - r)) : ℂ) • hermiteSchwartzC (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, annihilOp_hermiteSchwartzC, smul_smul]
    by_cases hkn : k ≤ n
    · have hp : 0 ≤ ∏ r ∈ Finset.range k, ((n : ℝ) - r) := Finset.prod_nonneg fun r hr ↦
        sub_nonneg.mpr (Nat.cast_le.mpr (le_trans (Finset.mem_range.mp hr).le hkn))
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hp, Nat.cast_sub hkn,
        ← Finset.prod_range_succ (fun r ↦ (n : ℝ) - r) k, Nat.sub_sub]
    · have h0 (m : ℕ) (hm : n < m) : (∏ r ∈ Finset.range m, ((n : ℝ) - r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hm) (sub_self _)
      simp [h0 k (Nat.lt_of_not_ge hkn), h0 (k + 1) (by omega)]

/-- Iterated bosonic creation on `hermiteSchwartzC n`:
`(a†)^k |n⟩ = √(∏_{r < k} (n + r + 1)) |n + k⟩`. -/
theorem createOp_pow_hermiteSchwartzC (k n : ℕ) :
    (createOp ^ k) (hermiteSchwartzC n) =
      (Real.sqrt (∏ r ∈ Finset.range k, ((n : ℝ) + r + 1)) : ℂ) • hermiteSchwartzC (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, createOp_hermiteSchwartzC, smul_smul]
    have hp : 0 ≤ ∏ r ∈ Finset.range k, ((n : ℝ) + r + 1) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hp,
      show ((n + k : ℕ) : ℝ) + 1 = (n : ℝ) + k + 1 by push_cast; ring,
      ← Finset.prod_range_succ (fun r ↦ (n : ℝ) + r + 1) k, add_assoc]

/-! ### Commutation relations and spatial dilations -/

/-- Algebraic commutator scaling identity for `(c (P + Q)) ∘ (c (P - Q))`. -/
theorem comm_add_sub_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (c : ℂ) (P Q : E →L[ℂ] E) :
    (c • (P + Q)) ∘L (c • (P - Q)) - (c • (P - Q)) ∘L (c • (P + Q)) =
      (-2 * c ^ 2) • (P ∘L Q - Q ∘L P) := by
  ext u; simp [smul_add, smul_sub, smul_smul]; module

private lemma scaledAnnihilOp_one : scaledAnnihilOp 1 = annihilOp := by ext u x; simp
private lemma scaledCreateOp_one : scaledCreateOp 1 = createOp := by ext u x; simp

/-- Rescaled canonical commutation relation `[a_ℓ, a_ℓ†] = Id` on `𝓢(ℝ, ℂ)` for `ℓ ≠ 0`. -/
theorem scaledAnnihilOp_comp_scaledCreateOp_sub {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    scaledAnnihilOp ℓ ∘L scaledCreateOp ℓ - scaledCreateOp ℓ ∘L scaledAnnihilOp ℓ =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  rw [scaledAnnihilOp_def, scaledCreateOp_def, comm_add_sub_smul]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcm : ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp) ∘L ((ℓ : ℂ) • (Complex.I •
      Analysis.Microlocal.momOp)) - ((ℓ : ℂ) • (Complex.I • Analysis.Microlocal.momOp)) ∘L
      ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp) = ((ℓ⁻¹ : ℂ) * (ℓ : ℂ) * Complex.I) •
      (Analysis.Microlocal.posOp ∘L Analysis.Microlocal.momOp -
        Analysis.Microlocal.momOp ∘L Analysis.Microlocal.posOp) := by
    ext u x; simp [smul_eq_mul]; ring
  rw [hsq, hcm, inv_mul_cancel₀ hℓc, one_mul, Analysis.Microlocal.posOp_comm_momOp]
  ext u x; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  linear_combination -u x * Complex.I_mul_I

/-- Canonical bosonic commutation relation `[a, a†] = Id` on `𝓢(ℝ, ℂ)`. -/
theorem annihilOp_comp_createOp_sub :
    annihilOp ∘L createOp - createOp ∘L annihilOp = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  simpa [scaledAnnihilOp_one, scaledCreateOp_one] using
    scaledAnnihilOp_comp_scaledCreateOp_sub one_ne_zero

/-- Scaling equivalence `x ↦ x / ℓ` on `ℝ` for `ℓ ≠ 0`. -/
def dilateEquiv (ℓ : ℝ) (hℓ : ℓ ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  { toFun := (· / ℓ), invFun := (· * ℓ), left_inv := fun x ↦ div_mul_cancel₀ x hℓ,
    right_inv := fun y ↦ mul_div_cancel_right₀ y hℓ, map_add' := fun x y ↦ add_div x y ℓ,
    map_smul' := fun _ _ ↦ by simp [smul_eq_mul, mul_div_assoc],
    continuous_toFun := continuous_id.div_const ℓ,
    continuous_invFun := continuous_id.mul_const ℓ }

theorem dilateEquiv_def (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (dilateEquiv ℓ hℓ : ℝ → ℝ) = (· / ℓ) := (rfl)

@[simp] theorem dilateEquiv_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (x : ℝ) :
    dilateEquiv ℓ hℓ x = x / ℓ := (rfl)

/-- Dilation isomorphism `u ↦ (x ↦ u (x / ℓ))` on complex Schwartz space `𝓢(ℝ, ℂ)`. -/
def dilateSchwartzCLE (ℓ : ℝ) (hℓ : ℓ ≠ 0) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  { SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilateEquiv ℓ hℓ) with
    invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilateEquiv ℓ hℓ).symm
    left_inv := fun u ↦ by ext x; change u ((x * ℓ) / ℓ) = u x; rw [mul_div_cancel_right₀ _ hℓ]
    right_inv := fun u ↦ by ext x; change u ((x / ℓ) * ℓ) = u x; rw [div_mul_cancel₀ _ hℓ] }

@[simp] theorem dilateSchwartzCLE_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilateSchwartzCLE ℓ hℓ u x = u (x / ℓ) := (rfl)

/-- Real `L²`-normalized dilated Hermite Schwartz state `x ↦ hermiteFunction n (x / ℓ) / √|ℓ|`. -/
def dilatedHermiteSchwartzR (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) : 𝓢(ℝ, ℝ) :=
  (Real.sqrt |ℓ|)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilateEquiv ℓ hℓ) (TauCeti.hermiteSchwartzMap n)

theorem dilatedHermiteSchwartzR_def (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    dilatedHermiteSchwartzR ℓ hℓ n =
      (Real.sqrt |ℓ|)⁻¹ •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilateEquiv ℓ hℓ)
          (TauCeti.hermiteSchwartzMap n) := (rfl)

@[simp] theorem dilatedHermiteSchwartzR_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) (x : ℝ) :
    dilatedHermiteSchwartzR ℓ hℓ n x =
      (Real.sqrt |ℓ|)⁻¹ * TauCeti.hermiteFunction n (x / ℓ) := by
  simp [dilatedHermiteSchwartzR_def, smul_eq_mul]

/-- Complex `L²`-normalized dilated Hermite Schwartz state
`x ↦ hermiteFunction n (x / ℓ) / √|ℓ|`. -/
def dilatedHermiteSchwartzC (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt |ℓ| : ℂ)⁻¹) • dilateSchwartzCLE ℓ hℓ (hermiteSchwartzC n)

theorem dilatedHermiteSchwartzC_def (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    dilatedHermiteSchwartzC ℓ hℓ n =
      ((Real.sqrt |ℓ| : ℂ)⁻¹) • dilateSchwartzCLE ℓ hℓ (hermiteSchwartzC n) := (rfl)

@[simp] theorem dilatedHermiteSchwartzC_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) (x : ℝ) :
    dilatedHermiteSchwartzC ℓ hℓ n x =
      (Real.sqrt |ℓ| : ℂ)⁻¹ * (TauCeti.hermiteFunction n (x / ℓ) : ℂ) := by
  simp [dilatedHermiteSchwartzC_def, smul_eq_mul]

/-- Derivative rule for `dilateSchwartzCLE`. -/
theorem deriv_dilateSchwartzCLE (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (dilateSchwartzCLE ℓ hℓ u) x = (ℓ⁻¹ : ℂ) * deriv u (x / ℓ) := by
  have hd : HasDerivAt (dilateSchwartzCLE ℓ hℓ u : ℝ → ℂ) ((ℓ⁻¹ : ℂ) * deriv u (x / ℓ)) x := by
    rw [show (dilateSchwartzCLE ℓ hℓ u : ℝ → ℂ) = fun y ↦ u (y / ℓ) from funext fun _ ↦ rfl]
    simpa [Function.comp_def, one_div, Complex.real_smul] using
      (SchwartzMap.hasDerivAt u (x / ℓ)).scomp x ((hasDerivAt_id x).div_const ℓ)
  exact hd.deriv

/-- Intertwining `scaledAnnihilOp ℓ ∘ dilateSchwartzCLE ℓ hℓ` and `annihilOp`. -/
theorem scaledAnnihilOp_comp_dilateSchwartzCLE (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    scaledAnnihilOp ℓ ∘L (dilateSchwartzCLE ℓ hℓ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) =
      (dilateSchwartzCLE ℓ hℓ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) ∘L annihilOp := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  ext u x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, scaledAnnihilOp_apply,
    dilateSchwartzCLE_apply, annihilOp_apply, deriv_dilateSchwartzCLE]
  push_cast; field_simp

/-- Intertwining `scaledCreateOp ℓ ∘ dilateSchwartzCLE ℓ hℓ` and `createOp`. -/
theorem scaledCreateOp_comp_dilateSchwartzCLE (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    scaledCreateOp ℓ ∘L (dilateSchwartzCLE ℓ hℓ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) =
      (dilateSchwartzCLE ℓ hℓ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) ∘L createOp := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  ext u x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, scaledCreateOp_apply,
    dilateSchwartzCLE_apply, createOp_apply, deriv_dilateSchwartzCLE]
  push_cast; field_simp

/-- Scaled annihilation action on dilated Hermite Schwartz states. -/
theorem scaledAnnihilOp_dilatedHermiteSchwartzC (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    scaledAnnihilOp ℓ (dilatedHermiteSchwartzC ℓ hℓ n) =
      (Real.sqrt (n : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ (n - 1) := by
  have hc := congrArg (· (hermiteSchwartzC n)) (scaledAnnihilOp_comp_dilateSchwartzCLE ℓ hℓ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    annihilOp_hermiteSchwartzC, map_smul] at hc
  rw [dilatedHermiteSchwartzC_def, map_smul, hc, smul_comm, dilatedHermiteSchwartzC_def]

/-- Scaled creation action on dilated Hermite Schwartz states. -/
theorem scaledCreateOp_dilatedHermiteSchwartzC (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    scaledCreateOp ℓ (dilatedHermiteSchwartzC ℓ hℓ n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ (n + 1) := by
  have hc := congrArg (· (hermiteSchwartzC n)) (scaledCreateOp_comp_dilateSchwartzCLE ℓ hℓ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    createOp_hermiteSchwartzC, map_smul] at hc
  rw [dilatedHermiteSchwartzC_def, map_smul, hc, smul_comm, dilatedHermiteSchwartzC_def]

/-- Every Hermite Schwartz function `hermiteSchwartzC n` is nonzero. -/
theorem hermiteSchwartzC_ne_zero (n : ℕ) : hermiteSchwartzC n ≠ 0 := by
  intro h
  have hpt (x : ℝ) : TauCeti.hermiteFunction n x = 0 := by
    simpa [hermiteSchwartzC_apply] using congrArg (· x) h
  have hint := TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
  simp only [↓reduceIte, hpt, mul_zero, integral_zero] at hint; norm_num at hint

/-- Every dilated Hermite Schwartz state is nonzero. -/
theorem dilatedHermiteSchwartzC_ne_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    dilatedHermiteSchwartzC ℓ hℓ n ≠ 0 := by
  intro h
  have hsq : (Real.sqrt |ℓ| : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hℓ)).ne')
  exact hermiteSchwartzC_ne_zero n ((dilateSchwartzCLE ℓ hℓ).injective
    (by simpa [dilatedHermiteSchwartzC_def] using smul_eq_zero.mp h |>.resolve_left hsq))

/-- Derivative of the real dilated Gaussian ground state `n = 0`. -/
theorem deriv_dilatedHermiteSchwartzR_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) (x : ℝ) :
    deriv (dilatedHermiteSchwartzR ℓ hℓ 0) x =
      -(ℓ ^ 2)⁻¹ * x * dilatedHermiteSchwartzR ℓ hℓ 0 x := by
  have h0 := TauCeti.mul_add_deriv_hermiteFunction 0 (x / ℓ)
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul] at h0
  have hd0 : deriv (TauCeti.hermiteFunction 0) (x / ℓ) =
      -(x / ℓ * TauCeti.hermiteFunction 0 (x / ℓ)) := by linarith
  have hc : HasDerivAt (fun y : ℝ ↦ y / ℓ) ℓ⁻¹ x := by
    simpa [one_div] using (hasDerivAt_id x).div_const ℓ
  have hcomp : HasDerivAt (fun y : ℝ ↦ TauCeti.hermiteFunction 0 (y / ℓ))
      (deriv (TauCeti.hermiteFunction 0) (x / ℓ) * ℓ⁻¹) x := by
    rw [TauCeti.deriv_hermiteFunction]
    exact (TauCeti.hasDerivAt_hermiteFunction 0 (x / ℓ)).comp x hc
  have hmul : HasDerivAt (dilatedHermiteSchwartzR ℓ hℓ 0 : ℝ → ℝ)
      ((Real.sqrt |ℓ|)⁻¹ * (deriv (TauCeti.hermiteFunction 0) (x / ℓ) * ℓ⁻¹)) x := by
    have hev : (fun y : ℝ ↦ (Real.sqrt |ℓ|)⁻¹ * TauCeti.hermiteFunction 0 (y / ℓ)) =
        (dilatedHermiteSchwartzR ℓ hℓ 0 : ℝ → ℝ) :=
      funext fun y ↦ (dilatedHermiteSchwartzR_apply ℓ hℓ 0 y).symm
    rw [← hev]; exact hcomp.const_mul (Real.sqrt |ℓ|)⁻¹
  rw [hmul.deriv, hd0, dilatedHermiteSchwartzR_apply]; field_simp

/-- Derivative of the complex dilated Gaussian ground state `n = 0`. -/
theorem deriv_dilatedHermiteSchwartzC_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) (x : ℝ) :
    deriv (dilatedHermiteSchwartzC ℓ hℓ 0) x =
      -(ℓ⁻¹ : ℂ) ^ 2 * ((x : ℂ) * dilatedHermiteSchwartzC ℓ hℓ 0 x) := by
  have hfn : (dilatedHermiteSchwartzC ℓ hℓ 0 : ℝ → ℂ) =
      fun y ↦ (dilatedHermiteSchwartzR ℓ hℓ 0 y : ℂ) := funext fun y ↦ by
    simp [Complex.ofReal_mul]
  have hd := ((dilatedHermiteSchwartzR ℓ hℓ 0).hasDerivAt x).ofReal_comp.deriv
  rw [hfn, hd, deriv_dilatedHermiteSchwartzR_zero ℓ hℓ x]; dsimp only; push_cast; ring

/-! ### Hermite oscillator spatial moments -/

/-- First Hermite oscillator moment `⟨x⟩_n = ∫ x ψ_n(x)² dx = 0` by oddness. -/
theorem integral_mul_hermiteFunction_sq (n : ℕ) :
    ∫ x : ℝ, x * TauCeti.hermiteFunction n x ^ 2 = 0 := by
  have hcov := Measure.integral_comp_mul_right
    (fun x : ℝ ↦ x * TauCeti.hermiteFunction n x ^ 2) (-1)
  simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, mul_neg, mul_one,
    TauCeti.hermiteFunction_neg] at hcov
  have hpt : (fun x : ℝ ↦ -x * ((-1 : ℝ) ^ n * TauCeti.hermiteFunction n x) ^ 2) =
      fun x : ℝ ↦ -(x * TauCeti.hermiteFunction n x ^ 2) := by
    ext x; rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hpt, integral_neg] at hcov; linarith

/-- Second Hermite oscillator moment `⟨x²⟩_n = ∫ x² ψ_n(x)² dx = n + 1/2`. -/
theorem integral_sq_mul_hermiteFunction_sq (n : ℕ) :
    ∫ x : ℝ, x ^ 2 * TauCeti.hermiteFunction n x ^ 2 = (n : ℝ) + 1 / 2 := by
  have hint (m k : ℕ) :
      Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction m x * TauCeti.hermiteFunction k x) :=
    (TauCeti.memLp_two_hermiteFunction m).integrable_mul (TauCeti.memLp_two_hermiteFunction k)
  let a : ℝ := Real.sqrt (((n : ℝ) + 1) / 2); let b : ℝ := Real.sqrt ((n : ℝ) / 2)
  have hf1 : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x)) :=
    (hint (n + 1) (n + 1)).const_mul _
  have hf2 : Integrable (fun x : ℝ ↦
      2 * a * b * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    (hint (n + 1) (n - 1)).const_mul _
  have hf3 : Integrable (fun x : ℝ ↦
      b ^ 2 * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    (hint (n - 1) (n - 1)).const_mul _
  have h12 : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) +
        2 * a * b * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    hf1.add hf2
  have hpt : (fun x : ℝ ↦ x ^ 2 * TauCeti.hermiteFunction n x ^ 2) = fun x : ℝ ↦
      (a ^ 2 * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) +
        2 * a * b * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) +
      b ^ 2 * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x) := by
    ext x; rw [show x ^ 2 * TauCeti.hermiteFunction n x ^ 2 =
      (x * TauCeti.hermiteFunction n x) * (x * TauCeti.hermiteFunction n x) by ring,
      TauCeti.mul_hermiteFunction n x]; ring
  rw [hpt, integral_add h12 hf3, integral_add hf1 hf2]
  simp only [integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    ↓reduceIte, show n + 1 ≠ n - 1 by omega, mul_one, mul_zero, add_zero]
  dsimp only [a, b]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

end Papers.arxiv_2110_13024

end
