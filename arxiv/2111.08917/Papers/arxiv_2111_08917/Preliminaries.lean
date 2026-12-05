module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.ValueDistribution
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Section 2 Preliminaries and Möbius Target Normalization

This module records the Section 2 background results stated in
`main.tex` (Logarithmic Derivative Lemma, First Main Theorem, and
Second Main Theorem `\ref{sm}`) on the canonical `NonarchimedeanNevanlinna` carriers, together with
the Möbius fractional linear transformation `mobiusTransform a₁ a₂ a₃ f` sending three distinct
small targets `(a₁, a₂, a₃)` to `(⊤, 0, 1)` (used in both Lemma 1 `\ref{lm1}` and Lemma 2
`\ref{lm2}`):

* When `a₁, a₂, a₃` are finite, `L(w) = ((w - a₂) / (w - a₁)) * ((a₃ - a₁) / (a₃ - a₂))`.
* When `a₁ = ⊤`, `L(w) = (w - a₂) / (a₃ - a₂)`.
* When `a₂ = ⊤`, `L(w) = (a₃ - a₁) / (w - a₁)`.
* When `a₃ = ⊤`, `L(w) = (w - a₂) / (w - a₁)`.

We prove that `mobiusTransform` preserves:
1. Nonconstancy (`mobiusFun_not_isConst`) and injectivity on targets (`mobiusTarget_injective`),
2. Characteristic up to `S(r, f)`: `T(r, L(f)) - T(r, f) = S(r, f)`, hence
   `IsSmallError L(f) ↔ IsSmallError f` and `IsSmallFun f a → IsSmallFun (L(f)) (L(a))`,
3. Target zero/pole orders outside the finite bad set of poles/zeros of the coefficients of `L`,
   giving `targetReducedValence (L(f)) (L(a)) r - targetReducedValence f a r = S(r, f)`,
   and the corresponding invariance for truncated valences `targetReducedValenceLE` and
   `targetReducedValenceGT`.

## Source correspondence

* `main.tex`:
  - Section 2, Lemma (Logarithmic Derivative Lemma, lines 143–144): `logarithmic_derivative_lemma`.
  - Section 2, Theorem (The First Main Theorem, lines 148–149): `first_main_theorem_paper`.
  - Section 2, Theorem `\ref{sm}` (Second fundamental theorem, lines 151–152):
    `second_fundamental_theorem` (with `[CharZero K]`; see `README.md#formalization-notes`).
  - Section 3 (line 164) & Section 4 (line 303), Möbius normalization
    `F = (f - a₂)/(f - a₁) * (a₃ - a₁)/(a₃ - a₂)`: `mobiusFun`, `mobiusTarget`, and their
    Nevanlinna invariance theorems.
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics

section Section2Results

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

omit [CompleteSpace K] [IsAlgClosed K] in
/-- Logarithmic Derivative Lemma in proximity form: for any meromorphic function
`f : MeromorphicFun K` and any natural number `k : ℕ`, `m(r, f⁽ᵏ⁾ / f) = O(1)` as `r → ∞`. -/
theorem logarithmic_derivative_lemma (f : MeromorphicFun K) (k : ℕ) :
    (fun r ↦ proximity ((deriv^[k] f) / f) r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  proximity_iterate_deriv_div_self_isBigO_one f k

/-- First Main Theorem: for any meromorphic function `f` and constant `c : K` with `f ≠ c`,
`T(r, 1/(f - c)) - T(r, f) = O(1)` as `r → ∞`. -/
theorem first_main_theorem_paper {f : MeromorphicFun K} {c : K}
    (hfc : f ≠ algebraMap K (MeromorphicFun K) c) :
    (fun r ↦ characteristic (f - algebraMap K (MeromorphicFun K) c)⁻¹ r - characteristic f r)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  first_main_theorem hfc

/-- Second Fundamental Theorem in characteristic zero: for distinct constants
`a₁, ..., a_q : K` and nonconstant `f : MeromorphicFun K`,
`(q - 2) * T(r, f) ≤ ∑ j, \overline{N}(r, 1/(f - a_j)) - log r + O(1)`. -/
theorem second_fundamental_theorem [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ E : ℝ → ℝ, E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 2) * characteristic f r ≤
          (∑ j : Fin q, reducedValence (f - algebraMap K _ (a j))⁻¹ r) - Real.log r + E r :=
  second_main_theorem_finite_isBigO a hinj hf

/-- Projective Second Fundamental Theorem in characteristic zero allowing `∞` among the distinct
constant targets. -/
theorem second_fundamental_theorem_withTop [CharZero K] {q : ℕ} (a : Fin q → WithTop K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ E : ℝ → ℝ, E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 2) * characteristic f r ≤
          (∑ j : Fin q,
            targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r) -
            Real.log r + E r :=
  second_main_theorem_withTop_isBigO a hinj hf

end Section2Results

section MobiusAlgebraic

variable {K : Type*} [NormedField K]

/-- Fractional linear (Möbius) transformation `L_{a₁,a₂,a₃}(w)` sending `(a₁, a₂, a₃)` to
`(⊤, 0, 1)` on `WithTop (MeromorphicFun K)`. -/
noncomputable def mobiusTarget (a₁ a₂ a₃ : WithTop (MeromorphicFun K))
    (w : WithTop (MeromorphicFun K)) : WithTop (MeromorphicFun K) := by
  classical
  exact match a₁, a₂, a₃ with
  | ⊤, (u₂ : MeromorphicFun K), (u₃ : MeromorphicFun K) =>
    match w with
    | ⊤ => ⊤
    | (u : MeromorphicFun K) => ((u - u₂) / (u₃ - u₂) : MeromorphicFun K)
  | (u₁ : MeromorphicFun K), ⊤, (u₃ : MeromorphicFun K) =>
    match w with
    | ⊤ => (0 : MeromorphicFun K)
    | (u : MeromorphicFun K) =>
      if u = u₁ then ⊤ else ((u₃ - u₁) / (u - u₁) : MeromorphicFun K)
  | (u₁ : MeromorphicFun K), (u₂ : MeromorphicFun K), ⊤ =>
    match w with
    | ⊤ => (1 : MeromorphicFun K)
    | (u : MeromorphicFun K) =>
      if u = u₁ then ⊤ else ((u - u₂) / (u - u₁) : MeromorphicFun K)
  | (u₁ : MeromorphicFun K), (u₂ : MeromorphicFun K), (u₃ : MeromorphicFun K) =>
    match w with
    | ⊤ => (((u₃ - u₁) / (u₃ - u₂)) : MeromorphicFun K)
    | (u : MeromorphicFun K) =>
      if u = u₁ then ⊤ else (((u - u₂) / (u - u₁)) * ((u₃ - u₁) / (u₃ - u₂)) : MeromorphicFun K)
  | _, _, _ => w

/-- The finite meromorphic value of `mobiusTarget a₁ a₂ a₃` applied to a meromorphic function `f`
(intended for `f ≠ a₁`). -/
noncomputable def mobiusFun (a₁ a₂ a₃ : WithTop (MeromorphicFun K)) (f : MeromorphicFun K) :
    MeromorphicFun K :=
  match a₁, a₂, a₃ with
  | ⊤, (u₂ : MeromorphicFun K), (u₃ : MeromorphicFun K) => (f - u₂) / (u₃ - u₂)
  | (u₁ : MeromorphicFun K), ⊤, (u₃ : MeromorphicFun K) => (u₃ - u₁) / (f - u₁)
  | (u₁ : MeromorphicFun K), (u₂ : MeromorphicFun K), ⊤ => (f - u₂) / (f - u₁)
  | (u₁ : MeromorphicFun K), (u₂ : MeromorphicFun K), (u₃ : MeromorphicFun K) =>
    ((f - u₂) / (f - u₁)) * ((u₃ - u₁) / (u₃ - u₂))
  | _, _, _ => f

/-- For `f : MeromorphicFun K` with `(f : WithTop _) ≠ a₁`, `mobiusTarget` agrees with
`mobiusFun`. -/
theorem mobiusTarget_coe_eq_mobiusFun {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) {f : MeromorphicFun K}
    (hf1 : (f : WithTop (MeromorphicFun K)) ≠ a₁) :
    mobiusTarget a₁ a₂ a₃ (f : WithTop (MeromorphicFun K)) =
      (mobiusFun a₁ a₂ a₃ f : WithTop (MeromorphicFun K)) := by
  classical
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ => simp [mobiusTarget, mobiusFun]
  | coe u₁ =>
    have hfu₁ : f ≠ u₁ := fun h ↦ hf1 (by rw [h])
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ => simp [mobiusTarget, mobiusFun, hfu₁]
    | coe u₂ =>
      cases a₃ with
      | top => simp [mobiusTarget, mobiusFun, hfu₁]
      | coe u₃ => simp [mobiusTarget, mobiusFun, hfu₁]

/-- `mobiusTarget a₁ a₂ a₃ a₁ = ⊤`. -/
theorem mobiusTarget_first {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    mobiusTarget a₁ a₂ a₃ a₁ = ⊤ := by
  classical
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ => simp [mobiusTarget]
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ => simp [mobiusTarget]
    | coe u₂ =>
      cases a₃ with
      | top => simp [mobiusTarget]
      | coe u₃ => simp [mobiusTarget]

/-- `mobiusTarget a₁ a₂ a₃ a₂ = 0`. -/
theorem mobiusTarget_second {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    mobiusTarget a₁ a₂ a₃ a₂ = (0 : MeromorphicFun K) := by
  classical
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ => simp [mobiusTarget]
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ => simp [mobiusTarget]
    | coe u₂ =>
      have h21 : u₂ ≠ u₁ := fun h ↦ h12 (by rw [h])
      cases a₃ with
      | top => simp [mobiusTarget, h21]
      | coe u₃ => simp [mobiusTarget, h21]

/-- `mobiusTarget a₁ a₂ a₃ a₃ = 1`. -/
theorem mobiusTarget_third {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    mobiusTarget a₁ a₂ a₃ a₃ = (1 : MeromorphicFun K) := by
  classical
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ =>
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        simp [mobiusTarget, h32]
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ =>
        have h31 : u₃ ≠ u₁ := fun h ↦ h13 (by rw [h])
        have h31' : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr h31
        simp [mobiusTarget, h31, h31']
    | coe u₂ =>
      cases a₃ with
      | top => simp [mobiusTarget]
      | coe u₃ =>
        have h31 : u₃ ≠ u₁ := fun h ↦ h13 (by rw [h])
        have h31' : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr h31
        have h32' : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        simp only [mobiusTarget, h31, ↓reduceIte]
        congr 1
        field_simp

/-- `mobiusTarget a₁ a₂ a₃` is injective whenever `a₁, a₂, a₃` are pairwise distinct. -/
theorem mobiusTarget_injective {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    Function.Injective (mobiusTarget a₁ a₂ a₃) := by
  classical
  intro w₁ w₂ heq
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ =>
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        cases w₁ with
        | top =>
          cases w₂ with
          | top => rfl
          | coe v₂ => simp only [mobiusTarget] at heq; exact (WithTop.top_ne_coe heq).elim
        | coe v₁ =>
          cases w₂ with
          | top => simp only [mobiusTarget] at heq; exact (WithTop.coe_ne_top heq).elim
          | coe v₂ =>
            simp only [mobiusTarget, WithTop.coe_inj] at heq ⊢
            have hmul := congrArg (· * (u₃ - u₂)) heq
            rw [div_mul_cancel₀ _ h32, div_mul_cancel₀ _ h32] at hmul
            exact sub_left_inj.mp hmul
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        cases w₁ with
        | top =>
          cases w₂ with
          | top => rfl
          | coe v₂ =>
            by_cases hv2 : v₂ = u₁
            · simp [mobiusTarget, hv2] at heq
            · simp only [mobiusTarget, hv2, ↓reduceIte] at heq
              have h0 : (0 : MeromorphicFun K) = (u₃ - u₁) / (v₂ - u₁) :=
                WithTop.coe_injective heq
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              exact absurd ((div_eq_zero_iff.mp h0.symm).resolve_right hv2') h31
        | coe v₁ =>
          cases w₂ with
          | top =>
            by_cases hv1 : v₁ = u₁
            · simp [mobiusTarget, hv1] at heq
            · simp only [mobiusTarget, hv1, ↓reduceIte] at heq
              have h0 : (u₃ - u₁) / (v₁ - u₁) = 0 := WithTop.coe_injective heq
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              exact absurd ((div_eq_zero_iff.mp h0).resolve_right hv1') h31
          | coe v₂ =>
            by_cases hv1 : v₁ = u₁ <;> by_cases hv2 : v₂ = u₁
            · rw [hv1, hv2]
            · simp [mobiusTarget, hv1, hv2] at heq
            · simp [mobiusTarget, hv1, hv2] at heq
            · simp only [mobiusTarget, hv1, hv2, ↓reduceIte] at heq
              have hcoe := WithTop.coe_injective heq
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              rw [div_eq_div_iff hv1' hv2'] at hcoe
              have := mul_left_cancel₀ h31 hcoe
              exact congrArg _ (sub_left_inj.mp this.symm)
    | coe u₂ =>
      have h12' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h12 (by rw [h]))
      cases a₃ with
      | top =>
        cases w₁ with
        | top =>
          cases w₂ with
          | top => rfl
          | coe v₂ =>
            by_cases hv2 : v₂ = u₁
            · simp [mobiusTarget, hv2] at heq
            · simp only [mobiusTarget, hv2, ↓reduceIte] at heq
              have hcoe : (1 : MeromorphicFun K) = (v₂ - u₂) / (v₂ - u₁) :=
                WithTop.coe_injective heq
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              rw [eq_div_iff hv2', one_mul] at hcoe
              exact absurd (by linear_combination -hcoe : u₁ - u₂ = 0) h12'
        | coe v₁ =>
          cases w₂ with
          | top =>
            by_cases hv1 : v₁ = u₁
            · simp [mobiusTarget, hv1] at heq
            · simp only [mobiusTarget, hv1, ↓reduceIte] at heq
              have hcoe : (v₁ - u₂) / (v₁ - u₁) = 1 := WithTop.coe_injective heq
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              rw [div_eq_iff hv1', one_mul] at hcoe
              exact absurd (by linear_combination hcoe : u₁ - u₂ = 0) h12'
          | coe v₂ =>
            by_cases hv1 : v₁ = u₁ <;> by_cases hv2 : v₂ = u₁
            · rw [hv1, hv2]
            · simp [mobiusTarget, hv1, hv2] at heq
            · simp [mobiusTarget, hv1, hv2] at heq
            · simp only [mobiusTarget, hv1, hv2, ↓reduceIte] at heq
              have hcoe := WithTop.coe_injective heq
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              rw [div_eq_div_iff hv1' hv2'] at hcoe
              have hfac : (u₁ - u₂) * (v₂ - v₁) = 0 := by linear_combination hcoe
              have hv : v₂ - v₁ = 0 := (mul_eq_zero.mp hfac).resolve_left h12'
              exact congrArg _ (sub_eq_zero.mp hv).symm
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        have hc0 : (u₃ - u₁) / (u₃ - u₂) ≠ 0 := div_ne_zero h31 h32
        cases w₁ with
        | top =>
          cases w₂ with
          | top => rfl
          | coe v₂ =>
            by_cases hv2 : v₂ = u₁
            · simp [mobiusTarget, hv2] at heq
            · simp only [mobiusTarget, hv2, ↓reduceIte] at heq
              have hcoe := WithTop.coe_injective heq
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              have h1 : (v₂ - u₂) / (v₂ - u₁) = 1 :=
                mul_right_cancel₀ hc0 (by simpa using hcoe.symm :
                  ((v₂ - u₂) / (v₂ - u₁)) * ((u₃ - u₁) / (u₃ - u₂)) =
                    1 * ((u₃ - u₁) / (u₃ - u₂)))
              rw [div_eq_iff hv2', one_mul] at h1
              exact absurd (by linear_combination h1 : u₁ - u₂ = 0) h12'
        | coe v₁ =>
          cases w₂ with
          | top =>
            by_cases hv1 : v₁ = u₁
            · simp [mobiusTarget, hv1] at heq
            · simp only [mobiusTarget, hv1, ↓reduceIte] at heq
              have hcoe := WithTop.coe_injective heq
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              have h1 : (v₁ - u₂) / (v₁ - u₁) = 1 :=
                mul_right_cancel₀ hc0 (by simpa using hcoe)
              rw [div_eq_iff hv1', one_mul] at h1
              exact absurd (by linear_combination h1 : u₁ - u₂ = 0) h12'
          | coe v₂ =>
            by_cases hv1 : v₁ = u₁ <;> by_cases hv2 : v₂ = u₁
            · rw [hv1, hv2]
            · simp only [mobiusTarget, hv1, hv2, ↓reduceIte] at heq
              exact (WithTop.top_ne_coe heq).elim
            · simp only [mobiusTarget, hv1, hv2, ↓reduceIte] at heq
              exact (WithTop.coe_ne_top heq).elim
            · simp only [mobiusTarget, hv1, hv2, ↓reduceIte] at heq
              have hcoe := WithTop.coe_injective heq
              have hfrac := mul_right_cancel₀ hc0 hcoe
              have hv1' : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr hv1
              have hv2' : v₂ - u₁ ≠ 0 := sub_ne_zero.mpr hv2
              rw [div_eq_div_iff hv1' hv2'] at hfrac
              have hfac : (u₁ - u₂) * (v₂ - v₁) = 0 := by linear_combination hfrac
              have hv : v₂ - v₁ = 0 := (mul_eq_zero.mp hfac).resolve_left h12'
              exact congrArg _ (sub_eq_zero.mp hv).symm

end MobiusAlgebraic

section MobiusNormalization

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Characteristic invariance under `mobiusFun a₁ a₂ a₃`:
`T(r, mobiusFun a₁ a₂ a₃ f) - T(r, f) = S(r, f)` whenever `f` is nonconstant and `a₁, a₂, a₃` are
distinct small targets with respect to `f`. -/
theorem characteristic_mobiusFun_sub_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ : WithTop (MeromorphicFun K)} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃) :
    IsSmallError f (fun r ↦ characteristic (mobiusFun a₁ a₂ a₃ f) r - characteristic f r) := by
  have hmul_small : ∀ {u s : MeromorphicFun K}, s ≠ 0 →
      IsSmallFun f (s : WithTop (MeromorphicFun K)) →
      IsSmallError f (fun r ↦ characteristic (u * s) r - characteristic u r) := by
    intro u s hs0 hs
    have hsinv : IsSmallFun f ((s⁻¹ : MeromorphicFun K) : WithTop (MeromorphicFun K)) := hs.inv hf
    refine isSmallError_of_eventually_abs_le
      (S := fun r ↦ characteristic s r + characteristic s⁻¹ r) ?_
      ((isSmallFun_coe_iff.mp hs).add (isSmallFun_coe_iff.mp hsinv))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [abs_le]
    have h1 := characteristic_mul_le u s hr
    have h2 : characteristic u r ≤ characteristic (u * s) r + characteristic s⁻¹ r := by
      simpa [mul_inv_cancel_right₀ hs0] using characteristic_mul_le (u * s) s⁻¹ hr
    have hs0' := characteristic_nonneg s hr
    have hsi0' := characteristic_nonneg s⁻¹ hr
    constructor <;> linarith
  have hadd_small : ∀ {u s : MeromorphicFun K},
      IsSmallFun f (s : WithTop (MeromorphicFun K)) →
      IsSmallError f (fun r ↦ characteristic (u + s) r - characteristic u r) := by
    intro u s hs
    refine isSmallError_of_eventually_abs_le (S := characteristic s) ?_ (isSmallFun_coe_iff.mp hs)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [abs_le]
    have h1 := characteristic_add_le u s hr
    have h2 : characteristic u r ≤ characteristic (u + s) r + characteristic s r := by
      simpa [add_sub_cancel_right, characteristic_neg] using characteristic_sub_le (u + s) s hr
    constructor <;> linarith
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ =>
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        have hs32 : IsSmallFun f (((u₃ - u₂)⁻¹ : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
          (hs₃.sub hs₂).inv hf
        have h1 : IsSmallError f
            (fun r ↦ characteristic ((f - u₂) * (u₃ - u₂)⁻¹) r - characteristic (f - u₂) r) :=
          hmul_small (inv_ne_zero h32) hs32
        have h2 : IsSmallError f (fun r ↦ characteristic (f + (-u₂)) r - characteristic f r) :=
          hadd_small hs₂.neg
        have heq : (fun r ↦ characteristic (mobiusFun ⊤ u₂ u₃ f) r - characteristic f r) =
            fun r ↦ (characteristic ((f - u₂) * (u₃ - u₂)⁻¹) r - characteristic (f - u₂) r) +
              (characteristic (f + (-u₂)) r - characteristic f r) := by
          funext r
          simp only [mobiusFun, div_eq_mul_inv, sub_eq_add_neg]
          ring
        rw [heq]
        exact h1.add h2
  | coe u₁ =>
    have hfu₁ : f - u₁ ≠ 0 := fun h0 ↦ not_isSmallFun_self hf ((sub_eq_zero.mp h0) ▸ hs₁)
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        have h1 : IsSmallError f
            (fun r ↦ characteristic ((f - u₁)⁻¹ * (u₃ - u₁)) r - characteristic (f - u₁)⁻¹ r) :=
          hmul_small h31 (hs₃.sub hs₁)
        have h2 : IsSmallError f (fun r ↦ characteristic (f - u₁)⁻¹ r - characteristic f r) := by
          simpa using target_characteristic_sub_isSmallError hf hs₁
        have heq : (fun r ↦ characteristic (mobiusFun u₁ ⊤ u₃ f) r - characteristic f r) =
            fun r ↦ (characteristic ((f - u₁)⁻¹ * (u₃ - u₁)) r - characteristic (f - u₁)⁻¹ r) +
              (characteristic (f - u₁)⁻¹ r - characteristic f r) := by
          funext r
          simp only [mobiusFun]
          have : (u₃ - u₁) / (f - u₁) = (f - u₁)⁻¹ * (u₃ - u₁) := by ring
          rw [this]
          ring
        rw [heq]
        exact h1.add h2
    | coe u₂ =>
      have h12' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h12 (by rw [h]))
      have hdecomp : (f - u₂) / (f - u₁) = (f - u₁)⁻¹ * (u₁ - u₂) + 1 := by
        field_simp
        ring
      have hbase : IsSmallError f
          (fun r ↦ characteristic ((f - u₂) / (f - u₁)) r - characteristic f r) := by
        have h1 : IsSmallError f
            (fun r ↦ characteristic ((f - u₁)⁻¹ * (u₁ - u₂) + 1) r -
              characteristic ((f - u₁)⁻¹ * (u₁ - u₂)) r) :=
          hadd_small (isSmallFun_one hf)
        have h2 : IsSmallError f
            (fun r ↦ characteristic ((f - u₁)⁻¹ * (u₁ - u₂)) r - characteristic (f - u₁)⁻¹ r) :=
          hmul_small h12' (hs₁.sub hs₂)
        have h3 : IsSmallError f (fun r ↦ characteristic (f - u₁)⁻¹ r - characteristic f r) := by
          simpa using target_characteristic_sub_isSmallError hf hs₁
        have heq : (fun r ↦ characteristic ((f - u₂) / (f - u₁)) r - characteristic f r) =
            fun r ↦ (characteristic ((f - u₁)⁻¹ * (u₁ - u₂) + 1) r -
                characteristic ((f - u₁)⁻¹ * (u₁ - u₂)) r) +
              ((characteristic ((f - u₁)⁻¹ * (u₁ - u₂)) r - characteristic (f - u₁)⁻¹ r) +
                (characteristic (f - u₁)⁻¹ r - characteristic f r)) := by
          funext r
          rw [hdecomp]
          ring
        rw [heq]
        exact h1.add (h2.add h3)
      cases a₃ with
      | top => simpa [mobiusFun] using hbase
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        have hc0 : (u₃ - u₁) / (u₃ - u₂) ≠ 0 := div_ne_zero h31 h32
        have hcs : IsSmallFun f (((u₃ - u₁) / (u₃ - u₂) : MeromorphicFun K) : WithTop _) :=
          (hs₃.sub hs₁).div hf (hs₃.sub hs₂)
        have h1 : IsSmallError f
            (fun r ↦ characteristic (((f - u₂) / (f - u₁)) * ((u₃ - u₁) / (u₃ - u₂))) r -
              characteristic ((f - u₂) / (f - u₁)) r) :=
          hmul_small hc0 hcs
        have heq : (fun r ↦ characteristic (mobiusFun u₁ u₂ u₃ f) r - characteristic f r) =
            fun r ↦ (characteristic (((f - u₂) / (f - u₁)) * ((u₃ - u₁) / (u₃ - u₂))) r -
                characteristic ((f - u₂) / (f - u₁)) r) +
              (characteristic ((f - u₂) / (f - u₁)) r - characteristic f r) := by
          funext r
          simp only [mobiusFun]
          ring
        rw [heq]
        exact h1.add hbase

/-- `mobiusFun a₁ a₂ a₃ f` is nonconstant whenever `f` is nonconstant and `a₁, a₂, a₃` are
distinct small functions with respect to `f`. -/
theorem mobiusFun_not_isConst {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ : WithTop (MeromorphicFun K)} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃) :
    ¬ (mobiusFun a₁ a₂ a₃ f).IsConst := by
  intro hconst
  rcases isConst_def.mp hconst with ⟨c, hc⟩
  have hdiff := characteristic_mobiusFun_sub_isSmallError hf h12 h13 h23 hs₁ hs₂ hs₃
  have hsmall_c : IsSmallError f (characteristic (mobiusFun a₁ a₂ a₃ f)) := by
    rw [hc]
    exact isSmallFun_coe_iff.mp (isSmallFun_algebraMap hf c)
  have hself : IsSmallError f (characteristic f) := by
    simpa using hsmall_c.sub hdiff
  exact not_isSmallFun_self hf (isSmallFun_coe_iff.mpr hself)

/-- `IsSmallError (mobiusFun a₁ a₂ a₃ f) S ↔ IsSmallError f S`. -/
theorem isSmallError_mobiusFun_iff {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ : WithTop (MeromorphicFun K)} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃) {S : ℝ → ℝ} :
    IsSmallError (mobiusFun a₁ a₂ a₃ f) S ↔ IsSmallError f S :=
  (isSmallError_iff_of_characteristic_sub hf
    (mobiusFun_not_isConst hf h12 h13 h23 hs₁ hs₂ hs₃)
    (characteristic_mobiusFun_sub_isSmallError hf h12 h13 h23 hs₁ hs₂ hs₃)).symm

/-- `mobiusTarget a₁ a₂ a₃` maps small functions of `f` to small functions of
`mobiusFun a₁ a₂ a₃ f`. -/
theorem isSmallFun_mobiusTarget {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    IsSmallFun (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b) := by
  classical
  rw [isSmallFun_def, isSmallError_mobiusFun_iff hf h12 h13 h23 hs₁ hs₂ hs₃, ← isSmallFun_def]
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ =>
        cases b with
        | top => simp [mobiusTarget]
        | coe v =>
          simp only [mobiusTarget]
          exact (hsb.sub hs₂).div hf (hs₃.sub hs₂)
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ =>
        cases b with
        | top => simp [mobiusTarget]
        | coe v =>
          simp only [mobiusTarget]
          split_ifs
          · exact isSmallFun_top f
          · exact (hs₃.sub hs₁).div hf (hsb.sub hs₁)
    | coe u₂ =>
      cases a₃ with
      | top =>
        cases b with
        | top =>
          simp only [mobiusTarget]
          exact isSmallFun_one hf
        | coe v =>
          simp only [mobiusTarget]
          split_ifs
          · exact isSmallFun_top f
          · exact (hsb.sub hs₂).div hf (hsb.sub hs₁)
      | coe u₃ =>
        cases b with
        | top =>
          simp only [mobiusTarget]
          exact (hs₃.sub hs₁).div hf (hs₃.sub hs₂)
        | coe v =>
          simp only [mobiusTarget]
          split_ifs
          · exact isSmallFun_top f
          · exact ((hsb.sub hs₂).div hf (hsb.sub hs₁)).mul ((hs₃.sub hs₁).div hf (hs₃.sub hs₂))

/-- Affine transformation law for `targetRecip` under a Möbius normalization:
for any distinct small targets `a₁, a₂, a₃` and any small target `b`, there exist small functions
`c ≠ 0` and `d` depending only on `(a₁, a₂, a₃, b)` such that for every `u ∉ {a₁, b}`,
`targetRecip (mobiusFun a₁ a₂ a₃ u) (mobiusTarget a₁ a₂ a₃ b) = c * targetRecip u b + d`. -/
theorem exists_mobius_targetRecip_affine {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    ∃ c d : MeromorphicFun K,
      c ≠ 0 ∧
      IsSmallFun f (c : WithTop (MeromorphicFun K)) ∧
      IsSmallFun f (d : WithTop (MeromorphicFun K)) ∧
      (∀ u : MeromorphicFun K,
        (u : WithTop (MeromorphicFun K)) ≠ a₁ →
        (u : WithTop (MeromorphicFun K)) ≠ b →
        targetRecip (mobiusFun a₁ a₂ a₃ u) (mobiusTarget a₁ a₂ a₃ b) =
          c * targetRecip u b + d) := by
  classical
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl h12
    | coe u₂ =>
      cases a₃ with
      | top => exact absurd rfl h13
      | coe u₃ =>
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        cases b with
        | top =>
          refine ⟨(u₃ - u₂)⁻¹, -u₂ / (u₃ - u₂), inv_ne_zero h32,
            (hs₃.sub hs₂).inv hf, hs₂.neg.div hf (hs₃.sub hs₂), fun u _ _ ↦ ?_⟩
          simp only [mobiusTarget, mobiusFun, targetRecip_top]
          ring
        | coe v =>
          refine ⟨u₃ - u₂, 0, h32, hs₃.sub hs₂, isSmallFun_zero f, fun u _ huv ↦ ?_⟩
          have huv' : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (by rw [h]))
          simp only [mobiusTarget, mobiusFun, targetRecip_coe, add_zero]
          have hden : (u - u₂) / (u₃ - u₂) - (v - u₂) / (u₃ - u₂) = (u - v) / (u₃ - u₂) := by
            field_simp
            ring
          rw [hden, inv_div]
          ring
  | coe u₁ =>
    cases a₂ with
    | top =>
      cases a₃ with
      | top => exact absurd rfl h23
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        cases b with
        | top =>
          refine ⟨(u₃ - u₁)⁻¹, -u₁ / (u₃ - u₁), inv_ne_zero h31,
            (hs₃.sub hs₁).inv hf, hs₁.neg.div hf (hs₃.sub hs₁), fun u hu₁ _ ↦ ?_⟩
          have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
          simp only [mobiusTarget, mobiusFun, targetRecip_coe, targetRecip_top, sub_zero]
          field_simp
          ring
        | coe v =>
          by_cases hvu₁ : v = u₁
          · rw [hvu₁]
            refine ⟨u₃ - u₁, 0, h31, hs₃.sub hs₁, isSmallFun_zero f, fun u _ _ ↦ ?_⟩
            simp only [mobiusTarget, mobiusFun, ↓reduceIte, targetRecip_top, targetRecip_coe,
              add_zero]
            ring
          · have hv1 : v - u₁ ≠ 0 := sub_ne_zero.mpr hvu₁
            refine ⟨-((v - u₁) * (v - u₁) / (u₃ - u₁)), -((v - u₁) / (u₃ - u₁)),
              neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hv1 hv1) h31),
              (((hsb.sub hs₁).mul (hsb.sub hs₁)).div hf (hs₃.sub hs₁)).neg,
              ((hsb.sub hs₁).div hf (hs₃.sub hs₁)).neg, fun u hu₁ huv ↦ ?_⟩
            have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
            have huv' : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (by rw [h]))
            simp only [mobiusTarget, mobiusFun, hvu₁, ↓reduceIte, targetRecip_coe]
            have hden : (u₃ - u₁) / (u - u₁) - (u₃ - u₁) / (v - u₁) =
                -((u₃ - u₁) * (u - v)) / ((u - u₁) * (v - u₁)) := by
              field_simp
              ring
            rw [hden, inv_div]
            field_simp
            ring
    | coe u₂ =>
      have h12' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h12 (by rw [h]))
      cases a₃ with
      | top =>
        cases b with
        | top =>
          refine ⟨(u₁ - u₂)⁻¹, -u₁ / (u₁ - u₂), inv_ne_zero h12',
            (hs₁.sub hs₂).inv hf, hs₁.neg.div hf (hs₁.sub hs₂), fun u hu₁ _ ↦ ?_⟩
          have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
          simp only [mobiusTarget, mobiusFun, targetRecip_coe, targetRecip_top]
          have hden : (u - u₂) / (u - u₁) - 1 = (u₁ - u₂) / (u - u₁) := by
            field_simp
            ring
          rw [hden, inv_div]
          ring
        | coe v =>
          by_cases hvu₁ : v = u₁
          · rw [hvu₁]
            refine ⟨u₁ - u₂, 1, h12', hs₁.sub hs₂, isSmallFun_one hf, fun u hu₁ _ ↦ ?_⟩
            have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
            simp only [mobiusTarget, mobiusFun, ↓reduceIte, targetRecip_top, targetRecip_coe]
            field_simp
            ring
          · have hv1 : v - u₁ ≠ 0 := sub_ne_zero.mpr hvu₁
            refine ⟨-((v - u₁) * (v - u₁) / (u₁ - u₂)), -((v - u₁) / (u₁ - u₂)),
              neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hv1 hv1) h12'),
              (((hsb.sub hs₁).mul (hsb.sub hs₁)).div hf (hs₁.sub hs₂)).neg,
              ((hsb.sub hs₁).div hf (hs₁.sub hs₂)).neg, fun u hu₁ huv ↦ ?_⟩
            have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
            have huv' : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (by rw [h]))
            simp only [mobiusTarget, mobiusFun, hvu₁, ↓reduceIte, targetRecip_coe]
            have hden : (u - u₂) / (u - u₁) - (v - u₂) / (v - u₁) =
                -((u₁ - u₂) * (u - v)) / ((u - u₁) * (v - u₁)) := by
              field_simp
              ring
            rw [hden, inv_div]
            field_simp
            ring
      | coe u₃ =>
        have h31 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        have h32 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h23 (by rw [h]))
        have hscale0 : (u₃ - u₁) / (u₃ - u₂) ≠ 0 := div_ne_zero h31 h32
        have hscale_sm : IsSmallFun f (((u₃ - u₁) / (u₃ - u₂) : MeromorphicFun K) : WithTop _) :=
          (hs₃.sub hs₁).div hf (hs₃.sub hs₂)
        cases b with
        | top =>
          refine ⟨((u₁ - u₂) * ((u₃ - u₁) / (u₃ - u₂)))⁻¹,
            -u₁ / ((u₁ - u₂) * ((u₃ - u₁) / (u₃ - u₂))),
            inv_ne_zero (mul_ne_zero h12' hscale0),
            ((hs₁.sub hs₂).mul hscale_sm).inv hf,
            hs₁.neg.div hf ((hs₁.sub hs₂).mul hscale_sm), fun u hu₁ _ ↦ ?_⟩
          have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
          simp only [mobiusTarget, mobiusFun, targetRecip_coe, targetRecip_top]
          have hden : ((u - u₂) / (u - u₁)) * ((u₃ - u₁) / (u₃ - u₂)) - (u₃ - u₁) / (u₃ - u₂) =
              ((u₁ - u₂) * ((u₃ - u₁) / (u₃ - u₂))) / (u - u₁) := by
            field_simp
            ring
          rw [hden, inv_div]
          ring
        | coe v =>
          by_cases hvu₁ : v = u₁
          · rw [hvu₁]
            refine ⟨(u₁ - u₂) * ((u₃ - u₁) / (u₃ - u₂)), (u₃ - u₁) / (u₃ - u₂),
              mul_ne_zero h12' hscale0, (hs₁.sub hs₂).mul hscale_sm, hscale_sm,
              fun u hu₁ _ ↦ ?_⟩
            have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
            simp only [mobiusTarget, mobiusFun, ↓reduceIte, targetRecip_top, targetRecip_coe]
            field_simp
            ring
          · have hv1 : v - u₁ ≠ 0 := sub_ne_zero.mpr hvu₁
            let κ : MeromorphicFun K := (u₁ - u₂) * ((u₃ - u₁) / (u₃ - u₂))
            have hκ0 : κ ≠ 0 := mul_ne_zero h12' hscale0
            have hκs : IsSmallFun f (κ : WithTop (MeromorphicFun K)) :=
              (hs₁.sub hs₂).mul hscale_sm
            refine ⟨-((v - u₁) * (v - u₁) / κ), -((v - u₁) / κ),
              neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hv1 hv1) hκ0),
              (((hsb.sub hs₁).mul (hsb.sub hs₁)).div hf hκs).neg,
              ((hsb.sub hs₁).div hf hκs).neg, fun u hu₁ huv ↦ ?_⟩
            have hu₁' : u - u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₁ (by rw [h]))
            have huv' : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (by rw [h]))
            simp only [mobiusTarget, mobiusFun, hvu₁, ↓reduceIte, targetRecip_coe]
            have hden : ((u - u₂) / (u - u₁)) * ((u₃ - u₁) / (u₃ - u₂)) -
                  ((v - u₂) / (v - u₁)) * ((u₃ - u₁) / (u₃ - u₂)) =
                -(κ * (u - v)) / ((u - u₁) * (v - u₁)) := by
              dsimp only [κ]
              field_simp
              ring
            rw [hden, inv_div]
            field_simp
            ring

omit [IsUltrametricDist K] [IsAlgClosed K] in
/-- Pointwise pole-order invariance under affine transformation `u ↦ c * u + d` (`c ≠ 0`):
at every `z : K` with `poleOrder c z = 0`, `zeroOrder c z = 0`, and `poleOrder d z = 0`,
`poleOrder (c * u + d) z = poleOrder u z`. -/
theorem poleOrder_mul_add_eq_of_regular {c d u : MeromorphicFun K} (hc : c ≠ 0) {z : K}
    (hcp : poleOrder c z = 0) (hcz : zeroOrder c z = 0) (hdp : poleOrder d z = 0) :
    poleOrder (c * u + d) z = poleOrder u z := by
  have hcdiv : divOrder c z = 0 := by
    rw [divOrder_eq_zeroOrder_sub_poleOrder, hcz, hcp]; rfl
  have hdd : 0 ≤ divOrder d z := by
    rw [poleOrder_def] at hdp; omega
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [mul_zero, zero_add, poleOrder_zero, hdp]
  · have hcu : c * u ≠ 0 := mul_ne_zero hc hu
    have hcudiv : divOrder (c * u) z = divOrder u z := by
      rw [divOrder_mul hc hu z, hcdiv, zero_add]
    by_cases hup : 0 < poleOrder u z
    · have hu_neg : divOrder u z < 0 := by
        rw [poleOrder_def] at hup; omega
      have hne : divOrder (c * u) z ≠ divOrder d z := by omega
      rcases eq_or_ne d 0 with rfl | hd
      · simp only [add_zero, poleOrder_def, hcudiv]
      · rw [poleOrder_def, divOrder_add_eq_min hcu hd z hne, hcudiv, min_eq_left (by omega),
          ← poleOrder_def]
    · have hup0 : poleOrder u z = 0 := Nat.eq_zero_of_not_pos hup
      have hge0 : 0 ≤ divOrder (c * u) z := by
        rw [hcudiv]; rw [poleOrder_def] at hup0; omega
      rw [hup0]
      have hle := poleOrder_add_le_max (c * u) d z
      have hcup : poleOrder (c * u) z = 0 := by rw [poleOrder_def]; omega
      rw [hcup, hdp, max_self] at hle
      exact Nat.eq_zero_of_le_zero hle

/-- Bounded-weight valence invariance under `mobiusFun` / `mobiusTarget`: for any weight `w : ℕ → ℕ`
with `w 0 = 0` and `∀ m, w m ≤ 1` (covering reduced valence, `truncLEWeight k`, and
`truncGTWeight k`), `|N_w(r, 1/(L f - L b)) - N_w(r, 1/(f - b))| = S(r, f)`. -/
theorem weightedValence_mobiusFun_sub_isSmallError {w : ℕ → ℕ} (hw0 : w 0 = 0)
    (hw1 : ∀ m : ℕ, w m ≤ 1) {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    IsSmallError f (fun r ↦
      weightedValence w (targetRecip (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b)) r -
        weightedValence w (targetRecip f b) r) := by
  obtain ⟨c, d, hc0, hcs, hds, haff⟩ :=
    exists_mobius_targetRecip_affine hf h12 h13 h23 hs₁ hs₂ hs₃ hsb
  have hf1 : (f : WithTop (MeromorphicFun K)) ≠ a₁ := fun h ↦
    not_isSmallFun_self hf (h ▸ hs₁)
  have hfb : (f : WithTop (MeromorphicFun K)) ≠ b := fun h ↦
    not_isSmallFun_self hf (h ▸ hsb)
  have heq := haff f hf1 hfb
  have hS : IsSmallError f
      (fun r ↦ reducedValence c r + reducedValence c⁻¹ r + reducedValence d r) :=
    (hcs.reducedValence.add (hcs.inv hf).reducedValence).add hds.reducedValence
  refine isSmallError_of_eventually_abs_le ?_ hS
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  rw [heq, abs_le]
  let red : ℕ → ℕ := fun m ↦ if m = 0 then 0 else 1
  have hpt : ∀ z : K,
      |(w (poleOrder (c * targetRecip f b + d) z) : ℝ) - (w (poleOrder (targetRecip f b) z) : ℝ)| ≤
        (red (poleOrder c z) : ℝ) + (red (poleOrder c⁻¹ z) : ℝ) + (red (poleOrder d z) : ℝ) := by
    intro z
    by_cases hreg : poleOrder c z = 0 ∧ zeroOrder c z = 0 ∧ poleOrder d z = 0
    · rw [poleOrder_mul_add_eq_of_regular hc0 hreg.1 hreg.2.1 hreg.2.2, sub_self, abs_zero]
      positivity
    · have h1 : (1 : ℝ) ≤ (red (poleOrder c z) : ℝ) + (red (poleOrder c⁻¹ z) : ℝ) +
          (red (poleOrder d z) : ℝ) := by
        rw [poleOrder_inv]
        have hnn1 : (0 : ℝ) ≤ (red (poleOrder c z) : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ (red (zeroOrder c z) : ℝ) := Nat.cast_nonneg _
        have hnn3 : (0 : ℝ) ≤ (red (poleOrder d z) : ℝ) := Nat.cast_nonneg _
        by_cases h1' : poleOrder c z = 0
        · by_cases h2' : zeroOrder c z = 0
          · have h3' : poleOrder d z ≠ 0 := fun h3' ↦ hreg ⟨h1', h2', h3'⟩
            have : (red (poleOrder d z) : ℝ) = 1 := by simp [red, h3']
            linarith
          · have : (red (zeroOrder c z) : ℝ) = 1 := by simp [red, h2']
            linarith
        · have : (red (poleOrder c z) : ℝ) = 1 := by simp [red, h1']
          linarith
      have hwA : (w (poleOrder (c * targetRecip f b + d) z) : ℝ) ≤ 1 := by exact_mod_cast hw1 _
      have hwB : (w (poleOrder (targetRecip f b) z) : ℝ) ≤ 1 := by exact_mod_cast hw1 _
      have hwA0 : (0 : ℝ) ≤ w (poleOrder (c * targetRecip f b + d) z) := Nat.cast_nonneg _
      have hwB0 : (0 : ℝ) ≤ w (poleOrder (targetRecip f b) z) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
  have hupper :
      weightedValence w (c * targetRecip f b + d) r - weightedValence w (targetRecip f b) r ≤
        reducedValence c r + reducedValence c⁻¹ r + reducedValence d r := by
    let v : Fin 4 → ℕ → ℕ
      | 0 => w
      | 1 => red
      | 2 => red
      | 3 => red
    let g : Fin 4 → MeromorphicFun K
      | 0 => targetRecip f b
      | 1 => c
      | 2 => c⁻¹
      | 3 => d
    have h := sum_weightedValence_le_of_pointwise
      (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 4)))
      (a := fun _ ↦ 1) (w := fun _ ↦ w) (u := fun _ ↦ c * targetRecip f b + d)
      (b := fun _ ↦ 1) (v := v) (f := g)
      (fun _ _ ↦ hw0)
      (fun j _ ↦ by fin_cases j <;> simp [v, hw0, red])
      (fun z ↦ by
        simp only [Finset.sum_singleton, Fin.sum_univ_four, one_mul, v, g]
        have := (abs_le.mp (hpt z)).2
        linarith) hr
    simp only [Finset.sum_singleton, Fin.sum_univ_four, one_mul, v, g, red,
      ← reducedValence_def] at h
    linarith
  have hlower :
      weightedValence w (targetRecip f b) r - weightedValence w (c * targetRecip f b + d) r ≤
        reducedValence c r + reducedValence c⁻¹ r + reducedValence d r := by
    let v : Fin 4 → ℕ → ℕ
      | 0 => w
      | 1 => red
      | 2 => red
      | 3 => red
    let g : Fin 4 → MeromorphicFun K
      | 0 => c * targetRecip f b + d
      | 1 => c
      | 2 => c⁻¹
      | 3 => d
    have h := sum_weightedValence_le_of_pointwise
      (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 4)))
      (a := fun _ ↦ 1) (w := fun _ ↦ w) (u := fun _ ↦ targetRecip f b)
      (b := fun _ ↦ 1) (v := v) (f := g)
      (fun _ _ ↦ hw0)
      (fun j _ ↦ by fin_cases j <;> simp [v, hw0, red])
      (fun z ↦ by
        simp only [Finset.sum_singleton, Fin.sum_univ_four, one_mul, v, g]
        have := (abs_le.mp (hpt z)).1
        linarith) hr
    simp only [Finset.sum_singleton, Fin.sum_univ_four, one_mul, v, g, red,
      ← reducedValence_def] at h
    linarith
  constructor <;> linarith

/-- Reduced valence invariance under `mobiusFun` / `mobiusTarget`:
`\overline{N}(r, 1/(L f - L b)) - \overline{N}(r, 1/(f - b)) = S(r, f)`. -/
theorem targetReducedValence_mobiusFun_sub_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    IsSmallError f (fun r ↦
      targetReducedValence (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b) r -
        targetReducedValence f b r) := by
  simpa only [targetReducedValence_def, reducedValence_def] using
    weightedValence_mobiusFun_sub_isSmallError (w := fun m ↦ if m = 0 then 0 else 1)
      (by simp) (fun m ↦ by split_ifs <;> omega) hf h12 h13 h23 hs₁ hs₂ hs₃ hsb

/-- Truncated `\overline{N}_{k)}` invariance under `mobiusFun` / `mobiusTarget`. -/
theorem targetReducedValenceLE_mobiusFun_sub_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)} (k : ℕ∞)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    IsSmallError f (fun r ↦
      targetReducedValenceLE (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b) k r -
        targetReducedValenceLE f b k r) := by
  simpa only [targetReducedValenceLE_def] using
    weightedValence_mobiusFun_sub_isSmallError (w := truncLEWeight k)
      (truncLEWeight_zero k) (truncLEWeight_le_one k)
      hf h12 h13 h23 hs₁ hs₂ hs₃ hsb

/-- Truncated `\overline{N}_{(k+1}` invariance under `mobiusFun` / `mobiusTarget`. -/
theorem targetReducedValenceGT_mobiusFun_sub_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)} (k : ℕ∞)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hs₁ : IsSmallFun f a₁) (hs₂ : IsSmallFun f a₂) (hs₃ : IsSmallFun f a₃)
    (hsb : IsSmallFun f b) :
    IsSmallError f (fun r ↦
      targetReducedValenceGT (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b) k r -
        targetReducedValenceGT f b k r) := by
  simpa only [targetReducedValenceGT_def] using
    weightedValence_mobiusFun_sub_isSmallError (w := truncGTWeight k)
      (truncGTWeight_zero k) (truncGTWeight_le_one k)
      hf h12 h13 h23 hs₁ hs₂ hs₃ hsb

end MobiusNormalization

end Papers.arxiv_2111_08917
