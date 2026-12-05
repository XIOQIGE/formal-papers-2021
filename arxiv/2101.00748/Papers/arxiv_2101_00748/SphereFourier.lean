module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2101_00748.Defs

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Finite-Field Fourier Transform, Discrete Sphere Estimates, and Distance Smoothing

Normalized one- and two-variable discrete Fourier transforms on `Fin d → F`, Plancherel and
convolution identities for the algebraic distance kernel, point-count asymptotics and Kloosterman /
Salié Fourier decay bounds for discrete spheres in odd characteristic, and the resulting
Iosevich–Rudnev functional, single-edge, and finite-field Sobolev smoothing bounds
(`arXiv:2101.00748v1`).

All public declarations avoid decidable-equality assumptions on the ambient ring or field `F`.

## Main declarations

- **Normalized discrete Fourier transforms (`ffDFT`, `ffDFT2`)**:
  - `Papers.arxiv_2101_00748.ffDFT`, `Papers.arxiv_2101_00748.ffDFT2`: normalized Fourier
    transforms on `Fin d → F` and `(Fin d → F) × (Fin d → F)`.
  - `Papers.arxiv_2101_00748.ffDFT_zero`, `Papers.arxiv_2101_00748.ffDFT_zero_eq_of_nonneg`,
    `Papers.arxiv_2101_00748.norm_ffDFT_zero_of_nonneg`,
    `Papers.arxiv_2101_00748.ffDFT_sphereIndicator_zero`,
    `Papers.arxiv_2101_00748.norm_ffDFT_sphereIndicator_zero`,
    `Papers.arxiv_2101_00748.ffDFT2_zero_zero`,
    `Papers.arxiv_2101_00748.ffDFT2_zero_zero_eq_of_nonneg`,
    `Papers.arxiv_2101_00748.norm_ffDFT2_zero_zero_of_nonneg`,
    `Papers.arxiv_2101_00748.ffDFT2_zero_right`, `Papers.arxiv_2101_00748.ffDFT2_zero_left`:
    zero-frequency evaluations and marginal identities.
  - `Papers.arxiv_2101_00748.sum_ffDFT_mul_addChar`,
    `Papers.arxiv_2101_00748.sum_ffDFT_mul_conj`,
    `Papers.arxiv_2101_00748.sum_norm_ffDFT_sq`,
    `Papers.arxiv_2101_00748.sum_norm_ffDFT_sq_ne_zero`,
    `Papers.arxiv_2101_00748.sum_norm_ffDFT2_sq`: Fourier inversion and Plancherel identities.
  - `Papers.arxiv_2101_00748.sum_distKernel_eq_ffDFT`,
    `Papers.arxiv_2101_00748.sum_double_distKernel_eq_ffDFT2`: Fourier expansions of single and
    double algebraic distance-kernel bilinear forms.
- **Discrete sphere cardinality bounds**:
  - `Papers.arxiv_2101_00748.abs_ncard_sphereSet_sub_le_half`,
    `Papers.arxiv_2101_00748.sphere_bounds_nonzero`,
    `Papers.arxiv_2101_00748.ncard_sphereSet_two_eq`,
    `Papers.arxiv_2101_00748.ncard_sphereSet_le`,
    `Papers.arxiv_2101_00748.abs_sq_ncard_sphereSet_sub_le`,
    `Papers.arxiv_2101_00748.abs_sq_ncard_sphereSet_two_sub_le`.
- **Discrete sphere Fourier decay**:
  - `Papers.arxiv_2101_00748.norm_ffDFT_sphereIndicator_le`: sharp $2 |F|^{-(d+1)/2}$ bound at
    nonzero frequencies via Gauss sums and Weil / Salié bounds.
- **Iosevich–Rudnev functional bound, edge count, and smoothing**:
  - `Papers.arxiv_2101_00748.abs_sum_distKernel_sub_le`,
    `Papers.arxiv_2101_00748.distPathCount_one_eq_sum_distKernel`,
    `Papers.arxiv_2101_00748.abs_distPathCount_one_sub_le`,
    `Papers.arxiv_2101_00748.abs_l2Inner_zeroMeanEdgeOp_sqDist_le`,
    `Papers.arxiv_2101_00748.isSmoothingOfOrder_sqDist`.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`):
  - Section 1 (`main.tex:126-131`, , ):
    `abs_sum_distKernel_sub_le`, `distPathCount_one_eq_sum_distKernel`,
    `abs_distPathCount_one_sub_le`.
  - Section 1 (`main.tex:258-270`, , ):
    `abs_l2Inner_zeroMeanEdgeOp_sqDist_le`, `isSmoothingOfOrder_sqDist`.
  - Section 3 (`main.tex:462-493`, ):
    `abs_ncard_sphereSet_sub_le_half`, `sphere_bounds_nonzero`, `ncard_sphereSet_two_eq`,
    `ncard_sphereSet_le`, `abs_sq_ncard_sphereSet_sub_le`, `abs_sq_ncard_sphereSet_two_sub_le`,
    `norm_ffDFT_sphereIndicator_le`.
  - Section 3 (`main.tex:501-560`): `ffDFT`, `ffDFT2`, `ffDFT2_zero_right`, `ffDFT2_zero_left`,
    `sum_ffDFT_mul_addChar`, `sum_norm_ffDFT_sq`, `sum_norm_ffDFT2_sq`,
    `sum_distKernel_eq_ffDFT`, `sum_double_distKernel_eq_ffDFT2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Normalized discrete Fourier transform on `Fin d → F` and `(Fin d → F) × (Fin d → F)` -/

section DFTDefs

variable {F : Type*} [CommRing F] [Fintype F] {d : ℕ}

/-- Normalized discrete Fourier transform
$\widehat{f}(m) = |F|^{-d} \sum_{x \in F^d} f(x)\,\psi(-x \cdot m)$ of a real-valued function on
`Fin d → F` with respect to an additive character `ψ : AddChar F ℂ`. -/
noncomputable def ffDFT (ψ : AddChar F ℂ) (f : (Fin d → F) → ℝ) (m : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * ψ (-(x ⬝ᵥ m))

theorem ffDFT_def (ψ : AddChar F ℂ) (f : (Fin d → F) → ℝ) (m : Fin d → F) :
    ffDFT ψ f m = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * ψ (-(x ⬝ᵥ m)) := by
  rfl

/-- Normalized two-variable discrete Fourier transform
$\widehat{f}(m, \ell) = |F|^{-2d} \sum_{x, y \in F^d} f(x, y)\,\psi(-(x \cdot m + y \cdot \ell))$
of a real-valued function on `(Fin d → F) × (Fin d → F)`. -/
noncomputable def ffDFT2 (ψ : AddChar F ℂ) (f : (Fin d → F) × (Fin d → F) → ℝ)
    (m ℓ : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
    ∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (-(x ⬝ᵥ m + y ⬝ᵥ ℓ))

theorem ffDFT2_def (ψ : AddChar F ℂ) (f : (Fin d → F) × (Fin d → F) → ℝ) (m ℓ : Fin d → F) :
    ffDFT2 ψ f m ℓ =
      ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
        ∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (-(x ⬝ᵥ m + y ⬝ᵥ ℓ)) := by
  rfl

/-- At zero frequency, `ffDFT ψ f 0` is the normalized sum $|F|^{-d} \sum_x f(x)$. -/
@[simp, grind =] theorem ffDFT_zero (ψ : AddChar F ℂ) (f : (Fin d → F) → ℝ) :
    ffDFT ψ f 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) := by
  simp [ffDFT_def]

/-- For a nonnegative function `f`, `ffDFT ψ f 0` equals $|F|^{-d} \|f\|_{\ell^1}$ cast to `ℂ`. -/
theorem ffDFT_zero_eq_of_nonneg (ψ : AddChar F ℂ) {f : (Fin d → F) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ffDFT ψ f 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * (l1Norm f : ℂ) := by
  rw [ffDFT_zero, l1Norm_of_nonneg hf, Complex.ofReal_sum]

/-- For a nonnegative function `f`, the norm of `ffDFT ψ f 0` equals $|F|^{-d} \|f\|_{\ell^1}$. -/
theorem norm_ffDFT_zero_of_nonneg {ψ : AddChar F ℂ} {f : (Fin d → F) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ‖ffDFT ψ f 0‖ = (Fintype.card F : ℝ) ^ (-(d : ℤ)) * l1Norm f := by
  rw [ffDFT_zero_eq_of_nonneg ψ hf, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (l1Norm_nonneg f), zpow_neg, zpow_natCast]

/-- At zero frequency, `ffDFT ψ (sphereIndicator F d t) 0` equals $|F|^{-d}$ times the cardinality
of `sphereSet F d t`. -/
theorem ffDFT_sphereIndicator_zero (ψ : AddChar F ℂ) (t : F) :
    ffDFT ψ (sphereIndicator F d t) 0 =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ((sphereSet F d t).ncard : ℂ) := by
  rw [ffDFT_zero, ← Complex.ofReal_sum, sum_sphereIndicator_eq_ncard, Complex.ofReal_natCast]

/-- The norm of `ffDFT ψ (sphereIndicator F d t) 0` equals $|F|^{-d} |S_t|$. -/
theorem norm_ffDFT_sphereIndicator_zero (ψ : AddChar F ℂ) (t : F) :
    ‖ffDFT ψ (sphereIndicator F d t) 0‖ =
      (Fintype.card F : ℝ) ^ (-(d : ℤ)) * ((sphereSet F d t).ncard : ℝ) := by
  rw [norm_ffDFT_zero_of_nonneg (sphereIndicator_nonneg t),
    l1Norm_of_nonneg (sphereIndicator_nonneg t), sum_sphereIndicator_eq_ncard]

/-- At `(0, 0)`, `ffDFT2 ψ f 0 0` is the normalized double sum $|F|^{-2d} \sum_{x, y} f(x, y)$. -/
@[simp, grind =] theorem ffDFT2_zero_zero (ψ : AddChar F ℂ)
    (f : (Fin d → F) × (Fin d → F) → ℝ) :
    ffDFT2 ψ f 0 0 =
      ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
        ∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) := by
  simp [ffDFT2_def]

/-- For a nonnegative function `f`, `ffDFT2 ψ f 0 0` equals $|F|^{-2d} \|f\|_{\ell^1}$ cast to
`ℂ`. -/
theorem ffDFT2_zero_zero_eq_of_nonneg (ψ : AddChar F ℂ)
    {f : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ffDFT2 ψ f 0 0 = ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ * (l1Norm f : ℂ) := by
  rw [ffDFT2_zero_zero, l1Norm_of_nonneg hf, Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum]

/-- For a nonnegative function `f`, `‖ffDFT2 ψ f 0 0‖` equals $|F|^{-2d} \|f\|_{\ell^1}$. -/
theorem norm_ffDFT2_zero_zero_of_nonneg {ψ : AddChar F ℂ}
    {f : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ‖ffDFT2 ψ f 0 0‖ = (Fintype.card F : ℝ) ^ (-(2 * (d : ℤ))) * l1Norm f := by
  rw [ffDFT2_zero_zero_eq_of_nonneg ψ hf, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (l1Norm_nonneg f),
    show -(2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Right-marginal identity $\widehat{f}(m, 0) = |F|^{-d} \widehat{F}(m)$ for
$F(x) = \sum_y f(x, y)$. -/
theorem ffDFT2_zero_right (ψ : AddChar F ℂ) (f : (Fin d → F) × (Fin d → F) → ℝ)
    (m : Fin d → F) :
    ffDFT2 ψ f m 0 =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ (fun x ↦ ∑ y : Fin d → F, f (x, y)) m := by
  rw [ffDFT2_def, ffDFT_def, ← mul_assoc, ← mul_inv, ← pow_add, two_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [dotProduct_zero, add_zero, Complex.ofReal_sum, Finset.sum_mul]

/-- Left-marginal identity $\widehat{f}(0, \ell) = |F|^{-d} \widehat{F'}(\ell)$ for
$F'(y) = \sum_x f(x, y)$. -/
theorem ffDFT2_zero_left (ψ : AddChar F ℂ) (f : (Fin d → F) × (Fin d → F) → ℝ)
    (ℓ : Fin d → F) :
    ffDFT2 ψ f 0 ℓ =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ (fun y ↦ ∑ x : Fin d → F, f (x, y)) ℓ := by
  rw [ffDFT2_def, ffDFT_def, ← mul_assoc, ← mul_inv, ← pow_add, two_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [dotProduct_zero, zero_add, Complex.ofReal_sum, Finset.sum_mul]

private lemma star_ffDFT_apply (ψ : AddChar F ℂ) (f : (Fin d → F) → ℝ) (m : Fin d → F) :
    star (ffDFT ψ f m) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * ψ (x ⬝ᵥ m) := by
  rw [ffDFT_def, star_mul', star_inv₀, star_pow, star_natCast, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_neg]

private lemma star_ffDFT2_apply (ψ : AddChar F ℂ) (f : (Fin d → F) × (Fin d → F) → ℝ)
    (m ℓ : Fin d → F) :
    star (ffDFT2 ψ f m ℓ) =
      ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
        ∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) := by
  rw [ffDFT2_def, star_mul', star_inv₀, star_pow, star_natCast, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_neg]

private lemma sum_comm_one_two {α β₁ β₂ M : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
    [AddCommMonoid M] (H : α → β₁ → β₂ → M) :
    (∑ a : α, ∑ b₁ : β₁, ∑ b₂ : β₂, H a b₁ b₂) =
      ∑ b₁ : β₁, ∑ b₂ : β₂, ∑ a : α, H a b₁ b₂ := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_two_two {α₁ α₂ β₁ β₂ M : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁]
    [Fintype β₂] [AddCommMonoid M] (H : α₁ → α₂ → β₁ → β₂ → M) :
    (∑ a₁ : α₁, ∑ a₂ : α₂, ∑ b₁ : β₁, ∑ b₂ : β₂, H a₁ a₂ b₁ b₂) =
      ∑ b₁ : β₁, ∑ b₂ : β₂, ∑ a₁ : α₁, ∑ a₂ : α₂, H a₁ a₂ b₁ b₂ := by
  refine (Finset.sum_congr rfl fun a₁ _ ↦ sum_comm_one_two (H a₁)).trans ?_
  exact sum_comm_one_two fun a₁ b₁ b₂ ↦ ∑ a₂ : α₂, H a₁ a₂ b₁ b₂

private lemma sum_comm_one_four {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (H : α → β → β → β → β → M) :
    (∑ a : α, ∑ b₁ : β, ∑ b₂ : β, ∑ b₃ : β, ∑ b₄ : β, H a b₁ b₂ b₃ b₄) =
      ∑ b₁ : β, ∑ b₂ : β, ∑ b₃ : β, ∑ b₄ : β, ∑ a : α, H a b₁ b₂ b₃ b₄ := by
  refine (sum_comm_one_two fun a b₁ b₂ ↦ ∑ b₃ : β, ∑ b₄ : β, H a b₁ b₂ b₃ b₄).trans ?_
  exact Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ sum_comm_one_two (H · b₁ b₂)

private lemma sum_comm_two_four {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (H : α → α → β → β → β → β → M) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β, ∑ b₃ : β, ∑ b₄ : β, H a₁ a₂ b₁ b₂ b₃ b₄) =
      ∑ b₁ : β, ∑ b₂ : β, ∑ b₃ : β, ∑ b₄ : β, ∑ a₁ : α, ∑ a₂ : α, H a₁ a₂ b₁ b₂ b₃ b₄ := by
  refine (Finset.sum_congr rfl fun a₁ _ ↦ sum_comm_one_four (H a₁)).trans ?_
  exact sum_comm_one_four fun a₁ b₁ b₂ b₃ b₄ ↦ ∑ a₂ : α, H a₁ a₂ b₁ b₂ b₃ b₄

/-- Fourier inversion formula $\sum_{m \in F^d} \widehat{f}(m)\,\psi(x \cdot m) = f(x)$ for a
primitive additive character `ψ`. -/
theorem sum_ffDFT_mul_addChar {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f : (Fin d → F) → ℝ)
    (x : Fin d → F) :
    ∑ m : Fin d → F, ffDFT ψ f m * ψ (x ⬝ᵥ m) = (f x : ℂ) := by
  classical
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [ffDFT_def, mul_assoc, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (y : Fin d → F) :
      (∑ m : Fin d → F, (f y : ℂ) * (ψ (-(y ⬝ᵥ m)) * ψ (x ⬝ᵥ m))) =
        if y = x then (f y : ℂ) * (Fintype.card F : ℂ) ^ d else 0 := by
    simp_rw [← Finset.mul_sum, ← ψ.map_add_eq_mul]
    have hdot (m : Fin d → F) : -(y ⬝ᵥ m) + x ⬝ᵥ m = (x - y) ⬝ᵥ m := by
      rw [sub_dotProduct, neg_add_eq_sub]
    simp_rw [hdot]
    rw [AddChar.sum_apply_dotProduct hψ (x - y), Fintype.card_fin]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hsub]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y ↦ (f y : ℂ) * (Fintype.card F : ℂ) ^ d),
    ite_eq_left (Finset.mem_univ x)]
  field_simp

private lemma sum_ffDFT2_mul_addChar {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (Fin d → F) × (Fin d → F) → ℝ) (x y : Fin d → F) :
    ∑ m : Fin d → F, ∑ ℓ : Fin d → F, ffDFT2 ψ f m ℓ * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) = (f (x, y) : ℂ) := by
  classical
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstep : ∀ m ℓ : Fin d → F,
      ffDFT2 ψ f m ℓ * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) =
        ((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
          ∑ x' : Fin d → F, ∑ y' : Fin d → F,
            (f (x', y') : ℂ) * (ψ ((x - x') ⬝ᵥ m) * ψ ((y - y') ⬝ᵥ ℓ)) := by
    intro m ℓ
    rw [ffDFT2_def, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [mul_assoc, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
    exact congrArg ((f (x', y') : ℂ) * ·) (congrArg ψ (by simp only [sub_dotProduct]; ring))
  simp_rw [hstep, ← Finset.mul_sum]
  rw [sum_comm_two_two]
  have hinner (x' y' : Fin d → F) :
      (∑ m : Fin d → F, ∑ ℓ : Fin d → F,
        (f (x', y') : ℂ) * (ψ ((x - x') ⬝ᵥ m) * ψ ((y - y') ⬝ᵥ ℓ))) =
        if x' = x then if y' = y then (f (x', y') : ℂ) * (Fintype.card F : ℂ) ^ (2 * d) else 0
        else 0 := by
    have hprod :
        (∑ m : Fin d → F, ∑ ℓ : Fin d → F,
          (f (x', y') : ℂ) * (ψ ((x - x') ⬝ᵥ m) * ψ ((y - y') ⬝ᵥ ℓ))) =
          (f (x', y') : ℂ) * (∑ m : Fin d → F, ψ ((x - x') ⬝ᵥ m)) *
            ∑ ℓ : Fin d → F, ψ ((y - y') ⬝ᵥ ℓ) := by
      symm
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod, AddChar.sum_apply_dotProduct hψ (x - x'),
      AddChar.sum_apply_dotProduct hψ (y - y'), Fintype.card_fin]
    by_cases hx : x' = x
    · subst hx
      by_cases hy : y' = y
      · subst hy
        simp [← pow_add, ← two_mul, mul_assoc]
      · have hsuby : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [hy, hsuby]
    · have hsubx : x - x' ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      simp [hx, hsubx]
  simp_rw [hinner]
  have hsum_y (x' : Fin d → F) :
      (∑ y' : Fin d → F,
        if x' = x then if y' = y then (f (x', y') : ℂ) * (Fintype.card F : ℂ) ^ (2 * d) else 0
        else 0) =
        if x' = x then (f (x', y) : ℂ) * (Fintype.card F : ℂ) ^ (2 * d) else 0 := by
    by_cases hx : x' = x
    · simp only [hx, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y)]
    · simp [hx]
  simp_rw [hsum_y]
  rw [Finset.sum_ite_eq' Finset.univ x (fun x' ↦ (f (x', y) : ℂ) * (Fintype.card F : ℂ) ^ (2 * d)),
    ite_eq_left (Finset.mem_univ x)]
  field_simp

/-- Plancherel inner-product identity
$\sum_{m \in F^d} \overline{\widehat{f}(m)}\,\widehat{g}(m) = |F|^{-d} \sum_{x \in F^d} f(x) g(x)$
for a primitive additive character `ψ`. -/
theorem sum_ffDFT_mul_conj {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f g : (Fin d → F) → ℝ) :
    ∑ m : Fin d → F, star (ffDFT ψ f m) * ffDFT ψ g m =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * (g x : ℂ) := by
  simp_rw [star_ffDFT_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcomm :
      (∑ m : Fin d → F, (f x : ℂ) * ψ (x ⬝ᵥ m) * ffDFT ψ g m) =
        (f x : ℂ) * ∑ m : Fin d → F, ffDFT ψ g m * ψ (x ⬝ᵥ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcomm, sum_ffDFT_mul_addChar hψ g x]

/-- Plancherel norm identity $\sum_{m \in F^d} \|\widehat{f}(m)\|^2 = |F|^{-d} \|f\|_{\ell^2}^2$
for a primitive additive character `ψ`. -/
theorem sum_norm_ffDFT_sq {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f : (Fin d → F) → ℝ) :
    ∑ m : Fin d → F, ‖ffDFT ψ f m‖ ^ 2 = ((Fintype.card F : ℝ) ^ d)⁻¹ * l2Norm f ^ 2 := by
  suffices hC :
      (∑ m : Fin d → F, (‖ffDFT ψ f m‖ ^ 2 : ℂ)) =
        (((Fintype.card F : ℝ) ^ d)⁻¹ * l2Norm f ^ 2 : ℝ) by
    exact_mod_cast hC
  have hnorm (m : Fin d → F) : (‖ffDFT ψ f m‖ ^ 2 : ℂ) = star (ffDFT ψ f m) * ffDFT ψ f m := by
    rw [RCLike.star_def, Complex.conj_mul']
  simp_rw [hnorm]
  rw [sum_ffDFT_mul_conj hψ f f, sq_l2Norm]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (sq (f x : ℂ)).symm

/-- Off-zero Plancherel identity
$\sum_{m \ne 0} \|\widehat{f}(m)\|^2 = |F|^{-d} \|f\|_{\ell^2}^2 - \|\widehat{f}(0)\|^2$, written
via `Set.indicator` without decidable-equality assumptions on `F`. -/
theorem sum_norm_ffDFT_sq_ne_zero {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (Fin d → F) → ℝ) :
    (∑ m : Fin d → F, Set.indicator {m : Fin d → F | m ≠ 0} (fun m ↦ ‖ffDFT ψ f m‖ ^ 2) m) =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * l2Norm f ^ 2 - ‖ffDFT ψ f 0‖ ^ 2 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m : Fin d → F ↦ Set.indicator {m : Fin d → F | m ≠ 0} (fun m ↦ ‖ffDFT ψ f m‖ ^ 2) m)
    (Finset.mem_univ 0)
  have h0 : Set.indicator {m : Fin d → F | m ≠ 0} (fun m ↦ ‖ffDFT ψ f m‖ ^ 2) 0 = 0 :=
    Set.indicator_of_notMem (by simp) _
  have herase :
      (∑ m ∈ Finset.univ.erase 0,
        Set.indicator {m : Fin d → F | m ≠ 0} (fun m ↦ ‖ffDFT ψ f m‖ ^ 2) m) =
        ∑ m ∈ Finset.univ.erase 0, ‖ffDFT ψ f m‖ ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem (Finset.mem_erase.mp hm).1 _
  have hfull := Finset.add_sum_erase Finset.univ (fun m : Fin d → F ↦ ‖ffDFT ψ f m‖ ^ 2)
    (Finset.mem_univ 0)
  rw [← hsplit, h0, zero_add, herase, ← sum_norm_ffDFT_sq hψ f, ← hfull, add_sub_cancel_left]

/-- Two-variable Plancherel norm identity
$\sum_{m, \ell \in F^d} \|\widehat{f}(m, \ell)\|^2 = |F|^{-2d} \|f\|_{\ell^2}^2$ for a primitive
additive character `ψ`. -/
theorem sum_norm_ffDFT2_sq {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (Fin d → F) × (Fin d → F) → ℝ) :
    ∑ m : Fin d → F, ∑ ℓ : Fin d → F, ‖ffDFT2 ψ f m ℓ‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ (2 * d))⁻¹ * l2Norm f ^ 2 := by
  suffices hC :
      (∑ m : Fin d → F, ∑ ℓ : Fin d → F, (‖ffDFT2 ψ f m ℓ‖ ^ 2 : ℂ)) =
        (((Fintype.card F : ℝ) ^ (2 * d))⁻¹ * l2Norm f ^ 2 : ℝ) by
    exact_mod_cast hC
  have hnorm (m ℓ : Fin d → F) :
      (‖ffDFT2 ψ f m ℓ‖ ^ 2 : ℂ) = star (ffDFT2 ψ f m ℓ) * ffDFT2 ψ f m ℓ := by
    rw [RCLike.star_def, Complex.conj_mul']
  simp_rw [hnorm, star_ffDFT2_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_comm_two_two]
  have hinner (x y : Fin d → F) :
      (∑ m : Fin d → F, ∑ ℓ : Fin d → F,
        (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) * ffDFT2 ψ f m ℓ) =
        (f (x, y) : ℂ) ^ 2 := by
    have hpull :
        (∑ m : Fin d → F, ∑ ℓ : Fin d → F,
          (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) * ffDFT2 ψ f m ℓ) =
          (f (x, y) : ℂ) *
            ∑ m : Fin d → F, ∑ ℓ : Fin d → F, ffDFT2 ψ f m ℓ * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hpull, sum_ffDFT2_mul_addChar hψ f x y, sq]
  simp_rw [hinner]
  rw [sq_l2Norm, Fintype.sum_prod_type]
  push_cast
  rfl

/-- Fourier expansion of the algebraic distance-kernel bilinear form:
$\sum_{x, y} f(x) g(y)\,\mathrm{distKernel}_t(x, y) = |F|^{2d} \sum_m \widehat{S}_t(m)
\overline{\widehat{f}(m)} \widehat{g}(m)$. -/
theorem sum_distKernel_eq_ffDFT {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F)
    (f g : (Fin d → F) → ℝ) :
    (∑ x : Fin d → F, ∑ y : Fin d → F, (f x * g y * distKernel t x y : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ f m) * ffDFT ψ g m := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : (Fintype.card F : ℂ) ^ (2 * d) *
      (((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹) = 1 := by
    rw [← mul_inv, ← pow_add, two_mul]
    exact mul_inv_cancel₀ (pow_ne_zero (d + d) hcard)
  have hterm (m : Fin d → F) :
      (Fintype.card F : ℂ) ^ (2 * d) *
          (ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ f m) * ffDFT ψ g m) =
        ∑ x : Fin d → F, ∑ y : Fin d → F,
          (f x : ℂ) * (g y : ℂ) *
            (ffDFT ψ (sphereIndicator F d t) m * ψ ((x - y) ⬝ᵥ m)) := by
    rw [star_ffDFT_apply, ffDFT_def ψ g m]
    have hscalar :
        (Fintype.card F : ℂ) ^ (2 * d) *
          (ffDFT ψ (sphereIndicator F d t) m *
            (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * ψ (x ⬝ᵥ m)) *
            (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, (g y : ℂ) * ψ (-(y ⬝ᵥ m)))) =
          ffDFT ψ (sphereIndicator F d t) m *
            (∑ x : Fin d → F, (f x : ℂ) * ψ (x ⬝ᵥ m)) *
            (∑ y : Fin d → F, (g y : ℂ) * ψ (-(y ⬝ᵥ m))) := by
      calc
        _ = ((Fintype.card F : ℂ) ^ (2 * d) *
              (((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹)) *
            (ffDFT ψ (sphereIndicator F d t) m *
              (∑ x : Fin d → F, (f x : ℂ) * ψ (x ⬝ᵥ m)) *
              (∑ y : Fin d → F, (g y : ℂ) * ψ (-(y ⬝ᵥ m)))) := by ring
        _ = _ := by rw [hq, one_mul]
    rw [hscalar, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpsi : ψ (x ⬝ᵥ m) * ψ (-(y ⬝ᵥ m)) = ψ ((x - y) ⬝ᵥ m) := by
      rw [← ψ.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
    calc
      ffDFT ψ (sphereIndicator F d t) m *
          ((f x : ℂ) * ψ (x ⬝ᵥ m) * ((g y : ℂ) * ψ (-(y ⬝ᵥ m)))) =
        (f x : ℂ) * (g y : ℂ) *
          (ffDFT ψ (sphereIndicator F d t) m * (ψ (x ⬝ᵥ m) * ψ (-(y ⬝ᵥ m)))) := by ring
      _ = _ := by rw [hpsi]
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [sum_comm_one_two]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, sum_ffDFT_mul_addChar hψ (sphereIndicator F d t) (x - y),
    ← distKernel_eq_sphereIndicator_sub]
  push_cast
  rfl

/-- Fourier expansion of the double algebraic distance-kernel bilinear form:
$\sum_{x, y, z, w} f(x, y) g(z, w)\,\mathrm{distKernel}_t(x, z)\,\mathrm{distKernel}_t(w, y) =
|F|^{4d} \sum_{m, \ell} \widehat{S}_t(m) \widehat{S}_t(\ell) \overline{\widehat{f}(m, \ell)}
\widehat{g}(m, \ell)$. -/
theorem sum_double_distKernel_eq_ffDFT2 {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F)
    (f g : (Fin d → F) × (Fin d → F) → ℝ) :
    (∑ x : Fin d → F, ∑ y : Fin d → F, ∑ z : Fin d → F, ∑ w : Fin d → F,
        f (x, y) * g (z, w) * distKernel t x z * distKernel t w y : ℂ) =
      (Fintype.card F : ℂ) ^ (4 * d) *
        ∑ m : Fin d → F, ∑ ℓ : Fin d → F,
          ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ *
            star (ffDFT2 ψ f m ℓ) * ffDFT2 ψ g m ℓ := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : (Fintype.card F : ℂ) ^ (4 * d) *
      (((Fintype.card F : ℂ) ^ (2 * d))⁻¹ * ((Fintype.card F : ℂ) ^ (2 * d))⁻¹) = 1 := by
    rw [← mul_inv, ← pow_add, show 2 * d + 2 * d = 4 * d by ring]
    exact mul_inv_cancel₀ (pow_ne_zero (4 * d) hcard)
  have hterm (m ℓ : Fin d → F) :
      (Fintype.card F : ℂ) ^ (4 * d) *
          (ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ *
            star (ffDFT2 ψ f m ℓ) * ffDFT2 ψ g m ℓ) =
        ∑ x : Fin d → F, ∑ y : Fin d → F, ∑ z : Fin d → F, ∑ w : Fin d → F,
          (f (x, y) : ℂ) * (g (z, w) : ℂ) *
            (ffDFT ψ (sphereIndicator F d t) m * ψ ((x - z) ⬝ᵥ m)) *
            (ffDFT ψ (sphereIndicator F d t) ℓ * ψ ((y - w) ⬝ᵥ ℓ)) := by
    rw [star_ffDFT2_apply, ffDFT2_def]
    have hscalar :
        (Fintype.card F : ℂ) ^ (4 * d) *
          (ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ *
            (((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
              ∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ)) *
            (((Fintype.card F : ℂ) ^ (2 * d))⁻¹ *
              ∑ z : Fin d → F, ∑ w : Fin d → F, (g (z, w) : ℂ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ)))) =
          (ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ) *
            (∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ)) *
            (∑ z : Fin d → F, ∑ w : Fin d → F, (g (z, w) : ℂ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ))) := by
      calc
        _ = ((Fintype.card F : ℂ) ^ (4 * d) *
              (((Fintype.card F : ℂ) ^ (2 * d))⁻¹ * ((Fintype.card F : ℂ) ^ (2 * d))⁻¹)) *
            ((ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ) *
              (∑ x : Fin d → F, ∑ y : Fin d → F, (f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ)) *
              (∑ z : Fin d → F, ∑ w : Fin d → F,
                (g (z, w) : ℂ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ)))) := by ring
        _ = _ := by rw [hq, one_mul]
    rw [hscalar, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    have hpsi : ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ)) =
        ψ ((x - z) ⬝ᵥ m) * ψ ((y - w) ⬝ᵥ ℓ) := by
      rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      exact congrArg ψ (by simp only [sub_dotProduct]; ring)
    calc
      (ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ) *
          ((f (x, y) : ℂ) * ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) *
            ((g (z, w) : ℂ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ)))) =
        (f (x, y) : ℂ) * (g (z, w) : ℂ) *
          (ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) ℓ *
            (ψ (x ⬝ᵥ m + y ⬝ᵥ ℓ) * ψ (-(z ⬝ᵥ m + w ⬝ᵥ ℓ)))) := by ring
      _ = _ := by rw [hpsi]; ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm]
  have hswap :
      (∑ m : Fin d → F, ∑ ℓ : Fin d → F,
        ∑ x : Fin d → F, ∑ y : Fin d → F, ∑ z : Fin d → F, ∑ w : Fin d → F,
          (f (x, y) : ℂ) * (g (z, w) : ℂ) *
            (ffDFT ψ (sphereIndicator F d t) m * ψ ((x - z) ⬝ᵥ m)) *
            (ffDFT ψ (sphereIndicator F d t) ℓ * ψ ((y - w) ⬝ᵥ ℓ))) =
      ∑ x : Fin d → F, ∑ y : Fin d → F, ∑ z : Fin d → F, ∑ w : Fin d → F,
        (f (x, y) : ℂ) * (g (z, w) : ℂ) *
          (∑ m : Fin d → F, ffDFT ψ (sphereIndicator F d t) m * ψ ((x - z) ⬝ᵥ m)) *
          (∑ ℓ : Fin d → F, ffDFT ψ (sphereIndicator F d t) ℓ * ψ ((y - w) ⬝ᵥ ℓ)) := by
    rw [sum_comm_two_four]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    symm
    rw [mul_assoc ((f (x, y) : ℂ) * (g (z, w) : ℂ)), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_ffDFT_mul_addChar hψ (sphereIndicator F d t) (x - z),
    sum_ffDFT_mul_addChar hψ (sphereIndicator F d t) (y - w),
    ← distKernel_eq_sphereIndicator_sub, ← distKernel_eq_sphereIndicator_sub,
    distKernel_comm t y w]

end DFTDefs

/-! ### 2. Discrete sphere cardinality bounds -/

section SphereBounds

variable {F : Type*} [Field F] [Fintype F]

private lemma ncard_sphereSet_eq_card_filter (d : ℕ) (t : F) [DecidableEq F] :
    (sphereSet F d t).ncard =
      (Finset.univ.filter fun x : Fin d → F ↦ ∑ i : Fin d, (1 : F) * x i ^ 2 = t).card := by
  let S : Finset (Fin d → F) := Finset.univ.filter fun x : Fin d → F ↦ ∑ i, (1 : F) * x i ^ 2 = t
  have hS : (S : Set (Fin d → F)) = sphereSet F d t := by
    ext x
    simp [S, sphereSet_def, sqNorm_def]
  rw [← hS, Set.ncard_coe_finset]

private lemma abs_quadraticChar_cast_eq_one [DecidableEq F] {a : F} (ha : a ≠ 0) :
    |(quadraticChar F a : ℝ)| = 1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> norm_num

/-- Sharp discrete sphere point-count bound in odd characteristic: for `1 ≤ d` and `t ≠ 0`,
`||S_t| - |F|^{d - 1}| ≤ |F|^{(d - 1) / 2}`. -/
theorem abs_ncard_sphereSet_sub_le_half {d : ℕ} {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) :
    |((sphereSet F d t).ncard : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  classical
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  have hw : ∀ _ : Fin d, (1 : F) ≠ 0 := fun _ ↦ one_ne_zero
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hcard : Fintype.card (Fin (2 * (m + 1))) = 2 * m + 2 := by rw [Fintype.card_fin]; omega
    have hquad := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hchar hcard hw t
    rw [ite_eq_right ht, Finset.prod_const_one, mul_one] at hquad
    have hncard : ((sphereSet F (2 * (m + 1)) t).ncard : ℤ) =
        ((Finset.univ.filter fun x : Fin (2 * (m + 1)) → F ↦
          ∑ i, (1 : F) * x i ^ 2 = t).card : ℤ) := by
      rw [ncard_sphereSet_eq_card_filter]
    rw [← hncard] at hquad
    have hcast : ((sphereSet F (2 * (m + 1)) t).ncard : ℝ) -
        (Fintype.card F : ℝ) ^ (2 * (m + 1) - 1) =
        -(quadraticChar F ((-1 : F) ^ (m + 1)) : ℝ) * (Fintype.card F : ℝ) ^ m := by
      have hd_sub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hd_sub]
      have hR : ((sphereSet F (2 * (m + 1)) t).ncard : ℝ) =
          (((sphereSet F (2 * (m + 1)) t).ncard : ℤ) : ℝ) := by norm_cast
      rw [hR, hquad]
      push_cast
      ring
    rw [hcast, abs_mul, abs_neg,
      abs_quadraticChar_cast_eq_one (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), one_mul,
      abs_of_nonneg (by positivity), ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    push_cast
    linarith
  · have hcard : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
    have hquad := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hchar hcard hw t
    rw [Finset.prod_const_one, mul_one] at hquad
    have hncard : ((sphereSet F (2 * k + 1) t).ncard : ℤ) =
        ((Finset.univ.filter fun x : Fin (2 * k + 1) → F ↦
          ∑ i, (1 : F) * x i ^ 2 = t).card : ℤ) := by
      rw [ncard_sphereSet_eq_card_filter]
    rw [← hncard] at hquad
    have hcast : ((sphereSet F (2 * k + 1) t).ncard : ℝ) -
        (Fintype.card F : ℝ) ^ (2 * k + 1 - 1) =
        (quadraticChar F ((-1 : F) ^ k * t) : ℝ) * (Fintype.card F : ℝ) ^ k := by
      have hd_sub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hd_sub]
      have hR : ((sphereSet F (2 * k + 1) t).ncard : ℝ) =
          (((sphereSet F (2 * k + 1) t).ncard : ℤ) : ℝ) := by norm_cast
      rw [hR, hquad]
      push_cast
      ring
    have hne : (-1 : F) ^ k * t ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) ht
    rw [hcast, abs_mul, abs_quadraticChar_cast_eq_one hne, one_mul,
      abs_of_nonneg (by positivity), ← Real.rpow_natCast]
    refine le_of_eq (congrArg _ ?_)
    push_cast
    ring

/-- Discrete sphere point-count estimate `||S_t| - |F|^{d - 1}| ≤ |F|^{d / 2}` for `1 ≤ d` and
`t ≠ 0` in odd characteristic. -/
theorem sphere_bounds_nonzero {d : ℕ} {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) :
    |((sphereSet F d t).ncard : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  exact (abs_ncard_sphereSet_sub_le_half hchar hd ht).trans
    (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

/-- Exact circle cardinality in dimension `2` over a finite field of odd characteristic: for
`t ≠ 0`, `|S_t| = |F| - 1` or `|S_t| = |F| + 1`. -/
theorem ncard_sphereSet_two_eq {t : F} (hchar : ringChar F ≠ 2) (ht : t ≠ 0) :
    (sphereSet F 2 t).ncard = Fintype.card F - 1 ∨
      (sphereSet F 2 t).ncard = Fintype.card F + 1 := by
  classical
  have hw : ∀ _ : Fin 2, (1 : F) ≠ 0 := fun _ ↦ one_ne_zero
  have hcard : Fintype.card (Fin 2) = 2 * 0 + 2 := rfl
  have hquad := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hchar hcard hw t
  rw [ite_eq_right ht, Finset.prod_const_one, mul_one, pow_one, pow_zero] at hquad
  have hncard : ((sphereSet F 2 t).ncard : ℤ) =
      ((Finset.univ.filter fun x : Fin 2 → F ↦ ∑ i, (1 : F) * x i ^ 2 = t).card : ℤ) := by
    rw [ncard_sphereSet_eq_card_filter]
  rw [← hncard] at hquad
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h1 | h1
  · left
    rw [pow_one, h1] at hquad
    omega
  · right
    rw [pow_one, h1] at hquad
    omega

/-- Upper bound `|S_t| ≤ 2 |F|^{d - 1}` for `1 ≤ d` and `t ≠ 0` in odd characteristic. -/
theorem ncard_sphereSet_le {d : ℕ} {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) :
    ((sphereSet F d t).ncard : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ (d - 1) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  have hexp : ((d : ℝ) - 1) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrpow : (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ (Fintype.card F : ℝ) ^ (d - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  have habs := (le_abs_self _).trans (abs_ncard_sphereSet_sub_le_half hchar hd ht)
  linarith

/-- Squared discrete sphere cardinality bound
`||S_t|^2 - |F|^{2d - 2}| ≤ 3 |F|^{(3d - 2) / 2}` for `2 ≤ d` and `t ≠ 0` in odd
characteristic. -/
theorem abs_sq_ncard_sphereSet_sub_le {d : ℕ} {t : F} (hchar : ringChar F ≠ 2) (hd : 2 ≤ d)
    (ht : t ≠ 0) :
    |((sphereSet F d t).ncard : ℝ) ^ 2 - (Fintype.card F : ℝ) ^ (2 * d - 2)| ≤
      3 * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 2) / 2) := by
  set S : ℝ := ((sphereSet F d t).ncard : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  set Q : ℝ := q ^ (d - 1)
  set E : ℝ := S - Q
  have hE : |E| ≤ q ^ ((d : ℝ) / 2) := sphere_bounds_nonzero hchar (by omega) ht
  have hpow : q ^ (2 * d - 2) = Q ^ 2 := by
    dsimp [Q]
    rw [← pow_mul]
    exact congrArg (q ^ ·) (by omega)
  have hdiff : S ^ 2 - q ^ (2 * d - 2) = 2 * Q * E + E ^ 2 := by
    rw [hpow]
    dsimp [E]
    ring
  have hQE : Q * |E| ≤ q ^ ((3 * (d : ℝ) - 2) / 2) := by
    have hQ_rpow : Q = q ^ ((d : ℝ) - 1) := by
      dsimp [Q]
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    calc
      Q * |E| ≤ q ^ ((d : ℝ) - 1) * q ^ ((d : ℝ) / 2) := by
        rw [← hQ_rpow]
        exact mul_le_mul_of_nonneg_left hE (by positivity)
      _ = q ^ ((3 * (d : ℝ) - 2) / 2) := by
        rw [← Real.rpow_add hq_pos]
        exact congrArg (q ^ ·) (by ring)
  have hE2 : |E| ^ 2 ≤ q ^ ((3 * (d : ℝ) - 2) / 2) := by
    have h1 : |E| ^ 2 ≤ (q ^ ((d : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg E) hE 2
    have h2 : (q ^ ((d : ℝ) / 2)) ^ 2 = q ^ (d : ℝ) := by
      rw [← Real.rpow_natCast (q ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hq_pos.le]
      exact congrArg (q ^ ·) (by norm_num)
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)))
  calc
    |S ^ 2 - q ^ (2 * d - 2)| = |2 * Q * E + E ^ 2| := by rw [hdiff]
    _ ≤ |2 * Q * E| + |E ^ 2| := abs_add_le _ _
    _ = 2 * (Q * |E|) + |E| ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Q), mul_assoc, abs_pow]
    _ ≤ 2 * q ^ ((3 * (d : ℝ) - 2) / 2) + q ^ ((3 * (d : ℝ) - 2) / 2) := by linarith
    _ = 3 * q ^ ((3 * (d : ℝ) - 2) / 2) := by ring

/-- Sharper squared circle cardinality bound `||S_t|^2 - |F|^2| ≤ 3 |F|` in dimension `2` for
`t ≠ 0` in odd characteristic. -/
theorem abs_sq_ncard_sphereSet_two_sub_le {t : F} (hchar : ringChar F ≠ 2) (ht : t ≠ 0) :
    |((sphereSet F 2 t).ncard : ℝ) ^ 2 - (Fintype.card F : ℝ) ^ 2| ≤ 3 * (Fintype.card F : ℝ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  rcases ncard_sphereSet_two_eq hchar ht with h | h <;> rw [h]
  · rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    rw [abs_le]
    constructor <;> nlinarith
  · rw [Nat.cast_add, Nat.cast_one]
    rw [abs_le]
    constructor <;> nlinarith

end SphereBounds

/-! ### 3. Discrete sphere Fourier decay -/

section SphereFourierDecay

private lemma addChar_map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) {ι : Type*} (s : Finset ι) (g : ι → A) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ψ.map_add_eq_mul, Finset.prod_insert ha, ih]

private lemma isPrimitive_ne_one {F : Type*} [Field F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ψ ≠ 1 := by
  simpa [AddChar.mulShift_one] using hψ (one_ne_zero (α := F))

private lemma sphereIndicator_eq_sum_addChar {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F) (x : Fin d → F) :
    (sphereIndicator F d t x : ℂ) =
      (Fintype.card F : ℂ)⁻¹ * ∑ α : F, ψ (α * (sqNorm x - t)) := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hx : sqNorm x = t
  · rw [sphereIndicator_of_eq hx, sub_eq_zero.mpr hx]
    simp [hcard]
  · rw [sphereIndicator_of_ne hx, Complex.ofReal_zero]
    have hne : sqNorm x - t ≠ 0 := sub_ne_zero.mpr hx
    have hsum : ∑ α : F, ψ (α * (sqNorm x - t)) = 0 := by
      simp_rw [mul_comm _ (sqNorm x - t)]
      change ∑ α : F, (ψ.mulShift (sqNorm x - t)) α = 0
      exact AddChar.sum_eq_zero_of_ne_one (hψ hne)
    rw [hsum, mul_zero]

private lemma sum_addChar_quadratic_one_dim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {α : F} (hα : α ≠ 0) (c : F) :
    (∑ v : F, ψ (α * v ^ 2 - v * c)) =
      (quadraticChar F α : ℂ) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        ψ (-(c ^ 2 * 4⁻¹) * α⁻¹) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsq (v : F) :
      α * v ^ 2 - v * c = α * (v - c * (2 * α)⁻¹) ^ 2 + (-(c ^ 2 * 4⁻¹) * α⁻¹) := by
    field_simp
    ring
  simp_rw [hsq, ψ.map_add_eq_mul, ← Finset.sum_mul]
  congr 1
  have hshift : (∑ v : F, ψ (α * (v - c * (2 * α)⁻¹) ^ 2)) = ∑ y : F, ψ (α * y ^ 2) :=
    (Equiv.subRight (c * (2 * α)⁻¹)).sum_comp fun y ↦ ψ (α * y ^ 2)
  rw [hshift, TauCeti.sum_comp_mul_sq hchar hα ψ]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul, Finset.sum_add_distrib,
    AddChar.sum_eq_zero_of_ne_one (isPrimitive_ne_one hψ), zero_add]
  let χC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hgauss : gaussSum χC ψ = ∑ u : F, (quadraticChar F u : ℂ) * ψ u := by
    symm
    rw [Fintype.sum_eq_zero_add_sum_units, quadraticChar_zero, Int.cast_zero, zero_mul, zero_add,
      gaussSum_eq_sum_units]
    rfl
  rw [hgauss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, Int.cast_mul, mul_assoc]

private lemma sum_addChar_sqNorm_sub_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F)
    (m : Fin d → F) (u : Fˣ) :
    (∑ x : Fin d → F, ψ ((u : F) * (sqNorm x - t) - x ⬝ᵥ m)) =
      gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ d *
        ((quadraticChar F (u : F) : ℂ) ^ d *
          ψ ((-t) * (u : F) + (-(sqNorm m * 4⁻¹)) * ↑u⁻¹)) := by
  let χC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hphase (x : Fin d → F) :
      ψ ((u : F) * (sqNorm x - t) - x ⬝ᵥ m) =
        ψ ((-t) * (u : F)) * ∏ i : Fin d, ψ ((u : F) * x i ^ 2 - x i * m i) := by
    rw [← addChar_map_sum, ← ψ.map_add_eq_mul]
    exact congrArg ψ (by rw [sqNorm_def, dotProduct, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]; ring)
  simp_rw [hphase, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : Fin d) (v : F) ↦ ψ ((u : F) * v ^ 2 - v * m i))]
  simp_rw [sum_addChar_quadratic_one_dim hchar hψ u.ne_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← addChar_map_sum]
  have hsum_sq :
      (∑ i : Fin d, -((m i) ^ 2 * 4⁻¹) * (u : F)⁻¹) = (-(sqNorm m * 4⁻¹)) * ↑u⁻¹ := by
    rw [Units.val_inv_eq_inv_val, sqNorm_def]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [hsum_sq]
  calc
    ψ (-t * (u : F)) * ((quadraticChar F (u : F) : ℂ) ^ d * gaussSum χC ψ ^ d *
        ψ (-(sqNorm m * 4⁻¹) * ↑u⁻¹)) =
      gaussSum χC ψ ^ d * ((quadraticChar F (u : F) : ℂ) ^ d *
        (ψ (-t * (u : F)) * ψ (-(sqNorm m * 4⁻¹) * ↑u⁻¹))) := by ring
    _ = _ := by rw [← ψ.map_add_eq_mul]

/-- Sharp discrete sphere Fourier decay in odd characteristic: for `ringChar F ≠ 2`, primitive `ψ`,
`t ≠ 0`, and `m ≠ 0`, `‖ffDFT ψ (sphereIndicator F d t) m‖ ≤ 2 |F|^{-(d + 1) / 2}`. -/
theorem norm_ffDFT_sphereIndicator_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} {t : F} {m : Fin d → F}
    (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (ht : t ≠ 0) (hm : m ≠ 0) :
    ‖ffDFT ψ (sphereIndicator F d t) m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) + 1) / 2)) := by
  classical
  let χC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χC ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hg_norm : ‖gaussSum χC ψ‖ = Real.sqrt (Fintype.card F) := TauCeti.norm_gaussSum hχ_ne hψ
  have hψ1 : ψ ≠ 1 := isPrimitive_ne_one hψ
  have hexpand :
      ffDFT ψ (sphereIndicator F d t) m =
        ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
          ∑ α : F, ∑ x : Fin d → F, ψ (α * (sqNorm x - t) - x ⬝ᵥ m) := by
    rw [ffDFT_def]
    simp_rw [sphereIndicator_eq_sum_addChar hψ t, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, ← pow_succ, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ψ.map_add_eq_mul, ← sub_eq_add_neg]
  have hα0 : (∑ x : Fin d → F, ψ ((0 : F) * (sqNorm x - t) - x ⬝ᵥ m)) = 0 := by
    have hdot (x : Fin d → F) : (0 : F) * (sqNorm x - t) - x ⬝ᵥ m = (-m) ⬝ᵥ x := by
      rw [zero_mul, zero_sub, dotProduct_comm, neg_dotProduct]
    simp_rw [hdot]
    rw [AddChar.sum_apply_dotProduct hψ (-m), ite_eq_right (neg_ne_zero.mpr hm)]
  rw [hexpand, Fintype.sum_eq_zero_add_sum_units, hα0, zero_add]
  simp_rw [sum_addChar_sqNorm_sub_dotProduct hchar hψ t m, ← Finset.mul_sum]
  set a : F := -t
  set b : F := -(sqNorm m * 4⁻¹)
  have ha : a ≠ 0 := neg_ne_zero.mpr ht
  have hsum_bound :
      ‖∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (a * (u : F) + b * ↑u⁻¹)‖ ≤
        2 * Real.sqrt (Fintype.card F) := by
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · have hq_even (u : Fˣ) : (quadraticChar F (u : F) : ℂ) ^ (2 * k) = 1 := by
        rw [pow_mul, ← Int.cast_pow, quadraticChar_sq_one u.ne_zero, Int.cast_one, one_pow]
      simp_rw [hq_even, one_mul, ← AddChar.kloostermanSum_def]
      exact AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hψ1 (Or.inl ha)
    · have hq_odd (u : Fˣ) :
          (quadraticChar F (u : F) : ℂ) ^ (2 * k + 1) = (quadraticChar F (u : F) : ℂ) := by
        rw [pow_succ, pow_mul, ← Int.cast_pow, quadraticChar_sq_one u.ne_zero, Int.cast_one,
          one_pow, one_mul]
      simp_rw [hq_odd, ← AddChar.salieSum_eq_sum]
      exact AddChar.norm_salieSum_le_two_mul_sqrt_card hchar hψ1 a b
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, hg_norm]
  calc
    (q ^ (d + 1))⁻¹ * (Real.sqrt q ^ d *
        ‖∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (a * (u : F) + b * ↑u⁻¹)‖) ≤
      (q ^ (d + 1))⁻¹ * (Real.sqrt q ^ d * (2 * Real.sqrt q)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_bound (by positivity)) (by positivity)
    _ = 2 * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ (d + 1)) := by rw [pow_succ]; ring
    _ = 2 * q ^ (-(((d : ℝ) + 1) / 2)) := by
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 2)) (d + 1),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast q (d + 1), ← Real.rpow_neg hq_pos.le,
        ← Real.rpow_add hq_pos]
      exact congrArg (q ^ ·) (by push_cast; ring)

end SphereFourierDecay

/-! ### 4. Iosevich–Rudnev functional bound, edge count, and finite-field smoothing -/

section FunctionalAndSmoothing

private lemma mul_add_two_mul_sqrt_sub_sq_le {A B X Y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hAX : A ^ 2 ≤ X ^ 2) (hBY : B ^ 2 ≤ Y ^ 2) :
    A * B + 2 * Real.sqrt (X ^ 2 - A ^ 2) * Real.sqrt (Y ^ 2 - B ^ 2) ≤ 2 * X * Y := by
  set u : ℝ := Real.sqrt (X ^ 2 - A ^ 2)
  set v : ℝ := Real.sqrt (Y ^ 2 - B ^ 2)
  have hu2 : u ^ 2 = X ^ 2 - A ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hAX)
  have hv2 : v ^ 2 = Y ^ 2 - B ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hBY)
  have hcs_sq : (A * B + u * v) ^ 2 ≤ (X * Y) ^ 2 := by
    have hdiff : (X * Y) ^ 2 - (A * B + u * v) ^ 2 = (A * v - B * u) ^ 2 := by
      linear_combination -Y ^ 2 * hu2 - (A ^ 2 + u ^ 2) * hv2
    linarith [sq_nonneg (A * v - B * u)]
  have hcs : A * B + u * v ≤ X * Y := le_of_sq_le_sq hcs_sq (mul_nonneg hX hY)
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  linarith

private lemma sum_mul_norm_le_sqrt_mul_sqrt {α : Type*} (s : Finset α) (f g : α → ℝ) :
    ∑ x ∈ s, f x * g x ≤ Real.sqrt (∑ x ∈ s, f x ^ 2) * Real.sqrt (∑ x ∈ s, g x ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h2 : (∑ x ∈ s, f x * g x) ≤ |∑ x ∈ s, f x * g x| := le_abs_self _
  refine h2.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg (f x)),
    Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg (g x))]
  exact h1

private lemma norm_sum_erase_zero_sphere_ffDFT_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} {ψ : AddChar F ℂ} {t : F} (hchar : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (ht : t ≠ 0) (u v : (Fin d → F) → ℝ) :
    ‖(Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
          ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ u m) * ffDFT ψ v m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) *
        Real.sqrt ((Fintype.card F : ℝ) ^ d *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ u m‖ ^ 2) *
        Real.sqrt ((Fintype.card F : ℝ) ^ d *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ v m‖ ^ 2) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hsum1 :
      ‖∑ m ∈ Finset.univ.erase (0 : Fin d → F),
        ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ u m) * ffDFT ψ v m‖ ≤
      2 * q ^ (-(((d : ℝ) + 1) / 2)) *
        ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ u m‖ * ‖ffDFT ψ v m‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [norm_mul, norm_mul, norm_star]
    have hdecay := norm_ffDFT_sphereIndicator_le hchar hψ ht (Finset.mem_erase.mp hm).1
    calc
      ‖ffDFT ψ (sphereIndicator F d t) m‖ * ‖ffDFT ψ u m‖ * ‖ffDFT ψ v m‖ ≤
        (2 * q ^ (-(((d : ℝ) + 1) / 2))) * ‖ffDFT ψ u m‖ * ‖ffDFT ψ v m‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdecay (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * q ^ (-(((d : ℝ) + 1) / 2)) * (‖ffDFT ψ u m‖ * ‖ffDFT ψ v m‖) := by ring
  have hcs := sum_mul_norm_le_sqrt_mul_sqrt (Finset.univ.erase (0 : Fin d → F))
    (fun m ↦ ‖ffDFT ψ u m‖) (fun m ↦ ‖ffDFT ψ v m‖)
  have hq_exp : q ^ (2 * d) * q ^ (-(((d : ℝ) + 1) / 2)) =
      q ^ (((d : ℝ) - 1) / 2) * (Real.sqrt (q ^ d) * Real.sqrt (q ^ d)) := by
    rw [Real.mul_self_sqrt (by positivity), ← Real.rpow_natCast q (2 * d),
      ← Real.rpow_natCast q d, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    exact congrArg (q ^ ·) (by push_cast; ring)
  calc
    q ^ (2 * d) *
        ‖∑ m ∈ Finset.univ.erase (0 : Fin d → F),
          ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ u m) * ffDFT ψ v m‖ ≤
      q ^ (2 * d) * (2 * q ^ (-(((d : ℝ) + 1) / 2)) *
        (Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ u m‖ ^ 2) *
          Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ v m‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (hsum1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))) (by positivity)
    _ = 2 * (q ^ (2 * d) * q ^ (-(((d : ℝ) + 1) / 2))) *
        Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ u m‖ ^ 2) *
        Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ v m‖ ^ 2) := by ring
    _ = 2 * q ^ (((d : ℝ) - 1) / 2) *
        (Real.sqrt (q ^ d) *
          Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ u m‖ ^ 2)) *
        (Real.sqrt (q ^ d) *
          Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ v m‖ ^ 2)) := by
      rw [hq_exp]; ring
    _ = _ := by rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]

/-- **Iosevich–Rudnev functional bound**: for nonnegative functions $f, g : F^d \to \mathbb{R}$
over a finite field $F$ of odd characteristic with `1 ≤ d` and `t ≠ 0`,
$|\sum_{x, y} f(x) g(y)\,\mathrm{distKernel}_t(x, y) - |F|^{-1} \|f\|_{\ell^1} \|g\|_{\ell^1}| \le
2 |F|^{(d - 1) / 2} \|f\|_{\ell^2} \|g\|_{\ell^2}$. -/
theorem abs_sum_distKernel_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    {f g : (Fin d → F) → ℝ} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    |∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * distKernel t x y -
        (Fintype.card F : ℝ)⁻¹ * l1Norm f * l1Norm g| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by
  classical
  let ψ : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp := sum_distKernel_eq_ffDFT hψ t f g
  rw [← Finset.add_sum_erase Finset.univ
    (fun m : Fin d → F ↦ ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ f m) * ffDFT ψ g m)
    (Finset.mem_univ 0), mul_add] at hexp
  have hm0 :
      (Fintype.card F : ℂ) ^ (2 * d) *
          (ffDFT ψ (sphereIndicator F d t) 0 * star (ffDFT ψ f 0) * ffDFT ψ g 0) =
        ((((sphereSet F d t).ncard : ℝ) * (q ^ d)⁻¹ * l1Norm f * l1Norm g : ℝ) : ℂ) := by
    rw [ffDFT_sphereIndicator_zero, ffDFT_zero_eq_of_nonneg ψ hf, ffDFT_zero_eq_of_nonneg ψ hg,
      star_mul', star_inv₀, star_pow, star_natCast, RCLike.star_def, Complex.conj_ofReal]
    dsimp [q]; push_cast; rw [two_mul, pow_add]; field_simp
  have hq_inv : q⁻¹ = q ^ (d - 1) * (q ^ d)⁻¹ := by
    have hd_pow : q ^ d = q ^ (d - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hd_pow]; field_simp
  set M₀ : ℝ := (((sphereSet F d t).ncard : ℝ) - q ^ (d - 1)) * (q ^ d)⁻¹ * l1Norm f * l1Norm g
  set R_ne : ℂ :=
    (Fintype.card F : ℂ) ^ (2 * d) *
      ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
        ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ f m) * ffDFT ψ g m
  have habs_split :
      |∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * distKernel t x y -
          q⁻¹ * l1Norm f * l1Norm g| ≤ |M₀| + ‖R_ne‖ := by
    have hdiffC :
        (((∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * distKernel t x y -
            q⁻¹ * l1Norm f * l1Norm g) : ℝ) : ℂ) = (M₀ : ℂ) + R_ne := by
      rw [Complex.ofReal_sub, Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
      rw [hexp, hm0, hq_inv]; dsimp [M₀, R_ne]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
  set A : ℝ := q ^ (-((d : ℝ) / 2)) * l1Norm f
  set B : ℝ := q ^ (-((d : ℝ) / 2)) * l1Norm g
  have hA_nonneg : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hq_pos.le _) (l1Norm_nonneg f)
  have hB_nonneg : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hq_pos.le _) (l1Norm_nonneg g)
  have hqd_inv : (q ^ d)⁻¹ = q ^ (-((d : ℝ) / 2)) * q ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le]
    exact congrArg (q ^ ·) (by ring)
  have hM0_le : |M₀| ≤ q ^ (((d : ℝ) - 1) / 2) * (A * B) := by
    dsimp [M₀, A, B]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q ^ d)⁻¹),
      abs_of_nonneg (l1Norm_nonneg f), abs_of_nonneg (l1Norm_nonneg g), hqd_inv]
    calc
      |((sphereSet F d t).ncard : ℝ) - q ^ (d - 1)| *
          (q ^ (-((d : ℝ) / 2)) * q ^ (-((d : ℝ) / 2))) * l1Norm f * l1Norm g ≤
        q ^ (((d : ℝ) - 1) / 2) *
          (q ^ (-((d : ℝ) / 2)) * q ^ (-((d : ℝ) / 2))) * l1Norm f * l1Norm g :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_ncard_sphereSet_sub_le_half hchar hd ht)
                (by positivity)) (l1Norm_nonneg f)) (l1Norm_nonneg g)
      _ = q ^ (((d : ℝ) - 1) / 2) *
          (q ^ (-((d : ℝ) / 2)) * l1Norm f * (q ^ (-((d : ℝ) / 2)) * l1Norm g)) := by ring
  have hoff_sq : ∀ (h : (Fin d → F) → ℝ), (∀ x, 0 ≤ h x) →
      q ^ d * (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ h m‖ ^ 2) =
        l2Norm h ^ 2 - (q ^ (-((d : ℝ) / 2)) * l1Norm h) ^ 2 ∧
        (q ^ (-((d : ℝ) / 2)) * l1Norm h) ^ 2 ≤ l2Norm h ^ 2 := by
    intro h hh
    have hfull := Finset.add_sum_erase Finset.univ (fun m : Fin d → F ↦ ‖ffDFT ψ h m‖ ^ 2)
      (Finset.mem_univ 0)
    have hp := sum_norm_ffDFT_sq hψ h
    rw [← hfull, norm_ffDFT_zero_of_nonneg hh, zpow_neg, zpow_natCast] at hp
    have heq : q ^ d * (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ h m‖ ^ 2) =
        l2Norm h ^ 2 - (q ^ (-((d : ℝ) / 2)) * l1Norm h) ^ 2 := by
      have hmul := congrArg (q ^ d * ·) hp
      rw [mul_add, mul_inv_cancel_left₀ (pow_ne_zero d hq_pos.ne')] at hmul
      have h0 : q ^ d * ((q ^ d)⁻¹ * l1Norm h) ^ 2 =
          (q ^ (-((d : ℝ) / 2)) * l1Norm h) ^ 2 := by
        calc
          q ^ d * ((q ^ d)⁻¹ * l1Norm h) ^ 2 =
            (q ^ d * (q ^ d)⁻¹) * ((q ^ d)⁻¹ * l1Norm h ^ 2) := by ring
          _ = (q ^ (-((d : ℝ) / 2)) * l1Norm h) ^ 2 := by
            rw [mul_inv_cancel₀ (pow_ne_zero d hq_pos.ne'), one_mul, hqd_inv]; ring
      rw [h0] at hmul
      linarith
    have hnonneg : 0 ≤ q ^ d * ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ h m‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
    exact ⟨heq, sub_nonneg.mp (heq ▸ hnonneg)⟩
  obtain ⟨hf_off, hAX⟩ := hoff_sq f hf
  obtain ⟨hg_off, hBY⟩ := hoff_sq g hg
  have hR_le :
      ‖R_ne‖ ≤
        q ^ (((d : ℝ) - 1) / 2) *
          (2 * Real.sqrt (l2Norm f ^ 2 - A ^ 2) * Real.sqrt (l2Norm g ^ 2 - B ^ 2)) := by
    have hb := norm_sum_erase_zero_sphere_ffDFT_le hchar hψ ht f g
    rw [hf_off, hg_off] at hb
    exact hb.trans_eq (by ring)
  have halg := mul_add_two_mul_sqrt_sub_sq_le hA_nonneg hB_nonneg
    (l2Norm_nonneg f) (l2Norm_nonneg g) hAX hBY
  calc
    |∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * distKernel t x y -
        q⁻¹ * l1Norm f * l1Norm g| ≤ |M₀| + ‖R_ne‖ := habs_split
    _ ≤ q ^ (((d : ℝ) - 1) / 2) * (A * B) +
          q ^ (((d : ℝ) - 1) / 2) *
            (2 * Real.sqrt (l2Norm f ^ 2 - A ^ 2) * Real.sqrt (l2Norm g ^ 2 - B ^ 2)) :=
        add_le_add hM0_le hR_le
    _ = q ^ (((d : ℝ) - 1) / 2) *
          (A * B + 2 * Real.sqrt (l2Norm f ^ 2 - A ^ 2) * Real.sqrt (l2Norm g ^ 2 - B ^ 2)) := by
        ring
    _ ≤ q ^ (((d : ℝ) - 1) / 2) * (2 * l2Norm f * l2Norm g) :=
        mul_le_mul_of_nonneg_left halg (by positivity)
    _ = 2 * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by ring

/-- Kernel-sum representation of the length-`1` distance path count:
`(distPathCount E t 1 : ℝ) = ∑ x, ∑ y, setIndicator E x * setIndicator E y * distKernel t x y`. -/
theorem distPathCount_one_eq_sum_distKernel {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    (distPathCount E t 1 : ℝ) =
      ∑ x : Fin d → F, ∑ y : Fin d → F, setIndicator E x * setIndicator E y * distKernel t x y := by
  classical
  rw [distPathCount_def, Set.ncard_ofPred]
  let S : Finset ((Fin d → F) × (Fin d → F)) :=
    Finset.univ.filter fun p ↦ p.1 ∈ E ∧ p.2 ∈ E ∧ sqDist p.1 p.2 = t
  have hbij : Nat.card {z : Fin 2 → Fin d → F // IsDistPathTuple E t 1 z} = S.card := by
    let e : {z : Fin 2 → Fin d → F // IsDistPathTuple E t 1 z} ≃ ↥S :=
      { toFun := fun z ↦
          have hz := (isDistPathTuple_def E t 1 z.1).mp z.2
          ⟨(z.1 0, z.1 1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1 0, hz.1 1, by simpa using hz.2 0⟩⟩
        invFun := fun p ↦
          have hp := (Finset.mem_filter.mp p.2).2
          ⟨![p.1.1, p.1.2], (isDistPathTuple_def E t 1 ![p.1.1, p.1.2]).mpr
            ⟨by intro i; fin_cases i <;> simp [hp.1, hp.2.1],
              by intro i; rw [Fin.eq_zero i]; simpa using hp.2.2⟩⟩
        left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hbij, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · by_cases hd : sqDist x y = t
      · simp [hx, hy, hd, setIndicator_of_mem, distKernel_of_eq]
      · simp [hx, hy, hd, distKernel_of_ne]
    · simp [hx, hy, setIndicator_of_notMem]
  · simp [hx, setIndicator_of_notMem]

/-- **Iosevich–Rudnev distance incidence bound**: for `E ⊆ F^d` over a finite field `F` of odd
characteristic with `1 ≤ d` and `t ≠ 0`,
`|(distPathCount E t 1 : ℝ) - |E|^2 |F|^{-1}| ≤ 2 |F|^{(d - 1) / 2} |E|`. -/
theorem abs_distPathCount_one_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F)) :
    |(distPathCount E t 1 : ℝ) - (E.card : ℝ) ^ 2 * (Fintype.card F : ℝ)⁻¹| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
  have h := abs_sum_distKernel_sub_le hchar hd ht (setIndicator_nonneg E) (setIndicator_nonneg E)
  rw [← distPathCount_one_eq_sum_distKernel, l1Norm_setIndicator, l2Norm_setIndicator,
    mul_assoc (2 * _), Real.mul_self_sqrt (Nat.cast_nonneg _),
    show (Fintype.card F : ℝ)⁻¹ * (E.card : ℝ) * (E.card : ℝ) =
      (E.card : ℝ) ^ 2 * (Fintype.card F : ℝ)⁻¹ by ring] at h
  exact h

/-- **Finite-field Sobolev / zero-mean operator bound for `sqDist`**: for any real-valued functions
`f, g : (Fin d → F) → ℝ` over a finite field `F` of odd characteristic and `t ≠ 0`,
$|\langle T_{t, 0}^{\mathrm{sqDist}} f, g \rangle| \le
2 |F|^{(d - 1) / 2} \|f\|_{\ell^2} \|g\|_{\ell^2}$. -/
theorem abs_l2Inner_zeroMeanEdgeOp_sqDist_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {t : F} (hchar : ringChar F ≠ 2) (ht : t ≠ 0) (f g : (Fin d → F) → ℝ) :
    |l2Inner (zeroMeanEdgeOp sqDist t f) g| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by
  classical
  let ψ : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_op :
      (∑ z : Fin d → F, phiEdgeOp sqDist t f z) =
        ((sphereSet F d t).ncard : ℝ) * ∑ y : Fin d → F, f y := by
    simp_rw [← distEdgeOp_def, distEdgeOp_eq_sum_distKernel, distKernel_eq_sphereIndicator_sub]
    rw [Finset.sum_comm]
    have hshift (y : Fin d → F) :
        (∑ z : Fin d → F, sphereIndicator F d t (z - y) * f y) =
          ((sphereSet F d t).ncard : ℝ) * f y := by
      rw [← Finset.sum_mul, ← sum_sphereIndicator_eq_ncard]
      exact congrArg (· * f y) ((Equiv.subRight y).sum_comp (sphereIndicator F d t))
    simp_rw [hshift, ← Finset.mul_sum]
  have hinner_eq :
      l2Inner (zeroMeanEdgeOp sqDist t f) g =
        (∑ x : Fin d → F, ∑ y : Fin d → F, g x * f y * distKernel t x y) -
          (q ^ d)⁻¹ * ((sphereSet F d t).ncard : ℝ) *
            (∑ y : Fin d → F, f y) * (∑ x : Fin d → F, g x) := by
    rw [l2Inner_def]
    simp_rw [zeroMeanEdgeOp_def, sub_mul]
    rw [Finset.sum_sub_distrib, hsum_op, zpow_neg, zpow_natCast]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← distEdgeOp_def, distEdgeOp_eq_sum_distKernel, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    · rw [← Finset.mul_sum]; ring
  have hexp := sum_distKernel_eq_ffDFT hψ t g f
  rw [← Finset.add_sum_erase Finset.univ
    (fun m : Fin d → F ↦ ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ g m) * ffDFT ψ f m)
    (Finset.mem_univ 0), mul_add] at hexp
  have hm0 :
      (Fintype.card F : ℂ) ^ (2 * d) *
          (ffDFT ψ (sphereIndicator F d t) 0 * star (ffDFT ψ g 0) * ffDFT ψ f 0) =
        ((((q ^ d)⁻¹ * ((sphereSet F d t).ncard : ℝ) *
            (∑ y : Fin d → F, f y) * (∑ x : Fin d → F, g x)) : ℝ) : ℂ) := by
    rw [ffDFT_sphereIndicator_zero, ffDFT_zero, ffDFT_zero, star_mul', star_inv₀, star_pow,
      star_natCast, star_sum]
    rw [show (∑ x : Fin d → F, star (g x : ℂ)) = ∑ x : Fin d → F, (g x : ℂ) from
      Finset.sum_congr rfl fun x _ ↦ Complex.conj_ofReal (g x)]
    dsimp [q]; push_cast; rw [two_mul, pow_add]; field_simp
  have hinnerC :
      (l2Inner (zeroMeanEdgeOp sqDist t f) g : ℂ) =
        (Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
            ffDFT ψ (sphereIndicator F d t) m * star (ffDFT ψ g m) * ffDFT ψ f m := by
    rw [hinner_eq, Complex.ofReal_sub, Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
    rw [hexp, hm0, add_sub_cancel_left]
  have hsqrt_le : ∀ h : (Fin d → F) → ℝ,
      Real.sqrt (q ^ d * ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ h m‖ ^ 2) ≤
        l2Norm h := by
    intro h
    rw [← Real.sqrt_sq (l2Norm_nonneg h)]
    refine Real.sqrt_le_sqrt ?_
    calc
      q ^ d * ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ h m‖ ^ 2 ≤
        q ^ d * ∑ m : Fin d → F, ‖ffDFT ψ h m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ sq_nonneg _)
          (by positivity)
      _ = l2Norm h ^ 2 := by
        rw [sum_norm_ffDFT_sq hψ h, mul_inv_cancel_left₀ (pow_ne_zero d hq_pos.ne')]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hinnerC]
  refine (norm_sum_erase_zero_sphere_ffDFT_le hchar hψ ht g f).trans ?_
  calc
    2 * q ^ (((d : ℝ) - 1) / 2) *
        Real.sqrt (q ^ d * ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ g m‖ ^ 2) *
        Real.sqrt (q ^ d * ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖ffDFT ψ f m‖ ^ 2) ≤
      2 * q ^ (((d : ℝ) - 1) / 2) * l2Norm g * l2Norm f :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hsqrt_le g) (by positivity))
        (hsqrt_le f) (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (l2Norm_nonneg g))
    _ = 2 * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by ring

/-- For `2 ≤ d`, `ringChar F ≠ 2`, and `t ≠ 0`, the distance graph edge operator `sqDist` satisfies
the finite-field smoothing property `IsSmoothingOfOrder 2 sqDist t (((d : ℝ) - 1) / 2)` of order
$(d - 1) / 2$ with constant $C = 2$. -/
theorem isSmoothingOfOrder_sqDist {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {t : F} (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0) :
    IsSmoothingOfOrder (d := d) 2 sqDist t (((d : ℝ) - 1) / 2) := by
  rw [isSmoothingOfOrder_def]
  set q : ℝ := (Fintype.card F : ℝ)
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_rpow : q ^ (d - 1) = q ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hfiber_left (x : Fin d → F) :
      {y : Fin d → F | sqDist x y = t}.ncard = (sphereSet F d t).ncard := by
    have himg : Equiv.subLeft x '' {y : Fin d → F | sqDist x y = t} = sphereSet F d t := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨x - z, ?_, sub_sub_cancel x z⟩⟩
      · rintro ⟨y, hy, rfl⟩
        rw [mem_sphereSet_iff, Equiv.subLeft_apply, ← sqDist_def]
        exact hy
      · rw [mem_sphereSet_iff] at hz
        rw [Set.mem_ofPred_eq, sqDist_def, sub_sub_cancel]
        exact hz
    rw [← himg, Set.ncard_image_of_injective _ (Equiv.subLeft x).injective]
  have hfiber_right (y : Fin d → F) :
      {x : Fin d → F | sqDist x y = t}.ncard = (sphereSet F d t).ncard := by
    have himg : Equiv.subRight y '' {x : Fin d → F | sqDist x y = t} = sphereSet F d t := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨z + y, ?_, add_sub_cancel_right z y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        rw [mem_sphereSet_iff, Equiv.subRight_apply, ← sqDist_def]
        exact hx
      · rw [mem_sphereSet_iff] at hz
        rw [Set.mem_ofPred_eq, sqDist_def, add_sub_cancel_right]
        exact hz
    rw [← himg, Set.ncard_image_of_injective _ (Equiv.subRight y).injective]
  have hfiber_bound :
      ((sphereSet F d t).ncard : ℝ) ≤ 2 * q ^ ((d : ℝ) - 1) := by
    rw [← hq_rpow]
    exact ncard_sphereSet_le hchar (by omega) ht
  have hpair_ncard :
      {p : (Fin d → F) × (Fin d → F) | sqDist p.1 p.2 = t}.ncard =
        Fintype.card F ^ d * (sphereSet F d t).ncard := by
    classical
    let e : (Fin d → F) × (Fin d → F) ≃ (Fin d → F) × (Fin d → F) :=
      { toFun := fun p ↦ (p.1, p.1 - p.2)
        invFun := fun q ↦ (q.1, q.1 - q.2)
        left_inv := fun p ↦ Prod.ext rfl (sub_sub_cancel p.1 p.2)
        right_inv := fun q ↦ Prod.ext rfl (sub_sub_cancel q.1 q.2) }
    have himg :
        e '' {p : (Fin d → F) × (Fin d → F) | sqDist p.1 p.2 = t} =
          (Set.univ : Set (Fin d → F)) ×ˢ sphereSet F d t := by
      ext r
      refine ⟨?_, fun hr ↦ ⟨(r.1, r.1 - r.2), ?_, Prod.ext rfl (sub_sub_cancel r.1 r.2)⟩⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Set.mem_univ _, ?_⟩
        rw [mem_sphereSet_iff]
        change sqNorm (p.1 - p.2) = t
        rw [← sqDist_def]
        exact hp
      · rw [Set.mem_prod, mem_sphereSet_iff] at hr
        rw [Set.mem_ofPred_eq, sqDist_def, sub_sub_cancel]
        exact hr.2
    rw [← Set.ncard_image_of_injective _ e.injective, himg, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hq3 : 3 ≤ Fintype.card F := by
    classical
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h0m1 : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
    have h1m1 : (1 : F) ≠ -1 := fun h ↦
      h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_eq_neg.mpr h)
    have hcard : ({0, 1, -1} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h0m1]),
        Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
    exact hcard ▸ Finset.card_le_univ ({0, 1, -1} : Finset F)
  have hq3R : (3 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq3
  have hsphere_lower : (2 : ℝ)⁻¹ * q ^ ((d : ℝ) - 1) ≤ ((sphereSet F d t).ncard : ℝ) := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rcases ncard_sphereSet_two_eq hchar ht with h | h <;> rw [h]
      · rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
        linarith
      · rw [Nat.cast_add, Nat.cast_one]
        linarith
    · have hsub := (abs_le.mp (abs_ncard_sphereSet_sub_le_half (d := d) hchar (by omega) ht)).1
      change -q ^ (((d : ℝ) - 1) / 2) ≤ ((sphereSet F d t).ncard : ℝ) - q ^ (d - 1) at hsub
      rw [hq_rpow] at hsub
      have hexp1 : (1 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
        have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      have h2_le_half : (2 : ℝ) ≤ q ^ (((d : ℝ) - 1) / 2) := by
        calc
          (2 : ℝ) ≤ q := by linarith
          _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
          _ ≤ q ^ (((d : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1
      have hhalf_sq :
          q ^ (((d : ℝ) - 1) / 2) * q ^ (((d : ℝ) - 1) / 2) = q ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_add hq_pos]
        exact congrArg (q ^ ·) (by ring)
      have herr_le : q ^ (((d : ℝ) - 1) / 2) ≤ (2 : ℝ)⁻¹ * q ^ ((d : ℝ) - 1) := by
        calc
          q ^ (((d : ℝ) - 1) / 2) = (2 : ℝ)⁻¹ * (2 * q ^ (((d : ℝ) - 1) / 2)) := by ring
          _ ≤ (2 : ℝ)⁻¹ * (q ^ (((d : ℝ) - 1) / 2) * q ^ (((d : ℝ) - 1) / 2)) := by gcongr
          _ = (2 : ℝ)⁻¹ * q ^ ((d : ℝ) - 1) := by rw [hhalf_sq]
      linarith
  have hpair_lower :
      (2 : ℝ)⁻¹ * q ^ (2 * (d : ℝ) - 1) ≤
        ({p : (Fin d → F) × (Fin d → F) | sqDist p.1 p.2 = t}.ncard : ℝ) := by
    rw [hpair_ncard, Nat.cast_mul, Nat.cast_pow]
    have hqd_exp : q ^ d * q ^ ((d : ℝ) - 1) = q ^ (2 * (d : ℝ) - 1) := by
      rw [← Real.rpow_natCast q d, ← Real.rpow_add hq_pos]
      exact congrArg (q ^ ·) (by ring)
    calc
      (2 : ℝ)⁻¹ * q ^ (2 * (d : ℝ) - 1) = q ^ d * ((2 : ℝ)⁻¹ * q ^ ((d : ℝ) - 1)) := by
        rw [← hqd_exp]; ring
      _ ≤ q ^ d * ((sphereSet F d t).ncard : ℝ) := by gcongr
  refine ⟨zero_lt_two, by linarith, by omega, Fintype.card_pos, ?_, ?_, hpair_lower, ?_⟩
  · intro x
    rw [hfiber_left x]
    exact hfiber_bound
  · intro y
    rw [hfiber_right y]
    exact hfiber_bound
  · intro f g
    have hq_exp : q ^ ((d : ℝ) - 1) * q ^ (-(((d : ℝ) - 1) / 2)) = q ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hq_pos]
      exact congrArg (q ^ ·) (by ring)
    rw [mul_assoc 2, hq_exp]
    exact abs_l2Inner_zeroMeanEdgeOp_sqDist_le hchar ht f g

end FunctionalAndSmoothing

end Papers.arxiv_2101_00748
