module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqin Qian, Xiwang Cao, Wei Lu, Patrick
   Sole, "A new method for constructing linear codes with small hulls", arXiv:2103.10874 (v1),
   https://arxiv.org/abs/2103.10874. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Set.Image
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Finite-Field Character Sums and Positive-Characteristic Gauss-Type Sums

This module formalizes the character orthogonality relations and positive-characteristic
Gauss-type sum identities for homomorphisms from a finite field $E$ (such as $\mathbb{F}_{r^m}$)
into the unit group $K^\times$ of a field $K$ (such as $\overline{\mathbb{F}}_q$).

For a multiplicative homomorphism $\varphi : E^\times \to K^\times$ (`Eˣ →* Kˣ`), the trivial
homomorphism is `1` and the conjugate is `φ⁻¹` (satisfying `φ⁻¹ x = (φ x)⁻¹ = φ (x⁻¹)`).
For an additive-to-multiplicative homomorphism $\chi : E \to K^\times$ (`AddChar E Kˣ`), the
trivial homomorphism is `1` and the conjugate is `χ⁻¹` (satisfying `χ⁻¹ x = (χ x)⁻¹ = χ (-x)`).
Their Gauss-type sum is
$$g(\varphi, \chi) = \sum_{x \in E^\times} \varphi(x)\chi(x), \qquad
  \overline{g(\varphi, \chi)} = g(\varphi^{-1}, \chi^{-1}).$$

## Main declarations

- `Papers.arxiv_2103_10874.sum_units_mulHom_one`,
  `Papers.arxiv_2103_10874.sum_units_mulHom_of_ne_one`,
  `Papers.arxiv_2103_10874.sum_units_mulHom_eq`,
  `Papers.arxiv_2103_10874.sum_units_mulHom_eq_of_card_eq`:
  orthogonality of multiplicative homomorphisms `φ : Eˣ →* Kˣ`.
- `Papers.arxiv_2103_10874.sum_addChar_one`,
  `Papers.arxiv_2103_10874.sum_addChar_of_ne_one`,
  `Papers.arxiv_2103_10874.sum_addChar_eq`,
  `Papers.arxiv_2103_10874.sum_addChar_eq_of_card_eq`:
  orthogonality of additive-to-multiplicative homomorphisms `χ : AddChar E Kˣ`.
- `Papers.arxiv_2103_10874.gaussPairSum`,
  `Papers.arxiv_2103_10874.gaussPairSum_def`,
  `Papers.arxiv_2103_10874.conjGaussPairSum`,
  `Papers.arxiv_2103_10874.conjGaussPairSum_def`,
  `Papers.arxiv_2103_10874.conjGaussPairSum_eq_sum`:
  the Gauss-type sum `g(φ, χ)` and its conjugate `g(φ⁻¹, χ⁻¹)`.
- `Papers.arxiv_2103_10874.gaussPairSum_one_one`,
  `Papers.arxiv_2103_10874.gaussPairSum_one_one_of_card_eq`,
  `Papers.arxiv_2103_10874.gaussPairSum_one_of_ne_one`,
  `Papers.arxiv_2103_10874.gaussPairSum_of_ne_one_one`:
  special values of `gaussPairSum` when at least one homomorphism is trivial.
- `Papers.arxiv_2103_10874.gaussPairSum_mul_conj`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_conjGaussPairSum`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_conj_of_card_eq`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_conj_mem_range_castHom`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_conj_mem_range_algebraMap`:
  norm-squared identity `g(φ, χ) * g(φ⁻¹, χ⁻¹) = |E|` and prime-subfield membership.
- `Papers.arxiv_2103_10874.gaussPairSum_mulShift`,
  `Papers.arxiv_2103_10874.gaussPairSum_inv_right`,
  `Papers.arxiv_2103_10874.gaussPairSum_inv_left`,
  `Papers.arxiv_2103_10874.gaussPairSum_inv_left_eq_conj`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_gaussPairSum_inv_left`,
  `Papers.arxiv_2103_10874.gaussPairSum_mul_gaussPairSum_inv_left_of_card_eq`,
  `Papers.arxiv_2103_10874.gaussPairSum_pow_prime_pow`,
  `Papers.arxiv_2103_10874.gaussPairSum_pow_char_pow`:
  shift, inversion, product, and Frobenius `p ^ s`-power transformation identities.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 2.2: `sum_units_mulHom_one`, `sum_units_mulHom_of_ne_one`,
  `sum_units_mulHom_eq`, `sum_units_mulHom_eq_of_card_eq`.
- Section 2.2: `sum_addChar_one`, `sum_addChar_of_ne_one`, `sum_addChar_eq`,
  `sum_addChar_eq_of_card_eq`.
- Section 2.3 (definitions): `gaussPairSum`, `gaussPairSum_def`, `conjGaussPairSum`,
  `conjGaussPairSum_def`, `conjGaussPairSum_eq_sum`.
- Section 2.3: `gaussPairSum_one_one`, `gaussPairSum_one_one_of_card_eq`,
  `gaussPairSum_one_of_ne_one`, `gaussPairSum_of_ne_one_one`.
- Section 2.3: `gaussPairSum_mul_conj`, `gaussPairSum_mul_conjGaussPairSum`,
  `gaussPairSum_mul_conj_of_card_eq`, `gaussPairSum_mul_conj_mem_range_castHom`,
  `gaussPairSum_mul_conj_mem_range_algebraMap`.
- Section 2.3: `gaussPairSum_mulShift`, `gaussPairSum_inv_right`,
  `gaussPairSum_inv_left`, `gaussPairSum_inv_left_eq_conj`,
  `gaussPairSum_mul_gaussPairSum_inv_left`, `gaussPairSum_mul_gaussPairSum_inv_left_of_card_eq`,
  `gaussPairSum_pow_prime_pow`, `gaussPairSum_pow_char_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10874

/-!
### Orthogonality of Homomorphisms
-/

/-- The sum of the trivial multiplicative homomorphism `1 : Eˣ →* Kˣ` over `Eˣ` equals
`|E| - 1` in `K`. -/
theorem sum_units_mulHom_one {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ] [Field K] :
    ∑ x : Eˣ, ((1 : Eˣ →* Kˣ) x : K) = ((Fintype.card E - 1 : ℕ) : K) := by
  have hcard : Fintype.card Eˣ = Fintype.card E - 1 := by
    classical
    convert Fintype.card_units E
  simp [hcard]

/-- The sum of a nontrivial multiplicative homomorphism `φ : Eˣ →* Kˣ` over `Eˣ` is `0`. -/
theorem sum_units_mulHom_of_ne_one {E K : Type*} [Field E] [Fintype Eˣ] [Field K]
    {φ : Eˣ →* Kˣ} (hφ : φ ≠ 1) :
    ∑ x : Eˣ, (φ x : K) = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hφ
  have hy' : (φ y : K) ≠ 1 := fun h ↦ hy (Units.ext h)
  refine eq_zero_of_mul_eq_self_left hy' ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x ↦ ?_
  simp [map_mul]

/-- Orthogonality relation for multiplicative homomorphisms `φ : Eˣ →* Kˣ`: the sum of `φ x`
over `x ∈ Eˣ` is `|E| - 1` when `φ = 1`, and `0` otherwise. -/
theorem sum_units_mulHom_eq {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ] [Field K]
    (φ : Eˣ →* Kˣ) [Decidable (φ = 1)] :
    ∑ x : Eˣ, (φ x : K) = if φ = 1 then ((Fintype.card E - 1 : ℕ) : K) else 0 := by
  split_ifs with hφ
  · subst hφ
    exact sum_units_mulHom_one
  · exact sum_units_mulHom_of_ne_one hφ

/-- Orthogonality relation for multiplicative homomorphisms `φ : Eˣ →* Kˣ` when `|E| = r ^ m`:
the sum of `φ x` over `x ∈ Eˣ` is `r ^ m - 1` when `φ = 1`, and `0` otherwise. -/
theorem sum_units_mulHom_eq_of_card_eq {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field K] {r m : ℕ} (hE : Fintype.card E = r ^ m) (φ : Eˣ →* Kˣ) [Decidable (φ = 1)] :
    ∑ x : Eˣ, (φ x : K) = if φ = 1 then (r : K) ^ m - 1 else 0 := by
  rw [sum_units_mulHom_eq]
  split_ifs
  · have hpos : 1 ≤ r ^ m := hE ▸ Fintype.card_pos
    rw [hE, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]
  · rfl

/-- The sum of the trivial additive character `1 : AddChar E Kˣ` over `E` equals `|E|` in `K`. -/
theorem sum_addChar_one {E K : Type*} [Field E] [Fintype E] [Field K] :
    ∑ x : E, ((1 : AddChar E Kˣ) x : K) = (Fintype.card E : K) := by
  simp

/-- The sum of a nontrivial additive character `χ : AddChar E Kˣ` over `E` is `0`. -/
theorem sum_addChar_of_ne_one {E K : Type*} [Field E] [Fintype E] [Field K]
    {χ : AddChar E Kˣ} (hχ : χ ≠ 1) :
    ∑ x : E, (χ x : K) = 0 := by
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp hχ
  have hy' : (χ y : K) ≠ 1 := fun h ↦ hy (Units.ext h)
  refine eq_zero_of_mul_eq_self_left hy' ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x ↦ ?_
  simp [AddChar.map_add_eq_mul]

/-- Orthogonality relation for additive characters `χ : AddChar E Kˣ`: the sum of `χ x` over
`x ∈ E` is `|E|` when `χ = 1`, and `0` otherwise. -/
theorem sum_addChar_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    (χ : AddChar E Kˣ) [Decidable (χ = 1)] :
    ∑ x : E, (χ x : K) = if χ = 1 then (Fintype.card E : K) else 0 := by
  split_ifs with hχ
  · subst hχ
    exact sum_addChar_one
  · exact sum_addChar_of_ne_one hχ

/-- Orthogonality relation for additive characters `χ : AddChar E Kˣ` when `|E| = r ^ m`: the sum
of `χ x` over `x ∈ E` is `r ^ m` when `χ = 1`, and `0` otherwise. -/
theorem sum_addChar_eq_of_card_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    {r m : ℕ} (hE : Fintype.card E = r ^ m) (χ : AddChar E Kˣ) [Decidable (χ = 1)] :
    ∑ x : E, (χ x : K) = if χ = 1 then (r : K) ^ m else 0 := by
  rw [sum_addChar_eq, hE, Nat.cast_pow]

/-!
### Gauss-Type Character Sums `g(φ, χ)`
-/

/-- The finite-field Gauss-type character sum
`g(φ, χ) = ∑ x ∈ Eˣ, φ x * χ x` for `φ : Eˣ →* Kˣ` and `χ : AddChar E Kˣ`. -/
noncomputable def gaussPairSum {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) : K :=
  let _ := Classical.decEq E
  ∑ x : Eˣ, (φ x : K) * (χ (x : E) : K)

/-- Unfolding formula for `gaussPairSum` over any `Fintype Eˣ` instance. -/
theorem gaussPairSum_def {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    gaussPairSum φ χ = ∑ x : Eˣ, (φ x : K) * (χ (x : E) : K) := by
  classical
  rw [gaussPairSum]
  convert rfl

/-- The conjugate Gauss-type character sum `g(φ⁻¹, χ⁻¹)`. -/
noncomputable def conjGaussPairSum {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) : K :=
  gaussPairSum φ⁻¹ χ⁻¹

/-- Definitional equation for `conjGaussPairSum`. -/
@[simp]
theorem conjGaussPairSum_def {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    conjGaussPairSum φ χ = gaussPairSum φ⁻¹ χ⁻¹ :=
  rfl

/-- Explicit unit-sum expansion `∑ x ∈ Eˣ, φ (x⁻¹) * χ (-x)` for `conjGaussPairSum`. -/
theorem conjGaussPairSum_eq_sum {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    conjGaussPairSum φ χ = ∑ x : Eˣ, (φ x⁻¹ : K) * (χ (-(x : E)) : K) := by
  rw [conjGaussPairSum_def, gaussPairSum_def]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [MonoidHom.inv_apply, ← map_inv, AddChar.inv_apply]

private lemma sum_eq_zero_add_sum_units {E K : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [AddCommMonoid K] (f : E → K) :
    ∑ x : E, f x = f 0 + ∑ u : Eˣ, f (u : E) := by
  classical
  have h1 : ∑ x : E, f x = f 0 + ∑ x ∈ Finset.univ.erase (0 : E), f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : E))).symm
  have h2 : ∑ u : Eˣ, f (u : E) = ∑ x ∈ Finset.univ.erase (0 : E), f x := by
    refine Finset.sum_bij (fun u _ ↦ (u : E)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  rw [h1, h2]

/-- Evaluation of `gaussPairSum` at the trivial characters `(1, 1)`: equals `|E| - 1` in `K`. -/
theorem gaussPairSum_one_one {E K : Type*} [Field E] [Fintype E] [Field K] :
    gaussPairSum (1 : Eˣ →* Kˣ) (1 : AddChar E Kˣ) = ((Fintype.card E - 1 : ℕ) : K) := by
  classical
  rw [gaussPairSum_def]
  simpa using sum_units_mulHom_one (E := E) (K := K)

/-- Evaluation of `gaussPairSum` at `(1, 1)` when `|E| = r ^ m`: equals `r ^ m - 1` in `K`. -/
theorem gaussPairSum_one_one_of_card_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    {r m : ℕ} (hE : Fintype.card E = r ^ m) :
    gaussPairSum (1 : Eˣ →* Kˣ) (1 : AddChar E Kˣ) = (r : K) ^ m - 1 := by
  have hpos : 1 ≤ r ^ m := hE ▸ Fintype.card_pos
  rw [gaussPairSum_one_one, hE, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]

/-- Evaluation of `gaussPairSum` at `(1, χ)` for nontrivial `χ`: equals `-1` in `K`. -/
theorem gaussPairSum_one_of_ne_one {E K : Type*} [Field E] [Fintype E] [Field K]
    {χ : AddChar E Kˣ} (hχ : χ ≠ 1) :
    gaussPairSum (1 : Eˣ →* Kˣ) χ = -1 := by
  classical
  rw [gaussPairSum_def]
  have hsum : ∑ x : E, (χ x : K) = 0 := sum_addChar_of_ne_one hχ
  rw [sum_eq_zero_add_sum_units (fun x : E ↦ (χ x : K)), χ.map_zero_eq_one,
    Units.val_one] at hsum
  have hunit : ∑ x : Eˣ, ((1 : Eˣ →* Kˣ) x : K) * (χ (x : E) : K) =
      ∑ x : Eˣ, (χ (x : E) : K) := by
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    simp
  rw [hunit]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Evaluation of `gaussPairSum` at `(φ, 1)` for nontrivial `φ`: equals `0` in `K`. -/
theorem gaussPairSum_of_ne_one_one {E K : Type*} [Field E] [Fintype E] [Field K]
    {φ : Eˣ →* Kˣ} (hφ : φ ≠ 1) :
    gaussPairSum φ (1 : AddChar E Kˣ) = 0 := by
  classical
  rw [gaussPairSum_def]
  have hunit : ∑ x : Eˣ, (φ x : K) * ((1 : AddChar E Kˣ) (x : E) : K) =
      ∑ x : Eˣ, (φ x : K) := by
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    simp
  rw [hunit]
  exact sum_units_mulHom_of_ne_one hφ

/-- Norm-squared identity: for nontrivial `φ : Eˣ →* Kˣ` and nontrivial `χ : AddChar E Kˣ`,
`g(φ, χ) * g(φ⁻¹, χ⁻¹) = |E|` in `K`. -/
theorem gaussPairSum_mul_conj {E K : Type*} [Field E] [Fintype E] [Field K]
    {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ} (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ⁻¹ = (Fintype.card E : K) := by
  classical
  rw [gaussPairSum_def, gaussPairSum_def, Finset.mul_sum]
  have hinner : ∀ y : Eˣ,
      (∑ x : Eˣ, (φ x : K) * (χ (x : E) : K)) * ((φ⁻¹ y : K) * (χ⁻¹ (y : E) : K)) =
        ∑ x : Eˣ, (φ x : K) * (χ ((y : E) * ((x : E) - 1)) : K) := by
    intro y
    have hbij :
        (∑ x : Eˣ, (φ (x * y) : K) * (χ ((x * y : Eˣ) : E) : K)) =
          ∑ x : Eˣ, (φ x : K) * (χ (x : E) : K) :=
      (Fintype.sum_equiv (Equiv.mulRight y⁻¹)
        (fun x : Eˣ ↦ (φ x : K) * (χ (x : E) : K))
        (fun x : Eˣ ↦ (φ (x * y) : K) * (χ ((x * y : Eˣ) : E) : K))
        fun x ↦ by simp).symm
    rw [← hbij, Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    simp only [← Units.val_mul]
    congr 1
    rw [map_mul, MonoidHom.inv_apply, AddChar.inv_apply, Units.val_mul]
    have hmul : (φ x * φ y) * χ ((x : E) * (y : E)) * ((φ y)⁻¹ * χ (-(y : E))) =
        φ x * (χ ((x : E) * (y : E)) * χ (-(y : E))) := by
      rw [mul_mul_mul_comm, mul_inv_cancel_right]
    rw [hmul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hunit_sum : ∀ x : Eˣ,
      ∑ y : Eˣ, (χ ((y : E) * ((x : E) - 1)) : K) =
        (∑ y : E, (χ (y * ((x : E) - 1)) : K)) - 1 := by
    intro x
    have h0 := sum_eq_zero_add_sum_units (fun y : E ↦ (χ (y * ((x : E) - 1)) : K))
    rw [zero_mul, χ.map_zero_eq_one, Units.val_one] at h0
    exact eq_sub_of_add_eq' h0.symm
  simp_rw [← Finset.mul_sum, hunit_sum, mul_sub (φ _ : K), mul_one, Finset.sum_sub_distrib,
    sum_units_mulHom_of_ne_one hφ, sub_zero]
  have hsingle : ∀ x : Eˣ,
      (φ x : K) * ∑ y : E, (χ (y * ((x : E) - 1)) : K) =
        if x = 1 then (Fintype.card E : K) else 0 := by
    intro x
    split_ifs with hx
    · subst hx
      simp
    · have hne : (x : E) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx (Units.ext h))
      have hshift : χ.mulShift ((x : E) - 1) ≠ 1 := AddChar.IsPrimitive.of_ne_one hχ hne
      have hzero : ∑ y : E, (χ (y * ((x : E) - 1)) : K) = 0 := by
        simpa [AddChar.mulShift_apply, mul_comm] using sum_addChar_of_ne_one hshift
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ hsingle x]
  simp

/-- Norm-squared identity written via `conjGaussPairSum`: for nontrivial `φ` and `χ`,
`g(φ, χ) * conjGaussPairSum φ χ = |E|` in `K`. -/
theorem gaussPairSum_mul_conjGaussPairSum {E K : Type*} [Field E] [Fintype E] [Field K]
    {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ} (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * conjGaussPairSum φ χ = (Fintype.card E : K) := by
  rw [conjGaussPairSum_def, gaussPairSum_mul_conj hφ hχ]

/-- Norm-squared identity when `|E| = r ^ m`: `g(φ, χ) * g(φ⁻¹, χ⁻¹) = r ^ m` in `K`. -/
theorem gaussPairSum_mul_conj_of_card_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    {r m : ℕ} (hE : Fintype.card E = r ^ m) {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ}
    (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ⁻¹ = (r : K) ^ m := by
  rw [gaussPairSum_mul_conj hφ hχ, hE, Nat.cast_pow]

/-- Prime-subfield membership of `g(φ, χ) * g(φ⁻¹, χ⁻¹)` in characteristic `p` via
`ZMod.castHom`. -/
theorem gaussPairSum_mul_conj_mem_range_castHom {E K : Type*} [Field E] [Fintype E] [Field K]
    (p : ℕ) [CharP K p] {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ} (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ⁻¹ ∈ Set.range (ZMod.castHom dvd_rfl K) := by
  rw [gaussPairSum_mul_conj hφ hχ]
  exact ⟨Fintype.card E, map_natCast (ZMod.castHom dvd_rfl K) _⟩

/-- Prime-subfield membership of `g(φ, χ) * g(φ⁻¹, χ⁻¹)` in characteristic `p` via
`algebraMap (ZMod p) K`. -/
theorem gaussPairSum_mul_conj_mem_range_algebraMap {E K : Type*} [Field E] [Fintype E] [Field K]
    (p : ℕ) [Algebra (ZMod p) K] {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ} (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ⁻¹ ∈ Set.range (algebraMap (ZMod p) K) := by
  rw [gaussPairSum_mul_conj hφ hχ]
  exact ⟨Fintype.card E, map_natCast (algebraMap (ZMod p) K) _⟩

/-- Shifting the additive character `χ` by a unit `b : Eˣ` multiplies `gaussPairSum φ χ` by
`φ⁻¹ b`. -/
theorem gaussPairSum_mulShift {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) (b : Eˣ) :
    gaussPairSum φ (χ.mulShift (b : E)) = (φ⁻¹ b : K) * gaussPairSum φ χ := by
  classical
  rw [gaussPairSum_def, gaussPairSum_def, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun x ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, Units.val_mul, AddChar.mulShift_apply, map_mul,
    MonoidHom.inv_apply, ← map_inv]
  have hx : ((b : E) * ((b⁻¹ : Eˣ) : E) * (x : E)) = (x : E) := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [← mul_assoc (b : E), hx]
  ring

/-- Transformation of `gaussPairSum` under inverting the additive character:
`g(φ, χ⁻¹) = φ (-1) * g(φ, χ)`. -/
theorem gaussPairSum_inv_right {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    gaussPairSum φ χ⁻¹ = (φ (-1) : K) * gaussPairSum φ χ := by
  have h := gaussPairSum_mulShift φ χ (-1)
  rw [Units.coe_neg_one, ← AddChar.inv_mulShift, MonoidHom.inv_apply, ← map_inv,
    inv_neg_one] at h
  exact h

/-- Transformation of `gaussPairSum` under inverting the multiplicative character:
`g(φ⁻¹, χ) = φ (-1) * g(φ⁻¹, χ⁻¹)`. -/
theorem gaussPairSum_inv_left {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    gaussPairSum φ⁻¹ χ = (φ (-1) : K) * gaussPairSum φ⁻¹ χ⁻¹ := by
  have h := gaussPairSum_inv_right φ⁻¹ χ⁻¹
  rw [inv_inv, MonoidHom.inv_apply, ← map_inv, inv_neg_one] at h
  exact h

/-- Transformation of `gaussPairSum` under inverting the multiplicative character, written via
`conjGaussPairSum`: `g(φ⁻¹, χ) = φ (-1) * conjGaussPairSum φ χ`. -/
theorem gaussPairSum_inv_left_eq_conj {E K : Type*} [Field E] [Fintype E] [Field K]
    (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) :
    gaussPairSum φ⁻¹ χ = (φ (-1) : K) * conjGaussPairSum φ χ := by
  rw [conjGaussPairSum_def, gaussPairSum_inv_left]

/-- Product of `g(φ, χ)` and `g(φ⁻¹, χ)` for nontrivial `φ` and `χ`:
`g(φ, χ) * g(φ⁻¹, χ) = φ (-1) * |E|` in `K`. -/
theorem gaussPairSum_mul_gaussPairSum_inv_left {E K : Type*} [Field E] [Fintype E] [Field K]
    {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ} (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ = (φ (-1) : K) * (Fintype.card E : K) := by
  rw [gaussPairSum_inv_left, mul_left_comm, gaussPairSum_mul_conj hφ hχ]

/-- Product of `g(φ, χ)` and `g(φ⁻¹, χ)` when `|E| = r ^ m`:
`g(φ, χ) * g(φ⁻¹, χ) = φ (-1) * r ^ m` in `K`. -/
theorem gaussPairSum_mul_gaussPairSum_inv_left_of_card_eq {E K : Type*} [Field E] [Fintype E]
    [Field K] {r m : ℕ} (hE : Fintype.card E = r ^ m) {φ : Eˣ →* Kˣ} {χ : AddChar E Kˣ}
    (hφ : φ ≠ 1) (hχ : χ ≠ 1) :
    gaussPairSum φ χ * gaussPairSum φ⁻¹ χ = (φ (-1) : K) * (r : K) ^ m := by
  rw [gaussPairSum_mul_gaussPairSum_inv_left hφ hχ, hE, Nat.cast_pow]

/-- Frobenius power identity in prime characteristic `p`: for every natural number `s`,
`g(φ, χ) ^ (p ^ s) = g(φ ^ (p ^ s), χ ^ (p ^ s))`. -/
theorem gaussPairSum_pow_prime_pow {E K : Type*} [Field E] [Fintype E] [Field K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) (s : ℕ) :
    (gaussPairSum φ χ) ^ (p ^ s) = gaussPairSum (φ ^ (p ^ s)) (χ ^ (p ^ s)) := by
  classical
  let _ : ExpChar K p := ExpChar.prime hp
  rw [gaussPairSum_def, gaussPairSum_def, sum_pow_char_pow p s Finset.univ]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [mul_pow, MonoidHom.pow_apply, pow_apply, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

/-- Frobenius power identity in prime characteristic `p` (typeclass `[Fact p.Prime]` variant). -/
theorem gaussPairSum_pow_char_pow {E K : Type*} [Field E] [Fintype E] [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (φ : Eˣ →* Kˣ) (χ : AddChar E Kˣ) (s : ℕ) :
    (gaussPairSum φ χ) ^ (p ^ s) = gaussPairSum (φ ^ (p ^ s)) (χ ^ (p ^ s)) :=
  gaussPairSum_pow_prime_pow Fact.out φ χ s

end Papers.arxiv_2103_10874

end
