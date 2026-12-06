module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import TauCeti.NumberTheory.Height.Absolute

import PaperLib.NumberTheory.Height.PolyEval
import TauCeti.NumberTheory.Height.Kronecker

/-!
# Foundations, Root Dominance, Discriminants, and Weil Height Estimates

This module establishes the foundational definitions and auxiliary algebraic/height lemmas for
Pethő's analysis of common values of linear recurrences (`arXiv:2111.11081`, Sections 1–2 and 5):

1. **Root dominance and characteristic-polynomial hypotheses**:
   - `HasSimpleConjugateDominantPair B β`: `β : ℂ` (`β.im ≠ 0`) and its complex conjugate form a
     pair of simple complex roots of `B : ℂ[X]` whose modulus strictly exceeds that of every
     other complex root of `B`.
   - `polyHouse P`: the maximal modulus $\overline{\lvert P \rvert}$ of the complex roots of `P`
     (and `0` if `P` has no complex roots).
   - `AreMultiplicativelyDependent α β`: existence of integers `(a, b) ≠ (0, 0)` with
     $\alpha^a \beta^b = 1$.
   - `PethoCharacteristicPairHyp A B α β`: the exact characteristic-polynomial hypotheses of
     Theorem 1.1 (``).
2. **Cubic discriminant identities** (Remark 1.4 and Corollary 1.5):
   - `cubicDiscriminant`: $-27 + 18ab + a^2b^2 - 4a^3 - 4b^3$ for $X^3 + aX^2 + bX + 1$, and its
     reciprocal counterpart $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3$ for $X^3 - aX^2 - bX - 1$.
3. **Absolute logarithmic Weil height inequalities** (Lemma 2.1):
   - Sum/difference, product/quotient, integer power, and rational power height bounds on `ℂ`.

## Main declarations

* `Papers.arxiv_2111_11081.HasSimpleConjugateDominantPair`
* `Papers.arxiv_2111_11081.polyHouse`
* `Papers.arxiv_2111_11081.AreMultiplicativelyDependent`
* `Papers.arxiv_2111_11081.PethoCharacteristicPairHyp`
* `Papers.arxiv_2111_11081.cubicDiscriminant`
* `Papers.arxiv_2111_11081.weilHeight_add_le`, `Papers.arxiv_2111_11081.weilHeight_sub_le`,
  `Papers.arxiv_2111_11081.weilHeight_mul_le`, `Papers.arxiv_2111_11081.weilHeight_div_le`,
  `Papers.arxiv_2111_11081.weilHeight_zpow_eq`, `Papers.arxiv_2111_11081.weilHeight_rpow_rat_eq`

## Source correspondence

* `main.tex` (`arXiv:2111.11081`):
  - Section 1 (`` setup & Remark 1.4): `HasSimpleConjugateDominantPair`,
    `polyHouse`, `AreMultiplicativelyDependent`, `PethoCharacteristicPairHyp`,
    `cubicDiscriminant`, `cubicDiscriminant_neg_neg_eq`
  - Section 2 (``): `weilHeight_add_le`, `weilHeight_sub_le`,
    `weilHeight_mul_le`, `weilHeight_div_le`, `weilHeight_zpow_eq`, `weilHeight_rpow_rat_eq`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Polynomial NumberField Height

namespace Papers.arxiv_2111_11081

/-! ### 1. Root Dominance, House of a Polynomial, and Multiplicative Dependence -/

/-- A complex polynomial `B : ℂ[X]` has `(β, conj β)` as its *simple conjugate dominant pair* if
`B ≠ 0`, `β` is non-real (`β.im ≠ 0`), both `β` and `starRingEnd ℂ β` have root multiplicity `1`,
and every complex root `w` of `B` distinct from `β` and `starRingEnd ℂ β` satisfies
`‖w‖ < ‖β‖`. -/
def HasSimpleConjugateDominantPair (B : ℂ[X]) (β : ℂ) : Prop :=
  B ≠ 0 ∧ β.im ≠ 0 ∧ B.rootMultiplicity β = 1 ∧
    B.rootMultiplicity (starRingEnd ℂ β) = 1 ∧
    ∀ w ∈ B.rootSet ℂ, w ≠ β → w ≠ starRingEnd ℂ β → ‖w‖ < ‖β‖

/-- Definitional unfolding of `HasSimpleConjugateDominantPair`. -/
theorem hasSimpleConjugateDominantPair_def (B : ℂ[X]) (β : ℂ) :
    HasSimpleConjugateDominantPair B β =
      (B ≠ 0 ∧ β.im ≠ 0 ∧ B.rootMultiplicity β = 1 ∧
        B.rootMultiplicity (starRingEnd ℂ β) = 1 ∧
        ∀ w ∈ B.rootSet ℂ, w ≠ β → w ≠ starRingEnd ℂ β → ‖w‖ < ‖β‖) :=
  rfl

/-- Characterization of `HasSimpleConjugateDominantPair`. -/
@[simp, grind =]
theorem hasSimpleConjugateDominantPair_iff (B : ℂ[X]) (β : ℂ) :
    HasSimpleConjugateDominantPair B β ↔
      B ≠ 0 ∧ β.im ≠ 0 ∧ B.rootMultiplicity β = 1 ∧
        B.rootMultiplicity (starRingEnd ℂ β) = 1 ∧
        ∀ w ∈ B.rootSet ℂ, w ≠ β → w ≠ starRingEnd ℂ β → ‖w‖ < ‖β‖ :=
  Iff.rfl

/-- A polynomial with a simple conjugate dominant pair is nonzero. -/
theorem HasSimpleConjugateDominantPair.ne_zero {B : ℂ[X]} {β : ℂ}
    (h : HasSimpleConjugateDominantPair B β) : B ≠ 0 :=
  h.1

/-- The dominant complex root `β` in a simple conjugate dominant pair has nonzero imaginary part. -/
theorem HasSimpleConjugateDominantPair.im_ne_zero {B : ℂ[X]} {β : ℂ}
    (h : HasSimpleConjugateDominantPair B β) : β.im ≠ 0 :=
  h.2.1

/-- In a simple conjugate dominant pair `(β, conj β)`, `β` and `starRingEnd ℂ β` are distinct. -/
theorem HasSimpleConjugateDominantPair.ne_conj {B : ℂ[X]} {β : ℂ}
    (h : HasSimpleConjugateDominantPair B β) : β ≠ starRingEnd ℂ β := by
  intro heq
  exact h.im_ne_zero (Complex.conj_eq_iff_im.mp heq.symm)

/-- The dominant complex root `β` is a root of `B`. -/
theorem HasSimpleConjugateDominantPair.isRoot {B : ℂ[X]} {β : ℂ}
    (h : HasSimpleConjugateDominantPair B β) : B.IsRoot β :=
  (rootMultiplicity_pos h.ne_zero).mp (h.2.2.1 ▸ Nat.zero_lt_one)

/-- The conjugate dominant root `starRingEnd ℂ β` is a root of `B`. -/
theorem HasSimpleConjugateDominantPair.isRoot_conj {B : ℂ[X]} {β : ℂ}
    (h : HasSimpleConjugateDominantPair B β) : B.IsRoot (starRingEnd ℂ β) :=
  (rootMultiplicity_pos h.ne_zero).mp (h.2.2.2.1 ▸ Nat.zero_lt_one)

/-- Every complex root `w` of `B` outside `{β, starRingEnd ℂ β}` satisfies `‖w‖ < ‖β‖`. -/
theorem HasSimpleConjugateDominantPair.norm_lt {B : ℂ[X]} {β w : ℂ}
    (h : HasSimpleConjugateDominantPair B β) (hw : w ∈ B.rootSet ℂ)
    (hne₁ : w ≠ β) (hne₂ : w ≠ starRingEnd ℂ β) : ‖w‖ < ‖β‖ :=
  h.2.2.2.2 w hw hne₁ hne₂

/-- If `Q : ℂ[X]` is nonzero and every complex root of `Q` has modulus strictly less than `‖β‖`,
then `(X - C β) * (X - C (starRingEnd ℂ β)) * Q` has `(β, starRingEnd ℂ β)` as a simple
conjugate dominant pair whenever `β.im ≠ 0`. -/
theorem hasSimpleConjugateDominantPair_quadratic_mul {β : ℂ} (hβ : β.im ≠ 0)
    {Q : ℂ[X]} (hQ : Q ≠ 0) (hdom : ∀ w ∈ Q.rootSet ℂ, ‖w‖ < ‖β‖) :
    HasSimpleConjugateDominantPair ((X - C β) * (X - C (starRingEnd ℂ β)) * Q) β := by
  have hne_conj : β ≠ starRingEnd ℂ β := fun h ↦ hβ (Complex.conj_eq_iff_im.mp h.symm)
  have hq_ne : (X - C β) * (X - C (starRingEnd ℂ β)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero β) (X_sub_C_ne_zero _)
  have hprod_ne : (X - C β) * (X - C (starRingEnd ℂ β)) * Q ≠ 0 := mul_ne_zero hq_ne hQ
  have hβ_not_Q : ¬ Q.IsRoot β := fun hr ↦ by
    have hmem : β ∈ Q.rootSet ℂ := by
      rw [mem_rootSet_of_ne hQ, aeval_def, eval₂_eq_eval_map]
      simpa using hr.eq_zero
    exact lt_irrefl ‖β‖ (hdom β hmem)
  have hβc_not_Q : ¬ Q.IsRoot (starRingEnd ℂ β) := fun hr ↦ by
    have hmem : starRingEnd ℂ β ∈ Q.rootSet ℂ := by
      rw [mem_rootSet_of_ne hQ, aeval_def, eval₂_eq_eval_map]
      simpa using hr.eq_zero
    have hlt := hdom (starRingEnd ℂ β) hmem
    rw [Complex.norm_conj] at hlt
    exact lt_irrefl ‖β‖ hlt
  have hβ_not_conj : ¬ (X - C (starRingEnd ℂ β)).IsRoot β := by
    simp [IsRoot, sub_eq_zero, hne_conj]
  have hβc_not_self : ¬ (X - C β).IsRoot (starRingEnd ℂ β) := by
    simp [IsRoot, sub_eq_zero, hne_conj.symm]
  refine ⟨hprod_ne, hβ, ?_, ?_, fun w hw hne₁ hne₂ ↦ ?_⟩
  · rw [rootMultiplicity_mul hprod_ne, rootMultiplicity_mul hq_ne,
      rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero hβ_not_conj, rootMultiplicity_eq_zero hβ_not_Q]
  · rw [rootMultiplicity_mul hprod_ne, rootMultiplicity_mul hq_ne,
      rootMultiplicity_eq_zero hβc_not_self,
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hβc_not_Q]
  · rw [mem_rootSet_of_ne hprod_ne, aeval_def, eval₂_eq_eval_map] at hw
    have heval : ((w - β) * (w - starRingEnd ℂ β)) * Q.eval w = 0 := by
      simpa [eval_mul, eval_sub, eval_X, eval_C] using hw
    have hQw : Q.eval w = 0 := (mul_eq_zero.mp heval).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hne₁) (sub_ne_zero.mpr hne₂))
    refine hdom w ?_
    rw [mem_rootSet_of_ne hQ, aeval_def, eval₂_eq_eval_map]
    simpa using hQw

/-- The maximal modulus $\overline{\lvert P \rvert}$ of the complex roots of `P : ℂ[X]` (with
default `0` when `P` has no complex roots). -/
noncomputable def polyHouse (P : ℂ[X]) : ℝ :=
  sSup (insert (0 : ℝ) (norm '' P.rootSet ℂ))

/-- Defining formula for `polyHouse`. -/
theorem polyHouse_def (P : ℂ[X]) :
    polyHouse P = sSup (insert (0 : ℝ) (norm '' P.rootSet ℂ)) :=
  rfl

private lemma finite_polyHouse_set (P : ℂ[X]) :
    (insert (0 : ℝ) (norm '' P.rootSet ℂ)).Finite :=
  ((P.rootSet_finite ℂ).image norm).insert 0

private lemma bddAbove_polyHouse_set (P : ℂ[X]) :
    BddAbove (insert (0 : ℝ) (norm '' P.rootSet ℂ)) :=
  (finite_polyHouse_set P).bddAbove

/-- `polyHouse P` is always nonnegative. -/
theorem polyHouse_nonneg (P : ℂ[X]) : 0 ≤ polyHouse P :=
  le_csSup (bddAbove_polyHouse_set P) (Set.mem_insert 0 _)

/-- Every complex root `w` of `P` has modulus `‖w‖ ≤ polyHouse P`. -/
theorem norm_le_polyHouse {P : ℂ[X]} {w : ℂ} (hw : w ∈ P.rootSet ℂ) :
    ‖w‖ ≤ polyHouse P :=
  le_csSup (bddAbove_polyHouse_set P) (Set.mem_insert_of_mem 0 ⟨w, hw, rfl⟩)

/-- Strict upper-bound characterization `polyHouse P < r` for positive thresholds `r`. -/
theorem polyHouse_lt_iff {P : ℂ[X]} {r : ℝ} (hr : 0 < r) :
    polyHouse P < r ↔ ∀ w ∈ P.rootSet ℂ, ‖w‖ < r := by
  have hfin := finite_polyHouse_set P
  have hne : (insert (0 : ℝ) (norm '' P.rootSet ℂ)).Nonempty := Set.insert_nonempty _ _
  have hmem : polyHouse P ∈ insert (0 : ℝ) (norm '' P.rootSet ℂ) := by
    rw [polyHouse_def]
    exact hfin.isCompact.sSup_mem hne
  constructor
  · intro hlt w hw
    exact (norm_le_polyHouse hw).trans_lt hlt
  · intro h
    rcases hmem with h0 | ⟨w, hw, heq⟩
    · exact h0.symm ▸ hr
    · exact heq ▸ h w hw

/-- Two complex numbers `α, β` are *multiplicatively dependent* if there exist integers
`(a, b) ≠ (0, 0)` such that `α ^ a * β ^ b = 1`. -/
def AreMultiplicativelyDependent (α β : ℂ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ α ^ a * β ^ b = 1

/-- Unfolding characterization of `AreMultiplicativelyDependent`. -/
@[grind =]
theorem areMultiplicativelyDependent_iff (α β : ℂ) :
    AreMultiplicativelyDependent α β ↔ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ α ^ a * β ^ b = 1 :=
  Iff.rfl

/-- If `‖α‖ ≠ ‖β‖` and `β ≠ 0`, then `α / β` cannot have finite multiplicative order. -/
theorem not_isOfFinOrder_div_of_norm_ne {α β : ℂ} (hβ : β ≠ 0) (hne : ‖α‖ ≠ ‖β‖) :
    ¬ IsOfFinOrder (α / β) := by
  intro hfin
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hnorm : ‖(α / β) ^ k‖ = 1 := by rw [hpow, norm_one]
  rw [norm_pow, norm_div, div_pow, div_eq_one_iff_eq (pow_ne_zero k (norm_ne_zero_iff.mpr hβ))]
    at hnorm
  exact hne ((pow_left_inj₀ (norm_nonneg α) (norm_nonneg β) hk.ne').mp hnorm)

/-- The characteristic-polynomial hypotheses of Pethő's Theorem 1.1 (``):
1. `A(X)` has a unique simple dominant real root `α` with `1 < |α|`;
2. `B(X)` has a simple conjugate dominant pair `(β, conj β)` with `1 < ‖β‖`;
3. neither `(α : ℂ) / β` nor `starRingEnd ℂ β / β` is a root of unity;
4. `δ = log |α| / log ‖β‖` is rational. -/
def PethoCharacteristicPairHyp (A B : ℤ[X]) (α : ℝ) (β : ℂ) : Prop :=
  (A.map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) ∧
  HasSimpleConjugateDominantPair (B.map (algebraMap ℤ ℂ)) β ∧
  1 < |α| ∧ 1 < ‖β‖ ∧
  ¬ IsOfFinOrder ((α : ℂ) / β) ∧
  ¬ IsOfFinOrder (starRingEnd ℂ β / β) ∧
  ∃ δ : ℚ, Real.log |α| / Real.log ‖β‖ = (δ : ℝ)

/-! ### 2. Cubic Discriminant Formula (Remark 1.4 & Corollary 1.5) -/

/-- The discriminant $-27 + 18ab + a^2b^2 - 4a^3 - 4b^3$ of the monic depressed-constant cubic
$X^3 + a X^2 + b X + 1$. -/
def cubicDiscriminant {R : Type*} [Ring R] (a b : R) : R :=
  -27 + 18 * a * b + a ^ 2 * b ^ 2 - 4 * a ^ 3 - 4 * b ^ 3

/-- Defining formula for `cubicDiscriminant`. -/
theorem cubicDiscriminant_def {R : Type*} [Ring R] (a b : R) :
    cubicDiscriminant a b = -27 + 18 * a * b + a ^ 2 * b ^ 2 - 4 * a ^ 3 - 4 * b ^ 3 :=
  rfl

/-- Replacing `(a, b)` by `(a, -b)` (corresponding to $-((-X)^3 + a(-X)^2 - b(-X) + 1) =
X^3 - aX^2 - bX - 1$) transforms the discriminant into $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3$
(Corollary 1.5). -/
theorem cubicDiscriminant_neg_right {R : Type*} [CommRing R] (a b : R) :
    cubicDiscriminant a (-b) = -27 - 18 * a * b + a ^ 2 * b ^ 2 - 4 * a ^ 3 + 4 * b ^ 3 := by
  simp only [cubicDiscriminant_def]
  ring

/-- Over a commutative ring, the Vandermonde square $\prod_{i < j} (r_i - r_j)^2$ of the roots
$r_1, r_2, r_3$ of $X^3 + a X^2 + b X + 1$ equals `cubicDiscriminant a b`. -/
theorem vandermonde_sq_eq_cubicDiscriminant {R : Type*} [CommRing R] {a b r₁ r₂ r₃ : R}
    (hsum : r₁ + r₂ + r₃ = -a) (hpair : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = b)
    (hprod : r₁ * r₂ * r₃ = -1) :
    ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 = cubicDiscriminant a b := by
  have ha : a = -(r₁ + r₂ + r₃) := by linear_combination hsum
  have h1 : (1 : R) = -(r₁ * r₂ * r₃) := by linear_combination hprod
  rw [cubicDiscriminant_def, ha, ← hpair]
  calc ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2
      = -27 * (-(r₁ * r₂ * r₃)) ^ 2 +
          18 * (-(r₁ + r₂ + r₃)) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * (-(r₁ * r₂ * r₃)) +
          (-(r₁ + r₂ + r₃)) ^ 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 -
          4 * (-(r₁ + r₂ + r₃)) ^ 3 * (-(r₁ * r₂ * r₃)) -
          4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 := by ring
    _ = -27 * 1 ^ 2 + 18 * -(r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * 1 +
          (-(r₁ + r₂ + r₃)) ^ 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 -
          4 * (-(r₁ + r₂ + r₃)) ^ 3 * 1 -
          4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 := by rw [← h1]
    _ = -27 + 18 * -(r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) +
          (-(r₁ + r₂ + r₃)) ^ 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 -
          4 * (-(r₁ + r₂ + r₃)) ^ 3 -
          4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 := by ring

/-! ### 3. Absolute Logarithmic Weil Height Estimates (Lemma 2.1) -/

/-- Lemma 2.1 (1a): $h(\gamma + \eta) \le h(\gamma) + h(\eta) + \log 2$ for algebraic numbers
$\gamma, \eta \in \mathbb{C}$. -/
theorem weilHeight_add_le {γ η : ℂ} (hγ : IsAlgebraic ℚ γ) (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ (γ + η) ≤
      NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η + Real.log 2 := by
  linarith [NumberField.absLogHeight₁_add_le hγ hη]

/-- Lemma 2.1 (1b): $h(\gamma - \eta) \le h(\gamma) + h(\eta) + \log 2$ for algebraic numbers
$\gamma, \eta \in \mathbb{C}$. -/
theorem weilHeight_sub_le {γ η : ℂ} (hγ : IsAlgebraic ℚ γ) (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ (γ - η) ≤
      NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η + Real.log 2 := by
  linarith [NumberField.absLogHeight₁_sub_le hγ hη]

/-- Lemma 2.1 (2a): $h(\gamma \eta) \le h(\gamma) + h(\eta)$ for algebraic numbers
$\gamma, \eta \in \mathbb{C}$. -/
theorem weilHeight_mul_le {γ η : ℂ} (hγ : IsAlgebraic ℚ γ) (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ (γ * η) ≤
      NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η :=
  NumberField.absLogHeight₁_mul_le hγ hη

/-- Lemma 2.1 (2b): $h(\gamma / \eta) \le h(\gamma) + h(\eta)$ for algebraic numbers
$\gamma, \eta \in \mathbb{C}$. -/
theorem weilHeight_div_le {γ η : ℂ} (hγ : IsAlgebraic ℚ γ) (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ (γ / η) ≤
      NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η := by
  rw [div_eq_mul_inv]
  calc NumberField.absLogHeight₁ (γ * η⁻¹)
      ≤ NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η⁻¹ :=
        NumberField.absLogHeight₁_mul_le hγ hη.inv
    _ = NumberField.absLogHeight₁ γ + NumberField.absLogHeight₁ η := by
        rw [NumberField.absLogHeight₁_inv]

/-- Lemma 2.1 (3, natural power): $h(\gamma^n) = n \cdot h(\gamma)$ for any $n \in \mathbb{N}$ and
$\gamma \in \mathbb{C}$. -/
theorem weilHeight_pow_eq (γ : ℂ) (n : ℕ) :
    NumberField.absLogHeight₁ (γ ^ n) = (n : ℝ) * NumberField.absLogHeight₁ γ := by
  rw [NumberField.absLogHeight₁, NumberField.absLogHeight₁,
    NumberField.absMulHeight₁_pow, Real.log_pow]

/-- Lemma 2.1 (3, integer power): $h(\gamma^k) = |k| \cdot h(\gamma)$ for any $k \in \mathbb{Z}$ and
$\gamma \in \mathbb{C}$. -/
theorem weilHeight_zpow_eq (γ : ℂ) (k : ℤ) :
    NumberField.absLogHeight₁ (γ ^ k) = |(k : ℝ)| * NumberField.absLogHeight₁ γ := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp [weilHeight_pow_eq]
  · rw [zpow_neg, zpow_natCast, NumberField.absLogHeight₁_inv, weilHeight_pow_eq,
      Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]

/-- Lemma 2.1 (3, rational power): if $\eta^d = \gamma^n$ with $d \in \mathbb{N}_{>0}$ and
$n \in \mathbb{Z}$ (corresponding to $\eta = \gamma^{n/d}$), then
$h(\eta) = |n / d| \cdot h(\gamma)$. -/
theorem weilHeight_rpow_rat_eq {γ η : ℂ} {n : ℤ} {d : ℕ} (hd : 0 < d)
    (hpow : η ^ d = γ ^ n) :
    NumberField.absLogHeight₁ η = |((n : ℝ) / (d : ℝ))| * NumberField.absLogHeight₁ γ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 := congrArg NumberField.absLogHeight₁ hpow
  rw [weilHeight_pow_eq, weilHeight_zpow_eq] at h1
  rw [abs_div, abs_of_pos hd_pos]
  calc NumberField.absLogHeight₁ η
      = ((d : ℝ) * NumberField.absLogHeight₁ η) / (d : ℝ) := by field_simp [hd_pos.ne']
    _ = (|(n : ℝ)| * NumberField.absLogHeight₁ γ) / (d : ℝ) := by rw [h1]
    _ = |(n : ℝ)| / (d : ℝ) * NumberField.absLogHeight₁ γ := by ring

end Papers.arxiv_2111_11081
