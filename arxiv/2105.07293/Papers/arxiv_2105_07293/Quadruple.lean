module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

import PaperLib.AlgebraicGeometry.AbelianVariety.MazurConsequences
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.InfiniteOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Rational Diophantine Quadruples and Induced Elliptic Curves

This module develops the foundational definitions and structural theorems for rational Diophantine
$m$-tuples and the elliptic curves induced by rational Diophantine quadruples (`arXiv:2105.07293`,
Section 1):

1. **Rational Diophantine $m$-tuples and quadruples**:
   the predicates `IsRationalDiophantineTuple`, `IsRationalDiophantineQuadruple`, and
   `IsRegularQuadruple`, permutation invariance, `Finset ℚ` distinctness constructors, and
   verification of the classical examples of Diophantus, Fermat–Euler, and Gibbs.
2. **Induced elliptic curve and quartic birational correspondence**:
   the Weierstrass model `inducedCurve a b c d` for
   $E : y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))$, its discriminant
   $\Delta(E) = 16(b - a)^2 (d - c)^2 (c - a)^2 (d - b)^2 (b - c)^2 (d - a)^2$, automatic
   ellipticity (`IsElliptic`) for pairwise distinct quadruples, and the explicit rational
   birational maps between $Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ and $E$.
3. **Canonical rational points $A, B, C, P, Q$ and halving point $R$**:
   the full $2$-torsion subgroup $\{\mathcal{O}, A, B, C\} \cong \mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}$, the canonical rational points $P$ and $Q$, and the explicit
   rational point $R$ satisfying $2R = Q$.
4. **Mazur torsion classification and prime-reduction certificates**:
   proof (via Mazur's rational torsion theorem) that for every rational Diophantine quadruple,
   $E(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/k\mathbb{Z}$
   with $k \in \{2, 4, 6, 8\}$, together with prime-reduction order exclusions and positive-rank
   certificates.

## Main declarations

In `namespace Papers.arxiv_2105_07293`:

* `IsRationalDiophantineTuple`, `IsRationalDiophantineQuadruple`, and `IsRegularQuadruple`:
  predicates for rational Diophantine $m$-tuples, quadruples, and regular quadruples.
* `inducedCurve`, `inducedCurve_Δ`, `inducedCurve_isElliptic_of_pairwise_ne`, and
  `IsRationalDiophantineQuadruple.isElliptic`:
  the induced elliptic curve $E$ and its non-vanishing discriminant.
* `quarticToInducedX`, `quarticToInducedY`, `inducedToQuarticX`, and `inducedToQuarticY`:
  explicit birational correspondence between $Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ and $E$.
* `pointA`, `pointB`, `pointC`, `twoTorsionHom`, `pointP`, `pointQ`, `halfPointQ`, and
  `exists_two_nsmul_eq_pointQ`:
  canonical rational points on $E$ and $2$-divisibility of $Q$.
* `exists_k_mem_two_four_six_eight_torsion_addEquiv`,
  `torsion_addEquiv_z2_prod_z2_of_no_order_three_four`,
  `torsion_addEquiv_z2_prod_z4_of_order_four_no_order_eight`,
  `torsion_addEquiv_z2_prod_z6_of_order_six`, and
  `torsion_addEquiv_z2_prod_z8_of_order_eight`:
  Mazur torsion-group classification and identification criteria for induced elliptic curves.

## Source correspondence

* `arXiv:2105.07293v1`, Section 1 (Introduction, Equation `(1)`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine IsDedekindDomain
open PaperLib.AlgebraicGeometry.AbelianVariety
open TauCeti.AlgebraicGeometry.AbelianVariety

namespace Papers.arxiv_2105_07293

/-! ### Rational Diophantine $m$-tuples, quadruples, and regularity -/

section Definitions

/-- An indexed family `x : ι → ℚ` is a **rational Diophantine tuple** if all entries are nonzero,
pairwise distinct, and `x i * x j + 1` is a rational square whenever `i ≠ j`. -/
def IsRationalDiophantineTuple {ι : Type*} (x : ι → ℚ) : Prop :=
  (∀ i, x i ≠ 0) ∧ Function.Injective x ∧ ∀ i j, i ≠ j → IsSquare (x i * x j + 1)

/-- Defining unfolding for `IsRationalDiophantineTuple`. -/
theorem isRationalDiophantineTuple_def {ι : Type*} (x : ι → ℚ) :
    IsRationalDiophantineTuple x ↔
      (∀ i, x i ≠ 0) ∧ Function.Injective x ∧ ∀ i j, i ≠ j → IsSquare (x i * x j + 1) :=
  Iff.rfl

/-- An ordered quadruple `(a, b, c, d)` of rational numbers is a **rational Diophantine
quadruple** if `a, b, c, d` are nonzero, pairwise distinct, and the six pairwise products plus `1`
are squares in `ℚ`. -/
def IsRationalDiophantineQuadruple (a b c d : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧
  IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)

/-- Defining unfolding for `IsRationalDiophantineQuadruple`. -/
theorem isRationalDiophantineQuadruple_def (a b c d : ℚ) :
    IsRationalDiophantineQuadruple a b c d ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧
      IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1) :=
  Iff.rfl

/-- Convenience constructor for `IsRationalDiophantineQuadruple` from explicit rational square
roots of `a * b + 1, ..., c * d + 1`. -/
theorem isRationalDiophantineQuadruple_of_witnesses {a b c d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    {r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    IsRationalDiophantineQuadruple a b c d :=
  ⟨ha, hb, hc, hd, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    ⟨r_ab, by linear_combination -hab⟩, ⟨r_ac, by linear_combination -hac⟩,
    ⟨r_ad, by linear_combination -had⟩, ⟨r_bc, by linear_combination -hbc⟩,
    ⟨r_bd, by linear_combination -hbd⟩, ⟨r_cd, by linear_combination -hcd⟩⟩

/-- `IsRationalDiophantineQuadruple a b c d` is equivalent to `IsRationalDiophantineTuple` on
`![a, b, c, d]`. -/
theorem isRationalDiophantineQuadruple_iff_tuple (a b c d : ℚ) :
    IsRationalDiophantineQuadruple a b c d ↔ IsRationalDiophantineTuple ![a, b, c, d] := by
  constructor
  · rintro ⟨ha, hb, hc, hd, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
      hab, hac, had, hbc, hbd, hcd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
  · rintro ⟨hne, hinj, hsq⟩
    refine ⟨hne 0, hne 1, hne 2, hne 3,
      fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 1) (by simpa using h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 2) (by simpa using h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 3) (by simpa using h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 2) (by simpa using h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 3) (by simpa using h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 2) (a₂ := 3) (by simpa using h)) (by decide),
      hsq 0 1 (by decide), hsq 0 2 (by decide), hsq 0 3 (by decide),
      hsq 1 2 (by decide), hsq 1 3 (by decide), hsq 2 3 (by decide)⟩

/-- A quadruple `(a, b, c, d)` of rationals is **regular** if
`(a + b - c - d)^2 = 4(ab + 1)(cd + 1)`. -/
def IsRegularQuadruple (a b c d : ℚ) : Prop :=
  (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1)

/-- Defining unfolding for `IsRegularQuadruple`. -/
theorem isRegularQuadruple_def (a b c d : ℚ) :
    IsRegularQuadruple a b c d ↔ (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1) :=
  Iff.rfl

/-- The finite set `{a, b, c, d} : Finset ℚ` attached to a quadruple `(a, b, c, d)`. -/
@[expose] def quadrupleFinset (a b c d : ℚ) : Finset ℚ :=
  {a, b, c, d}

/-- Defining unfolding for `quadrupleFinset`. -/
theorem quadrupleFinset_def (a b c d : ℚ) :
    quadrupleFinset a b c d = {a, b, c, d} :=
  rfl

/-- If `a, b, c, d` are pairwise distinct, `quadrupleFinset a b c d` has cardinality `4`. -/
theorem card_quadrupleFinset {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (quadrupleFinset a b c d).card = 4 := by
  simp [quadrupleFinset, hab, hac, had, hbc, hbd, hcd]

/-- If `a n` is strictly larger than `b n`, `c n`, `d n` for all `n` and `n ↦ a n` is injective,
then `n ↦ quadrupleFinset (a n) (b n) (c n) (d n)` is injective. -/
theorem quadrupleFinset_injective_of_strict_max {a b c d : ℕ → ℚ}
    (hmax : ∀ n, b n < a n ∧ c n < a n ∧ d n < a n)
    (ha_inj : Function.Injective a) :
    Function.Injective (fun n ↦ quadrupleFinset (a n) (b n) (c n) (d n)) := by
  intro m n hmn
  dsimp only at hmn
  have hmem : a m ∈ quadrupleFinset (a n) (b n) (c n) (d n) := by
    rw [← hmn]
    simp [quadrupleFinset]
  simp only [quadrupleFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
  obtain ⟨hb_n, hc_n, hd_n⟩ := hmax n
  obtain ⟨hb_m, hc_m, hd_m⟩ := hmax m
  have ha_eq : a m = a n := by
    rcases hmem with h | h | h | h
    · exact h
    · exfalso
      have hmem' : a n ∈ quadrupleFinset (a m) (b m) (c m) (d m) := by
        rw [hmn]
        simp [quadrupleFinset]
      simp only [quadrupleFinset, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h' | h' | h' | h' <;> linarith
    · exfalso
      have hmem' : a n ∈ quadrupleFinset (a m) (b m) (c m) (d m) := by
        rw [hmn]
        simp [quadrupleFinset]
      simp only [quadrupleFinset, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h' | h' | h' | h' <;> linarith
    · exfalso
      have hmem' : a n ∈ quadrupleFinset (a m) (b m) (c m) (d m) := by
        rw [hmn]
        simp [quadrupleFinset]
      simp only [quadrupleFinset, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h' | h' | h' | h' <;> linarith
  exact ha_inj ha_eq

end Definitions

/-! ### Induced elliptic curve and birational quartic correspondence -/

section InducedCurve

/-- The elliptic curve $E : y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))$ induced by a
rational Diophantine quadruple `(a, b, c, d)` (`arXiv:2105.07293v1`, Equation `(1)`). -/
@[expose] def inducedCurve (a b c d : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (b - a) * (d - c) + (c - a) * (d - b)
  a₃ := 0
  a₄ := ((b - a) * (d - c)) * ((c - a) * (d - b))
  a₆ := 0

@[simp] theorem inducedCurve_a₁ (a b c d : ℚ) : (inducedCurve a b c d).a₁ = 0 := rfl

@[simp] theorem inducedCurve_a₂ (a b c d : ℚ) :
    (inducedCurve a b c d).a₂ = (b - a) * (d - c) + (c - a) * (d - b) := rfl

@[simp] theorem inducedCurve_a₃ (a b c d : ℚ) : (inducedCurve a b c d).a₃ = 0 := rfl

@[simp] theorem inducedCurve_a₄ (a b c d : ℚ) :
    (inducedCurve a b c d).a₄ = ((b - a) * (d - c)) * ((c - a) * (d - b)) := rfl

@[simp] theorem inducedCurve_a₆ (a b c d : ℚ) : (inducedCurve a b c d).a₆ = 0 := rfl

/-- The induced curve is in characteristic-`≠ 2` normal form. -/
scoped instance instIsCharNeTwoNFInducedCurve (a b c d : ℚ) :
    (inducedCurve a b c d).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- The affine equation of `inducedCurve a b c d` is
$y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))$. -/
theorem inducedCurve_equation_iff (a b c d x y : ℚ) :
    (inducedCurve a b c d).toAffine.Equation x y ↔
      y ^ 2 = x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b)) := by
  rw [Affine.equation_iff]
  simp only [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- Every rational solution to $y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))$ on an elliptic
induced curve is a nonsingular point of `inducedCurve a b c d`. -/
theorem inducedCurve_nonsingular_of_equation {a b c d x y : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (h : y ^ 2 = x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b))) :
    (inducedCurve a b c d).toAffine.Nonsingular x y := by
  have : (inducedCurve a b c d).IsElliptic := hE
  exact Affine.equation_iff_nonsingular.mp ((inducedCurve_equation_iff a b c d x y).mpr h)

/-- The discriminant of `inducedCurve a b c d` factors completely as
$16 (b - a)^2 (d - c)^2 (c - a)^2 (d - b)^2 (b - c)^2 (d - a)^2$. -/
theorem inducedCurve_Δ (a b c d : ℚ) :
    (inducedCurve a b c d).Δ =
      16 * (b - a) ^ 2 * (d - c) ^ 2 * (c - a) ^ 2 * (d - b) ^ 2 * (b - c) ^ 2 * (d - a) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
    inducedCurve_a₄, inducedCurve_a₆]
  ring

/-- Whenever `a, b, c, d` are pairwise distinct rationals, `inducedCurve a b c d` has nonzero
discriminant and is therefore an elliptic curve over `ℚ`. -/
theorem inducedCurve_isElliptic_of_pairwise_ne {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (inducedCurve a b c d).IsElliptic := by
  rw [isElliptic_iff, inducedCurve_Δ, isUnit_iff_ne_zero]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  positivity

/-- Every rational Diophantine quadruple induces an elliptic curve over `ℚ`. -/
theorem IsRationalDiophantineQuadruple.isElliptic {a b c d : ℚ}
    (hq : IsRationalDiophantineQuadruple a b c d) :
    (inducedCurve a b c d).IsElliptic := by
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := hq
  exact inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd

/-- Swapping `b` and `c` leaves `inducedCurve a b c d` unchanged. -/
theorem inducedCurve_swap_bc (a b c d : ℚ) :
    inducedCurve a c b d = inducedCurve a b c d := by
  ext <;> simp only [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
    inducedCurve_a₄, inducedCurve_a₆] <;> ring

/-- Swapping `a` and `d` leaves `inducedCurve a b c d` unchanged. -/
theorem inducedCurve_swap_ad (a b c d : ℚ) :
    inducedCurve d b c a = inducedCurve a b c d := by
  ext <;> simp only [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
    inducedCurve_a₄, inducedCurve_a₆] <;> ring

/-- The `x`-coordinate of the birational transformation from
$Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ to `inducedCurve a b c d`. -/
@[expose] def quarticToInducedX (a b c d X : ℚ) : ℚ :=
  (a * X + 1) * (d - b) * (d - c) / (d * X + 1)

theorem quarticToInducedX_def (a b c d X : ℚ) :
    quarticToInducedX a b c d X = (a * X + 1) * (d - b) * (d - c) / (d * X + 1) :=
  rfl

/-- The `y`-coordinate of the birational transformation from
$Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ to `inducedCurve a b c d`. -/
@[expose] def quarticToInducedY (a b c d X Y : ℚ) : ℚ :=
  Y * (d - a) * (d - b) * (d - c) / (d * X + 1) ^ 2

theorem quarticToInducedY_def (a b c d X Y : ℚ) :
    quarticToInducedY a b c d X Y = Y * (d - a) * (d - b) * (d - c) / (d * X + 1) ^ 2 :=
  rfl

/-- The inverse `X`-coordinate from `inducedCurve a b c d` back to the quartic curve. -/
@[expose] def inducedToQuarticX (a b c d x : ℚ) : ℚ :=
  ((d - b) * (d - c) - x) / (d * x - a * (d - b) * (d - c))

theorem inducedToQuarticX_def (a b c d x : ℚ) :
    inducedToQuarticX a b c d x = ((d - b) * (d - c) - x) / (d * x - a * (d - b) * (d - c)) :=
  rfl

/-- The inverse `Y`-coordinate from `inducedCurve a b c d` back to the quartic curve. -/
@[expose] def inducedToQuarticY (a b c d x y : ℚ) : ℚ :=
  y * (d * inducedToQuarticX a b c d x + 1) ^ 2 / ((d - a) * (d - b) * (d - c))

theorem inducedToQuarticY_def (a b c d x y : ℚ) :
    inducedToQuarticY a b c d x y =
      y * (d * inducedToQuarticX a b c d x + 1) ^ 2 / ((d - a) * (d - b) * (d - c)) :=
  rfl

/-- Any solution `(X, Y)` of $Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ with $dX + 1 \ne 0$ maps to
a point on `inducedCurve a b c d`. -/
theorem inducedCurve_equation_quarticToInduced {a b c d X Y : ℚ}
    (hdX : d * X + 1 ≠ 0)
    (hY : Y ^ 2 = (a * X + 1) * (b * X + 1) * (c * X + 1) * (d * X + 1)) :
    (inducedCurve a b c d).toAffine.Equation
      (quarticToInducedX a b c d X) (quarticToInducedY a b c d X Y) := by
  rw [inducedCurve_equation_iff]
  simp only [quarticToInducedX, quarticToInducedY]
  have hp1 : (a * X + 1) * (d - b) * (d - c) / (d * X + 1) + (b - a) * (d - c) =
      (b * X + 1) * (d - a) * (d - c) / (d * X + 1) := by
    rw [div_add' _ _ _ hdX, div_eq_div_iff hdX hdX]
    ring
  have hp2 : (a * X + 1) * (d - b) * (d - c) / (d * X + 1) + (c - a) * (d - b) =
      (c * X + 1) * (d - a) * (d - b) / (d * X + 1) := by
    rw [div_add' _ _ _ hdX, div_eq_div_iff hdX hdX]
    ring
  rw [hp1, hp2]
  field_simp [hdX]
  rw [hY]
  ring

/-- On the open locus $dX + 1 \ne 0$ and $(d - a)(d - b)(d - c) \ne 0$, `inducedToQuarticX` is
left inverse to `quarticToInducedX`. -/
theorem inducedToQuarticX_quarticToInducedX {a b c d X : ℚ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (hdX : d * X + 1 ≠ 0) :
    inducedToQuarticX a b c d (quarticToInducedX a b c d X) = X := by
  simp only [inducedToQuarticX, quarticToInducedX]
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have h1 : (d - b) * (d - c) - (a * X + 1) * (d - b) * (d - c) / (d * X + 1) =
      X * (d - a) * (d - b) * (d - c) / (d * X + 1) := by
    rw [sub_div' hdX]
    congr 1
    ring
  have h2 : d * ((a * X + 1) * (d - b) * (d - c) / (d * X + 1)) - a * (d - b) * (d - c) =
      (d - a) * (d - b) * (d - c) / (d * X + 1) := by
    rw [mul_div_assoc', div_sub' hdX]
    congr 1
    ring
  have hprod : (d - a) * (d - b) * (d - c) / (d * X + 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hda hdb) hdc) hdX
  rw [h1, h2, div_eq_iff hprod]
  ring

end InducedCurve

/-! ### Canonical rational points $A, B, C, P, Q$ and halving point $R$ -/

section CanonicalPoints

/-- The $2$-torsion point $A = (0, 0)$ on `inducedCurve a b c d`. -/
def pointA (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some 0 0 (inducedCurve_nonsingular_of_equation hE (by ring))

/-- The $2$-torsion point $B = (-(b - a)(d - c), 0)$ on `inducedCurve a b c d`. -/
def pointB (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some (-((b - a) * (d - c))) 0 (inducedCurve_nonsingular_of_equation hE (by ring))

/-- The $2$-torsion point $C = (-(c - a)(d - b), 0)$ on `inducedCurve a b c d`. -/
def pointC (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some (-((c - a) * (d - b))) 0 (inducedCurve_nonsingular_of_equation hE (by ring))

theorem pointA_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointA a b c d hE = .some 0 0 (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointA]

theorem pointB_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointB a b c d hE =
      .some (-((b - a) * (d - c))) 0 (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointB]

theorem pointC_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointC a b c d hE =
      .some (-((c - a) * (d - b))) 0 (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointC]

@[simp]
theorem pointA_ne_zero (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointA a b c d hE ≠ 0 :=
  Point.some_ne_zero _

@[simp]
theorem pointB_ne_zero (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointB a b c d hE ≠ 0 :=
  Point.some_ne_zero _

@[simp]
theorem pointC_ne_zero (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointC a b c d hE ≠ 0 :=
  Point.some_ne_zero _

@[simp]
theorem two_nsmul_pointA (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    2 • pointA a b c d hE = 0 := by
  have hy : (0 : ℚ) = (inducedCurve a b c d).toAffine.negY 0 0 := by simp [negY]
  rw [two_nsmul, pointA, Point.add_self_of_Y_eq hy]

@[simp]
theorem two_nsmul_pointB (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    2 • pointB a b c d hE = 0 := by
  have hy : (0 : ℚ) = (inducedCurve a b c d).toAffine.negY (-((b - a) * (d - c))) 0 := by
    simp [negY]
  rw [two_nsmul, pointB, Point.add_self_of_Y_eq hy]

@[simp]
theorem two_nsmul_pointC (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    2 • pointC a b c d hE = 0 := by
  have hy : (0 : ℚ) = (inducedCurve a b c d).toAffine.negY (-((c - a) * (d - b))) 0 := by
    simp [negY]
  rw [two_nsmul, pointC, Point.add_self_of_Y_eq hy]

/-- `pointA + pointB = pointC` whenever `(b - a)(d - c) ≠ 0`. -/
theorem pointA_add_pointB {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hcd : c ≠ d) :
    pointA a b c d hE + pointB a b c d hE = pointC a b c d hE := by
  have hne : (0 : ℚ) ≠ -((b - a) * (d - c)) := by
    intro h0
    exact mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm)
      (by linear_combination h0)
  rw [pointA, pointB, pointC, Point.add_of_X_ne hne, Point.some.injEq]
  simp only [addX, addY, negAddY, negY, Affine.slope_of_X_ne hne, inducedCurve_a₁,
    inducedCurve_a₂, inducedCurve_a₃]
  constructor <;> field_simp [hne] <;> ring

/-- The canonical injective homomorphism `ZMod 2 × ZMod 2 →+ (inducedCurve a b c d).toAffine.Point`
sending `(1, 0) ↦ A`, `(0, 1) ↦ B`, and `(1, 1) ↦ C`. -/
def twoTorsionHom (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    ZMod 2 × ZMod 2 →+ (inducedCurve a b c d).toAffine.Point where
  toFun p :=
    if p.1 = 0 then
      if p.2 = 0 then 0 else pointB a b c d hE
    else
      if p.2 = 0 then pointA a b c d hE else pointA a b c d hE + pointB a b c d hE
  map_zero' := rfl
  map_add' p q := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h2zA : (2 : ℤ) • pointA a b c d hE = 0 := by
      change ((2 : ℕ) : ℤ) • pointA a b c d hE = 0
      rw [natCast_zsmul, two_nsmul_pointA]
    have h2zB : (2 : ℤ) • pointB a b c d hE = 0 := by
      change ((2 : ℕ) : ℤ) • pointB a b c d hE = 0
      rw [natCast_zsmul, two_nsmul_pointB]
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    rcases hz2 x₁ with rfl | rfl <;> rcases hz2 y₁ with rfl | rfl <;>
      rcases hz2 x₂ with rfl | rfl <;> rcases hz2 y₂ with rfl | rfl <;>
      simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, h11, h10, ↓reduceIte]
    all_goals abel_nf
    all_goals simp only [h2zA, h2zB, add_zero, zero_add]

@[simp]
theorem twoTorsionHom_apply (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic)
    (p : ZMod 2 × ZMod 2) :
    twoTorsionHom a b c d hE p =
      if p.1 = 0 then
        if p.2 = 0 then 0 else pointB a b c d hE
      else
        if p.2 = 0 then pointA a b c d hE else pointA a b c d hE + pointB a b c d hE := by
  simp only [twoTorsionHom]
  rfl

/-- When `a, b, c, d` are pairwise distinct, `twoTorsionHom a b c d` is injective. -/
theorem twoTorsionHom_injective {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hcd : c ≠ d) :
    Function.Injective (twoTorsionHom a b c d hE) := by
  rw [injective_iff_map_eq_zero]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rintro ⟨x, y⟩ hxy
  rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
  · rfl
  · simp only [twoTorsionHom_apply, ↓reduceIte, h10] at hxy
    exact absurd hxy (pointB_ne_zero a b c d hE)
  · simp only [twoTorsionHom_apply, h10, ↓reduceIte] at hxy
    exact absurd hxy (pointA_ne_zero a b c d hE)
  · simp only [twoTorsionHom_apply, h10, ↓reduceIte, pointA_add_pointB hE hab hcd] at hxy
    exact absurd hxy (pointC_ne_zero a b c d hE)

/-- The canonical rational point $P = ((b - a)(c - a), (b - a)(c - a)(d - a))$ on
`inducedCurve a b c d`. -/
def pointP (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some ((b - a) * (c - a)) ((b - a) * (c - a) * (d - a))
    (inducedCurve_nonsingular_of_equation hE (by ring))

theorem pointP_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointP a b c d hE =
      .some ((b - a) * (c - a)) ((b - a) * (c - a) * (d - a))
        (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointP]

/-- The canonical rational point
$Q = ((ad + 1)(bc + 1), \sqrt{(ab + 1)(ac + 1)(ad + 1)(bc + 1)(bd + 1)(cd + 1)})$ on
`inducedCurve a b c d`, defined from rational square roots `r_ab, ..., r_cd` of
`a * b + 1, ..., c * d + 1`. -/
def pointQ (a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ)
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    (inducedCurve a b c d).toAffine.Point :=
  .some ((a * d + 1) * (b * c + 1)) (r_ab * r_ac * r_ad * r_bc * r_bd * r_cd)
    (inducedCurve_nonsingular_of_equation hE <| by
      have hp1 : (a * d + 1) * (b * c + 1) + (b - a) * (d - c) = (a * c + 1) * (b * d + 1) := by
        ring
      have hp2 : (a * d + 1) * (b * c + 1) + (c - a) * (d - b) = (a * b + 1) * (c * d + 1) := by
        ring
      rw [hp1, hp2, ← hab, ← hac, ← had, ← hbc, ← hbd, ← hcd]
      ring)

theorem pointQ_def (a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ)
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
      .some ((a * d + 1) * (b * c + 1)) (r_ab * r_ac * r_ad * r_bc * r_bd * r_cd)
        (inducedCurve_nonsingular_of_equation hE <| by
          have hp1 :
              (a * d + 1) * (b * c + 1) + (b - a) * (d - c) = (a * c + 1) * (b * d + 1) := by
            ring
          have hp2 :
              (a * d + 1) * (b * c + 1) + (c - a) * (d - b) = (a * b + 1) * (c * d + 1) := by
            ring
          rw [hp1, hp2, ← hab, ← hac, ← had, ← hbc, ← hbd, ← hcd]
          ring) := by
  rw [pointQ]

/-- Explicit halving point $R$ with $2R = Q$ when $(u_0 + u_1)(u_0 + u_2)(u_1 + u_2) \ne 0$,
where $u_0 = r_{ad} r_{bc}$, $u_1 = r_{ac} r_{bd}$, $u_2 = r_{ab} r_{cd}$. -/
def halfPointQ (a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ)
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    (inducedCurve a b c d).toAffine.Point :=
  let u₀ := r_ad * r_bc
  let u₁ := r_ac * r_bd
  let u₂ := r_ab * r_cd
  .some ((u₀ + u₁) * (u₀ + u₂)) ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂))
    (inducedCurve_nonsingular_of_equation hE <| by
      have hu1 : (b - a) * (d - c) = u₁ ^ 2 - u₀ ^ 2 := by
        dsimp only [u₀, u₁]
        rw [mul_pow, mul_pow, hac, hbd, had, hbc]
        ring
      have hu2 : (c - a) * (d - b) = u₂ ^ 2 - u₀ ^ 2 := by
        dsimp only [u₀, u₂]
        rw [mul_pow, mul_pow, hab, hcd, had, hbc]
        ring
      rw [hu1, hu2]
      ring)

/-- Whenever the `y`-coordinate `(u₀ + u₁)(u₀ + u_2)(u₁ + u_2)` of `halfPointQ` is nonzero,
`2 • halfPointQ = pointQ`. -/
theorem two_nsmul_halfPointQ {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1)
    (hyR : (r_ad * r_bc + r_ac * r_bd) * (r_ad * r_bc + r_ab * r_cd) *
      (r_ac * r_bd + r_ab * r_cd) ≠ 0) :
    2 • halfPointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
      pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd := by
  set u₀ := r_ad * r_bc
  set u₁ := r_ac * r_bd
  set u₂ := r_ab * r_cd
  have hy_ne : ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) ≠
      (inducedCurve a b c d).toAffine.negY ((u₀ + u₁) * (u₀ + u₂))
        ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    intro h
    apply hyR
    linear_combination (1 / 2 : ℚ) * h
  have hu1 : (b - a) * (d - c) = u₁ ^ 2 - u₀ ^ 2 := by
    dsimp only [u₀, u₁]
    rw [mul_pow, mul_pow, hac, hbd, had, hbc]
    ring
  have hu2 : (c - a) * (d - b) = u₂ ^ 2 - u₀ ^ 2 := by
    dsimp only [u₀, u₂]
    rw [mul_pow, mul_pow, hab, hcd, had, hbc]
    ring
  rw [two_nsmul, halfPointQ, pointQ, Point.add_self_of_Y_ne hy_ne, Point.some.injEq]
  have h2y : (u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂) -
      (inducedCurve a b c d).toAffine.negY ((u₀ + u₁) * (u₀ + u₂))
        ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) =
      2 * ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    ring
  have hy2 : 2 * ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) ≠ 0 :=
    mul_ne_zero two_ne_zero hyR
  have hsl : (inducedCurve a b c d).toAffine.slope ((u₀ + u₁) * (u₀ + u₂))
      ((u₀ + u₁) * (u₀ + u₂)) ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂))
      ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) = u₀ + u₁ + u₂ := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero, h2y, div_eq_iff hy2]
    simp only [inducedCurve_a₂, inducedCurve_a₄]
    rw [hu1, hu2]
    ring
  constructor
  · simp only [addX, hsl, inducedCurve_a₁, inducedCurve_a₂]
    rw [hu1, hu2, ← had, ← hbc]
    dsimp only [u₀]
    ring
  · simp only [addY, addX, negAddY, negY, hsl, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃]
    rw [hu1, hu2]
    dsimp only [u₀, u₁, u₂]
    ring

/-- Whenever `a, b, c, d` are pairwise distinct, every `pointQ` lies in `2 • E(ℚ)`
(`arXiv:2105.07293v1`, Section 3). -/
theorem exists_two_nsmul_eq_pointQ {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    ∃ R : (inducedCurve a b c d).toAffine.Point,
      2 • R = pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd
        (inducedCurve_isElliptic_of_pairwise_ne hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne)
        hab hac had hbc hbd hcd := by
  have hE := inducedCurve_isElliptic_of_pairwise_ne hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
  have hp1_ne : (b - a) * (d - c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab_ne.symm) (sub_ne_zero.mpr hcd_ne.symm)
  have hp2_ne : (c - a) * (d - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hac_ne.symm) (sub_ne_zero.mpr hbd_ne.symm)
  have hp12_ne : (c - a) * (d - b) - (b - a) * (d - c) ≠ 0 := by
    have hfac : (c - a) * (d - b) - (b - a) * (d - c) = (c - b) * (d - a) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hbc_ne.symm) (sub_ne_zero.mpr had_ne.symm)
  set u₀ := r_ad * r_bc
  set u₁ := r_ac * r_bd
  set u₂ := r_ab * r_cd
  have h10 : u₁ ^ 2 - u₀ ^ 2 = (b - a) * (d - c) := by
    dsimp only [u₀, u₁]
    rw [mul_pow, mul_pow, hac, hbd, had, hbc]
    ring
  have h20 : u₂ ^ 2 - u₀ ^ 2 = (c - a) * (d - b) := by
    dsimp only [u₀, u₂]
    rw [mul_pow, mul_pow, hab, hcd, had, hbc]
    ring
  have h21 : u₂ ^ 2 - u₁ ^ 2 = (c - a) * (d - b) - (b - a) * (d - c) := by
    linear_combination h20 - h10
  have h01_ne : u₀ + u₁ ≠ 0 := fun h ↦ by
    have hsq : u₁ ^ 2 - u₀ ^ 2 = 0 := by linear_combination (u₁ - u₀) * h
    exact hp1_ne (h10 ▸ hsq)
  have h02_ne : u₀ + u₂ ≠ 0 := fun h ↦ by
    have hsq : u₂ ^ 2 - u₀ ^ 2 = 0 := by linear_combination (u₂ - u₀) * h
    exact hp2_ne (h20 ▸ hsq)
  by_cases h12 : u₁ + u₂ = 0
  · have hu0 : u₀ = 0 := by
      have hsq : u₂ ^ 2 - u₁ ^ 2 = 0 := by linear_combination (u₂ - u₁) * h12
      exact absurd (h21 ▸ hsq) hp12_ne
    have hab' : (-r_ab) ^ 2 = a * b + 1 := by linear_combination hab
    have h02'_ne : u₀ + -r_ab * r_cd ≠ 0 := by
      rw [hu0, zero_add]
      intro h0
      have hsq : u₂ ^ 2 - u₀ ^ 2 = 0 := by
        dsimp only [u₂]
        rw [hu0]
        linear_combination (-r_ab * r_cd) * h0
      exact hp2_ne (h20 ▸ hsq)
    have h12'_ne : u₁ + -r_ab * r_cd ≠ 0 := by
      intro h0
      have hu1_zero : u₁ = 0 := by
        have : 2 * u₁ = 0 := by
          dsimp only [u₂] at h12
          linear_combination h12 + h0
        linear_combination (1 / 2 : ℚ) * this
      have hsq : u₁ ^ 2 - u₀ ^ 2 = 0 := by rw [hu1_zero, hu0]; ring
      exact hp1_ne (h10 ▸ hsq)
    have hyR' : (r_ad * r_bc + r_ac * r_bd) * (r_ad * r_bc + -r_ab * r_cd) *
        (r_ac * r_bd + -r_ab * r_cd) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h01_ne h02'_ne) h12'_ne
    have hQ_eq : pointQ a b c d (-r_ab) r_ac r_ad r_bc r_bd r_cd hE hab' hac had hbc hbd hcd =
        pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd := by
      rw [pointQ, pointQ, Point.some.injEq]
      refine ⟨rfl, ?_⟩
      have hprod : r_ab * r_ac * r_ad * r_bc * r_bd * r_cd = u₀ * u₁ * u₂ := by
        dsimp only [u₀, u₁, u₂]; ring
      have hprod' : -r_ab * r_ac * r_ad * r_bc * r_bd * r_cd = -(u₀ * u₁ * u₂) := by
        dsimp only [u₀, u₁, u₂]; ring
      rw [hprod, hprod', hu0]
      ring
    exact ⟨halfPointQ a b c d (-r_ab) r_ac r_ad r_bc r_bd r_cd hE hab' hac had hbc hbd hcd,
      (two_nsmul_halfPointQ hE hab' hac had hbc hbd hcd hyR').trans hQ_eq⟩
  · exact ⟨halfPointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd,
      two_nsmul_halfPointQ hE hab hac had hbc hbd hcd (mul_ne_zero (mul_ne_zero h01_ne h02_ne) h12)⟩

end CanonicalPoints

/-! ### Mazur torsion classification and prime-reduction certificates -/

section TorsionClassification

private lemma addOrderOf_zero_snd_zmod {k : ℕ} [NeZero k] (y : ZMod k) (hy : addOrderOf y = k) :
    addOrderOf ((0 : ZMod 2), y) = k := by
  rw [addOrderOf_eq_iff (NeZero.pos k)]
  refine ⟨?_, ?_⟩
  · ext
    · simp
    · change k • y = 0
      simp
  · intro m hm hm0 hm_eq
    have hym : m • y = 0 := congrArg Prod.snd hm_eq
    have hdvd : addOrderOf y ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hym
    rw [hy] at hdvd
    exact Nat.not_dvd_of_pos_of_lt hm0 hm hdvd

private lemma addOrderOf_dvd_of_torsion_addEquiv_z2_zmod {E : WeierstrassCurve ℚ} {k : ℕ}
    (hk : Even k) (e : AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod k)
    (P : E.toAffine.Point) (hP : IsOfFinAddOrder P) :
    addOrderOf P ∣ k := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  have hk0 : k • e ⟨P, hP⟩ = 0 := by
    obtain ⟨m, rfl⟩ := hk
    ext
    · change (m + m) • (e ⟨P, hP⟩).1 = 0
      generalize (e ⟨P, hP⟩).1 = z₁
      rw [← two_mul, mul_nsmul]
      have h2 : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
      rw [h2 z₁, nsmul_zero]
    · change (m + m) • (e ⟨P, hP⟩).2 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hP0 : k • (⟨P, hP⟩ : AddCommGroup.torsion E.toAffine.Point) = 0 :=
    e.injective (by rw [map_nsmul, hk0, map_zero])
  exact congrArg Subtype.val hP0

/-- For every quadruple `(a, b, c, d)` of pairwise distinct rationals (in particular, every
rational Diophantine quadruple), the torsion subgroup of `inducedCurve a b c d` over `ℚ` is
isomorphic to `ℤ/2ℤ × ℤ/kℤ` for some `k ∈ {2, 4, 6, 8}` (`arXiv:2105.07293v1`, Section 1). -/
theorem exists_k_mem_two_four_six_eight_torsion_addEquiv {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod k) := by
  have hE : (inducedCurve a b c d).IsElliptic :=
    inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd
  have hMazur := mazur_torsion (inducedCurve a b c d)
  let ι : ZMod 2 × ZMod 2 →+ AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point :=
    { toFun := fun p ↦ ⟨twoTorsionHom a b c d hE p,
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, by
          rw [← map_nsmul]
          have h2 : (2 : ℕ) • p = 0 := by
            rcases p with ⟨x, y⟩
            fin_cases x <;> fin_cases y <;> decide
          rw [h2, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun p q ↦ Subtype.ext (map_add _ p q) }
  have hι_inj : Function.Injective ι := fun p q hpq ↦
    twoTorsionHom_injective hE hab hcd (congrArg Subtype.val hpq)
  have hnot_cyc : ¬ IsAddCyclic (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point) := by
    intro hcyc
    have h2 : IsAddLCyclic 2 (ZMod 2 × ZMod 2) :=
      (IsAddCyclic.isAddLCyclic hcyc 2).of_injective ι hι_inj
    exact not_isAddLCyclic_two_zmod_two_prod h2
  obtain ⟨m, hm, ⟨e⟩⟩ := (IsMazurTorsionGroup.not_isAddCyclic_iff hMazur).mp hnot_cyc
  refine ⟨2 * m, ?_, ⟨e⟩⟩
  rw [mem_mazurBicyclicHalves] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- If `E` is an elliptic curve over `ℚ` whose torsion subgroup is isomorphic to `ZMod 2 × ZMod k`
for some `k ∈ {2, 4, 6, 8}`, and `E(ℚ)` has no point of order `3` and no point of order `4`, then
`E(ℚ)_tors ≃+ ZMod 2 × ZMod 2`. -/
theorem torsion_addEquiv_z2_prod_z2_of_no_order_three_four {E : WeierstrassCurve ℚ}
    (hk : ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod k))
    (hno3 : ∀ P : E.toAffine.Point, addOrderOf P ≠ 3)
    (hno4 : ∀ P : E.toAffine.Point, addOrderOf P ≠ 4) :
    Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨k, hk_mem, ⟨e⟩⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl
  · exact ⟨e⟩
  · exfalso
    have h1 : addOrderOf (1 : ZMod 4) = 4 := by
      rw [addOrderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm ↦ ?_⟩
      interval_cases m <;> decide
    have h4 : addOrderOf (e.symm (0, (1 : ZMod 4))).1 = 4 := by
      rw [AddSubgroup.addOrderOf_coe, e.symm.addOrderOf_eq]
      exact addOrderOf_zero_snd_zmod (1 : ZMod 4) h1
    exact hno4 _ h4
  · exfalso
    have h3 : addOrderOf (e.symm (0, (2 : ZMod 6))).1 = 3 := by
      rw [AddSubgroup.addOrderOf_coe, e.symm.addOrderOf_eq]
      rw [addOrderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm ↦ ?_⟩
      interval_cases m <;> decide
    exact hno3 _ h3
  · exfalso
    have h4 : addOrderOf (e.symm (0, (2 : ZMod 8))).1 = 4 := by
      rw [AddSubgroup.addOrderOf_coe, e.symm.addOrderOf_eq]
      rw [addOrderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm ↦ ?_⟩
      interval_cases m <;> decide
    exact hno4 _ h4

/-- If `E(ℚ)_tors ≃+ ZMod 2 × ZMod k` for some `k ∈ {2, 4, 6, 8}`, `E(ℚ)` contains a point of
order `4`, and `E(ℚ)` contains no point of order `8`, then `E(ℚ)_tors ≃+ ZMod 2 × ZMod 4`. -/
theorem torsion_addEquiv_z2_prod_z4_of_order_four_no_order_eight {E : WeierstrassCurve ℚ}
    (hk : ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod k))
    {R : E.toAffine.Point} (hR : addOrderOf R = 4)
    (hno8 : ∀ S : E.toAffine.Point, addOrderOf S ≠ 8) :
    Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  obtain ⟨k, hk_mem, ⟨e⟩⟩ := hk
  have hR_fin : IsOfFinAddOrder R := addOrderOf_pos_iff.mp (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨1, rfl⟩ e R hR_fin
    rw [hR] at hdvd
    exact absurd hdvd (by decide)
  · exact ⟨e⟩
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨3, rfl⟩ e R hR_fin
    rw [hR] at hdvd
    exact absurd hdvd (by decide)
  · exfalso
    have h1 : addOrderOf (1 : ZMod 8) = 8 := by
      rw [addOrderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm ↦ ?_⟩
      interval_cases m <;> decide
    have h8 : addOrderOf (e.symm (0, (1 : ZMod 8))).1 = 8 := by
      rw [AddSubgroup.addOrderOf_coe, e.symm.addOrderOf_eq]
      exact addOrderOf_zero_snd_zmod (1 : ZMod 8) h1
    exact hno8 _ h8

/-- If `E(ℚ)_tors ≃+ ZMod 2 × ZMod k` for some `k ∈ {2, 4, 6, 8}` and `E(ℚ)` contains a point of
order `6`, then `E(ℚ)_tors ≃+ ZMod 2 × ZMod 6`. -/
theorem torsion_addEquiv_z2_prod_z6_of_order_six {E : WeierstrassCurve ℚ}
    (hk : ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod k))
    {R : E.toAffine.Point} (hR : addOrderOf R = 6) :
    Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  obtain ⟨k, hk_mem, ⟨e⟩⟩ := hk
  have hR_fin : IsOfFinAddOrder R := addOrderOf_pos_iff.mp (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨1, rfl⟩ e R hR_fin
    rw [hR] at hdvd
    exact absurd hdvd (by decide)
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨2, rfl⟩ e R hR_fin
    rw [hR] at hdvd
    exact absurd hdvd (by decide)
  · exact ⟨e⟩
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨4, rfl⟩ e R hR_fin
    rw [hR] at hdvd
    exact absurd hdvd (by decide)

/-- If `E(ℚ)_tors ≃+ ZMod 2 × ZMod k` for some `k ∈ {2, 4, 6, 8}` and `E(ℚ)` contains a point of
order `8`, then `E(ℚ)_tors ≃+ ZMod 2 × ZMod 8`. -/
theorem torsion_addEquiv_z2_prod_z8_of_order_eight {E : WeierstrassCurve ℚ}
    (hk : ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod k))
    {S : E.toAffine.Point} (hS : addOrderOf S = 8) :
    Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 8) := by
  obtain ⟨k, hk_mem, ⟨e⟩⟩ := hk
  have hS_fin : IsOfFinAddOrder S := addOrderOf_pos_iff.mp (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨1, rfl⟩ e S hS_fin
    rw [hS] at hdvd
    exact absurd hdvd (by decide)
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨2, rfl⟩ e S hS_fin
    rw [hS] at hdvd
    exact absurd hdvd (by decide)
  · exfalso
    have hdvd := addOrderOf_dvd_of_torsion_addEquiv_z2_zmod ⟨3, rfl⟩ e S hS_fin
    rw [hS] at hdvd
    exact absurd hdvd (by decide)
  · exact ⟨e⟩

/-- Reduction modulo a good prime `p` excludes rational torsion points of order `d` whenever
`¬ p ∣ d` and `¬ d ∣ |E(𝔽_p)|`. -/
theorem no_point_of_order_eq_of_good_prime (E_Z : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hΔ : ¬ ((p : ℤ) ∣ E_Z.Δ)) {d : ℕ} (hpd : ¬ p ∣ d)
    (hndvd : ¬ d ∣ Nat.card (E_Z.map (Int.castRingHom (ZMod p))).toAffine.Point) :
    ∀ P : (E_Z.baseChange ℚ).toAffine.Point, addOrderOf P ≠ d := by
  classical
  have hp : p.Prime := Fact.out
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := rfl
  have hpv : (p : ℤ) ∈ v.asIdeal := Ideal.mem_span_singleton_self _
  have hΔv : E_Z.Δ ∉ v.asIdeal := by
    rw [hv, Ideal.mem_span_singleton]
    exact hΔ
  have := E_Z.isElliptic_integralModel_baseChange (K := ℚ) v hΔv
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  intro P hP
  have hfin : IsOfFinAddOrder P := addOrderOf_pos_iff.mp (by omega)
  have hp_not_mem : (d : ℤ) ∉ v.asIdeal := by
    rw [hv, Ideal.mem_span_singleton]
    exact_mod_cast hpd
  have hdvd_red : d ∣ addOrderOf (Point.reductionHom (v.valuation ℚ) P) :=
    Point.dvd_addOrderOf_reductionHom v hfin hp_not_mem (hP ▸ dvd_rfl)
  have hred_kill :
      Nat.card (E_Z.map (Int.castRingHom (ZMod p))).toAffine.Point •
        Point.reductionHom (v.valuation ℚ) P = 0 :=
    E_Z.card_nsmul_reductionHom_baseChange_eq_zero v p hv P
  have hdvd_card :
      addOrderOf (Point.reductionHom (v.valuation ℚ) P) ∣
        Nat.card (E_Z.map (Int.castRingHom (ZMod p))).toAffine.Point :=
    addOrderOf_dvd_of_nsmul_eq_zero hred_kill
  exact hndvd (hdvd_red.trans hdvd_card)

/-- Counting points on an elliptic curve over `ZMod p` via affine solutions
`(x, y) ∈ ZMod p × ZMod p`. -/
theorem card_zmod_point_eq_card_filter {p : ℕ} (V : WeierstrassCurve (ZMod p))
    [Fact p.Prime] [V.IsElliptic] :
    Nat.card V.toAffine.Point =
      1 + (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + V.a₁ * xy.1 * xy.2 + V.a₃ * xy.2 =
          xy.1 ^ 3 + V.a₂ * xy.1 ^ 2 + V.a₄ * xy.1 + V.a₆).card := by
  classical
  rw [Nat.card_congr V.toAffine.nonsingularPointEquiv]
  change Nat.card
      (Option {xy : ZMod p × ZMod p // V.toAffine.Nonsingular xy.1 xy.2}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  have hcongr :
      (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        V.toAffine.Nonsingular xy.1 xy.2) =
      Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + V.a₁ * xy.1 * xy.2 + V.a₃ * xy.2 =
          xy.1 ^ 3 + V.a₂ * xy.1 ^ 2 + V.a₄ * xy.1 + V.a₆ := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  rw [hcongr, add_comm]

/-- If `E(ℚ)_tors ≃+ ZMod 2 × ZMod 2`, then any rational point `P` with `2 • P ≠ 0` has infinite
order, so `1 ≤ Module.finrank ℤ E.toAffine.Point`. -/
theorem finrank_pos_of_torsion_z2_prod_z2_of_two_nsmul_ne_zero {E : WeierstrassCurve ℚ}
    [E.IsElliptic]
    (htor : Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 2))
    {P : E.toAffine.Point} (h2P : 2 • P ≠ 0) :
    ¬ IsOfFinAddOrder P ∧ 1 ≤ Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨e⟩ := htor
  have hnot_fin : ¬ IsOfFinAddOrder P := by
    intro hfin
    have h2 : (2 : ℕ) • e ⟨P, hfin⟩ = 0 := by
      rcases e ⟨P, hfin⟩ with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;> decide
    have h2' : (2 : ℕ) • (⟨P, hfin⟩ : AddCommGroup.torsion E.toAffine.Point) = 0 :=
      e.injective (by rw [map_nsmul, h2, map_zero])
    exact h2P (congrArg Subtype.val h2')
  refine ⟨hnot_fin, ?_⟩
  refine Nat.pos_of_ne_zero fun h0 ↦ hnot_fin ?_
  obtain ⟨a, ha, haP⟩ := Module.finrank_eq_zero_iff.mp h0 P
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, ha, haP⟩

end TorsionClassification

/-! ### Classical examples from Section 1 -/

section ClassicalExamples

/-- Diophantus's rational Diophantine quadruple `{1/16, 33/16, 17/4, 105/16}`
(`arXiv:2105.07293v1`, Section 1). -/
theorem isRationalDiophantineQuadruple_diophantus :
    IsRationalDiophantineQuadruple (1 / 16) (33 / 16) (17 / 4) (105 / 16) :=
  isRationalDiophantineQuadruple_of_witnesses
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r_ab := 17 / 16) (r_ac := 9 / 8) (r_ad := 19 / 16)
    (r_bc := 25 / 8) (r_bd := 61 / 16) (r_cd := 43 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma isRationalDiophantineQuintuple {a₀ a₁ a₂ a₃ a₄ : ℚ}
    (h0 : a₀ ≠ 0) (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) (h4 : a₄ ≠ 0)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    {r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 : ℚ}
    (s01 : r01 ^ 2 = a₀ * a₁ + 1) (s02 : r02 ^ 2 = a₀ * a₂ + 1)
    (s03 : r03 ^ 2 = a₀ * a₃ + 1) (s04 : r04 ^ 2 = a₀ * a₄ + 1)
    (s12 : r12 ^ 2 = a₁ * a₂ + 1) (s13 : r13 ^ 2 = a₁ * a₃ + 1)
    (s14 : r14 ^ 2 = a₁ * a₄ + 1) (s23 : r23 ^ 2 = a₂ * a₃ + 1)
    (s24 : r24 ^ 2 = a₂ * a₄ + 1) (s34 : r34 ^ 2 = a₃ * a₄ + 1) :
    IsRationalDiophantineTuple ![a₀, a₁, a₂, a₃, a₄] := by
  have q01 : IsSquare (a₀ * a₁ + 1) := ⟨r01, by linear_combination -s01⟩
  have q02 : IsSquare (a₀ * a₂ + 1) := ⟨r02, by linear_combination -s02⟩
  have q03 : IsSquare (a₀ * a₃ + 1) := ⟨r03, by linear_combination -s03⟩
  have q04 : IsSquare (a₀ * a₄ + 1) := ⟨r04, by linear_combination -s04⟩
  have q12 : IsSquare (a₁ * a₂ + 1) := ⟨r12, by linear_combination -s12⟩
  have q13 : IsSquare (a₁ * a₃ + 1) := ⟨r13, by linear_combination -s13⟩
  have q14 : IsSquare (a₁ * a₄ + 1) := ⟨r14, by linear_combination -s14⟩
  have q23 : IsSquare (a₂ * a₃ + 1) := ⟨r23, by linear_combination -s23⟩
  have q24 : IsSquare (a₂ * a₄ + 1) := ⟨r24, by linear_combination -s24⟩
  have q34 : IsSquare (a₃ * a₄ + 1) := ⟨r34, by linear_combination -s34⟩
  let f5 : ℕ → ℚ := fun k ↦
    match k with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => a₄
  have hv : ∀ i : Fin 5, ![a₀, a₁, a₂, a₃, a₄] i = f5 i.1 := by
    intro i; fin_cases i <;> rfl
  have hlt : ∀ i j : Fin 5, i < j →
      f5 i.1 ≠ f5 j.1 ∧ IsSquare (f5 i.1 * f5 j.1 + 1) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [Fin.lt_def] at hij
    dsimp only at hij
    match i with
    | 0 =>
      match j with
      | 1 => exact ⟨h01, q01⟩
      | 2 => exact ⟨h02, q02⟩
      | 3 => exact ⟨h03, q03⟩
      | 4 => exact ⟨h04, q04⟩
      | 0 | _ + 5 => exfalso; omega
    | 1 =>
      match j with
      | 2 => exact ⟨h12, q12⟩
      | 3 => exact ⟨h13, q13⟩
      | 4 => exact ⟨h14, q14⟩
      | 0 | 1 | _ + 5 => exfalso; omega
    | 2 =>
      match j with
      | 3 => exact ⟨h23, q23⟩
      | 4 => exact ⟨h24, q24⟩
      | 0 | 1 | 2 | _ + 5 => exfalso; omega
    | 3 =>
      match j with
      | 4 => exact ⟨h34, q34⟩
      | 0 | 1 | 2 | 3 | _ + 5 => exfalso; omega
    | _ + 4 => exfalso; omega
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hv]
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | _ + 5 => exfalso; omega
  · rcases lt_trichotomy i j with h1 | rfl | h2
    · exact absurd hij (hv i ▸ hv j ▸ (hlt i j h1).1)
    · rfl
    · exact absurd hij.symm (hv j ▸ hv i ▸ (hlt j i h2).1)
  · rcases lt_trichotomy i j with h1 | rfl | h2
    · exact hv i ▸ hv j ▸ (hlt i j h1).2
    · exact absurd rfl hij
    · rw [mul_comm]; exact hv j ▸ hv i ▸ (hlt j i h2).2

private lemma isRationalDiophantineSextuple {a₀ a₁ a₂ a₃ a₄ a₅ : ℚ}
    (h0 : a₀ ≠ 0) (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) (h4 : a₄ ≠ 0) (h5 : a₅ ≠ 0)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h45 : a₄ ≠ a₅)
    {r01 r02 r03 r04 r05 r12 r13 r14 r15 r23 r24 r25 r34 r35 r45 : ℚ}
    (s01 : r01 ^ 2 = a₀ * a₁ + 1) (s02 : r02 ^ 2 = a₀ * a₂ + 1)
    (s03 : r03 ^ 2 = a₀ * a₃ + 1) (s04 : r04 ^ 2 = a₀ * a₄ + 1) (s05 : r05 ^ 2 = a₀ * a₅ + 1)
    (s12 : r12 ^ 2 = a₁ * a₂ + 1) (s13 : r13 ^ 2 = a₁ * a₃ + 1)
    (s14 : r14 ^ 2 = a₁ * a₄ + 1) (s15 : r15 ^ 2 = a₁ * a₅ + 1)
    (s23 : r23 ^ 2 = a₂ * a₃ + 1) (s24 : r24 ^ 2 = a₂ * a₄ + 1) (s25 : r25 ^ 2 = a₂ * a₅ + 1)
    (s34 : r34 ^ 2 = a₃ * a₄ + 1) (s35 : r35 ^ 2 = a₃ * a₅ + 1) (s45 : r45 ^ 2 = a₄ * a₅ + 1) :
    IsRationalDiophantineTuple ![a₀, a₁, a₂, a₃, a₄, a₅] := by
  have q01 : IsSquare (a₀ * a₁ + 1) := ⟨r01, by linear_combination -s01⟩
  have q02 : IsSquare (a₀ * a₂ + 1) := ⟨r02, by linear_combination -s02⟩
  have q03 : IsSquare (a₀ * a₃ + 1) := ⟨r03, by linear_combination -s03⟩
  have q04 : IsSquare (a₀ * a₄ + 1) := ⟨r04, by linear_combination -s04⟩
  have q05 : IsSquare (a₀ * a₅ + 1) := ⟨r05, by linear_combination -s05⟩
  have q12 : IsSquare (a₁ * a₂ + 1) := ⟨r12, by linear_combination -s12⟩
  have q13 : IsSquare (a₁ * a₃ + 1) := ⟨r13, by linear_combination -s13⟩
  have q14 : IsSquare (a₁ * a₄ + 1) := ⟨r14, by linear_combination -s14⟩
  have q15 : IsSquare (a₁ * a₅ + 1) := ⟨r15, by linear_combination -s15⟩
  have q23 : IsSquare (a₂ * a₃ + 1) := ⟨r23, by linear_combination -s23⟩
  have q24 : IsSquare (a₂ * a₄ + 1) := ⟨r24, by linear_combination -s24⟩
  have q25 : IsSquare (a₂ * a₅ + 1) := ⟨r25, by linear_combination -s25⟩
  have q34 : IsSquare (a₃ * a₄ + 1) := ⟨r34, by linear_combination -s34⟩
  have q35 : IsSquare (a₃ * a₅ + 1) := ⟨r35, by linear_combination -s35⟩
  have q45 : IsSquare (a₄ * a₅ + 1) := ⟨r45, by linear_combination -s45⟩
  let f6 : ℕ → ℚ := fun k ↦
    match k with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | _ => a₅
  have hv : ∀ i : Fin 6, ![a₀, a₁, a₂, a₃, a₄, a₅] i = f6 i.1 := by
    intro i; fin_cases i <;> rfl
  have hlt : ∀ i j : Fin 6, i < j →
      f6 i.1 ≠ f6 j.1 ∧ IsSquare (f6 i.1 * f6 j.1 + 1) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [Fin.lt_def] at hij
    dsimp only at hij
    match i with
    | 0 =>
      match j with
      | 1 => exact ⟨h01, q01⟩
      | 2 => exact ⟨h02, q02⟩
      | 3 => exact ⟨h03, q03⟩
      | 4 => exact ⟨h04, q04⟩
      | 5 => exact ⟨h05, q05⟩
      | 0 | _ + 6 => exfalso; omega
    | 1 =>
      match j with
      | 2 => exact ⟨h12, q12⟩
      | 3 => exact ⟨h13, q13⟩
      | 4 => exact ⟨h14, q14⟩
      | 5 => exact ⟨h15, q15⟩
      | 0 | 1 | _ + 6 => exfalso; omega
    | 2 =>
      match j with
      | 3 => exact ⟨h23, q23⟩
      | 4 => exact ⟨h24, q24⟩
      | 5 => exact ⟨h25, q25⟩
      | 0 | 1 | 2 | _ + 6 => exfalso; omega
    | 3 =>
      match j with
      | 4 => exact ⟨h34, q34⟩
      | 5 => exact ⟨h35, q35⟩
      | 0 | 1 | 2 | 3 | _ + 6 => exfalso; omega
    | 4 =>
      match j with
      | 5 => exact ⟨h45, q45⟩
      | 0 | 1 | 2 | 3 | 4 | _ + 6 => exfalso; omega
    | _ + 5 => exfalso; omega
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hv]
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | _ + 6 => exfalso; omega
  · rcases lt_trichotomy i j with h1 | rfl | h2
    · exact absurd hij (hv i ▸ hv j ▸ (hlt i j h1).1)
    · rfl
    · exact absurd hij.symm (hv j ▸ hv i ▸ (hlt j i h2).1)
  · rcases lt_trichotomy i j with h1 | rfl | h2
    · exact hv i ▸ hv j ▸ (hlt i j h1).2
    · exact absurd rfl hij
    · rw [mul_comm]; exact hv j ▸ hv i ▸ (hlt j i h2).2

/-- Fermat's integer Diophantine quadruple `{1, 3, 8, 120}` extended by Euler's fifth element
`777480 / 8288641` forms a rational Diophantine quintuple (`arXiv:2105.07293v1`, Section 1). -/
theorem isRationalDiophantineTuple_fermat_euler :
    IsRationalDiophantineTuple ![1, 3, 8, 120, 777480 / 8288641] :=
  isRationalDiophantineQuintuple
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (r01 := 2) (r02 := 3) (r03 := 11) (r04 := 3011 / 2879)
    (r12 := 5) (r13 := 19) (r14 := 3259 / 2879)
    (r23 := 31) (r24 := 3809 / 2879) (r34 := 10079 / 2879)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Gibbs's rational Diophantine sextuple `{11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16}`
(`arXiv:2105.07293v1`, Section 1). -/
theorem isRationalDiophantineTuple_gibbs :
    IsRationalDiophantineTuple
      ![11 / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16] :=
  isRationalDiophantineSextuple
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (r01 := 193 / 192) (r02 := 83 / 72) (r03 := 13 / 9) (r04 := 151 / 96) (r05 := 815 / 32)
    (r12 := 103 / 72) (r13 := 19 / 9) (r14 := 229 / 96) (r15 := 1453 / 32)
    (r23 := 283 / 27) (r24 := 439 / 36) (r25 := 1019 / 4)
    (r34 := 199 / 9) (r35 := 463) (r45 := 8629 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end ClassicalExamples

end Papers.arxiv_2105_07293

end
