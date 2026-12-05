module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Generalized
   Cline's formula and Jacobson's lemma in a ring", arXiv:2110.00922,
   https://arxiv.org/abs/2110.00922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2110_00922.Defs

/-!
# Generalized Cline's Formula in Rings and Complex Banach Algebras

Formalization of generalized Cline's formulas for generalized Drazin inverses and algebraic Drazin
inverses under cubic, two-step, three-element, and square relations in associative rings and
complex Banach algebras, following Chen and Sheibani, *"Generalized Cline's formula and Jacobson's
lemma in a ring"* (`arXiv:2110.00922v1`).

## Main declarations

* Quasinilpotent transfer under cubic relations: `isRingQuasinilpotent_of_cubic_relations`.
* Generalized Cline's formula under cubic relations: `isGDrazinInvertible_iff_of_cubic_relations`,
  `gDrazinInverse_eq_of_cubic_relations`,
  `gDrazinInverse_eq_of_cubic_relations_of_isGDrazinInvertible`.
* Standard and three-element/two-step specializations: `isGDrazinInvertible_mul_comm`,
  `gDrazinInverse_mul_comm`, `isGDrazinInvertible_iff_of_three_elem_cubic`,
  `gDrazinInverse_eq_of_three_elem_cubic`, `isGDrazinInvertible_iff_of_mul_eq`,
  `gDrazinInverse_eq_of_mul_eq`, `isGDrazinInvertible_iff_of_two_step_relations`,
  `gDrazinInverse_eq_of_two_step_relations`.
* Complex Banach algebra and algebraic Drazin extensions under square relations:
  `isGDrazinInvertible_iff_of_sq_relations`, `gDrazinInverse_eq_of_sq_relations`,
  `isGDrazinInvertible_iff_of_three_elem_sq_relation`,
  `gDrazinInverse_eq_of_three_elem_sq_relation`,
  `gDrazinInverse_eq_of_three_elem_sq_relation_via_ab`,
  `isDrazinInvertible_iff_of_sq_relations`, `drazinInverse_eq_of_sq_relations`.
* Concrete complex matrix witnesses: `example34PrintedA`, `example34PrintedB`,
  `example34PrintedC`, `example34WitnessA`, `example34WitnessB`, `example34WitnessC`,
  `cor32StepWitnessA`, `cor32StepWitnessB`, `cor32StepWitnessC`, and non-zero generalized Drazin
  inverse witnesses `witnessNonzeroA`–`witnessNonzeroD`.

## Source correspondence

* Section 2 (`main.tex`, lines 91–216): `isRingQuasinilpotent_of_cubic_relations`,
  `isGDrazinInvertible_iff_of_cubic_relations`, `gDrazinInverse_eq_of_cubic_relations`,
  `isGDrazinInvertible_mul_comm`, `gDrazinInverse_mul_comm`,
  `isGDrazinInvertible_iff_of_three_elem_cubic`, `gDrazinInverse_eq_of_three_elem_cubic`,
  `isGDrazinInvertible_iff_of_mul_eq`, `gDrazinInverse_eq_of_mul_eq`,
  `isGDrazinInvertible_iff_of_two_step_relations`, `gDrazinInverse_eq_of_two_step_relations`.
* Section 3 (`main.tex`, lines 222–309): `isGDrazinInvertible_iff_of_sq_relations`,
  `gDrazinInverse_eq_of_sq_relations`, `isGDrazinInvertible_iff_of_three_elem_sq_relation`,
  `gDrazinInverse_eq_of_three_elem_sq_relation`, `isDrazinInvertible_iff_of_sq_relations`,
  `drazinInverse_eq_of_sq_relations`, and the complex matrix examples and witnesses.

## Formalization Notes

* In `main.tex` (Section 3, lines 280–309), the printed $2 \times 2$ matrices in Example 3.4
  satisfy $a(ca)^2 = E_{01} \neq 0 = (ab)^2 a$ and $(ac)^D = E_{00} + E_{01}$ rather than
  $E_{01} + E_{11}$; `example34WitnessA`–`example34WitnessC` supply a corrected $2 \times 2$
  witness separating $a(ca)^2 = (ab)^2 a$ from $aca = aba$. (In the proof of Corollary 3.2,
  `main.tex` lines 249–250 write $(ab)^d = a((ca)^d)^2 c$ instead of $a((ca)^d)^2 b$, which is
  separated by `cor32StepWitnessA`–`cor32StepWitnessC` while the stated theorem
  $(ba)^d = b[(ac)^d]^2 a$ remains true as formalized in
  `gDrazinInverse_eq_of_three_elem_sq_relation`.)
-/

@[expose] public section

namespace Papers.arxiv_2110_00922

/-! ### 1. Ring-theoretic quasinilpotent transfer under cubic relations -/

section CubicQuasinilpotent

variable {R : Type*} [Ring R]

private lemma cubic_qnil_commute_aux {a b c d x : R}
    (h1 : b * (d * b) * (a * c) = b * (d * b) ^ 2)
    (h2 : c * (a * c) * (d * b) = c * (d * b) ^ 2)
    (hx : Commute x (b * d)) :
    Commute (a * c * d * b * d * x ^ 5 * b * d * b) (a * c) := by
  have hx5 : x ^ 5 * (b * d) = (b * d) * x ^ 5 := (hx.pow_left 5).eq
  rw [Commute, SemiconjBy]
  calc (a * c * d * b * d * x ^ 5 * b * d * b) * (a * c)
      = a * c * d * b * d * x ^ 5 * (b * (d * b) * (a * c)) := by simp only [mul_assoc]
    _ = a * c * d * b * d * x ^ 5 * (b * (d * b) ^ 2) := by rw [h1]
    _ = a * c * d * (b * d) * (x ^ 5 * (b * d)) * (b * d) * b := by
        rw [sq]; simp only [mul_assoc]
    _ = a * c * d * (b * d) * ((b * d) * x ^ 5) * (b * d) * b := by rw [hx5]
    _ = a * c * d * (b * d) * (b * d) * (x ^ 5 * (b * d)) * b := by simp only [mul_assoc]
    _ = a * c * d * (b * d) * (b * d) * ((b * d) * x ^ 5) * b := by rw [hx5]
    _ = a * (c * (d * b) ^ 2) * d * b * d * x ^ 5 * b := by rw [sq]; simp only [mul_assoc]
    _ = a * (c * (a * c) * (d * b)) * d * b * d * x ^ 5 * b := by rw [← h2]
    _ = (a * c) * (a * c * d * b * d * (b * d * x ^ 5) * b) := by simp only [mul_assoc]
    _ = (a * c) * (a * c * d * b * d * (x ^ 5 * (b * d)) * b) := by rw [hx5]
    _ = (a * c) * (a * c * d * b * d * x ^ 5 * b * d * b) := by simp only [mul_assoc]

private lemma cubic_qnil_swap_prod_aux {a b c d x : R}
    (h1 : b * (d * b) * (a * c) = b * (d * b) ^ 2)
    (h2 : c * (a * c) * (d * b) = c * (d * b) ^ 2) :
    (x ^ 5 * b * d * b * a * c) * (a * c * d * b * d) = x ^ 5 * (b * d) ^ 5 := by
  calc (x ^ 5 * b * d * b * a * c) * (a * c * d * b * d)
      = x ^ 5 * b * d * b * a * (c * (a * c) * (d * b)) * d := by simp only [mul_assoc]
    _ = x ^ 5 * b * d * b * a * (c * (d * b) ^ 2) * d := by rw [h2]
    _ = x ^ 5 * (b * (d * b) * (a * c)) * (d * b) * (d * b) * d := by
        rw [sq (d * b)]; simp only [mul_assoc]
    _ = x ^ 5 * (b * (d * b) ^ 2) * (d * b) * (d * b) * d := by rw [h1]
    _ = x ^ 5 * (b * d) ^ 5 := by
        have hbd5 : (b * d) ^ 5 = (b * d) * (b * d) * (b * d) * (b * d) * (b * d) := by
          rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ,
              show (4 : ℕ) = 3 + 1 from rfl, pow_succ,
              show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
        rw [hbd5, sq (d * b)]; simp only [mul_assoc]

/-- Ring-theoretic quasinilpotent transfer under cubic relations: if
$b(db)(ac) = b(db)^2$, $c(ac)(db) = c(db)^2$, and $a c \in R^{\mathrm{qnil}}$, then
$b d \in R^{\mathrm{qnil}}$. -/
theorem isRingQuasinilpotent_of_cubic_relations {a b c d : R}
    (h1 : b * (d * b) * (a * c) = b * (d * b) ^ 2)
    (h2 : c * (a * c) * (d * b) = c * (d * b) ^ 2)
    (hac : IsRingQuasinilpotent (a * c)) : IsRingQuasinilpotent (b * d) := by
  refine isRingQuasinilpotent_iff_sub.mpr fun x hx ↦ ?_
  have hw := cubic_qnil_commute_aux h1 h2 hx
  have hu1 : IsUnit (1 - (a * c * d * b * d) * (x ^ 5 * b * d * b * a * c)) := by
    have h1' : (a * c * d * b * d) * (x ^ 5 * b * d * b * a * c) =
        (a * c) * (a * c * d * b * d * x ^ 5 * b * d * b) := by
      calc (a * c * d * b * d) * (x ^ 5 * b * d * b * a * c)
          = (a * c * d * b * d * x ^ 5 * b * d * b) * (a * c) := by simp only [mul_assoc]
        _ = (a * c) * (a * c * d * b * d * x ^ 5 * b * d * b) := hw.eq
    rw [h1']
    exact hac.isUnit_one_sub hw
  have hu2 : IsUnit (1 - x ^ 5 * (b * d) ^ 5) := by
    have hu_swap :=
      (isUnit_one_sub_mul_comm_iff (a * c * d * b * d) (x ^ 5 * b * d * b * a * c)).mp hu1
    rwa [cubic_qnil_swap_prod_aux h1 h2] at hu_swap
  have hu3 := isUnit_one_sub_of_commute_of_isUnit_one_sub_pow (by decide : 1 ≤ 5) hx hu2
  rwa [hx.eq] at hu3

end CubicQuasinilpotent

/-! ### 2. Generalized Cline's formula under cubic relations -/

section CubicGDrazin

variable {R : Type*} [Ring R]

private lemma mul_pow_swap (x y : R) : ∀ n : ℕ, x * (y * x) ^ n = (x * y) ^ n * x
  | 0 => by simp
  | n + 1 => by
    calc x * (y * x) ^ (n + 1)
        = x * ((y * x) * (y * x) ^ n) := by rw [pow_succ']
      _ = (x * y) * (x * (y * x) ^ n) := by simp only [mul_assoc]
      _ = (x * y) * ((x * y) ^ n * x) := by rw [mul_pow_swap x y n]
      _ = (x * y) ^ (n + 1) * x := by rw [← mul_assoc, ← pow_succ']

private lemma cubic_ac_mul_db_sq {a b c d : R} (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    a * c * (d * b) ^ 2 = (a * c) ^ 3 := by
  calc a * c * (d * b) ^ 2 = a * (c * (d * b) ^ 2) := by simp only [mul_assoc]
    _ = a * (c * (a * c) ^ 2) := by rw [← hc3]
    _ = (a * c) ^ 3 := by rw [pow_succ' (a * c) 2]; simp only [mul_assoc]

private lemma cubic_ac_mul_db_mul_ac {a b c d : R}
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c)) :
    a * c * (d * b) * (a * c) = (a * c) ^ 3 := by
  calc a * c * (d * b) * (a * c) = a * (c * (d * b) * (a * c)) := by simp only [mul_assoc]
    _ = a * (c * (a * c) ^ 2) := by rw [← hc2]
    _ = (a * c) ^ 3 := by rw [pow_succ' (a * c) 2]; simp only [mul_assoc]

private lemma cubic_ac_sq_mul_db {a b c d : R}
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b)) :
    (a * c) ^ 2 * (d * b) = (a * c) ^ 3 := by
  calc (a * c) ^ 2 * (d * b) = a * (c * (a * c) * (d * b)) := by rw [sq]; simp only [mul_assoc]
    _ = a * (c * (a * c) ^ 2) := by rw [← hc1]
    _ = (a * c) ^ 3 := by rw [pow_succ' (a * c) 2]; simp only [mul_assoc]

private lemma cubic_bc_ac_pow_eq {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b)) (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b)) (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    ∀ n : ℕ, b * (a * c) ^ (n + 2) = b * (d * b) ^ (n + 2) ∧
      c * (a * c) ^ (n + 2) = c * (d * b) ^ (n + 2)
  | 0 => ⟨hb3, hc3⟩
  | n + 1 => by
    have ih := cubic_bc_ac_pow_eq hb1 hb3 hc1 hc3 n
    have hb_xy : b * (a * c) * (d * b) = b * (d * b) ^ 2 := hb1.symm.trans hb3
    have hc_xy : c * (a * c) * (d * b) = c * (d * b) ^ 2 := hc1.symm.trans hc3
    refine ⟨?_, ?_⟩
    · calc b * (a * c) ^ (n + 3)
          = b * a * (c * (a * c) ^ (n + 2)) := by
              rw [show n + 3 = 1 + (n + 2) by omega, pow_add, pow_one]; simp only [mul_assoc]
        _ = b * a * (c * (d * b) ^ (n + 2)) := by rw [ih.2]
        _ = (b * (a * c) * (d * b)) * (d * b) ^ (n + 1) := by
              rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]; simp only [mul_assoc]
        _ = (b * (d * b) ^ 2) * (d * b) ^ (n + 1) := by rw [hb_xy]
        _ = b * (d * b) ^ (n + 3) := by
              rw [mul_assoc b, ← pow_add, show 2 + (n + 1) = n + 3 by omega]
    · calc c * (a * c) ^ (n + 3)
          = c * a * (c * (a * c) ^ (n + 2)) := by
              rw [show n + 3 = 1 + (n + 2) by omega, pow_add, pow_one]; simp only [mul_assoc]
        _ = c * a * (c * (d * b) ^ (n + 2)) := by rw [ih.2]
        _ = (c * (a * c) * (d * b)) * (d * b) ^ (n + 1) := by
              rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]; simp only [mul_assoc]
        _ = (c * (d * b) ^ 2) * (d * b) ^ (n + 1) := by rw [hc_xy]
        _ = c * (d * b) ^ (n + 3) := by
              rw [mul_assoc c, ← pow_add, show 2 + (n + 1) = n + 3 by omega]

private lemma cubic_b_mul_db_pow_mul_ac {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    ∀ n : ℕ, b * (d * b) ^ (n + 1) * (a * c) = b * (d * b) ^ (n + 2)
  | 0 => by rw [pow_one]; exact hb2.symm.trans hb3
  | m + 1 => by
    have hpow := cubic_bc_ac_pow_eq hb1 hb3 hc1 hc3
    calc b * (d * b) ^ (m + 2) * (a * c)
        = (b * (a * c) ^ (m + 2)) * (a * c) := by rw [← (hpow m).1]
      _ = b * (a * c) ^ (m + 3) := by
            rw [mul_assoc b, ← pow_succ (a * c) (m + 2)]
      _ = b * (d * b) ^ (m + 3) := (hpow (m + 1)).1

private lemma cubic_ac_pow_five_clean {a b c d : R} (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    (a * c) ^ 5 = a * c * (d * b) ^ 4 := by
  have h3 := cubic_ac_mul_db_sq hc3
  have h4 : (d * b) ^ 4 = (d * b) ^ 2 * (d * b) ^ 2 := by rw [← pow_add]
  have h5 : (a * c) ^ 5 = (a * c) ^ 2 * (a * c) ^ 3 := by rw [← pow_add]
  calc (a * c) ^ 5 = (a * c) ^ 2 * (a * c) ^ 3 := h5
    _ = (a * c) ^ 2 * (a * c * (d * b) ^ 2) := by rw [h3]
    _ = (a * c) ^ 3 * (d * b) ^ 2 := by
        rw [← mul_assoc ((a * c) ^ 2), ← pow_succ (a * c) 2]
    _ = a * c * (d * b) ^ 2 * (d * b) ^ 2 := by rw [← h3]
    _ = a * c * (d * b) ^ 4 := by rw [mul_assoc (a * c), ← h4]

private lemma cubic_witness_commute_ac {a b c d t : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (ht : Commute t (b * d)) :
    Commute (a * c * d * t * b * d * b * d * b * a * c) (a * c) := by
  have hstep : b * (d * b) ^ 2 * (a * c) = b * (d * b) ^ 3 :=
    cubic_b_mul_db_pow_mul_ac hb1 hb2 hb3 hc1 hc3 1
  have hstep2 : b * (d * b) ^ 3 * (a * c) = b * (d * b) ^ 4 :=
    cubic_b_mul_db_pow_mul_ac hb1 hb2 hb3 hc1 hc3 2
  have h5 := cubic_ac_pow_five_clean hc3
  have h3d : (a * c) ^ 2 * (d * b) = (a * c) ^ 3 := cubic_ac_sq_mul_db hc1
  have ht3 : t * (b * d) ^ 3 = (b * d) ^ 3 * t := (ht.pow_right 3).eq
  have ht4 : t * (b * d) ^ 4 = (b * d) ^ 4 * t := (ht.pow_right 4).eq
  have hw_right : (a * c * d * t * b * d * b * d * b * a * c) * (a * c) =
      (a * c) ^ 5 * d * t * b := by
    calc (a * c * d * t * b * d * b * d * b * a * c) * (a * c)
        = a * c * d * t * (b * (d * b) ^ 2 * (a * c)) * (a * c) := by
          rw [sq (d * b)]; simp only [mul_assoc]
      _ = a * c * d * t * (b * (d * b) ^ 3) * (a * c) := by rw [hstep]
      _ = a * c * d * t * (b * (d * b) ^ 4) := by
          rw [mul_assoc (a * c * d * t) (b * (d * b) ^ 3) (a * c), hstep2]
      _ = a * c * d * (t * (b * d) ^ 4) * b := by
          rw [mul_pow_swap b d 4]; simp only [mul_assoc]
      _ = a * c * d * ((b * d) ^ 4 * t) * b := by rw [ht4]
      _ = (a * c * (d * b) ^ 4) * d * t * b := by
          rw [← mul_assoc (a * c * d) ((b * d) ^ 4) t, mul_assoc (a * c) d ((b * d) ^ 4),
            mul_pow_swap d b 4]; simp only [mul_assoc]
      _ = (a * c) ^ 5 * d * t * b := by rw [← h5]
  have hw_left : (a * c) * (a * c * d * t * b * d * b * d * b * a * c) =
      (a * c) ^ 5 * d * t * b := by
    calc (a * c) * (a * c * d * t * b * d * b * d * b * a * c)
        = (a * c) ^ 2 * d * t * (b * (d * b) ^ 2 * (a * c)) := by
          rw [sq (a * c), sq (d * b)]; simp only [mul_assoc]
      _ = (a * c) ^ 2 * d * t * (b * (d * b) ^ 3) := by rw [hstep]
      _ = (a * c) ^ 2 * d * (t * (b * d) ^ 3) * b := by
          rw [mul_pow_swap b d 3]; simp only [mul_assoc]
      _ = (a * c) ^ 2 * d * ((b * d) ^ 3 * t) * b := by rw [ht3]
      _ = ((a * c) ^ 2 * (d * b)) * (d * b) ^ 2 * d * t * b := by
          rw [← mul_assoc ((a * c) ^ 2 * d) ((b * d) ^ 3) t,
            mul_assoc ((a * c) ^ 2) d ((b * d) ^ 3), mul_pow_swap d b 3,
            show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; simp only [mul_assoc]
      _ = (a * c) ^ 3 * (d * b) ^ 2 * d * t * b := by rw [h3d]
      _ = (a * c) ^ 2 * (a * c * (d * b) ^ 2) * d * t * b := by
          rw [pow_succ (a * c) 2]; simp only [mul_assoc]
      _ = (a * c) ^ 5 * d * t * b := by
          rw [cubic_ac_mul_db_sq hc3, ← pow_add, show 2 + 3 = 5 from rfl]
  exact hw_right.trans hw_left.symm

private lemma cubic_bicommutant_aux {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    b * gDrazinInverse (a * c) ^ 2 * d ∈ bicommutant (b * d) := by
  intro t ht
  rw [mem_commutant_iff] at ht
  set h := gDrazinInverse (a * c)
  set w := a * c * d * t * b * d * b * d * b * a * c
  have hw := cubic_witness_commute_ac hb1 hb2 hb3 hc1 hc3 ht
  have hstep1 : b * (d * b) ^ 2 * (a * c) = b * (d * b) ^ 3 :=
    cubic_b_mul_db_pow_mul_ac hb1 hb2 hb3 hc1 hc3 1
  have hstep3 : b * (d * b) ^ 4 * (a * c) = b * (d * b) ^ 5 :=
    cubic_b_mul_db_pow_mul_ac hb1 hb2 hb3 hc1 hc3 3
  have hh7w : h ^ 7 * w = w * h ^ 7 := ((commute_gDrazinInverse_of_commute hw).pow_left 7).eq
  have hh2 : h ^ 2 = h ^ 7 * (a * c) ^ 5 :=
    pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 2) 5
  have hh2' : (a * c) ^ 5 * h ^ 7 = h ^ 2 :=
    (pow_gDrazinInverse_eq_mul_pow_pow_add (a * c) (by decide : 1 ≤ 2) 5).symm
  have h5 := cubic_ac_pow_five_clean hc3
  have ht1 : t * (b * d) = (b * d) * t := ht.eq
  have ht3 : t * (b * d) ^ 3 = (b * d) ^ 3 * t := (ht.pow_right 3).eq
  have ht4 : t * (b * d) ^ 4 = (b * d) ^ 4 * t := (ht.pow_right 4).eq
  have hpow3 : (b * d) ^ 3 = b * d * b * d * b * d := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; simp only [mul_assoc]
  have hwd : w * d = (a * c) ^ 5 * d * t := by
    calc w * d = a * c * d * t * (b * (d * b) ^ 2 * (a * c)) * d := by
          dsimp [w]; rw [sq (d * b)]; simp only [mul_assoc]
      _ = a * c * d * t * (b * (d * b) ^ 3) * d := by rw [hstep1]
      _ = a * c * d * (t * (b * d) ^ 4) := by
          rw [mul_pow_swap b d 3, show (4 : ℕ) = 3 + 1 from rfl, pow_succ (b * d) 3]
          simp only [mul_assoc]
      _ = a * c * d * ((b * d) ^ 4 * t) := by rw [ht4]
      _ = (a * c * (d * b) ^ 4) * d * t := by
          rw [← mul_assoc (a * c * d) ((b * d) ^ 4) t, mul_assoc (a * c) d ((b * d) ^ 4),
            mul_pow_swap d b 4]; simp only [mul_assoc]
      _ = (a * c) ^ 5 * d * t := by rw [← h5]
  have hbw : b * w = t * b * (a * c) ^ 5 := by
    calc b * w = b * a * c * d * (t * (b * d)) * b * d * b * a * c := by
          dsimp [w]; simp only [mul_assoc]
      _ = b * a * c * d * ((b * d) * t) * b * d * b * a * c := by rw [ht1]
      _ = (b * (a * c) * (d * b)) * d * t * b * d * b * a * c := by simp only [mul_assoc]
      _ = (b * (d * b) ^ 2) * d * t * b * d * b * a * c := by rw [← hb1, hb3]
      _ = ((b * d) ^ 3 * t) * b * d * b * a * c := by
          rw [hpow3, sq]; simp only [mul_assoc]
      _ = (t * (b * d) ^ 3) * b * d * b * a * c := by rw [← ht3]
      _ = t * (b * (d * b) ^ 4 * (a * c)) := by
          rw [hpow3, show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]; simp only [mul_assoc]
      _ = t * (b * (d * b) ^ 5) := by rw [hstep3]
      _ = t * b * (a * c) ^ 5 := by
          rw [← (cubic_bc_ac_pow_eq hb1 hb3 hc1 hc3 3).1, mul_assoc]
  rw [Commute, SemiconjBy]
  calc (b * h ^ 2 * d) * t = b * (h ^ 7 * (a * c) ^ 5) * d * t := by rw [hh2]
    _ = b * h ^ 7 * (w * d) := by rw [hwd]; simp only [mul_assoc]
    _ = b * (h ^ 7 * w) * d := by simp only [mul_assoc]
    _ = b * (w * h ^ 7) * d := by rw [hh7w]
    _ = (b * w) * h ^ 7 * d := by simp only [mul_assoc]
    _ = t * b * ((a * c) ^ 5 * h ^ 7) * d := by rw [hbw]; simp only [mul_assoc]
    _ = t * (b * h ^ 2 * d) := by rw [hh2']; simp only [mul_assoc]

private lemma cubic_outer_inverse_aux {a b c d : R}
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    let h := gDrazinInverse (a * c)
    (b * h ^ 2 * d) * (b * d) * (b * h ^ 2 * d) = b * h ^ 2 * d := by
  intro h
  have hh2 : h ^ 2 = h ^ 5 * (a * c) ^ 3 :=
    pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 2) 3
  have hh7 : (a * c) ^ 5 * h ^ 7 = h ^ 2 :=
    (pow_gDrazinInverse_eq_mul_pow_pow_add (a * c) (by decide : 1 ≤ 2) 5).symm
  have h5 : (a * c) ^ 3 * (d * b) ^ 2 = (a * c) ^ 5 := by
    calc (a * c) ^ 3 * (d * b) ^ 2
        = (a * c) ^ 2 * (a * c * (d * b) ^ 2) := by rw [pow_succ (a * c) 2]; simp only [mul_assoc]
      _ = (a * c) ^ 2 * (a * c) ^ 3 := by rw [cubic_ac_mul_db_sq hc3]
      _ = (a * c) ^ 5 := by rw [← pow_add]
  have hcomm52 : (a * c) ^ 5 * h ^ 2 = h ^ 2 * (a * c) ^ 5 :=
    ((commute_gDrazinInverse (a * c)).pow_pow 5 2).eq
  have hcomm57 : h ^ 7 * (a * c) ^ 5 = (a * c) ^ 5 * h ^ 7 :=
    ((commute_gDrazinInverse (a * c)).pow_pow 5 7).symm.eq
  calc (b * h ^ 2 * d) * (b * d) * (b * h ^ 2 * d)
      = b * h ^ 2 * (d * b) ^ 2 * h ^ 2 * d := by rw [sq (d * b)]; simp only [mul_assoc]
    _ = b * (h ^ 5 * (a * c) ^ 3) * (d * b) ^ 2 * h ^ 2 * d := by rw [hh2]
    _ = b * h ^ 5 * ((a * c) ^ 3 * (d * b) ^ 2) * h ^ 2 * d := by simp only [mul_assoc]
    _ = b * h ^ 5 * ((a * c) ^ 5 * h ^ 2) * d := by rw [h5]; simp only [mul_assoc]
    _ = b * (h ^ 5 * h ^ 2) * (a * c) ^ 5 * d := by rw [hcomm52]; simp only [mul_assoc]
    _ = b * (h ^ 7 * (a * c) ^ 5) * d := by
        rw [← pow_add, show 5 + 2 = 7 from rfl]; simp only [mul_assoc]
    _ = b * ((a * c) ^ 5 * h ^ 7) * d := by rw [hcomm57]
    _ = b * h ^ 2 * d := by rw [hh7]

private lemma cubic_defect_qnil_aux {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hac : IsGDrazinInvertible (a * c)) :
    IsRingQuasinilpotent (b * d - (b * d) ^ 2 * (b * gDrazinInverse (a * c) ^ 2 * d)) := by
  set h := gDrazinInverse (a * c)
  set p := gDrazinSpectralIdempotent (a * c)
  have hp_def : p = 1 - a * c * h := rfl
  have hcp : Commute (a * c) p := commute_gDrazinSpectralIdempotent (a * c)
  have hch : Commute (a * c) h := commute_gDrazinInverse (a * c)
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent (a * c)).eq
  have hph : p * h = 0 := gDrazinSpectralIdempotent_mul_gDrazinInverse (a * c)
  have hac_h_sq : (a * c) ^ 2 * h ^ 2 = a * c * h :=
    pow_mul_pow_gDrazinInverse (a * c) (by decide : 1 ≤ 2)
  have hdiff : b * d - (b * d) ^ 2 * (b * h ^ 2 * d) = b * (p * d) := by
    have hterm : (b * d) ^ 2 * (b * h ^ 2 * d) = b * (a * c * h) * d := by
      calc (b * d) ^ 2 * (b * h ^ 2 * d) = (b * (d * b) ^ 2) * h ^ 2 * d := by
            rw [sq (b * d), sq (d * b)]; simp only [mul_assoc]
        _ = (b * (a * c) ^ 2) * h ^ 2 * d := by rw [← hb3]
        _ = b * ((a * c) ^ 2 * h ^ 2) * d := by simp only [mul_assoc]
        _ = b * (a * c * h) * d := by rw [hac_h_sq]
    rw [hterm, hp_def]; noncomm_ring
  have hq_pac : IsRingQuasinilpotent ((p * a) * c) := by
    rw [mul_assoc]
    exact hac.isRingQuasinilpotent_gDrazinSpectralIdempotent_mul
  have h_ac_db_ac : a * c * (d * b) * (a * c) = (a * c) ^ 3 := cubic_ac_mul_db_mul_ac hc2
  have h_ac_db_sq : a * c * (d * b) ^ 2 = (a * c) ^ 3 := cubic_ac_mul_db_sq hc3
  have h_ac_sq_db : (a * c) ^ 2 * (d * b) = (a * c) ^ 3 := cubic_ac_sq_mul_db hc1
  have h_hac3 : h * (a * c) ^ 3 = (a * c) * h * (a * c) ^ 2 := by
    calc h * (a * c) ^ 3 = (h * (a * c)) * (a * c) ^ 2 := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← mul_assoc h]
      _ = (a * c) * h * (a * c) ^ 2 := by rw [hch.symm.eq]
  have h_ac2_ach : (a * c) ^ 2 * (a * c * h) = (a * c * h) * (a * c) ^ 2 := by
    calc (a * c) ^ 2 * (a * c * h) = (a * c) ^ 2 * (h * (a * c)) := by rw [hch.eq]
      _ = ((a * c) ^ 2 * h) * (a * c) := by simp only [mul_assoc]
      _ = (h * (a * c) ^ 2) * (a * c) := by rw [(hch.pow_left 2).eq]
      _ = h * (a * c) ^ 3 := by rw [mul_assoc, ← pow_succ (a * c) 2]
      _ = (a * c * h) * (a * c) ^ 2 := h_hac3
  have h_bp_ac2 : b * p * (a * c) ^ 2 = b * (d * b) ^ 2 * p := by
    calc b * p * (a * c) ^ 2
        = b * (a * c) ^ 2 - b * ((a * c * h) * (a * c) ^ 2) := by rw [hp_def]; noncomm_ring
      _ = b * (a * c) ^ 2 - b * ((a * c) ^ 2 * (a * c * h)) := by rw [h_ac2_ach]
      _ = b * (a * c) ^ 2 * (1 - a * c * h) := by noncomm_ring
      _ = b * (d * b) ^ 2 * p := by rw [hb3, ← hp_def]
  have h_cp_ac2 : c * p * (a * c) ^ 2 = c * (d * b) ^ 2 * p := by
    calc c * p * (a * c) ^ 2
        = c * (a * c) ^ 2 - c * ((a * c * h) * (a * c) ^ 2) := by rw [hp_def]; noncomm_ring
      _ = c * (a * c) ^ 2 - c * ((a * c) ^ 2 * (a * c * h)) := by rw [h_ac2_ach]
      _ = c * (a * c) ^ 2 * (1 - a * c * h) := by noncomm_ring
      _ = c * (d * b) ^ 2 * p := by rw [hc3, ← hp_def]
  have h_bp_db_ac : b * p * d * b * (a * c) = b * p * (a * c) ^ 2 := by
    have hcomm : b * (a * c * h) * (d * b) * (a * c) =
        b * h * (a * c * (d * b) * (a * c)) := by
      calc b * (a * c * h) * (d * b) * (a * c)
          = b * ((a * c) * h) * (d * b) * (a * c) := rfl
        _ = b * (h * (a * c)) * (d * b) * (a * c) := by rw [hch.eq]
        _ = b * h * (a * c * (d * b) * (a * c)) := by simp only [mul_assoc]
    calc b * p * d * b * (a * c)
        = b * (d * b) * (a * c) - b * (a * c * h) * (d * b) * (a * c) := by
            rw [hp_def]; noncomm_ring
      _ = b * (d * b) * (a * c) - b * h * (a * c * (d * b) * (a * c)) := by rw [hcomm]
      _ = b * (a * c) ^ 2 - b * (h * (a * c) ^ 3) := by rw [← hb2, h_ac_db_ac, mul_assoc b h]
      _ = b * p * (a * c) ^ 2 := by rw [h_hac3, hp_def]; noncomm_ring
  have h_cp_db_ac : c * p * d * b * (a * c) = c * p * (a * c) ^ 2 := by
    have hcomm : c * (a * c * h) * (d * b) * (a * c) =
        c * h * (a * c * (d * b) * (a * c)) := by
      calc c * (a * c * h) * (d * b) * (a * c)
          = c * ((a * c) * h) * (d * b) * (a * c) := rfl
        _ = c * (h * (a * c)) * (d * b) * (a * c) := by rw [hch.eq]
        _ = c * h * (a * c * (d * b) * (a * c)) := by simp only [mul_assoc]
    calc c * p * d * b * (a * c)
        = c * (d * b) * (a * c) - c * (a * c * h) * (d * b) * (a * c) := by
            rw [hp_def]; noncomm_ring
      _ = c * (d * b) * (a * c) - c * h * (a * c * (d * b) * (a * c)) := by rw [hcomm]
      _ = c * (a * c) ^ 2 - c * (h * (a * c) ^ 3) := by rw [← hc2, h_ac_db_ac, mul_assoc c h]
      _ = c * p * (a * c) ^ 2 := by rw [h_hac3, hp_def]; noncomm_ring
  have h1_lem : b * (p * d * b) * (p * a * c) = b * (p * d * b) ^ 2 := by
    have hlhs : b * (p * d * b) * (p * a * c) = b * (d * b) ^ 2 * p := by
      calc b * (p * d * b) * (p * a * c)
          = (b * p * d * b) * (p * (a * c)) := by simp only [mul_assoc]
        _ = (b * p * d * b) * ((a * c) * p) := by rw [hcp.eq]
        _ = (b * p * d * b * (a * c)) * p := by simp only [mul_assoc]
        _ = (b * p * (a * c) ^ 2) * p := by rw [h_bp_db_ac]
        _ = b * (d * b) ^ 2 * (p * p) := by rw [h_bp_ac2]; simp only [mul_assoc]
        _ = b * (d * b) ^ 2 * p := by rw [hp_idem]
    have hrhs : b * (p * d * b) ^ 2 = b * (d * b) ^ 2 * p := by
      calc b * (p * d * b) ^ 2
          = b * p * d * b * (1 - a * c * h) * d * b := by
            rw [sq, hp_def]; simp only [mul_assoc]
        _ = b * p * (d * b) ^ 2 - (b * p * d * b * (a * c)) * h * d * b := by
            rw [mul_sub, mul_one, sub_mul, sub_mul, sq]; simp only [mul_assoc]
        _ = b * (1 - a * c * h) * (d * b) ^ 2 - b * (p * h) * (a * c) ^ 2 * d * b := by
            rw [h_bp_db_ac, hp_def]; simp only [mul_assoc]
            rw [← mul_assoc ((a * c) ^ 2) h (d * b), (hch.pow_left 2).eq]; simp only [mul_assoc]
        _ = b * (d * b) ^ 2 - b * h * (a * c * (d * b) ^ 2) := by
            rw [hph, mul_zero, zero_mul, zero_mul, zero_mul, sub_zero, mul_sub, mul_one, sub_mul]
            simp only [mul_assoc]
            rw [← mul_assoc a c, ← mul_assoc (a * c) h ((d * b) ^ 2), hch.eq]; simp only [mul_assoc]
        _ = b * (a * c) ^ 2 - b * (h * (a * c) ^ 3) := by
            rw [← hb3, h_ac_db_sq, mul_assoc b h]
        _ = b * p * (a * c) ^ 2 := by rw [h_hac3, hp_def]; noncomm_ring
        _ = b * (d * b) ^ 2 * p := h_bp_ac2
    exact hlhs.trans hrhs.symm
  have h2_lem : c * (p * a * c) * (p * d * b) = c * (p * d * b) ^ 2 := by
    have h_comm_step : c * (a * c) * (a * c * h) * (d * b) =
        c * h * ((a * c) ^ 2 * (d * b)) := by
      calc c * (a * c) * (a * c * h) * (d * b)
          = c * (((a * c) ^ 2) * h) * (d * b) := by rw [sq (a * c)]; simp only [mul_assoc]
        _ = c * (h * ((a * c) ^ 2)) * (d * b) := by rw [(hch.pow_left 2).eq]
        _ = c * h * ((a * c) ^ 2 * (d * b)) := by simp only [mul_assoc]
    have hlhs : c * (p * a * c) * (p * d * b) = c * (d * b) ^ 2 * p := by
      calc c * (p * a * c) * (p * d * b)
          = c * (p * (a * c)) * p * d * b := by simp only [mul_assoc]
        _ = c * ((a * c) * p) * p * d * b := by rw [hcp.eq]
        _ = c * (a * c) * (p * p) * d * b := by simp only [mul_assoc]
        _ = c * (a * c) * (1 - a * c * h) * d * b := by rw [hp_idem, hp_def]
        _ = c * (a * c) * (d * b) - c * (a * c) * (a * c * h) * (d * b) := by noncomm_ring
        _ = c * (a * c) * (d * b) - c * h * ((a * c) ^ 2 * (d * b)) := by rw [h_comm_step]
        _ = c * (a * c) ^ 2 - c * (h * (a * c) ^ 3) := by
            rw [← hc1, h_ac_sq_db, mul_assoc c h]
        _ = c * p * (a * c) ^ 2 := by rw [h_hac3, hp_def]; noncomm_ring
        _ = c * (d * b) ^ 2 * p := h_cp_ac2
    have hrhs : c * (p * d * b) ^ 2 = c * (d * b) ^ 2 * p := by
      calc c * (p * d * b) ^ 2
          = c * p * d * b * (1 - a * c * h) * d * b := by
            rw [sq, hp_def]; simp only [mul_assoc]
        _ = c * p * (d * b) ^ 2 - (c * p * d * b * (a * c)) * h * d * b := by
            rw [mul_sub, mul_one, sub_mul, sub_mul, sq]; simp only [mul_assoc]
        _ = c * (1 - a * c * h) * (d * b) ^ 2 - c * (p * h) * (a * c) ^ 2 * d * b := by
            rw [h_cp_db_ac, hp_def]; simp only [mul_assoc]
            rw [← mul_assoc ((a * c) ^ 2) h (d * b), (hch.pow_left 2).eq]; simp only [mul_assoc]
        _ = c * (d * b) ^ 2 - c * h * (a * c * (d * b) ^ 2) := by
            rw [hph, mul_zero, zero_mul, zero_mul, zero_mul, sub_zero, mul_sub, mul_one, sub_mul]
            simp only [mul_assoc]
            rw [← mul_assoc a c, ← mul_assoc (a * c) h ((d * b) ^ 2), hch.eq]; simp only [mul_assoc]
        _ = c * (a * c) ^ 2 - c * (h * (a * c) ^ 3) := by
            rw [← hc3, h_ac_db_sq, mul_assoc c h]
        _ = c * p * (a * c) ^ 2 := by rw [h_hac3, hp_def]; noncomm_ring
        _ = c * (d * b) ^ 2 * p := h_cp_ac2
    exact hlhs.trans hrhs.symm
  rw [hdiff]
  exact isRingQuasinilpotent_of_cubic_relations h1_lem h2_lem hq_pac

private lemma self_cubic_rel (x y : R) : x * (y * x) ^ 2 = x * (y * x) * (y * x) := by
  rw [sq, ← mul_assoc]

private lemma isGDrazinInverseOf_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hac : IsGDrazinInvertible (a * c)) :
    IsGDrazinInverseOf (b * d) (b * gDrazinInverse (a * c) ^ 2 * d) :=
  ⟨(cubic_outer_inverse_aux hc3).symm,
    cubic_bicommutant_aux hb1 hb2 hb3 hc1 hc3,
    cubic_defect_qnil_aux hb2 hb3 hc1 hc2 hc3 hac⟩

/-- Generalized Cline's formula for generalized Drazin invertibility under cubic relations: if
$b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and $c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, then
$a c \in R^d$ if and only if $b d \in R^d$. -/
theorem isGDrazinInvertible_iff_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * d) := by
  refine ⟨fun hac ↦ ⟨_, isGDrazinInverseOf_of_cubic_relations hb1 hb2 hb3 hc1 hc3 hc2 hac⟩,
    fun hbd ↦ ?_⟩
  have hdb : IsGDrazinInvertible (d * b) :=
    ⟨_, isGDrazinInverseOf_of_cubic_relations
      (self_cubic_rel d b) (self_cubic_rel d b) rfl
      (self_cubic_rel d b) rfl (self_cubic_rel d b) hbd⟩
  have hca : IsGDrazinInvertible (c * a) :=
    ⟨_, isGDrazinInverseOf_of_cubic_relations
      (hc3.symm.trans hc2) (hc3.symm.trans hc1) hc3.symm
      (hb3.symm.trans hb2) hb3.symm (hb3.symm.trans hb1) hdb⟩
  exact ⟨_, isGDrazinInverseOf_of_cubic_relations
    (self_cubic_rel a c) (self_cubic_rel a c) rfl
    (self_cubic_rel a c) rfl (self_cubic_rel a c) hca⟩

/-- Conditional generalized Cline's formula under cubic relations: when $a c \in R^d$,
$(b d)^d = b ((a c)^d)^2 d$. -/
theorem gDrazinInverse_eq_of_cubic_relations_of_isGDrazinInvertible {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hac : IsGDrazinInvertible (a * c)) :
    gDrazinInverse (b * d) = b * gDrazinInverse (a * c) ^ 2 * d :=
  (isGDrazinInverseOf_of_cubic_relations hb1 hb2 hb3 hc1 hc3 hc2 hac).eq_gDrazinInverse.symm

/-- Unconditional generalized Cline's formula under cubic relations:
$(b d)^d = b ((a c)^d)^2 d$. -/
theorem gDrazinInverse_eq_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    gDrazinInverse (b * d) = b * gDrazinInverse (a * c) ^ 2 * d := by
  by_cases hac : IsGDrazinInvertible (a * c)
  · exact gDrazinInverse_eq_of_cubic_relations_of_isGDrazinInvertible
      hb1 hb2 hb3 hc1 hc2 hc3 hac
  · have hbd : ¬ IsGDrazinInvertible (b * d) :=
      mt (isGDrazinInvertible_iff_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3).mpr hac
    simp [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hac,
      gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hbd]

/-- Cline's equivalence for generalized Drazin invertibility in a ring: $a b \in R^d$ if and only
if $b a \in R^d$. -/
theorem isGDrazinInvertible_mul_comm (a b : R) :
    IsGDrazinInvertible (a * b) ↔ IsGDrazinInvertible (b * a) :=
  isGDrazinInvertible_iff_of_cubic_relations
    (self_cubic_rel b a) (self_cubic_rel b a) rfl
    (self_cubic_rel b a) (self_cubic_rel b a) rfl

/-- Cline's formula for generalized Drazin inverses in a ring:
$(b a)^d = b ((a b)^d)^2 a$. -/
theorem gDrazinInverse_mul_comm (a b : R) :
    gDrazinInverse (b * a) = b * gDrazinInverse (a * b) ^ 2 * a :=
  gDrazinInverse_eq_of_cubic_relations
    (self_cubic_rel b a) (self_cubic_rel b a) rfl
    (self_cubic_rel b a) (self_cubic_rel b a) rfl

/-- Three-element generalized Cline's equivalence under cubic relations: if
$(ac)^2 a = a c a b a = a b a c a = a (ba)^2$, then $a c \in R^d$ if and only if
$b a \in R^d$. -/
theorem isGDrazinInvertible_iff_of_three_elem_cubic {a b c : R}
    (h1 : (a * c) ^ 2 * a = a * c * a * b * a)
    (h2 : (a * c) ^ 2 * a = a * b * a * c * a)
    (h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * a) := by
  have hca_eq : a * (c * a) ^ 2 = (a * c) ^ 2 * a := by
    rw [sq, sq]; simp only [mul_assoc]
  have h1' : a * (c * a) ^ 2 = a * (c * a) * (b * a) := by
    rw [hca_eq, h1]; simp only [mul_assoc]
  have h2' : a * (c * a) ^ 2 = a * (b * a) * (c * a) := by
    rw [hca_eq, h2]; simp only [mul_assoc]
  have h3' : a * (c * a) ^ 2 = a * (b * a) ^ 2 := hca_eq.trans h3
  exact (isGDrazinInvertible_mul_comm a c).trans
    ((isGDrazinInvertible_iff_of_cubic_relations h1' h2' h3' h1' h2' h3').trans
      (isGDrazinInvertible_mul_comm a b))

/-- Three-element generalized Cline's formula under cubic relations: if
$(ac)^2 a = a c a b a = a b a c a = a (ba)^2$, then $(b a)^d = b ((a c)^d)^2 a$. -/
theorem gDrazinInverse_eq_of_three_elem_cubic {a b c : R}
    (h1 : (a * c) ^ 2 * a = a * c * a * b * a)
    (h2 : (a * c) ^ 2 * a = a * b * a * c * a)
    (h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2) :
    gDrazinInverse (b * a) = b * gDrazinInverse (a * c) ^ 2 * a := by
  have hca_eq : a * (c * a) ^ 2 = (a * c) ^ 2 * a := by
    rw [sq, sq]; simp only [mul_assoc]
  have h1' : a * (c * a) ^ 2 = a * (c * a) * (b * a) := by
    rw [hca_eq, h1]; simp only [mul_assoc]
  have h2' : a * (c * a) ^ 2 = a * (b * a) * (c * a) := by
    rw [hca_eq, h2]; simp only [mul_assoc]
  have h3' : a * (c * a) ^ 2 = a * (b * a) ^ 2 := hca_eq.trans h3
  set u := gDrazinInverse (c * a)
  have hu2_ca : u ^ 2 * (c * a) = u := by
    dsimp [u]; simpa only [pow_one] using (eq_pow_succ_mul_pow_gDrazinInverse (c * a) 1).symm
  have hu2_pow : u ^ 2 = u ^ 4 * (c * a) ^ 2 :=
    pow_gDrazinInverse_eq_pow_add_mul_pow (c * a) (by decide : 1 ≤ 2) 2
  have hu3_pow : u ^ 3 = u ^ 5 * (c * a) ^ 2 :=
    pow_gDrazinInverse_eq_pow_add_mul_pow (c * a) (by decide : 1 ≤ 3) 2
  have hu4_ca3 : u ^ 4 * (c * a) ^ 3 = u := by
    dsimp [u]
    simpa only [pow_one, show 1 + 3 = 4 from rfl] using
      (pow_gDrazinInverse_eq_pow_add_mul_pow (c * a) (by decide : 1 ≤ 1) 3).symm
  have hu5_ca3 : u ^ 5 * (c * a) ^ 3 = u ^ 2 :=
    (pow_gDrazinInverse_eq_pow_add_mul_pow (c * a) (by decide : 1 ≤ 2) 3).symm
  have hca2_ba : (c * a) ^ 2 * (b * a) = (c * a) ^ 3 := by
    calc (c * a) ^ 2 * (b * a) = c * (a * c * a * b * a) := by
          rw [sq]; simp only [mul_assoc]
      _ = c * ((a * c) ^ 2 * a) := by rw [← h1]
      _ = (c * a) ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ (c * a) 2, sq (c * a), sq (a * c)]
          simp only [mul_assoc]
  have hab_d : gDrazinInverse (a * b) = a * u ^ 2 * b :=
    gDrazinInverse_eq_of_cubic_relations h1' h2' h3' h1' h2' h3'
  have hac_d : gDrazinInverse (a * c) = a * u ^ 2 * c := gDrazinInverse_mul_comm c a
  have hstep1 : b * a * u ^ 2 * b * a = b * a * u := by
    calc b * a * u ^ 2 * b * a
        = b * a * (u ^ 4 * (c * a) ^ 2) * b * a := by rw [hu2_pow]
      _ = b * a * u ^ 4 * ((c * a) ^ 2 * (b * a)) := by simp only [mul_assoc]
      _ = b * a * u ^ 4 * (c * a) ^ 3 := by rw [hca2_ba]
      _ = b * a * (u ^ 4 * (c * a) ^ 3) := by simp only [mul_assoc]
      _ = b * a * u := by rw [hu4_ca3]
  have hstep2 : b * a * u ^ 3 * b * a = b * a * u ^ 2 := by
    calc b * a * u ^ 3 * b * a
        = b * a * (u ^ 5 * (c * a) ^ 2) * b * a := by rw [hu3_pow]
      _ = b * a * u ^ 5 * ((c * a) ^ 2 * (b * a)) := by simp only [mul_assoc]
      _ = b * a * u ^ 5 * (c * a) ^ 3 := by rw [hca2_ba]
      _ = b * a * (u ^ 5 * (c * a) ^ 3) := by simp only [mul_assoc]
      _ = b * a * u ^ 2 := by rw [hu5_ca3]
  have hlhs : gDrazinInverse (b * a) = b * a * u ^ 2 := by
    calc gDrazinInverse (b * a) = b * gDrazinInverse (a * b) ^ 2 * a :=
          gDrazinInverse_mul_comm a b
      _ = b * (a * u ^ 2 * b) ^ 2 * a := by rw [hab_d]
      _ = (b * a * u ^ 2 * b * a) * u ^ 2 * b * a := by rw [sq]; simp only [mul_assoc]
      _ = (b * a * u) * u ^ 2 * b * a := by rw [hstep1]
      _ = b * a * u ^ 3 * b * a := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; simp only [mul_assoc]
      _ = b * a * u ^ 2 := hstep2
  have hrhs : b * gDrazinInverse (a * c) ^ 2 * a = b * a * u ^ 2 := by
    calc b * gDrazinInverse (a * c) ^ 2 * a = b * (a * u ^ 2 * c) ^ 2 * a := by rw [hac_d]
      _ = b * a * (u ^ 2 * (c * a)) * (u ^ 2 * (c * a)) := by rw [sq]; simp only [mul_assoc]
      _ = b * a * u ^ 2 := by rw [hu2_ca, mul_assoc (b * a) u u, ← sq u]
  exact hlhs.trans hrhs.symm

/-- Generalized Cline's equivalence under $a b a = a c a$: $a c \in R^d$ if and only if
$b a \in R^d$. -/
theorem isGDrazinInvertible_iff_of_mul_eq {a b c : R} (h : a * b * a = a * c * a) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * a) := by
  have h1 : (a * c) ^ 2 * a = a * c * a * b * a := by
    calc (a * c) ^ 2 * a = a * c * (a * c * a) := by rw [sq]; simp only [mul_assoc]
      _ = a * c * (a * b * a) := by rw [← h]
      _ = a * c * a * b * a := by simp only [mul_assoc]
  have h2 : (a * c) ^ 2 * a = a * b * a * c * a := by
    calc (a * c) ^ 2 * a = (a * c * a) * c * a := by rw [sq]; simp only [mul_assoc]
      _ = (a * b * a) * c * a := by rw [← h]
  have h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2 := by
    calc (a * c) ^ 2 * a = a * c * a * b * a := h1
      _ = a * b * (a * b * a) := by rw [← h]; simp only [mul_assoc]
      _ = a * (b * a) ^ 2 := by rw [sq]; simp only [mul_assoc]
  exact isGDrazinInvertible_iff_of_three_elem_cubic h1 h2 h3

/-- Generalized Cline's formula under $a b a = a c a$: $(b a)^d = b ((a c)^d)^2 a$. -/
theorem gDrazinInverse_eq_of_mul_eq {a b c : R} (h : a * b * a = a * c * a) :
    gDrazinInverse (b * a) = b * gDrazinInverse (a * c) ^ 2 * a := by
  have h1 : (a * c) ^ 2 * a = a * c * a * b * a := by
    calc (a * c) ^ 2 * a = a * c * (a * c * a) := by rw [sq]; simp only [mul_assoc]
      _ = a * c * (a * b * a) := by rw [← h]
      _ = a * c * a * b * a := by simp only [mul_assoc]
  have h2 : (a * c) ^ 2 * a = a * b * a * c * a := by
    calc (a * c) ^ 2 * a = (a * c * a) * c * a := by rw [sq]; simp only [mul_assoc]
      _ = (a * b * a) * c * a := by rw [← h]
  have h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2 := by
    calc (a * c) ^ 2 * a = a * c * a * b * a := h1
      _ = a * b * (a * b * a) := by rw [← h]; simp only [mul_assoc]
      _ = a * (b * a) ^ 2 := by rw [sq]; simp only [mul_assoc]
  exact gDrazinInverse_eq_of_three_elem_cubic h1 h2 h3

private lemma cubic_of_two_step {x a b c d : R}
    (hb : b * a * c = b * d * b) (hx : x * a * c = x * d * b) :
    x * (a * c) ^ 2 = x * (a * c) * (d * b) ∧
    x * (a * c) ^ 2 = x * (d * b) * (a * c) ∧
    x * (a * c) ^ 2 = x * (d * b) ^ 2 := by
  have h_ac_db : x * (a * c) * (d * b) = x * (d * b) ^ 2 := by
    calc x * (a * c) * (d * b) = (x * a * c) * (d * b) := by simp only [mul_assoc]
      _ = (x * d * b) * (d * b) := by rw [hx]
      _ = x * (d * b) ^ 2 := by rw [sq]; simp only [mul_assoc]
  have h_db_ac : x * (d * b) * (a * c) = x * (d * b) ^ 2 := by
    calc x * (d * b) * (a * c) = x * d * (b * a * c) := by simp only [mul_assoc]
      _ = x * d * (b * d * b) := by rw [hb]
      _ = x * (d * b) ^ 2 := by rw [sq]; simp only [mul_assoc]
  have h_ac2 : x * (a * c) ^ 2 = x * (d * b) ^ 2 := by
    calc x * (a * c) ^ 2 = (x * a * c) * (a * c) := by rw [sq]; simp only [mul_assoc]
      _ = (x * d * b) * (a * c) := by rw [hx]
      _ = x * (d * b) * (a * c) := by simp only [mul_assoc]
      _ = x * (d * b) ^ 2 := h_db_ac
  exact ⟨h_ac2.trans h_ac_db.symm, h_ac2.trans h_db_ac.symm, h_ac2⟩

/-- Generalized Cline's equivalence under two-step relations: if $b a c = b d b$ and
$c a c = c d b$, then $a c \in R^d$ if and only if $b d \in R^d$. -/
theorem isGDrazinInvertible_iff_of_two_step_relations {a b c d : R}
    (hb : b * a * c = b * d * b) (hc : c * a * c = c * d * b) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * d) := by
  obtain ⟨hb1, hb2, hb3⟩ := cubic_of_two_step hb hb
  obtain ⟨hc1, hc2, hc3⟩ := cubic_of_two_step hb hc
  exact isGDrazinInvertible_iff_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3

/-- Generalized Cline's formula under two-step relations: if $b a c = b d b$ and
$c a c = c d b$, then $(b d)^d = b ((a c)^d)^2 d$. -/
theorem gDrazinInverse_eq_of_two_step_relations {a b c d : R}
    (hb : b * a * c = b * d * b) (hc : c * a * c = c * d * b) :
    gDrazinInverse (b * d) = b * gDrazinInverse (a * c) ^ 2 * d := by
  obtain ⟨hb1, hb2, hb3⟩ := cubic_of_two_step hb hb
  obtain ⟨hc1, hc2, hc3⟩ := cubic_of_two_step hb hc
  exact gDrazinInverse_eq_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3

end CubicGDrazin

/-! ### 3. Extensions in complex Banach algebras and algebraic Drazin rings -/

private lemma two_step_of_sq_relations {R : Type*} [Ring R] {a b c d : R}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    b * (a * c * a) * c = b * (d * b * d) * b ∧
    c * (a * c * a) * c = c * (d * b * d) * b ∧
    (a * c * a) * c = (a * c) ^ 2 ∧
    b * (d * b * d) = (b * d) ^ 2 := by
  refine ⟨?_, ?_, by rw [sq]; simp only [mul_assoc], by rw [sq]; simp only [mul_assoc]⟩
  · calc b * (a * c * a) * c = b * (a * c) ^ 2 := by rw [sq]; simp only [mul_assoc]
      _ = b * (d * b) ^ 2 := hb
      _ = b * (d * b * d) * b := by rw [sq]; simp only [mul_assoc]
  · calc c * (a * c * a) * c = c * (a * c) ^ 2 := by rw [sq]; simp only [mul_assoc]
      _ = c * (d * b) ^ 2 := hc
      _ = c * (d * b * d) * b := by rw [sq]; simp only [mul_assoc]

section BanachSqRelations

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Generalized Cline's equivalence in a complex Banach algebra under square relations: if
$b(ac)^2 = b(db)^2$ and $c(ac)^2 = c(db)^2$, then $a c \in A^d$ if and only if
$b d \in A^d$. -/
theorem isGDrazinInvertible_iff_of_sq_relations {a b c d : A}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * d) := by
  obtain ⟨hb', hc', hac2, hbd2⟩ := two_step_of_sq_relations hb hc
  calc IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible ((a * c) ^ 2) :=
        isGDrazinInvertible_sq_iff.symm
    _ ↔ IsGDrazinInvertible ((a * c * a) * c) := by rw [hac2]
    _ ↔ IsGDrazinInvertible (b * (d * b * d)) :=
        isGDrazinInvertible_iff_of_two_step_relations hb' hc'
    _ ↔ IsGDrazinInvertible ((b * d) ^ 2) := by rw [hbd2]
    _ ↔ IsGDrazinInvertible (b * d) := isGDrazinInvertible_sq_iff

/-- Generalized Cline's formula in a complex Banach algebra under square relations: if
$b(ac)^2 = b(db)^2$ and $c(ac)^2 = c(db)^2$, then $(b d)^d = b ((a c)^d)^2 d$. -/
theorem gDrazinInverse_eq_of_sq_relations {a b c d : A}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    gDrazinInverse (b * d) = b * gDrazinInverse (a * c) ^ 2 * d := by
  by_cases hac : IsGDrazinInvertible (a * c)
  · have hbd : IsGDrazinInvertible (b * d) := (isGDrazinInvertible_iff_of_sq_relations hb hc).mp hac
    obtain ⟨hb', hc', hac2, hbd2⟩ := two_step_of_sq_relations hb hc
    set h := gDrazinInverse (a * c)
    have hh4 : h ^ 4 = h ^ 5 * (a * c) := by
      simpa only [pow_one] using
        pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 4) 1
    have hh2 : h ^ 5 * (a * c) ^ 3 = h ^ 2 :=
      (pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 2) 3).symm
    have hsq_eq : gDrazinInverse ((b * d) ^ 2) = b * h ^ 4 * (d * b * d) := by
      calc gDrazinInverse ((b * d) ^ 2) = gDrazinInverse (b * (d * b * d)) := by rw [← hbd2]
        _ = b * gDrazinInverse ((a * c * a) * c) ^ 2 * (d * b * d) :=
            gDrazinInverse_eq_of_two_step_relations hb' hc'
        _ = b * gDrazinInverse ((a * c) ^ 2) ^ 2 * (d * b * d) := by rw [hac2]
        _ = b * (h ^ 2) ^ 2 * (d * b * d) := by rw [gDrazinInverse_sq_of_isGDrazinInvertible hac]
        _ = b * h ^ 4 * (d * b * d) := by rw [← pow_mul]
    calc gDrazinInverse (b * d) = gDrazinInverse ((b * d) ^ 2) * (b * d) :=
          gDrazinInverse_eq_gDrazinInverse_sq_mul_of_isGDrazinInvertible hbd
      _ = (b * h ^ 4 * (d * b * d)) * (b * d) := by rw [hsq_eq]
      _ = b * (h ^ 5 * (a * c)) * (d * b) ^ 2 * d := by rw [hh4, sq]; simp only [mul_assoc]
      _ = b * h ^ 5 * (a * (c * (d * b) ^ 2)) * d := by simp only [mul_assoc]
      _ = b * h ^ 5 * (a * (c * (a * c) ^ 2)) * d := by rw [← hc]
      _ = b * (h ^ 5 * (a * c) ^ 3) * d := by rw [pow_succ' (a * c) 2]; simp only [mul_assoc]
      _ = b * h ^ 2 * d := by rw [hh2]
  · have hbd : ¬ IsGDrazinInvertible (b * d) :=
      mt (isGDrazinInvertible_iff_of_sq_relations hb hc).mpr hac
    simp [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hac,
      gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hbd]

/-- Three-element generalized Cline's equivalence in a complex Banach algebra under
$a(ca)^2 = (ab)^2 a$: $a c \in A^d$ if and only if $b a \in A^d$. -/
theorem isGDrazinInvertible_iff_of_three_elem_sq_relation {a b c : A}
    (h : a * (c * a) ^ 2 = (a * b) ^ 2 * a) :
    IsGDrazinInvertible (a * c) ↔ IsGDrazinInvertible (b * a) := by
  have h' : a * (c * a) ^ 2 = a * (b * a) ^ 2 := by
    rw [h, sq, sq]; simp only [mul_assoc]
  exact (isGDrazinInvertible_mul_comm a c).trans
    ((isGDrazinInvertible_iff_of_sq_relations h' h').trans (isGDrazinInvertible_mul_comm a b))

/-- Intermediate three-element generalized Cline's formula in a complex Banach algebra under
$a(ca)^2 = (ab)^2 a$: $(b a)^d = b (a ((c a)^d)^2 b)^2 a$. -/
theorem gDrazinInverse_eq_of_three_elem_sq_relation_via_ab {a b c : A}
    (h : a * (c * a) ^ 2 = (a * b) ^ 2 * a) :
    gDrazinInverse (b * a) = b * (a * gDrazinInverse (c * a) ^ 2 * b) ^ 2 * a := by
  have h' : a * (c * a) ^ 2 = a * (b * a) ^ 2 := by
    rw [h, sq, sq]; simp only [mul_assoc]
  rw [gDrazinInverse_mul_comm a b, gDrazinInverse_eq_of_sq_relations h' h']

private lemma eq_zero_of_isQuasinilpotent_decay {B : Type*} [NormedRing B] {z q m : B}
    (hq : IsQuasinilpotent q) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ k : ℕ, ‖z‖ ≤ C₀ * (‖m‖ + 1) ^ (k + 1) * ‖q ^ (k + 1)‖) : z = 0 := by
  have hm1 : 0 < ‖m‖ + 1 := by positivity
  let r : ℝ := (2 * (‖m‖ + 1))⁻¹
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt q (r := r)
    (by rw [isQuasinilpotent_iff.mp hq]; dsimp [r]; positivity)
  have hr_mul : r * (‖m‖ + 1) = (2⁻¹ : ℝ) := by dsimp [r]; field_simp [hm1.ne']
  have htend : Filter.Tendsto (fun k : ℕ ↦ (C₀ * C * 2⁻¹) * (2⁻¹ : ℝ) ^ k) Filter.atTop (nhds 0) :=
    by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (C₀ * C * 2⁻¹)
  refine norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htend))
  calc ‖z‖ ≤ C₀ * (‖m‖ + 1) ^ (k + 1) * ‖q ^ (k + 1)‖ := hbound k
    _ ≤ C₀ * (‖m‖ + 1) ^ (k + 1) * (C * r ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (hC (k + 1)) (by positivity)
    _ = (C₀ * C) * (r * (‖m‖ + 1)) ^ (k + 1) := by rw [mul_pow]; ring
    _ = (C₀ * C * 2⁻¹) * (2⁻¹ : ℝ) ^ k := by rw [hr_mul, pow_succ']; ring

/-- Three-element generalized Cline's formula in a complex Banach algebra under
$a(ca)^2 = (ab)^2 a$: $(b a)^d = b ((a c)^d)^2 a$. -/
theorem gDrazinInverse_eq_of_three_elem_sq_relation {a b c : A}
    (h : a * (c * a) ^ 2 = (a * b) ^ 2 * a) :
    gDrazinInverse (b * a) = b * gDrazinInverse (a * c) ^ 2 * a := by
  have h' : a * (c * a) ^ 2 = a * (b * a) ^ 2 := by
    rw [h, sq, sq]; simp only [mul_assoc]
  set x := c * a
  set y := b * a
  by_cases hac : IsGDrazinInvertible (a * c)
  · have hca : IsGDrazinInvertible x := (isGDrazinInvertible_mul_comm a c).mp hac
    have hba : IsGDrazinInvertible y := (isGDrazinInvertible_iff_of_three_elem_sq_relation h).mp hac
    set u := gDrazinInverse x
    set w := gDrazinInverse y
    set p := gDrazinSpectralIdempotent x
    set q := gDrazinSpectralIdempotent y
    have hxy2 : y * x ^ 2 = y ^ 3 := by
      have hyx2 : y * x ^ 2 = b * (a * (c * a) ^ 2) := by dsimp [x, y]; simp only [mul_assoc]
      calc y * x ^ 2 = b * (a * (b * a) ^ 2) := by rw [hyx2, h']
        _ = y ^ 3 := by rw [pow_succ' y 2]; dsimp [y]; simp only [mul_assoc]
    have hpow_step : ∀ k : ℕ, y * x ^ (2 * k + 2) = y ^ (2 * k + 3) := by
      intro k
      induction k with
      | zero => simpa using hxy2
      | succ k ih =>
        calc y * x ^ (2 * (k + 1) + 2)
            = (y * x ^ (2 * k + 2)) * x ^ 2 := by
              rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add, ← mul_assoc]
          _ = y ^ (2 * k + 2) * (y * x ^ 2) := by
              rw [ih, pow_succ y (2 * k + 2), mul_assoc]
          _ = y ^ (2 * (k + 1) + 3) := by
              rw [hxy2, ← pow_add, show 2 * k + 2 + 3 = 2 * (k + 1) + 3 by omega]
    have hwx_eq : w * p = 0 := by
      let qx := gDrazinSpectralIdempotent x * x
      have hqx_qnil : IsQuasinilpotent qx :=
        isRingQuasinilpotent_iff_isQuasinilpotent.mp
          hca.isRingQuasinilpotent_gDrazinSpectralIdempotent_mul
      have hqx2_qnil : IsQuasinilpotent (qx ^ 2) := hqx_qnil.pow (by decide : 2 ≠ 0)
      have hqx_pow : ∀ n : ℕ, 1 ≤ n → x ^ n * p = qx ^ n := by
        intro n hn
        have hcp : Commute x p := commute_gDrazinSpectralIdempotent x
        calc x ^ n * p = x ^ n * p ^ n := by
              rw [(isIdempotentElem_gDrazinSpectralIdempotent x).pow_eq
                (Nat.one_le_iff_ne_zero.mp hn)]
          _ = (x * p) ^ n := (hcp.mul_pow n).symm
          _ = qx ^ n := by dsimp [qx]; rw [hcp.eq]
      refine eq_zero_of_isQuasinilpotent_decay hqx2_qnil ‖w ^ 2 * y‖ (norm_nonneg _)
        (m := w ^ 2) fun k ↦ ?_
      have hw_abs : w = w ^ (2 * (k + 1) + 2) * y ^ (2 * (k + 1) + 1) :=
        eq_pow_succ_mul_pow_gDrazinInverse y (2 * (k + 1) + 1)
      have hid : w * p = (w ^ 2) ^ (k + 1) * (w ^ 2 * y) * (qx ^ 2) ^ (k + 1) := by
        calc w * p = (w ^ (2 * (k + 1) + 2) * y ^ (2 * k + 3)) * p := by
              simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using congrArg (· * p) hw_abs
          _ = w ^ (2 * (k + 1) + 2) * (y * x ^ (2 * k + 2)) * p := by rw [← hpow_step k]
          _ = (w ^ 2) ^ (k + 1) * (w ^ 2 * y) * (x ^ (2 * k + 2) * p) := by
              rw [pow_add w (2 * (k + 1)) 2, ← pow_mul]; simp only [mul_assoc]
          _ = (w ^ 2) ^ (k + 1) * (w ^ 2 * y) * (qx ^ 2) ^ (k + 1) := by
              rw [hqx_pow (2 * k + 2) (by omega), show 2 * k + 2 = 2 * (k + 1) by omega,
                pow_mul qx 2 (k + 1)]
      have hb : ‖(w ^ 2) ^ (k + 1)‖ ≤ (‖w ^ 2‖ + 1) ^ (k + 1) :=
        (norm_pow_le' (w ^ 2) (Nat.succ_pos k)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k + 1))
      calc ‖w * p‖ = ‖(w ^ 2) ^ (k + 1) * (w ^ 2 * y) * (qx ^ 2) ^ (k + 1)‖ := by rw [hid]
        _ ≤ ‖(w ^ 2) ^ (k + 1)‖ * ‖w ^ 2 * y‖ * ‖(qx ^ 2) ^ (k + 1)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (‖w ^ 2‖ + 1) ^ (k + 1) * ‖w ^ 2 * y‖ * ‖(qx ^ 2) ^ (k + 1)‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) le_rfl
              (norm_nonneg _) (by positivity)
        _ = ‖w ^ 2 * y‖ * (‖w ^ 2‖ + 1) ^ (k + 1) * ‖(qx ^ 2) ^ (k + 1)‖ := by ring
    have hqy_eq : q * y * u ^ 2 = 0 := by
      let qy := y * q
      have hqy_qnil : IsQuasinilpotent qy :=
        isRingQuasinilpotent_iff_isQuasinilpotent.mp
          hba.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent
      have hqy2_qnil : IsQuasinilpotent (qy ^ 2) := hqy_qnil.pow (by decide : 2 ≠ 0)
      have hqy_pow : ∀ n : ℕ, 1 ≤ n → q * y ^ n = qy ^ n := by
        intro n hn
        have hcyq : Commute y q := commute_gDrazinSpectralIdempotent y
        calc q * y ^ n = y ^ n * q := (hcyq.pow_left n).symm.eq
          _ = y ^ n * q ^ n := by
              rw [(isIdempotentElem_gDrazinSpectralIdempotent y).pow_eq
                (Nat.one_le_iff_ne_zero.mp hn)]
          _ = qy ^ n := (hcyq.mul_pow n).symm
      refine eq_zero_of_isQuasinilpotent_decay hqy2_qnil ‖qy * u ^ 2‖ (norm_nonneg _)
        (m := u ^ 2) fun k ↦ ?_
      have hu_abs : u ^ 2 = x ^ (2 * k + 2) * u ^ (2 * k + 4) := by
        have hraw := pow_gDrazinInverse_eq_mul_pow_pow_add x (by decide : 1 ≤ 2) (2 * k + 2)
        simpa only [show 2 + (2 * k + 2) = 2 * k + 4 by omega] using hraw
      have hid : q * y * u ^ 2 = (qy ^ 2) ^ (k + 1) * (qy * u ^ 2) * (u ^ 2) ^ (k + 1) := by
        have hqpow : q * y ^ (2 * k + 3) = (qy ^ 2) ^ (k + 1) * qy := by
          rw [hqy_pow (2 * k + 3) (by omega), show 2 * k + 3 = 2 * (k + 1) + 1 by omega,
            pow_succ qy (2 * (k + 1)), pow_mul qy 2 (k + 1)]
        calc q * y * u ^ 2 = q * (y * x ^ (2 * k + 2)) * u ^ (2 * k + 4) := by
              rw [hu_abs]; simp only [mul_assoc]
          _ = (q * y ^ (2 * k + 3)) * u ^ (2 * k + 4) := by rw [hpow_step k]
          _ = (qy ^ 2) ^ (k + 1) * (qy * u ^ 2) * (u ^ 2) ^ (k + 1) := by
              rw [hqpow, show 2 * k + 4 = 2 + 2 * (k + 1) by omega, pow_add u 2 (2 * (k + 1)),
                pow_mul u 2 (k + 1)]
              simp only [mul_assoc]
      have hb : ‖(u ^ 2) ^ (k + 1)‖ ≤ (‖u ^ 2‖ + 1) ^ (k + 1) :=
        (norm_pow_le' (u ^ 2) (Nat.succ_pos k)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k + 1))
      calc ‖q * y * u ^ 2‖ = ‖(qy ^ 2) ^ (k + 1) * (qy * u ^ 2) * (u ^ 2) ^ (k + 1)‖ := by rw [hid]
        _ ≤ ‖(qy ^ 2) ^ (k + 1)‖ * ‖qy * u ^ 2‖ * ‖(u ^ 2) ^ (k + 1)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖(qy ^ 2) ^ (k + 1)‖ * ‖qy * u ^ 2‖ * (‖u ^ 2‖ + 1) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ‖qy * u ^ 2‖ * (‖u ^ 2‖ + 1) ^ (k + 1) * ‖(qy ^ 2) ^ (k + 1)‖ := by ring
    have hwyu : w = y * u ^ 2 := by
      have hw1 : w = w ^ 2 * y := by
        simpa only [pow_one] using eq_pow_succ_mul_pow_gDrazinInverse y 1
      have hwy : w * y = w ^ 2 * y ^ 2 :=
        (commute_gDrazinInverse y).symm.eq.trans
          (pow_gDrazinInverse_mul_pow y (by decide : 1 ≤ 2)).symm
      have hp1 : 1 - p = x ^ 2 * u ^ 2 := by
        rw [show p = 1 - x * u from gDrazinSpectralIdempotent_def x, sub_sub_cancel,
          (pow_mul_pow_gDrazinInverse x (by decide : 1 ≤ 2)).symm]
      have hq_yw : 1 - q = w * y := by
        rw [show q = 1 - y * w from gDrazinSpectralIdempotent_def y, sub_sub_cancel,
          (commute_gDrazinInverse y).eq]
      calc w = w - w * p := by rw [hwx_eq, sub_zero]
        _ = w * (1 - p) := by rw [mul_sub, mul_one]
        _ = (w ^ 2 * y) * (x ^ 2 * u ^ 2) := by rw [hp1, ← hw1]
        _ = (w ^ 2 * (y * x ^ 2)) * u ^ 2 := by simp only [mul_assoc]
        _ = (w ^ 2 * y ^ 2) * (y * u ^ 2) := by
            rw [hxy2, pow_succ y 2]; simp only [mul_assoc]
        _ = y * u ^ 2 - q * y * u ^ 2 := by
            rw [← hwy, ← hq_yw, sub_mul, one_mul]; simp only [mul_assoc]
        _ = y * u ^ 2 := by rw [hqy_eq, sub_zero]
    have hac_d : gDrazinInverse (a * c) = a * u ^ 2 * c := gDrazinInverse_mul_comm c a
    have hu2_ca : u ^ 2 * x = u := by
      dsimp [u, x]
      simpa only [pow_one] using (eq_pow_succ_mul_pow_gDrazinInverse (c * a) 1).symm
    calc w = b * a * u ^ 2 := hwyu
      _ = b * a * ((u ^ 2 * x) * (u ^ 2 * x)) := by rw [hu2_ca, ← sq u]
      _ = b * (a * u ^ 2 * c) ^ 2 * a := by
          dsimp [x]; rw [sq (a * u ^ 2 * c)]; simp only [mul_assoc]
      _ = b * gDrazinInverse (a * c) ^ 2 * a := by rw [← hac_d]
  · have hba : ¬ IsGDrazinInvertible (b * a) :=
      mt (isGDrazinInvertible_iff_of_three_elem_sq_relation h).mpr hac
    rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hba,
      gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hac, zero_pow (by decide),
      mul_zero, zero_mul]

end BanachSqRelations

section DrazinSqRelations

variable {R : Type*} [Ring R]

private lemma drazin_forward_of_sq_relations {a b c d : R}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hac : IsDrazinInvertible (a * c)) :
    IsDrazinInvertible (b * d) ∧ drazinInverse (b * d) = b * drazinInverse (a * c) ^ 2 * d := by
  obtain ⟨hb', hc', hac2, hbd2⟩ := two_step_of_sq_relations hb hc
  have hac_gd : IsGDrazinInvertible (a * c) := isGDrazinInvertible_of_isDrazinInvertible hac
  have h_eq : drazinInverse (a * c) = gDrazinInverse (a * c) :=
    (gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible hac).symm
  set h := gDrazinInverse (a * c)
  set e := b * h ^ 2 * d
  set E := b * h ^ 4 * (d * b * d)
  have hE_gd : IsGDrazinInverseOf ((b * d) ^ 2) E := by
    have hac2_gd : IsGDrazinInvertible ((a * c * a) * c) := by
      rw [hac2]; exact isGDrazinInvertible_of_isDrazinInvertible (hac.pow 2)
    have hE_eq : E = b * gDrazinInverse ((a * c * a) * c) ^ 2 * (d * b * d) := by
      rw [hac2, gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible (hac.pow 2),
        drazinInverse_pow, h_eq, ← pow_mul]
    obtain ⟨hb1, hb2, hb3⟩ := cubic_of_two_step hb' hb'
    obtain ⟨hc1, hc2, hc3⟩ := cubic_of_two_step hb' hc'
    have hgd := isGDrazinInverseOf_of_cubic_relations hb1 hb2 hb3 hc1 hc3 hc2 hac2_gd
    rwa [← hE_eq, hbd2] at hgd
  have hE_comm_bd : Commute E (b * d) :=
    hE_gd.commute_of_commute ((Commute.refl (b * d)).pow_right 2)
  have hh4 : h ^ 4 = h ^ 5 * (a * c) := by
    simpa only [pow_one] using
      pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 4) 1
  have hh2 : h ^ 5 * (a * c) ^ 3 = h ^ 2 :=
    (pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 2) 3).symm
  have he_eq : e = E * (b * d) := by
    symm
    calc E * (b * d) = (b * h ^ 4 * (d * b * d)) * (b * d) := rfl
      _ = b * (h ^ 5 * (a * c)) * (d * b) ^ 2 * d := by rw [hh4, sq]; simp only [mul_assoc]
      _ = b * h ^ 5 * (a * (c * (d * b) ^ 2)) * d := by simp only [mul_assoc]
      _ = b * h ^ 5 * (a * (c * (a * c) ^ 2)) * d := by rw [← hc]
      _ = b * (h ^ 5 * (a * c) ^ 3) * d := by rw [pow_succ' (a * c) 2]; simp only [mul_assoc]
      _ = e := by rw [hh2]
  have hce : Commute (b * d) e := by
    rw [he_eq]
    exact hE_comm_bd.symm.mul_right (Commute.refl (b * d))
  have hebe : e * (b * d) * e = e := by
    calc e * (b * d) * e = (E * (b * d)) * (b * d) * (E * (b * d)) := by rw [he_eq]
      _ = (E * (b * d) ^ 2 * E) * (b * d) := by rw [sq]; simp only [mul_assoc]
      _ = e := by rw [hE_gd.mul_self_eq, ← he_eq]
  have hch : Commute (a * c) h := commute_gDrazinInverse (a * c)
  have hdef_bpd : b * d - (b * d) ^ 2 * e = b * (1 - a * c * h) * d := by
    have hterm : (b * d) ^ 2 * e = b * (a * c * h) * d := by
      calc (b * d) ^ 2 * e = (b * (d * b) ^ 2) * h ^ 2 * d := by
            dsimp [e]; rw [sq (b * d), sq (d * b)]; simp only [mul_assoc]
        _ = (b * (a * c) ^ 2) * h ^ 2 * d := by rw [← hb]
        _ = b * ((a * c) ^ 2 * h ^ 2) * d := by simp only [mul_assoc]
        _ = b * (a * c * h) * d := by rw [pow_mul_pow_gDrazinInverse (a * c) (by decide : 1 ≤ 2)]
    rw [hterm, mul_sub, mul_one, sub_mul]
  set ac := a * c
  set bd := b * d
  set p := 1 - ac * h
  set q := ac - ac ^ 2 * h
  set p' := 1 - bd * e
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent (a * c)).eq
  have hp_sq : p ^ 2 = p := by rw [sq, hp_idem]
  have hp_cube : p ^ 3 = p := by rw [pow_succ', hp_sq, hp_idem]
  have hcp : Commute ac p :=
    (Commute.one_right ac).sub_right ((Commute.refl ac).mul_right hch)
  have hq_eq : q = ac * p := by
    dsimp [q, p]; rw [mul_sub, mul_one, sq, mul_assoc]
  have hq_ac2 : q * ac ^ 2 = q ^ 3 := by
    calc q * ac ^ 2 = (ac * p) * ac ^ 2 := by rw [hq_eq]
      _ = (p * ac) * ac ^ 2 := by rw [hcp.eq]
      _ = p * (ac * ac ^ 2) := by simp only [mul_assoc]
      _ = p * ac ^ 3 := by rw [← pow_succ']
      _ = ac ^ 3 * p := (hcp.pow_left 3).symm.eq
      _ = ac ^ 3 * p ^ 3 := by rw [hp_cube]
      _ = (ac * p) ^ 3 := (hcp.mul_pow 3).symm
      _ = q ^ 3 := by rw [← hq_eq]
  have hcp' : Commute bd p' :=
    (Commute.one_right bd).sub_right ((Commute.refl bd).mul_right hce)
  have hp'_idem : p' * p' = p' := (isIdempotentElem_mul_of_mul_self hebe).one_sub
  have hdef_bd : bd - bd ^ 2 * e = bd * p' := by
    dsimp [p']; rw [mul_sub, mul_one, sq, mul_assoc]
  have hh_db2 : h * (d * b) ^ 2 = ac ^ 2 * h := by
    have hh1 : h = h ^ 3 * ac ^ 2 := by
      have hraw : gDrazinInverse (a * c) ^ 3 * (a * c) ^ 2 = gDrazinInverse (a * c) := by
        simpa only [pow_one] using
          (pow_gDrazinInverse_eq_pow_add_mul_pow (a * c) (by decide : 1 ≤ 1) 2).symm
      dsimp [h, ac]; exact hraw.symm
    have hac_db2 : ac * (d * b) ^ 2 = ac ^ 3 := by
      calc ac * (d * b) ^ 2 = a * (c * (d * b) ^ 2) := by dsimp [ac]; simp only [mul_assoc]
        _ = a * (c * ac ^ 2) := by dsimp [ac]; rw [← hc]
        _ = ac ^ 3 := by dsimp [ac]; rw [← mul_assoc a c, ← pow_succ' (a * c) 2]
    calc h * (d * b) ^ 2 = (h ^ 3 * ac ^ 2) * (d * b) ^ 2 := congrArg (· * (d * b) ^ 2) hh1
      _ = h ^ 3 * ac * (ac * (d * b) ^ 2) := by rw [sq ac]; simp only [mul_assoc]
      _ = h ^ 3 * ac * ac ^ 3 := by rw [hac_db2]
      _ = (h ^ 3 * ac ^ 2) * ac ^ 2 := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add ac 1 2, pow_one,
            ← mul_assoc (h ^ 3 * ac) ac (ac ^ 2), mul_assoc (h ^ 3) ac ac, ← sq ac]
      _ = h * ac ^ 2 := by rw [← hh1]
      _ = ac ^ 2 * h := (hch.pow_left 2).symm.eq
  have h_step0 : (b * p * d) * bd ^ 2 = b * q * ac * d := by
    have hq_ac : q * ac = ac ^ 2 - ac * (ac ^ 2 * h) := by
      dsimp [q]
      rw [sub_mul, sq ac, mul_assoc (ac * ac) h ac, hch.symm.eq]
      simp only [mul_assoc]
    calc (b * p * d) * bd ^ 2
        = b * (d * b) ^ 2 * d - b * ac * (h * (d * b) ^ 2) * d := by
            dsimp [p, bd]; rw [sq, sq]; noncomm_ring
      _ = b * ac ^ 2 * d - b * ac * (ac ^ 2 * h) * d := by
            dsimp [ac]; rw [← hb, hh_db2]
      _ = b * (ac ^ 2 - ac * (ac ^ 2 * h)) * d := by
            rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = b * q * ac * d := by
            rw [← hq_ac]; simp only [mul_assoc]
  have hp'_sq : p' ^ 2 = p' := by rw [sq, hp'_idem]
  have hp'_cube : p' ^ 3 = p' := by rw [pow_succ', hp'_sq, hp'_idem]
  have h_ind : ∀ n : ℕ, (bd * p') ^ (2 * n + 3) = b * q ^ (2 * n + 1) * ac * d := by
    intro n
    induction n with
    | zero =>
      calc (bd * p') ^ 3 = bd ^ 3 * p' ^ 3 := hcp'.mul_pow 3
        _ = (bd ^ 2 * bd) * p' := by
            rw [hp'_cube, show (3 : ℕ) = 2 + 1 from rfl, pow_succ bd 2]
        _ = bd ^ 2 * (bd * p') := by simp only [mul_assoc]
        _ = bd ^ 2 * (p' * bd) := by rw [hcp'.eq]
        _ = (bd * (bd * p')) * bd := by rw [sq bd]; simp only [mul_assoc]
        _ = (bd * (p' * bd)) * bd := by rw [hcp'.eq]
        _ = (bd * p') * bd ^ 2 := by rw [sq bd]; simp only [mul_assoc]
        _ = b * q * ac * d := by rw [← hdef_bd, hdef_bpd, h_step0]
        _ = b * q ^ 1 * ac * d := by rw [pow_one]
    | succ n ih =>
      have hexp : 2 * (n + 1) + 3 = (2 * n + 3) + 2 := by omega
      have hqexp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      set qn := q ^ (2 * n + 1)
      have h_mul_bd2 : (b * qn * ac * d) * bd ^ 2 = b * (qn * q ^ 2) * ac * d := by
        have h1 : (b * qn * ac * d) * bd ^ 2 = b * qn * a * (c * (d * b) ^ 2) * d := by
          dsimp [bd, ac]; rw [sq, sq]; simp only [mul_assoc]
        have h2 : b * qn * a * (c * ac ^ 2) * d = b * (qn * q ^ 2) * ac * d := by
          have h3 : a * (c * ac ^ 2) = ac ^ 3 := by
            dsimp [ac]; rw [← mul_assoc a c, ← pow_succ' (a * c) 2]
          have hqn_ac2 : qn * ac ^ 2 = qn * q ^ 2 := by
            calc qn * ac ^ 2 = (q ^ (2 * n) * q) * ac ^ 2 := by
                  dsimp [qn]; rw [pow_succ]
              _ = q ^ (2 * n) * (q * ac ^ 2) := by simp only [mul_assoc]
              _ = q ^ (2 * n) * q ^ 3 := by rw [hq_ac2]
              _ = (q ^ (2 * n) * q) * q ^ 2 := by
                  rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; simp only [mul_assoc]
              _ = qn * q ^ 2 := by dsimp [qn]; rw [← pow_succ]
          calc b * qn * a * (c * ac ^ 2) * d
              = b * qn * (a * (c * ac ^ 2)) * d := by simp only [mul_assoc]
            _ = b * (qn * ac ^ 2) * ac * d := by
                rw [h3, pow_succ ac 2]; simp only [mul_assoc]
            _ = b * (qn * q ^ 2) * ac * d := by rw [hqn_ac2]
        calc (b * qn * ac * d) * bd ^ 2
            = b * qn * a * (c * (d * b) ^ 2) * d := h1
          _ = b * qn * a * (c * ac ^ 2) * d := by dsimp [ac]; rw [← hc]
          _ = b * (qn * q ^ 2) * ac * d := h2
      have h_absorb_p' : (b * qn * ac * d) * p' = b * qn * ac * d := by
        have hp'_idem_elem : IsIdempotentElem p' := hp'_idem
        have hp'_pow : p' ^ (2 * n + 3) * p' = p' ^ (2 * n + 3) := by
          rw [← pow_succ, hp'_idem_elem.pow_succ_eq, hp'_idem_elem.pow_succ_eq]
        calc (b * qn * ac * d) * p' = (bd * p') ^ (2 * n + 3) * p' := by rw [← ih]
          _ = bd ^ (2 * n + 3) * (p' ^ (2 * n + 3) * p') := by
              rw [hcp'.mul_pow (2 * n + 3), mul_assoc]
          _ = (bd * p') ^ (2 * n + 3) := by rw [hp'_pow, ← hcp'.mul_pow (2 * n + 3)]
          _ = b * qn * ac * d := ih
      calc (bd * p') ^ (2 * (n + 1) + 3)
          = (bd * p') ^ (2 * n + 3) * (bd * p') ^ 2 := by rw [hexp, pow_add]
        _ = (b * qn * ac * d) * (bd ^ 2 * p' ^ 2) := by rw [ih, hcp'.mul_pow 2]
        _ = ((b * qn * ac * d) * (bd ^ 2 * p')) * p' := by rw [sq p']; simp only [mul_assoc]
        _ = ((b * qn * ac * d) * (p' * bd ^ 2)) * p' := by rw [(hcp'.pow_left 2).eq]
        _ = (((b * qn * ac * d) * p') * bd ^ 2) * p' := by simp only [mul_assoc]
        _ = ((b * qn * ac * d) * bd ^ 2) * p' := by rw [h_absorb_p']
        _ = (b * (qn * q ^ 2) * ac * d) * p' := by rw [h_mul_bd2]
        _ = (b * (q ^ 2 * qn) * ac * d) * p' := by
            rw [((Commute.refl q).pow_pow (2 * n + 1) 2).eq]
        _ = ((b * qn * ac * d) * p') * bd ^ 2 := by
            rw [← ((Commute.refl q).pow_pow (2 * n + 1) 2).eq, ← h_mul_bd2,
              mul_assoc (b * qn * ac * d) (bd ^ 2) p', (hcp'.pow_left 2).eq, ← mul_assoc]
        _ = b * (qn * q ^ 2) * ac * d := by rw [h_absorb_p', h_mul_bd2]
        _ = b * q ^ (2 * (n + 1) + 1) * ac * d := by
            dsimp [qn]; rw [hqexp, pow_add q (2 * n + 1) 2]
  obtain ⟨N, hN⟩ := hac.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul
  rw [h_eq] at hN
  have hqN : q ^ (2 * N + 1) = 0 := by
    rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add, hN, zero_mul]
  have hnil : IsNilpotent (b * d - (b * d) ^ 2 * e) :=
    ⟨2 * N + 3, by rw [hdef_bd, h_ind N, hqN, mul_zero, zero_mul, zero_mul]⟩
  have hbd_d : IsDrazinInvertible (b * d) :=
    isDrazinInvertible_iff_exists_isNilpotent.mpr ⟨e, hce, hebe, hnil⟩
  have hidx := (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (by omega : 1 ≤ 2 * N + 3)).mpr
    ⟨hce, hebe, by rw [hdef_bd, h_ind N, hqN, mul_zero, zero_mul, zero_mul]⟩
  exact ⟨hbd_d, hidx.eq_drazinInverse.symm.trans (by dsimp [e]; rw [h_eq])⟩

/-- Generalized Cline's equivalence for algebraic Drazin invertibility in a ring under square
relations: if $b(ac)^2 = b(db)^2$ and $c(ac)^2 = c(db)^2$, then $a c \in R^D$ if and only if
$b d \in R^D$. -/
theorem isDrazinInvertible_iff_of_sq_relations {a b c d : R}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsDrazinInvertible (a * c) ↔ IsDrazinInvertible (b * d) := by
  refine ⟨fun hac ↦ (drazin_forward_of_sq_relations hb hc hac).1, fun hbd ↦ ?_⟩
  have hdb : IsDrazinInvertible (d * b) := (drazin_forward_of_sq_relations rfl rfl hbd).1
  have hca : IsDrazinInvertible (c * a) :=
    (drazin_forward_of_sq_relations hc.symm hb.symm hdb).1
  exact (drazin_forward_of_sq_relations rfl rfl hca).1

/-- Generalized Cline's formula for algebraic Drazin inverses in a ring under square relations:
if $b(ac)^2 = b(db)^2$ and $c(ac)^2 = c(db)^2$, then $(b d)^D = b ((a c)^D)^2 d$. -/
theorem drazinInverse_eq_of_sq_relations {a b c d : R}
    (hb : b * (a * c) ^ 2 = b * (d * b) ^ 2) (hc : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    drazinInverse (b * d) = b * drazinInverse (a * c) ^ 2 * d := by
  by_cases hac : IsDrazinInvertible (a * c)
  · exact (drazin_forward_of_sq_relations hb hc hac).2
  · have hbd : ¬ IsDrazinInvertible (b * d) :=
      mt (isDrazinInvertible_iff_of_sq_relations hb hc).mpr hac
    simp [drazinInverse_eq_zero_of_not_isDrazinInvertible hac,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hbd]

end DrazinSqRelations

/-! ### 4. Concrete complex matrix witnesses -/

section MatrixWitnesses

/-- First matrix $a = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{C})$ from the
printed $2 \times 2$ example. -/
noncomputable def example34PrintedA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Second matrix $b = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{C})$ from the
printed $2 \times 2$ example. -/
noncomputable def example34PrintedB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Third matrix $c = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in M_2(\mathbb{C})$ from the
printed $2 \times 2$ example. -/
noncomputable def example34PrintedC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∨ j = 0 then 1 else 0

/-- For the printed matrices `(example34PrintedA, example34PrintedB, example34PrintedC)`, the
three-element square relation $a (c a)^2 = (a b)^2 a$ fails because the left-hand side equals
$E_{01}$ while the right-hand side vanishes. -/
theorem example34Printed_three_elem_sq_ne :
    example34PrintedA * (example34PrintedC * example34PrintedA) ^ 2 ≠
      (example34PrintedA * example34PrintedB) ^ 2 * example34PrintedA := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1
  simp [example34PrintedA, example34PrintedB, example34PrintedC, sq, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

/-- For the printed matrices, $a c a \ne a b a$. -/
theorem example34Printed_mul_middle_ne :
    example34PrintedA * example34PrintedC * example34PrintedA ≠
      example34PrintedA * example34PrintedB * example34PrintedA := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1
  simp [example34PrintedA, example34PrintedB, example34PrintedC, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

/-- For the printed matrices, $a c = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ is idempotent
and hence has Drazin inverse $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. -/
theorem example34Printed_drazinInverse_mul_left :
    drazinInverse (example34PrintedA * example34PrintedC) =
      Matrix.of (fun i _ : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
  have heq : example34PrintedA * example34PrintedC =
      Matrix.of (fun i _ : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34PrintedA, example34PrintedC, Matrix.mul_apply]
  have hidem : IsIdempotentElem (example34PrintedA * example34PrintedC) := by
    rw [heq, IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hidem.drazinInverse_eq_self, heq]

/-- For the printed matrices, $b a = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is nilpotent
and hence has Drazin inverse $0$. -/
theorem example34Printed_drazinInverse_mul_right :
    drazinInverse (example34PrintedB * example34PrintedA) = 0 := by
  have hnil : IsNilpotent (example34PrintedB * example34PrintedA) := by
    refine ⟨2, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34PrintedA, example34PrintedB, sq, Matrix.mul_apply, Fin.sum_univ_two]
  exact drazinInverse_of_isNilpotent hnil

/-- First matrix $a = E_{01} \in M_2(\mathbb{C})$ in the corrected $2 \times 2$ separation
witness. -/
noncomputable def example34WitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Second matrix $b = E_{10} \in M_2(\mathbb{C})$ in the corrected $2 \times 2$ separation
witness. -/
noncomputable def example34WitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Third matrix $c = E_{00} - E_{10} \in M_2(\mathbb{C})$ in the corrected $2 \times 2$ separation
witness. -/
noncomputable def example34WitnessC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0

/-- The corrected $2 \times 2$ witness satisfies $a (c a)^2 = (a b)^2 a$. -/
theorem example34Witness_three_elem_sq_eq :
    example34WitnessA * (example34WitnessC * example34WitnessA) ^ 2 =
      (example34WitnessA * example34WitnessB) ^ 2 * example34WitnessA := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example34WitnessA, example34WitnessB, example34WitnessC, sq, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The corrected $2 \times 2$ witness separates the square relation from $a c a = a b a$
($a c a = -E_{01} \ne E_{01} = a b a$). -/
theorem example34Witness_mul_middle_ne :
    example34WitnessA * example34WitnessC * example34WitnessA ≠
      example34WitnessA * example34WitnessB * example34WitnessA := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1
  simp [example34WitnessA, example34WitnessB, example34WitnessC, Matrix.mul_apply,
    Fin.sum_univ_two] at h01; norm_num at h01

/-- In the corrected $2 \times 2$ witness, $b a = E_{11}$ is idempotent, so $(b a)^D = E_{11}$. -/
theorem example34Witness_drazinInverse_mul_right :
    drazinInverse (example34WitnessB * example34WitnessA) =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0) := by
  have heq : example34WitnessB * example34WitnessA =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34WitnessA, example34WitnessB, Matrix.mul_apply]
  have hidem : IsIdempotentElem (example34WitnessB * example34WitnessA) := by
    rw [heq, IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hidem.drazinInverse_eq_self, heq]

/-- In the corrected $2 \times 2$ witness, $a c = -E_{00}$ is Drazin invertible with
$(a c)^D = -E_{00}$. -/
theorem example34Witness_drazinInverse_mul_left :
    drazinInverse (example34WitnessA * example34WitnessC) =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (-1 : ℂ) else 0) := by
  let x : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (-1 : ℂ) else 0
  have hx : IsDrazinInverseOf (example34WitnessA * example34WitnessC) x 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, example34WitnessA, example34WitnessC, Matrix.mul_apply, Fin.sum_univ_two])
  exact hx.eq_drazinInverse.symm

/-- First matrix $a = E_{00} + E_{01} \in M_2(\mathbb{C})$ of the non-zero g-Drazin witness. -/
noncomputable def witnessNonzeroA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Second matrix $b = E_{00} \in M_2(\mathbb{C})$ of the non-zero g-Drazin witness. -/
noncomputable def witnessNonzeroB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Third matrix $c = E_{00} \in M_2(\mathbb{C})$ of the non-zero g-Drazin witness. -/
noncomputable def witnessNonzeroC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Fourth matrix $d = E_{00} + E_{01} \in M_2(\mathbb{C})$ of the non-zero g-Drazin witness. -/
noncomputable def witnessNonzeroD : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma witnessNonzero_cubic_relations :
    witnessNonzeroB * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroB * (witnessNonzeroA * witnessNonzeroC) * (witnessNonzeroD * witnessNonzeroB) ∧
    witnessNonzeroB * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroB * (witnessNonzeroD * witnessNonzeroB) * (witnessNonzeroA * witnessNonzeroC) ∧
    witnessNonzeroB * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroB * (witnessNonzeroD * witnessNonzeroB) ^ 2 ∧
    witnessNonzeroC * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroC * (witnessNonzeroA * witnessNonzeroC) * (witnessNonzeroD * witnessNonzeroB) ∧
    witnessNonzeroC * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroC * (witnessNonzeroD * witnessNonzeroB) * (witnessNonzeroA * witnessNonzeroC) ∧
    witnessNonzeroC * (witnessNonzeroA * witnessNonzeroC) ^ 2 =
      witnessNonzeroC * (witnessNonzeroD * witnessNonzeroB) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessNonzeroA, witnessNonzeroB, witnessNonzeroC, witnessNonzeroD, sq, Matrix.mul_apply,
      Fin.sum_univ_two])

private lemma witnessNonzero_mul_left_eq :
    witnessNonzeroA * witnessNonzeroC = witnessNonzeroB := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessNonzeroA, witnessNonzeroB, witnessNonzeroC, Matrix.mul_apply]

private lemma witnessNonzero_mul_left_idem :
    IsIdempotentElem (witnessNonzeroA * witnessNonzeroC) := by
  rw [witnessNonzero_mul_left_eq, IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessNonzeroB, Matrix.mul_apply]

/-- In the non-zero matrix witness, $a c = E_{00}$ is generalized Drazin invertible. -/
theorem witnessNonzero_isGDrazinInvertible_left :
    IsGDrazinInvertible (witnessNonzeroA * witnessNonzeroC) :=
  isIdempotentElem_isGDrazinInvertible witnessNonzero_mul_left_idem

/-- In the non-zero matrix witness, $b d = E_{00} + E_{01}$ is generalized Drazin invertible. -/
theorem witnessNonzero_isGDrazinInvertible_right :
    IsGDrazinInvertible (witnessNonzeroB * witnessNonzeroD) := by
  obtain ⟨hb1, hb2, hb3, hc1, hc2, hc3⟩ := witnessNonzero_cubic_relations
  exact (isGDrazinInvertible_iff_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3).mp
    witnessNonzero_isGDrazinInvertible_left

/-- In the non-zero matrix witness, $(a c)^d = E_{00} \ne 0$. -/
theorem witnessNonzero_gDrazinInverse_left_ne_zero :
    gDrazinInverse (witnessNonzeroA * witnessNonzeroC) ≠ 0 := by
  rw [isIdempotentElem_gDrazinInverse_eq_self witnessNonzero_mul_left_idem,
    witnessNonzero_mul_left_eq]
  intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [witnessNonzeroB] at h00

/-- In the non-zero matrix witness, $(b d)^d = E_{00} + E_{01} \ne 0$. -/
theorem witnessNonzero_gDrazinInverse_right_ne_zero :
    gDrazinInverse (witnessNonzeroB * witnessNonzeroD) ≠ 0 := by
  have hidem : IsIdempotentElem (witnessNonzeroB * witnessNonzeroD) := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessNonzeroB, witnessNonzeroD, Matrix.mul_apply]
  rw [isIdempotentElem_gDrazinInverse_eq_self hidem]
  intro h; have h00 := congr_fun (congr_fun h 0) 0
  simp [witnessNonzeroB, witnessNonzeroD, Matrix.mul_apply] at h00

/-- The non-zero matrix witness satisfies $(b d)^d = b ((a c)^d)^2 d$. -/
theorem witnessNonzero_gDrazinInverse_formula :
    gDrazinInverse (witnessNonzeroB * witnessNonzeroD) =
      witnessNonzeroB * gDrazinInverse (witnessNonzeroA * witnessNonzeroC) ^ 2 *
        witnessNonzeroD := by
  obtain ⟨hb1, hb2, hb3, hc1, hc2, hc3⟩ := witnessNonzero_cubic_relations
  exact gDrazinInverse_eq_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3

/-- First matrix $a = E_{01} \in M_3(\mathbb{C})$ for the Corollary 3.2 step witness. -/
noncomputable def cor32StepWitnessA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Second matrix $b = E_{10} + E_{12} \in M_3(\mathbb{C})$ for the Corollary 3.2 step witness. -/
noncomputable def cor32StepWitnessB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ (j = 0 ∨ j = 2) then 1 else 0

/-- Third matrix $c = E_{10} \in M_3(\mathbb{C})$ for the Corollary 3.2 step witness. -/
noncomputable def cor32StepWitnessC : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- The Corollary 3.2 step witness satisfies $a (c a)^2 = (a b)^2 a$. -/
theorem cor32StepWitness_sq_eq :
    cor32StepWitnessA * (cor32StepWitnessC * cor32StepWitnessA) ^ 2 =
      (cor32StepWitnessA * cor32StepWitnessB) ^ 2 * cor32StepWitnessA := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cor32StepWitnessA, cor32StepWitnessB, cor32StepWitnessC, sq, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- In the Corollary 3.2 step witness, $c a = E_{11}$ and $a b = E_{00} + E_{02}$ are idempotent,
so $(a b)^d = E_{00} + E_{02}$ has $(0, 2)$-entry $1$ while $a ((c a)^d)^2 c = E_{00}$ has
$(0, 2)$-entry $0$, refuting $(a b)^d = a ((c a)^d)^2 c$ in `main.tex` lines 249–250. -/
theorem cor32StepWitness_ab_gDrazinInverse_ne :
    gDrazinInverse (cor32StepWitnessA * cor32StepWitnessB) ≠
      cor32StepWitnessA * gDrazinInverse (cor32StepWitnessC * cor32StepWitnessA) ^ 2 *
        cor32StepWitnessC := by
  have hca_idem : IsIdempotentElem (cor32StepWitnessC * cor32StepWitnessA) := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cor32StepWitnessA, cor32StepWitnessC, Matrix.mul_apply, Fin.sum_univ_three]
  have hab_idem : IsIdempotentElem (cor32StepWitnessA * cor32StepWitnessB) := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cor32StepWitnessA, cor32StepWitnessB, Matrix.mul_apply, Fin.sum_univ_three]
  rw [isIdempotentElem_gDrazinInverse_eq_self hab_idem,
    isIdempotentElem_gDrazinInverse_eq_self hca_idem]
  intro h; have h02 := congr_fun (congr_fun h 0) 2
  simp [cor32StepWitnessA, cor32StepWitnessB, cor32StepWitnessC, sq, Matrix.mul_apply,
    Fin.sum_univ_three] at h02

end MatrixWitnesses

end Papers.arxiv_2110_00922
