module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "A short
   characterization of the Octonions", arXiv:2102.09800, https://arxiv.org/abs/2102.09800, DOI:
   https://doi.org/10.1080/00927872.2021.1943425. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_09800.Preliminaries
public import Papers.arxiv_2102_09800.TripleCommutativity

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Section 3: Zero-Divisor Theorems 1.1(a) and 1.3(a)

Formalization of Section 3 (Lemmas 3.1–3.3), Theorem 1.1(a), and Theorem 1.3(a) from Erwin
Kleinfeld and Yoav Segev, *A short characterization of the Octonions* (`arXiv:2102.09800`),
proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_09800.lem_3_1_1`, `Papers.arxiv_2102_09800.lem_3_1_2`,
  `Papers.arxiv_2102_09800.lem_3_1_3`: Lemma 3.1 on commutator–associator identities in
  alternative rings.
- `Papers.arxiv_2102_09800.lem_3_2`,
  `Papers.arxiv_2102_09800.lem_3_2_left_and_right`: Lemma 3.2 showing that elements outside
  the commutative center `NonAssocRing.commCenterSubring R` are not zero divisors under
  Hypothesis `(A)`.
- `Papers.arxiv_2102_09800.exists_comm_ne_zero_of_not_associative`,
  `Papers.arxiv_2102_09800.lem_3_3`,
  `Papers.arxiv_2102_09800.lem_3_3_left_and_right`: non-commutativity under Hypothesis `(B)` and
  Lemma 3.3 showing that nonzero elements of `NonAssocRing.commCenterSubring R` are not zero
  divisors under Hypotheses `(A)` and `(B)`.
- `Papers.arxiv_2102_09800.thm_1_1_a_isNotZeroDivisor`,
  `Papers.arxiv_2102_09800.thm_1_1_a`: Theorem 1.1(a) (`NoZeroDivisors R`).
- `Papers.arxiv_2102_09800.thm_1_3_a_nonUnital`,
  `Papers.arxiv_2102_09800.thm_1_3_a`,
  `Papers.arxiv_2102_09800.thm_1_3_a_unital`: Theorem 1.3(a) (`NoZeroDivisors R`).
- `Papers.arxiv_2102_09800.char_ne_two_iff_two_torsion_free`: equivalence of `2 R ≠ {0}` and
  absence of `2`-torsion under Hypotheses `(A)` and `(B)`.
-/

public section

namespace Papers.arxiv_2102_09800

open NonAssocRing

/-! ### 1. Lemma 3.1: Commutator–Associator Identities -/

section Lemma31

private lemma associator_sub_left {R : Type*} [NonUnitalNonAssocRing R] (x₁ x₂ y z : R) :
    associator (x₁ - x₂) y z = associator x₁ y z - associator x₂ y z := by
  rw [sub_eq_add_neg, TauCeti.associator_add_left,
    show associator (-x₂) y z = -associator x₂ y z by
      simp only [associator_apply, neg_mul]
      abel,
    ← sub_eq_add_neg]

private lemma associator_sub_right {R : Type*} [NonUnitalNonAssocRing R] (x y z₁ z₂ : R) :
    associator x y (z₁ - z₂) = associator x y z₁ - associator x y z₂ := by
  rw [sub_eq_add_neg, TauCeti.associator_add_right,
    show associator x y (-z₂) = -associator x y z₂ by
      simp only [associator_apply, mul_neg]
      abel,
    ← sub_eq_add_neg]

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Lemma 3.1(1)**: in any alternative ring `R`,
`assoc (comm x y) x t = assoc y x (comm x t)` for all `x, y, t ∈ R`. -/
theorem lem_3_1_1 (x y t : R) : assoc (comm x y) x t = assoc y x (comm x t) := by
  have h1 : associator (x * y) x t = associator y x (x * t) := by
    have hL : associator (x * y) x t = associator y x t * x := by
      rw [associator_swap_right (x * y) t x, associator_mul_left_self x y t,
        associator_swap_left x y t, neg_mul]
    rw [associator_swap_left x y (x * t), associator_mul_right_eq_mul_middle x y t,
      associator_swap_left (x * y) x t, neg_neg, hL]
  have h2 : associator (y * x) x t = associator y x (t * x) := by
    rw [associator_swap_right (y * x) t x, associator_mul_left_eq_mul_middle x y t,
      associator_swap_right y x (t * x), neg_neg]
  simp only [assoc_apply, comm_apply]
  rw [associator_sub_left, associator_sub_right, h1, h2]

/-- **Lemma 3.1(2)**: in any alternative ring `R`, `comm x y * x = comm x (y * x)` for all
`x, y ∈ R`. -/
theorem lem_3_1_2 (x y : R) : comm x y * x = comm x (y * x) := by
  simp only [comm_apply, sub_mul, IsFlexible.flexible x y]

/-- **Lemma 3.1(3)**: if Hypothesis `(A)` holds in an alternative ring `R` and `x * t = 0`, then
`comm x (y * x) * t = 0` for all `y ∈ R`. -/
theorem lem_3_1_3 (hA : HypA R) {x t : R} (hxt : x * t = 0) (y : R) :
    comm x (y * x) * t = 0 := by
  have hcomm_xt : comm x t = 0 := by
    by_contra hne
    have hsq_ne : comm x t * comm x t ≠ 0 := (hypA_iff.mp hA x t hne).mul_self_ne_zero
    have hcomm_eq : comm x t = -(t * x) := by
      simp only [comm_apply, hxt, zero_sub]
    have hx_mem : x ∈ NonUnitalSubring.closure ({t, x} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have ht_mem : t ∈ NonUnitalSubring.closure ({t, x} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hsq_zero : comm x t * comm x t = 0 := by
      calc comm x t * comm x t
          = (-(t * x)) * (-(t * x)) := by rw [hcomm_eq]
        _ = (t * x) * (t * x) := neg_mul_neg _ _
        _ = ((t * x) * t) * x :=
            (mul_assoc_of_mem_closure_pair (mul_mem ht_mem hx_mem) ht_mem hx_mem).symm
        _ = (t * (x * t)) * x := by
            rw [mul_assoc_of_mem_closure_pair ht_mem hx_mem ht_mem]
        _ = 0 := by rw [hxt, mul_zero, zero_mul]
    exact hsq_ne hsq_zero
  have hassoc0 : assoc (comm x y) x t = 0 := by
    rw [lem_3_1_1 x y t, hcomm_xt, assoc_apply, TauCeti.associator_zero_right]
  rw [assoc_def, hxt, mul_zero, sub_zero, lem_3_1_2 x y] at hassoc0
  exact hassoc0

end Lemma31

/-! ### 2. Lemma 3.2: Elements Outside the Commutative Center -/

section Lemma32

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Lemma 3.2**: if Hypothesis `(A)` holds in an alternative ring `R` and
`x ∉ NonAssocRing.commCenterSubring R`, then `x` is not a zero divisor in `R`. -/
theorem lem_3_2 (hA : HypA R) {x : R} (hxZ : x ∉ NonAssocRing.commCenterSubring R) :
    IsNotZeroDivisor x := by
  rw [mem_commCenterSubring_iff] at hxZ
  push Not at hxZ
  obtain ⟨y, hxy⟩ := hxZ
  have hcomm_xy : comm x y ≠ 0 := by
    rw [comm_apply]
    exact sub_ne_zero.mpr hxy
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [comm_apply] at hcomm_xy
  refine isNotZeroDivisor_iff.mpr (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hx0, fun t hxt ↦ ?_⟩))
  have hxy_left : IsNotLeftZeroDivisor (comm x y) :=
    ((not_zero_divisor_iff_left_and_right hA).mp (hypA_iff.mp hA x y hcomm_xy)).1
  have hcomm_xyx_ne : comm x (y * x) ≠ 0 := by
    rw [← lem_3_1_2 x y]
    intro h0
    exact hx0 ((isNotLeftZeroDivisor_iff.mp hxy_left).2 x h0)
  have hxyx_left : IsNotLeftZeroDivisor (comm x (y * x)) :=
    ((not_zero_divisor_iff_left_and_right hA).mp (hypA_iff.mp hA x (y * x) hcomm_xyx_ne)).1
  exact (isNotLeftZeroDivisor_iff.mp hxyx_left).2 t (lem_3_1_3 hA hxt y)

/-- Two-sided form of **Lemma 3.2** (combining Lemma 3.2 with Remark 3.4): under Hypothesis `(A)`,
any `x ∉ NonAssocRing.commCenterSubring R` is neither a left nor a right zero divisor. -/
theorem lem_3_2_left_and_right (hA : HypA R) {x : R}
    (hxZ : x ∉ NonAssocRing.commCenterSubring R) :
    IsNotLeftZeroDivisor x ∧ IsNotRightZeroDivisor x :=
  (not_zero_divisor_iff_left_and_right hA).mp (lem_3_2 hA hxZ)

end Lemma32

/-! ### 3. Lemma 3.3: Nonzero Elements of the Commutative Center -/

section Lemma33

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

omit [IsAlternative R] in
/-- **Section 3 remark**: if an alternative ring `R` is not associative and satisfies
Hypothesis `(B)`, then `R` is not commutative (there exist `x, y ∈ R` with `comm x y ≠ 0`). -/
theorem exists_comm_ne_zero_of_not_associative
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hB : HypB R) :
    ∃ x y : R, comm x y ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmemZ : ∀ r : R, r ∈ commCenterSet R := fun r ↦
    mem_commCenterSet_iff.mpr (hall r)
  exact hna ⟨fun x y z ↦ hypB_iff.mp hB x ⟨y, hmemZ y⟩ ⟨z, hmemZ z⟩⟩

/-- **Lemma 3.3**: in a non-associative alternative ring `R` satisfying Hypotheses `(A)` and `(B)`,
every nonzero element `z ∈ NonAssocRing.commCenterSubring R` is not a zero divisor in `R`. -/
theorem lem_3_3 (hna : ¬ Std.Associative (· * · : R → R → R))
    (hA : HypA R) (hB : HypB R) {z : R}
    (hz : z ∈ NonAssocRing.commCenterSubring R) (hz0 : z ≠ 0) :
    IsNotZeroDivisor z := by
  refine isNotZeroDivisor_iff.mpr (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hz0, fun w hzw ↦ ?_⟩))
  by_contra hw0
  have hwZ : w ∈ NonAssocRing.commCenterSubring R := by
    by_contra hwNotZ
    have hw_right : IsNotRightZeroDivisor w := (lem_3_2_left_and_right hA hwNotZ).2
    exact hz0 ((isNotRightZeroDivisor_iff.mp hw_right).2 z hzw)
  obtain ⟨x, y, hxy_ne⟩ := exists_comm_ne_zero_of_not_associative hna hB
  have hxNotZ : x ∉ NonAssocRing.commCenterSubring R := by
    intro hxZ
    rw [comm_apply] at hxy_ne
    exact hxy_ne (sub_eq_zero.mpr (mem_commCenterSubring_iff.mp hxZ y))
  have hx_left : IsNotLeftZeroDivisor x := (lem_3_2_left_and_right hA hxNotZ).1
  have hxz_ne : x * z ≠ 0 := fun hxz0 ↦ hz0 ((isNotLeftZeroDivisor_iff.mp hx_left).2 z hxz0)
  have hxzw : (x * z) * w = 0 := by
    calc (x * z) * w
        = x * (z * w) := hypB_iff.mp hB x
            ⟨z, mem_commCenterSubring_iff_mem_commCenterSet.mp hz⟩
            ⟨w, mem_commCenterSubring_iff_mem_commCenterSet.mp hwZ⟩
      _ = 0 := by rw [hzw, mul_zero]
  have hxzZ : x * z ∈ NonAssocRing.commCenterSubring R := by
    by_contra hxzNotZ
    have hxz_left : IsNotLeftZeroDivisor (x * z) := (lem_3_2_left_and_right hA hxzNotZ).1
    exact hw0 ((isNotLeftZeroDivisor_iff.mp hxz_left).2 w hxzw)
  have hz_comm := mem_commCenterSubring_iff.mp hz
  have hxz_comm := mem_commCenterSubring_iff.mp hxzZ
  have h3xyz : (3 : ℕ) • associator x y z = 0 := by
    have hid := commutator_mul_sub_eq_three_nsmul_associator x y z
    rw [← hz_comm (x * y), ← hz_comm y, ← hz_comm x] at hid
    simp only [sub_self, mul_zero, zero_mul] at hid
    exact hid.symm
  have h3xzy : (3 : ℕ) • associator x z y = 0 := by
    rw [associator_swap_right x y z, smul_neg, h3xyz, neg_zero]
  have hcomm_xyz0 : comm x y * z = 0 := by
    have hid := commutator_mul_sub_eq_three_nsmul_associator x z y
    rw [h3xzy] at hid
    rw [comm_apply]
    have h1 : (x * z) * y - y * (x * z) = 0 := sub_eq_zero.mpr (hxz_comm y)
    have h2 : z * y - y * z = 0 := sub_eq_zero.mpr (hz_comm y)
    rw [h1, h2, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hid
    exact hid
  have hxy_left : IsNotLeftZeroDivisor (comm x y) :=
    ((not_zero_divisor_iff_left_and_right hA).mp (hypA_iff.mp hA x y hxy_ne)).1
  exact hz0 ((isNotLeftZeroDivisor_iff.mp hxy_left).2 z hcomm_xyz0)

/-- Two-sided form of **Lemma 3.3** (combining Lemma 3.3 with Remark 3.4): under Hypotheses `(A)`
and `(B)` in a non-associative alternative ring `R`, every nonzero
`z ∈ NonAssocRing.commCenterSubring R` is neither a left nor a right zero divisor. -/
theorem lem_3_3_left_and_right (hna : ¬ Std.Associative (· * · : R → R → R))
    (hA : HypA R) (hB : HypB R) {z : R}
    (hz : z ∈ NonAssocRing.commCenterSubring R) (hz0 : z ≠ 0) :
    IsNotLeftZeroDivisor z ∧ IsNotRightZeroDivisor z :=
  (not_zero_divisor_iff_left_and_right hA).mp (lem_3_3 hna hA hB hz hz0)

end Lemma33

/-! ### 4. Theorems 1.1(a) and 1.3(a) -/

section MainTheorems

/-- **Theorem 1.1(a)** (elementwise form): in a non-associative alternative ring `R` satisfying
Hypotheses `(A)` and `(B)`, every nonzero element `r ∈ R` is not a zero divisor. -/
theorem thm_1_1_a_isNotZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R)
    (r : R) (hr0 : r ≠ 0) : IsNotZeroDivisor r := by
  by_cases hrZ : r ∈ NonAssocRing.commCenterSubring R
  · exact lem_3_3 hna hA hB hrZ hr0
  · exact lem_3_2 hA hrZ

/-- **Theorem 1.1(a)**: if `R` is a non-associative alternative ring satisfying Hypotheses `(A)`
and `(B)`, then `R` has no zero divisors (`NoZeroDivisors R`). -/
theorem thm_1_1_a {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R) :
    NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · have ha_left : IsNotLeftZeroDivisor a :=
        ((not_zero_divisor_iff_left_and_right hA).mp
          (thm_1_1_a_isNotZeroDivisor hna hA hB a ha0)).1
      exact Or.inr ((isNotLeftZeroDivisor_iff.mp ha_left).2 b hab)

/-- **Theorem 1.3(a)** (disjunction of `(H1)` and `(H2)`): if `R` is a non-associative
alternative ring satisfying `HypH1 R ∨ HypH2 R` and `HypT1 R ∨ HypT2 R`, then `R` has no zero
divisors (`NoZeroDivisors R`). -/
theorem thm_1_3_a_nonUnital {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R) (hT : HypT1 R ∨ HypT2 R) :
    NoZeroDivisors R := by
  have hA : HypA R :=
    hH.elim (fun h1 ↦ hypH1_iff.mp h1) (fun h2 ↦ prop_1_4_1_of_hypH2 h2)
  have hB : HypB R := prop_1_4_3 hT
  exact thm_1_1_a hna hA hB

/-- **Theorem 1.3(a)**: if `R` is a non-associative alternative ring satisfying
`HypH1 R ∨ HypH2 R ∨ HypH3 R` and `HypT1 R ∨ HypT2 R`, then `R` has no zero divisors
(`NoZeroDivisors R`). -/
theorem thm_1_3_a {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3 R) (hT : HypT1 R ∨ HypT2 R) :
    NoZeroDivisors R := by
  have hA : HypA R :=
    hH.elim (fun h1 ↦ hypH1_iff.mp h1) (fun h23 ↦ prop_1_4_1 hna h23)
  have hB : HypB R := prop_1_4_3 hT
  exact thm_1_1_a hna hA hB

/-- **Theorem 1.3(a)** (unital form): if `R` is a unital, non-associative alternative ring
satisfying `HypH1 R ∨ HypH2 R ∨ HypH3Unital R` and `HypT1 R ∨ HypT2 R`, then `R` has no zero
divisors (`NoZeroDivisors R`). -/
theorem thm_1_3_a_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3Unital R) (hT : HypT1 R ∨ HypT2 R) :
    NoZeroDivisors R := by
  have hA : HypA R :=
    hH.elim (fun h1 ↦ hypH1_iff.mp h1) (fun h23 ↦ prop_1_4_1_unital hna h23)
  have hB : HypB R := prop_1_4_3 hT
  exact thm_1_1_a hna hA hB

/-- In a non-associative alternative ring `R` satisfying Hypotheses `(A)` and `(B)`, having
characteristic not `2` (`¬ ∀ x : R, (2 : ℕ) • x = 0`) is equivalent to having no additive
`2`-torsion (`∀ x : R, (2 : ℕ) • x = 0 → x = 0`). -/
theorem char_ne_two_iff_two_torsion_free {R : Type*} [NonUnitalNonAssocRing R]
    [IsAlternative R] (hna : ¬ Std.Associative (· * · : R → R → R))
    (hA : HypA R) (hB : HypB R) :
    (¬ ∀ x : R, (2 : ℕ) • x = 0) ↔ (∀ x : R, (2 : ℕ) • x = 0 → x = 0) := by
  have hnd : NoZeroDivisors R := thm_1_1_a hna hA hB
  refine ⟨fun h2 x hx ↦ ?_, fun htf hall ↦ ?_⟩
  · push Not at h2
    obtain ⟨y, hy⟩ := h2
    have hmul : x * ((2 : ℕ) • y) = 0 := by
      calc x * ((2 : ℕ) • y)
          = x * (y + y) := by rw [two_nsmul]
        _ = x * y + x * y := mul_add x y y
        _ = (x + x) * y := (add_mul x x y).symm
        _ = ((2 : ℕ) • x) * y := by rw [← two_nsmul]
        _ = 0 := by rw [hx, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_right hy
  · obtain ⟨a, b, hab⟩ := exists_comm_ne_zero_of_not_associative hna hB
    exact hab (htf (comm a b) (hall (comm a b)))

end MainTheorems

end Papers.arxiv_2102_09800

end
