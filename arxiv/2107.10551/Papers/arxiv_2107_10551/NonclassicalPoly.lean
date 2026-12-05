module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2107_10551.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonclassical Polynomials, Examples, and Degree-1 Characterization (Section 3.2)

This module develops the basic calculus of discrete additive derivatives, nonclassical
polynomials, Example 3.6, Lemma 3.8, and quadratic forms on affine subspaces for Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`, Section 3.2).

## Main results

* Basic calculus of `addDeriv`, `iterDeriv`, `IsNonclassicalPoly`, and `nonclassicalDegree`,
  including affine invariance and the basis-direction characterization.
* `isClassicalPoly_imp_isNonclassicalPoly`: every classical polynomial of degree at most `d`
  is a nonclassical polynomial of degree at most `d`.
* `isNonclassicalPoly_weight_div_pow_two`, `nonclassicalDegree_weight_div_pow_two`,
  `weight_div_four_not_classical`, `isNonclassicalPoly_magicPoly3`,
  `nonclassicalDegree_magicPoly3`, `nonclassicalDegree_magicPolyOdd`: Example 3.6
  (`example:cubic_polynomials`) and exact degree `3` of the magic-state phase polynomials.
* `nonclassical_degree_one_eq_linear_add_const`,
  `nonclassical_degree_one_eq_classical_add_const`: Lemma 3.8
  (`lem:nonclassical_degree_1_are_classical`).
* `isNonclassicalPoly_of_isQuadraticFormOn`, `quadraticForm_zmod8_range_shifted`:
  local-coordinate pullback of quadratic forms on affine subspaces and `(1/4)ℤ/ℤ`-coset
  confinement of `ZMod 8` quadratic forms.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Helper Lemmas on `UnitAddCircle` -/

theorem unitAddCircle_int_eq_zero (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  have hmem : (m : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by simp⟩
  exact (QuotientAddGroup.eq_zero_iff (m : ℝ)).mpr hmem

private theorem unitAddCircle_nat_eq_zero (m : ℕ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  simpa using unitAddCircle_int_eq_zero (m : ℤ)

/-- Any element `t ∈ 𝕋` with `p • t = 0` (`p ≠ 0`) lies in the image of
`ZMod.toAddCircle : ZMod p →+ 𝕋`. -/
theorem exists_toAddCircle_of_nsmul_eq_zero {p : ℕ} [NeZero p] {t : UnitAddCircle}
    (ht : p • t = 0) : ∃ a : ZMod p, ZMod.toAddCircle a = t := by
  induction t using QuotientAddGroup.induction_on with
  | H r =>
    rw [← QuotientAddGroup.mk_nsmul] at ht
    have hmem : (p : ℝ) * r ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have := (QuotientAddGroup.eq_zero_iff ((p : ℕ) • r)).mp ht
      simpa [nsmul_eq_mul] using this
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨m, hm⟩
    refine ⟨(m : ZMod p), ?_⟩
    rw [ZMod.toAddCircle_intCast]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hr : r = (m : ℝ) / (p : ℝ) := by
      have : (m : ℝ) = (p : ℝ) * r := by simpa [zsmul_eq_mul] using hm
      field_simp [hp0]
      linarith
    rw [hr]

/-! ### Basic Calculus of `addDeriv` and `iterDeriv` -/

section DerivCalculus

variable {p n : ℕ} {G : Type*} [AddCommGroup G]

theorem addDeriv_const (h : Fin n → ZMod p) (c : G) :
    addDeriv h (fun _ ↦ c) = 0 := by
  ext x; simp [addDeriv_apply]

theorem addDeriv_zero_dir (P : (Fin n → ZMod p) → G) :
    addDeriv (0 : Fin n → ZMod p) P = 0 := by
  ext x; simp [addDeriv_apply]

theorem addDeriv_zero_fun (h : Fin n → ZMod p) :
    addDeriv h (0 : (Fin n → ZMod p) → G) = 0 := by
  ext x; simp [addDeriv_apply]

theorem addDeriv_add (h : Fin n → ZMod p) (P Q : (Fin n → ZMod p) → G) :
    addDeriv h (P + Q) = addDeriv h P + addDeriv h Q := by
  ext x; simp only [addDeriv_apply, Pi.add_apply]; abel

theorem addDeriv_neg (h : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) :
    addDeriv h (-P) = -addDeriv h P := by
  ext x; simp only [addDeriv_apply, Pi.neg_apply]; abel

theorem addDeriv_sub (h : Fin n → ZMod p) (P Q : (Fin n → ZMod p) → G) :
    addDeriv h (P - Q) = addDeriv h P - addDeriv h Q := by
  ext x; simp only [addDeriv_apply, Pi.sub_apply]; abel

theorem addDeriv_nsmul (h : Fin n → ZMod p) (k : ℕ) (P : (Fin n → ZMod p) → G) :
    addDeriv h (k • P) = k • addDeriv h P := by
  ext x; simp only [addDeriv_apply, Pi.smul_apply, smul_sub]

theorem addDeriv_zsmul (h : Fin n → ZMod p) (k : ℤ) (P : (Fin n → ZMod p) → G) :
    addDeriv h (k • P) = k • addDeriv h P := by
  ext x; simp only [addDeriv_apply, Pi.smul_apply, smul_sub]

theorem addDeriv_sum {ι : Type*} (s : Finset ι) (h : Fin n → ZMod p)
    (P : ι → (Fin n → ZMod p) → G) :
    addDeriv h (∑ i ∈ s, P i) = ∑ i ∈ s, addDeriv h (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using addDeriv_zero_fun (G := G) h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, addDeriv_add, ih, Finset.sum_insert ha]

theorem addDeriv_comm (h₁ h₂ : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) :
    addDeriv h₁ (addDeriv h₂ P) = addDeriv h₂ (addDeriv h₁ P) := by
  ext x
  simp only [addDeriv_apply]
  have hcomm : x + h₂ + h₁ = x + h₁ + h₂ := by abel
  rw [hcomm]
  abel

theorem addDeriv_dir_add (h₁ h₂ : Fin n → ZMod p) (P : (Fin n → ZMod p) → G)
    (x : Fin n → ZMod p) :
    addDeriv (h₁ + h₂) P x = addDeriv h₁ P (x + h₂) + addDeriv h₂ P x := by
  simp only [addDeriv_apply]
  have h1 : x + (h₁ + h₂) = x + h₂ + h₁ := by abel
  rw [h1]
  abel

theorem addDeriv_comp_affine {m : ℕ}
    (A : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p))
    (h : Fin m → ZMod p) (P : (Fin n → ZMod p) → G) (x : Fin m → ZMod p) :
    addDeriv h (P ∘ A) x = addDeriv (A.linear h) P (A x) := by
  simp only [addDeriv_apply, Function.comp_apply]
  have hA : A (x + h) = A x + A.linear h := by
    simpa [vadd_eq_add, add_comm] using A.map_vadd x h
  rw [hA]

theorem iterDeriv_zero_fun {k : ℕ} (h : Fin k → Fin n → ZMod p) :
    iterDeriv h (0 : (Fin n → ZMod p) → G) = 0 := by
  induction k with
  | zero => rw [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_zero_fun]

theorem iterDeriv_add {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (P Q : (Fin n → ZMod p) → G) :
    iterDeriv h (P + Q) = iterDeriv h P + iterDeriv h Q := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_add]

theorem iterDeriv_neg {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (P : (Fin n → ZMod p) → G) :
    iterDeriv h (-P) = -iterDeriv h P := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_neg]

theorem iterDeriv_sub {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (P Q : (Fin n → ZMod p) → G) :
    iterDeriv h (P - Q) = iterDeriv h P - iterDeriv h Q := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_sub]

theorem iterDeriv_nsmul {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (c : ℕ) (P : (Fin n → ZMod p) → G) :
    iterDeriv h (c • P) = c • iterDeriv h P := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_nsmul]

theorem iterDeriv_zsmul {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (c : ℤ) (P : (Fin n → ZMod p) → G) :
    iterDeriv h (c • P) = c • iterDeriv h P := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_zsmul]

theorem iterDeriv_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    (h : Fin k → Fin n → ZMod p) (P : ι → (Fin n → ZMod p) → G) :
    iterDeriv h (∑ i ∈ s, P i) = ∑ i ∈ s, iterDeriv h (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterDeriv_zero_fun (G := G) h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterDeriv_add, ih, Finset.sum_insert ha]

theorem iterDeriv_addDeriv_comm {k : ℕ} (h : Fin k → Fin n → ZMod p)
    (g : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) :
    iterDeriv h (addDeriv g P) = addDeriv g (iterDeriv h P) := by
  induction k with
  | zero => simp only [iterDeriv_zero]
  | succ k ih => simp only [iterDeriv_succ, ih, addDeriv_comm]

theorem iterDeriv_comp_affine {m k : ℕ}
    (A : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p))
    (h : Fin k → Fin m → ZMod p) (P : (Fin n → ZMod p) → G) (x : Fin m → ZMod p) :
    iterDeriv h (P ∘ A) x = iterDeriv (fun i ↦ A.linear (h i)) P (A x) := by
  induction k generalizing x with
  | zero => simp only [iterDeriv_zero, Function.comp_apply]
  | succ k ih =>
    simp only [iterDeriv_succ, addDeriv_apply]
    rw [ih, ih]
    have hA : A (x + h 0) = A x + A.linear (h 0) := by
      simpa [vadd_eq_add, add_comm] using A.map_vadd x (h 0)
    rw [hA]

theorem iterDeriv_map {H : Type*} [AddCommGroup H] {k : ℕ}
    (φ : G →+ H) (h : Fin k → Fin n → ZMod p) (P : (Fin n → ZMod p) → G)
    (x : Fin n → ZMod p) :
    iterDeriv h (φ ∘ P) x = φ (iterDeriv h P x) := by
  induction k generalizing x with
  | zero => simp only [iterDeriv_zero, Function.comp_apply]
  | succ k ih => simp only [iterDeriv_succ, addDeriv_apply, ih, map_sub]

end DerivCalculus

/-! ### Basic Properties of `IsNonclassicalPoly` and `nonclassicalDegree` -/

section BasicNonclassical

variable {p n : ℕ}

theorem isNonclassicalPoly_zero_iff (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsNonclassicalPoly 0 P ↔ ∀ x y, P x = P y := by
  rw [isNonclassicalPoly_iff]
  constructor
  · intro hP x y
    have h0 := hP (fun _ ↦ x - y) y
    simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply, add_sub_cancel] at h0
    exact sub_eq_zero.mp h0
  · intro hconst h x
    simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply]
    rw [hconst (x + h 0) x, sub_self]

theorem isNonclassicalPoly_succ_iff (d : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsNonclassicalPoly (d + 1) P ↔ ∀ h : Fin n → ZMod p, IsNonclassicalPoly d (addDeriv h P) := by
  simp only [isNonclassicalPoly_iff]
  constructor
  · intro hP h₀ h x
    have h' := hP (Fin.cons h₀ h) x
    rw [iterDeriv_succ, Fin.cons_zero] at h'
    have hsucc :
        (fun i : Fin (d + 1) ↦ (Fin.cons h₀ h : Fin (d + 2) → Fin n → ZMod p) i.succ) = h :=
      funext fun i ↦ Fin.cons_succ (α := fun _ ↦ Fin n → ZMod p) h₀ h i
    rw [hsucc, ← iterDeriv_addDeriv_comm] at h'
    exact h'
  · intro hP h x
    have h' := hP (h 0) (fun i ↦ h i.succ) x
    rw [iterDeriv_addDeriv_comm] at h'
    rw [iterDeriv_succ]
    exact h'

theorem isNonclassicalPoly_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly d₁ P) :
    IsNonclassicalPoly d₂ P := by
  induction hd with
  | refl => exact hP
  | step _ ih =>
    rw [isNonclassicalPoly_iff] at ih ⊢
    intro h x
    rw [iterDeriv_succ, addDeriv_apply, ih (fun i ↦ h i.succ) (x + h 0),
      ih (fun i ↦ h i.succ) x, sub_self]

theorem isNonclassicalPoly_const (d : ℕ) (c : UnitAddCircle) :
    IsNonclassicalPoly d (fun _ : Fin n → ZMod p ↦ c) :=
  isNonclassicalPoly_mono (Nat.zero_le d) ((isNonclassicalPoly_zero_iff _).mpr fun _ _ ↦ rfl)

theorem isNonclassicalPoly_zero_fun (d : ℕ) :
    IsNonclassicalPoly d (0 : (Fin n → ZMod p) → UnitAddCircle) :=
  isNonclassicalPoly_const d 0

theorem isNonclassicalPoly_add {d : ℕ} {P Q : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) (hQ : IsNonclassicalPoly d Q) :
    IsNonclassicalPoly d (P + Q) := by
  rw [isNonclassicalPoly_iff] at hP hQ ⊢
  intro h x
  rw [iterDeriv_add, Pi.add_apply, hP h x, hQ h x, add_zero]

theorem isNonclassicalPoly_neg {d : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly d (-P) := by
  rw [isNonclassicalPoly_iff] at hP ⊢
  intro h x
  rw [iterDeriv_neg, Pi.neg_apply, hP h x, neg_zero]

theorem isNonclassicalPoly_sub {d : ℕ} {P Q : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) (hQ : IsNonclassicalPoly d Q) :
    IsNonclassicalPoly d (P - Q) := by
  rw [isNonclassicalPoly_iff] at hP hQ ⊢
  intro h x
  rw [iterDeriv_sub, Pi.sub_apply, hP h x, hQ h x, sub_zero]

theorem isNonclassicalPoly_nsmul {d : ℕ} (k : ℕ) {P : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly d (k • P) := by
  rw [isNonclassicalPoly_iff] at hP ⊢
  intro h x
  rw [iterDeriv_nsmul, Pi.smul_apply, hP h x, smul_zero]

theorem isNonclassicalPoly_zsmul {d : ℕ} (k : ℤ) {P : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly d (k • P) := by
  rw [isNonclassicalPoly_iff] at hP ⊢
  intro h x
  rw [iterDeriv_zsmul, Pi.smul_apply, hP h x, smul_zero]

theorem isNonclassicalPoly_sum {ι : Type*} (s : Finset ι) {d : ℕ}
    {P : ι → (Fin n → ZMod p) → UnitAddCircle}
    (hP : ∀ i ∈ s, IsNonclassicalPoly d (P i)) :
    IsNonclassicalPoly d (∑ i ∈ s, P i) := by
  rw [isNonclassicalPoly_iff]
  intro h x
  rw [iterDeriv_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ (isNonclassicalPoly_iff d (P i)).mp (hP i hi) h x

theorem isNonclassicalPoly_comp_affine {m d : ℕ}
    (A : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p))
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly d (P ∘ A) := by
  rw [isNonclassicalPoly_iff] at hP ⊢
  intro h x
  rw [iterDeriv_comp_affine]
  exact hP (fun i ↦ A.linear (h i)) (A x)

theorem isNonclassicalPoly_translate {d : ℕ} (v : Fin n → ZMod p)
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly d (fun x ↦ P (x + v)) := by
  let A : (Fin n → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p) :=
    AffineMap.const (ZMod p) (Fin n → ZMod p) v + LinearMap.id.toAffineMap
  have hcomp : (fun x ↦ P (x + v)) = P ∘ A := by
    ext x
    simp [A, add_comm]
  rw [hcomp]
  exact isNonclassicalPoly_comp_affine A hP

/-- A function has nonclassical degree at most `d + 1` iff all coordinate basis derivatives
`Δ_{e_k} P` have nonclassical degree at most `d`. -/
theorem isNonclassicalPoly_succ_iff_basis [NeZero p] (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsNonclassicalPoly (d + 1) P ↔
      ∀ k : Fin n, IsNonclassicalPoly d (addDeriv (Pi.single k (1 : ZMod p)) P) := by
  rw [isNonclassicalPoly_succ_iff]
  constructor
  · intro hP k
    exact hP (Pi.single k 1)
  · intro hbasis h
    have hadd : ∀ h₁ h₂ : Fin n → ZMod p,
        IsNonclassicalPoly d (addDeriv h₁ P) →
        IsNonclassicalPoly d (addDeriv h₂ P) →
        IsNonclassicalPoly d (addDeriv (h₁ + h₂) P) := by
      intro h₁ h₂ hP₁ hP₂
      have heq : addDeriv (h₁ + h₂) P =
          (fun x ↦ addDeriv h₁ P (x + h₂)) + addDeriv h₂ P := by
        ext x
        exact addDeriv_dir_add h₁ h₂ P x
      rw [heq]
      exact isNonclassicalPoly_add (isNonclassicalPoly_translate h₂ hP₁) hP₂
    have hnsmul : ∀ (m : ℕ) (v : Fin n → ZMod p),
        IsNonclassicalPoly d (addDeriv v P) →
        IsNonclassicalPoly d (addDeriv (m • v) P) := by
      intro m v hv
      induction m with
      | zero =>
        simpa [addDeriv_zero_dir] using isNonclassicalPoly_zero_fun (p := p) (n := n) d
      | succ m ih =>
        rw [add_nsmul, one_nsmul]
        exact hadd (m • v) v ih hv
    have hdecomp : h = ∑ k : Fin n, (h k).val • Pi.single k (1 : ZMod p) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.single_eq_same, nsmul_eq_mul]
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdecomp]
    clear hdecomp
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simpa [addDeriv_zero_dir] using isNonclassicalPoly_zero_fun (p := p) (n := n) d
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ _ (hnsmul (h a).val _ (hbasis a)) ih

theorem nonclassicalDegree_le_iff {d : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle} :
    nonclassicalDegree P ≤ (d : ℕ∞) ↔ IsNonclassicalPoly d P := by
  rw [nonclassicalDegree_eq_sInf]
  constructor
  · intro hle
    by_cases hne : { e : ℕ∞ | ∃ k : ℕ, e = k ∧ IsNonclassicalPoly k P }.Nonempty
    · have hmem : sInf { e : ℕ∞ | ∃ k : ℕ, e = k ∧ IsNonclassicalPoly k P } ∈
          { e : ℕ∞ | ∃ k : ℕ, e = k ∧ IsNonclassicalPoly k P } :=
        csInf_mem hne
      rcases hmem with ⟨k, hk, hPk⟩
      rw [hk] at hle
      exact isNonclassicalPoly_mono (Nat.cast_le.mp hle) hPk
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at hle
      exact absurd hle (by simp)
  · intro hP
    exact sInf_le ⟨d, rfl, hP⟩

theorem nonclassicalDegree_eq_iff {d : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle} :
    nonclassicalDegree P = (d : ℕ∞) ↔
      IsNonclassicalPoly d P ∧ ∀ k < d, ¬ IsNonclassicalPoly k P := by
  constructor
  · intro hdeg
    refine ⟨nonclassicalDegree_le_iff.mp (le_of_eq hdeg), ?_⟩
    intro k hk hPk
    have hle : nonclassicalDegree P ≤ (k : ℕ∞) := nonclassicalDegree_le_iff.mpr hPk
    rw [hdeg] at hle
    exact not_lt_of_ge (Nat.cast_le.mp hle) hk
  · rintro ⟨hPd, hmin⟩
    apply le_antisymm (nonclassicalDegree_le_iff.mpr hPd)
    rw [nonclassicalDegree_eq_sInf]
    refine le_sInf ?_
    rintro e ⟨k, rfl, hPk⟩
    by_contra hlt
    push Not at hlt
    exact hmin k (Nat.cast_lt.mp hlt) hPk

theorem nonclassicalDegree_comp_affineEquiv
    (e : (Fin n → ZMod p) ≃ᵃ[ZMod p] (Fin n → ZMod p))
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    nonclassicalDegree (P ∘ e) = nonclassicalDegree P := by
  have hiff : ∀ k : ℕ, IsNonclassicalPoly k (P ∘ e) ↔ IsNonclassicalPoly k P := by
    intro k
    constructor
    · intro h
      have h' := isNonclassicalPoly_comp_affine e.symm.toAffineMap h
      have hcomp : (P ∘ e) ∘ e.symm = P := by ext x; simp
      simpa only [AffineEquiv.coe_toAffineMap, hcomp] using h'
    · exact isNonclassicalPoly_comp_affine e.toAffineMap
  simp only [nonclassicalDegree_eq_sInf, hiff]

end BasicNonclassical

/-! ### Classical Polynomials Are Nonclassical Polynomials -/

section ClassicalToNonclassical

variable {p n : ℕ} [NeZero p]

private theorem totalDegree_X_le {R : Type*} [CommSemiring R] {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)

/-- Every classical polynomial of degree at most `d` is a nonclassical polynomial of degree at
most `d` (Section 3.2). -/
theorem isClassicalPoly_imp_isNonclassicalPoly {d : ℕ}
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsClassicalPoly d P) :
    IsNonclassicalPoly d P := by
  rw [isClassicalPoly_iff] at hP
  rcases hP with ⟨f, hdeg, hf⟩
  have heq : P = fun x ↦ ZMod.toAddCircle (MvPolynomial.eval x f) := funext hf
  rw [heq]
  clear heq hf P
  induction d generalizing f with
  | zero =>
    rw [isNonclassicalPoly_zero_iff]
    intro x y
    have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    rw [hconst]
    simp
  | succ d ih =>
    rw [isNonclassicalPoly_succ_iff]
    intro h
    let g : MvPolynomial (Fin n) (ZMod p) :=
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) f - f
    have hval : addDeriv h (fun x ↦ ZMod.toAddCircle (MvPolynomial.eval x f)) =
        fun x ↦ ZMod.toAddCircle (MvPolynomial.eval x g) := by
      ext x
      simp only [addDeriv_apply, g, map_sub]
      congr 2
      clear hdeg g
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add a b iha ihb => simp [iha, ihb]
      | mul_X a i iha => simp [iha]
    rw [hval]
    refine ih (f := g) ?_
    have hfactor : ∀ (s : Fin n →₀ ℕ),
        ((s.prod fun i e ↦ (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e) -
          MvPolynomial.monomial s (1 : ZMod p)).totalDegree ≤ (s.sum fun _ e ↦ e) - 1 := by
      intro s
      induction s using Finsupp.induction with
      | zero => simp
      | single_add i e s hi he ihs =>
        have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
        have hsum_eq : (Finsupp.single i e + s).sum (fun _ k ↦ k) = e + s.sum (fun _ k ↦ k) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        rw [hsum_eq]
        have hP1 : (Finsupp.single i e + s).prod
            (fun j k ↦ (MvPolynomial.X j + MvPolynomial.C (h j)) ^ k) =
            (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e *
              s.prod (fun j k ↦ (MvPolynomial.X j + MvPolynomial.C (h j)) ^ k) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          congr 1
          exact Finsupp.prod_single_index (pow_zero _)
        have hM1 : MvPolynomial.monomial (Finsupp.single i e + s) (1 : ZMod p) =
            MvPolynomial.X i ^ e * MvPolynomial.monomial s 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hP1, hM1]
        set A : MvPolynomial (Fin n) (ZMod p) := (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e
        set B : MvPolynomial (Fin n) (ZMod p) :=
          s.prod fun j k ↦ (MvPolynomial.X j + MvPolynomial.C (h j)) ^ k
        set M : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.monomial s 1
        have hsplit : A * B - MvPolynomial.X i ^ e * M =
            (A - MvPolynomial.X i ^ e) * B + MvPolynomial.X i ^ e * (B - M) := by ring
        rw [hsplit]
        have hdegB : B.totalDegree ≤ s.sum fun _ k ↦ k := by
          dsimp only [B]
          rw [Finsupp.prod, Finsupp.sum]
          refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          have hlin : (MvPolynomial.X j + MvPolynomial.C (h j) :
              MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
            refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
            have hXj := totalDegree_X_le (R := ZMod p) j
            rw [MvPolynomial.totalDegree_C]
            omega
          exact le_trans (Nat.mul_le_mul_left _ hlin) (by omega)
        have hdegAsub : (A - MvPolynomial.X i ^ e).totalDegree + 1 ≤ e := by
          dsimp only [A]
          rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
            Nat.cast_one, mul_one, add_sub_cancel_right]
          have hle_sum : (∑ m ∈ Finset.range e,
              MvPolynomial.X i ^ m * MvPolynomial.C (h i) ^ (e - m) *
                (e.choose m : MvPolynomial (Fin n) (ZMod p))).totalDegree ≤ e - 1 := by
            refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
            have hme : m ≤ e - 1 := by have := Finset.mem_range.mp hm; omega
            have h1 := MvPolynomial.totalDegree_mul
              (MvPolynomial.X i ^ m * MvPolynomial.C (h i) ^ (e - m))
              (e.choose m : MvPolynomial (Fin n) (ZMod p))
            have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.X i ^ m)
              (MvPolynomial.C (h i) ^ (e - m))
            have h3 : (MvPolynomial.X i ^ m : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ m := by
              refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
              have := totalDegree_X_le (R := ZMod p) i
              exact le_trans (Nat.mul_le_mul_left _ this) (by omega)
            have h4 : (MvPolynomial.C (h i) ^ (e - m) :
                MvPolynomial (Fin n) (ZMod p)).totalDegree = 0 := by
              rw [← map_pow, MvPolynomial.totalDegree_C]
            have h5 : ((e.choose m : MvPolynomial (Fin n) (ZMod p))).totalDegree = 0 := by
              rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
            omega
          omega
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          omega
        · by_cases hs0 : s.sum (fun _ k ↦ k) = 0
          · have hs_eq : s = 0 := by
              ext j
              have hle : s j ≤ s.sum (fun _ k ↦ k) := by
                by_cases hj : j ∈ s.support
                · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
                · simp [Finsupp.notMem_support_iff.mp hj]
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              omega
            subst hs_eq
            have hBM : B - M = 0 := by simp [B, M]
            rw [hBM, mul_zero, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            have hX : (MvPolynomial.X i ^ e : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ e := by
              refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
              have := totalDegree_X_le (R := ZMod p) i
              exact le_trans (Nat.mul_le_mul_left _ this) (by omega)
            omega
    have hmono : ∀ (s : Fin n →₀ ℕ) (c : ZMod p),
        (s.sum fun _ e ↦ e) ≤ d + 1 →
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i))
          (MvPolynomial.monomial s c) - MvPolynomial.monomial s c).totalDegree ≤ d := by
      intro s c hs
      rw [MvPolynomial.aeval_monomial]
      have hmul :
          MvPolynomial.C c * (s.prod fun i e ↦ (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e) -
            MvPolynomial.monomial s c =
          MvPolynomial.C c * ((s.prod fun i e ↦ (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e) -
            MvPolynomial.monomial s 1) := by
        rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
      have hbd : (MvPolynomial.C c *
          ((s.prod fun i e ↦ (MvPolynomial.X i + MvPolynomial.C (h i)) ^ e) -
            MvPolynomial.monomial s 1)).totalDegree ≤ d := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        have hf := hfactor s
        omega
      simpa only [Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, hmul]
        using hbd
    have hfsum : f = ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) :=
      MvPolynomial.as_sum f
    have hgsum : g = ∑ s ∈ f.support,
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i))
          (MvPolynomial.monomial s (f.coeff s)) - MvPolynomial.monomial s (f.coeff s)) := by
      dsimp only [g]
      conv_lhs => rw [hfsum]
      rw [map_sum, Finset.sum_sub_distrib]
    rw [hgsum]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    exact hmono s (f.coeff s) (le_trans (MvPolynomial.le_totalDegree hs) hdeg)

end ClassicalToNonclassical

/-! ### Example 3.6 (`example:cubic_polynomials`) and Magic-State Degrees -/

section Examples

private theorem zmod2_val_div_pow_two_sub (k : ℕ) (x : ZMod 2) :
    ((((x + 1).val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle) -
      (((x.val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle) =
    (((1 : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle) -
      (((x.val : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle) := by
  have hx : x = 0 ∨ x = 1 := by
    have hlt := ZMod.val_lt x
    interval_cases hv : x.val
    · left; exact (ZMod.val_eq_zero x).mp hv
    · right; rw [← ZMod.natCast_zmod_val x, hv]; rfl
  rcases hx with rfl | rfl
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [h1]
  · rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    congr 1
    have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h11, h1]
    push_cast
    ring

/-- Example 3.6 (`example:cubic_polynomials`): for `p = 2` and `k ≥ 0`, `x ↦ |x| / 2^k` on `𝔽_2^n`
is a nonclassical polynomial of degree at most `k`. -/
theorem isNonclassicalPoly_weight_div_pow_two (n k : ℕ) :
    IsNonclassicalPoly k (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ k : ℝ) : ℝ) :
      UnitAddCircle)) := by
  induction k generalizing n with
  | zero =>
    rw [isNonclassicalPoly_zero_iff]
    intro x y
    have hZ : ∀ m : ℕ, (((m : ℝ) / (2 ^ 0 : ℝ) : ℝ) : UnitAddCircle) = 0 := by
      intro m
      simp only [pow_zero, div_one]
      exact unitAddCircle_nat_eq_zero m
    rw [hZ, hZ]
  | succ k ih =>
    rw [isNonclassicalPoly_succ_iff_basis]
    intro j
    have hderiv : addDeriv (Pi.single j (1 : ZMod 2))
        (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) :
          UnitAddCircle)) =
        (fun _ ↦ (((1 : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) -
        (fun x : Fin n → ZMod 2 ↦ ((((x j).val : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) := by
      ext x
      simp only [addDeriv_apply, Pi.sub_apply]
      have hw : (vecWeight (x + Pi.single j 1) : ℝ) - (vecWeight x : ℝ) =
          ((x j + 1).val : ℝ) - ((x j).val : ℝ) := by
        simp only [vecWeight_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← QuotientAddGroup.mk_sub, ← sub_div, hw, sub_div, QuotientAddGroup.mk_sub]
      exact zmod2_val_div_pow_two_sub k (x j)
    rw [hderiv]
    refine isNonclassicalPoly_sub (isNonclassicalPoly_const k _) ?_
    let A : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin 1 → ZMod 2) :=
      LinearMap.toAffineMap
        { toFun := fun x _ ↦ x j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hcomp :
        (fun x : Fin n → ZMod 2 ↦ ((((x j).val : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) =
        (fun y : Fin 1 → ZMod 2 ↦ (((vecWeight y : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) ∘ A := by
      ext x; simp [A, vecWeight_eq_sum]
    rw [hcomp]
    exact isNonclassicalPoly_comp_affine A (ih 1)

private theorem iterDeriv_const_single_weight_div_pow_two {n : ℕ} (j : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (x : Fin n → ZMod 2) :
    iterDeriv (fun _ : Fin k ↦ Pi.single j (1 : ZMod 2))
      (fun y : Fin n → ZMod 2 ↦ (((vecWeight y : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) x =
      (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply]
      have hw : (vecWeight (x + Pi.single j 1) : ℝ) - (vecWeight x : ℝ) =
          ((x j + 1).val : ℝ) - ((x j).val : ℝ) := by
        simp only [vecWeight_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← QuotientAddGroup.mk_sub, ← sub_div, hw]
      have hxj : x j = 0 ∨ x j = 1 := by
        have hlt := ZMod.val_lt (x j)
        interval_cases hv : (x j).val
        · left; exact (ZMod.val_eq_zero _).mp hv
        · right; rw [← ZMod.natCast_zmod_val (x j), hv]; rfl
      rcases hxj with h0 | h1
      · rw [h0]
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        have hv0 : (0 : ZMod 2).val = 0 := rfl
        rw [zero_add, hv1, hv0]
        norm_num
      · rw [h1]
        have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rw [h11, hv1]
        have hdiff : (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (2 ^ 1 : ℝ) =
            (1 : ℝ) / 2 + ((-1 : ℤ) : ℝ) := by norm_num
        rw [hdiff, QuotientAddGroup.mk_add, unitAddCircle_int_eq_zero, add_zero]
    | succ k =>
      rw [iterDeriv_succ, ← iterDeriv_addDeriv_comm]
      have hstep : addDeriv (Pi.single j (1 : ZMod 2))
          (fun y : Fin n → ZMod 2 ↦
            (((vecWeight y : ℝ) / (2 ^ (k + 2) : ℝ) : ℝ) : UnitAddCircle)) =
          (fun _ ↦ (((1 : ℝ) / (2 ^ (k + 2) : ℝ) : ℝ) : UnitAddCircle)) -
          (fun y : Fin n → ZMod 2 ↦ ((((y j).val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) :
            UnitAddCircle)) := by
        ext y
        simp only [addDeriv_apply, Pi.sub_apply]
        have hw : (vecWeight (y + Pi.single j 1) : ℝ) - (vecWeight y : ℝ) =
            ((y j + 1).val : ℝ) - ((y j).val : ℝ) := by
          simp only [vecWeight_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [← QuotientAddGroup.mk_sub, ← sub_div, hw, sub_div, QuotientAddGroup.mk_sub]
        exact zmod2_val_div_pow_two_sub (k + 1) (y j)
      have hconst0 : iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
          (fun _ : Fin n → ZMod 2 ↦
            (((1 : ℝ) / (2 ^ (k + 2) : ℝ) : ℝ) : UnitAddCircle)) x = 0 :=
        (isNonclassicalPoly_iff k _).mp (isNonclassicalPoly_const k _) _ x
      rw [hstep, iterDeriv_sub, Pi.sub_apply, hconst0, zero_sub]
      have hsame : iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
          (fun y : Fin n → ZMod 2 ↦ ((((y j).val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) x =
          iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
          (fun y : Fin n → ZMod 2 ↦ (((vecWeight y : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle))
          x := by
        have hdiff :
            (fun y : Fin n → ZMod 2 ↦
              (((vecWeight y : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) -
            (fun y : Fin n → ZMod 2 ↦
              ((((y j).val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) =
            fun y : Fin n → ZMod 2 ↦
              ((((∑ i ∈ Finset.univ.erase j, (y i).val : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) :
                UnitAddCircle) := by
          ext y
          simp only [Pi.sub_apply, vecWeight_eq_sum]
          rw [← QuotientAddGroup.mk_sub, ← sub_div]
          congr 2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          push_cast
          ring
        have hkill : iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
            (fun y : Fin n → ZMod 2 ↦
              ((((∑ i ∈ Finset.univ.erase j, (y i).val : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) :
                UnitAddCircle)) x = 0 := by
          rw [iterDeriv_succ, ← iterDeriv_addDeriv_comm]
          have h0 : addDeriv (Pi.single j (1 : ZMod 2))
              (fun y : Fin n → ZMod 2 ↦
                ((((∑ i ∈ Finset.univ.erase j, (y i).val : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) :
                  UnitAddCircle)) = 0 := by
            ext y
            simp only [addDeriv_apply, Pi.zero_apply]
            have hsum_eq :
                ∑ i ∈ Finset.univ.erase j, ((y + (Pi.single j 1 : Fin n → ZMod 2)) i).val =
                ∑ i ∈ Finset.univ.erase j, (y i).val :=
              Finset.sum_congr rfl fun i hi ↦ by
                simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hsum_eq, sub_self]
          rw [h0, iterDeriv_zero_fun, Pi.zero_apply]
        have hsub0 : iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
            (fun y : Fin n → ZMod 2 ↦
              (((vecWeight y : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) x -
            iterDeriv (fun _ : Fin (k + 1) ↦ Pi.single j (1 : ZMod 2))
            (fun y : Fin n → ZMod 2 ↦
              ((((y j).val : ℝ) / (2 ^ (k + 1) : ℝ) : ℝ) : UnitAddCircle)) x =
            0 := by
          rw [← Pi.sub_apply, ← iterDeriv_sub, hdiff]
          exact hkill
        exact (sub_eq_zero.mp hsub0).symm
      rw [hsame, ih (Nat.succ_pos k)]
      rw [← QuotientAddGroup.mk_neg]
      have h1 : (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) + ((-1 : ℤ) : ℝ) := by norm_num
      rw [h1, QuotientAddGroup.mk_add, unitAddCircle_int_eq_zero, add_zero]

/-- Example 3.6 (`example:cubic_polynomials`): for `n ≥ 1` and `k ≥ 1`, `x ↦ |x| / 2^k` on `𝔽_2^n`
has exact nonclassical degree `k`. -/
theorem nonclassicalDegree_weight_div_pow_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    nonclassicalDegree
      (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) = k := by
  rw [nonclassicalDegree_eq_iff]
  refine ⟨isNonclassicalPoly_weight_div_pow_two n k, ?_⟩
  intro m hm hPm
  have hPm' : IsNonclassicalPoly (k - 1)
      (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) :=
    isNonclassicalPoly_mono (by omega) hPm
  have h0 := (isNonclassicalPoly_iff (k - 1) _).mp hPm' (fun _ ↦ Pi.single ⟨0, hn⟩ (1 : ZMod 2)) 0
  have hhalf : iterDeriv (fun _ : Fin (k - 1 + 1) ↦ Pi.single ⟨0, hn⟩ (1 : ZMod 2))
      (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ k : ℝ) : ℝ) : UnitAddCircle)) 0 =
      (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) := by
    have hk_eq : k - 1 + 1 = k := by omega
    have hcast : ∀ {a b : ℕ} (hab : a = b) (v : Fin n → ZMod 2)
        (P : (Fin n → ZMod 2) → UnitAddCircle),
        iterDeriv (fun _ : Fin a ↦ v) P 0 = iterDeriv (fun _ : Fin b ↦ v) P 0 := by
      intro a b hab v P; subst hab; rfl
    rw [hcast hk_eq]
    exact iterDeriv_const_single_weight_div_pow_two (n := n) ⟨0, hn⟩ k hk 0
  rw [hhalf] at h0
  have h2 : ZMod.toAddCircle (1 : ZMod 2) = 0 := by
    rw [ZMod.toAddCircle_apply]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hv1]
    simpa using h0
  exact absurd (ZMod.toAddCircle_eq_zero.mp h2) (by decide)

/-- Example 3.6 (`example:cubic_polynomials`): for `n ≥ 1`, `x ↦ |x| / 4` on `𝔽_2^n` is not a
classical polynomial of any degree. -/
theorem weight_div_four_not_classical {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ¬ IsClassicalPoly d
      (fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / 4 : ℝ) : UnitAddCircle)) := by
  intro hC
  rw [isClassicalPoly_iff] at hC
  rcases hC with ⟨f, _, hf⟩
  have h1 := hf (Pi.single ⟨0, hn⟩ 1)
  have hw : vecWeight (Pi.single ⟨0, hn⟩ (1 : ZMod 2)) = 1 := by
    rw [vecWeight_eq_sum, Finset.sum_eq_single ⟨0, hn⟩]
    · simp; rfl
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hw] at h1
  have h2 : (2 : ℕ) • ((((1 : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) = 0 := by
    rw [h1, ← map_nsmul]
    have hzero : (2 : ℕ) • MvPolynomial.eval (Pi.single ⟨0, hn⟩ (1 : ZMod 2)) f = 0 := by
      rw [nsmul_eq_mul]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    rw [hzero, map_zero]
  have hhalf : (2 : ℕ) • ((((1 : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) =
      ZMod.toAddCircle (1 : ZMod 2) := by
    rw [ZMod.toAddCircle_apply, ← QuotientAddGroup.mk_nsmul]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hv1]
    congr 1
    norm_num
  rw [hhalf] at h2
  exact absurd (ZMod.toAddCircle_eq_zero.mp h2) (by decide)

/-- The `n`-qubit magic-state phase polynomial `|x| / 8` (`eq:magicstate_p_2`) has degree at most
`3`, and exact degree `3` when `n ≥ 1`. -/
theorem isNonclassicalPoly_magicPoly2 (n : ℕ) : IsNonclassicalPoly 3 (magicPoly2 n) := by
  have heq : magicPoly2 n =
      fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ 3 : ℝ) : ℝ) : UnitAddCircle) := by
    ext x
    rw [magicPoly2_apply]
    norm_num
  rw [heq]
  exact isNonclassicalPoly_weight_div_pow_two n 3

theorem nonclassicalDegree_magicPoly2 {n : ℕ} (hn : 1 ≤ n) :
    nonclassicalDegree (magicPoly2 n) = 3 := by
  have heq : magicPoly2 n =
      fun x : Fin n → ZMod 2 ↦ (((vecWeight x : ℝ) / (2 ^ 3 : ℝ) : ℝ) : UnitAddCircle) := by
    ext x
    rw [magicPoly2_apply]
    norm_num
  rw [heq]
  exact nonclassicalDegree_weight_div_pow_two hn (by omega)

/-- Example 3.6 (`example:cubic_polynomials`): the `n`-qutrit magic-state phase polynomial
`P(x) = |x| / 9` (`eq:magicstate_p3`) on `𝔽_3^n` has nonclassical degree at most `3`. -/
theorem isNonclassicalPoly_magicPoly3 (n : ℕ) : IsNonclassicalPoly 3 (magicPoly3 n) := by
  rw [isNonclassicalPoly_succ_iff]
  intro h
  let f : MvPolynomial (Fin n) (ZMod 3) :=
    ∑ i : Fin n,
      (MvPolynomial.X i ^ 2 * MvPolynomial.C (h i) +
        MvPolynomial.X i * MvPolynomial.C (h i ^ 2) -
        MvPolynomial.C (2 : ZMod 3) * MvPolynomial.X i * MvPolynomial.C (h i))
  have hderiv : addDeriv h (magicPoly3 n) =
      (fun _ ↦ magicPoly3 n h) + (fun x ↦ ZMod.toAddCircle (MvPolynomial.eval x f)) := by
    ext x
    simp only [addDeriv_apply, Pi.add_apply, magicPoly3_eq_toAddCircle]
    rw [← map_sub]
    have hcoord : ∀ i : Fin n,
        (((x i + h i).val : ℤ) - ((x i).val : ℤ) : ZMod 9) =
        ((h i).val : ZMod 9) +
          3 * ((((x i ^ 2 * h i + x i * h i ^ 2 - 2 * x i * h i : ZMod 3).val : ℕ) : ZMod 9)) := by
      intro i
      generalize ha : x i = a
      generalize hb : h i = b
      fin_cases a <;> fin_cases b <;> decide
    have hsum9 : ((vecWeight (x + h) : ZMod 9) - (vecWeight x : ZMod 9)) =
        (vecWeight h : ZMod 9) +
          3 * (((MvPolynomial.eval x f : ZMod 3).val : ℕ) : ZMod 9) := by
      have hLHS : ((vecWeight (x + h) : ZMod 9) - (vecWeight x : ZMod 9)) =
          ∑ i : Fin n, ((((x i + h i).val : ℤ) - ((x i).val : ℤ) : ZMod 9)) := by
        simp only [vecWeight_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Int.cast_natCast,
          Pi.add_apply]
      rw [hLHS]
      have hR : ∑ i : Fin n, ((((x i + h i).val : ℤ) - ((x i).val : ℤ) : ZMod 9)) =
          (vecWeight h : ZMod 9) +
            ∑ i : Fin n,
              3 * ((((x i ^ 2 * h i + x i * h i ^ 2 - 2 * x i * h i : ZMod 3).val : ℕ) :
                ZMod 9)) := by
        simp only [hcoord, Finset.sum_add_distrib, vecWeight_eq_sum, Nat.cast_sum]
      rw [hR]
      congr 1
      rw [← Finset.mul_sum]
      have heval : MvPolynomial.eval x f =
          ∑ i : Fin n, (x i ^ 2 * h i + x i * h i ^ 2 - 2 * x i * h i) := by
        simp [f, map_sum, map_sub, map_add, map_mul, mul_assoc]
      rw [heval]
      have hmod3 : ∀ s : Finset (Fin n), ∀ g : Fin n → ZMod 3,
          (3 : ZMod 9) * (∑ i ∈ s, ((g i).val : ZMod 9)) =
            (3 : ZMod 9) * (((∑ i ∈ s, g i).val : ℕ) : ZMod 9) := by
        intro s g
        have hcong : (∑ i ∈ s, (g i).val) ≡ (∑ i ∈ s, g i).val [MOD 3] := by
          rw [Nat.ModEq, ← ZMod.val_natCast (n := 3), ← ZMod.val_natCast (n := 3)]
          simp
        have h9 : (3 * ∑ i ∈ s, (g i).val) ≡ (3 * (∑ i ∈ s, g i).val) [MOD 9] := by
          simpa using hcong.mul_left' 3
        have hz := (ZMod.natCast_eq_natCast_iff _ _ 9).mpr h9
        simpa [Nat.cast_mul, Nat.cast_sum] using hz
      exact hmod3 Finset.univ (fun i ↦ x i ^ 2 * h i + x i * h i ^ 2 - 2 * x i * h i)
    rw [hsum9, map_add]
    congr 1
    have hmul3 : ZMod.toAddCircle ((3 : ZMod 9) * (((MvPolynomial.eval x f).val : ℕ) : ZMod 9)) =
        (((MvPolynomial.eval x f).val : ℝ) / (3 : ℝ) : ℝ) := by
      have hcast : (3 : ZMod 9) * (((MvPolynomial.eval x f).val : ℕ) : ZMod 9) =
          ((3 * (MvPolynomial.eval x f).val : ℕ) : ZMod 9) := by push_cast; ring
      rw [hcast, ZMod.toAddCircle_natCast]
      congr 1
      push_cast
      ring
    rw [hmul3, ZMod.toAddCircle_apply]
    norm_num
  rw [hderiv]
  refine isNonclassicalPoly_add (isNonclassicalPoly_const 2 _) ?_
  refine isClassicalPoly_imp_isNonclassicalPoly ((isClassicalPoly_iff 2 _).mpr ⟨f, ?_, fun _ ↦ rfl⟩)
  dsimp only [f]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have := totalDegree_X_le (R := ZMod 3) i
      omega
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      have := totalDegree_X_le (R := ZMod 3) i
      omega
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have := totalDegree_X_le (R := ZMod 3) i
    omega

/-- Example 3.6 (`example:cubic_polynomials`): for `n ≥ 1`, `magicPoly3 n` (`|x|/9` on `𝔽_3^n`)
has exact nonclassical degree `3`. -/
theorem nonclassicalDegree_magicPoly3 {n : ℕ} (hn : 1 ≤ n) :
    nonclassicalDegree (magicPoly3 n) = 3 := by
  change nonclassicalDegree (magicPoly3 n) = ((3 : ℕ) : ℕ∞)
  rw [nonclassicalDegree_eq_iff]
  refine ⟨isNonclassicalPoly_magicPoly3 n, ?_⟩
  intro k hk hPk
  have hP2 : IsNonclassicalPoly 2 (magicPoly3 n) := isNonclassicalPoly_mono (by omega) hPk
  let e0 : Fin n → ZMod 3 := Pi.single ⟨0, hn⟩ 1
  have h0 := (isNonclassicalPoly_iff 2 _).mp hP2 (fun _ : Fin 3 ↦ e0) 0
  simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply] at h0
  have hval : ∀ c : ZMod 3, magicPoly3 n (c • e0) = ZMod.toAddCircle ((c.val : ℕ) : ZMod 9) := by
    intro c
    rw [magicPoly3_eq_toAddCircle]
    congr 1
    rw [vecWeight_eq_sum, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [e0]
    · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have h00 : (0 : Fin n → ZMod 3) = (0 : ZMod 3) • e0 := by simp
  have h01 : (0 : Fin n → ZMod 3) + e0 = (1 : ZMod 3) • e0 := by simp
  have h02 : (0 : Fin n → ZMod 3) + e0 + e0 = (2 : ZMod 3) • e0 := by
    ext i
    simp only [zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply]
    split_ifs <;> decide
  have h03 : (0 : Fin n → ZMod 3) + e0 + e0 + e0 = (0 : ZMod 3) • e0 := by
    ext i
    simp only [zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, e0, Pi.single_apply]
    split_ifs <;> decide
  rw [h03, h02, h01, h00, hval, hval, hval] at h0
  have hcalc : ZMod.toAddCircle (((0 : ZMod 3).val : ℕ) : ZMod 9) -
      ZMod.toAddCircle (((2 : ZMod 3).val : ℕ) : ZMod 9) -
      (ZMod.toAddCircle (((2 : ZMod 3).val : ℕ) : ZMod 9) -
        ZMod.toAddCircle (((1 : ZMod 3).val : ℕ) : ZMod 9)) -
      (ZMod.toAddCircle (((2 : ZMod 3).val : ℕ) : ZMod 9) -
        ZMod.toAddCircle (((1 : ZMod 3).val : ℕ) : ZMod 9) -
        (ZMod.toAddCircle (((1 : ZMod 3).val : ℕ) : ZMod 9) -
          ZMod.toAddCircle (((0 : ZMod 3).val : ℕ) : ZMod 9))) =
      ZMod.toAddCircle (6 : ZMod 9) := by
    simp only [← map_sub]
    congr 1
  rw [hcalc] at h0
  exact absurd (ZMod.toAddCircle_eq_zero.mp h0) (by decide)

/-- Classical cubic polynomial `magicPolyOdd p n P₁` (`eq:magicstate_p5`) has nonclassical degree
at most `3`. -/
theorem isNonclassicalPoly_magicPolyOdd {p n : ℕ} [NeZero p] {P₁ : Polynomial (ZMod p)}
    (hdeg : P₁.natDegree ≤ 3) :
    IsNonclassicalPoly 3 (magicPolyOdd p n P₁) := by
  refine isClassicalPoly_imp_isNonclassicalPoly ((isClassicalPoly_iff 3 _).mpr ?_)
  let f : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ k ∈ Finset.range 4, MvPolynomial.C (P₁.coeff k) * MvPolynomial.X i ^ k
  refine ⟨f, ?_, fun x ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    have hk3 : k ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hX := totalDegree_X_le (R := ZMod p) i
    exact le_trans (Nat.mul_le_mul_left k hX) (by omega)
  · rw [magicPolyOdd_apply]
    congr 1
    simp only [f, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (by omega : 3 < 4))]

/-- For prime `p > 3`, `n ≥ 1`, and a univariate polynomial `P₁ ∈ 𝔽_p[X]` of degree `3`,
`magicPolyOdd p n P₁` has exact nonclassical degree `3`. -/
theorem nonclassicalDegree_magicPolyOdd {p n : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    (hn : 1 ≤ n) {P₁ : Polynomial (ZMod p)} (hdeg : P₁.natDegree = 3) :
    nonclassicalDegree (magicPolyOdd p n P₁) = 3 := by
  change nonclassicalDegree (magicPolyOdd p n P₁) = ((3 : ℕ) : ℕ∞)
  rw [nonclassicalDegree_eq_iff]
  refine ⟨isNonclassicalPoly_magicPolyOdd (le_of_eq hdeg), ?_⟩
  intro k hk hPk
  have hP2 : IsNonclassicalPoly 2 (magicPolyOdd p n P₁) := isNonclassicalPoly_mono (by omega) hPk
  let e0 : Fin n → ZMod p := Pi.single ⟨0, hn⟩ 1
  have h0 := (isNonclassicalPoly_iff 2 _).mp hP2 (fun _ : Fin 3 ↦ e0) 0
  simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply, magicPolyOdd_apply, ← map_sub] at h0
  have hval0 := ZMod.toAddCircle_eq_zero.mp h0
  have heval_c : ∀ c : ZMod p,
      ∑ i : Fin n, P₁.eval ((c • e0) i) =
        P₁.eval c + ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), P₁.eval 0 := by
    intro c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    congr 1
    · simp [e0]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [e0, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  have h00 : (0 : Fin n → ZMod p) = (0 : ZMod p) • e0 := by simp
  have h01 : (0 : Fin n → ZMod p) + e0 = (1 : ZMod p) • e0 := by simp
  have h02 : (0 : Fin n → ZMod p) + e0 + e0 = (2 : ZMod p) • e0 := by
    ext i
    simp only [zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply]
    split_ifs <;> ring
  have h03 : (0 : Fin n → ZMod p) + e0 + e0 + e0 = (3 : ZMod p) • e0 := by
    ext i
    simp only [zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply]
    split_ifs <;> ring
  rw [h03, h02, h01, h00, heval_c, heval_c, heval_c, heval_c] at hval0
  have h3diff : P₁.eval 3 - P₁.eval 2 - (P₁.eval 2 - P₁.eval 1) -
      (P₁.eval 2 - P₁.eval 1 - (P₁.eval 1 - P₁.eval 0)) = 6 * P₁.coeff 3 := by
    have hP₁ : ∀ t : ZMod p,
        P₁.eval t = P₁.coeff 0 + P₁.coeff 1 * t + P₁.coeff 2 * t ^ 2 + P₁.coeff 3 * t ^ 3 := by
      intro t
      rw [Polynomial.eval_eq_sum_range' (by omega : P₁.natDegree < 4)]
      simp [Finset.sum_range_succ]
    rw [hP₁ 3, hP₁ 2, hP₁ 1, hP₁ 0]
    ring
  have h6c : (6 : ZMod p) * P₁.coeff 3 = 0 := by
    rw [← h3diff]
    linear_combination hval0
  have hc3_ne : P₁.coeff 3 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h] at hdeg; simp at hdeg)
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hpr := hp.out
    interval_cases p
    · exact absurd hpr (by decide)
    · omega
    · exact absurd hpr (by decide)
  exact absurd (mul_eq_zero.mp h6c) (by simp [h6_ne, hc3_ne])

end Examples

/-! ### Lemma 3.8 (`lem:nonclassical_degree_1_are_classical`) and Quadratic Forms -/

section DegreeOneAndQuadratic

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Lemma 3.8 (`lem:nonclassical_degree_1_are_classical`): every nonclassical polynomial
`P : 𝔽_p^n → 𝕋` of degree at most `1` is classical up to a constant shift, i.e.,
`P(x) = α + ι(⟨v, x⟩)` for some `α ∈ 𝕋` and `v ∈ 𝔽_p^n`. -/
theorem nonclassical_degree_one_eq_linear_add_const
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly 1 P) :
    ∃ (α : UnitAddCircle) (v : Fin n → ZMod p),
      ∀ x : Fin n → ZMod p, P x = α + ZMod.toAddCircle (v ⬝ᵥ x) := by
  let Q : (Fin n → ZMod p) → UnitAddCircle := fun x ↦ P x - P 0
  have hQ_add : ∀ x y : Fin n → ZMod p, Q (x + y) = Q x + Q y := by
    intro x y
    have h2 := (isNonclassicalPoly_iff 1 P).mp hP (Fin.cons x (Fin.cons y Fin.elim0)) 0
    simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply, Fin.cons_zero, Fin.cons_succ,
      zero_add] at h2
    have h2' : P (x + y) - P x = P y - P 0 := sub_eq_zero.mp (by simpa [add_comm] using h2)
    simp only [Q]
    calc
      P (x + y) - P 0 = (P (x + y) - P x) + (P x - P 0) := by abel
      _ = (P y - P 0) + (P x - P 0) := by rw [h2']
      _ = (P x - P 0) + (P y - P 0) := by abel
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQ_nsmul : ∀ (m : ℕ) (x : Fin n → ZMod p), Q (m • x) = m • Q x := by
    intro m x
    induction m with
    | zero => simp [hQ0]
    | succ m ih => rw [add_nsmul, one_nsmul, hQ_add, ih, add_nsmul, one_nsmul]
  have hQ_p : ∀ x : Fin n → ZMod p, p • Q x = 0 := by
    intro x
    rw [← hQ_nsmul]
    have hpx : p • x = 0 := by ext k; simp
    rw [hpx, hQ0]
  choose v hv using fun k : Fin n ↦
    exists_toAddCircle_of_nsmul_eq_zero (p := p) (hQ_p (Pi.single k 1))
  refine ⟨P 0, v, fun x ↦ ?_⟩
  have hdecomp : x = ∑ k : Fin n, (x k).val • Pi.single k (1 : ZMod p) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same, nsmul_eq_mul]
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hQ_sum : ∀ s : Finset (Fin n), ∀ f : Fin n → Fin n → ZMod p,
      Q (∑ k ∈ s, f k) = ∑ k ∈ s, Q (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hQ0]
    | insert a s ha ih => rw [Finset.sum_insert ha, hQ_add, ih, Finset.sum_insert ha]
  have hQx : Q x = ZMod.toAddCircle (v ⬝ᵥ x) := by
    conv_lhs => rw [hdecomp]
    rw [hQ_sum]
    simp only [hQ_nsmul, ← hv, ← map_nsmul, ← map_sum]
    congr 1
    simp [dotProduct, nsmul_eq_mul, mul_comm]
  have hPx : P x = P 0 + Q x := by simp [Q]
  rw [hPx, hQx]

/-- Lemma 3.8 (`lem:nonclassical_degree_1_are_classical`) stated directly in terms of
`IsClassicalPoly 1`: every nonclassical polynomial of degree at most `1` equals a constant shift
plus a classical polynomial of degree at most `1`. -/
theorem nonclassical_degree_one_eq_classical_add_const
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly 1 P) :
    ∃ (α : UnitAddCircle) (Q : (Fin n → ZMod p) → UnitAddCircle),
      IsClassicalPoly 1 Q ∧ ∀ x : Fin n → ZMod p, P x = α + Q x := by
  rcases nonclassical_degree_one_eq_linear_add_const hP with ⟨α, v, hPv⟩
  refine ⟨α, fun x ↦ ZMod.toAddCircle (v ⬝ᵥ x), (isClassicalPoly_iff 1 _).mpr ?_, hPv⟩
  refine ⟨∑ k : Fin n, MvPolynomial.C (v k) * MvPolynomial.X k, ?_, fun x ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le k
  · simp [dotProduct, map_sum, map_mul]

/-- Pulling back a quadratic form `Q : H → G` on an affine subspace `H ⊆ 𝔽_p^n` along an affine
parameterization `A : 𝔽_p^m → H` followed by any homomorphism `φ : G →+ 𝕋` yields a nonclassical
polynomial of degree at most `2` on `𝔽_p^m` (Section 3.2). -/
theorem isNonclassicalPoly_of_isQuadraticFormOn {m : ℕ} {G : Type*} [AddCommGroup G]
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} {Q : H → G}
    (hQ : IsQuadraticFormOn H Q)
    (A : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p))
    (hA : ∀ y, A y ∈ H)
    (φ : G →+ UnitAddCircle) :
    IsNonclassicalPoly 2 (fun y ↦ φ (Q ⟨A y, hA y⟩)) := by
  rw [isNonclassicalPoly_iff]
  intro h x
  have hmap_add : ∀ y u : Fin m → ZMod p, A (y + u) = A y + A.linear u := by
    intro y u
    have ha := A.map_vadd y u
    simpa [vadd_eq_add, add_comm] using ha
  have hdir : ∀ v : Fin m → ZMod p, A.linear v ∈ H.direction := by
    intro v
    have h1 : A (0 + v) -ᵥ A 0 ∈ H.direction :=
      AffineSubspace.vsub_mem_direction (hA (0 + v)) (hA 0)
    rw [hmap_add 0 v, vsub_eq_sub, add_sub_cancel_left] at h1
    exact h1
  let d₁ : H.direction := ⟨A.linear (h 1), hdir (h 1)⟩
  let d₂ : H.direction := ⟨A.linear (h 2), hdir (h 2)⟩
  have hinner : ∀ y : Fin m → ZMod p,
      iterDeriv (fun i : Fin 2 ↦ h i.succ) (fun z ↦ φ (Q ⟨A z, hA z⟩)) y =
        φ (affineAddDeriv d₁ (affineAddDeriv d₂ Q) ⟨A y, hA y⟩) := by
    intro y
    simp only [iterDeriv_succ, iterDeriv_zero, addDeriv_apply]
    have h01 : A (y + h 2 + h 1) = A y + d₁.1 + d₂.1 := by
      rw [hmap_add, hmap_add]; dsimp only [d₁, d₂]; abel
    have h02 : A (y + h 1) = A y + d₁.1 := hmap_add y (h 1)
    have h03 : A (y + h 2) = A y + d₂.1 := hmap_add y (h 2)
    have hm1 : A y + d₁.1 ∈ H := by
      have : d₁.1 +ᵥ A y ∈ H := AffineSubspace.vadd_mem_of_mem_direction d₁.2 (hA y)
      simpa [vadd_eq_add, add_comm] using this
    have hm2 : A y + d₂.1 ∈ H := by
      have : d₂.1 +ᵥ A y ∈ H := AffineSubspace.vadd_mem_of_mem_direction d₂.2 (hA y)
      simpa [vadd_eq_add, add_comm] using this
    have hm12 : (A y + d₁.1) + d₂.1 ∈ H := by
      have : d₂.1 +ᵥ (d₁.1 +ᵥ A y) ∈ H :=
        AffineSubspace.vadd_mem_of_mem_direction d₂.2
          (AffineSubspace.vadd_mem_of_mem_direction d₁.2 (hA y))
      simpa [vadd_eq_add, add_comm, add_assoc] using this
    rw [affineAddDeriv_apply d₁ (affineAddDeriv d₂ Q) ⟨A y, hA y⟩ hm1,
      affineAddDeriv_apply d₂ Q ⟨A y + d₁.1, hm1⟩ hm12,
      affineAddDeriv_apply d₂ Q ⟨A y, hA y⟩ hm2,
      map_sub, map_sub, map_sub]
    have hs1 : (⟨A (y + h 2 + h 1), hA (y + h 2 + h 1)⟩ : H) = ⟨(A y + d₁.1) + d₂.1, hm12⟩ := by
      apply Subtype.ext; dsimp only; exact h01
    have hs2 : (⟨A (y + h 1), hA (y + h 1)⟩ : H) = ⟨A y + d₁.1, hm1⟩ := by
      apply Subtype.ext; dsimp only; exact h02
    have hs3 : (⟨A (y + h 2), hA (y + h 2)⟩ : H) = ⟨A y + d₂.1, hm2⟩ := by
      apply Subtype.ext; dsimp only; exact h03
    have hfin0 : h (Fin.succ 0) = h 1 := rfl
    have hfin1 : h (Fin.succ 0).succ = h 2 := rfl
    have hcomm : y + h 1 + h 2 = y + h 2 + h 1 := by abel
    have hs1' : (⟨A (y + h 1 + h 2), hA (y + h 1 + h 2)⟩ : H) = ⟨(A y + d₁.1) + d₂.1, hm12⟩ := by
      apply Subtype.ext; dsimp only; rw [hcomm, h01]
    have hs1'' : (⟨A (y + h (Fin.succ 0) + h (Fin.succ 0).succ),
        hA (y + h (Fin.succ 0) + h (Fin.succ 0).succ)⟩ : H) = ⟨(A y + d₁.1) + d₂.1, hm12⟩ := by
      apply Subtype.ext; dsimp only; rw [hfin0, hfin1, hcomm, h01]
    have hs2'' : (⟨A (y + h (Fin.succ 0)), hA (y + h (Fin.succ 0))⟩ : H) =
        ⟨A y + d₁.1, hm1⟩ := by
      apply Subtype.ext; dsimp only; rw [hfin0, h02]
    have hs3'' : (⟨A (y + h (Fin.succ 0).succ), hA (y + h (Fin.succ 0).succ)⟩ : H) =
        ⟨A y + d₂.1, hm2⟩ := by
      apply Subtype.ext; dsimp only; rw [hfin1, h03]
    rw [congrArg Q hs1'', congrArg Q hs2'', congrArg Q hs3'']
  rw [iterDeriv_succ, addDeriv_apply, hinner, hinner,
    (isQuadraticFormOn_iff H Q).mp hQ d₁ d₂ ⟨A (x + h 0), hA (x + h 0)⟩ ⟨A x, hA x⟩, sub_self]

/-- For `p = 2` and any `ZMod 8`-valued quadratic form `Q` on a nonempty affine subspace
`H ⊆ 𝔽_2^n` (Definition 3.1), `Q(x) - Q(x₀)` lies in `2 • ZMod 8` (corresponding to
`(1/4)ℤ/ℤ ⊆ (1/8)ℤ/ℤ`, Section 3.2). -/
theorem quadraticForm_zmod8_range_shifted {n : ℕ}
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {Q : H → ZMod 8}
    (hQ : IsQuadraticFormOn H Q) (x₀ x : H) :
    ∃ a : ZMod 4, ZMod.toAddCircle a = ZMod.toAddCircle (Q x) - ZMod.toAddCircle (Q x₀) := by
  let h : H.direction := ⟨x.1 - x₀.1, by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction x.2 x₀.2⟩
  have hx₀h : x₀.1 + h.1 = x.1 := by simp [h]
  have hxh : x.1 + h.1 = x₀.1 := by
    ext i
    simp only [h, Pi.add_apply, Pi.sub_apply]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have : x.1 i + (x.1 i - x₀.1 i) = (2 : ZMod 2) * x.1 i - x₀.1 i := by ring
    rw [this, h2, zero_mul, zero_sub]
    have hlt := ZMod.val_lt (x₀.1 i)
    interval_cases hv : (x₀.1 i).val
    · have hz : x₀.1 i = 0 := (ZMod.val_eq_zero _).mp hv
      rw [hz]; decide
    · have hz : x₀.1 i = 1 := by rw [← ZMod.natCast_zmod_val (x₀.1 i), hv]; rfl
      rw [hz]; decide
  have hconst := (isQuadraticFormOn_iff H Q).mp hQ h h x x₀
  have hm1 : x.1 + h.1 ∈ H := by rw [hxh]; exact x₀.2
  have hm2 : x₀.1 + h.1 ∈ H := by rw [hx₀h]; exact x.2
  have hm3 : (x.1 + h.1) + h.1 ∈ H := by rw [hxh, hx₀h]; exact x.2
  have hm4 : (x₀.1 + h.1) + h.1 ∈ H := by rw [hx₀h, hxh]; exact x₀.2
  rw [affineAddDeriv_apply h _ x hm1, affineAddDeriv_apply h _ x₀ hm2,
    affineAddDeriv_apply h Q ⟨x.1 + h.1, hm1⟩ hm3, affineAddDeriv_apply h Q x hm1,
    affineAddDeriv_apply h Q ⟨x₀.1 + h.1, hm2⟩ hm4, affineAddDeriv_apply h Q x₀ hm2] at hconst
  have h1 : (⟨x.1 + h.1, hm1⟩ : H) = x₀ := Subtype.ext hxh
  have h2 : (⟨x₀.1 + h.1, hm2⟩ : H) = x := Subtype.ext hx₀h
  have h3 : (⟨(⟨x.1 + h.1, hm1⟩ : H).1 + h.1, hm3⟩ : H) = x := by
    apply Subtype.ext; dsimp only; rw [hxh, hx₀h]
  have h4 : (⟨(⟨x₀.1 + h.1, hm2⟩ : H).1 + h.1, hm4⟩ : H) = x₀ := by
    apply Subtype.ext; dsimp only; rw [hx₀h, hxh]
  rw [congrArg Q h3, congrArg Q h4, congrArg Q h1, congrArg Q h2] at hconst
  have h4zero : (4 : ZMod 8) * (Q x - Q x₀) = 0 := by
    have hsub : ((Q x - Q x₀) - (Q x₀ - Q x)) - ((Q x₀ - Q x) - (Q x - Q x₀)) = 0 :=
      sub_eq_zero.mpr hconst
    have hring : ((Q x - Q x₀) - (Q x₀ - Q x)) - ((Q x₀ - Q x) - (Q x - Q x₀)) =
        (4 : ZMod 8) * (Q x - Q x₀) := by ring
    rwa [hring] at hsub
  have heven : ∃ a : ZMod 4, ZMod.toAddCircle a = ZMod.toAddCircle (Q x - Q x₀) := by
    generalize hz : Q x - Q x₀ = z at h4zero
    have hlt := ZMod.val_lt z
    interval_cases hv : z.val
    · have hz0 : z = 0 := (ZMod.val_eq_zero z).mp hv
      exact ⟨0, by simp [hz0]⟩
    · exfalso
      have hz1 : z = 1 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
      rw [hz1] at h4zero; exact absurd h4zero (by decide)
    · have hz2 : z = ((2 : ℕ) : ZMod 8) := by rw [← ZMod.natCast_zmod_val z, hv]
      refine ⟨((1 : ℕ) : ZMod 4), ?_⟩
      rw [hz2, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]; norm_num
    · exfalso
      have hz3 : z = 3 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
      rw [hz3] at h4zero; exact absurd h4zero (by decide)
    · have hz4 : z = ((4 : ℕ) : ZMod 8) := by rw [← ZMod.natCast_zmod_val z, hv]
      refine ⟨((2 : ℕ) : ZMod 4), ?_⟩
      rw [hz4, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]; norm_num
    · exfalso
      have hz5 : z = 5 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
      rw [hz5] at h4zero; exact absurd h4zero (by decide)
    · have hz6 : z = ((6 : ℕ) : ZMod 8) := by rw [← ZMod.natCast_zmod_val z, hv]
      refine ⟨((3 : ℕ) : ZMod 4), ?_⟩
      rw [hz6, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]; norm_num
    · exfalso
      have hz7 : z = 7 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
      rw [hz7] at h4zero; exact absurd h4zero (by decide)
  simpa [map_sub] using heven

end DegreeOneAndQuadratic

end Papers.arxiv_2107_10551

end
