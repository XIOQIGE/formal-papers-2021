module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2111_02589.PauliStrings

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Jordan-Wigner Fermionic Operators, CAR, and Hidden `SU(2)` Identity

This module formalizes Section II.A–II.C of `arXiv:2111.02589`:
* The Jordan-Wigner representation of fermionic creation and annihilation operators
  (`main.tex:214`) and proof of the canonical anticommutation relations (``,
  `main.tex:118`).
* General rank-`n` UCC excitation operators (``, `main.tex:88`) and the hidden
  `SU(2)` identities (``, ``,
  ``, `main.tex:172-192`).
* Exact action of `uccExcitation` and `uccFactor` on computational basis kets (`main.tex:193`).

## Main definitions

* `Papers.arxiv_2111_02589.jwAnnihilate`, `Papers.arxiv_2111_02589.jwCreate`,
  `Papers.arxiv_2111_02589.jwNumber`: Jordan-Wigner fermionic operators on `N` qubits.
* `Papers.arxiv_2111_02589.uccExcitation`, `Papers.arxiv_2111_02589.uccGenerator`,
  `Papers.arxiv_2111_02589.uccFactor`: rank-`n` UCC operators and factorized exponentials.

## Main results

* `Papers.arxiv_2111_02589.jwAnnihilate_anticomm`,
  `Papers.arxiv_2111_02589.jwCreate_anticomm`,
  `Papers.arxiv_2111_02589.jwAnnihilate_jwCreate_anticomm`: CAR (``).
* `Papers.arxiv_2111_02589.uccHermitian_sq`, `Papers.arxiv_2111_02589.uccHermitian_cube`,
  `Papers.arxiv_2111_02589.uccFactor_eq_su2_identity`: hidden `SU(2)` identity for any rank.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex
open scoped BigOperators

/-! ### Jordan-Wigner fermionic operators and CAR (`main.tex:118, 214`) -/

/-- Jordan-Wigner `X`-branch Pauli string `X_j ⊗ ⨂_{m > j} Z_m` (`main.tex:214`). -/
def jwXString (N : ℕ) (j : Fin N) : PauliString N :=
  fun m ↦ if m = j then .X else if j < m then .Z else .I

/-- Jordan-Wigner `Y`-branch Pauli string `Y_j ⊗ ⨂_{m > j} Z_m` (`main.tex:214`). -/
def jwYString (N : ℕ) (j : Fin N) : PauliString N :=
  fun m ↦ if m = j then .Y else if j < m then .Z else .I

/-- Single-qubit Pauli-`Z` string `Z_j` on `N` qubits. -/
def jwZString (N : ℕ) (j : Fin N) : PauliString N :=
  fun m ↦ if m = j then .Z else .I

/-- Jordan-Wigner parity sign `∏_{m > j} (-1)^{x_m}` on computational basis state `x`. -/
def jwSign (N : ℕ) (j : Fin N) (x : Fin N → Bool) : ℂ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ j < m), if x m then (-1 : ℂ) else 1

/-- Jordan-Wigner fermionic annihilation operator
`a_j = (1 / 2) (X_j + i Y_j) ⊗ ⨂_{m > j} Z_m` (`main.tex:214`). -/
noncomputable def jwAnnihilate (N : ℕ) (j : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (pauliStringMatrix (jwXString N j) +
    Complex.I • pauliStringMatrix (jwYString N j))

/-- Jordan-Wigner fermionic creation operator
`a_j† = (1 / 2) (X_j - i Y_j) ⊗ ⨂_{m > j} Z_m` (`main.tex:214`). -/
noncomputable def jwCreate (N : ℕ) (j : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (pauliStringMatrix (jwXString N j) -
    Complex.I • pauliStringMatrix (jwYString N j))

/-- Fermionic number operator `n_j = a_j† a_j` (`main.tex:178`). -/
noncomputable def jwNumber (N : ℕ) (j : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  jwCreate N j * jwAnnihilate N j

/-- Creation is the Hermitian adjoint of annihilation: `a_j† = (a_j)ᴴ`. -/
theorem jwCreate_eq_conjTranspose (N : ℕ) (j : Fin N) :
    jwCreate N j = (jwAnnihilate N j)ᴴ := by
  simp only [jwAnnihilate, jwCreate, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    (pauliStringMatrix_isHermitian _).eq, star_div₀, star_one, star_ofNat, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- Annihilation is the Hermitian adjoint of creation: `a_j = (a_j†)ᴴ`. -/
theorem jwAnnihilate_eq_conjTranspose (N : ℕ) (j : Fin N) :
    jwAnnihilate N j = (jwCreate N j)ᴴ := by
  rw [jwCreate_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Every Jordan-Wigner parity sign squares to `1`. -/
theorem jwSign_mul_self (N : ℕ) (j : Fin N) (x : Fin N → Bool) :
    jwSign N j x * jwSign N j x = 1 := by
  rw [jwSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  cases x m <;> norm_num

/-- Updating orbital `j` does not change `jwSign N j`. -/
theorem jwSign_update_self (N : ℕ) (j : Fin N) (x : Fin N → Bool) (b : Bool) :
    jwSign N j (Function.update x j b) = jwSign N j x := by
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hlt : j < m := (Finset.mem_filter.mp hm).2
  have hne : m ≠ j := ne_of_gt hlt
  simp [Function.update_of_ne hne]

/-- Flipping an orbital `j > i` negates `jwSign N i`. -/
theorem jwSign_update_of_lt (N : ℕ) {i j : Fin N} (hij : i < j)
    (x : Fin N → Bool) (b : Bool) (hb : b ≠ x j) :
    jwSign N i (Function.update x j b) = -jwSign N i x := by
  have hjmem : j ∈ Finset.univ.filter (fun m : Fin N ↦ i < m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
  rw [jwSign, jwSign, ← Finset.mul_prod_erase _ _ hjmem, ← Finset.mul_prod_erase _ _ hjmem]
  have hrest :
      ∏ m ∈ (Finset.univ.filter (fun m : Fin N ↦ i < m)).erase j,
          (if Function.update x j b m then (-1 : ℂ) else 1) =
        ∏ m ∈ (Finset.univ.filter (fun m : Fin N ↦ i < m)).erase j,
          (if x m then (-1 : ℂ) else 1) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hrest, Function.update_self]
  cases hx : x j <;> cases b <;> simp_all

/-- Updating an orbital `j < i` does not change `jwSign N i`. -/
theorem jwSign_update_of_gt (N : ℕ) {i j : Fin N} (hji : j < i)
    (x : Fin N → Bool) (b : Bool) :
    jwSign N i (Function.update x j b) = jwSign N i x := by
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have him : i < m := (Finset.mem_filter.mp hm).2
  have hne : m ≠ j := ne_of_gt (lt_trans hji him)
  simp [Function.update_of_ne hne]

/-- Product of two Jordan-Wigner signs `jwSign N b x * jwSign N a x` for `a < b` collapses to
the parity on `[b]` and the open interval `(a, b)`. -/
theorem jwSign_mul_jwSign_of_lt (N : ℕ) {a b : Fin N} (hab : a < b) (x : Fin N → Bool) :
    jwSign N b x * jwSign N a x =
      (if x b then (-1 : ℂ) else 1) *
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ a < m ∧ m < b),
          if x m then (-1 : ℂ) else 1 := by
  have hset : Finset.univ.filter (fun m : Fin N ↦ a < m) =
      (Finset.univ.filter (fun m : Fin N ↦ b < m)) ∪
        (insert b (Finset.univ.filter (fun m : Fin N ↦ a < m ∧ m < b))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert]
    constructor
    · intro ham
      rcases lt_trichotomy m b with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨ham, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hgt
    · rintro (hgt | rfl | ⟨ham, _⟩)
      · exact lt_trans hab hgt
      · exact hab
      · exact ham
  have hdisj1 : Disjoint (Finset.univ.filter (fun m : Fin N ↦ b < m))
      (insert b (Finset.univ.filter (fun m : Fin N ↦ a < m ∧ m < b))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hbm : b < m := (Finset.mem_filter.mp hm1).2
    rcases Finset.mem_insert.mp hm2 with rfl | hm3
    · exact lt_irrefl _ hbm
    · exact lt_asymm hbm (Finset.mem_filter.mp hm3).2.2
  have hbnot : b ∉ Finset.univ.filter (fun m : Fin N ↦ a < m ∧ m < b) := by
    simp [Finset.mem_filter]
  nth_rw 2 [jwSign]
  rw [hset, Finset.prod_union hdisj1, Finset.prod_insert hbnot]
  change jwSign N b x * (jwSign N b x * ((if x b then (-1 : ℂ) else 1) * _)) = _
  rw [← mul_assoc, jwSign_mul_self, one_mul]

private lemma jw_tail_prod (N : ℕ) (j : Fin N) (y x : Fin N → Bool) :
    (∏ m ∈ Finset.univ.erase j,
        singlePauliMatrix (if j < m then .Z else .I) (y m) (x m)) =
      if ∀ m, m ≠ j → y m = x m then jwSign N j x else 0 := by
  split_ifs with hagree
  · rw [jwSign]
    have hsplit : Finset.univ.erase j =
        (Finset.univ.filter (fun m : Fin N ↦ j < m)) ∪
          (Finset.univ.filter (fun m : Fin N ↦ m < j)) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (fun m : Fin N ↦ j < m))
        (Finset.univ.filter (fun m : Fin N ↦ m < j)) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ j < m),
        singlePauliMatrix (if j < m then .Z else .I) (y m) (x m) =
        ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ j < m), if x m then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hlt : j < m := (Finset.mem_filter.mp hm).2
      have heq : y m = x m := hagree m (ne_of_gt hlt)
      simp [hlt, heq, Cslib.Quantum.pauliZ_apply]
    have hright : ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < j),
        singlePauliMatrix (if j < m then .Z else .I) (y m) (x m) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hlt : m < j := (Finset.mem_filter.mp hm).2
      have hnot : ¬ j < m := not_lt_of_gt hlt
      have heq : y m = x m := hagree m (ne_of_lt hlt)
      simp [hnot, heq]
    rw [hleft, hright, mul_one]
  · push Not at hagree
    obtain ⟨m, hmj, hne⟩ := hagree
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) ?_
    split_ifs <;> simp [Cslib.Quantum.pauliZ_apply, hne]

/-- Computational-basis matrix entry of the Jordan-Wigner annihilation operator `a_j`. -/
theorem jwAnnihilate_apply (N : ℕ) (j : Fin N) (y x : Fin N → Bool) :
    jwAnnihilate N j y x =
      if x j = true ∧ y = Function.update x j false then jwSign N j x else 0 := by
  simp only [jwAnnihilate, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    pauliStringMatrix_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have htailX : (∏ m ∈ Finset.univ.erase j,
      singlePauliMatrix (jwXString N j m) (y m) (x m)) =
      ∏ m ∈ Finset.univ.erase j,
        singlePauliMatrix (if j < m then .Z else .I) (y m) (x m) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp [jwXString, Finset.ne_of_mem_erase hm]
  have htailY : (∏ m ∈ Finset.univ.erase j,
      singlePauliMatrix (jwYString N j m) (y m) (x m)) =
      ∏ m ∈ Finset.univ.erase j,
        singlePauliMatrix (if j < m then .Z else .I) (y m) (x m) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp [jwYString, Finset.ne_of_mem_erase hm]
  rw [htailX, htailY, jw_tail_prod]
  have hhead : (1 / 2 : ℂ) * (singlePauliMatrix (jwXString N j j) (y j) (x j) +
      Complex.I * singlePauliMatrix (jwYString N j j) (y j) (x j)) =
      if x j = true ∧ y j = false then 1 else 0 := by
    simp only [jwXString, jwYString, ↓reduceIte, singlePauliMatrix_X, singlePauliMatrix_Y]
    cases hy : y j <;> cases hx : x j
    · simp [Cslib.Quantum.pauliX_apply, pauliY_apply]
    · simp [Cslib.Quantum.pauliX_apply, pauliY_apply]
      ring
    · simp [Cslib.Quantum.pauliX_apply, pauliY_apply]
    · simp [Cslib.Quantum.pauliX_apply, pauliY_apply]
  have hfac : (1 / 2 : ℂ) *
      (singlePauliMatrix (jwXString N j j) (y j) (x j) *
          (if ∀ m, m ≠ j → y m = x m then jwSign N j x else 0) +
        Complex.I * (singlePauliMatrix (jwYString N j j) (y j) (x j) *
          (if ∀ m, m ≠ j → y m = x m then jwSign N j x else 0))) =
      ((1 / 2 : ℂ) * (singlePauliMatrix (jwXString N j j) (y j) (x j) +
          Complex.I * singlePauliMatrix (jwYString N j j) (y j) (x j))) *
        (if ∀ m, m ≠ j → y m = x m then jwSign N j x else 0) := by ring
  rw [hfac, hhead]
  have hupd : (y = Function.update x j false) ↔ (y j = false ∧ ∀ m, m ≠ j → y m = x m) := by
    constructor
    · intro hy; subst hy
      exact ⟨Function.update_self _ _ _, fun m hm ↦ Function.update_of_ne hm _ _⟩
    · rintro ⟨hyj, hrest⟩
      funext m
      by_cases hm : m = j
      · subst hm; simp [hyj]
      · simp [Function.update_of_ne hm, hrest m hm]
  split_ifs <;> simp_all

/-- Computational-basis matrix entry of the Jordan-Wigner creation operator `a_j†`. -/
theorem jwCreate_apply (N : ℕ) (j : Fin N) (y x : Fin N → Bool) :
    jwCreate N j y x =
      if x j = false ∧ y = Function.update x j true then jwSign N j x else 0 := by
  rw [jwCreate_eq_conjTranspose, Matrix.conjTranspose_apply, jwAnnihilate_apply]
  have hstar : star (jwSign N j y) = jwSign N j y := by
    rw [jwSign, star_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    cases y m <;> simp
  have hiff : (y j = true ∧ x = Function.update y j false) ↔
      (x j = false ∧ y = Function.update x j true) := by
    constructor
    · rintro ⟨hyj, rfl⟩
      refine ⟨Function.update_self _ _ _, ?_⟩
      funext m
      by_cases hm : m = j
      · subst hm; simp [hyj]
      · simp [Function.update_of_ne hm]
    · rintro ⟨hxj, rfl⟩
      refine ⟨Function.update_self _ _ _, ?_⟩
      funext m
      by_cases hm : m = j
      · subst hm; simp [hxj]
      · simp [Function.update_of_ne hm]
  split_ifs with h1 h2 h2
  · rw [hstar, h2.2, jwSign_update_self]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · exact star_zero _

/-- `a_j * a_j = 0` (Pauli exclusion for annihilation). -/
@[simp] theorem jwAnnihilate_mul_self (N : ℕ) (j : Fin N) :
    jwAnnihilate N j * jwAnnihilate N j = 0 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [jwAnnihilate_apply, jwAnnihilate_apply]
  by_cases h : x j = true ∧ z = Function.update x j false <;> simp [h]

/-- `a_j† * a_j† = 0` (Pauli exclusion for creation). -/
@[simp] theorem jwCreate_mul_self (N : ℕ) (j : Fin N) :
    jwCreate N j * jwCreate N j = 0 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [jwCreate_apply, jwCreate_apply]
  by_cases h : x j = false ∧ z = Function.update x j true <;> simp [h]

/-- Canonical anticommutation relation `{a_i, a_j} = 0` (``, `main.tex:118`). -/
theorem jwAnnihilate_anticomm (N : ℕ) (i j : Fin N) :
    jwAnnihilate N i * jwAnnihilate N j + jwAnnihilate N j * jwAnnihilate N i = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  ext y x
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ z : Fin N → Bool, jwAnnihilate N i y z * jwAnnihilate N j z x =
      if x j = true ∧ x i = true ∧ y = Function.update (Function.update x j false) i false then
        jwSign N i (Function.update x j false) * jwSign N j x
      else 0 := by
    rw [Finset.sum_eq_single (Function.update x j false)]
    · rw [jwAnnihilate_apply, jwAnnihilate_apply]
      have hupd : (Function.update x j false) i = x i := Function.update_of_ne hij _ _
      rw [hupd]
      split_ifs <;> simp_all
    · intro z _ hz
      rw [jwAnnihilate_apply N j z x]
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ z : Fin N → Bool, jwAnnihilate N j y z * jwAnnihilate N i z x =
      if x i = true ∧ x j = true ∧ y = Function.update (Function.update x i false) j false then
        jwSign N j (Function.update x i false) * jwSign N i x
      else 0 := by
    rw [Finset.sum_eq_single (Function.update x i false)]
    · rw [jwAnnihilate_apply, jwAnnihilate_apply]
      have hupd : (Function.update x i false) j = x j := Function.update_of_ne (Ne.symm hij) _ _
      rw [hupd]
      split_ifs <;> simp_all
    · intro z _ hz
      rw [jwAnnihilate_apply N i z x]
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  have hcomm : Function.update (Function.update x j false) i false =
      Function.update (Function.update x i false) j false :=
    Function.update_comm (Ne.symm hij) _ _ _
  rw [hcomm]
  split_ifs with hA hB hB
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [jwSign_update_of_lt N hlt x false (by simp [hA.1]),
        jwSign_update_of_gt N hlt x false]
      ring
    · rw [jwSign_update_of_gt N hgt x false,
        jwSign_update_of_lt N hgt x false (by simp [hA.2.1])]
      ring
  · exact (hB ⟨hA.2.1, hA.1, hA.2.2⟩).elim
  · exact (hA ⟨hB.2.1, hB.1, hB.2.2⟩).elim
  · exact add_zero 0

/-- Canonical anticommutation relation `{a_i†, a_j†} = 0` (``, `main.tex:118`). -/
theorem jwCreate_anticomm (N : ℕ) (i j : Fin N) :
    jwCreate N i * jwCreate N j + jwCreate N j * jwCreate N i = 0 := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_anticomm N j i)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
    ← jwCreate_eq_conjTranspose] at h
  exact h

/-- Explicit diagonal matrix entry of the fermionic number operator `n_j = a_j† a_j`. -/
theorem jwNumber_apply (N : ℕ) (j : Fin N) (y x : Fin N → Bool) :
    jwNumber N j y x = if y = x ∧ x j = true then 1 else 0 := by
  rw [jwNumber, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Function.update x j false)]
  · rw [jwCreate_apply, jwAnnihilate_apply]
    by_cases hxj : x j = true
    · have hupd : Function.update (Function.update x j false) j true = x := by
        funext m
        by_cases hm : m = j
        · subst hm; simp [hxj]
        · simp [Function.update_of_ne hm]
      simp only [hxj, and_true, Function.update_self, true_and, ↓reduceIte, hupd,
        jwSign_update_self]
      by_cases hyx : y = x
      · subst hyx; simp [jwSign_mul_self]
      · simp [hyx]
    · simp [hxj]
  · intro z _ hz
    rw [jwAnnihilate_apply N j z x]
    simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `a_j a_j† = 1 - n_j`. -/
theorem jwAnnihilate_mul_jwCreate_self (N : ℕ) (j : Fin N) :
    jwAnnihilate N j * jwCreate N j = 1 - jwNumber N j := by
  ext y x
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, jwNumber_apply]
  rw [Finset.sum_eq_single (Function.update x j true)]
  · rw [jwAnnihilate_apply, jwCreate_apply]
    by_cases hxj : x j = false
    · have hupd : Function.update (Function.update x j true) j false = x := by
        funext m
        by_cases hm : m = j
        · subst hm; simp [hxj]
        · simp [Function.update_of_ne hm]
      simp only [hxj, and_true, Function.update_self, true_and, ↓reduceIte, hupd,
        jwSign_update_self, Bool.false_eq_true]
      by_cases hyx : y = x
      · subst hyx; simp [jwSign_mul_self]
      · simp [hyx]
    · by_cases hyx : y = x <;> simp [hxj, hyx]
  · intro z _ hz
    rw [jwCreate_apply N j z x]
    simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Canonical anticommutation relation `{a_i, a_j†} = δ_{ij} I` (``, `main.tex:118`). -/
theorem jwAnnihilate_jwCreate_anticomm (N : ℕ) (i j : Fin N) :
    jwAnnihilate N i * jwCreate N j + jwCreate N j * jwAnnihilate N i =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [← jwNumber, jwAnnihilate_mul_jwCreate_self, sub_add_cancel]
  ext y x
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ z : Fin N → Bool, jwAnnihilate N i y z * jwCreate N j z x =
      if x j = false ∧ x i = true ∧ y = Function.update (Function.update x j true) i false then
        jwSign N i (Function.update x j true) * jwSign N j x
      else 0 := by
    rw [Finset.sum_eq_single (Function.update x j true)]
    · rw [jwAnnihilate_apply, jwCreate_apply]
      have hupd : (Function.update x j true) i = x i := Function.update_of_ne hij _ _
      rw [hupd]
      split_ifs <;> simp_all
    · intro z _ hz
      rw [jwCreate_apply N j z x]
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ z : Fin N → Bool, jwCreate N j y z * jwAnnihilate N i z x =
      if x i = true ∧ x j = false ∧ y = Function.update (Function.update x i false) j true then
        jwSign N j (Function.update x i false) * jwSign N i x
      else 0 := by
    rw [Finset.sum_eq_single (Function.update x i false)]
    · rw [jwCreate_apply, jwAnnihilate_apply]
      have hupd : (Function.update x i false) j = x j := Function.update_of_ne (Ne.symm hij) _ _
      rw [hupd]
      split_ifs <;> simp_all
    · intro z _ hz
      rw [jwAnnihilate_apply N i z x]
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  have hcomm : Function.update (Function.update x j true) i false =
      Function.update (Function.update x i false) j true :=
    Function.update_comm (Ne.symm hij) _ _ _
  rw [hcomm]
  split_ifs with hA hB hB
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [jwSign_update_of_lt N hlt x true (by simp [hA.1]),
        jwSign_update_of_gt N hlt x false]
      ring
    · rw [jwSign_update_of_gt N hgt x true,
        jwSign_update_of_lt N hgt x false (by simp [hA.2.1])]
      ring
  · exact (hB ⟨hA.2.1, hA.1, hA.2.2⟩).elim
  · exact (hA ⟨hB.2.1, hB.1, hB.2.2⟩).elim
  · exact add_zero 0

/-! ### Algebraic properties of number operators and projectors -/

/-- `n_j` is Hermitian. -/
theorem jwNumber_isHermitian (N : ℕ) (j : Fin N) : Matrix.IsHermitian (jwNumber N j) := by
  ext y x
  rw [Matrix.conjTranspose_apply, jwNumber_apply, jwNumber_apply]
  by_cases hyx : y = x
  · subst hyx; cases y j <;> simp
  · have hxy : x ≠ y := Ne.symm hyx
    simp [hyx, hxy]

/-- `n_j` is idempotent: `n_j * n_j = n_j`. -/
@[simp] theorem jwNumber_mul_self (N : ℕ) (j : Fin N) :
    jwNumber N j * jwNumber N j = jwNumber N j := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [jwNumber_apply, jwNumber_apply]; by_cases hyx : y = x <;> cases x j <;> simp [hyx]
  · intro z _ hz; rw [jwNumber_apply N j z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Number operators on different (or equal) orbitals commute. -/
theorem jwNumber_commute (N : ℕ) (i j : Fin N) : Commute (jwNumber N i) (jwNumber N j) := by
  rw [commute_iff_eq]
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp only [jwNumber_apply]
    by_cases hyx : y = x <;> cases x i <;> cases x j <;> simp [hyx]
  · intro z _ hz; rw [jwNumber_apply N i z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [jwNumber_apply N j z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `n_i` commutes with `a_j†` whenever `i ≠ j`. -/
theorem jwNumber_commute_jwCreate_of_ne (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    Commute (jwNumber N i) (jwCreate N j) := by
  rw [commute_iff_eq]
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [jwNumber_apply, jwNumber_apply, jwCreate_apply]
    split_ifs <;> simp_all
  · intro z _ hz; rw [jwNumber_apply N i z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [jwNumber_apply N i y z]; simp [Ne.symm hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `n_i` commutes with `a_j` whenever `i ≠ j`. -/
theorem jwNumber_commute_jwAnnihilate_of_ne (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    Commute (jwNumber N i) (jwAnnihilate N j) := by
  have h := congrArg Matrix.conjTranspose (jwNumber_commute_jwCreate_of_ne N hij).eq
  simp only [Matrix.conjTranspose_mul, (jwNumber_isHermitian N i).eq,
    ← jwAnnihilate_eq_conjTranspose] at h
  exact h.symm

/-- `a_j† * n_j = 0`. -/
@[simp] theorem jwCreate_mul_jwNumber_self (N : ℕ) (j : Fin N) :
    jwCreate N j * jwNumber N j = 0 := by
  rw [jwNumber, ← Matrix.mul_assoc, jwCreate_mul_self, zero_mul]

/-- `n_j * a_j† = a_j†`. -/
@[simp] theorem jwNumber_mul_jwCreate_self (N : ℕ) (j : Fin N) :
    jwNumber N j * jwCreate N j = jwCreate N j := by
  have h := congrArg (· * jwCreate N j) (jwAnnihilate_mul_jwCreate_self N j)
  rw [Matrix.mul_assoc, jwCreate_mul_self, mul_zero, sub_mul, one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- `n_j * a_j = 0`. -/
@[simp] theorem jwNumber_mul_jwAnnihilate_self (N : ℕ) (j : Fin N) :
    jwNumber N j * jwAnnihilate N j = 0 := by
  rw [jwNumber, Matrix.mul_assoc, jwAnnihilate_mul_self, mul_zero]

/-- `a_j * n_j = a_j`. -/
@[simp] theorem jwAnnihilate_mul_jwNumber_self (N : ℕ) (j : Fin N) :
    jwAnnihilate N j * jwNumber N j = jwAnnihilate N j := by
  have h := congrArg Matrix.conjTranspose (jwNumber_mul_jwCreate_self N j)
  simp only [Matrix.conjTranspose_mul, (jwNumber_isHermitian N j).eq,
    ← jwAnnihilate_eq_conjTranspose] at h
  exact h

/-- `a_j * (1 - n_j) = 0`. -/
@[simp] theorem jwAnnihilate_mul_one_sub_jwNumber_self (N : ℕ) (j : Fin N) :
    jwAnnihilate N j * (1 - jwNumber N j) = 0 := by
  rw [mul_sub, mul_one, jwAnnihilate_mul_jwNumber_self, sub_self]

/-- `(1 - n_j) * a_j = a_j`. -/
@[simp] theorem one_sub_jwNumber_mul_jwAnnihilate_self (N : ℕ) (j : Fin N) :
    (1 - jwNumber N j) * jwAnnihilate N j = jwAnnihilate N j := by
  rw [sub_mul, one_mul, jwNumber_mul_jwAnnihilate_self, sub_zero]

/-- `a_j† * (1 - n_j) = a_j†`. -/
@[simp] theorem jwCreate_mul_one_sub_jwNumber_self (N : ℕ) (j : Fin N) :
    jwCreate N j * (1 - jwNumber N j) = jwCreate N j := by
  rw [mul_sub, mul_one, jwCreate_mul_jwNumber_self, sub_zero]

/-- `(1 - n_j) * a_j† = 0`. -/
@[simp] theorem one_sub_jwNumber_mul_jwCreate_self (N : ℕ) (j : Fin N) :
    (1 - jwNumber N j) * jwCreate N j = 0 := by
  rw [sub_mul, one_mul, jwNumber_mul_jwCreate_self, sub_self]

/-- Product of creation operators `∏_{a ∈ virts} a_a†`. -/
noncomputable def createProd {N : ℕ} (virts : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (virts.map (jwCreate N)).prod

/-- Product of annihilation operators in reversed order `∏_{i ∈ occs.reverse} a_i`, matching
`a_{i_n} ⋯ a_{i_1}` in Eq. (`\ref{eq:op_def}`, `main.tex:88`). -/
noncomputable def annihilateProd {N : ℕ} (occs : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (occs.reverse.map (jwAnnihilate N)).prod

/-- Occupation projector `∏_{a ∈ ls} n_a`. -/
noncomputable def occProj {N : ℕ} (ls : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (ls.map (jwNumber N)).prod

/-- Vacancy projector `∏_{i ∈ ls} (1 - n_i)`. -/
noncomputable def emptyProj {N : ℕ} (ls : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (ls.map fun i ↦ (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) - jwNumber N i).prod

/-- `createProd [] = 1`. -/
theorem createProd_nil {N : ℕ} : createProd ([] : List (Fin N)) = 1 := by
  simp [createProd]

/-- `createProd (a :: tl) = a_a† * createProd tl`. -/
theorem createProd_cons {N : ℕ} (a : Fin N) (tl : List (Fin N)) :
    createProd (a :: tl) = jwCreate N a * createProd tl := by
  simp [createProd]

/-- `createProd (l₁ ++ l₂) = createProd l₁ * createProd l₂`. -/
theorem createProd_append {N : ℕ} (l₁ l₂ : List (Fin N)) :
    createProd (l₁ ++ l₂) = createProd l₁ * createProd l₂ := by
  simp [createProd]

/-- `annihilateProd [] = 1`. -/
theorem annihilateProd_nil {N : ℕ} : annihilateProd ([] : List (Fin N)) = 1 := by
  simp [annihilateProd]

/-- `annihilateProd (a :: tl) = annihilateProd tl * a_a`. -/
theorem annihilateProd_cons {N : ℕ} (a : Fin N) (tl : List (Fin N)) :
    annihilateProd (a :: tl) = annihilateProd tl * jwAnnihilate N a := by
  simp [annihilateProd]

/-- `annihilateProd (l₁ ++ l₂) = annihilateProd l₂ * annihilateProd l₁`. -/
theorem annihilateProd_append {N : ℕ} (l₁ l₂ : List (Fin N)) :
    annihilateProd (l₁ ++ l₂) = annihilateProd l₂ * annihilateProd l₁ := by
  simp [annihilateProd]

/-- `occProj [] = 1`. -/
theorem occProj_nil {N : ℕ} : occProj ([] : List (Fin N)) = 1 := by
  simp [occProj]

/-- `occProj (a :: tl) = n_a * occProj tl`. -/
theorem occProj_cons {N : ℕ} (a : Fin N) (tl : List (Fin N)) :
    occProj (a :: tl) = jwNumber N a * occProj tl := by
  simp [occProj]

/-- `emptyProj [] = 1`. -/
theorem emptyProj_nil {N : ℕ} : emptyProj ([] : List (Fin N)) = 1 := by
  simp [emptyProj]

/-- `emptyProj (a :: tl) = (1 - n_a) * emptyProj tl`. -/
theorem emptyProj_cons {N : ℕ} (a : Fin N) (tl : List (Fin N)) :
    emptyProj (a :: tl) = (1 - jwNumber N a) * emptyProj tl := by
  simp [emptyProj]

/-- `occProj (l₁ ++ l₂) = occProj l₁ * occProj l₂`. -/
theorem occProj_append {N : ℕ} (l₁ l₂ : List (Fin N)) :
    occProj (l₁ ++ l₂) = occProj l₁ * occProj l₂ := by
  simp [occProj]

/-- `emptyProj (l₁ ++ l₂) = emptyProj l₁ * emptyProj l₂`. -/
theorem emptyProj_append {N : ℕ} (l₁ l₂ : List (Fin N)) :
    emptyProj (l₁ ++ l₂) = emptyProj l₁ * emptyProj l₂ := by
  simp [emptyProj]

/-- Explicit diagonal matrix entry of `occProj ls`. -/
theorem occProj_apply {N : ℕ} (ls : List (Fin N)) (y x : Fin N → Bool) :
    occProj ls y x = if y = x ∧ ∀ a ∈ ls, x a = true then 1 else 0 := by
  induction ls generalizing y with
  | nil =>
    simp [occProj, Matrix.one_apply]
  | cons a tl ih =>
    rw [occProj_cons, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [jwNumber_apply, ih]
      by_cases hyx : y = x
      · subst hyx
        by_cases hxa : y a = true <;> by_cases htl : ∀ b ∈ tl, y b = true <;>
          simp [hxa, htl]
      · simp [hyx]
    · intro z _ hz
      rw [ih]; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit diagonal matrix entry of `emptyProj ls`. -/
theorem emptyProj_apply {N : ℕ} (ls : List (Fin N)) (y x : Fin N → Bool) :
    emptyProj ls y x = if y = x ∧ ∀ a ∈ ls, x a = false then 1 else 0 := by
  induction ls generalizing y with
  | nil =>
    simp [emptyProj, Matrix.one_apply]
  | cons a tl ih =>
    rw [emptyProj_cons, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.sub_apply, Matrix.one_apply, jwNumber_apply, ih]
      by_cases hyx : y = x
      · subst hyx
        cases hxa : y a <;> by_cases htl : ∀ b ∈ tl, y b = false <;> simp [hxa, htl]
      · simp [hyx]
    · intro z _ hz
      rw [ih]; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- `occProj ls` is Hermitian. -/
theorem occProj_conjTranspose {N : ℕ} (ls : List (Fin N)) :
    (occProj ls)ᴴ = occProj ls := by
  ext y x
  rw [Matrix.conjTranspose_apply, occProj_apply, occProj_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- `emptyProj ls` is Hermitian. -/
theorem emptyProj_conjTranspose {N : ℕ} (ls : List (Fin N)) :
    (emptyProj ls)ᴴ = emptyProj ls := by
  ext y x
  rw [Matrix.conjTranspose_apply, emptyProj_apply, emptyProj_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- `occProj ls` is idempotent: `occProj ls * occProj ls = occProj ls`. -/
theorem occProj_mul_self {N : ℕ} (ls : List (Fin N)) :
    occProj ls * occProj ls = occProj ls := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [occProj_apply, occProj_apply]; split_ifs <;> simp_all
  · intro z _ hz; rw [occProj_apply ls z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `emptyProj ls` is idempotent: `emptyProj ls * emptyProj ls = emptyProj ls`. -/
theorem emptyProj_mul_self {N : ℕ} (ls : List (Fin N)) :
    emptyProj ls * emptyProj ls = emptyProj ls := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [emptyProj_apply, emptyProj_apply]; split_ifs <;> simp_all
  · intro z _ hz; rw [emptyProj_apply ls z x]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Any two diagonal projectors `occProj` / `emptyProj` commute with each other. -/
theorem occProj_commute_emptyProj {N : ℕ} (ls₁ ls₂ : List (Fin N)) :
    Commute (occProj ls₁) (emptyProj ls₂) := by
  rw [commute_iff_eq]
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single x]
  · rw [occProj_apply, emptyProj_apply, emptyProj_apply, occProj_apply]
    split_ifs <;> simp_all
  · intro z _ hz; rw [occProj_apply]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [emptyProj_apply]; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma conjTranspose_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) :
    L.prodᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    simp [Matrix.conjTranspose_mul, ih]

/-- Adjoint of `createProd virts` is `annihilateProd virts`. -/
theorem createProd_conjTranspose {N : ℕ} (virts : List (Fin N)) :
    (createProd virts)ᴴ = annihilateProd virts := by
  rw [createProd, annihilateProd, conjTranspose_list_prod, ← List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ ↦ (jwAnnihilate_eq_conjTranspose N j).symm

/-- Adjoint of `annihilateProd occs` is `createProd occs`. -/
theorem annihilateProd_conjTranspose {N : ℕ} (occs : List (Fin N)) :
    (annihilateProd occs)ᴴ = createProd occs := by
  rw [← createProd_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma commute_jwCreate_list_of_not_mem {N : ℕ} {a : Fin N} {ls : List (Fin N)}
    (ha : a ∉ ls) :
    Commute (jwNumber N a) (createProd ls) := by
  induction ls with
  | nil => rw [createProd_nil]; exact Commute.one_right _
  | cons b tl ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [createProd_cons]
    exact (jwNumber_commute_jwCreate_of_ne N ha.1).mul_right (ih ha.2)

private lemma commute_one_sub_jwNumber_createProd {N : ℕ} {a : Fin N} {ls : List (Fin N)}
    (ha : a ∉ ls) :
    Commute (1 - jwNumber N a) (createProd ls) :=
  (Commute.one_left _).sub_left (commute_jwCreate_list_of_not_mem ha)

private lemma commute_jwAnnihilate_list_of_not_mem {N : ℕ} {a : Fin N} {ls : List (Fin N)}
    (ha : a ∉ ls) :
    Commute (jwNumber N a) (annihilateProd ls) := by
  have h := congrArg Matrix.conjTranspose (commute_jwCreate_list_of_not_mem ha).eq
  simp only [Matrix.conjTranspose_mul, (jwNumber_isHermitian N a).eq,
    createProd_conjTranspose] at h
  exact h.symm

private lemma commute_one_sub_jwNumber_annihilateProd {N : ℕ} {a : Fin N} {ls : List (Fin N)}
    (ha : a ∉ ls) :
    Commute (1 - jwNumber N a) (annihilateProd ls) :=
  (Commute.one_left _).sub_left (commute_jwAnnihilate_list_of_not_mem ha)

private lemma annihilateProd_mul_createProd_eq_emptyProj {N : ℕ} {ls : List (Fin N)}
    (hnd : ls.Nodup) :
    annihilateProd ls * createProd ls = emptyProj ls := by
  induction ls with
  | nil => simp [annihilateProd_nil, createProd_nil, emptyProj_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [annihilateProd_cons, createProd_cons, emptyProj_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (jwAnnihilate N a), jwAnnihilate_mul_jwCreate_self,
      ← Matrix.mul_assoc, (commute_one_sub_jwNumber_annihilateProd hnd.1).eq.symm,
      Matrix.mul_assoc, ih hnd.2]

private lemma createProd_mul_annihilateProd_eq_occProj {N : ℕ} {ls : List (Fin N)}
    (hnd : ls.Nodup) :
    createProd ls * annihilateProd ls = occProj ls := by
  induction ls with
  | nil => simp [annihilateProd_nil, createProd_nil, occProj_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [createProd_cons, annihilateProd_cons, occProj_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (createProd tl), ih hnd.2]
    have hcomm : Commute (occProj tl) (jwAnnihilate N a) := by
      have hcomm' : ∀ b ∈ tl, Commute (jwNumber N b) (jwAnnihilate N a) := fun b hb ↦
        jwNumber_commute_jwAnnihilate_of_ne N fun hba ↦ hnd.1 (hba ▸ hb)
      clear ih hnd
      induction tl with
      | nil => rw [occProj_nil]; exact Commute.one_left _
      | cons b rest ihr =>
        rw [occProj_cons]
        exact (hcomm' b (List.mem_cons_self ..)).mul_left
          (ihr (fun c hc ↦ hcomm' c (List.mem_cons_of_mem _ hc)))
    rw [hcomm.eq, ← Matrix.mul_assoc, ← jwNumber]

/-- `emptyProj ls₁` commutes with `createProd ls₂` whenever `ls₁` and `ls₂` are disjoint. -/
theorem emptyProj_commute_createProd_of_disjoint {N : ℕ} {ls₁ ls₂ : List (Fin N)}
    (hdisj : List.Disjoint ls₁ ls₂) :
    Commute (emptyProj ls₁) (createProd ls₂) := by
  induction ls₁ with
  | nil => rw [emptyProj_nil]; exact Commute.one_left _
  | cons a tl ih =>
    rw [emptyProj_cons]
    have ha : a ∉ ls₂ := fun hmem ↦ hdisj (List.mem_cons_self ..) hmem
    have htl : List.Disjoint tl ls₂ := fun x hx ↦ hdisj (List.mem_cons_of_mem _ hx)
    exact (commute_one_sub_jwNumber_createProd ha).mul_left (ih htl)

/-- `occProj ls₁` commutes with `createProd ls₂` whenever `ls₁` and `ls₂` are disjoint. -/
theorem occProj_commute_createProd_of_disjoint {N : ℕ} {ls₁ ls₂ : List (Fin N)}
    (hdisj : List.Disjoint ls₁ ls₂) :
    Commute (occProj ls₁) (createProd ls₂) := by
  induction ls₁ with
  | nil => rw [occProj_nil]; exact Commute.one_left _
  | cons a tl ih =>
    rw [occProj_cons]
    have ha : a ∉ ls₂ := fun hmem ↦ hdisj (List.mem_cons_self ..) hmem
    have htl : List.Disjoint tl ls₂ := fun x hx ↦ hdisj (List.mem_cons_of_mem _ hx)
    exact (commute_jwCreate_list_of_not_mem ha).mul_left (ih htl)

/-- Moving `a_a†` past `createProd tl` produces a sign `(-1) ^ tl.length`. -/
theorem jwCreate_mul_createProd_sign {N : ℕ} (a : Fin N) (tl : List (Fin N)) :
    jwCreate N a * createProd tl =
      ((-1 : ℂ) ^ tl.length) • (createProd tl * jwCreate N a) := by
  induction tl with
  | nil => simp [createProd_nil]
  | cons c rest ihr =>
    rw [createProd_cons, List.length_cons, pow_succ]
    have hanti : jwCreate N a * jwCreate N c = -(jwCreate N c * jwCreate N a) :=
      eq_neg_of_add_eq_zero_left (jwCreate_anticomm N a c)
    rw [← Matrix.mul_assoc, hanti, neg_mul, Matrix.mul_assoc, ihr, mul_smul_comm, ← neg_smul,
      ← mul_neg_one, ← Matrix.mul_assoc]

/-- Moving `createProd l₁` past `createProd l₂` produces a sign `(-1) ^ (l₁.length * l₂.length)`. -/
theorem createProd_mul_createProd_sign {N : ℕ} (l₁ l₂ : List (Fin N)) :
    createProd l₁ * createProd l₂ =
      ((-1 : ℂ) ^ (l₁.length * l₂.length)) • (createProd l₂ * createProd l₁) := by
  induction l₁ with
  | nil => simp [createProd_nil]
  | cons a tl ih =>
    rw [createProd_cons, List.length_cons, Matrix.mul_assoc, ih, mul_smul_comm, ← Matrix.mul_assoc,
      jwCreate_mul_createProd_sign a l₂, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc,
      show tl.length * l₂.length + l₂.length = (tl.length + 1) * l₂.length by ring]

private lemma createProd_mul_jwCreate_of_mem {N : ℕ} {a : Fin N} {ls : List (Fin N)}
    (ha : a ∈ ls) :
    createProd ls * jwCreate N a = 0 := by
  induction ls with
  | nil => cases ha
  | cons b tl ih =>
    rw [createProd_cons, Matrix.mul_assoc]
    rcases List.mem_cons.mp ha with rfl | htl
    · rw [← Matrix.mul_assoc, jwCreate_mul_createProd_sign a tl, smul_mul_assoc, Matrix.mul_assoc,
        jwCreate_mul_self, mul_zero, smul_zero]
    · rw [ih htl, mul_zero]

/-- Moving `annihilateProd occs` past `a_a†` (`a ∉ occs`) gives sign `(-1) ^ occs.length`. -/
theorem annihilateProd_mul_jwCreate_sign {N : ℕ} (occs : List (Fin N)) (a : Fin N)
    (ha : a ∉ occs) :
    annihilateProd occs * jwCreate N a =
      ((-1 : ℂ) ^ occs.length) • (jwCreate N a * annihilateProd occs) := by
  have hrev : ∀ L : List (Fin N), a ∉ L →
      (L.map (jwAnnihilate N)).prod * jwCreate N a =
        ((-1 : ℂ) ^ L.length) • (jwCreate N a * (L.map (jwAnnihilate N)).prod) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons b tl ih =>
      intro hL
      simp only [List.mem_cons, not_or] at hL
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      rw [Matrix.mul_assoc, ih hL.2, mul_smul_comm, ← Matrix.mul_assoc]
      have hanti : jwAnnihilate N b * jwCreate N a = -(jwCreate N a * jwAnnihilate N b) := by
        have h := jwAnnihilate_jwCreate_anticomm N b a
        simp only [Ne.symm hL.1, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [hanti, neg_mul, smul_neg, ← neg_smul, ← mul_neg_one, Matrix.mul_assoc]
  simpa only [annihilateProd, List.length_reverse] using hrev occs.reverse (by simpa using ha)

/-- Moving `annihilateProd occs` past `createProd virts` (for disjoint lists) produces sign
`(-1) ^ (occs.length * virts.length)`. -/
theorem annihilateProd_mul_createProd_sign {N : ℕ} (occs virts : List (Fin N))
    (hdisj : List.Disjoint virts occs) :
    annihilateProd occs * createProd virts =
      ((-1 : ℂ) ^ (occs.length * virts.length)) • (createProd virts * annihilateProd occs) := by
  induction virts with
  | nil => simp [createProd_nil]
  | cons a tl ih =>
    have ha : a ∉ occs := fun h ↦ hdisj (List.mem_cons_self ..) h
    have htl : List.Disjoint tl occs := fun x hx ↦ hdisj (List.mem_cons_of_mem _ hx)
    rw [createProd_cons, List.length_cons, ← Matrix.mul_assoc,
      annihilateProd_mul_jwCreate_sign occs a ha, smul_mul_assoc, Matrix.mul_assoc, ih htl,
      mul_smul_comm, smul_smul, ← pow_add,
      show occs.length + occs.length * tl.length = occs.length * (tl.length + 1) by ring,
      Matrix.mul_assoc]

/-! ### General rank-`n` UCC operators and hidden `SU(2)` identity (`main.tex:170-194`) -/

/-- General rank-`n` fermionic excitation operator
`A_{i_1 ⋯ i_n}^{a_1 ⋯ a_n} = a_{a_1}† ⋯ a_{a_n}† a_{i_n} ⋯ a_{i_1}` (``,
`main.tex:88`). -/
noncomputable def uccExcitation {N : ℕ} (virts occs : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  createProd virts * annihilateProd occs

/-- Anti-Hermitian UCC generator `A - A†`. -/
noncomputable def uccGenerator {N : ℕ} (virts occs : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccExcitation virts occs - (uccExcitation virts occs)ᴴ

/-- Hermitian UCC excitation-plus-de-excitation operator `A + A†` (`main.tex:172`). -/
noncomputable def uccHermitian {N : ℕ} (virts occs : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccExcitation virts occs + (uccExcitation virts occs)ᴴ

/-- Single factorized UCC operator `exp (θ (A - A†))` (``,
``). -/
noncomputable def uccFactor {N : ℕ} (θ : ℝ) (virts occs : List (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  NormedSpace.exp ((θ : ℂ) • uccGenerator virts occs)

/-- `emptyProj ls₁` commutes with `annihilateProd ls₂` whenever `ls₁` and `ls₂` are disjoint. -/
theorem emptyProj_commute_annihilateProd_of_disjoint {N : ℕ} {ls₁ ls₂ : List (Fin N)}
    (hdisj : List.Disjoint ls₁ ls₂) :
    Commute (emptyProj ls₁) (annihilateProd ls₂) := by
  have h := congrArg Matrix.conjTranspose (emptyProj_commute_createProd_of_disjoint hdisj).eq
  simp only [Matrix.conjTranspose_mul, emptyProj_conjTranspose, createProd_conjTranspose] at h
  exact h.symm

/-- `occProj ls₁` commutes with `annihilateProd ls₂` whenever `ls₁` and `ls₂` are disjoint. -/
theorem occProj_commute_annihilateProd_of_disjoint {N : ℕ} {ls₁ ls₂ : List (Fin N)}
    (hdisj : List.Disjoint ls₁ ls₂) :
    Commute (occProj ls₁) (annihilateProd ls₂) := by
  have h := congrArg Matrix.conjTranspose (occProj_commute_createProd_of_disjoint hdisj).eq
  simp only [Matrix.conjTranspose_mul, occProj_conjTranspose, createProd_conjTranspose] at h
  exact h.symm

/-- Moving `annihilateProd l₁` past `annihilateProd l₂` gives sign
`(-1) ^ (l₁.length * l₂.length)`. -/
theorem annihilateProd_mul_annihilateProd_sign {N : ℕ} (l₁ l₂ : List (Fin N)) :
    annihilateProd l₁ * annihilateProd l₂ =
      ((-1 : ℂ) ^ (l₁.length * l₂.length)) • (annihilateProd l₂ * annihilateProd l₁) := by
  have h := congrArg Matrix.conjTranspose (createProd_mul_createProd_sign l₂ l₁)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, createProd_conjTranspose,
    star_pow, star_neg, star_one, mul_comm l₂.length l₁.length] at h
  exact h

/-- `uccExcitation [] [] = 1`. -/
theorem uccExcitation_nil_nil {N : ℕ} :
    uccExcitation ([] : List (Fin N)) [] = 1 := by
  simp [uccExcitation, createProd_nil, annihilateProd_nil]

/-- `uccExcitation (a :: vs) os = a_a† * uccExcitation vs os`. -/
theorem uccExcitation_cons_left {N : ℕ} (a : Fin N) (vs os : List (Fin N)) :
    uccExcitation (a :: vs) os = jwCreate N a * uccExcitation vs os := by
  simp [uccExcitation, createProd_cons, Matrix.mul_assoc]

/-- `uccExcitation vs (i :: os) = uccExcitation vs os * a_i`. -/
theorem uccExcitation_cons_right {N : ℕ} (vs : List (Fin N)) (i : Fin N) (os : List (Fin N)) :
    uccExcitation vs (i :: os) = uccExcitation vs os * jwAnnihilate N i := by
  simp [uccExcitation, annihilateProd_cons, Matrix.mul_assoc]

/-- Factoring `uccExcitation virts occs` as `createProd virts * annihilateProd occs`. -/
theorem uccExcitation_eq_createProd_mul_annihilateProd {N : ℕ} (virts occs : List (Fin N)) :
    uccExcitation virts occs = createProd virts * annihilateProd occs := by
  rfl

/-- Matrix entry of `uccGenerator virts occs`. -/
theorem uccGenerator_apply {N : ℕ} (virts occs : List (Fin N)) (y x : Fin N → Bool) :
    uccGenerator virts occs y x =
      uccExcitation virts occs y x - (uccExcitation virts occs)ᴴ y x := by
  simp [uccGenerator]

/-- Rewriting `uccFactor θ virts occs` as `NormedSpace.exp M` from a generator identity. -/
theorem uccFactor_eq_exp_of_generator_eq {N : ℕ} {θ : ℝ} {virts occs : List (Fin N)}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (h : ((θ : ℂ) • uccGenerator virts occs) = M) :
    uccFactor θ virts occs = NormedSpace.exp M := by
  rw [uccFactor, h]

/-- `occProj ctrls` commutes with `uccExcitation virts occs` when `ctrls` is disjoint from both
`virts` and `occs`. -/
theorem occProj_commute_uccExcitation_of_disjoint {N : ℕ} {ctrls virts occs : List (Fin N)}
    (hv : List.Disjoint ctrls virts) (ho : List.Disjoint ctrls occs) :
    Commute (occProj ctrls) (uccExcitation virts occs) := by
  rw [uccExcitation]
  exact (occProj_commute_createProd_of_disjoint hv).mul_right
    (occProj_commute_annihilateProd_of_disjoint ho)

/-- `emptyProj ctrls` commutes with `uccExcitation virts occs` when `ctrls` is disjoint from both
`virts` and `occs`. -/
theorem emptyProj_commute_uccExcitation_of_disjoint {N : ℕ} {ctrls virts occs : List (Fin N)}
    (hv : List.Disjoint ctrls virts) (ho : List.Disjoint ctrls occs) :
    Commute (emptyProj ctrls) (uccExcitation virts occs) := by
  rw [uccExcitation]
  exact (emptyProj_commute_createProd_of_disjoint hv).mul_right
    (emptyProj_commute_annihilateProd_of_disjoint ho)

/-- Adjoint of `uccExcitation virts occs` swaps virtual and occupied lists:
`(A_{occs}^{virts})† = A_{virts}^{occs}`. -/
@[simp] theorem uccExcitation_conjTranspose {N : ℕ} (virts occs : List (Fin N)) :
    (uccExcitation virts occs)ᴴ = uccExcitation occs virts := by
  rw [uccExcitation, Matrix.conjTranspose_mul, annihilateProd_conjTranspose,
    createProd_conjTranspose, uccExcitation]

/-- `occProj ctrls` commutes with `uccFactor θ virts occs` when `ctrls` is disjoint from `virts`
and `occs`. -/
theorem occProj_commute_uccFactor_of_disjoint {N : ℕ} {ctrls virts occs : List (Fin N)}
    (hv : List.Disjoint ctrls virts) (ho : List.Disjoint ctrls occs) (θ : ℝ) :
    Commute (occProj ctrls) (uccFactor θ virts occs) := by
  have hgen : Commute (occProj ctrls) ((θ : ℂ) • uccGenerator virts occs) := by
    refine Commute.smul_right ?_ _
    rw [uccGenerator, uccExcitation_conjTranspose]
    exact (occProj_commute_uccExcitation_of_disjoint hv ho).sub_right
      (occProj_commute_uccExcitation_of_disjoint ho hv)
  rw [uccFactor]
  exact hgen.exp_right

/-- `emptyProj ctrls` commutes with `uccFactor θ virts occs` when `ctrls` is disjoint from `virts`
and `occs`. -/
theorem emptyProj_commute_uccFactor_of_disjoint {N : ℕ} {ctrls virts occs : List (Fin N)}
    (hv : List.Disjoint ctrls virts) (ho : List.Disjoint ctrls occs) (θ : ℝ) :
    Commute (emptyProj ctrls) (uccFactor θ virts occs) := by
  have hgen : Commute (emptyProj ctrls) ((θ : ℂ) • uccGenerator virts occs) := by
    refine Commute.smul_right ?_ _
    rw [uccGenerator, uccExcitation_conjTranspose]
    exact (emptyProj_commute_uccExcitation_of_disjoint hv ho).sub_right
      (emptyProj_commute_uccExcitation_of_disjoint ho hv)
  rw [uccFactor]
  exact hgen.exp_right

/-- `uccGenerator` is skew-Hermitian: `(A - A†)ᴴ = -(A - A†)`. -/
theorem uccGenerator_conjTranspose {N : ℕ} (virts occs : List (Fin N)) :
    (uccGenerator virts occs)ᴴ = -uccGenerator virts occs := by
  simp [uccGenerator, Matrix.conjTranspose_sub]

/-- Swapping virtual and occupied lists negates `uccGenerator`. -/
theorem uccGenerator_swap {N : ℕ} (virts occs : List (Fin N)) :
    uccGenerator occs virts = -uccGenerator virts occs := by
  simp [uccGenerator]

/-- Every single UCC factor `exp (θ (A - A†))` is unitary. -/
theorem uccFactor_mem_unitaryGroup {N : ℕ} (θ : ℝ) (virts occs : List (Fin N)) :
    uccFactor θ virts occs ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  refine exp_mem_unitaryGroup_of_skewHermitian ?_
  rw [Matrix.conjTranspose_smul, uccGenerator_conjTranspose, Complex.star_def, Complex.conj_ofReal,
    smul_neg]

/-- The Hermitian adjoint of `uccFactor θ virts occs` is `uccFactor (-θ) virts occs`. -/
theorem uccFactor_conjTranspose {N : ℕ} (θ : ℝ) (virts occs : List (Fin N)) :
    (uccFactor θ virts occs)ᴴ = uccFactor (-θ) virts occs := by
  rw [uccFactor, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    uccGenerator_conjTranspose, Complex.star_def, Complex.conj_ofReal, smul_neg, ← neg_smul,
    ← Complex.ofReal_neg, uccFactor]

/-- Reversing the direction of a UCC factor (`virts ↔ occs`) gives its Hermitian adjoint. -/
theorem uccFactor_swap {N : ℕ} (θ : ℝ) (virts occs : List (Fin N)) :
    uccFactor θ occs virts = (uccFactor θ virts occs)ᴴ := by
  rw [uccFactor_conjTranspose, uccFactor, uccFactor, uccGenerator_swap, smul_neg, ← neg_smul,
    ← Complex.ofReal_neg]

private lemma createProd_mul_self_of_ne_nil {N : ℕ} {virts : List (Fin N)} (hv : virts ≠ []) :
    createProd virts * createProd virts = 0 := by
  obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hv
  calc createProd (a :: tl) * createProd (a :: tl)
      = createProd (a :: tl) * (jwCreate N a * createProd tl) := by rw [createProd_cons]
    _ = (createProd (a :: tl) * jwCreate N a) * createProd tl := (Matrix.mul_assoc ..).symm
    _ = 0 * createProd tl := by rw [createProd_mul_jwCreate_of_mem (List.mem_cons_self ..)]
    _ = 0 := zero_mul _

/-- Nilpotency `A^2 = 0` for any nonempty disjoint excitation (`main.tex:173`). -/
theorem uccExcitation_mul_self {N : ℕ} {virts occs : List (Fin N)}
    (hdisj : List.Disjoint virts occs) (hne : virts ≠ [] ∨ occs ≠ []) :
    uccExcitation virts occs * uccExcitation virts occs = 0 := by
  rcases hne with hv | ho
  · calc uccExcitation virts occs * uccExcitation virts occs
        = createProd virts * (annihilateProd occs * createProd virts) * annihilateProd occs := by
            simp only [uccExcitation, Matrix.mul_assoc]
      _ = createProd virts * (((-1 : ℂ) ^ (occs.length * virts.length)) •
            (createProd virts * annihilateProd occs)) * annihilateProd occs := by
            rw [annihilateProd_mul_createProd_sign occs virts hdisj]
      _ = ((-1 : ℂ) ^ (occs.length * virts.length)) •
            ((createProd virts * createProd virts) * annihilateProd occs *
              annihilateProd occs) := by
            simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [createProd_mul_self_of_ne_nil hv, zero_mul, zero_mul, smul_zero]
  · have h' := congrArg Matrix.conjTranspose
      (show uccExcitation occs virts * uccExcitation occs virts = 0 by
        calc uccExcitation occs virts * uccExcitation occs virts
            = createProd occs * (annihilateProd virts * createProd occs) *
                annihilateProd virts := by
                simp only [uccExcitation, Matrix.mul_assoc]
          _ = createProd occs * (((-1 : ℂ) ^ (virts.length * occs.length)) •
                (createProd occs * annihilateProd virts)) * annihilateProd virts := by
                rw [annihilateProd_mul_createProd_sign virts occs hdisj.symm]
          _ = ((-1 : ℂ) ^ (virts.length * occs.length)) •
                ((createProd occs * createProd occs) * annihilateProd virts *
                  annihilateProd virts) := by
                simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
          _ = 0 := by rw [createProd_mul_self_of_ne_nil ho, zero_mul, zero_mul, smul_zero])
    simpa only [Matrix.conjTranspose_mul, uccExcitation_conjTranspose,
      Matrix.conjTranspose_zero] using h'

/-- `A A† = ∏_{a ∈ virts} n_a ∏_{i ∈ occs} (1 - n_i)` (`main.tex:174`). -/
theorem uccExcitation_mul_conjTranspose {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs) :
    uccExcitation virts occs * (uccExcitation virts occs)ᴴ = occProj virts * emptyProj occs := by
  rw [uccExcitation_conjTranspose, uccExcitation, uccExcitation, Matrix.mul_assoc,
    ← Matrix.mul_assoc (annihilateProd occs), annihilateProd_mul_createProd_eq_emptyProj ho,
    ← Matrix.mul_assoc, (emptyProj_commute_createProd_of_disjoint hdisj.symm).eq.symm,
    Matrix.mul_assoc, createProd_mul_annihilateProd_eq_occProj hv,
    (occProj_commute_emptyProj virts occs).eq]

/-- `A† A = ∏_{a ∈ virts} (1 - n_a) ∏_{i ∈ occs} n_i` (`main.tex:175`). -/
theorem uccExcitation_conjTranspose_mul {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs) :
    (uccExcitation virts occs)ᴴ * uccExcitation virts occs = emptyProj virts * occProj occs := by
  rw [uccExcitation_conjTranspose]
  have h := uccExcitation_mul_conjTranspose ho hv hdisj.symm
  rw [uccExcitation_conjTranspose] at h
  rw [h, (occProj_commute_emptyProj occs virts).eq]

/-- **Square identity (``, `main.tex:172-177`)**:
`(A + A†)^2 = ∏ n_a ∏ (1 - n_i) + ∏ (1 - n_a) ∏ n_i`. -/
theorem uccHermitian_sq {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) :
    (uccHermitian virts occs) ^ 2 =
      occProj virts * emptyProj occs + emptyProj virts * occProj occs := by
  rw [pow_two, uccHermitian, add_mul, mul_add, mul_add, uccExcitation_mul_self hdisj hne,
    zero_add]
  have hdag2 : (uccExcitation virts occs)ᴴ * (uccExcitation virts occs)ᴴ = 0 := by
    rw [uccExcitation_conjTranspose]
    exact uccExcitation_mul_self hdisj.symm hne.symm
  rw [hdag2, add_zero, uccExcitation_mul_conjTranspose hv ho hdisj,
    uccExcitation_conjTranspose_mul hv ho hdisj]

private lemma occProj_mul_createProd {N : ℕ} {virts : List (Fin N)} (hv : virts.Nodup) :
    occProj virts * createProd virts = createProd virts := by
  induction virts with
  | nil => simp [occProj_nil, createProd_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at hv
    have hcomm : occProj tl * jwCreate N a = jwCreate N a * occProj tl := by
      have hdisj1 : List.Disjoint tl [a] := fun x hx hxa ↦ hv.1 ((List.mem_singleton.mp hxa) ▸ hx)
      simpa [createProd] using (occProj_commute_createProd_of_disjoint hdisj1).eq
    calc occProj (a :: tl) * createProd (a :: tl)
        = (jwNumber N a * occProj tl) * (jwCreate N a * createProd tl) := by
            rw [occProj_cons, createProd_cons]
      _ = jwNumber N a * ((occProj tl * jwCreate N a) * createProd tl) := by
            simp only [Matrix.mul_assoc]
      _ = (jwNumber N a * jwCreate N a) * (occProj tl * createProd tl) := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = jwCreate N a * createProd tl := by rw [jwNumber_mul_jwCreate_self, ih hv.2]
      _ = createProd (a :: tl) := (createProd_cons a tl).symm

private lemma emptyProj_mul_annihilateProd {N : ℕ} {occs : List (Fin N)} (ho : occs.Nodup) :
    emptyProj occs * annihilateProd occs = annihilateProd occs := by
  induction occs with
  | nil => simp [emptyProj_nil, annihilateProd_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at ho
    calc emptyProj (a :: tl) * annihilateProd (a :: tl)
        = (1 - jwNumber N a) * (emptyProj tl * annihilateProd tl) * jwAnnihilate N a := by
            rw [emptyProj_cons, annihilateProd_cons]; simp only [Matrix.mul_assoc]
      _ = ((1 - jwNumber N a) * annihilateProd tl) * jwAnnihilate N a := by rw [ih ho.2]
      _ = annihilateProd tl * ((1 - jwNumber N a) * jwAnnihilate N a) := by
            rw [(commute_one_sub_jwNumber_annihilateProd ho.1).eq, Matrix.mul_assoc]
      _ = annihilateProd tl * jwAnnihilate N a := by rw [one_sub_jwNumber_mul_jwAnnihilate_self]
      _ = annihilateProd (a :: tl) := (annihilateProd_cons a tl).symm

/-- `A * (A† * A) = A` for any disjoint nodup excitation (`main.tex:180`). -/
theorem uccExcitation_mul_conjTranspose_mul_self {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs) :
    uccExcitation virts occs * (uccExcitation virts occs)ᴴ * uccExcitation virts occs =
      uccExcitation virts occs := by
  rw [uccExcitation_mul_conjTranspose hv ho hdisj, uccExcitation, Matrix.mul_assoc,
    ← Matrix.mul_assoc (emptyProj occs),
    (emptyProj_commute_createProd_of_disjoint hdisj.symm).eq, Matrix.mul_assoc,
    emptyProj_mul_annihilateProd ho, ← Matrix.mul_assoc, occProj_mul_createProd hv]

private lemma uccExcitation_alg_quad {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) :
    uccExcitation virts occs * uccExcitation virts occs = 0 ∧
    (uccExcitation virts occs)ᴴ * (uccExcitation virts occs)ᴴ = 0 ∧
    uccExcitation virts occs * (uccExcitation virts occs)ᴴ * uccExcitation virts occs =
      uccExcitation virts occs ∧
    (uccExcitation virts occs)ᴴ * uccExcitation virts occs * (uccExcitation virts occs)ᴴ =
      (uccExcitation virts occs)ᴴ := by
  refine ⟨uccExcitation_mul_self hdisj hne, ?_,
    uccExcitation_mul_conjTranspose_mul_self hv ho hdisj, ?_⟩
  · rw [uccExcitation_conjTranspose]
    exact uccExcitation_mul_self hdisj.symm hne.symm
  · have h := uccExcitation_mul_conjTranspose_mul_self ho hv hdisj.symm
    simpa only [uccExcitation_conjTranspose] using h

/-- **Cube identity (``, `main.tex:179-182`)**:
`(A + A†)^3 = A + A†`. -/
theorem uccHermitian_cube {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) :
    (uccHermitian virts occs) ^ 3 = uccHermitian virts occs := by
  obtain ⟨hAA, hAdAd, h1, h2⟩ := uccExcitation_alg_quad hv ho hdisj hne
  have hsq : (uccHermitian virts occs) ^ 2 =
      uccExcitation virts occs * (uccExcitation virts occs)ᴴ +
        (uccExcitation virts occs)ᴴ * uccExcitation virts occs := by
    rw [pow_two, uccHermitian, add_mul, mul_add, mul_add, hAA, hAdAd, zero_add, add_zero]
  have hz1 : uccExcitation virts occs * (uccExcitation virts occs)ᴴ *
      (uccExcitation virts occs)ᴴ = 0 := by
    rw [Matrix.mul_assoc, hAdAd, mul_zero]
  have hz2 : (uccExcitation virts occs)ᴴ * uccExcitation virts occs *
      uccExcitation virts occs = 0 := by
    rw [Matrix.mul_assoc, hAA, mul_zero]
  rw [pow_succ, hsq]
  nth_rw 1 [uccHermitian]
  rw [add_mul, mul_add, mul_add, h1, h2, hz1, hz2, add_zero, zero_add, ← uccHermitian]

/-- Square of the anti-Hermitian generator `(A - A†)^2 = -(A A† + A† A)`. -/
theorem uccGenerator_sq {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) :
    (uccGenerator virts occs) ^ 2 =
      -(occProj virts * emptyProj occs + emptyProj virts * occProj occs) := by
  obtain ⟨hAA, hAdAd, _, _⟩ := uccExcitation_alg_quad hv ho hdisj hne
  rw [pow_two, uccGenerator, sub_mul, mul_sub, mul_sub, hAA, hAdAd, zero_sub, sub_zero,
    uccExcitation_mul_conjTranspose hv ho hdisj, uccExcitation_conjTranspose_mul hv ho hdisj,
    neg_add]
  abel

/-- Cube of the anti-Hermitian generator `(A - A†)^3 = -(A - A†)`. -/
theorem uccGenerator_cube {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) :
    (uccGenerator virts occs) ^ 3 = -uccGenerator virts occs := by
  obtain ⟨hAA, hAdAd, h1, h2⟩ := uccExcitation_alg_quad hv ho hdisj hne
  have hsq : (uccGenerator virts occs) ^ 2 =
      -(uccExcitation virts occs * (uccExcitation virts occs)ᴴ) -
        (uccExcitation virts occs)ᴴ * uccExcitation virts occs := by
    rw [pow_two, uccGenerator, sub_mul, mul_sub, mul_sub, hAA, hAdAd, zero_sub, sub_zero]
  have hz1 : uccExcitation virts occs * (uccExcitation virts occs)ᴴ *
      (uccExcitation virts occs)ᴴ = 0 := by
    rw [Matrix.mul_assoc, hAdAd, mul_zero]
  have hz2 : (uccExcitation virts occs)ᴴ * uccExcitation virts occs *
      uccExcitation virts occs = 0 := by
    rw [Matrix.mul_assoc, hAA, mul_zero]
  rw [pow_succ, hsq]
  nth_rw 1 [uccGenerator]
  rw [sub_mul, neg_mul, mul_sub, mul_sub, h1, h2, hz1, hz2, sub_zero, zero_sub, uccGenerator]
  abel

/-- **Hidden `SU(2)` identity for any single UCC factor (``,
`main.tex:184-192`)**:
`exp (θ (A - A†)) = I + sin θ (A - A†) + (cos θ - 1) (∏ n_a ∏ (1 - n_i) + ∏ (1 - n_a) ∏ n_i)`. -/
theorem uccFactor_eq_su2_identity {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) (θ : ℝ) :
    uccFactor θ virts occs =
      1 + (Real.sin θ : ℂ) • uccGenerator virts occs +
        ((Real.cos θ - 1 : ℝ) : ℂ) •
          (occProj virts * emptyProj occs + emptyProj virts * occProj occs) := by
  rw [uccFactor, exp_smul_of_cube_eq_neg _ (uccGenerator_cube hv ho hdisj hne) θ,
    uccGenerator_sq hv ho hdisj hne, neg_neg]

/-! ### Action of `uccExcitation` and `uccFactor` on computational basis states -/

/-- Matrix-vector action of `uccExcitation` vanishes unless all `occs` are occupied and all `virts`
are empty. -/
theorem uccExcitation_mulVec_ket_eq_zero {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (x : Fin N → Bool) (h : ¬ ((∀ i ∈ occs, x i = true) ∧ (∀ a ∈ virts, x a = false))) :
    uccExcitation virts occs *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
  have hproj : (emptyProj virts * occProj occs) *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, mul_one, Pi.zero_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [emptyProj_apply, occProj_apply]
        by_cases h1 : ∀ a ∈ virts, x a = false <;> by_cases h2 : ∀ i ∈ occs, x i = true
        · exact (h ⟨h2, h1⟩).elim
        · simp [h2]
        · simp [h1]
        · simp [h1]
      · intro z _ hz; rw [occProj_apply]; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hz; simp [Cslib.Quantum.ket_apply, hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hkey : uccExcitation virts occs * (emptyProj virts * occProj occs) =
      uccExcitation virts occs := by
    rw [← uccExcitation_conjTranspose_mul hv ho hdisj, ← Matrix.mul_assoc,
      uccExcitation_mul_conjTranspose_mul_self hv ho hdisj]
  rw [← hkey, ← Matrix.mulVec_mulVec, hproj, Matrix.mulVec_zero]

/-- Action of `uccFactor θ virts occs` on an excitable basis state (`occs` occupied, `virts` empty):
`cos θ |x⟩ + sin θ A |x⟩` (`main.tex:193`). -/
theorem uccFactor_mulVec_ket_excite {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) (θ : ℝ) (x : Fin N → Bool)
    (hoccs : ∀ i ∈ occs, x i = true) (hvirts : ∀ a ∈ virts, x a = false) :
    uccFactor θ virts occs *ᵥ (Cslib.Quantum.ket x).ofLp =
      (Real.cos θ : ℂ) • (Cslib.Quantum.ket x).ofLp +
        (Real.sin θ : ℂ) • (uccExcitation virts occs *ᵥ (Cslib.Quantum.ket x).ofLp) := by
  rw [uccFactor_eq_su2_identity hv ho hdisj hne θ]
  have hdeex : (uccExcitation virts occs)ᴴ *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    rw [uccExcitation_conjTranspose]
    refine uccExcitation_mulVec_ket_eq_zero ho hv hdisj.symm x fun h ↦ ?_
    rcases hne with hvne | hone
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil virts hvne
      have h1 := h.1 a ha
      have h2 := hvirts a ha
      simp [h2] at h1
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occs hone
      have h1 := h.2 i hi
      have h2 := hoccs i hi
      simp [h2] at h1
  have hP1 : (occProj virts * emptyProj occs) *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    rw [← uccExcitation_mul_conjTranspose hv ho hdisj, ← Matrix.mulVec_mulVec, hdeex,
      Matrix.mulVec_zero]
  have hP2 : (emptyProj virts * occProj occs) *ᵥ (Cslib.Quantum.ket x).ofLp =
      (Cslib.Quantum.ket x).ofLp := by
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [Cslib.Quantum.ket_apply, Cslib.Quantum.ket_apply, emptyProj_apply, occProj_apply]
        split_ifs <;> simp_all
      · intro z _ hz; rw [occProj_apply]; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hz; simp [Cslib.Quantum.ket_apply, hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, uccGenerator,
    Matrix.sub_mulVec, hdeex, sub_zero, hP1, hP2, zero_add]
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Action of `uccFactor θ virts occs` on a de-excitable basis state (`virts` occupied, `occs`
empty): `cos θ |x⟩ - sin θ A† |x⟩` (`main.tex:193`). -/
theorem uccFactor_mulVec_ket_deexcite {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) (θ : ℝ) (x : Fin N → Bool)
    (hvirts : ∀ a ∈ virts, x a = true) (hoccs : ∀ i ∈ occs, x i = false) :
    uccFactor θ virts occs *ᵥ (Cslib.Quantum.ket x).ofLp =
      (Real.cos θ : ℂ) • (Cslib.Quantum.ket x).ofLp -
        (Real.sin θ : ℂ) • ((uccExcitation virts occs)ᴴ *ᵥ (Cslib.Quantum.ket x).ofLp) := by
  have hswap : uccFactor θ virts occs = uccFactor (-θ) occs virts := by
    rw [← uccFactor_conjTranspose, uccFactor_swap]
  rw [hswap, uccFactor_mulVec_ket_excite ho hv hdisj.symm hne.symm (-θ) x hvirts hoccs,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg,
    uccExcitation_conjTranspose]

/-- Action of `uccFactor θ virts occs` on a basis state that is neither excitable nor de-excitable:
it leaves `|x⟩` unchanged (`main.tex:193`). -/
theorem uccFactor_mulVec_ket_fix {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (hne : virts ≠ [] ∨ occs ≠ []) (θ : ℝ) (x : Fin N → Bool)
    (h1 : ¬ ((∀ i ∈ occs, x i = true) ∧ (∀ a ∈ virts, x a = false)))
    (h2 : ¬ ((∀ a ∈ virts, x a = true) ∧ (∀ i ∈ occs, x i = false))) :
    uccFactor θ virts occs *ᵥ (Cslib.Quantum.ket x).ofLp = (Cslib.Quantum.ket x).ofLp := by
  rw [uccFactor_eq_su2_identity hv ho hdisj hne θ]
  have hA : uccExcitation virts occs *ᵥ (Cslib.Quantum.ket x).ofLp = 0 :=
    uccExcitation_mulVec_ket_eq_zero hv ho hdisj x h1
  have hAd : (uccExcitation virts occs)ᴴ *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    rw [uccExcitation_conjTranspose]
    exact uccExcitation_mulVec_ket_eq_zero ho hv hdisj.symm x h2
  have hP1 : (occProj virts * emptyProj occs) *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    rw [← uccExcitation_mul_conjTranspose hv ho hdisj, ← Matrix.mulVec_mulVec, hAd,
      Matrix.mulVec_zero]
  have hP2 : (emptyProj virts * occProj occs) *ᵥ (Cslib.Quantum.ket x).ofLp = 0 := by
    rw [← uccExcitation_conjTranspose_mul hv ho hdisj, ← Matrix.mulVec_mulVec, hA,
      Matrix.mulVec_zero]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, uccGenerator,
    Matrix.sub_mulVec, hA, hAd, hP1, hP2, sub_self, add_zero, smul_zero]

end Papers.arxiv_2111_02589
