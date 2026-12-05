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

public import Papers.arxiv_2111_02589.FermionUCC

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jordan-Wigner Doubles Expansion, Table 1, Rank-`n` Exactness, and Appendix A Symmetry

This module formalizes Section II.D and Appendix A of `arXiv:2111.02589`:
* The exact 8-term Jordan-Wigner Pauli-string expansion of the UCC doubles factor
  (``, `main.tex:206-213`).
* Table 1 (``, `main.tex:216-233`) and pairwise commutativity of the
  eight Pauli strings, yielding exact Trotter factorization (`main.tex:234, 257`).
* General rank-`n` exactness (`main.tex:257`): `2^(2n-1)` odd-`Y`-count Pauli strings all
  pairwise commute, so their exponentials factor exactly in any order.
* Appendix A (`main.tex:708`): swapping `(U₁, U₂) ↔ (U₃, U₄)` maps the positive-sign doubles
  Pauli strings bijectively onto the negative-sign ones and yields the Hermitian adjoint.

## Main definitions

* `Papers.arxiv_2111_02589.doublePauliPattern`, `Papers.arxiv_2111_02589.doublePauliSign`,
  `Papers.arxiv_2111_02589.doublePauliString`: the eight signed Pauli strings of Eq.
  (`\ref{doublefactor_jw}`).
* `Papers.arxiv_2111_02589.expectedCommutationTable`: the 8×8 integer matrix of Table 1.
* `Papers.arxiv_2111_02589.rankNPauliString`: general rank-`n` UCC Pauli string.
* `Papers.arxiv_2111_02589.doubleSwapPerm`: the Appendix A index-swap involution on `Fin 8`.

## Main results

* `Papers.arxiv_2111_02589.doublePauli_commutation_table`: Table 1 (``).
* `Papers.arxiv_2111_02589.doubleFactor_jw_eq`: Eq. (`\ref{doublefactor_jw}`).
* `Papers.arxiv_2111_02589.doubleFactor_eq_prod_exp`: exactness of factorized UCC doubles.
* `Papers.arxiv_2111_02589.rankNPauliString_commute_of_odd`,
  `Papers.arxiv_2111_02589.card_odd_subsets_even`,
  `Papers.arxiv_2111_02589.exp_sum_odd_rankNPauli_eq_prod`: general rank-`n` exactness.
* `Papers.arxiv_2111_02589.doubleFactor_swap_eq_conjTranspose`: Appendix A adjoint identity.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex
open scoped BigOperators

/-! ### Doubles Jordan-Wigner expansion (``) & Table 1 -/

/-- The eight 4-qubit Pauli patterns of Eq. (`\ref{doublefactor_jw}`, `main.tex:208-211`) and
Table 1 (``, `main.tex:216-233`), indexed by `Fin 8` on qubits
`(l, k, j, i) ↔ (0, 1, 2, 3)`. -/
@[expose] def doublePauliPattern : Fin 8 → Fin 4 → SinglePauli
  | 0, 0 => .X | 0, 1 => .X | 0, 2 => .Y | 0, 3 => .X
  | 1, 0 => .Y | 1, 1 => .X | 1, 2 => .Y | 1, 3 => .Y
  | 2, 0 => .X | 2, 1 => .Y | 2, 2 => .Y | 2, 3 => .Y
  | 3, 0 => .X | 3, 1 => .X | 3, 2 => .X | 3, 3 => .Y
  | 4, 0 => .Y | 4, 1 => .X | 4, 2 => .X | 4, 3 => .X
  | 5, 0 => .X | 5, 1 => .Y | 5, 2 => .X | 5, 3 => .X
  | 6, 0 => .Y | 6, 1 => .Y | 6, 2 => .Y | 6, 3 => .X
  | 7, 0 => .Y | 7, 1 => .Y | 7, 2 => .X | 7, 3 => .Y

/-- Real signs (`+1` for terms 0–3, `-1` for terms 4–7) in Eq. (`\ref{doublefactor_jw}`). -/
def doublePauliSignReal (r : Fin 8) : ℝ :=
  if r.val < 4 then 1 else -1

/-- Complex signs (`+1` for terms 0–3, `-1` for terms 4–7) in Eq. (`\ref{doublefactor_jw}`). -/
def doublePauliSign (r : Fin 8) : ℂ :=
  if r.val < 4 then 1 else -1

/-- Casting `doublePauliSignReal r` to `ℂ` yields `doublePauliSign r`. -/
theorem doublePauliSignReal_cast (r : Fin 8) :
    (doublePauliSignReal r : ℂ) = doublePauliSign r := by
  unfold doublePauliSignReal doublePauliSign
  split_ifs <;> simp

/-- The eight `N`-qubit Pauli strings appearing in Eq. (`\ref{doublefactor_jw}`,
`main.tex:207-212`) for `l < k < j < i`: the 4-qubit pattern `doublePauliPattern r` on
`(l, k, j, i)`, `Z` on the intervals `(l, k)` and `(j, i)`, and `I` elsewhere. -/
def doublePauliString {N : ℕ} (l k j i : Fin N) (r : Fin 8) : PauliString N :=
  fun m ↦
    if m = l then doublePauliPattern r 0
    else if m = k then doublePauliPattern r 1
    else if m = j then doublePauliPattern r 2
    else if m = i then doublePauliPattern r 3
    else if (l < m ∧ m < k) ∨ (j < m ∧ m < i) then .Z
    else .I

/-- Exact non-identity support of `doublePauliString l k j i r` for `l < k` and `j < i`:
the closed intervals `[l, k] ∪ [j, i]`. -/
theorem doublePauliString_ne_I_iff {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hji : j < i) (r : Fin 8) (m : Fin N) :
    doublePauliString l k j i r m ≠ .I ↔ (l ≤ m ∧ m ≤ k) ∨ (j ≤ m ∧ m ≤ i) := by
  have hXY : ∀ t : Fin 4, doublePauliPattern r t ≠ .I := fun t ↦ by
    fin_cases r <;> fin_cases t <;> decide
  unfold doublePauliString
  by_cases hml : m = l
  · subst hml; simp [le_of_lt hlk, hXY 0]
  by_cases hmk : m = k
  · subst hmk; simp [hml, le_of_lt hlk, hXY 1]
  by_cases hmj : m = j
  · subst hmj; simp [hml, hmk, le_of_lt hji, hXY 2]
  by_cases hmi : m = i
  · subst hmi; simp [hml, hmk, hmj, le_of_lt hji, hXY 3]
  simp only [hml, hmk, hmj, hmi, ↓reduceIte]
  have hlt : ((l < m ∧ m < k) ∨ (j < m ∧ m < i)) ↔ ((l ≤ m ∧ m ≤ k) ∨ (j ≤ m ∧ m ≤ i)) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
      · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hml), lt_of_le_of_ne h2 hmk⟩
      · exact Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hmj), lt_of_le_of_ne h2 hmi⟩
  rw [← hlt]
  split_ifs <;> simp_all

/-- Exact 8×8 commutation table of Table 1 (``, `main.tex:216-233`):
number of anticommuting indices between the eight 4-qubit Pauli strings. -/
@[expose] def expectedCommutationTable : Fin 8 → Fin 8 → ℕ
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 2 | 0, 5 => 2 | 0, 6 => 2 | 0, 7 => 4
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 4 | 1, 6 => 2 | 1, 7 => 2
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 4 | 2, 5 => 2 | 2, 6 => 2 | 2, 7 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 2 | 3, 6 => 4 | 3, 7 => 2
  | 4, 0 => 2 | 4, 1 => 2 | 4, 2 => 4 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 2 | 4, 6 => 2 | 4, 7 => 2
  | 5, 0 => 2 | 5, 1 => 4 | 5, 2 => 2 | 5, 3 => 2 | 5, 4 => 2 | 5, 5 => 0 | 5, 6 => 2 | 5, 7 => 2
  | 6, 0 => 2 | 6, 1 => 2 | 6, 2 => 2 | 6, 3 => 4 | 6, 4 => 2 | 6, 5 => 2 | 6, 6 => 0 | 6, 7 => 2
  | 7, 0 => 4 | 7, 1 => 2 | 7, 2 => 2 | 7, 3 => 2 | 7, 4 => 2 | 7, 5 => 2 | 7, 6 => 2 | 7, 7 => 0

/-- **Table 1 (``, `main.tex:216-233`)**: Every entry of the 8×8
anticommuting-index table matches `expectedCommutationTable`, and is even (`0`, `2`, or `4`). -/
theorem doublePauli_commutation_table (r s : Fin 8) :
    (anticommIndices (doublePauliPattern r) (doublePauliPattern s)).card =
      expectedCommutationTable r s ∧
      Even (anticommIndices (doublePauliPattern r) (doublePauliPattern s)).card := by
  fin_cases r <;> fin_cases s <;> decide

/-- All eight `N`-qubit Pauli strings in Eq. (`\ref{doublefactor_jw}`) pairwise commute for
`l < k < j < i`. -/
theorem doublePauliString_commute {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (r s : Fin 8) :
    Commute (pauliStringMatrix (doublePauliString l k j i r))
      (pauliStringMatrix (doublePauliString l k j i s)) := by
  rw [pauliString_commute_iff_even_anticomm]
  have hlj : l < j := lt_trans hlk hkj
  have hli : l < i := lt_trans hlj hji
  have hki : k < i := lt_trans hkj hji
  have hne_lk : l ≠ k := ne_of_lt hlk
  have hne_lj : l ≠ j := ne_of_lt hlj
  have hne_li : l ≠ i := ne_of_lt hli
  have hne_kj : k ≠ j := ne_of_lt hkj
  have hne_ki : k ≠ i := ne_of_lt hki
  have hne_ji : j ≠ i := ne_of_lt hji
  let pick : Fin 4 → Fin N := fun | 0 => l | 1 => k | 2 => j | 3 => i
  have hcard : (anticommIndices (doublePauliString l k j i r)
      (doublePauliString l k j i s)).card =
      (anticommIndices (doublePauliPattern r) (doublePauliPattern s)).card := by
    refine Finset.card_bij (fun m _ ↦
      if m = l then (0 : Fin 4) else if m = k then 1 else if m = j then 2 else 3) ?_ ?_ ?_
    · intro m hm
      rw [mem_anticommIndices] at hm ⊢
      by_cases hml : m = l
      · subst hml; simpa [doublePauliString] using hm
      by_cases hmk : m = k
      · subst hmk; simpa [doublePauliString, hml] using hm
      by_cases hmj : m = j
      · subst hmj; simpa [doublePauliString, hml, hmk] using hm
      by_cases hmi : m = i
      · subst hmi; simpa [doublePauliString, hml, hmk, hmj] using hm
      simp only [doublePauliString, hml, hmk, hmj, hmi, ↓reduceIte] at hm
      split_ifs at hm <;> simp at hm
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [mem_anticommIndices] at hm₁ hm₂
      have hmem : ∀ m, singlePauliAnticomm (doublePauliString l k j i r m)
          (doublePauliString l k j i s m) = true → m = l ∨ m = k ∨ m = j ∨ m = i := by
        intro m hm
        by_contra hnot
        push Not at hnot
        simp only [doublePauliString, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ↓reduceIte] at hm
        split_ifs at hm <;> simp at hm
      rcases hmem m₁ hm₁ with rfl | rfl | rfl | rfl <;>
        rcases hmem m₂ hm₂ with rfl | rfl | rfl | rfl <;>
        simp [hne_lk.symm, hne_lj.symm, hne_li.symm, hne_kj.symm, hne_ki.symm,
          hne_ji.symm] at heq ⊢
    · intro t ht
      refine ⟨pick t, ?_, ?_⟩
      · rw [mem_anticommIndices] at ht ⊢
        fin_cases t
        · simpa [pick, doublePauliString] using ht
        · simpa [pick, doublePauliString, hne_lk.symm] using ht
        · simpa [pick, doublePauliString, hne_lj.symm, hne_kj.symm] using ht
        · simpa [pick, doublePauliString, hne_li.symm, hne_ki.symm, hne_ji.symm] using ht
      · fin_cases t
        · simp [pick]
        · simp [pick, hne_lk.symm]
        · simp [pick, hne_lj.symm, hne_kj.symm]
        · simp [pick, hne_li.symm, hne_ki.symm, hne_ji.symm]
  rw [hcard]
  exact (doublePauli_commutation_table r s).2

private lemma singlePauli_flip_zero {p : SinglePauli} (hp : p = .X ∨ p = .Y) {b c : Bool}
    (h : b = c) : singlePauliMatrix p b c = 0 := by
  subst h
  rcases hp with rfl | rfl
  · cases b <;> simp [Cslib.Quantum.pauliX_apply]
  · cases b <;> simp [pauliY_apply]

private lemma doublePauliPattern_is_XY (r : Fin 8) (t : Fin 4) :
    doublePauliPattern r t = .X ∨ doublePauliPattern r t = .Y := by
  fin_cases r <;> fin_cases t <;> simp [doublePauliPattern]

private lemma doublePauli_local_sum (yl xl yk xk yj xj yi xi : Bool) :
    (∑ r : Fin 8, doublePauliSign r *
      singlePauliMatrix (doublePauliPattern r 0) yl xl *
      singlePauliMatrix (doublePauliPattern r 1) yk xk *
      singlePauliMatrix (doublePauliPattern r 2) yj xj *
      singlePauliMatrix (doublePauliPattern r 3) yi xi) =
    if (xl = true ∧ xk = true ∧ xj = false ∧ xi = false ∧
        yl = false ∧ yk = false ∧ yj = true ∧ yi = true) then (8 * Complex.I)
    else if (xl = false ∧ xk = false ∧ xj = true ∧ xi = true ∧
        yl = true ∧ yk = true ∧ yj = false ∧ yi = false) then (-8 * Complex.I)
    else 0 := by
  by_cases hfl : yl = !xl ∧ yk = !xk ∧ yj = !xj ∧ yi = !xi
  · rcases hfl with ⟨rfl, rfl, rfl, rfl⟩
    cases xl <;> cases xk <;> cases xj <;> cases xi <;>
      simp [Fin.sum_univ_eight, doublePauliSign, doublePauliPattern,
        Cslib.Quantum.pauliX_apply, pauliY_apply] <;> ring
  · have hzero : ∀ r : Fin 8,
        doublePauliSign r *
          singlePauliMatrix (doublePauliPattern r 0) yl xl *
          singlePauliMatrix (doublePauliPattern r 1) yk xk *
          singlePauliMatrix (doublePauliPattern r 2) yj xj *
          singlePauliMatrix (doublePauliPattern r 3) yi xi = 0 := by
      intro r
      have hne : yl = xl ∨ yk = xk ∨ yj = xj ∨ yi = xi := by
        cases yl <;> cases xl <;> cases yk <;> cases xk <;>
          cases yj <;> cases xj <;> cases yi <;> cases xi <;> simp_all
      rcases hne with h0 | h1 | h2 | h3
      · rw [singlePauli_flip_zero (doublePauliPattern_is_XY r 0) h0]; ring
      · rw [singlePauli_flip_zero (doublePauliPattern_is_XY r 1) h1]; ring
      · rw [singlePauli_flip_zero (doublePauliPattern_is_XY r 2) h2]; ring
      · rw [singlePauli_flip_zero (doublePauliPattern_is_XY r 3) h3]; ring
    rw [Finset.sum_eq_zero fun r _ ↦ hzero r]
    split_ifs with c1 c2
    · exfalso; exact hfl ⟨by simp [c1.1, c1.2.2.2.2.1], by simp [c1.2.1, c1.2.2.2.2.2.1],
        by simp [c1.2.2.1, c1.2.2.2.2.2.2.1], by simp [c1.2.2.2.1, c1.2.2.2.2.2.2.2]⟩
    · exfalso; exact hfl ⟨by simp [c2.1, c2.2.2.2.2.1], by simp [c2.2.1, c2.2.2.2.2.2.1],
        by simp [c2.2.2.1, c2.2.2.2.2.2.2.1], by simp [c2.2.2.2.1, c2.2.2.2.2.2.2.2]⟩
    · rfl

/-- Explicit Jordan-Wigner generator expansion for a doubles UCC operator (`l < k < j < i`),
matching the exponent of Eq. (`\ref{doublefactor_jw}`, `main.tex:206-213`). -/
theorem doubleGenerator_eq_jw_sum {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (θ : ℝ) :
    ((θ / 2 : ℝ) : ℂ) • uccGenerator [i, j] [l, k] =
      (Complex.I * (θ : ℂ) / 16) •
        ∑ r : Fin 8, doublePauliSign r • pauliStringMatrix (doublePauliString l k j i r) := by
  have hlj : l < j := lt_trans hlk hkj
  have hli : l < i := lt_trans hlj hji
  have hki : k < i := lt_trans hkj hji
  have hne_lk : l ≠ k := ne_of_lt hlk
  have hne_lj : l ≠ j := ne_of_lt hlj
  have hne_li : l ≠ i := ne_of_lt hli
  have hne_kj : k ≠ j := ne_of_lt hkj
  have hne_ki : k ≠ i := ne_of_lt hki
  have hne_ji : j ≠ i := ne_of_lt hji
  have hA : uccExcitation [i, j] [l, k] =
      jwCreate N i * jwCreate N j * jwAnnihilate N k * jwAnnihilate N l := by
    rw [uccExcitation_cons_left, uccExcitation_cons_left, uccExcitation_cons_right,
      uccExcitation_cons_right, uccExcitation_nil_nil, one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  let S4 : Finset (Fin N) := {l, k, j, i}
  have hrest : ∀ (r : Fin 8) (y x : Fin N → Bool),
      pauliStringMatrix (doublePauliString l k j i r) y x =
        (singlePauliMatrix (doublePauliPattern r 0) (y l) (x l) *
         singlePauliMatrix (doublePauliPattern r 1) (y k) (x k) *
         singlePauliMatrix (doublePauliPattern r 2) (y j) (x j) *
         singlePauliMatrix (doublePauliPattern r 3) (y i) (x i)) *
        (if ∀ m, m ∉ S4 → y m = x m then
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)),
            if x m then (-1 : ℂ) else 1
         else 0) := by
    intro r y x
    rw [pauliStringMatrix_apply]
    have hsplit : (Finset.univ : Finset (Fin N)) = S4 ∪ (Finset.univ \ S4) := by
      ext m; simp [S4]
    have hdisj4 : Disjoint S4 (Finset.univ \ S4) := Finset.disjoint_sdiff
    nth_rw 1 [hsplit]
    rw [Finset.prod_union hdisj4]
    congr 1
    · simp only [S4]
      rw [Finset.prod_insert (by simp [hne_lk, hne_lj, hne_li]),
        Finset.prod_insert (by simp [hne_kj, hne_ki]),
        Finset.prod_insert (by simp [hne_ji]), Finset.prod_singleton]
      simp [doublePauliString, hne_lk.symm, hne_lj.symm, hne_li.symm, hne_kj.symm, hne_ki.symm,
        hne_ji.symm, mul_assoc]
    · split_ifs with hagree
      · have hsub : Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)) ⊆
            Finset.univ \ S4 := by
          intro m hm
          rw [Finset.mem_filter] at hm
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or]
          rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ne_of_gt h1, ne_of_lt h2, ne_of_lt (lt_trans h2 hkj),
              ne_of_lt (lt_trans h2 hki)⟩
          · exact ⟨ne_of_gt (lt_trans hlj h1), ne_of_gt (lt_trans hkj h1),
              ne_of_gt h1, ne_of_lt h2⟩
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hmS : m ∉ S4 := (Finset.mem_sdiff.mp (hsub hm)).2
          have hcond : (l < m ∧ m < k) ∨ (j < m ∧ m < i) := (Finset.mem_filter.mp hm).2
          have hml : m ≠ l := fun h ↦ hmS (by simp [S4, h])
          have hmk : m ≠ k := fun h ↦ hmS (by simp [S4, h])
          have hmj : m ≠ j := fun h ↦ hmS (by simp [S4, h])
          have hmi : m ≠ i := fun h ↦ hmS (by simp [S4, h])
          simp [doublePauliString, hml, hmk, hmj, hmi, hcond, hagree m hmS,
            Cslib.Quantum.pauliZ_apply]
        · intro m hm hmnot
          have hmS : m ∉ S4 := (Finset.mem_sdiff.mp hm).2
          have hcond : ¬ ((l < m ∧ m < k) ∨ (j < m ∧ m < i)) := by
            simpa [Finset.mem_filter] using hmnot
          have hml : m ≠ l := fun h ↦ hmS (by simp [S4, h])
          have hmk : m ≠ k := fun h ↦ hmS (by simp [S4, h])
          have hmj : m ≠ j := fun h ↦ hmS (by simp [S4, h])
          have hmi : m ≠ i := fun h ↦ hmS (by simp [S4, h])
          simp [doublePauliString, hml, hmk, hmj, hmi, hcond, hagree m hmS]
      · push Not at hagree
        obtain ⟨m, hmS, hne⟩ := hagree
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hmS⟩) ?_
        have hml : m ≠ l := fun h ↦ hmS (by simp [S4, h])
        have hmk : m ≠ k := fun h ↦ hmS (by simp [S4, h])
        have hmj : m ≠ j := fun h ↦ hmS (by simp [S4, h])
        have hmi : m ≠ i := fun h ↦ hmS (by simp [S4, h])
        simp only [doublePauliString, hml, hmk, hmj, hmi, ↓reduceIte]
        split_ifs <;> simp [Cslib.Quantum.pauliZ_apply, hne]
  have hsign_prod : ∀ x : Fin N → Bool, x l = true → x k = true → x j = false → x i = false →
      jwSign N i (Function.update (Function.update (Function.update x l false) k false) j true) *
      jwSign N j (Function.update (Function.update x l false) k false) *
      jwSign N k (Function.update x l false) *
      jwSign N l x =
      -(∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)),
        if x m then (-1 : ℂ) else 1) := by
    intro x hxl hxk hxj hxi
    have hsi : jwSign N i
        (Function.update (Function.update (Function.update x l false) k false) j true) =
        jwSign N i x := by
      rw [jwSign_update_of_gt N hji, jwSign_update_of_gt N hki, jwSign_update_of_gt N hli]
    have hsj : jwSign N j (Function.update (Function.update x l false) k false) =
        jwSign N j x := by
      rw [jwSign_update_of_gt N hkj, jwSign_update_of_gt N hlj]
    have hsk : jwSign N k (Function.update x l false) = jwSign N k x := by
      rw [jwSign_update_of_gt N hlk]
    rw [hsi, hsj, hsk]
    have hdisj_int : Disjoint
        (Finset.univ.filter (fun m : Fin N ↦ l < m ∧ m < k))
        (Finset.univ.filter (fun m : Fin N ↦ j < m ∧ m < i)) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact lt_asymm (lt_trans h1.2 hkj) h2.1
    have hunion : Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)) =
        (Finset.univ.filter (fun m : Fin N ↦ l < m ∧ m < k)) ∪
          (Finset.univ.filter (fun m : Fin N ↦ j < m ∧ m < i)) := by
      ext m; simp [Finset.mem_filter, Finset.mem_union]
    rw [hunion, Finset.prod_union hdisj_int, mul_assoc (jwSign N i x * jwSign N j x),
      jwSign_mul_jwSign_of_lt N hji x, jwSign_mul_jwSign_of_lt N hlk x, hxi, hxk]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    ring
  have hA_apply : ∀ y x : Fin N → Bool,
      uccExcitation [i, j] [l, k] y x =
        if (x l = true ∧ x k = true ∧ x j = false ∧ x i = false ∧
            y l = false ∧ y k = false ∧ y j = true ∧ y i = true ∧
            ∀ m, m ∉ S4 → y m = x m) then
          -(∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)),
            if x m then (-1 : ℂ) else 1)
        else 0 := by
    intro y x
    rw [hA]
    let z1 := Function.update x l false
    let z2 := Function.update z1 k false
    let z3 := Function.update z2 j true
    let z4 := Function.update z3 i true
    have hstep1 : (jwCreate N i * jwCreate N j * jwAnnihilate N k * jwAnnihilate N l) y x =
        (jwCreate N i * jwCreate N j * jwAnnihilate N k) y z1 * jwAnnihilate N l z1 x := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z1]
      · intro z _ hz; dsimp only [z1] at hz; rw [jwAnnihilate_apply]; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hstep2 : (jwCreate N i * jwCreate N j * jwAnnihilate N k) y z1 =
        (jwCreate N i * jwCreate N j) y z2 * jwAnnihilate N k z2 z1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z2]
      · intro z _ hz; dsimp only [z2] at hz; rw [jwAnnihilate_apply]; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hstep3 : (jwCreate N i * jwCreate N j) y z2 =
        jwCreate N i y z3 * jwCreate N j z3 z2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z3]
      · intro z _ hz; dsimp only [z3] at hz; rw [jwCreate_apply N j z z2]; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hstep1, hstep2, hstep3, jwCreate_apply, jwCreate_apply, jwAnnihilate_apply,
      jwAnnihilate_apply]
    have hz1k : z1 k = x k := Function.update_of_ne hne_lk.symm _ _
    have hz2j : z2 j = x j := by
      simp [z2, z1, Function.update_of_ne hne_kj.symm, Function.update_of_ne hne_lj.symm]
    have hz3i : z3 i = x i := by
      simp [z3, z2, z1, Function.update_of_ne hne_ji.symm, Function.update_of_ne hne_ki.symm,
        Function.update_of_ne hne_li.symm]
    have hyz4 : (y = z4) ↔
        (y l = false ∧ y k = false ∧ y j = true ∧ y i = true ∧ ∀ m, m ∉ S4 → y m = x m) := by
      constructor
      · intro hy; subst hy
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [z4, z3, z2, z1, Function.update_of_ne hne_li, Function.update_of_ne hne_lj,
            Function.update_of_ne hne_lk]
        · simp [z4, z3, z2, Function.update_of_ne hne_ki, Function.update_of_ne hne_kj]
        · simp [z4, z3, Function.update_of_ne hne_ji]
        · simp [z4]
        · intro m hm
          simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [z4, z3, z2, z1, Function.update_of_ne hm.2.2.2, Function.update_of_ne hm.2.2.1,
            Function.update_of_ne hm.2.1, Function.update_of_ne hm.1]
      · rintro ⟨hyl, hyk, hyj, hyi, hrest'⟩
        funext m
        by_cases hmi : m = i
        · subst hmi; simp [z4, hyi]
        by_cases hmj : m = j
        · subst hmj; simp [z4, z3, Function.update_of_ne hne_ji, hyj]
        by_cases hmk : m = k
        · subst hmk
          simp [z4, z3, z2, Function.update_of_ne hne_ki, Function.update_of_ne hne_kj, hyk]
        by_cases hml : m = l
        · subst hml
          simp [z4, z3, z2, z1, Function.update_of_ne hne_li, Function.update_of_ne hne_lj,
            Function.update_of_ne hne_lk, hyl]
        have hmS : m ∉ S4 := by simp [S4, hml, hmk, hmj, hmi]
        simp [z4, z3, z2, z1, Function.update_of_ne hmi, Function.update_of_ne hmj,
          Function.update_of_ne hmk, Function.update_of_ne hml, hrest' m hmS]
    rw [hz1k, hz2j, hz3i]
    by_cases hcond : x l = true ∧ x k = true ∧ x j = false ∧ x i = false ∧ y = z4
    · have hcond2 : x l = true ∧ x k = true ∧ x j = false ∧ x i = false ∧
          y l = false ∧ y k = false ∧ y j = true ∧ y i = true ∧ ∀ m, m ∉ S4 → y m = x m :=
        ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hyz4.mp hcond.2.2.2.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond.2.2.1, rfl⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond.2.1, rfl⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond.1, rfl⟩)]
      exact hsign_prod x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
    · have hcond2 : ¬ (x l = true ∧ x k = true ∧ x j = false ∧ x i = false ∧
          y l = false ∧ y k = false ∧ y j = true ∧ y i = true ∧ ∀ m, m ∉ S4 → y m = x m) :=
        fun hc ↦ hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hyz4.mpr hc.2.2.2.2⟩
      simp only [hcond2, ↓reduceIte]
      split_ifs with c1 c2 c3 c4
      · exact (hcond ⟨c4.1, c3.1, c2.1, c1.1, c1.2⟩).elim
      all_goals ring
  have hAd_apply : ∀ y x : Fin N → Bool,
      (uccExcitation [i, j] [l, k])ᴴ y x =
        if (x l = false ∧ x k = false ∧ x j = true ∧ x i = true ∧
            y l = true ∧ y k = true ∧ y j = false ∧ y i = false ∧
            ∀ m, m ∉ S4 → y m = x m) then
          -(∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ (l < m ∧ m < k) ∨ (j < m ∧ m < i)),
            if x m then (-1 : ℂ) else 1)
        else 0 := by
    intro y x
    rw [Matrix.conjTranspose_apply, hA_apply x y]
    have hiff : (y l = true ∧ y k = true ∧ y j = false ∧ y i = false ∧
        x l = false ∧ x k = false ∧ x j = true ∧ x i = true ∧ ∀ m, m ∉ S4 → x m = y m) ↔
        (x l = false ∧ x k = false ∧ x j = true ∧ x i = true ∧
        y l = true ∧ y k = true ∧ y j = false ∧ y i = false ∧ ∀ m, m ∉ S4 → y m = x m) := by
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        exact ⟨h5, h6, h7, h8, h1, h2, h3, h4, fun m hm ↦ (h9 m hm).symm⟩
      · rintro ⟨h5, h6, h7, h8, h1, h2, h3, h4, h9⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun m hm ↦ (h9 m hm).symm⟩
    split_ifs with hc1 hc2 hc2
    · simp only [star_neg, star_prod]
      congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hmS : m ∉ S4 := by
        rw [Finset.mem_filter] at hm
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ne_of_gt h1, ne_of_lt h2, ne_of_lt (lt_trans h2 hkj), ne_of_lt (lt_trans h2 hki)⟩
        · exact ⟨ne_of_gt (lt_trans hlj h1), ne_of_gt (lt_trans hkj h1), ne_of_gt h1, ne_of_lt h2⟩
      rw [hc2.2.2.2.2.2.2.2.2 m hmS]
      cases x m <;> simp
    · exact (hc2 (hiff.mp hc1)).elim
    · exact (hc1 (hiff.mpr hc2)).elim
    · exact star_zero _
  ext y x
  simp only [Matrix.smul_apply, Matrix.sum_apply, uccGenerator_apply, smul_eq_mul]
  rw [hA_apply y x, hAd_apply y x]
  simp_rw [hrest, ← mul_assoc (doublePauliSign _), ← Finset.sum_mul]
  rw [doublePauli_local_sum (y l) (x l) (y k) (x k) (y j) (x j) (y i) (x i)]
  by_cases hagree : ∀ m, m ∉ S4 → y m = x m
  · simp only [eq_true hagree, and_true, ↓reduceIte]
    by_cases h1 : x l = true ∧ x k = true ∧ x j = false ∧ x i = false ∧
        y l = false ∧ y k = false ∧ y j = true ∧ y i = true
    · have h2 : ¬ (x l = false ∧ x k = false ∧ x j = true ∧ x i = true ∧
          y l = true ∧ y k = true ∧ y j = false ∧ y i = false) := by
        intro hc; simp [h1.1] at hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2), sub_zero]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring_nf
      rw [Complex.I_sq]
      ring
    · by_cases h2 : x l = false ∧ x k = false ∧ x j = true ∧ x i = true ∧
          y l = true ∧ y k = true ∧ y j = false ∧ y i = false
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2),
          zero_sub, neg_neg]
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
        ring_nf
        rw [Complex.I_sq]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        ring
  · simp only [eq_false hagree, and_false, ↓reduceIte, sub_self, mul_zero]

/-- **Eq. (`\ref{doublefactor_jw}`, `main.tex:206-213`)**: Jordan-Wigner exponential identity for a
factorized UCC doubles operator (`l < k < j < i`). -/
theorem doubleFactor_jw_eq {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (θ : ℝ) :
    uccFactor (θ / 2) [i, j] [l, k] =
      NormedSpace.exp ((Complex.I * (θ : ℂ) / 16) •
        ∑ r : Fin 8, doublePauliSign r • pauliStringMatrix (doublePauliString l k j i r)) := by
  exact uccFactor_eq_exp_of_generator_eq (doubleGenerator_eq_jw_sum hlk hkj hji θ)

/-- **Exactness of the factorized UCC doubles operator (Section II.D, `main.tex:234, 257`)**:
because all eight Pauli strings pairwise commute, the exponential of their sum equals the exact
product of the eight individual Pauli-string exponentials. -/
theorem doubleFactor_eq_prod_exp {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (θ : ℝ) :
    uccFactor (θ / 2) [i, j] [l, k] =
      Finset.univ.noncommProd
        (fun r : Fin 8 ↦ NormedSpace.exp
          (((Complex.I * (θ : ℂ) / 16) * doublePauliSign r) •
            pauliStringMatrix (doublePauliString l k j i r)))
        (fun r _ s _ _ ↦
          ((doublePauliString_commute hlk hkj hji r s).smul_left _).smul_right _ |>.exp) := by
  rw [doubleFactor_jw_eq hlk hkj hji θ, Finset.smul_sum]
  have hsum : (∑ r : Fin 8,
      (Complex.I * (θ : ℂ) / 16) •
        (doublePauliSign r • pauliStringMatrix (doublePauliString l k j i r))) =
      ∑ r : Fin 8,
        ((Complex.I * (θ : ℂ) / 16) * doublePauliSign r) •
          pauliStringMatrix (doublePauliString l k j i r) := by
    refine Finset.sum_congr rfl fun r _ ↦ smul_smul ..
  rw [hsum]
  exact Matrix.exp_sum_of_commute Finset.univ _ fun r _ s _ _ ↦
    ((doublePauliString_commute hlk hkj hji r s).smul_left _).smul_right _

/-! ### General rank-`n` exactness (`main.tex:257`) -/

/-- The subset of `Fin N` where a rank-`n` UCC Pauli string has `Y` on `T`, `X` on `S \ T`,
and a fixed `Z`-string on `zSet` (disjoint from `S`). -/
def rankNPauliString {N : ℕ} (S zSet T : Finset (Fin N)) : PauliString N :=
  fun m ↦ if m ∈ T then .Y else if m ∈ S then .X else if m ∈ zSet then .Z else .I

/-- Two rank-`n` UCC Pauli strings with odd-sized `Y`-sets `T₁, T₂ ⊆ S` always anticommute on an
even number of indices (`|T₁ △ T₂|`), and hence commute (`main.tex:257`). -/
theorem rankNPauliString_commute_of_odd {N : ℕ} (S zSet : Finset (Fin N))
    {T₁ T₂ : Finset (Fin N)} (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S)
    (hodd₁ : Odd T₁.card) (hodd₂ : Odd T₂.card) :
    Commute (pauliStringMatrix (rankNPauliString S zSet T₁))
      (pauliStringMatrix (rankNPauliString S zSet T₂)) := by
  rw [pauliString_commute_iff_even_anticomm]
  have hset : anticommIndices (rankNPauliString S zSet T₁) (rankNPauliString S zSet T₂) =
      symmDiff T₁ T₂ := by
    ext m
    rw [mem_anticommIndices, Finset.mem_symmDiff]
    simp only [rankNPauliString]
    by_cases h1 : m ∈ T₁ <;> by_cases h2 : m ∈ T₂
    · simp [h1, h2]
    · have hmS : m ∈ S := hT₁ h1
      simp [h1, h2, hmS]
    · have hmS : m ∈ S := hT₂ h2
      simp [h1, h2, hmS]
    · by_cases hmS : m ∈ S <;> by_cases hmz : m ∈ zSet <;>
        simp [h1, h2, hmS, hmz]
  rw [hset]
  have hcard : (symmDiff T₁ T₂).card + 2 * (T₁ ∩ T₂).card = T₁.card + T₂.card := by
    have hs : symmDiff T₁ T₂ = (T₁ \ T₂) ∪ (T₂ \ T₁) := rfl
    have hdisj : Disjoint (T₁ \ T₂) (T₂ \ T₁) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hs, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter T₁ T₂
    have h2 := Finset.card_sdiff_add_card_inter T₂ T₁
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨k₁, hk₁⟩ := hodd₁
  obtain ⟨k₂, hk₂⟩ := hodd₂
  refine ⟨k₁ + k₂ + 1 - (T₁ ∩ T₂).card, ?_⟩
  omega

/-- The number of odd-cardinality subsets of a finite set `S` of cardinality `2 * n` (`n ≥ 1`) is
`2 ^ (2 * n - 1)` (`main.tex:257`). -/
theorem card_odd_subsets_even {α : Type*} (S : Finset α) {n : ℕ}
    (hcard : S.card = 2 * n) (hn : 1 ≤ n) :
    (S.powerset.filter (fun T ↦ Odd T.card)).card = 2 ^ (2 * n - 1) := by
  classical
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hnonempty
  have hbij : (S.powerset.filter (fun T ↦ Odd T.card)).card =
      (S.powerset.filter (fun T ↦ Even T.card)).card := by
    refine Finset.card_bij (fun T _ ↦ symmDiff T {a}) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨hxT, _⟩ | ⟨hxa, _⟩
        · exact hT.1 hxT
        · rw [Finset.mem_singleton.mp hxa]; exact ha
      · by_cases haT : a ∈ T
        · have heq : symmDiff T {a} = T.erase a := by
            ext x
            by_cases hxa : x = a
            · subst hxa; simp [Finset.mem_symmDiff, haT]
            · simp [Finset.mem_symmDiff, Finset.mem_erase, hxa]
          rw [heq, Finset.card_erase_of_mem haT]
          obtain ⟨k, hk⟩ := hT.2
          exact ⟨k, by omega⟩
        · have heq : symmDiff T {a} = insert a T := by
            ext x
            by_cases hxa : x = a
            · subst hxa; simp [Finset.mem_symmDiff, haT]
            · simp [Finset.mem_symmDiff, Finset.mem_insert, hxa]
          rw [heq, Finset.card_insert_of_notMem haT]
          obtain ⟨k, hk⟩ := hT.2
          exact ⟨k + 1, by omega⟩
    · intro T₁ _ T₂ _ heq
      have h := congrArg (fun X ↦ symmDiff X {a}) heq
      simpa only [symmDiff_symmDiff_cancel_right] using h
    · intro T hT
      refine ⟨symmDiff T {a}, ?_, by simp [symmDiff_symmDiff_cancel_right]⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨hxT, _⟩ | ⟨hxa, _⟩
        · exact hT.1 hxT
        · rw [Finset.mem_singleton.mp hxa]; exact ha
      · by_cases haT : a ∈ T
        · have heq : symmDiff T {a} = T.erase a := by
            ext x
            by_cases hxa : x = a
            · subst hxa; simp [Finset.mem_symmDiff, haT]
            · simp [Finset.mem_symmDiff, Finset.mem_erase, hxa]
          rw [heq, Finset.card_erase_of_mem haT]
          obtain ⟨k, hk⟩ := hT.2
          have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, haT⟩
          exact ⟨k - 1, by omega⟩
        · have heq : symmDiff T {a} = insert a T := by
            ext x
            by_cases hxa : x = a
            · subst hxa; simp [Finset.mem_symmDiff, haT]
            · simp [Finset.mem_symmDiff, Finset.mem_insert, hxa]
          rw [heq, Finset.card_insert_of_notMem haT]
          obtain ⟨k, hk⟩ := hT.2
          exact ⟨k, by omega⟩
  have hsum : (S.powerset.filter (fun T ↦ Odd T.card)).card +
      (S.powerset.filter (fun T ↦ Even T.card)).card = S.powerset.card := by
    have heq : (S.powerset.filter (fun T ↦ Even T.card)) =
        (S.powerset.filter (fun T ↦ ¬ Odd T.card)) := by
      ext T; simp [Nat.not_odd_iff_even]
    rw [heq]
    exact Finset.card_filter_add_card_filter_not (fun T : Finset α ↦ Odd T.card)
  rw [Finset.card_powerset, hcard, ← hbij] at hsum
  have hpow : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  omega

/-- Exact factorization for ANY linear combination of odd-`Y`-count rank-`n` Pauli strings:
since all strings pairwise commute, the exponential of the sum equals the product of the individual
Pauli-string exponentials (`main.tex:257`). -/
theorem exp_sum_odd_rankNPauli_eq_prod {N : ℕ} (S zSet : Finset (Fin N))
    (c : Finset (Fin N) → ℂ) :
    NormedSpace.exp (∑ T ∈ S.powerset.filter (fun T ↦ Odd T.card),
        c T • pauliStringMatrix (rankNPauliString S zSet T)) =
      (S.powerset.filter (fun T ↦ Odd T.card)).noncommProd
        (fun T ↦ NormedSpace.exp (c T • pauliStringMatrix (rankNPauliString S zSet T)))
        (fun T₁ hT₁ T₂ hT₂ _ ↦ by
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
          exact ((rankNPauliString_commute_of_odd S zSet hT₁.1 hT₂.1 hT₁.2 hT₂.2).smul_left _
            |>.smul_right _).exp) := by
  refine Matrix.exp_sum_of_commute _ _ fun T₁ hT₁ T₂ hT₂ _ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
  exact ((rankNPauliString_commute_of_odd S zSet hT₁.1 hT₂.1 hT₁.2 hT₂.2).smul_left _).smul_right _

/-! ### Appendix A conjugate swap symmetry (`main.tex:708`) -/

/-- Involution on `Fin 8` corresponding to swapping `(U₁, U₂) ↔ (U₃, U₄)` in Appendix A
(`main.tex:708`): swaps pairs `(0, 4), (1, 6), (2, 7), (3, 5)`. -/
def doubleSwapPerm : Equiv.Perm (Fin 8) where
  toFun
    | 0 => 4 | 4 => 0
    | 1 => 6 | 6 => 1
    | 2 => 7 | 7 => 2
    | 3 => 5 | 5 => 3
  invFun
    | 0 => 4 | 4 => 0
    | 1 => 6 | 6 => 1
    | 2 => 7 | 7 => 2
    | 3 => 5 | 5 => 3
  left_inv r := by fin_cases r <;> rfl
  right_inv r := by fin_cases r <;> rfl

/-- **Appendix A (`main.tex:708`)**: Swapping `(U₁, U₂) ↔ (U₃, U₄)` (i.e. indices `(0, 1) ↔ (2, 3)`)
maps each of the 8 doubles Pauli patterns to `doubleSwapPerm r` with opposite sign, thereby negating
the exponent and producing the Hermitian conjugate of the UCC doubles factor. -/
theorem doublePauli_swap_pattern_and_sign (r : Fin 8) :
    doublePauliPattern r 2 = doublePauliPattern (doubleSwapPerm r) 0 ∧
    doublePauliPattern r 3 = doublePauliPattern (doubleSwapPerm r) 1 ∧
    doublePauliPattern r 0 = doublePauliPattern (doubleSwapPerm r) 2 ∧
    doublePauliPattern r 1 = doublePauliPattern (doubleSwapPerm r) 3 ∧
    doublePauliSign (doubleSwapPerm r) = -doublePauliSign r := by
  fin_cases r <;> simp [doublePauliPattern, doubleSwapPerm, doublePauliSign]

/-- Swapping `(l, k) ↔ (j, i)` in the 8-term doubles Pauli sum negates the sum and produces the
Hermitian adjoint of the doubles UCC operator (`main.tex:708`). -/
theorem doubleFactor_swap_eq_conjTranspose {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ) / 16) •
        ∑ r : Fin 8, doublePauliSign r •
          pauliStringMatrix (doublePauliString l k j i (doubleSwapPerm r))) =
      (uccFactor (θ / 2) [i, j] [l, k])ᴴ := by
  have hsum : (∑ r : Fin 8, doublePauliSign r •
      pauliStringMatrix (doublePauliString l k j i (doubleSwapPerm r))) =
      -(∑ r : Fin 8, doublePauliSign r • pauliStringMatrix (doublePauliString l k j i r)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv doubleSwapPerm _ _ fun r ↦ ?_
    have hs := (doublePauli_swap_pattern_and_sign r).2.2.2.2
    rw [hs, neg_smul, neg_neg]
  rw [hsum, smul_neg, uccFactor_conjTranspose, ← neg_div, doubleFactor_jw_eq hlk hkj hji (-θ)]
  congr 1
  simp only [Complex.ofReal_neg, mul_neg, neg_div, neg_smul]

end Papers.arxiv_2111_02589
