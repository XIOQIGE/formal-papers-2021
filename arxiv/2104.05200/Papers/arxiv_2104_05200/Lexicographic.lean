module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriu Motroi, Stefan Ciobaca, "A Note on
   the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals",
   arXiv:2104.05200, https://arxiv.org/abs/2104.05200. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.GCD
public import Mathlib.Order.PiLex
public import Papers.arxiv_2104_05200.Bounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Pairwise
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Lexicographic Enumeration Algorithm and Optimizations

This module formalizes Section 2.1 and Figure 1 (`fig:lexalg`) of Valeriu Motroi and Stefan
Ciobaca, *"A Note on the Performance of Algorithms for Solving Linear Diophantine Equations in
the Naturals"* (`arXiv:2104.05200`, `main.tex:138-209`):

- Pointwise dominance refines the lexicographic order `Lex (Fin n → ℕ)` (`toLex_lt_of_lt`),
  justifying online minimality testing against previously generated minimal solutions
  (`main.tex:166-169`).
- Backtracking lexicographic box enumeration (`lexEnumBox`) and Lambert sum-budget pruning
  (`lexEnumBudget`), yielding the Huet-bounded (`lexAlg`) and Lambert-bounded (`lexAlgLambert`)
  lexicographic solvers.
- The `n - 1` last-variable direct-solve optimization (`solveLastVar`, `lexAlgElim1`,
  `main.tex:159-161`).
- The `n - 2` last-two-variable extended Euclidean parameterization (`twoVar_int_sol_iff_param`,
  `twoVar_nat_sol_iff_param`, `main.tex:162-164`).

## Main definitions

- `Papers.arxiv_2104_05200.filterMinimal`: online minimality filter against already-accepted
  minimal solutions.
- `Papers.arxiv_2104_05200.lexAlg`: Huet-bounded lexicographic enumeration algorithm.
- `Papers.arxiv_2104_05200.lexAlgLambert`: Lambert sum-pruned lexicographic enumeration
  algorithm.
- `Papers.arxiv_2104_05200.solveLastVar`, `Papers.arxiv_2104_05200.lexAlgElim1`:
  `(n - 1)`-variable enumeration with direct solve for the final variable.

## Main results

- `Papers.arxiv_2104_05200.toLex_lt_of_lt`: componentwise strict order implies strict
  lexicographic order.
- `Papers.arxiv_2104_05200.filterMinimal_mem_iff`,
  `Papers.arxiv_2104_05200.filterMinimal_nodup`: exactness of online minimality filtering on
  strictly lex-sorted candidate lists.
- `Papers.arxiv_2104_05200.lexAlg_mem_iff`, `Papers.arxiv_2104_05200.lexAlg_nodup`:
  soundness, completeness, and duplicate-freeness of `lexAlg`.
- `Papers.arxiv_2104_05200.lexAlgLambert_mem_iff`,
  `Papers.arxiv_2104_05200.lexAlgLambert_nodup`: correctness of the Lambert-pruned variant.
- `Papers.arxiv_2104_05200.lexAlgElim1_mem_iff`, `Papers.arxiv_2104_05200.lexAlgElim1_nodup`:
  correctness of the `(n - 1)`-variable elimination optimization.
- `Papers.arxiv_2104_05200.exists_int_sol_twoVar_iff`,
  `Papers.arxiv_2104_05200.twoVar_int_sol_iff_param`,
  `Papers.arxiv_2104_05200.twoVar_nat_sol_iff_param`: exact characterization of the
  `(n - 2)` extended Euclidean step `a x + b y = c`.
-/

public section

namespace Papers.arxiv_2104_05200

section LexOrderAndFilter

variable {n : ℕ}

/-- Componentwise strict order on `Fin n → ℕ` refines the strict lexicographic order
`Lex (Fin n → ℕ)`. -/
theorem toLex_lt_of_lt {x y : Fin n → ℕ} (h : x < y) : toLex x < toLex y := by
  have hle : x ≤ y := h.le
  have hne : x ≠ y := h.ne
  let diff : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i < y i
  have hne_diff : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    have hi : i ∉ diff := hemp ▸ Finset.notMem_empty i
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact le_antisymm (hle i) (le_of_not_gt hi)
  let i₀ : Fin n := diff.min' hne_diff
  have hi₀_mem : i₀ ∈ diff := Finset.min'_mem diff hne_diff
  have hi₀_lt : x i₀ < y i₀ := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, fun j hj ↦ ?_, hi₀_lt⟩
  have hj_not : j ∉ diff := fun hjm ↦ not_le_of_gt hj (Finset.min'_le diff j hjm)
  simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
  exact le_antisymm (hle j) (le_of_not_gt hj_not)

/-- Componentwise weak order on `Fin n → ℕ` refines weak lexicographic order. -/
theorem toLex_le_of_le {x y : Fin n → ℕ} (h : x ≤ y) : toLex x ≤ toLex y := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (toLex_lt_of_lt hlt)

/-- Accumulator loop for online minimality filtering (`main.tex:166-169`, Figure 1): keeps each
candidate `x` iff no previously retained minimal solution `m ∈ acc` satisfies `m ≤ x`. -/
def filterMinimalAux (acc : List (Fin n → ℕ)) : List (Fin n → ℕ) → List (Fin n → ℕ)
  | [] => acc
  | x :: xs =>
    if acc.any (fun m ↦ decide (m ≤ x)) then
      filterMinimalAux acc xs
    else
      filterMinimalAux (acc ++ [x]) xs

/-- Online minimality filter on a list of candidate solutions (`main.tex:166-169`). -/
def filterMinimal (l : List (Fin n → ℕ)) : List (Fin n → ℕ) :=
  filterMinimalAux [] l

private theorem filterMinimalAux_inv {w : Fin n → ℤ}
    (seen rest acc : List (Fin n → ℕ))
    (hpw : (seen ++ rest).Pairwise fun x y ↦ toLex x < toLex y)
    (hsol : ∀ x ∈ seen ++ rest, IsNonzeroSolution w x)
    (hcov : ∀ m, IsMinimalSolution w m → m ∈ seen ++ rest)
    (hacc_nodup : acc.Nodup)
    (hacc_mem : ∀ m, m ∈ acc ↔ IsMinimalSolution w m ∧ m ∈ seen) :
    (filterMinimalAux acc rest).Nodup ∧
      ∀ m, m ∈ filterMinimalAux acc rest ↔ IsMinimalSolution w m ∧ m ∈ seen ++ rest := by
  induction rest generalizing seen acc with
  | nil =>
    simpa [filterMinimalAux] using ⟨hacc_nodup, hacc_mem⟩
  | cons x xs ih =>
    have hsplit : seen ++ (x :: xs) = (seen ++ [x]) ++ xs := by simp
    have hx_mem : x ∈ seen ++ x :: xs := by simp
    have hx_sol : IsNonzeroSolution w x := hsol x hx_mem
    have hdom_iff : acc.any (fun m ↦ decide (m ≤ x)) = true ↔ ¬IsMinimalSolution w x := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm_acc, hmx⟩ hx_min
        rcases (hacc_mem m).mp hm_acc with ⟨hm_min, hm_seen⟩
        have hlt_lex : toLex m < toLex x := by
          have hp := List.pairwise_append.mp hpw
          exact hp.2.2 m hm_seen x (by simp)
        have hne : m ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hlt_lex
        exact hne (hx_min.eq_of_le hm_min.isNonzero hmx)
      · intro hnotmin
        rcases exists_minimal_le_of_isNonzeroSolution hx_sol with ⟨m, hm_min, hmx⟩
        have hne : m ≠ x := fun h ↦ hnotmin (h ▸ hm_min)
        have hlt_lex : toLex m < toLex x := toLex_lt_of_lt (lt_of_le_of_ne hmx hne)
        have hm_full : m ∈ seen ++ x :: xs := hcov m hm_min
        have hm_seen : m ∈ seen := by
          rcases List.mem_append.mp hm_full with h | h
          · exact h
          · rcases List.mem_cons.mp h with rfl | hxs
            · exact absurd rfl hne
            · have hp := (List.pairwise_append.mp hpw).2.1
              have hlt_xm : toLex x < toLex m := (List.pairwise_cons.mp hp).1 m hxs
              exact absurd (lt_trans hlt_lex hlt_xm) (lt_irrefl _)
        exact ⟨m, (hacc_mem m).mpr ⟨hm_min, hm_seen⟩, hmx⟩
    rw [filterMinimalAux]
    split_ifs with hany
    · have hnotmin : ¬IsMinimalSolution w x := hdom_iff.mp hany
      rw [hsplit]
      apply ih (seen ++ [x]) acc (hsplit ▸ hpw) (hsplit ▸ hsol) (hsplit ▸ hcov) hacc_nodup
      intro m
      rw [hacc_mem]
      constructor
      · rintro ⟨hm_min, hm_seen⟩
        exact ⟨hm_min, List.mem_append_left _ hm_seen⟩
      · rintro ⟨hm_min, hm_in⟩
        rcases List.mem_append.mp hm_in with hm_seen | hm_eq
        · exact ⟨hm_min, hm_seen⟩
        · have : m = x := List.mem_singleton.mp hm_eq
          subst this
          exact absurd hm_min hnotmin
    · have hmin : IsMinimalSolution w x := by
        by_contra hnotmin
        exact hany (hdom_iff.mpr hnotmin)
      have hx_not_acc : x ∉ acc := by
        intro hx_acc
        have hx_seen : x ∈ seen := ((hacc_mem x).mp hx_acc).2
        have hlt_lex : toLex x < toLex x := (List.pairwise_append.mp hpw).2.2 x hx_seen x (by simp)
        exact lt_irrefl _ hlt_lex
      have hacc'_nodup : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hacc_nodup, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        intro hEq
        subst hEq
        exact hx_not_acc ha
      rw [hsplit]
      apply ih (seen ++ [x]) (acc ++ [x]) (hsplit ▸ hpw) (hsplit ▸ hsol) (hsplit ▸ hcov) hacc'_nodup
      intro m
      simp only [List.mem_append, List.mem_singleton, hacc_mem]
      constructor
      · rintro (⟨hm_min, hm_seen⟩ | rfl)
        · exact ⟨hm_min, Or.inl hm_seen⟩
        · exact ⟨hmin, Or.inr rfl⟩
      · rintro ⟨hm_min, hm_seen | rfl⟩
        · exact Or.inl ⟨hm_min, hm_seen⟩
        · exact Or.inr rfl

/-- Exactness of online minimality filtering (`main.tex:166-169`, Figure 1): on any strictly
lex-increasing list of nonzero solutions covering all minimal solutions, `filterMinimal`
retains precisely the minimal solutions. -/
theorem filterMinimal_mem_iff {w : Fin n → ℤ} {l : List (Fin n → ℕ)}
    (hpw : l.Pairwise fun x y ↦ toLex x < toLex y)
    (hsol : ∀ x ∈ l, IsNonzeroSolution w x)
    (hcov : ∀ m, IsMinimalSolution w m → m ∈ l) (m : Fin n → ℕ) :
    m ∈ filterMinimal l ↔ IsMinimalSolution w m := by
  have h := filterMinimalAux_inv (w := w) [] l [] hpw hsol hcov List.nodup_nil (by simp)
  rw [filterMinimal, h.2 m]
  simp only [List.nil_append]
  exact ⟨And.left, fun hm ↦ ⟨hm, hcov m hm⟩⟩

/-- Duplicate-freeness of `filterMinimal` on strictly lex-increasing lists. -/
theorem filterMinimal_nodup {w : Fin n → ℤ} {l : List (Fin n → ℕ)}
    (hpw : l.Pairwise fun x y ↦ toLex x < toLex y)
    (hsol : ∀ x ∈ l, IsNonzeroSolution w x)
    (hcov : ∀ m, IsMinimalSolution w m → m ∈ l) :
    (filterMinimal l).Nodup :=
  (filterMinimalAux_inv (w := w) [] l [] hpw hsol hcov List.nodup_nil (by simp)).1

end LexOrderAndFilter

section BacktrackingEnumeration

/-- Recursive backtracking enumeration of the box `∏ i, [0, bound i]` in strict lexicographic
order (Figure 1, `main.tex:186-209`). -/
def lexEnumBox : ∀ {n : ℕ}, (Fin n → ℕ) → List (Fin n → ℕ)
  | 0, _ => [Fin.elim0]
  | _ + 1, bound =>
    (List.range (bound 0 + 1)).flatMap fun v ↦
      (lexEnumBox fun i ↦ bound i.succ).map (Fin.cons v)

private theorem toLex_cons_lt_cons_of_lt {m : ℕ} {a b : ℕ} {u v : Fin m → ℕ}
    (hab : a < b) :
    toLex (Fin.cons a u : Fin (m + 1) → ℕ) < toLex (Fin.cons b v : Fin (m + 1) → ℕ) :=
  ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simpa using hab⟩

private theorem toLex_cons_lt_cons_of_eq {m : ℕ} {a : ℕ} {u v : Fin m → ℕ}
    (huv : toLex u < toLex v) :
    toLex (Fin.cons a u : Fin (m + 1) → ℕ) < toLex (Fin.cons a v : Fin (m + 1) → ℕ) := by
  rcases huv with ⟨i, heq, hlt⟩
  refine ⟨i.succ, fun j hj ↦ ?_, by simpa using hlt⟩
  refine Fin.cases (by simp) (fun k hk ↦ ?_) j hj
  have hki : k < i := Fin.succ_lt_succ_iff.mp hk
  simpa using heq k hki

/-- Membership characterization for `lexEnumBox`. -/
theorem mem_lexEnumBox : ∀ {n : ℕ} (bound : Fin n → ℕ) (x : Fin n → ℕ),
    x ∈ lexEnumBox bound ↔ ∀ i : Fin n, x i ≤ bound i
  | 0, _, x => by
    simp only [lexEnumBox, List.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | m + 1, bound, x => by
    simp only [lexEnumBox, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, u, hu, rfl⟩ i
      have hu' := (mem_lexEnumBox (fun j ↦ bound j.succ) u).mp hu
      refine Fin.cases (by simpa using Nat.lt_succ_iff.mp hv) (fun j ↦ ?_) i
      simpa using hu' j
    · intro hx
      refine ⟨x 0, Nat.lt_succ_iff.mpr (hx 0), fun j ↦ x j.succ, ?_, ?_⟩
      · exact (mem_lexEnumBox (fun j ↦ bound j.succ) (fun j ↦ x j.succ)).mpr
          fun j ↦ hx j.succ
      · ext i
        refine Fin.cases (by simp) (fun j ↦ by simp) i

/-- `lexEnumBox` enumerates vectors in strictly increasing lexicographic order. -/
theorem lexEnumBox_pairwise_lex : ∀ {n : ℕ} (bound : Fin n → ℕ),
    (lexEnumBox bound).Pairwise fun x y ↦ toLex x < toLex y
  | 0, _ => List.pairwise_singleton _ _
  | m + 1, bound => by
    simp only [lexEnumBox]
    rw [List.pairwise_flatMap]
    refine ⟨fun v _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (lexEnumBox_pairwise_lex (fun j ↦ bound j.succ)).imp fun h ↦
        toLex_cons_lt_cons_of_eq h
    · refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy ↦ ?_
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      exact toLex_cons_lt_cons_of_lt hab

/-- The Huet-bounded Lexicographic Enumeration Algorithm (`main.tex:148-157`, Figure 1). -/
def lexAlg {n : ℕ} (w : Fin n → ℤ) : List (Fin n → ℕ) :=
  filterMinimal ((lexEnumBox (minimalCoordBound w)).filter
    fun x ↦ decide (IsNonzeroSolution w x))

/-- Soundness and completeness of `lexAlg`: it returns precisely the minimal solutions of
Equation (3). -/
theorem lexAlg_mem_iff {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℕ) :
    x ∈ lexAlg w ↔ IsMinimalSolution w x := by
  apply filterMinimal_mem_iff (w := w)
  · exact (lexEnumBox_pairwise_lex (minimalCoordBound w)).filter _
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro m hm
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hm.isNonzero⟩
    exact (mem_lexEnumBox (minimalCoordBound w) m).mpr (coord_le_minimalCoordBound hm)

/-- Duplicate-freeness of `lexAlg`. -/
theorem lexAlg_nodup {n : ℕ} (w : Fin n → ℤ) : (lexAlg w).Nodup := by
  apply filterMinimal_nodup (w := w)
  · exact (lexEnumBox_pairwise_lex (minimalCoordBound w)).filter _
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro m hm
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hm.isNonzero⟩
    exact (mem_lexEnumBox (minimalCoordBound w) m).mpr (coord_le_minimalCoordBound hm)

/-- Backtracking enumeration pruned by Lambert's remaining positive/negative sum budgets
`remP` and `remN` (`main.tex:157-159`). -/
def lexEnumBudget : ∀ {n : ℕ}, (Fin n → ℤ) → ℕ → ℕ → List (Fin n → ℕ)
  | 0, _, _, _ => [Fin.elim0]
  | _ + 1, w, remP, remN =>
    let cap := if 0 < w 0 then remP else if w 0 < 0 then remN else 1
    (List.range (cap + 1)).flatMap fun v ↦
      let remP' := if 0 < w 0 then remP - v else remP
      let remN' := if w 0 < 0 then remN - v else remN
      (lexEnumBudget (fun i ↦ w i.succ) remP' remN').map (Fin.cons v)

/-- Membership characterization of Lambert-pruned backtracking enumeration `lexEnumBudget`. -/
theorem mem_lexEnumBudget : ∀ {n : ℕ} (w : Fin n → ℤ) (remP remN : ℕ) (x : Fin n → ℕ),
    x ∈ lexEnumBudget w remP remN ↔
      posCoordSum w x ≤ remP ∧ negCoordSum w x ≤ remN ∧ ∀ i : Fin n, w i = 0 → x i ≤ 1
  | 0, w, _, _, x => by
    simp only [lexEnumBudget, List.mem_singleton, posCoordSum_fin_zero, negCoordSum_fin_zero,
      Nat.zero_le, true_and]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | m + 1, w, remP, remN, x => by
    simp only [lexEnumBudget, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, u, hu, rfl⟩
      have hu' := (mem_lexEnumBudget (fun i ↦ w i.succ) _ _ u).mp hu
      rw [posCoordSum_cons, negCoordSum_cons]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs at hv hu' ⊢ <;> omega
      · split_ifs at hv hu' ⊢ <;> omega
      · intro i hwi
        refine Fin.cases ?_ (fun j hwij ↦ hu'.2.2 j hwij) i hwi
        intro hw0
        change w 0 = 0 at hw0
        change v ≤ 1
        split_ifs at hv <;> omega
    · rintro ⟨hP, hN, hZ⟩
      let u : Fin m → ℕ := fun i ↦ x i.succ
      have hx_eq : Fin.cons (x 0) u = x := by
        ext i
        refine Fin.cases (by simp) (fun j ↦ by simp [u]) i
      rw [← hx_eq, posCoordSum_cons] at hP
      rw [← hx_eq, negCoordSum_cons] at hN
      refine ⟨x 0, ?_, u, ?_, hx_eq⟩
      · split_ifs with h1 h2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at hP
          omega
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hN
          omega
        · have hw0 : w 0 = 0 := by omega
          have := hZ 0 hw0
          omega
      · rw [mem_lexEnumBudget]
        refine ⟨?_, ?_, fun j hwj ↦ hZ j.succ hwj⟩
        · split_ifs at hP ⊢ <;> omega
        · split_ifs at hN ⊢ <;> omega

/-- `lexEnumBudget` enumerates vectors in strictly increasing lexicographic order. -/
theorem lexEnumBudget_pairwise_lex : ∀ {n : ℕ} (w : Fin n → ℤ) (remP remN : ℕ),
    (lexEnumBudget w remP remN).Pairwise fun x y ↦ toLex x < toLex y
  | 0, _, _, _ => List.pairwise_singleton _ _
  | m + 1, w, remP, remN => by
    simp only [lexEnumBudget]
    rw [List.pairwise_flatMap]
    refine ⟨fun v _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (lexEnumBudget_pairwise_lex (fun i ↦ w i.succ) _ _).imp fun h ↦
        toLex_cons_lt_cons_of_eq h
    · refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy ↦ ?_
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      exact toLex_cons_lt_cons_of_lt hab

/-- The Lambert-bounded Lexicographic Enumeration Algorithm (`main.tex:157-159`). -/
def lexAlgLambert {n : ℕ} (w : Fin n → ℤ) : List (Fin n → ℕ) :=
  filterMinimal ((lexEnumBudget w (maxNegWeight w) (maxPosWeight w)).filter
    fun x ↦ decide (IsNonzeroSolution w x))

private theorem minimalSolution_in_budget {n : ℕ} {w : Fin n → ℤ} {m : Fin n → ℕ}
    (hm : IsMinimalSolution w m) :
    posCoordSum w m ≤ maxNegWeight w ∧ negCoordSum w m ≤ maxPosWeight w ∧
      ∀ i : Fin n, w i = 0 → m i ≤ 1 := by
  by_cases hzero : ∃ k : Fin n, w k = 0 ∧ 0 < m k
  · rcases hzero with ⟨k, hwk, hmk⟩
    have hm_eq : m = Pi.single k 1 :=
      eq_single_of_isMinimalSolution_of_weight_zero hm hwk hmk
    subst hm_eq
    have hP0 : posCoordSum w (Pi.single k 1) = 0 := by
      have h := posCoordSum_incAt_of_nonpos (w := w) (0 : Fin n → ℕ) (i := k) (by omega)
      simpa [incAt_zero] using h
    have hN0 : negCoordSum w (Pi.single k 1) = 0 := by
      have h := negCoordSum_incAt_of_nonneg (w := w) (0 : Fin n → ℕ) (i := k) (by omega)
      simpa [incAt_zero] using h
    refine ⟨by omega, by omega, fun i _ ↦ ?_⟩
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_eq_of_ne hik]
  · push Not at hzero
    have hsupp : ∀ k, m k ≠ 0 → w k ≠ 0 := fun k hmk hwk ↦
      Nat.ne_of_gt (Nat.pos_of_ne_zero hmk) (Nat.le_zero.mp (hzero k hwk))
    refine ⟨lambert_bound_pos hm hsupp, lambert_bound_neg hm hsupp, fun i hwi ↦ ?_⟩
    have := Nat.le_zero.mp (hzero i hwi)
    omega

/-- Soundness and completeness of the Lambert-bounded lexicographic algorithm `lexAlgLambert`. -/
theorem lexAlgLambert_mem_iff {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℕ) :
    x ∈ lexAlgLambert w ↔ IsMinimalSolution w x := by
  apply filterMinimal_mem_iff (w := w)
  · exact (lexEnumBudget_pairwise_lex w (maxNegWeight w) (maxPosWeight w)).filter _
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro m hm
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hm.isNonzero⟩
    exact (mem_lexEnumBudget w (maxNegWeight w) (maxPosWeight w) m).mpr
      (minimalSolution_in_budget hm)

/-- Duplicate-freeness of `lexAlgLambert`. -/
theorem lexAlgLambert_nodup {n : ℕ} (w : Fin n → ℤ) : (lexAlgLambert w).Nodup := by
  apply filterMinimal_nodup (w := w)
  · exact (lexEnumBudget_pairwise_lex w (maxNegWeight w) (maxPosWeight w)).filter _
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro m hm
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hm.isNonzero⟩
    exact (mem_lexEnumBudget w (maxNegWeight w) (maxPosWeight w) m).mpr
      (minimalSolution_in_budget hm)

end BacktrackingEnumeration

section EliminationOptimizations

/-- Direct solve for the last variable `x_n` given the prefix `p : Fin n → ℕ` (`n - 1`
optimization, `main.tex:159-161`). -/
def solveLastVar {n : ℕ} (w : Fin (n + 1) → ℤ) (p : Fin n → ℕ) : Option ℕ :=
  let s : ℤ := ∑ i : Fin n, w i.castSucc * (p i : ℤ)
  let wl : ℤ := w (Fin.last n)
  if wl ≠ 0 ∧ wl ∣ (-s) ∧ 0 ≤ (-s) / wl then
    some ((-s) / wl).toNat
  else
    none

private theorem defect_snoc {n : ℕ} (w : Fin (n + 1) → ℤ) (p : Fin n → ℕ) (v : ℕ) :
    defect w (Fin.snoc p v) =
      (∑ i : Fin n, w i.castSucc * (p i : ℤ)) + w (Fin.last n) * (v : ℤ) := by
  rw [defect_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact correctness of `solveLastVar` (`main.tex:159-161`): when `w (Fin.last n) ≠ 0`,
`solveLastVar w p = some v` iff `Fin.snoc p v` solves Equation (3). -/
theorem solveLastVar_eq_some_iff {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hwl : w (Fin.last n) ≠ 0) (p : Fin n → ℕ) (v : ℕ) :
    solveLastVar w p = some v ↔ IsWeightSolution w (Fin.snoc p v) := by
  rw [solveLastVar, isWeightSolution_iff, defect_snoc]
  set s : ℤ := ∑ i : Fin n, w i.castSucc * (p i : ℤ)
  set wl : ℤ := w (Fin.last n)
  constructor
  · intro h
    split_ifs at h with hcond
    · injection h with hv
      have hdiv : wl * ((-s) / wl) = -s := Int.mul_ediv_cancel' hcond.2.1
      have hcast : (v : ℤ) = (-s) / wl := by
        rw [← hv, Int.toNat_of_nonneg hcond.2.2]
      rw [hcast, hdiv]
      ring
  · intro hsol
    have hmul : wl * (v : ℤ) = -s := by linarith
    have hdvd : wl ∣ (-s) := ⟨(v : ℤ), hmul.symm⟩
    have hq : (-s) / wl = (v : ℤ) := by
      rw [← hmul, Int.mul_ediv_cancel_left _ hwl]
    have hnonneg : 0 ≤ (-s) / wl := by
      rw [hq]
      exact Nat.cast_nonneg v
    have hcond : wl ≠ 0 ∧ wl ∣ (-s) ∧ 0 ≤ (-s) / wl := ⟨hwl, hdvd, hnonneg⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
    congr 1
    rw [hq, Int.toNat_natCast]

/-- The `(n - 1)`-variable enumeration optimization of Figure 1 (`main.tex:159-161`): enumerates
the first `n` coordinates in strict lexicographic order and directly computes the final
coordinate via `solveLastVar`. -/
def lexAlgElim1 {n : ℕ} (w : Fin (n + 1) → ℤ) : List (Fin (n + 1) → ℕ) :=
  let prefixBound : Fin n → ℕ := fun i ↦ minimalCoordBound w i.castSucc
  let cands : List (Fin (n + 1) → ℕ) :=
    (lexEnumBox prefixBound).filterMap fun p ↦
      match solveLastVar w p with
      | some v =>
        let x := Fin.snoc p v
        if x ≠ 0 then some x else none
      | none => none
  filterMinimal cands

private theorem toLex_snoc_lt_snoc_of_lt {n : ℕ} {p q : Fin n → ℕ} {u v : ℕ}
    (hpq : toLex p < toLex q) :
    toLex (Fin.snoc p u : Fin (n + 1) → ℕ) < toLex (Fin.snoc q v : Fin (n + 1) → ℕ) := by
  rcases hpq with ⟨i, heq, hlt⟩
  refine ⟨i.castSucc, fun j hj ↦ ?_, by simpa using hlt⟩
  have hj_lt : j.1 < n := lt_trans hj i.2
  have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin n).castSucc := by ext; rfl
  change Fin.snoc (α := fun _ ↦ ℕ) p u j = Fin.snoc (α := fun _ ↦ ℕ) q v j
  rw [hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
  exact heq ⟨j.1, hj_lt⟩ hj

private theorem pairwise_filterMap_of_pairwise {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → Option β} {l : List α} (hl : l.Pairwise r)
    (hmap : ∀ a₁ a₂ b₁ b₂, r a₁ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → s b₁ b₂) :
    (l.filterMap f).Pairwise s := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha, has⟩
    cases hfa : f a with
    | none =>
      simpa [hfa] using ih has
    | some b =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, ih has⟩
      rcases List.mem_filterMap.mp hb' with ⟨a', ha', hfa'⟩
      exact hmap a a' b b' (ha a' ha') hfa hfa'

/-- Soundness and completeness of the `(n - 1)`-variable lexicographic algorithm `lexAlgElim1`
(`main.tex:159-161`). -/
theorem lexAlgElim1_mem_iff {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hwl : w (Fin.last n) ≠ 0) (x : Fin (n + 1) → ℕ) :
    x ∈ lexAlgElim1 w ↔ IsMinimalSolution w x := by
  unfold lexAlgElim1
  apply filterMinimal_mem_iff (w := w)
  · refine pairwise_filterMap_of_pairwise (lexEnumBox_pairwise_lex _) fun p q x₁ x₂ hpq h1 h2 ↦ ?_
    cases hsp : solveLastVar w p with
    | none => simp [hsp] at h1
    | some v₁ =>
      cases hsq : solveLastVar w q with
      | none => simp [hsq] at h2
      | some v₂ =>
        simp only [hsp] at h1
        simp only [hsq] at h2
        split_ifs at h1 h2
        injection h1 with hx₁
        injection h2 with hx₂
        rw [← hx₁, ← hx₂]
        exact toLex_snoc_lt_snoc_of_lt hpq
  · intro y hy
    rcases List.mem_filterMap.mp hy with ⟨p, _, hp⟩
    cases hsp : solveLastVar w p with
    | none => simp [hsp] at hp
    | some v =>
      simp only [hsp] at hp
      split_ifs at hp with hne
      injection hp with hEq
      subst hEq
      exact IsNonzeroSolution.mk ((solveLastVar_eq_some_iff hwl p v).mp hsp) hne
  · intro m hm
    let p : Fin n → ℕ := fun i ↦ m i.castSucc
    have hm_eq : Fin.snoc p (m (Fin.last n)) = m := by
      ext i
      refine Fin.lastCases (by simp) (fun j ↦ by simp [p]) i
    have hp_mem : p ∈ lexEnumBox (fun i ↦ minimalCoordBound w i.castSucc) :=
      (mem_lexEnumBox _ p).mpr fun i ↦ coord_le_minimalCoordBound hm i.castSucc
    have hsp : solveLastVar w p = some (m (Fin.last n)) :=
      (solveLastVar_eq_some_iff hwl p (m (Fin.last n))).mpr (hm_eq.symm ▸ hm.isSolution)
    refine List.mem_filterMap.mpr ⟨p, hp_mem, ?_⟩
    simp only [hsp, hm_eq]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hm.ne_zero h

/-- Duplicate-freeness of `lexAlgElim1`. -/
theorem lexAlgElim1_nodup {n : ℕ} {w : Fin (n + 1) → ℤ} (hwl : w (Fin.last n) ≠ 0) :
    (lexAlgElim1 w).Nodup := by
  unfold lexAlgElim1
  apply filterMinimal_nodup (w := w)
  · refine pairwise_filterMap_of_pairwise (lexEnumBox_pairwise_lex _) fun p q x₁ x₂ hpq h1 h2 ↦ ?_
    cases hsp : solveLastVar w p with
    | none => simp [hsp] at h1
    | some v₁ =>
      cases hsq : solveLastVar w q with
      | none => simp [hsq] at h2
      | some v₂ =>
        simp only [hsp] at h1
        simp only [hsq] at h2
        split_ifs at h1 h2
        injection h1 with hx₁
        injection h2 with hx₂
        rw [← hx₁, ← hx₂]
        exact toLex_snoc_lt_snoc_of_lt hpq
  · intro y hy
    rcases List.mem_filterMap.mp hy with ⟨p, _, hp⟩
    cases hsp : solveLastVar w p with
    | none => simp [hsp] at hp
    | some v =>
      simp only [hsp] at hp
      split_ifs at hp with hne
      injection hp with hEq
      subst hEq
      exact IsNonzeroSolution.mk ((solveLastVar_eq_some_iff hwl p v).mp hsp) hne
  · intro m hm
    let p : Fin n → ℕ := fun i ↦ m i.castSucc
    have hm_eq : Fin.snoc p (m (Fin.last n)) = m := by
      ext i
      refine Fin.lastCases (by simp) (fun j ↦ by simp [p]) i
    have hp_mem : p ∈ lexEnumBox (fun i ↦ minimalCoordBound w i.castSucc) :=
      (mem_lexEnumBox _ p).mpr fun i ↦ coord_le_minimalCoordBound hm i.castSucc
    have hsp : solveLastVar w p = some (m (Fin.last n)) :=
      (solveLastVar_eq_some_iff hwl p (m (Fin.last n))).mpr (hm_eq.symm ▸ hm.isSolution)
    refine List.mem_filterMap.mpr ⟨p, hp_mem, ?_⟩
    simp only [hsp, hm_eq]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hm.ne_zero h

/-- Existence criterion for the two-variable linear Diophantine equation `a x + b y = c`
(`n - 2` extended Euclidean optimization, `main.tex:162-164`). -/
theorem exists_int_sol_twoVar_iff (a b c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left (a := a) (b := b)) x)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right (a := a) (b := b)) y)
  · rintro ⟨q, rfl⟩
    refine ⟨Int.gcdA a b * q, Int.gcdB a b * q, ?_⟩
    have hbez : (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    calc a * (Int.gcdA a b * q) + b * (Int.gcdB a b * q)
        = (a * Int.gcdA a b + b * Int.gcdB a b) * q := by ring
      _ = (Int.gcd a b : ℤ) * q := by rw [← hbez]

/-- Complete parametric family of integer solutions to `a x + b y = c` via the extended
Euclidean algorithm (`Int.gcdA`, `Int.gcdB`, `main.tex:162-164`). -/
theorem twoVar_int_sol_iff_param {a b c : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) (x y : ℤ) :
    a * x + b * y = c ↔
      ∃ k : ℤ,
        x = (c / (Int.gcd a b : ℤ)) * Int.gcdA a b + k * (b / (Int.gcd a b : ℤ)) ∧
        y = (c / (Int.gcd a b : ℤ)) * Int.gcdB a b - k * (a / (Int.gcd a b : ℤ)) := by
  set g : ℤ := (Int.gcd a b : ℤ)
  have hg_pos : 0 < Int.gcd a b := by
    rcases hab with ha | hb
    · exact Int.gcd_pos_of_ne_zero_left b ha
    · exact Int.gcd_pos_of_ne_zero_right a hb
  have hg_ne : g ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have ha_dvd : g ∣ a := Int.gcd_dvd_left a b
  have hb_dvd : g ∣ b := Int.gcd_dvd_right a b
  have ha_eq : g * (a / g) = a := Int.mul_ediv_cancel' ha_dvd
  have hb_eq : g * (b / g) = b := Int.mul_ediv_cancel' hb_dvd
  have hc_eq : g * (c / g) = c := Int.mul_ediv_cancel' hdvd
  set x₀ : ℤ := (c / g) * Int.gcdA a b
  set y₀ : ℤ := (c / g) * Int.gcdB a b
  have hpart : a * x₀ + b * y₀ = c := by
    have hbez : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    calc a * x₀ + b * y₀
        = (a * Int.gcdA a b + b * Int.gcdB a b) * (c / g) := by ring
      _ = g * (c / g) := by rw [← hbez]
      _ = c := hc_eq
  constructor
  · intro hsol
    have hdiff : a * (x - x₀) = b * (y₀ - y) := by linarith
    have hdiff' : (a / g) * (x - x₀) = (b / g) * (y₀ - y) := by
      apply mul_left_cancel₀ hg_ne
      calc g * ((a / g) * (x - x₀)) = (g * (a / g)) * (x - x₀) := by ring
        _ = a * (x - x₀) := by rw [ha_eq]
        _ = b * (y₀ - y) := hdiff
        _ = (g * (b / g)) * (y₀ - y) := by rw [hb_eq]
        _ = g * ((b / g) * (y₀ - y)) := by ring
    have hcop : IsCoprime (a / g) (b / g) := by
      refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
      apply mul_left_cancel₀ hg_ne
      have hbez : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
      calc g * (Int.gcdA a b * (a / g) + Int.gcdB a b * (b / g))
          = (g * (a / g)) * Int.gcdA a b + (g * (b / g)) * Int.gcdB a b := by ring
        _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [ha_eq, hb_eq]
        _ = g * 1 := by rw [← hbez, mul_one]
    by_cases hbg : b / g = 0
    · have hsq : (a / g) * (a / g) = 1 := by
        rcases hcop with ⟨u, v, huv⟩
        rw [hbg, mul_zero, add_zero] at huv
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
      have hx_eq : x - x₀ = 0 := by
        have h1 : (a / g) * (x - x₀) = 0 := by rw [hdiff', hbg, zero_mul]
        calc x - x₀ = ((a / g) * (a / g)) * (x - x₀) := by rw [hsq, one_mul]
          _ = (a / g) * ((a / g) * (x - x₀)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      refine ⟨(y₀ - y) * (a / g), ?_, ?_⟩
      · rw [hbg, mul_zero, add_zero]
        linarith
      · calc y = y₀ - (y₀ - y) * 1 := by ring
          _ = y₀ - (y₀ - y) * ((a / g) * (a / g)) := by rw [hsq]
          _ = y₀ - (y₀ - y) * (a / g) * (a / g) := by ring
    · have hdvd_x : (b / g) ∣ (x - x₀) := by
        have h1 : (b / g) ∣ (a / g) * (x - x₀) := ⟨y₀ - y, hdiff'⟩
        exact hcop.symm.dvd_of_dvd_mul_left h1
      rcases hdvd_x with ⟨k, hk⟩
      refine ⟨k, by linarith, ?_⟩
      have hy_eq : y₀ - y = k * (a / g) := by
        apply mul_left_cancel₀ hbg
        calc (b / g) * (y₀ - y) = (a / g) * (x - x₀) := hdiff'.symm
          _ = (a / g) * ((b / g) * k) := by rw [hk]
          _ = (b / g) * (k * (a / g)) := by ring
      linarith
  · rintro ⟨k, rfl, rfl⟩
    have hcancel : a * (b / g) = b * (a / g) := by
      apply mul_left_cancel₀ hg_ne
      calc g * (a * (b / g)) = a * (g * (b / g)) := by ring
        _ = a * b := by rw [hb_eq]
        _ = b * (g * (a / g)) := by rw [ha_eq]; ring
        _ = g * (b * (a / g)) := by ring
    calc a * (x₀ + k * (b / g)) + b * (y₀ - k * (a / g))
        = (a * x₀ + b * y₀) + k * (a * (b / g) - b * (a / g)) := by ring
      _ = c := by rw [hpart, hcancel, sub_self, mul_zero, add_zero]

/-- Characterization of natural solutions `(x, y) : ℕ × ℕ` to `a x + b y = c` via the
extended Euclidean parameterization (`main.tex:162-164`). -/
theorem twoVar_nat_sol_iff_param {a b c : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) (x y : ℕ) :
    a * (x : ℤ) + b * (y : ℤ) = c ↔
      ∃ k : ℤ,
        (x : ℤ) = (c / (Int.gcd a b : ℤ)) * Int.gcdA a b + k * (b / (Int.gcd a b : ℤ)) ∧
        (y : ℤ) = (c / (Int.gcd a b : ℤ)) * Int.gcdB a b - k * (a / (Int.gcd a b : ℤ)) :=
  twoVar_int_sol_iff_param hab hdvd (x : ℤ) (y : ℤ)

end EliminationOptimizations

end Papers.arxiv_2104_05200
