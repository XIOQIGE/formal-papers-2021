module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Tables, Generalised Tables, Table Ideals, and Artinian Quotients

Foundational definitions, monomial-ideal APIs, equivalence relations, properness, and Artinian
quotient properties for table ideals in `MvPolynomial σ K` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».Table`, `Papers.«arxiv-2109.11417».TableGenIdx`,
  `Papers.«arxiv-2109.11417».Table.topEntry`, `Papers.«arxiv-2109.11417».Table.alpha`,
  `Papers.«arxiv-2109.11417».Table.diagAlpha`, `Papers.«arxiv-2109.11417».Table.firstDiag`,
  `Papers.«arxiv-2109.11417».Table.socleDeg`, `Papers.«arxiv-2109.11417».Table.singleton`,
  `Papers.«arxiv-2109.11417».Table.zeroColors`, `Papers.«arxiv-2109.11417».Table.genAlpha`,
  `Papers.«arxiv-2109.11417».Table.genExp`, `Papers.«arxiv-2109.11417».Table.genMonomial`,
  `Papers.«arxiv-2109.11417».Table.rowIdeal`, `Papers.«arxiv-2109.11417».Table.ideal`,
  `Papers.«arxiv-2109.11417».Table.labeledIdeal`, `Papers.«arxiv-2109.11417».Table.permuteCols`,
  `Papers.«arxiv-2109.11417».Table.IsProper`, `Papers.«arxiv-2109.11417».LabeledTable`,
  `Papers.«arxiv-2109.11417».LabeledTable.atomize`,
  `Papers.«arxiv-2109.11417».LabeledTable.UnconstrainedPermEquiv`,
  `Papers.«arxiv-2109.11417».GenTable`, `Papers.«arxiv-2109.11417».GenTable.ofAtomize`,
  `Papers.«arxiv-2109.11417».GenTable.connectedComponentCount`,
  `Papers.«arxiv-2109.11417».GenTable.Equiv`, `Papers.«arxiv-2109.11417».IsTableIdeal`,
  `Papers.«arxiv-2109.11417».IsProperTableIdeal`,
  `Papers.«arxiv-2109.11417».IsProperTableIdeal.isArtinianRing_quotient`.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms:
§2.1 (`Table`, `Table.genExp`, `Table.ideal`, `LabeledTable`, `GenTable`, `GenTable.Equiv`,
`IsTableIdeal`, `IsProperTableIdeal`, `IsProperTableIdeal.isArtinianRing_quotient`), §2.3
(`GenTable.connectedComponentCount`).

## Formalization notes

None.
-/
public section
namespace Papers.arxiv_2109_11417
open MvPolynomial
/-! ### 1. Single `(s, n)`-tables and entry accessors -/
/-- An `(s, n)`-table (`0 ≤ s < n`): an `(s + 1) × n` `ℕ`-matrix satisfying subdiagonal
vanishing, column-sum bounds, and the `s` color-sum equations. -/
@[ext] structure Table (s n : ℕ) where
  /-- Strictly fewer color rows `s` than columns `n`. -/
  lt_cols : s < n
  /-- `(s + 1) × n` matrix of non-negative integers (`0` is top row `d`, `i.succ` are colors). -/
  entry : Matrix (Fin (s + 1)) (Fin n) ℕ
  /-- Subdiagonal vanishing: `α_{i, j} = 0` for `j < i`. -/
  entry_eq_zero_of_gt : ∀ (i : Fin s) (j : Fin n), j.1 < i.1 → entry i.succ j = 0
  /-- Column-sum bound: `∑ i, α_{i, j} ≤ d_j`. -/
  col_sum_le : ∀ j : Fin n, (∑ i : Fin s, entry i.succ j) ≤ entry 0 j
  /-- Color-sum identity for each constrained column `k < s`. -/
  color_sum_eq : ∀ k : Fin s, entry 0 ⟨k.1, k.2.trans lt_cols⟩ =
    (∑ i : Fin s with i.1 < k.1, entry i.succ ⟨k.1, k.2.trans lt_cols⟩) +
      (∑ j : Fin n with k.1 < j.1, entry k.succ j) +
      (if h : k.1 + 1 < s then entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ ⟨k.1 + 1, h.trans lt_cols⟩
      else 0)

namespace Table
variable {s n : ℕ}
/-- Every `(s, n)`-table has at least one column (`0 < n`). -/
theorem cols_pos (T : Table s n) : 0 < n := (Nat.zero_le s).trans_lt T.lt_cols
/-- Top-row entry `d_j = α_{0, j}`. -/
def topEntry (T : Table s n) (j : Fin n) : ℕ := T.entry 0 j
lemma topEntry_def (T : Table s n) : T.topEntry = T.entry 0 := by rfl
@[simp, grind =] lemma topEntry_apply (T : Table s n) (j : Fin n) :
    T.topEntry j = T.entry 0 j := by rfl
/-- Color-row entry `α_{i, j} = T.entry i.succ j`. -/
def alpha (T : Table s n) (i : Fin s) (j : Fin n) : ℕ := T.entry i.succ j
lemma alpha_def (T : Table s n) (i : Fin s) (j : Fin n) : T.alpha i j = T.entry i.succ j := by rfl
@[simp, grind =] lemma alpha_apply (T : Table s n) (i : Fin s) (j : Fin n) :
    T.alpha i j = T.entry i.succ j := by rfl
/-- Diagonal entry `α_{i, i}`. -/
def diagAlpha (T : Table s n) (i : Fin s) : ℕ := T.entry i.succ ⟨i.1, i.2.trans T.lt_cols⟩
lemma diagAlpha_def (T : Table s n) (i : Fin s) :
    T.diagAlpha i = T.entry i.succ ⟨i.1, i.2.trans T.lt_cols⟩ := by rfl
@[simp, grind =] lemma diagAlpha_apply (T : Table s n) (i : Fin s) :
    T.diagAlpha i = T.entry i.succ ⟨i.1, i.2.trans T.lt_cols⟩ := by rfl
/-- First diagonal entry `α_{1, 1}`, equal to `0` when `s = 0`. -/
def firstDiag (T : Table s n) : ℕ :=
  if h : 0 < s then T.entry ⟨1, Nat.succ_lt_succ h⟩ ⟨0, h.trans T.lt_cols⟩ else 0
@[grind =] lemma firstDiag_def (T : Table s n) : T.firstDiag =
    if h : 0 < s then T.entry ⟨1, Nat.succ_lt_succ h⟩ ⟨0, h.trans T.lt_cols⟩ else 0 := by rfl
@[simp, grind =] lemma firstDiag_zero (T : Table 0 n) : T.firstDiag = 0 := by simp [firstDiag_def]
lemma firstDiag_of_pos (T : Table s n) (hs : 0 < s) :
    T.firstDiag = T.entry ⟨1, Nat.succ_lt_succ hs⟩ ⟨0, hs.trans T.lt_cols⟩ := by
  simp [firstDiag_def, hs]
@[simp, grind =] lemma firstDiag_succ (T : Table (s + 1) n) :
    T.firstDiag = T.entry 1 ⟨0, T.cols_pos⟩ := T.firstDiag_of_pos (Nat.succ_pos s)
/-- Combinatorial socle-degree formula `(∑ j, d_j) - α_{1, 1} - n`. -/
def socleDeg (T : Table s n) : ℕ := (∑ j : Fin n, T.entry 0 j) - T.firstDiag - n
@[grind =] lemma socleDeg_def (T : Table s n) :
    T.socleDeg = (∑ j : Fin n, T.entry 0 j) - T.firstDiag - n := by rfl
/-- Each diagonal entry `α_{i, i}` is bounded above by `d_i`. -/
theorem diagAlpha_le_topEntry (T : Table s n) (i : Fin s) :
    T.diagAlpha i ≤ T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩ :=
  (Finset.single_le_sum (f := fun u : Fin s ↦ T.entry u.succ ⟨i.1, i.2.trans T.lt_cols⟩)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (T.col_sum_le ⟨i.1, i.2.trans T.lt_cols⟩)
/-- When `0 < s`, `T.firstDiag ≤ T.entry 0 ⟨0, hs.trans T.lt_cols⟩`. -/
theorem firstDiag_le_topEntry_zero (T : Table s n) (hs : 0 < s) :
    T.firstDiag ≤ T.entry 0 ⟨0, hs.trans T.lt_cols⟩ := by
  rw [T.firstDiag_of_pos hs]; exact T.diagAlpha_le_topEntry ⟨0, hs⟩
/-- `(0, n)`-table constructor with `0 < n` and prescribed top row `d : Fin n → ℕ`. -/
def zeroColors {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) : Table 0 n :=
  ⟨hn, Matrix.of fun _ j ↦ d j, fun i ↦ Fin.elim0 i, fun _ ↦ by simp, fun k ↦ Fin.elim0 k⟩
lemma zeroColors_def {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) : Table.zeroColors hn d =
    ⟨hn, Matrix.of fun _ j ↦ d j, fun i ↦ Fin.elim0 i, fun _ ↦ by simp, fun k ↦ Fin.elim0 k⟩ := by
  rfl
@[simp, grind =] lemma zeroColors_entry {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (r : Fin 1)
    (j : Fin n) : (Table.zeroColors hn d).entry r j = d j := by rfl
@[simp, grind =] lemma zeroColors_socleDeg {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    (Table.zeroColors hn d).socleDeg = (∑ j : Fin n, d j) - n := by simp [socleDeg]
/-- `(0, 1)`-singleton table constructor with top entry `d : ℕ`. -/
def singleton (d : ℕ) : Table 0 1 := Table.zeroColors Nat.zero_lt_one (fun _ ↦ d)
lemma singleton_def (d : ℕ) :
    Table.singleton d = Table.zeroColors Nat.zero_lt_one (fun _ ↦ d) := by rfl
@[simp, grind =] lemma singleton_entry (d : ℕ) (r j : Fin 1) :
    (Table.singleton d).entry r j = d := by rfl
@[simp, grind =] lemma singleton_socleDeg (d : ℕ) :
    (Table.singleton d).socleDeg = d - 1 := by simp [singleton]
end Table
/-! ### 2. Generating exponents, monomial ideals, and unconstrained permutations -/
/-- Index type `{(r, j) : Fin (s + 1) × Fin n | r.1 ≤ j.1}` of generating positions. -/
abbrev TableGenIdx (s n : ℕ) : Type := {p : Fin (s + 1) × Fin n // p.1.1 ≤ p.2.1}
namespace Table
variable {s n : ℕ}
/-- Generating entry `α_{r, j}` of `T : Table s n` at `p : TableGenIdx s n`. -/
def genAlpha (T : Table s n) (p : TableGenIdx s n) : ℕ := T.entry p.1.1 p.1.2
lemma genAlpha_def (T : Table s n) (p : TableGenIdx s n) :
    T.genAlpha p = T.entry p.1.1 p.1.2 := by rfl
@[simp, grind =] lemma genAlpha_apply (T : Table s n) (p : TableGenIdx s n) :
    T.genAlpha p = T.entry p.1.1 p.1.2 := by rfl
/-- Exponent tuple `Fin n →₀ ℕ` of the generator `m_{r, j}` of `T : Table s n`. -/
noncomputable def genExp (T : Table s n) (r : Fin (s + 1)) (j : Fin n) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun t : Fin n ↦
    if t.1 < r.1 ∨ t = j then T.entry 0 t - ∑ u : Fin s with u.1 < r.1, T.entry u.succ t
    else 0) (fun _ _ ↦ Finset.mem_univ _)
lemma genExp_def (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    T.genExp r j = Finsupp.onFinset Finset.univ (fun t : Fin n ↦
      if t.1 < r.1 ∨ t = j then T.entry 0 t - ∑ u : Fin s with u.1 < r.1, T.entry u.succ t
      else 0) (fun _ _ ↦ Finset.mem_univ _) := by rfl
@[simp, grind =] lemma genExp_apply (T : Table s n) (r : Fin (s + 1)) (j t : Fin n) :
    T.genExp r j t = if t.1 < r.1 ∨ t = j then
      T.entry 0 t - ∑ u : Fin s with u.1 < r.1, T.entry u.succ t else 0 := by rfl
@[simp, grind =] theorem genExp_zero (T : Table s n) (j : Fin n) :
    T.genExp 0 j = Finsupp.single j (T.entry 0 j) := Finsupp.ext fun t ↦ by
  rw [genExp_apply, Fin.val_zero, Finsupp.single_apply]; by_cases h : t = j
  · subst h; simp
  · simp [h, Ne.symm h]
theorem sum_entry_lt_eq_sum_le_of_lt (T : Table s n) (r : Fin (s + 1)) (t : Fin n)
    (ht : t.1 < r.1) : (∑ u : Fin s with u.1 < r.1, T.entry u.succ t) =
      ∑ u : Fin s with u.1 ≤ t.1, T.entry u.succ t := by
  symm; refine Finset.sum_subset (fun u hu ↦ ?_) (fun u hu hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
    exact T.entry_eq_zero_of_gt u t (by omega)
theorem genExp_apply_of_lt (T : Table s n) (r : Fin (s + 1)) (j t : Fin n) (ht : t.1 < r.1) :
    T.genExp r j t = T.entry 0 t - ∑ u : Fin s with u.1 ≤ t.1, T.entry u.succ t := by
  rw [genExp_apply, ite_eq_left (Or.inl ht), T.sum_entry_lt_eq_sum_le_of_lt r t ht]
theorem genExp_apply_self (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    T.genExp r j j = T.entry 0 j - ∑ u : Fin s with u.1 < r.1, T.entry u.succ j := by
  rw [genExp_apply, ite_eq_left (Or.inr rfl)]
theorem genExp_apply_of_not_lt_of_ne (T : Table s n) (r : Fin (s + 1)) (j t : Fin n)
    (ht : ¬ t.1 < r.1) (htj : t ≠ j) : T.genExp r j t = 0 := by
  rw [genExp_apply, ite_eq_right fun h ↦ False.elim (h.elim ht htj)]
theorem support_genExp_subset (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    (T.genExp r j).support ⊆ Finset.univ.filter (fun t : Fin n ↦ t.1 < r.1) ∪ {j} := by
  intro t ht; rw [Finsupp.mem_support_iff, genExp_apply] at ht; split_ifs at ht with h
  · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact h
  · exact False.elim (ht rfl)

section MonomialIdeals
variable (K : Type*) [CommSemiring K]
/-- Monic generating monomial `m_{r, j} = monomial (T.genExp r j) 1`. -/
noncomputable def genMonomial (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    MvPolynomial (Fin n) K := monomial (T.genExp r j) 1
lemma genMonomial_def (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    T.genMonomial K r j = monomial (T.genExp r j) 1 := by rfl
@[simp, grind =] theorem genMonomial_zero (T : Table s n) (j : Fin n) :
    T.genMonomial K 0 j = (X j : MvPolynomial (Fin n) K) ^ T.entry 0 j := by
  rw [genMonomial_def, genExp_zero, X_pow_eq_monomial]
private lemma prod_X_pow_eq_monomial {ι : Type*} (S : Finset ι) (e : ι → ℕ) :
    (∏ t ∈ S, (X t : MvPolynomial ι K) ^ e t) = monomial (∑ t ∈ S, Finsupp.single t (e t)) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, one_def]
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul]
/-- Product formula for `T.genMonomial K r j` over `{t | t.1 < r.1} ∪ {j}`. -/
theorem genMonomial_eq_prod (T : Table s n) (r : Fin (s + 1)) (j : Fin n) :
    T.genMonomial K r j = ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r.1) ∪ {j},
      (X t : MvPolynomial (Fin n) K) ^
        (T.entry 0 t - ∑ u : Fin s with u.1 < r.1, T.entry u.succ t) := by
  rw [genMonomial_def, prod_X_pow_eq_monomial]
  refine congrArg (fun α ↦ monomial α (1 : K)) (Finsupp.ext fun t ↦ ?_)
  rw [show (∑ b ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r.1) ∪ {j}, Finsupp.single b
    (T.entry 0 b - ∑ u : Fin s with u.1 < r.1, T.entry u.succ b)) t = ∑ b ∈ Finset.univ.filter
    (fun t : Fin n ↦ t.1 < r.1) ∪ {j}, Finsupp.single b (T.entry 0 b - ∑ u : Fin s with u.1 < r.1,
    T.entry u.succ b) t from map_sum (Finsupp.applyAddHom t : (Fin n →₀ ℕ) →+ ℕ) _ _, genExp_apply]
  by_cases h : t.1 < r.1 ∨ t = j
  · rw [ite_eq_left h, Finset.sum_eq_single t (fun b _ hbt ↦ Finsupp.single_eq_of_ne hbt.symm)
      (fun hnot ↦ False.elim (hnot (by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]; exact h))), Finsupp.single_eq_same]
  · have hnot : t ∉ Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1) ∪ {j} := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]; exact h
    rw [ite_eq_right h, Finset.sum_eq_zero fun b hb ↦
      Finsupp.single_eq_of_ne (fun htb : t = b ↦ hnot (htb ▸ hb))]
/-- Factored product formula for `T.genMonomial K r j` when `r.1 ≤ j.1`. -/
theorem genMonomial_eq_prod_mul (T : Table s n) (r : Fin (s + 1)) (j : Fin n) (hrj : r.1 ≤ j.1) :
    T.genMonomial K r j = (∏ t : Fin n with t.1 < r.1, (X t : MvPolynomial (Fin n) K) ^
        (T.entry 0 t - ∑ u : Fin s with u.1 ≤ t.1, T.entry u.succ t)) *
      (X j : MvPolynomial (Fin n) K) ^
        (T.entry 0 j - ∑ u : Fin s with u.1 < r.1, T.entry u.succ j) := by
  rw [T.genMonomial_eq_prod K r j, Finset.prod_union (by simp [Nat.not_lt.mpr hrj] :
      Disjoint (Finset.univ.filter fun t : Fin n ↦ t.1 < r.1) {j}), Finset.prod_singleton]
  refine congrArg (· * _) (Finset.prod_congr rfl fun t ht ↦ ?_)
  rw [T.sum_entry_lt_eq_sum_le_of_lt r t (Finset.mem_filter.mp ht).2]
/-- Row ideal `K_r(T)` generated by `{m_{r, j} | r.1 ≤ j.1}`. -/
noncomputable def rowIdeal (T : Table s n) (r : Fin (s + 1)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun j : {j : Fin n // r.1 ≤ j.1} ↦ T.genMonomial K r j.1) '' Set.univ)
lemma rowIdeal_def (T : Table s n) (r : Fin (s + 1)) : T.rowIdeal K r =
    Ideal.span ((fun j : {j : Fin n // r.1 ≤ j.1} ↦ T.genMonomial K r j.1) '' Set.univ) := by rfl
theorem isMonomialIdeal_rowIdeal (T : Table s n) (r : Fin (s + 1)) :
    IsMonomialIdeal (T.rowIdeal K r) := by
  rw [rowIdeal_def]; change IsMonomialIdeal (Ideal.span (((fun α ↦ monomial α (1 : K)) ∘
    fun j : {j : Fin n // r.1 ≤ j.1} ↦ T.genExp r j.1) '' Set.univ))
  rw [Set.image_comp]; exact isMonomialIdeal_span_monomial_image _
theorem rowIdeal_zero (T : Table s n) : T.rowIdeal K 0 =
    Ideal.span (Set.range fun j : Fin n ↦ (X j : MvPolynomial (Fin n) K) ^ T.entry 0 j) := by
  rw [rowIdeal_def]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range, Subtype.exists, genMonomial_zero]
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, Nat.zero_le _, hj⟩⟩
/-- Monomial ideal `K(T) = ⨆ r, K_r(T)` associated to `T : Table s n`. -/
noncomputable def ideal (T : Table s n) : Ideal (MvPolynomial (Fin n) K) :=
  ⨆ r : Fin (s + 1), T.rowIdeal K r
lemma ideal_def (T : Table s n) : T.ideal K = ⨆ r : Fin (s + 1), T.rowIdeal K r := by rfl
theorem ideal_eq_span_genMonomial (T : Table s n) : T.ideal K =
    Ideal.span ((fun p : TableGenIdx s n ↦ T.genMonomial K p.1.1 p.1.2) '' Set.univ) := by
  simp only [ideal_def, rowIdeal_def, ← Ideal.span_iUnion]; congr 1; ext f
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Prod.exists]
theorem ideal_eq_span_monomial (T : Table s n) :
    T.ideal K = Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
      ((fun p : TableGenIdx s n ↦ T.genExp p.1.1 p.1.2) '' Set.univ)) := by
  rw [T.ideal_eq_span_genMonomial K, Set.image_image]; rfl
theorem isMonomialIdeal_ideal (T : Table s n) : IsMonomialIdeal (T.ideal K) :=
  T.ideal_eq_span_monomial K ▸ isMonomialIdeal_span_monomial_image _
section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra
theorem isHomogeneous_ideal (T : Table s n) :
    (T.ideal K).IsHomogeneous (homogeneousSubmodule (Fin n) K) :=
  (T.isMonomialIdeal_ideal K).isHomogeneous
end Homogeneous
theorem X_pow_topEntry_mem_ideal (T : Table s n) (j : Fin n) :
    (X j : MvPolynomial (Fin n) K) ^ T.entry 0 j ∈ T.ideal K := by
  rw [T.ideal_eq_span_genMonomial K]
  exact Ideal.subset_span ⟨⟨(0, j), Nat.zero_le _⟩, Set.mem_univ _, T.genMonomial_zero K j⟩
/-- Labeled table ideal `Ideal.map (MvPolynomial.rename vars) (T.ideal K)`. -/
noncomputable def labeledIdeal {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) :
    Ideal (MvPolynomial σ K) := Ideal.map (MvPolynomial.rename vars) (T.ideal K)
lemma labeledIdeal_def {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) :
    T.labeledIdeal K vars = Ideal.map (MvPolynomial.rename vars) (T.ideal K) := by rfl
theorem labeledIdeal_eq_span_monomial {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) :
    T.labeledIdeal K vars = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
      ((fun p : TableGenIdx s n ↦ (T.genExp p.1.1 p.1.2).embDomain vars) '' Set.univ)) := by
  rw [labeledIdeal_def, T.ideal_eq_span_monomial K, Ideal.map_span]; congr 1; ext f
  simp [Set.mem_image, rename_monomial, Finsupp.embDomain_eq_mapDomain]
theorem isMonomialIdeal_labeledIdeal {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) :
    IsMonomialIdeal (T.labeledIdeal K vars) :=
  T.labeledIdeal_eq_span_monomial K vars ▸ isMonomialIdeal_span_monomial_image _
section HomogeneousLabeled
attribute [local instance] MvPolynomial.gradedAlgebra
theorem isHomogeneous_labeledIdeal {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) :
    (T.labeledIdeal K vars).IsHomogeneous (homogeneousSubmodule σ K) :=
  (T.isMonomialIdeal_labeledIdeal K vars).isHomogeneous
end HomogeneousLabeled
@[simp, grind =] theorem labeledIdeal_refl (T : Table s n) :
    T.labeledIdeal K (Function.Embedding.refl (Fin n)) = T.ideal K := by
  rw [labeledIdeal_def, show (MvPolynomial.rename ⇑(Function.Embedding.refl (Fin n)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) = AlgHom.id K _ from rename_id]
  exact Ideal.map_id (T.ideal K)
theorem X_pow_topEntry_mem_labeledIdeal {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ)
    (j : Fin n) : (X (vars j) : MvPolynomial σ K) ^ T.entry 0 j ∈ T.labeledIdeal K vars := by
  simpa [rename_X, ← labeledIdeal_def] using Ideal.mem_map_of_mem
    (MvPolynomial.rename vars : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial σ K)
    (T.X_pow_topEntry_mem_ideal K j)
end MonomialIdeals
section UpperSetMembership
variable {K : Type*} [CommSemiring K] [Nontrivial K]
private lemma support_monomial_one_singleton {σ : Type*} (β : σ →₀ ℕ) :
    (monomial β (1 : K)).support = {β} := by
  classical
  rw [support_monomial, ite_eq_right one_ne_zero]
theorem mem_monomialUpperSet_ideal_iff (T : Table s n) {β : Fin n →₀ ℕ} :
    β ∈ monomialUpperSet (T.ideal K) ↔ ∃ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 ≤ β := by
  rw [mem_monomialUpperSet_iff, T.ideal_eq_span_monomial K, mem_ideal_span_monomial_image,
    support_monomial_one_singleton]; simp
theorem mem_monomialUpperSet_labeledIdeal_iff {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ)
    {β : σ →₀ ℕ} : β ∈ monomialUpperSet (T.labeledIdeal K vars) ↔
      ∃ p : TableGenIdx s n, (T.genExp p.1.1 p.1.2).embDomain vars ≤ β := by
  rw [mem_monomialUpperSet_iff, T.labeledIdeal_eq_span_monomial K vars,
    mem_ideal_span_monomial_image, support_monomial_one_singleton]; simp
end UpperSetMembership

private lemma perm_fix_of_apply_lt {π : Equiv.Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) {j : Fin n} (hj : (π j).1 < s) : π j = j :=
  π.injective (hfix (π j) hj)
private lemma perm_apply_lt_iff {π : Equiv.Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) {r : ℕ} (hr : r ≤ s) (j : Fin n) :
    (π j).1 < r ↔ j.1 < r :=
  ⟨fun h ↦ by rw [← perm_fix_of_apply_lt hfix (h.trans_le hr)]; exact h,
    fun h ↦ by rw [hfix j (h.trans_le hr)]; exact h⟩
private lemma perm_lt_apply_iff {π : Equiv.Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) (k : Fin s) (j : Fin n) :
    k.1 < (π j).1 ↔ k.1 < j.1 := by
  rw [← not_le, ← not_le, ← Nat.lt_succ_iff, ← Nat.lt_succ_iff]
  exact (perm_apply_lt_iff hfix (Nat.succ_le_of_lt k.2) j).not
/-- Permuting unconstrained columns of `T` along `π` fixing constrained columns `i.1 < s`. -/
def permuteCols (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) : Table s n where
  lt_cols := T.lt_cols
  entry := Matrix.of fun r j ↦ T.entry r (π j)
  entry_eq_zero_of_gt i j hj := by
    dsimp; rw [hfix j (hj.trans i.2)]; exact T.entry_eq_zero_of_gt i j hj
  col_sum_le j := T.col_sum_le (π j)
  color_sum_eq k := by
    dsimp; rw [hfix _ k.2]
    have hsum : (∑ j : Fin n with k.1 < j.1, T.entry k.succ (π j)) =
        ∑ j : Fin n with k.1 < j.1, T.entry k.succ j :=
      Finset.sum_equiv π (fun j ↦ by simp [perm_lt_apply_iff hfix k j]) (fun _ _ ↦ rfl)
    rw [hsum]
    have hdiag : (if h : k.1 + 1 < s then
          T.entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ (π ⟨k.1 + 1, h.trans T.lt_cols⟩) else 0) =
        (if h : k.1 + 1 < s then
          T.entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ ⟨k.1 + 1, h.trans T.lt_cols⟩ else 0) := by
      split_ifs with h
      · rw [hfix ⟨k.1 + 1, h.trans T.lt_cols⟩ h]
      · rfl
    rw [hdiag]; exact T.color_sum_eq k
lemma permuteCols_def (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) :
    (T.permuteCols π hfix).entry = Matrix.of fun r j ↦ T.entry r (π j) := by rfl
@[simp, grind =] lemma permuteCols_entry (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) (r : Fin (s + 1)) (j : Fin n) :
    (T.permuteCols π hfix).entry r j = T.entry r (π j) := by rfl
@[grind =] theorem permuteCols_genExp_apply (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) (r : Fin (s + 1)) (j t : Fin n) :
    (T.permuteCols π hfix).genExp r j t = T.genExp r (π j) (π t) := by
  simp only [genExp_apply, permuteCols_entry,
    perm_apply_lt_iff hfix (Nat.le_of_lt_succ r.2) t, π.injective.eq_iff]
theorem embDomain_permuteCols_genExp {σ : Type*} (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) (vars : Fin n ↪ σ) (r : Fin (s + 1)) (j : Fin n) :
    ((T.permuteCols π hfix).genExp r j).embDomain (π.toEmbedding.trans vars) =
      (T.genExp r (π j)).embDomain vars := by
  rw [Finsupp.embDomain_trans_apply]
  refine congrArg (Finsupp.embDomain vars) (Finsupp.ext fun a ↦ ?_)
  obtain ⟨t, rfl⟩ := π.surjective a
  change Finsupp.embDomain π.toEmbedding ((T.permuteCols π hfix).genExp r j) (π.toEmbedding t) = _
  rw [Finsupp.embDomain_apply_self]; exact permuteCols_genExp_apply T π hfix r j t
@[simp, grind =] theorem permuteCols_labeledIdeal (K : Type*) [CommSemiring K] {σ : Type*}
    (T : Table s n) (π : Equiv.Perm (Fin n)) (hfix : ∀ i : Fin n, i.1 < s → π i = i)
    (vars : Fin n ↪ σ) :
    (T.permuteCols π hfix).labeledIdeal K (π.toEmbedding.trans vars) = T.labeledIdeal K vars := by
  rw [labeledIdeal_eq_span_monomial, labeledIdeal_eq_span_monomial]; congr 2; ext α
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Prod.exists,
    embDomain_permuteCols_genExp]
  refine ⟨fun ⟨r, j, hrj, hα⟩ ↦ ⟨r, π j, not_lt.mp ((perm_apply_lt_iff hfix
    (Nat.le_of_lt_succ r.2) j).not.mpr (not_lt.mpr hrj)), hα⟩,
    fun ⟨r, j', hrj', hα⟩ ↦ ⟨r, π.symm j', ?_, by simpa using hα⟩⟩
  have hlt := perm_apply_lt_iff hfix (Nat.le_of_lt_succ r.2) (π.symm j')
  rw [π.apply_symm_apply] at hlt; exact not_lt.mp (hlt.mpr.mt (not_lt.mpr hrj'))
@[simp, grind =] theorem permuteCols_firstDiag (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) : (T.permuteCols π hfix).firstDiag = T.firstDiag := by
  simp only [firstDiag_def, permuteCols_entry]
  split_ifs with h
  · rw [hfix ⟨0, h.trans T.lt_cols⟩ h]
  · rfl
@[simp, grind =] theorem permuteCols_socleDeg (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) : (T.permuteCols π hfix).socleDeg = T.socleDeg := by
  simp only [socleDeg_def, permuteCols_entry, permuteCols_firstDiag]
  rw [Equiv.sum_comp π (fun j ↦ T.entry 0 j)]

/-! ### 3. Properness of single tables and `ℕ`-subtraction guard -/

/-- `T : Table s n` is proper if every generating exponent `T.genExp p.1.1 p.1.2` is nonzero. -/
def IsProper (T : Table s n) : Prop := ∀ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 ≠ 0
lemma isProper_def (T : Table s n) :
    T.IsProper = ∀ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 ≠ 0 := by rfl
@[grind =] lemma isProper_iff {T : Table s n} :
    T.IsProper ↔ ∀ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 ≠ 0 := by rfl
/-- Every proper table has strictly positive top-row entries `0 < T.entry 0 j`. -/
theorem IsProper.topEntry_pos {T : Table s n} (hT : T.IsProper) (j : Fin n) : 0 < T.entry 0 j := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hT ⟨(0, j), Nat.zero_le _⟩ ?_
  rw [genExp_zero, h0, Finsupp.single_zero]
theorem isProper_zero_iff (T : Table 0 n) : T.IsProper ↔ ∀ j : Fin n, 0 < T.entry 0 j := by
  refine ⟨fun hT ↦ hT.topEntry_pos, fun hpos p hzero ↦ ?_⟩
  rcases p with ⟨⟨r, j⟩, _⟩; have hr0 : r = 0 := Fin.eq_zero r; subst hr0
  rw [genExp_zero, Finsupp.single_eq_zero] at hzero; exact (hpos j).ne' hzero
@[simp, grind =] theorem zeroColors_isProper_iff {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    (Table.zeroColors hn d).IsProper ↔ ∀ j : Fin n, 0 < d j := isProper_zero_iff _
@[simp, grind =] theorem singleton_isProper_iff (d : ℕ) :
    (Table.singleton d).IsProper ↔ 0 < d := by simp [singleton]
@[simp, grind =] theorem permuteCols_isProper_iff (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) : (T.permuteCols π hfix).IsProper ↔ T.IsProper := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hlt := perm_apply_lt_iff hfix (Nat.le_of_lt_succ p.1.1.2) (π.symm p.1.2)
    rw [π.apply_symm_apply] at hlt
    have hrj : p.1.1.1 ≤ (π.symm p.1.2).1 := not_lt.mp (hlt.mpr.mt (not_lt.mpr p.2))
    refine h ⟨(p.1.1, π.symm p.1.2), hrj⟩ (Finsupp.ext fun t ↦ ?_)
    rw [permuteCols_genExp_apply, π.apply_symm_apply, hp, Finsupp.zero_apply, Finsupp.zero_apply]
  · have hrj : p.1.1.1 ≤ (π p.1.2).1 := not_lt.mp
      ((perm_apply_lt_iff hfix (Nat.le_of_lt_succ p.1.1.2) p.1.2).not.mpr (not_lt.mpr p.2))
    refine h ⟨(p.1.1, π p.1.2), hrj⟩ (Finsupp.ext fun a ↦ ?_)
    obtain ⟨t, rfl⟩ := π.surjective a
    rw [← permuteCols_genExp_apply T π hfix, hp, Finsupp.zero_apply, Finsupp.zero_apply]
theorem isProper_iff_ideal_ne_top (K : Type*) [CommSemiring K] [Nontrivial K] (T : Table s n) :
    T.IsProper ↔ T.ideal K ≠ ⊤ := by
  have htop : T.ideal K = ⊤ ↔ ∃ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 = 0 := by
    rw [Ideal.eq_top_iff_one, (one_def : (1 : MvPolynomial (Fin n) K) = monomial 0 1)]
    exact (T.mem_monomialUpperSet_ideal_iff).trans (by simp)
  rw [Ne, htop, isProper_iff]; push Not; rfl
theorem isProper_iff_labeledIdeal_ne_top (K : Type*) [CommSemiring K] [Nontrivial K]
    {σ : Type*} (T : Table s n) (vars : Fin n ↪ σ) : T.IsProper ↔ T.labeledIdeal K vars ≠ ⊤ := by
  have hemb_zero (α : Fin n →₀ ℕ) : α.embDomain vars = 0 ↔ α = 0 :=
    ⟨fun h ↦ Finsupp.ext fun t ↦ by simpa using DFunLike.congr_fun h (vars t), fun h ↦ by simp [h]⟩
  have htop : T.labeledIdeal K vars = ⊤ ↔ ∃ p : TableGenIdx s n, T.genExp p.1.1 p.1.2 = 0 := by
    rw [Ideal.eq_top_iff_one, (one_def : (1 : MvPolynomial σ K) = monomial 0 1)]
    exact (T.mem_monomialUpperSet_labeledIdeal_iff vars).trans (by simp [hemb_zero])
  rw [Ne, htop, isProper_iff]; push Not; rfl
private lemma firstDiag_add_le_aux {T : Table s n} (hT : T.IsProper) (hs : 0 < s)
    (heq_c₀ : T.entry 0 ⟨0, hs.trans T.lt_cols⟩ = T.firstDiag)
    (heq_rest : ∀ j : Fin n, 0 < j.1 → T.entry 0 j = 1) (r : ℕ) (hr : r < s) :
    (T.entry 0 ⟨r, hr.trans T.lt_cols⟩ -
      ∑ u : Fin s with u.1 ≤ r, T.entry u.succ ⟨r, hr.trans T.lt_cols⟩ = 0) ∧
    (∀ j : Fin n, r < j.1 → T.entry ⟨r + 1, Nat.succ_lt_succ hr⟩ j = 0) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hA : T.entry 0 ⟨r, hr.trans T.lt_cols⟩ -
        ∑ u : Fin s with u.1 ≤ r, T.entry u.succ ⟨r, hr.trans T.lt_cols⟩ = 0 := by
      rcases r with _ | m
      · have hsub : (∑ u : Fin s with u.1 ≤ 0, T.entry u.succ ⟨0, hs.trans T.lt_cols⟩) =
            T.firstDiag := by
          rw [T.firstDiag_of_pos hs]
          refine Finset.sum_eq_single (⟨0, hs⟩ : Fin s) (fun u hu hne ↦ ?_) (fun hnot ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact False.elim (hne (Fin.ext (Nat.le_zero.mp hu)))
          · exact False.elim (hnot (by simp))
        rw [hsub, heq_c₀, Nat.sub_self]
      · have hm : m < s := Nat.lt_of_succ_lt hr
        have hcol_m := T.color_sum_eq ⟨m, hm⟩
        have hsum2 : (∑ j : Fin n with m < j.1, T.entry (⟨m, hm⟩ : Fin s).succ j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ (ih m (Nat.lt_succ_self m) hm).2 j
            (Finset.mem_filter.mp hj).2
        rw [Finset.sum_eq_zero (fun i hi ↦ (ih i.1 ((Finset.mem_filter.mp hi).2.trans
          (Nat.lt_succ_self m)) i.2).2 ⟨m, hm.trans T.lt_cols⟩ (Finset.mem_filter.mp hi).2),
          hsum2, zero_add, zero_add, dite_eq_left hr] at hcol_m
        have hdiag_pos : 1 ≤ T.entry ⟨m + 2, Nat.succ_lt_succ hr⟩ ⟨m + 1, hr.trans T.lt_cols⟩ :=
          hcol_m ▸ hT.topEntry_pos ⟨m, hm.trans T.lt_cols⟩
        have hle_sum : T.entry ⟨m + 2, Nat.succ_lt_succ hr⟩ ⟨m + 1, hr.trans T.lt_cols⟩ ≤
            ∑ u : Fin s with u.1 ≤ m + 1, T.entry u.succ ⟨m + 1, hr.trans T.lt_cols⟩ :=
          Finset.single_le_sum (f := fun u : Fin s ↦ T.entry u.succ ⟨m + 1, hr.trans T.lt_cols⟩)
            (fun _ _ ↦ Nat.zero_le _)
            (by simp : (⟨m + 1, hr⟩ : Fin s) ∈ Finset.univ.filter fun u : Fin s ↦ u.1 ≤ m + 1)
        have hd1 := heq_rest ⟨m + 1, hr.trans T.lt_cols⟩ (Nat.succ_pos m); omega
    refine ⟨hA, fun j hj ↦ ?_⟩; let rk : Fin (s + 1) := ⟨r + 1, Nat.succ_lt_succ hr⟩
    have hself_ne : T.genExp rk j j ≠ 0 := fun hself ↦ hT ⟨(rk, j), hj⟩ (Finsupp.ext fun t ↦ by
      by_cases ht : t.1 < rk.1
      · rw [T.genExp_apply_of_lt rk j t ht, Finsupp.zero_apply]
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with htr | htr
        · simpa [← (Fin.ext htr.symm : (⟨r, hr.trans T.lt_cols⟩ : Fin n) = t)] using hA
        · exact (ih t.1 htr (htr.trans hr)).1
      · by_cases htj : t = j
        · subst htj; exact hself
        · rw [T.genExp_apply_of_not_lt_of_ne rk j t ht htj, Finsupp.zero_apply])
    rw [T.genExp_apply_self, heq_rest j ((Nat.zero_le r).trans_lt hj)] at hself_ne
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (by simp [rk] : (⟨r, hr⟩ : Fin s) ∈ Finset.univ.filter fun u : Fin s ↦ u.1 < rk.1)).trans
      (by omega : (∑ u : Fin s with u.1 < rk.1, T.entry u.succ j) = 0).le)
/-- **`ℕ`-subtraction guard for `Table.socleDeg`.** For every proper table `T : Table s n`,
`T.firstDiag + n ≤ ∑ j : Fin n, T.entry 0 j`. -/
theorem IsProper.firstDiag_add_le_sum_topEntry {T : Table s n} (hT : T.IsProper) :
    T.firstDiag + n ≤ ∑ j : Fin n, T.entry 0 j := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [firstDiag_zero, zero_add]
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Nat.succ_le_of_lt (hT.topEntry_pos j)
  · let c₀ : Fin n := ⟨0, hs.trans T.lt_cols⟩
    have hc₀_le : T.firstDiag ≤ T.entry 0 c₀ := T.firstDiag_le_topEntry_zero hs
    have hsplit : (∑ j : Fin n, T.entry 0 j) =
        T.entry 0 c₀ + ∑ j ∈ Finset.univ.erase c₀, T.entry 0 j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ T.entry 0 j) (Finset.mem_univ c₀)).symm
    have hcard : (Finset.univ.erase c₀).card = n - 1 := by simp
    have herase_ge : n - 1 ≤ ∑ j ∈ Finset.univ.erase c₀, T.entry 0 j :=
      hcard ▸ (by simp : (Finset.univ.erase c₀).card = ∑ _ ∈ Finset.univ.erase c₀, 1) ▸
        Finset.sum_le_sum fun j _ ↦ hT.topEntry_pos j
    have hn_pos : 1 ≤ n := T.cols_pos; by_contra! hlt
    have heq_c₀ : T.entry 0 c₀ = T.firstDiag := by omega
    have heq_rest : ∀ j : Fin n, 0 < j.1 → T.entry 0 j = 1 := fun j hj ↦ by
      have hj_mem : j ∈ Finset.univ.erase c₀ := by simp [Fin.ext_iff, c₀, hj.ne']
      have h1 := hT.topEntry_pos j; by_contra hne
      have hsub := Finset.add_sum_erase (Finset.univ.erase c₀) (fun x ↦ T.entry 0 x) hj_mem
      have hrem : ((Finset.univ.erase c₀).erase j).card ≤
          ∑ x ∈ (Finset.univ.erase c₀).erase j, T.entry 0 x :=
        (by simp : ((Finset.univ.erase c₀).erase j).card =
          ∑ _ ∈ (Finset.univ.erase c₀).erase j, 1) ▸ Finset.sum_le_sum fun x _ ↦ hT.topEntry_pos x
      have hcard2 : ((Finset.univ.erase c₀).erase j).card + 1 = n - 1 := by
        rw [Finset.card_erase_add_one hj_mem, hcard]
      omega
    let klast : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hcol_last := T.color_sum_eq klast
    have h2 : (∑ j : Fin n with klast.1 < j.1, T.entry klast.succ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (firstDiag_add_le_aux hT hs heq_c₀ heq_rest
        (s - 1) klast.2).2 j (Finset.mem_filter.mp hj).2
    rw [Finset.sum_eq_zero (fun i hi ↦ (firstDiag_add_le_aux hT hs heq_c₀ heq_rest i.1 i.2).2
        ⟨klast.1, klast.2.trans T.lt_cols⟩ (Finset.mem_filter.mp hi).2),
      h2, dite_eq_right (by dsimp [klast]; omega : ¬ (klast.1 + 1 < s)),
      zero_add, add_zero] at hcol_last
    exact (hT.topEntry_pos ⟨klast.1, klast.2.trans T.lt_cols⟩).ne' hcol_last
end Table

/-! ### 4. Labeled tables, generalised tables, equivalence, properness, and Artinianness -/

/-- An `(s, m)`-table equipped with an injective labeling `vars : Fin m ↪ σ`. -/
structure LabeledTable (σ : Type*) where
  /-- Number of color rows `s`. -/
  s : ℕ
  /-- Number of columns `m` (`s < m`). -/
  m : ℕ
  /-- Underlying `(s, m)`-table. -/
  table : Table s m
  /-- Injective variable labeling. -/
  vars : Fin m ↪ σ

namespace LabeledTable
variable {σ : Type*}
theorem range_vars_nonempty (L : LabeledTable σ) : (Set.range L.vars).Nonempty :=
  ⟨L.vars ⟨0, L.table.cols_pos⟩, ⟨0, L.table.cols_pos⟩, rfl⟩
/-- Monomial ideal in `MvPolynomial σ K` associated to `L : LabeledTable σ`. -/
noncomputable def ideal (K : Type*) [CommSemiring K] (L : LabeledTable σ) :
    Ideal (MvPolynomial σ K) := L.table.labeledIdeal K L.vars
lemma ideal_def (K : Type*) [CommSemiring K] (L : LabeledTable σ) :
    L.ideal K = L.table.labeledIdeal K L.vars := by rfl
@[simp, grind =] lemma mk_ideal (K : Type*) [CommSemiring K] (s m : ℕ) (T : Table s m)
    (vars : Fin m ↪ σ) :
    ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).ideal K =
      T.labeledIdeal K vars := by rfl
theorem isMonomialIdeal_ideal (K : Type*) [CommSemiring K] (L : LabeledTable σ) :
    IsMonomialIdeal (L.ideal K) := L.table.isMonomialIdeal_labeledIdeal K L.vars
section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra
theorem isHomogeneous_ideal (K : Type*) [CommSemiring K] (L : LabeledTable σ) :
    (L.ideal K).IsHomogeneous (homogeneousSubmodule σ K) :=
  L.table.isHomogeneous_labeledIdeal K L.vars
end Homogeneous
/-- Socle degree `L.table.socleDeg` of a labeled table `L`. -/
def socleDeg (L : LabeledTable σ) : ℕ := L.table.socleDeg
lemma socleDeg_def (L : LabeledTable σ) : L.socleDeg = L.table.socleDeg := by rfl
@[simp, grind =] lemma mk_socleDeg (s m : ℕ) (T : Table s m) (vars : Fin m ↪ σ) :
    ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).socleDeg = T.socleDeg := by rfl
/-- Properness predicate `L.table.IsProper`. -/
def IsProper (L : LabeledTable σ) : Prop := L.table.IsProper
lemma isProper_def (L : LabeledTable σ) : L.IsProper = L.table.IsProper := by rfl
@[grind =] lemma isProper_iff {L : LabeledTable σ} : L.IsProper ↔ L.table.IsProper := by rfl
@[simp, grind =] lemma mk_isProper_iff (s m : ℕ) (T : Table s m) (vars : Fin m ↪ σ) :
    ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).IsProper ↔ T.IsProper := by rfl
theorem isProper_iff_ideal_ne_top (K : Type*) [CommSemiring K] [Nontrivial K]
    (L : LabeledTable σ) : L.IsProper ↔ L.ideal K ≠ ⊤ :=
  L.table.isProper_iff_labeledIdeal_ne_top K L.vars
/-- `(0, 1)`-singleton labeled table on variable `v : σ` with top entry `d : ℕ`. -/
def singleton (v : σ) (d : ℕ) : LabeledTable σ where
  s := 0; m := 1; table := Table.singleton d
  vars := ⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩
lemma singleton_def (v : σ) (d : ℕ) : LabeledTable.singleton v d =
    { s := 0, m := 1, table := Table.singleton d,
      vars := ⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩ } := by rfl
@[simp, grind =] lemma singleton_s (v : σ) (d : ℕ) : (LabeledTable.singleton v d).s = 0 := by rfl
@[simp, grind =] lemma singleton_m (v : σ) (d : ℕ) : (LabeledTable.singleton v d).m = 1 := by rfl
@[simp, grind =] lemma singleton_socleDeg (v : σ) (d : ℕ) :
    (LabeledTable.singleton v d).socleDeg = d - 1 := by simp [LabeledTable.singleton]
@[simp, grind =] lemma singleton_isProper_iff (v : σ) (d : ℕ) :
    (LabeledTable.singleton v d).IsProper ↔ 0 < d := by simp [LabeledTable.singleton]
@[grind =] lemma range_singleton_vars (v : σ) (d : ℕ) :
    Set.range (LabeledTable.singleton v d).vars = {v} := by
  ext x; rw [Set.mem_range, Set.mem_singleton_iff, singleton_def]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
@[simp, grind =] theorem singleton_ideal (K : Type*) [CommSemiring K] (v : σ) (d : ℕ) :
    (LabeledTable.singleton v d).ideal K = Ideal.span {(X v : MvPolynomial σ K) ^ d} := by
  rw [singleton_def, mk_ideal, Table.labeledIdeal_eq_span_monomial]; congr 1; ext f
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Prod.exists,
    Set.mem_singleton_iff, X_pow_eq_monomial]
  exact ⟨fun ⟨α, ⟨r, j, _, hα⟩, hf⟩ ↦ by
      have hr0 : r = 0 := Fin.eq_zero r; have hj0 : j = 0 := Fin.eq_zero j
      subst hr0; subst hj0; rw [← hf, ← hα, Table.genExp_zero, Finsupp.embDomain_single]; rfl,
    fun hf ↦ ⟨Finsupp.single v d, ⟨0, 0, le_rfl, by
      rw [Table.genExp_zero, Finsupp.embDomain_single]; rfl⟩, hf.symm⟩⟩
/-- Splits a `(0, m)`-table into `m` `(0, 1)`-singleton tables while keeping `(s ≥ 1, m)` intact. -/
def atomize (L : LabeledTable σ) : List (LabeledTable σ) :=
  if L.s = 0 then List.ofFn fun j : Fin L.m ↦ LabeledTable.singleton (L.vars j) (L.table.entry 0 j)
  else [L]
lemma atomize_def (L : LabeledTable σ) : L.atomize = if L.s = 0 then
    List.ofFn fun j : Fin L.m ↦ LabeledTable.singleton (L.vars j) (L.table.entry 0 j)
  else [L] := by rfl
lemma atomize_of_eq_zero {L : LabeledTable σ} (h : L.s = 0) : L.atomize =
    List.ofFn fun j : Fin L.m ↦ LabeledTable.singleton (L.vars j) (L.table.entry 0 j) :=
  ite_eq_left h
lemma atomize_of_ne_zero {L : LabeledTable σ} (h : L.s ≠ 0) : L.atomize = [L] := ite_eq_right h
@[simp, grind =] theorem singleton_atomize (v : σ) (d : ℕ) :
    (LabeledTable.singleton v d).atomize = [LabeledTable.singleton v d] := by
  rw [atomize_of_eq_zero rfl]
  change (List.ofFn fun _ : Fin 1 ↦ LabeledTable.singleton v d) = [LabeledTable.singleton v d]; simp
private lemma list_flatMap_eq_self {α : Type*} {xs : List α} {f : α → List α}
    (hf : ∀ x ∈ xs, f x = [x]) : xs.flatMap f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs' ih => rw [List.flatMap_cons, hf x List.mem_cons_self, List.singleton_append,
      ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)]
@[simp, grind =] theorem flatMap_atomize (L : LabeledTable σ) :
    L.atomize.flatMap LabeledTable.atomize = L.atomize := by
  by_cases hs : L.s = 0
  · rw [atomize_of_eq_zero hs]; exact list_flatMap_eq_self fun A hA ↦
      let ⟨j, hj⟩ := List.mem_ofFn.mp hA; hj ▸ singleton_atomize _ _
  · simp [atomize_of_ne_zero hs]
theorem iUnion_range_vars_atomize (L : LabeledTable σ) :
    (⋃ A ∈ L.atomize, Set.range A.vars) = Set.range L.vars := by
  by_cases hs : L.s = 0
  · rw [atomize_of_eq_zero hs]; ext x; simp only [Set.mem_iUnion, List.mem_ofFn, exists_prop]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hx⟩ ↦ ⟨j, (range_singleton_vars _ _ ▸ hx).symm⟩,
      fun ⟨j, hx⟩ ↦ ⟨_, ⟨j, rfl⟩, by rw [range_singleton_vars]; exact hx.symm⟩⟩
  · simp [atomize_of_ne_zero hs]
theorem pairwise_disjoint_atomize (L : LabeledTable σ) :
    L.atomize.Pairwise (fun A₁ A₂ ↦ Disjoint (Set.range A₁.vars) (Set.range A₂.vars)) := by
  by_cases hs : L.s = 0
  · rw [atomize_of_eq_zero hs, List.pairwise_ofFn]; intro i j hij
    rw [range_singleton_vars, range_singleton_vars]
    exact Set.disjoint_singleton.mpr (L.vars.injective.ne (ne_of_lt hij))
  · simp [atomize_of_ne_zero hs]
theorem biSup_ideal_atomize (K : Type*) [CommSemiring K] (L : LabeledTable σ) :
    (⨆ A ∈ L.atomize, A.ideal K) = L.ideal K := by
  by_cases hs : L.s = 0
  · rcases L with ⟨s, m, T, vars⟩; dsimp at hs; subst hs
    rw [atomize_of_eq_zero rfl, mk_ideal, Table.labeledIdeal_eq_span_monomial,
      show (⨆ A ∈ List.ofFn (fun j : Fin m ↦ LabeledTable.singleton (vars j) (T.entry 0 j)),
          A.ideal K) = ⨆ j : Fin m, Ideal.span {(X (vars j) : MvPolynomial σ K) ^ T.entry 0 j} from
        le_antisymm (iSup₂_le fun A hA ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA; rw [singleton_ideal]
          exact le_iSup (fun j ↦ Ideal.span {(X (vars j)) ^ T.entry 0 j}) j) (iSup_le fun j ↦ by
          rw [← singleton_ideal K (vars j) (T.entry 0 j)]
          exact le_iSup₂ (f := fun A (_ : A ∈ List.ofFn fun k ↦
              LabeledTable.singleton (vars k) (T.entry 0 k)) ↦ A.ideal K)
            (LabeledTable.singleton (vars j) (T.entry 0 j)) (List.mem_ofFn.mpr ⟨j, rfl⟩)),
      ← Ideal.span_iUnion]
    congr 1; ext f
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and,
      Subtype.exists, Prod.exists, X_pow_eq_monomial]
    exact ⟨fun ⟨j, hf⟩ ↦ ⟨Finsupp.single (vars j) (T.entry 0 j), ⟨0, j, Nat.zero_le _, by
        rw [Table.genExp_zero, Finsupp.embDomain_single]⟩, hf.symm⟩,
      fun ⟨α, ⟨r, j, _, hα⟩, hf⟩ ↦ ⟨j, by
        have hr0 : r = 0 := Fin.eq_zero r; subst hr0; rw [← hf, ← hα, Table.genExp_zero,
          Finsupp.embDomain_single]⟩⟩
  · simp [atomize_of_ne_zero hs]
theorem forall_mem_atomize_isProper_iff (L : LabeledTable σ) :
    (∀ A ∈ L.atomize, A.IsProper) ↔ L.IsProper := by
  by_cases hs : L.s = 0
  · rcases L with ⟨s, m, T, vars⟩; dsimp at hs; subst hs
    rw [atomize_of_eq_zero rfl, mk_isProper_iff, T.isProper_zero_iff]; simp [List.mem_ofFn]
  · simp [atomize_of_ne_zero hs]
theorem sum_map_socleDeg_atomize {L : LabeledTable σ} (hL : L.IsProper) :
    (L.atomize.map LabeledTable.socleDeg).sum = L.socleDeg := by
  by_cases hs : L.s = 0
  · rcases L with ⟨s, m, T, vars⟩; dsimp at hs; subst hs; rw [mk_isProper_iff] at hL
    rw [atomize_of_eq_zero rfl, mk_socleDeg, Table.socleDeg_def, Table.firstDiag_zero, Nat.sub_zero,
      show (List.ofFn fun j : Fin m ↦ LabeledTable.singleton (vars j) (T.entry 0 j)).map
        LabeledTable.socleDeg = List.ofFn (fun j : Fin m ↦ T.entry 0 j - 1) by
        simp [List.map_ofFn, Function.comp_def], Fin.sum_ofFn]
    have hadd : (∑ j : Fin m, (T.entry 0 j - 1)) + m = ∑ j : Fin m, T.entry 0 j := by
      have h1 : (∑ j : Fin m, (T.entry 0 j - 1)) + ∑ _ : Fin m, 1 = ∑ j : Fin m, T.entry 0 j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hL.topEntry_pos j)
      simpa using h1
    omega
  · simp [atomize_of_ne_zero hs]

/-- Equivalence of labeled tables by permuting unconstrained columns with variable labels. -/
def UnconstrainedPermEquiv (L₁ L₂ : LabeledTable σ) : Prop :=
  ∃ (hs : L₁.s = L₂.s) (hm : L₁.m = L₂.m) (π : Equiv.Perm (Fin L₁.m)),
    (∀ i : Fin L₁.m, i.1 < L₁.s → π i = i) ∧
    (∀ (r : Fin (L₁.s + 1)) (j : Fin L₁.m),
      L₁.table.entry r j = L₂.table.entry (r.cast (by omega)) ((π j).cast hm)) ∧
    (∀ j : Fin L₁.m, L₁.vars j = L₂.vars ((π j).cast hm))
lemma unconstrainedPermEquiv_def (L₁ L₂ : LabeledTable σ) : L₁.UnconstrainedPermEquiv L₂ =
    ∃ (hs : L₁.s = L₂.s) (hm : L₁.m = L₂.m) (π : Equiv.Perm (Fin L₁.m)),
      (∀ i : Fin L₁.m, i.1 < L₁.s → π i = i) ∧
      (∀ (r : Fin (L₁.s + 1)) (j : Fin L₁.m),
        L₁.table.entry r j = L₂.table.entry (r.cast (by omega)) ((π j).cast hm)) ∧
      (∀ j : Fin L₁.m, L₁.vars j = L₂.vars ((π j).cast hm)) := by rfl
@[grind =] lemma unconstrainedPermEquiv_iff {L₁ L₂ : LabeledTable σ} :
    L₁.UnconstrainedPermEquiv L₂ ↔
    ∃ (hs : L₁.s = L₂.s) (hm : L₁.m = L₂.m) (π : Equiv.Perm (Fin L₁.m)),
      (∀ i : Fin L₁.m, i.1 < L₁.s → π i = i) ∧
      (∀ (r : Fin (L₁.s + 1)) (j : Fin L₁.m),
        L₁.table.entry r j = L₂.table.entry (r.cast (by omega)) ((π j).cast hm)) ∧
      (∀ j : Fin L₁.m, L₁.vars j = L₂.vars ((π j).cast hm)) := by rfl
private theorem unconstrainedPermEquiv_elim {P : Prop} {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂)
    (k : ∀ {s m : ℕ} (T₁ T₂ : Table s m) (v₁ v₂ : Fin m ↪ σ) (π : Equiv.Perm (Fin m))
      (hfix : ∀ i : Fin m, i.1 < s → π i = i),
      T₁ = T₂.permuteCols π hfix → v₁ = π.toEmbedding.trans v₂ →
      L₁ = { s := s, m := m, table := T₁, vars := v₁ } →
      L₂ = { s := s, m := m, table := T₂, vars := v₂ } → P) : P := by
  rcases L₁ with ⟨s₁, m₁, T₁, v₁⟩; rcases L₂ with ⟨s₂, m₂, T₂, v₂⟩
  obtain ⟨hs, hm, π, hfix, hentry, hvars⟩ := h
  dsimp at hs hm π hfix hentry hvars; subst hs; subst hm
  exact k T₁ T₂ v₁ v₂ π hfix (Table.ext (Matrix.ext fun r j ↦ hentry r j))
    (Function.Embedding.ext hvars) rfl rfl
theorem UnconstrainedPermEquiv.refl (L : LabeledTable σ) : L.UnconstrainedPermEquiv L :=
  ⟨rfl, rfl, Equiv.refl _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
theorem UnconstrainedPermEquiv.symm {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂) : L₂.UnconstrainedPermEquiv L₁ :=
  unconstrainedPermEquiv_elim h fun _ T₂ _ _ π hfix hT hv hL₁ hL₂ ↦ by
    rw [hL₁, hL₂]; refine ⟨rfl, rfl, π.symm, fun i hi ↦ ?_, fun r j ↦ ?_, fun j ↦ ?_⟩
    · dsimp at i hi ⊢; exact π.symm_apply_eq.mpr (hfix i hi).symm
    · dsimp; rw [hT, Table.permuteCols_entry, π.apply_symm_apply]
    · dsimp; rw [hv]; simp
theorem UnconstrainedPermEquiv.trans {L₁ L₂ L₃ : LabeledTable σ}
    (h₁₂ : L₁.UnconstrainedPermEquiv L₂) (h₂₃ : L₂.UnconstrainedPermEquiv L₃) :
    L₁.UnconstrainedPermEquiv L₃ := by
  rcases L₁ with ⟨s₁, m₁, T₁, v₁⟩; rcases L₂ with ⟨s₂, m₂, T₂, v₂⟩; rcases L₃ with ⟨s₃, m₃, T₃, v₃⟩
  obtain ⟨hs₁₂, hm₁₂, π₁, hfix₁, hentry₁, hvars₁⟩ := h₁₂
  obtain ⟨hs₂₃, hm₂₃, π₂, hfix₂, hentry₂, hvars₂⟩ := h₂₃
  dsimp at hs₁₂ hm₁₂ hs₂₃ hm₂₃ π₁ π₂ hfix₁ hfix₂ hentry₁ hentry₂ hvars₁ hvars₂
  subst hs₁₂; subst hm₁₂; subst hs₂₃; subst hm₂₃
  refine ⟨rfl, rfl, π₁.trans π₂, fun i hi ↦ by simp [hfix₁ i hi, hfix₂ i hi], fun r j ↦ ?_,
    fun j ↦ ?_⟩
  · simpa using (hentry₁ r j).trans (hentry₂ r (π₁ j))
  · simpa using (hvars₁ j).trans (hvars₂ (π₁ j))
theorem equivalence_unconstrainedPermEquiv : Equivalence (UnconstrainedPermEquiv (σ := σ)) :=
  ⟨UnconstrainedPermEquiv.refl, UnconstrainedPermEquiv.symm, UnconstrainedPermEquiv.trans⟩
theorem UnconstrainedPermEquiv.ideal_eq (K : Type*) [CommSemiring K] {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂) : L₁.ideal K = L₂.ideal K :=
  unconstrainedPermEquiv_elim h fun _ T₂ _ v₂ π hfix hT hv hL₁ hL₂ ↦ by
    rw [hL₁, hL₂, mk_ideal, mk_ideal, hT, hv, T₂.permuteCols_labeledIdeal K π hfix v₂]
theorem UnconstrainedPermEquiv.socleDeg_eq {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂) : L₁.socleDeg = L₂.socleDeg :=
  unconstrainedPermEquiv_elim h fun _ T₂ _ _ π hfix hT _ hL₁ hL₂ ↦ by
    rw [hL₁, hL₂, mk_socleDeg, mk_socleDeg, hT, T₂.permuteCols_socleDeg π hfix]
theorem UnconstrainedPermEquiv.isProper_iff {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂) : L₁.IsProper ↔ L₂.IsProper :=
  unconstrainedPermEquiv_elim h fun _ T₂ _ _ π hfix hT _ hL₁ hL₂ ↦ by
    rw [hL₁, hL₂, mk_isProper_iff, mk_isProper_iff, hT, T₂.permuteCols_isProper_iff π hfix]
end LabeledTable

/-- A generalised table over variable set `σ`: labeled table components partitioning `Set.univ`. -/
@[ext] structure GenTable (σ : Type*) where
  /-- Ordered list of labeled table components. -/
  components : List (LabeledTable σ)
  /-- Distinct components occupy pairwise disjoint variable sets. -/
  pairwise_disjoint :
    components.Pairwise fun L₁ L₂ ↦ Disjoint (Set.range L₁.vars) (Set.range L₂.vars)
  /-- Every variable in `σ` appears in some component. -/
  iUnion_vars_eq_univ : (⋃ L ∈ components, Set.range L.vars) = Set.univ

namespace GenTable
variable {σ : Type*}
theorem components_nodup (G : GenTable σ) : G.components.Nodup :=
  G.pairwise_disjoint.imp fun {L₁ L₂} hdisj heq ↦ by
    subst heq; obtain ⟨v, hv⟩ := L₁.range_vars_nonempty; exact hdisj.le_bot ⟨hv, hv⟩
/-- Wraps a single `(s, n)`-table `T` and `vars : Fin n ≃ σ` into a `1`-component `GenTable`. -/
def ofSingle {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) : GenTable σ :=
  ⟨[{ s := s, m := n, table := T, vars := vars.toEmbedding }], by simp, by simp⟩
lemma ofSingle_def {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).components =
      [{ s := s, m := n, table := T, vars := vars.toEmbedding }] := by rfl
@[simp, grind =] lemma ofSingle_components {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).components =
      [{ s := s, m := n, table := T, vars := vars.toEmbedding }] := by rfl
/-- Wraps a single `(s, n)`-table `T` into a `1`-component generalised table on `Fin n`. -/
def ofTable {s n : ℕ} (T : Table s n) : GenTable (Fin n) := GenTable.ofSingle T (Equiv.refl (Fin n))
lemma ofTable_def {s n : ℕ} (T : Table s n) :
    GenTable.ofTable T = GenTable.ofSingle T (Equiv.refl (Fin n)) := by rfl
@[simp, grind =] lemma ofTable_components {s n : ℕ} (T : Table s n) :
    (GenTable.ofTable T).components =
      [{ s := s, m := n, table := T, vars := Function.Embedding.refl (Fin n) }] := by rfl
private lemma foldr_sup_eq_biSup {α β : Type*} [CompleteLattice β] (xs : List α) (f : α → β) :
    (xs.map f).foldr (· ⊔ ·) ⊥ = ⨆ x ∈ xs, f x := by
  induction xs with
  | nil => simp
  | cons x xs' ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    exact le_antisymm (sup_le (le_iSup₂ (f := fun y (_ : y ∈ x :: xs') ↦ f y) x List.mem_cons_self)
        (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z (_ : z ∈ x :: xs') ↦ f z) y
          (List.mem_cons_of_mem x hy)))
      (iSup₂_le fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ le_sup_left)
        fun hy' ↦ (le_iSup₂ (f := fun z (_ : z ∈ xs') ↦ f z) y hy').trans le_sup_right)
/-- Monomial ideal `K(G)` associated to `G : GenTable σ`. -/
noncomputable def ideal (K : Type*) [CommSemiring K] (G : GenTable σ) :
    Ideal (MvPolynomial σ K) := (G.components.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥
lemma ideal_def (K : Type*) [CommSemiring K] (G : GenTable σ) :
    G.ideal K = (G.components.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥ := by rfl
theorem ideal_eq_biSup (K : Type*) [CommSemiring K] (G : GenTable σ) :
    G.ideal K = ⨆ L ∈ G.components, L.ideal K := foldr_sup_eq_biSup G.components (fun L ↦ L.ideal K)
theorem isMonomialIdeal_ideal (K : Type*) [CommSemiring K] (G : GenTable σ) :
    IsMonomialIdeal (G.ideal K) := G.ideal_eq_biSup K ▸
  isMonomialIdeal_iSup fun L ↦ isMonomialIdeal_iSup fun _ ↦ L.isMonomialIdeal_ideal K
section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra
theorem isHomogeneous_ideal (K : Type*) [CommSemiring K] (G : GenTable σ) :
    (G.ideal K).IsHomogeneous (homogeneousSubmodule σ K) :=
  (G.isMonomialIdeal_ideal K).isHomogeneous
end Homogeneous
@[simp, grind =] theorem ofSingle_ideal (K : Type*) [CommSemiring K] {s n : ℕ} (T : Table s n)
    (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).ideal K = T.labeledIdeal K vars.toEmbedding := by simp [ideal_def]
@[simp, grind =] theorem ofTable_ideal (K : Type*) [CommSemiring K] {s n : ℕ} (T : Table s n) :
    (GenTable.ofTable T).ideal K = T.ideal K := by simp [ofTable_def]
theorem mem_monomialUpperSet_ideal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    (G : GenTable σ) {β : σ →₀ ℕ} :
    β ∈ monomialUpperSet (G.ideal K) ↔ ∃ L ∈ G.components, β ∈ monomialUpperSet (L.ideal K) := by
  have hlist : ∀ xs : List (LabeledTable σ),
      β ∈ monomialUpperSet ((xs.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥) ↔
        ∃ L ∈ xs, β ∈ monomialUpperSet (L.ideal K) := fun xs ↦ by
    induction xs with
    | nil => simp
    | cons L xs' ih =>
      have hxs'_mon : IsMonomialIdeal ((xs'.map (fun A ↦ A.ideal K)).foldr (· ⊔ ·) ⊥) :=
        foldr_sup_eq_biSup xs' (fun A ↦ A.ideal K) ▸
          isMonomialIdeal_iSup fun A ↦ isMonomialIdeal_iSup fun _ ↦ A.isMonomialIdeal_ideal K
      simp only [List.map_cons, List.foldr_cons, mem_monomialUpperSet_iff,
        (L.isMonomialIdeal_ideal K).monomial_mem_sup_iff hxs'_mon, List.mem_cons, exists_eq_or_imp]
      exact or_congr_right ih
  exact hlist G.components
/-- Socle degree `(G.components.map LabeledTable.socleDeg).sum` of `G : GenTable σ`. -/
def socleDeg (G : GenTable σ) : ℕ := (G.components.map LabeledTable.socleDeg).sum
lemma socleDeg_def (G : GenTable σ) :
    G.socleDeg = (G.components.map LabeledTable.socleDeg).sum := by rfl
@[simp, grind =] lemma ofSingle_socleDeg {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).socleDeg = T.socleDeg := by simp [socleDeg_def]
@[simp, grind =] lemma ofTable_socleDeg {s n : ℕ} (T : Table s n) :
    (GenTable.ofTable T).socleDeg = T.socleDeg := by simp [ofTable_def]
/-- Atomized component list `G.components.flatMap LabeledTable.atomize`. -/
def atomize (G : GenTable σ) : List (LabeledTable σ) := G.components.flatMap LabeledTable.atomize
lemma atomize_def (G : GenTable σ) : G.atomize = G.components.flatMap LabeledTable.atomize := by rfl
/-- Number of connected components `G.atomize.length` of `G : GenTable σ`. -/
def connectedComponentCount (G : GenTable σ) : ℕ := G.atomize.length
lemma connectedComponentCount_def (G : GenTable σ) :
    G.connectedComponentCount = G.atomize.length := by rfl
/-- Properness predicate `∀ L ∈ G.components, L.IsProper` on `G : GenTable σ`. -/
def IsProper (G : GenTable σ) : Prop := ∀ L ∈ G.components, L.IsProper
lemma isProper_def (G : GenTable σ) : G.IsProper = ∀ L ∈ G.components, L.IsProper := by rfl
@[grind =] lemma isProper_iff {G : GenTable σ} :
    G.IsProper ↔ ∀ L ∈ G.components, L.IsProper := by rfl
@[simp, grind =] theorem ofSingle_isProper_iff {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).IsProper ↔ T.IsProper := by simp [isProper_iff]
@[simp, grind =] theorem ofTable_isProper_iff {s n : ℕ} (T : Table s n) :
    (GenTable.ofTable T).IsProper ↔ T.IsProper := by simp [ofTable_def]
theorem isProper_iff_ideal_ne_top (K : Type*) [CommSemiring K] [Nontrivial K] (G : GenTable σ) :
    G.IsProper ↔ G.ideal K ≠ ⊤ := by
  have htop : G.ideal K = ⊤ ↔ ∃ L ∈ G.components, L.ideal K = ⊤ := by
    simp only [Ideal.eq_top_iff_one, (one_def : (1 : MvPolynomial σ K) = monomial 0 1)]
    exact G.mem_monomialUpperSet_ideal_iff
  rw [Ne, htop, isProper_iff]; push Not; exact forall₂_congr fun L _ ↦ L.isProper_iff_ideal_ne_top K
/-- Canonical atomized generalised table `G.ofAtomize` with `components := G.atomize`. -/
def ofAtomize (G : GenTable σ) : GenTable σ where
  components := G.atomize
  pairwise_disjoint := by
    rw [atomize_def, List.pairwise_flatMap]; refine ⟨fun L _ ↦ L.pairwise_disjoint_atomize, ?_⟩
    refine G.pairwise_disjoint.imp fun {L₁ L₂} hdisj A₁ hA₁ A₂ hA₂ ↦ hdisj.mono
      (L₁.iUnion_range_vars_atomize ▸
        Set.subset_iUnion₂ (s := fun A _ ↦ Set.range A.vars) A₁ hA₁)
      (L₂.iUnion_range_vars_atomize ▸
        Set.subset_iUnion₂ (s := fun A _ ↦ Set.range A.vars) A₂ hA₂)
  iUnion_vars_eq_univ := by
    have hu : (⋃ A ∈ G.atomize, Set.range A.vars) = ⋃ L ∈ G.components, Set.range L.vars := by
      ext v; simp only [atomize_def, List.mem_flatMap, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨A, ⟨L, hL, hAL⟩, hv⟩ ↦ ⟨L, hL,
          L.iUnion_range_vars_atomize ▸ Set.mem_iUnion₂.mpr ⟨A, hAL, hv⟩⟩,
        fun ⟨L, hL, hv⟩ ↦
          let ⟨A, hAL, hvA⟩ := Set.mem_iUnion₂.mp (L.iUnion_range_vars_atomize.symm ▸ hv)
          ⟨A, ⟨L, hL, hAL⟩, hvA⟩⟩
    exact hu.trans G.iUnion_vars_eq_univ
lemma ofAtomize_def (G : GenTable σ) : G.ofAtomize.components = G.atomize := by rfl
@[simp, grind =] lemma ofAtomize_components (G : GenTable σ) :
    G.ofAtomize.components = G.atomize := by rfl
@[simp, grind =] theorem ofAtomize_atomize (G : GenTable σ) : G.ofAtomize.atomize = G.atomize := by
  have haux : ∀ xs : List (LabeledTable σ), (xs.flatMap LabeledTable.atomize).flatMap
      LabeledTable.atomize = xs.flatMap LabeledTable.atomize := fun xs ↦ by
    induction xs with | nil => rfl | cons L xs' ih => simp [List.flatMap_append, ih]
  exact haux G.components
@[simp, grind =] theorem ofAtomize_connectedComponentCount (G : GenTable σ) :
    G.ofAtomize.connectedComponentCount = G.connectedComponentCount := by
  simp [connectedComponentCount_def]
@[simp, grind =] theorem ofAtomize_ideal (K : Type*) [CommSemiring K] (G : GenTable σ) :
    G.ofAtomize.ideal K = G.ideal K := by
  rw [ideal_eq_biSup, ideal_eq_biSup, ofAtomize_components, atomize_def]
  have haux : ∀ xs : List (LabeledTable σ),
      (⨆ A ∈ xs.flatMap LabeledTable.atomize, A.ideal K) = ⨆ L ∈ xs, L.ideal K := fun xs ↦ by
    induction xs with
    | nil => simp
    | cons L xs' ih =>
      rw [List.flatMap_cons]; refine le_antisymm (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
      · rcases List.mem_append.mp hA with hAL | hAxs
        · exact (le_iSup₂ (f := fun B (_ : B ∈ L.atomize) ↦ B.ideal K) A hAL).trans
            ((LabeledTable.biSup_ideal_atomize K L).le.trans
              (le_iSup₂ (f := fun B (_ : B ∈ L :: xs') ↦ B.ideal K) L List.mem_cons_self))
        · exact (le_iSup₂ (f := fun B (_ : B ∈ xs'.flatMap LabeledTable.atomize) ↦ B.ideal K)
            A hAxs).trans (ih.le.trans (iSup₂_le fun B hB ↦
              le_iSup₂ (f := fun C (_ : C ∈ L :: xs') ↦ C.ideal K) B (List.mem_cons_of_mem L hB)))
      · rcases List.mem_cons.mp hB with rfl | hBxs
        · rw [← LabeledTable.biSup_ideal_atomize K B]
          exact iSup₂_le fun A hAL ↦ le_iSup₂ (f := fun C (_ : C ∈ B.atomize ++
            xs'.flatMap LabeledTable.atomize) ↦ C.ideal K) A (List.mem_append_left _ hAL)
        · exact (le_iSup₂ (f := fun C (_ : C ∈ xs') ↦ C.ideal K) B hBxs).trans (ih.symm.le.trans
            (iSup₂_le fun A hAxs ↦ le_iSup₂ (f := fun C (_ : C ∈ L.atomize ++
              xs'.flatMap LabeledTable.atomize) ↦ C.ideal K) A (List.mem_append_right _ hAxs)))
  exact haux G.components
@[simp, grind =] theorem ofAtomize_isProper_iff (G : GenTable σ) :
    G.ofAtomize.IsProper ↔ G.IsProper := by
  rw [isProper_iff, isProper_iff, ofAtomize_components, atomize_def]; simp only [List.mem_flatMap]
  exact ⟨fun h L hL ↦ (L.forall_mem_atomize_isProper_iff).mp fun A hA ↦ h A ⟨L, hL, hA⟩,
    fun h A ⟨L, hL, hA⟩ ↦ (L.forall_mem_atomize_isProper_iff).mpr (h L hL) A hA⟩
theorem ofAtomize_socleDeg {G : GenTable σ} (hG : G.IsProper) :
    G.ofAtomize.socleDeg = G.socleDeg := by
  rw [socleDeg_def, socleDeg_def, ofAtomize_components, atomize_def]
  have haux : ∀ xs : List (LabeledTable σ), (∀ L ∈ xs, L.IsProper) →
      ((xs.flatMap LabeledTable.atomize).map LabeledTable.socleDeg).sum =
        (xs.map LabeledTable.socleDeg).sum := fun xs hxs ↦ by
    induction xs with
    | nil => rfl
    | cons L xs' ih => simp [List.map_append, List.sum_append,
        L.sum_map_socleDeg_atomize (hxs L List.mem_cons_self),
        ih (fun A hA ↦ hxs A (List.mem_cons_of_mem L hA))]
  exact haux G.components hG
/-- Equivalence of generalised tables up to component and unconstrained column permutations. -/
def Equiv (G₁ G₂ : GenTable σ) : Prop := Multiset.Rel LabeledTable.UnconstrainedPermEquiv
    (Multiset.ofList G₁.atomize) (Multiset.ofList G₂.atomize)
lemma equiv_def (G₁ G₂ : GenTable σ) : G₁.Equiv G₂ =
    Multiset.Rel LabeledTable.UnconstrainedPermEquiv
      (Multiset.ofList G₁.atomize) (Multiset.ofList G₂.atomize) := by rfl
@[grind =] lemma equiv_iff {G₁ G₂ : GenTable σ} : G₁.Equiv G₂ ↔
    Multiset.Rel LabeledTable.UnconstrainedPermEquiv
      (Multiset.ofList G₁.atomize) (Multiset.ofList G₂.atomize) := by rfl
private instance instIsTransUnconstrainedPermEquiv :
    IsTrans (LabeledTable σ) LabeledTable.UnconstrainedPermEquiv :=
  ⟨fun _ _ _ ↦ LabeledTable.UnconstrainedPermEquiv.trans⟩
theorem Equiv.refl (G : GenTable σ) : G.Equiv G :=
  Multiset.rel_refl_of_refl_on fun L _ ↦ LabeledTable.UnconstrainedPermEquiv.refl L
theorem Equiv.symm {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) : G₂.Equiv G₁ :=
  (Multiset.rel_flip.mpr h).mono fun _ _ _ _ hab ↦ hab.symm
theorem Equiv.trans {G₁ G₂ G₃ : GenTable σ} (h₁₂ : G₁.Equiv G₂) (h₂₃ : G₂.Equiv G₃) :
    G₁.Equiv G₃ := Multiset.Rel.trans _ h₁₂ h₂₃
theorem equivalence_equiv : Equivalence (GenTable.Equiv (σ := σ)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩
theorem equiv_ofAtomize (G : GenTable σ) : G.Equiv G.ofAtomize := by
  rw [equiv_iff, ofAtomize_atomize]; exact Equiv.refl G
private lemma multiset_map_eq_of_rel {α β : Type*} {r : α → α → Prop} {s t : Multiset α}
    (h : Multiset.Rel r s t) (f : α → β) (hf : ∀ a b, r a b → f a = f b) : s.map f = t.map f := by
  induction h with | zero => rfl | cons hab _ ih => simp [hf _ _ hab, ih]
private lemma list_foldr_sup_eq_multiset_sup {β : Type*} [SemilatticeSup β] [OrderBot β]
    (xs : List β) : xs.foldr (· ⊔ ·) ⊥ = (Multiset.ofList xs).sup := by
  induction xs with
  | nil => simp
  | cons x xs' ih =>
    rw [List.foldr_cons, ih]; change x ⊔ (↑xs' : Multiset β).sup = (x ::ₘ (↑xs' : Multiset β)).sup
    rw [Multiset.sup_cons]
/-- Equivalent generalised tables define the exact same monomial ideal `G₁.ideal K = G₂.ideal K`. -/
theorem Equiv.ideal_eq (K : Type*) [CommSemiring K] {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) :
    G₁.ideal K = G₂.ideal K := by
  rw [← G₁.ofAtomize_ideal K, ← G₂.ofAtomize_ideal K, ideal_def, ideal_def,
    ofAtomize_components, ofAtomize_components,
    list_foldr_sup_eq_multiset_sup, list_foldr_sup_eq_multiset_sup,
    ← Multiset.map_coe, ← Multiset.map_coe]
  exact congrArg Multiset.sup
    (multiset_map_eq_of_rel h (fun L ↦ L.ideal K) fun _ _ hab ↦ hab.ideal_eq K)
private lemma equiv_ball_of_rel {P : LabeledTable σ → Prop} {G₁ G₂ : GenTable σ}
    (h : G₁.Equiv G₂) (hP : ∀ L₁ L₂, L₁.UnconstrainedPermEquiv L₂ → (P L₁ ↔ P L₂)) :
    (∀ L ∈ G₁.atomize, P L) ↔ (∀ L ∈ G₂.atomize, P L) := by
  have hmap := multiset_map_eq_of_rel h P fun a b hab ↦ propext (hP a b hab)
  have hdir {xs ys : List (LabeledTable σ)}
      (heq : (Multiset.ofList xs).map P = (Multiset.ofList ys).map P)
      (hp : ∀ L ∈ xs, P L) : ∀ L ∈ ys, P L := fun L hL ↦ by
    have hL' := Multiset.mem_map_of_mem P (Multiset.mem_coe.mpr hL)
    rw [← heq, Multiset.mem_map] at hL'
    obtain ⟨L', hL'mem, heq'⟩ := hL'; exact heq' ▸ hp L' (Multiset.mem_coe.mp hL'mem)
  exact ⟨hdir hmap, hdir hmap.symm⟩
theorem Equiv.isProper_iff {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) : G₁.IsProper ↔ G₂.IsProper := by
  rw [← G₁.ofAtomize_isProper_iff, ← G₂.ofAtomize_isProper_iff,
    GenTable.isProper_iff, GenTable.isProper_iff, ofAtomize_components, ofAtomize_components]
  exact equiv_ball_of_rel h fun _ _ hab ↦ hab.isProper_iff
theorem Equiv.ofAtomize_socleDeg_eq {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) :
    G₁.ofAtomize.socleDeg = G₂.ofAtomize.socleDeg := by
  rw [socleDeg_def, socleDeg_def, ofAtomize_components, ofAtomize_components,
    ← Multiset.sum_coe, ← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.map_coe]
  exact congrArg Multiset.sum
    (multiset_map_eq_of_rel h LabeledTable.socleDeg fun _ _ hab ↦ hab.socleDeg_eq)
theorem Equiv.socleDeg_eq {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) (hG₁ : G₁.IsProper) :
    G₁.socleDeg = G₂.socleDeg := by
  rw [← G₁.ofAtomize_socleDeg hG₁, ← G₂.ofAtomize_socleDeg (h.isProper_iff.mp hG₁),
    h.ofAtomize_socleDeg_eq]
theorem Equiv.connectedComponentCount_eq {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) :
    G₁.connectedComponentCount = G₂.connectedComponentCount := by
  simpa [connectedComponentCount_def] using Multiset.card_eq_card_of_rel h
private lemma pairwise_disjoint_distinct {α β : Type*} {xs : List α} {s : α → Set β}
    (hpw : xs.Pairwise fun a b ↦ Disjoint (s a) (s b))
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : Disjoint (s a) (s b) := by
  induction xs with | nil => cases ha | cons x xs' ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hpw.1 b hb'
    · exact (hpw.1 a ha').symm
    · exact ih hpw.2 ha' hb'
/-- Over `[Nontrivial K]`, for any proper `G : GenTable σ`, minimal monomial exponents of
`G.ideal K` equal the union over `G.components`. -/
theorem IsProper.minimalMonomialExponents_ideal_eq {K : Type*} [CommSemiring K] [Nontrivial K]
    {G : GenTable σ} (hG : G.IsProper) :
    minimalMonomialExponents (G.ideal K) =
      ⋃ L ∈ G.components, minimalMonomialExponents (L.ideal K) := by
  have hsupp_sub (L : LabeledTable σ) {α : σ →₀ ℕ}
      (hα : α ∈ minimalMonomialExponents (L.ideal K)) : (α.support : Set σ) ⊆ Set.range L.vars := by
    obtain ⟨p, hp⟩ := (L.table.mem_monomialUpperSet_labeledIdeal_iff L.vars).mp hα.prop
    have heq := hα.eq_of_le
      ((L.table.mem_monomialUpperSet_labeledIdeal_iff L.vars).mpr ⟨p, le_rfl⟩) hp
    subst heq; intro x hx; rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
    by_contra hxnot; exact hx (Finsupp.embDomain_of_notMem_range _ _ _ hxnot)
  ext α; simp only [mem_minimalMonomialExponents_iff, Set.mem_iUnion, exists_prop]; constructor
  · intro hα; obtain ⟨L, hLmem, hαL⟩ := G.mem_monomialUpperSet_ideal_iff.mp hα.prop
    exact ⟨L, hLmem, hαL, fun β hβL hβα ↦
      hα.le_of_le (G.mem_monomialUpperSet_ideal_iff.mpr ⟨L, hLmem, hβL⟩) hβα⟩
  · rintro ⟨L, hLmem, hαL⟩
    refine ⟨G.mem_monomialUpperSet_ideal_iff.mpr ⟨L, hLmem, hαL.prop⟩, fun β hβG hβα ↦ ?_⟩
    obtain ⟨L', hL'mem, hβL'⟩ := G.mem_monomialUpperSet_ideal_iff.mp hβG
    obtain ⟨γ, hγmin, hγβ⟩ := exists_minimalMonomialExponents_le hβL'
    have hL_eq : L' = L := by
      by_contra hne
      have hγ_ne : γ ≠ 0 := fun h0 ↦ ((L'.isProper_iff_ideal_ne_top K).mp (hG L' hL'mem))
        ((Ideal.eq_top_iff_one (L'.ideal K)).mpr
          ((one_def : (1 : MvPolynomial σ K) = monomial 0 1).symm ▸
            (mem_monomialUpperSet_iff.mp (h0 ▸ hγmin.prop) : monomial 0 (1 : K) ∈ L'.ideal K)))
      obtain ⟨v, hvγ⟩ := Finsupp.support_nonempty_iff.mpr hγ_ne
      have hvα : v ∈ α.support := Finsupp.mem_support_iff.mpr (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hvγ) |>.trans_le ((hγβ.trans hβα) v)).ne'
      exact (pairwise_disjoint_distinct G.pairwise_disjoint hL'mem hLmem hne).le_bot
        ⟨hsupp_sub L' hγmin hvγ, hsupp_sub L hαL hvα⟩
    subst hL_eq; exact hαL.le_of_le hβL' hβα
end GenTable

/-! ### 5. Table ideals, proper table ideals, and Artinian quotients -/
/-- `I : Ideal (MvPolynomial σ K)` is a table ideal if `I = G.ideal K` for some `G : GenTable σ`. -/
def IsTableIdeal {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ G : GenTable σ, G.ideal K = I
lemma isTableIdeal_def {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) :
    IsTableIdeal I = ∃ G : GenTable σ, G.ideal K = I := by rfl
@[grind =] lemma isTableIdeal_iff {σ K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial σ K)} :
    IsTableIdeal I ↔ ∃ G : GenTable σ, G.ideal K = I := by rfl
theorem IsTableIdeal.isMonomialIdeal {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsTableIdeal I) : IsMonomialIdeal I := by
  obtain ⟨G, rfl⟩ := hI; exact G.isMonomialIdeal_ideal K
section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra
theorem IsTableIdeal.isHomogeneous {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsTableIdeal I) :
    I.IsHomogeneous (homogeneousSubmodule σ K) := hI.isMonomialIdeal.isHomogeneous
end Homogeneous
/-- `I : Ideal (MvPolynomial σ K)` is a proper table ideal if `I = G.ideal K` for proper `G`. -/
def IsProperTableIdeal {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ G : GenTable σ, G.IsProper ∧ G.ideal K = I
lemma isProperTableIdeal_def {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) :
    IsProperTableIdeal I = ∃ G : GenTable σ, G.IsProper ∧ G.ideal K = I := by rfl
@[grind =] lemma isProperTableIdeal_iff {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} :
    IsProperTableIdeal I ↔ ∃ G : GenTable σ, G.IsProper ∧ G.ideal K = I := by rfl
theorem IsProperTableIdeal.isTableIdeal {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) : IsTableIdeal I :=
  let ⟨G, _, h⟩ := hI; ⟨G, h⟩
theorem IsProperTableIdeal.isMonomialIdeal {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) : IsMonomialIdeal I :=
  hI.isTableIdeal.isMonomialIdeal
theorem isProperTableIdeal_iff_isTableIdeal_and_ne_top {σ K : Type*} [CommSemiring K]
    [Nontrivial K] {I : Ideal (MvPolynomial σ K)} :
    IsProperTableIdeal I ↔ IsTableIdeal I ∧ I ≠ ⊤ :=
  ⟨fun ⟨G, hG, h⟩ ↦ ⟨⟨G, h⟩, h ▸ (G.isProper_iff_ideal_ne_top K).mp hG⟩,
    fun ⟨⟨G, h⟩, hne⟩ ↦ ⟨G, (G.isProper_iff_ideal_ne_top K).mpr (h ▸ hne), h⟩⟩
/-- Every proper table ideal contains a positive pure power `X v ^ d` (`1 ≤ d`) for each `v`. -/
theorem IsProperTableIdeal.exists_X_pow_mem {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) (v : σ) :
    ∃ d : ℕ, 1 ≤ d ∧ (X v : MvPolynomial σ K) ^ d ∈ I := by
  obtain ⟨G, hG, rfl⟩ := hI
  obtain ⟨L, hLmem, j, rfl⟩ := Set.mem_iUnion₂.mp (G.iUnion_vars_eq_univ.symm ▸ Set.mem_univ v)
  refine ⟨L.table.entry 0 j, (hG L hLmem).topEntry_pos j, ?_⟩; rw [G.ideal_eq_biSup K]
  exact Ideal.mem_iSup_of_mem L
    (Ideal.mem_iSup_of_mem hLmem (L.table.X_pow_topEntry_mem_labeledIdeal K L.vars j))
/-- Over `[Finite σ] [CommRing K]`, `MvPolynomial σ K ⧸ I` is `Module.Finite` for proper table
ideals `I`. -/
theorem IsProperTableIdeal.moduleFinite_quotient {σ K : Type*} [Finite σ] [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) :
    Module.Finite K (MvPolynomial σ K ⧸ I) := by
  classical
  have hex := hI.exists_X_pow_mem; let d : σ → ℕ := fun v ↦ (hex v).choose
  have hd : ∀ v : σ, (X v : MvPolynomial σ K) ^ d v ∈ I := fun v ↦ (hex v).choose_spec.2
  let gen : (∀ v : σ, Fin (d v + 1)) → MvPolynomial σ K ⧸ I := fun b ↦ Ideal.Quotient.mk I
    (monomial (Finsupp.onFinset (@Finset.univ σ (Fintype.ofFinite σ))
      (fun v ↦ (b v).1) (fun _ _ ↦ @Finset.mem_univ σ (Fintype.ofFinite σ) _)) 1)
  have hfg : (Submodule.span K (Set.range gen) : Submodule K (MvPolynomial σ K ⧸ I)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mkₐ K I f ∈ Submodule.span K (Set.range gen)
    rw [f.as_sum, map_sum]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [show monomial α (f.coeff α) = f.coeff α • monomial α (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]; refine Submodule.smul_mem _ _ ?_
    by_cases hlt : ∀ v : σ, α v < d v + 1
    · refine Submodule.subset_span ⟨fun v ↦ ⟨α v, hlt v⟩, ?_⟩
      change Ideal.Quotient.mk I (monomial (Finsupp.onFinset (@Finset.univ σ (Fintype.ofFinite σ))
        (fun v ↦ (⟨α v, hlt v⟩ : Fin (d v + 1)).1)
        (fun _ _ ↦ @Finset.mem_univ σ (Fintype.ofFinite σ) _)) 1) =
        Ideal.Quotient.mk I (monomial α 1)
      rw [show Finsupp.onFinset (@Finset.univ σ (Fintype.ofFinite σ))
        (fun v ↦ (⟨α v, hlt v⟩ : Fin (d v + 1)).1)
        (fun _ _ ↦ @Finset.mem_univ σ (Fintype.ofFinite σ) _) = α from Finsupp.ext fun _ ↦ rfl]
    · push Not at hlt; obtain ⟨v, hv⟩ := hlt
      have hsplit : α = Finsupp.single v (d v) + (α - Finsupp.single v (d v)) := by
        ext w; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; omega
        · simp
      have hmemI : monomial α (1 : K) ∈ I := by
        rw [hsplit, ← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial]
        exact I.mul_mem_right _ (hd v)
      change Ideal.Quotient.mk I (monomial α 1) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemI]; exact Submodule.zero_mem _
  have hfin : (Set.range gen).Finite := Set.finite_range gen
  exact ⟨⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hfg⟩⟩
/-- Over `[Finite σ] [Field K]`, `MvPolynomial σ K ⧸ I` is `FiniteDimensional K`. -/
theorem IsProperTableIdeal.finiteDimensional_quotient {σ K : Type*} [Finite σ] [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) :
    FiniteDimensional K (MvPolynomial σ K ⧸ I) := hI.moduleFinite_quotient
/-- Over `[Finite σ] [Field K]`, `MvPolynomial σ K ⧸ I` is an `IsArtinianRing`. -/
theorem IsProperTableIdeal.isArtinianRing_quotient {σ K : Type*} [Finite σ] [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) :
    IsArtinianRing (MvPolynomial σ K ⧸ I) := by
  have _ := hI.moduleFinite_quotient; exact IsArtinianRing.of_finite K (MvPolynomial σ K ⧸ I)
end Papers.arxiv_2109_11417
