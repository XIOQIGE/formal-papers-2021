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

public import Papers.arxiv_2109_11417.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Sort

/-!
# Worked Table Examples, Ideal Vectors, Algorithm 1, and Ideal Graphs

Formalization of worked table examples, unconstrained column permutations, ideal vectors,
Algorithm 1 (including its `range(s)` vs. `range(s + 1)` off-by-one discrepancy counterexample
and repair), and the monomial ideal graph for GNNs (`arXiv:2109.11417v1`, §2.1, §3, §6).

## Main declarations

- `Papers.«arxiv-2109.11417».ex23Table`, `Papers.«arxiv-2109.11417».ex23Table_ideal`:
  Example 2.3 (`\label{3vars}`, `\label{fig:31}`).
- `Papers.«arxiv-2109.11417».miroRoigTable`, `Papers.«arxiv-2109.11417».miroRoigTable_labeledIdeal`,
  `Papers.«arxiv-2109.11417».ex24Table`: Example 2.4 (`\label{miro-roig}`) and non-vacuity.
- `Papers.«arxiv-2109.11417».diffTable₁`, `Papers.«arxiv-2109.11417».diffTable₂`,
  `Papers.«arxiv-2109.11417».diffTable₃`, `Papers.«arxiv-2109.11417».diffTables_ideal_eq`:
  Example 2.5 (`\label{difftables}`, `\label{table_fig4}`).
- `Papers.«arxiv-2109.11417».LabeledTable.permuteUnconstrainedCols`,
  `Papers.«arxiv-2109.11417».GenTable.equiv_of_permuteComponents`: Remark 2.8 (`\label{permute}`).
- `Papers.«arxiv-2109.11417».idealVector`, `Papers.«arxiv-2109.11417».alg1BuggyExponents`,
  `Papers.«arxiv-2109.11417».alg1FixedExponents`,
  `Papers.«arxiv-2109.11417».alg1BuggyExponents_ex23Table_ideal_ne`,
  `Papers.«arxiv-2109.11417».span_alg1FixedExponents_eq_ideal`: §3 (`\label{sec:data}`).
- `Papers.«arxiv-2109.11417».monomialSetGraph`, `Papers.«arxiv-2109.11417».figGraphExGens`,
  `Papers.«arxiv-2109.11417».figGraphExTable`, `Papers.«arxiv-2109.11417».figGraphEx_adj_complete`:
  §6 (`\label{sec:ML3}`, `\label{fig:graph_ex}`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §2.1 Examples 2.3 (`\label{3vars}`), 2.4 (`\label{miro-roig}`),
2.5 (`\label{difftables}`), Remark 2.8 (`\label{permute}`); §3 (`\label{sec:data}`);
§6 (`\label{sec:ML3}`, `\label{fig:graph_ex}`).

## Formalization notes

Algorithm 1 in `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`,
lines 1044–1065) sets `s := len(T) - 1` (so `T` has `s + 1` rows indexed `0, ..., s`) and then
iterates `for i in range(s)`, omitting row `i = s` (yielding `[]` when `s = 0` and omitting
`K_s(T)` in general); `ex23Table` gives a counterexample (`(x_0^4, x_1^3, x_2^3) ≠
ex23Table.ideal K`), while `alg1FixedExponents` iterates over `range(s + 1)`.
-/

public section
namespace Papers.arxiv_2109_11417
open MvPolynomial

/-! ### 1. Monomial-span and small-table evaluation helpers -/
section Helpers
private lemma table_ideal_eq_of_dom {s₁ s₂ n : ℕ} (T₁ : Table s₁ n) (T₂ : Table s₂ n)
    (K : Type*) [CommSemiring K]
    (h12 : ∀ (r : Fin (s₁ + 1)) (j : Fin n), r.1 ≤ j.1 →
      ∃ (r' : Fin (s₂ + 1)) (j' : Fin n), r'.1 ≤ j'.1 ∧ T₂.genExp r' j' ≤ T₁.genExp r j)
    (h21 : ∀ (r' : Fin (s₂ + 1)) (j' : Fin n), r'.1 ≤ j'.1 →
      ∃ (r : Fin (s₁ + 1)) (j : Fin n), r.1 ≤ j.1 ∧ T₁.genExp r j ≤ T₂.genExp r' j') :
    T₁.ideal K = T₂.ideal K := by
  rw [T₁.ideal_eq_span_monomial K, T₂.ideal_eq_span_monomial K]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩, rfl⟩
    obtain ⟨r', j', hrj', hle⟩ := h12 r j hrj
    exact monomial_one_mem_of_le hle
      (Ideal.subset_span ⟨_, ⟨⟨(r', j'), hrj'⟩, Set.mem_univ _, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨⟨⟨r', j'⟩, hrj'⟩, _, rfl⟩, rfl⟩
    obtain ⟨r, j, hrj, hle⟩ := h21 r' j' hrj'
    exact monomial_one_mem_of_le hle
      (Ideal.subset_span ⟨_, ⟨⟨(r, j), hrj⟩, Set.mem_univ _, rfl⟩, rfl⟩)

private lemma table_ideal_eq_span_exps {s n : ℕ} (T : Table s n) (K : Type*) [CommSemiring K]
    (S : Set (Fin n →₀ ℕ))
    (hTS : ∀ (r : Fin (s + 1)) (j : Fin n), r.1 ≤ j.1 → T.genExp r j ∈ S)
    (hST : ∀ α ∈ S, ∃ (r : Fin (s + 1)) (j : Fin n), r.1 ≤ j.1 ∧ T.genExp r j = α) :
    T.ideal K = Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) '' S) := by
  rw [T.ideal_eq_span_monomial K]; congr 1; ext f
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨_, ⟨r, j, hrj, rfl⟩, rfl⟩; exact ⟨_, hTS r j hrj, rfl⟩
  · rintro ⟨α, hα, rfl⟩; obtain ⟨r, j, hrj, h⟩ := hST α hα
    exact ⟨_, ⟨r, j, hrj, rfl⟩, h ▸ rfl⟩

private lemma genExp_s1_one {n : ℕ} (T : Table 1 n) (j t : Fin n) :
    T.genExp 1 j t = if t.1 < 1 ∨ t = j then T.entry 0 t - T.entry 1 t else 0 := by
  rw [Table.genExp_apply, show (Finset.univ.filter fun u : Fin 1 ↦ u.1 < (1 : Fin 2).1) = {0}
    by decide, Finset.sum_singleton]; rfl

private lemma genExp_s2_one {n : ℕ} (T : Table 2 n) (j t : Fin n) :
    T.genExp 1 j t = if t.1 < 1 ∨ t = j then T.entry 0 t - T.entry 1 t else 0 := by
  rw [Table.genExp_apply, show (Finset.univ.filter fun u : Fin 2 ↦ u.1 < (1 : Fin 3).1) = {0}
    by decide, Finset.sum_singleton]; rfl

private lemma genExp_s2_two {n : ℕ} (T : Table 2 n) (j t : Fin n) :
    T.genExp 2 j t = if t.1 < 2 ∨ t = j then
      T.entry 0 t - (T.entry 1 t + T.entry 2 t) else 0 := by
  rw [Table.genExp_apply, show (Finset.univ.filter fun u : Fin 2 ↦ u.1 < (2 : Fin 3).1) =
    {0, 1} by decide, Finset.sum_pair (by decide)]; rfl

private lemma monomial_single_add_single {σ K : Type*} [CommSemiring K] (i j : σ) (a b : ℕ) :
    monomial (Finsupp.single i a + Finsupp.single j b) (1 : K) = (X i) ^ a * (X j) ^ b := by
  rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
end Helpers

/-! ### 2. Worked examples from §2.1 (Examples 2.3, 2.4, 2.5, Remark 2.8) -/
section Examples23And24
/-- The normal-form `(1, 3)`-table with top row `[4, 3, 3]` and color row `[3, 2, 2]`. -/
def ex23Table : Table 1 3 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => 3 | 0, 2 => 3 | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 2
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

/-- `ex23Table` is in normal form (`Table.IsNormalForm`). -/
theorem ex23Table_isNormalForm : ex23Table.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]
  simp only [Table.diagAlpha_apply, Table.alpha_apply, ex23Table, Matrix.of_apply]; decide

private lemma ex23_genExp_11 :
    ex23Table.genExp 1 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  ext t; rw [genExp_s1_one]; fin_cases t <;> simp [ex23Table]
private lemma ex23_genExp_12 :
    ex23Table.genExp 1 2 = Finsupp.single 0 1 + Finsupp.single 2 1 := by
  ext t; rw [genExp_s1_one]; fin_cases t <;> simp [ex23Table]

/-- Row 0 ideal `K_0(ex23Table) = (x_0^4, x_1^3, x_2^3)` over every `[CommSemiring K]`. -/
theorem ex23Table_rowIdeal_zero (K : Type*) [CommSemiring K] :
    ex23Table.rowIdeal K 0 =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 4, X 1 ^ 3, X 2 ^ 3} := by
  rw [Table.rowIdeal_zero]; congr 1; ext f
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, ex23Table, Matrix.of_apply]; tauto

/-- Row 1 ideal `K_1(ex23Table) = (x_0 x_1, x_0 x_2)` over every `[CommSemiring K]`. -/
theorem ex23Table_rowIdeal_one (K : Type*) [CommSemiring K] :
    ex23Table.rowIdeal K 1 =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) * X 1, X 0 * X 2} := by
  rw [Table.rowIdeal_def]
  have h11 : ex23Table.genMonomial K 1 1 = X 0 * X 1 := by
    rw [Table.genMonomial_def, ex23_genExp_11, monomial_single_add_single, pow_one, pow_one]
  have h12 : ex23Table.genMonomial K 1 2 = X 0 * X 2 := by
    rw [Table.genMonomial_def, ex23_genExp_12, monomial_single_add_single, pow_one, pow_one]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩; revert hj; revert j
    exact fin3_cases (fun h ↦ False.elim (by simp at h)) (fun _ ↦ Or.inl h11) (fun _ ↦ Or.inr h12)
  · rintro (rfl | rfl); exacts [⟨1, by decide, h11⟩, ⟨2, by decide, h12⟩]

/-- Table ideal `K(ex23Table) = (x_0^4, x_1^3, x_2^3, x_0 x_1, x_0 x_2)` over `[CommSemiring K]`. -/
theorem ex23Table_ideal (K : Type*) [CommSemiring K] :
    ex23Table.ideal K = Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 4, X 1 ^ 3, X 2 ^ 3,
      X 0 * X 1, X 0 * X 2} := by
  rw [Table.ideal_def]
  have hsup : (⨆ r : Fin 2, ex23Table.rowIdeal K r) =
      ex23Table.rowIdeal K 0 ⊔ ex23Table.rowIdeal K 1 :=
    le_antisymm (iSup_le (fin2_cases le_sup_left le_sup_right)) (sup_le (le_iSup _ 0) (le_iSup _ 1))
  rw [hsup, ex23Table_rowIdeal_zero, ex23Table_rowIdeal_one, ← Ideal.span_union]
  congr 1; ext f; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Column labeling `![1, 2, 0] : Fin 3 ↪ Fin 3` (`col 0 ↦ y`, `col 1 ↦ z`, `col 2 ↦ x`) for
`miroRoigTable`. -/
def miroRoigVars : Fin 3 ↪ Fin 3 := ⟨![1, 2, 0], fun a b h ↦ by revert a b h; decide⟩

/-- `(1, 3)`-table with top row `[b, c, a]` and color row `[β, γ, b - γ]`, representing
Miró-Roig initial ideals `(x^a, y^b, z^c, x^{a + γ - b} y^{b - β}, y^{b - β} z^{c - γ})`
(`a + γ - b = a - (b - γ)` avoids `ℕ`-truncation when `a < b`). -/
def miroRoigTable {a b c β γ : ℕ} (hβb : β ≤ b) (hγba : b ≤ a + γ) (hγb : γ ≤ b)
    (hγc : γ ≤ c) : Table 1 3 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b | 0, 1 => c | 0, 2 => a | 1, 0 => β | 1, 1 => γ | 1, 2 => b - γ
  entry_eq_zero_of_gt := fun i j hij ↦ by fin_cases i; fin_cases j <;> simp at hij
  col_sum_le := fun j ↦ by fin_cases j <;> simpa using (by omega)
  color_sum_eq := fun k ↦ by
    fin_cases k
    change b = (∑ i ∈ Finset.univ.filter fun i : Fin 1 ↦ i.1 < 0, _) +
        (∑ j ∈ Finset.univ.filter fun j : Fin 3 ↦ 0 < j.1, _) +
        (if h : (0 : Fin 1).1 + 1 < 1 then _ else 0)
    rw [show (Finset.univ.filter fun i : Fin 1 ↦ i.1 < 0) = ∅ by decide, Finset.sum_empty,
      show (Finset.univ.filter fun j : Fin 3 ↦ 0 < j.1) = {1, 2} by decide,
      Finset.sum_pair (by decide), dite_eq_right (by decide : ¬ (0 : Fin 1).1 + 1 < 1)]
    change b = 0 + (γ + (b - γ)) + 0; omega

lemma miroRoigTable_entry {a b c β γ : ℕ} (hβb : β ≤ b) (hγba : b ≤ a + γ) (hγb : γ ≤ b)
    (hγc : γ ≤ c) :
    (miroRoigTable hβb hγba hγb hγc).entry = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => b | 0, 1 => c | 0, 2 => a | 1, 0 => β | 1, 1 => γ | 1, 2 => b - γ := by rfl

/-- `miroRoigTable` is in normal form under the standing bounds `1 ≤ β ≤ b - 1` and
`max 1 (b - a + 1) ≤ γ ≤ min (b - 1) (c - 1)`. -/
theorem miroRoigTable_isNormalForm {a b c β γ : ℕ} (hβ1 : 1 ≤ β) (hβb : β + 1 ≤ b)
    (hγ1 : 1 ≤ γ) (hγba : b + 1 ≤ a + γ) (hγb : γ + 1 ≤ b) (hγc : γ + 1 ≤ c) :
    (miroRoigTable (by omega : β ≤ b) (by omega : b ≤ a + γ)
      (by omega : γ ≤ b) (by omega : γ ≤ c)).IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i; simp [Table.diagAlpha_apply, miroRoigTable_entry]; omega
  · revert hj; revert j
    exact fin3_cases (fun h ↦ False.elim (by simp at h))
      (fun _ ↦ ⟨0, by simp [Table.alpha_apply, miroRoigTable_entry]; omega⟩)
      (fun _ ↦ ⟨0, by simp [Table.alpha_apply, miroRoigTable_entry]; omega⟩)
  · fin_cases j <;> simp [Table.alpha_apply, miroRoigTable_entry] <;> omega

private lemma miroRoig_genExp_11 {a b c β γ : ℕ} (hβb : β ≤ b) (hγba : b ≤ a + γ) (hγb : γ ≤ b)
    (hγc : γ ≤ c) : ((miroRoigTable hβb hγba hγb hγc).genExp 1 1).embDomain miroRoigVars =
      Finsupp.single 1 (b - β) + Finsupp.single 2 (c - γ) := by
  let T := miroRoigTable hβb hγba hγb hγc; refine Finsupp.ext (fin3_cases ?_ ?_ ?_)
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 1) (miroRoigVars 2) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]; simp
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 1) (miroRoigVars 0) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]; simp [T, miroRoigTable_entry]
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 1) (miroRoigVars 1) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]; simp [T, miroRoigTable_entry]

private lemma miroRoig_genExp_12 {a b c β γ : ℕ} (hβb : β ≤ b) (hγba : b ≤ a + γ) (hγb : γ ≤ b)
    (hγc : γ ≤ c) : ((miroRoigTable hβb hγba hγb hγc).genExp 1 2).embDomain miroRoigVars =
      Finsupp.single 0 (a + γ - b) + Finsupp.single 1 (b - β) := by
  let T := miroRoigTable hβb hγba hγb hγc; refine Finsupp.ext (fin3_cases ?_ ?_ ?_)
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 2) (miroRoigVars 2) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]
    simp only [T, miroRoigTable_entry, Fin.isValue, Matrix.of_apply, ↓reduceIte, or_true,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, Fin.reduceEq,
      add_zero]; omega
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 2) (miroRoigVars 0) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]; simp [T, miroRoigTable_entry]
  · change Finsupp.embDomain miroRoigVars (T.genExp 1 2) (miroRoigVars 1) = _
    rw [Finsupp.embDomain_apply_self, genExp_s1_one]; simp

/-- Over every `[CommSemiring K]`, `miroRoigTable` labeled by `miroRoigVars` generates the
Miró-Roig initial ideal `(x^a, y^b, z^c, x^{a + γ - b} y^{b - β}, y^{b - β} z^{c - γ})`. -/
theorem miroRoigTable_labeledIdeal (K : Type*) [CommSemiring K] {a b c β γ : ℕ} (hβb : β ≤ b)
    (hγba : b ≤ a + γ) (hγb : γ ≤ b) (hγc : γ ≤ c) :
    (miroRoigTable hβb hγba hγb hγc).labeledIdeal K miroRoigVars =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ a, X 1 ^ b, X 2 ^ c,
        X 0 ^ (a + γ - b) * X 1 ^ (b - β), X 1 ^ (b - β) * X 2 ^ (c - γ)} := by
  let T := miroRoigTable hβb hγba hγb hγc; rw [Table.labeledIdeal_eq_span_monomial]
  have h00 : (T.genExp 0 0).embDomain miroRoigVars = Finsupp.single 1 b := by
    rw [T.genExp_zero, Finsupp.embDomain_single]; rfl
  have h01 : (T.genExp 0 1).embDomain miroRoigVars = Finsupp.single 2 c := by
    rw [T.genExp_zero, Finsupp.embDomain_single]; rfl
  have h02 : (T.genExp 0 2).embDomain miroRoigVars = Finsupp.single 0 a := by
    rw [T.genExp_zero, Finsupp.embDomain_single]; rfl
  have h11 := miroRoig_genExp_11 hβb hγba hγb hγc
  have h12 := miroRoig_genExp_12 hβb hγba hγb hγc
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Prod.exists,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, ⟨r, j, hrj, rfl⟩, rfl⟩; revert hrj; revert j; revert r
    exact fin2_cases (fin3_cases (fun _ ↦ Or.inr (Or.inl (by rw [h00, X_pow_eq_monomial])))
        (fun _ ↦ Or.inr (Or.inr (Or.inl (by rw [h01, X_pow_eq_monomial]))))
        (fun _ ↦ Or.inl (by rw [h02, X_pow_eq_monomial])))
      (fin3_cases (fun h ↦ False.elim (by simp at h))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (by rw [h11, monomial_single_add_single])))))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl (by rw [h12, monomial_single_add_single]))))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨_, ⟨0, 2, by decide, rfl⟩, by rw [h02, X_pow_eq_monomial]⟩,
      ⟨_, ⟨0, 0, by decide, rfl⟩, by rw [h00, X_pow_eq_monomial]⟩,
      ⟨_, ⟨0, 1, by decide, rfl⟩, by rw [h01, X_pow_eq_monomial]⟩,
      ⟨_, ⟨1, 2, by decide, rfl⟩, by rw [h12, monomial_single_add_single]⟩,
      ⟨_, ⟨1, 1, by decide, rfl⟩, by rw [h11, monomial_single_add_single]⟩]

/-- When `b ≤ a`, `a + γ - b = a - b + γ` in `ℕ`, matching the printed formula `x^{a - b + γ}`. -/
theorem miroRoigTable_labeledIdeal_of_le (K : Type*) [CommSemiring K] {a b c β γ : ℕ}
    (hba : b ≤ a) (hβb : β ≤ b) (hγba : b ≤ a + γ) (hγb : γ ≤ b) (hγc : γ ≤ c) :
    (miroRoigTable hβb hγba hγb hγc).labeledIdeal K miroRoigVars =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ a, X 1 ^ b, X 2 ^ c,
        X 0 ^ (a - b + γ) * X 1 ^ (b - β), X 1 ^ (b - β) * X 2 ^ (c - γ)} := by
  rw [miroRoigTable_labeledIdeal, show a + γ - b = a - b + γ by omega]

/-- Concrete non-vacuity witness `(a, b, c, β, γ) = (5, 4, 4, 2, 2)` for `miroRoigTable`. -/
def ex24Table : Table 1 3 :=
  miroRoigTable (a := 5) (b := 4) (c := 4) (β := 2) (γ := 2)
    (by decide) (by decide) (by decide) (by decide)

theorem ex24Table_isNormalForm : ex24Table.IsNormalForm :=
  miroRoigTable_isNormalForm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ex24Table_labeledIdeal (K : Type*) [CommSemiring K] :
    ex24Table.labeledIdeal K miroRoigVars =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 5, X 1 ^ 4, X 2 ^ 4,
        X 0 ^ 3 * X 1 ^ 2, X 1 ^ 2 * X 2 ^ 2} :=
  miroRoigTable_labeledIdeal K _ _ _ _
end Examples23And24

section Example25AndRemark27
/-- Non-normal-form `(2, 4)`-table `T_1` with top row `[12, 7, 5, 4]`. -/
def diffTable₁ : Table 2 4 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 12 | 0, 1 => 7 | 0, 2 => 5 | 0, 3 => 4
    | 1, 0 => 3  | 1, 1 => 4 | 1, 2 => 3 | 1, 3 => 2
    | 2, 0 => 0  | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 1
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

/-- Non-normal-form `(1, 4)`-table `T_2` with top row `[12, 7, 5, 4]`. -/
def diffTable₂ : Table 1 4 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 12 | 0, 1 => 7 | 0, 2 => 5 | 0, 3 => 4
    | 1, 0 => 3  | 1, 1 => 7 | 1, 2 => 3 | 1, 3 => 2
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

/-- Normal-form `(0, 4)`-table `T_3` with top row `[9, 7, 5, 4]`. -/
def diffTable₃ : Table 0 4 := Table.zeroColors (by decide) ![9, 7, 5, 4]

/-- `diffTable₁` is not in normal form (column 1 is singular: `4 + 3 = 7`). -/
theorem diffTable₁_not_isNormalForm : ¬ diffTable₁.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]; intro ⟨_, _, hlt⟩
  have h := hlt 1; simp only [Table.alpha_apply, diffTable₁, Matrix.of_apply] at h; revert h; decide

/-- `diffTable₂` is not in normal form (column 1 is singular: `7 = 7`). -/
theorem diffTable₂_not_isNormalForm : ¬ diffTable₂.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]; intro ⟨_, _, hlt⟩
  have h := hlt 1; simp only [Table.alpha_apply, diffTable₂, Matrix.of_apply] at h; revert h; decide

/-- `diffTable₃` is in normal form. -/
theorem diffTable₃_isNormalForm : diffTable₃.IsNormalForm := by
  rw [diffTable₃, Table.zeroColors_isNormalForm_iff]; decide

private lemma diffTable₃_genExp (j : Fin 4) :
    diffTable₃.genExp 0 j = Finsupp.single j (![9, 7, 5, 4] j) := by
  rw [Table.genExp_zero, diffTable₃, Table.zeroColors_entry]

/-- Ideal `K(T_3) = (x_0^9, x_1^7, x_2^5, x_3^4)` over every `[CommSemiring K]`. -/
theorem diffTable₃_ideal (K : Type*) [CommSemiring K] :
    diffTable₃.ideal K =
      Ideal.span {(X 0 : MvPolynomial (Fin 4) K) ^ 9, X 1 ^ 7, X 2 ^ 5, X 3 ^ 4} := by
  rw [table_ideal_eq_span_exps diffTable₃ K
    {Finsupp.single 0 9, Finsupp.single 1 7, Finsupp.single 2 5, Finsupp.single 3 4}]
  · simp only [Set.image_insert_eq, Set.image_singleton, X_pow_eq_monomial]
  · intro r j _; rw [Fin.eq_zero r, diffTable₃_genExp]; fin_cases j <;> simp
  · rintro α (rfl | rfl | rfl | rfl)
    exacts [⟨0, 0, by decide, diffTable₃_genExp 0⟩, ⟨0, 1, by decide, diffTable₃_genExp 1⟩,
      ⟨0, 2, by decide, diffTable₃_genExp 2⟩, ⟨0, 3, by decide, diffTable₃_genExp 3⟩]

/-- Ideal `K(T_1) = (x_0^9, x_1^7, x_2^5, x_3^4)` over every `[CommSemiring K]`. -/
theorem diffTable₁_ideal (K : Type*) [CommSemiring K] :
    diffTable₁.ideal K =
      Ideal.span {(X 0 : MvPolynomial (Fin 4) K) ^ 9, X 1 ^ 7, X 2 ^ 5, X 3 ^ 4} := by
  rw [← diffTable₃_ideal]
  refine table_ideal_eq_of_dom diffTable₁ diffTable₃ K ?_ ?_
  · intro r j hrj; revert hrj; revert j; revert r
    exact fin3_cases
      (fin4_cases
        (fun _ ↦ ⟨0, 0, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₁]⟩)
        (fun _ ↦ ⟨0, 1, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₁]⟩)
        (fun _ ↦ ⟨0, 2, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₁]⟩)
        (fun _ ↦ ⟨0, 3, by decide, by
          rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₁]⟩))
      (fun j _ ↦ ⟨0, 0, by decide, by
        rw [diffTable₃_genExp, Finsupp.single_le_iff, genExp_s2_one]; simp [diffTable₁]⟩)
      (fun j _ ↦ ⟨0, 0, by decide, by
        rw [diffTable₃_genExp, Finsupp.single_le_iff, genExp_s2_two]; simp [diffTable₁]⟩)
  · intro r j hrj; have hr0 : r = 0 := Fin.eq_zero r; subst hr0; revert hrj; revert j
    have h22 : diffTable₁.genExp 2 2 = Finsupp.single 0 9 := by
      ext t; rw [genExp_s2_two]; fin_cases t <;> simp [diffTable₁]
    exact fin4_cases (fun _ ↦ ⟨2, 2, by decide, by rw [h22, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 1, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 2, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 3, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)

/-- Ideal `K(T_2) = (x_0^9, x_1^7, x_2^5, x_3^4)` over every `[CommSemiring K]`. -/
theorem diffTable₂_ideal (K : Type*) [CommSemiring K] :
    diffTable₂.ideal K =
      Ideal.span {(X 0 : MvPolynomial (Fin 4) K) ^ 9, X 1 ^ 7, X 2 ^ 5, X 3 ^ 4} := by
  rw [← diffTable₃_ideal]
  refine table_ideal_eq_of_dom diffTable₂ diffTable₃ K ?_ ?_
  · intro r j hrj; revert hrj; revert j; revert r
    exact fin2_cases
      (fin4_cases
        (fun _ ↦ ⟨0, 0, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₂]⟩)
        (fun _ ↦ ⟨0, 1, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₂]⟩)
        (fun _ ↦ ⟨0, 2, by decide, by rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₂]⟩)
        (fun _ ↦ ⟨0, 3, by decide, by
          rw [diffTable₃_genExp, Table.genExp_zero]; simp [diffTable₂]⟩))
      (fun j _ ↦ ⟨0, 0, by decide, by
        rw [diffTable₃_genExp, Finsupp.single_le_iff, genExp_s1_one]; simp [diffTable₂]⟩)
  · intro r j hrj; have hr0 : r = 0 := Fin.eq_zero r; subst hr0; revert hrj; revert j
    have h11 : diffTable₂.genExp 1 1 = Finsupp.single 0 9 := by
      ext t; rw [genExp_s1_one]; fin_cases t <;> simp [diffTable₂]
    exact fin4_cases (fun _ ↦ ⟨1, 1, by decide, by rw [h11, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 1, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 2, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)
      (fun _ ↦ ⟨0, 3, by decide, by rw [Table.genExp_zero, diffTable₃_genExp]; rfl⟩)

/-- The three tables `diffTable₁`, `diffTable₂`, and `diffTable₃` generate the same ideal. -/
theorem diffTables_ideal_eq (K : Type*) [CommSemiring K] :
    diffTable₁.ideal K = diffTable₂.ideal K ∧ diffTable₂.ideal K = diffTable₃.ideal K :=
  ⟨(diffTable₁_ideal K).trans (diffTable₂_ideal K).symm,
    (diffTable₂_ideal K).trans (diffTable₃_ideal K).symm⟩

/-- Permute unconstrained columns of a labeled table together with their variable labels. -/
def LabeledTable.permuteUnconstrainedCols {σ : Type*} (L : LabeledTable σ)
    (π : Equiv.Perm (Fin L.m)) (hfix : ∀ i : Fin L.m, i.1 < L.s → π i = i) :
    LabeledTable σ where
  s := L.s; m := L.m; table := L.table.permuteCols π hfix; vars := π.toEmbedding.trans L.vars

theorem LabeledTable.unconstrainedPermEquiv_permuteUnconstrainedCols {σ : Type*}
    (L : LabeledTable σ) (π : Equiv.Perm (Fin L.m))
    (hfix : ∀ i : Fin L.m, i.1 < L.s → π i = i) :
    (L.permuteUnconstrainedCols π hfix).UnconstrainedPermEquiv L := by
  rw [LabeledTable.unconstrainedPermEquiv_iff]
  exact ⟨rfl, rfl, π, hfix, fun _ _ ↦ Table.permuteCols_entry _ _ _ _ _, fun _ ↦ rfl⟩

theorem LabeledTable.permuteUnconstrainedCols_ideal {σ : Type*} (K : Type*) [CommSemiring K]
    (L : LabeledTable σ) (π : Equiv.Perm (Fin L.m))
    (hfix : ∀ i : Fin L.m, i.1 < L.s → π i = i) :
    (L.permuteUnconstrainedCols π hfix).ideal K = L.ideal K :=
  (L.unconstrainedPermEquiv_permuteUnconstrainedCols π hfix).ideal_eq K

/-- Permuting components of a generalised table yields an equivalent `GenTable` generating the
same ideal. -/
def GenTable.permuteComponents {σ : Type*} (G : GenTable σ)
    (comps : List (LabeledTable σ)) (hperm : comps.Perm G.components) : GenTable σ where
  components := comps
  pairwise_disjoint := (List.Perm.pairwise_iff (fun h ↦ h.symm) hperm).mpr G.pairwise_disjoint
  iUnion_vars_eq_univ := by
    have hu : (⋃ L ∈ comps, Set.range L.vars) = ⋃ L ∈ G.components, Set.range L.vars := by
      ext v; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨L, hL, hv⟩ ↦ ⟨L, hperm.mem_iff.mp hL, hv⟩,
        fun ⟨L, hL, hv⟩ ↦ ⟨L, hperm.mem_iff.mpr hL, hv⟩⟩
    exact hu.trans G.iUnion_vars_eq_univ

theorem GenTable.equiv_of_permuteComponents {σ : Type*} (G : GenTable σ)
    (comps : List (LabeledTable σ)) (hperm : comps.Perm G.components) :
    (G.permuteComponents comps hperm).Equiv G := by
  rw [GenTable.equiv_iff, GenTable.atomize_def, GenTable.atomize_def]
  change Multiset.Rel LabeledTable.UnconstrainedPermEquiv
    (Multiset.ofList (comps.flatMap LabeledTable.atomize))
    (Multiset.ofList (G.components.flatMap LabeledTable.atomize))
  have hm : Multiset.ofList (comps.flatMap LabeledTable.atomize) =
      Multiset.ofList (G.components.flatMap LabeledTable.atomize) := by
    rw [Multiset.coe_eq_coe]; exact List.Perm.flatMap hperm fun _ _ ↦ List.Perm.refl _
  rw [hm]; exact Multiset.rel_refl_of_refl_on fun L _ ↦ LabeledTable.UnconstrainedPermEquiv.refl L

theorem GenTable.permuteComponents_ideal {σ : Type*} (K : Type*) [CommSemiring K]
    (G : GenTable σ) (comps : List (LabeledTable σ)) (hperm : comps.Perm G.components) :
    (G.permuteComponents comps hperm).ideal K = G.ideal K :=
  (G.equiv_of_permuteComponents comps hperm).ideal_eq K
end Example25AndRemark27

/-! ### 3. Ideal vectors and Algorithm 1 (§3) -/
section IdealVectorAndAlg1
/-- Reverse lexicographic ordering predicate on two exponent vectors `α β : Fin n →₀ ℕ`
(comparing from the last coordinate downward). -/
def revLexLe {n : ℕ} (α β : Fin n →₀ ℕ) : Bool :=
  let rec go : ℕ → Bool
    | 0 => true
    | k + 1 =>
        if hk : k < n then
          if α ⟨k, hk⟩ = β ⟨k, hk⟩ then go k else decide (α ⟨k, hk⟩ < β ⟨k, hk⟩)
        else go k
  go n

/-- Concatenate reverse-lex sorted exponent vectors and pad with leading zeros to length `N`. -/
def idealVector {n : ℕ} (N : ℕ) (gens : List (Fin n →₀ ℕ)) : List ℕ :=
  let sorted := gens.mergeSort revLexLe
  let flat := sorted.flatMap fun α ↦ List.ofFn fun i : Fin n ↦ α i
  List.replicate (N - flat.length) 0 ++ flat

/-- Exponent vectors of the monomial ideal `(x^2 y, y^3 z^2, x^7 z)` in `k[x, y, z]`. -/
noncomputable def sec3ExampleExps : List (Fin 3 →₀ ℕ) :=
  [ Finsupp.single 0 2 + Finsupp.single 1 1,
    Finsupp.single 1 3 + Finsupp.single 2 2,
    Finsupp.single 0 7 + Finsupp.single 2 1 ]

private lemma list_ofFn_fin3 (α : Fin 3 →₀ ℕ) :
    (List.ofFn fun i : Fin 3 ↦ α i) = [α 0, α 1, α 2] := by
  simp [List.ofFn_succ, List.ofFn_zero]

private lemma revLexLe_fin3_eval (α β : Fin 3 →₀ ℕ) :
    revLexLe α β = (if α 2 = β 2 then if α 1 = β 1 then
      if α 0 = β 0 then true else decide (α 0 < β 0)
      else decide (α 1 < β 1) else decide (α 2 < β 2)) := by rfl

private lemma revLexLe_fin3_trans (x y z : Fin 3 →₀ ℕ)
    (hxy : revLexLe x y = true) (hyz : revLexLe y z = true) : revLexLe x z = true := by
  rw [revLexLe_fin3_eval] at hxy hyz ⊢
  have hle : ∀ {a b c : ℕ} {P Q : Bool},
      (if a = b then P else decide (a < b)) = true →
      (if b = c then Q else decide (b < c)) = true →
      a ≤ c := fun {a b c P Q} h1 h2 ↦ by
    by_cases hab : a = b <;> by_cases hbc : b = c
    · omega
    · rw [ite_eq_right hbc, decide_eq_true_eq] at h2; omega
    · rw [ite_eq_right hab, decide_eq_true_eq] at h1; omega
    · rw [ite_eq_right hab, decide_eq_true_eq] at h1
      rw [ite_eq_right hbc, decide_eq_true_eq] at h2; omega
  have hstep : ∀ {a b c : ℕ} {P Q : Bool}, a = c →
      (if a = b then P else decide (a < b)) = true →
      (if b = c then Q else decide (b < c)) = true → P = true ∧ Q = true := by
    intro a b c P Q hac h1 h2
    have hbc : b ≤ c := by
      by_cases h : b = c
      · omega
      · rw [ite_eq_right h, decide_eq_true_eq] at h2; omega
    have hab : a ≤ b := by
      by_cases h : a = b
      · omega
      · rw [ite_eq_right h, decide_eq_true_eq] at h1; omega
    have h_eq : a = b := by omega
    rw [ite_eq_left h_eq] at h1; rw [ite_eq_left (h_eq.symm.trans hac)] at h2; exact ⟨h1, h2⟩
  rcases Nat.eq_or_lt_of_le (hle hxy hyz) with h2eq | h2lt
  · obtain ⟨hxy1, hyz1⟩ := hstep h2eq hxy hyz
    rw [ite_eq_left h2eq]
    rcases Nat.eq_or_lt_of_le (hle hxy1 hyz1) with h1eq | h1lt
    · obtain ⟨hxy0, hyz0⟩ := hstep h1eq hxy1 hyz1
      rw [ite_eq_left h1eq]
      rcases Nat.eq_or_lt_of_le (hle hxy0 hyz0) with h0eq | h0lt
      · rw [ite_eq_left h0eq]
      · rw [ite_eq_right h0lt.ne, decide_eq_true_eq]; exact h0lt
    · rw [ite_eq_right h1lt.ne, decide_eq_true_eq]; exact h1lt
  · rw [ite_eq_right h2lt.ne, decide_eq_true_eq]; exact h2lt

private lemma revLexLe_fin3_total (x y : Fin 3 →₀ ℕ) : (revLexLe x y || revLexLe y x) = true := by
  rw [Bool.or_eq_true, revLexLe_fin3_eval, revLexLe_fin3_eval]
  rcases Nat.lt_trichotomy (x 2) (y 2) with h2 | h2 | h2
  · left; simp [h2.ne, h2]
  · rw [ite_eq_left h2, ite_eq_left h2.symm]
    rcases Nat.lt_trichotomy (x 1) (y 1) with h1 | h1 | h1
    · left; simp [h1.ne, h1]
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
      by_cases h0 : x 0 = y 0
      · left; simp [h0]
      · rcases Nat.lt_or_gt_of_ne h0 with h0' | h0'
        · left; simp [h0, h0']
        · right; simp [Ne.symm h0, h0']
    · right; rw [ite_eq_right h1.ne, decide_eq_true_eq]; exact h1
  · right; rw [ite_eq_right h2.ne, decide_eq_true_eq]; exact h2

private lemma revLexLe_fin3_antisymm (x y : Fin 3 →₀ ℕ)
    (hxy : revLexLe x y = true) (hyx : revLexLe y x = true) : x = y := by
  rw [revLexLe_fin3_eval] at hxy hyx
  have hcoord : ∀ {a b : ℕ} {P Q : Bool}, (if a = b then P else decide (a < b)) = true →
      (if b = a then Q else decide (b < a)) = true → a = b := fun {a b P Q} h1 h2 ↦ by
    by_contra h
    rw [ite_eq_right h, decide_eq_true_eq] at h1
    rw [ite_eq_right (Ne.symm h), decide_eq_true_eq] at h2; omega
  have h2 := hcoord hxy hyx
  rw [ite_eq_left h2] at hxy; rw [ite_eq_left h2.symm] at hyx
  have h1 := hcoord hxy hyx
  rw [ite_eq_left h1] at hxy; rw [ite_eq_left h1.symm] at hyx
  exact Finsupp.ext (fin3_cases (hcoord hxy hyx) h1 h2)

theorem sec3ExampleExps_coords :
    sec3ExampleExps.map (fun α ↦ List.ofFn fun i : Fin 3 ↦ α i) =
      [[2, 1, 0], [0, 3, 2], [7, 0, 1]] := by
  simp only [sec3ExampleExps, List.map_cons, List.map_nil, list_ofFn_fin3,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; decide

theorem sec3Example_idealVector_45 :
    idealVector 45 sec3ExampleExps = List.replicate 36 0 ++ [2, 1, 0, 7, 0, 1, 0, 3, 2] := by
  let a : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let b : Fin 3 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 2 2
  let c : Fin 3 →₀ ℕ := Finsupp.single 0 7 + Finsupp.single 2 1
  have hab : revLexLe a b = true := by rw [revLexLe_fin3_eval]; simp [a, b]
  have hac : revLexLe a c = true := by rw [revLexLe_fin3_eval]; simp [a, c]
  have hcb : revLexLe c b = true := by rw [revLexLe_fin3_eval]; simp [b, c]
  have hsort : [a, b, c].mergeSort revLexLe = [a, c, b] :=
    List.Perm.eq_of_pairwise (fun x y _ _ ↦ revLexLe_fin3_antisymm x y)
      (List.pairwise_mergeSort revLexLe_fin3_trans revLexLe_fin3_total [a, b, c])
      (by simp [hac, hab, hcb])
      ((List.mergeSort_perm [a, b, c] revLexLe).trans (List.Perm.cons a (List.Perm.swap c b [])))
  change List.replicate (45 - (([a, b, c].mergeSort revLexLe).flatMap
      (fun α ↦ List.ofFn fun i : Fin 3 ↦ α i)).length) 0 ++
    ([a, b, c].mergeSort revLexLe).flatMap (fun α ↦ List.ofFn fun i : Fin 3 ↦ α i) = _
  rw [hsort]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, list_ofFn_fin3, a, b, c,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; decide

private noncomputable def alg1Step {s n : ℕ} (T : Table s n) (M0 : Fin n → ℕ) (mono : Fin n → ℕ)
    (i : ℕ) : (Fin n → ℕ) × (Fin n → ℕ) × List (Fin n →₀ ℕ) :=
  let M0' := if hi : 0 < i ∧ i ≤ s then fun t : Fin n ↦ M0 t - T.entry ⟨i, by omega⟩ t else M0
  let mono' := if hi : 0 < i ∧ i ≤ s then
      fun t : Fin n ↦ if t.1 = i - 1 then M0' t else mono t else mono
  let row := (List.range' i (n - i)).map fun j ↦ Finsupp.onFinset Finset.univ
    (fun t : Fin n ↦ if t.1 = j then M0' t else mono' t) (fun _ _ ↦ Finset.mem_univ _)
  (M0', mono', row)

private noncomputable def alg1Fold {s n : ℕ} (T : Table s n) (k : ℕ) :
    (Fin n → ℕ) × (Fin n → ℕ) × List (Fin n →₀ ℕ) :=
  (List.range k).foldl
    (fun (st : (Fin n → ℕ) × (Fin n → ℕ) × List (Fin n →₀ ℕ)) i ↦
      let step := alg1Step T st.1 st.2.1 i; (step.1, step.2.1, st.2.2 ++ step.2.2))
    (fun t ↦ T.entry 0 t, fun _ ↦ 0, [])

/-- Table-generator exponent list using the literal `for i in range(s)` loop (`List.range s`,
which omits row `i = s`). -/
noncomputable def alg1BuggyExponents {s n : ℕ} (T : Table s n) : List (Fin n →₀ ℕ) :=
  (alg1Fold T s).2.2

/-- Repaired exponent generator replacing `range(s)` with `range(s + 1)` (`0, 1, ..., s`). -/
noncomputable def alg1FixedExponents {s n : ℕ} (T : Table s n) : List (Fin n →₀ ℕ) :=
  (alg1Fold T (s + 1)).2.2

/-- Counterexample showing `alg1BuggyExponents` (`range(s)`) fails to generate `T.ideal K` on
`ex23Table : Table 1 3` over any `[CommSemiring K] [Nontrivial K]`. -/
theorem alg1BuggyExponents_ex23Table_ideal_ne (K : Type*) [CommSemiring K] [Nontrivial K] :
    Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {α : Fin 3 →₀ ℕ | α ∈ alg1BuggyExponents ex23Table}) ≠ ex23Table.ideal K := by
  have hbug : alg1BuggyExponents ex23Table =
      [Finsupp.single 0 4, Finsupp.single 1 3, Finsupp.single 2 3] := by
    rw [alg1BuggyExponents, alg1Fold]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, alg1Step, Nat.not_lt_zero,
      false_and, ↓reduceDIte, Nat.sub_zero, List.range'_succ, List.range'_zero, List.map_cons,
      List.map_nil, List.nil_append]
    have hs : ∀ j : Fin 3, Finsupp.onFinset Finset.univ (fun t : Fin 3 ↦
        if t.1 = j.1 then ex23Table.entry 0 t else 0) (fun _ _ ↦ Finset.mem_univ _) =
        Finsupp.single j (ex23Table.entry 0 j) := fun j ↦ by
      ext t; rw [Finsupp.onFinset_apply, Finsupp.single_apply]
      by_cases ht : t = j
      · subst ht; simp
      · rw [ite_eq_right (fun h ↦ ht (Fin.ext h)), ite_eq_right (Ne.symm ht)]
    exact congrArg₂ List.cons (hs 0) (congrArg₂ List.cons (hs 1) (congrArg₂ List.cons (hs 2) rfl))
  intro heq
  have hmem : monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) (1 : K) ∈
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
        ({Finsupp.single 0 4, Finsupp.single 1 3, Finsupp.single 2 3} : Set (Fin 3 →₀ ℕ))) := by
    have hset : ({α : Fin 3 →₀ ℕ | α ∈ alg1BuggyExponents ex23Table}) =
        ({Finsupp.single 0 4, Finsupp.single 1 3, Finsupp.single 2 3} : Set (Fin 3 →₀ ℕ)) := by
      ext α; rw [Set.mem_ofPred_eq, hbug]; simp
    rw [← hset, heq, ex23Table_ideal, monomial_single_add_single, pow_one, pow_one]
    exact Ideal.subset_span (by simp)
  rw [mem_ideal_span_monomial_image] at hmem
  have hsupp : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) ∈
      (monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) (1 : K)).support := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]; simp
  obtain ⟨α, hα, hle⟩ := hmem _ hsupp
  rcases hα with rfl | rfl | rfl
  · exact absurd (hle 0) (by simp)
  · exact absurd (hle 1) (by simp)
  · exact absurd (hle 2) (by simp)

/-- Counterexample showing `alg1BuggyExponents` returns `[]` (generating `⊥ ≠ T.ideal K`) for
every `(0, n)`-table `T` (`s = 0`). -/
theorem alg1BuggyExponents_zero {n : ℕ} (T : Table 0 n) : alg1BuggyExponents T = [] := by
  simp [alg1BuggyExponents, alg1Fold]

private lemma alg1Step_invariant {s n : ℕ} (T : Table s n) (k : ℕ) (hk : k ≤ s + 1) :
    (∀ t : Fin n, (alg1Fold T k).1 t =
      T.entry 0 t - ∑ u : Fin s with u.1 + 1 < k, T.entry u.succ t) ∧
    (∀ t : Fin n, (alg1Fold T k).2.1 t = if t.1 + 1 < k then
      T.entry 0 t - ∑ u : Fin s with u.1 ≤ t.1, T.entry u.succ t else 0) ∧
    (∀ α : Fin n →₀ ℕ, α ∈ (alg1Fold T k).2.2 ↔ ∃ (r : Fin (s + 1)) (j : Fin n),
      r.1 < k ∧ r.1 ≤ j.1 ∧ α = T.genExp r j) := by
  induction k with
  | zero => simp [alg1Fold]
  | succ k ih =>
    have hks : k ≤ s := Nat.le_of_lt_succ hk
    obtain ⟨ihM, ihMono, ihMem⟩ := ih (hks.trans (Nat.le_succ s))
    have hfold : alg1Fold T (k + 1) =
        let st := alg1Fold T k; let step := alg1Step T st.1 st.2.1 k
        (step.1, step.2.1, st.2.2 ++ step.2.2) := by
      simp [alg1Fold, List.range_succ, List.foldl_append]
    rw [hfold]; set st := alg1Fold T k
    have hM' : ∀ t : Fin n, (alg1Step T st.1 st.2.1 k).1 t =
        T.entry 0 t - ∑ u : Fin s with u.1 + 1 < k + 1, T.entry u.succ t := fun t ↦ by
      dsimp only [alg1Step]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [lt_self_iff_false, false_and, ↓reduceDIte, ihM t]
        rw [show (Finset.univ.filter fun u : Fin s ↦ u.1 + 1 < 0) = ∅ by ext u; simp,
          show (Finset.univ.filter fun u : Fin s ↦ u.1 + 1 < 1) = ∅ by ext u; simp]
      · rw [dite_eq_left ⟨hkpos, hks⟩, ihM t, Nat.sub_sub]
        let klast : Fin s := ⟨k - 1, by omega⟩
        have hf : Finset.univ.filter (fun u : Fin s ↦ u.1 + 1 < k + 1) =
            insert klast (Finset.univ.filter fun u : Fin s ↦ u.1 + 1 < k) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, klast]; omega
        rw [hf, Finset.sum_insert (by simp [klast]; omega),
          show T.entry ⟨k, by omega⟩ t = T.entry klast.succ t from
            congrArg (fun r ↦ T.entry r t) (Fin.ext (by simp [klast]; omega)),
          add_comm (T.entry klast.succ t)]
    have hMono' : ∀ t : Fin n, (alg1Step T st.1 st.2.1 k).2.1 t =
        if t.1 + 1 < k + 1 then T.entry 0 t - ∑ u : Fin s with u.1 ≤ t.1, T.entry u.succ t
        else 0 := fun t ↦ by
      have hM_val := hM' t; dsimp only [alg1Step] at hM_val ⊢
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [lt_self_iff_false, false_and, ↓reduceDIte, ihMono t]
        rw [ite_eq_right (by omega : ¬ t.1 + 1 < 1), ite_eq_right (by omega : ¬ t.1 + 1 < 0)]
      · rw [dite_eq_left ⟨hkpos, hks⟩]
        by_cases htk : t.1 = k - 1
        · change (if t.1 = k - 1 then (if hi : 0 < k ∧ k ≤ s then fun t ↦ st.1 t -
              T.entry ⟨k, _⟩ t else st.1) t else st.2.1 t) = _
          rw [ite_eq_left htk, ite_eq_left (by omega : t.1 + 1 < k + 1), hM_val]
          congr 2; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · change (if t.1 = k - 1 then _ else st.2.1 t) = _
          rw [ite_eq_right htk, ihMono t]
          by_cases htk1 : t.1 + 1 < k
          · rw [ite_eq_left htk1, ite_eq_left (by omega : t.1 + 1 < k + 1)]
          · rw [ite_eq_right htk1, ite_eq_right (by omega : ¬ t.1 + 1 < k + 1)]
    refine ⟨hM', hMono', fun α ↦ ?_⟩
    rw [List.mem_append, ihMem]
    have hstep_mem : α ∈ (alg1Step T st.1 st.2.1 k).2.2 ↔
        ∃ j : Fin n, k ≤ j.1 ∧ α = T.genExp ⟨k, by omega⟩ j := by
      dsimp only [alg1Step]; simp only [List.mem_map, List.mem_range'_1]
      have hgen_eq : ∀ j : Fin n, k ≤ j.1 →
          Finsupp.onFinset Finset.univ (fun t : Fin n ↦
            if t.1 = j.1 then (alg1Step T st.1 st.2.1 k).1 t
            else (alg1Step T st.1 st.2.1 k).2.1 t) (fun _ _ ↦ Finset.mem_univ _) =
            T.genExp ⟨k, by omega⟩ j := fun j hkj ↦ by
        ext t; rw [Finsupp.onFinset_apply, T.genExp_apply]
        have hlt_iff : t.1 < (⟨k, by omega⟩ : Fin (s + 1)).1 ↔ t.1 + 1 < k + 1 := by dsimp; omega
        have hsum_t : (∑ u : Fin s with u.1 < k, T.entry u.succ t) =
            ∑ u : Fin s with u.1 + 1 < k + 1, T.entry u.succ t :=
          Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
        by_cases htj : t = j
        · subst htj; rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl), hM' t, hsum_t]
        · have htj' : t.1 ≠ j.1 := fun h ↦ htj (Fin.ext h)
          rw [ite_eq_right htj', hMono' t]
          by_cases htk : t.1 + 1 < k + 1
          · rw [ite_eq_left htk, ite_eq_left (Or.inl (hlt_iff.mpr htk))]
            exact congrArg (T.entry 0 t - ·)
              (T.sum_entry_lt_eq_sum_le_of_lt ⟨k, by omega⟩ t (hlt_iff.mpr htk)).symm
          · rw [ite_eq_right htk,
              ite_eq_right (fun h ↦ h.elim (fun h' ↦ htk (hlt_iff.mp h')) htj)]
      constructor
      · rintro ⟨jnat, ⟨hkj, hjlt⟩, h⟩
        exact ⟨⟨jnat, by omega⟩, hkj, h ▸ hgen_eq ⟨jnat, by omega⟩ hkj⟩
      · rintro ⟨j, hkj, h⟩; exact ⟨j.1, ⟨hkj, by omega⟩, h ▸ hgen_eq j hkj⟩
    rw [hstep_mem]; constructor
    · rintro (⟨r, j, hrk, hrj, rfl⟩ | ⟨j, hkj, rfl⟩)
      · exact ⟨r, j, Nat.lt_succ_of_lt hrk, hrj, rfl⟩
      · exact ⟨⟨k, by omega⟩, j, Nat.lt_succ_self k, hkj, rfl⟩
    · rintro ⟨r, j, hrk1, hrj, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrk1) with hrk | hrk
      · exact Or.inl ⟨r, j, hrk, hrj, rfl⟩
      · exact Or.inr ⟨j, hrk ▸ hrj, congrArg (fun u ↦ T.genExp u j) (Fin.ext hrk)⟩

/-- Correctness of `alg1FixedExponents`: iterating `i` over `range(s + 1)` produces the exact
set of generating exponents `{T.genExp r j | r.1 ≤ j.1}`, whose monomial ideal span equals
`T.ideal K` over every `[CommSemiring K]`. -/
theorem mem_alg1FixedExponents_iff {s n : ℕ} (T : Table s n) (α : Fin n →₀ ℕ) :
    α ∈ alg1FixedExponents T ↔ ∃ p : TableGenIdx s n, α = T.genExp p.1.1 p.1.2 := by
  rw [alg1FixedExponents, (alg1Step_invariant T (s + 1) le_rfl).2.2 α]
  exact ⟨fun ⟨r, j, _, hrj, hα⟩ ↦ ⟨⟨(r, j), hrj⟩, hα⟩,
    fun ⟨⟨⟨r, j⟩, hrj⟩, hα⟩ ↦ ⟨r, j, r.2, hrj, hα⟩⟩

theorem span_alg1FixedExponents_eq_ideal {s n : ℕ} (T : Table s n) (K : Type*) [CommSemiring K] :
    Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
      {α : Fin n →₀ ℕ | α ∈ alg1FixedExponents T}) = T.ideal K := by
  rw [T.ideal_eq_span_monomial K]; congr 1; ext f
  simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_alg1FixedExponents_iff T α).mp hα; exact ⟨_, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨α, ⟨p, rfl⟩, rfl⟩; exact ⟨_, (mem_alg1FixedExponents_iff T _).mpr ⟨p, rfl⟩, rfl⟩
end IdealVectorAndAlg1

/-! ### 4. Monomial ideal graph for GNNs (§6, `fig:graph_ex`) -/
section GNNIdealGraph
/-- Ideal graph associated to a finite generating set `B : Finset (σ →₀ ℕ)`: vertices are
generators `m ∈ B`, with an edge between distinct `mᵢ, mⱼ` when `supp(mᵢ) ⊆ supp(mⱼ)` or
`supp(mⱼ) ⊆ supp(mᵢ)`. -/
def monomialSetGraph {σ : Type*} (B : Finset (σ →₀ ℕ)) : SimpleGraph B where
  Adj u v := u ≠ v ∧ (u.1.support ⊆ v.1.support ∨ v.1.support ⊆ u.1.support)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma monomialSetGraph_adj {σ : Type*} (B : Finset (σ →₀ ℕ)) (u v : B) :
    (monomialSetGraph B).Adj u v ↔
      u ≠ v ∧ (u.1.support ⊆ v.1.support ∨ v.1.support ⊆ u.1.support) := by rfl

/-- Generating exponent vectors of `I = (x₀¹⁸, x₁¹⁴, x₂³⁸, x₀¹⁴ x₂³², x₀¹⁴ x₁² x₂²⁶,
x₀¹⁴ x₁⁶)`. -/
noncomputable def figGraphExGens : Finset (Fin 3 →₀ ℕ) :=
  by classical exact
    { Finsupp.single 0 18, Finsupp.single 1 14, Finsupp.single 2 38,
      Finsupp.single 0 14 + Finsupp.single 2 32,
      Finsupp.single 0 14 + Finsupp.single 1 2 + Finsupp.single 2 26,
      Finsupp.single 0 14 + Finsupp.single 1 6 }

/-- The 6 generators in `figGraphExGens` coincide with the generating set of a normal-form
`(2, 3)`-table `[[18, 14, 38], [4, 8, 6], [0, 4, 6]]`. -/
def figGraphExTable : Table 2 3 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 18 | 0, 1 => 14 | 0, 2 => 38
    | 1, 0 => 4  | 1, 1 => 8  | 1, 2 => 6
    | 2, 0 => 0  | 2, 1 => 4  | 2, 2 => 6
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

theorem figGraphExTable_isNormalForm : figGraphExTable.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]
  simp only [Table.diagAlpha_apply, Table.alpha_apply, figGraphExTable, Matrix.of_apply]; decide

private lemma figGraphEx_genExp_11 :
    figGraphExTable.genExp 1 1 = Finsupp.single 0 14 + Finsupp.single 1 6 := by
  ext t; rw [genExp_s2_one]; fin_cases t <;> simp [figGraphExTable]
private lemma figGraphEx_genExp_12 :
    figGraphExTable.genExp 1 2 = Finsupp.single 0 14 + Finsupp.single 2 32 := by
  ext t; rw [genExp_s2_one]; fin_cases t <;> simp [figGraphExTable]
private lemma figGraphEx_genExp_22 : figGraphExTable.genExp 2 2 =
    Finsupp.single 0 14 + Finsupp.single 1 2 + Finsupp.single 2 26 := by
  ext t; rw [genExp_s2_two]; fin_cases t <;> simp [figGraphExTable]

theorem figGraphExTable_ideal (K : Type*) [CommSemiring K] :
    figGraphExTable.ideal K = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      (figGraphExGens : Set (Fin 3 →₀ ℕ))) := by
  refine table_ideal_eq_span_exps figGraphExTable K (figGraphExGens : Set (Fin 3 →₀ ℕ)) ?_ ?_
  · classical
    intro r j hrj
    simp only [Finset.mem_coe, figGraphExGens, Finset.mem_insert, Finset.mem_singleton]
    revert hrj; revert j; revert r
    exact fin3_cases
      (fin3_cases (fun _ ↦ Or.inl (by rw [Table.genExp_zero]; rfl))
        (fun _ ↦ Or.inr (Or.inl (by rw [Table.genExp_zero]; rfl)))
        (fun _ ↦ Or.inr (Or.inr (Or.inl (by rw [Table.genExp_zero]; rfl)))))
      (fin3_cases (fun h ↦ False.elim (by simp at h))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr figGraphEx_genExp_11)))))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl figGraphEx_genExp_12)))))
      (fin3_cases (fun h ↦ False.elim (by simp at h)) (fun h ↦ False.elim (by simp at h))
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl figGraphEx_genExp_22))))))
  · classical
    intro α hα
    simp only [Finset.mem_coe, figGraphExGens, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, 0, by decide, by rw [Table.genExp_zero]; rfl⟩,
      ⟨0, 1, by decide, by rw [Table.genExp_zero]; rfl⟩,
      ⟨0, 2, by decide, by rw [Table.genExp_zero]; rfl⟩,
      ⟨1, 2, by decide, figGraphEx_genExp_12⟩, ⟨2, 2, by decide, figGraphEx_genExp_22⟩,
      ⟨1, 1, by decide, figGraphEx_genExp_11⟩]

/-- Adjacency characterization for the 6 vertices of `figGraphExGens`. -/
theorem figGraphEx_adj_pattern :
    let m0 : Fin 3 →₀ ℕ := Finsupp.single 0 18
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 1 14
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 2 38
    let m02 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 2 32
    let m012 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 1 2 + Finsupp.single 2 26
    let m01 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 1 6
    (monomialSetGraph figGraphExGens).Adj ⟨m0, by classical simp [figGraphExGens, m0]⟩
        ⟨m02, by classical simp [figGraphExGens, m02]⟩ ∧
      (monomialSetGraph figGraphExGens).Adj ⟨m2, by classical simp [figGraphExGens, m2]⟩
        ⟨m02, by classical simp [figGraphExGens, m02]⟩ ∧
      (monomialSetGraph figGraphExGens).Adj ⟨m0, by classical simp [figGraphExGens, m0]⟩
        ⟨m01, by classical simp [figGraphExGens, m01]⟩ ∧
      (monomialSetGraph figGraphExGens).Adj ⟨m1, by classical simp [figGraphExGens, m1]⟩
        ⟨m01, by classical simp [figGraphExGens, m01]⟩ ∧
      (monomialSetGraph figGraphExGens).Adj ⟨m02, by classical simp [figGraphExGens, m02]⟩
        ⟨m012, by classical simp [figGraphExGens, m012]⟩ ∧
      (monomialSetGraph figGraphExGens).Adj ⟨m01, by classical simp [figGraphExGens, m01]⟩
        ⟨m012, by classical simp [figGraphExGens, m012]⟩ ∧
      ¬ (monomialSetGraph figGraphExGens).Adj ⟨m0, by classical simp [figGraphExGens, m0]⟩
        ⟨m1, by classical simp [figGraphExGens, m1]⟩ ∧
      ¬ (monomialSetGraph figGraphExGens).Adj ⟨m01, by classical simp [figGraphExGens, m01]⟩
        ⟨m02, by classical simp [figGraphExGens, m02]⟩ := by
  classical
  intro m0 m1 m2 m02 m012 m01
  have hm0 : m0.support = {0} := by ext t; fin_cases t <;> simp [m0]
  have hm1 : m1.support = {1} := by ext t; fin_cases t <;> simp [m1]
  have hm2 : m2.support = {2} := by ext t; fin_cases t <;> simp [m2]
  have hm02 : m02.support = {0, 2} := by ext t; fin_cases t <;> simp [m02, Finsupp.mem_support_iff]
  have hm01 : m01.support = {0, 1} := by ext t; fin_cases t <;> simp [m01, Finsupp.mem_support_iff]
  have hm012 : m012.support = {0, 1, 2} := by
    ext t; fin_cases t <;> simp [m012, Finsupp.mem_support_iff]
  have hsub {x y : Fin 3 →₀ ℕ} {hx hy} (h1 : x.support ≠ y.support) (h2 : x.support ⊆ y.support) :
      (monomialSetGraph figGraphExGens).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
    ⟨fun heq ↦ h1 (congrArg (fun z : figGraphExGens ↦ z.1.support) heq), Or.inl h2⟩
  refine ⟨hsub (by rw [hm0, hm02]; decide) (by rw [hm0, hm02]; decide),
    hsub (by rw [hm2, hm02]; decide) (by rw [hm2, hm02]; decide),
    hsub (by rw [hm0, hm01]; decide) (by rw [hm0, hm01]; decide),
    hsub (by rw [hm1, hm01]; decide) (by rw [hm1, hm01]; decide),
    hsub (by rw [hm02, hm012]; decide) (by rw [hm02, hm012]; decide),
    hsub (by rw [hm01, hm012]; decide) (by rw [hm01, hm012]; decide),
    fun ⟨_, h⟩ ↦ by rw [hm0, hm1] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hm01, hm02] at h; revert h; decide⟩

/-- Complete adjacency characterization of all 9 edges and 6 non-edges of
`monomialSetGraph figGraphExGens` (`\label{fig:graph_ex}`). -/
theorem figGraphEx_adj_complete :
    let m0 : Fin 3 →₀ ℕ := Finsupp.single 0 18
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 1 14
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 2 38
    let m02 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 2 32
    let m012 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 1 2 + Finsupp.single 2 26
    let m01 : Fin 3 →₀ ℕ := Finsupp.single 0 14 + Finsupp.single 1 6
    let G := monomialSetGraph figGraphExGens
    let v0 : figGraphExGens := ⟨m0, by classical simp [figGraphExGens, m0]⟩
    let v1 : figGraphExGens := ⟨m1, by classical simp [figGraphExGens, m1]⟩
    let v2 : figGraphExGens := ⟨m2, by classical simp [figGraphExGens, m2]⟩
    let v02 : figGraphExGens := ⟨m02, by classical simp [figGraphExGens, m02]⟩
    let v012 : figGraphExGens := ⟨m012, by classical simp [figGraphExGens, m012]⟩
    let v01 : figGraphExGens := ⟨m01, by classical simp [figGraphExGens, m01]⟩
    (G.Adj v2 v02 ∧ G.Adj v2 v012 ∧ G.Adj v0 v02 ∧ G.Adj v02 v012 ∧ G.Adj v0 v012 ∧
      G.Adj v0 v01 ∧ G.Adj v1 v012 ∧ G.Adj v1 v01 ∧ G.Adj v01 v012) ∧
    (¬ G.Adj v0 v1 ∧ ¬ G.Adj v0 v2 ∧ ¬ G.Adj v1 v2 ∧
      ¬ G.Adj v01 v02 ∧ ¬ G.Adj v1 v02 ∧ ¬ G.Adj v2 v01) := by
  classical
  intro m0 m1 m2 m02 m012 m01 G v0 v1 v2 v02 v012 v01
  have hv0 : v0.1.support = {0} := by ext t; fin_cases t <;> simp [v0, m0]
  have hv1 : v1.1.support = {1} := by ext t; fin_cases t <;> simp [v1, m1]
  have hv2 : v2.1.support = {2} := by ext t; fin_cases t <;> simp [v2, m2]
  have hv02 : v02.1.support = {0, 2} := by
    ext t; fin_cases t <;> simp [v02, m02, Finsupp.mem_support_iff]
  have hv01 : v01.1.support = {0, 1} := by
    ext t; fin_cases t <;> simp [v01, m01, Finsupp.mem_support_iff]
  have hv012 : v012.1.support = {0, 1, 2} := by
    ext t; fin_cases t <;> simp [v012, m012, Finsupp.mem_support_iff]
  have hsub {x y : figGraphExGens} (h1 : x.1.support ≠ y.1.support)
      (h2 : x.1.support ⊆ y.1.support) : G.Adj x y :=
    ⟨fun heq ↦ h1 (congrArg (fun z : figGraphExGens ↦ z.1.support) heq), Or.inl h2⟩
  refine ⟨⟨hsub (by rw [hv2, hv02]; decide) (by rw [hv2, hv02]; decide),
    hsub (by rw [hv2, hv012]; decide) (by rw [hv2, hv012]; decide),
    hsub (by rw [hv0, hv02]; decide) (by rw [hv0, hv02]; decide),
    hsub (by rw [hv02, hv012]; decide) (by rw [hv02, hv012]; decide),
    hsub (by rw [hv0, hv012]; decide) (by rw [hv0, hv012]; decide),
    hsub (by rw [hv0, hv01]; decide) (by rw [hv0, hv01]; decide),
    hsub (by rw [hv1, hv012]; decide) (by rw [hv1, hv012]; decide),
    hsub (by rw [hv1, hv01]; decide) (by rw [hv1, hv01]; decide),
    hsub (by rw [hv01, hv012]; decide) (by rw [hv01, hv012]; decide)⟩,
    ⟨fun ⟨_, h⟩ ↦ by rw [hv0, hv1] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hv0, hv2] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hv1, hv2] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hv01, hv02] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hv1, hv02] at h; revert h; decide,
    fun ⟨_, h⟩ ↦ by rw [hv2, hv01] at h; revert h; decide⟩⟩
end GNNIdealGraph
end Papers.arxiv_2109_11417
