module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gerhard Ramharter and Luca Q. Zamboni, "Continuants with equal values, a combinatorial approach",
arXiv:2105.09000 (v1, 2021), https://arxiv.org/abs/2105.09000.
Original paper copyright (c) 2021 Gerhard Ramharter and Luca Q. Zamboni, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Extremal
public import PaperLib.Algebra.ContinuedFractions.Multiplicity
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2105_09000.StirlingAsymptotics

/-!
# Preliminaries, Lacunary Alphabets, and Distinct-Continuant Bounds (`arXiv:2105.09000`)

Combinatorial preliminaries and cardinality bounds for Ramharter and Zamboni (`arXiv:2105.09000`):
tridiagonal and continued-fraction representations of Euler continuants, Perron's splitting
identity and its sharp factor-`2` bound, generalized Fibonacci growth estimates, lacunary alphabets
and equipartitioned words, the factorial-ratio lower bound on Abelian reversal classes, and the
upper bounds on distinct continuant values via Ramharter's maximizing arrangement.

## Main declarations

- **Matrix & continued-fraction representations**: `continuantTridiagMatrix`,
  `continuantTridiagMatrix_def`, `continuantTridiagMatrix_apply`, `continuantTridiagMatrix_det`,
  `continuant_eq_ofSimpList_dens`, `convs_ofSimpList_zero_cons`.
- **Subwords, Perron's formula & sharp factor-`2` bound**: `subword`, `subword_def`,
  `subword_of_lt`, `subword_one_left`, `subword_length_right`, `subword_one_length`,
  `subword_self`, `continuant_subword_one_right_rec`, `perron_continuant_split`,
  `counterexample_ineq1`, `perron_continuant_le_two_mul`, `perron_continuant_eq_two_mul_iff`,
  `perron_continuant_lt_two_mul`.
- **Generalized Fibonacci sequence**: `genFib`, `genFib_def`, `genFib_zero`, `genFib_one`,
  `genFib_add_two`, `genFib_lt_succ_pow`.
- **Lacunary alphabets & equipartitioned words**: `lacunaryFinset`, `lacunaryFinset_def`,
  `mem_lacunaryFinset`, `lacunaryEnum`, `lacunaryEnum_def`, `lacunaryEnum_of_lt`,
  `lacunaryEnum_of_ge`, `strictMono_lacunaryEnum`, `strictMonoOn_lacunaryEnum`,
  `lacunaryEnum_one_le`, `lacunaryEnum_mem_lacunaryFinset`,
  `mem_lacunaryFinset_iff_exists_lacunaryEnum`, `card_lacunaryFinset_eq`, `lacunaryFinset_at_one`,
  `equipartitionWord`, `equipartitionWord_def`, `length_equipartitionWord`, `fullAlphabetWord`,
  `fullAlphabetWord_def`, `length_fullAlphabetWord`, `equipartitionWord_eq_fullAlphabetWord_at_one`,
  `mem_lacunaryFinset_of_mem_equipartitionWord`,
  `mem_lacunaryFinset_of_mem_perm_equipartitionWord`.
- **Abelian-class lower bounds & distinct-continuant upper bounds**:
  `card_abelianRevClass_flatMap_replicate_ge`, `card_abelianRevClass_equipartitionWord_ge`,
  `maxContinuant`, `maxContinuant_def`, `maxContinuant_eq_sup_wordPerms`,
  `exists_mem_abelianRevClass_eq_maxContinuant`, `maxContinuant_flatMap_replicate_eq`,
  `revContinuant_eq_maxContinuant_flatMap_replicate_iff`, `maxContinuant_fullAlphabetWord_eq`,
  `revContinuant_eq_maxContinuant_fullAlphabetWord_iff`,
  `distinctContinuantCount_le_maxContinuant_of_one_le`, `distinctContinuantCount_le_max_continuant`,
  `max_continuant_lacunary_le_full`, `max_continuant_full_lt`, `distinctContinuantCount_lt_ineq4`,
  `distinctContinuantCount_lt_ineq5`.

## Source correspondence

- `main.tex` (lines 53–58, 91–105): regular continued-fraction
  denominator and convergent identity (`continuant_eq_ofSimpList_dens`,
  `convs_ofSimpList_zero_cons`), reversal invariance via `GenContFract.continuant_reverse` and
  `GenContFract.RevClass`, tridiagonal determinant representation (`continuantTridiagMatrix`,
  `continuantTridiagMatrix_det`), and right-end prefix recurrence
  (`continuant_subword_one_right_rec`).
- `main.tex` (lines 106–116, ``): contiguous subwords
  `w_{k, m}` (`subword`), Perron's splitting formula (`perron_continuant_split`), and
  `` (`counterexample_ineq1`, `perron_continuant_le_two_mul`,
  `perron_continuant_eq_two_mul_iff`, `perron_continuant_lt_two_mul`).
- `main.tex` (lines 78–86, 118–152, 165–168, 207–211,
  ``, ``): lacunary alphabet `A` and full specialization `b_1 = t = l = 1`
  (`lacunaryFinset`, `lacunaryEnum`, `card_lacunaryFinset_eq`, `lacunaryFinset_at_one`,
  `equipartitionWord`, `fullAlphabetWord`, `equipartitionWord_eq_fullAlphabetWord_at_one`),
  Ramharter's maximizing arrangement `` (`maxContinuant_flatMap_replicate_eq`,
  `revContinuant_eq_maxContinuant_flatMap_replicate_iff`), and the Abelian reversal-class lower
  bounds (`card_abelianRevClass_flatMap_replicate_ge`, `card_abelianRevClass_equipartitionWord_ge`
  for ``).
- `main.tex` (lines 154–164, 169–205, ``,
  ``, ``): generalized Fibonacci sequence `Q_{r, j}` and growth claim
  (`genFib`, `genFib_lt_succ_pow`), full-alphabet maximizing word ``
  (`maxContinuant_fullAlphabetWord_eq`, `revContinuant_eq_maxContinuant_fullAlphabetWord_iff`),
  monotonicity chain `P(A, p) ≤ W_max(A, p) ≤ W_max(A', p')`
  (`distinctContinuantCount_le_max_continuant`, `max_continuant_lacunary_le_full`), full-alphabet
  upper bound (`max_continuant_full_lt`), `` (`distinctContinuantCount_lt_ineq4`), and
  `` (`distinctContinuantCount_lt_ineq5`).

## Formalization Notes

- **Boundary equality in `` (`main.tex` line 115, `arXiv:2105.09000v1`)**: under the
  standing hypotheses `n ≥ 2`, `w_i ∈ ℕ_{≥ 1}`, and `j ∈ {1, …, n - 1}`, the displayed strict
  inequality `W_{1, n} < 2 W_{1, j} W_{j + 1, n}` is an equality at the single boundary case
  `w = [1, 1]` (`n = 2`, `j = 1`), where `K([1, 1]) = 2 = 2 * K([1]) * K([1])`
  (`counterexample_ineq1`). The non-strict bound `≤` holds unconditionally
  (`perron_continuant_le_two_mul`), equality holds if and only if `w = [1, 1]`
  (`perron_continuant_eq_two_mul_iff`), and strict inequality `<` holds whenever
  `3 ≤ w.length ∨ w ≠ [1, 1]` (`perron_continuant_lt_two_mul`). All downstream estimates in the
  paper (`max_continuant_full_lt`, ``, ``) remain unaffected.
-/

public section

namespace Papers.arxiv_2105_09000

/-! ### 1. Matrix and Continued-Fraction Representations of `K(w)` -/

section Representations

/-- The `n × n` tridiagonal continuant matrix associated to `w : List R` (`n = w.length`), with
main diagonal `w[i]`, subdiagonal `1` at `(j + 1, j)`, and superdiagonal `-1` at `(i, i + 1)`. -/
def continuantTridiagMatrix {R : Type*} [Zero R] [One R] [Neg R] (w : List R) :
    Matrix (Fin w.length) (Fin w.length) R :=
  Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun i ↦ w[i]?.getD 0) (fun _ ↦ -1) w.length

/-- Definitional formula for `continuantTridiagMatrix`. -/
theorem continuantTridiagMatrix_def {R : Type*} [Zero R] [One R] [Neg R] (w : List R) :
    continuantTridiagMatrix w =
      Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun i ↦ w[i]?.getD 0) (fun _ ↦ -1) w.length := by rfl

/-- Entrywise evaluation of `continuantTridiagMatrix w`. -/
@[simp, grind =]
theorem continuantTridiagMatrix_apply {R : Type*} [Zero R] [One R] [Neg R] (w : List R)
    (i j : Fin w.length) :
    continuantTridiagMatrix w i j =
      if (i : ℕ) = j then w[(i : ℕ)]
      else if (i : ℕ) + 1 = j then -1
      else if (i : ℕ) = (j : ℕ) + 1 then 1
      else 0 := by
  rw [continuantTridiagMatrix_def, Matrix.tridiagonalMatrix_apply,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]

/-- Over any commutative ring `R`, the determinant of `continuantTridiagMatrix w` equals the Euler
continuant `GenContFract.continuant w`. -/
theorem continuantTridiagMatrix_det {R : Type*} [CommRing R] (w : List R) :
    (continuantTridiagMatrix w).det = GenContFract.continuant w := by
  rw [← Matrix.det_transpose, continuantTridiagMatrix_def, Matrix.tridiagonalMatrix_transpose,
    ← Matrix.subNegOneTridiag_def, Matrix.det_subNegOneTridiag_one_eq_continuant]
  congr 1; apply List.ext_getElem <;> simp

/-- Over any field `K`, the terminal denominator of the zero-headed finite regular continued
fraction `[0; w]` equals `GenContFract.continuant w`. -/
theorem continuant_eq_ofSimpList_dens {K : Type*} [Field K] (w : List K) :
    (GenContFract.ofSimpList 0 w).dens w.length = GenContFract.continuant w :=
  GenContFract.dens_ofSimpList_length 0 w

/-- Over any field `K`, the terminal convergent of `[0; a :: tl]` equals the ratio of Euler
continuants `K(tl) / K(a :: tl)`. -/
theorem convs_ofSimpList_zero_cons {K : Type*} [Field K] (a : K) (tl : List K) :
    (GenContFract.ofSimpList 0 (a :: tl)).convs (tl.length + 1) =
      GenContFract.continuant tl / GenContFract.continuant (a :: tl) := by
  have hlen : (a :: tl).length = tl.length + 1 := rfl
  rw [GenContFract.conv_eq_num_div_den, ← hlen, GenContFract.nums_ofSimpList_length,
    GenContFract.dens_ofSimpList_length, GenContFract.continuant_cons_cons, zero_mul, zero_add]

end Representations

/-! ### 2. Contiguous Subwords, Perron's Splitting Formula, and Factor-`2` Bounds -/

section SubwordsAndPerron

/-- The `1`-indexed contiguous subword `w_k ⋯ w_m` of `w : List α` for `k ≤ m`, returning `[]`
when `m < k` so that `subword w 1 0` and `subword w (n + 1) n` represent the empty word. -/
def subword {α : Type*} (w : List α) (k m : ℕ) : List α :=
  if k ≤ m then (w.drop (k - 1)).take (m - k + 1) else []
/-- Definitional formula for `subword`. -/
theorem subword_def {α : Type*} (w : List α) (k m : ℕ) :
    subword w k m = if k ≤ m then (w.drop (k - 1)).take (m - k + 1) else [] := by rfl
/-- When `m < k`, `subword w k m` is the empty list `[]`. -/
theorem subword_of_lt {α : Type*} (w : List α) {k m : ℕ} (h : m < k) :
    subword w k m = [] := by simp [subword_def, Nat.not_le_of_gt h]
/-- Every `1`-based prefix subword `subword w 1 m` equals `w.take m` (including at `m = 0`). -/
@[simp, grind =] theorem subword_one_left {α : Type*} (w : List α) (m : ℕ) :
    subword w 1 m = w.take m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [subword_def]
  · have hm1 : 1 ≤ m := hm; simp [subword_def, hm1, Nat.sub_add_cancel hm1]
/-- For `1 ≤ k`, the suffix subword `subword w k w.length` equals `w.drop (k - 1)` (including
`subword w (w.length + 1) w.length = []`). -/
theorem subword_length_right {α : Type*} (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    subword w k w.length = w.drop (k - 1) := by
  by_cases hkl : k ≤ w.length
  · simp only [subword_def, hkl, ↓reduceIte]
    rw [List.take_of_length_le]; rw [List.length_drop]; omega
  · simp only [subword_def, hkl, ↓reduceIte]
    rw [eq_comm, List.drop_eq_nil_iff]; omega
/-- The full subword `subword w 1 w.length` equals `w`. -/
theorem subword_one_length {α : Type*} (w : List α) : subword w 1 w.length = w := by simp
/-- Singleton subword evaluation `subword w k k = [w[k - 1]]` for `1 ≤ k ≤ w.length`. -/
theorem subword_self {α : Type*} (w : List α) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length) :
    subword w k k = [w[k - 1]'(by omega)] := by
  have hlt : k - 1 < w.length := by omega
  simp only [subword_def, le_rfl, ↓reduceIte, Nat.sub_self, zero_add]
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero]

private lemma dropLast_take_eq {α : Type*} (w : List α) {j : ℕ} (hj : j ≤ w.length) :
    (w.take j).dropLast = w.take (j - 1) := by
  rw [List.dropLast_eq_take, List.length_take_of_le hj, List.take_take,
    Nat.min_eq_left (Nat.sub_le j 1)]

/-- Right-end prefix continuant recurrence
`K(w_1 ⋯ w_j) = w_j * K(w_1 ⋯ w_{j-1}) + K(w_1 ⋯ w_{j-2})` for `2 ≤ j ≤ w.length` over any
commutative semiring `R`. -/
theorem continuant_subword_one_right_rec {R : Type*} [CommSemiring R] (w : List R) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j ≤ w.length) :
    GenContFract.continuant (subword w 1 j) =
      w[j - 1]'(by omega) * GenContFract.continuant (subword w 1 (j - 1)) +
        GenContFract.continuant (subword w 1 (j - 2)) := by
  have h1 : j - 2 + 1 = j - 1 := by omega
  have h2 : j - 1 + 1 = j := by omega
  have hlt1 : j - 2 < w.length := by omega
  have hlt2 : j - 1 < w.length := by omega
  have htake1 : w.take (j - 1) = w.take (j - 2) ++ [w[j - 2]] := by
    conv_lhs => rw [← h1]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt1, Option.toList_some]
  have htake2 : w.take j = w.take (j - 2) ++ [w[j - 2], w[j - 1]] := by
    conv_lhs => rw [← h2]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt2, Option.toList_some, htake1,
      List.append_assoc, List.singleton_append]
  rw [subword_one_left, subword_one_left, subword_one_left, htake2,
    GenContFract.continuant_concat_two, ← htake1, mul_comm]

/-- **Perron's continuant splitting formula**: over any semiring `R`, for `1 ≤ j` and
`j + 1 ≤ w.length`, `K(w) = W_{1, j} * W_{j + 1, n} + W_{1, j - 1} * W_{j + 2, n}` where
`n = w.length` and `W_{k, m} = K(subword w k m)`. -/
theorem perron_continuant_split {R : Type*} [Semiring R] {w : List R} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ w.length) :
    GenContFract.continuant w =
      GenContFract.continuant (subword w 1 j) *
          GenContFract.continuant (subword w (j + 1) w.length) +
        GenContFract.continuant (subword w 1 (j - 1)) *
          GenContFract.continuant (subword w (j + 2) w.length) := by
  have hu_ne : w.take j ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have hv_ne : w.drop j ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have hsplit := GenContFract.continuant_append_eq hu_ne hv_ne
  rw [List.take_append_drop, dropLast_take_eq w (Nat.le_of_succ_le hj2), List.tail_drop] at hsplit
  rw [subword_one_left, subword_one_left, subword_length_right w (Nat.le_add_left 1 j),
    subword_length_right w (Nat.le_add_left 1 (j + 1))]
  exact hsplit

/-- **Boundary witness for the Perron factor-`2` inequality**: at `w = [1, 1]` (`w.length = 2`, all
entries `≥ 1`) and `j = 1`, `K(w) = 2 = 2 * K(subword w 1 1) * K(subword w 2 2)`, refuting strict
inequality. -/
theorem counterexample_ineq1 :
    ∃ w : List ℕ, 2 ≤ w.length ∧ (∀ x ∈ w, 1 ≤ x) ∧
      ∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ w.length ∧
        ¬ (GenContFract.continuant w <
            2 * GenContFract.continuant (subword w 1 j) *
              GenContFract.continuant (subword w (j + 1) w.length)) :=
  ⟨[1, 1], by decide, by decide, 1, le_rfl, le_rfl, by simp [subword_def]⟩

/-- **Non-strict Perron factor-`2` bound**: for every `w : List ℕ` with positive entries
(`∀ x ∈ w, 1 ≤ x`) and every split `1 ≤ j`, `j + 1 ≤ w.length`,
`K(w) ≤ 2 * K(subword w 1 j) * K(subword w (j + 1) w.length)`. -/
theorem perron_continuant_le_two_mul {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ w.length) :
    GenContFract.continuant w ≤
      2 * GenContFract.continuant (subword w 1 j) *
        GenContFract.continuant (subword w (j + 1) w.length) := by
  rw [perron_continuant_split hj1 hj2, two_mul, add_mul]
  refine Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _
  · rw [subword_one_left, subword_one_left, ← dropLast_take_eq w (Nat.le_of_succ_le hj2)]
    exact GenContFract.continuant_dropLast_le_continuant fun x hx ↦ hw x (List.take_subset _ _ hx)
  · rw [subword_length_right w (Nat.le_add_left 1 (j + 1)),
      subword_length_right w (Nat.le_add_left 1 j)]
    change GenContFract.continuant (w.drop (j + 1)) ≤ GenContFract.continuant (w.drop j)
    rw [← List.tail_drop]
    exact GenContFract.continuant_tail_le_continuant fun x hx ↦ hw x (List.drop_subset _ _ hx)

private lemma continuant_tail_lt_of_ne_one {v : List ℕ} (hv_ne : v ≠ [])
    (hv : ∀ x ∈ v, 1 ≤ x) (hv1 : v ≠ [1]) :
    GenContFract.continuant v.tail < GenContFract.continuant v := by
  cases v with
  | nil => exact absurd rfl hv_ne
  | cons a v' =>
    cases v' with
    | nil =>
      have := hv a List.mem_cons_self; have : a ≠ 1 := fun h ↦ hv1 (by simp [h])
      simp only [List.tail_cons, GenContFract.continuant_nil, GenContFract.continuant_singleton]
      omega
    | cons b tl =>
      exact GenContFract.continuant_lt_cons (hv a List.mem_cons_self) (List.cons_ne_nil b tl)
        fun x hx ↦ hv x (List.mem_cons_of_mem a hx)

private lemma continuant_dropLast_lt_of_ne_one {u : List ℕ} (hu_ne : u ≠ [])
    (hu : ∀ x ∈ u, 1 ≤ x) (hu1 : u ≠ [1]) :
    GenContFract.continuant u.dropLast < GenContFract.continuant u := by
  rcases u.eq_nil_or_concat with rfl | ⟨u', z, rfl⟩
  · exact absurd rfl hu_ne
  · rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil z []),
      List.dropLast_singleton, List.append_nil, ← GenContFract.continuant_reverse u',
      ← GenContFract.continuant_reverse (u' ++ [z]), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    refine continuant_tail_lt_of_ne_one (List.cons_ne_nil z u'.reverse) (fun x hx ↦ ?_)
      fun h ↦ hu1 (by simpa [List.concat_eq_append] using congrArg List.reverse h)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu x (by simp [List.concat_eq_append])
    · exact hu x (by simp [List.concat_eq_append, List.mem_reverse.mp hx'])

private lemma perron_continuant_lt_of_ne_pair_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ w.length) (hw_ne : w ≠ [1, 1]) :
    GenContFract.continuant w <
      2 * GenContFract.continuant (subword w 1 j) *
        GenContFract.continuant (subword w (j + 1) w.length) := by
  rw [perron_continuant_split hj1 hj2, two_mul, add_mul]
  refine Nat.add_lt_add_left ?_ _
  let u := w.take j; let v := w.drop j
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by dsimp [u]; rw [List.length_take]; omega)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by dsimp [v]; rw [List.length_drop]; omega)
  have hu_pos : ∀ x ∈ u, 1 ≤ x := fun x hx ↦ hw x (List.take_subset _ _ hx)
  have hv_pos : ∀ x ∈ v, 1 ≤ x := fun x hx ↦ hw x (List.drop_subset _ _ hx)
  rw [subword_one_left, subword_one_left, ← dropLast_take_eq w (Nat.le_of_succ_le hj2),
    subword_length_right w (Nat.le_add_left 1 j),
    subword_length_right w (Nat.le_add_left 1 (j + 1))]
  change GenContFract.continuant u.dropLast * GenContFract.continuant (w.drop (j + 1)) <
    GenContFract.continuant u * GenContFract.continuant v
  rw [← List.tail_drop (l := w) (i := j)]
  change GenContFract.continuant u.dropLast * GenContFract.continuant v.tail <
    GenContFract.continuant u * GenContFract.continuant v
  have hnot_both : ¬ (u = [1] ∧ v = [1]) := fun ⟨hu1, hv1⟩ ↦ hw_ne <| by
    rw [← List.take_append_drop j w]; change u ++ v = [1, 1]; rw [hu1, hv1]; rfl
  by_cases hu1 : u = [1]
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (GenContFract.continuant_dropLast_le_continuant hu_pos))
      (Nat.mul_lt_mul_of_pos_left
        (continuant_tail_lt_of_ne_one hv_ne hv_pos fun hv1 ↦ hnot_both ⟨hu1, hv1⟩)
        (GenContFract.continuant_pos hu_pos))
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (GenContFract.continuant_tail_le_continuant hv_pos))
      (Nat.mul_lt_mul_of_pos_right (continuant_dropLast_lt_of_ne_one hu_ne hu_pos hu1)
        (GenContFract.continuant_pos hv_pos))

/-- **Exact boundary characterization for the Perron factor-`2` bound**: under `∀ x ∈ w, 1 ≤ x`,
`1 ≤ j`, and `j + 1 ≤ w.length`, equality `K(w) = 2 * W_{1, j} * W_{j + 1, n}` holds iff
`w = [1, 1]`. -/
theorem perron_continuant_eq_two_mul_iff {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ w.length) :
    GenContFract.continuant w =
        2 * GenContFract.continuant (subword w 1 j) *
          GenContFract.continuant (subword w (j + 1) w.length) ↔
      w = [1, 1] := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne; exact (perron_continuant_lt_of_ne_pair_one hw hj1 hj2 hne).ne heq
  · rintro rfl; obtain rfl : j = 1 := by simp at hj2; omega
    simp [subword_def]

/-- **Sharp strict Perron factor-`2` bound**: for `∀ x ∈ w, 1 ≤ x`, `1 ≤ j`, `j + 1 ≤ w.length`,
and `3 ≤ w.length ∨ w ≠ [1, 1]`,
`K(w) < 2 * K(subword w 1 j) * K(subword w (j + 1) w.length)`. -/
theorem perron_continuant_lt_two_mul {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ w.length) (hstrict : 3 ≤ w.length ∨ w ≠ [1, 1]) :
    GenContFract.continuant w <
      2 * GenContFract.continuant (subword w 1 j) *
        GenContFract.continuant (subword w (j + 1) w.length) :=
  perron_continuant_lt_of_ne_pair_one hw hj1 hj2
    (hstrict.elim (fun hlen heq ↦ by simp [heq] at hlen) id)

end SubwordsAndPerron

/-! ### 3. Generalized Fibonacci Sequence and Growth Claim -/

section GenFib

/-- The `r`-th generalized Fibonacci sequence `Q_{r, j} = K(r^j)` (`j`-fold constant-digit Euler
continuant). -/
def genFib (r j : ℕ) : ℕ := GenContFract.continuant (List.replicate j r)
/-- Definitional formula for `genFib`. -/
theorem genFib_def (r j : ℕ) : genFib r j = GenContFract.continuant (List.replicate j r) := by rfl
/-- Initial value `Q_{r, 0} = 1`. -/
@[simp, grind =] theorem genFib_zero (r : ℕ) : genFib r 0 = 1 := by simp [genFib_def]
/-- Initial value `Q_{r, 1} = r`. -/
@[simp, grind =] theorem genFib_one (r : ℕ) : genFib r 1 = r := by simp [genFib_def]
/-- Two-step linear recurrence `Q_{r, k + 2} = r * Q_{r, k + 1} + Q_{r, k}`. -/
@[simp, grind =] theorem genFib_add_two (r k : ℕ) :
    genFib r (k + 2) = r * genFib r (k + 1) + genFib r k := by
  simp [genFib_def, List.replicate_succ]

private lemma genFib_lt_succ_pow_succ {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    genFib r k < (r + 1) ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp; omega
  | one => rw [genFib_one, sq]; nlinarith
  | more m ih0 ih1 =>
    rw [genFib_add_two]
    calc r * genFib r (m + 1) + genFib r m
        < r * (r + 1) ^ (m + 2) + (r + 1) ^ (m + 1) :=
          Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left r ih1.le) ih0
      _ = (r + 1) ^ (m + 1) * (r * (r + 1) + 1) := by rw [pow_succ]; ring
      _ < (r + 1) ^ (m + 1) * (r + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (by rw [sq]; nlinarith) (by positivity)
      _ = (r + 1) ^ (m + 2 + 1) := by rw [← pow_add]

/-- **Generalized Fibonacci growth bound**: for every `1 ≤ r` and `1 ≤ j`,
`Q_{r, j - 1} < (r + 1) ^ j`. -/
theorem genFib_lt_succ_pow {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    genFib r (j - 1) < (r + 1) ^ j := by
  simpa [Nat.sub_add_cancel hj] using genFib_lt_succ_pow_succ hr (j - 1)

end GenFib

/-! ### 4. Lacunary Alphabets, Equipartitioned Words, `N(A, p)`, `W_max`, and `P(A, p)` -/

section LacunaryAndBounds

/-- The lacunary alphabet `{b_0, …, b_{t - 1}} ∪ {l + 1, …, s} ⊆ ℕ` as a `Finset ℕ`. -/
def lacunaryFinset {t : ℕ} (b : Fin t → ℕ) (l s : ℕ) : Finset ℕ :=
  Finset.univ.image b ∪ Finset.Icc (l + 1) s
/-- Definitional formula for `lacunaryFinset`. -/
theorem lacunaryFinset_def {t : ℕ} (b : Fin t → ℕ) (l s : ℕ) :
    lacunaryFinset b l s = Finset.univ.image b ∪ Finset.Icc (l + 1) s := by rfl
/-- Membership characterization for `lacunaryFinset b l s`. -/
@[simp, grind =] theorem mem_lacunaryFinset {t : ℕ} {b : Fin t → ℕ} {l s x : ℕ} :
    x ∈ lacunaryFinset b l s ↔ (∃ i : Fin t, b i = x) ∨ (l + 1 ≤ x ∧ x ≤ s) := by
  simp [lacunaryFinset_def]

/-- Order-preserving enumeration of the lacunary digits: `b i` for `i < t` and `l + 1 + (i - t)`
for `t ≤ i`. -/
def lacunaryEnum {t : ℕ} (b : Fin t → ℕ) (l : ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < t then b ⟨i, h⟩ else l + 1 + (i - t)
/-- Definitional formula for `lacunaryEnum`. -/
theorem lacunaryEnum_def {t : ℕ} (b : Fin t → ℕ) (l i : ℕ) :
    lacunaryEnum b l i = if h : i < t then b ⟨i, h⟩ else l + 1 + (i - t) := by rfl
/-- Evaluation of `lacunaryEnum b l i` in the initial prefix `i < t`. -/
theorem lacunaryEnum_of_lt {t : ℕ} (b : Fin t → ℕ) (l : ℕ) {i : ℕ} (hi : i < t) :
    lacunaryEnum b l i = b ⟨i, hi⟩ := by rw [lacunaryEnum_def, dite_eq_left hi]
/-- Evaluation of `lacunaryEnum b l i` in the contiguous tail `t ≤ i`. -/
theorem lacunaryEnum_of_ge {t : ℕ} (b : Fin t → ℕ) (l : ℕ) {i : ℕ} (hi : t ≤ i) :
    lacunaryEnum b l i = l + 1 + (i - t) := by
  rw [lacunaryEnum_def, dite_eq_right (Nat.not_lt.mpr hi)]

/-- When `b` is strictly increasing and bounded above by `l`, `lacunaryEnum b l` is strictly
increasing on all of `ℕ`. -/
theorem strictMono_lacunaryEnum {t : ℕ} {b : Fin t → ℕ} {l : ℕ}
    (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) :
    StrictMono (lacunaryEnum b l) := by
  intro i j hij
  by_cases hjt : j < t
  · have hit : i < t := hij.trans hjt
    rw [lacunaryEnum_of_lt b l hit, lacunaryEnum_of_lt b l hjt]
    exact hb_mono (Fin.mk_lt_mk.mpr hij)
  · rw [lacunaryEnum_of_ge b l (Nat.le_of_not_lt hjt)]
    by_cases hit : i < t
    · rw [lacunaryEnum_of_lt b l hit]; have := hb_le ⟨i, hit⟩; omega
    · rw [lacunaryEnum_of_ge b l (Nat.le_of_not_lt hit)]; omega

/-- Restriction of `strictMono_lacunaryEnum` to any initial segment `Set.Iio d`. -/
theorem strictMonoOn_lacunaryEnum {t : ℕ} {b : Fin t → ℕ} {l : ℕ}
    (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) (d : ℕ) :
    StrictMonoOn (lacunaryEnum b l) (Set.Iio d) :=
  (strictMono_lacunaryEnum hb_mono hb_le).strictMonoOn (Set.Iio d)

/-- If every `b j` is at least `1`, then every value of `lacunaryEnum b l` is at least `1`. -/
theorem lacunaryEnum_one_le {t : ℕ} {b : Fin t → ℕ} (hb_pos : ∀ j, 1 ≤ b j) (l i : ℕ) :
    1 ≤ lacunaryEnum b l i := by
  rw [lacunaryEnum_def]; split_ifs with hi
  · exact hb_pos ⟨i, hi⟩
  · omega

/-- Every indexed digit `lacunaryEnum b l i` with `i < s - l + t` belongs to `lacunaryFinset b l s`.
-/
theorem lacunaryEnum_mem_lacunaryFinset {t : ℕ} {b : Fin t → ℕ} {l s i : ℕ}
    (hi : i < s - l + t) :
    lacunaryEnum b l i ∈ lacunaryFinset b l s := by
  rw [mem_lacunaryFinset, lacunaryEnum_def]; split_ifs with hit
  · exact Or.inl ⟨⟨i, hit⟩, rfl⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Exact characterization: `x ∈ lacunaryFinset b l s` iff `x = lacunaryEnum b l i` for some
`i < s - l + t`. -/
theorem mem_lacunaryFinset_iff_exists_lacunaryEnum {t : ℕ} {b : Fin t → ℕ} {l s x : ℕ} :
    x ∈ lacunaryFinset b l s ↔ ∃ i < s - l + t, lacunaryEnum b l i = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hi, h⟩ ↦ h ▸ lacunaryEnum_mem_lacunaryFinset hi⟩
  rcases mem_lacunaryFinset.mp hx with ⟨j, rfl⟩ | ⟨hlx, hxs⟩
  · exact ⟨j.1, by omega, lacunaryEnum_of_lt b l j.isLt⟩
  · refine ⟨t + (x - (l + 1)), by omega, ?_⟩
    rw [lacunaryEnum_of_ge b l (Nat.le_add_right _ _)]; omega

/-- When `b` is strictly monotone and `∀ i, b i ≤ l`, `lacunaryFinset b l s` has exact cardinality
`s - l + t` (matching `(s - l) + t` when `l ≤ s`, and `t` when `s ≤ l`). -/
theorem card_lacunaryFinset_eq {t : ℕ} {b : Fin t → ℕ} {l s : ℕ}
    (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) :
    (lacunaryFinset b l s).card = s - l + t := by
  have heq : lacunaryFinset b l s = (Finset.range (s - l + t)).image (lacunaryEnum b l) := by
    ext x; rw [Finset.mem_image, mem_lacunaryFinset_iff_exists_lacunaryEnum]
    simp only [Finset.mem_range]
  rw [heq, Finset.card_image_of_injective _ (strictMono_lacunaryEnum hb_mono hb_le).injective,
    Finset.card_range]

/-- Choosing `t = 1`, `l = 1`, and `b = fun _ ↦ 1` yields the full alphabet `{1, …, s}` whenever
`1 ≤ s`. -/
theorem lacunaryFinset_at_one {s : ℕ} (hs : 1 ≤ s) :
    lacunaryFinset (fun _ : Fin 1 ↦ 1) 1 s = Finset.Icc 1 s := by
  ext x; simp only [mem_lacunaryFinset, Finset.mem_Icc]
  refine ⟨?_, fun ⟨h1, hxs⟩ ↦ ?_⟩
  · rintro (⟨_, rfl⟩ | ⟨h2, hxs⟩) <;> [exact ⟨le_rfl, hs⟩; omega]
  · rcases eq_or_lt_of_le h1 with rfl | hgt <;> [exact Or.inl ⟨0, rfl⟩; exact Or.inr ⟨hgt, hxs⟩]

/-- The equipartitioned word `b_1^m ⋯ b_t^m (l + 1)^m ⋯ s^m` over `lacunaryFinset b l s` with
uniform Parikh multiplicity `m` on each of the `s - l + t` digits. -/
def equipartitionWord {t : ℕ} (b : Fin t → ℕ) (l s m : ℕ) : List ℕ :=
  (List.finRange (s - l + t)).flatMap fun i : Fin (s - l + t) ↦
    List.replicate m (lacunaryEnum b l i.1)
/-- Definitional formula for `equipartitionWord`. -/
theorem equipartitionWord_def {t : ℕ} (b : Fin t → ℕ) (l s m : ℕ) :
    equipartitionWord b l s m =
      (List.finRange (s - l + t)).flatMap fun i : Fin (s - l + t) ↦
        List.replicate m (lacunaryEnum b l i.1) := by rfl
/-- Length of `equipartitionWord b l s m` is `(s - l + t) * m`. -/
@[simp, grind =] theorem length_equipartitionWord {t : ℕ} (b : Fin t → ℕ) (l s m : ℕ) :
    (equipartitionWord b l s m).length = (s - l + t) * m := by simp [equipartitionWord_def]

/-- The equipartitioned word `1^m 2^m ⋯ s^m` over the full `s`-digit alphabet `{1, …, s}`. -/
def fullAlphabetWord (s m : ℕ) : List ℕ :=
  (List.finRange s).flatMap fun i : Fin s ↦ List.replicate m (i.1 + 1)
/-- Definitional formula for `fullAlphabetWord`. -/
theorem fullAlphabetWord_def (s m : ℕ) :
    fullAlphabetWord s m =
      (List.finRange s).flatMap fun i : Fin s ↦ List.replicate m (i.1 + 1) := by rfl
/-- Length of `fullAlphabetWord s m` is `s * m`. -/
@[simp, grind =] theorem length_fullAlphabetWord (s m : ℕ) :
    (fullAlphabetWord s m).length = s * m := by simp [fullAlphabetWord_def]

private lemma ramharterMaxWord_perm_finRange {d : ℕ} {a p : ℕ → ℕ}
    (hp : ∀ i, 0 < i → i < d → 1 ≤ p i) :
    (GenContFract.ramharterMaxWord d a p).Perm
      ((List.finRange d).flatMap fun i : Fin d ↦ List.replicate (p i.1) (a i.1)) := by
  have h := GenContFract.ramharterMaxWord_perm (s := d) (a := a) (p := p) hp
  have heq : ((do let x ← List.finRange d; pure (x : ℕ)).flatMap
      fun i ↦ List.replicate (p i) (a i)) =
      ((List.finRange d).flatMap fun i : Fin d ↦ List.replicate (p i.1) (a i.1)) := by
    change ((List.finRange d).flatMap (fun x : Fin d ↦ [x.1])).flatMap _ = _
    rw [List.flatMap_assoc]; simp
  rwa [heq] at h

/-- At `t = 1`, `l = 1`, `b = fun _ ↦ 1`, and `1 ≤ s`, `equipartitionWord` coincides as a list with
`fullAlphabetWord s m`. -/
theorem equipartitionWord_eq_fullAlphabetWord_at_one {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    equipartitionWord (fun _ : Fin 1 ↦ 1) 1 s m = fullAlphabetWord s m := by
  rcases s with _ | s'
  · omega
  · rw [equipartitionWord_def, fullAlphabetWord_def]
    refine List.flatMap_congr fun i _ ↦ ?_
    have henum : lacunaryEnum (fun _ : Fin 1 ↦ 1) 1 i.1 = i.1 + 1 := by
      rw [lacunaryEnum_def]; split_ifs with hi <;> omega
    rw [henum]

/-- Every letter occurring in `equipartitionWord b l s m` belongs to `lacunaryFinset b l s`. -/
theorem mem_lacunaryFinset_of_mem_equipartitionWord {t : ℕ} {b : Fin t → ℕ} {l s m x : ℕ}
    (hx : x ∈ equipartitionWord b l s m) :
    x ∈ lacunaryFinset b l s := by
  rw [equipartitionWord_def, List.mem_flatMap] at hx
  obtain ⟨i, _, hxi⟩ := hx
  exact (List.mem_replicate.mp hxi).2 ▸ lacunaryEnum_mem_lacunaryFinset i.isLt

/-- Every permutation `v ∈ GenContFract.wordPerms (equipartitionWord b l s m)` is a word over
`lacunaryFinset b l s`. -/
theorem mem_lacunaryFinset_of_mem_perm_equipartitionWord {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    {v : List ℕ} (hv : v ∈ GenContFract.wordPerms (equipartitionWord b l s m)) :
    ∀ x ∈ v, x ∈ lacunaryFinset b l s := fun _ hx ↦
  mem_lacunaryFinset_of_mem_equipartitionWord ((GenContFract.mem_wordPerms.mp hv).subset hx)

/-- **General Abelian reversal-class lower bound**: for any `d` pairwise distinct digits `a i` with
multiplicities `p i` (`n = ∑ i, p i`), `n! / (2 * ∏ i, (p i)!) ≤ |abelianRevClass w|`. -/
theorem card_abelianRevClass_flatMap_replicate_ge {α : Type*} [DecidableEq α] {d : ℕ}
    {a : Fin d → α} (ha : Function.Injective a) (p : Fin d → ℕ) :
    ((∑ i, p i).factorial : ℝ) / (2 * ∏ i, ((p i).factorial : ℝ)) ≤
      ((GenContFract.abelianRevClass
        ((List.finRange d).flatMap fun i ↦ List.replicate (p i) (a i))).card : ℝ) := by
  let w := (List.finRange d).flatMap fun i ↦ List.replicate (p i) (a i)
  have htwo : ((GenContFract.wordPerms w).card : ℝ) ≤
      2 * ((GenContFract.abelianRevClass w).card : ℝ) := by
    exact_mod_cast GenContFract.card_wordPerms_le_two_mul_card_abelianRevClass w
  have hreal := GenContFract.card_wordPerms_flatMap_replicate_real ha p
  rw [mul_comm (2 : ℝ), ← div_div, ← hreal]; linarith

/-- **Lacunary Abelian reversal-class lower bound**: when `b` is strictly monotone and
`∀ i, b i ≤ l`,
`(((s - l + t) * m)!) / (2 * (m!) ^ (s - l + t)) ≤ |abelianRevClass (equipartitionWord b l s m)|`.
-/
theorem card_abelianRevClass_equipartitionWord_ge {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) :
    (((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t))) ≤
      ((GenContFract.abelianRevClass (equipartitionWord b l s m)).card : ℝ) := by
  have hinj : Function.Injective (fun i : Fin (s - l + t) ↦ lacunaryEnum b l i.1) :=
    (strictMono_lacunaryEnum hb_mono hb_le).injective.comp Fin.val_injective
  simpa [equipartitionWord_def] using card_abelianRevClass_flatMap_replicate_ge hinj (fun _ ↦ m)

/-- Maximum Euler continuant `W_max(w)` attained across the Abelian reversal class
`GenContFract.abelianRevClass w`. -/
def maxContinuant (w : List ℕ) : ℕ :=
  (GenContFract.abelianRevClass w).sup GenContFract.revContinuant
/-- Definitional formula for `maxContinuant`. -/
theorem maxContinuant_def (w : List ℕ) :
    maxContinuant w = (GenContFract.abelianRevClass w).sup GenContFract.revContinuant := by rfl
/-- `maxContinuant w` coincides with the maximum of `GenContFract.continuant` over `wordPerms w`. -/
theorem maxContinuant_eq_sup_wordPerms (w : List ℕ) :
    maxContinuant w = (GenContFract.wordPerms w).sup GenContFract.continuant := by
  rw [maxContinuant_def, GenContFract.abelianRevClass_def, Finset.sup_image]
  exact Finset.sup_congr rfl fun v _ ↦ GenContFract.revContinuant_revMk v

/-- Attainment witness: `maxContinuant w` is attained by an element of `abelianRevClass w`
(non-vacuity guard ensuring the `Finset.sup` is never taken over an empty set). -/
theorem exists_mem_abelianRevClass_eq_maxContinuant (w : List ℕ) :
    ∃ x ∈ GenContFract.abelianRevClass w, GenContFract.revContinuant x = maxContinuant w := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup _
    ⟨GenContFract.revMk w,
      GenContFract.revMk_mem_abelianRevClass_iff.mpr (GenContFract.self_mem_wordPerms w)⟩
    GenContFract.revContinuant
  exact ⟨x, hx, heq.symm⟩

/-- **Ramharter's maximum value formula**: for `1 ≤ d`, strictly increasing positive digits
`a 0 < ⋯ < a (d - 1)`, and multiplicities `p 0, …, p (d - 1) ≥ 1`, `maxContinuant` on the
digit-block word equals `K(ramharterMaxWord d a p)`. -/
theorem maxContinuant_flatMap_replicate_eq {d : ℕ} (hd : 1 ≤ d) {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio d)) (ha_pos : ∀ i < d, 1 ≤ a i) (hp : ∀ i < d, 1 ≤ p i) :
    maxContinuant ((List.finRange d).flatMap fun i : Fin d ↦ List.replicate (p i.1) (a i.1)) =
      GenContFract.continuant (GenContFract.ramharterMaxWord d a p) := by
  have hw_perm := ramharterMaxWord_perm_finRange (d := d) (a := a) (p := p) fun i _ hi ↦ hp i hi
  rw [maxContinuant_eq_sup_wordPerms]
  refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) ?_
  · exact GenContFract.continuant_le_continuant_ramharterMaxWord hd ha_mono ha_pos hp
      ((GenContFract.mem_wordPerms.mp hv).trans hw_perm.symm)
  · exact Finset.le_sup (f := GenContFract.continuant) (GenContFract.mem_wordPerms.mpr hw_perm)

/-- **Uniqueness up to reversal of Ramharter's maximizing arrangement**: in `abelianRevClass w`,
`revContinuant x = maxContinuant w` iff `x = revMk (ramharterMaxWord d a p)`. -/
theorem revContinuant_eq_maxContinuant_flatMap_replicate_iff {d : ℕ} (hd : 1 ≤ d) {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio d)) (ha_pos : ∀ i < d, 1 ≤ a i) (hp : ∀ i < d, 1 ≤ p i)
    {x : GenContFract.RevClass ℕ}
    (hx : x ∈ GenContFract.abelianRevClass
      ((List.finRange d).flatMap fun i : Fin d ↦ List.replicate (p i.1) (a i.1))) :
    GenContFract.revContinuant x =
        maxContinuant ((List.finRange d).flatMap fun i : Fin d ↦ List.replicate (p i.1) (a i.1)) ↔
      x = GenContFract.revMk (GenContFract.ramharterMaxWord d a p) := by
  rw [maxContinuant_flatMap_replicate_eq hd ha_mono ha_pos hp]
  obtain ⟨v, hv, rfl⟩ := GenContFract.mem_abelianRevClass.mp hx
  have hw_perm := ramharterMaxWord_perm_finRange (d := d) (a := a) (p := p) fun i _ hi ↦ hp i hi
  rw [GenContFract.revContinuant_revMk, GenContFract.revMk_eq_iff]
  refine ⟨GenContFract.eq_ramharterMaxWord_or_reverse_of_continuant_eq hd ha_mono ha_pos hp
    ((GenContFract.mem_wordPerms.mp hv).trans hw_perm.symm), ?_⟩
  rintro (rfl | rfl) <;> [rfl; exact GenContFract.continuant_reverse _]

/-- **Full-alphabet maximizing value**: for `1 ≤ s` and `1 ≤ m`,
`maxContinuant (fullAlphabetWord s m) = K(ramharterMaxWord s (· + 1) (fun _ ↦ m))`. -/
theorem maxContinuant_fullAlphabetWord_eq {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    maxContinuant (fullAlphabetWord s m) =
      GenContFract.continuant (GenContFract.ramharterMaxWord s (· + 1) (fun _ ↦ m)) :=
  maxContinuant_flatMap_replicate_eq hs (fun _ _ _ _ h ↦ Nat.add_lt_add_right h 1)
    (fun i _ ↦ Nat.le_add_left 1 i) (fun _ _ ↦ hm)

/-- **Uniqueness up to reversal on the full alphabet**: for `1 ≤ s` and `1 ≤ m`,
`revMk (ramharterMaxWord s (· + 1) (fun _ ↦ m))` is the unique element of
`abelianRevClass (fullAlphabetWord s m)` attaining `maxContinuant (fullAlphabetWord s m)`. -/
theorem revContinuant_eq_maxContinuant_fullAlphabetWord_iff {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    {x : GenContFract.RevClass ℕ}
    (hx : x ∈ GenContFract.abelianRevClass (fullAlphabetWord s m)) :
    GenContFract.revContinuant x = maxContinuant (fullAlphabetWord s m) ↔
      x = GenContFract.revMk (GenContFract.ramharterMaxWord s (· + 1) (fun _ ↦ m)) :=
  revContinuant_eq_maxContinuant_flatMap_replicate_iff hs
    (fun _ _ _ _ h ↦ Nat.add_lt_add_right h 1) (fun i _ ↦ Nat.le_add_left 1 i) (fun _ _ ↦ hm) hx

/-- For any word `w : List ℕ` with positive entries (`∀ x ∈ w, 1 ≤ x`), the number of distinct
continuant values in `abelianRevClass w` is at most `maxContinuant w`. -/
theorem distinctContinuantCount_le_maxContinuant_of_one_le {w : List ℕ}
    (hw : ∀ x ∈ w, 1 ≤ x) :
    GenContFract.distinctContinuantCount w ≤ maxContinuant w := by
  have hsub : (GenContFract.abelianRevClass w).image GenContFract.revContinuant ⊆
      Finset.Icc 1 (maxContinuant w) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, hv, rfl⟩ := GenContFract.mem_abelianRevClass.mp hx
    rw [Finset.mem_Icc, GenContFract.revContinuant_revMk, maxContinuant_eq_sup_wordPerms]
    exact ⟨GenContFract.one_le_continuant fun y hy ↦
      hw y ((GenContFract.mem_wordPerms.mp hv).subset hy), Finset.le_sup hv⟩
  rw [GenContFract.distinctContinuantCount_def]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Distinct-continuant bound `P(A, p) ≤ W_max(A, p)`**: for any positive prefix `∀ i, 1 ≤ b i`,
`distinctContinuantCount (equipartitionWord b l s m) ≤ maxContinuant (equipartitionWord b l s m)`.
-/
theorem distinctContinuantCount_le_max_continuant {t : ℕ} {b : Fin t → ℕ} (l s m : ℕ)
    (hb_pos : ∀ i, 1 ≤ b i) :
    GenContFract.distinctContinuantCount (equipartitionWord b l s m) ≤
      maxContinuant (equipartitionWord b l s m) := by
  refine distinctContinuantCount_le_maxContinuant_of_one_le fun x hx ↦ ?_
  rw [equipartitionWord_def, List.mem_flatMap] at hx
  obtain ⟨i, _, hxi⟩ := hx
  exact (List.mem_replicate.mp hxi).2 ▸ lacunaryEnum_one_le hb_pos l i.1

private lemma count_flatMap_replicate_le {d : ℕ} {a : Fin d → ℕ} (ha : Function.Injective a)
    (m x : ℕ) :
    ∀ {L : List (Fin d)}, L.Nodup →
      (L.flatMap fun i ↦ List.replicate m (a i)).count x ≤ m
  | [], _ => Nat.zero_le m
  | i :: tl, hnd => by
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.count_append]
    by_cases hax : a i = x
    · subst hax
      have hc0 : (tl.flatMap fun j ↦ List.replicate m (a j)).count (a i) = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨j, hj, hmem⟩; exact hnd.1 (ha (List.mem_replicate.mp hmem).2.symm ▸ hj)
      simp [hc0]
    · simp [List.count_replicate, hax, count_flatMap_replicate_le ha m x hnd.2]

/-- **Sub-alphabet monotonicity `W_max(A, p) ≤ W_max(A', p')`**: when `b` is strictly monotone,
`1 ≤ b i ≤ l ≤ s`, and `1 ≤ m`, `maxContinuant` over the lacunary equipartitioned word is at most
`maxContinuant (fullAlphabetWord s m)`. -/
theorem max_continuant_lacunary_le_full {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l)
    (hls : l ≤ s) (hm : 1 ≤ m) :
    maxContinuant (equipartitionWord b l s m) ≤ maxContinuant (fullAlphabetWord s m) := by
  rw [maxContinuant_eq_sup_wordPerms, maxContinuant_eq_sup_wordPerms]
  refine Finset.sup_le fun v hv ↦ ?_
  have hperm : v.Perm (equipartitionWord b l s m) := GenContFract.mem_wordPerms.mp hv
  have hinj : Function.Injective (fun i : Fin (s - l + t) ↦ lacunaryEnum b l i.1) :=
    (strictMono_lacunaryEnum hb_mono hb_le).injective.comp Fin.val_injective
  have hv_mem : ∀ x ∈ v, ∃ i < s, i + 1 = x := fun x hx ↦ by
    rcases mem_lacunaryFinset.mp (mem_lacunaryFinset_of_mem_perm_equipartitionWord hv x hx) with
      ⟨j, rfl⟩ | ⟨hlx, hxs⟩
    · have := hb_pos j; have := (hb_le j).trans hls; exact ⟨b j - 1, by omega, by omega⟩
    · exact ⟨x - 1, by omega, by omega⟩
  have hv_cnt : ∀ i < s, v.count (i + 1) ≤ m := fun i _ ↦ by
    rw [hperm.count_eq, equipartitionWord_def]
    exact count_flatMap_replicate_le hinj m (i + 1) (List.nodup_finRange _)
  have hram := GenContFract.continuant_le_ramharterMaxWord_of_count_le (s := s)
    (a := (· + 1)) (p := fun _ ↦ m) (fun _ _ _ _ h ↦ Nat.add_lt_add_right h 1)
    (fun i _ ↦ Nat.le_add_left 1 i) (fun _ _ ↦ hm) hv_mem hv_cnt
  have hram_mem : GenContFract.ramharterMaxWord s (· + 1) (fun _ ↦ m) ∈
      GenContFract.wordPerms (fullAlphabetWord s m) :=
    GenContFract.mem_wordPerms.mpr
      (ramharterMaxWord_perm_finRange (d := s) (a := (· + 1)) (p := fun _ ↦ m) fun _ _ _ ↦ hm)
  exact hram.trans (Finset.le_sup (f := GenContFract.continuant) hram_mem)

private lemma prod_range_add_two_eq_factorial_succ :
    ∀ s : ℕ, ∏ i ∈ Finset.range s, (i + 2) = (s + 1).factorial
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, prod_range_add_two_eq_factorial_succ k,
      Nat.factorial_succ (k + 1), mul_comm]

private lemma prod_genFib_lt_factorial_succ_pow {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∏ i ∈ Finset.range s, genFib (i + 1) (m - 1) < (s + 1).factorial ^ m := by
  rw [← prod_range_add_two_eq_factorial_succ s, ← Finset.prod_pow]
  induction s, hs using Nat.le_induction with
  | base => simpa using genFib_lt_succ_pow le_rfl hm
  | succ k _ ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact Nat.mul_lt_mul'' ih (genFib_lt_succ_pow (Nat.le_add_left 1 k) hm)

/-- **Full-alphabet maximum continuant bound**: for `1 ≤ s` and `1 ≤ m`,
`maxContinuant (fullAlphabetWord s m) < 2 ^ (2 * s) * s! * ((s + 1)!) ^ m`. -/
theorem max_continuant_full_lt {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    maxContinuant (fullAlphabetWord s m) <
      2 ^ (2 * s) * s.factorial * (s + 1).factorial ^ m := by
  rw [maxContinuant_fullAlphabetWord_eq hs hm]
  have hblock := GenContFract.continuant_ramharterMaxWord_le_two_pow hs
    (a := (· + 1)) (p := fun _ ↦ m) (fun i _ ↦ Nat.le_add_left 1 i) (fun _ _ ↦ hm)
  have hpow : 2 ^ (2 * s - 1) ≤ 2 ^ (2 * s) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le (2 * s) 1)
  have hfib : (∏ i ∈ Finset.range s, GenContFract.continuant (List.replicate (m - 1) (i + 1))) =
      ∏ i ∈ Finset.range s, genFib (i + 1) (m - 1) :=
    Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [Finset.prod_range_add_one_eq_factorial s, hfib] at hblock
  calc GenContFract.continuant (GenContFract.ramharterMaxWord s (· + 1) (fun _ ↦ m))
      ≤ 2 ^ (2 * s) * s.factorial * ∏ i ∈ Finset.range s, genFib (i + 1) (m - 1) :=
        hblock.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
    _ < 2 ^ (2 * s) * s.factorial * (s + 1).factorial ^ m :=
        Nat.mul_lt_mul_of_pos_left (prod_genFib_lt_factorial_succ_pow hs hm) (by positivity)

/-- **Distinct-continuant factorial upper bound**: for `StrictMono b`, `1 ≤ b i ≤ l < s`, and
`1 ≤ m`,
`distinctContinuantCount (equipartitionWord b l s m) < 2 ^ (2 * s) * s! * ((s + 1)!) ^ m`. -/
theorem distinctContinuantCount_lt_ineq4 {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l)
    (hls : l < s) (hm : 1 ≤ m) :
    GenContFract.distinctContinuantCount (equipartitionWord b l s m) <
      2 ^ (2 * s) * s.factorial * (s + 1).factorial ^ m :=
  ((distinctContinuantCount_le_max_continuant l s m hb_pos).trans
    (max_continuant_lacunary_le_full hb_mono hb_pos hb_le hls.le hm)).trans_lt
    (max_continuant_full_lt (Nat.one_le_of_lt hls) hm)

/-- **Absorbed distinct-continuant upper bound**: for `StrictMono b`, `1 ≤ b i ≤ l < s`, and
`m0Threshold s ≤ m`,
`(distinctContinuantCount (equipartitionWord b l s m) : ℝ) < ((100 / 99) * (s + 1)!) ^ m`. -/
theorem distinctContinuantCount_lt_ineq5 {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l)
    (hls : l < s) (hm : m0Threshold s ≤ m) :
    (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ) <
      ((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m := by
  have h4 : (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ) <
      (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) * ((s + 1).factorial : ℝ) ^ m := by
    exact_mod_cast distinctContinuantCount_lt_ineq4 hb_mono hb_pos hb_le hls
      ((one_le_m0Threshold s).trans hm)
  exact h4.trans_le (two_pow_mul_factorial_mul_succ_pow_le hm)

end LacunaryAndBounds

end Papers.arxiv_2105_09000
