module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QBinomialInt

/-!
# Multi-Index Suffix Sums and Foda–Quano / Bressoud $q$-Binomial Products

This module defines the canonical multi-index suffix sums $N_j = \sum_{r = j}^{v - 1} n_r$,
quadratic and linear suffix-sum exponents, and the Foda–Quano / Bressoud $q$-binomial product
kernels shared across Sections 1 and 5 of Alexander Berkovich, *Bressoud's identities for even
moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_13994.tailSum`: suffix partial sums $N_{t + 1} = \sum_{r \ge t} n_r$ for a
  tuple $n : \mathrm{Fin}\, d \to \mathbb{N}$.
- `Papers.arxiv_2111_13994.quadTailExp`, `Papers.arxiv_2111_13994.linTailExp`: the quadratic
  exponent $\sum_{j = 1}^d N_j^2$ and linear tail exponent $\sum_{t = i}^d N_t$.
- `Papers.arxiv_2111_13994.prefixTailSum`: prefix sums $\sum_{t = 1}^m N_t$ of suffix sums.
- `Papers.arxiv_2111_13994.fodaQuanoProd`: the $d$-variable ($d = v - 1$) Foda–Quano
  $q$-binomial product $\binom{L - \sum_{t = 1}^{d - 1} N_t}{n_d}_{q^2}
  \prod_{j = 1}^{d - 1} \binom{n_j + 2 L - 2 \sum_{t = 1}^j N_t + \min(\Delta, d - j)}{n_j}_q$.
- `Papers.arxiv_2111_13994.combinedBressoudProd`: the parity-combined product
  $\binom{\lfloor L / 2 \rfloor - \sum_{t = 1}^{d - 1} N_t}{n_d}_{q^2}
  \prod_{j = 1}^{d - 1} \binom{n_j + L - 2 \sum_{t = 1}^j N_t}{n_j}_q$ of `\eqref{4.14c}`,
  `\eqref{4.21}`, and `\eqref{4.22}`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- Suffix sum $N_i = \sum_{j = i}^{v - 1} n_j$ (`line 97`): `Papers.arxiv_2111_13994.tailSum`,
  `Papers.arxiv_2111_13994.quadTailExp`, `Papers.arxiv_2111_13994.linTailExp`.
- Multi-sum $q$-binomial products (`\eqref{1.2}`, `\eqref{1.3}`, `\eqref{1.5}`–`\eqref{1.9}`,
  `\eqref{4.10}`–`\eqref{4.12}`, `\eqref{4.14c}`, `\eqref{4.21}`, `\eqref{4.22}`):
  `Papers.arxiv_2111_13994.fodaQuanoProd`, `Papers.arxiv_2111_13994.combinedBressoudProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue
open scoped Polynomial

section MultiIndexDefs

/-- Suffix partial sum $N_{t + 1} = \sum_{r \ge t} n_r$ of a multi-index
$n : \mathrm{Fin}\, d \to \mathbb{N}$. -/
def tailSum {d : ℕ} (n : Fin d → ℕ) (t : Fin d) : ℕ :=
  ∑ r : Fin d, if t ≤ r then n r else 0

/-- Explicit unfolding of `tailSum`. -/
lemma tailSum_def {d : ℕ} (n : Fin d → ℕ) (t : Fin d) :
    tailSum n t = ∑ r : Fin d, if t ≤ r then n r else 0 := by rfl

@[simp]
lemma tailSum_one (n : Fin 1 → ℕ) (t : Fin 1) : tailSum n t = n 0 := by
  fin_cases t
  simp [tailSum_def]

@[simp]
lemma tailSum_cons_zero {d : ℕ} (a : ℕ) (n : Fin d → ℕ) :
    tailSum (Fin.cons a n) 0 = a + ∑ r : Fin d, n r := by
  rw [tailSum_def, Fin.sum_univ_succ]
  simp

@[simp]
lemma tailSum_cons_succ {d : ℕ} (a : ℕ) (n : Fin d → ℕ) (t : Fin d) :
    tailSum (Fin.cons a n) t.succ = tailSum n t := by
  rw [tailSum_def, Fin.sum_univ_succ, tailSum_def]
  simp

lemma tailSum_zero_eq_sum {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) :
    tailSum n ⟨0, hd⟩ = ∑ r : Fin d, n r := by
  rw [tailSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Fin.le_iff_val_le_val]

lemma le_tailSum_self {d : ℕ} (n : Fin d → ℕ) (t : Fin d) : n t ≤ tailSum n t := by
  rw [tailSum_def]
  have h := Finset.single_le_sum (f := fun r : Fin d ↦ if t ≤ r then n r else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  simpa using h

/-- Quadratic suffix-sum exponent $\sum_{j = 1}^d N_j^2$ for
$n : \mathrm{Fin}\, d \to \mathbb{N}$. -/
def quadTailExp {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, (tailSum n j) ^ 2

/-- Explicit unfolding of `quadTailExp`. -/
lemma quadTailExp_def {d : ℕ} (n : Fin d → ℕ) :
    quadTailExp n = ∑ j : Fin d, (tailSum n j) ^ 2 := by rfl

@[simp]
lemma quadTailExp_zero (n : Fin 0 → ℕ) : quadTailExp n = 0 := by
  simp [quadTailExp_def]

@[simp]
lemma quadTailExp_one (n : Fin 1 → ℕ) : quadTailExp n = (n 0) ^ 2 := by
  simp [quadTailExp_def]

@[simp]
lemma quadTailExp_cons {d : ℕ} (a : ℕ) (n : Fin d → ℕ) :
    quadTailExp (Fin.cons a n) = (a + ∑ r : Fin d, n r) ^ 2 + quadTailExp n := by
  rw [quadTailExp_def, Fin.sum_univ_succ, tailSum_cons_zero]
  simp [quadTailExp_def]

/-- Linear tail exponent $\sum_{j : i \le j + 1} N_{j + 1}$ representing $N_i + \cdots + N_d$ for
1-indexed parameter $i \in \mathbb{N}$. -/
def linTailExp {d : ℕ} (i : ℕ) (n : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, if i ≤ j.1 + 1 then tailSum n j else 0

/-- Explicit unfolding of `linTailExp`. -/
lemma linTailExp_def {d : ℕ} (i : ℕ) (n : Fin d → ℕ) :
    linTailExp i n = ∑ j : Fin d, if i ≤ j.1 + 1 then tailSum n j else 0 := by rfl

@[simp]
lemma linTailExp_of_gt {d i : ℕ} (hi : d < i) (n : Fin d → ℕ) :
    linTailExp i n = 0 := by
  rw [linTailExp_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hj
  omega

@[simp]
lemma linTailExp_one_dim_one (n : Fin 1 → ℕ) : linTailExp 1 n = n 0 := by
  simp [linTailExp_def]

@[simp]
lemma linTailExp_one_cons {d : ℕ} (a : ℕ) (n : Fin d → ℕ) :
    linTailExp 1 (Fin.cons a n) = (a + ∑ r : Fin d, n r) + linTailExp 1 n := by
  have h1 : ∀ k : Fin (d + 1), 1 ≤ k.1 + 1 := fun _ ↦ by omega
  have h2 : ∀ k : Fin d, 1 ≤ k.1 + 1 := fun _ ↦ by omega
  simp [linTailExp_def, h1, h2, Fin.sum_univ_succ]

lemma linTailExp_succ_cons {d i : ℕ} (hi : 1 ≤ i) (a : ℕ) (n : Fin d → ℕ) :
    linTailExp (i + 1) (Fin.cons a n) = linTailExp i n := by
  rw [linTailExp_def, Fin.sum_univ_succ, linTailExp_def]
  have h0 : ¬ (i + 1 ≤ (0 : Fin (d + 1)).1 + 1) := by simp; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact tailSum_cons_succ a n j
  · exfalso; simp [Fin.val_succ] at h1; omega
  · exfalso; simp [Fin.val_succ] at h1; omega
  · rfl

/-- Prefix sum $\sum_{t.1 < m} N_{t + 1}$ of suffix partial sums. -/
def prefixTailSum {d : ℕ} (n : Fin d → ℕ) (m : ℕ) : ℕ :=
  ∑ t : Fin d, if t.1 < m then tailSum n t else 0

/-- Explicit unfolding of `prefixTailSum`. -/
lemma prefixTailSum_def {d : ℕ} (n : Fin d → ℕ) (m : ℕ) :
    prefixTailSum n m = ∑ t : Fin d, if t.1 < m then tailSum n t else 0 := by rfl

@[simp]
lemma prefixTailSum_zero {d : ℕ} (n : Fin d → ℕ) : prefixTailSum n 0 = 0 := by
  simp [prefixTailSum_def]

@[simp]
lemma prefixTailSum_succ_cons {d : ℕ} (a : ℕ) (n : Fin d → ℕ) (m : ℕ) :
    prefixTailSum (Fin.cons a n) (m + 1) = (a + ∑ r : Fin d, n r) + prefixTailSum n m := by
  rw [prefixTailSum_def, Fin.sum_univ_succ, prefixTailSum_def]
  simp [Fin.val_succ]

lemma sum_le_prefixTailSum {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (n : Fin d → ℕ) :
    ∑ r : Fin d, n r ≤ prefixTailSum n m := by
  rw [← tailSum_zero_eq_sum hd n, prefixTailSum_def]
  have h := Finset.single_le_sum (f := fun t : Fin d ↦ if t.1 < m then tailSum n t else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  simpa [hm] using h

/-- The $d$-variable ($d = v - 1$) Foda–Quano / Bressoud $q$-binomial product
$\binom{L - \sum_{t = 1}^{d - 1} N_t}{n_d}_{q^2}
  \prod_{j = 1}^{d - 1}
    \binom{n_j + 2 L - 2 \sum_{t = 1}^j N_t + \min(\Delta, d - j)}{n_j}_q$
over any commutative semiring `A`. -/
def fodaQuanoProd {A : Type*} [CommSemiring A] {d : ℕ} (q : A) (Δ : ℕ) (L : ℤ)
    (n : Fin d → ℕ) : A :=
  if hd : 0 < d then
    qBinomZ (q ^ 2) (L - (prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ) *
      ∏ j : Fin (d - 1),
        qBinomZ q
          ((n ⟨j.1, by omega⟩ : ℤ) + 2 * L -
            2 * (prefixTailSum n (j.1 + 1) : ℤ) + (min Δ (d - 1 - j.1) : ℤ))
          (n ⟨j.1, by omega⟩ : ℤ)
  else 0

/-- Explicit unfolding of `fodaQuanoProd` for $0 < d$. -/
lemma fodaQuanoProd_of_pos {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d) (q : A)
    (Δ : ℕ) (L : ℤ) (n : Fin d → ℕ) :
    fodaQuanoProd q Δ L n =
      qBinomZ (q ^ 2) (L - (prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ) *
        ∏ j : Fin (d - 1),
          qBinomZ q
            ((n ⟨j.1, by omega⟩ : ℤ) + 2 * L -
              2 * (prefixTailSum n (j.1 + 1) : ℤ) + (min Δ (d - 1 - j.1) : ℤ))
            (n ⟨j.1, by omega⟩ : ℤ) := by
  unfold fodaQuanoProd
  split_ifs
  rfl

@[simp]
lemma fodaQuanoProd_one {A : Type*} [CommSemiring A] (q : A) (Δ : ℕ) (L : ℤ)
    (n : Fin 1 → ℕ) :
    fodaQuanoProd q Δ L n = qBinomZ (q ^ 2) L (n 0 : ℤ) := by
  rw [fodaQuanoProd_of_pos (by omega : 0 < 1)]
  simp

lemma map_fodaQuanoProd {A B : Type*} [CommSemiring A] [CommSemiring B] {d : ℕ} (f : A →+* B)
    (q : A) (Δ : ℕ) (L : ℤ) (n : Fin d → ℕ) :
    f (fodaQuanoProd q Δ L n) = fodaQuanoProd (f q) Δ L n := by
  unfold fodaQuanoProd
  split_ifs with hd
  · simp [map_mul, map_prod, map_pow, map_qBinomZ]
  · simp

/-- Step recursion for `fodaQuanoProd` on `Fin (d + 1)` ($d \ge 1$) along `Fin.cons n₀ n'`: peels
off the $j = 1$ factor $\binom{2 (L - N_1) + \min(\Delta, d) + n_0}{n_0}_q$ where
$N_1 = n_0 + \sum_r n'_r$. -/
lemma fodaQuanoProd_cons {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d) (q : A)
    (Δ : ℕ) (L : ℤ) (n₀ : ℕ) (n' : Fin d → ℕ) :
    fodaQuanoProd q Δ L (Fin.cons n₀ n') =
      qBinomZ q
          (2 * (L - ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ)) +
            (min Δ d : ℤ) + (n₀ : ℤ))
          (n₀ : ℤ) *
        fodaQuanoProd q (min Δ (d - 1))
          (L - ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ)) n' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [fodaQuanoProd_of_pos (Nat.succ_pos (m + 1)), fodaQuanoProd_of_pos (Nat.succ_pos m)]
  set N1 : ℤ := ((n₀ + ∑ r : Fin (m + 1), n' r : ℕ) : ℤ)
  have hlast : (Fin.cons n₀ n' : Fin (m + 2) → ℕ) ⟨m + 1, by omega⟩ = n' ⟨m, by omega⟩ :=
    Fin.cons_succ (α := fun _ ↦ ℕ) n₀ n' ⟨m, by omega⟩
  have hpref_last :
      (prefixTailSum (Fin.cons n₀ n') (m + 1) : ℤ) = N1 + (prefixTailSum n' m : ℤ) := by
    rw [prefixTailSum_succ_cons]; dsimp [N1]
  dsimp only [Nat.succ_sub_one, Nat.add_one_sub_one]
  rw [hlast, hpref_last,
    show L - (N1 + (prefixTailSum n' m : ℤ)) = (L - N1) - (prefixTailSum n' m : ℤ) by ring,
    Fin.prod_univ_succ, mul_left_comm]
  congr 1
  · have hc0 : (Fin.cons n₀ n' : Fin (m + 2) → ℕ) ⟨0, by omega⟩ = n₀ :=
      Fin.cons_zero (α := fun _ ↦ ℕ) n₀ n'
    have hp0 : (prefixTailSum (Fin.cons n₀ n') 1 : ℤ) = N1 := by
      simp [prefixTailSum_zero, N1]
    simp only [Fin.val_zero, zero_add, hc0, hp0]
    congr 1; omega
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcj : (Fin.cons n₀ n' : Fin (m + 2) → ℕ) ⟨j.1 + 1, by have := j.2; omega⟩ =
        n' ⟨j.1, by have := j.2; omega⟩ :=
      Fin.cons_succ (α := fun _ ↦ ℕ) n₀ n' ⟨j.1, by have := j.2; omega⟩
    have hpj : (prefixTailSum (Fin.cons n₀ n') (j.1 + 1 + 1) : ℤ) =
        N1 + (prefixTailSum n' (j.1 + 1) : ℤ) := by
      rw [prefixTailSum_succ_cons]; dsimp [N1]
    simp only [Fin.val_succ, hcj, hpj]
    have hj := j.2
    congr 1; omega

/-- Vanishing of `fodaQuanoProd` whenever the total sum $\sum_r n_r$ exceeds $L$ (or $L < 0$). -/
lemma fodaQuanoProd_eq_zero_of_lt_sum {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d)
    (q : A) (Δ : ℕ) (L : ℤ) (n : Fin d → ℕ)
    (hgt : L < ((∑ r : Fin d, n r : ℕ) : ℤ)) :
    fodaQuanoProd q Δ L n = 0 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1
    rw [fodaQuanoProd_one]
    rw [Fin.sum_univ_one] at hgt
    exact qBinomZ_of_lt (q ^ 2) hgt
  · rw [fodaQuanoProd_of_pos hd]
    have hle : ((∑ r : Fin d, n r : ℕ) : ℤ) ≤ (prefixTailSum n (d - 1) : ℤ) := by
      exact_mod_cast sum_le_prefixTailSum hd (by omega) n
    rw [qBinomZ_of_neg_left (q ^ 2) (by omega), zero_mul]

/-- Finite support of any summand multiplied by `fodaQuanoProd q Δ (L : ℤ)` on
`Fin d → ℕ` for $0 < d$ and $L \in \mathbb{N}$: support is contained in
`Fintype.piFinset fun _ ↦ Finset.range (L + 1)`. -/
theorem finite_support_mul_fodaQuanoProd {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d)
    (q : A) (Δ L : ℕ) (g : (Fin d → ℕ) → A) :
    (Function.support fun n : Fin d → ℕ ↦
      g n * fodaQuanoProd q Δ (L : ℤ) n).Finite := by
  refine (Finset.finite_toSet (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1))).subset
    fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  by_contra hnot
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnot
  obtain ⟨r, hr⟩ := hnot
  have hsum : L + 1 ≤ ∑ s : Fin d, n s :=
    le_trans hr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  have hgt : (L : ℤ) < ((∑ s : Fin d, n s : ℕ) : ℤ) := by exact_mod_cast hsum
  exact hn (by rw [fodaQuanoProd_eq_zero_of_lt_sum hd q Δ (L : ℤ) n hgt, mul_zero])

lemma finsum_mul_fodaQuanoProd_eq_sum {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d)
    (q : A) (Δ L : ℕ) {B : ℕ} (hB : L ≤ B) (g : (Fin d → ℕ) → A) :
    (∑ᶠ n : Fin d → ℕ, g n * fodaQuanoProd q Δ (L : ℤ) n) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (B + 1)),
        g n * fodaQuanoProd q Δ (L : ℤ) n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  by_contra hnot
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnot
  obtain ⟨r, hr⟩ := hnot
  have hsum : B + 1 ≤ ∑ s : Fin d, n s :=
    le_trans hr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  have hgt : (L : ℤ) < ((∑ s : Fin d, n s : ℕ) : ℤ) := by omega
  exact hn (by rw [fodaQuanoProd_eq_zero_of_lt_sum hd q Δ (L : ℤ) n hgt, mul_zero])

private lemma hasNonnegCoeffs_prod_finset {R ι : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, (f i).HasNonnegCoeffs) :
    (∏ i ∈ s, f i).HasNonnegCoeffs := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Polynomial.hasNonnegCoeffs_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Coefficient nonnegativity of `fodaQuanoProd (Polynomial.X : R[X]) Δ L n` over any ordered
commutative semiring `R`. -/
theorem hasNonnegCoeffs_fodaQuanoProd (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} (Δ : ℕ) (L : ℤ) (n : Fin d → ℕ) :
    (fodaQuanoProd (Polynomial.X : R[X]) Δ L n).HasNonnegCoeffs := by
  unfold fodaQuanoProd
  split_ifs with hd
  · refine (hasNonnegCoeffs_qBinomZ_X_pow R 2 _ _).mul ?_
    exact hasNonnegCoeffs_prod_finset _ _ fun j _ ↦ by
      simpa only [polyQBinomZ_def] using hasNonnegCoeffs_polyQBinomZ R _ _
  · exact Polynomial.hasNonnegCoeffs_zero

/-- The parity-combined $d$-variable ($d = v - 1$) Bressoud product
$\binom{\lfloor L / 2 \rfloor - \sum_{t = 1}^{d - 1} N_t}{n_d}_{q^2}
  \prod_{j = 1}^{d - 1} \binom{n_j + L - 2 \sum_{t = 1}^j N_t}{n_j}_q$
appearing in `\eqref{4.14c}`, `\eqref{4.21}`, and `\eqref{4.22}`. -/
def combinedBressoudProd {A : Type*} [CommSemiring A] {d : ℕ} (q : A) (L : ℤ)
    (n : Fin d → ℕ) : A :=
  if hd : 0 < d then
    qBinomZ (q ^ 2) (L / 2 - (prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ) *
      ∏ j : Fin (d - 1),
        qBinomZ q
          ((n ⟨j.1, by omega⟩ : ℤ) + L - 2 * (prefixTailSum n (j.1 + 1) : ℤ))
          (n ⟨j.1, by omega⟩ : ℤ)
  else 0

lemma combinedBressoudProd_of_pos {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d) (q : A)
    (L : ℤ) (n : Fin d → ℕ) :
    combinedBressoudProd q L n =
      qBinomZ (q ^ 2) (L / 2 - (prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ) *
        ∏ j : Fin (d - 1),
          qBinomZ q
            ((n ⟨j.1, by omega⟩ : ℤ) + L - 2 * (prefixTailSum n (j.1 + 1) : ℤ))
            (n ⟨j.1, by omega⟩ : ℤ) := by
  unfold combinedBressoudProd
  split_ifs
  rfl

lemma combinedBressoudProd_even {A : Type*} [CommSemiring A] {d : ℕ} (q : A) (m : ℤ)
    (n : Fin d → ℕ) :
    combinedBressoudProd q (2 * m) n = fodaQuanoProd q 0 m n := by
  unfold combinedBressoudProd fodaQuanoProd
  split_ifs with hd
  · have hdiv : (2 * m) / 2 = m := Int.mul_ediv_cancel_left m (by norm_num)
    rw [hdiv]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; have := j.2; omega
  · rfl

lemma combinedBressoudProd_odd {A : Type*} [CommSemiring A] {d : ℕ} (q : A) (m : ℤ)
    (n : Fin d → ℕ) :
    combinedBressoudProd q (2 * m + 1) n = fodaQuanoProd q 1 m n := by
  unfold combinedBressoudProd fodaQuanoProd
  split_ifs with hd
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; have := j.2; omega
  · rfl

lemma map_combinedBressoudProd {A B : Type*} [CommSemiring A] [CommSemiring B] {d : ℕ}
    (f : A →+* B) (q : A) (L : ℤ) (n : Fin d → ℕ) :
    f (combinedBressoudProd q L n) = combinedBressoudProd (f q) L n := by
  rcases Int.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, combinedBressoudProd_even, combinedBressoudProd_even,
      map_fodaQuanoProd]
  · rw [combinedBressoudProd_odd, combinedBressoudProd_odd, map_fodaQuanoProd]

theorem finite_support_mul_combinedBressoudProd {A : Type*} [CommSemiring A] {d : ℕ}
    (hd : 0 < d) (q : A) (L : ℕ) (g : (Fin d → ℕ) → A) :
    (Function.support fun n : Fin d → ℕ ↦
      g n * combinedBressoudProd q (L : ℤ) n).Finite := by
  rcases Nat.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by omega, combinedBressoudProd_even] using
      finite_support_mul_fodaQuanoProd hd q 0 m g
  · simpa only [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega,
      combinedBressoudProd_odd] using finite_support_mul_fodaQuanoProd hd q 1 m g

theorem hasNonnegCoeffs_combinedBressoudProd (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} (L : ℤ) (n : Fin d → ℕ) :
    (combinedBressoudProd (Polynomial.X : R[X]) L n).HasNonnegCoeffs := by
  rcases Int.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, combinedBressoudProd_even]
    exact hasNonnegCoeffs_fodaQuanoProd R 0 m n
  · rw [combinedBressoudProd_odd]
    exact hasNonnegCoeffs_fodaQuanoProd R 1 m n

/-- Reduction of an unrestricted multi-index `finsum` on `Fin d → ℕ` to the finite box
`Fintype.piFinset (fun _ ↦ Finset.range (B + 1))` whenever `f n = 0` for `B < ∑ r, n r`. -/
lemma finsum_eq_sum_piFinset_of_gt_sum {A : Type*} [AddCommMonoid A] {d : ℕ} (B : ℕ)
    (f : (Fin d → ℕ) → A) (hvan : ∀ n : Fin d → ℕ, B < ∑ r : Fin d, n r → f n = 0) :
    (∑ᶠ n : Fin d → ℕ, f n) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (B + 1)), f n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  by_contra hnot
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnot
  obtain ⟨r, hr⟩ := hnot
  exact hn (hvan n (lt_of_lt_of_le hr
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))))

/-- Evaluation of a 1-dimensional `piFinset` sum over `Fin 1 → ℕ`. -/
lemma sum_piFinset_one {A : Type*} [AddCommMonoid A] (s : Finset ℕ) (f : (Fin 1 → ℕ) → A) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 ↦ s), f n = ∑ n₀ ∈ s, f (fun _ ↦ n₀) := by
  refine (Finset.sum_bij' (fun n₀ _ ↦ fun _ ↦ n₀) (fun n _ ↦ n 0)
    (fun n₀ hn₀ ↦ Fintype.mem_piFinset.mpr fun _ ↦ hn₀)
    (fun n hn ↦ Fintype.mem_piFinset.mp hn 0)
    (fun _ _ ↦ rfl)
    (fun n _ ↦ funext fun i ↦ by fin_cases i; rfl)
    (fun _ _ ↦ rfl)).symm

/-- Decomposition of a `(d + 1)`-dimensional `piFinset` sum along `Fin.cons n₀ n'`. -/
lemma sum_piFinset_cons {A : Type*} [AddCommMonoid A] {d : ℕ} (s : Finset ℕ)
    (f : (Fin (d + 1) → ℕ) → A) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ s), f n =
      ∑ n₀ ∈ s, ∑ n' ∈ Fintype.piFinset (fun _ : Fin d ↦ s), f (Fin.cons n₀ n') := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun n _ ↦ (n 0, Fin.tail n))
    (fun p hp ↦ ?_)
    (fun n hn ↦ ?_)
    (fun p _ ↦ Prod.ext (Fin.cons_zero p.1 p.2) (Fin.tail_cons p.1 p.2))
    (fun n _ ↦ Fin.cons_self_tail n)
    (fun _ _ ↦ rfl)).symm
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hp1
    · simpa using Fintype.mem_piFinset.mp hp2 j
  · refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hn 0,
      Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    simpa [Fin.tail] using Fintype.mem_piFinset.mp hn j.succ

end MultiIndexDefs

end Papers.arxiv_2111_13994
