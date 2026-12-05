module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Sums of Consecutive Prime Squares: Core Definitions

Core arithmetic definitions and counting-function properties for representations of natural numbers
as sums of squares of consecutive prime numbers, formalizing the foundational objects of
Tongsomporn, Wananiyakul, and Steuding (`arXiv:2101.07558v1`).

Using Mathlib's 0-indexed prime enumeration `Nat.nth Nat.Prime` (where `Nat.nth Nat.Prime 0 = 2`),
we define the consecutive prime square sum `consecPrimeSqSum n m` of length `m` starting at
index `n`, the representability predicate `IsConsecPrimeSqSum`, the overall counting function
`consecPrimeSqCount` ($\mathrm{scp}(x)$), the fixed-length counting function
`consecPrimeSqLenCount` ($\mathrm{scp}_m(x)$), and the explicit length cutoff
`consecPrimeSqLenCutoff` ($M(x)$).

## Main declarations

- `consecPrimeSqSum`: sum $\sum_{j=0}^{m-1} p_{n+j}^2$ of $m$ consecutive prime squares
  starting at the $n$-th prime (0-indexed).
- `IsConsecPrimeSqSum`: predicate that $k \in \mathbb{N}$ is representable as a sum of $m \ge 1$
  consecutive prime squares, with bounded search equivalence `isConsecPrimeSqSum_iff_bounded`.
- `consecPrimeSqCount`: counting function $\mathrm{scp}(x)$ of representable natural numbers
  $k \le x$.
- `consecPrimeSqLenCount`: counting function $\mathrm{scp}_m(x)$ of consecutive prime square
  sums of fixed length $m$ not exceeding $x$, together with index-cardinality and threshold
  equivalences (`consecPrimeSqLenCount_eq_ncard_indices`,
  `consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount`,
  `consecPrimeSqSum_sandwich_of_lenCount_pos`), evaluation at $m = 1$
  (`consecPrimeSqLenCount_one`), and finite-length union bound
  (`consecPrimeSqCount_le_sum_consecPrimeSqLenCount`).
- `consecPrimeSqLenCutoff`: length cutoff
  $M(x) = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), opening motivation and main
  result: definition of $\mathrm{scp}(x)$ (`consecPrimeSqSum`, `IsConsecPrimeSqSum`,
  `consecPrimeSqCount`) and comparison $\pi(\sqrt{x}) \le \mathrm{scp}(x)$
  (`primeCounting_sqrt_le_consecPrimeSqCount`).
- `main.tex` (`arXiv:2101.07558v1`), proof of the main bound:
  definition of $\mathrm{scp}_m(x)$ (`consecPrimeSqLenCount`), identity
  $\mathrm{scp}_1(x) = \pi(\sqrt{x})$ (`consecPrimeSqLenCount_one`), sandwich inequalities for
  positive $\mathrm{scp}_m(x)$ (`consecPrimeSqSum_sandwich_of_lenCount_pos`), length cutoff
  `Mx` (`consecPrimeSqLenCutoff`), and reduction of $\mathrm{scp}(x)$ to
  $\sum_{1 \le m \le M} \mathrm{scp}_m(x)$ (`consecPrimeSqCount_le_sum_consecPrimeSqLenCount`).

## Formalization Notes

- In `arXiv:2101.07558v1` (Section 2, proof of the upper bound), four intermediate proof steps have
  statement discrepancies while the main theorem itself holds verbatim as stated:
  1. The sentence introducing the fixed-length two-sided sum bounds writes $n = \mathrm{scp}(x)$
     where $n = \mathrm{scp}_m(x)$ (with $n \ge 1$) is intended, as confirmed by the next display
     `up1`; `consecPrimeSqSum_sandwich_of_lenCount_pos` states this for
     `consecPrimeSqLenCount m x`.
  2. Display `up1` writes
     $1.2551 \frac{\sqrt{x/m}}{\frac{1}{2}\log(x/m)} \le 2.5102 \frac{(x/m)^{1/2}}{\log x}$,
     which reverses the inequality for $m \ge 2, x > m$ (and $\mathrm{scp}_2(650) = 7$ exceeds the
     right-hand side); the first two inequalities of `up1` hold as stated.
  3. Substituting $M = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ (`Mx`) into
     $\frac{1}{12} M^3 (\log M)^2$ falls below $x$ at $x = 5000$ and for all sufficiently large
     $x$, whereas the actual initial prime square sum $\sum_{j=0}^{M-1} p_j^2$ (0-indexed,
     $p_0 = 2$) strictly exceeds $x$ for all $x > 1$.
  4. The display preceding the integral estimate writes
     $\mathrm{scp}(x) = \sum_{1 \le m \le M} \mathrm{scp}_m(x)$, whereas multi-length collisions
     exist (such as $14{,}720{,}439$ at lengths $15$ and $87$);
     `consecPrimeSqCount_le_sum_consecPrimeSqLenCount` proves the union inequality $\le$.
-/

public section

namespace Papers.arxiv_2101_07558

section ConsecPrimeSqSum

/-- The sum of squares of `m` consecutive prime numbers starting at the `n`-th prime (0-indexed,
so `n = 0` starts at the prime `2`): $\sum_{j=0}^{m-1} p_{n+j}^2$. -/
noncomputable def consecPrimeSqSum (n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (Nat.nth Nat.Prime (n + j)) ^ 2

/-- Unfolding equation for `consecPrimeSqSum`. -/
theorem consecPrimeSqSum_def (n m : ℕ) :
    consecPrimeSqSum n m = ∑ j ∈ Finset.range m, (Nat.nth Nat.Prime (n + j)) ^ 2 := by
  rfl

@[simp, grind =]
theorem consecPrimeSqSum_zero (n : ℕ) : consecPrimeSqSum n 0 = 0 := by
  simp [consecPrimeSqSum]

@[simp, grind =]
theorem consecPrimeSqSum_one (n : ℕ) : consecPrimeSqSum n 1 = (Nat.nth Nat.Prime n) ^ 2 := by
  simp [consecPrimeSqSum]

/-- Extending a consecutive prime square sum by one term appends `(Nat.nth Nat.Prime (n + m)) ^ 2`.
-/
theorem consecPrimeSqSum_succ (n m : ℕ) :
    consecPrimeSqSum n (m + 1) = consecPrimeSqSum n m + (Nat.nth Nat.Prime (n + m)) ^ 2 := by
  simp [consecPrimeSqSum, Finset.sum_range_succ]

/-- Splitting a consecutive prime square sum of length `m₁ + m₂` into two consecutive blocks of
lengths `m₁` and `m₂`. -/
theorem consecPrimeSqSum_add (n m₁ m₂ : ℕ) :
    consecPrimeSqSum n (m₁ + m₂) = consecPrimeSqSum n m₁ + consecPrimeSqSum (n + m₁) m₂ := by
  induction m₂ with
  | zero => simp
  | succ m₂ ih =>
    rw [← Nat.add_assoc, consecPrimeSqSum_succ, ih, consecPrimeSqSum_succ, Nat.add_assoc,
      Nat.add_assoc]

/-- For every positive length `1 ≤ m`, `consecPrimeSqSum n m` is strictly increasing in the
starting prime index `n`. -/
theorem strictMono_consecPrimeSqSum_left {m : ℕ} (hm : 1 ≤ m) :
    StrictMono fun n ↦ consecPrimeSqSum n m := by
  intro n₁ n₂ hn
  dsimp only
  induction m with
  | zero => omega
  | succ k ih =>
    rw [consecPrimeSqSum_succ, consecPrimeSqSum_succ]
    have hsq : (Nat.nth Nat.Prime (n₁ + k)) ^ 2 < (Nat.nth Nat.Prime (n₂ + k)) ^ 2 :=
      Nat.pow_lt_pow_left
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.add_lt_add_right hn k)) (by decide)
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using hsq
    · exact Nat.add_lt_add (ih hk) hsq

/-- For every starting prime index `n`, `consecPrimeSqSum n m` is strictly increasing in the
block length `m`. -/
theorem strictMono_consecPrimeSqSum_right (n : ℕ) : StrictMono fun m ↦ consecPrimeSqSum n m := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [consecPrimeSqSum_succ]
  have hp : 2 ≤ Nat.nth Nat.Prime (n + m) :=
    (Nat.le_add_left 2 (n + m)).trans (Nat.add_two_le_nth_prime (n + m))
  have hsq : 0 < (Nat.nth Nat.Prime (n + m)) ^ 2 := Nat.pow_pos (by omega)
  omega

/-- Lower bound on `consecPrimeSqSum n m` obtained by replacing each of the `m` summands with the
square of the initial prime `Nat.nth Nat.Prime n`. -/
theorem mul_nth_prime_sq_le_consecPrimeSqSum (n m : ℕ) :
    m * (Nat.nth Nat.Prime n) ^ 2 ≤ consecPrimeSqSum n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, consecPrimeSqSum_succ]
    have hle : (Nat.nth Nat.Prime n) ^ 2 ≤ (Nat.nth Nat.Prime (n + m)) ^ 2 :=
      Nat.pow_le_pow_left
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right n m)) 2
    exact Nat.add_le_add ih hle

/-- Every sum of `m` consecutive prime squares is at least `4 * m`. -/
theorem four_mul_le_consecPrimeSqSum (n m : ℕ) : 4 * m ≤ consecPrimeSqSum n m := by
  have hp : 2 ≤ Nat.nth Nat.Prime n := (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n)
  have hsq : 4 ≤ (Nat.nth Nat.Prime n) ^ 2 := Nat.pow_le_pow_left hp 2
  calc
    4 * m = m * 4 := Nat.mul_comm 4 m
    _ ≤ m * (Nat.nth Nat.Prime n) ^ 2 := Nat.mul_le_mul_left m hsq
    _ ≤ consecPrimeSqSum n m := mul_nth_prime_sq_le_consecPrimeSqSum n m

/-- If a positive-length consecutive prime square sum starting at `n` is at most `k`, then the
starting prime index satisfies `n < k`. -/
theorem lt_of_consecPrimeSqSum_le {n m k : ℕ} (hm : 1 ≤ m) (h : consecPrimeSqSum n m ≤ k) :
    n < k := by
  have h1 : n + 2 ≤ Nat.nth Nat.Prime n := Nat.add_two_le_nth_prime n
  have h2 : Nat.nth Nat.Prime n ≤ (Nat.nth Nat.Prime n) ^ 2 :=
    Nat.le_self_pow (by decide) (Nat.nth Nat.Prime n)
  have h3 : 1 * (Nat.nth Nat.Prime n) ^ 2 ≤ m * (Nat.nth Nat.Prime n) ^ 2 :=
    Nat.mul_le_mul_right ((Nat.nth Nat.Prime n) ^ 2) hm
  have h4 : m * (Nat.nth Nat.Prime n) ^ 2 ≤ consecPrimeSqSum n m :=
    mul_nth_prime_sq_le_consecPrimeSqSum n m
  omega

end ConsecPrimeSqSum

section IsConsecPrimeSqSum

/-- Predicate asserting that a natural number `k` can be represented as the sum of squares of
`m ≥ 1` consecutive prime numbers. -/
def IsConsecPrimeSqSum (k : ℕ) : Prop :=
  ∃ n m : ℕ, 1 ≤ m ∧ consecPrimeSqSum n m = k

/-- Unfolding equivalence for `IsConsecPrimeSqSum`. -/
theorem isConsecPrimeSqSum_def (k : ℕ) :
    IsConsecPrimeSqSum k ↔ ∃ n m : ℕ, 1 ≤ m ∧ consecPrimeSqSum n m = k := by
  rfl

/-- Every natural number representable as a sum of consecutive prime squares is at least `4`. -/
theorem four_le_of_isConsecPrimeSqSum {k : ℕ} (hk : IsConsecPrimeSqSum k) : 4 ≤ k := by
  rcases hk with ⟨n, m, hm, rfl⟩
  have h := four_mul_le_consecPrimeSqSum n m
  omega

@[simp, grind .]
theorem not_isConsecPrimeSqSum_zero : ¬ IsConsecPrimeSqSum 0 :=
  fun h ↦ by have := four_le_of_isConsecPrimeSqSum h; omega

@[simp, grind .]
theorem not_isConsecPrimeSqSum_one : ¬ IsConsecPrimeSqSum 1 :=
  fun h ↦ by have := four_le_of_isConsecPrimeSqSum h; omega

/-- No natural number strictly less than `4` can be written as a sum of consecutive prime squares.
-/
theorem not_isConsecPrimeSqSum_of_lt_four {k : ℕ} (hk : k < 4) : ¬ IsConsecPrimeSqSum k :=
  fun h ↦ by have := four_le_of_isConsecPrimeSqSum h; omega

/-- Every consecutive prime square sum of positive length `1 ≤ m` satisfies `IsConsecPrimeSqSum`.
-/
theorem isConsecPrimeSqSum_consecPrimeSqSum {n m : ℕ} (hm : 1 ≤ m) :
    IsConsecPrimeSqSum (consecPrimeSqSum n m) := by
  exact ⟨n, m, hm, rfl⟩

/-- The square of every prime number is representable as a consecutive prime square sum. -/
theorem isConsecPrimeSqSum_prime_sq {p : ℕ} (hp : p.Prime) : IsConsecPrimeSqSum (p ^ 2) := by
  refine ⟨Nat.count Nat.Prime p, 1, le_rfl, ?_⟩
  rw [consecPrimeSqSum_one, Nat.nth_count hp]

/-- Bounded search characterization of `IsConsecPrimeSqSum k`: any representation has block length
`m ∈ Finset.Icc 1 (k / 4)` and starting prime index `n ∈ Finset.range k`. -/
theorem isConsecPrimeSqSum_iff_bounded {k : ℕ} :
    IsConsecPrimeSqSum k ↔
      ∃ m ∈ Finset.Icc 1 (k / 4), ∃ n ∈ Finset.range k, consecPrimeSqSum n m = k := by
  constructor
  · rintro ⟨n, m, hm, rfl⟩
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm, ?_⟩, n, Finset.mem_range.mpr ?_, rfl⟩
    · have h4 := four_mul_le_consecPrimeSqSum n m
      omega
    · exact lt_of_consecPrimeSqSum_le hm le_rfl
  · rintro ⟨m, hm, n, -, hnm⟩
    exact ⟨n, m, (Finset.mem_Icc.mp hm).1, hnm⟩

end IsConsecPrimeSqSum

section CountingFunctions

private lemma finite_setOf_natCast_le (x : ℝ) : {k : ℕ | (k : ℝ) ≤ x}.Finite :=
  (Set.finite_Iic (Nat.floor x)).subset fun _ hk ↦ Nat.le_floor hk

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α)
    (f : α → Set β) : (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans (Nat.add_le_add_left ih (f a).ncard)

/-- Counting function $\mathrm{scp}(x)$ giving the number of natural numbers `k ≤ x` that can be
represented as a sum of consecutive prime squares. -/
noncomputable def consecPrimeSqCount (x : ℝ) : ℕ :=
  {k : ℕ | (k : ℝ) ≤ x ∧ IsConsecPrimeSqSum k}.ncard

/-- Unfolding equation for `consecPrimeSqCount`. -/
theorem consecPrimeSqCount_def (x : ℝ) :
    consecPrimeSqCount x = {k : ℕ | (k : ℝ) ≤ x ∧ IsConsecPrimeSqSum k}.ncard := by
  rfl

/-- For every real threshold `x`, the set of consecutive prime square sums not exceeding `x` is
finite. -/
theorem finite_setOf_le_and_isConsecPrimeSqSum (x : ℝ) :
    {k : ℕ | (k : ℝ) ≤ x ∧ IsConsecPrimeSqSum k}.Finite :=
  (finite_setOf_natCast_le x).subset fun _ hk ↦ hk.1

@[simp, grind =]
theorem consecPrimeSqCount_of_lt_four {x : ℝ} (hx : x < 4) : consecPrimeSqCount x = 0 := by
  rw [consecPrimeSqCount]
  suffices {k : ℕ | (k : ℝ) ≤ x ∧ IsConsecPrimeSqSum k} = ∅ by simp [this]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hkx hk
  have h4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast four_le_of_isConsecPrimeSqSum hk
  linarith

/-- The counting function `consecPrimeSqCount` is monotone on `ℝ`. -/
theorem monotone_consecPrimeSqCount : Monotone consecPrimeSqCount := by
  intro x y hxy
  exact Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1.trans hxy, hk.2⟩)
    (finite_setOf_le_and_isConsecPrimeSqSum y)

/-- For nonnegative real thresholds `0 ≤ x`, `consecPrimeSqCount x` agrees with its value at
`Nat.floor x`. -/
theorem consecPrimeSqCount_eq_floor {x : ℝ} (hx : 0 ≤ x) :
    consecPrimeSqCount x = consecPrimeSqCount (Nat.floor x) := by
  rw [consecPrimeSqCount, consecPrimeSqCount]
  congr 1
  ext k
  simp [Nat.le_floor_iff hx]

/-- Counting function $\mathrm{scp}_m(x)$ giving the number of natural numbers `k ≤ x` that can be
represented as a sum of `m` consecutive prime squares. -/
noncomputable def consecPrimeSqLenCount (m : ℕ) (x : ℝ) : ℕ :=
  {k : ℕ | (k : ℝ) ≤ x ∧ ∃ n : ℕ, consecPrimeSqSum n m = k}.ncard

/-- Unfolding equation for `consecPrimeSqLenCount`. -/
theorem consecPrimeSqLenCount_def (m : ℕ) (x : ℝ) :
    consecPrimeSqLenCount m x =
      {k : ℕ | (k : ℝ) ≤ x ∧ ∃ n : ℕ, consecPrimeSqSum n m = k}.ncard := by
  rfl

/-- For every positive length `1 ≤ m`, `consecPrimeSqLenCount m x` equals the cardinality of the
set of starting prime indices `n` whose sum `consecPrimeSqSum n m` is at most `x`. -/
theorem consecPrimeSqLenCount_eq_ncard_indices {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    consecPrimeSqLenCount m x = {n : ℕ | (consecPrimeSqSum n m : ℝ) ≤ x}.ncard := by
  rw [consecPrimeSqLenCount]
  have himg : {k : ℕ | (k : ℝ) ≤ x ∧ ∃ n : ℕ, consecPrimeSqSum n m = k} =
      (fun n ↦ consecPrimeSqSum n m) '' {n : ℕ | (consecPrimeSqSum n m : ℝ) ≤ x} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hkx, n, rfl⟩
      exact ⟨n, hkx, rfl⟩
    · rintro ⟨n, hnx, rfl⟩
      exact ⟨hnx, n, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ (strictMono_consecPrimeSqSum_left hm).injective]

/-- For every positive length `1 ≤ m` and real threshold `x`, only finitely many starting prime
indices `n` satisfy `(consecPrimeSqSum n m : ℝ) ≤ x`. -/
theorem finite_setOf_consecPrimeSqSum_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    {n : ℕ | (consecPrimeSqSum n m : ℝ) ≤ x}.Finite := by
  refine (Set.finite_Iic (Nat.floor x)).subset fun n hn ↦ ?_
  exact (lt_of_consecPrimeSqSum_le hm (Nat.le_floor hn)).le

/-- For positive length `1 ≤ m`, the `n`-th sum of `m` consecutive prime squares is at most `x`
if and only if `n < consecPrimeSqLenCount m x`. -/
theorem consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount {m n : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    (consecPrimeSqSum n m : ℝ) ≤ x ↔ n < consecPrimeSqLenCount m x := by
  rw [consecPrimeSqLenCount_eq_ncard_indices hm x]
  have hmono : Monotone fun i ↦ (consecPrimeSqSum i m : ℝ) :=
    Nat.mono_cast.comp (strictMono_consecPrimeSqSum_left hm).monotone
  constructor
  · intro hn
    have hsub : (Finset.range (n + 1) : Set ℕ) ⊆ {i : ℕ | (consecPrimeSqSum i m : ℝ) ≤ x} := by
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (hmono hle).trans hn
    have hcard := Set.ncard_le_ncard hsub (finite_setOf_consecPrimeSqSum_le hm x)
    rw [Set.ncard_coe_finset, Finset.card_range] at hcard
    omega
  · intro hlt
    by_contra hnotle
    have hsub : {i : ℕ | (consecPrimeSqSum i m : ℝ) ≤ x} ⊆ (Finset.range n : Set ℕ) := by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hni
      exact hnotle ((hmono (Nat.le_of_not_lt hni)).trans hi)
    have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet (Finset.range n))
    rw [Set.ncard_coe_finset, Finset.card_range] at hcard
    omega

/-- For positive length `1 ≤ m`, `consecPrimeSqLenCount m x = 0` if and only if `x` is strictly
smaller than the initial sum `consecPrimeSqSum 0 m`. -/
theorem consecPrimeSqLenCount_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    consecPrimeSqLenCount m x = 0 ↔ x < (consecPrimeSqSum 0 m : ℝ) := by
  have h := @consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount m 0 hm x
  constructor
  · intro hz
    by_contra hle
    have hlt := h.mp (not_lt.mp hle)
    omega
  · intro hlt
    by_contra hne
    have hle := h.mpr (Nat.pos_of_ne_zero hne)
    linarith

/-- For positive length `1 ≤ m`, `0 < consecPrimeSqLenCount m x` if and only if the initial sum
`consecPrimeSqSum 0 m` does not exceed `x`. -/
theorem consecPrimeSqLenCount_pos_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    0 < consecPrimeSqLenCount m x ↔ (consecPrimeSqSum 0 m : ℝ) ≤ x :=
  (consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount hm).symm

/-- Two-sided sandwich bounds associated with a positive count `1 ≤ consecPrimeSqLenCount m x`
for positive block length `1 ≤ m`: the last admissible sum at index `consecPrimeSqLenCount m x - 1`
is bounded below by `m` copies of its leading prime square and bounded above by `x`, whereas both
the next sum of length `m` and the extended sum of length `m + 1` strictly exceed `x`. -/
theorem consecPrimeSqSum_sandwich_of_lenCount_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hn : 1 ≤ consecPrimeSqLenCount m x) :
    m * (Nat.nth Nat.Prime (consecPrimeSqLenCount m x - 1)) ^ 2 ≤
        consecPrimeSqSum (consecPrimeSqLenCount m x - 1) m ∧
      (consecPrimeSqSum (consecPrimeSqLenCount m x - 1) m : ℝ) ≤ x ∧
      x < (consecPrimeSqSum (consecPrimeSqLenCount m x) m : ℝ) ∧
      x < (consecPrimeSqSum (consecPrimeSqLenCount m x - 1) (m + 1) : ℝ) := by
  set N := consecPrimeSqLenCount m x
  have hle : (consecPrimeSqSum (N - 1) m : ℝ) ≤ x :=
    (consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount hm).mpr (by omega)
  have hgt : x < (consecPrimeSqSum N m : ℝ) := by
    by_contra hnotlt
    have hlt := (consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount hm).mp (not_lt.mp hnotlt)
    omega
  have hext : consecPrimeSqSum N m ≤ consecPrimeSqSum (N - 1) (m + 1) := by
    have hsplit : consecPrimeSqSum (N - 1) (1 + m) =
        consecPrimeSqSum (N - 1) 1 + consecPrimeSqSum (N - 1 + 1) m :=
      consecPrimeSqSum_add (N - 1) 1 m
    rw [Nat.add_comm 1 m, Nat.sub_add_cancel hn] at hsplit
    omega
  exact ⟨mul_nth_prime_sq_le_consecPrimeSqSum (N - 1) m, hle, hgt,
    hgt.trans_le (by exact_mod_cast hext)⟩

/-- For every length `m`, `consecPrimeSqLenCount m` is monotone on `ℝ`. -/
theorem monotone_consecPrimeSqLenCount (m : ℕ) : Monotone (consecPrimeSqLenCount m) := by
  intro x y hxy
  refine Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1.trans hxy, hk.2⟩) ?_
  exact (finite_setOf_natCast_le y).subset fun _ hk ↦ hk.1

/-- For every real threshold `x`, `m ↦ consecPrimeSqLenCount m x` is antitone on `Set.Ici 1`. -/
theorem antitoneOn_consecPrimeSqLenCount (x : ℝ) :
    AntitoneOn (fun m ↦ consecPrimeSqLenCount m x) (Set.Ici 1) := by
  intro m₁ hm₁ m₂ hm₂ hm
  dsimp only
  rw [consecPrimeSqLenCount_eq_ncard_indices hm₂ x, consecPrimeSqLenCount_eq_ncard_indices hm₁ x]
  refine Set.ncard_le_ncard (fun n hn ↦ ?_) (finite_setOf_consecPrimeSqSum_le hm₁ x)
  rw [Set.mem_ofPred_eq] at hn ⊢
  have hle : consecPrimeSqSum n m₁ ≤ consecPrimeSqSum n m₂ :=
    (strictMono_consecPrimeSqSum_right n).monotone hm
  exact (Nat.cast_le.mpr hle).trans hn

@[simp, grind =]
theorem consecPrimeSqLenCount_one (x : ℝ) :
    consecPrimeSqLenCount 1 x = (Nat.floor (Real.sqrt x)).primeCounting := by
  rw [consecPrimeSqLenCount_eq_ncard_indices le_rfl x]
  suffices {n : ℕ | (consecPrimeSqSum n 1 : ℝ) ≤ x} =
      (Finset.range (Nat.floor (Real.sqrt x)).primeCounting : Set ℕ) by
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  ext n
  simp only [Set.mem_ofPred_eq, consecPrimeSqSum_one, Nat.cast_pow, Finset.mem_coe,
    Finset.mem_range]
  have hp2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n)
  have hp_pos : 0 < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (show 0 < _ by omega)
  rw [← Real.le_sqrt' hp_pos, ← Nat.le_floor_iff' (by omega), ← Nat.lt_succ_iff,
    ← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
  rfl

/-- For every positive length `1 ≤ m` and real threshold `x`, the fixed-length count
`consecPrimeSqLenCount m x` is at most the total count `consecPrimeSqCount x`. -/
theorem consecPrimeSqLenCount_le_consecPrimeSqCount {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    consecPrimeSqLenCount m x ≤ consecPrimeSqCount x := by
  refine Set.ncard_le_ncard ?_ (finite_setOf_le_and_isConsecPrimeSqSum x)
  rintro k ⟨hkx, n, rfl⟩
  exact ⟨hkx, n, m, hm, rfl⟩

/-- The number of prime squares at most `x`, given by `(Nat.floor (Real.sqrt x)).primeCounting`,
never exceeds `consecPrimeSqCount x`. -/
theorem primeCounting_sqrt_le_consecPrimeSqCount (x : ℝ) :
    (Nat.floor (Real.sqrt x)).primeCounting ≤ consecPrimeSqCount x := by
  rw [← consecPrimeSqLenCount_one]
  exact consecPrimeSqLenCount_le_consecPrimeSqCount le_rfl x

/-- Finite-length union bound: if `consecPrimeSqLenCount m x = 0` for all `M < m`, then
`consecPrimeSqCount x` is bounded above by the sum of `consecPrimeSqLenCount m x` over
`1 ≤ m ≤ M`. -/
theorem consecPrimeSqCount_le_sum_consecPrimeSqLenCount {x : ℝ} {M : ℕ}
    (hM : ∀ m : ℕ, M < m → consecPrimeSqLenCount m x = 0) :
    consecPrimeSqCount x ≤ ∑ m ∈ Finset.Icc 1 M, consecPrimeSqLenCount m x := by
  let B : ℕ → Set ℕ := fun m ↦ {k : ℕ | (k : ℝ) ≤ x ∧ ∃ n : ℕ, consecPrimeSqSum n m = k}
  have hBfin : ∀ m : ℕ, (B m).Finite :=
    fun m ↦ (finite_setOf_natCast_le x).subset fun _ hk ↦ hk.1
  have hsub : {k : ℕ | (k : ℝ) ≤ x ∧ IsConsecPrimeSqSum k} ⊆ ⋃ m ∈ Finset.Icc 1 M, B m := by
    rintro k ⟨hkx, n, m, hm, rfl⟩
    have hmM : m ≤ M := by
      by_contra hgt
      have hpos : 0 < consecPrimeSqLenCount m x :=
        (Set.ncard_pos (hBfin m)).mpr ⟨consecPrimeSqSum n m, hkx, n, rfl⟩
      have hz := hM m (Nat.lt_of_not_ge hgt)
      omega
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm, hmM⟩) ⟨hkx, n, rfl⟩
  have hunion_fin : (⋃ m ∈ Finset.Icc 1 M, B m).Finite :=
    (Finset.finite_toSet (Finset.Icc 1 M)).biUnion fun m _ ↦ hBfin m
  exact (Set.ncard_le_ncard hsub hunion_fin).trans (ncard_biUnion_finset_le (Finset.Icc 1 M) B)

/-- Explicit length cutoff $M(x) = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ bounding the
number of summands in any consecutive prime square sum below `x` for sufficiently large `x`. -/
noncomputable def consecPrimeSqLenCutoff (x : ℝ) : ℕ :=
  Nat.floor ((108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ))

/-- Unfolding equation for `consecPrimeSqLenCutoff`. -/
theorem consecPrimeSqLenCutoff_def (x : ℝ) :
    consecPrimeSqLenCutoff x =
      Nat.floor ((108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)) := by
  rfl

end CountingFunctions

end Papers.arxiv_2101_07558
