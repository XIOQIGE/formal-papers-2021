module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Two Identities",
   arXiv:2104.10346 (v1), https://arxiv.org/abs/2104.10346. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutation and Binomial Identities

This module formalizes the combinatorial definitions, background identities, conjectures, and
the first main theorem of Junyao Pan, *Two Identities* (`arXiv:2104.10346v1`).

## Main declarations

- `Papers.arxiv_2104_10346.vandermonde_identity`: Vandermonde's binomial identity.
- `Papers.arxiv_2104_10346.li_shanlan_identity`: Li Shanlan's binomial identity.
- `Papers.arxiv_2104_10346.perm_diff_basic`: the elementary difference identity for falling
  factorials $P^k_n - P^k_{n-m}$.
- `Papers.arxiv_2104_10346.IsGroupFactorization`,
  `Papers.arxiv_2104_10346.isGroupFactorization_def`,
  `Papers.arxiv_2104_10346.isGroupFactorization_iff`,
  `Papers.arxiv_2104_10346.isGroupFactorization_iff_ncard`,
  `Papers.arxiv_2104_10346.IsPerfectGroupCode`,
  `Papers.arxiv_2104_10346.isPerfectGroupCode_def`,
  `Papers.arxiv_2104_10346.isPerfectGroupCode_iff`: group factorization ($\lambda G = XY$
  using `Set.encard`) and perfect group code ($\lambda = 1$).
- `Papers.arxiv_2104_10346.hasGreenLiebeckCycleType`,
  `Papers.arxiv_2104_10346.hasGreenLiebeckCycleType_def`,
  `Papers.arxiv_2104_10346.hasGreenLiebeckCycleType_iff`,
  `Papers.arxiv_2104_10346.greenLiebeckConjecture`,
  `Papers.arxiv_2104_10346.greenLiebeckConjecture_def`,
  `Papers.arxiv_2104_10346.greenLiebeckConjecture_iff`: cycle-type condition and formal
  statement of Green–Liebeck Conjecture 2.3 (``) using `TauCeti.youngSubgroup`
  and `Nat.Partition.twoRow`.
- `Papers.arxiv_2104_10346.permutationDifferenceConjecture`,
  `Papers.arxiv_2104_10346.permutationDifferenceConjecture_def`,
  `Papers.arxiv_2104_10346.permutationDifferenceConjecture_iff`: formal statement of
  Conjecture 1.2 (``).
- `Papers.arxiv_2104_10346.permutation_identity`: Theorem 1.3 (``), proved by
  induction on $k$ following Section 2 of the paper.
- `Papers.arxiv_2104_10346.permutationDifferenceConjecture_case_eq`: proof of the $i = k$
  case of Conjecture 1.2 (``) from `permutation_identity`.
- `Papers.arxiv_2104_10346.permutation_identity_nonvacuous`,
  `Papers.arxiv_2104_10346.hasGreenLiebeckCycleType_swap_fin3`,
  `Papers.arxiv_2104_10346.isPerfectGroupCode_swap_fin3`: unconditional non-degenerate
  non-vacuity witnesses.

## Source correspondence

- `main.tex` lines 149–173 (Section 1: standing definitions,
  Vandermonde, Li Shanlan, permutation difference identity, Conjecture ``,
  Conjecture ``, Theorem ``).
- `main.tex` lines 200–222 (Section 2: Proof of Theorem 1.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_10346

open Finset

private theorem range_succ_eq_Icc_zero (k : ℕ) : range (k + 1) = Icc 0 k := by
  ext x
  simp only [mem_range, mem_Icc]
  omega

private theorem sum_Icc_triangle_swap {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → ℕ → α) :
    ∑ r ∈ Icc 0 k, ∑ m ∈ Icc r k, f r m = ∑ m ∈ Icc 0 k, ∑ r ∈ Icc 0 m, f r m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h
    cases p₁
    cases p₂
    cases h
    rfl
  · intro q hq
    simp only [mem_sigma, mem_Icc] at hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_Icc]
    omega
  · intro p _
    rfl

/-- Vandermonde's identity: $\binom{m+n}{k} = \sum_{r=0}^k \binom{m}{r} \binom{n}{k-r}$. -/
theorem vandermonde_identity (m n k : ℕ) :
    (m + n).choose k = ∑ r ∈ range (k + 1), m.choose r * n.choose (k - r) := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j)]

/-- Li Shanlan's identity:
$\binom{n+k}{k}^2 = \sum_{r=0}^k \binom{k}{r}^2 \binom{n+2k-r}{2k}$. -/
theorem li_shanlan_identity (n k : ℕ) :
    (n + k).choose k ^ 2 =
      ∑ r ∈ range (k + 1), k.choose r ^ 2 * (n + 2 * k - r).choose (2 * k) := by
  have hterm : ∀ r ∈ range (k + 1),
      (n + 2 * k - r).choose (2 * k) =
        ∑ m ∈ Icc r k, (k - r).choose (m - r) * (n + k).choose (k + m) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsplit : n + 2 * k - r = (k - r) + (n + k) := by omega
    rw [hsplit, vandermonde_identity]
    have hsub : ∑ s ∈ range (2 * k + 1), (k - r).choose s * (n + k).choose (2 * k - s) =
        ∑ s ∈ range (k + 1 - r), (k - r).choose s * (n + k).choose (2 * k - s) := by
      symm
      refine sum_subset (range_mono (by omega : k + 1 - r ≤ 2 * k + 1)) ?_
      intro s _ hs
      have hgt : k - r < s := by
        have : ¬ s < k + 1 - r := fun h => hs (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    rw [hsub]
    refine sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
    · intro s hs
      have hsr : s ≤ k - r := by
        have := mem_range.mp hs
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : s₁ ≤ k - r := by
        have := mem_range.mp hs₁
        omega
      have h2 : s₂ ≤ k - r := by
        have := mem_range.mp hs₂
        omega
      omega
    · intro m hm
      rcases mem_Icc.mp hm with ⟨hrm, hmk⟩
      exact ⟨k - m, mem_range.mpr (by omega), by omega⟩
    · intro s hs
      have hsr : s ≤ k - r := by
        have := mem_range.mp hs
        omega
      have hsym : (k - r).choose (k - s - r) = (k - r).choose s := by
        have hsub_eq : (k - r) - s = k - s - r := by omega
        rw [← hsub_eq, Nat.choose_symm hsr]
      have h2k : 2 * k - s = k + (k - s) := by omega
      rw [hsym, h2k]
  have hdouble :
      ∑ r ∈ range (k + 1), k.choose r ^ 2 * (n + 2 * k - r).choose (2 * k) =
        ∑ r ∈ Icc 0 k, ∑ m ∈ Icc r k,
          k.choose r * k.choose m * m.choose r * (n + k).choose (k + m) := by
    rw [← range_succ_eq_Icc_zero]
    refine sum_congr rfl fun r hr => ?_
    rw [hterm r hr, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rcases mem_Icc.mp hm with ⟨hrm, _⟩
    have hmul := Nat.choose_mul (n := k) (k := m) (s := r) hrm
    calc
      k.choose r ^ 2 * ((k - r).choose (m - r) * (n + k).choose (k + m))
        = k.choose r * (k.choose r * (k - r).choose (m - r)) * (n + k).choose (k + m) := by ring
      _ = k.choose r * (k.choose m * m.choose r) * (n + k).choose (k + m) := by rw [← hmul]
      _ = k.choose r * k.choose m * m.choose r * (n + k).choose (k + m) := by ring
  rw [hdouble, sum_Icc_triangle_swap]
  have hinner : ∀ m ∈ Icc 0 k,
      ∑ r ∈ Icc 0 m, k.choose r * k.choose m * m.choose r * (n + k).choose (k + m) =
        (n + k).choose k * (n.choose m * k.choose (k - m)) := by
    intro m hm
    rcases mem_Icc.mp hm with ⟨_, hmk⟩
    have hsum_r : ∑ r ∈ Icc 0 m, k.choose r * k.choose m * m.choose r * (n + k).choose (k + m) =
        k.choose m * (n + k).choose (k + m) *
          ∑ r ∈ range (m + 1), k.choose r * m.choose (m - r) := by
      rw [← range_succ_eq_Icc_zero, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [Nat.choose_symm hrm]
      ring
    rw [hsum_r, ← vandermonde_identity]
    have hmul2 : (n + k).choose (k + m) * (k + m).choose k =
        (n + k).choose k * n.choose m := by
      have hsub1 : n + k - k = n := Nat.add_sub_cancel n k
      have hsub2 : k + m - k = m := Nat.add_sub_cancel_left k m
      simpa [hsub1, hsub2] using
        Nat.choose_mul (n := n + k) (k := k + m) (s := k) (Nat.le_add_right k m)
    have hsym_km : (k + m).choose m = (k + m).choose k := by
      rw [← Nat.choose_symm (Nat.le_add_left m k), Nat.add_sub_cancel]
    rw [← Nat.choose_symm hmk]
    calc
      k.choose (k - m) * (n + k).choose (k + m) * (k + m).choose m
        = k.choose (k - m) * ((n + k).choose (k + m) * (k + m).choose k) := by rw [hsym_km]; ring
      _ = k.choose (k - m) * ((n + k).choose k * n.choose m) := by rw [hmul2]
      _ = (n + k).choose k * (n.choose m * k.choose (k - m)) := by ring
  refine Eq.symm ?_
  calc
    ∑ m ∈ Icc 0 k, ∑ r ∈ Icc 0 m,
        k.choose r * k.choose m * m.choose r * (n + k).choose (k + m)
      = ∑ m ∈ Icc 0 k, (n + k).choose k * (n.choose m * k.choose (k - m)) :=
        sum_congr rfl hinner
    _ = (n + k).choose k * ∑ m ∈ range (k + 1), n.choose m * k.choose (k - m) := by
        rw [← range_succ_eq_Icc_zero, ← mul_sum]
    _ = (n + k).choose k * (n + k).choose k := by rw [← vandermonde_identity]
    _ = (n + k).choose k ^ 2 := by ring

/-- Elementary permutation difference identity from Section 1:
$P^k_n - P^k_{n-m} = \sum_{r=1}^k \binom{k}{r} P^r_m P^{k-r}_{n-m}$ for $m \le n$. -/
theorem perm_diff_basic {m n k : ℕ} (hmn : m ≤ n) :
    n.descFactorial k - (n - m).descFactorial k =
      ∑ r ∈ Icc 1 k, k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) := by
  have hfull : n.descFactorial k =
      ∑ r ∈ range (k + 1), k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) := by
    have hsplit : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
    calc
      n.descFactorial k = (m + (n - m)).descFactorial k := by rw [← hsplit]
      _ = Nat.factorial k * (m + (n - m)).choose k :=
          Nat.descFactorial_eq_factorial_mul_choose _ _
      _ = Nat.factorial k * ∑ r ∈ range (k + 1), m.choose r * (n - m).choose (k - r) := by
          rw [vandermonde_identity]
      _ = ∑ r ∈ range (k + 1), k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
          have hfac : Nat.factorial k = k.choose r * Nat.factorial r * Nat.factorial (k - r) :=
            (Nat.choose_mul_factorial_mul_factorial hrk).symm
          calc
            Nat.factorial k * (m.choose r * (n - m).choose (k - r))
              = k.choose r * (Nat.factorial r * m.choose r) *
                  (Nat.factorial (k - r) * (n - m).choose (k - r)) := by
                rw [hfac]; ring
            _ = k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) := by
                rw [← Nat.descFactorial_eq_factorial_mul_choose,
                  ← Nat.descFactorial_eq_factorial_mul_choose]
  have h0 : ∑ r ∈ range (k + 1),
      k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) =
      (n - m).descFactorial k +
        ∑ r ∈ Icc 1 k, k.choose r * m.descFactorial r * (n - m).descFactorial (k - r) := by
    rw [sum_range_succ', Nat.choose_zero_right, Nat.descFactorial_zero, Nat.sub_zero,
      one_mul, one_mul, add_comm]
    congr 1
    refine sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      have := mem_range.mp hr
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h
      omega
    · intro r hr
      rcases mem_Icc.mp hr with ⟨hr1, hrk⟩
      exact ⟨r - 1, mem_range.mpr (by omega), by omega⟩
    · intro r _
      simp
  rw [hfull, h0, Nat.add_sub_cancel_left]

/-- Group factorization $\lambda G = XY$: for every element $g \in G$, there are precisely
$\lambda$ pairs $(x, y) \in X \times Y$ with $x y = g$, measured via `Set.encard` so that
infinite sets do not degenerate via `Set.ncard` junk values. -/
def IsGroupFactorization {G : Type*} [Mul G] (l : ℕ) (X Y : Set G) : Prop :=
  ∀ g : G, ({p : G × G | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g}).encard = l

/-- Definitional equality for `IsGroupFactorization`. -/
theorem isGroupFactorization_def {G : Type*} [Mul G] (l : ℕ) (X Y : Set G) :
    IsGroupFactorization l X Y =
      ∀ g : G, ({p : G × G | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g}).encard = l := by
  unfold IsGroupFactorization
  rfl

/-- Characterization of `IsGroupFactorization`. -/
@[simp, grind =]
theorem isGroupFactorization_iff {G : Type*} [Mul G] (l : ℕ) (X Y : Set G) :
    IsGroupFactorization l X Y ↔
      ∀ g : G, ({p : G × G | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g}).encard = l := by
  rw [isGroupFactorization_def]

/-- Over a finite group/magma `G`, `IsGroupFactorization l X Y` agrees with `Set.ncard = l`. -/
theorem isGroupFactorization_iff_ncard {G : Type*} [Mul G] [Finite G] (l : ℕ) (X Y : Set G) :
    IsGroupFactorization l X Y ↔
      ∀ g : G, ({p : G × G | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g}).ncard = l := by
  rw [isGroupFactorization_iff]
  refine forall_congr' fun g => ?_
  have hfin : ({p : G × G | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g}).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq, Nat.cast_inj]

/-- Perfect group code ($1 \cdot G = X Y$): every element $g \in G$ has a unique factorization
$g = x y$ with $(x, y) \in X \times Y$. -/
def IsPerfectGroupCode {G : Type*} [Mul G] (X Y : Set G) : Prop :=
  IsGroupFactorization 1 X Y

/-- Definitional equality for `IsPerfectGroupCode`. -/
theorem isPerfectGroupCode_def {G : Type*} [Mul G] (X Y : Set G) :
    IsPerfectGroupCode X Y = IsGroupFactorization 1 X Y := by
  unfold IsPerfectGroupCode
  rfl

/-- Characterization of `IsPerfectGroupCode`. -/
@[simp, grind =]
theorem isPerfectGroupCode_iff {G : Type*} [Mul G] (X Y : Set G) :
    IsPerfectGroupCode X Y ↔ IsGroupFactorization 1 X Y := by
  rw [isPerfectGroupCode_def]

/-- Cycle-type condition in Green and Liebeck's conjecture: $\sigma \in S_n$ has full cycle type
(including fixed points as $1$-cycles) containing exactly one cycle of length $2^i$ for each
$0 \le i \le j$, and all other cycles have length at least $k + 1$. -/
def hasGreenLiebeckCycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) (j k : ℕ) : Prop :=
  (∀ i ≤ j, σ.fullCycleType.count (2 ^ i) = 1) ∧
    ∀ c ∈ σ.fullCycleType, (∃ i ≤ j, c = 2 ^ i) ∨ k + 1 ≤ c

/-- Definitional equality for `hasGreenLiebeckCycleType`. -/
theorem hasGreenLiebeckCycleType_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (j k : ℕ) :
    hasGreenLiebeckCycleType σ j k =
      ((∀ i ≤ j, σ.fullCycleType.count (2 ^ i) = 1) ∧
        ∀ c ∈ σ.fullCycleType, (∃ i ≤ j, c = 2 ^ i) ∨ k + 1 ≤ c) := by
  unfold hasGreenLiebeckCycleType
  rfl

/-- Characterization of `hasGreenLiebeckCycleType`. -/
@[simp, grind =]
theorem hasGreenLiebeckCycleType_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j k : ℕ) :
    hasGreenLiebeckCycleType σ j k ↔
      (∀ i ≤ j, σ.fullCycleType.count (2 ^ i) = 1) ∧
        ∀ c ∈ σ.fullCycleType, (∃ i ≤ j, c = 2 ^ i) ∨ k + 1 ≤ c := by
  rw [hasGreenLiebeckCycleType_def]

/-- Conjecture 1.1 (``, Green–Liebeck Conjecture 2.3): for $n > 2k$ and
$2^j \le k < 2^{j+1}$, a conjugacy class $X = x^{S_n}$ and the Young subgroup
`TauCeti.youngSubgroup (Nat.Partition.twoRow n k hkn.le)` satisfy $\lambda S_n = X Y_k$ for some
positive integer $\lambda$ if and only if $x$ satisfies `hasGreenLiebeckCycleType`. -/
def greenLiebeckConjecture : Prop :=
  ∀ (n k j : ℕ) (hkn : 2 * k < n), 2 ^ j ≤ k → k < 2 ^ (j + 1) →
    ∀ x : Equiv.Perm (Fin n),
      (∃ l : ℕ, 0 < l ∧
        IsGroupFactorization l {y | IsConj x y}
          (TauCeti.youngSubgroup (Nat.Partition.twoRow n k hkn.le) : Set _)) ↔
        hasGreenLiebeckCycleType x j k

/-- Definitional equality for `greenLiebeckConjecture`. -/
theorem greenLiebeckConjecture_def :
    greenLiebeckConjecture =
      ∀ (n k j : ℕ) (hkn : 2 * k < n), 2 ^ j ≤ k → k < 2 ^ (j + 1) →
        ∀ x : Equiv.Perm (Fin n),
          (∃ l : ℕ, 0 < l ∧
            IsGroupFactorization l {y | IsConj x y}
              (TauCeti.youngSubgroup (Nat.Partition.twoRow n k hkn.le) : Set _)) ↔
            hasGreenLiebeckCycleType x j k := by
  unfold greenLiebeckConjecture
  rfl

/-- Characterization of `greenLiebeckConjecture`. -/
theorem greenLiebeckConjecture_iff :
    greenLiebeckConjecture ↔
      ∀ (n k j : ℕ) (hkn : 2 * k < n), 2 ^ j ≤ k → k < 2 ^ (j + 1) →
        ∀ x : Equiv.Perm (Fin n),
          (∃ l : ℕ, 0 < l ∧
            IsGroupFactorization l {y | IsConj x y}
              (TauCeti.youngSubgroup (Nat.Partition.twoRow n k hkn.le) : Set _)) ↔
            hasGreenLiebeckCycleType x j k := by
  rw [greenLiebeckConjecture_def]

/-- Conjecture 1.2 (``): general two-parameter falling-factorial identity
proposed by Pan in Section 1. -/
def permutationDifferenceConjecture : Prop :=
  ∀ (k m n i : ℕ), 0 < k → 0 < m → 0 < n →
    1 < 2 * k → 2 * k ≤ n - m → 2 * k ≤ m → 1 ≤ i → i ≤ k →
    k.descFactorial (k - i) * ((n - k).descFactorial i - (n - k - m).descFactorial i) =
      m * ∑ r ∈ Icc 1 i, ∑ s ∈ Icc 0 (k - i),
        i.choose r * (k - i).choose s *
          (m - r - s - 1).descFactorial (r - 1) *
          (r + s - 1).descFactorial s *
          (n - k + r + s - m).descFactorial (i - r) *
          (k - r - s).descFactorial (k - i - s)

/-- Definitional equality for `permutationDifferenceConjecture`. -/
theorem permutationDifferenceConjecture_def :
    permutationDifferenceConjecture =
      ∀ (k m n i : ℕ), 0 < k → 0 < m → 0 < n →
        1 < 2 * k → 2 * k ≤ n - m → 2 * k ≤ m → 1 ≤ i → i ≤ k →
        k.descFactorial (k - i) * ((n - k).descFactorial i - (n - k - m).descFactorial i) =
          m * ∑ r ∈ Icc 1 i, ∑ s ∈ Icc 0 (k - i),
            i.choose r * (k - i).choose s *
              (m - r - s - 1).descFactorial (r - 1) *
              (r + s - 1).descFactorial s *
              (n - k + r + s - m).descFactorial (i - r) *
              (k - r - s).descFactorial (k - i - s) := by
  unfold permutationDifferenceConjecture
  rfl

/-- Characterization of `permutationDifferenceConjecture`. -/
theorem permutationDifferenceConjecture_iff :
    permutationDifferenceConjecture ↔
      ∀ (k m n i : ℕ), 0 < k → 0 < m → 0 < n →
        1 < 2 * k → 2 * k ≤ n - m → 2 * k ≤ m → 1 ≤ i → i ≤ k →
        k.descFactorial (k - i) * ((n - k).descFactorial i - (n - k - m).descFactorial i) =
          m * ∑ r ∈ Icc 1 i, ∑ s ∈ Icc 0 (k - i),
            i.choose r * (k - i).choose s *
              (m - r - s - 1).descFactorial (r - 1) *
              (r + s - 1).descFactorial s *
              (n - k + r + s - m).descFactorial (i - r) *
              (k - r - s).descFactorial (k - i - s) := by
  rw [permutationDifferenceConjecture_def]

/-- Base case $k = 1$ of Theorem 1.3 (Section 2, line 200). -/
private theorem permutation_identity_base {m n : ℕ} (hm : 2 ≤ m) (hnm : 1 ≤ n - m) :
    n.descFactorial 1 - (n - m).descFactorial 1 =
      m * ∑ r ∈ Icc 1 1,
        (1 : ℕ).choose r * (m - r - 1).descFactorial (r - 1) *
          (n - m + r).descFactorial (1 - r) := by
  rw [Icc_self, sum_singleton]
  simp only [Nat.descFactorial_one, Nat.choose_self, Nat.sub_self, Nat.descFactorial_zero, mul_one]
  omega

/-- Splitting off the $r = k + 1$ term from $\Gamma$ in the inductive step of Theorem 1.3
(Section 2, line 204). -/
private theorem gamma_split_last {k m n : ℕ} (hk : 1 ≤ k) :
    m * ∑ r ∈ Icc 1 (k + 1),
        (k + 1).choose r * (m - r - 1).descFactorial (r - 1) *
          (n - m + r).descFactorial (k + 1 - r) =
      m * (∑ r ∈ Icc 1 k,
        (k + 1).choose r * (m - r - 1).descFactorial (r - 1) *
          (n - m + r).descFactorial (k + 1 - r)) +
      m * (m - k - 2).descFactorial k := by
  have hins : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : k + 1 ∉ Icc 1 k := by simp
  have hsum : ∑ r ∈ Icc 1 (k + 1),
      (k + 1).choose r * (m - r - 1).descFactorial (r - 1) *
        (n - m + r).descFactorial (k + 1 - r) =
      (∑ r ∈ Icc 1 k,
        (k + 1).choose r * (m - r - 1).descFactorial (r - 1) *
          (n - m + r).descFactorial (k + 1 - r)) +
      (m - k - 2).descFactorial k := by
    rw [hins, sum_insert hnot, add_comm]
    simp only [Nat.choose_self, Nat.add_sub_cancel, Nat.sub_self, Nat.descFactorial_zero,
      one_mul, mul_one]
    have hsub : m - (k + 1) - 1 = m - k - 2 := by omega
    rw [hsub]
  rw [hsum, mul_add]

/-- Decomposition $\Gamma = \Gamma_1 + \Gamma_2 + m P^k_{m-k-2}$ using Pascal's identity and
$P^{k+1-r}_{n-m+r} = (n - m + r) P^{k-r}_{n-m+r-1}$ (Section 2, lines 204–206). -/
private theorem gamma_pascal_decomp {k m n : ℕ} (hk : 1 ≤ k) (hknm : k + 1 ≤ n - m) :
    m * ∑ r ∈ Icc 1 (k + 1),
        (k + 1).choose r * (m - r - 1).descFactorial (r - 1) *
          (n - m + r).descFactorial (k + 1 - r) =
      m * (∑ r ∈ Icc 1 k,
        k.choose r * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
          (n - m + r - 1).descFactorial (k - r)) +
      m * (∑ r ∈ Icc 1 k,
        k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
          (n - m + r - 1).descFactorial (k - r)) +
      m * (m - k - 2).descFactorial k := by
  rw [gamma_split_last hk]
  congr 1
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rcases mem_Icc.mp hr with ⟨hr1, hrk⟩
  have hpascal : (k + 1).choose r = k.choose (r - 1) + k.choose r :=
    Nat.choose_succ_left k r hr1
  have hdesc : (n - m + r).descFactorial (k + 1 - r) =
      (n - m + r) * (n - m + r - 1).descFactorial (k - r) := by
    have h1 : k + 1 - r = (k - r) + 1 := by omega
    have h2 : n - m + r = (n - m + r - 1) + 1 := by omega
    rw [h1]
    conv_lhs => rw [h2, Nat.succ_descFactorial_succ]
    rw [← h2]
  rw [hpascal, hdesc]
  ring

/-- Expansion $\Psi = P^{k+1}_n - P^{k+1}_{n-m} = (n - m)(P^k_{n-1} - P^k_{n-m-1}) + m P^k_{n-1}$
(Section 2, line 210). -/
private theorem psi_decomp {k m n : ℕ} (hknm : k + 1 ≤ n - m) :
    n.descFactorial (k + 1) - (n - m).descFactorial (k + 1) =
      (n - m) * ((n - 1).descFactorial k - (n - m - 1).descFactorial k) +
        m * (n - 1).descFactorial k := by
  have hn_pos : 1 ≤ n := by omega
  have hnm_pos : 1 ≤ n - m := by omega
  have hn_desc : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, Nat.succ_descFactorial_succ]
    rw [Nat.sub_add_cancel hn_pos]
  have hnm_desc : (n - m).descFactorial (k + 1) = (n - m) * (n - m - 1).descFactorial k := by
    conv_lhs => rw [← Nat.sub_add_cancel hnm_pos, Nat.succ_descFactorial_succ]
    rw [Nat.sub_add_cancel hnm_pos]
  have hle_desc : (n - m - 1).descFactorial k ≤ (n - 1).descFactorial k :=
    Nat.descFactorial_le k (by omega)
  have hle_mul : (n - m) * (n - m - 1).descFactorial k ≤ (n - m) * (n - 1).descFactorial k :=
    Nat.mul_le_mul_left (n - m) hle_desc
  rw [hn_desc, hnm_desc, Nat.mul_sub_left_distrib]
  have hn_split : n = (n - m) + m := by omega
  calc
    n * (n - 1).descFactorial k - (n - m) * (n - m - 1).descFactorial k
      = ((n - m) + m) * (n - 1).descFactorial k - (n - m) * (n - m - 1).descFactorial k := by
        rw [← hn_split]
    _ = ((n - m) * (n - 1).descFactorial k + m * (n - 1).descFactorial k) -
          (n - m) * (n - m - 1).descFactorial k := by
        congr 1
        ring
    _ = (n - m) * (n - 1).descFactorial k - (n - m) * (n - m - 1).descFactorial k +
          m * (n - 1).descFactorial k := Nat.sub_add_comm hle_mul

/-- Binomial absorption identity $\left(\binom{k}{r} + \binom{k}{r-1}\right) r =
(k + 1) \binom{k}{r-1}$ for $1 \le r$ (Section 2, line 216). -/
private theorem binomial_coeff_absorb {k r : ℕ} (hr : 1 ≤ r) :
    (k.choose r + k.choose (r - 1)) * r = (k + 1) * k.choose (r - 1) := by
  have hpascal : (k + 1).choose r = k.choose (r - 1) + k.choose r :=
    Nat.choose_succ_left k r hr
  have habsorb : (k + 1) * k.choose (r - 1) = (k + 1).choose r * r := by
    have h := Nat.add_one_mul_choose_eq k (r - 1)
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rwa [hr1] at h
  rw [add_comm, ← hpascal, habsorb]

/-- Re-indexing symmetry $\sum_{r=1}^k \binom{k}{r-1} P^{r-1}_{m-r-1} P^{k-r}_{n-m+r-1} =
\sum_{r=1}^k \binom{k}{r} P^{r-1}_{n-m+k-r} P^{k-r}_{m-k+r-2}$ via $r \mapsto k - r + 1$
(Section 2, lines 220–221). -/
private theorem reindex_symmetry {k m n : ℕ} (hkm : 2 * (k + 1) ≤ m) (hknm : k + 1 ≤ n - m) :
    ∑ r ∈ Icc 1 k,
        k.choose (r - 1) * (m - r - 1).descFactorial (r - 1) *
          (n - m + r - 1).descFactorial (k - r) =
      ∑ r ∈ Icc 1 k,
        k.choose r * (n - m + k - r).descFactorial (r - 1) *
          (m - k + r - 2).descFactorial (k - r) := by
  refine sum_bij (fun r _ => k - r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rcases mem_Icc.mp hr with ⟨hr1, hrk⟩
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ hr₁ r₂ hr₂ h
    rcases mem_Icc.mp hr₁ with ⟨_, hr1k⟩
    rcases mem_Icc.mp hr₂ with ⟨_, hr2k⟩
    omega
  · intro r hr
    rcases mem_Icc.mp hr with ⟨hr1, hrk⟩
    exact ⟨k - r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rcases mem_Icc.mp hr with ⟨hr1, hrk⟩
    have hsym : k.choose (r - 1) = k.choose (k - r + 1) := by
      have hsub : k - (r - 1) = k - r + 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega : r - 1 ≤ k)]
    have h1 : k - r + 1 - 1 = k - r := by omega
    have h2 : n - m + k - (k - r + 1) = n - m + r - 1 := by omega
    have h3 : m - k + (k - r + 1) - 2 = m - r - 1 := by omega
    have h4 : k - (k - r + 1) = r - 1 := by omega
    rw [hsym, h1, h2, h3, h4]
    ring

/-- Inductive proof of Theorem 1.3 on $k \ge 1$ for all $m, n$ with $2k \le m$ and
$k \le n - m$ (Section 2, lines 200–222). -/
private theorem permutation_identity_ind (k : ℕ) (hk : 1 ≤ k) :
    ∀ {m n : ℕ}, 2 * k ≤ m → k ≤ n - m →
      n.descFactorial k - (n - m).descFactorial k =
        m * ∑ r ∈ Icc 1 k,
          k.choose r * (m - r - 1).descFactorial (r - 1) * (n - m + r).descFactorial (k - r) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro m n hkm hknm
    exact permutation_identity_base hkm hknm
  | succ k hk ih =>
    intro m n hkm hknm
    have h_ih1 :
        m * ∑ r ∈ Icc 1 k,
            k.choose r * (m - r - 1).descFactorial (r - 1) *
              (n - 1 - m + r).descFactorial (k - r) =
          (n - 1).descFactorial k - (n - 1 - m).descFactorial k :=
      (ih (m := m) (n := n - 1) (by omega) (by omega)).symm
    have h_gamma1_split :
        m * (∑ r ∈ Icc 1 k,
            k.choose r * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)) =
          (n - m) * ((n - 1).descFactorial k - (n - m - 1).descFactorial k) +
            m * ∑ r ∈ Icc 1 k,
              k.choose r * r * (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r) := by
      have hterm : ∀ r ∈ Icc 1 k,
          k.choose r * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
            (n - m + r - 1).descFactorial (k - r) =
          (n - m) * (k.choose r * (m - r - 1).descFactorial (r - 1) *
            (n - 1 - m + r).descFactorial (k - r)) +
          k.choose r * r * (m - r - 1).descFactorial (r - 1) *
            (n - m + r - 1).descFactorial (k - r) := by
        intro r _
        have hidx : n - m + r - 1 = n - 1 - m + r := by omega
        rw [hidx]
        ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, mul_add]
      congr 1
      calc
        m * ((n - m) * ∑ r ∈ Icc 1 k,
            k.choose r * (m - r - 1).descFactorial (r - 1) *
              (n - 1 - m + r).descFactorial (k - r))
          = (n - m) * (m * ∑ r ∈ Icc 1 k,
              k.choose r * (m - r - 1).descFactorial (r - 1) *
                (n - 1 - m + r).descFactorial (k - r)) := by ring
        _ = (n - m) * ((n - 1).descFactorial k - (n - 1 - m).descFactorial k) := by rw [h_ih1]
        _ = (n - m) * ((n - 1).descFactorial k - (n - m - 1).descFactorial k) := by
            have hidx : n - 1 - m = n - m - 1 := by omega
            rw [hidx]
    have h_ih2 :
        (n - 1).descFactorial k - (m - k - 2).descFactorial k =
          (n - m + k + 1) * ∑ r ∈ Icc 1 k,
            k.choose r * (n - m + k - r).descFactorial (r - 1) *
              (m - k + r - 2).descFactorial (k - r) := by
      have hsub1 : (n - 1) - (n - m + k + 1) = m - k - 2 := by omega
      have h := ih (m := n - m + k + 1) (n := n - 1) (by omega) (by omega)
      rw [hsub1] at h
      rw [h]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      have hsub2 : n - m + k + 1 - r - 1 = n - m + k - r := by omega
      have hsub3 : m - k - 2 + r = m - k + r - 2 := by omega
      rw [hsub2, hsub3]
    have h_rem :
        m * (∑ r ∈ Icc 1 k,
            k.choose r * r * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)) +
          m * (∑ r ∈ Icc 1 k,
            k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)) +
          m * (m - k - 2).descFactorial k =
        m * (n - 1).descFactorial k := by
      have hcomb :
          (∑ r ∈ Icc 1 k,
            k.choose r * r * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)) +
          (∑ r ∈ Icc 1 k,
            k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)) =
          (n - m + k + 1) * ∑ r ∈ Icc 1 k,
            k.choose (r - 1) * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun r hr => ?_
        rcases mem_Icc.mp hr with ⟨hr1, _⟩
        have habs := binomial_coeff_absorb (k := k) hr1
        calc
          k.choose r * r * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r) +
            k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
              (n - m + r - 1).descFactorial (k - r)
            = ((k.choose r + k.choose (r - 1)) * r + (n - m) * k.choose (r - 1)) *
                (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r) := by ring
          _ = ((k + 1) * k.choose (r - 1) + (n - m) * k.choose (r - 1)) *
                (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r) := by rw [habs]
          _ = (n - m + k + 1) *
                (k.choose (r - 1) * (m - r - 1).descFactorial (r - 1) *
                  (n - m + r - 1).descFactorial (k - r)) := by ring
      have hle_desc2 : (m - k - 2).descFactorial k ≤ (n - 1).descFactorial k :=
        Nat.descFactorial_le k (by omega)
      calc
        m * (∑ r ∈ Icc 1 k,
              k.choose r * r * (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r)) +
            m * (∑ r ∈ Icc 1 k,
              k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r)) +
            m * (m - k - 2).descFactorial k
          = m * ((∑ r ∈ Icc 1 k,
              k.choose r * r * (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r)) +
              (∑ r ∈ Icc 1 k,
                k.choose (r - 1) * (n - m + r) * (m - r - 1).descFactorial (r - 1) *
                  (n - m + r - 1).descFactorial (k - r))) +
            m * (m - k - 2).descFactorial k := by rw [mul_add]
        _ = m * ((n - m + k + 1) * ∑ r ∈ Icc 1 k,
              k.choose (r - 1) * (m - r - 1).descFactorial (r - 1) *
                (n - m + r - 1).descFactorial (k - r)) +
            m * (m - k - 2).descFactorial k := by rw [hcomb]
        _ = m * ((n - m + k + 1) * ∑ r ∈ Icc 1 k,
              k.choose r * (n - m + k - r).descFactorial (r - 1) *
                (m - k + r - 2).descFactorial (k - r)) +
            m * (m - k - 2).descFactorial k := by rw [reindex_symmetry hkm hknm]
        _ = m * ((n - 1).descFactorial k - (m - k - 2).descFactorial k) +
            m * (m - k - 2).descFactorial k := by rw [← h_ih2]
        _ = m * ((n - 1).descFactorial k - (m - k - 2).descFactorial k +
              (m - k - 2).descFactorial k) := by rw [← mul_add]
        _ = m * (n - 1).descFactorial k := by rw [Nat.sub_add_cancel hle_desc2]
    rw [psi_decomp hknm, gamma_pascal_decomp hk hknm, h_gamma1_split]
    linarith

/-- Theorem 1.3 (``): for positive integers $m < n$ and any integer $k$ with
$1 < 2k \le m$ and $k \le n - m$,
$$P^k_n - P^k_{n-m} = m \sum_{r=1}^k \binom{k}{r} P^{r-1}_{m-r-1} P^{k-r}_{n-m+r}.$$ -/
theorem permutation_identity {m n k : ℕ}
    (hk1 : 1 < 2 * k) (hkm : 2 * k ≤ m) (hknm : k ≤ n - m) :
    n.descFactorial k - (n - m).descFactorial k =
      m * ∑ r ∈ Icc 1 k,
        k.choose r * (m - r - 1).descFactorial (r - 1) * (n - m + r).descFactorial (k - r) := by
  have hk_pos : 1 ≤ k := by omega
  exact permutation_identity_ind k hk_pos hkm hknm

/-- The $i = k$ case of Conjecture 1.2 (``), confirmed in Section 1 (`main.tex:170`)
as a direct consequence of Theorem 1.3 (`permutation_identity` applied to $n - k$). -/
theorem permutationDifferenceConjecture_case_eq {k m n : ℕ}
    (hk1 : 1 < 2 * k) (hknm : 2 * k ≤ n - m) (hkm : 2 * k ≤ m) :
    k.descFactorial (k - k) * ((n - k).descFactorial k - (n - k - m).descFactorial k) =
      m * ∑ r ∈ Icc 1 k, ∑ s ∈ Icc 0 (k - k),
        k.choose r * (k - k).choose s *
          (m - r - s - 1).descFactorial (r - 1) *
          (r + s - 1).descFactorial s *
          (n - k + r + s - m).descFactorial (k - r) *
          (k - r - s).descFactorial (k - k - s) := by
  have h1 : k ≤ (n - k) - m := by omega
  have hid := permutation_identity (m := m) (n := n - k) (k := k) hk1 hkm h1
  simp only [Nat.sub_self, Nat.descFactorial_zero, one_mul, Icc_self, sum_singleton,
    Nat.choose_zero_right, mul_one, add_zero, Nat.sub_zero]
  rw [hid]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have hsub : n - k - m + r = n - k + r - m := by omega
  rw [hsub]

/-- Unconditional non-degenerate non-vacuity witness for `permutation_identity` on the
parameter triples $(m, n, k) = (4, 6, 2)$ and $(6, 10, 3)$. -/
theorem permutation_identity_nonvacuous :
    ((6 : ℕ).descFactorial 2 - (6 - 4 : ℕ).descFactorial 2 =
      4 * ∑ r ∈ Icc 1 2,
        (2 : ℕ).choose r * (4 - r - 1).descFactorial (r - 1) *
          (6 - 4 + r).descFactorial (2 - r)) ∧
    ((10 : ℕ).descFactorial 3 - (10 - 6 : ℕ).descFactorial 3 =
      6 * ∑ r ∈ Icc 1 3,
        (3 : ℕ).choose r * (6 - r - 1).descFactorial (r - 1) *
          (10 - 6 + r).descFactorial (3 - r)) :=
  ⟨permutation_identity (m := 4) (n := 6) (k := 2) (by omega) (by omega) (by omega),
   permutation_identity (m := 6) (n := 10) (k := 3) (by omega) (by omega) (by omega)⟩

/-- Unconditional non-degenerate non-vacuity witness for `hasGreenLiebeckCycleType`: the
transposition $(1\;2) \in S_3$ has full cycle type $\{1, 2\}$, satisfying
`hasGreenLiebeckCycleType _ 0 1` ($n = 3 > 2 \cdot 1$, $2^0 \le 1 < 2^1$). -/
theorem hasGreenLiebeckCycleType_swap_fin3 :
    hasGreenLiebeckCycleType (Equiv.swap (1 : Fin 3) 2) 0 1 := by
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsupp_eq : σ.support = {1, 2} := by
    ext x
    fin_cases x <;> simp [σ]
  have hsupp : σ.support.card = 2 := by
    rw [hsupp_eq]
    decide
  have hcnt1 : σ.fullCycleType.count 1 = 1 := by
    rw [Equiv.Perm.count_one_fullCycleType, Fintype.card_fin, hsupp]
  have hsum : σ.fullCycleType.sum = 3 := by
    rw [Equiv.Perm.sum_fullCycleType, Fintype.card_fin]
  have hmem1 : (1 : ℕ) ∈ σ.fullCycleType :=
    Multiset.count_pos.mp (by omega)
  rcases Multiset.exists_cons_of_mem hmem1 with ⟨m, hm⟩
  have hm_sum : m.sum = 2 := by
    rw [hm, Multiset.sum_cons] at hsum
    omega
  have hm_ge2 : ∀ c ∈ m, 2 ≤ c := by
    intro c hc
    have hcmem : c ∈ σ.fullCycleType := by
      rw [hm]
      exact Multiset.mem_cons_of_mem hc
    have hpos := Equiv.Perm.pos_of_mem_fullCycleType hcmem
    have hc1 : c ≠ 1 := by
      intro hceq
      subst hceq
      rw [hm, Multiset.count_cons_self] at hcnt1
      have : 1 ≤ m.count 1 := Multiset.count_pos.mpr hc
      omega
    omega
  have hm_eq : m = {2} := by
    rcases Multiset.empty_or_exists_mem m with rfl | ⟨c, hc⟩
    · simp at hm_sum
    · rcases Multiset.exists_cons_of_mem hc with ⟨m', rfl⟩
      have hc2 : 2 ≤ c := hm_ge2 c (Multiset.mem_cons_self c m')
      have hm'_sum : m'.sum = 0 := by
        rw [Multiset.sum_cons] at hm_sum
        omega
      have hm'_empty : m' = 0 := by
        rcases Multiset.empty_or_exists_mem m' with rfl | ⟨d, hd⟩
        · rfl
        · exfalso
          have hd2 : 2 ≤ d := hm_ge2 d (Multiset.mem_cons_of_mem hd)
          rcases Multiset.exists_cons_of_mem hd with ⟨m'', rfl⟩
          rw [Multiset.sum_cons] at hm'_sum
          omega
      subst hm'_empty
      rw [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hm_sum
      subst hm_sum
      rfl
  have hct : σ.fullCycleType = {1, 2} := by
    rw [hm, hm_eq]
    rfl
  rw [hasGreenLiebeckCycleType, hct]
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    decide
  · intro c hc
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ⟨0, le_rfl, rfl⟩
    · exact Or.inr (by omega)

/-- Auxiliary characterization of conjugacy to `Equiv.swap 1 2` in `Equiv.Perm (Fin 3)` as the
three transpositions `swap 0 1`, `swap 0 2`, `swap 1 2`. -/
private theorem isConj_swap12_fin3_iff (x : Equiv.Perm (Fin 3)) :
    IsConj (Equiv.swap (1 : Fin 3) 2) x ↔
      x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨ x = Equiv.swap 1 2 := by
  constructor
  · intro hx
    have hct : x.cycleType = {2} := by
      have h12 : (Equiv.swap (1 : Fin 3) 2).cycleType = {2} :=
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨1, 2, by decide, rfl⟩
      rw [← (Equiv.Perm.isConj_iff_cycleType_eq.mp hx), h12]
    rcases Equiv.Perm.isSwap_iff_cycleType.mpr hct with ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp_all [Equiv.swap_comm (0 : Fin 3) 1, Equiv.swap_comm (0 : Fin 3) 2,
        Equiv.swap_comm (1 : Fin 3) 2]
  · rintro (rfl | rfl | rfl)
    · exact Equiv.Perm.isConj_swap (by decide) (by decide)
    · exact Equiv.Perm.isConj_swap (by decide) (by decide)
    · exact Equiv.Perm.isConj_swap (by decide) (by decide)

/-- Auxiliary characterization of membership in the Young subgroup of `(2, 1)` in `S_3` as
fixing `2 : Fin 3`. -/
private theorem mem_youngSubgroup_twoRow_fin3_iff (y : Equiv.Perm (Fin 3)) :
    y ∈ TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 (by omega)) ↔ y 2 = 2 := by
  have hpart :
      Nat.Partition.twoRow 3 1 (by omega) = TauCeti.Nat.Partition.singletonSecondRow 1 := by
    apply Nat.Partition.ext
    rw [Nat.Partition.twoRow_parts, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  rw [hpart, TauCeti.youngSubgroup_singletonSecondRow 1, MulAction.mem_stabilizer_iff]
  rfl

/-- Unconditional non-degenerate non-vacuity witness for `IsPerfectGroupCode` and
`IsGroupFactorization` on `S_3`: the conjugacy class of `(1\;2)` and the Young subgroup
`TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 _)` form a perfect group code ($S_3 = X Y_1$). -/
theorem isPerfectGroupCode_swap_fin3 :
    IsPerfectGroupCode {y | IsConj (Equiv.swap (1 : Fin 3) 2) y}
      (TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 (by omega)) : Set _) := by
  rw [isPerfectGroupCode_iff, isGroupFactorization_iff]
  intro g
  change ({p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) |
    p.1 ∈ ({y | IsConj (Equiv.swap (1 : Fin 3) 2) y} : Set (Equiv.Perm (Fin 3))) ∧
    p.2 ∈ (TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 (by omega)) :
      Set (Equiv.Perm (Fin 3))) ∧
    p.1 * p.2 = g}).encard = 1
  rw [Set.encard_eq_one]
  suffices h : ∃! p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      p.1 ∈ ({y | IsConj (Equiv.swap (1 : Fin 3) 2) y} : Set (Equiv.Perm (Fin 3))) ∧
      p.2 ∈ (TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 (by omega)) :
        Set (Equiv.Perm (Fin 3))) ∧
      p.1 * p.2 = g by
    rcases h with ⟨p, hp, huniq⟩
    refine ⟨p, ?_⟩
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hq => huniq q hq, fun hq => hq ▸ hp⟩
  have hcond : ∀ p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      (p.1 ∈ ({y | IsConj (Equiv.swap (1 : Fin 3) 2) y} : Set (Equiv.Perm (Fin 3))) ∧
       p.2 ∈ (TauCeti.youngSubgroup (Nat.Partition.twoRow 3 1 (by omega)) :
         Set (Equiv.Perm (Fin 3))) ∧
       p.1 * p.2 = g) ↔
      ((p.1 = Equiv.swap 0 1 ∨ p.1 = Equiv.swap 0 2 ∨ p.1 = Equiv.swap 1 2) ∧
       p.2 2 = 2 ∧ p.1 * p.2 = g) := by
    intro p
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, isConj_swap12_fin3_iff,
      mem_youngSubgroup_twoRow_fin3_iff]
  simp_rw [hcond]
  rcases h2 : g 2 with ⟨v, hv⟩
  have hfv : (⟨v, hv⟩ : Fin 3) = 0 ∨ (⟨v, hv⟩ : Fin 3) = 1 ∨ (⟨v, hv⟩ : Fin 3) = 2 := by
    omega
  rcases hfv with h0 | h1 | h2'
  · have hg2 : g 2 = 0 := h2.trans h0
    refine ⟨(Equiv.swap 0 2, Equiv.swap 0 2 * g), ⟨Or.inr (Or.inl rfl), ?_, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mul_apply, hg2]
      decide
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rintro ⟨x, y⟩ ⟨hx, hy2, hxy⟩
      have hx2 : x 2 = 0 := by
        have h := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 2) hxy
        rw [Equiv.Perm.mul_apply, hy2, hg2] at h
        exact h
      have hxeq : x = Equiv.swap 0 2 := by
        rcases hx with rfl | rfl | rfl
        · exact absurd hx2 (by decide)
        · rfl
        · exact absurd hx2 (by decide)
      subst hxeq
      have hyeq : y = Equiv.swap 0 2 * g := by
        calc
          y = 1 * y := (one_mul y).symm
          _ = (Equiv.swap 0 2 * Equiv.swap 0 2) * y := by rw [Equiv.swap_mul_self]
          _ = Equiv.swap 0 2 * (Equiv.swap 0 2 * y) := mul_assoc _ _ _
          _ = Equiv.swap 0 2 * g := by rw [hxy]
      exact Prod.ext rfl hyeq
  · have hg2 : g 2 = 1 := h2.trans h1
    refine ⟨(Equiv.swap 1 2, Equiv.swap 1 2 * g), ⟨Or.inr (Or.inr rfl), ?_, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mul_apply, hg2]
      decide
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rintro ⟨x, y⟩ ⟨hx, hy2, hxy⟩
      have hx2 : x 2 = 1 := by
        have h := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 2) hxy
        rw [Equiv.Perm.mul_apply, hy2, hg2] at h
        exact h
      have hxeq : x = Equiv.swap 1 2 := by
        rcases hx with rfl | rfl | rfl
        · exact absurd hx2 (by decide)
        · exact absurd hx2 (by decide)
        · rfl
      subst hxeq
      have hyeq : y = Equiv.swap 1 2 * g := by
        calc
          y = 1 * y := (one_mul y).symm
          _ = (Equiv.swap 1 2 * Equiv.swap 1 2) * y := by rw [Equiv.swap_mul_self]
          _ = Equiv.swap 1 2 * (Equiv.swap 1 2 * y) := mul_assoc _ _ _
          _ = Equiv.swap 1 2 * g := by rw [hxy]
      exact Prod.ext rfl hyeq
  · have hg2 : g 2 = 2 := h2.trans h2'
    refine ⟨(Equiv.swap 0 1, Equiv.swap 0 1 * g), ⟨Or.inl rfl, ?_, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mul_apply, hg2]
      decide
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rintro ⟨x, y⟩ ⟨hx, hy2, hxy⟩
      have hx2 : x 2 = 2 := by
        have h := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 2) hxy
        rw [Equiv.Perm.mul_apply, hy2, hg2] at h
        exact h
      have hxeq : x = Equiv.swap 0 1 := by
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact absurd hx2 (by decide)
        · exact absurd hx2 (by decide)
      subst hxeq
      have hyeq : y = Equiv.swap 0 1 * g := by
        calc
          y = 1 * y := (one_mul y).symm
          _ = (Equiv.swap 0 1 * Equiv.swap 0 1) * y := by rw [Equiv.swap_mul_self]
          _ = Equiv.swap 0 1 * (Equiv.swap 0 1 * y) := mul_assoc _ _ _
          _ = Equiv.swap 0 1 * g := by rw [hxy]
      exact Prod.ext rfl hyeq

end Papers.arxiv_2104_10346
