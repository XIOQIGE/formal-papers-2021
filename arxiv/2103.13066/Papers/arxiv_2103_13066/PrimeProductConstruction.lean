module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren,
   "Additive and multiplicative Sidon sets", arXiv:2103.13066 (v1),
   https://arxiv.org/abs/2103.13066. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.LowEnergyThreshold
public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime-Product Construction Refuting the Strong Additive–Multiplicative Sidon Conjecture

This module formalizes Sections 1 and 2 of Oliver Roche-Newton and Audie Warren,
*"Additive and multiplicative Sidon sets"* (`arXiv:2103.13066v1`), under standard Lean axioms.

For a positive integer parameter `n`, the authors construct the prime product set `A = P * Q`
where `P = {p ≤ n : p prime}` and `Q = {n < q ≤ n^2 / log n : q prime}`:
* Unique prime factorization makes `(p, q) ↦ p * q` injective on `P × Q`, so
  `#A = #P * #Q ≍ n^3 / (log n)^3` by Chebyshev's bounds on the prime counting function.
* Because `A + A ⊆ {1, …, ⌊2 n^3 / log n⌋}`, the sumset satisfies `#(A + A) ≪ #A (log #A)^2`,
  forcing `s_+(A) ≤ C (#A)^(1/2) log #A`.
* Viewing elements of `E ⊆ A` as edges of a bipartite graph on `P ⊔ Q`, any multiplicative Sidon
  subset `E ⊆ A` avoids `4`-cycles `p * q, p' * q, p' * q', p * q'`, and Cauchy–Schwarz yields
  `#E^2 ≤ #Q (#E + #P^2)`, proving `s_*(A) ≪ n^2 / (log n)^2 ≍ (#A)^(2/3)`.

## Main declarations

* `Papers.arxiv_2103_13066.isMulSidon_iff_pair_eq`,
  `Papers.arxiv_2103_13066.isAddSidon_iff_pair_eq`: `{a, b} = {c, d}` characterizations of
  multiplicative and additive Sidon sets.
* `Papers.arxiv_2103_13066.maxAddSidonCard_Icc_bounds`: two-sided interval Sidon bound
  `(1 / 6) * N^(1/2) ≤ s_+([N]) ≤ 2 * N^(1/2)`.
* `Papers.arxiv_2103_13066.primeLowerSet`, `Papers.arxiv_2103_13066.primeUpperSet`,
  `Papers.arxiv_2103_13066.primeProductSet`: the prime factor sets `P`, `Q`, and `A = P * Q`.
* `Papers.arxiv_2103_13066.mul_injOn_primeLowerSet_product_primeUpperSet`,
  `Papers.arxiv_2103_13066.card_primeProductSet`,
  `Papers.arxiv_2103_13066.four_le_card_primeProductSet_four`,
  `Papers.arxiv_2103_13066.eventually_card_primeProductSet_bounds`: unique-factorization
  injectivity, `#(P * Q) = #P * #Q`, concrete witness `4 ≤ #(primeProductSet 4)`, and Chebyshev
  two-sided bounds on `#A`.
* `Papers.arxiv_2103_13066.eventually_card_add_self_primeProductSet_le`,
  `Papers.arxiv_2103_13066.eventually_maxAddSidonCard_primeProductSet_le`: sumset bound and
  additive Sidon upper bound `s_+(A) ≤ C₂ (#A)^(1/2) log #A`.
* `Papers.arxiv_2103_13066.eq_or_eq_of_isMulSidon_primeProductSet`,
  `Papers.arxiv_2103_13066.card_sq_le_of_isMulSidon_primeProductSet`,
  `Papers.arxiv_2103_13066.eventually_maxMulSidonCard_primeProductSet_le`: bipartite `C_4`
  obstruction, Cauchy–Schwarz Kővári–Sós–Turán bound, and `s_*(A) ≤ C₄ (#A)^(2/3)`.
* `Papers.arxiv_2103_13066.KlurmanPohoataSidonConjecture`,
  `Papers.arxiv_2103_13066.StrongKlurmanPohoataSidonConjecture`: public conjecture abbreviations
  for Conjecture 1.1 (`\eqref{conj}`) and its strong variant (`\eqref{conj2}`).
* `Papers.arxiv_2103_13066.exists_primeProduct_small_add_mul_sidon`,
  `Papers.arxiv_2103_13066.exists_primeProduct_max_add_mul_sidon_le`,
  `Papers.arxiv_2103_13066.maxAddSidonCard_image_natCast`,
  `Papers.arxiv_2103_13066.maxMulSidonCard_image_natCast`,
  `Papers.arxiv_2103_13066.exists_primeProduct_small_add_mul_sidon_real`,
  `Papers.arxiv_2103_13066.exists_primeProduct_max_add_mul_sidon_le_real`,
  `Papers.arxiv_2103_13066.not_forall_eps_exists_max_sidon_ge_rpow_one_sub`,
  `Papers.arxiv_2103_13066.not_strongKlurmanPohoataSidonConjecture`: main existence theorems
  over `ℕ` and `ℝ`, `ℕ → ℝ` Sidon-cardinality preservation equalities,
  `max(s_+(A), s_*(A)) ≤ C (#A)^(2/3)` corollaries, and refutation of the strong conjecture.

## Source correspondence

* Section 1, Sidon set definitions via `{a, b} = {c, d}` (lines 279, 293):
  `isMulSidon_iff_pair_eq`, `isAddSidon_iff_pair_eq`.
* Section 1, `s_+([N]) = Θ(N^{1/2})` (line 283): `maxAddSidonCard_Icc_bounds`.
* Section 1, Conjecture 1.1 (`\label{conj:main}`, `\eqref{conj}`, lines 302–306):
  `KlurmanPohoataSidonConjecture`.
* Section 1, `\eqref{conj2}` (lines 307–311): `StrongKlurmanPohoataSidonConjecture`,
  `not_exists_const_max_sidon_ge_rpow_one_sub_of_lt_third`,
  `not_forall_eps_exists_max_sidon_ge_rpow_one_sub`, `not_strongKlurmanPohoataSidonConjecture`.
* Section 1, Theorem 1.2 (`\label{thm:main}`, lines 313–318):
  `exists_primeProduct_small_add_mul_sidon`, `exists_primeProduct_max_add_mul_sidon_le`,
  `maxAddSidonCard_image_natCast`, `maxMulSidonCard_image_natCast`,
  `exists_primeProduct_small_add_mul_sidon_real`, `exists_primeProduct_max_add_mul_sidon_le_real`.
* Section 2, construction and `#A = #P * #Q ≍ n^3 / (log n)^3` (lines 326–337):
  `primeLowerSet`, `primeUpperSet`, `primeProductSet`,
  `mul_injOn_primeLowerSet_product_primeUpperSet`, `card_primeProductSet`,
  `four_le_card_primeProductSet_four`, `eventually_card_primeProductSet_bounds`.
* Section 2, `\eqref{sumset}` and `s_+(A) ≪ |A|^{1/2} log |A|` (lines 338–345):
  `primeProductSet_subset_Icc`, `card_add_self_primeProductSet_le_raw`,
  `eventually_card_add_self_primeProductSet_le`,
  `eventually_maxAddSidonCard_primeProductSet_le`.
* Section 2, `\eqref{aim}` and Kővári–Sós–Turán proof (lines 347–375):
  `eq_or_eq_of_isMulSidon_primeProductSet`, `card_sq_le_of_isMulSidon_primeProductSet`,
  `maxMulSidonCard_primeProductSet_le`,
  `eventually_maxMulSidonCard_primeProductSet_le_div_log_sq`,
  `eventually_maxMulSidonCard_primeProductSet_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_13066

open Finset Filter
open scoped Pointwise Nat.Prime Topology

/-! ### 1. Interval Benchmark and Prime Factor Sets -/

private lemma pair_eq_pair_iff_or {α : Type*} {a b c d : α} :
    ({a, b} : Set α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Set α) := h ▸ Set.mem_insert a {b}
    have hb : b ∈ ({c, d} : Set α) := h ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    have hc : c ∈ ({a, b} : Set α) := h.symm ▸ Set.mem_insert c {d}
    have hd : d ∈ ({a, b} : Set α) := h.symm ▸ Set.mem_insert_of_mem c (Set.mem_singleton d)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases hc with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Set.pair_comm a b

/-- Set-equality characterization of a multiplicative Sidon set: `S` is a multiplicative Sidon set
if and only if every solution `a * b = c * d` with `a, b, c, d ∈ S` satisfies
`{a, b} = {c, d}`. -/
@[to_additive
/-- Set-equality characterization of an additive Sidon set: `S` is an additive Sidon set if and
only if every solution `a + b = c + d` with `a, b, c, d ∈ S` satisfies `{a, b} = {c, d}`. -/]
theorem isMulSidon_iff_pair_eq {α : Type*} [CommMonoid α] {S : Set α} :
    Set.IsMulSidon S ↔
      ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
        a * b = c * d → ({a, b} : Set α) = {c, d} := by
  rw [Set.isMulSidon_iff]
  simp only [pair_eq_pair_iff_or]

/-- Two-sided square-root order bound `(1 / 6) * N^(1/2) ≤ s_+([N]) ≤ 2 * N^(1/2)` on integer
intervals `Finset.Icc 1 N` (`1 ≤ N`). -/
theorem maxAddSidonCard_Icc_bounds {N : ℕ} (hN : 1 ≤ N) :
    (1 / 6 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Finset.Icc 1 N).maxAddSidonCard : ℝ) ∧
      ((Finset.Icc 1 N).maxAddSidonCard : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow]
    exact Finset.maxAddSidonCard_Icc_ge_sqrt hN
  · set s := (Finset.Icc 1 N).maxAddSidonCard
    have hchoose := Finset.choose_maxAddSidonCard_le_card_add_self (Finset.Icc 1 N)
    have hsub : Finset.Icc 1 N + Finset.Icc 1 N ⊆ Finset.Icc 2 (2 * N) := fun x hx ↦ by
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [mem_Icc] at ha hb ⊢
      omega
    have hsum_le : #(Finset.Icc 1 N + Finset.Icc 1 N) ≤ 2 * N :=
      (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hs_sq_nat : s ^ 2 ≤ 4 * N := by
      have hmul : s * (s + 1) = 2 * (s + 1).choose 2 := by
        rcases Nat.even_mul_succ_self s with ⟨k, hk⟩
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (s + 1) s, hk]
        omega
      nlinarith
    have hs_sq : (s : ℝ) ^ 2 ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg N)]
      norm_num
      exact_mod_cast hs_sq_nat
    nlinarith [show 0 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) by positivity]

/-- The lower prime factor set `P = {p ∈ {1, …, n} : p prime}`. -/
def primeLowerSet (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

/-- Definitional unfolding of `primeLowerSet`. -/
theorem primeLowerSet_def (n : ℕ) : primeLowerSet n = (Finset.Icc 1 n).filter Nat.Prime := by rfl

/-- Membership in `primeLowerSet n` holds iff `p ≤ n` and `p` is prime. -/
@[simp]
theorem mem_primeLowerSet {n p : ℕ} : p ∈ primeLowerSet n ↔ p ≤ n ∧ p.Prime := by
  simp only [primeLowerSet, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩

/-- Identification of `primeLowerSet n` with `Nat.primesLE n`. -/
theorem primeLowerSet_eq_primesLE (n : ℕ) : primeLowerSet n = Nat.primesLE n :=
  (Nat.primesLE_eq_filter_Icc_one n).symm

/-- The cardinality of `primeLowerSet n` equals the prime counting function `π n`. -/
@[simp]
theorem card_primeLowerSet (n : ℕ) : #(primeLowerSet n) = π n := by
  rw [primeLowerSet_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

/-- Elementary upper bound `#(primeLowerSet n) ≤ n`. -/
theorem card_primeLowerSet_le (n : ℕ) : #(primeLowerSet n) ≤ n :=
  (card_filter_le (Finset.Icc 1 n) Nat.Prime).trans (by simp)

/-- The upper prime factor set `Q = {q ∈ {n + 1, …, ⌊n^2 / log n⌋₊} : q prime}`. -/
noncomputable def primeUpperSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc (n + 1) ⌊(n : ℝ) ^ 2 / Real.log n⌋₊).filter Nat.Prime

/-- Definitional unfolding of `primeUpperSet`. -/
theorem primeUpperSet_def (n : ℕ) :
    primeUpperSet n = (Finset.Icc (n + 1) ⌊(n : ℝ) ^ 2 / Real.log n⌋₊).filter Nat.Prime := by rfl

/-- Membership in `primeUpperSet n` holds iff `n < q ≤ ⌊n^2 / log n⌋₊` and `q` is prime. -/
@[simp]
theorem mem_primeUpperSet {n q : ℕ} :
    q ∈ primeUpperSet n ↔ n < q ∧ q ≤ ⌊(n : ℝ) ^ 2 / Real.log n⌋₊ ∧ q.Prime := by
  simp only [primeUpperSet, mem_filter, mem_Icc, Nat.add_one_le_iff, and_assoc]

/-- Set-difference decomposition `primeUpperSet n = primesLE ⌊n^2 / log n⌋₊ \ primesLE n`. -/
theorem primeUpperSet_eq_sdiff_primesLE (n : ℕ) :
    primeUpperSet n = Nat.primesLE ⌊(n : ℝ) ^ 2 / Real.log n⌋₊ \ Nat.primesLE n := by
  ext q
  simp only [mem_primeUpperSet, Finset.mem_sdiff, Nat.mem_primesLE]
  exact ⟨fun ⟨hlt, hle, hq⟩ ↦ ⟨⟨hle, hq⟩, fun ⟨hqn, _⟩ ↦ by omega⟩,
    fun ⟨⟨hle, hq⟩, hnot⟩ ↦ ⟨Nat.lt_of_not_ge fun hqn ↦ hnot ⟨hqn, hq⟩, hle, hq⟩⟩

/-- Upper bound `#(primeUpperSet n) ≤ π ⌊n^2 / log n⌋₊` for every `n : ℕ`. -/
theorem card_primeUpperSet_le_primeCounting (n : ℕ) :
    #(primeUpperSet n) ≤ π ⌊(n : ℝ) ^ 2 / Real.log n⌋₊ := by
  rw [primeUpperSet_eq_sdiff_primesLE, ← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card sdiff_subset

/-- Exact cardinality `#(primeUpperSet n) = π ⌊n^2 / log n⌋₊ - π n` when `n ≤ ⌊n^2 / log n⌋₊`. -/
theorem card_primeUpperSet_eq_sub {n : ℕ} (hn : n ≤ ⌊(n : ℝ) ^ 2 / Real.log n⌋₊) :
    #(primeUpperSet n) = π ⌊(n : ℝ) ^ 2 / Real.log n⌋₊ - π n := by
  rw [primeUpperSet_eq_sdiff_primesLE, card_sdiff_of_subset (Nat.primesLE_mono hn),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- The prime-product set `A = P * Q = {p * q : p ∈ primeLowerSet n, q ∈ primeUpperSet n}`. -/
noncomputable def primeProductSet (n : ℕ) : Finset ℕ := primeLowerSet n * primeUpperSet n

/-- Definitional unfolding of `primeProductSet`. -/
theorem primeProductSet_def (n : ℕ) : primeProductSet n = primeLowerSet n * primeUpperSet n := by
  rfl

/-- Membership in `primeProductSet n` via factors in `primeLowerSet n` and `primeUpperSet n`. -/
theorem mem_primeProductSet {n m : ℕ} :
    m ∈ primeProductSet n ↔ ∃ p ∈ primeLowerSet n, ∃ q ∈ primeUpperSet n, p * q = m := by
  rw [primeProductSet, Finset.mem_mul]

private lemma primeProductSet_eq_image_product (n : ℕ) :
    primeProductSet n =
      (primeLowerSet n ×ˢ primeUpperSet n).image (fun x : ℕ × ℕ ↦ x.1 * x.2) := by
  ext m
  simp only [primeProductSet, Finset.mem_mul, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨p, hp, q, hq, hmul⟩ ↦ ⟨p, q, ⟨hp, hq⟩, hmul⟩,
    fun ⟨p, q, ⟨hp, hq⟩, hmul⟩ ↦ ⟨p, hp, q, hq, hmul⟩⟩

/-- Unique prime factorization makes `(p, q) ↦ p * q` injective on
`primeLowerSet n ×ˢ primeUpperSet n`, because `p ≤ n < q` separates the two prime factors. -/
theorem mul_injOn_primeLowerSet_product_primeUpperSet (n : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2) ↑(primeLowerSet n ×ˢ primeUpperSet n) := by
  intro ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ hmul
  simp only [coe_product, Set.mem_prod, mem_coe, mem_primeLowerSet, mem_primeUpperSet] at hx₁ hx₂
  rcases hx₁ with ⟨⟨hp₁_le, hp₁⟩, ⟨_, _, _⟩⟩
  rcases hx₂ with ⟨⟨_, hp₂⟩, ⟨hq₂_gt, _, hq₂⟩⟩
  dsimp only at hmul
  have hp₁₂ : p₁ = p₂ := by
    rcases hp₁.dvd_mul.mp ⟨q₁, hmul.symm⟩ with hp₁_p₂ | hp₁_q₂
    · exact (hp₂.eq_one_or_self_of_dvd p₁ hp₁_p₂).resolve_left hp₁.ne_one
    · exfalso
      have heq := (hq₂.eq_one_or_self_of_dvd p₁ hp₁_q₂).resolve_left hp₁.ne_one
      omega
  subst hp₁₂
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp₁.pos hmul)

/-- Exact product cardinality `#(primeProductSet n) = #(primeLowerSet n) * #(primeUpperSet n)`. -/
theorem card_primeProductSet (n : ℕ) :
    #(primeProductSet n) = #(primeLowerSet n) * #(primeUpperSet n) := by
  rw [primeProductSet_eq_image_product,
    card_image_of_injOn (mul_injOn_primeLowerSet_product_primeUpperSet n), card_product]

/-- Non-degeneracy witness for `primeProductSet`: at `n = 4`, `2, 3 ∈ primeLowerSet 4` and
`5, 7 ∈ primeUpperSet 4`, so `4 ≤ #(primeProductSet 4)`. -/
theorem four_le_card_primeProductSet_four : 4 ≤ #(primeProductSet 4) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h8_le : (8 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ 2 / Real.log (4 : ℕ) := by
    rw [le_div_iff₀ (by norm_num; exact hlog4_pos)]
    norm_num
    linarith
  have h8_floor : 8 ≤ ⌊((4 : ℕ) : ℝ) ^ 2 / Real.log (4 : ℕ)⌋₊ := Nat.le_floor h8_le
  have hL_sub : ({2, 3} : Finset ℕ) ⊆ primeLowerSet 4 := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_primeLowerSet.mpr ⟨by omega, Nat.prime_two⟩
    · exact mem_primeLowerSet.mpr ⟨by omega, Nat.prime_three⟩
  have hU_sub : ({5, 7} : Finset ℕ) ⊆ primeUpperSet 4 := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact mem_primeUpperSet.mpr ⟨by omega, by omega, by decide⟩
    · exact mem_primeUpperSet.mpr ⟨by omega, by omega, by decide⟩
  have hL_card : 2 ≤ #(primeLowerSet 4) :=
    (by decide : #({2, 3} : Finset ℕ) = 2) ▸ Finset.card_le_card hL_sub
  have hU_card : 2 ≤ #(primeUpperSet 4) :=
    (by decide : #({5, 7} : Finset ℕ) = 2) ▸ Finset.card_le_card hU_sub
  rw [card_primeProductSet]
  exact le_trans (by norm_num) (Nat.mul_le_mul hL_card hU_card)

/-! ### 2. Analytic Helpers and Chebyshev Cardinality Bounds -/

private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h1 : ε * Real.log x ≤ x ^ ε := by
    rw [← Real.log_rpow hx ε]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2

private lemma natCast_lt_sq_div_log {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) < (n : ℝ) ^ 2 / Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlog_lt : Real.log n < n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  rw [lt_div_iff₀ hlog_pos]
  nlinarith

private lemma le_floor_sq_div_log {n : ℕ} (hn : 2 ≤ n) : n ≤ ⌊(n : ℝ) ^ 2 / Real.log n⌋₊ :=
  Nat.le_floor (natCast_lt_sq_div_log hn).le

private lemma tendsto_sq_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / Real.log n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2] with n hn using (natCast_lt_sq_div_log hn).le

/-- Chebyshev lower bound on `#(primeLowerSet n)` for `4 ≤ n`. -/
theorem card_primeLowerSet_ge_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 2 / Real.log n ≤ (#(primeLowerSet n) : ℝ) := by
  rw [card_primeLowerSet]
  exact Chebyshev.pi_ge_of_four_le hn

/-- Chebyshev upper bound on `#(primeLowerSet n)` for all sufficiently large `n`. -/
theorem eventually_card_primeLowerSet_le :
    ∀ᶠ n : ℕ in atTop, (#(primeLowerSet n) : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)] with n hn
  rwa [Nat.floor_natCast, ← card_primeLowerSet] at hn

/-- Chebyshev upper bound on `#(primeUpperSet n)` for all sufficiently large `n`. -/
theorem eventually_card_primeUpperSet_le :
    ∀ᶠ n : ℕ in atTop,
      (#(primeUpperSet n) : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop 2, tendsto_sq_div_log_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)] with n hn2 hn
  set x : ℝ := (n : ℝ) ^ 2 / Real.log n
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_le : Real.log n ≤ Real.log x :=
    Real.log_le_log (by positivity) (natCast_lt_sq_div_log hn2).le
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    (#(primeUpperSet n) : ℝ) ≤ (π ⌊x⌋₊ : ℝ) :=
      Nat.cast_le.mpr (card_primeUpperSet_le_primeCounting n)
    _ ≤ (Real.log 4 + 1) * x / Real.log x := hn
    _ ≤ (Real.log 4 + 1) * x / Real.log n :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    _ = (Real.log 4 + 1) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by simp only [x, sq]; ring

/-- Chebyshev lower bound on `#(primeUpperSet n)` for all sufficiently large `n`. -/
theorem eventually_card_primeUpperSet_ge :
    ∀ᶠ n : ℕ in atTop,
      (Real.log 2 / 8) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 ≤ (#(primeUpperSet n) : ℝ) := by
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((128 / Real.log 2) ^ 2)
  filter_upwards [eventually_ge_atTop 4, hlog1, hlarge] with n hn4 hlog_ge hbig
  set x : ℝ := (n : ℝ) ^ 2 / Real.log n
  set m : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnm : n ≤ m := le_floor_sq_div_log hn2
  have hm4 : 4 ≤ m := le_trans hn4 hnm
  have hm_ge_half : x / 2 ≤ (m : ℝ) := by
    have : (4 : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hn4 : (4 : ℝ) ≤ n) (natCast_lt_sq_div_log hn2).le
    linarith [Nat.sub_one_lt_floor x]
  have hm_le_sq : (m : ℝ) ≤ (n : ℝ) ^ 2 :=
    (Nat.floor_le (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) one_pos hlog_ge).trans_eq (div_one _))
  have hlog_m_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlog_m_le : Real.log m ≤ 2 * Real.log n := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hm_le_sq
  have hpi_m : (Real.log 2 / 4) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 ≤ (π m : ℝ) := calc
    (Real.log 2 / 4) * (n : ℝ) ^ 2 / (Real.log n) ^ 2
      = (x / 2) * Real.log 2 / (2 * Real.log n) := by simp only [x]; field_simp; ring
    _ ≤ (m : ℝ) * Real.log 2 / (2 * Real.log n) := by gcongr
    _ ≤ (m : ℝ) * Real.log 2 / Real.log m :=
        div_le_div_of_nonneg_left (by positivity) hlog_m_pos hlog_m_le
    _ ≤ (π m : ℝ) := Chebyshev.pi_ge_of_four_le hm4
  have hpi_n_le : (π n : ℝ) ≤ (Real.log 2 / 8) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
    have h1 : (π n : ℝ) ≤ n := by
      rw [← card_primeLowerSet]; exact_mod_cast card_primeLowerSet_le n
    have hlog_sq_le : (Real.log n) ^ 2 ≤ 16 * Real.sqrt n := by
      have hsq := pow_le_pow_left₀ hlog_pos.le
        (by simpa using log_le_inv_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 1 / 4)) 2
      have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
      nlinarith [hsq, hrpow_sq]
    have hsqrt_le_n : 16 * Real.sqrt n ≤ (Real.log 2 / 8) * n := by
      have hmul := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hbig) (Real.sqrt_nonneg n)
      rw [Real.mul_self_sqrt hn_pos.le, div_mul_eq_mul_div] at hmul
      linarith [(div_le_iff₀ hlog2_pos).mp hmul]
    have h2 : (n : ℝ) ≤ (Real.log 2 / 8) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]; nlinarith [le_trans hlog_sq_le hsqrt_le_n]
    exact le_trans h1 h2
  have hsub_eq : (#(primeUpperSet n) : ℝ) = (π m : ℝ) - (π n : ℝ) := by
    rw [card_primeUpperSet_eq_sub hnm, Nat.cast_sub (Nat.monotone_primeCounting hnm)]
  linarith [show (Real.log 2 / 4) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 =
    2 * ((Real.log 2 / 8) * (n : ℝ) ^ 2 / (Real.log n) ^ 2) by ring]

/-- Explicit positive constants `c₁ = (log 2)^2 / 8` and `c₂ = (log 4 + 1)^2` such that
`c₁ n^3 / (log n)^3 ≤ #(primeProductSet n) ≤ c₂ n^3 / (log n)^3` for all large `n`. -/
theorem eventually_card_primeProductSet_bounds :
    ∀ᶠ n : ℕ in atTop,
      ((Real.log 2) ^ 2 / 8) * (n : ℝ) ^ 3 / (Real.log n) ^ 3 ≤ (#(primeProductSet n) : ℝ) ∧
        (#(primeProductSet n) : ℝ) ≤ (Real.log 4 + 1) ^ 2 * (n : ℝ) ^ 3 / (Real.log n) ^ 3 := by
  filter_upwards [eventually_ge_atTop 4, eventually_card_primeLowerSet_le,
    eventually_card_primeUpperSet_ge, eventually_card_primeUpperSet_le]
    with n hn4 hL_ub hU_lb hU_ub
  have hL_lb := card_primeLowerSet_ge_of_four_le hn4
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcard : (#(primeProductSet n) : ℝ) =
      (#(primeLowerSet n) : ℝ) * (#(primeUpperSet n) : ℝ) := by
    exact_mod_cast card_primeProductSet n
  rw [hcard]
  refine ⟨?_, ?_⟩
  · calc
      ((Real.log 2) ^ 2 / 8) * (n : ℝ) ^ 3 / (Real.log n) ^ 3
        = ((n : ℝ) * Real.log 2 / Real.log n) *
            ((Real.log 2 / 8) * (n : ℝ) ^ 2 / (Real.log n) ^ 2) := by field_simp
      _ ≤ (#(primeLowerSet n) : ℝ) * (#(primeUpperSet n) : ℝ) :=
          mul_le_mul hL_lb hU_lb (by positivity) (by positivity)
  · calc
      (#(primeLowerSet n) : ℝ) * (#(primeUpperSet n) : ℝ)
        ≤ ((Real.log 4 + 1) * n / Real.log n) *
            ((Real.log 4 + 1) * (n : ℝ) ^ 2 / (Real.log n) ^ 2) :=
          mul_le_mul hL_ub hU_ub (by positivity) (by positivity)
      _ = (Real.log 4 + 1) ^ 2 * (n : ℝ) ^ 3 / (Real.log n) ^ 3 := by field_simp

/-- Eventually `n ≤ #(primeProductSet n)`, so `#(primeProductSet n)` grows without bound. -/
theorem eventually_le_card_primeProductSet :
    ∀ᶠ n : ℕ in atTop, n ≤ #(primeProductSet n) := by
  set c₁ : ℝ := (Real.log 2) ^ 2 / 8
  have hc₁ : 0 < c₁ := by have := Real.log_pos one_lt_two; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_card_primeProductSet_bounds,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (27 / c₁)] with n hn2 ⟨hlb, _⟩ hbn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_cube : (Real.log n) ^ 3 ≤ 27 * n := by
    have h1 := pow_le_pow_left₀ hlog_pos.le
      (by simpa using log_le_inv_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 1 / 3)) 3
    have h2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; norm_num
    nlinarith [h1, h2]
  have hcn : (Real.log n) ^ 3 ≤ c₁ * (n : ℝ) ^ 2 := by nlinarith [(div_le_iff₀ hc₁).mp hbn]
  have hstep : (n : ℝ) ≤ c₁ * (n : ℝ) ^ 3 / (Real.log n) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 3)]; nlinarith
  exact_mod_cast le_trans hstep hlb

/-! ### 3. Sumset Bound and Additive Sidon Bound -/

/-- Every element of `primeProductSet n` lies in `Finset.Icc 1 ⌊n^3 / log n⌋₊`. -/
theorem primeProductSet_subset_Icc (n : ℕ) :
    primeProductSet n ⊆ Finset.Icc 1 ⌊(n : ℝ) ^ 3 / Real.log n⌋₊ := by
  intro m hm
  rcases mem_primeProductSet.mp hm with ⟨p, hp, q, hq, rfl⟩
  rcases mem_primeLowerSet.mp hp with ⟨hp_le, hp_prime⟩
  rcases mem_primeUpperSet.mp hq with ⟨_, hq_le, hq_prime⟩
  have hlog_pos : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast le_trans hp_prime.two_le hp_le)
  rw [mem_Icc]
  refine ⟨Nat.mul_pos hp_prime.pos hq_prime.pos, Nat.le_floor ?_⟩
  have hq_real : (q : ℝ) ≤ (n : ℝ) ^ 2 / Real.log n :=
    le_trans (by exact_mod_cast hq_le) (Nat.floor_le (by positivity))
  have hp_real : (p : ℝ) ≤ n := by exact_mod_cast hp_le
  calc
    ((p * q : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) := by push_cast; rfl
    _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 / Real.log n) :=
      mul_le_mul hp_real hq_real (by positivity) (by positivity)
    _ = (n : ℝ) ^ 3 / Real.log n := by ring

/-- Raw sumset bound `#(primeProductSet n + primeProductSet n) ≤ 2 n^3 / log n` for `2 ≤ n`. -/
theorem card_add_self_primeProductSet_le_raw {n : ℕ} (hn : 2 ≤ n) :
    (#(primeProductSet n + primeProductSet n) : ℝ) ≤ 2 * (n : ℝ) ^ 3 / Real.log n := by
  set K : ℕ := ⌊(n : ℝ) ^ 3 / Real.log n⌋₊
  have hsub : primeProductSet n + primeProductSet n ⊆ Finset.Icc 1 (2 * K) := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have ha' := mem_Icc.mp (primeProductSet_subset_Icc n ha)
    have hb' := mem_Icc.mp (primeProductSet_subset_Icc n hb)
    rw [mem_Icc]
    omega
  have hcard : #(primeProductSet n + primeProductSet n) ≤ 2 * K :=
    (card_le_card hsub).trans (by simp)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hK : (K : ℝ) ≤ (n : ℝ) ^ 3 / Real.log n := Nat.floor_le (by positivity)
  calc
    (#(primeProductSet n + primeProductSet n) : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast hcard
    _ = 2 * (K : ℝ) := by push_cast; ring
    _ ≤ 2 * ((n : ℝ) ^ 3 / Real.log n) := by linarith
    _ = 2 * (n : ℝ) ^ 3 / Real.log n := by ring

/-- Small-sumset bound `#(A + A) ≤ C₁ #A (log #A)^2` for `A = primeProductSet n` and all
sufficiently large `n`. -/
theorem eventually_card_add_self_primeProductSet_le :
    ∀ᶠ n : ℕ in atTop,
      (#(primeProductSet n + primeProductSet n) : ℝ) ≤
        (16 / (Real.log 2) ^ 2) * (#(primeProductSet n) : ℝ) *
          (Real.log (#(primeProductSet n) : ℝ)) ^ 2 := by
  set c₁ : ℝ := (Real.log 2) ^ 2 / 8
  have hc₁ : 0 < c₁ := by have := Real.log_pos one_lt_two; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_card_primeProductSet_bounds,
    eventually_le_card_primeProductSet] with n hn2 ⟨hlb, _⟩ hnA
  set A := primeProductSet n
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_sq_le : (Real.log n) ^ 2 ≤ (Real.log (#A : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) (by exact_mod_cast hnA)) 2
  have hdiv_le : (n : ℝ) ^ 3 / (Real.log n) ^ 3 ≤ (#A : ℝ) / c₁ := by
    rw [le_div_iff₀' hc₁]; simpa [c₁, mul_div_assoc] using hlb
  calc
    (#(A + A) : ℝ) ≤ 2 * (n : ℝ) ^ 3 / Real.log n := card_add_self_primeProductSet_le_raw hn2
    _ = 2 * ((n : ℝ) ^ 3 / (Real.log n) ^ 3) * (Real.log n) ^ 2 := by field_simp
    _ ≤ 2 * ((#A : ℝ) / c₁) * (Real.log (#A : ℝ)) ^ 2 :=
      mul_le_mul (by linarith) hlog_sq_le (by positivity) (by positivity)
    _ = (16 / (Real.log 2) ^ 2) * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2 := by
      simp only [c₁]; field_simp; ring

/-- Additive Sidon upper bound `s_+(A) ≤ C₂ (#A)^(1/2) log #A` for `A = primeProductSet n` and
all sufficiently large `n`. -/
theorem eventually_maxAddSidonCard_primeProductSet_le :
    ∀ᶠ n : ℕ in atTop,
      ((primeProductSet n).maxAddSidonCard : ℝ) ≤
        (4 * Real.sqrt 2 / Real.log 2) * (#(primeProductSet n) : ℝ) ^ ((1 : ℝ) / 2) *
          Real.log (#(primeProductSet n) : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, eventually_card_add_self_primeProductSet_le,
    eventually_le_card_primeProductSet] with n hn2 hsum hnA
  set A := primeProductSet n; set s := A.maxAddSidonCard
  have hchoose : (s + 1).choose 2 ≤ #(A + A) := Finset.choose_maxAddSidonCard_le_card_add_self A
  have hs_sq_nat : s ^ 2 ≤ 2 * #(A + A) := by
    have hmul : s * (s + 1) = 2 * (s + 1).choose 2 := by
      rcases Nat.even_mul_succ_self s with ⟨k, hk⟩
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (s + 1) s, hk]; omega
    nlinarith
  have hs_sq : (s : ℝ) ^ 2 ≤ 2 * (#(A + A) : ℝ) := by exact_mod_cast hs_sq_nat
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hnA
  have hlogA_pos : 0 < Real.log (#A : ℝ) :=
    Real.log_pos (by exact_mod_cast le_trans hn2 hnA)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := (4 * Real.sqrt 2 / Real.log 2) * (#A : ℝ) ^ ((1 : ℝ) / 2) * Real.log (#A : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (32 / (Real.log 2) ^ 2) * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2 := by
    have hrp : ((#A : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (#A : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_pos.le]; norm_num
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [B]; rw [mul_pow, mul_pow, hrp, div_pow, mul_pow, hsqrt2]; ring
  have hsq_le : (s : ℝ) ^ 2 ≤ B ^ 2 := calc
    (s : ℝ) ^ 2 ≤ 2 * (#(A + A) : ℝ) := hs_sq
    _ ≤ 2 * ((16 / (Real.log 2) ^ 2) * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2) := by linarith
    _ = B ^ 2 := by rw [hB_sq]; ring
  nlinarith [sq_nonneg ((s : ℝ) - B)]

/-! ### 4. Bipartite `C_4`-Freeness and Multiplicative Sidon Bound -/

/-- Bipartite `C_4`-freeness: if `E` is a multiplicative Sidon set in `ℕ` and the four products
`p * q`, `p' * q`, `p' * q'`, `p * q'` (with `p ∈ primeLowerSet n` and `q ∈ primeUpperSet n`) all
belong to `E`, then `p = p'` or `q = q'`. -/
theorem eq_or_eq_of_isMulSidon_primeProductSet {n : ℕ} {E : Finset ℕ}
    (hE : Set.IsMulSidon (E : Set ℕ)) {p p' q q' : ℕ}
    (hp : p ∈ primeLowerSet n) (hq : q ∈ primeUpperSet n)
    (h1 : p * q ∈ E) (h2 : p' * q ∈ E) (h3 : p' * q' ∈ E) (h4 : p * q' ∈ E) :
    p = p' ∨ q = q' := by
  have hmul : (p * q) * (p' * q') = (p' * q) * (p * q') := by ring
  rcases hE (mem_coe.mpr h1) (mem_coe.mpr h3) (mem_coe.mpr h2) (mem_coe.mpr h4) hmul with
    ⟨heq1, _⟩ | ⟨heq2, _⟩
  · exact Or.inl (Nat.eq_of_mul_eq_mul_right (mem_primeUpperSet.mp hq).2.2.pos heq1)
  · exact Or.inr (Nat.eq_of_mul_eq_mul_left (mem_primeLowerSet.mp hp).2.pos heq2)

private lemma card_common_neighbors_le_one {n : ℕ} {E : Finset ℕ}
    (hE : Set.IsMulSidon (E : Set ℕ)) {p p' : ℕ}
    (hp : p ∈ primeLowerSet n) (hne : p ≠ p') :
    #((primeUpperSet n).filter fun q ↦ p * q ∈ E ∧ p' * q ∈ E) ≤ 1 := by
  refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
  simp only [mem_filter] at hq₁ hq₂
  exact (eq_or_eq_of_isMulSidon_primeProductSet hE hp hq₁.1
    hq₁.2.1 hq₁.2.2 hq₂.2.2 hq₂.2.1).resolve_left hne

/-- Cauchy–Schwarz Kővári–Sós–Turán inequality for multiplicative Sidon subsets
`E ⊆ primeProductSet n`: `#E ^ 2 ≤ #(primeUpperSet n) * (#E + #(primeLowerSet n) ^ 2)`. -/
theorem card_sq_le_of_isMulSidon_primeProductSet {n : ℕ} {E : Finset ℕ}
    (hEA : E ⊆ primeProductSet n) (hE : Set.IsMulSidon (E : Set ℕ)) :
    #E ^ 2 ≤ #(primeUpperSet n) * (#E + #(primeLowerSet n) ^ 2) := by
  classical
  set P := primeLowerSet n
  set Q := primeUpperSet n
  let ind : ℕ → ℕ := fun m ↦ if m ∈ E then 1 else 0
  have hcard_sum : #E = ∑ q ∈ Q, ∑ p ∈ P, ind (p * q) := by
    calc
      #E = ∑ m ∈ primeProductSet n, ind m := Finset.card_eq_sum_ite hEA
      _ = ∑ x ∈ P ×ˢ Q, ind (x.1 * x.2) := by
        rw [primeProductSet_eq_image_product,
          Finset.sum_image (mul_injOn_primeLowerSet_product_primeUpperSet n)]
      _ = ∑ p ∈ P, ∑ q ∈ Q, ind (p * q) := by rw [Finset.sum_product]
      _ = ∑ q ∈ Q, ∑ p ∈ P, ind (p * q) := Finset.sum_comm
  have hcs : #E ^ 2 ≤ #Q * ∑ q ∈ Q, (∑ p ∈ P, ind (p * q)) ^ 2 := by
    rw [hcard_sum]
    exact sq_sum_le_card_mul_sum_sq
  have hpair_le : ∑ q ∈ Q, (∑ p ∈ P, ind (p * q)) ^ 2 ≤ #E + #P ^ 2 := by
    have hexpand : ∑ q ∈ Q, (∑ p ∈ P, ind (p * q)) ^ 2 =
        ∑ p ∈ P, ∑ p' ∈ P, ∑ q ∈ Q, ind (p * q) * ind (p' * q) := by
      calc
        ∑ q ∈ Q, (∑ p ∈ P, ind (p * q)) ^ 2
          = ∑ q ∈ Q, ∑ p ∈ P, ∑ p' ∈ P, ind (p * q) * ind (p' * q) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.sum_mul_sum]
        _ = ∑ p ∈ P, ∑ q ∈ Q, ∑ p' ∈ P, ind (p * q) * ind (p' * q) := Finset.sum_comm
        _ = ∑ p ∈ P, ∑ p' ∈ P, ∑ q ∈ Q, ind (p * q) * ind (p' * q) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hexpand]
    have hsplit : ∀ p ∈ P, ∑ p' ∈ P, ∑ q ∈ Q, ind (p * q) * ind (p' * q) =
        (∑ q ∈ Q, ind (p * q)) + ∑ p' ∈ P.erase p, ∑ q ∈ Q, ind (p * q) * ind (p' * q) := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [ind]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ p ∈ P, ∑ q ∈ Q, ind (p * q) = #E := by rw [hcard_sum, Finset.sum_comm]
    have hoff : ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ q ∈ Q, ind (p * q) * ind (p' * q) ≤ #P ^ 2 := by
      calc
        ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ q ∈ Q, ind (p * q) * ind (p' * q)
          ≤ ∑ p ∈ P, ∑ _p' ∈ P.erase p, 1 := by
            refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun p' hp' ↦ ?_
            have hsum_eq : ∑ q ∈ Q, ind (p * q) * ind (p' * q) =
                #(Q.filter fun q ↦ p * q ∈ E ∧ p' * q ∈ E) := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              simp only [ind]; split_ifs <;> simp_all
            rw [hsum_eq]
            exact card_common_neighbors_le_one hE hp (ne_of_mem_erase hp').symm
        _ = ∑ p ∈ P, #(P.erase p) := by simp
        _ ≤ ∑ _p ∈ P, #P := Finset.sum_le_sum fun _ _ ↦ card_erase_le
        _ = #P ^ 2 := by simp [sq]
    omega
  exact le_trans hcs (Nat.mul_le_mul_left #Q hpair_le)

/-- Combinatorial upper bound `s_*(primeProductSet n) ≤ 2 #Q + #P^2` for all `n : ℕ`. -/
theorem maxMulSidonCard_primeProductSet_le (n : ℕ) :
    (primeProductSet n).maxMulSidonCard ≤ 2 * #(primeUpperSet n) + #(primeLowerSet n) ^ 2 := by
  obtain ⟨E, hEA, hEsid, hcard⟩ := Finset.exists_subset_isMulSidon_card_eq (primeProductSet n)
  rw [← hcard]
  have hsq := card_sq_le_of_isMulSidon_primeProductSet hEA hEsid
  by_cases hle : #E ≤ #(primeLowerSet n) ^ 2
  · omega
  · push Not at hle
    have h1 : #E * #E ≤ (2 * #(primeUpperSet n)) * #E := by
      calc
        #E * #E = #E ^ 2 := (sq #E).symm
        _ ≤ #(primeUpperSet n) * (#E + #(primeLowerSet n) ^ 2) := hsq
        _ ≤ #(primeUpperSet n) * (#E + #E) := by gcongr
        _ = (2 * #(primeUpperSet n)) * #E := by ring
    have h2 : #E ≤ 2 * #(primeUpperSet n) := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega

/-- Intermediate quantitative bound `s_*(primeProductSet n) ≤ C₃ n^2 / (log n)^2` for all
sufficiently large `n`. -/
theorem eventually_maxMulSidonCard_primeProductSet_le_div_log_sq :
    ∀ᶠ n : ℕ in atTop,
      ((primeProductSet n).maxMulSidonCard : ℝ) ≤
        (2 * (Real.log 4 + 1) + (Real.log 4 + 1) ^ 2) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop 2, eventually_card_primeLowerSet_le,
    eventually_card_primeUpperSet_le] with n _ hL hU
  have hcomb : ((primeProductSet n).maxMulSidonCard : ℝ) ≤
      2 * (#(primeUpperSet n) : ℝ) + (#(primeLowerSet n) : ℝ) ^ 2 := by
    exact_mod_cast maxMulSidonCard_primeProductSet_le n
  have hL_sq : (#(primeLowerSet n) : ℝ) ^ 2 ≤
      (Real.log 4 + 1) ^ 2 * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
    calc
      (#(primeLowerSet n) : ℝ) ^ 2 ≤ ((Real.log 4 + 1) * n / Real.log n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL 2
      _ = (Real.log 4 + 1) ^ 2 * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by ring
  calc
    ((primeProductSet n).maxMulSidonCard : ℝ)
      ≤ 2 * (#(primeUpperSet n) : ℝ) + (#(primeLowerSet n) : ℝ) ^ 2 := hcomb
    _ ≤ 2 * ((Real.log 4 + 1) * (n : ℝ) ^ 2 / (Real.log n) ^ 2) +
          (Real.log 4 + 1) ^ 2 * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by linarith
    _ = (2 * (Real.log 4 + 1) + (Real.log 4 + 1) ^ 2) * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by ring

/-- Multiplicative Sidon upper bound `s_*(A) ≤ C₄ (#A)^(2/3)` for `A = primeProductSet n` and all
sufficiently large `n`. -/
theorem eventually_maxMulSidonCard_primeProductSet_le :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ᶠ n : ℕ in atTop,
      ((primeProductSet n).maxMulSidonCard : ℝ) ≤
        C₄ * (#(primeProductSet n) : ℝ) ^ ((2 : ℝ) / 3) := by
  set c₁ : ℝ := (Real.log 2) ^ 2 / 8
  set C₃ : ℝ := 2 * (Real.log 4 + 1) + (Real.log 4 + 1) ^ 2
  have hc₁ : 0 < c₁ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hC₃ : 0 < C₃ := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C₃ * (1 / c₁) ^ ((2 : ℝ) / 3), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_card_primeProductSet_bounds,
    eventually_maxMulSidonCard_primeProductSet_le_div_log_sq] with n hn2 ⟨hlb, _⟩ hmul_le
  set A := primeProductSet n
  set u : ℝ := (n : ℝ) / Real.log n
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hu_pos : 0 < u := by positivity
  have hu3_le : u ^ 3 ≤ (1 / c₁) * (#A : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀' hc₁]
    have heq : c₁ * u ^ 3 = c₁ * (n : ℝ) ^ 3 / (Real.log n) ^ 3 := by
      simp only [u, div_pow, mul_div_assoc]
    rwa [heq]
  have hu2_eq : (u ^ 3) ^ ((2 : ℝ) / 3) = u ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hu2_le : u ^ 2 ≤ (1 / c₁) ^ ((2 : ℝ) / 3) * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      u ^ 2 = (u ^ 3) ^ ((2 : ℝ) / 3) := hu2_eq.symm
      _ ≤ ((1 / c₁) * (#A : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hu3_le (by norm_num)
      _ = (1 / c₁) ^ ((2 : ℝ) / 3) * (#A : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by positivity) (by positivity)
  have hmul_u : (A.maxMulSidonCard : ℝ) ≤ C₃ * u ^ 2 := by
    simpa only [u, div_pow, mul_div_assoc] using hmul_le
  calc
    (A.maxMulSidonCard : ℝ) ≤ C₃ * u ^ 2 := hmul_u
    _ ≤ C₃ * ((1 / c₁) ^ ((2 : ℝ) / 3) * (#A : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hu2_le hC₃.le
    _ = C₃ * (1 / c₁) ^ ((2 : ℝ) / 3) * (#A : ℝ) ^ ((2 : ℝ) / 3) := by ring

/-! ### 5. Main Existence Theorem and Refutation of the Strong Conjecture -/

/-- Main construction theorem: there exists an absolute constant `C > 0` such that for every
`N : ℕ`, there exists a finite set `A` of positive natural numbers with `#A ≥ N` (and `#A ≥ 3`)
satisfying `s_+(A) ≤ C (#A)^(1/2) log #A` and `s_*(A) ≤ C (#A)^(2/3)`. -/
theorem exists_primeProduct_small_add_mul_sidon :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 0 < a) ∧ N ≤ #A ∧ 3 ≤ #A ∧
      (A.maxAddSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((1 : ℝ) / 2) * Real.log (#A : ℝ) ∧
      (A.maxMulSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₄, hC₄_pos, hmul_ev⟩ := eventually_maxMulSidonCard_primeProductSet_le
  set C₂ : ℝ := 4 * Real.sqrt 2 / Real.log 2
  have hC₂_pos : 0 < C₂ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  set C : ℝ := max C₂ C₄
  have hev := eventually_le_card_primeProductSet.and
    (eventually_maxAddSidonCard_primeProductSet_le.and hmul_ev)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  refine ⟨C, lt_of_lt_of_le hC₂_pos (le_max_left _ _), fun N ↦ ?_⟩
  let n := max N (max 3 n₀)
  obtain ⟨hn_card, hadd, hmul⟩ := hn₀ n (le_trans (le_max_right 3 n₀) (le_max_right N _))
  set A := primeProductSet n
  have hA3 : 3 ≤ #A := le_trans (le_trans (le_max_left 3 n₀) (le_max_right N _)) hn_card
  have hlogA_nonneg : 0 ≤ Real.log (#A : ℝ) := by
    apply Real.log_nonneg
    have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
    linarith
  refine ⟨A, fun a ha ↦ (mem_Icc.mp (primeProductSet_subset_Icc n ha)).1,
    le_trans (le_max_left N _) hn_card, hA3, ?_, ?_⟩
  · refine hadd.trans ?_
    gcongr; exact le_max_left C₂ C₄
  · refine hmul.trans ?_
    gcongr; exact le_max_right C₂ C₄

/-- Combined upper bound corollary: there exists `C > 0` such that for every `N : ℕ`, there exists
a finite set `A` of positive natural numbers with `#A ≥ N`, `#A ≥ 3`, and
`max (s_+(A), s_*(A)) ≤ C (#A)^(2/3)`. -/
theorem exists_primeProduct_max_add_mul_sidon_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 0 < a) ∧ N ≤ #A ∧ 3 ≤ #A ∧
      max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := exists_primeProduct_small_add_mul_sidon
  refine ⟨6 * C₀, by positivity, fun N ↦ ?_⟩
  obtain ⟨A, hApos, hAN, hA3, hadd, hmul⟩ := hmain N
  refine ⟨A, hApos, hAN, hA3, max_le ?_ ?_⟩
  · have hA_pos : (0 : ℝ) < (#A : ℝ) := by
      have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
      linarith
    have hlog6 : Real.log (#A : ℝ) ≤ 6 * (#A : ℝ) ^ ((1 : ℝ) / 6) := by
      simpa using log_le_inv_mul_rpow hA_pos (by norm_num : (0 : ℝ) < 1 / 6)
    have hrpow_combine :
        (#A : ℝ) ^ ((1 : ℝ) / 2) * (#A : ℝ) ^ ((1 : ℝ) / 6) = (#A : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hA_pos]; norm_num
    calc
      (A.maxAddSidonCard : ℝ) ≤ C₀ * (#A : ℝ) ^ ((1 : ℝ) / 2) * Real.log (#A : ℝ) := hadd
      _ ≤ C₀ * (#A : ℝ) ^ ((1 : ℝ) / 2) * (6 * (#A : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
      _ = 6 * C₀ * ((#A : ℝ) ^ ((1 : ℝ) / 2) * (#A : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = 6 * C₀ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by rw [hrpow_combine]
  · have hrpow_nonneg : 0 ≤ (#A : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith

private lemma maxAddSidonCard_image_natCast_real_le (A : Finset ℕ) :
    (A.image (Nat.cast : ℕ → ℝ)).maxAddSidonCard ≤ A.maxAddSidonCard := by
  obtain ⟨B', hB'A, hB'Sid, hB'card⟩ :=
    Finset.exists_subset_isAddSidon_card_eq (A.image (Nat.cast : ℕ → ℝ))
  rcases Finset.subset_image_iff.mp hB'A with ⟨B, hBA, rfl⟩
  rw [← hB'card, Finset.card_image_of_injective B (Nat.cast_injective (R := ℝ))]
  refine Finset.card_le_maxAddSidonCard hBA fun a ha b hb c hc d hd heq ↦ ?_
  have heq' : (a : ℝ) + (b : ℝ) = (c : ℝ) + (d : ℝ) := by exact_mod_cast heq
  have himg : ∀ {x : ℕ}, x ∈ (B : Set ℕ) →
      (x : ℝ) ∈ ((B.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) :=
    fun hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))
  rcases hB'Sid (himg ha) (himg hb) (himg hc) (himg hd) heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩

private lemma maxMulSidonCard_image_natCast_real_le (A : Finset ℕ) :
    (A.image (Nat.cast : ℕ → ℝ)).maxMulSidonCard ≤ A.maxMulSidonCard := by
  obtain ⟨B', hB'A, hB'Sid, hB'card⟩ :=
    Finset.exists_subset_isMulSidon_card_eq (A.image (Nat.cast : ℕ → ℝ))
  rcases Finset.subset_image_iff.mp hB'A with ⟨B, hBA, rfl⟩
  rw [← hB'card, Finset.card_image_of_injective B (Nat.cast_injective (R := ℝ))]
  refine Finset.card_le_maxMulSidonCard hBA fun a ha b hb c hc d hd heq ↦ ?_
  have heq' : (a : ℝ) * (b : ℝ) = (c : ℝ) * (d : ℝ) := by exact_mod_cast heq
  have himg : ∀ {x : ℕ}, x ∈ (B : Set ℕ) →
      (x : ℝ) ∈ ((B.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) :=
    fun hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))
  rcases hB'Sid (himg ha) (himg hb) (himg hc) (himg hd) heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩

/-- For every `ε < 1 / 3`, no constant `c > 0` satisfies `max(s_+(A), s_*(A)) ≥ c (#A)^(1 - ε)`
for all nonempty finite sets `A ⊂ ℝ`. -/
theorem not_exists_const_max_sidon_ge_rpow_one_sub_of_lt_third {ε : ℝ} (hε : ε < 1 / 3) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        c * (#A : ℝ) ^ (1 - ε) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  rintro ⟨c, hc_pos, hconj⟩
  obtain ⟨C, hC_pos, hmain⟩ := exists_primeProduct_max_add_mul_sidon_le
  set δ : ℝ := 1 / 3 - ε
  have hδ_pos : 0 < δ := by simp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c) ^ (1 / δ))
  obtain ⟨A, _, hAN, hA3, hAub⟩ := hmain N
  let B : Finset ℝ := A.image (Nat.cast : ℕ → ℝ)
  have hB_card : #B = #A := Finset.card_image_of_injective A (Nat.cast_injective (R := ℝ))
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hle : c * (#A : ℝ) ^ (1 - ε) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    have hB := hconj B hB_ne
    rw [hB_card] at hB
    have h1 : (B.maxAddSidonCard : ℝ) ≤ (A.maxAddSidonCard : ℝ) := by
      exact_mod_cast maxAddSidonCard_image_natCast_real_le A
    have h2 : (B.maxMulSidonCard : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
      exact_mod_cast maxMulSidonCard_image_natCast_real_le A
    exact hB.trans ((max_le_max h1 h2).trans hAub)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
    linarith
  have hrpow_split : (#A : ℝ) ^ (1 - ε) = (#A : ℝ) ^ δ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hA_pos]; congr 1; simp [δ]; ring
  have hcA_le_C : c * (#A : ℝ) ^ δ ≤ C := by
    rw [hrpow_split, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hA_gt : (C / c) ^ (1 / δ) < (#A : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hAN)
  have hAδ_gt : C / c < (#A : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hA_gt hδ_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
  have := (div_lt_iff₀' hc_pos).mp hAδ_gt
  linarith

/-- Refutation of the strong Klurman–Pohoata conjecture: it is false that for every `ε > 0` there
exists `c > 0` such that every nonempty finite subset `A ⊂ ℝ` satisfies
`max(s_+(A), s_*(A)) ≥ c (#A)^(1 - ε)`. -/
theorem not_forall_eps_exists_max_sidon_ge_rpow_one_sub :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        c * (#A : ℝ) ^ (1 - ε) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  intro hall
  exact not_exists_const_max_sidon_ge_rpow_one_sub_of_lt_third
    (ε := 1 / 6) (by norm_num) (hall (1 / 6) (by norm_num))

/-- Refutation of `Real.StrongKlurmanPohoataSidonConjecture`. -/
theorem not_strongKlurmanPohoataSidonConjecture : ¬ Real.StrongKlurmanPohoataSidonConjecture := by
  rw [Real.strongKlurmanPohoataSidonConjecture_iff]
  exact not_forall_eps_exists_max_sidon_ge_rpow_one_sub

/-- The Klurman–Pohoata conjecture (`\eqref{conj}`): there exists a constant `c > 0` such that
every finite subset `A ⊂ ℝ` satisfies `max(s_+(A), s_*(A)) ≫ |A|^{1/2 + c}`. -/
public abbrev KlurmanPohoataSidonConjecture : Prop :=
  Real.KlurmanPohoataSidonConjecture

/-- The strong Klurman–Pohoata conjecture (`\eqref{conj2}`): for every `ε > 0`, every nonempty
finite subset `A ⊂ ℝ` satisfies `max(s_+(A), s_*(A)) ≫ |A|^{1 - ε}`. -/
public abbrev StrongKlurmanPohoataSidonConjecture : Prop :=
  Real.StrongKlurmanPohoataSidonConjecture

/-- Casting a finite set of natural numbers into `ℝ` preserves the maximum additive Sidon
subset cardinality `s_+(A)`. -/
theorem maxAddSidonCard_image_natCast (A : Finset ℕ) :
    (A.image (Nat.cast : ℕ → ℝ)).maxAddSidonCard = A.maxAddSidonCard := by
  refine le_antisymm (maxAddSidonCard_image_natCast_real_le A) ?_
  obtain ⟨B, hBA, hBSid, hBcard⟩ := Finset.exists_subset_isAddSidon_card_eq A
  rw [← hBcard, ← Finset.card_image_of_injective B (Nat.cast_injective (R := ℝ))]
  refine Finset.card_le_maxAddSidonCard (Finset.image_subset_image hBA) ?_
  intro a ha b hb c hc d hd heq
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨c', hc', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hd) with ⟨d', hd', rfl⟩
  have heq' : a' + b' = c' + d' := Nat.cast_injective (R := ℝ) (by exact_mod_cast heq)
  rcases hBSid (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (Finset.mem_coe.mpr hc') (Finset.mem_coe.mpr hd') heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Casting a finite set of natural numbers into `ℝ` preserves the maximum multiplicative Sidon
subset cardinality `s_*(A)`. -/
theorem maxMulSidonCard_image_natCast (A : Finset ℕ) :
    (A.image (Nat.cast : ℕ → ℝ)).maxMulSidonCard = A.maxMulSidonCard := by
  refine le_antisymm (maxMulSidonCard_image_natCast_real_le A) ?_
  obtain ⟨B, hBA, hBSid, hBcard⟩ := Finset.exists_subset_isMulSidon_card_eq A
  rw [← hBcard, ← Finset.card_image_of_injective B (Nat.cast_injective (R := ℝ))]
  refine Finset.card_le_maxMulSidonCard (Finset.image_subset_image hBA) ?_
  intro a ha b hb c hc d hd heq
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨c', hc', rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hd) with ⟨d', hd', rfl⟩
  have heq' : a' * b' = c' * d' := Nat.cast_injective (R := ℝ) (by exact_mod_cast heq)
  rcases hBSid (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (Finset.mem_coe.mpr hc') (Finset.mem_coe.mpr hd') heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Real-subset version of Theorem 1.2: there exists an absolute constant
`C > 0` such that for every `N : ℕ`, there exists a finite set `A ⊂ ℝ` of positive integers
with `#A ≥ N` (and `#A ≥ 3`) satisfying `s_+(A) ≤ C (#A)^(1/2) log #A` and
`s_*(A) ≤ C (#A)^(2/3)`. -/
theorem exists_primeProduct_small_add_mul_sidon_real :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset ℝ,
      (∀ a ∈ A, ∃ n : ℕ, 0 < n ∧ (n : ℝ) = a) ∧ N ≤ #A ∧ 3 ≤ #A ∧
      (A.maxAddSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((1 : ℝ) / 2) * Real.log (#A : ℝ) ∧
      (A.maxMulSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC, hmain⟩ := exists_primeProduct_small_add_mul_sidon
  refine ⟨C, hC, fun N ↦ ?_⟩
  obtain ⟨A, hApos, hAN, hA3, hadd, hmul⟩ := hmain N
  let B : Finset ℝ := A.image (Nat.cast : ℕ → ℝ)
  have hBcard : #B = #A := Finset.card_image_of_injective A (Nat.cast_injective (R := ℝ))
  refine ⟨B, ?_, hBcard ▸ hAN, hBcard ▸ hA3, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
    exact ⟨n, hApos n hn, rfl⟩
  · simpa only [B, hBcard, maxAddSidonCard_image_natCast] using hadd
  · simpa only [B, hBcard, maxMulSidonCard_image_natCast] using hmul

/-- Real-subset version of the combined bound in Theorem 1.2: there exists
`C > 0` such that for every `N : ℕ`, there exists a finite set `A ⊂ ℝ` of positive integers
with `#A ≥ N`, `#A ≥ 3`, and `max (s_+(A), s_*(A)) ≤ C (#A)^(2/3)`. -/
theorem exists_primeProduct_max_add_mul_sidon_le_real :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset ℝ,
      (∀ a ∈ A, ∃ n : ℕ, 0 < n ∧ (n : ℝ) = a) ∧ N ≤ #A ∧ 3 ≤ #A ∧
      max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC, hmain⟩ := exists_primeProduct_max_add_mul_sidon_le
  refine ⟨C, hC, fun N ↦ ?_⟩
  obtain ⟨A, hApos, hAN, hA3, hmax⟩ := hmain N
  let B : Finset ℝ := A.image (Nat.cast : ℕ → ℝ)
  have hBcard : #B = #A := Finset.card_image_of_injective A (Nat.cast_injective (R := ℝ))
  refine ⟨B, ?_, hBcard ▸ hAN, hBcard ▸ hA3, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
    exact ⟨n, hApos n hn, rfl⟩
  · simpa only [B, hBcard, maxAddSidonCard_image_natCast, maxMulSidonCard_image_natCast] using hmax

end Papers.arxiv_2103_13066
