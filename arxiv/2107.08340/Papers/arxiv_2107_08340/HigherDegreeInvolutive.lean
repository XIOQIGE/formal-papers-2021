module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleCoalgebra

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Higher-Degree Involutive Structure Constants (`v₀ > 1`)

Following Section 5 (`arXiv:2107.08340v1`, lines 1882–2075) of Guccione, Guccione, and Valqui,
this module establishes the bounded structure-constant engine `CycleStructUpTo`, the untruncated
structure predicate `IsUntruncatedCycleStruct`, and both the finite-`n` and untruncated forms of
Lemma 5.1 through Proposition 5.5 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_08340.CycleStructUpTo`: bounded cycle-coalgebra structure-constant axioms up
  to degree `N`, with diagonal formulas, Kronecker-delta vanishing, low-degree vanishing,
  derivation scaling, and the generating-series differential relation.
* Finite-`n` results on `TruncPolyDual K n`: `structCoeff_diag_eq_zero_of_lt_v0`,
  `structCoeff_diag_v0`, `structCoeff_zero_eq_delta`, `structCoeff_eq_zero_of_lt_v0_of_add_lt`,
  `structCoeff_v0_eq_mul_of_add_lt`, `coeff_g_mul_deriv_f_eq_of_lt`.
* Untruncated results on `IsUntruncatedCycleStruct`: `isUntruncatedCycleStruct_iff`,
  `isUntruncatedCycleStruct_sccCoeff`, `isUntruncatedCycleStruct_scaleStructCoeff`,
  `untrunc_diag_eq_zero_of_lt_v0`, `untrunc_diag_v0`, `untrunc_zero_eq_delta`,
  `untrunc_eq_zero_of_lt_v0`, `untrunc_v0_eq_mul`, `untrunc_g_mul_deriv_f_eq`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 5, lines 1882–2075):
  * ``, `` (Lemma 5.1): `structCoeff_diag_eq_zero_of_lt_v0`,
    `structCoeff_diag_v0`, `untrunc_diag_eq_zero_of_lt_v0`, `untrunc_diag_v0`.
  * `` (Proposition 5.2): `structCoeff_zero_eq_delta`,
    `untrunc_zero_eq_delta`.
  * `` (Proposition 5.3):
    `structCoeff_eq_zero_of_lt_v0_of_add_lt`, `untrunc_eq_zero_of_lt_v0`.
  * `` (Proposition 5.4): `structCoeff_v0_eq_mul_of_add_lt`,
    `untrunc_v0_eq_mul`.
  * `` (Proposition 5.5): `coeff_g_mul_deriv_f_eq_of_lt`,
    `untrunc_g_mul_deriv_f_eq`.

## Formalization notes

See `Papers/arxiv_2107_08340/README.md#formalization-notes` for finite-`n` counterexamples to
literal Propositions 5.3 and 5.5 on `TruncPolyDual K n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Bounded Structure-Constant Engine (`CycleStructUpTo`) -/

section BoundedEngine

variable {K : Type*} [Field K]

private lemma sum_range_single {α : Type*} [AddCommMonoid α] {n a : ℕ} (ha : a < n)
    (f : ℕ → α) (hf : ∀ x < n, x ≠ a → f x = 0) : ∑ x ∈ Finset.range n, f x = f a :=
  Finset.sum_eq_single a (fun x hx hxa ↦ hf x (Finset.mem_range.mp hx) hxa)
    (fun hm ↦ absurd (Finset.mem_range.mpr ha) hm)

private lemma sum_range_add {α : Type*} [AddCommMonoid α] {n a b : ℕ} (hab : a ≠ b)
    (ha : a < n) (hb : b < n) (f : ℕ → α) (hf : ∀ x < n, x ≠ a → x ≠ b → f x = 0) :
    ∑ x ∈ Finset.range n, f x = f a + f b :=
  Finset.sum_eq_add a b hab (fun x hx h ↦ hf x (Finset.mem_range.mp hx) h.1 h.2)
    (fun hm ↦ absurd (Finset.mem_range.mpr ha) hm)
    (fun hm ↦ absurd (Finset.mem_range.mpr hb) hm)

private lemma sum_antidiag_single {α : Type*} [AddCommMonoid α] {n a : ℕ} (ha : a ≤ n)
    (f : ℕ × ℕ → α) (hf : ∀ p ∈ Finset.antidiagonal n, p.1 ≠ a → f p = 0) :
    ∑ p ∈ Finset.antidiagonal n, f p = f (a, n - a) :=
  Finset.sum_eq_single (a, n - a)
    (fun p hp hne ↦ hf p hp fun h1 ↦ hne (Prod.ext h1 (by
      have := Finset.mem_antidiagonal.mp hp; omega)))
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)

private lemma sum_antidiag_add {α : Type*} [AddCommMonoid α] {n a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n) (hb : b ≤ n) (f : ℕ × ℕ → α)
    (hf : ∀ p ∈ Finset.antidiagonal n, p.1 ≠ a → p.1 ≠ b → f p = 0) :
    ∑ p ∈ Finset.antidiagonal n, f p = f (a, n - a) + f (b, n - b) :=
  Finset.sum_eq_add (a, n - a) (b, n - b) (fun h ↦ hab (congrArg Prod.fst h))
    (fun p hp hne ↦ hf p hp
      (fun h1 ↦ hne.1 (Prod.ext h1 (by have := Finset.mem_antidiagonal.mp hp; omega)))
      (fun h2 ↦ hne.2 (Prod.ext h2 (by have := Finset.mem_antidiagonal.mp hp; omega))))
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)

/-- Cycle-coalgebra structure-constant axioms holding up to degree `< N`: counit identity,
Cauchy comultiplicativity, triangular vanishing `i < k → c i j k = 0`, and braid symmetry
`braidSumR c i j k = braidSumR c i k j` for `i, j, k < N`. -/
structure CycleStructUpTo (N : ℕ) (c : ℕ → ℕ → ℕ → K) : Prop where
  /-- Counit identity `c i j 0 = δ_{0, i + j}` for `i, j < N`. -/
  zero_right : ∀ i < N, ∀ j < N, c i j 0 = if i + j = 0 then 1 else 0
  /-- Cauchy comultiplicativity in the output degree for `i, j, l + h < N`. -/
  add_right : ∀ i < N, ∀ j < N, ∀ l h, l + h < N →
    c i j (l + h) = ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
      c ab.1 cd.1 l * c ab.2 cd.2 h
  /-- Triangular vanishing `c i j k = 0` for `i < k`. -/
  lt_zero : ∀ i j k, i < k → c i j k = 0
  /-- Polynomial braid symmetry `braidSumR c i j k = braidSumR c i k j` for `i, j, k < N`. -/
  braid : ∀ i < N, ∀ j < N, ∀ k < N, braidSumR c i j k = braidSumR c i k j

/-- Structure constants of a normalized cycle coalgebra on `TruncPolyDual K n` satisfy
`CycleStructUpTo n`. -/
theorem cycleStructUpTo_of_isCycleCoalgebra [CharZero K] {n : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hp : IsCycleCoalgebra p) (hp10 : structCoeff p.toLinearMap 1 0 1 = 1) :
    CycleStructUpTo n (structCoeff p.toLinearMap) where
  zero_right i hi j hj := structCoeff_zero_eq p hi hj
  add_right i hi j hj l h _ := structCoeff_add_eq p hi hj l h
  lt_zero i j k hik := by
    have hreg : IsRegularQMagmaCoalgebra p p :=
      (isRegularQMagmaCoalgebra_iff_structCoeff p p hn).mpr
        ⟨hp10 ▸ one_ne_zero, hp10 ▸ one_ne_zero⟩
    exact structCoeff_eq_zero_of_lt_left hn hreg hik
  braid i hi j hj k hk := by
    have h10 : structCoeff p.toLinearMap 1 0 1 ≠ 0 := hp10 ▸ one_ne_zero
    have h := (isCycleCoalgebra_iff_structCoeff_one hn h10).mp hp i hi j hj k hk
    simpa only [ternarySumLHS_def, ternarySumRHS_eq_ternarySumLHS, braidSumR_def] using h

/-- Standard cycle-coalgebra structure constants `sccCoeff f v₀` satisfy `CycleStructUpTo N`
for every `N`. -/
theorem cycleStructUpTo_sccCoeff [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (N : ℕ) :
    CycleStructUpTo N (sccCoeff f v₀) where
  zero_right i _ j _ := sccCoeff_zero_right f v₀ i j
  add_right i _ j _ l h _ := sccCoeff_add f v₀ i j l h
  lt_zero _ _ _ h := sccCoeff_eq_zero_of_lt f v₀ h
  braid i _ j _ k _ := braidSumR_sccCoeff_symm hf i j k

/-- Vanishing `c 0 j 1 = 0` for any `CycleStructUpTo N c`. -/
theorem CycleStructUpTo.zero_left {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (j : ℕ) : c 0 j 1 = 0 :=
  hc.lt_zero 0 j 1 (by omega)

/-- Counit vanishing `c i j 0 = 0` when `i + j ≠ 0` and `i, j < N`. -/
theorem CycleStructUpTo.zero_right_eq_zero {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i + j ≠ 0) :
    c i j 0 = 0 := by
  rw [hc.zero_right i hi j hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Diagonal comultiplicative recursion for `c (k + 1) j (k + 1)`. -/
theorem CycleStructUpTo.diag_comul {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) {k j : ℕ} (hk : k + 1 < N) (hj : j < N) :
    c (k + 1) j (k + 1) =
      ∑ ab ∈ Finset.antidiagonal j, c 1 ab.1 1 * c k ab.2 k := by
  have h := hc.add_right (k + 1) hk j hj 1 k (by omega)
  rw [add_comm 1 k] at h
  rw [h, sum_antidiag_single (a := 1) (by omega)]
  · simp
  · intro ab hab ha1
    have hab' := Finset.mem_antidiagonal.mp hab
    refine Finset.sum_eq_zero fun cd _ ↦ ?_
    by_cases ha0 : ab.1 = 0
    · rw [ha0, hc.zero_left, zero_mul]
    · rw [hc.lt_zero ab.2 cd.2 k (by omega), mul_zero]

/-- Diagonal normalization `c k 0 k = 1` for `k < N`. -/
theorem CycleStructUpTo.diag_zero {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (h10 : c 1 0 1 = 1) {k : ℕ} (hk : k < N) :
    c k 0 k = 1 := by
  induction k with
  | zero => simp [hc.zero_right 0 hk 0 hk]
  | succ k ih =>
    rw [hc.diag_comul hk (by omega), Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h10,
      ih (by omega), mul_one]

/-- Diagonal generating-series identity `c k b k = coeff b (f ^ k)` for `k, b < N`. -/
theorem CycleStructUpTo.diag_eq_pow_coeff {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) {f : PowerSeries K} (hf : ∀ j < N, coeff j f = c 1 j 1)
    {k b : ℕ} (hk : k < N) (hb : b < N) :
    c k b k = coeff b (f ^ k) := by
  induction k generalizing b with
  | zero => rw [hc.zero_right 0 hk b hb, pow_zero, coeff_one]; simp
  | succ k ih =>
    rw [hc.diag_comul hk hb, pow_succ', coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    rw [hf ab.1 (by omega), ih (by omega) (by omega)]

/-- Diagonal low-degree vanishing `c k i k = 0` for `0 < i < v₀`. -/
theorem CycleStructUpTo.diag_eq_zero_of_lt_v0 {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    {k i : ℕ} (hk : k < N) (hi0 : 0 < i) (hiv : i < v₀) (hin : i < N) :
    c k i k = 0 := by
  induction k with
  | zero => exact hc.zero_right_eq_zero hk hin (by omega)
  | succ k ih =>
    rw [hc.diag_comul hk hin, sum_antidiag_single (a := 0) (by omega)]
    · rw [Nat.sub_zero, h10, one_mul, ih (by omega)]
    · intro ab hab ha0
      have hab' := Finset.mem_antidiagonal.mp hab
      rw [hgap ab.1 (by omega) (by omega), zero_mul]

/-- Diagonal degree-`v₀` scaling `c k v₀ k = k * c 1 v₀ 1` for `k < N`. -/
theorem CycleStructUpTo.diag_v0 {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀ : 0 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    {k : ℕ} (hk : k < N) :
    c k v₀ k = (k : K) * c 1 v₀ 1 := by
  induction k with
  | zero => rw [hc.zero_right_eq_zero hk hv₀N (by omega)]; simp
  | succ k ih =>
    rw [hc.diag_comul hk hv₀N, sum_antidiag_add (a := 0) (b := v₀) (by omega) (by omega) le_rfl]
    · simp only [Nat.sub_zero, Nat.sub_self]
      rw [h10, one_mul, ih (by omega), hc.diag_zero h10 (by omega), mul_one]; push_cast; ring
    · intro ab hab ha0 hav
      have hab' := Finset.mem_antidiagonal.mp hab
      rw [hgap ab.1 (by omega) (by omega), zero_mul]

private lemma CycleStructUpTo.zero_step_linear {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (h10 : c 1 0 1 = 1) {d : ℕ} (hd : 0 < d)
    (hih : ∀ d' < d, 0 < d' → ∀ k, k + d' < N → c (k + d') 0 k = 0)
    {k : ℕ} (hk : k + d < N) :
    c (k + d) 0 k = (k : K) * c (1 + d) 0 1 := by
  induction k with
  | zero => rw [hc.zero_right_eq_zero hk (by omega) (by omega)]; simp
  | succ k ih =>
    have hadd := hc.add_right (k + 1 + d) hk 0 (by omega) 1 k (by omega)
    rw [add_comm 1 k] at hadd; rw [hadd]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [sum_antidiag_add (a := 1) (b := 1 + d) (by omega) (by omega) (by omega)]
    · rw [show k + 1 + d - 1 = k + d by omega, show k + 1 + d - (1 + d) = k by omega,
        h10, one_mul, ih (by omega), hc.diag_zero h10 (by omega), mul_one]; push_cast; ring
    · intro ab hab ha1 had
      have hab' := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hc.zero_left, zero_mul]
      · by_cases hb : ab.2 < k
        · rw [hc.lt_zero ab.2 0 k hb, mul_zero]
        · have := hih (ab.1 - 1) (by omega) (by omega) 1 (by omega)
          rw [show 1 + (ab.1 - 1) = ab.1 by omega] at this; rw [this, zero_mul]

private lemma CycleStructUpTo.step_linear_lt_v0 {N v₀ d s : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    (hd : 0 < d) (hs0 : 0 < s) (hsv : s < v₀) (hsN : s < N)
    (hzero1 : ∀ r, 1 < r → r < 1 + d → c r 0 1 = 0)
    (hlow1 : ∀ r, 1 ≤ r → r ≤ 1 + d → ∀ t, 0 < t → t ≤ s → (r < 1 + d ∨ t < s) → c r t 1 = 0) :
    ∀ u, u + d < N → c (u + d) s u = (u : K) * c (1 + d) s 1 := by
  intro u
  induction u with
  | zero => intro huN; rw [hc.zero_right_eq_zero huN hsN (by omega)]; simp
  | succ u ihu =>
    intro huN
    have hadd := hc.add_right (u + 1 + d) huN s hsN 1 u (by omega)
    rw [add_comm 1 u] at hadd
    rw [hadd, sum_antidiag_add (a := 1) (b := 1 + d) (by omega) (by omega) (by omega)]
    · rw [show u + 1 + d - 1 = u + d by omega, show u + 1 + d - (1 + d) = u by omega]
      have hp1 : ∑ cd ∈ Finset.antidiagonal s, c 1 cd.1 1 * c (u + d) cd.2 u =
          (u : K) * c (1 + d) s 1 := by
        rw [sum_antidiag_single (a := 0) (by omega)]
        · rw [Nat.sub_zero, h10, one_mul, ihu (by omega)]
        · intro cd hcd hc0
          have hcd' := Finset.mem_antidiagonal.mp hcd
          rw [hgap cd.1 (by omega) (by omega), zero_mul]
      have hp2 : ∑ cd ∈ Finset.antidiagonal s, c (1 + d) cd.1 1 * c u cd.2 u = c (1 + d) s 1 := by
        rw [sum_antidiag_single (a := s) le_rfl]
        · rw [Nat.sub_self, hc.diag_zero h10 (by omega), mul_one]
        · intro cd hcd hcs
          have hcd' := Finset.mem_antidiagonal.mp hcd
          by_cases hc0 : cd.1 = 0
          · rw [hc.diag_eq_zero_of_lt_v0 h10 hgap (by omega) (by omega) (by omega) (by omega),
              mul_zero]
          · rw [hlow1 (1 + d) (by omega) le_rfl cd.1 (by omega) (by omega) (Or.inr (by omega)),
              zero_mul]
      rw [hp1, hp2]; push_cast; ring
    · intro ab hab ha1 had
      have hab' := Finset.mem_antidiagonal.mp hab
      refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      have hcd' := Finset.mem_antidiagonal.mp hcd
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hc.zero_left, zero_mul]
      by_cases hbu : ab.2 < u
      · rw [hc.lt_zero ab.2 cd.2 u hbu, mul_zero]
      by_cases hc0 : cd.1 = 0
      · rw [hc0, hzero1 ab.1 (by omega) (by omega), zero_mul]
      · rw [hlow1 ab.1 (by omega) (by omega) cd.1 (by omega) (by omega) (Or.inl (by omega)),
          zero_mul]

private lemma CycleStructUpTo.braid_i_zero_k_rhs {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀ : 0 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    {d : ℕ} (hd : 0 < d) (hdN : 1 + d < N)
    (hih : ∀ d' < d, 0 < d' → ∀ k, k + d' < N → c (k + d') 0 k = 0)
    {i k : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ 1 + d) (hk0 : 0 < k) (hkv : k ≤ v₀) :
    braidSumR c i k 0 =
      c i k 1 +
        if i = 1 + d ∧ k = v₀ then ((1 + d : ℕ) : K) * c 1 v₀ 1 * c (1 + d) 0 1 else 0 := by
  have hvan_h : ∀ h < i + 1, h ≠ 1 → h ≠ 1 + d → c h 0 1 = 0 := fun h hh h1 hd1 ↦ by
    by_cases h0 : h = 0
    · rw [h0, hc.zero_left]
    · have := hih (h - 1) (by omega) (by omega) 1 (by omega)
      rwa [show 1 + (h - 1) = h by omega] at this
  rw [braidSumR_def, sum_antidiag_single (a := k) le_rfl]
  · simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [hc.zero_right 0 (by omega) 0 (by omega), ite_eq_left_iff.mpr (by omega)]
    simp only [mul_one]
    by_cases hid' : i = 1 + d
    · subst hid'
      rw [sum_range_add (a := 1) (b := 1 + d) (by omega) (by omega) (by omega)]
      · rw [h10, mul_one]; congr 1
        by_cases hkv' : k = v₀
        · subst hkv'
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
            hc.diag_v0 hv₀ hv₀N h10 hgap hdN]
        · rw [ite_eq_right_iff.mpr (by omega),
            hc.diag_eq_zero_of_lt_v0 h10 hgap hdN hk0 (by omega) (by omega), zero_mul]
      · intro h hh h1 hd1; rw [hvan_h h hh h1 hd1, mul_zero]
    · rw [ite_eq_right_iff.mpr (by omega), add_zero, sum_range_single (a := 1) (by omega)]
      · rw [h10, mul_one]
      · intro h hh h1; rw [hvan_h h hh h1 (by omega), mul_zero]
  · intro ab hab hak
    have hab' := Finset.mem_antidiagonal.mp hab
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]

private lemma CycleStructUpTo.braid_i_zero_k_lhs {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    {d : ℕ} (hd : 0 < d) (hdN : 1 + d < N)
    (hih : ∀ d' < d, 0 < d' → ∀ k, k + d' < N → c (k + d') 0 k = 0)
    {i k : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ 1 + d) (hk0 : 0 < k) (hkv : k ≤ v₀)
    (hlow : ∀ l, 0 < l → l + d < k → c i l 1 = 0) :
    braidSumR c i 0 k =
      c i k 1 +
        (if d < k then ((k - d : ℕ) : K) * c (1 + d) 0 1 * c i (k - d) 1 else 0) +
        (if i = 1 + d ∧ k = v₀ then c (1 + d) 0 1 * c 1 v₀ 1 else 0) := by
  rw [braidSumR_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have hterm_i :
      ∑ l ∈ Finset.range (k + 1), c i 0 i * c k 0 l * c i l 1 =
        c i k 1 + if d < k then ((k - d : ℕ) : K) * c (1 + d) 0 1 * c i (k - d) 1 else 0 := by
    rw [hc.diag_zero h10 (by omega)]; simp only [one_mul]
    by_cases hdk : d < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdk h),
        sum_range_add (a := k) (b := k - d) (by omega) (by omega) (by omega)]
      · rw [hc.diag_zero h10 (by omega), one_mul]
        have hlin := hc.zero_step_linear h10 hd hih (k := k - d) (by omega)
        rw [show k - d + d = k by omega] at hlin; rw [hlin]
      · intro l hl hlk hld
        by_cases hl0 : l = 0
        · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), zero_mul]
        · by_cases hlt : l + d < k
          · rw [hlow l (by omega) hlt, mul_zero]
          · have := hih (k - l) (by omega) (by omega) l (by omega)
            rw [show l + (k - l) = k by omega] at this; rw [this, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdk), add_zero,
        sum_range_single (a := k) (by omega)]
      · rw [hc.diag_zero h10 (by omega), one_mul]
      · intro l hl hlk
        by_cases hl0 : l = 0
        · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), zero_mul]
        · have := hih (k - l) (by omega) (by omega) l (by omega)
          rw [show l + (k - l) = k by omega] at this; rw [this, zero_mul]
  have hterm_1 :
      ∑ l ∈ Finset.range (k + 1), c i 0 1 * c k 0 l * c 1 l 1 =
        if i = 1 + d ∧ k = v₀ then c (1 + d) 0 1 * c 1 v₀ 1 else 0 := by
    by_cases hcond : i = 1 + d ∧ k = v₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hcond.1, hcond.2,
        sum_range_single (a := v₀) (by omega)]
      · rw [hc.diag_zero h10 hv₀N, mul_one]
      · intro l hl hlv
        by_cases hl0 : l = 0
        · rw [hl0, hc.zero_right_eq_zero hv₀N (by omega) (by omega), mul_zero, zero_mul]
        · rw [hgap l (by omega) (by omega), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl' := Finset.mem_range.mp hl
      by_cases hi : i = 1 + d
      · by_cases hl0 : l = 0
        · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]
        · rw [hgap l (by omega) (by omega), mul_zero]
      · have := hih (i - 1) (by omega) (by omega) 1 (by omega)
        rw [show 1 + (i - 1) = i by omega] at this; rw [this, zero_mul, zero_mul]
  rw [sum_range_add (a := i) (b := 1) (by omega) (by omega) (by omega)]
  · exact congrArg₂ (· + ·) hterm_i hterm_1
  · intro h hh hi' h1'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h0 : h = 0
    · rw [h0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), zero_mul, zero_mul]
    · have := hih (i - h) (by omega) (by omega) h (by omega)
      rw [show h + (i - h) = i by omega] at this; rw [this, zero_mul, zero_mul]

/-- Kronecker-delta identity `c j 0 k = δ_{jk}` for all `j, k < N` in `CycleStructUpTo N c`
whenever `1 < v₀ < N`, `c 1 0 1 = 1`, `c 1 i 1 = 0` (`0 < i < v₀`), and `c 1 v₀ 1 ≠ 0`. -/
theorem CycleStructUpTo.zero_eq_delta [CharZero K] {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀ : 1 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0) :
    ∀ j < N, ∀ k < N, c j 0 k = if j = k then 1 else 0 := by
  have hmain : ∀ d, 0 < d → ∀ k, k + d < N → c (k + d) 0 k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd k hk
      by_cases hk0 : k = 0
      · subst hk0; exact hc.zero_right_eq_zero hk (by omega) (by omega)
      have hdN : 1 + d < N := by omega
      rw [hc.zero_step_linear h10 hd ih hk]
      suffices ht : c (1 + d) 0 1 = 0 by rw [ht, mul_zero]
      by_contra ht
      by_cases hdv : v₀ ≤ d
      · have hbr := hc.braid (1 + d) hdN 0 (by omega) v₀ hv₀N
        rw [hc.braid_i_zero_k_lhs hv₀N h10 hgap hd hdN ih (by omega) le_rfl (by omega) le_rfl
              (fun _ _ h ↦ absurd h (by omega)),
          hc.braid_i_zero_k_rhs (by omega) hv₀N h10 hgap hd hdN ih (by omega) le_rfl
              (by omega) le_rfl] at hbr
        simp only [show ¬ d < v₀ by omega, ↓reduceIte, add_zero, and_self] at hbr
        have hmul : (d : K) * c 1 v₀ 1 * c (1 + d) 0 1 = 0 := by
          push_cast at hbr; linear_combination -hbr
        exact absurd hmul (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv0ne) ht)
      · push Not at hdv
        set m₀ := v₀ - d with hm₀_def
        have hm₀_pos : 0 < m₀ := by omega
        have hlow_strict : ∀ m ≤ m₀, 0 < m → ∀ i, 1 ≤ i → i ≤ 1 + d →
            (i < 1 + d ∨ m < m₀) → c i m 1 = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hmm₀ hm0 i hi1 hid hor
            by_cases hi1' : i = 1
            · rw [hi1']; exact hgap m hm0 (by omega)
            have hbr := hc.braid i (by omega) 0 (by omega) (d + m) (by omega)
            have hlow_i : ∀ l, 0 < l → l + d < d + m → c i l 1 = 0 := fun l hl0 hlt ↦
              ihm l (by omega) (by omega) hl0 i hi1 hid (Or.inr (by omega))
            rw [hc.braid_i_zero_k_lhs hv₀N h10 hgap hd hdN ih (by omega) hid (by omega)
                  (by omega) hlow_i,
              hc.braid_i_zero_k_rhs (by omega) hv₀N h10 hgap hd hdN ih (by omega) hid
                  (by omega) (by omega)] at hbr
            have hnot : ¬ (i = 1 + d ∧ d + m = v₀) := by omega
            simp only [show d < d + m by omega, ↓reduceIte, hnot, add_zero,
              show d + m - d = m by omega] at hbr
            have hmul : (m : K) * c (1 + d) 0 1 * c i m 1 = 0 := by linear_combination hbr
            exact (mul_eq_zero.mp hmul).resolve_left
              (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ht)
        have hx_eq : (m₀ : K) * c (1 + d) m₀ 1 = (d : K) * c 1 v₀ 1 := by
          have hbr := hc.braid (1 + d) hdN 0 (by omega) v₀ hv₀N
          have hlow_d : ∀ l, 0 < l → l + d < v₀ → c (1 + d) l 1 = 0 := fun l hl0 hlt ↦
            hlow_strict l (by omega) hl0 (1 + d) (by omega) le_rfl (Or.inr (by omega))
          rw [hc.braid_i_zero_k_lhs hv₀N h10 hgap hd hdN ih (by omega) le_rfl (by omega) le_rfl
                hlow_d,
            hc.braid_i_zero_k_rhs (by omega) hv₀N h10 hgap hd hdN ih (by omega) le_rfl
                (by omega) le_rfl] at hbr
          simp only [hdv, ↓reduceIte, and_self, ← hm₀_def] at hbr
          have hmul : c (1 + d) 0 1 * ((m₀ : K) * c (1 + d) m₀ 1 - (d : K) * c 1 v₀ 1) = 0 := by
            push_cast at hbr; linear_combination hbr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht)
        have hlow_all : ∀ u r s, r ≤ 1 + d → 0 < s → s ≤ m₀ →
            c r s u = if r = 1 + d ∧ s = m₀ ∧ u = 1 then c (1 + d) m₀ 1 else 0 := by
          intro u
          induction u with
          | zero =>
            intro r s hr hs0 hsm
            rw [hc.zero_right_eq_zero (by omega) (by omega) (by omega),
              ite_eq_right_iff.mpr (by omega)]
          | succ u ihu =>
            intro r s hr hs0 hsm
            by_cases hu0 : u = 0
            · subst hu0
              by_cases hr0 : r = 0
              · rw [hr0, hc.zero_left, ite_eq_right_iff.mpr (by omega)]
              by_cases hcond : r = 1 + d ∧ s = m₀
              · simp [hcond]
              · rw [ite_eq_right_iff.mpr (by omega)]
                exact hlow_strict s hsm hs0 r (by omega) hr (by omega)
            · rw [ite_eq_right_iff.mpr (by omega)]
              by_cases hru : r < u + 1
              · exact hc.lt_zero r s (u + 1) hru
              have hadd := hc.add_right r (by omega) s (by omega) 1 u (by omega)
              rw [add_comm 1 u] at hadd; rw [hadd]
              refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
              have hab' := Finset.mem_antidiagonal.mp hab
              have hcd' := Finset.mem_antidiagonal.mp hcd
              by_cases ha0 : ab.1 = 0
              · rw [ha0, hc.zero_left, zero_mul]
              by_cases hbu : ab.2 < u
              · rw [hc.lt_zero ab.2 cd.2 u hbu, mul_zero]
              by_cases hc0 : cd.1 = 0
              · rw [ihu ab.2 cd.2 (by omega) (by omega) (by omega),
                  ite_eq_right_iff.mpr (by omega), mul_zero]
              · rw [hlow_strict cd.1 (by omega) (by omega) ab.1 (by omega) (by omega)
                  (Or.inl (by omega)), zero_mul]
        have hband_zero : ∀ u e, e < d → u + e < N → ∀ s, 0 < s → s ≤ m₀ → c (u + e) s u = 0 := by
          intro u
          induction u with
          | zero => intro e _ heN s hs0 _; exact hc.zero_right_eq_zero heN (by omega) (by omega)
          | succ u ihu =>
            intro e hed huN s hs0 hsm
            have hadd := hc.add_right (u + 1 + e) huN s (by omega) 1 u (by omega)
            rw [add_comm 1 u] at hadd; rw [hadd]
            refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
            have hab' := Finset.mem_antidiagonal.mp hab; have hcd' := Finset.mem_antidiagonal.mp hcd
            by_cases ha0 : ab.1 = 0
            · rw [ha0, hc.zero_left, zero_mul]
            by_cases hbu : ab.2 < u
            · rw [hc.lt_zero ab.2 cd.2 u hbu, mul_zero]
            by_cases hc0 : cd.1 = 0
            · by_cases ha1 : ab.1 = 1
              · have := ihu e hed (by omega) cd.2 (by omega) (by omega)
                rw [show u + e = ab.2 by omega] at this; rw [this, mul_zero]
              · have := ih (ab.1 - 1) (by omega) (by omega) 1 (by omega)
                rw [show 1 + (ab.1 - 1) = ab.1 by omega] at this; rw [hc0, this, zero_mul]
            · rw [hlow_strict cd.1 (by omega) (by omega) ab.1 (by omega) (by omega)
                (Or.inl (by omega)), zero_mul]
        have hband_d : ∀ u, u + d < N → c (u + d) m₀ u = (u : K) * c (1 + d) m₀ 1 :=
          hc.step_linear_lt_v0 h10 hgap hd hm₀_pos (by omega) (by omega)
            (fun r hr1 hrd ↦ by
              have := ih (r - 1) (by omega) (by omega) 1 (by omega)
              rwa [show 1 + (r - 1) = r by omega] at this)
            (fun r hr1 hrd t ht0 htm hor ↦ hlow_strict t htm ht0 r hr1 hrd hor)
        have hbr := hc.braid (1 + d) hdN m₀ (by omega) v₀ hv₀N
        have hlhs : braidSumR c (1 + d) m₀ v₀ =
            c (1 + d) m₀ 1 * c 1 v₀ 1 + (m₀ : K) * (c (1 + d) m₀ 1) ^ 2 := by
          rw [braidSumR_def, sum_antidiag_add (a := m₀) (b := 0) (by omega) le_rfl (by omega)]
          · simp only [Nat.sub_self, Nat.sub_zero]; congr 1
            · rw [sum_range_single (a := 1) (by omega)]
              · rw [sum_range_single (a := v₀) (by omega)]
                · rw [hc.diag_zero h10 hv₀N, mul_one]
                · intro l hl hlv
                  by_cases hl0 : l = 0
                  · rw [hl0, hc.zero_right_eq_zero hv₀N (by omega) (by omega), mul_zero, zero_mul]
                  · rw [hgap l (by omega) (by omega), mul_zero]
              · intro h _ hh1
                exact Finset.sum_eq_zero fun l _ ↦ by
                  rw [hlow_all h (1 + d) m₀ le_rfl hm₀_pos le_rfl,
                    ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2.2 hh1), zero_mul, zero_mul]
            · rw [sum_range_single (a := 1 + d) (by omega)]
              · rw [hc.diag_zero h10 hdN, sum_range_single (a := m₀) (by omega)]
                · have hbd := hband_d m₀ (by omega)
                  rw [show m₀ + d = v₀ by omega] at hbd; rw [one_mul, hbd]; ring
                · intro l hl hlm
                  by_cases hl0 : l = 0
                  · rw [hl0, hc.zero_right_eq_zero hv₀N (by omega) (by omega), mul_zero, zero_mul]
                  · by_cases hlt : l < m₀
                    · rw [hlow_strict l (by omega) (by omega) (1 + d) (by omega) le_rfl
                        (Or.inr hlt), mul_zero]
                    · have hbz := hband_zero l (v₀ - l) (by omega) (by omega) m₀ hm₀_pos le_rfl
                      rw [show l + (v₀ - l) = v₀ by omega] at hbz
                      rw [hbz, mul_zero, zero_mul]
              · intro h hh hhd
                refine Finset.sum_eq_zero fun l hl ↦ ?_
                have hl' := Finset.mem_range.mp hl
                by_cases hh1 : h = 1
                · rw [hh1]
                  by_cases hl0 : l = 0
                  · rw [hl0, hc.zero_right_eq_zero hv₀N (by omega) (by omega), mul_zero, zero_mul]
                  · by_cases hlv : l = v₀
                    · rw [hlv, hc.diag_eq_zero_of_lt_v0 h10 hgap hv₀N hm₀_pos (by omega)
                        (by omega), mul_zero, zero_mul]
                    · rw [hgap l (by omega) (by omega), mul_zero]
                · by_cases hh0 : h = 0
                  · rw [hh0, hc.zero_left, mul_zero]
                  · have := ih (1 + d - h) (by omega) (by omega) h (by omega)
                    rw [show h + (1 + d - h) = 1 + d by omega] at this
                    rw [this, zero_mul, zero_mul]
          · intro ab hab hm0' h0'
            have hab' := Finset.mem_antidiagonal.mp hab
            refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
            rw [hlow_all h (1 + d) ab.1 le_rfl (by omega) (by omega),
              ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2.1 hm0'), zero_mul, zero_mul]
        have hrhs : braidSumR c (1 + d) v₀ m₀ =
            ((v₀ + 1 : ℕ) : K) * c 1 v₀ 1 * c (1 + d) m₀ 1 := by
          rw [braidSumR_def]
          have hinner : ∀ ab ∈ Finset.antidiagonal v₀,
              ∑ h ∈ Finset.range (1 + d + 1), ∑ l ∈ Finset.range (m₀ + 1),
                c (1 + d) ab.1 h * c m₀ ab.2 l * c h l 1 =
              c (1 + d) ab.1 (1 + d) * c m₀ ab.2 m₀ * c (1 + d) m₀ 1 := by
            intro ab hab
            have hab' := Finset.mem_antidiagonal.mp hab
            rw [sum_range_single (a := 1 + d) (by omega)]
            · rw [sum_range_single (a := m₀) (by omega)]
              intro l hl hlm
              by_cases hl0 : l = 0
              · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]
              · rw [hlow_strict l (by omega) (by omega) (1 + d) (by omega) le_rfl
                  (Or.inr (by omega)), mul_zero]
            · intro h hh hhd
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hl' := Finset.mem_range.mp hl
              by_cases hl0 : l = 0
              · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]
              · by_cases hh0 : h = 0
                · rw [hh0, hc.zero_left, mul_zero]
                · rw [hlow_strict l (by omega) (by omega) h (by omega) (by omega)
                    (Or.inl (by omega)), mul_zero]
          rw [Finset.sum_congr rfl hinner,
            sum_antidiag_add (a := v₀) (b := 0) (by omega) le_rfl (by omega)]
          · simp only [Nat.sub_self, Nat.sub_zero]
            rw [hc.diag_v0 (by omega) hv₀N h10 hgap (k := 1 + d) hdN,
              hc.diag_zero h10 (k := m₀) (by omega), hc.diag_zero h10 (k := 1 + d) hdN,
              hc.diag_v0 (by omega) hv₀N h10 hgap (k := m₀) (by omega)]
            have hcast : ((1 + d : ℕ) : K) + (m₀ : K) = ((v₀ + 1 : ℕ) : K) := by
              exact_mod_cast (show 1 + d + m₀ = v₀ + 1 by omega)
            linear_combination hcast * (c 1 v₀ 1 * c (1 + d) m₀ 1)
          · intro ab hab hv0' h0'
            have hab' := Finset.mem_antidiagonal.mp hab
            rw [hc.diag_eq_zero_of_lt_v0 h10 hgap hdN (by omega) (by omega) (by omega),
              zero_mul, zero_mul]
        rw [hlhs, hrhs] at hbr
        have hcastv : (v₀ : K) = (d : K) + (m₀ : K) := by
          exact_mod_cast (show v₀ = d + m₀ by omega)
        have h1 : (m₀ : K) * c (1 + d) m₀ 1 ^ 2 - (v₀ : K) * c 1 v₀ 1 * c (1 + d) m₀ 1 = 0 := by
          push_cast at hbr; linear_combination hbr
        have hzero : (d : K) * (m₀ : K) * (c 1 v₀ 1) ^ 2 = 0 := by
          linear_combination -(m₀ : K) * h1 + ((m₀ : K) * c (1 + d) m₀ 1 + (d : K) * c 1 v₀ 1 -
              (v₀ : K) * c 1 v₀ 1) * hx_eq - (d : K) * c 1 v₀ 1 ^ 2 * hcastv
        exact absurd hzero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 hv0ne))
  intro j hj k hk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (by omega)]; exact hc.lt_zero j 0 k hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact hc.diag_zero h10 hj
  · rw [ite_eq_right_iff.mpr (by omega)]
    have := hmain (j - k) (by omega) k (by omega); rwa [show k + (j - k) = j by omega] at this

private lemma CycleStructUpTo.braidSumR_one {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (j k : ℕ) :
    braidSumR c 1 j k =
      ∑ ab ∈ Finset.antidiagonal j, ∑ l ∈ Finset.range (k + 1),
        c 1 ab.1 1 * c k ab.2 l * c 1 l 1 := by
  rw [braidSumR_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hc.zero_left, mul_zero, Finset.sum_const_zero, zero_add]

/-- Low-degree vanishing `c i j k = 0` for `0 < j < v₀` whenever `i - k + v₀ < N`. -/
theorem CycleStructUpTo.eq_zero_of_lt_v0_of_add_lt [CharZero K] {N v₀ : ℕ}
    {c : ℕ → ℕ → ℕ → K} (hc : CycleStructUpTo N c) (hv₀ : 1 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0) :
    ∀ i < N, ∀ j, 0 < j → j < v₀ → ∀ k < N, i - k + v₀ < N → c i j k = 0 := by
  have hzero := hc.zero_eq_delta hv₀ hv₀N h10 hgap hv0ne
  have hmain : ∀ d, d + v₀ < N → ∀ j, 0 < j → j < v₀ → ∀ k, k + d < N → c (k + d) j k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro hdN j
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro hj0 hjv k hk
        by_cases hd0 : d = 0
        · subst hd0; exact hc.diag_eq_zero_of_lt_v0 h10 hgap hk hj0 hjv (by omega)
        have hlin : ∀ m, m + d < N → c (m + d) j m = (m : K) * c (1 + d) j 1 :=
          hc.step_linear_lt_v0 h10 hgap (by omega) hj0 hjv (by omega)
            (fun r hr1 hrd ↦ by
              rw [hzero r (by omega) 1 (by omega), ite_eq_right_iff.mpr (by omega)])
            (fun r hr1 hrd t ht0 htj hor ↦ by
              by_cases hreq : r = 1 + d
              · rw [hreq]; exact ihj t (by omega) ht0 (by omega) 1 (by omega)
              · have := ihd (r - 1) (by omega) (by omega) t ht0 (by omega) 1 (by omega)
                rwa [show 1 + (r - 1) = r by omega] at this)
        have hbr := hc.braid 1 (by omega) j (by omega) (v₀ + d) (by omega)
        have hlhs : braidSumR c 1 j (v₀ + d) = c (v₀ + d) j v₀ * c 1 v₀ 1 := by
          rw [hc.braidSumR_one, sum_antidiag_single (a := 0) (by omega)]
          · rw [Nat.sub_zero]; simp only [h10, one_mul]
            rw [sum_range_single (a := v₀) (by omega)]
            intro l hl hlv
            by_cases hl0 : l = 0
            · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), zero_mul]
            · by_cases hlt : l < v₀
              · rw [hgap l (by omega) hlt, mul_zero]
              · have := ihd (v₀ + d - l) (by omega) (by omega) j hj0 hjv l (by omega)
                rw [show l + (v₀ + d - l) = v₀ + d by omega] at this; rw [this, zero_mul]
          · intro ab hab ha0
            have hab' := Finset.mem_antidiagonal.mp hab
            exact Finset.sum_eq_zero fun l _ ↦ by
              rw [hgap ab.1 (by omega) (by omega), zero_mul, zero_mul]
        have hrhs : braidSumR c 1 (v₀ + d) j = 0 := by
          rw [hc.braidSumR_one]
          refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun l hl ↦ ?_
          have hab' := Finset.mem_antidiagonal.mp hab; have hl' := Finset.mem_range.mp hl
          by_cases hl0 : l = 0
          · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]
          · rw [hgap l (by omega) (by omega), mul_zero]
        rw [hlhs, hrhs] at hbr
        have hcv : c (v₀ + d) j v₀ = 0 := (mul_eq_zero.mp hbr).resolve_right hv0ne
        rw [hlin v₀ (by omega)] at hcv
        have h1d : c (1 + d) j 1 = 0 :=
          (mul_eq_zero.mp hcv).resolve_left (Nat.cast_ne_zero.mpr (by omega))
        rw [hlin k hk, h1d, mul_zero]
  intro i hi j hj0 hjv k hk hik
  by_cases hlt : i < k
  · exact hc.lt_zero i j k hlt
  · have := hmain (i - k) hik j hj0 hjv k (by omega)
    rwa [show k + (i - k) = i by omega] at this

/-- Derivation scaling `c (k + d) v₀ k = k * c (1 + d) v₀ 1` given low-degree vanishing up to `d`.
-/
theorem CycleStructUpTo.v0_eq_mul_of_low {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀ : 1 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    (hzero : ∀ j < N, ∀ k < N, c j 0 k = if j = k then 1 else 0)
    {d : ℕ} (hlow : ∀ d' ≤ d, ∀ j, 0 < j → j < v₀ → c (1 + d') j 1 = 0) :
    ∀ k, k + d < N → c (k + d) v₀ k = (k : K) * c (1 + d) v₀ 1 := by
  by_cases hd0 : d = 0
  · subst hd0; intro k hk; simpa using hc.diag_v0 (by omega) hv₀N h10 hgap hk
  intro k
  induction k with
  | zero => intro hk; rw [hc.zero_right_eq_zero hk hv₀N (by omega)]; simp
  | succ k ih =>
    intro hk
    have hadd := hc.add_right (k + 1 + d) hk v₀ hv₀N 1 k (by omega)
    rw [add_comm 1 k] at hadd
    rw [hadd, sum_antidiag_add (a := 1) (b := 1 + d) (by omega) (by omega) (by omega)]
    · rw [show k + 1 + d - 1 = k + d by omega, show k + 1 + d - (1 + d) = k by omega]
      have hp1 : ∑ cd ∈ Finset.antidiagonal v₀, c 1 cd.1 1 * c (k + d) cd.2 k =
          (k : K) * c (1 + d) v₀ 1 := by
        rw [sum_antidiag_single (a := 0) (by omega)]
        · rw [Nat.sub_zero, h10, one_mul, ih (by omega)]
        · intro cd hcd hc0
          have hcd' := Finset.mem_antidiagonal.mp hcd
          by_cases hcv : cd.1 = v₀
          · rw [show cd.2 = 0 by omega, hzero (k + d) (by omega) k (by omega),
              ite_eq_right_iff.mpr (by omega), mul_zero]
          · rw [hgap cd.1 (by omega) (by omega), zero_mul]
      have hp2 : ∑ cd ∈ Finset.antidiagonal v₀, c (1 + d) cd.1 1 * c k cd.2 k =
          c (1 + d) v₀ 1 := by
        rw [sum_antidiag_single (a := v₀) le_rfl]
        · rw [Nat.sub_self, hc.diag_zero h10 (by omega), mul_one]
        · intro cd hcd hcv
          have hcd' := Finset.mem_antidiagonal.mp hcd
          by_cases hc0 : cd.1 = 0
          · rw [hc0, hzero (1 + d) (by omega) 1 (by omega),
              ite_eq_right_iff.mpr (by omega), zero_mul]
          · rw [hlow d le_rfl cd.1 (by omega) (by omega), zero_mul]
      rw [hp1, hp2]; push_cast; ring
    · intro ab hab ha1 had
      have hab' := Finset.mem_antidiagonal.mp hab
      refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      have hcd' := Finset.mem_antidiagonal.mp hcd
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hc.zero_left, zero_mul]
      by_cases hbk : ab.2 < k
      · rw [hc.lt_zero ab.2 cd.2 k hbk, mul_zero]
      by_cases hc0 : cd.1 = 0
      · rw [hc0, hzero ab.1 (by omega) 1 (by omega), ite_eq_right_iff.mpr (by omega), zero_mul]
      by_cases hcv : cd.1 = v₀
      · rw [show cd.2 = 0 by omega, hzero ab.2 (by omega) k (by omega),
          ite_eq_right_iff.mpr (by omega), mul_zero]
      · have := hlow (ab.1 - 1) (by omega) cd.1 (by omega) (by omega)
        rw [show 1 + (ab.1 - 1) = ab.1 by omega] at this; rw [this, zero_mul]

/-- Sharp derivation scaling `c i v₀ k = k * c (i - k + 1) v₀ 1` for `k ≤ i` whenever
`i - k + v₀ < N`. -/
theorem CycleStructUpTo.v0_eq_mul_of_add_lt [CharZero K] {N v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hv₀ : 1 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0)
    {i k : ℕ} (hi : i < N) (hik : i - k + v₀ < N) :
    c i v₀ k = if k ≤ i then (k : K) * c (i - k + 1) v₀ 1 else 0 := by
  by_cases hki : k ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]
    have hzero := hc.zero_eq_delta hv₀ hv₀N h10 hgap hv0ne
    have hlow : ∀ d' ≤ i - k, ∀ j, 0 < j → j < v₀ → c (1 + d') j 1 = 0 := fun d' hd' j hj0 hjv ↦
      hc.eq_zero_of_lt_v0_of_add_lt hv₀ hv₀N h10 hgap hv0ne (1 + d') (by omega) j hj0 hjv
        1 (by omega) (by omega)
    have h := hc.v0_eq_mul_of_low hv₀ hv₀N h10 hgap hzero hlow k (by omega)
    rwa [show k + (i - k) = i by omega, show 1 + (i - k) = i - k + 1 by omega] at h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]; exact hc.lt_zero i v₀ k (by omega)

/-- Truncated differential relation `coeff j (g * derivative f) = coeff j (f * (f ^ v₀ - 1))`
for all `j < N`. -/
theorem CycleStructUpTo.coeff_g_mul_deriv_f_eq [CharZero K] {N v₀ : ℕ}
    {c : ℕ → ℕ → ℕ → K} (hc : CycleStructUpTo N c) (hv₀ : 1 < v₀) (hv₀N : v₀ < N)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv01 : c 1 v₀ 1 = 1)
    {f g : PowerSeries K} (hf : ∀ j < N, coeff j f = c 1 j 1)
    (hg0 : coeff 0 g = 0) (hg : ∀ i, 1 ≤ i → i < N → coeff i g = c i v₀ 1) :
    ∀ j < N, coeff j (g * derivative f) = coeff j (f * (f ^ v₀ - 1)) := by
  have hv0ne : c 1 v₀ 1 ≠ 0 := hv01 ▸ one_ne_zero
  have hzero := hc.zero_eq_delta hv₀ hv₀N h10 hgap hv0ne
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hg0, zero_mul,
      coeff_zero_eq_constantCoeff, map_mul, map_sub, map_pow, map_one,
      ← coeff_zero_eq_constantCoeff, hf 0 (by omega), h10, one_pow, sub_self, mul_zero]
  have hbr := hc.braid 1 (by omega) j hj v₀ hv₀N
  have hlhs : braidSumR c 1 j v₀ = coeff j (f * f ^ v₀) := by
    rw [hc.braidSumR_one, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    rw [sum_range_single (a := v₀) (by omega)]
    · rw [hv01, mul_one, hf ab.1 (by omega), hc.diag_eq_pow_coeff hf hv₀N (by omega)]
    · intro l hl hlv
      by_cases hl0 : l = 0
      · rw [hl0, hc.zero_right_eq_zero hv₀N (by omega) (by omega), mul_zero, zero_mul]
      · rw [hgap l (by omega) (by omega), mul_zero]
  have hrhs : braidSumR c 1 v₀ j = coeff j (g * derivative f) + coeff j f := by
    rw [hc.braidSumR_one, sum_antidiag_add (a := 0) (b := v₀) (by omega) (by omega) le_rfl]
    · simp only [Nat.sub_zero, Nat.sub_self, h10, hv01, one_mul]
      have hterm1 : ∑ l ∈ Finset.range (j + 1), c j v₀ l * c 1 l 1 =
          coeff j (g * derivative f) := by
        rw [coeff_mul]; symm
        refine Finset.sum_bij_ne_zero (fun ab _ _ ↦ ab.2 + 1) ?_ ?_ ?_ ?_
        · intro ab hab hne
          have hab' := Finset.mem_antidiagonal.mp hab
          have ha0 : ab.1 ≠ 0 := fun h0 ↦ hne (by rw [h0, hg0, zero_mul])
          exact Finset.mem_range.mpr (by omega)
        · intro a ha _ b hb _ heq
          have ha' := Finset.mem_antidiagonal.mp ha; have hb' := Finset.mem_antidiagonal.mp hb
          exact Prod.ext (by omega) (by omega)
        · intro l hl hne
          have hl' := Finset.mem_range.mp hl
          have hl0 : l ≠ 0 := fun h0 ↦
            hne (by rw [h0, hc.zero_right_eq_zero hj hv₀N (by omega), zero_mul])
          have hlv : v₀ ≤ l := by
            by_contra hlt; exact hne (by rw [hgap l (by omega) (by omega), mul_zero])
          refine ⟨(j - l + 1, l - 1), Finset.mem_antidiagonal.mpr (by omega), ?_, by omega⟩
          rw [hg (j - l + 1) (by omega) (by omega), coeff_derivative,
            show l - 1 + 1 = l by omega, hf l (by omega)]
          have hv0m := hc.v0_eq_mul_of_add_lt hv₀ hv₀N h10 hgap hv0ne (k := l) hj (by omega)
          rw [ite_eq_left_iff.mpr (by omega)] at hv0m
          intro h0; apply hne
          have hcast : ((l - 1 : ℕ) : K) + 1 = (l : K) := by
            exact_mod_cast (show l - 1 + 1 = l by omega)
          rw [hv0m]; linear_combination h0 - c (j - l + 1) v₀ 1 * c 1 l 1 * hcast
        · intro ab hab hne
          have hab' := Finset.mem_antidiagonal.mp hab
          have ha1 : 1 ≤ ab.1 := by
            by_contra h0; exact hne (by rw [show ab.1 = 0 by omega, hg0, zero_mul])
          rw [hg ab.1 ha1 (by omega), coeff_derivative, hf (ab.2 + 1) (by omega)]
          by_cases hlv : v₀ ≤ ab.2 + 1
          · have hv0m := hc.v0_eq_mul_of_add_lt hv₀ hv₀N h10 hgap hv0ne
              (k := ab.2 + 1) hj (by omega)
            rw [ite_eq_left_iff.mpr (by omega), show j - (ab.2 + 1) + 1 = ab.1 by omega] at hv0m
            rw [hv0m]; push_cast; ring
          · rw [hgap (ab.2 + 1) (by omega) (by omega), zero_mul, mul_zero, mul_zero]
      have hterm2 : ∑ l ∈ Finset.range (j + 1), c j 0 l * c 1 l 1 = coeff j f := by
        rw [sum_range_single (a := j) (by omega)]
        · rw [hzero j hj j hj, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hf j hj]
        · intro l hl hlj
          rw [hzero j hj l (by omega), ite_eq_right_iff.mpr (by omega), zero_mul]
      exact congrArg₂ (· + ·) hterm1 hterm2
    · intro ab hab ha0 hav
      have hab' := Finset.mem_antidiagonal.mp hab
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hgap ab.1 (by omega) (by omega), zero_mul, zero_mul]
  rw [hlhs, hrhs] at hbr
  rw [mul_sub, mul_one, map_sub]
  linear_combination -hbr

end BoundedEngine

/-! ### 2. Finite-`n` Results on `TruncPolyDual K n` -/

section FiniteResults

variable {K : Type*} [Field K] [CharZero K]

/-- Diagonal low-degree vanishing: `p_{ki}^k = 0` for `k < n` and `0 < i < v₀`. -/
theorem structCoeff_diag_eq_zero_of_lt_v0 {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    {k i : ℕ} (hk : k < n) (hi0 : 0 < i) (hiv : i < v₀) :
    structCoeff p.toLinearMap k i k = 0 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).diag_eq_zero_of_lt_v0 hp10 hgap hk hi0 hiv
    (by omega)

/-- Diagonal degree-`v₀` scaling: `p_{k, v₀}^k = k * p_{1, v₀}^1` for `k < n`. -/
theorem structCoeff_diag_v0 {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) {k : ℕ} (hk : k < n) :
    structCoeff p.toLinearMap k v₀ k = (k : K) * structCoeff p.toLinearMap 1 v₀ 1 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).diag_v0 (by omega) hv₀n hp10 hgap hk

/-- Unconditional Kronecker-delta identity on `TruncPolyDual K n`: `p_{j0}^k = δ_{jk}`. -/
theorem structCoeff_zero_eq_delta {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 ≠ 0) {j k : ℕ} (hj : j < n) (hk : k < n) :
    structCoeff p.toLinearMap j 0 k = if j = k then 1 else 0 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).zero_eq_delta hv₀ hv₀n hp10 hgap hpv0 j hj k hk

/-- Sharp finite-`n` low-degree vanishing: `p_{ij}^k = 0` for `0 < j < v₀` and `i - k + v₀ < n`. -/
theorem structCoeff_eq_zero_of_lt_v0_of_add_lt {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 ≠ 0)
    {i j k : ℕ} (hi : i < n) (hj0 : 0 < j) (hjv : j < v₀) (hk : k < n) (hik : i - k + v₀ < n) :
    structCoeff p.toLinearMap i j k = 0 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).eq_zero_of_lt_v0_of_add_lt
    hv₀ hv₀n hp10 hgap hpv0 i hi j hj0 hjv k hk hik

/-- Sharp finite-`n` derivation scaling for `i - k + v₀ < n`. -/
theorem structCoeff_v0_eq_mul_of_add_lt {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 ≠ 0) {i k : ℕ} (hi : i < n) (hik : i - k + v₀ < n) :
    structCoeff p.toLinearMap i v₀ k =
      if k ≤ i then (k : K) * structCoeff p.toLinearMap (i - k + 1) v₀ 1 else 0 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).v0_eq_mul_of_add_lt
    hv₀ hv₀n hp10 hgap hpv0 hi hik

/-- Truncated differential relation `(g * derivative f)_j = (f * (f ^ v₀ - 1))_j` for `j < n`. -/
theorem coeff_g_mul_deriv_f_eq_of_lt {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 = 1) {j : ℕ} (hj : j < n) :
    let g : PowerSeries K :=
      ∑ i ∈ Finset.Ico 1 n, C (structCoeff p.toLinearMap i v₀ 1) * X ^ i
    let f : PowerSeries K :=
      ∑ r ∈ Finset.range n, C (structCoeff p.toLinearMap 1 r 1) * X ^ r
    coeff j (g * derivative f) = coeff j (f * (f ^ v₀ - 1)) := by
  intro g f
  have hsum : ∀ (s : Finset ℕ) (a : ℕ → K) (m : ℕ),
      coeff m (∑ r ∈ s, C (a r) * X ^ r) = if m ∈ s then a m else 0 := fun s a m ↦ by
    simp only [map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m ∈ s
    · rw [Finset.sum_eq_single m (fun b _ h ↦ ite_eq_right_iff.mpr (fun e ↦ absurd e.symm h))
        (fun h ↦ absurd hm h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hb) hm
  exact (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).coeff_g_mul_deriv_f_eq
    hv₀ hv₀n hp10 hgap hpv0 (fun r hr ↦ by rw [hsum]; simp [hr])
    (by rw [hsum]; simp) (fun i hi1 hin ↦ by rw [hsum]; simp [hi1, hin]) j hj

end FiniteResults

/-! ### 3. Untruncated Cycle Structures (`IsUntruncatedCycleStruct`) — Structural Results -/

section UntruncatedProps

variable {K : Type*} [Field K]

/-- An untruncated cycle-coalgebra structure constant family `c : ℕ → ℕ → ℕ → K` (corresponding to
the untruncated dual coalgebra `C_∞`), satisfying the counit identity, Cauchy comultiplicativity,
regularity `c 1 0 1 ≠ 0`, triangular vanishing `i < k → c i j k = 0`, and the cycle-coalgebra
polynomial braid equations `SatisfiesBraidPolyEq c`. -/
def IsUntruncatedCycleStruct (c : ℕ → ℕ → ℕ → K) : Prop :=
  (∀ i j, c i j 0 = if i + j = 0 then 1 else 0) ∧
  (∀ i j l h, c i j (l + h) =
    ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
      c ab.1 cd.1 l * c ab.2 cd.2 h) ∧
  c 1 0 1 ≠ 0 ∧ (∀ i j k, i < k → c i j k = 0) ∧ SatisfiesBraidPolyEq c

/-- Equivalence unfolding `IsUntruncatedCycleStruct c` into its five defining conditions. -/
theorem isUntruncatedCycleStruct_iff {c : ℕ → ℕ → ℕ → K} :
    IsUntruncatedCycleStruct c ↔
      (∀ i j, c i j 0 = if i + j = 0 then 1 else 0) ∧
      (∀ i j l h, c i j (l + h) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          c ab.1 cd.1 l * c ab.2 cd.2 h) ∧
      c 1 0 1 ≠ 0 ∧ (∀ i j k, i < k → c i j k = 0) ∧ SatisfiesBraidPolyEq c :=
  Iff.rfl

/-- Every untruncated cycle structure restricts to `CycleStructUpTo N` for every `N`. -/
theorem IsUntruncatedCycleStruct.toCycleStructUpTo {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (N : ℕ) : CycleStructUpTo N c where
  zero_right i _ j _ := hc.1 i j
  add_right i _ j _ l h _ := hc.2.1 i j l h
  lt_zero := hc.2.2.2.1
  braid i _ j _ k _ := (satisfiesBraidPolyEq_iff.mp hc.2.2.2.2) i j k

/-- Non-vacuity witness: `sccCoeff f v₀` is an untruncated cycle structure. -/
theorem isUntruncatedCycleStruct_sccCoeff [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : IsUntruncatedCycleStruct (sccCoeff f v₀) :=
  ⟨sccCoeff_zero_right f v₀, sccCoeff_add f v₀, by rw [sccCoeff_one_zero_one]; exact one_ne_zero,
    fun _ _ _ h ↦ sccCoeff_eq_zero_of_lt f v₀ h, satisfiesBraidPolyEq_sccCoeff hf⟩

/-- Scaling by a unit `u : Kˣ` preserves `IsUntruncatedCycleStruct`. -/
theorem isUntruncatedCycleStruct_scaleStructCoeff (u : Kˣ) {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) : IsUntruncatedCycleStruct (scaleStructCoeff u c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [scaleStructCoeff_def, hc.1 i j]
    split_ifs with h
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; simp
    · simp
  · intro i j l h
    rw [scaleStructCoeff_def, hc.2.1 i j l h]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab; have hcd' := Finset.mem_antidiagonal.mp hcd
    simp only [scaleStructCoeff_def]
    rw [show (u : K) ^ (((l + h : ℕ) : ℤ) - i - j) =
      (u : K) ^ ((l : ℤ) - ab.1 - cd.1) * (u : K) ^ ((h : ℤ) - ab.2 - cd.2) by
      rw [← zpow_add₀ u.ne_zero]; congr 1; omega]; ring
  · simpa [scaleStructCoeff_def] using hc.2.2.1
  · intro i j k hik; rw [scaleStructCoeff_def, hc.2.2.2.1 i j k hik, mul_zero]
  · rw [satisfiesBraidPolyEq_iff]; intro i j k
    have hscale : ∀ a b e, braidSumR (scaleStructCoeff u c) a b e =
        (u : K) ^ ((1 : ℤ) - a - b - e) * braidSumR c a b e := fun a b e ↦ by
      rw [braidSumR_def, braidSumR_def]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun h _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      have hab' := Finset.mem_antidiagonal.mp hab; simp only [scaleStructCoeff_def]
      rw [show (u : K) ^ ((1 : ℤ) - a - b - e) =
        (u : K) ^ ((h : ℤ) - a - ab.1) * (u : K) ^ ((l : ℤ) - e - ab.2) *
          (u : K) ^ (((1 : ℕ) : ℤ) - h - l) by
        rw [← zpow_add₀ u.ne_zero, ← zpow_add₀ u.ne_zero]; congr 1; omega]; ring
    rw [hscale i j k, hscale i k j, (satisfiesBraidPolyEq_iff.mp hc.2.2.2.2) i j k]; congr 2; omega

/-- Untruncated diagonal low-degree vanishing: `c k i k = 0` for `0 < i < v₀`. -/
theorem untrunc_diag_eq_zero_of_lt_v0 {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (k : ℕ) {i : ℕ} (hi0 : 0 < i) (hiv : i < v₀) :
    c k i k = 0 :=
  (hc.toCycleStructUpTo (max k v₀ + 1)).diag_eq_zero_of_lt_v0 h10 hgap (by omega) hi0 hiv (by omega)

/-- Untruncated diagonal degree-`v₀` scaling: `c k v₀ k = k * c 1 v₀ 1`. -/
theorem untrunc_diag_v0 {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 0 < v₀)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (k : ℕ) :
    c k v₀ k = (k : K) * c 1 v₀ 1 :=
  (hc.toCycleStructUpTo (max k v₀ + 1)).diag_v0 hv₀ (by omega) h10 hgap (by omega)

variable [CharZero K]

/-- Untruncated Kronecker-delta identity: `c j 0 k = δ_{jk}` for all `j, k`. -/
theorem untrunc_zero_eq_delta {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0) (j k : ℕ) :
    c j 0 k = if j = k then 1 else 0 :=
  (hc.toCycleStructUpTo (max (max j k) v₀ + 1)).zero_eq_delta hv₀ (by omega) h10 hgap hv0ne
    j (by omega) k (by omega)

/-- Untruncated low-degree vanishing: `c i j k = 0` for all `0 < j < v₀` and all `i, k`. -/
theorem untrunc_eq_zero_of_lt_v0 {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0)
    (i : ℕ) {j : ℕ} (hj0 : 0 < j) (hjv : j < v₀) (k : ℕ) : c i j k = 0 :=
  (hc.toCycleStructUpTo (i + k + v₀ + 2)).eq_zero_of_lt_v0_of_add_lt
    hv₀ (by omega) h10 hgap hv0ne i (by omega) j hj0 hjv k (by omega) (by omega)

/-- Untruncated derivation scaling: `c i v₀ k = k * c (i - k + 1) v₀ 1` for `k ≤ i`. -/
theorem untrunc_v0_eq_mul {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0) (i k : ℕ) :
    c i v₀ k = if k ≤ i then (k : K) * c (i - k + 1) v₀ 1 else 0 :=
  (hc.toCycleStructUpTo (i + k + v₀ + 2)).v0_eq_mul_of_add_lt
    hv₀ (by omega) h10 hgap hv0ne (by omega) (by omega)

/-- Untruncated differential relation: `g * derivative f = f * (f ^ v₀ - 1)` in `PowerSeries K`. -/
theorem untrunc_g_mul_deriv_f_eq {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀) (h10 : c 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv01 : c 1 v₀ 1 = 1) :
    let g : PowerSeries K := PowerSeries.mk fun i ↦ if i = 0 then 0 else c i v₀ 1
    let f : PowerSeries K := PowerSeries.mk fun j ↦ c 1 j 1
    g * derivative f = f * (f ^ v₀ - 1) := by
  intro g f; ext j
  exact (hc.toCycleStructUpTo (max j v₀ + 2)).coeff_g_mul_deriv_f_eq hv₀ (by omega) h10 hgap hv01
    (fun r _ ↦ coeff_mk r _) (by simp [g]) (fun i hi1 _ ↦ by simp [g, show i ≠ 0 by omega])
    j (by omega)

end UntruncatedProps

end Papers.arxiv_2107_08340

end
end
