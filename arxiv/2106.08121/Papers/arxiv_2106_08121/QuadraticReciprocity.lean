module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Veklych, "A Minimalist Proof of the
   Law of Quadratic Reciprocity", arXiv:2106.08121 (v1), https://arxiv.org/abs/2106.08121, DOI:
   https://doi.org/10.1080/00029890.2019.1655331. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2106_08121.ConvolutionSum

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cyclic Shifts and the Law of Quadratic Reciprocity

This module completes Bogdan Veklych's minimalist proof of the law of quadratic reciprocity
(`arXiv:2106.08121v1`, *Amer. Math. Monthly* 126 (10): 928, 2019):
1. For a prime $q$, the period of any $q$-tuple under single-position cyclic shifting divides $q$,
   so every non-constant tuple has $q$ distinct cyclic shifts contributing a multiple of $q$ to
   $S_q(1)$.
2. For $q \neq p$, the unique constant tuple summing to $1$ is $(q^{-1}, \dots, q^{-1})$, giving
   $S_q(1) \equiv (q^{-1}/p)^q = (q/p) \pmod q$.
3. Comparing this congruence with the Euler-criterion congruence for $S_q(1) \pmod q$ from
   `Papers.arxiv_2106_08121.ConvolutionSum` forces equality of the $\pm 1$-valued quantities
   modulo $q \ge 3$, establishing the law of quadratic reciprocity.

## Main declarations

* `Papers.arxiv_2106_08121.cyclicShift`, `Papers.arxiv_2106_08121.cyclicShift_def`,
  `Papers.arxiv_2106_08121.cyclicShift_apply`,
  `Papers.arxiv_2106_08121.cyclicShift_iterate`,
  `Papers.arxiv_2106_08121.cyclicShift_iterate_self`: single-position cyclic shift and its
  $n$-periodicity.
* `Papers.arxiv_2106_08121.minimalPeriod_cyclicShift_dvd`,
  `Papers.arxiv_2106_08121.minimalPeriod_cyclicShift_eq_one_or_prime`,
  `Papers.arxiv_2106_08121.minimalPeriod_cyclicShift_eq_one_iff`: minimal-period dichotomy and
  characterization of constant tuples.
* `Papers.arxiv_2106_08121.shiftOrbit`, `Papers.arxiv_2106_08121.shiftOrbit_def`,
  `Papers.arxiv_2106_08121.mem_shiftOrbit_iff`,
  `Papers.arxiv_2106_08121.card_shiftOrbit_of_not_const`: cyclic-shift orbits and exact size
  $q$ on non-constant $q$-tuples.
* `Papers.arxiv_2106_08121.legendreConvSum_prime_one_modEq_const`,
  `Papers.arxiv_2106_08121.legendreConvSum_prime_one_modEq_legendreSym`: reduction of
  $S_q(1) \pmod q$ to the diagonal and evaluation as $(q/p)$.
* `Papers.arxiv_2106_08121.quadratic_reciprocity_distinct`,
  `Papers.arxiv_2106_08121.quadratic_reciprocity`,
  `Papers.arxiv_2106_08121.quadratic_reciprocity'`: the law of quadratic reciprocity.

## Source correspondence

* `main.tex` (`arXiv:2106.08121v1`, line 32): formalizes the
  cyclic-shift period argument, the divisibility of non-constant orbit sums by $q$, the diagonal
  evaluation $S_q(1) \equiv (q^{-1}/p)^q = (q/p) \pmod q$, and the final $\pm 1$ comparison
  concluding the law of quadratic reciprocity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08121

open Finset

/-! ### 1. Cyclic Shifts, Periodicity Dichotomy, and Modulo-$q$ Evaluation -/

section CyclicShifts

/-- Single-position cyclic shift on $n$-tuples $x : \mathrm{Fin}\ n \to \alpha$, sending
$i \mapsto x(i + 1)$. -/
def cyclicShift {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) : Fin n → α :=
  fun i ↦ x (i + 1)

/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) :
    cyclicShift x = fun i ↦ x (i + 1) := by
  rfl

@[simp]
theorem cyclicShift_apply {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) (i : Fin n) :
    cyclicShift x i = x (i + 1) := by
  rfl

/-- Iterating `cyclicShift` $k$ times shifts indices by $k \bmod n$. -/
theorem cyclicShift_iterate {α : Type*} {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → α)
    (i : Fin n) :
    (cyclicShift^[k] x) i = x (i + Fin.ofNat n k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih, hsucc, add_assoc,
      add_comm 1 (Fin.ofNat n k)]

/-- The $n$-fold iterate of `cyclicShift` is the identity on $\mathrm{Fin}\ n \to \alpha$. -/
theorem cyclicShift_iterate_self {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) :
    cyclicShift^[n] x = x := by
  ext i
  have hself : Fin.ofNat n n = 0 := by
    ext
    simp
  rw [cyclicShift_iterate, hself, add_zero]

/-- `x` is a periodic point of `cyclicShift` of period $n$, so its minimal period divides $n$. -/
theorem minimalPeriod_cyclicShift_dvd {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) :
    Function.minimalPeriod cyclicShift x ∣ n :=
  Function.IsPeriodicPt.minimalPeriod_dvd (cyclicShift_iterate_self x)

/-- For prime $q$, the minimal period of any $q$-tuple under `cyclicShift` is $1$ or $q$. -/
theorem minimalPeriod_cyclicShift_eq_one_or_prime {α : Type*} {q : ℕ} [Fact q.Prime]
    (x : Fin q → α) :
    Function.minimalPeriod cyclicShift x = 1 ∨ Function.minimalPeriod cyclicShift x = q :=
  (Nat.dvd_prime Fact.out).mp (minimalPeriod_cyclicShift_dvd x)

/-- A tuple $x : \mathrm{Fin}\ n \to \alpha$ has minimal period $1$ under `cyclicShift` if and
only if all its entries are equal. -/
theorem minimalPeriod_cyclicShift_eq_one_iff {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) :
    Function.minimalPeriod cyclicShift x = 1 ↔ ∀ i j : Fin n, x i = x j := by
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
  constructor
  · intro hfix i j
    have hconst : ∀ k : ℕ, x (0 + Fin.ofNat n k) = x 0 := fun k ↦ by
      rw [← cyclicShift_iterate k x 0, hfix.iterate k]
    have hofVal : ∀ a : Fin n, Fin.ofNat n a.val = a := fun a ↦ by
      ext
      simp
    have hi : x i = x 0 := by
      have hk := hconst i.val
      simpa only [zero_add, hofVal i] using hk
    have hj : x j = x 0 := by
      have hk := hconst j.val
      simpa only [zero_add, hofVal j] using hk
    exact hi.trans hj.symm
  · intro hconst
    ext i
    exact hconst (i + 1) i

/-- The finite orbit of `x : Fin n → α` under repeated `cyclicShift`. -/
def shiftOrbit {α : Type*} [DecidableEq α] (n : ℕ) [NeZero n] (x : Fin n → α) :
    Finset (Fin n → α) :=
  (Finset.range n).image (fun k ↦ cyclicShift^[k] x)

/-- Unfolding lemma for `shiftOrbit`. -/
theorem shiftOrbit_def {α : Type*} [DecidableEq α] (n : ℕ) [NeZero n] (x : Fin n → α) :
    shiftOrbit n x = (Finset.range n).image (fun k ↦ cyclicShift^[k] x) := by
  rfl

/-- Membership in `shiftOrbit n x` characterizes arbitrary `cyclicShift` iterates of `x`. -/
theorem mem_shiftOrbit_iff {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n] (x y : Fin n → α) :
    y ∈ shiftOrbit n x ↔ ∃ k : ℕ, cyclicShift^[k] x = y := by
  rw [shiftOrbit_def, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt k (NeZero.pos n)), ?_⟩
    exact Function.IsPeriodicPt.iterate_mod_apply (cyclicShift_iterate_self x) k

/-- `x` belongs to its own `shiftOrbit`. -/
theorem mem_shiftOrbit_self {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n] (x : Fin n → α) :
    x ∈ shiftOrbit n x :=
  (mem_shiftOrbit_iff x x).mpr ⟨0, rfl⟩

/-- Any element in `shiftOrbit n x` generates the same `shiftOrbit`. -/
theorem shiftOrbit_eq_of_mem {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n] {x y : Fin n → α}
    (hy : y ∈ shiftOrbit n x) :
    shiftOrbit n y = shiftOrbit n x := by
  have hper : Function.IsPeriodicPt cyclicShift n x := cyclicShift_iterate_self x
  obtain ⟨k, hklt, rfl⟩ := Finset.mem_image.mp (by rwa [shiftOrbit_def] at hy)
  rw [Finset.mem_range] at hklt
  ext z
  simp only [mem_shiftOrbit_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, Function.iterate_add_apply cyclicShift m k x⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m + (n - k), ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hklt.le,
      Function.iterate_add_apply, hper.eq]

/-- Two `shiftOrbit`s either coincide or are disjoint. -/
theorem shiftOrbit_eq_or_disjoint {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n]
    (x y : Fin n → α) :
    shiftOrbit n x = shiftOrbit n y ∨ Disjoint (shiftOrbit n x) (shiftOrbit n y) := by
  by_cases h : Disjoint (shiftOrbit n x) (shiftOrbit n y)
  · exact Or.inr h
  · left
    obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp h
    exact (shiftOrbit_eq_of_mem hzx).symm.trans (shiftOrbit_eq_of_mem hzy)

/-- When `q` is prime and `x : Fin q → α` is non-constant, all `q` cyclic shifts are distinct, so
its orbit has cardinality `q`. -/
theorem card_shiftOrbit_of_not_const {α : Type*} [DecidableEq α] {q : ℕ} [Fact q.Prime]
    {x : Fin q → α} (hx : ¬ ∀ i j : Fin q, x i = x j) :
    (shiftOrbit q x).card = q := by
  have hfix : ¬ Function.IsFixedPt cyclicShift x := by
    rwa [← Function.minimalPeriod_eq_one_iff_isFixedPt,
      minimalPeriod_cyclicShift_eq_one_iff]
  have hmin : Function.minimalPeriod cyclicShift x = q :=
    Function.minimalPeriod_eq_prime (cyclicShift_iterate_self x) hfix
  have hinj : Set.InjOn (fun k ↦ cyclicShift^[k] x) (Finset.range q : Set ℕ) := by
    simpa only [Finset.coe_range, hmin] using
      (Function.iterate_injOn_Iio_minimalPeriod (f := cyclicShift) (x := x))
  rw [shiftOrbit_def, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Coordinate sums are invariant under `cyclicShift`. -/
theorem sum_cyclicShift {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (x : Fin n → M) :
    ∑ i, cyclicShift x i = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x

/-- Coordinate products are invariant under `cyclicShift`. -/
theorem prod_cyclicShift {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n]
    (x : Fin n → M) :
    ∏ i, cyclicShift x i = ∏ i, x i :=
  Equiv.prod_comp (Equiv.addRight (1 : Fin n)) x

/-- Modulo a prime $q$, the non-constant $q$-tuples summing to $1$ contribute a multiple of $q$, so
$$S_q(1) \equiv \sum_{\substack{x_1 + \dots + x_q = 1 \\ x_1 = \dots = x_q}}
  \left(\frac{x_1 \cdots x_q}{p}\right) \pmod q.$$ -/
theorem legendreConvSum_prime_one_modEq_const (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    legendreConvSum p q 1 ≡
      ∑ x ∈ Finset.univ.filter (fun x : Fin q → ZMod p ↦
        ∑ i, x i = 1 ∧ ∀ i j : Fin q, x i = x j),
        quadraticChar (ZMod p) (∏ i, x i) [ZMOD (q : ℤ)] := by
  classical
  rw [legendreConvSum_def]
  set S : Finset (Fin q → ZMod p) :=
    Finset.univ.filter (fun x : Fin q → ZMod p ↦ ∑ i, x i = 1)
  set Sconst : Finset (Fin q → ZMod p) :=
    Finset.univ.filter (fun x : Fin q → ZMod p ↦ ∑ i, x i = 1 ∧ ∀ i j : Fin q, x i = x j)
  set Snc : Finset (Fin q → ZMod p) :=
    S.filter (fun x ↦ ¬ ∀ i j : Fin q, x i = x j)
  have hSconst_eq : Sconst = S.filter (fun x ↦ ∀ i j : Fin q, x i = x j) := by
    ext x
    simp [Sconst, S]
  have hpart := Finset.sum_filter_add_sum_filter_not S (fun x ↦ ∀ i j : Fin q, x i = x j)
    (fun x ↦ quadraticChar (ZMod p) (∏ i, x i))
  rw [← hSconst_eq] at hpart
  change ∑ x ∈ Sconst, quadraticChar (ZMod p) (∏ i, x i) +
      ∑ x ∈ Snc, quadraticChar (ZMod p) (∏ i, x i) =
    ∑ x ∈ S, quadraticChar (ZMod p) (∏ i, x i) at hpart
  suffices hdvd : (q : ℤ) ∣ ∑ x ∈ Snc, quadraticChar (ZMod p) (∏ i, x i) by
    rw [Int.modEq_iff_dvd, ← hpart]
    simpa only [sub_add_cancel_left, dvd_neg] using hdvd
  have hshift_iter : ∀ (k : ℕ) (x : Fin q → ZMod p),
      ∑ i, (cyclicShift^[k] x) i = ∑ i, x i ∧
      ∏ i, (cyclicShift^[k] x) i = ∏ i, x i ∧
      ((∀ i j : Fin q, (cyclicShift^[k] x) i = (cyclicShift^[k] x) j) ↔
        (∀ i j : Fin q, x i = x j)) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(sum_cyclicShift _).trans ih.1, (prod_cyclicShift _).trans ih.2.1, ?_⟩
      rw [← ih.2.2]
      constructor
      · intro hc i j
        have hc' := hc (i - 1) (j - 1)
        simpa only [cyclicShift_apply, sub_add_cancel] using hc'
      · intro hc i j
        exact hc (i + 1) (j + 1)
  have hmem_orbit : ∀ {x y : Fin q → ZMod p}, x ∈ Snc → y ∈ shiftOrbit q x → y ∈ Snc := by
    intro x y hx hy
    obtain ⟨k, rfl⟩ := (mem_shiftOrbit_iff x y).mp hy
    simp only [Snc, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hi := hshift_iter k x
    exact ⟨hi.1.trans hx.1, by rw [hi.2.2]; exact hx.2⟩
  have hbiUnion : Snc = (Snc.image (shiftOrbit q)).biUnion id := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hy
      exact ⟨shiftOrbit q y, ⟨y, hy, rfl⟩, mem_shiftOrbit_self y⟩
    · rintro ⟨o, ⟨x, hx, rfl⟩, hyo⟩
      exact hmem_orbit hx hyo
  have hdisj : Set.PairwiseDisjoint (↑(Snc.image (shiftOrbit q)) : Set (Finset (Fin q → ZMod p)))
      id := by
    rintro o₁ ho₁ o₂ ho₂ hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho₁)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho₂)
    exact (shiftOrbit_eq_or_disjoint x y).resolve_left hne
  conv_rhs => rw [hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun o ho ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
  have hnc : ¬ ∀ i j : Fin q, x i = x j := (Finset.mem_filter.mp hx).2
  have hconst_val : ∀ y ∈ shiftOrbit q x,
      quadraticChar (ZMod p) (∏ i, y i) = quadraticChar (ZMod p) (∏ i, x i) := by
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_shiftOrbit_iff x y).mp hy
    rw [(hshift_iter k x).2.1]
  dsimp only [id_eq]
  rw [Finset.sum_congr rfl hconst_val, Finset.sum_const, card_shiftOrbit_of_not_const hnc,
    nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- Modulo an odd prime $q \neq p$,
$$S_q(1) \equiv \left(\frac{q}{p}\right) \pmod q.$$ -/
theorem legendreConvSum_prime_one_modEq_legendreSym (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreConvSum p q 1 ≡ legendreSym p q [ZMOD (q : ℤ)] := by
  have hp_q_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h0)
  have hfilter :
      Finset.univ.filter (fun x : Fin q → ZMod p ↦
        ∑ i, x i = 1 ∧ ∀ i j : Fin q, x i = x j) = {fun _ ↦ (q : ZMod p)⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsum, hconst⟩
      have h0 : ∀ i : Fin q, x i = x 0 := fun i ↦ hconst i 0
      have hqmul : (q : ZMod p) * x 0 = 1 := by
        calc
          (q : ZMod p) * x 0 = ∑ _i : Fin q, x 0 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ∑ i : Fin q, x i := Finset.sum_congr rfl fun i _ ↦ (h0 i).symm
          _ = 1 := hsum
      have hx0 : x 0 = (q : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right hqmul
      ext i
      rw [h0 i, hx0]
    · intro hx
      subst hx
      refine ⟨?_, fun _ _ ↦ rfl⟩
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hp_q_ne]
  have hconst_eval :
      quadraticChar (ZMod p) (∏ _i : Fin q, (q : ZMod p)⁻¹) = legendreSym p q := by
    have hq_odd : Odd q := Nat.Prime.odd_of_ne_two Fact.out hq
    have hinv_char :
        quadraticChar (ZMod p) (q : ZMod p)⁻¹ = quadraticChar (ZMod p) (q : ZMod p) := by
      have hmul :
          quadraticChar (ZMod p) (q : ZMod p)⁻¹ * quadraticChar (ZMod p) (q : ZMod p) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hp_q_ne, map_one]
      rcases quadraticChar_dichotomy hp_q_ne with h1 | h1 <;> rw [h1] at hmul <;> omega
    rw [Finset.prod_const, Finset.card_fin, map_pow, hinv_char]
    rcases hq_odd with ⟨k, rfl⟩
    rw [pow_add, pow_mul, quadraticChar_sq_one hp_q_ne, one_pow, one_mul, pow_one,
      show ((2 * k + 1 : ℕ) : ZMod p) = (((2 * k + 1 : ℕ) : ℤ) : ZMod p) by norm_cast]
    rfl
  have hmod := legendreConvSum_prime_one_modEq_const p q
  rwa [hfilter, Finset.sum_singleton, hconst_eval] at hmod

end CyclicShifts

/-! ### 2. The Law of Quadratic Reciprocity and Concrete Witnesses -/

section QuadraticReciprocity

/-- **The Law of Quadratic Reciprocity** (Veklych's congruence form for distinct odd primes):
$$\left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}} = \left(\frac{q}{p}\right).$$ -/
theorem quadratic_reciprocity_distinct (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) = legendreSym p q := by
  have hlhs := legendreConvSum_prime_one_modEq_euler p q hp hq
  have hrhs := legendreConvSum_prime_one_modEq_legendreSym p q hq hpq
  have hmod :
      legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) ≡
        legendreSym p q [ZMOD (q : ℤ)] :=
    hlhs.symm.trans hrhs
  have hq_ge : 3 ≤ q := by
    have hq2 := (Fact.out : q.Prime).two_le
    omega
  have hp_q_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    norm_cast at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h0)
  have hq_p_ne : ((p : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    norm_cast at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h0).symm
  have hpm_lhs :
      legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) = 1 ∨
        legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) = -1 := by
    rcases legendreSym.eq_one_or_neg_one q hq_p_ne with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℤ ((p - 1) / 2 * ((q - 1) / 2)) with h2 | h2 <;>
      simp [h1, h2]
  have hpm_rhs : legendreSym p q = 1 ∨ legendreSym p q = -1 :=
    legendreSym.eq_one_or_neg_one p hp_q_ne
  rw [Int.modEq_iff_dvd] at hmod
  rcases hpm_lhs with ha | ha <;> rcases hpm_rhs with hb | hb <;> rw [ha, hb] at hmod ⊢
  · exfalso
    have hd : (q : ℤ) ∣ 2 := by simpa using hmod.neg_right
    have hle := Int.le_of_dvd (by norm_num) hd
    omega
  · exfalso
    have hd : (q : ℤ) ∣ 2 := by simpa using hmod
    have hle := Int.le_of_dvd (by norm_num) hd
    omega

/-- **The Law of Quadratic Reciprocity** (symmetric product form for distinct odd primes):
$$\left(\frac{q}{p}\right)\left(\frac{p}{q}\right) = (-1)^{\frac{p-1}{2}\frac{q-1}{2}}.$$ -/
theorem quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  have h := quadratic_reciprocity_distinct p q hp hq hpq
  rw [← h]
  have hq_p_ne : ((p : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    norm_cast at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h0).symm
  have hsq : legendreSym q p ^ 2 = 1 := legendreSym.sq_one q hq_p_ne
  calc
    legendreSym q p * (legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2))) =
        legendreSym q p ^ 2 * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by ring
    _ = (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by rw [hsq, one_mul]

/-- **The Law of Quadratic Reciprocity** for arbitrary odd primes $p$ and $q$ (including
$p = q$):
$$\left(\frac{q}{p}\right) =
  (-1)^{\lfloor p/2 \rfloor \lfloor q/2 \rfloor}\left(\frac{p}{q}\right).$$ -/
theorem quadratic_reciprocity' (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q p = (-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p q := by
  have hp_div : (p - 1) / 2 = p / 2 := by
    rcases Nat.Prime.odd_of_ne_two Fact.out hp with ⟨k, rfl⟩
    omega
  have hq_div : (q - 1) / 2 = q / 2 := by
    rcases Nat.Prime.odd_of_ne_two Fact.out hq with ⟨k, rfl⟩
    omega
  rcases eq_or_ne p q with rfl | hpq
  · have hz : legendreSym p p = 0 :=
      (legendreSym.eq_zero_iff p p).mpr (by exact_mod_cast ZMod.natCast_self p)
    rw [hz, mul_zero]
  · have h := quadratic_reciprocity_distinct p q hp hq hpq
    rw [hp_div, hq_div] at h
    have hsq : ((-1 : ℤ) ^ (p / 2 * (q / 2))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      legendreSym q p =
          (legendreSym q p * (-1 : ℤ) ^ (p / 2 * (q / 2))) *
            (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
        rw [mul_assoc, ← pow_two, hsq, mul_one]
      _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p q := by rw [h, mul_comm]

/-! ### Concrete Intended-Domain Verification Witnesses -/

/-- Explicit verification of $S_3(1) = -3$ for $p = 3$. -/
theorem legendreConvSum_three_three_one :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    legendreConvSum 3 3 1 = -3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine Eq.trans (legendreConvSum_odd_one_eq_pow 3 (by decide) (by decide)) ?_
  norm_num

/-- Explicit verification of $S_5(1) = 9$ for $p = 3$. -/
theorem legendreConvSum_three_five_one :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    legendreConvSum 3 5 1 = 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine Eq.trans (legendreConvSum_odd_one_eq_pow 3 (by decide) (by decide)) ?_
  norm_num

/-- Non-vacuous check of `quadratic_reciprocity` on the pair $(p, q) = (3, 5)$. -/
theorem quadratic_reciprocity_three_five :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 3 * legendreSym 3 5 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine Eq.trans (quadratic_reciprocity 3 5 (by decide) (by decide) (by decide)) ?_
  norm_num

/-- Non-vacuous check of `quadratic_reciprocity` on the pair $(p, q) = (3, 7)$ with negative
sign. -/
theorem quadratic_reciprocity_three_seven :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 3 * legendreSym 3 7 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine Eq.trans (quadratic_reciprocity 3 7 (by decide) (by decide) (by decide)) ?_
  norm_num

end QuadraticReciprocity

end Papers.arxiv_2106_08121
