module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Seongho Park, "Some new properties on degenerate Bell polynomials", arXiv:2108.06260,
   https://arxiv.org/abs/2108.06260. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling

/-!
# Degenerate Rising Factorials and Kim's Degenerate Stirling Numbers

Algebraic theory of degenerate rising factorials $\langle x \rangle_{n, \lambda}$, degenerate
rising Pochhammer polynomials $\langle X \rangle_{n, \lambda}$, Kim's degenerate Stirling numbers
of the second kind $S_{2, \lambda}(n, k)$ and first kind $S_{1, \lambda}(n, k)$, polynomial
basis transitions, two-sided Kronecker orthogonality, and triangular recurrences.

## Main declarations

- `Papers.arxiv_2108_06260.degAscFactorial`, `Papers.arxiv_2108_06260.degAscPochhammer`:
  degenerate rising factorials $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$
  and Pochhammer polynomials in $A[X]$.
- `Papers.arxiv_2108_06260.degStirlingSecond`,
  `Papers.arxiv_2108_06260.degDescPochhammer_eq_sum_degStirlingSecond`,
  `Papers.arxiv_2108_06260.degDescFactorial_eq_sum_degStirlingSecond`,
  `Papers.arxiv_2108_06260.degStirlingSecond_succ_succ`,
  `Papers.arxiv_2108_06260.degStirlingSecond_succ_eq_ite`: Kim's degenerate Stirling numbers of
  the second kind $S_{2, \lambda}(n, k)$, basis expansions, and triangular recurrence.
- `Papers.arxiv_2108_06260.degStirlingFirst`,
  `Papers.arxiv_2108_06260.descPochhammer_eq_sum_degStirlingFirst`,
  `Papers.arxiv_2108_06260.descPochhammer_eval_eq_sum_degStirlingFirst`,
  `Papers.arxiv_2108_06260.degStirlingFirst_succ_succ`,
  `Papers.arxiv_2108_06260.sum_degStirlingFirst_mul_degStirlingSecond`,
  `Papers.arxiv_2108_06260.sum_degStirlingSecond_mul_degStirlingFirst`: Kim's degenerate Stirling
  numbers of the first kind $S_{1, \lambda}(n, k)$, basis expansion, recurrence, and bidirectional
  Kronecker orthogonality.

## Source correspondence

Source file: `main.tex`:

- Equations `(1)`--`(2)` (`main.tex:86--94`): `degenerateDescFactorial` (imported from
  `PaperLib.Combinatorics.Enumerative.DegenerateStirling`).
- Equations `(5)`--`(6)` (`main.tex:103--111`): `descPochhammer_eq_sum_signedStirlingFirst`,
  `X_pow_eq_sum_stirlingSecond_descPochhammer` (imported from
  `PaperLib.Combinatorics.Enumerative.Stirling`).
- Equation `(7)` (`main.tex:112--115`): `degStirlingFirst`,
  `descPochhammer_eq_sum_degStirlingFirst`, `descPochhammer_eval_eq_sum_degStirlingFirst`.
- Equation `(8)` (`main.tex:116--119`): `degStirlingSecond`,
  `degDescPochhammer_eq_sum_degStirlingSecond`, `degDescFactorial_eq_sum_degStirlingSecond`.
- Equation `(9)` setup (`main.tex:125--128`): `degAscFactorial`, `degAscPochhammer`.
- Equations `(42)`--`(43)` (`main.tex:392--404`): `degStirlingSecond_succ_succ`,
  `degStirlingSecond_succ_eq_ite`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2108_06260

/-! ### Helper lemmas for polynomial basis uniqueness and classical Stirling orthogonality -/

section Helpers

private theorem eq_zero_of_sum_monic_deg_eq_zero {A : Type*} [CommRing A]
    {P : ℕ → A[X]} (hmonic : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) :
    ∀ (m : ℕ) (c : ℕ → A), (∑ k ∈ Finset.range m, C (c k) * P k = 0) →
      ∀ k < m, c k = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ hk; omega
  | succ m ih =>
    intro c hsum
    have htop : c m = 0 := by
      have hc := congrArg (Polynomial.lcoeff A m) hsum
      rw [map_sum, map_zero, Finset.sum_range_succ] at hc
      have hlow : ∑ x ∈ Finset.range m, (Polynomial.lcoeff A m) (C (c x) * P x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [lcoeff_apply, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt ((hdeg x).trans_lt (Finset.mem_range.mp hx)), mul_zero]
      have hm_lc : (P m).coeff m = 1 := by
        rw [← (hmonic m).leadingCoeff, leadingCoeff, hdeg m]
      rw [hlow, zero_add, lcoeff_apply, coeff_C_mul, hm_lc, mul_one] at hc
      exact hc
    rw [Finset.sum_range_succ, htop, map_zero, zero_mul, add_zero] at hsum
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih c hsum k hlt
    · exact htop

private theorem eq_of_sum_monic_deg_eq {A : Type*} [CommRing A]
    {P : ℕ → A[X]} (hmonic : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k)
    {m : ℕ} {c d : ℕ → A}
    (h : ∑ k ∈ Finset.range m, C (c k) * P k = ∑ k ∈ Finset.range m, C (d k) * P k)
    {k : ℕ} (hk : k < m) : c k = d k := by
  have hsub : ∑ i ∈ Finset.range m, C (c i - d i) * P i = 0 := by
    have : ∑ i ∈ Finset.range m, (C (c i) * P i - C (d i) * P i) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    simpa [sub_mul, map_sub] using this
  exact sub_eq_zero.mp
    (eq_zero_of_sum_monic_deg_eq_zero hmonic hdeg m (fun i ↦ c i - d i) hsub k hk)

private theorem sum_signedStirlingFirst_mul_stirlingSecond_cast {A : Type*} [CommRing A]
    (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A)) =
      if n = k then 1 else 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)
  push_cast at h
  exact h

private theorem sum_stirlingSecond_mul_signedStirlingFirst_cast {A : Type*} [CommRing A]
    (j i : ℕ) :
    (∑ x ∈ Finset.range (j + 1),
      (Nat.stirlingSecond j x : A) * (Nat.signedStirlingFirst x i : A)) =
      if j = i then 1 else 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : A)) (Nat.sum_stirlingSecond_mul_signedStirlingFirst j i)
  push_cast at h
  exact h

end Helpers

/-! ### Degenerate rising factorials and Pochhammer polynomials -/

section DegenerateRisingFactorial

variable {A : Type*} [CommRing A]

/-- The degenerate rising factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $A$. -/
def degAscFactorial (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (x + (k : A) * lam)

/-- Unfolding identity for `degAscFactorial`. -/
theorem degAscFactorial_def (lam x : A) (n : ℕ) :
    degAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : A) * lam) := rfl

@[simp, grind =] theorem degAscFactorial_zero (lam x : A) : degAscFactorial lam x 0 = 1 := by
  simp [degAscFactorial_def]

/-- Successor recurrence
$\langle x \rangle_{n + 1, \lambda} = \langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degAscFactorial_succ (lam x : A) (n : ℕ) :
    degAscFactorial lam x (n + 1) = degAscFactorial lam x n * (x + (n : A) * lam) := by
  simp [degAscFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem degAscFactorial_one (lam x : A) : degAscFactorial lam x 1 = x := by
  simp [degAscFactorial_succ]

/-- Degree-2 evaluation $\langle x \rangle_{2, \lambda} = x(x + \lambda)$. -/
theorem degAscFactorial_two (lam x : A) : degAscFactorial lam x 2 = x * (x + lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degAscFactorial_succ]; simp

@[simp, grind =] theorem degAscFactorial_zero_left (x : A) (n : ℕ) :
    degAscFactorial (0 : A) x n = x ^ n := by simp [degAscFactorial_def]

@[simp, grind =] theorem degAscFactorial_one_left (x : A) (n : ℕ) :
    degAscFactorial (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Sign reflection $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degDescFactorial_neg_arg (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1 : A) ^ n * degAscFactorial lam x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, degAscFactorial_succ, pow_succ]
    ring

/-- Ring homomorphisms preserve `degAscFactorial`. -/
@[simp] theorem degAscFactorial_map {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degAscFactorial lam x n) = degAscFactorial (f lam) (f x) n := by
  simp [degAscFactorial_def, map_prod]

end DegenerateRisingFactorial

section DegenerateAscPochhammer

variable (A : Type*) [CommRing A]

/-- The degenerate rising Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in A[X]$. -/
noncomputable def degAscPochhammer (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : A) * lam))

/-- Unfolding identity for `degAscPochhammer`. -/
theorem degAscPochhammer_def (lam : A) (n : ℕ) :
    degAscPochhammer A lam n = ∏ k ∈ Finset.range n, (X + C ((k : A) * lam)) := rfl

@[simp, grind =] theorem degAscPochhammer_zero_left (n : ℕ) :
    degAscPochhammer A 0 n = X ^ n := by simp [degAscPochhammer_def]

@[simp, grind =] theorem degAscPochhammer_one_left (n : ℕ) :
    degAscPochhammer A 1 n = ascPochhammer A n := by
  induction n with
  | zero => simp [degAscPochhammer_def]
  | succ n ih =>
    rw [degAscPochhammer_def, Finset.prod_range_succ, ← degAscPochhammer_def, ih,
      ascPochhammer_succ_right, mul_one, map_natCast]

variable {A}

@[simp, grind =] theorem degAscPochhammer_zero (lam : A) :
    degAscPochhammer A lam 0 = 1 := by simp [degAscPochhammer_def]

/-- Successor recurrence
$\langle X \rangle_{n+1, \lambda} = \langle X \rangle_{n, \lambda} (X + n\lambda)$ in $A[X]$. -/
theorem degAscPochhammer_succ (lam : A) (n : ℕ) :
    degAscPochhammer A lam (n + 1) =
      degAscPochhammer A lam n * (X + C ((n : A) * lam)) := by
  simp [degAscPochhammer_def, Finset.prod_range_succ]

@[simp, grind =] theorem degAscPochhammer_one (lam : A) :
    degAscPochhammer A lam 1 = X := by simp [degAscPochhammer_succ]

@[simp, grind =] theorem eval_degAscPochhammer (lam x : A) (n : ℕ) :
    (degAscPochhammer A lam n).eval x = degAscFactorial lam x n := by
  simp [degAscPochhammer_def, degAscFactorial_def, Polynomial.eval_prod]

@[simp] theorem map_degAscPochhammer {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    (degAscPochhammer A lam n).map f = degAscPochhammer B (f lam) n := by
  simp [degAscPochhammer_def, Polynomial.map_prod]

/-- Every degenerate rising Pochhammer polynomial $\langle X \rangle_{n, \lambda}$ is monic. -/
theorem monic_degAscPochhammer (lam : A) (n : ℕ) : (degAscPochhammer A lam n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

@[simp] theorem natDegree_degAscPochhammer [Nontrivial A] (lam : A) (n : ℕ) :
    (degAscPochhammer A lam n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degAscPochhammer_succ,
      (monic_degAscPochhammer lam n).natDegree_mul (Polynomial.monic_X_add_C _),
      ih, Polynomial.natDegree_X_add_C]

/-- Composition identity $(X)_{n, \lambda}(-X) = (-1)^n \langle X \rangle_{n, \lambda}$. -/
theorem degDescPochhammer_comp_neg_X (lam : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).comp (-X) = (-1 : A) ^ n • degAscPochhammer A lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp, ih,
      degAscPochhammer_succ, smul_eq_C_mul, smul_eq_C_mul, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring

end DegenerateAscPochhammer

/-! ### Degenerate Stirling numbers of the second and first kinds -/

section AlgebraicStirling

variable {A : Type*} [CommRing A]

/-- Kim's degenerate Stirling numbers of the second kind
$S_{2, \lambda}(n, k) = \sum_{j=0}^n s(n, j) \lambda^{n-j} S_2(j, k)$ over any commutative ring
$A$. -/
def degStirlingSecond (lam : A) (n k : ℕ) : A :=
  ∑ j ∈ Finset.range (n + 1), degenerateStirlingFirst lam n j * (Nat.stirlingSecond j k : A)

/-- Unfolding identity for `degStirlingSecond`. -/
theorem degStirlingSecond_def (lam : A) (n k : ℕ) :
    degStirlingSecond lam n k =
      ∑ j ∈ Finset.range (n + 1), degenerateStirlingFirst lam n j * (Nat.stirlingSecond j k : A) :=
  rfl

/-- Base value $S_{2, \lambda}(0, 0) = 1$. -/
theorem degStirlingSecond_zero_zero (lam : A) : degStirlingSecond lam 0 0 = 1 := by
  simp [degStirlingSecond_def]

@[simp, grind =] theorem degStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    degStirlingSecond lam 0 (k + 1) = 0 := by simp [degStirlingSecond_def]

@[simp, grind =] theorem degStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    degStirlingSecond lam (n + 1) 0 = 0 := by
  rw [degStirlingSecond_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  cases j <;> simp

/-- Upper-triangular vanishing $S_{2, \lambda}(n, k) = 0$ for $n < k$. -/
theorem degStirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degStirlingSecond lam n k = 0 := by
  rw [degStirlingSecond_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

@[simp, grind =] theorem degStirlingSecond_self (lam : A) (n : ℕ) :
    degStirlingSecond lam n n = 1 := by
  rw [degStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_self,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  have hzero : ∑ j ∈ Finset.range n,
      degenerateStirlingFirst lam n j * (Nat.stirlingSecond j n : A) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
  rw [hzero, zero_add]

@[simp, grind =] theorem degStirlingSecond_zero_left (n k : ℕ) :
    degStirlingSecond (0 : A) n k = (Nat.stirlingSecond n k : A) := by
  rw [degStirlingSecond_def, Finset.sum_eq_single n]
  · simp
  · intro j _ hjn
    simp [degenerateStirlingFirst_zero_left, Ne.symm hjn]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

@[simp, grind =] theorem degStirlingSecond_one_left (n k : ℕ) :
    degStirlingSecond (1 : A) n k = if n = k then 1 else 0 := by
  rw [degStirlingSecond_def, ← sum_signedStirlingFirst_mul_stirlingSecond_cast (A := A) n k]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [degenerateStirlingFirst_one_left]

/-- Ring homomorphisms preserve `degStirlingSecond`. -/
@[simp] theorem degStirlingSecond_map {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degStirlingSecond lam n k) = degStirlingSecond (f lam) n k := by
  simp [degStirlingSecond_def, RingHom.map_degenerateStirlingFirst]

/-- Polynomial basis expansion $(X)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (X)_k$ in
$A[X]$. -/
theorem degDescPochhammer_eq_sum_degStirlingSecond (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), C (degStirlingSecond lam n k) * descPochhammer A k := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingFirst lam n]
  have hpow : ∀ j ∈ Finset.range (n + 1),
      C (degenerateStirlingFirst lam n j) * (X : A[X]) ^ j =
        ∑ k ∈ Finset.range (n + 1),
          C (degenerateStirlingFirst lam n j * (Nat.stirlingSecond j k : A)) *
            descPochhammer A k := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [X_pow_eq_sum_stirlingSecond_descPochhammer A j, Finset.mul_sum]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]
    · intro k _ hkj
      have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
      simp
  rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [degStirlingSecond_def, Finset.sum_mul]

/-- Value basis expansion $(x)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (x)_k$ in $A$. -/
theorem degDescFactorial_eq_sum_degStirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (descPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x) (degDescPochhammer_eq_sum_degStirlingSecond lam n)
  simp only [eval_degenerateDescPochhammer, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at h
  exact h

/-- Triangular recurrence
$S_{2, \lambda}(n + 1, k + 1) = S_{2, \lambda}(n, k) + (k + 1 - n\lambda) S_{2, \lambda}(n, k + 1)$
over any commutative ring $A$. -/
theorem degStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    degStirlingSecond lam (n + 1) (k + 1) =
      degStirlingSecond lam n k +
        (((k + 1 : ℕ) : A) - (n : A) * lam) * degStirlingSecond lam n (k + 1) := by
  by_cases hkn : n < k
  · rw [degStirlingSecond_eq_zero_of_lt lam (Nat.succ_lt_succ hkn),
      degStirlingSecond_eq_zero_of_lt lam hkn,
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_of_lt hkn)]
    ring
  · by_cases hsub : Subsingleton A
    · exact Subsingleton.elim _ _
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
      have hmonic : ∀ j, (descPochhammer A j).Monic := fun j ↦ by
        rw [← degenerateDescPochhammer_one_left]
        exact monic_degenerateDescPochhammer (1 : A) j
      have hdeg : ∀ j, (descPochhammer A j).natDegree = j := fun j ↦ by
        rw [← degenerateDescPochhammer_one_left]
        exact natDegree_degenerateDescPochhammer (1 : A) j
      let c : ℕ → A := degStirlingSecond lam (n + 1)
      let d : ℕ → A := fun j ↦ match j with
        | 0 => 0
        | m + 1 =>
            degStirlingSecond lam n m +
              (((m + 1 : ℕ) : A) - (n : A) * lam) * degStirlingSecond lam n (m + 1)
      suffices hsum :
          ∑ j ∈ Finset.range (n + 2), C (c j) * descPochhammer A j =
            ∑ j ∈ Finset.range (n + 2), C (d j) * descPochhammer A j from
        eq_of_sum_monic_deg_eq hmonic hdeg hsum (by omega : k + 1 < n + 2)
      rw [← degDescPochhammer_eq_sum_degStirlingSecond lam (n + 1), degenerateDescPochhammer_succ,
        degDescPochhammer_eq_sum_degStirlingSecond lam n, Finset.sum_mul]
      have hstep : ∀ j ∈ Finset.range (n + 1),
          C (degStirlingSecond lam n j) * descPochhammer A j * (X - C ((n : A) * lam)) =
            C (degStirlingSecond lam n j) * descPochhammer A (j + 1) +
              C ((((j : A) - (n : A) * lam) * degStirlingSecond lam n j)) *
                descPochhammer A j := by
        intro j _
        have hsplit : (X : A[X]) - C ((n : A) * lam) =
            (X - (j : A[X])) + C ((j : A) - (n : A) * lam) := by
          rw [← C_eq_natCast]
          simp [map_sub]
        rw [hsplit, mul_add, mul_assoc, ← descPochhammer_succ_right, map_mul]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
      simp only [d, map_zero, zero_mul, add_zero]
      have hbot :
          ∑ j ∈ Finset.range (n + 1),
            C (((j : A) - (n : A) * lam) * degStirlingSecond lam n j) * descPochhammer A j =
          ∑ j ∈ Finset.range (n + 1),
            C ((((j + 1 : ℕ) : A) - (n : A) * lam) * degStirlingSecond lam n (j + 1)) *
              descPochhammer A (j + 1) := by
        rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
        have h0 : (((0 : ℕ) : A) - (n : A) * lam) * degStirlingSecond lam n 0 = 0 := by
          cases n <;> simp
        rw [h0, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
        simp
      rw [hbot, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_add, add_mul]

/-- Unified recurrence $S_{2, \lambda}(n + 1, k) = S_{2, \lambda}(n, k - 1) +
(k - n\lambda) S_{2, \lambda}(n, k)$ for all $k \in \mathbb{N}$ (with $S_{2,\lambda}(n,-1)=0$). -/
theorem degStirlingSecond_succ_eq_ite (lam : A) (n k : ℕ) :
    degStirlingSecond lam (n + 1) k =
      (if k = 0 then 0 else degStirlingSecond lam n (k - 1)) +
        ((k : A) - (n : A) * lam) * degStirlingSecond lam n k := by
  cases k with
  | zero => cases n <;> simp
  | succ k => simpa using degStirlingSecond_succ_succ lam n k

/-- Kim's degenerate Stirling numbers of the first kind
$S_{1, \lambda}(n, k) = \sum_{j=0}^n s(n, j) S_2(j, k) \lambda^{j - k}$ over any commutative ring
$A$. -/
def degStirlingFirst (lam : A) (n k : ℕ) : A :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A) * lam ^ (j - k)

/-- Unfolding identity for `degStirlingFirst`. -/
theorem degStirlingFirst_def (lam : A) (n k : ℕ) :
    degStirlingFirst lam n k =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A) * lam ^ (j - k) := rfl

/-- Base value $S_{1, \lambda}(0, 0) = 1$. -/
theorem degStirlingFirst_zero_zero (lam : A) : degStirlingFirst lam 0 0 = 1 := by
  simp [degStirlingFirst_def]

@[simp, grind =] theorem degStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    degStirlingFirst lam 0 (k + 1) = 0 := by simp [degStirlingFirst_def]

@[simp, grind =] theorem degStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    degStirlingFirst lam (n + 1) 0 = 0 := by
  rw [degStirlingFirst_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  cases j with
  | zero => simp [Nat.signedStirlingFirst_succ_zero]
  | succ j => simp

/-- Upper-triangular vanishing $S_{1, \lambda}(n, k) = 0$ for $n < k$. -/
theorem degStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degStirlingFirst lam n k = 0 := by
  rw [degStirlingFirst_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]

@[simp, grind =] theorem degStirlingFirst_self (lam : A) (n : ℕ) :
    degStirlingFirst lam n n = 1 := by
  rw [degStirlingFirst_def, Finset.sum_range_succ, Nat.signedStirlingFirst_self,
    Nat.stirlingSecond_self]
  simp only [Int.cast_one, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
  have hzero : ∑ j ∈ Finset.range n,
      (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j n : A) * lam ^ (j - n) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero,
        zero_mul]
  rw [hzero, zero_add]

@[simp, grind =] theorem degStirlingFirst_zero_left (n k : ℕ) :
    degStirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  by_cases hkn : n < k
  · rw [degStirlingFirst_eq_zero_of_lt _ hkn, Nat.signedStirlingFirst_eq_zero_of_lt hkn,
      Int.cast_zero]
  · rw [degStirlingFirst_def, Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro j _ hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
      · exact (hjk rfl).elim
      · rw [zero_pow (by omega), mul_zero]
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim

@[simp, grind =] theorem degStirlingFirst_one_left (n k : ℕ) :
    degStirlingFirst (1 : A) n k = if n = k then 1 else 0 := by
  rw [degStirlingFirst_def, ← sum_signedStirlingFirst_mul_stirlingSecond_cast (A := A) n k]
  simp

/-- Ring homomorphisms preserve `degStirlingFirst`. -/
@[simp] theorem degStirlingFirst_map {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degStirlingFirst lam n k) = degStirlingFirst (f lam) n k := by
  simp [degStirlingFirst_def]

/-- First Kronecker orthogonality
$\sum_{k=0}^n S_{1, \lambda}(n, k) S_{2, \lambda}(k, m) = \delta_{n, m}$ over any commutative ring
$A$. -/
theorem sum_degStirlingFirst_mul_degStirlingSecond (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degStirlingFirst lam n k * degStirlingSecond lam k m =
      if n = m then 1 else 0 := by
  have expand_k : ∀ k ∈ Finset.range (n + 1),
      degStirlingFirst lam n k * degStirlingSecond lam k m =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A) *
            (Nat.signedStirlingFirst k i : A) * (Nat.stirlingSecond i m : A) * lam ^ (j - i) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [degStirlingFirst_def, degStirlingSecond_def]
    have hsub_i : ∑ i ∈ Finset.range (k + 1),
        degenerateStirlingFirst lam k i * (Nat.stirlingSecond i m : A) =
        ∑ i ∈ Finset.range (n + 1),
          degenerateStirlingFirst lam k i * (Nat.stirlingSecond i m : A) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun i _ hik ↦ ?_
      have hlt : k < i := by simp only [Finset.mem_range, not_lt] at hik; omega
      rw [degenerateStirlingFirst_eq_zero_of_lt lam hlt, zero_mul]
    rw [hsub_i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [degenerateStirlingFirst_def]
    by_cases hjk : j < k
    · rw [Nat.stirlingSecond_eq_zero_of_lt hjk]; simp
    · by_cases hik : k < i
      · rw [Nat.signedStirlingFirst_eq_zero_of_lt hik]; simp
      · have hjk' : k ≤ j := not_lt.mp hjk
        have hik' : i ≤ k := not_lt.mp hik
        have hpow : lam ^ (j - k) * lam ^ (k - i) = lam ^ (j - i) := by
          rw [← pow_add, show j - k + (k - i) = j - i by omega]
        calc
          (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A) * lam ^ (j - k) *
              ((Nat.signedStirlingFirst k i : A) * lam ^ (k - i) * (Nat.stirlingSecond i m : A))
              = (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j k : A) *
                  (Nat.signedStirlingFirst k i : A) * (Nat.stirlingSecond i m : A) *
                  (lam ^ (j - k) * lam ^ (k - i)) := by ring
          _ = _ := by rw [hpow]
  rw [Finset.sum_congr rfl expand_k, Finset.sum_comm]
  have inner_j : ∀ j ∈ Finset.range (n + 1),
      (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j x : A) *
          (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (j - i)) =
        (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j m : A) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_comm]
    have collapse_i : ∀ i ∈ Finset.range (n + 1),
        (∑ x ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j x : A) *
            (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (j - i)) =
          if j = i then
            (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond i m : A)
          else 0 := by
      intro i _
      have hfactor :
          (∑ x ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j x : A) *
              (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (j - i)) =
          (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond i m : A) * lam ^ (j - i) *
            ∑ x ∈ Finset.range (j + 1),
              (Nat.stirlingSecond j x : A) * (Nat.signedStirlingFirst x i : A) := by
        rw [Finset.mul_sum]
        symm
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) ?_).trans ?_
        · intro x _ hxj
          have hlt : j < x := by simp only [Finset.mem_range, not_lt] at hxj; omega
          rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, mul_zero]
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, sum_stirlingSecond_mul_signedStirlingFirst_cast (A := A) j i]
      split_ifs with hji
      · subst hji; simp
      · simp
    rw [Finset.sum_congr rfl collapse_i, Finset.sum_ite_eq]
    simp [hj]
  rw [Finset.sum_congr rfl inner_j, sum_signedStirlingFirst_mul_stirlingSecond_cast (A := A) n m]

/-- Second Kronecker orthogonality
$\sum_{k=0}^n S_{2, \lambda}(n, k) S_{1, \lambda}(k, m) = \delta_{n, m}$ over any commutative ring
$A$. -/
theorem sum_degStirlingSecond_mul_degStirlingFirst (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * degStirlingFirst lam k m =
      if n = m then 1 else 0 := by
  have expand_k : ∀ k ∈ Finset.range (n + 1),
      degStirlingSecond lam n k * degStirlingFirst lam k m =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
          degenerateStirlingFirst lam n j * (Nat.stirlingSecond j k : A) *
            (Nat.signedStirlingFirst k i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [degStirlingSecond_def, degStirlingFirst_def]
    have hsub_i : ∑ i ∈ Finset.range (k + 1),
        (Nat.signedStirlingFirst k i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m) =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst k i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun i _ hik ↦ ?_
      have hlt : k < i := by simp only [Finset.mem_range, not_lt] at hik; omega
      rw [Nat.signedStirlingFirst_eq_zero_of_lt hlt]; simp
    rw [hsub_i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl expand_k, Finset.sum_comm]
  have inner_j : ∀ j ∈ Finset.range (n + 1),
      (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        degenerateStirlingFirst lam n j * (Nat.stirlingSecond j x : A) *
          (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m)) =
        (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j m : A) * lam ^ (n - m) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_comm]
    have collapse_i : ∀ i ∈ Finset.range (n + 1),
        (∑ x ∈ Finset.range (n + 1),
          degenerateStirlingFirst lam n j * (Nat.stirlingSecond j x : A) *
            (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m)) =
          if j = i then
            degenerateStirlingFirst lam n j * (Nat.stirlingSecond i m : A) * lam ^ (i - m)
          else 0 := by
      intro i _
      have hfactor :
          (∑ x ∈ Finset.range (n + 1),
            degenerateStirlingFirst lam n j * (Nat.stirlingSecond j x : A) *
              (Nat.signedStirlingFirst x i : A) * (Nat.stirlingSecond i m : A) * lam ^ (i - m)) =
          degenerateStirlingFirst lam n j * (Nat.stirlingSecond i m : A) * lam ^ (i - m) *
            ∑ x ∈ Finset.range (j + 1),
              (Nat.stirlingSecond j x : A) * (Nat.signedStirlingFirst x i : A) := by
        rw [Finset.mul_sum]
        symm
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) ?_).trans ?_
        · intro x _ hxj
          have hlt : j < x := by simp only [Finset.mem_range, not_lt] at hxj; omega
          rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, mul_zero]
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, sum_stirlingSecond_mul_signedStirlingFirst_cast (A := A) j i]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl collapse_i, Finset.sum_ite_eq]
    simp only [hj, ↓reduceIte, degenerateStirlingFirst_def]
    by_cases hmj : j < m
    · rw [Nat.stirlingSecond_eq_zero_of_lt hmj]; simp
    · have hmj' : m ≤ j := not_lt.mp hmj
      calc
        (Nat.signedStirlingFirst n j : A) * lam ^ (n - j) * (Nat.stirlingSecond j m : A) *
            lam ^ (j - m)
            = (Nat.signedStirlingFirst n j : A) * (Nat.stirlingSecond j m : A) *
                (lam ^ (n - j) * lam ^ (j - m)) := by ring
        _ = _ := by rw [← pow_add, show n - j + (j - m) = n - m by omega]
  rw [Finset.sum_congr rfl inner_j, ← Finset.sum_mul,
    sum_signedStirlingFirst_mul_stirlingSecond_cast (A := A) n m]
  split_ifs with hnm
  · subst hnm; simp
  · simp

/-- Polynomial basis expansion $(X)_n = \sum_{k=0}^n S_{1, \lambda}(n, k) (X)_{k, \lambda}$ in
$A[X]$. -/
theorem descPochhammer_eq_sum_degStirlingFirst (lam : A) (n : ℕ) :
    descPochhammer A n =
      ∑ k ∈ Finset.range (n + 1),
        C (degStirlingFirst lam n k) * degenerateDescPochhammer A lam k := by
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      C (degStirlingFirst lam n k) * degenerateDescPochhammer A lam k =
        ∑ m ∈ Finset.range (n + 1),
          C (degStirlingFirst lam n k * degStirlingSecond lam k m) * descPochhammer A m := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [degDescPochhammer_eq_sum_degStirlingSecond lam k, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) ?_).trans ?_
    · intro m _ hmk
      have hlt : k < m := by simp only [Finset.mem_range, not_lt] at hmk; omega
      rw [degStirlingSecond_eq_zero_of_lt lam hlt, map_zero, zero_mul, mul_zero]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← map_mul]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hcol : ∀ m ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        C (degStirlingFirst lam n k * degStirlingSecond lam k m) * descPochhammer A m) =
        if n = m then descPochhammer A m else 0 := by
    intro m _
    rw [← Finset.sum_mul, ← map_sum, sum_degStirlingFirst_mul_degStirlingSecond]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq]
  simp

/-- Value basis expansion $(x)_n = \sum_{k=0}^n S_{1, \lambda}(n, k) (x)_{k, \lambda}$ in $A$. -/
theorem descPochhammer_eval_eq_sum_degStirlingFirst (lam x : A) (n : ℕ) :
    (descPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingFirst lam n k * degenerateDescFactorial lam x k := by
  have h := congrArg (Polynomial.eval x) (descPochhammer_eq_sum_degStirlingFirst lam n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_degenerateDescPochhammer] at h
  exact h

/-- Triangular recurrence
$S_{1, \lambda}(n + 1, k + 1) =
S_{1, \lambda}(n, k) + (\lambda(k + 1) - n) S_{1, \lambda}(n, k + 1)$
over any commutative ring $A$. -/
theorem degStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    degStirlingFirst lam (n + 1) (k + 1) =
      degStirlingFirst lam n k +
        (lam * ((k + 1 : ℕ) : A) - (n : A)) * degStirlingFirst lam n (k + 1) := by
  by_cases hkn : n < k
  · rw [degStirlingFirst_eq_zero_of_lt lam (Nat.succ_lt_succ hkn),
      degStirlingFirst_eq_zero_of_lt lam hkn,
      degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_of_lt hkn)]
    ring
  · by_cases hsub : Subsingleton A
    · exact Subsingleton.elim _ _
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
      have hmonic : ∀ j, (degenerateDescPochhammer A lam j).Monic :=
        fun j ↦ monic_degenerateDescPochhammer lam j
      have hdeg : ∀ j, (degenerateDescPochhammer A lam j).natDegree = j :=
        fun j ↦ natDegree_degenerateDescPochhammer lam j
      let c : ℕ → A := degStirlingFirst lam (n + 1)
      let d : ℕ → A := fun j ↦ match j with
        | 0 => 0
        | m + 1 =>
            degStirlingFirst lam n m +
              (lam * ((m + 1 : ℕ) : A) - (n : A)) * degStirlingFirst lam n (m + 1)
      suffices hsum :
          ∑ j ∈ Finset.range (n + 2), C (c j) * degenerateDescPochhammer A lam j =
            ∑ j ∈ Finset.range (n + 2), C (d j) * degenerateDescPochhammer A lam j from
        eq_of_sum_monic_deg_eq hmonic hdeg hsum (by omega : k + 1 < n + 2)
      rw [← descPochhammer_eq_sum_degStirlingFirst lam (n + 1), descPochhammer_succ_right,
        descPochhammer_eq_sum_degStirlingFirst lam n, Finset.sum_mul]
      have hstep : ∀ j ∈ Finset.range (n + 1),
          C (degStirlingFirst lam n j) * degenerateDescPochhammer A lam j * (X - (n : A[X])) =
            C (degStirlingFirst lam n j) * degenerateDescPochhammer A lam (j + 1) +
              C ((lam * (j : A) - (n : A)) * degStirlingFirst lam n j) *
                degenerateDescPochhammer A lam j := by
        intro j _
        have hsplit : (X : A[X]) - (n : A[X]) =
            (X - C ((j : A) * lam)) + C (lam * (j : A) - (n : A)) := by
          rw [← C_eq_natCast]
          simp [map_sub, map_mul, mul_comm lam]
        rw [hsplit, mul_add, mul_assoc, ← degenerateDescPochhammer_succ, map_mul]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
      simp only [d, map_zero, zero_mul, add_zero]
      have hbot :
          ∑ j ∈ Finset.range (n + 1),
            C ((lam * (j : A) - (n : A)) * degStirlingFirst lam n j) *
              degenerateDescPochhammer A lam j =
          ∑ j ∈ Finset.range (n + 1),
            C ((lam * ((j + 1 : ℕ) : A) - (n : A)) * degStirlingFirst lam n (j + 1)) *
              degenerateDescPochhammer A lam (j + 1) := by
        rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
        have h0 : (lam * ((0 : ℕ) : A) - (n : A)) * degStirlingFirst lam n 0 = 0 := by
          cases n <;> simp
        rw [h0, degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_self n)]
        simp
      rw [hbot, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_add, add_mul]

end AlgebraicStirling

end Papers.arxiv_2108_06260
