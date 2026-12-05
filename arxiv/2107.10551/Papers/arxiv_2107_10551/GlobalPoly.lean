module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10551.NonclassicalPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Global Representation of Nonclassical Polynomials (Proposition 3.7)

This module proves Proposition 3.7 (`prop:global_nonclassical_poly`, Tao–Ziegler 2012) and its
consequences for Farrokh Labib, *Stabilizer rank and higher-order Fourier analysis*
(`arXiv:2107.10551`, Section 3.2):

## Main results

* `isNonclassicalPoly_p_nsmul`: multiplying a degree-`≤ d` nonclassical polynomial `𝔽_p^n → 𝕋`
  by `p` reduces its degree to at most `d - (p - 1)`.
* `nonclassicalMonomial`, `isNonclassicalPoly_nonclassicalMonomial`: the monomials
  `|x₁|^{i₁} ⋯ |xₙ|^{iₙ} / p^{j + 1}` have nonclassical degree at most `(∑ k, i_k) + j (p - 1)`.
* `global_nonclassical_poly_iff` and `global_nonclassical_poly_unique`: Proposition 3.7
  (`prop:global_nonclassical_poly`), full equivalence and coefficient uniqueness.
* `nonclassicalPoly_sub_zero_mem_torsion`: depth / torsion bound showing that for any
  degree-`≤ d` nonclassical polynomial `P`, `P(x) - P(0)` takes values in `(1 / p^{k+1}) ℤ / ℤ`
  with `k = (d - 1) / (p - 1)`.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Degree-Drop Under Multiplication by `p` -/

section DegreeDrop

variable {p n : ℕ} [hp : Fact p.Prime]

private theorem addDeriv_iter_shift {G : Type*} [AddCommGroup G]
    (h : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) (m : ℕ) (x : Fin n → ZMod p) :
    P (x + m • h) = ∑ j ∈ Finset.range (m + 1), (m.choose j) • ((addDeriv h)^[j] P x) := by
  induction m generalizing P x with
  | zero => simp
  | succ m ih =>
    have hstep : P (x + (m + 1) • h) = P (x + m • h) + addDeriv h P (x + m • h) := by
      simp only [addDeriv_apply, add_nsmul, one_nsmul]
      have : x + (m • h + h) = x + m • h + h := by abel
      rw [this]
      abel
    rw [hstep, ih P, ih (addDeriv h P)]
    have hiter : ∀ j, (addDeriv h)^[j] (addDeriv h P) x = (addDeriv h)^[j + 1] P x := by
      intro j
      rw [Function.iterate_succ_apply]
    simp only [hiter]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    simp only [Nat.choose_zero_right, Nat.choose_self, one_nsmul, Function.iterate_zero_apply]
    have hmid :
        (∑ k ∈ Finset.range m, (m.choose (k + 1)) • (addDeriv h)^[k + 1] P x) +
          (∑ k ∈ Finset.range m, (m.choose k) • (addDeriv h)^[k + 1] P x) =
        ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1)) • (addDeriv h)^[k + 1] P x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, add_nsmul, add_comm]
    have hLHS :
        (∑ k ∈ Finset.range m, (m.choose (k + 1)) • (addDeriv h)^[k + 1] P x) + P x +
          ((∑ k ∈ Finset.range m, (m.choose k) • (addDeriv h)^[k + 1] P x) +
            (addDeriv h)^[m + 1] P x) =
        P x +
          ((∑ k ∈ Finset.range m, (m.choose (k + 1)) • (addDeriv h)^[k + 1] P x) +
            (∑ k ∈ Finset.range m, (m.choose k) • (addDeriv h)^[k + 1] P x)) +
          (addDeriv h)^[m + 1] P x := by abel
    rw [hLHS, hmid]
    abel

private theorem p_nsmul_addDeriv_eq_neg_sum (h : Fin n → ZMod p)
    (P : (Fin n → ZMod p) → UnitAddCircle) (x : Fin n → ZMod p) :
    p • addDeriv h P x =
      -(∑ j ∈ Finset.Ico 2 p, (p.choose j) • ((addDeriv h)^[j] P x)) -
        ((addDeriv h)^[p] P x) := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hshift := addDeriv_iter_shift h P p x
  have hph : p • h = 0 := by ext i; simp
  rw [hph, add_zero] at hshift
  rw [Finset.sum_range_succ, Nat.choose_self, one_nsmul] at hshift
  have hrange_eq : Finset.range p = insert 0 (insert 1 (Finset.Ico 2 p)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hsum_split :
      ∑ j ∈ Finset.range p, (p.choose j) • (addDeriv h)^[j] P x =
      P x + p • addDeriv h P x +
        ∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x := by
    rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, one_nsmul,
      Function.iterate_zero_apply, Function.iterate_one]
    abel
  rw [hsum_split] at hshift
  have h0 : p • addDeriv h P x +
      ((addDeriv h)^[p] P x + ∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x) = 0 := by
    have hsub : (P x + p • addDeriv h P x +
        (∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x) +
        (addDeriv h)^[p] P x) - P x = 0 := sub_eq_zero.mpr hshift.symm
    have heq :
        p • addDeriv h P x +
          ((addDeriv h)^[p] P x + ∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x) =
        (P x + p • addDeriv h P x +
          (∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x) +
          (addDeriv h)^[p] P x) - P x := by abel
    rw [heq, hsub]
  have h1 : p • addDeriv h P x + (addDeriv h)^[p] P x =
      -(∑ j ∈ Finset.Ico 2 p, (p.choose j) • (addDeriv h)^[j] P x) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm] using h0)
  exact eq_sub_of_add_eq h1

omit hp in
private theorem isNonclassicalPoly_iterDeriv {k r : ℕ}
    (f : Fin k → Fin n → ZMod p) {R : (Fin n → ZMod p) → UnitAddCircle}
    (hR : IsNonclassicalPoly (r + k) R) :
    IsNonclassicalPoly r (iterDeriv f R) := by
  induction k generalizing R with
  | zero => simpa using hR
  | succ k ihk =>
    rw [iterDeriv_succ, ← iterDeriv_addDeriv_comm]
    have hR' : IsNonclassicalPoly ((r + k) + 1) R := by
      have : r + (k + 1) = (r + k) + 1 := by omega
      rwa [← this]
    exact ihk (fun i ↦ f i.succ) ((isNonclassicalPoly_succ_iff _ _).mp hR' (f 0))

omit hp in
private theorem iterate_addDeriv_eq_iterDeriv {G : Type*} [AddCommGroup G]
    (h0 : Fin n → ZMod p) (m : ℕ) (R : (Fin n → ZMod p) → G) :
    (addDeriv h0)^[m] R = iterDeriv (fun _ : Fin m ↦ h0) R := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, iterDeriv_zero]
  | succ m ihm => rw [Function.iterate_succ_apply', ihm, iterDeriv_succ]

/-- Multiplying a nonclassical polynomial of degree at most `d` by `p` lowers its degree to at
most `d - (p - 1)` (in particular, if `d ≤ p - 1` then `p • P` is constant). -/
theorem isNonclassicalPoly_p_nsmul {d : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle}
    (hP : IsNonclassicalPoly d P) :
    IsNonclassicalPoly (d - (p - 1)) (p • P) := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hcast_iter : ∀ {a b : ℕ} (hab : a = b) (v : Fin n → ZMod p)
      (R : (Fin n → ZMod p) → UnitAddCircle) (x : Fin n → ZMod p),
      iterDeriv (fun _ : Fin a ↦ v) R x = iterDeriv (fun _ : Fin b ↦ v) R x := by
    intro a b hab v R x; subst hab; rfl
  have hdesc : ∀ t : ℕ, IsNonclassicalPoly (d - t) (p • P) →
      t < p - 1 → IsNonclassicalPoly (d - (t + 1)) (p • P) := by
    intro t iht ht
    by_cases hdt : d ≤ t
    · have h0 : d - (t + 1) = 0 := by omega
      have h0' : d - t = 0 := by omega
      rw [h0]; rwa [h0'] at iht
    · rw [isNonclassicalPoly_iff]
      intro g x
      let h0 : Fin n → ZMod p := g 0
      let Q : (Fin n → ZMod p) → UnitAddCircle := iterDeriv (fun i ↦ g i.succ) P
      have hgoal : iterDeriv g (p • P) x = p • addDeriv h0 Q x := by
        rw [iterDeriv_nsmul, Pi.smul_apply, iterDeriv_succ]
      rw [hgoal, p_nsmul_addDeriv_eq_neg_sum]
      have hmid : ∑ j ∈ Finset.Ico 2 p, (p.choose j) • ((addDeriv h0)^[j] Q x) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rcases hp.out.dvd_choose_self (by omega) hj.2 with ⟨q, hq⟩
        rw [hq, mul_comm p q, mul_nsmul, smul_comm]
        have hkill : p • ((addDeriv h0)^[j] Q x) = 0 := by
          have hPQ : p • Q = iterDeriv (fun i ↦ g i.succ) (p • P) := by
            ext y; rw [iterDeriv_nsmul, Pi.smul_apply]
          have hdeg_eq : 1 + (d - (t + 1)) = d - t := by omega
          have hdeg1 : IsNonclassicalPoly 1 (p • Q) := by
            rw [hPQ]
            exact isNonclassicalPoly_iterDeriv (fun i ↦ g i.succ) (by rwa [hdeg_eq])
          have hdegj : IsNonclassicalPoly (j - 1) (p • Q) :=
            isNonclassicalPoly_mono (by omega : 1 ≤ j - 1) hdeg1
          have hiter_p : p • ((addDeriv h0)^[j] Q x) =
              iterDeriv (fun _ : Fin j ↦ h0) (p • Q) x := by
            rw [iterDeriv_nsmul, Pi.smul_apply, ← iterate_addDeriv_eq_iterDeriv]
          rw [hiter_p, hcast_iter (by omega : j = j - 1 + 1)]
          exact (isNonclassicalPoly_iff (j - 1) _).mp hdegj _ x
        rw [hkill, smul_zero]
      have hlast : (addDeriv h0)^[p] Q x = 0 := by
        have hsum : (t + 1) + (d - (t + 1)) = d := by omega
        have hQdeg : IsNonclassicalPoly (t + 1) Q :=
          isNonclassicalPoly_iterDeriv (fun i ↦ g i.succ) (by rwa [hsum])
        have hQp : IsNonclassicalPoly (p - 1) Q :=
          isNonclassicalPoly_mono (by omega : t + 1 ≤ p - 1) hQdeg
        rw [iterate_addDeriv_eq_iterDeriv, hcast_iter (by omega : p = p - 1 + 1)]
        exact (isNonclassicalPoly_iff (p - 1) _).mp hQp _ x
      rw [hmid, hlast, neg_zero, sub_zero]
  have hmain : ∀ t ≤ p - 1, IsNonclassicalPoly (d - t) (p • P) := by
    intro t ht
    induction t with
    | zero => simpa using isNonclassicalPoly_nsmul p hP
    | succ t ih => exact hdesc t (ih (by omega)) (by omega)
  exact hmain (p - 1) le_rfl

end DegreeDrop

/-! ### Proposition 3.7 (`prop:global_nonclassical_poly`, Tao–Ziegler 2012) -/

section GlobalRepresentation

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The basic nonclassical monomial `|x₁|^{i₁} ⋯ |xₙ|^{iₙ} / p^{j + 1} ∈ 𝕋`. -/
noncomputable def nonclassicalMonomial (p n : ℕ) (i : Fin n → Fin p) (j : ℕ)
    (x : Fin n → ZMod p) : UnitAddCircle :=
  ((((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℝ) / ((p : ℝ) ^ (j + 1)) : ℝ) : UnitAddCircle)

omit hp in
theorem nonclassicalMonomial_apply (i : Fin n → Fin p) (j : ℕ) (x : Fin n → ZMod p) :
    nonclassicalMonomial p n i j x =
      ((((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℝ) / ((p : ℝ) ^ (j + 1)) : ℝ) :
        UnitAddCircle) := by rfl

private theorem p_nsmul_nonclassicalMonomial_succ (i : Fin n → Fin p) (j : ℕ)
    (x : Fin n → ZMod p) :
    p • nonclassicalMonomial p n i (j + 1) x = nonclassicalMonomial p n i j x := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [nonclassicalMonomial_apply, nonclassicalMonomial_apply, ← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]
  field_simp [hp0]

private theorem p_nsmul_nonclassicalMonomial_zero (i : Fin n → Fin p) (x : Fin n → ZMod p) :
    p • nonclassicalMonomial p n i 0 x = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [nonclassicalMonomial_apply, ← QuotientAddGroup.mk_nsmul]
  have heq : (p : ℝ) * (((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℝ) / ((p : ℝ) ^ (0 + 1))) =
      ((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℝ) := by
    simp only [zero_add, pow_one]
    field_simp [hp0]
  rw [nsmul_eq_mul, heq]
  simpa using unitAddCircle_int_eq_zero ((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℤ)

/-- Exact `ℤ`-identity for `|t + 1|^m - |t|^m` on `𝔽_p`:
`|t + 1|^m - |t|^m = ∑_{r < m} C(m, r) |t|^r - p^m · 1_{|t| = p - 1}`. -/
private theorem zmod_val_add_one_pow_sub (t : ZMod p) {m : ℕ} (hm : 1 ≤ m) :
    (((t + 1).val : ℤ) ^ m - (t.val : ℤ) ^ m) =
      (∑ r ∈ Finset.range m, ((m.choose r : ℤ) * (t.val : ℤ) ^ r)) -
        (p : ℤ) ^ m * (if t.val = p - 1 then 1 else 0) := by
  have ht_lt : t.val < p := ZMod.val_lt t
  have h1_val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hadd : (t + 1).val = (t.val + 1) % p := by rw [ZMod.val_add, h1_val]
  by_cases htop : t.val = p - 1
  · have hmod : (t.val + 1) % p = 0 := by
      have : t.val + 1 = p := by omega
      rw [this, Nat.mod_self]
    rw [hadd, hmod]
    simp only [htop, ↓reduceIte, mul_one, Nat.cast_zero, zero_pow (by omega : m ≠ 0), zero_sub]
    have hbinom : ((t.val : ℤ) + 1) ^ m =
        (∑ r ∈ Finset.range m, ((m.choose r : ℤ) * (t.val : ℤ) ^ r)) + (t.val : ℤ) ^ m := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
        mul_one, Nat.cast_one, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    have htp : (t.val : ℤ) + 1 = (p : ℤ) := by omega
    rw [htp, htop] at hbinom
    linarith
  · have hmod : (t.val + 1) % p = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hadd, hmod]
    simp only [htop, ↓reduceIte, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      mul_one, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]

/-- Polynomial congruence for the indicator `1_{t = p - 1}` modulo `p^k`. -/
private theorem exists_poly_indicator_mod_pow (k : ℕ) :
    ∃ c : Fin p → ℤ, ∀ t : ZMod p,
      (∑ r : Fin p, c r * (t.val : ℤ) ^ r.val) ≡ (if t.val = p - 1 then 1 else 0)
        [ZMOD ((p : ℤ) ^ k)] := by
  have hp_pos : 0 < p := hp.out.pos
  have hcop : Nat.Coprime (Nat.factorial (p - 1)) (p ^ k) := by
    refine Nat.Coprime.pow_right k ?_
    refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hle : p ≤ p - 1 := (hp.out.dvd_factorial).mp hdvd
    omega
  let u : ℤ := Nat.gcdA (Nat.factorial (p - 1)) (p ^ k)
  have hu : u * (Nat.factorial (p - 1) : ℤ) ≡ 1 [ZMOD ((p : ℤ) ^ k)] := by
    have hbez := Nat.gcd_eq_gcd_ab (Nat.factorial (p - 1)) (p ^ k)
    rw [hcop.gcd_eq_one] at hbez
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    refine Int.dvd_iff_emod_eq_zero.mp ?_
    refine ⟨-Nat.gcdB (Nat.factorial (p - 1)) (p ^ k), ?_⟩
    dsimp only [u]
    push_cast at hbez
    linarith
  let F : Polynomial ℤ :=
    Polynomial.C u * ∏ m ∈ Finset.range (p - 1), (Polynomial.X - Polynomial.C (m : ℤ))
  have hFdeg : F.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hlin : ∀ m ∈ Finset.range (p - 1),
        (Polynomial.X - Polynomial.C (m : ℤ)).natDegree ≤ 1 := by
      intro m _
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    refine le_trans (Finset.sum_le_sum hlin) ?_
    simp
  refine ⟨fun r ↦ F.coeff r.val, fun t ↦ ?_⟩
  have heval : ∑ r : Fin p, F.coeff r.val * (t.val : ℤ) ^ r.val = F.eval (t.val : ℤ) := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hFdeg (by omega : p - 1 < p))]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ F.coeff r * (t.val : ℤ) ^ r) p
  rw [heval]
  have hFeval : F.eval (t.val : ℤ) =
      u * ∏ m ∈ Finset.range (p - 1), ((t.val : ℤ) - (m : ℤ)) := by
    simp [F, Polynomial.eval_prod]
  rw [hFeval]
  by_cases htop : t.val = p - 1
  · simp only [htop, ↓reduceIte]
    have hprod_fact : (∏ m ∈ Finset.range (p - 1), (((p - 1 : ℕ) : ℤ) - (m : ℤ))) =
        (Nat.factorial (p - 1) : ℤ) := by
      have haux : ∀ s : ℕ, (∏ m ∈ Finset.range s, ((s : ℤ) - (m : ℤ))) = (Nat.factorial s : ℤ) := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, sub_zero, Nat.factorial_succ, Nat.cast_mul]
          rw [mul_comm]
          congr 1
          rw [← ih]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          push_cast
          ring
      exact haux (p - 1)
    rw [hprod_fact]
    exact hu
  · simp only [htop, ↓reduceIte]
    have ht_mem : t.val ∈ Finset.range (p - 1) := by
      have := ZMod.val_lt t
      rw [Finset.mem_range]
      omega
    have hprod0 : (∏ m ∈ Finset.range (p - 1), ((t.val : ℤ) - (m : ℤ))) = 0 :=
      Finset.prod_eq_zero ht_mem (sub_self _)
    rw [hprod0, mul_zero]

/-- Direction `(⇐)` of Proposition 3.7: every nonclassical monomial
`|x₁|^{i₁} ⋯ |xₙ|^{iₙ} / p^{j+1}` has nonclassical degree at most `(∑ k, i_k) + j (p - 1)`. -/
theorem isNonclassicalPoly_nonclassicalMonomial (i : Fin n → Fin p) (j : ℕ) :
    IsNonclassicalPoly ((∑ k : Fin n, (i k).val) + j * (p - 1))
      (nonclassicalMonomial p n i j) := by
  have hgen : ∀ D : ℕ, ∀ (i : Fin n → Fin p) (j : ℕ),
      (∑ k : Fin n, (i k).val) + j * (p - 1) ≤ D →
      IsNonclassicalPoly D (nonclassicalMonomial p n i j) := by
    intro D
    induction D with
    | zero =>
      intro i j hij
      have hsum0 : ∑ k : Fin n, (i k).val = 0 := by omega
      have hall0 : ∀ k : Fin n, (i k).val = 0 := fun k ↦
        Nat.eq_zero_of_le_zero (le_trans (Finset.single_le_sum (f := fun m : Fin n ↦ (i m).val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) (le_of_eq hsum0))
      rw [isNonclassicalPoly_zero_iff]
      intro x y
      simp [nonclassicalMonomial_apply, hall0]
    | succ d ih =>
      intro i j hij
      rw [isNonclassicalPoly_succ_iff_basis]
      intro k
      by_cases hik : (i k).val = 0
      · have h0 : addDeriv (Pi.single k (1 : ZMod p)) (nonclassicalMonomial p n i j) = 0 := by
          ext x
          simp only [addDeriv_apply, nonclassicalMonomial_apply, Pi.zero_apply]
          have hprod :
              (∏ m : Fin n, ((x + (Pi.single k 1 : Fin n → ZMod p)) m).val ^ (i m).val) =
              ∏ m : Fin n, (x m).val ^ (i m).val := by
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            by_cases hmk : m = k
            · subst hmk; simp [hik]
            · simp [Pi.single_eq_of_ne hmk]
          rw [hprod, sub_self]
        rw [h0]
        exact isNonclassicalPoly_zero_fun d
      · have hik_pos : 1 ≤ (i k).val := Nat.pos_of_ne_zero hik
        have hik_lt : (i k).val < p := (i k).isLt
        let Pother : (Fin n → ZMod p) → ℕ :=
          fun x ↦ ∏ m ∈ Finset.univ.erase k, (x m).val ^ (i m).val
        have hfactor : ∀ x : Fin n → ZMod p,
            addDeriv (Pi.single k (1 : ZMod p)) (nonclassicalMonomial p n i j) x =
              (((((Pother x : ℤ) *
                  (((x k + 1).val : ℤ) ^ (i k).val - ((x k).val : ℤ) ^ (i k).val) : ℤ) : ℝ) /
                  ((p : ℝ) ^ (j + 1)) : ℝ) : UnitAddCircle) := by
          intro x
          simp only [addDeriv_apply, nonclassicalMonomial_apply]
          rw [← QuotientAddGroup.mk_sub, ← sub_div]
          congr 2
          have h1 :
              (∏ m : Fin n, ((x + (Pi.single k 1 : Fin n → ZMod p)) m).val ^ (i m).val) =
              ((x k + 1).val ^ (i k).val) * Pother x := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun m hm ↦ ?_
              simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hm)]
          have h2 : (∏ m : Fin n, (x m).val ^ (i m).val) =
              ((x k).val ^ (i k).val) * Pother x :=
            (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
          rw [h1, h2]
          push_cast
          ring
        let S1 : Finset (Fin p) := Finset.univ.filter fun r : Fin p ↦ r.val < (i k).val
        let T1 : (Fin n → ZMod p) → UnitAddCircle :=
          ∑ r ∈ S1, ((i k).val.choose r.val) • nonclassicalMonomial p n (Function.update i k r) j
        have hT1_deg : IsNonclassicalPoly d T1 := by
          refine isNonclassicalPoly_sum S1 fun r hr ↦ ?_
          refine isNonclassicalPoly_nsmul _ (ih (Function.update i k r) j ?_)
          have hr_lt : r.val < (i k).val := (Finset.mem_filter.mp hr).2
          have hsum_upd : ∑ m : Fin n, (Function.update i k r m).val + (i k).val =
              (∑ m : Fin n, (i m).val) + r.val := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ (fun m ↦ (i m).val) (Finset.mem_univ k)]
            have hrest : ∑ m ∈ Finset.univ.erase k, (Function.update i k r m).val =
                ∑ m ∈ Finset.univ.erase k, (i m).val :=
              Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
            rw [hrest, Function.update_self]
            omega
          omega
        have hprod_upd : ∀ (x : Fin n → ZMod p) (r : Fin p),
            (∏ m : Fin n, (x m).val ^ (Function.update i k r m).val) =
              (x k).val ^ r.val * Pother x := by
          intro x r
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun m hm ↦ ?_
            simp [Finset.ne_of_mem_erase hm]
        have hT1_eval : ∀ (m : ℕ) (x : Fin n → ZMod p),
            (∑ r ∈ S1, ((i k).val.choose r.val) •
              nonclassicalMonomial p n (Function.update i k r) m x) =
            ((((Pother x : ℤ) *
              ∑ r ∈ Finset.range (i k).val,
                (((i k).val.choose r : ℤ) * (x k).val ^ r) : ℤ) : ℝ) /
                ((p : ℝ) ^ (m + 1)) : ℝ) := by
          intro m x
          simp only [nonclassicalMonomial_apply, ← QuotientAddGroup.mk_nsmul,
            ← QuotientAddGroup.mk_sum]
          congr 1
          simp_rw [nsmul_eq_mul, hprod_upd, ← mul_div_assoc, ← Finset.sum_div]
          congr 1
          rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r₁ _ r₂ _ h12; exact Fin.ext h12
          · intro r hr
            exact ⟨⟨r, lt_trans (Finset.mem_range.mp hr) hik_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
          · intro r _; push_cast; ring
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow_ik : (p : ℝ) ^ (i k).val = (p : ℝ) * (p : ℝ) ^ ((i k).val - 1) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hik_pos, pow_add, pow_one]
        rcases j with _ | j'
        · have heq : addDeriv (Pi.single k (1 : ZMod p)) (nonclassicalMonomial p n i 0) = T1 := by
            ext x
            rw [hfactor x, zmod_val_add_one_pow_sub (x k) hik_pos]
            have hT1x : T1 x =
                ((((Pother x : ℤ) *
                  ∑ r ∈ Finset.range (i k).val,
                    (((i k).val.choose r : ℤ) * (x k).val ^ r) : ℤ) : ℝ) /
                    ((p : ℝ) ^ (0 + 1)) : ℝ) := by
              simpa [T1, Finset.sum_apply, Pi.smul_apply] using hT1_eval 0 x
            rw [hT1x, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
            have hdiff_int :
                ((((Pother x : ℤ) *
                    (∑ r ∈ Finset.range (i k).val, ((i k).val.choose r : ℤ) * (x k).val ^ r -
                      (p : ℤ) ^ (i k).val * if (x k).val = p - 1 then 1 else 0) : ℤ) : ℝ) /
                    (p : ℝ) ^ (0 + 1)) -
                (((Pother x : ℤ) *
                    ∑ r ∈ Finset.range (i k).val, ((i k).val.choose r : ℤ) * (x k).val ^ r : ℤ) :
                    ℝ) / (p : ℝ) ^ (0 + 1) =
                ((-(Pother x : ℤ) * (p : ℤ) ^ ((i k).val - 1) *
                  if (x k).val = p - 1 then 1 else 0 : ℤ) : ℝ) := by
              simp only [zero_add, pow_one]
              push_cast
              rw [hpow_ik]
              field_simp [hp0]
              ring
            rw [hdiff_int]
            exact unitAddCircle_int_eq_zero _
          rw [heq]
          exact hT1_deg
        · rcases exists_poly_indicator_mod_pow (p := p) (j' + 1) with ⟨c, hc⟩
          let T2 : (Fin n → ZMod p) → UnitAddCircle :=
            ∑ r : Fin p,
              (((p : ℤ) ^ ((i k).val - 1) * c r) •
                nonclassicalMonomial p n (Function.update i k r) j')
          have hT2_deg : IsNonclassicalPoly d T2 := by
            refine isNonclassicalPoly_sum Finset.univ fun r _ ↦ ?_
            refine isNonclassicalPoly_zsmul _ (ih (Function.update i k r) j' ?_)
            have hsum_upd : ∑ m : Fin n, (Function.update i k r m).val + (i k).val =
                (∑ m : Fin n, (i m).val) + r.val := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
                ← Finset.add_sum_erase _ (fun m ↦ (i m).val) (Finset.mem_univ k)]
              have hrest : ∑ m ∈ Finset.univ.erase k, (Function.update i k r m).val =
                  ∑ m ∈ Finset.univ.erase k, (i m).val :=
                Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
              rw [hrest, Function.update_self]
              omega
            have hr_le : r.val ≤ p - 1 := Nat.le_sub_one_of_lt r.isLt
            have hmul_eq : (j' + 1) * (p - 1) = j' * (p - 1) + (p - 1) := by ring
            omega
          have heq : addDeriv (Pi.single k (1 : ZMod p))
              (nonclassicalMonomial p n i (j' + 1)) = T1 - T2 := by
            ext x
            rw [hfactor x, zmod_val_add_one_pow_sub (x k) hik_pos]
            have hT1x : T1 x =
                ((((Pother x : ℤ) *
                  ∑ r ∈ Finset.range (i k).val,
                    (((i k).val.choose r : ℤ) * (x k).val ^ r) : ℤ) : ℝ) /
                    ((p : ℝ) ^ (j' + 2)) : ℝ) := by
              simpa [T1, Finset.sum_apply, Pi.smul_apply] using hT1_eval (j' + 1) x
            have hT2x : T2 x =
                ((((Pother x : ℤ) * ((p : ℤ) ^ ((i k).val - 1)) *
                  ∑ r : Fin p, c r * (x k).val ^ r.val : ℤ) : ℝ) /
                    ((p : ℝ) ^ (j' + 1)) : ℝ) := by
              simp only [T2, Finset.sum_apply, Pi.smul_apply, nonclassicalMonomial_apply,
                ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
              congr 1
              simp_rw [zsmul_eq_mul, hprod_upd, ← mul_div_assoc, ← Finset.sum_div]
              congr 1
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              ring
            simp only [Pi.sub_apply, hT1x, hT2x]
            rw [← QuotientAddGroup.mk_sub, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
            have hmod := hc (x k)
            rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hmod
            rcases Int.dvd_iff_emod_eq_zero.mpr hmod with ⟨q, hq⟩
            have hqR : (∑ r : Fin p, (c r : ℝ) * ((x k).val : ℝ) ^ r.val) -
                (if (x k).val = p - 1 then (1 : ℝ) else 0) =
                ((p : ℝ) ^ (j' + 1)) * (q : ℝ) := by
              have := congrArg (Int.cast (R := ℝ)) hq
              push_cast at this
              simpa using this
            have hpj2 : (p : ℝ) ^ (j' + 2) = (p : ℝ) * (p : ℝ) ^ (j' + 1) := by
              rw [show j' + 2 = (j' + 1) + 1 from rfl, pow_succ, mul_comm]
            have hpj1_ne : (p : ℝ) ^ (j' + 1) ≠ 0 := pow_ne_zero _ hp0
            have hdiff_int :
                ((((Pother x : ℤ) *
                    (∑ r ∈ Finset.range (i k).val, ((i k).val.choose r : ℤ) * (x k).val ^ r -
                      (p : ℤ) ^ (i k).val * if (x k).val = p - 1 then 1 else 0) : ℤ) : ℝ) /
                    (p : ℝ) ^ (j' + 2)) -
                ((((Pother x : ℤ) *
                    ∑ r ∈ Finset.range (i k).val, ((i k).val.choose r : ℤ) * (x k).val ^ r : ℤ) :
                    ℝ) / (p : ℝ) ^ (j' + 2) -
                  (((Pother x : ℤ) * (p : ℤ) ^ ((i k).val - 1) *
                    ∑ r : Fin p, c r * (x k).val ^ r.val : ℤ) : ℝ) /
                    (p : ℝ) ^ (j' + 1)) =
                (((Pother x : ℤ) * (p : ℤ) ^ ((i k).val - 1) * q : ℤ) : ℝ) := by
              push_cast
              rw [hpj2, hpow_ik]
              field_simp [hp0, hpj1_ne]
              linear_combination (Pother x : ℝ) * (p : ℝ) ^ ((i k).val - 1) * (p : ℝ) * hqR
            rw [hdiff_int]
            exact unitAddCircle_int_eq_zero _
          rw [heq]
          exact isNonclassicalPoly_sub hT1_deg hT2_deg
  exact hgen _ i j le_rfl

private theorem iterDeriv_single_pow_zmod_lt (m r : ℕ) (hlt : r < m) (x : ZMod p) :
    ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[m] (fun t : ZMod p ↦ t ^ r)) x = 0 := by
  have hlin : ∀ (k : ℕ) (s : Finset ℕ) (g : ℕ → ZMod p → ZMod p) (y : ZMod p),
      ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k]
        (fun t ↦ ∑ j ∈ s, g j t)) y =
      ∑ j ∈ s, ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k] (g j)) y := by
    intro k s g
    induction k with
    | zero => intro y; simp
    | succ k' ihk =>
      intro y
      simp_rw [Function.iterate_succ_apply', ihk, Finset.sum_sub_distrib]
  have hconst_mul : ∀ (k : ℕ) (c : ZMod p) (g : ZMod p → ZMod p) (y : ZMod p),
      ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k]
        (fun t ↦ c * g t)) y =
      c * ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k] g) y := by
    intro k c g
    induction k with
    | zero => intro y; simp
    | succ k' ihk =>
      intro y
      simp_rw [Function.iterate_succ_apply', ihk, mul_sub]
  induction m generalizing r x with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hdiff : (fun t : ZMod p ↦ (t + 1) ^ r - t ^ r) =
        fun t ↦ ∑ j ∈ Finset.range r, (r.choose j : ZMod p) * t ^ j := by
      ext t
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
        mul_one, Nat.cast_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hdiff, hlin]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hconst_mul, ih j (by have := Finset.mem_range.mp hj; omega), mul_zero]

private theorem iterDeriv_single_pow_zmod_eq (m : ℕ) (x : ZMod p) :
    ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[m] (fun t : ZMod p ↦ t ^ m)) x =
      (Nat.factorial m : ZMod p) := by
  have hlin : ∀ (k : ℕ) (s : Finset ℕ) (g : ℕ → ZMod p → ZMod p) (y : ZMod p),
      ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k]
        (fun t ↦ ∑ j ∈ s, g j t)) y =
      ∑ j ∈ s, ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k] (g j)) y := by
    intro k s g
    induction k with
    | zero => intro y; simp
    | succ k' ihk =>
      intro y
      simp_rw [Function.iterate_succ_apply', ihk, Finset.sum_sub_distrib]
  have hconst_mul : ∀ (k : ℕ) (c : ZMod p) (g : ZMod p → ZMod p) (y : ZMod p),
      ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k]
        (fun t ↦ c * g t)) y =
      c * ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[k] g) y := by
    intro k c g
    induction k with
    | zero => intro y; simp
    | succ k' ihk =>
      intro y
      simp_rw [Function.iterate_succ_apply', ihk, mul_sub]
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hdiff : (fun t : ZMod p ↦ (t + 1) ^ (m + 1) - t ^ (m + 1)) =
        fun t ↦ ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ZMod p) * t ^ j := by
      ext t
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
        mul_one, Nat.cast_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hdiff, hlin, Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range m,
        ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[m]
          (fun t ↦ ((m + 1).choose j : ZMod p) * t ^ j)) x = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hconst_mul, iterDeriv_single_pow_zmod_lt m j (Finset.mem_range.mp hj), mul_zero]
    rw [hprev, zero_add, hconst_mul, ih, Nat.choose_succ_self_right, Nat.factorial_succ,
      Nat.cast_mul]

private def multiBasisDeriv {G : Type*} [AddCommGroup G] :
    (Fin n → ℕ) → ((Fin n → ZMod p) → G) → (Fin n → ZMod p) → G :=
  fun a P ↦
    (List.finRange n).foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) P

private theorem multiBasisDeriv_eq_iterDeriv {G : Type*} [AddCommGroup G]
    (a : Fin n → ℕ) (P : (Fin n → ZMod p) → G) :
    ∃ h : Fin (∑ k : Fin n, a k) → Fin n → ZMod p,
      multiBasisDeriv a P = iterDeriv h P := by
  have hcast : ∀ {u v : ℕ} (huv : u = v) (f : Fin v → Fin n → ZMod p)
      (Q : (Fin n → ZMod p) → G),
      iterDeriv (f ∘ finCongr huv) Q = iterDeriv f Q := by
    intro u v huv f Q; subst huv; rfl
  have hiter_append : ∀ {r : ℕ} (m : ℕ) (v : Fin n → ZMod p)
      (h : Fin r → Fin n → ZMod p) (Q : (Fin n → ZMod p) → G),
      ∃ h' : Fin (r + m) → Fin n → ZMod p,
        (addDeriv v)^[m] (iterDeriv h Q) = iterDeriv h' Q := by
    intro r m v h Q
    induction m with
    | zero => exact ⟨h, rfl⟩
    | succ m ihm =>
      rcases ihm with ⟨h', hh'⟩
      refine ⟨Fin.cons v h' ∘ (finCongr (by omega : r + (m + 1) = (r + m) + 1)), ?_⟩
      rw [Function.iterate_succ_apply', hh', hcast]
      rw [iterDeriv_succ, Fin.cons_zero]
      have hsucc : (fun i : Fin (r + m) ↦
          (Fin.cons v h' : Fin (r + m + 1) → Fin n → ZMod p) i.succ) = h' :=
        funext fun i ↦ Fin.cons_succ (α := fun _ ↦ Fin n → ZMod p) v h' i
      rw [hsucc]
  have hfold : ∀ (L : List (Fin n)) (Q : (Fin n → ZMod p) → G),
      ∃ h : Fin (L.map a).sum → Fin n → ZMod p,
        L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) Q =
          iterDeriv h Q := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro Q; exact ⟨Fin.elim0, (iterDeriv_zero Fin.elim0 Q).symm⟩
    | append_singleton L k ih =>
      intro Q
      rcases ih Q with ⟨h, hh⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hh]
      rcases hiter_append (a k) (Pi.single k 1) h Q with ⟨h', hh'⟩
      refine ⟨h' ∘ finCongr (by simp [List.map_append, List.sum_append]), ?_⟩
      rw [hcast, hh']
  rcases hfold (List.finRange n) P with ⟨h, hh⟩
  have hsum : ((List.finRange n).map a).sum = ∑ k : Fin n, a k := Fin.sum_univ_def a |>.symm
  refine ⟨h ∘ finCongr hsum.symm, ?_⟩
  rw [hcast, ← hh]
  rfl

private theorem multiBasisDeriv_sum {G : Type*} [AddCommGroup G] {ι : Type*} (s : Finset ι)
    (a : Fin n → ℕ) (P : ι → (Fin n → ZMod p) → G) :
    multiBasisDeriv a (∑ i ∈ s, P i) = ∑ i ∈ s, multiBasisDeriv a (P i) := by
  have hfold : ∀ (L : List (Fin n)) (Q : ι → (Fin n → ZMod p) → G),
      L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) (∑ i ∈ s, Q i) =
      ∑ i ∈ s, L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) (Q i) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro Q; rfl
    | append_singleton L k ih =>
      intro Q
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hiter : ∀ m (R : ι → (Fin n → ZMod p) → G),
          (addDeriv (Pi.single k (1 : ZMod p)))^[m] (∑ i ∈ s, R i) =
          ∑ i ∈ s, (addDeriv (Pi.single k (1 : ZMod p)))^[m] (R i) := by
        intro m
        induction m with
        | zero => intro R; rfl
        | succ m ihm =>
          intro R
          simp_rw [Function.iterate_succ_apply', ihm, addDeriv_sum]
      exact hiter (a k) _
  exact hfold (List.finRange n) P

private theorem multiBasisDeriv_smul (a : Fin n → ℕ) (c : ZMod p)
    (P : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    multiBasisDeriv a (fun y ↦ c * P y) x = c * multiBasisDeriv a P x := by
  have hfold : ∀ (L : List (Fin n)) (Q : (Fin n → ZMod p) → ZMod p),
      L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) (fun y ↦ c * Q y) =
      fun y ↦ c * L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[a k] acc) Q y := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro Q; rfl
    | append_singleton L k ih =>
      intro Q
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hiter : ∀ m (R : (Fin n → ZMod p) → ZMod p),
          (addDeriv (Pi.single k (1 : ZMod p)))^[m] (fun y ↦ c * R y) =
          fun y ↦ c * (addDeriv (Pi.single k (1 : ZMod p)))^[m] R y := by
        intro m
        induction m with
        | zero => intro R; rfl
        | succ m ihm =>
          intro R
          rw [Function.iterate_succ_apply', ihm]
          ext y
          simp only [addDeriv_apply, Function.iterate_succ_apply', mul_sub]
      exact hiter (a k) _
  exact congrFun (hfold (List.finRange n) P) x

private theorem multiBasisDeriv_monomial_zmod (a b : Fin n → Fin p) (x : Fin n → ZMod p) :
    multiBasisDeriv (fun k ↦ (a k).val)
      (fun y : Fin n → ZMod p ↦ ∏ k : Fin n, (y k) ^ (b k).val) x =
      ∏ k : Fin n,
        ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[(a k).val]
          (fun t : ZMod p ↦ t ^ (b k).val)) (x k) := by
  have hfold : ∀ (L : List (Fin n)), L.Nodup →
      L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[(a k).val] acc)
        (fun y : Fin n → ZMod p ↦ ∏ k : Fin n, (y k) ^ (b k).val) x =
      ∏ k : Fin n,
        if k ∈ L then
          ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[(a k).val]
            (fun t : ZMod p ↦ t ^ (b k).val)) (x k)
        else (x k) ^ (b k).val := by
    intro L
    induction L using List.reverseRecOn generalizing x with
    | nil => intro _; simp
    | append_singleton L j ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hjL : j ∉ L := by
        intro hj
        exact (List.nodup_append.mp hnd).2.2 j hj j List.mem_cons_self rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfun :
          L.foldl (fun acc k ↦ (addDeriv (Pi.single k (1 : ZMod p)))^[(a k).val] acc)
            (fun y : Fin n → ZMod p ↦ ∏ k : Fin n, (y k) ^ (b k).val) =
          fun y ↦ (∏ k ∈ Finset.univ.erase j,
              if k ∈ L then
                ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[(a k).val]
                  (fun t : ZMod p ↦ t ^ (b k).val)) (y k)
              else (y k) ^ (b k).val) * (y j) ^ (b j).val := by
        ext y
        rw [ih y hndL, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [hjL, ↓reduceIte, mul_comm]
      rw [hfun]
      have hindep : ∀ (m : ℕ) (g : ZMod p → ZMod p) (C : (Fin n → ZMod p) → ZMod p),
          (∀ y, C (y + Pi.single j 1) = C y) →
          (addDeriv (Pi.single j (1 : ZMod p)))^[m] (fun z ↦ C z * g (z j)) =
            fun y ↦ C y * ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[m] g) (y j) := by
        intro m
        induction m with
        | zero => intro g C _; rfl
        | succ m ihm =>
          intro g C hC
          rw [Function.iterate_succ_apply', ihm g C hC]
          ext y
          simp only [addDeriv_apply, Function.iterate_succ_apply', hC, Pi.add_apply,
            Pi.single_eq_same, mul_sub]
      rw [hindep (a j).val (fun t ↦ t ^ (b j).val) _ (fun y ↦ by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [Pi.single_eq_of_ne hkj])]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [hkj]
      · simp
  rw [multiBasisDeriv, hfold (List.finRange n) (List.nodup_finRange n)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [List.mem_finRange]

/-- Helper extracting the leading coefficient of a reduced polynomial over `𝔽_p` via
`multiBasisDeriv`. -/
private theorem multiBasisDeriv_reduced_poly_max
    (c : (Fin n → Fin p) → ZMod p) (i₀ : Fin n → Fin p)
    (hmax : ∀ i : Fin n → Fin p, c i ≠ 0 → ∑ k : Fin n, (i k).val ≤ ∑ k : Fin n, (i₀ k).val) :
    multiBasisDeriv (fun k ↦ (i₀ k).val)
      (fun x ↦ ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val) 0 =
    c i₀ * ∏ k : Fin n, (Nat.factorial (i₀ k).val : ZMod p) := by
  have hsum_fn : (fun x : Fin n → ZMod p ↦
      ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val) =
      ∑ i : Fin n → Fin p, (fun x ↦ c i * ∏ k : Fin n, (x k) ^ (i k).val) := by
    ext x; simp
  rw [hsum_fn, multiBasisDeriv_sum, Finset.sum_apply, Finset.sum_eq_single i₀]
  · rw [multiBasisDeriv_smul, multiBasisDeriv_monomial_zmod]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ iterDeriv_single_pow_zmod_eq (i₀ k).val 0
  · intro i _ hii₀
    by_cases hci : c i = 0
    · rw [multiBasisDeriv_smul, hci, zero_mul]
    · have hle : ∑ k : Fin n, (i k).val ≤ ∑ k : Fin n, (i₀ k).val := hmax i hci
      have hex : ∃ k : Fin n, (i k).val < (i₀ k).val := by
        by_contra hall
        push Not at hall
        have heq_all : ∀ k : Fin n, (i k).val = (i₀ k).val := by
          intro k
          have hge : (i₀ k).val ≤ (i k).val := hall k
          by_contra hne_k
          have hlt_k : (i₀ k).val < (i k).val := lt_of_le_of_ne hge (Ne.symm hne_k)
          have hstrict : ∑ m : Fin n, (i₀ m).val < ∑ m : Fin n, (i m).val :=
            Finset.sum_lt_sum (fun m _ ↦ hall m) ⟨k, Finset.mem_univ k, hlt_k⟩
          omega
        exact hii₀ (funext fun k ↦ Fin.ext (heq_all k))
      rcases hex with ⟨k, hk⟩
      rw [multiBasisDeriv_smul, multiBasisDeriv_monomial_zmod]
      have hprod0 : (∏ m : Fin n,
          ((fun f : ZMod p → ZMod p ↦ fun t ↦ f (t + 1) - f t)^[(i₀ m).val]
            (fun t : ZMod p ↦ t ^ (i m).val)) ((0 : Fin n → ZMod p) m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k)
          (iterDeriv_single_pow_zmod_lt (i₀ k).val (i k).val hk 0)
      rw [hprod0, mul_zero]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

private theorem prod_factorial_ne_zero (i₀ : Fin n → Fin p) :
    (∏ k : Fin n, (Nat.factorial (i₀ k).val : ZMod p)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k _
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle : p ≤ (i₀ k).val := (hp.out.dvd_factorial).mp hdvd
  have := (i₀ k).isLt
  omega

private theorem reduced_poly_repr_and_degree (g : (Fin n → ZMod p) → ZMod p) :
    ∃! c : (Fin n → Fin p) → ZMod p,
      ∀ x : Fin n → ZMod p, g x = ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val := by
  have huniq : ∀ c : (Fin n → Fin p) → ZMod p,
      (∀ x : Fin n → ZMod p, ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val = 0) →
      ∀ i, c i = 0 := by
    intro c hzero
    by_contra hne
    push Not at hne
    let S : Finset (Fin n → Fin p) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hSne : S.Nonempty := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    rcases Finset.exists_max_image S (fun i ↦ ∑ k : Fin n, (i k).val) hSne with ⟨i₀, hi₀S, hmax⟩
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    have hD0 : multiBasisDeriv (fun k ↦ (i₀ k).val)
        (fun x ↦ ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val) 0 = 0 := by
      have hfun : (fun x : Fin n → ZMod p ↦
          ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val) = 0 := funext hzero
      rw [hfun]
      rcases multiBasisDeriv_eq_iterDeriv (p := p) (n := n) (fun k ↦ (i₀ k).val)
        (0 : (Fin n → ZMod p) → ZMod p) with ⟨h, hh⟩
      rw [hh, iterDeriv_zero_fun, Pi.zero_apply]
    rw [multiBasisDeriv_reduced_poly_max c i₀
      (fun i hi ↦ hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))] at hD0
    exact absurd (mul_eq_zero.mp hD0) (by simp [hci₀, prod_factorial_ne_zero i₀])
  let Φ : ((Fin n → Fin p) → ZMod p) →ₗ[ZMod p] ((Fin n → ZMod p) → ZMod p) :=
    { toFun := fun c x ↦ ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h12
    have hdiff : ∀ x, Φ (c₁ - c₂) x = 0 := by
      intro x
      have := congrFun h12 x
      simpa [Φ, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using this
    exact sub_eq_zero.mp (funext (huniq (c₁ - c₂) hdiff))
  have hcard : Fintype.card ((Fin n → Fin p) → ZMod p) =
      Fintype.card ((Fin n → ZMod p) → ZMod p) := by simp [ZMod.card]
  have hΦ_surj : Function.Surjective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩ |>.2
  rcases hΦ_surj g with ⟨c, hc⟩
  refine ⟨c, fun x ↦ (congrFun hc x).symm, ?_⟩
  intro c' hc'
  apply hΦ_inj
  ext x
  rw [hc, hc' x]
  rfl

private theorem reduced_poly_coeff_eq_zero_of_gt_degree {d : ℕ}
    (c : (Fin n → Fin p) → ZMod p)
    (hdeg : IsNonclassicalPoly d
      (fun x ↦ ZMod.toAddCircle (∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val))) :
    ∀ i : Fin n → Fin p, d < ∑ k : Fin n, (i k).val → c i = 0 := by
  by_contra hne
  push Not at hne
  let S : Finset (Fin n → Fin p) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rcases Finset.exists_max_image S (fun i ↦ ∑ k : Fin n, (i k).val) hSne with ⟨i₀, hi₀S, hmax⟩
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hi₀_gt : d < ∑ k : Fin n, (i₀ k).val := by
    rcases hne with ⟨i, hid, hi⟩
    exact lt_of_lt_of_le hid (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  let f : (Fin n → ZMod p) → ZMod p :=
    fun x ↦ ∑ i : Fin n → Fin p, c i * ∏ k : Fin n, (x k) ^ (i k).val
  have hD0 : ZMod.toAddCircle (multiBasisDeriv (fun k ↦ (i₀ k).val) f 0) = 0 := by
    rcases multiBasisDeriv_eq_iterDeriv (p := p) (n := n) (fun k ↦ (i₀ k).val) f with ⟨h, hh⟩
    rw [hh]
    have hmap : ZMod.toAddCircle (iterDeriv h f 0) = iterDeriv h (ZMod.toAddCircle ∘ f) 0 :=
      (iterDeriv_map (ZMod.toAddCircle (N := p)) h f 0).symm
    rw [hmap]
    have hdeg' : IsNonclassicalPoly ((∑ k : Fin n, (i₀ k).val) - 1) (ZMod.toAddCircle ∘ f) :=
      isNonclassicalPoly_mono (by omega) hdeg
    have hlen : (∑ k : Fin n, (i₀ k).val) - 1 + 1 = ∑ k : Fin n, (i₀ k).val := by omega
    have hres := (isNonclassicalPoly_iff _ _).mp hdeg' (h ∘ finCongr hlen) 0
    have hcast : ∀ {u v : ℕ} (huv : u = v) (g : Fin v → Fin n → ZMod p),
        iterDeriv (g ∘ finCongr huv) (ZMod.toAddCircle ∘ f) 0 =
          iterDeriv g (ZMod.toAddCircle ∘ f) 0 := by
      intro u v huv g; subst huv; rfl
    rwa [hcast] at hres
  have hDf0 : multiBasisDeriv (fun k ↦ (i₀ k).val) f 0 = 0 := ZMod.toAddCircle_eq_zero.mp hD0
  rw [multiBasisDeriv_reduced_poly_max c i₀
    (fun i hi ↦ hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))] at hDf0
  exact absurd (mul_eq_zero.mp hDf0) (by simp [hci₀, prod_factorial_ne_zero i₀])

/-- Proposition 3.7 (`prop:global_nonclassical_poly`, Tao–Ziegler 2012):
`P : 𝔽_p^n → 𝕋` is a nonclassical polynomial of degree at most `d` if and only if it has a
global monomial representation
`P(x) = α + ∑_{0 < |i| ≤ d - j(p - 1)} c_{i, j} |x₁|^{i₁} ⋯ |xₙ|^{iₙ} / p^{j+1}`
with `α ∈ 𝕋` and `c_{i, j} ∈ {0, …, p - 1}`. -/
theorem global_nonclassical_poly_iff (d : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsNonclassicalPoly d P ↔
      ∃ (α : UnitAddCircle) (c : (Fin n → Fin p) → ℕ → Fin p),
        (∀ i j, ((∑ k : Fin n, (i k).val) = 0 ∨ d < (∑ k : Fin n, (i k).val) + j * (p - 1)) →
          c i j = 0) ∧
        ∀ x : Fin n → ZMod p,
          P x = α + ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
            (c i j).val • nonclassicalMonomial p n i j x := by
  constructor
  · intro hP
    induction d using Nat.strong_induction_on generalizing P with
    | ind d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨P 0, fun _ _ ↦ ⟨0, hp.out.pos⟩, fun _ _ _ ↦ rfl, fun x ↦ ?_⟩
        simp [(isNonclassicalPoly_zero_iff P).mp hP x 0]
      · have hp_ge2 : 2 ≤ p := hp.out.two_le
        have hdlt : d - (p - 1) < d := by omega
        have hpP : IsNonclassicalPoly (d - (p - 1)) (p • P) := isNonclassicalPoly_p_nsmul hP
        rcases ih (d - (p - 1)) hdlt (p • P) hpP with ⟨β, c', hc'_supp, hc'_eq⟩
        let P₁ : (Fin n → ZMod p) → UnitAddCircle :=
          fun x ↦ ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d - (p - 1) + 1),
            (c' i j).val • nonclassicalMonomial p n i (j + 1) x
        have hP₁_deg : IsNonclassicalPoly d P₁ := by
          have hsum_fn : P₁ = ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d - (p - 1) + 1),
              ((c' i j).val • nonclassicalMonomial p n i (j + 1)) := by
            ext x; simp [P₁]
          rw [hsum_fn]
          refine isNonclassicalPoly_sum Finset.univ fun i _ ↦
            isNonclassicalPoly_sum _ fun j _ ↦ ?_
          by_cases hcz : c' i j = 0
          · have h0 : (c' i j).val = 0 := by rw [hcz]; rfl
            rw [h0, zero_smul]
            exact isNonclassicalPoly_zero_fun d
          · have hbound : ¬ ((∑ k : Fin n, (i k).val) = 0 ∨
                d - (p - 1) < (∑ k : Fin n, (i k).val) + j * (p - 1)) :=
              fun h ↦ hcz (hc'_supp i j h)
            push Not at hbound
            have hle : (∑ k : Fin n, (i k).val) + (j + 1) * (p - 1) ≤ d := by
              have : (j + 1) * (p - 1) = j * (p - 1) + (p - 1) := by ring
              omega
            exact isNonclassicalPoly_nsmul _
              (isNonclassicalPoly_mono hle (isNonclassicalPoly_nonclassicalMonomial i (j + 1)))
        have hp_sub : ∀ x, p • (P x - P₁ x) = β := by
          intro x
          rw [smul_sub]
          have hpP₁ : p • P₁ x =
              ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d - (p - 1) + 1),
                (c' i j).val • nonclassicalMonomial p n i j x := by
            simp only [P₁, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_comm, p_nsmul_nonclassicalMonomial_succ]
          have hpx : p • P x = β + p • P₁ x := by
            have := hc'_eq x
            simpa [hpP₁] using this
          rw [hpx, add_sub_cancel_right]
        let α : UnitAddCircle := P 0 - P₁ 0
        let P₀ : (Fin n → ZMod p) → UnitAddCircle := fun x ↦ (P x - P₁ x) - α
        have hP₀_deg : IsNonclassicalPoly d P₀ :=
          isNonclassicalPoly_sub (isNonclassicalPoly_sub hP hP₁_deg) (isNonclassicalPoly_const d α)
        have hP₀_p : ∀ x, p • P₀ x = 0 := fun x ↦ by simp only [P₀, α, smul_sub, hp_sub, sub_self]
        choose g hg using fun x ↦ exists_toAddCircle_of_nsmul_eq_zero (p := p) (hP₀_p x)
        rcases (reduced_poly_repr_and_degree g).exists with ⟨c₀, hc₀⟩
        have hc₀_zero : c₀ (fun _ ↦ ⟨0, hp.out.pos⟩) = 0 := by
          have hg0 : g 0 = 0 := by
            apply ZMod.toAddCircle_eq_zero.mp
            rw [hg 0]; simp [P₀, α]
          have h0 := hc₀ 0
          rw [hg0] at h0
          have hsum0 :
              ∑ i : Fin n → Fin p, c₀ i * ∏ k : Fin n, ((0 : Fin n → ZMod p) k) ^ (i k).val =
              c₀ (fun _ ↦ ⟨0, hp.out.pos⟩) := by
            rw [Finset.sum_eq_single (fun _ : Fin n ↦ (⟨0, hp.out.pos⟩ : Fin p))]
            · simp
            · intro i _ hi
              have hex : ∃ k : Fin n, (i k).val ≠ 0 := by
                by_contra hall; push Not at hall
                exact hi (funext fun k ↦ Fin.ext (hall k))
              rcases hex with ⟨k, hk⟩
              have hprod0 : (∏ m : Fin n, ((0 : Fin n → ZMod p) m) ^ (i m).val) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk])
              rw [hprod0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum0] at h0
          exact h0.symm
        have hP₀_eq : P₀ = fun x ↦
            ZMod.toAddCircle (∑ i : Fin n → Fin p, c₀ i * ∏ k : Fin n, (x k) ^ (i k).val) := by
          ext x; rw [← hg x, hc₀ x]
        have hc₀_deg : ∀ i : Fin n → Fin p, d < ∑ k : Fin n, (i k).val → c₀ i = 0 :=
          reduced_poly_coeff_eq_zero_of_gt_degree c₀ (hP₀_eq ▸ hP₀_deg)
        let c : (Fin n → Fin p) → ℕ → Fin p := fun i j ↦
          match j with
          | 0 => ⟨(c₀ i).val, ZMod.val_lt _⟩
          | j' + 1 => c' i j'
        refine ⟨α, c, ?_, ?_⟩
        · intro i j hij
          cases j with
          | zero =>
            rcases hij with hsum0 | hgt
            · have hi0 : i = fun _ ↦ ⟨0, hp.out.pos⟩ := by
                ext k
                exact Nat.eq_zero_of_le_zero (le_trans (Finset.single_le_sum
                  (f := fun m : Fin n ↦ (i m).val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
                  (le_of_eq hsum0))
              subst hi0
              apply Fin.ext
              change (c₀ (fun _ ↦ ⟨0, hp.out.pos⟩)).val = 0
              rw [hc₀_zero, ZMod.val_zero]
            · simp only [zero_mul, add_zero] at hgt
              apply Fin.ext
              change (c₀ i).val = 0
              rw [hc₀_deg i hgt, ZMod.val_zero]
          | succ j' =>
            apply hc'_supp i j'
            by_cases hsum0 : ∑ k : Fin n, (i k).val = 0
            · exact Or.inl hsum0
            · right
              rcases hij with h0 | hgt
              · exact absurd h0 hsum0
              · have : (j' + 1) * (p - 1) = j' * (p - 1) + (p - 1) := by ring
                omega
        · intro x
          have hP_split : P x = α + P₀ x + P₁ x := by simp only [P₀, α]; abel
          rw [hP_split, add_assoc]
          congr 1
          have hP₀_mono : P₀ x =
              ∑ i : Fin n → Fin p, (c i 0).val • nonclassicalMonomial p n i 0 x := by
            rw [hP₀_eq]
            dsimp only
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [c, nonclassicalMonomial_apply, zero_add, pow_one,
              ← QuotientAddGroup.mk_nsmul]
            have hval_prod :
                (c₀ i * ∏ k : Fin n, (x k) ^ (i k).val : ZMod p) =
                  (((c₀ i).val * ∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ZMod p) := by
              push_cast; simp
            rw [hval_prod, ZMod.toAddCircle_natCast]
            congr 1
            rw [nsmul_eq_mul]
            push_cast
            ring
          have hP₁_mono : P₁ x =
              ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range d,
                (c i (j + 1)).val • nonclassicalMonomial p n i (j + 1) x := by
            dsimp only [P₁]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hle_rng : d - (p - 1) + 1 ≤ d := by omega
            refine Finset.sum_subset (Finset.range_mono hle_rng) fun j hj hnot ↦ ?_
            rw [Finset.mem_range] at hj hnot
            have hc0 : c' i j = 0 := by
              apply hc'_supp i j
              by_cases hsum0 : ∑ k : Fin n, (i k).val = 0
              · exact Or.inl hsum0
              · right
                have hj_ge : d - (p - 1) + 1 ≤ j := by omega
                have h1p : 1 ≤ p - 1 := by omega
                have := Nat.mul_le_mul_left j h1p
                omega
            have h0 : (c i (j + 1)).val = 0 := by
              change (c' i j).val = 0; rw [hc0]; rfl
            rw [h0, zero_smul]
          rw [hP₀_mono, hP₁_mono, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_range_succ', add_comm]
  · rintro ⟨α, c, hc_supp, hP⟩
    have hfun : P = (fun _ ↦ α) + ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
        ((c i j).val • nonclassicalMonomial p n i j) := by
      ext x; simpa using hP x
    rw [hfun]
    refine isNonclassicalPoly_add (isNonclassicalPoly_const d α)
      (isNonclassicalPoly_sum Finset.univ fun i _ ↦
        isNonclassicalPoly_sum _ fun j _ ↦ ?_)
    by_cases hcz : c i j = 0
    · have h0 : (c i j).val = 0 := by rw [hcz]; rfl
      rw [h0, zero_smul]
      exact isNonclassicalPoly_zero_fun d
    · have hbound : ¬ ((∑ k : Fin n, (i k).val) = 0 ∨
          d < (∑ k : Fin n, (i k).val) + j * (p - 1)) :=
        fun h ↦ hcz (hc_supp i j h)
      push Not at hbound
      exact isNonclassicalPoly_nsmul _
        (isNonclassicalPoly_mono hbound.2 (isNonclassicalPoly_nonclassicalMonomial i j))

/-- Uniqueness part of Proposition 3.7 (`prop:global_nonclassical_poly`, Tao–Ziegler 2012):
the constant term `α ∈ 𝕋` and all coefficients `c_{i, j} ∈ {0, …, p - 1}` in the global
representation of a nonclassical polynomial of degree at most `d` are unique. -/
theorem global_nonclassical_poly_unique (d : ℕ)
    (α₁ α₂ : UnitAddCircle) (c₁ c₂ : (Fin n → Fin p) → ℕ → Fin p)
    (h₁ : ∀ i j, ((∑ k : Fin n, (i k).val) = 0 ∨ d < (∑ k : Fin n, (i k).val) + j * (p - 1)) →
      c₁ i j = 0)
    (h₂ : ∀ i j, ((∑ k : Fin n, (i k).val) = 0 ∨ d < (∑ k : Fin n, (i k).val) + j * (p - 1)) →
      c₂ i j = 0)
    (heq : ∀ x : Fin n → ZMod p,
      α₁ + ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
        (c₁ i j).val • nonclassicalMonomial p n i j x =
      α₂ + ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
        (c₂ i j).val • nonclassicalMonomial p n i j x) :
    α₁ = α₂ ∧ ∀ i j, j ≤ d → c₁ i j = c₂ i j := by
  have hzero_mono : ∀ (i : Fin n → Fin p) (j : ℕ), 0 < ∑ k : Fin n, (i k).val →
      nonclassicalMonomial p n i j 0 = 0 := by
    intro i j hi
    have hex : ∃ k : Fin n, (i k).val ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ k : Fin n, (i k).val = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
      omega
    rcases hex with ⟨k, hk⟩
    rw [nonclassicalMonomial_apply]
    have hprod0 : (∏ m : Fin n, (((0 : Fin n → ZMod p) m).val) ^ (i m).val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk])
    rw [hprod0]
    simp
  have hα : α₁ = α₂ := by
    have h0 := heq 0
    have hsum0 : ∀ c : (Fin n → Fin p) → ℕ → Fin p,
        (∀ i j, (∑ k : Fin n, (i k).val) = 0 ∨ d < (∑ k : Fin n, (i k).val) + j * (p - 1) →
          c i j = 0) →
        ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
          (c i j).val • nonclassicalMonomial p n i j 0 = 0 := by
      intro c hc
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : ∑ k : Fin n, (i k).val = 0
      · have h0' : (c i j).val = 0 := by rw [hc i j (Or.inl hi)]; rfl
        rw [h0', zero_smul]
      · rw [hzero_mono i j (Nat.pos_of_ne_zero hi), smul_zero]
    rw [hsum0 c₁ h₁, hsum0 c₂ h₂, add_zero, add_zero] at h0
    exact h0
  refine ⟨hα, ?_⟩
  subst hα
  have hsum_eq : ∀ x : Fin n → ZMod p,
      ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
        (((c₁ i j).val : ℤ) - ((c₂ i j).val : ℤ)) • nonclassicalMonomial p n i j x = 0 := by
    intro x
    have hx := add_left_cancel (heq x)
    have hsub := sub_eq_zero.mpr hx
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [← Finset.sum_sub_distrib, sub_smul, natCast_zsmul] using hsub
  have hdesc : ∀ t : ℕ, t ≤ d →
      (∀ j, d - t < j → j ≤ d → ∀ i, c₁ i j = c₂ i j) →
      ∀ i, c₁ i (d - t) = c₂ i (d - t) := by
    intro t ht hprev
    set J : ℕ := d - t
    have hpow_mono : ∀ (i : Fin n → Fin p) (j : ℕ) (x : Fin n → ZMod p),
        j < J → (p ^ J) • nonclassicalMonomial p n i j x = 0 := by
      intro i j x hj
      have hdecomp : J = (J - (j + 1)) + (j + 1) := by omega
      rw [hdecomp, pow_add, mul_nsmul, smul_comm]
      have hkill : ∀ m, (p ^ (m + 1)) • nonclassicalMonomial p n i m x = 0 := by
        intro m
        induction m with
        | zero => simpa using p_nsmul_nonclassicalMonomial_zero i x
        | succ m ihm =>
          rw [pow_succ, mul_nsmul, smul_comm, p_nsmul_nonclassicalMonomial_succ, ihm]
      rw [hkill j, smul_zero]
    have hpow_eq : ∀ (i : Fin n → Fin p) (x : Fin n → ZMod p),
        (p ^ J) • nonclassicalMonomial p n i J x = nonclassicalMonomial p n i 0 x := by
      intro i x
      induction J with
      | zero => simp
      | succ m ihm => rw [pow_succ, mul_nsmul, smul_comm, p_nsmul_nonclassicalMonomial_succ, ihm]
    have hzeroJ : ∀ x : Fin n → ZMod p,
        ∑ i : Fin n → Fin p,
          (((c₁ i J).val : ZMod p) - ((c₂ i J).val : ZMod p)) *
            ∏ k : Fin n, (x k) ^ (i k).val = 0 := by
      intro x
      apply ZMod.toAddCircle_eq_zero.mp
      have hmul := congrArg (fun z : UnitAddCircle ↦ (p ^ J) • z) (hsum_eq x)
      rw [smul_zero, Finset.smul_sum] at hmul
      have hsimp : ∑ i : Fin n → Fin p,
          (p ^ J) • ∑ j ∈ Finset.range (d + 1),
            (((c₁ i j).val : ℤ) - ((c₂ i j).val : ℤ)) • nonclassicalMonomial p n i j x =
          ZMod.toAddCircle (∑ i : Fin n → Fin p,
            (((c₁ i J).val : ZMod p) - ((c₂ i J).val : ZMod p)) *
              ∏ k : Fin n, (x k) ^ (i k).val) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum, Finset.sum_eq_single J]
        · rw [smul_comm, hpow_eq, nonclassicalMonomial_apply, ← QuotientAddGroup.mk_zsmul]
          have hzmod :
              ((((c₁ i J).val : ZMod p) - ((c₂ i J).val : ZMod p)) *
                ∏ k : Fin n, (x k) ^ (i k).val) =
              ((((((c₁ i J).val : ℤ) - ((c₂ i J).val : ℤ)) *
                ((∏ k : Fin n, (x k).val ^ (i k).val : ℕ) : ℤ)) : ℤ) : ZMod p) := by
            push_cast; simp
          rw [hzmod, ZMod.toAddCircle_intCast]
          congr 1
          rw [zsmul_eq_mul]
          push_cast
          ring
        · intro j hj hjJ
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rcases lt_or_gt_of_ne hjJ with hlt | hgt
          · rw [smul_comm, hpow_mono i j x hlt, smul_zero]
          · rw [hprev j hgt hj_le i, sub_self, zero_smul, smul_zero]
        · intro hJ; exact absurd (Finset.mem_range.mpr (by omega)) hJ
      rwa [hsimp] at hmul
    have huniq_res := (reduced_poly_repr_and_degree (p := p) (n := n) 0).unique
      (y₁ := fun i ↦ ((c₁ i J).val : ZMod p) - ((c₂ i J).val : ZMod p))
      (y₂ := 0) (fun x ↦ (hzeroJ x).symm) (fun _ ↦ by simp)
    intro i
    have hi := congrFun huniq_res i
    simp only [Pi.zero_apply, sub_eq_zero] at hi
    have hv1 : ((c₁ i J).val : ZMod p).val = (c₁ i J).val :=
      ZMod.val_natCast_of_lt (c₁ i J).isLt
    have hv2 : ((c₂ i J).val : ZMod p).val = (c₂ i J).val :=
      ZMod.val_natCast_of_lt (c₂ i J).isLt
    exact Fin.ext (by rw [← hv1, ← hv2, hi])
  have hall : ∀ t ≤ d, ∀ j, d - t ≤ j → j ≤ d → ∀ i, c₁ i j = c₂ i j := by
    intro t ht
    induction t with
    | zero =>
      intro j hj1 hj2 i
      have hj : j = d - 0 := by omega
      rw [hj]
      exact hdesc 0 (Nat.zero_le d) (fun _ h1 h2 ↦ by omega) i
    | succ t ih =>
      intro j hj1 hj2 i
      by_cases hjd : j = d - (t + 1)
      · rw [hjd]
        exact hdesc (t + 1) ht (fun j' h1 h2 ↦ ih (by omega) j' (by omega) h2) i
      · exact ih (by omega) j (by omega) hj2 i
  intro i j hj
  exact hall d le_rfl j (by omega) hj i

/-- Depth / torsion bound (Section 3.2): if `P : 𝔽_p^n → 𝕋` is a nonclassical polynomial of
degree at most `d`, then `P(x) - P(0)` lies in the cyclic subgroup
`(1 / p^{k + 1}) ℤ / ℤ` where `k = (d - 1) / (p - 1)`. -/
theorem nonclassicalPoly_sub_zero_mem_torsion {d : ℕ}
    {P : (Fin n → ZMod p) → UnitAddCircle} (hP : IsNonclassicalPoly d P) :
    ∀ x : Fin n → ZMod p,
      ∃ a : ZMod (p ^ ((d - 1) / (p - 1) + 1)), ZMod.toAddCircle a = P x - P 0 := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  rcases (global_nonclassical_poly_iff d P).mp hP with ⟨α, c, hc_supp, hPeq⟩
  have hP0 : P 0 = α := by
    rw [hPeq 0]
    suffices h0 : ∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1),
        (c i j).val • nonclassicalMonomial p n i j 0 = 0 by rw [h0, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : ∑ k : Fin n, (i k).val = 0
    · have hcz : (c i j).val = 0 := by rw [hc_supp i j (Or.inl hi)]; rfl
      rw [hcz, zero_smul]
    · have hex : ∃ k : Fin n, (i k).val ≠ 0 := by
        by_contra hall; push Not at hall
        exact hi (Finset.sum_eq_zero fun k _ ↦ hall k)
      rcases hex with ⟨k, hk⟩
      have hprod0 : (∏ m : Fin n, (((0 : Fin n → ZMod p) m).val) ^ (i m).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk])
      rw [nonclassicalMonomial_apply, hprod0]
      simp
  set K : ℕ := (d - 1) / (p - 1)
  have hK_bound : ∀ i j, c i j ≠ 0 → j ≤ K := by
    intro i j hcz
    have hnot : ¬ ((∑ k : Fin n, (i k).val) = 0 ∨
        d < (∑ k : Fin n, (i k).val) + j * (p - 1)) := fun h ↦ hcz (hc_supp i j h)
    push Not at hnot
    have hj_mul : j * (p - 1) ≤ d - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr hj_mul
  intro x
  rw [hPeq x, hP0, add_sub_cancel_left]
  have hterm : ∀ i j,
      ∃ a : ZMod (p ^ (K + 1)),
        ZMod.toAddCircle a = (c i j).val • nonclassicalMonomial p n i j x := by
    intro i j
    by_cases hcz : c i j = 0
    · refine ⟨0, ?_⟩
      have h0 : (c i j).val = 0 := by rw [hcz]; rfl
      rw [h0, zero_smul, map_zero]
    · have hjK : j ≤ K := hK_bound i j hcz
      refine ⟨(((c i j).val * (∏ k : Fin n, (x k).val ^ (i k).val) * p ^ (K - j) : ℕ) :
        ZMod (p ^ (K + 1))), ?_⟩
      rw [ZMod.toAddCircle_natCast, nonclassicalMonomial_apply, ← QuotientAddGroup.mk_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hpow : (p : ℝ) ^ (K + 1) = (p : ℝ) ^ (j + 1) * (p : ℝ) ^ (K - j) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [hpow]
      field_simp [hp0]
  choose a ha using hterm
  refine ⟨∑ i : Fin n → Fin p, ∑ j ∈ Finset.range (d + 1), a i j, ?_⟩
  simp only [map_sum, ha]

end GlobalRepresentation

end Papers.arxiv_2107_10551

end
