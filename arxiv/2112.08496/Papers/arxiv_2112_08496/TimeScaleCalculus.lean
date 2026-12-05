module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.BellOrthogonality
public import Papers.arxiv_2112_08496.TimeScaleFunctions

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Time-Scale Differential Calculus: Faà di Bruno and Inverse-Function Derivatives

This module establishes the higher-order chain rule and inverse-function derivative identities
underlying the time-scale transformation framework:

1. **Lemma 2 (`\label{lemma:2}`, `\eqref{eq:lem:2-1}`) — Faà di Bruno with partial Bell
   polynomials**:
   `Papers.arxiv_2112_08496.sum_orderedFinpartition_filter_eq_incompleteBellPoly` and
   `Papers.arxiv_2112_08496.iteratedDerivWithin_comp_bellPoly` bridge Mathlib's ordered-partition
   Faà di Bruno formula to `Combinatorics.incompleteBellPoly`.
2. **Lemma 3 (`\label{lemma:inv}`, `\eqref{eq:lem:inv-1}`) — Inverse-function higher derivatives**:
   `Papers.arxiv_2112_08496.iteratedDerivWithin_inv_eq_invDerivCoeff`,
   `Papers.arxiv_2112_08496.iteratedDerivWithin_timeScalePair_inv`, and
   `Papers.arxiv_2112_08496.iteratedDerivWithin_timeScalePair_forward` prove
   $s_2^{(k)} = r_k[s_1]$ and specialize it to mutual-inverse `TimeScalePair` maps $\mu$ and
   $\kappa$.

## Source correspondence

Formalizes Section IV (`\label{lemma:2}`, `\eqref{eq:lem:2-1}`,
`\eqref{eq:lem:inv-1}`) of `root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section II–III errata).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

/-! ### Combinatorial bridge (`OrderedFinpartition` ↔ `incompleteBellPoly`) and Lemma 2 -/

section Lemma2FaaDiBruno

private lemma coeff_sum_poly {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma coeff_zero_prod_add_X {R : Type*} [CommRing R] (k : ℕ) (a b : Fin k → R) :
    (∏ j : Fin k, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff 0 =
      ∏ j : Fin k, a j := by
  have h := map_prod (Polynomial.constantCoeff (R := R))
    (fun j : Fin k ↦ Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) Finset.univ
  simp only [Polynomial.constantCoeff_apply, map_add, map_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_zero, mul_zero, add_zero] at h
  exact h

private lemma coeff_one_mul_of_linear {R : Type*} [CommRing R] (u v : Polynomial R) :
    (u * v).coeff 1 = u.coeff 0 * v.coeff 1 + u.coeff 1 * v.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private lemma coeff_one_prod_add_X {R : Type*} [CommRing R] (k : ℕ) (a b : Fin k → R) :
    (∏ j : Fin k, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff 1 =
      ∑ i : Fin k, b i * ∏ j ∈ Finset.univ.erase i, a j := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, coeff_one_mul_of_linear]
    have hu0 : (Polynomial.C (a 0) + Polynomial.C (b 0) * Polynomial.X).coeff 0 = a 0 := by simp
    have hu1 : (Polynomial.C (a 0) + Polynomial.C (b 0) * Polynomial.X).coeff 1 = b 0 := by simp
    rw [hu0, hu1, coeff_zero_prod_add_X, ih (fun j ↦ a j.succ) (fun j ↦ b j.succ)]
    have hfirst :
        b 0 * ∏ j : Fin k, a j.succ =
          b 0 * ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), a j := by
      congr 1
      refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.succ)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.succ_injective (n := k) h)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      cases y using Fin.cases with
      | zero => simp at hy
      | succ j => exact ⟨j, Finset.mem_univ j, rfl⟩
    have hrest :
        a 0 * ∑ i : Fin k, b i.succ * ∏ j ∈ Finset.univ.erase i, a j.succ =
          ∑ i : Fin k, b i.succ * ∏ j ∈ Finset.univ.erase i.succ, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_left_comm]
      congr 1
      have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.erase i.succ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i.succ) a h0mem]
      congr 1
      refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.succ)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
          Finset.mem_erase.mpr ⟨fun hji ↦ (Finset.mem_erase.mp hj).1
            (Fin.succ_injective (n := k) hji), Finset.mem_univ _⟩⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.succ_injective (n := k) h)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hyi : y ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      cases y using Fin.cases with
      | zero => exact False.elim (hy0 rfl)
      | succ j =>
        exact ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ hyi (congrArg Fin.succ hji),
          Finset.mem_univ _⟩, rfl⟩
    rw [hfirst, hrest, add_comm]

private lemma incompleteBellPoly_succ_succ_eq_sum_Icc
    {R : Type*} [CommRing R] [Algebra ℚ R] (n m N : ℕ) (hN : n + 1 ≤ N) (s : ℕ → R) :
    Combinatorics.incompleteBellPoly (n + 1) (m + 1) s =
      ∑ i ∈ Finset.Icc 1 N,
        ((n.choose (i - 1) : ℕ) : R) * s i *
          Combinatorics.incompleteBellPoly (n + 1 - i) m s := by
  rw [incompleteBellPoly_recurrence]
  have h1 :
      ∑ i ∈ Finset.Icc 1 (n - m + 1),
          ((n.choose (i - 1) : ℕ) : R) * s i *
            Combinatorics.incompleteBellPoly (n + 1 - i) m s =
        ∑ i ∈ Finset.Icc 1 (n + 1),
          ((n.choose (i - 1) : ℕ) : R) * s i *
            Combinatorics.incompleteBellPoly (n + 1 - i) m s := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
    rw [Finset.mem_Icc] at hi hnot
    rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega : n + 1 - i < m), mul_zero]
  rw [h1]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  have hch : n.choose (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hch]

private lemma coeff_zero_incompleteBellPoly_perturbation
    {R : Type*} [CommRing R] [Algebra ℚ R] (a b : ℕ) (x : ℕ → R) :
    (Combinatorics.incompleteBellPoly a b
        (fun m ↦ Polynomial.C (x m) + Polynomial.C (x (m + 1)) * Polynomial.X)).coeff 0 =
      Combinatorics.incompleteBellPoly a b x := by
  have h := Combinatorics.map_incompleteBellPoly (Polynomial.constantCoeff (R := R)) a b
    (fun m ↦ Polynomial.C (x m) + Polynomial.C (x (m + 1)) * Polynomial.X)
  simp only [Polynomial.constantCoeff_apply, map_add, map_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_zero, mul_zero, add_zero] at h
  exact h

private lemma coeff_one_incompleteBellPoly_perturbation
    {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (x : ℕ → R) :
    (Combinatorics.incompleteBellPoly n k
        (fun m ↦ Polynomial.C (x m) + Polynomial.C (x (m + 1)) * Polynomial.X)).coeff 1 =
      Combinatorics.incompleteBellPoly (n + 1) k x -
        if k = 0 then 0 else x 1 * Combinatorics.incompleteBellPoly n (k - 1) x := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rcases k with _ | _ | k
      · simp [Polynomial.coeff_one]
      · simp
      · simp [Combinatorics.incompleteBellPoly_eq_zero_of_lt]
    | succ n =>
      cases k with
      | zero => simp
      | succ k =>
        let xT : ℕ → Polynomial R :=
          fun m ↦ Polynomial.C (x m) + Polynomial.C (x (m + 1)) * Polynomial.X
        rw [incompleteBellPoly_succ_succ_eq_sum_Icc n k (n + 1) le_rfl xT, coeff_sum_poly]
        have hterm : ∀ i ∈ Finset.Icc 1 (n + 1),
            (((n.choose (i - 1) : ℕ) : Polynomial R) * xT i *
                Combinatorics.incompleteBellPoly (n + 1 - i) k xT).coeff 1 =
              ((n.choose (i - 1) : ℕ) : R) * x (i + 1) *
                Combinatorics.incompleteBellPoly (n + 1 - i) k x +
              ((n.choose (i - 1) : ℕ) : R) * x i *
                Combinatorics.incompleteBellPoly (n + 2 - i) k x -
              if k = 0 then 0
              else x 1 * (((n.choose (i - 1) : ℕ) : R) * x i *
                Combinatorics.incompleteBellPoly (n + 1 - i) (k - 1) x) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          have hC : ((n.choose (i - 1) : ℕ) : Polynomial R) =
              Polynomial.C ((n.choose (i - 1) : ℕ) : R) := (map_natCast Polynomial.C _).symm
          rw [hC, mul_assoc, Polynomial.coeff_C_mul, coeff_one_mul_of_linear,
            coeff_zero_incompleteBellPoly_perturbation, ih (n + 1 - i) (by omega) k]
          have hx0 : (xT i).coeff 0 = x i := by simp [xT]
          have hx1 : (xT i).coeff 1 = x (i + 1) := by simp [xT]
          have h2 : n + 2 - i = (n + 1 - i) + 1 := by omega
          rw [hx0, hx1, h2]
          cases k with
          | zero => simp; ring
          | succ k' => simp; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hS1 :
            ∑ i ∈ Finset.Icc 1 (n + 1),
                ((n.choose (i - 1) : ℕ) : R) * x (i + 1) *
                  Combinatorics.incompleteBellPoly (n + 1 - i) k x =
              ∑ j ∈ Finset.Icc 2 (n + 2),
                ((n.choose (j - 2) : ℕ) : R) * x j *
                  Combinatorics.incompleteBellPoly (n + 2 - j) k x := by
          refine Finset.sum_bij (fun i _ ↦ i + 1)
            (fun i hi ↦ have hi' := Finset.mem_Icc.mp hi
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ have hj' := Finset.mem_Icc.mp hj
              ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun i hi ↦ ?_)
          rw [Finset.mem_Icc] at hi
          have h2 : i + 1 - 2 = i - 1 := by omega
          have h3 : n + 2 - (i + 1) = n + 1 - i := by omega
          rw [h2, h3]
        have hS2 :
            ∑ i ∈ Finset.Icc 1 (n + 1),
                ((n.choose (i - 1) : ℕ) : R) * x i *
                  Combinatorics.incompleteBellPoly (n + 2 - i) k x =
              x 1 * Combinatorics.incompleteBellPoly (n + 1) k x +
                ∑ j ∈ Finset.Icc 2 (n + 2),
                  ((n.choose (j - 1) : ℕ) : R) * x j *
                    Combinatorics.incompleteBellPoly (n + 2 - j) k x := by
          have hext :
              ∑ i ∈ Finset.Icc 1 (n + 1),
                  ((n.choose (i - 1) : ℕ) : R) * x i *
                    Combinatorics.incompleteBellPoly (n + 2 - i) k x =
                ∑ i ∈ Finset.Icc 1 (n + 2),
                  ((n.choose (i - 1) : ℕ) : R) * x i *
                    Combinatorics.incompleteBellPoly (n + 2 - i) k x := by
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
            rw [Finset.mem_Icc] at hi hnot
            have hch : n.choose (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hch]
          have hsplit_ico := Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 3)
            (fun i ↦ ((n.choose (i - 1) : ℕ) : R) * x i *
              Combinatorics.incompleteBellPoly (n + 2 - i) k x)
          have hicc1 : Finset.Ico 1 (n + 3) = Finset.Icc 1 (n + 2) := rfl
          have hicc2 : Finset.Ico (1 + 1) (n + 3) = Finset.Icc 2 (n + 2) := rfl
          rw [hicc1, hicc2] at hsplit_ico
          rw [hext, hsplit_ico]
          simp
        have hS12 :
            (∑ i ∈ Finset.Icc 1 (n + 1),
                ((n.choose (i - 1) : ℕ) : R) * x (i + 1) *
                  Combinatorics.incompleteBellPoly (n + 1 - i) k x) +
              (∑ i ∈ Finset.Icc 1 (n + 1),
                ((n.choose (i - 1) : ℕ) : R) * x i *
                  Combinatorics.incompleteBellPoly (n + 2 - i) k x) =
              Combinatorics.incompleteBellPoly (n + 2) (k + 1) x := by
          rw [hS1, hS2, ← add_assoc, add_comm (∑ j ∈ Finset.Icc 2 (n + 2), _), add_assoc,
            ← Finset.sum_add_distrib]
          have hcomb : ∀ j ∈ Finset.Icc 2 (n + 2),
              ((n.choose (j - 2) : ℕ) : R) * x j *
                  Combinatorics.incompleteBellPoly (n + 2 - j) k x +
                ((n.choose (j - 1) : ℕ) : R) * x j *
                  Combinatorics.incompleteBellPoly (n + 2 - j) k x =
                (((n + 1).choose (j - 1) : ℕ) : R) * x j *
                  Combinatorics.incompleteBellPoly (n + 2 - j) k x := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            have hch : n.choose (j - 2) + n.choose (j - 1) = (n + 1).choose (j - 1) := by
              have hj1 : j - 2 + 1 = j - 1 := by omega
              simpa [hj1] using (Nat.choose_succ_succ n (j - 2)).symm
            have hchR : ((n.choose (j - 2) : ℕ) : R) + ((n.choose (j - 1) : ℕ) : R) =
                (((n + 1).choose (j - 1) : ℕ) : R) := by
              rw [← Nat.cast_add, hch]
            linear_combination (x j * Combinatorics.incompleteBellPoly (n + 2 - j) k x) * hchR
          rw [Finset.sum_congr rfl hcomb]
          have hbot :
              x 1 * Combinatorics.incompleteBellPoly (n + 1) k x =
                (((n + 1).choose (1 - 1) : ℕ) : R) * x 1 *
                  Combinatorics.incompleteBellPoly (n + 2 - 1) k x := by
            simp
          have hsplit_ico := Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 3)
            (fun j ↦ (((n + 1).choose (j - 1) : ℕ) : R) * x j *
              Combinatorics.incompleteBellPoly (n + 2 - j) k x)
          have hicc1 : Finset.Ico 1 (n + 3) = Finset.Icc 1 (n + 2) := rfl
          have hicc2 : Finset.Ico (1 + 1) (n + 3) = Finset.Icc 2 (n + 2) := rfl
          rw [hicc1, hicc2] at hsplit_ico
          rw [hbot, ← hsplit_ico,
            incompleteBellPoly_succ_succ_eq_sum_Icc (n + 1) k (n + 2) le_rfl x]
        rw [hS12]
        congr 1
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Finset.mul_sum,
            ← incompleteBellPoly_succ_succ_eq_sum_Icc n k' (n + 1) le_rfl x]

private noncomputable def orderedPartitionBellPoly {R : Type*} [CommRing R]
    (n : ℕ) (x : ℕ → R) : Polynomial R :=
  ∑ c : OrderedFinpartition n,
    Polynomial.C (∏ j : Fin c.length, x (c.partSize j)) * Polynomial.X ^ c.length

private noncomputable def incompleteBellGenPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ℕ → R) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Combinatorics.incompleteBellPoly n k x) * Polynomial.X ^ k

private lemma sum_Icc_one_eq_sum_range_ite {R : Type*} [AddCommMonoid R] (n : ℕ) (g : ℕ → R) :
    (∑ m ∈ Finset.Icc 1 (n + 1), g m) =
      (∑ k ∈ Finset.range (n + 1), if k = 0 then 0 else g k) + g (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), ih,
      Finset.sum_range_succ (fun k ↦ if k = 0 then 0 else g k) (n + 1),
      ite_eq_right (Nat.succ_ne_zero n)]

private lemma sum_orderedFinpartition_succ {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : OrderedFinpartition (n + 1) → M) :
    (∑ c : OrderedFinpartition (n + 1), f c) =
      (∑ c : OrderedFinpartition n, f c.extendLeft) +
      (∑ c : OrderedFinpartition n, ∑ i : Fin c.length, f (c.extendMiddle i)) := by
  rw [← (OrderedFinpartition.extendEquiv n).sum_comp]
  simp only [Fintype.sum_sigma, Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some, Finset.sum_add_distrib]

private lemma orderedPartitionBellPoly_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ℕ → R) :
    orderedPartitionBellPoly n x = incompleteBellGenPoly n x := by
  induction n generalizing R with
  | zero =>
    rw [orderedPartitionBellPoly, Fintype.sum_unique, OrderedFinpartition.default_eq]
    simp [incompleteBellGenPoly]
  | succ n ih =>
    rw [orderedPartitionBellPoly]
    have hsplit :
        (∑ c' : OrderedFinpartition (n + 1),
            Polynomial.C (∏ j : Fin c'.length, x (c'.partSize j)) * Polynomial.X ^ c'.length) =
          (∑ c : OrderedFinpartition n,
              Polynomial.C (∏ j : Fin (c.length + 1), x ((Fin.cons 1 c.partSize : _ → ℕ) j)) *
                Polynomial.X ^ (c.length + 1)) +
            (∑ c : OrderedFinpartition n, ∑ i : Fin c.length,
              Polynomial.C (∏ j : Fin c.length,
                  x (Function.update c.partSize i (c.partSize i + 1) j)) *
                Polynomial.X ^ c.length) := by
      rw [sum_orderedFinpartition_succ]
      simp only [OrderedFinpartition.extendLeft_length, OrderedFinpartition.extendMiddle_length,
        OrderedFinpartition.extendLeft_partSize, OrderedFinpartition.extendMiddle_partSize]
      rfl
    have hnone :
        (∑ c : OrderedFinpartition n,
            Polynomial.C (∏ j : Fin (c.length + 1), x ((Fin.cons 1 c.partSize : _ → ℕ) j)) *
              Polynomial.X ^ (c.length + 1)) =
          (Polynomial.X * Polynomial.C (x 1)) * incompleteBellGenPoly n x := by
      rw [← ih x, orderedPartitionBellPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, pow_succ]
      ring
    let xT : ℕ → Polynomial R :=
      fun m ↦ Polynomial.C (x m) + Polynomial.C (x (m + 1)) * Polynomial.X
    have hsome :
        (∑ c : OrderedFinpartition n, ∑ i : Fin c.length,
            Polynomial.C (∏ j : Fin c.length,
                x (Function.update c.partSize i (c.partSize i + 1) j)) *
              Polynomial.X ^ c.length) =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((Combinatorics.incompleteBellPoly n k xT).coeff 1) *
              Polynomial.X ^ k := by
      have hterm : ∀ c : OrderedFinpartition n,
          (∑ i : Fin c.length,
              Polynomial.C (∏ j : Fin c.length,
                x (Function.update c.partSize i (c.partSize i + 1) j)) *
              Polynomial.X ^ c.length) =
            Polynomial.C ((∏ j : Fin c.length, xT (c.partSize j)).coeff 1) *
              Polynomial.X ^ c.length := by
        intro c
        rw [← Finset.sum_mul, ← map_sum,
          coeff_one_prod_add_X c.length (fun j ↦ x (c.partSize j))
            (fun j ↦ x (c.partSize j + 1))]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j ↦ x (Function.update c.partSize i (c.partSize i + 1) j)) (Finset.mem_univ i),
          Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
      have hcoeff_sum :
          (∑ c : OrderedFinpartition n,
              Polynomial.C ((∏ j : Fin c.length, xT (c.partSize j)).coeff 1) *
                Polynomial.X ^ c.length) =
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((incompleteBellGenPoly n xT).coeff k |>.coeff 1) *
                Polynomial.X ^ k := by
        rw [← ih xT, orderedPartitionBellPoly]
        have hstep :
            (∑ c : OrderedFinpartition n,
                Polynomial.C ((∏ j : Fin c.length, xT (c.partSize j)).coeff 1) *
                  Polynomial.X ^ c.length) =
              ∑ c : OrderedFinpartition n, ∑ k ∈ Finset.range (n + 1),
                Polynomial.C (((Polynomial.C (∏ j : Fin c.length, xT (c.partSize j)) *
                  Polynomial.X ^ c.length).coeff k).coeff 1) *
                  Polynomial.X ^ k := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hmem : c.length ∈ Finset.range (n + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le)
          rw [← Finset.add_sum_erase _ _ hmem]
          have hzero :
              (∑ k ∈ (Finset.range (n + 1)).erase c.length,
                  Polynomial.C (((Polynomial.C (∏ j : Fin c.length, xT (c.partSize j)) *
                    Polynomial.X ^ c.length).coeff k).coeff 1) *
                    Polynomial.X ^ k) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Finset.mem_erase.mp hk).1]
            simp
          rw [hzero, add_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [coeff_sum_poly, map_sum, Finset.sum_mul]
      rw [hcoeff_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [incompleteBellGenPoly, coeff_sum_poly]
      have hsingle :
          (∑ j ∈ Finset.range (n + 1),
              (Polynomial.C (Combinatorics.incompleteBellPoly n j xT) *
                Polynomial.X ^ j).coeff k) =
            Combinatorics.incompleteBellPoly n k xT := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
        have hz :
            (∑ j ∈ (Finset.range (n + 1)).erase k,
                (Polynomial.C (Combinatorics.incompleteBellPoly n j xT) *
                  Polynomial.X ^ j).coeff k) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Finset.mem_erase.mp hj).1.symm]
        rw [hz, add_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      rw [hsingle]
    rw [hsplit, hnone, hsome]
    have hpert :
        (∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((Combinatorics.incompleteBellPoly n k xT).coeff 1) *
              Polynomial.X ^ k) =
          (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) k x) * Polynomial.X ^ k) -
            (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (if k = 0 then 0
                else x 1 * Combinatorics.incompleteBellPoly n (k - 1) x) * Polynomial.X ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_one_incompleteBellPoly_perturbation n k x, map_sub, sub_mul]
    rw [hpert]
    have hsub_eq :
        Polynomial.X * Polynomial.C (x 1) * incompleteBellGenPoly n x =
          (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (if k = 0 then 0
                else x 1 * Combinatorics.incompleteBellPoly n (k - 1) x) * Polynomial.X ^ k) +
            Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) (n + 1) x) *
              Polynomial.X ^ (n + 1) := by
      rw [incompleteBellGenPoly, Finset.mul_sum]
      have hshift :
          (∑ k ∈ Finset.range (n + 1),
              Polynomial.X * Polynomial.C (x 1) *
                (Polynomial.C (Combinatorics.incompleteBellPoly n k x) * Polynomial.X ^ k)) =
            ∑ m ∈ Finset.Icc 1 (n + 1),
              Polynomial.C (x 1 * Combinatorics.incompleteBellPoly n (m - 1) x) *
                Polynomial.X ^ m := by
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_range.mp hk)⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
            by rw [Finset.mem_Icc] at hm; omega⟩)
          (fun k _ ↦ ?_)
        simp only [Nat.add_sub_cancel, map_mul, pow_succ]
        ring
      rw [hshift, sum_Icc_one_eq_sum_range_ite n
        (fun m ↦ Polynomial.C (x 1 * Combinatorics.incompleteBellPoly n (m - 1) x) *
          Polynomial.X ^ m)]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk0
        · simp
        · rfl
      · simp only [Nat.add_sub_cancel, Combinatorics.incompleteBellPoly_self, map_pow,
          ← pow_succ']
    have halg :
        Polynomial.X * Polynomial.C (x 1) * incompleteBellGenPoly n x +
          ((∑ k ∈ Finset.range (n + 1),
              Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) k x) * Polynomial.X ^ k) -
            (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (if k = 0 then 0
                else x 1 * Combinatorics.incompleteBellPoly n (k - 1) x) * Polynomial.X ^ k)) =
          (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) k x) * Polynomial.X ^ k) +
            Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) (n + 1) x) *
              Polynomial.X ^ (n + 1) := by
      rw [hsub_eq]
      abel
    rw [halg]
    exact (Finset.sum_range_succ
      (fun k ↦ Polynomial.C (Combinatorics.incompleteBellPoly (n + 1) k x) * Polynomial.X ^ k)
      (n + 1)).symm

/-- Sum over ordered partitions of `n` into `k` parts equals `Combinatorics.incompleteBellPoly`. -/
theorem sum_orderedFinpartition_filter_eq_incompleteBellPoly
    {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (x : ℕ → R) :
    (∑ c : OrderedFinpartition n with c.length = k,
        ∏ j : Fin c.length, x (c.partSize j)) =
      Combinatorics.incompleteBellPoly n k x := by
  have h := congrArg (fun p : Polynomial R ↦ p.coeff k) (orderedPartitionBellPoly_eq n x)
  rw [orderedPartitionBellPoly, coeff_sum_poly] at h
  simp_rw [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k), ← Finset.sum_filter] at h
  rw [h, incompleteBellGenPoly, coeff_sum_poly]
  by_cases hk : k < n + 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
    have hz :
        (∑ j ∈ (Finset.range (n + 1)).erase k,
            (Polynomial.C (Combinatorics.incompleteBellPoly n j x) * Polynomial.X ^ j).coeff k) =
          0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Finset.mem_erase.mp hj).1.symm]
    rw [hz, add_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · have hlt : n < k := by omega
    rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hlt x]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Lemma 2 (`\label{lemma:2}`, `\eqref{eq:lem:2-1}`, Faà di Bruno's formula):
for sufficiently differentiable functions $s_1 : t \to \mathbb{R}$ and $s_2 : s \to t$ and any
$i \ge 1$,
$$\frac{\mathrm{d}^i}{\mathrm{d}x^i} s_1(s_2(x)) =
  \sum_{j=1}^i s_1^{(j)}(s_2(x)) \,
    B_{i, j}\big(s_2^{(1)}(x), \dots, s_2^{(i - j + 1)}(x)\big).$$ -/
theorem iteratedDerivWithin_comp_bellPoly
    {s₁ s₂ : ℝ → ℝ} {s t : Set ℝ} {x : ℝ} {n : ℕ∞ω} {i : ℕ} (hi_pos : 1 ≤ i)
    (hs₁ : ContDiffWithinAt ℝ n s₁ t (s₂ x)) (hs₂ : ContDiffWithinAt ℝ n s₂ s x)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hst : MapsTo s₂ s t)
    (hi : (i : ℕ∞ω) ≤ n) :
    iteratedDerivWithin i (s₁ ∘ s₂) s x =
      ∑ j ∈ Finset.Icc 1 i,
        iteratedDerivWithin j s₁ t (s₂ x) *
          Combinatorics.incompleteBellPoly i j (derivWithinSeq s₂ s x) := by
  rw [iteratedDerivWithin_comp_eq_sum_orderedFinpartition hs₁ hs₂ ht hs hx hst hi]
  have hpart :
      (∑ c : OrderedFinpartition i,
          iteratedDerivWithin c.length s₁ t (s₂ x) *
            ∏ j, iteratedDerivWithin (c.partSize j) s₂ s x) =
        ∑ j ∈ Finset.Icc 1 i, ∑ c : OrderedFinpartition i with c.length = j,
          iteratedDerivWithin c.length s₁ t (s₂ x) *
            ∏ m, iteratedDerivWithin (c.partSize m) s₂ s x := by
    refine Finset.sum_fiberwise_of_maps_to (fun c _ ↦ ?_) _ |>.symm
    rw [Finset.mem_Icc]
    refine ⟨?_, c.length_le⟩
    obtain ⟨m, _⟩ := c.cover ⟨0, hi_pos⟩
    exact Fin.pos m
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      (∑ c : OrderedFinpartition i with c.length = j,
          iteratedDerivWithin c.length s₁ t (s₂ x) *
            ∏ m, iteratedDerivWithin (c.partSize m) s₂ s x) =
        iteratedDerivWithin j s₁ t (s₂ x) *
          ∑ c : OrderedFinpartition i with c.length = j,
            ∏ m : Fin c.length, derivWithinSeq s₂ s x (c.partSize m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨_, hlen⟩ := Finset.mem_filter.mp hc
    have h1 : iteratedDerivWithin c.length s₁ t (s₂ x) = iteratedDerivWithin j s₁ t (s₂ x) :=
      congrArg (fun k ↦ iteratedDerivWithin k s₁ t (s₂ x)) hlen
    rw [h1]
    rfl
  rw [hcongr, sum_orderedFinpartition_filter_eq_incompleteBellPoly]

end Lemma2FaaDiBruno

/-! ### Lemma 3 (`\label{lemma:inv}`, `\eqref{eq:lem:inv-1}`): inverse-function derivatives -/

section Lemma3Inverse

private lemma iteratedDerivWithin_id_eq_zero {k : ℕ} (hk : 2 ≤ k) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k (id : ℝ → ℝ) I x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  have h1 : EqOn (iteratedDerivWithin 1 (id : ℝ → ℝ) I) (fun _ ↦ 1) I := fun y hy ↦ by
    rw [iteratedDerivWithin_one]
    exact (hasDerivWithinAt_id y I).derivWithin (hI y hy)
  induction m generalizing x with
  | zero =>
    rw [zero_add, iteratedDerivWithin_succ, derivWithin_congr h1 (h1 hx)]
    exact (hasDerivWithinAt_const x I (1 : ℝ)).derivWithin (hI x hx)
  | succ m ih =>
    rw [iteratedDerivWithin_succ (n := m + 2),
      derivWithin_congr (fun y hy ↦ ih hy) (ih hx)]
    exact (hasDerivWithinAt_const x I (0 : ℝ)).derivWithin (hI x hx)

/-- Lemma 3 (`\label{lemma:inv}`, `\eqref{eq:lem:inv-1}`): if $s_1 : I_1 \to I_2$ and
$s_2 : I_2 \to I_1$ satisfy $s_2(s_1(x)) = x$ on $I_1$ and $s_1(s_2(y)) = y$ on $I_2$,
with $s_1 \in C^n(I_1)$, $s_2 \in C^n(I_2)$, and $\dot{s}_1(s_2(y)) \ne 0$, then for every
$1 \le k \le n$ and $y \in I_2$,
$$s_2^{(k)}(y) = r_k\big[s_1\big|_{s_2(y)}\big].$$ -/
theorem iteratedDerivWithin_inv_eq_invDerivCoeff
    {s₁ s₂ : ℝ → ℝ} {I₁ I₂ : Set ℝ} {n : ℕ}
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    (hs₁ : ContDiffOn ℝ n s₁ I₁) (hs₂ : ContDiffOn ℝ n s₂ I₂)
    (hmap₁ : MapsTo s₁ I₁ I₂) (hmap₂ : MapsTo s₂ I₂ I₁)
    (hinv₁ : ∀ x ∈ I₁, s₂ (s₁ x) = x) (hinv₂ : ∀ y ∈ I₂, s₁ (s₂ y) = y)
    {y : ℝ} (hy : y ∈ I₂)
    (hderiv_ne : derivWithin s₁ I₁ (s₂ y) ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      iteratedDerivWithin k s₂ I₂ y = invDerivCoeff k (derivWithinSeq s₁ I₁ (s₂ y)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hkn
    have hseq1 : derivWithinSeq s₁ I₁ (s₂ y) 1 = derivWithin s₁ I₁ (s₂ y) := by
      simp [derivWithinSeq_def]
    have hrec := invDerivCoeff_recurrence (derivWithinSeq s₁ I₁ (s₂ y))
      (by simpa [hseq1] using hderiv_ne)
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [hrec.1, hseq1, iteratedDerivWithin_one]
      have hd₁ : HasDerivWithinAt s₁ (derivWithin s₁ I₁ (s₂ y)) I₁ (s₂ y) :=
        ((hs₁.of_le (by exact_mod_cast hkn)).differentiableOn one_ne_zero (s₂ y)
          (hmap₂ hy)).hasDerivWithinAt
      have hd₂ : HasDerivWithinAt s₂ (derivWithin s₂ I₂ y) I₂ y :=
        ((hs₂.of_le (by exact_mod_cast hkn)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have hcomp := hd₁.comp y hd₂ hmap₂
      have hid : HasDerivWithinAt (s₁ ∘ s₂) 1 I₂ y :=
        (hasDerivWithinAt_id y I₂).congr (fun z hz ↦ hinv₂ z hz) (hinv₂ y hy)
      have hmul : derivWithin s₁ I₁ (s₂ y) * derivWithin s₂ I₂ y = 1 :=
        (hcomp.derivWithin (hI₂ y hy)).symm.trans (hid.derivWithin (hI₂ y hy))
      exact eq_inv_of_mul_eq_one_right hmul
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
      rw [hrec.2 (m + 1) (by omega), hseq1]
      have hx_mem : s₂ y ∈ I₁ := hmap₂ hy
      have hcd₁ : ContDiffWithinAt ℝ (m + 2) s₁ I₁ (s₂ y) :=
        (hs₁.of_le (by exact_mod_cast hkn)) (s₂ y) hx_mem
      have hcd₂ : ContDiffWithinAt ℝ (m + 2) s₂ I₂ (s₁ (s₂ y)) := by
        rw [hinv₂ y hy]
        exact (hs₂.of_le (by exact_mod_cast hkn)) y hy
      have hfaa := iteratedDerivWithin_comp_bellPoly (i := m + 2) (by omega)
        hcd₂ hcd₁ hI₂ hI₁ hx_mem hmap₁ le_rfl
      rw [hinv₂ y hy] at hfaa
      have hzero : iteratedDerivWithin (m + 2) (s₂ ∘ s₁) I₁ (s₂ y) = 0 := by
        rw [iteratedDerivWithin_congr (s := I₁) (f := s₂ ∘ s₁) (g := id)
          (fun z hz ↦ hinv₁ z hz) hx_mem]
        exact iteratedDerivWithin_id_eq_zero (by omega) hI₁ hx_mem
      rw [hzero, Finset.sum_Icc_succ_top (by omega)] at hfaa
      have htop_bell :
          Combinatorics.incompleteBellPoly (m + 2) (m + 2) (derivWithinSeq s₁ I₁ (s₂ y)) =
            (derivWithin s₁ I₁ (s₂ y)) ^ (m + 2) := by
        rw [Combinatorics.incompleteBellPoly_self, hseq1]
      rw [htop_bell] at hfaa
      have hlower :
          (∑ j ∈ Finset.Icc 1 (m + 1),
              iteratedDerivWithin j s₂ I₂ y *
                Combinatorics.incompleteBellPoly (m + 2) j (derivWithinSeq s₁ I₁ (s₂ y))) =
            ∑ j ∈ Finset.Icc 1 (m + 1),
              invDerivCoeff j (derivWithinSeq s₁ I₁ (s₂ y)) *
                Combinatorics.incompleteBellPoly (m + 2) j (derivWithinSeq s₁ I₁ (s₂ y)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [ih j (by omega) hj.1 (by omega)]
      rw [hlower] at hfaa
      have hp_ne : (derivWithin s₁ I₁ (s₂ y)) ^ (m + 2) ≠ 0 := pow_ne_zero _ hderiv_ne
      apply mul_left_cancel₀ hp_ne
      have hinv_pow : derivWithin s₁ I₁ (s₂ y) ^ (m + 2) *
          -(derivWithin s₁ I₁ (s₂ y))⁻¹ ^ (m + 2) = -1 := by
        rw [mul_neg, ← mul_pow, mul_inv_cancel₀ hderiv_ne, one_pow]
      have hrhs :
          derivWithin s₁ I₁ (s₂ y) ^ (m + 1 + 1) *
            (-(derivWithin s₁ I₁ (s₂ y))⁻¹ ^ (m + 1 + 1) *
              ∑ j ∈ Finset.Icc 1 (m + 1),
                invDerivCoeff j (derivWithinSeq s₁ I₁ (s₂ y)) *
                  Combinatorics.incompleteBellPoly (m + 1 + 1) j (derivWithinSeq s₁ I₁ (s₂ y))) =
          -∑ j ∈ Finset.Icc 1 (m + 1),
            invDerivCoeff j (derivWithinSeq s₁ I₁ (s₂ y)) *
              Combinatorics.incompleteBellPoly (m + 2) j (derivWithinSeq s₁ I₁ (s₂ y)) := by
        rw [← mul_assoc, show m + 1 + 1 = m + 2 from rfl, hinv_pow, neg_one_mul]
      rw [hrhs, mul_comm]
      linear_combination -hfaa

/-- Specialization of Lemma 3 to a `TimeScalePair` for forward time-scale
derivatives $\mu^{(k)}(\Delta t) = r_k\big[\kappa\big|_{\mu(\Delta t)}\big]$. -/
theorem iteratedDerivWithin_timeScalePair_inv {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Ici 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      iteratedDerivWithin k pair.μ (Set.Ici 0) Δt =
        invDerivCoeff k (derivWithinSeq pair.κ (Set.Ico 0 τ) (pair.μ Δt)) := by
  intro k hk1 hkn
  have hn : 1 ≤ n := hk1.trans hkn
  have hM := (isClassM_def n τ pair.μ).mp pair.isClassM_μ
  have hK := (isClassK_def n τ pair.κ).mp pair.isClassK_κ
  have hμ_mem : pair.μ Δt ∈ Set.Ico 0 τ := hM.2.2.2.2.1 Δt hΔt
  exact iteratedDerivWithin_inv_eq_invDerivCoeff (uniqueDiffOn_Ico 0 τ) (uniqueDiffOn_Ici 0)
    hK.2.1 hM.2.1 (fun s hs ↦ isClassK_nonneg hn pair.isClassK_κ s hs)
    hM.2.2.2.2.1 pair.μ_comp_κ pair.κ_comp_μ hΔt (hK.2.2.1 (pair.μ Δt) hμ_mem).ne' k hk1 hkn

/-- Specialization of Lemma 3 to a `TimeScalePair` for inverse time-scale
derivatives $\kappa^{(k)}(\Delta s) = r_k\big[\mu\big|_{\kappa(\Delta s)}\big]$. -/
theorem iteratedDerivWithin_timeScalePair_forward {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ)
    {Δs : ℝ} (hΔs : Δs ∈ Set.Ico 0 τ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      iteratedDerivWithin k pair.κ (Set.Ico 0 τ) Δs =
        invDerivCoeff k (derivWithinSeq pair.μ (Set.Ici 0) (pair.κ Δs)) := by
  intro k hk1 hkn
  have hn : 1 ≤ n := hk1.trans hkn
  have hM := (isClassM_def n τ pair.μ).mp pair.isClassM_μ
  have hK := (isClassK_def n τ pair.κ).mp pair.isClassK_κ
  have hκ_mem : pair.κ Δs ∈ Set.Ici (0 : ℝ) := isClassK_nonneg hn pair.isClassK_κ Δs hΔs
  exact iteratedDerivWithin_inv_eq_invDerivCoeff (uniqueDiffOn_Ici 0) (uniqueDiffOn_Ico 0 τ)
    hM.2.1 hK.2.1 hM.2.2.2.2.1 (fun s hs ↦ isClassK_nonneg hn pair.isClassK_κ s hs)
    pair.κ_comp_μ pair.μ_comp_κ hΔs (hM.2.2.1 (pair.κ Δs) hκ_mem).ne' k hk1 hkn

end Lemma3Inverse

end Papers.arxiv_2112_08496

end
