module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Papers.arxiv_2102_00445.PolyominoesRecurrences


/-!
# Section 2 Catalytic Kernel Equation

Truncated $y$-congruence helpers and the cleared-denominator catalytic kernel equation
(Lemma 2.1, `\label{thc1}`) for column-convex polyominoes, proved in Lean with standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid Finset PowerSeries
open scoped PowerSeries


private lemma bivCoeff_ySer_pow (d m j : ℕ) :
    bivCoeff m j (ySer ^ d) = if m = 0 ∧ j = d then 1 else 0 := by
  rw [ySer_def, ← map_pow, bivCoeff_def, coeff_C]; split_ifs with h1 h2 h2
  · rw [h2.2, coeff_X_pow_self]
  · rw [coeff_X_pow, ite_eq_right_iff.mpr fun hjd ↦ absurd ⟨h1, hjd⟩ h2]
  · exact absurd h2.1 h1
  · simp

lemma xSer_ne_zero : (xSer : BivSeries) ≠ 0 := fun h ↦ by
  have hc : bivCoeff 1 0 xSer = 0 := by rw [h, bivCoeff_zero]
  simp [xSer_def, bivCoeff_def] at hc

lemma one_sub_ySer_ne_zero : (1 - ySer : BivSeries) ≠ 0 := fun h ↦ by
  have hc : bivCoeff 0 0 (1 - ySer) = 0 := by rw [h, bivCoeff_zero]
  simp [ySer_def, bivCoeff_def] at hc

private def equivY (k : ℕ) (S₁ S₂ : BivSeries) : Prop :=
  ∀ m j, j ≤ k → bivCoeff m j S₁ = bivCoeff m j S₂
private lemma equivY_rfl {k : ℕ} {S : BivSeries} : equivY k S S := fun _ _ _ ↦ rfl
private lemma equivY_add {k : ℕ} {A₁ A₂ B₁ B₂ : BivSeries}
    (hA : equivY k A₁ A₂) (hB : equivY k B₁ B₂) : equivY k (A₁ + B₁) (A₂ + B₂) :=
  fun m j hj ↦ by rw [bivCoeff_add, bivCoeff_add, hA m j hj, hB m j hj]
private lemma equivY_sub {k : ℕ} {A₁ A₂ B₁ B₂ : BivSeries}
    (hA : equivY k A₁ A₂) (hB : equivY k B₁ B₂) : equivY k (A₁ - B₁) (A₂ - B₂) := fun m j hj ↦ by
  have h1 := hA m j hj; have h2 := hB m j hj
  simp only [bivCoeff_def, map_sub] at h1 h2 ⊢; rw [h1, h2]
private lemma equivY_mul {k : ℕ} {A₁ A₂ B₁ B₂ : BivSeries}
    (hA : equivY k A₁ A₂) (hB : equivY k B₁ B₂) : equivY k (A₁ * B₁) (A₂ * B₂) := fun m j hj ↦ by
  rw [bivCoeff_def, bivCoeff_def, coeff_mul, coeff_mul, map_sum, map_sum]
  refine sum_congr rfl fun p _ ↦ ?_; rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun q hq ↦ ?_; have _ := mem_antidiagonal.mp hq
  have h1 := hA p.1 q.1 (by omega); have h2 := hB p.2 q.2 (by omega)
  rw [bivCoeff_def, bivCoeff_def] at h1 h2; rw [h1, h2]
private lemma equivY_sum {ι : Type*} {k : ℕ} (s : Finset ι) {f g : ι → BivSeries}
    (h : ∀ i ∈ s, equivY k (f i) (g i)) : equivY k (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  fun m j hj ↦ by rw [bivCoeff_sum, bivCoeff_sum]; exact sum_congr rfl fun i hi ↦ h i hi m j hj
private lemma equivY_ySer_pow_mul_graded_zero {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) {k d s : ℕ} (hk : k < d + s) (B : BivSeries) :
    equivY k (ySer ^ d * H s * B) 0 := by
  have hyH : equivY k (ySer ^ d * H s) 0 := fun m j hj ↦ by
    rw [bivCoeff_zero, bivCoeff_def, coeff_mul, map_sum]; refine sum_eq_zero fun p _ ↦ ?_
    rw [coeff_mul]; refine sum_eq_zero fun q hq ↦ ?_; have _ := mem_antidiagonal.mp hq
    rw [← bivCoeff_def, ← bivCoeff_def, bivCoeff_ySer_pow]
    by_cases hqd : q.1 = d
    · rw [hH s p.2 q.2 (by omega), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hqd, zero_mul]
  simpa using equivY_mul hyH equivY_rfl
private lemma equivY_sumFrom {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (a₀ : ℕ) {k N : ℕ} (hkN : k ≤ N) :
    equivY k (sumFrom H a₀) (∑ s ∈ Icc (max 1 a₀) N, H s) := fun m j hj ↦ by
  have h1 := bivCoeff_mul_sumFrom hH 1 a₀ m j; simp only [one_mul] at h1; rw [h1, bivCoeff_sum]
  refine sum_subset (Icc_subset_Icc_right (hj.trans hkN)) fun s hs hns ↦ ?_
  rw [mem_Icc] at hs hns; exact hH s m j (by omega)

/-! ### 2. Finite Polynomial Summation Identities and Catalytic Kernel Equation -/

private lemma sum_Icc_lt_swap {M : Type*} [AddCommMonoid M] (K : ℕ) (F : ℕ → ℕ → M) :
    (∑ a ∈ Icc 1 K, ∑ s ∈ Icc 1 (a - 1), F a s) =
      ∑ s ∈ Icc 1 K, ∑ d ∈ Icc 1 (K - s), F (s + d) s := by
  have h1 : ∀ a ∈ Icc 1 K,
      ∑ s ∈ Icc 1 (a - 1), F a s = ∑ s ∈ Icc 1 K, if s < a then F a s else 0 := fun a ha ↦ by
    have _ := (mem_Icc.mp ha).2; rw [← sum_filter]; congr 1; ext s; simp [mem_Icc]; omega
  rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun s hs ↦ ?_
  have _ := (mem_Icc.mp hs).1; rw [← sum_filter]
  refine sum_bij (fun a _ ↦ a - s) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ _ ↦ ?_)
    (fun d hd ↦ ?_) (fun a ha ↦ ?_)
  · simp only [mem_filter, mem_Icc] at ha ⊢; omega
  · simp only [mem_filter, mem_Icc] at ha₁ ha₂; omega
  · simp only [mem_Icc] at hd
    exact ⟨s + d, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · simp only [mem_filter] at ha; rw [Nat.add_sub_of_le ha.2.le]

private lemma sum_Icc_gt_swap {M : Type*} [AddCommMonoid M] (K δ : ℕ) (hδ : 1 ≤ δ)
    (F : ℕ → ℕ → M) : (∑ a ∈ Icc 1 K, ∑ s ∈ Icc (a + δ) K, F a s) =
      ∑ s ∈ Icc 1 K, ∑ a ∈ Icc 1 (s - δ), F a s := by
  have h1 : ∀ a ∈ Icc 1 K,
      ∑ s ∈ Icc (a + δ) K, F a s = ∑ s ∈ Icc 1 K, if a + δ ≤ s then F a s else 0 :=
    fun _ _ ↦ by rw [← sum_filter]; congr 1; ext s; simp [mem_Icc]; omega
  rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun s hs ↦ ?_
  have _ := (mem_Icc.mp hs).2; rw [← sum_filter]; congr 1; ext a; simp [mem_Icc]; omega

private lemma one_sub_mul_sum_Icc_pred_pow {R : Type*} [CommRing R] (v : R) :
    ∀ M : ℕ, (1 - v) * (∑ a ∈ Icc 1 M, v ^ (a - 1)) = 1 - v ^ M
  | 0 => by simp
  | M + 1 => by
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), mul_add,
      one_sub_mul_sum_Icc_pred_pow v M, Nat.add_sub_cancel]; ring

private lemma one_sub_mul_sum_Icc_pow {R : Type*} [CommRing R] (v : R) (M : ℕ) :
    (1 - v) * (∑ d ∈ Icc 1 M, v ^ d) = v - v ^ (M + 1) := by
  have h : ∑ d ∈ Icc 1 M, v ^ d = v * ∑ d ∈ Icc 1 M, v ^ (d - 1) := by
    rw [mul_sum]; exact sum_congr rfl fun d hd ↦ by
      rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hd).1]
  rw [h, ← mul_left_comm, one_sub_mul_sum_Icc_pred_pow]; ring

private lemma one_sub_sq_mul_sum_sub_pow {R : Type*} [CommRing R] (v : R) :
    ∀ n : ℕ, (1 - v) ^ 2 * (∑ a ∈ Icc 1 (n - 1), ((n - a : ℕ) : R) * v ^ (a - 1)) =
      (n : R) * (1 - v) - 1 + v ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.add_sub_cancel]
    have hsplit : ∑ a ∈ Icc 1 n, ((n + 1 - a : ℕ) : R) * v ^ (a - 1) =
        (∑ a ∈ Icc 1 (n - 1), ((n - a : ℕ) : R) * v ^ (a - 1)) + ∑ a ∈ Icc 1 n, v ^ (a - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
        conv_lhs => rw [← hn1, sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hn1]
        conv_rhs => arg 2; rw [← hn1, sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hn1]
        simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
        rw [← add_assoc, ← sum_add_distrib]
        refine congrArg (· + v ^ (n - 1)) (sum_congr rfl fun a ha ↦ ?_)
        have _ := (mem_Icc.mp ha).2
        rw [show n + 1 - a = n - a + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    rw [hsplit, mul_add, one_sub_sq_mul_sum_sub_pow v n, sq (1 - v), mul_assoc,
      one_sub_mul_sum_Icc_pred_pow, Nat.cast_add, Nat.cast_one]; ring

private lemma one_sub_sq_mul_sum_pred_pow {R : Type*} [CommRing R] (v : R) :
    ∀ M : ℕ, 1 ≤ M → (1 - v) ^ 2 * (∑ d ∈ Icc 1 M, ((d - 1 : ℕ) : R) * v ^ d) =
      v ^ 2 - (M : R) * v ^ (M + 1) + ((M - 1 : ℕ) : R) * v ^ (M + 2)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | M + 2, _ => by
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 2), mul_add,
      one_sub_sq_mul_sum_pred_pow v (M + 1) (by omega), Nat.add_sub_cancel]; push_cast; ring

/-- Factor `(c y u (u - 1) - y u^2 - c u + 2 y u + c - 1)` in the catalytic kernel for
column-convex polyominoes. -/
noncomputable def sec2KernelFactor (c u : BivSeries) : BivSeries :=
  c * ySer * u * (u - 1) - ySer * u ^ 2 - c * u + 2 * ySer * u + c - 1
lemma sec2KernelFactor_def (c u : BivSeries) : sec2KernelFactor c u =
    c * ySer * u * (u - 1) - ySer * u ^ 2 - c * u + 2 * ySer * u + c - 1 := by rfl

/-- Cleared-denominator catalytic kernel `(1 - u)^2 (1 - y u)^2 - K_q(u) K_p(u) x` in
`BivSeries`. -/
noncomputable def sec2KernelCleared (u : BivSeries) : BivSeries :=
  (1 - u) ^ 2 * (1 - ySer * u) ^ 2 - sec2KernelFactor qSer u * sec2KernelFactor pSer u * xSer
lemma sec2KernelCleared_def (u : BivSeries) : sec2KernelCleared u =
    (1 - u) ^ 2 * (1 - ySer * u) ^ 2 -
      sec2KernelFactor qSer u * sec2KernelFactor pSer u * xSer := by rfl

private lemma kernel_poly_ring_id {R : Type*} [CommRing R] (X₀ P₀ Q₀ y u E_u E_1 D_1 : R) :
    (1 - y) * (((1 - u) ^ 2 * (1 - y * u) ^ 2 -
        (Q₀ * y * u * (u - 1) - y * u ^ 2 - Q₀ * u + 2 * y * u + Q₀ - 1) *
          (P₀ * y * u * (u - 1) - y * u ^ 2 - P₀ * u + 2 * y * u + P₀ - 1) * X₀) * E_u) -
      (1 - y) * (X₀ * y * (1 - u) ^ 2 * (1 - y * u) + X₀ * (1 - y * u) *
        (2 * y * u * (1 - u) + (P₀ + Q₀) * (1 - u) * (1 - y * u) - (1 - y * u)) * E_1 +
        X₀ * (1 - u) * (1 - y * u) ^ 2 * D_1) =
    (1 - u) ^ 2 * (1 - y * u) ^ 2 * ((1 - y) * E_u) -
      (((1 - y) * X₀ - 2 * X₀ * E_1) * (1 - u) ^ 2 * (1 - y * u) * y +
        (1 - y) * X₀ * (1 - u) ^ 2 * ((y * u) ^ 2 * E_u) +
        ((1 - y) * (P₀ + Q₀) + 2 * y) * X₀ * (1 - u) ^ 2 * (1 - y * u) * (y * u * E_u) +
        ((1 - y) * P₀ * Q₀ + 2 * y) * X₀ * (1 - u) ^ 2 * (1 - y * u) ^ 2 * E_u +
        (2 * y + (1 - y) * (P₀ + Q₀)) * X₀ * (1 - u) * (1 - y * u) ^ 2 * (E_1 - E_u) +
        (1 - y) * X₀ * (1 - y * u) ^ 2 * ((1 - u) * D_1 - E_1 + E_u)) := by ring

private lemma graded_one_sub_y_rec {X₀ P₀ Q₀ : BivSeries} {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0)
    (hrec : ∀ {a : ℕ}, 1 ≤ a → H a = X₀ * ySer ^ a + ∑ s ∈ Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + P₀ + Q₀) * X₀ * ySer ^ (a - s) * H s +
      P₀ * Q₀ * X₀ * H a +
      2 * ∑ s ∈ Icc 2 a, X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s +
      X₀ * (2 * (∑ j ∈ Icc 1 (a - 1), ySer ^ j) + P₀ + Q₀) * sumFrom H (a + 1) +
      X₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2))
    {a : ℕ} (ha : 1 ≤ a) :
    (1 - ySer) * H a = ((1 - ySer) * X₀ - 2 * X₀ * sumFrom H 1) * ySer ^ a +
      (1 - ySer) * X₀ *
        ∑ s ∈ Icc 1 (a - 1), ((a - 1 - s : ℕ) : BivSeries) * ySer ^ (a - s) * H s +
      ((1 - ySer) * (P₀ + Q₀) + 2 * ySer) * X₀ * ∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s +
      ((1 - ySer) * P₀ * Q₀ + 2 * ySer) * X₀ * H a +
      (2 * ySer + (1 - ySer) * (P₀ + Q₀)) * X₀ * sumFrom H (a + 1) +
      (1 - ySer) * X₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2) := by
  have ht4 : (1 - ySer) * (2 * ∑ s ∈ Icc 2 a,
        X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) =
      2 * ySer * X₀ * (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) +
      2 * ySer * X₀ * H a - 2 * X₀ * ySer ^ a * (∑ s ∈ Icc 1 a, H s) := by
    have hgeom : ∀ s ∈ Icc 2 a,
        (1 - ySer) * (X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) =
          X₀ * (ySer ^ (a + 1 - s) - ySer ^ a) * H s := fun s hs ↦ by
      obtain ⟨_, _⟩ := mem_Icc.mp hs
      linear_combination X₀ * H s * one_sub_ySer_mul_sum_Icc (u := a + 1 - s) (a := a)
        (by omega) (by omega)
    have hpad : ∑ s ∈ Icc 2 a, X₀ * (ySer ^ (a + 1 - s) - ySer ^ a) * H s =
        ∑ s ∈ Icc 1 a, X₀ * (ySer ^ (a + 1 - s) - ySer ^ a) * H s :=
      sum_subset (Icc_subset_Icc_left (by omega : 1 ≤ 2)) fun s hs hns ↦ by
        rw [mem_Icc] at hs hns; rw [show s = 1 by omega]; simp
    have hsplit : ∑ s ∈ Icc 1 a, X₀ * (ySer ^ (a + 1 - s) - ySer ^ a) * H s =
        ySer * X₀ * (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) +
        ySer * X₀ * H a - X₀ * ySer ^ a * (∑ s ∈ Icc 1 a, H s) := by
      have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
      have htop : ∑ s ∈ Icc 1 a, X₀ * ySer ^ (a + 1 - s) * H s =
          (∑ s ∈ Icc 1 (a - 1), X₀ * ySer ^ (a + 1 - s) * H s) +
            X₀ * ySer ^ (a + 1 - a) * H a := by
        conv_lhs => rw [← ha1, sum_Icc_succ_top (by omega : 1 ≤ a - 1 + 1), ha1]
      have hinner : ∑ s ∈ Icc 1 (a - 1), X₀ * ySer ^ (a + 1 - s) * H s =
          ySer * X₀ * ∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s := by
        rw [mul_sum]; refine sum_congr rfl fun s hs ↦ ?_
        have _ := (mem_Icc.mp hs).2; rw [show a + 1 - s = (a - s) + 1 by omega, pow_succ]; ring
      rw [show (∑ s ∈ Icc 1 a, X₀ * (ySer ^ (a + 1 - s) - ySer ^ a) * H s) =
          (∑ s ∈ Icc 1 a, X₀ * ySer ^ (a + 1 - s) * H s) - X₀ * ySer ^ a * ∑ s ∈ Icc 1 a, H s by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
      rw [htop, Nat.add_sub_cancel_left, pow_one, hinner]; ring
    rw [show (1 - ySer) * (2 * ∑ s ∈ Icc 2 a,
          X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) =
        2 * ∑ s ∈ Icc 2 a, (1 - ySer) * (X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) by
      rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    rw [sum_congr rfl hgeom, hpad, hsplit]; ring
  have ht5 : (1 - ySer) * (X₀ * (2 * (∑ j ∈ Icc 1 (a - 1), ySer ^ j) + P₀ + Q₀) *
        sumFrom H (a + 1)) = (2 * ySer + (1 - ySer) * (P₀ + Q₀)) * X₀ * sumFrom H (a + 1) -
        2 * X₀ * ySer ^ a * sumFrom H (a + 1) := by
    have hg1 := one_sub_ySer_mul_sum_Icc (u := 1) (a := a) le_rfl ha; rw [pow_one] at hg1
    linear_combination 2 * X₀ * sumFrom H (a + 1) * hg1
  have ht2 : (1 - ySer) * (∑ s ∈ Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + P₀ + Q₀) * X₀ * ySer ^ (a - s) * H s) =
      (1 - ySer) * X₀ * (∑ s ∈ Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * ySer ^ (a - s) * H s) +
      (1 - ySer) * (P₀ + Q₀) * X₀ * (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hpart := sum_Icc_add_sumFrom hH a
  have hLHS : (1 - ySer) * H a = (1 - ySer) * (X₀ * ySer ^ a) + (1 - ySer) * (∑ s ∈ Icc 1 (a - 1),
      (((a - 1 - s : ℕ) : BivSeries) + P₀ + Q₀) * X₀ * ySer ^ (a - s) * H s) +
      (1 - ySer) * (P₀ * Q₀ * X₀ * H a) +
      (1 - ySer) * (2 * ∑ s ∈ Icc 2 a, X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) +
      (1 - ySer) * (X₀ * (2 * (∑ j ∈ Icc 1 (a - 1), ySer ^ j) + P₀ + Q₀) * sumFrom H (a + 1)) +
      (1 - ySer) * (X₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2)) := by
    conv_lhs => rw [hrec ha]
    ring
  rw [hLHS, ht2, ht4, ht5]; linear_combination -2 * X₀ * ySer ^ a * hpart

lemma sumFrom_one_eq_evalU_one {H : ℕ → BivSeries} : sumFrom H 1 = evalU H 1 :=
  bivSeries_ext fun m k ↦ by
    rw [sumFrom_def, evalU_def, max_self, bivCoeff_mk, bivCoeff_mk]
    exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]

private lemma graded_sum_1 (u : BivSeries) (k : ℕ) :
    equivY k ((1 - ySer * u) * ∑ a ∈ Icc 1 (k + 1), ySer ^ a * u ^ (a - 1)) ySer := by
  have h1 : ∑ a ∈ Icc 1 (k + 1), ySer ^ a * u ^ (a - 1) =
      ySer * ∑ a ∈ Icc 1 (k + 1), (ySer * u) ^ (a - 1) := by
    rw [mul_sum]; exact sum_congr rfl fun a ha ↦ by
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (mem_Icc.mp ha).1]
  rw [h1, ← mul_left_comm, one_sub_mul_sum_Icc_pred_pow, mul_pow, mul_sub, mul_one, ← mul_assoc,
    ← pow_succ']
  have hH0 : ∀ s m j, j < s → bivCoeff m j (if s = 0 then (1 : BivSeries) else 0) = 0 :=
    fun s m j _ ↦ by split_ifs with hs <;> [omega; exact bivCoeff_zero m j]
  have h0 : equivY k (ySer ^ (k + 2) * u ^ (k + 1)) 0 := by
    simpa using equivY_ySer_pow_mul_graded_zero hH0 (k := k) (d := k + 2) (s := 0) (by omega)
      (u ^ (k + 1))
  simpa using equivY_sub equivY_rfl h0

private lemma graded_sum_2 {H : ℕ → BivSeries} (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0)
    (u : BivSeries) (k : ℕ) :
    equivY k ((1 - ySer * u) ^ 2 * ∑ a ∈ Icc 1 (k + 1), (∑ s ∈ Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * ySer ^ (a - s) * H s) * u ^ (a - 1))
      ((ySer * u) ^ 2 * ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1)) := by
  have hswap : (∑ a ∈ Icc 1 (k + 1), (∑ s ∈ Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * ySer ^ (a - s) * H s) * u ^ (a - 1)) =
      ∑ s ∈ Icc 1 (k + 1), (∑ d ∈ Icc 1 (k + 1 - s), ((d - 1 : ℕ) : BivSeries) * (ySer * u) ^ d) *
        (H s * u ^ (s - 1)) := by
    simp only [sum_mul]; rw [sum_Icc_lt_swap (k + 1)]
    refine sum_congr rfl fun s hs ↦ sum_congr rfl fun d _ ↦ ?_; have _ := (mem_Icc.mp hs).1
    rw [show s + d - 1 - s = d - 1 by omega, show s + d - s = d by omega,
      show s + d - 1 = d + (s - 1) by omega, pow_add, mul_pow]; ring
  rw [hswap, mul_sum, mul_sum]; refine equivY_sum (Icc 1 (k + 1)) fun s hs ↦ ?_
  have hb : ∀ (c : BivSeries) (e : ℕ), k < e + s →
      equivY k (c * (ySer * u) ^ e * (H s * u ^ (s - 1))) 0 := fun c e he ↦ by
    rw [mul_pow, show c * (ySer ^ e * u ^ e) * (H s * u ^ (s - 1)) =
        ySer ^ e * H s * (c * u ^ e * u ^ (s - 1)) by ring]
    exact equivY_ySer_pow_mul_graded_zero hH he _
  rcases eq_or_lt_of_le (mem_Icc.mp hs).2 with rfl | hlt
  · simp only [tsub_self, Icc_eq_empty (by omega : ¬1 ≤ 0), sum_empty, mul_zero, zero_mul]
    exact fun m j hj ↦ ((by simpa using hb 1 2 (by omega) m j hj) : bivCoeff m j _ = 0).symm
  · rw [← mul_assoc, one_sub_sq_mul_sum_pred_pow (ySer * u) (k + 1 - s) (by omega),
      add_mul, sub_mul]
    simpa using equivY_add (equivY_sub equivY_rfl (hb _ _ (by omega))) (hb _ _ (by omega))

private lemma graded_sum_3 {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (u : BivSeries) (k : ℕ) :
    equivY k ((1 - ySer * u) * ∑ a ∈ Icc 1 (k + 1),
        (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) * u ^ (a - 1))
      (ySer * u * ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1)) := by
  have hswap : (∑ a ∈ Icc 1 (k + 1), (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) * u ^ (a - 1)) =
      ∑ s ∈ Icc 1 (k + 1), (∑ d ∈ Icc 1 (k + 1 - s), (ySer * u) ^ d) * (H s * u ^ (s - 1)) := by
    simp only [sum_mul]; rw [sum_Icc_lt_swap (k + 1)]
    refine sum_congr rfl fun s hs ↦ sum_congr rfl fun d _ ↦ ?_; have _ := (mem_Icc.mp hs).1
    rw [show s + d - s = d by omega, show s + d - 1 = d + (s - 1) by omega, pow_add, mul_pow]
    ring
  rw [hswap, mul_sum, mul_sum]; refine equivY_sum (Icc 1 (k + 1)) fun s hs ↦ ?_
  have _ := (mem_Icc.mp hs).2; rw [← mul_assoc, one_sub_mul_sum_Icc_pow, sub_mul]
  have hb : equivY k ((ySer * u) ^ (k + 1 - s + 1) * (H s * u ^ (s - 1))) 0 := by
    rw [mul_pow, show ySer ^ (k + 1 - s + 1) * u ^ (k + 1 - s + 1) * (H s * u ^ (s - 1)) =
        ySer ^ (k + 1 - s + 1) * H s * (u ^ (k + 1 - s + 1) * u ^ (s - 1)) by ring]
    exact equivY_ySer_pow_mul_graded_zero hH (by omega) _
  simpa using equivY_sub equivY_rfl hb

private lemma graded_sum_4 {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (u : BivSeries) (k : ℕ) :
    equivY k ((1 - u) * ∑ a ∈ Icc 1 (k + 1), sumFrom H (a + 1) * u ^ (a - 1))
      ((∑ s ∈ Icc 1 (k + 1), H s) - ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1)) := by
  have htrunc := equivY_sum (Icc 1 (k + 1))
    (f := fun a ↦ sumFrom H (a + 1) * u ^ (a - 1))
    (g := fun a ↦ (∑ s ∈ Icc (a + 1) (k + 1), H s) * u ^ (a - 1)) fun a _ ↦
    equivY_mul (Nat.max_eq_right (Nat.le_add_left 1 a) ▸
      equivY_sumFrom hH (a + 1) (Nat.le_succ k)) (equivY_rfl (S := u ^ (a - 1)))
  have hident : (1 - u) * (∑ a ∈ Icc 1 (k + 1), (∑ s ∈ Icc (a + 1) (k + 1), H s) * u ^ (a - 1)) =
      (∑ s ∈ Icc 1 (k + 1), H s) - ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1) := by
    simp only [sum_mul]; rw [sum_Icc_gt_swap (k + 1) 1 le_rfl, mul_sum]
    rw [sum_congr rfl fun s _ ↦ by
      rw [← mul_sum, ← mul_left_comm, one_sub_mul_sum_Icc_pred_pow, mul_sub, mul_one],
      sum_sub_distrib]
  exact hident ▸ equivY_mul equivY_rfl htrunc

private lemma graded_sum_5 {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (u : BivSeries) (k : ℕ) :
    equivY k ((1 - u) ^ 2 * ∑ a ∈ Icc 1 (k + 1),
        sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2) * u ^ (a - 1))
      ((1 - u) * (∑ s ∈ Icc 1 (k + 1), ((s - 1 : ℕ) : BivSeries) * H s) -
        (∑ s ∈ Icc 1 (k + 1), H s) + ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1)) := by
  have htrunc : equivY k (∑ a ∈ Icc 1 (k + 1),
        sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2) * u ^ (a - 1))
      (∑ a ∈ Icc 1 (k + 1),
        (∑ s ∈ Icc (a + 2) (k + 1), ((s - 1 - a : ℕ) : BivSeries) * H s) * u ^ (a - 1)) :=
    equivY_sum (Icc 1 (k + 1)) fun a _ ↦ equivY_mul (Nat.max_eq_right (by omega : 1 ≤ a + 2) ▸
      equivY_sumFrom (H := fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s)
        (fun s _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt hH ((s - 1 - a : ℕ) : BivSeries) hjs)
        (a + 2) (Nat.le_succ k)) equivY_rfl
  have hident : (1 - u) ^ 2 * (∑ a ∈ Icc 1 (k + 1),
        (∑ s ∈ Icc (a + 2) (k + 1), ((s - 1 - a : ℕ) : BivSeries) * H s) * u ^ (a - 1)) =
      (1 - u) * (∑ s ∈ Icc 1 (k + 1), ((s - 1 : ℕ) : BivSeries) * H s) -
        (∑ s ∈ Icc 1 (k + 1), H s) + ∑ s ∈ Icc 1 (k + 1), H s * u ^ (s - 1) := by
    simp only [sum_mul]; rw [sum_Icc_gt_swap (k + 1) 2 (by omega), mul_sum]
    have hterm : ∀ s ∈ Icc 1 (k + 1),
        (1 - u) ^ 2 * (∑ a ∈ Icc 1 (s - 2), ((s - 1 - a : ℕ) : BivSeries) * H s * u ^ (a - 1)) =
          (1 - u) * (((s - 1 : ℕ) : BivSeries) * H s) - H s + H s * u ^ (s - 1) := fun s _ ↦ by
      have hpull : ∑ a ∈ Icc 1 (s - 2), ((s - 1 - a : ℕ) : BivSeries) * H s * u ^ (a - 1) =
          H s * ∑ a ∈ Icc 1 (s - 1 - 1), ((s - 1 - a : ℕ) : BivSeries) * u ^ (a - 1) := by
        rw [mul_sum, show s - 2 = s - 1 - 1 by omega]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, ← mul_left_comm, one_sub_sq_mul_sum_sub_pow (n := s - 1)]; ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  exact hident ▸ equivY_mul equivY_rfl htrunc

theorem graded_kernel_eq {X₀ P₀ Q₀ : BivSeries} {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0)
    (hrec : ∀ {a : ℕ}, 1 ≤ a → H a = X₀ * ySer ^ a + ∑ s ∈ Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + P₀ + Q₀) * X₀ * ySer ^ (a - s) * H s +
      P₀ * Q₀ * X₀ * H a +
      2 * ∑ s ∈ Icc 2 a, X₀ * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * H s +
      X₀ * (2 * (∑ j ∈ Icc 1 (a - 1), ySer ^ j) + P₀ + Q₀) * sumFrom H (a + 1) +
      X₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2)) (u : BivSeries) :
    ((1 - u) ^ 2 * (1 - ySer * u) ^ 2 -
        sec2KernelFactor Q₀ u * sec2KernelFactor P₀ u * X₀) * evalU H u =
      X₀ * ySer * (1 - u) ^ 2 * (1 - ySer * u) + X₀ * (1 - ySer * u) *
        (2 * ySer * u * (1 - u) + (P₀ + Q₀) * (1 - u) * (1 - ySer * u) - (1 - ySer * u)) *
          evalU H 1 + X₀ * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne H := by
  refine mul_left_cancel₀ one_sub_ySer_ne_zero (bivSeries_ext fun m k ↦ ?_)
  let K := k + 1; let E_u := ∑ s ∈ Icc 1 K, H s * u ^ (s - 1)
  let E_1 := ∑ s ∈ Icc 1 K, H s; let D_1 := ∑ s ∈ Icc 1 K, ((s - 1 : ℕ) : BivSeries) * H s
  have hev_u : equivY k (evalU H u) E_u := fun _ _ hj' ↦ by
    rw [coeff_evalU_eq_sum_Icc hH u (hj'.trans (Nat.le_succ k)), bivCoeff_sum]
  have hsF1 : equivY k (sumFrom H 1) E_1 := equivY_sumFrom hH 1 (Nat.le_succ k)
  have hev_1 : equivY k (evalU H 1) E_1 := sumFrom_one_eq_evalU_one ▸ hsF1
  have hev_d : equivY k (derivUAtOne H) D_1 := derivUAtOne_def H ▸
    equivY_sumFrom (fun s _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt hH _ hjs) 1 (Nat.le_succ k)
  have hexpand : (1 - u) ^ 2 * (1 - ySer * u) ^ 2 * ((1 - ySer) * E_u) =
      ((1 - ySer) * X₀ - 2 * X₀ * sumFrom H 1) * (1 - u) ^ 2 * (1 - ySer * u) *
        ((1 - ySer * u) * ∑ a ∈ Icc 1 K, ySer ^ a * u ^ (a - 1)) +
      (1 - ySer) * X₀ * (1 - u) ^ 2 * ((1 - ySer * u) ^ 2 * ∑ a ∈ Icc 1 K,
        (∑ s ∈ Icc 1 (a - 1), ((a - 1 - s : ℕ) : BivSeries) * ySer ^ (a - s) * H s) *
          u ^ (a - 1)) +
      ((1 - ySer) * (P₀ + Q₀) + 2 * ySer) * X₀ * (1 - u) ^ 2 * (1 - ySer * u) *
        ((1 - ySer * u) * ∑ a ∈ Icc 1 K,
          (∑ s ∈ Icc 1 (a - 1), ySer ^ (a - s) * H s) * u ^ (a - 1)) +
      ((1 - ySer) * P₀ * Q₀ + 2 * ySer) * X₀ * (1 - u) ^ 2 * (1 - ySer * u) ^ 2 * E_u +
      (2 * ySer + (1 - ySer) * (P₀ + Q₀)) * X₀ * (1 - u) * (1 - ySer * u) ^ 2 *
        ((1 - u) * ∑ a ∈ Icc 1 K, sumFrom H (a + 1) * u ^ (a - 1)) +
      (1 - ySer) * X₀ * (1 - ySer * u) ^ 2 * ((1 - u) ^ 2 * ∑ a ∈ Icc 1 K,
        sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 2) * u ^ (a - 1)) := by
    have hsum_rec : (1 - ySer) * E_u = ∑ a ∈ Icc 1 K, ((1 - ySer) * H a) * u ^ (a - 1) := by
      dsimp only [E_u]; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_rec, sum_congr rfl fun a ha ↦ by rw [graded_one_sub_y_rec hH hrec (mem_Icc.mp ha).1]]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; dsimp only [E_u]; ring
  let RHS_K := ((1 - ySer) * X₀ - 2 * X₀ * E_1) * (1 - u) ^ 2 * (1 - ySer * u) * ySer +
    (1 - ySer) * X₀ * (1 - u) ^ 2 * ((ySer * u) ^ 2 * E_u) +
    ((1 - ySer) * (P₀ + Q₀) + 2 * ySer) * X₀ * (1 - u) ^ 2 * (1 - ySer * u) * (ySer * u * E_u) +
    ((1 - ySer) * P₀ * Q₀ + 2 * ySer) * X₀ * (1 - u) ^ 2 * (1 - ySer * u) ^ 2 * E_u +
    (2 * ySer + (1 - ySer) * (P₀ + Q₀)) * X₀ * (1 - u) * (1 - ySer * u) ^ 2 * (E_1 - E_u) +
    (1 - ySer) * X₀ * (1 - ySer * u) ^ 2 * ((1 - u) * D_1 - E_1 + E_u)
  have hcomb : equivY k ((1 - u) ^ 2 * (1 - ySer * u) ^ 2 * ((1 - ySer) * E_u)) RHS_K := by
    rw [hexpand]; dsimp only [RHS_K]
    exact equivY_add (equivY_add (equivY_add (equivY_add (equivY_add
      (equivY_mul (equivY_mul (equivY_mul (equivY_sub equivY_rfl
        (equivY_mul equivY_rfl hsF1)) equivY_rfl) equivY_rfl) (graded_sum_1 u k))
      (equivY_mul equivY_rfl (graded_sum_2 hH u k)))
      (equivY_mul equivY_rfl (graded_sum_3 hH u k))) equivY_rfl)
      (equivY_mul equivY_rfl (graded_sum_4 hH u k)))
      (equivY_mul equivY_rfl (graded_sum_5 hH u k))
  let Kpol := (1 - u) ^ 2 * (1 - ySer * u) ^ 2 -
    sec2KernelFactor Q₀ u * sec2KernelFactor P₀ u * X₀
  have hLHS : bivCoeff m k ((1 - ySer) * (Kpol * evalU H u)) =
      bivCoeff m k ((1 - ySer) * (Kpol * E_u)) :=
    (equivY_mul (A₁ := 1 - ySer) equivY_rfl (equivY_mul (A₁ := Kpol) equivY_rfl hev_u)) m k le_rfl
  have hRHS : bivCoeff m k ((1 - ySer) * (X₀ * ySer * (1 - u) ^ 2 * (1 - ySer * u) +
        X₀ * (1 - ySer * u) *
          (2 * ySer * u * (1 - u) + (P₀ + Q₀) * (1 - u) * (1 - ySer * u) - (1 - ySer * u)) * E_1 +
        X₀ * (1 - u) * (1 - ySer * u) ^ 2 * D_1)) =
      bivCoeff m k ((1 - ySer) * (X₀ * ySer * (1 - u) ^ 2 * (1 - ySer * u) + X₀ * (1 - ySer * u) *
          (2 * ySer * u * (1 - u) + (P₀ + Q₀) * (1 - u) * (1 - ySer * u) - (1 - ySer * u)) *
            evalU H 1 + X₀ * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne H)) :=
    (equivY_mul (A₁ := 1 - ySer) equivY_rfl
      (equivY_add (equivY_add equivY_rfl
        (equivY_mul equivY_rfl (fun m' j' hj' ↦ (hev_1 m' j' hj').symm)))
        (equivY_mul equivY_rfl (fun m' j' hj' ↦ (hev_d m' j' hj').symm)))) m k le_rfl
  refine hLHS.trans (Eq.trans ?_ hRHS)
  have hpoly := kernel_poly_ring_id X₀ P₀ Q₀ ySer u E_u E_1 D_1
  simp only [← sec2KernelFactor_def] at hpoly
  have hsub0 : bivCoeff m k
      ((1 - u) ^ 2 * (1 - ySer * u) ^ 2 * ((1 - ySer) * E_u) - RHS_K) = 0 := by
    have h0 := hcomb m k le_rfl; rw [bivCoeff_def, bivCoeff_def] at h0
    rw [bivCoeff_def, map_sub]; exact sub_eq_zero.mpr h0
  change bivCoeff m k (_ - RHS_K) = 0 at hsub0
  rw [← hpoly, bivCoeff_def, map_sub] at hsub0; rw [bivCoeff_def, bivCoeff_def]
  exact sub_eq_zero.mp hsub0

/-- Cleared-denominator catalytic kernel equation for `evalU F_a u` over all `u : BivSeries`. -/
theorem F_evalU_kernel_eq (u : BivSeries) :
    sec2KernelCleared u * evalU F_a u = xSer * ySer * (1 - u) ^ 2 * (1 - ySer * u) +
      xSer * (1 - ySer * u) *
        (2 * ySer * u * (1 - u) + (pSer + qSer) * (1 - u) * (1 - ySer * u) - (1 - ySer * u)) *
          F_series + xSer * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne F_a := by
  have hk := graded_kernel_eq
    (fun s _ _ hjs ↦ F_a_def s ▸ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs)
    (fun ha ↦ F_a_rec ha) u
  rwa [← sec2KernelCleared_def, evalU_F_a_one] at hk


end Papers.arxiv_2102_00445
