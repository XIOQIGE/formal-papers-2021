module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sporadic Representations on $S_n$

Formalization of Section 2.4 of Filmus (2021), proving
`\label{lem:sporadic}` (`lem_sporadic`): any sparse $\{-1, 0, 1\}$-representation of a linear
function on `Equiv.Perm (Fin n)` admits an equivalent bounded-coefficient sparse representation
whose support is avoided by a uniformly random permutation with constant probability $\gamma > 0$.

## Main declarations

- `lem_sporadic`: Section 2.4 sporadic representation lemma, proved under standard Lean axioms.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`, lines 457–559):
  - Section 2.4, `\label{lem:sporadic}`: `lem_sporadic`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Elementary Real and Combinatorial Inequalities -/

section ElementaryBounds

private lemma card_perm_fin (n : ℕ) [inst : Fintype (Equiv.Perm (Fin n))] :
    @Fintype.card (Equiv.Perm (Fin n)) inst = n.factorial := by
  convert Fintype.card_perm (α := Fin n); exact (Fintype.card_fin n).symm

private lemma symProb_eq_card_div_factorial {r : ℕ} (P : Equiv.Perm (Fin r) → Prop)
    [DecidablePred P] :
    symProb P =
      ((@Finset.univ (Equiv.Perm (Fin r)) Equiv.instFintype).filter P).card /
        (r.factorial : ℝ) := by
  have huniv : @Finset.univ (Equiv.Perm (Fin r)) instFintypePerm =
      @Finset.univ (Equiv.Perm (Fin r)) Equiv.instFintype := by ext x; simp
  rw [symProb_eq_card_filter_div, card_perm_fin, huniv]

private lemma descFactorial_mul_factorial {r k : ℕ} (hk : k ≤ r) :
    r.descFactorial k * (r - k).factorial = r.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, mul_assoc, mul_left_comm,
      show (r - k) * (r - (k + 1)).factorial = (r - k).factorial from
        Nat.mul_factorial_pred (by omega), ih (Nat.le_of_succ_le hk)]

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
    Finset.filter_union_filter_not_eq]

private lemma exp_neg_three_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 9 / 10) :
    Real.exp (-3 * x) ≤ 1 - x := by
  have hexp_ge : (10 : ℝ) ≤ Real.exp (27 / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (27 / 10 : ℝ)) (by norm_num) 5
    have hval : (10 : ℝ) ≤ ∑ k ∈ Finset.range 5, (27 / 10 : ℝ) ^ k / (k.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_le : Real.exp (-(27 / 10 : ℝ)) ≤ 1 / 10 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp_ge
  let t : ℝ := (10 / 9 : ℝ) * x
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(27 / 10 : ℝ)))
    (by dsimp [t]; linarith) (by positivity) (by ring : (1 - t) + t = 1)
  rw [show (1 - t) • (0 : ℝ) + t • (-(27 / 10 : ℝ)) = -3 * x by simp only [smul_eq_mul, t]; ring]
    at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have : (1 - t) + t * Real.exp (-(27 / 10 : ℝ)) ≤ (1 - t) + t * (1 / 10) := by gcongr
  have : (1 - t) + t * (1 / 10 : ℝ) = 1 - x := by dsimp [t]; ring
  linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 := hf0 a (Finset.mem_insert_self a s)
    have hfa1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    have hprod := mul_le_mul_of_nonneg_left
      (ih hs0 fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)) (sub_nonneg.mpr hfa1)
    nlinarith

private lemma bonferroni_odd_le (m d : ℕ) :
    ∑ k ∈ Finset.range (2 * d + 2), (-1 : ℝ) ^ k * (m.choose k : ℝ) ≤
      if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have h : ∑ k ∈ Finset.range (2 * d + 2), (-1 : ℝ) ^ k * ((0 : ℕ).choose k : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        cases k with
        | zero => exact absurd rfl hk
        | succ k' => simp [Nat.choose]
      · simp
    linarith
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have halt : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * ((m' + 1).choose k : ℝ) =
        (-1 : ℝ) ^ K * (m'.choose K : ℝ) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
    have h := halt (2 * d + 1)
    rw [show (-1 : ℝ) ^ (2 * d + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at h
    have : (0 : ℝ) ≤ (m'.choose (2 * d + 1) : ℝ) := Nat.cast_nonneg _
    linarith

private lemma exp_neg_sub_le_taylor_even (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - x ^ (2 * d + 1) / ((2 * d + 1).factorial : ℝ) ≤
      ∑ k ∈ Finset.range (2 * d + 2), (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ)) := by
  have hsign : ∀ m : ℕ, ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ m *
      (Real.exp (-y) - ∑ k ∈ Finset.range m, (-y) ^ k / (k.factorial : ℝ)) := by
    intro m; induction m with
    | zero => intro y _; simp [(Real.exp_pos (-y)).le]
    | succ m ih =>
      let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (m + 1) *
        (Real.exp (-y) - ∑ k ∈ Finset.range (m + 1), (-y) ^ k / (k.factorial : ℝ))
      have hg0 : g 0 = 0 := by
        dsimp [g]; rw [neg_zero, Real.exp_zero]
        have hs : ∑ k ∈ Finset.range (m + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
          rw [Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]
        rw [hs, sub_self, mul_zero]
      have hderiv : ∀ y : ℝ, HasDerivAt g ((-1 : ℝ) ^ m *
          (Real.exp (-y) - ∑ k ∈ Finset.range m, (-y) ^ k / (k.factorial : ℝ))) y := fun y ↦ by
        have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
        have hterm : ∀ k ∈ Finset.range (m + 1),
            HasDerivAt (fun z : ℝ ↦ (-z) ^ k / (k.factorial : ℝ))
              (if k = 0 then 0 else -((-y) ^ (k - 1) / ((k - 1).factorial : ℝ))) y := by
          intro k _; cases k with
          | zero =>
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
            exact hasDerivAt_const y (1 : ℝ)
          | succ k' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have h1 : HasDerivAt (fun z : ℝ ↦ (-z) ^ (k' + 1))
                (((k' + 1 : ℕ) : ℝ) * (-y) ^ k' * (-1)) y := by
              simpa [Function.comp_def] using
                (hasDerivAt_pow (k' + 1) (-y)).comp y (hasDerivAt_neg y)
            convert h1.div_const (((k' + 1).factorial : ℕ) : ℝ) using 1
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk1]
        have hsumd := HasDerivAt.fun_sum hterm
        rw [show (∑ k ∈ Finset.range (m + 1),
            if k = 0 then (0 : ℝ) else -((-y) ^ (k - 1) / ((k - 1).factorial : ℝ))) =
            -∑ j ∈ Finset.range m, (-y) ^ j / (j.factorial : ℝ) by
          rw [Finset.sum_range_succ']; simp [Finset.sum_neg_distrib]] at hsumd
        convert (hexp.sub hsumd).const_mul ((-1 : ℝ) ^ (m + 1)) using 1
        rw [pow_succ]; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [(hderiv y).deriv]
          exact ih y (le_of_lt (by simpa [interior_Ici] using hy)))
      intro y hy; have hle := hmono (le_refl (0 : ℝ)) hy hy; rwa [hg0] at hle
  have hodd := hsign (2 * d + 1) x hx
  have hpow : (-1 : ℝ) ^ (2 * d + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at hodd
  have h1 : ∀ k ∈ Finset.range (2 * d + 1),
      (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ)) = (-x) ^ k / (k.factorial : ℝ) := fun k _ ↦ by
    rw [show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [neg_eq_neg_one_mul x, mul_pow], mul_div_assoc]
  have hsum : ∑ k ∈ Finset.range (2 * d + 2), (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ)) =
      (∑ k ∈ Finset.range (2 * d + 1), (-x) ^ k / (k.factorial : ℝ)) -
        x ^ (2 * d + 1) / ((2 * d + 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, hpow]; ring
  linarith

private lemma exists_pow_div_factorial_le (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, (B : ℝ) ^ (2 * d + 1) / ((2 * d + 1).factorial : ℝ) ≤ δ := by
  let m₀ := 2 * B
  let A : ℝ := (B : ℝ) ^ m₀ / (m₀.factorial : ℝ)
  have hstep : ∀ t : ℕ, (B : ℝ) ^ (m₀ + t) / ((m₀ + t).factorial : ℝ) ≤ A * (1 / 2 : ℝ) ^ t := by
    intro t; induction t with
    | zero => simp [A]
    | succ t ih =>
      have hrat : (B : ℝ) / ((m₀ + t + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (by omega : B * 2 ≤ 1 * (m₀ + t + 1))
      have heq : (B : ℝ) ^ (m₀ + (t + 1)) / ((m₀ + (t + 1)).factorial : ℝ) =
          ((B : ℝ) ^ (m₀ + t) / ((m₀ + t).factorial : ℝ)) *
            ((B : ℝ) / ((m₀ + t + 1 : ℕ) : ℝ)) := by
        rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [heq, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hrat (by positivity) (by positivity)
  let t := Nat.ceil (A / δ) + 1
  let d := (m₀ + t) / 2 + 1
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (by omega : m₀ + t ≤ 2 * d + 1)
  refine ⟨d, ?_⟩; rw [hu, add_assoc]
  have h2pow : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (Nat.lt_two_pow_self : t + 1 ≤ 2 ^ t)
  have hpow_le : (1 / 2 : ℝ) ^ (t + u) ≤ 1 / ((t + 1 : ℕ) : ℝ) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right t u)).trans
      ((one_div_pow (2 : ℝ) t).symm ▸ one_div_le_one_div_of_le (by positivity) h2pow)
  have ht_ge : A / δ ≤ ((t + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil (A / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (A / δ) ≤ t + 1))
  have hprod : A * (1 / ((t + 1 : ℕ) : ℝ)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).mp ht_ge; linarith
  exact (hstep (t + u)).trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hprod)

private lemma descFactorial_real_lower {r k : ℕ} (hk : k ≤ r) :
    (r : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / (r : ℝ)) ≤ ((r.descFactorial k : ℕ) : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hprod : ((r.descFactorial k : ℕ) : ℝ) = ∏ s ∈ Finset.range k, ((r : ℝ) - (s : ℝ)) := by
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih (Nat.le_of_succ_le hk),
        Nat.cast_sub (Nat.le_of_succ_le hk), mul_comm]
  rw [hprod, show ∏ s ∈ Finset.range k, ((r : ℝ) - (s : ℝ)) =
      (r : ℝ) ^ k * ∏ s ∈ Finset.range k, (1 - (s : ℝ) / (r : ℝ)) by
    rw [show (r : ℝ) ^ k = ∏ _s ∈ Finset.range k, (r : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by field_simp [hr_pos.ne']]
  have hw := one_sub_sum_le_prod_one_sub (Finset.range k) (fun s ↦ (s : ℝ) / (r : ℝ))
    (fun _ _ ↦ by positivity)
    (fun s hs ↦ (div_le_one hr_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hs).le.trans hk))
  have hsum_le : ∑ s ∈ Finset.range k, (s : ℝ) / (r : ℝ) ≤ (k : ℝ) ^ 2 / (r : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun _ ↦ (k : ℝ)) fun s hs ↦ by
      exact_mod_cast (Finset.mem_range.mp hs).le).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq])) hr_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ElementaryBounds

/-! ### Subset Bijections and Single-Step Erasure Equivalence -/

section SubsetBijections

private def equivEraseEquiv {n : ℕ} {I J : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ I) (hj : j ∈ J) :
    {σ : I ≃ J // (σ ⟨i, hi⟩ : Fin n) = j} ≃ ((I.erase i) ≃ (J.erase j)) where
  toFun := fun ⟨σ, hσ⟩ ↦
    { toFun := fun x ↦ ⟨(σ ⟨x.1, Finset.mem_of_mem_erase x.2⟩ : Fin n), Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.mem_erase.mp x.2).1 <|
          congrArg Subtype.val (σ.injective (Subtype.ext (heq.trans hσ.symm))),
          (σ ⟨x.1, Finset.mem_of_mem_erase x.2⟩).2⟩⟩
      invFun := fun y ↦ ⟨(σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ : Fin n), Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.mem_erase.mp y.2).1 <| by
          have h2 := congrArg (fun z : I ↦ (σ z : Fin n))
            (Subtype.ext heq : σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = ⟨i, hi⟩)
          simpa [hσ] using h2,
          (σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  invFun := fun τ ↦
    ⟨{ toFun := fun x ↦ if hx : x.1 = i then ⟨j, hj⟩
          else ⟨(τ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ : Fin n),
            Finset.mem_of_mem_erase (τ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
       invFun := fun y ↦ if hy : y.1 = j then ⟨i, hi⟩
          else ⟨(τ.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ : Fin n),
            Finset.mem_of_mem_erase (τ.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
       left_inv := fun x ↦ Subtype.ext <| by
          by_cases hx : x.1 = i
          · simp [hx]
          · simp [hx, (Finset.mem_erase.mp (τ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2).1]
       right_inv := fun y ↦ Subtype.ext <| by
          by_cases hy : y.1 = j
          · simp [hy]
          · simp [hy, (Finset.mem_erase.mp (τ.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2).1] },
      by simp⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <| by
    by_cases hx : x.1 = i
    · obtain rfl : x = ⟨i, hi⟩ := Subtype.ext hx; simp [hσ]
    · simp [hx]
  right_inv := fun _ ↦ Equiv.ext fun x ↦ Subtype.ext <| by simp [(Finset.mem_erase.mp x.2).1]

private lemma card_equiv_agree_on {n : ℕ} (s : Finset (Fin n × Fin n)) :
    ∀ (I J : Finset (Fin n)), I.card = J.card →
      ∀ (hsub : ∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J),
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
      (Finset.univ.filter fun σ : I ≃ J ↦
        ∀ p : Fin n × Fin n, ∀ hp : p ∈ s, (σ ⟨p.1, (hsub p hp).1⟩ : Fin n) = p.2).card =
        (I.card - s.card).factorial := by
  induction s using Finset.induction_on with
  | empty =>
    intro I J hcard _ _
    have e : (I ≃ J) ≃ Equiv.Perm (Fin I.card) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq (Fintype.card_coe I))
        (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hcard.symm))
    simp [Fintype.card_congr e, card_perm_fin]
  | @insert a s ha ih =>
    intro I J hcard hsub hcons
    have haI : a.1 ∈ I := (hsub a (Finset.mem_insert_self a s)).1
    have haJ : a.2 ∈ J := (hsub a (Finset.mem_insert_self a s)).2
    have hs_sub : ∀ p ∈ s, p.1 ∈ I.erase a.1 ∧ p.2 ∈ J.erase a.2 := fun p hp ↦ by
      have hpIJ := hsub p (Finset.mem_insert_of_mem hp)
      have hpc := hcons p (Finset.mem_insert_of_mem hp) a (Finset.mem_insert_self a s)
        (fun e ↦ ha (e ▸ hp))
      exact ⟨Finset.mem_erase.mpr ⟨hpc.1, hpIJ.1⟩, Finset.mem_erase.mpr ⟨hpc.2, hpIJ.2⟩⟩
    have hIH := ih (I.erase a.1) (J.erase a.2)
      (by rw [Finset.card_erase_of_mem haI, Finset.card_erase_of_mem haJ, hcard]) hs_sub
      (fun p hp q hq hne ↦
        hcons p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hne)
    rw [Finset.card_insert_of_notMem ha]
    rw [Finset.card_erase_of_mem haI, Nat.sub_sub, add_comm] at hIH
    rw [← hIH]
    let e := equivEraseEquiv haI haJ
    refine Finset.card_bij
      (fun σ hσ ↦ e ⟨σ, (Finset.mem_filter.mp hσ).2 a (Finset.mem_insert_self a s)⟩)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ by
        have h := (Finset.mem_filter.mp hσ).2 p (Finset.mem_insert_of_mem hp)
        simpa [e, equivEraseEquiv] using h⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective heq))
      (fun τ hτ ↦ ⟨(e.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact (e.symm τ).2
        · have hne : p.1 ≠ a.1 := (Finset.mem_erase.mp (hs_sub p hps).1).1
          simpa [e, equivEraseEquiv, hne] using (Finset.mem_filter.mp hτ).2 p hps⟩,
        e.apply_symm_apply τ⟩)

end SubsetBijections

/-! ### Exact Factorial Moments and Stage 2 on `Equiv.Perm (Fin r)` -/

section StageTwo

private def consistentSubsets {r : ℕ} (R : Finset (Fin r × Fin r)) (k : ℕ) :
    Finset (Finset (Fin r × Fin r)) :=
  (R.powersetCard k).filter fun s ↦ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

private def consistentTuples {r : ℕ} (R : Finset (Fin r × Fin r)) (k : ℕ) :
    Finset (Fin k → Fin r × Fin r) :=
  Finset.univ.filter fun v ↦
    (∀ t : Fin k, v t ∈ R) ∧ (Function.Injective fun t ↦ (v t).1) ∧
    (Function.Injective fun t ↦ (v t).2)

private lemma symProb_forall_mem_consistent {r : ℕ} {s : Finset (Fin r × Fin r)}
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    symProb (fun π : Equiv.Perm (Fin r) ↦ ∀ p ∈ s, π p.1 = p.2) =
      1 / ((r.descFactorial s.card : ℕ) : ℝ) := by
  classical
  rw [symProb_eq_card_div_factorial]
  have hagree := card_equiv_agree_on s Finset.univ Finset.univ rfl
    (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hs
  rw [Finset.card_fin] at hagree
  have hcard_eq : ((@Finset.univ (Equiv.Perm (Fin r)) Equiv.instFintype).filter
      fun π : Equiv.Perm (Fin r) ↦ ∀ p ∈ s, π p.1 = p.2).card = (r - s.card).factorial := by
    rw [← hagree]
    let eU : Fin r ≃ (Finset.univ : Finset (Fin r)) :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    let eP := Equiv.equivCongr eU eU
    refine Finset.card_bij (fun π _ ↦ eP π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ by
        simpa [eP, eU] using (Finset.mem_filter.mp hπ).2 p hp⟩)
      (fun _ _ _ _ h ↦ eP.injective h)
      (fun σ hσ ↦ ⟨eP.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ by
        simpa [eP, eU] using (Finset.mem_filter.mp hσ).2 p hp⟩, eP.apply_symm_apply σ⟩)
  rw [hcard_eq]
  have hle : s.card ≤ r := by
    have hinj : Set.InjOn Prod.fst (s : Set (Fin r × Fin r)) := fun p hp q hq heq ↦
      by_contra fun hne ↦ (hs p hp q hq hne).1 heq
    rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_univ _).trans (by simp)
  have hfac : ((r.descFactorial s.card : ℕ) : ℝ) * ((r - s.card).factorial : ℝ) =
      (r.factorial : ℝ) := by exact_mod_cast descFactorial_mul_factorial hle
  have hpos1 : (0 : ℝ) < ((r - s.card).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos2 : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_eq_div_iff hpos2.ne' (by nlinarith : ((r.descFactorial s.card : ℕ) : ℝ) ≠ 0)]; linarith

private lemma symExpect_choose_hits {r : ℕ} (R : Finset (Fin r × Fin r)) (k : ℕ) :
    symExpect (fun π : Equiv.Perm (Fin r) ↦
        ((R.filter fun p ↦ π p.1 = p.2).card.choose k : ℝ)) =
      ((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ) := by
  classical
  have hpt : ∀ π : Equiv.Perm (Fin r),
      ((R.filter fun p ↦ π p.1 = p.2).card.choose k : ℝ) =
        ∑ s ∈ consistentSubsets R k, if (∀ p ∈ s, π p.1 = p.2) then (1 : ℝ) else 0 := fun π ↦ by
    have hset : (R.filter fun p ↦ π p.1 = p.2).powersetCard k =
        (consistentSubsets R k).filter fun s ↦ ∀ p ∈ s, π p.1 = p.2 := by
      ext s; simp only [Finset.mem_powersetCard, Finset.mem_filter, consistentSubsets]
      refine ⟨fun ⟨hsub, hcard⟩ ↦ ?_, fun ⟨⟨⟨hsR, hcard⟩, _⟩, hsπ⟩ ↦
        ⟨fun p hp ↦ Finset.mem_filter.mpr ⟨hsR hp, hsπ p hp⟩, hcard⟩⟩
      have hsR : s ⊆ R := fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).1
      have hsπ : ∀ p ∈ s, π p.1 = p.2 := fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).2
      refine ⟨⟨⟨hsR, hcard⟩, fun p hp q hq hne ↦ ⟨fun h1 ↦ hne ?_, fun h2 ↦ hne ?_⟩⟩, hsπ⟩
      · exact Prod.ext h1 ((hsπ p hp).symm.trans (h1 ▸ hsπ q hq))
      · exact Prod.ext (π.injective ((hsπ p hp).trans (h2.trans (hsπ q hq).symm))) h2
    rw [← Finset.card_powersetCard, hset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hpt]; rw [symExpect_sum]
  have hterm : ∀ s ∈ consistentSubsets R k,
      symExpect (fun π : Equiv.Perm (Fin r) ↦ if (∀ p ∈ s, π p.1 = p.2) then (1 : ℝ) else 0) =
        1 / ((r.descFactorial k : ℕ) : ℝ) := fun s hs ↦ by
    have hmem := Finset.mem_filter.mp hs
    have hprob := symProb_forall_mem_consistent hmem.2
    rw [(Finset.mem_powersetCard.mp hmem.1).2] at hprob
    rw [← hprob, symProb_def]; congr 1; ext π; split_ifs <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma card_consistentTuples_eq_factorial_mul {r : ℕ}
    (R : Finset (Fin r × Fin r)) (k : ℕ) :
    (consistentTuples R k).card = k.factorial * (consistentSubsets R k).card := by
  classical
  have hmaps : ∀ v ∈ consistentTuples R k, Finset.univ.image v ∈ consistentSubsets R k := by
    intro v hv; obtain ⟨_, hvR, hv1, hv2⟩ := Finset.mem_filter.mp hv
    have hvinj : Function.Injective v := fun _ _ heq ↦ hv1 (congrArg Prod.fst heq)
    rw [consistentSubsets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun p hp ↦ ?_, by rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]⟩,
      fun p hp q hq hne ↦ ?_⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp; exact hvR t
    · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hq
      have ht : t₁ ≠ t₂ := fun e ↦ hne (congrArg v e)
      exact ⟨fun e ↦ ht (hv1 e), fun e ↦ ht (hv2 e)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ s ∈ consistentSubsets R k,
      ((consistentTuples R k).filter fun v ↦ Finset.univ.image v = s).card = k.factorial := by
    intro s hs; obtain ⟨hs_pc, hs_cons⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsR, hs_card⟩ := Finset.mem_powersetCard.mp hs_pc
    have eCard : Fintype.card (Fin k ≃ s) = k.factorial := by
      have e : (Fin k ≃ s) ≃ Equiv.Perm (Fin k) := Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs_card))
      rw [Fintype.card_congr e, card_perm_fin]
    rw [← eCard, ← Finset.card_univ]
    refine Finset.card_bij
      (fun v hv ↦ Equiv.ofBijective
        (fun t : Fin k ↦ ⟨v t, by
          have h := (Finset.mem_filter.mp hv).2
          rw [← h]; exact Finset.mem_image_of_mem v (Finset.mem_univ t)⟩)
        ⟨fun _ _ heq ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.1
            (congrArg (fun z : s ↦ z.1.1) heq),
          fun y ↦ by
            have hy : y.1 ∈ Finset.univ.image v := by rw [(Finset.mem_filter.mp hv).2]; exact y.2
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hy
            exact ⟨t, Subtype.ext ht⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ funext fun t ↦ congrArg (fun (e : Fin k ≃ s) ↦ (e t).1) heq)
      (fun e _ ↦ ⟨fun t ↦ (e t).1, by
        rw [Finset.mem_filter, consistentTuples, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun t ↦ hsR (e t).2,
          fun t₁ t₂ h1 ↦ by_contra fun hne ↦
            (hs_cons _ (e t₁).2 _ (e t₂).2 (fun h ↦ hne (e.injective (Subtype.ext h)))).1 h1,
          fun t₁ t₂ h2 ↦ by_contra fun hne ↦
            (hs_cons _ (e t₁).2 _ (e t₂).2 (fun h ↦ hne (e.injective (Subtype.ext h)))).2 h2⟩, ?_⟩
        ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e t).2, fun hp ↦ ⟨e.symm ⟨p, hp⟩, by simp⟩⟩,
        Equiv.ext fun _ ↦ Subtype.ext rfl⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_filter_fst_mem_le {r B : ℕ} (R : Finset (Fin r × Fin r)) (S : Finset (Fin r))
    (hrow : ∀ i : Fin r, (Finset.univ.filter fun j ↦ (i, j) ∈ R).card ≤ B) :
    (R.filter fun p ↦ p.1 ∈ S).card ≤ B * S.card := by
  have hsub : (R.filter fun p ↦ p.1 ∈ S) ⊆
      S.biUnion fun i ↦ (Finset.univ.filter fun j ↦ (i, j) ∈ R).image (i, ·) := fun p hp ↦ by
    obtain ⟨hpR, hpi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨p.1, hpi,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpR⟩, rfl⟩⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
    (Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans (hrow i)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

private lemma prod_le_card_consistentTuples {r B : ℕ} (R : Finset (Fin r × Fin r))
    (hrow : ∀ i : Fin r, (Finset.univ.filter fun j ↦ (i, j) ∈ R).card ≤ B)
    (hcol : ∀ j : Fin r, (Finset.univ.filter fun i ↦ (i, j) ∈ R).card ≤ B) (k : ℕ) :
    ∏ s ∈ Finset.range k, (R.card - 2 * B * s) ≤ (consistentTuples R k).card := by
  classical
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    exact Finset.one_le_card.mpr ⟨Fin.elim0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩⟩
  | succ k ih =>
    rw [Finset.prod_range_succ]
    let proj : (Fin (k + 1) → Fin r × Fin r) → (Fin k → Fin r × Fin r) := fun v t ↦ v t.castSucc
    have hmaps : ∀ v ∈ consistentTuples R (k + 1), proj v ∈ consistentTuples R k := fun v hv ↦ by
      obtain ⟨_, hvR, hv1, hv2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ hvR t.castSucc,
        fun _ _ h ↦ Fin.castSucc_injective k (hv1 h),
        fun _ _ h ↦ Fin.castSucc_injective k (hv2 h)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ w ∈ consistentTuples R k,
        R.card - 2 * B * k ≤ ((consistentTuples R (k + 1)).filter fun v ↦ proj v = w).card := by
      intro w hw; obtain ⟨_, hwR, hw1, hw2⟩ := Finset.mem_filter.mp hw
      let uR := Finset.univ.image fun t : Fin k ↦ (w t).1
      let uC := Finset.univ.image fun t : Fin k ↦ (w t).2
      let bad := R.filter fun p ↦ p.1 ∈ uR ∨ p.2 ∈ uC
      have hbad_le : bad.card ≤ 2 * B * k := by
        have hsub : bad ⊆ (R.filter fun p ↦ p.1 ∈ uR) ∪ (R.filter fun p ↦ p.2 ∈ uC) :=
          fun p hp ↦ by
            obtain ⟨hpR, h | h⟩ := Finset.mem_filter.mp hp
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, h⟩)
        have h1 := (card_filter_fst_mem_le R uR hrow).trans
          (Nat.mul_le_mul_left B (Finset.card_image_le.trans (by rw [Finset.card_fin])))
        have hsub2 : (R.filter fun p ↦ p.2 ∈ uC) ⊆
            uC.biUnion fun j ↦ (Finset.univ.filter fun i ↦ (i, j) ∈ R).image (·, j) :=
          fun p hp ↦ by
            obtain ⟨hpR, hpj⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_biUnion.mpr ⟨p.2, hpj,
              Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpR⟩, rfl⟩⟩
        have h2 := (((Finset.card_le_card hsub2).trans Finset.card_biUnion_le).trans <|
          (Finset.sum_le_sum fun j _ ↦ Finset.card_image_le.trans (hcol j)).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, mul_comm])).trans
          (Nat.mul_le_mul_left B (Finset.card_image_le.trans (by rw [Finset.card_fin])))
        have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have : 2 * B * k = B * k + B * k := by ring
        omega
      have hgood_ge : R.card - 2 * B * k ≤ (R \ bad).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; dsimp [bad] at hbad_le; omega
      have hsnoc_inj : ∀ {coord : Fin r × Fin r → Fin r} {p : Fin r × Fin r},
          Function.Injective (fun t ↦ coord (w t)) →
          coord p ∉ Finset.univ.image (fun t : Fin k ↦ coord (w t)) →
          Function.Injective fun t : Fin (k + 1) ↦
            coord (Fin.snoc (α := fun _ ↦ Fin r × Fin r) w p t) := by
        intro coord p hw hnot t₁ t₂ heq
        refine Fin.lastCases (fun h ↦ Fin.lastCases (fun _ ↦ rfl) (fun t₂' h' ↦ ?_) t₂ h)
          (fun t₁' h ↦ Fin.lastCases (fun h' ↦ ?_) (fun t₂' h' ↦ ?_) t₂ h) t₁ heq
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
          exact absurd (Finset.mem_image.mpr ⟨t₂', Finset.mem_univ _, h'.symm⟩) hnot
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
          exact absurd (Finset.mem_image.mpr ⟨t₁', Finset.mem_univ _, h'⟩) hnot
        · simp only [Fin.snoc_castSucc] at h'; exact congrArg Fin.castSucc (hw h')
      refine hgood_ge.trans (Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc w p) ?_
        (fun _ _ _ _ heq ↦ by simpa using congrFun heq (Fin.last k)))
      intro p hp; obtain ⟨hpR, hpnot⟩ := Finset.mem_sdiff.mp hp
      rw [Finset.mem_coe, Finset.mem_filter, consistentTuples, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, fun t ↦ Fin.lastCases (by simpa using hpR)
        (fun t' ↦ by simpa using hwR t') t,
        hsnoc_inj hw1 fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hpR, Or.inl h⟩),
        hsnoc_inj hw2 fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hpR, Or.inr h⟩)⟩,
        funext fun t ↦ by simp [proj]⟩
    exact (Nat.mul_le_mul_right _ ih).trans <| (by rw [Finset.sum_const, smul_eq_mul] :
      (consistentTuples R k).card * (R.card - 2 * B * k) =
        ∑ _w ∈ consistentTuples R k, (R.card - 2 * B * k)).trans_le (Finset.sum_le_sum hfib)

private lemma stage2_perm (B : ℕ) (hB : 1 ≤ B) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧
      ∀ (r : ℕ) [NeZero r], M ≤ r →
        ∀ (R : Finset (Fin r × Fin r)),
          (∀ i : Fin r, (Finset.univ.filter fun j ↦ (i, j) ∈ R).card ≤ B) →
          (∀ j : Fin r, (Finset.univ.filter fun i ↦ (i, j) ∈ R).card ≤ B) →
          δ ≤ symProb (fun π : Equiv.Perm (Fin r) ↦ ∀ i : Fin r, (i, π i) ∉ R) := by
  let δ : ℝ := Real.exp (-(B : ℝ)) / 3
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨d, hd_bound⟩ := exists_pow_div_factorial_le B hδ_pos
  let K : ℕ := 2 * d + 2
  let M : ℕ := max (max 1 (2 * K ^ 2))
    (max (4 * B * K) (Nat.ceil (12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (2 * (B : ℝ))) + 1))
  refine ⟨δ, M, hδ_pos, le_trans (le_max_left 1 _) (le_max_left _ _), ?_⟩
  intro r _ hrM R hrow hcol
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let X : Equiv.Perm (Fin r) → ℕ := fun π ↦ (R.filter fun p ↦ π p.1 = p.2).card
  rw [show symProb (fun π : Equiv.Perm (Fin r) ↦ ∀ i : Fin r, (i, π i) ∉ R) =
      symProb (fun π : Equiv.Perm (Fin r) ↦ X π = 0) by
    congr 1; ext π; simp only [X, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h p hp hπ ↦ h p.1 (hπ ▸ hp), fun h i hi ↦ h hi rfl⟩]
  by_cases hsmall : 2 * R.card ≤ r
  · have hle : (1 : ℝ) - (R.card : ℝ) / (r : ℝ) ≤
        symProb (fun π : Equiv.Perm (Fin r) ↦ X π = 0) := by
      rw [show (1 : ℝ) - (R.card : ℝ) / (r : ℝ) =
          symExpect (fun π : Equiv.Perm (Fin r) ↦ 1 - cosetSum R π) by
            rw [symExpect_sub, symExpect_const, symExpect_cosetSum], symProb_def]
      refine symExpect_mono fun π ↦ ?_
      rw [cosetSum_eq_natCast_card_filter]
      by_cases h0 : X π = 0
      · simp only [h0, ↓reduceIte]; change 1 - (X π : ℝ) ≤ 1; rw [h0]; norm_num
      · simp only [h0, ↓reduceIte]; change 1 - (X π : ℝ) ≤ 0
        have : (1 : ℝ) ≤ (X π : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (R.card : ℝ) / (r : ℝ) := by
      have : 2 * (R.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsmall
      rw [le_sub_comm, div_le_iff₀ hr_pos]; linarith
    have : Real.exp (-(B : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (show δ ≤ 1 / 2 by dsimp [δ]; linarith).trans (hhalf.trans hle)
  · push Not at hsmall
    have hR_card_le : R.card ≤ B * r := by simpa using card_filter_fst_mem_le R Finset.univ hrow
    let x : ℝ := (R.card : ℝ) / (r : ℝ)
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_le_B : x ≤ (B : ℝ) := (div_le_iff₀ hr_pos).mpr (by exact_mod_cast hR_card_le)
    have h2K2 : 2 * K ^ 2 ≤ r := le_trans (le_trans (le_max_right 1 _) (le_max_left _ _)) hrM
    have h4BK : 4 * B * K ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrM
    have hM_err : (4 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (B : ℝ)) / (r : ℝ) ≤ δ := by
      have hceil : 12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (2 * (B : ℝ)) ≤ (r : ℝ) := by
        have h1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrM
        have h2 := Nat.le_ceil (12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (2 * (B : ℝ)))
        have h3 : ((Nat.ceil (12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (2 * (B : ℝ))) : ℝ) + 1) ≤
            (r : ℝ) := by exact_mod_cast h1
        linarith
      rw [div_le_iff₀ hr_pos]
      have hprod : Real.exp (-(B : ℝ)) * Real.exp (2 * (B : ℝ)) = Real.exp (B : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left hceil (Real.exp_pos (-(B : ℝ))).le
      have : Real.exp (-(B : ℝ)) * (12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (2 * (B : ℝ))) =
          12 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (B : ℝ) := by rw [← hprod]; ring
      dsimp [δ]; linarith
    have hbonf : ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
        (((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ)) ≤
        symProb (fun π : Equiv.Perm (Fin r) ↦ X π = 0) := by
      rw [show ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
            (((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ)) =
          symExpect (fun π : Equiv.Perm (Fin r) ↦
            ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * ((X π).choose k : ℝ)) by
        rw [symExpect_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [symExpect_smul, symExpect_choose_hits],
        symProb_def]
      exact symExpect_mono fun π ↦ by
        by_cases h0 : X π = 0 <;> simpa [K, h0] using bonferroni_odd_le (X π) d
    have hterm_bound : ∀ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ)) -
          (4 * (B : ℝ) * (K : ℝ) ^ 2 * Real.exp (B : ℝ)) / (r : ℝ) ≤
          (-1 : ℝ) ^ k *
            (((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ)) := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hk_le_r : k ≤ r := by
        have : K ≤ 4 * B * K := Nat.le_mul_of_pos_left K (by positivity); omega
      have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hdesc_pos : (0 : ℝ) < ((r.descFactorial k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk_le_r)
      have hN_eq : ((consistentSubsets R k).card : ℝ) =
          ((consistentTuples R k).card : ℝ) / (k.factorial : ℝ) :=
        (eq_div_iff hkfac_pos.ne').mpr <| by
          have : ((consistentTuples R k).card : ℝ) =
              (k.factorial : ℝ) * ((consistentSubsets R k).card : ℝ) := by
            exact_mod_cast card_consistentTuples_eq_factorial_mul R k
          linarith
      have hxpow_le : x ^ k / (k.factorial : ℝ) ≤ Real.exp (B : ℝ) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nonneg hx_le_B k) hkfac_pos.le).trans
          ((Finset.single_le_sum (f := fun j ↦ (B : ℝ) ^ j / (j.factorial : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
              (Real.sum_le_exp_of_nonneg hB_pos.le (k + 1)))
      have hk2 : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hkK.le) 2
      rcases Nat.even_or_odd k with heven | hodd
      · rw [heven.neg_one_pow, one_mul, one_mul]
        have h2Bk_le : 2 * B * k ≤ R.card := by
          have h1 : 4 * B * k ≤ r := (Nat.mul_le_mul_left (4 * B) hkK.le).trans h4BK
          have : 4 * B * k = 2 * (2 * B * k) := by ring
          omega
        have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (by omega : 0 < R.card)
        have hM_lower : (R.card : ℝ) ^ k * (1 - 4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ)) ≤
            ((consistentTuples R k).card : ℝ) := by
          have hreal : (∏ s ∈ Finset.range k, ((R.card - 2 * B * s : ℕ) : ℝ)) ≤
              ((consistentTuples R k).card : ℝ) := by
            rw [← Nat.cast_prod]; exact_mod_cast prod_le_card_consistentTuples R hrow hcol k
          rw [show ∏ s ∈ Finset.range k, ((R.card - 2 * B * s : ℕ) : ℝ) =
              (R.card : ℝ) ^ k *
                ∏ s ∈ Finset.range k, (1 - 2 * (B : ℝ) * (s : ℝ) / (R.card : ℝ)) by
            rw [show (R.card : ℝ) ^ k = ∏ _s ∈ Finset.range k, (R.card : ℝ) by
                rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hs_le := (Nat.mul_le_mul_left (2 * B) (Finset.mem_range.mp hs).le).trans h2Bk_le
            rw [Nat.cast_sub hs_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hR_pos.ne']] at hreal
          have hw := one_sub_sum_le_prod_one_sub (Finset.range k)
            (fun s ↦ 2 * (B : ℝ) * (s : ℝ) / (R.card : ℝ)) (fun _ _ ↦ by positivity)
            (fun s hs ↦ (div_le_one hR_pos).mpr <| by
              have hle := (Nat.mul_le_mul_left (2 * B) (Finset.mem_range.mp hs).le).trans h2Bk_le
              exact_mod_cast hle)
          have hsum_le : ∑ s ∈ Finset.range k, 2 * (B : ℝ) * (s : ℝ) / (R.card : ℝ) ≤
              4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ) := by
            rw [show ∑ s ∈ Finset.range k, 2 * (B : ℝ) * (s : ℝ) / (R.card : ℝ) =
                (2 * (B : ℝ) / (R.card : ℝ)) * ∑ s ∈ Finset.range k, (s : ℝ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            have h2 : ∑ s ∈ Finset.range k, (s : ℝ) ≤ (k : ℝ) ^ 2 :=
              (Finset.sum_le_sum (g := fun _ ↦ (k : ℝ)) fun s hs ↦ by
                exact_mod_cast (Finset.mem_range.mp hs).le).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq])
            have h3 : 2 * (B : ℝ) / (R.card : ℝ) ≤ 4 * (B : ℝ) / (r : ℝ) := by
              rw [div_le_div_iff₀ hR_pos hr_pos]
              have : (r : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hsmall.le
              nlinarith
            exact (mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hreal
        have hdiv_ge : ((consistentTuples R k).card : ℝ) / ((k.factorial : ℝ) * (r : ℝ) ^ k) ≤
            ((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ) := by
          rw [hN_eq, div_div]
          have hdp : ((r.descFactorial k : ℕ) : ℝ) ≤ (r : ℝ) ^ k := by
            exact_mod_cast Nat.descFactorial_le_pow r k
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hkfac_pos hdesc_pos)
            (mul_le_mul_of_nonneg_left hdp hkfac_pos.le)
        have hstep1 : (x ^ k / (k.factorial : ℝ)) * (1 - 4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ)) ≤
            ((consistentTuples R k).card : ℝ) / ((k.factorial : ℝ) * (r : ℝ) ^ k) := by
          rw [show (x ^ k / (k.factorial : ℝ)) * (1 - 4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ)) =
              ((R.card : ℝ) ^ k * (1 - 4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ))) /
                ((k.factorial : ℝ) * (r : ℝ) ^ k) by
            dsimp [x]; rw [div_pow]; field_simp [hkfac_pos.ne', hr_pos.ne']]
          exact div_le_div_of_nonneg_right hM_lower (by positivity)
        have herr : (x ^ k / (k.factorial : ℝ)) * (4 * (B : ℝ) * (k : ℝ) ^ 2 / (r : ℝ)) ≤
            (4 * (B : ℝ) * (K : ℝ) ^ 2 * Real.exp (B : ℝ)) / (r : ℝ) :=
          (mul_le_mul hxpow_le (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk2 (by positivity)) hr_pos.le)
            (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
        linarith
      · rw [hodd.neg_one_pow]
        have hM_upper : ((consistentTuples R k).card : ℝ) ≤ (R.card : ℝ) ^ k := by
          have hsub : consistentTuples R k ⊆ Fintype.piFinset (fun _ : Fin k ↦ R) := fun _ hv ↦
            Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hv).2.1
          exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Fintype.card_piFinset_const])
        have ht_le : (k : ℝ) ^ 2 / (r : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hr_pos]
          have : (2 * k ^ 2 : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hkK.le 2)).trans h2K2
          linarith
        have h1mt_pos : (0 : ℝ) < 1 - (k : ℝ) ^ 2 / (r : ℝ) := by linarith
        have hupper1 : ((consistentSubsets R k).card : ℝ) / ((r.descFactorial k : ℕ) : ℝ) ≤
            (x ^ k / (k.factorial : ℝ)) / (1 - (k : ℝ) ^ 2 / (r : ℝ)) := by
          rw [hN_eq, div_div]
          have hdl := mul_le_mul_of_nonneg_left (descFactorial_real_lower hk_le_r) hkfac_pos.le
          refine (div_le_div₀ (by positivity) hM_upper
            (mul_pos hkfac_pos (mul_pos (by positivity) h1mt_pos)) hdl).trans_eq ?_
          dsimp [x]; rw [div_pow]; field_simp [hkfac_pos.ne', hr_pos.ne', h1mt_pos.ne']
        have hinv : 1 / (1 - (k : ℝ) ^ 2 / (r : ℝ)) ≤ 1 + 2 * ((k : ℝ) ^ 2 / (r : ℝ)) := by
          rw [div_le_iff₀ h1mt_pos]
          have : 0 ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * (1 - 2 * ((k : ℝ) ^ 2 / (r : ℝ))) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        have hupper2 : (x ^ k / (k.factorial : ℝ)) / (1 - (k : ℝ) ^ 2 / (r : ℝ)) ≤
            (x ^ k / (k.factorial : ℝ)) * (1 + 2 * ((k : ℝ) ^ 2 / (r : ℝ))) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        have herr : (x ^ k / (k.factorial : ℝ)) * (2 * ((k : ℝ) ^ 2 / (r : ℝ))) ≤
            (4 * (B : ℝ) * (K : ℝ) ^ 2 * Real.exp (B : ℝ)) / (r : ℝ) := by
          have h1 : 2 * ((k : ℝ) ^ 2 / (r : ℝ)) ≤ 4 * (B : ℝ) * (K : ℝ) ^ 2 / (r : ℝ) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (by linarith) hk2 (sq_nonneg _) (by positivity)) hr_pos.le
          exact (mul_le_mul hxpow_le h1 (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
        have : (x ^ k / (k.factorial : ℝ)) * (1 + 2 * ((k : ℝ) ^ 2 / (r : ℝ))) =
            x ^ k / (k.factorial : ℝ) +
              (x ^ k / (k.factorial : ℝ)) * (2 * ((k : ℝ) ^ 2 / (r : ℝ))) := by ring
        linarith
    have hsum := Finset.sum_le_sum hterm_bound
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have : (K : ℝ) * ((4 * (B : ℝ) * (K : ℝ) ^ 2 * Real.exp (B : ℝ)) / (r : ℝ)) =
        (4 * (B : ℝ) * (K : ℝ) ^ 3 * Real.exp (B : ℝ)) / (r : ℝ) := by ring
    have htaylor : Real.exp (-x) - x ^ (2 * d + 1) / ((2 * d + 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ)) :=
      exp_neg_sub_le_taylor_even d hx_nonneg
    have : Real.exp (-(B : ℝ)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hpow_le : x ^ (2 * d + 1) / ((2 * d + 1).factorial : ℝ) ≤ δ :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nonneg hx_le_B _) (by positivity)).trans
        hd_bound
    dsimp [δ] at hpow_le hM_err ⊢; linarith

end StageTwo

/-! ### Avoidance Probability on Subsets and Stage 1 Greedy Induction -/

section StageOne

private def avoidCount {n : ℕ} (I J : Finset (Fin n)) (R : Finset (Fin n × Fin n)) : ℕ :=
  by classical
  exact (Finset.univ.filter fun σ : I ≃ J ↦ ∀ x : I, ((x : Fin n), (σ x : Fin n)) ∉ R).card

private def avoidProb {n : ℕ} (I J : Finset (Fin n)) (R : Finset (Fin n × Fin n)) : ℝ :=
  (avoidCount I J R : ℝ) / ((I.card.factorial : ℕ) : ℝ)

private lemma avoidProb_eq_symProb {n r : ℕ} {I J : Finset (Fin n)} (hIr : I.card = r)
    (eI : Fin r ≃ I) (eJ : Fin r ≃ J) (R : Finset (Fin n × Fin n)) :
    avoidProb I J R = symProb (fun π : Equiv.Perm (Fin r) ↦
      ∀ i : Fin r, ((eI i : Fin n), (eJ (π i) : Fin n)) ∉ R) := by
  classical
  rw [avoidProb, symProb_eq_card_div_factorial, hIr]; congr 2
  let eP : Equiv.Perm (Fin r) ≃ (I ≃ J) := Equiv.equivCongr eI eJ
  symm
  refine Finset.card_bij (fun π _ ↦ eP π)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦
      (Finset.mem_filter.mp hπ).2 (eI.symm x) (by simpa [eP] using hx)⟩)
    (fun _ _ _ _ h ↦ eP.injective h)
    (fun σ hσ ↦ ⟨eP.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      (Finset.mem_filter.mp hσ).2 (eI i) (by simpa [eP] using hi)⟩, eP.apply_symm_apply σ⟩)

private lemma avoidProb_swap {n : ℕ} {I J : Finset (Fin n)} (hcard : I.card = J.card)
    (R : Finset (Fin n × Fin n)) :
    avoidProb J I (R.image Prod.swap) = avoidProb I J R := by
  classical
  rw [avoidProb, avoidProb, hcard]; congr 2
  refine Finset.card_bij (fun σ _ ↦ σ.symm)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hmem ↦ by
      have := (Finset.mem_filter.mp hσ).2 (σ.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)⟩)
    (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective h)
    (fun τ hτ ↦ ⟨τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hmem ↦ by
      obtain ⟨p, hpR, hp⟩ := Finset.mem_image.mp hmem
      have h1 : p.1 = (τ.symm y : Fin n) := congrArg Prod.snd hp
      have h2 : p.2 = (y : Fin n) := congrArg Prod.fst hp
      have hmem' : ((τ.symm y : Fin n), (τ (τ.symm y) : Fin n)) ∈ R := by
        simp only [Equiv.apply_symm_apply]; rw [← h1, ← h2]; exact hpR
      exact (Finset.mem_filter.mp hτ).2 (τ.symm y) hmem'⟩, τ.symm_symm⟩)

private lemma avoidProb_row_step {n : ℕ} {I J : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I) (R : Finset (Fin n × Fin n)) :
    avoidProb I J R =
      (∑ j ∈ J.filter fun j ↦ (i, j) ∉ R,
        avoidProb (I.erase i) (J.erase j) R) / (I.card : ℝ) := by
  classical
  have hr_pos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hfac : I.card.factorial = I.card * (I.erase i).card.factorial := by
    rw [Finset.card_erase_of_mem hi]; exact (Nat.mul_factorial_pred hr_pos.ne').symm
  have hcount : avoidCount I J R =
      ∑ j ∈ J.filter fun j ↦ (i, j) ∉ R, avoidCount (I.erase i) (J.erase j) R := by
    dsimp [avoidCount]
    have hmaps : ∀ σ ∈ Finset.univ.filter
        (fun σ : I ≃ J ↦ ∀ x : I, ((x : Fin n), (σ x : Fin n)) ∉ R),
        (σ ⟨i, hi⟩ : Fin n) ∈ J.filter fun j ↦ (i, j) ∉ R := fun σ hσ ↦
      Finset.mem_filter.mpr ⟨(σ ⟨i, hi⟩).2, (Finset.mem_filter.mp hσ).2 ⟨i, hi⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjJ, hijR⟩ := Finset.mem_filter.mp hj
    let e := equivEraseEquiv hi hjJ
    refine Finset.card_bij (fun σ hσ ↦ e ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ by
        simpa [e, equivEraseEquiv] using
          (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            ⟨x.1, Finset.mem_of_mem_erase x.2⟩⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective heq))
      (fun τ hτ ↦ ⟨(e.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x ↦ by
          by_cases hx : x.1 = i
          · obtain rfl : x = ⟨i, hi⟩ := Subtype.ext hx; rw [(e.symm τ).2]; exact hijR
          · simpa [e, equivEraseEquiv, hx] using
              (Finset.mem_filter.mp hτ).2 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩⟩,
        (e.symm τ).2⟩, e.apply_symm_apply τ⟩)
  have hfac_real : ((I.card.factorial : ℕ) : ℝ) =
      (I.card : ℝ) * (((I.erase i).card.factorial : ℕ) : ℝ) := by exact_mod_cast hfac
  rw [avoidProb, hcount, Nat.cast_sum, hfac_real]
  simp only [avoidProb]; rw [← Finset.sum_div, div_div, mul_comm]

private lemma greedy_step_ineq {n r m : ℕ} {Rcard δ : ℝ}
    (hn : 0 < (n : ℝ)) (hr : (5 / 6 : ℝ) * (n : ℝ) ≤ (r : ℝ))
    (hm : (m : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) (hδ : 0 < δ) :
    δ * Real.exp (-4 * Rcard / (n : ℝ)) ≤
      (((r : ℝ) - (m : ℝ)) / (r : ℝ)) * (δ * Real.exp (-4 * (Rcard - (m : ℝ)) / (n : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hexp1 := exp_neg_three_mul_le_one_sub (by positivity)
    ((div_le_iff₀ hr_pos).mpr (by nlinarith) : (m : ℝ) / (r : ℝ) ≤ 9 / 10)
  have hexp_cmp : 3 * ((m : ℝ) / (r : ℝ)) ≤ 4 * (m : ℝ) / (n : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hr_pos hn]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
  have hprod_ge : (1 : ℝ) ≤ (1 - (m : ℝ) / (r : ℝ)) * Real.exp (4 * (m : ℝ) / (n : ℝ)) := by
    have h12 : (1 : ℝ) ≤
        Real.exp (-(3 * ((m : ℝ) / (r : ℝ)))) * Real.exp (4 * (m : ℝ) / (n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact h12.trans (mul_le_mul_of_nonneg_right
      (by simpa [neg_mul] using hexp1) (Real.exp_pos _).le)
  have hsplit : Real.exp (-4 * (Rcard - (m : ℝ)) / (n : ℝ)) =
      Real.exp (4 * (m : ℝ) / (n : ℝ)) * Real.exp (-4 * Rcard / (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show ((r : ℝ) - (m : ℝ)) / (r : ℝ) = 1 - (m : ℝ) / (r : ℝ) by field_simp [hr_pos.ne'],
    hsplit, show (1 - (m : ℝ) / (r : ℝ)) *
      (δ * (Real.exp (4 * (m : ℝ) / (n : ℝ)) * Real.exp (-4 * Rcard / (n : ℝ)))) =
      ((1 - (m : ℝ) / (r : ℝ)) * Real.exp (4 * (m : ℝ) / (n : ℝ))) *
        (δ * Real.exp (-4 * Rcard / (n : ℝ))) by ring]
  have : 0 ≤ δ * Real.exp (-4 * Rcard / (n : ℝ)) := by positivity
  nlinarith

private lemma stage1_induction {n B M : ℕ} {C₀ δ : ℝ} [NeZero n]
    (hC₀ : 1 ≤ C₀) (hB : 35 * C₀ ≤ (B : ℝ)) (hδ : 0 < δ) (hnM : 2 * M + 1 ≤ n)
    (hstage2 : ∀ (r : ℕ) [NeZero r], M ≤ r →
      ∀ (R₀ : Finset (Fin r × Fin r)),
        (∀ i : Fin r, (Finset.univ.filter fun j ↦ (i, j) ∈ R₀).card ≤ B) →
        (∀ j : Fin r, (Finset.univ.filter fun i ↦ (i, j) ∈ R₀).card ≤ B) →
        δ ≤ symProb (fun π : Equiv.Perm (Fin r) ↦ ∀ i : Fin r, (i, π i) ∉ R₀)) :
    ∀ (r : ℕ) (I J : Finset (Fin n)) (R : Finset (Fin n × Fin n)),
      I.card = r → J.card = r →
      (((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) ≤
        5 * C₀ * (n : ℝ) - (B : ℝ) * ((n - r : ℕ) : ℝ)) →
      (∀ i ∈ I, ((J.filter fun j ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) →
      (∀ j ∈ J, ((I.filter fun i ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) →
      δ * Real.exp (-4 * ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) / (n : ℝ)) ≤
        avoidProb I J R := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hr_ge_of_inv : ∀ {I J : Finset (Fin n)} {R : Finset (Fin n × Fin n)}, I.card = r →
        ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) ≤
          5 * C₀ * (n : ℝ) - (B : ℝ) * ((n - r : ℕ) : ℝ) →
        (5 / 6 : ℝ) * (n : ℝ) ≤ (r : ℝ) := fun {I J R} hIr hInv ↦ by
      have hr_le_n : r ≤ n := hIr ▸ (Finset.card_le_univ I).trans (by simp)
      have h0 : (0 : ℝ) ≤ ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 30 * C₀ ≤ (B : ℝ))
        (Nat.cast_nonneg (α := ℝ) (n - r))
      rw [Nat.cast_sub hr_le_n] at hInv h2; nlinarith
    have hrow_step : ∀ (I J : Finset (Fin n)) (R : Finset (Fin n × Fin n)),
        I.card = r → J.card = r →
        (((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) ≤
          5 * C₀ * (n : ℝ) - (B : ℝ) * ((n - r : ℕ) : ℝ)) →
        (∀ i ∈ I, ((J.filter fun j ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) →
        (∀ j ∈ J, ((I.filter fun i ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) →
        (∃ i ∈ I, B < (J.filter fun j ↦ (i, j) ∈ R).card) →
        δ * Real.exp (-4 * ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) / (n : ℝ)) ≤
          avoidProb I J R := by
      rintro I J R hIr hJr hInv hrow hcol ⟨i, hiI, hmgt⟩
      have hr_ge := hr_ge_of_inv hIr hInv
      have hr_le_n : r ≤ n := hIr ▸ (Finset.card_le_univ I).trans (by simp)
      have hr_pos : 0 < r := hIr ▸ Finset.card_pos.mpr ⟨i, hiI⟩
      let m := (J.filter fun j ↦ (i, j) ∈ R).card
      rw [avoidProb_row_step hiI R, hIr]
      have hbranch : ∀ j ∈ J.filter (fun j ↦ (i, j) ∉ R),
          δ * Real.exp (-4 * (((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) - (m : ℝ)) /
            (n : ℝ)) ≤ avoidProb (I.erase i) (J.erase j) R := by
        intro j hj; have hjJ := (Finset.mem_filter.mp hj).1
        have hR_drop : (R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j).card + m ≤
            (R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card := by
          let rowSet := (J.filter fun j' ↦ (i, j') ∈ R).image (i, ·)
          have hdisj : Disjoint (R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j) rowSet := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp2
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp1).2.1).1 rfl
          have hunion : (R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j) ∪ rowSet ⊆
              R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J := fun p hp ↦ by
            rcases Finset.mem_union.mp hp with hp1 | hp2
            · obtain ⟨hpR, hpI, hpJ⟩ := Finset.mem_filter.mp hp1
              exact Finset.mem_filter.mpr
                ⟨hpR, Finset.mem_of_mem_erase hpI, Finset.mem_of_mem_erase hpJ⟩
            · obtain ⟨_, hj', rfl⟩ := Finset.mem_image.mp hp2
              obtain ⟨hj'J, hij'⟩ := Finset.mem_filter.mp hj'
              exact Finset.mem_filter.mpr ⟨hij', hiI, hj'J⟩
          have hrc : rowSet.card = m :=
            Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
          rw [← hrc, ← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion
        have hdropR : ((R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j).card : ℝ) ≤
            ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) - (m : ℝ) := by
          have : ((R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j).card : ℝ) + (m : ℝ) ≤
              ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) := by exact_mod_cast hR_drop
          linarith
        have hInv' : ((R.filter fun p ↦ p.1 ∈ I.erase i ∧ p.2 ∈ J.erase j).card : ℝ) ≤
            5 * C₀ * (n : ℝ) - (B : ℝ) * ((n - (r - 1) : ℕ) : ℝ) := by
          have hnr : ((n - (r - 1) : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : n - (r - 1) = (n - r) + 1)
          have : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt hmgt
          rw [hnr]; linarith
        have hIH := ih (r - 1) (by omega) (I.erase i) (J.erase j) R
          (by rw [Finset.card_erase_of_mem hiI, hIr]) (by rw [Finset.card_erase_of_mem hjJ, hJr])
          hInv'
          (fun i' hi' ↦ (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.erase_subset j J)))).trans (hrow i' (Finset.mem_of_mem_erase hi')))
          (fun j' hj' ↦ (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.erase_subset i I)))).trans (hcol j' (Finset.mem_of_mem_erase hj')))
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le)) hδ.le).trans hIH
      have hgood : (J.filter fun j ↦ (i, j) ∉ R).card = r - m := by
        have := card_filter_add_not J (fun j ↦ (i, j) ∈ R); dsimp [m]; omega
      have hm_le_r : m ≤ r := by
        have := hrow i hiI; exact_mod_cast (by linarith : (m : ℝ) ≤ (r : ℝ))
      have hsum_ge := Finset.sum_le_sum hbranch
      rw [Finset.sum_const, hgood, nsmul_eq_mul, Nat.cast_sub hm_le_r] at hsum_ge
      have hdiv := div_le_div_of_nonneg_right hsum_ge (Nat.cast_pos.mpr hr_pos).le
      rw [mul_div_right_comm] at hdiv
      exact (greedy_step_ineq hn_pos hr_ge (hrow i hiI) hδ).trans hdiv
    intro I J R hIr hJr hInv hrow hcol
    by_cases hbound :
        (∀ i ∈ I, (J.filter fun j ↦ (i, j) ∈ R).card ≤ B) ∧
        (∀ j ∈ J, (I.filter fun i ↦ (i, j) ∈ R).card ≤ B)
    · have hr_ge := hr_ge_of_inv hIr hInv
      have hM_le_r : M ≤ r := by
        have : (2 * (M : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnM
        exact_mod_cast (by linarith : (M : ℝ) ≤ (r : ℝ))
      have : NeZero r := ⟨by intro h0; rw [h0, Nat.cast_zero] at hr_ge; linarith⟩
      let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hIr)).symm
      let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJr)).symm
      let R₀ := Finset.univ.filter fun p : Fin r × Fin r ↦
        ((eI p.1 : Fin n), (eJ p.2 : Fin n)) ∈ R
      have h2 : δ ≤ avoidProb I J R := by
        rw [avoidProb_eq_symProb hIr eI eJ R,
          show (fun π : Equiv.Perm (Fin r) ↦
              ∀ i : Fin r, ((eI i : Fin n), (eJ (π i) : Fin n)) ∉ R)
            = (fun π : Equiv.Perm (Fin r) ↦ ∀ i : Fin r, (i, π i) ∉ R₀) by ext π; simp [R₀]]
        refine hstage2 r hM_le_r R₀ (fun i ↦ ?_) (fun j ↦ ?_)
        · exact (Finset.card_le_card_of_injOn (fun j : Fin r ↦ (eJ j : Fin n))
            (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨(eJ j).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2⟩))
            (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext h)) :
            (Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ R₀).card ≤ _).trans
              (hbound.1 (eI i).1 (eI i).2)
        · exact (Finset.card_le_card_of_injOn (fun i : Fin r ↦ (eI i : Fin n))
            (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨(eI i).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩))
            (fun _ _ _ _ h ↦ eI.injective (Subtype.ext h)) :
            (Finset.univ.filter fun i : Fin r ↦ (i, j) ∈ R₀).card ≤ _).trans
              (hbound.2 (eJ j).1 (eJ j).2)
      have hexp_le : Real.exp (-4 * ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) /
          (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg (by
          have : (0 : ℝ) ≤ ((R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card : ℝ) := Nat.cast_nonneg _
          linarith) hn_pos.le
      nlinarith
    · rw [not_and_or] at hbound
      rcases hbound with hbad_row | hbad_col
      · push Not at hbad_row; exact hrow_step I J R hIr hJr hInv hrow hcol hbad_row
      · push Not at hbad_col
        let R' := R.image Prod.swap
        have hcard_R' : (R'.filter fun p ↦ p.1 ∈ J ∧ p.2 ∈ I).card =
            (R.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J).card :=
          Finset.card_bij (fun p _ ↦ p.swap)
            (fun p hp ↦ by
              obtain ⟨hpR', hpJ, hpI⟩ := Finset.mem_filter.mp hp
              obtain ⟨q, hqR, hq⟩ := Finset.mem_image.mp hpR'
              have hqs : p.swap = q := by rw [← hq, Prod.swap_swap]
              rw [hqs]; exact Finset.mem_filter.mpr ⟨hqR, hqs ▸ hpI, hqs ▸ hpJ⟩)
            (fun _ _ _ _ h ↦ Prod.swap_injective h)
            (fun q hq ↦ by
              obtain ⟨hqR, hqI, hqJ⟩ := Finset.mem_filter.mp hq
              exact ⟨q.swap, Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨q, hqR, rfl⟩, hqJ, hqI⟩, Prod.swap_swap q⟩)
        have hmem_R' : ∀ a b : Fin n, (a, b) ∈ R' ↔ (b, a) ∈ R := fun a b ↦ by
          simp only [R', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
          exact ⟨fun ⟨_, _, hxy, hy, hx⟩ ↦ by subst hy hx; exact hxy, fun h ↦ ⟨b, a, h, rfl, rfl⟩⟩
        rw [← avoidProb_swap (hIr.trans hJr.symm) R, ← hcard_R']
        exact hrow_step J I R' hJr hIr (hcard_R'.symm ▸ hInv)
          (fun j hj ↦ by simpa [hmem_R'] using hcol j hj)
          (fun i hi ↦ by simpa [hmem_R'] using hrow i hi)
          (by obtain ⟨j, hj, hgt⟩ := hbad_col; exact ⟨j, hj, by simpa [hmem_R'] using hgt⟩)

end StageOne

/-! ### Mode Shifting and Main Sporadic Representation Lemma -/

section MainTheorem

private def mode3 {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  let c0 := (Finset.univ.filter fun x ↦ f x = 0).card
  let c1 := (Finset.univ.filter fun x ↦ f x = 1).card
  let cm := (Finset.univ.filter fun x ↦ f x = -1).card
  if c1 ≤ c0 ∧ cm ≤ c0 then 0 else if cm ≤ c1 then 1 else -1

private lemma card_partition_three {n : ℕ} (f : Fin n → ℤ)
    (hf : ∀ x : Fin n, f x = -1 ∨ f x = 0 ∨ f x = 1) :
    (Finset.univ.filter fun x ↦ f x = 0).card + (Finset.univ.filter fun x ↦ f x = 1).card +
      (Finset.univ.filter fun x ↦ f x = -1).card = n := by
  have h1 : Disjoint (Finset.univ.filter fun x ↦ f x = 0) (Finset.univ.filter fun x ↦ f x = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have h2 : Disjoint ((Finset.univ.filter fun x ↦ f x = 0) ∪ (Finset.univ.filter fun x ↦ f x = 1))
      (Finset.univ.filter fun x ↦ f x = -1) := by
    rw [Finset.disjoint_left]; intro x hx hxm
    have := (Finset.mem_filter.mp hxm).2
    rcases Finset.mem_union.mp hx with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hu : ((Finset.univ.filter fun x ↦ f x = 0) ∪ (Finset.univ.filter fun x ↦ f x = 1)) ∪
      (Finset.univ.filter fun x ↦ f x = -1) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hf x with hm | h0 | h1
    · exact Or.inr hm
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hu, Finset.card_fin]

private lemma card_mode3_ne_zero_le {n : ℕ} [NeZero n] {C₀ : ℝ} (M : Fin n → Fin n → ℤ)
    (hVal : ∀ i j : Fin n, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (hE : ((Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0).card : ℝ) ≤ C₀ * (n : ℝ)) :
    ((Finset.univ.filter fun i : Fin n ↦ mode3 (fun j ↦ M i j) ≠ 0).card : ℝ) ≤ 2 * C₀ := by
  let A := Finset.univ.filter fun i : Fin n ↦ mode3 (fun j ↦ M i j) ≠ 0
  let E := Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0
  have hsum : A.card * n ≤ 2 * E.card := by
    have h1 : A.card * n ≤ 2 * ∑ i ∈ A, (Finset.univ.filter fun j ↦ M i j ≠ 0).card := by
      rw [Finset.mul_sum]
      refine (by rw [Finset.sum_const, smul_eq_mul] : A.card * n = ∑ _i ∈ A, n).trans_le <|
        Finset.sum_le_sum fun i hi ↦ ?_
      have hpart := card_partition_three (fun j ↦ M i j) (hVal i)
      have hadd : (Finset.univ.filter fun j ↦ M i j = 0).card +
          (Finset.univ.filter fun j ↦ M i j ≠ 0).card = n := by
        simpa [Finset.card_fin] using
          card_filter_add_not (Finset.univ : Finset (Fin n)) (fun j ↦ M i j = 0)
      have hne := (Finset.mem_filter.mp hi).2
      dsimp [mode3] at hne; split_ifs at hne <;> [exact absurd rfl hne; omega; omega]
    have h2 : ∑ i ∈ A, (Finset.univ.filter fun j ↦ M i j ≠ 0).card ≤
        ∑ i : Fin n, (Finset.univ.filter fun j ↦ M i j ≠ 0).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h3 : (∑ i : Fin n, (Finset.univ.filter fun j ↦ M i j ≠ 0).card) = E.card := by
      have hbi : E = Finset.univ.biUnion fun i : Fin n ↦
          (Finset.univ.filter fun j ↦ M i j ≠ 0).image (i, ·) := by ext ⟨i, j⟩; simp [E]
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ ↦
          (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
      · intro i₁ _ i₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst h2).symm
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have : (A.card : ℝ) * (n : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hsum
  nlinarith

private lemma line_card_le_three_quarters {n : ℕ} {C₀ : ℝ} (f g : Fin n → ℤ)
    (hf : ∀ x : Fin n, f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hg : ((Finset.univ.filter fun x : Fin n ↦ g x ≠ 0).card : ℝ) ≤ 2 * C₀)
    (hn : 24 * C₀ ≤ (n : ℝ)) :
    ((Finset.univ.filter fun x : Fin n ↦ f x - mode3 f - g x ≠ 0).card : ℝ) ≤
      (3 / 4 : ℝ) * (n : ℝ) := by
  have hsub : (Finset.univ.filter fun x : Fin n ↦ f x - mode3 f - g x ≠ 0) ⊆
      (Finset.univ.filter fun x ↦ f x ≠ mode3 f) ∪ (Finset.univ.filter fun x ↦ g x ≠ 0) :=
    fun x hx ↦ by
      have hne := (Finset.mem_filter.mp hx).2
      by_cases h1 : f x ≠ mode3 f
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push Not at h1; omega⟩)
  have hle : ((Finset.univ.filter fun x : Fin n ↦ f x - mode3 f - g x ≠ 0).card : ℝ) ≤
      ((Finset.univ.filter fun x ↦ f x ≠ mode3 f).card : ℝ) +
        ((Finset.univ.filter fun x ↦ g x ≠ 0).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmode : 3 * (Finset.univ.filter fun x ↦ f x ≠ mode3 f).card ≤ 2 * n := by
    have hpart := card_partition_three f hf
    have hadd : (Finset.univ.filter fun x ↦ f x = mode3 f).card +
        (Finset.univ.filter fun x ↦ f x ≠ mode3 f).card = n := by
      simpa [Finset.card_fin] using
        card_filter_add_not (Finset.univ : Finset (Fin n)) (fun x ↦ f x = mode3 f)
    have hmax : n ≤ 3 * (Finset.univ.filter fun x ↦ f x = mode3 f).card := by
      dsimp [mode3]; split_ifs <;> omega
    omega
  have hm : 3 * ((Finset.univ.filter fun x ↦ f x ≠ mode3 f).card : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hmode
  linarith

/-- Section 2.4 sporadic representation lemma: every sparse
$\{-1, 0, 1\}$-representation of a linear function on `Equiv.Perm (Fin n)` admits an equivalent
bounded-coefficient sparse representation whose support is avoided with constant probability
$\gamma > 0$. -/
theorem lem_sporadic (C : ℝ) :
    ∃ (b : ℤ) (N : ℕ) (γ C' : ℝ), 0 ≤ b ∧ 0 < γ ∧ 0 < C' ∧
      ∀ (n : ℕ) [NeZero n], N ≤ n →
        ∀ (e : ℤ) (eMat : Fin n → Fin n → ℤ),
          (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) →
          ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
            C * (n : ℝ) →
          ∃ (r : ℤ) (rMat : Fin n → Fin n → ℤ),
            (∀ i j : Fin n, -b ≤ rMat i j ∧ rMat i j ≤ b) ∧
            ((Finset.univ.filter fun p : Fin n × Fin n ↦ rMat p.1 p.2 ≠ 0).card : ℝ) ≤
              C' * (n : ℝ) ∧
            (∀ π : Equiv.Perm (Fin n),
              (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π =
                (r : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π) ∧
            γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, rMat i (π i) = 0) := by
  let C₀ : ℝ := max C 1
  have hC₀1 : 1 ≤ C₀ := le_max_right C 1
  let B : ℕ := Nat.ceil (35 * C₀) + 1
  have hB_ge : 35 * C₀ ≤ (B : ℝ) := by
    have := Nat.le_ceil (35 * C₀)
    have : (Nat.ceil (35 * C₀) : ℝ) + 1 = (B : ℝ) := by exact_mod_cast rfl
    linarith
  obtain ⟨δ, M, hδ_pos, _, hstage2⟩ := stage2_perm B (by omega)
  let N : ℕ := max (Nat.ceil (24 * C₀)) (2 * M + 1)
  refine ⟨3, N, δ * Real.exp (-20 * C₀), 5 * C₀, by norm_num, by positivity, by positivity, ?_⟩
  intro n _ hnN e eMat heVal hEcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h24C₀ : 24 * C₀ ≤ (n : ℝ) :=
    (Nat.le_ceil (24 * C₀)).trans (by exact_mod_cast le_trans (le_max_left _ _) hnN)
  have hnM : 2 * M + 1 ≤ n := le_trans (le_max_right _ _) hnN
  let α : Fin n → ℤ := fun i ↦ mode3 (fun j ↦ eMat i j)
  let β : Fin n → ℤ := fun j ↦ mode3 (fun i ↦ eMat i j)
  let r : ℤ := e + ∑ i : Fin n, α i + ∑ j : Fin n, β j
  let rMat : Fin n → Fin n → ℤ := fun i j ↦ eMat i j - α i - β j
  let E := Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0
  let R := Finset.univ.filter fun p : Fin n × Fin n ↦ rMat p.1 p.2 ≠ 0
  let A := Finset.univ.filter fun i : Fin n ↦ α i ≠ 0
  let Bcol := Finset.univ.filter fun j : Fin n ↦ β j ≠ 0
  have hE_le : (E.card : ℝ) ≤ C₀ * (n : ℝ) :=
    hEcard.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hn_pos.le)
  have hA_card : (A.card : ℝ) ≤ 2 * C₀ := card_mode3_ne_zero_le eMat heVal hE_le
  have hBcol_card : (Bcol.card : ℝ) ≤ 2 * C₀ := by
    have hcard_t : (Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.2 p.1 ≠ 0).card =
        E.card := Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
    exact card_mode3_ne_zero_le (fun j i ↦ eMat i j) (fun j i ↦ heVal i j) (hcard_t.symm ▸ hE_le)
  have hR_card : (R.card : ℝ) ≤ 5 * C₀ * (n : ℝ) := by
    have hsub : R ⊆ E ∪ (A ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Bcol) := fun p hp ↦ by
      have hne : eMat p.1 p.2 - α p.1 - β p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      by_cases h1 : eMat p.1 p.2 ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · by_cases h2 : α p.1 ≠ 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
              Finset.mem_univ _⟩))
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push Not at h1 h2; omega⟩⟩)
    have hle : (R.card : ℝ) ≤ (E.card : ℝ) + (A.card : ℝ) * (n : ℝ) +
        (n : ℝ) * (Bcol.card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans <|
        (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans_eq
          (by simp [Finset.card_product])
    nlinarith
  have hrow_R : ∀ i : Fin n,
      ((Finset.univ.filter fun j ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := fun i ↦ by
    simpa [R, rMat, α] using line_card_le_three_quarters (fun j ↦ eMat i j) β (heVal i)
      hBcol_card h24C₀
  have hcol_R : ∀ j : Fin n,
      ((Finset.univ.filter fun i ↦ (i, j) ∈ R).card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := fun j ↦ by
    have h := line_card_le_three_quarters (fun i ↦ eMat i j) α (fun i ↦ heVal i j) hA_card h24C₀
    have heq : (Finset.univ.filter fun i ↦ (i, j) ∈ R) =
        Finset.univ.filter fun i ↦ eMat i j - β j - α i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, rMat]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [heq]; exact h
  refine ⟨r, rMat, ?_, hR_card, ?_, ?_⟩
  · intro i j
    have hα : -1 ≤ α i ∧ α i ≤ 1 := by dsimp [α, mode3]; split_ifs <;> omega
    have hβ : -1 ≤ β j ∧ β j ≤ 1 := by dsimp [β, mode3]; split_ifs <;> omega
    rcases heVal i j with h | h | h <;> dsimp [rMat] <;> omega
  · intro π
    have hr_cast : (r : ℝ) = (e : ℝ) + ∑ i : Fin n, (α i : ℝ) + ∑ j : Fin n, (β j : ℝ) := by
      dsimp [r]; push_cast; rfl
    have hsum_r : ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π =
        (∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) -
          (∑ i : Fin n, (α i : ℝ)) - (∑ j : Fin n, (β j : ℝ)) := by
      simp_rw [show ∀ i j : Fin n, (rMat i j : ℝ) * permCoord i j π =
          (eMat i j : ℝ) * permCoord i j π - (α i : ℝ) * permCoord i j π -
            (β j : ℝ) * permCoord i j π by intro i j; dsimp [rMat]; push_cast; ring,
        Finset.sum_sub_distrib]
      have hα_sum : ∑ i : Fin n, ∑ j : Fin n, (α i : ℝ) * permCoord i j π =
          ∑ i : Fin n, (α i : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.mul_sum, sum_permCoord_right, mul_one]
      have hβ_sum : ∑ i : Fin n, ∑ j : Fin n, (β j : ℝ) * permCoord i j π =
          ∑ j : Fin n, (β j : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, sum_permCoord_left, mul_one]
      rw [hα_sum, hβ_sum]
    rw [hr_cast, hsum_r]; ring
  · let eU : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    have hprob_eq : symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, rMat i (π i) = 0) =
        avoidProb (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n)) R := by
      rw [avoidProb_eq_symProb (Finset.card_fin n) eU eU R]; congr 1; ext π; simp [eU, R]
    rw [hprob_eq]
    have hfilt_eq : (R.filter fun p ↦ p.1 ∈ (Finset.univ : Finset (Fin n)) ∧
        p.2 ∈ (Finset.univ : Finset (Fin n))) = R := by ext p; simp
    have hstage1 := stage1_induction hC₀1 hB_ge hδ_pos hnM hstage2 n Finset.univ Finset.univ R
      (Finset.card_fin n) (Finset.card_fin n)
      (by rw [hfilt_eq, Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero]; exact hR_card)
      (fun i _ ↦ hrow_R i) (fun j _ ↦ hcol_R j)
    rw [hfilt_eq] at hstage1
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_div_iff₀ hn_pos).mpr
      (by linarith))) hδ_pos.le).trans hstage1

end MainTheorem

end Papers.arxiv_2107_07833
