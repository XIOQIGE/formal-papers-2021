module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Talagrand Concentration on `{0, 1}^d` (Section 5.3)

This helper module provides a self-contained finite-sum proof of Talagrand's convex-distance
inequality on `{0, 1}^d` (Alon–Spencer induction) and the resulting lower-tail concentration bound
for orthogonal projections of uniform `±1` vectors onto high-dimensional subspaces.

## Main definitions

* `Papers.arxiv_2102_08476.signDot`: `±1` inner product of two Boolean strings.
* `Papers.arxiv_2102_08476.signVec`: `±1` embedding into `EuclideanSpace ℝ (Fin d)`.

## Main results

* `Papers.arxiv_2102_08476.prob_proj_norm_le_half_sqrt_dim`: Talagrand projection lower tail.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset
open scoped RealInnerProductSpace

/-! ### `±1` Inner Product and Euclidean Embedding -/

section SignVecDefs

/-- Signed inner product `⟨x, y⟩_{±1} = ∑_i (if x i = y i then 1 else -1)` of two Boolean
vectors. -/
@[expose] def signDot {d : ℕ} (x y : Fin d → Bool) : ℤ :=
  ∑ i : Fin d, if x i = y i then (1 : ℤ) else -1

/-- Embed a Boolean string into `EuclideanSpace ℝ (Fin d)` as a `±1` vector. -/
@[expose] noncomputable def signVec {d : ℕ} (x : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if x i then (1 : ℝ) else -1

theorem signDot_comm {d : ℕ} (x y : Fin d → Bool) : signDot x y = signDot y x := by
  unfold signDot
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [h, eq_comm]

/-- Expresses `signDot x y` in terms of the number of agreeing coordinates:
`signDot x y = 2 * #{i | x i = y i} - d`. -/
theorem signDot_eq_two_mul_card_sub {d : ℕ} (x y : Fin d → Bool) :
    signDot x y = 2 * ((Finset.univ.filter fun i : Fin d => x i = y i).card : ℤ) - (d : ℤ) := by
  unfold signDot
  have h1 : ∀ i : Fin d, (if x i = y i then (1 : ℤ) else -1) =
      (if x i = y i then (2 : ℤ) else 0) - 1 := fun i => by split_ifs <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The signed inner product of any vector with itself equals the ambient dimension `d`. -/
theorem signDot_self {d : ℕ} (x : Fin d → Bool) : signDot x x = (d : ℤ) := by
  simp [signDot]

theorem signDot_xor_right {d : ℕ} (x y z : Fin d → Bool) :
    signDot (fun i => xor (x i) (z i)) (fun i => xor (y i) (z i)) = signDot x y := by
  unfold signDot
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [hx, hy, hz]

theorem signDot_eq_sum_mul {d : ℕ} (x y : Fin d → Bool) :
    (signDot x y : ℝ) =
      ∑ i : Fin d, (if x i then (1 : ℝ) else -1) * (if y i then (1 : ℝ) else -1) := by
  unfold signDot
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> norm_num

theorem inner_signVec {d : ℕ} (x y : Fin d → Bool) :
    ⟪signVec x, signVec y⟫ = (signDot x y : ℝ) := by
  rw [PiLp.inner_apply, signDot_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [signVec, mul_comm]

theorem norm_sq_signVec {d : ℕ} (x : Fin d → Bool) :
    ‖signVec x‖ ^ 2 = (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_signVec]
  unfold signDot
  simp

end SignVecDefs

/-! ### Discrete Talagrand Convex-Distance Inequality on `{0, 1}^d` -/

section DiscreteTalagrand

private def convexDistSet {d : ℕ} (A : Finset (Fin d → Bool)) (x : Fin d → Bool) : Set ℝ :=
  {v : ℝ | ∃ w : (Fin d → Bool) → ℝ,
    (∀ y ∈ A, 0 ≤ w y) ∧ (∑ y ∈ A, w y = 1) ∧
    v = ∑ i : Fin d, (∑ y ∈ A, if x i ≠ y i then w y else 0) ^ 2}

private noncomputable def convexDistSq {d : ℕ} (A : Finset (Fin d → Bool))
    (x : Fin d → Bool) : ℝ :=
  sInf (convexDistSet A x)

private theorem convexDistSet_bddBelow {d : ℕ} (A : Finset (Fin d → Bool)) (x : Fin d → Bool) :
    BddBelow (convexDistSet A x) := by
  refine ⟨0, ?_⟩
  rintro v ⟨w, _, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem convexDistSet_nonempty {d : ℕ} {A : Finset (Fin d → Bool)} (hA : A.Nonempty)
    (x : Fin d → Bool) : (convexDistSet A x).Nonempty := by
  classical
  obtain ⟨y0, hy0⟩ := hA
  refine ⟨_, fun y => if y = y0 then 1 else 0, fun y _ => by dsimp only; split_ifs <;> norm_num,
    ?_, rfl⟩
  simp [hy0]

private theorem convexDistSq_nonneg {d : ℕ} {A : Finset (Fin d → Bool)} (hA : A.Nonempty)
    (x : Fin d → Bool) : 0 ≤ convexDistSq A x :=
  le_csInf (convexDistSet_nonempty hA x) fun _ ⟨_, _, _, hv⟩ =>
    hv ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Key 1-variable calculus inequality in Talagrand's induction: for `0 < x ≤ 1`,
`exp ((1 - x)^2 / 4) * x ^ (1 - x) ≤ x * (3 - x) / (1 + x)`. -/
private theorem talagrand_one_var {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.exp ((1 - x) ^ 2 / 4) * x ^ (1 - x) ≤ x * (3 - x) / (1 + x) := by
  let t := 1 - x
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  have hphi : 0 ≤ (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2 := by
    let φ : ℝ → ℝ := fun u => (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
    have hderiv (u : ℝ) (hu : u < 1) : HasDerivAt φ (-Real.log (1 - u) - u) u := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have h1_ne : 1 - u ≠ 0 := by linarith
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - u)) u :=
        h1.log h1_ne
      have h3 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
          ((-1) * Real.log (1 - u) + (1 - u) * ((-1) / (1 - u))) u := h1.mul h2
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
        have h := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
        convert h using 1; norm_num
      have h5 : HasDerivAt φ
          (((-1) * Real.log (1 - u) + (1 - u) * ((-1) / (1 - u))) + 1 - u) u :=
        (h3.add (hasDerivAt_id u)).sub hsq
      convert h5 using 1
      field_simp [h1_ne]; ring
    have hmono : MonotoneOn φ (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hderiv u hu.2).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Ico] at hu
          exact (hderiv u hu.2).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ico] at hu
          rw [(hderiv u hu.2).deriv]
          have hpos : 0 < 1 - u := by linarith [hu.2]
          have hlog := Real.log_le_sub_one_of_pos hpos
          linarith)
    have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    simpa [φ] using h0
  have hpsi : 0 ≤ Real.log (2 + t) - Real.log (2 - t) - t := by
    let ψ : ℝ → ℝ := fun u => Real.log (2 + u) - Real.log (2 - u) - u
    have hderiv (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
        HasDerivAt ψ (u ^ 2 / (4 - u ^ 2)) u := by
      have ha : HasDerivAt (fun s : ℝ => 2 + s) 1 u := by
        simpa using (hasDerivAt_id u).const_add (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => 2 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (2 : ℝ)
      have hne1 : 2 + u ≠ 0 := by linarith
      have hne2 : 2 - u ≠ 0 := by linarith
      have h5 : HasDerivAt ψ (1 / (2 + u) - (-1) / (2 - u) - 1) u :=
        ((ha.log hne1).sub (hb.log hne2)).sub (hasDerivAt_id u)
      convert h5 using 1
      have hne3 : 4 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hne1, hne2, hne3]; ring
    have hmono : MonotoneOn ψ (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hderiv u hu.1 hu.2).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Ico] at hu
          exact (hderiv u hu.1.le hu.2).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ico] at hu
          rw [(hderiv u hu.1.le hu.2).deriv]
          have hden : 0 < 4 - u ^ 2 := by nlinarith [hu.1, hu.2]
          exact div_nonneg (sq_nonneg u) hden.le)
    have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    simpa [ψ] using h0
  have hlog_ineq : t ^ 2 / 4 ≤ (1 - t) * Real.log (1 - t) + Real.log ((2 + t) / (2 - t)) := by
    rw [Real.log_div (by linarith) (by linarith)]
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  have hx_eq : 1 - t = x := by dsimp only [t]; ring
  rw [Real.exp_add, Real.exp_log (div_pos (by linarith) (by linarith)), hx_eq] at hexp
  have hexp_rpow : Real.exp (x * Real.log x) = x ^ x := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  rw [hexp_rpow] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx0.le t)
  have hrpow_add : x ^ x * ((2 + t) / (2 - t)) * x ^ t = x * (3 - x) / (1 + x) := by
    have h1 : x ^ x * x ^ t = x := by
      rw [← Real.rpow_add hx0, show x + t = 1 by dsimp only [t]; ring, Real.rpow_one]
    have h2 : 2 + t = 3 - x := by dsimp only [t]; ring
    have h3 : 2 - t = 1 + x := by dsimp only [t]; ring
    rw [h2, h3]
    calc x ^ x * ((3 - x) / (1 + x)) * x ^ t
        = (x ^ x * x ^ t) * ((3 - x) / (1 + x)) := by ring
      _ = x * (3 - x) / (1 + x) := by rw [h1, mul_div_assoc]
  simpa only [t, hrpow_add] using hmul

/-- Finite-sum Hölder inequality for positive functions via weighted AM–GM. -/
private theorem sum_rpow_mul_rpow_le {α : Type*} [Fintype α] [Nonempty α] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (u v : α → ℝ) (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) :
    (∑ x : α, u x ^ (1 - lam) * v x ^ lam) ≤
      (∑ x : α, u x) ^ (1 - lam) * (∑ x : α, v x) ^ lam := by
  have hU : 0 < ∑ x : α, u x := Finset.sum_pos (fun x _ => hu x) Finset.univ_nonempty
  have hV : 0 < ∑ x : α, v x := Finset.sum_pos (fun x _ => hv x) Finset.univ_nonempty
  have hpt (x : α) :
      (u x / ∑ y, u y) ^ (1 - lam) * (v x / ∑ y, v y) ^ lam ≤
        (1 - lam) * (u x / ∑ y, u y) + lam * (v x / ∑ y, v y) :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) h0
      (div_nonneg (hu x).le hU.le) (div_nonneg (hv x).le hV.le) (by ring)
  have hsum : ∑ x : α, (u x / ∑ y, u y) ^ (1 - lam) * (v x / ∑ y, v y) ^ lam ≤ 1 := by
    calc ∑ x : α, (u x / ∑ y, u y) ^ (1 - lam) * (v x / ∑ y, v y) ^ lam
        ≤ ∑ x : α, ((1 - lam) * (u x / ∑ y, u y) + lam * (v x / ∑ y, v y)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (1 - lam) * ((∑ x : α, u x) / ∑ y, u y) + lam * ((∑ x : α, v x) / ∑ y, v y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.sum_div]
      _ = 1 := by rw [div_self hU.ne', div_self hV.ne']; ring
  have hlhs : ∑ x : α, (u x / ∑ y, u y) ^ (1 - lam) * (v x / ∑ y, v y) ^ lam =
      (∑ x : α, u x ^ (1 - lam) * v x ^ lam) /
        ((∑ y, u y) ^ (1 - lam) * (∑ y, v y) ^ lam) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.div_rpow (hu x).le hU.le, Real.div_rpow (hv x).le hV.le]
    ring
  rw [hlhs, div_le_one (mul_pos (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hV _))] at hsum
  exact hsum

/-- **Talagrand's Exponential Moment Inequality on `{0, 1}^d`**: for every nonempty
`A ⊆ (Fin d → Bool)`, `(1 / 2 ^ d) ∑_x exp (D_A(x) / 4) ≤ 2 ^ d / |A|`. -/
private theorem talagrand_convexDistSq_exp_avg_le :
    ∀ {d : ℕ} (A : Finset (Fin d → Bool)), A.Nonempty →
      (∑ x : Fin d → Bool, Real.exp (convexDistSq A x / 4)) / (2 : ℝ) ^ d ≤
        (2 : ℝ) ^ d / (A.card : ℝ)
  | 0, A, hA => by
    have hA1 : A.card = 1 := by
      have hle : A.card ≤ 1 := (Finset.card_le_univ A).trans_eq (by simp)
      have hpos : 1 ≤ A.card := hA.card_pos
      omega
    have hdist (x : Fin 0 → Bool) : convexDistSq A x = 0 := by
      apply le_antisymm
      · obtain ⟨y0, hy0⟩ := hA
        refine csInf_le (convexDistSet_bddBelow A x) ⟨fun y => if y = y0 then 1 else 0,
          fun y _ => by dsimp only; split_ifs <;> norm_num, by simp [hy0], by simp⟩
      · exact convexDistSq_nonneg hA x
    simp [hA1, hdist]
  | d + 1, A, hA => by
    classical
    let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨b, x'⟩ => Prod.ext rfl (funext fun j => rfl) }
    let slice (b : Bool) : Finset (Fin d → Bool) :=
      Finset.univ.filter fun x' => Fin.cons b x' ∈ A
    have hA_sum (f : (Fin (d + 1) → Bool) → ℝ) :
        ∑ y ∈ A, f y =
          (∑ x' ∈ slice false, f (Fin.cons false x')) +
          (∑ x' ∈ slice true, f (Fin.cons true x')) := by
      have h1 : ∑ y ∈ A, f y = ∑ y : Fin (d + 1) → Bool, if y ∈ A then f y else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      have h2 := Fintype.sum_equiv e
        (fun y => if y ∈ A then f y else 0)
        (fun p => if e.symm p ∈ A then f (e.symm p) else 0)
        (fun y => by simp [e.symm_apply_apply])
      rw [h2, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp only [e, Equiv.coe_fn_symm_mk]
      congr 1 <;> rw [← Finset.sum_filter]
    have hcard_split : (A.card : ℝ) = ((slice false).card : ℝ) + ((slice true).card : ℝ) := by
      have h := hA_sum (fun _ => (1 : ℝ))
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hsum_split (f : (Fin (d + 1) → Bool) → ℝ) :
        (∑ x : Fin (d + 1) → Bool, f x) / (2 : ℝ) ^ (d + 1) =
          ((∑ x' : Fin d → Bool, f (Fin.cons false x')) / (2 : ℝ) ^ d +
           (∑ x' : Fin d → Bool, f (Fin.cons true x')) / (2 : ℝ) ^ d) / 2 := by
      have h2 := Fintype.sum_equiv e f (fun p => f (e.symm p))
        (fun y => by simp [e.symm_apply_apply])
      rw [h2, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, pow_succ]
      simp only [e, Equiv.coe_fn_symm_mk]
      ring
    have hdist_from_slice (b c : Bool) (hc : (slice c).Nonempty) (x' : Fin d → Bool) :
        convexDistSq A (Fin.cons b x') ≤
          (if b ≠ c then (1 : ℝ) else 0) + convexDistSq (slice c) x' := by
      have hsub : convexDistSq A (Fin.cons b x') - (if b ≠ c then (1 : ℝ) else 0) ≤
          convexDistSq (slice c) x' := by
        refine le_csInf (convexDistSet_nonempty hc x') ?_
        rintro v ⟨w, hw_nn, hw_sum, rfl⟩
        rw [sub_le_iff_le_add']
        let wA (y : Fin (d + 1) → Bool) : ℝ := if y 0 = c then w (fun i => y i.succ) else 0
        have hwA_nn : ∀ y ∈ A, 0 ≤ wA y := fun y hy => by
          dsimp only [wA]
          split_ifs with h0
          · refine hw_nn _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
            have hcons : Fin.cons c (fun i => y i.succ) = y := by
              funext i; refine Fin.cases h0.symm (fun j => rfl) i
            rwa [hcons]
          · exact le_rfl
        have hwA_sum : ∑ y ∈ A, wA y = 1 := by
          rw [hA_sum]
          cases c <;> simp [wA, hw_sum]
        have hval : (∑ i : Fin (d + 1),
              (∑ y ∈ A, if (Fin.cons (α := fun _ => Bool) b x') i ≠ y i then wA y else 0) ^ 2) =
            (if b ≠ c then (1 : ℝ) else 0) +
            ∑ i : Fin d, (∑ y' ∈ slice c, if x' i ≠ y' i then w y' else 0) ^ 2 := by
          rw [Fin.sum_univ_succ]
          congr 1
          · rw [hA_sum]
            cases b <;> cases c <;> simp [wA, hw_sum]
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [hA_sum]
            cases c <;> simp [wA]
        exact (csInf_le (convexDistSet_bddBelow A _) ⟨wA, hwA_nn, hwA_sum, rfl⟩).trans_eq hval
      linarith
    have hdist_mix (b : Bool) (hb : (slice b).Nonempty) (hnb : (slice (!b)).Nonempty)
        {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x' : Fin d → Bool) :
        convexDistSq A (Fin.cons b x') ≤
          lam ^ 2 + (1 - lam) * convexDistSq (slice b) x' + lam * convexDistSq (slice (!b)) x' := by
      have hstep1 : ∀ v1 ∈ convexDistSet (slice b) x', ∀ v2 ∈ convexDistSet (slice (!b)) x',
          convexDistSq A (Fin.cons b x') ≤ lam ^ 2 + (1 - lam) * v1 + lam * v2 := by
        rintro v1 ⟨w1, hw1_nn, hw1_sum, rfl⟩ v2 ⟨w2, hw2_nn, hw2_sum, rfl⟩
        let wA (y : Fin (d + 1) → Bool) : ℝ :=
          if y 0 = b then (1 - lam) * w1 (fun i => y i.succ)
          else lam * w2 (fun i => y i.succ)
        have hwA_nn : ∀ y ∈ A, 0 ≤ wA y := fun y hy => by
          dsimp only [wA]
          split_ifs with h0b
          · refine mul_nonneg (by linarith) (hw1_nn _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))
            have hcons : Fin.cons b (fun i => y i.succ) = y := by
              funext i; refine Fin.cases h0b.symm (fun j => rfl) i
            rwa [hcons]
          · refine mul_nonneg h0 (hw2_nn _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))
            have hnb0 : y 0 = !b := by cases hb0 : y 0 <;> cases b <;> simp_all
            have hcons : Fin.cons (!b) (fun i => y i.succ) = y := by
              funext i; refine Fin.cases hnb0.symm (fun j => rfl) i
            rwa [hcons]
        have hwA_sum : ∑ y ∈ A, wA y = 1 := by
          rw [hA_sum]
          cases b
          · simp only [Bool.not_false] at hw2_sum
            simp only [wA, Fin.cons_zero, Fin.cons_succ, ite_true, Bool.true_eq_false, ite_false,
              ← Finset.mul_sum, hw1_sum, hw2_sum]
            ring
          · simp only [Bool.not_true] at hw2_sum
            simp only [wA, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ite_false, ite_true,
              ← Finset.mul_sum, hw1_sum, hw2_sum]
            ring
        have hle_val : (∑ i : Fin (d + 1),
              (∑ y ∈ A, if (Fin.cons (α := fun _ => Bool) b x') i ≠ y i then wA y else 0) ^ 2) ≤
            lam ^ 2 +
            (1 - lam) * (∑ i : Fin d, (∑ y' ∈ slice b, if x' i ≠ y' i then w1 y' else 0) ^ 2) +
            lam * (∑ i : Fin d, (∑ y' ∈ slice (!b), if x' i ≠ y' i then w2 y' else 0) ^ 2) := by
          rw [Fin.sum_univ_succ, Finset.mul_sum, Finset.mul_sum, add_assoc,
            ← Finset.sum_add_distrib]
          refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
          · rw [hA_sum]
            cases b
            · simp only [Bool.not_false] at hw2_sum
              simp [wA, ← Finset.mul_sum, hw2_sum]
            · simp only [Bool.not_true] at hw2_sum
              simp [wA, ← Finset.mul_sum, hw2_sum]
          · have hsplit_i :
                (∑ y ∈ A, if (Fin.cons (α := fun _ => Bool) b x') i.succ ≠ y i.succ then
                  wA y else 0) =
                  (1 - lam) * (∑ y' ∈ slice b, if x' i ≠ y' i then w1 y' else 0) +
                  lam * (∑ y' ∈ slice (!b), if x' i ≠ y' i then w2 y' else 0) := by
              rw [hA_sum]
              cases b
              · simp only [Fin.cons_succ, wA, Fin.cons_zero, ite_true, Bool.true_eq_false,
                  ite_false, Bool.not_false, Finset.mul_sum, mul_ite, mul_zero]
              · simp only [Fin.cons_succ, wA, Fin.cons_zero, Bool.false_eq_true, ite_false,
                  ite_true, Bool.not_true, Finset.mul_sum, mul_ite, mul_zero, add_comm]
            rw [hsplit_i]
            have hsq_conv (a c : ℝ) : ((1 - lam) * a + lam * c) ^ 2 ≤
                (1 - lam) * a ^ 2 + lam * c ^ 2 := by
              have hdiff : (1 - lam) * a ^ 2 + lam * c ^ 2 - ((1 - lam) * a + lam * c) ^ 2 =
                  lam * (1 - lam) * (a - c) ^ 2 := by ring
              have hnn : 0 ≤ lam * (1 - lam) * (a - c) ^ 2 := by
                have : 0 ≤ 1 - lam := by linarith
                positivity
              linarith
            exact hsq_conv _ _
        exact (csInf_le (convexDistSet_bddBelow A _) ⟨wA, hwA_nn, hwA_sum, rfl⟩).trans hle_val
      by_cases hlam0 : lam = 0
      · subst hlam0
        simpa using hdist_from_slice b b hb x'
      · by_cases hlam1 : lam = 1
        · subst hlam1
          have hne : b ≠ !b := by cases b <;> decide
          simpa [hne] using hdist_from_slice b (!b) hnb x'
        · have hlam_pos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hlam0)
          have h1mlam_pos : 0 < 1 - lam := by linarith [lt_of_le_of_ne h1 hlam1]
          have hfixed_v1 (v1 : ℝ) (hv1 : v1 ∈ convexDistSet (slice b) x') :
              (convexDistSq A (Fin.cons b x') - lam ^ 2 - (1 - lam) * v1) / lam ≤
                convexDistSq (slice (!b)) x' := by
            refine le_csInf (convexDistSet_nonempty hnb x') fun v2 hv2 => ?_
            rw [div_le_iff₀ hlam_pos]
            linarith [hstep1 v1 hv1 v2 hv2]
          have hstep2 : (convexDistSq A (Fin.cons b x') - lam ^ 2 -
                lam * convexDistSq (slice (!b)) x') / (1 - lam) ≤ convexDistSq (slice b) x' := by
            refine le_csInf (convexDistSet_nonempty hb x') fun v1 hv1 => ?_
            rw [div_le_iff₀ h1mlam_pos]
            have := (div_le_iff₀ hlam_pos).mp (hfixed_v1 v1 hv1)
            linarith
          have := (div_le_iff₀ h1mlam_pos).mp hstep2
          linarith
    by_cases h0ne : (slice false).Nonempty
    · by_cases h1ne : (slice true).Nonempty
      · have ih0 := talagrand_convexDistSq_exp_avg_le (slice false) h0ne
        have ih1 := talagrand_convexDistSq_exp_avg_le (slice true) h1ne
        let p0 : ℝ := ((slice false).card : ℝ) / (2 : ℝ) ^ d
        let p1 : ℝ := ((slice true).card : ℝ) / (2 : ℝ) ^ d
        have hp0_pos : 0 < p0 := div_pos (Nat.cast_pos.mpr h0ne.card_pos) (by positivity)
        have hp1_pos : 0 < p1 := div_pos (Nat.cast_pos.mpr h1ne.card_pos) (by positivity)
        have hih0 : (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice false) x' / 4)) /
            (2 : ℝ) ^ d ≤ p0⁻¹ := by simpa only [p0, inv_div] using ih0
        have hih1 : (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice true) x' / 4)) /
            (2 : ℝ) ^ d ≤ p1⁻¹ := by simpa only [p1, inv_div] using ih1
        have havg_mix (b : Bool) (hb : (slice b).Nonempty) (hnb : (slice (!b)).Nonempty)
            {pb pnb : ℝ} (hpb : 0 < pb) (hpnb : 0 < pnb)
            (hihb : (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice b) x' / 4)) /
              (2 : ℝ) ^ d ≤ pb⁻¹)
            (hihnb : (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice (!b)) x' / 4)) /
              (2 : ℝ) ^ d ≤ pnb⁻¹)
            {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
            (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons b x') / 4)) / (2 : ℝ) ^ d ≤
              Real.exp (lam ^ 2 / 4) * pb⁻¹ ^ (1 - lam) * pnb⁻¹ ^ lam := by
          have hpt (x' : Fin d → Bool) :
              Real.exp (convexDistSq A (Fin.cons b x') / 4) ≤
                Real.exp (lam ^ 2 / 4) *
                  ((Real.exp (convexDistSq (slice b) x' / 4)) ^ (1 - lam) *
                   (Real.exp (convexDistSq (slice (!b)) x' / 4)) ^ lam) := by
            have h1 := Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (hdist_mix b hb hnb hl0 hl1 x')
                (by norm_num : (0 : ℝ) ≤ 4))
            refine h1.trans_eq ?_
            rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          have hhold := sum_rpow_mul_rpow_le hl0 hl1
            (fun x' : Fin d → Bool => Real.exp (convexDistSq (slice b) x' / 4))
            (fun x' : Fin d → Bool => Real.exp (convexDistSq (slice (!b)) x' / 4))
            (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
          have hdiv_hold :
              (∑ x' : Fin d → Bool,
                Real.exp (convexDistSq (slice b) x' / 4) ^ (1 - lam) *
                Real.exp (convexDistSq (slice (!b)) x' / 4) ^ lam) / (2 : ℝ) ^ d ≤
              pb⁻¹ ^ (1 - lam) * pnb⁻¹ ^ lam := by
            have hpow2 : ((2 : ℝ) ^ d) ^ (1 - lam) * ((2 : ℝ) ^ d) ^ lam = (2 : ℝ) ^ d := by
              rw [← Real.rpow_add (by positivity), show (1 - lam) + lam = 1 by ring, Real.rpow_one]
            calc (∑ x' : Fin d → Bool,
                    Real.exp (convexDistSq (slice b) x' / 4) ^ (1 - lam) *
                    Real.exp (convexDistSq (slice (!b)) x' / 4) ^ lam) / (2 : ℝ) ^ d
                ≤ ((∑ x', Real.exp (convexDistSq (slice b) x' / 4)) ^ (1 - lam) *
                   (∑ x', Real.exp (convexDistSq (slice (!b)) x' / 4)) ^ lam) / (2 : ℝ) ^ d :=
                  div_le_div_of_nonneg_right hhold (by positivity)
              _ = ((∑ x', Real.exp (convexDistSq (slice b) x' / 4)) / (2 : ℝ) ^ d) ^ (1 - lam) *
                  ((∑ x', Real.exp (convexDistSq (slice (!b)) x' / 4)) / (2 : ℝ) ^ d) ^ lam := by
                  rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
                      (by positivity),
                    Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
                      (by positivity),
                    div_mul_div_comm, hpow2]
              _ ≤ pb⁻¹ ^ (1 - lam) * pnb⁻¹ ^ lam :=
                  mul_le_mul (Real.rpow_le_rpow (by positivity) hihb (by linarith))
                    (Real.rpow_le_rpow (by positivity) hihnb hl0) (by positivity) (by positivity)
          calc (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons b x') / 4)) / (2 : ℝ) ^ d
              ≤ (∑ x' : Fin d → Bool, Real.exp (lam ^ 2 / 4) *
                  (Real.exp (convexDistSq (slice b) x' / 4) ^ (1 - lam) *
                   Real.exp (convexDistSq (slice (!b)) x' / 4) ^ lam)) / (2 : ℝ) ^ d :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ => hpt x') (by positivity)
            _ = Real.exp (lam ^ 2 / 4) *
                ((∑ x' : Fin d → Bool,
                  Real.exp (convexDistSq (slice b) x' / 4) ^ (1 - lam) *
                  Real.exp (convexDistSq (slice (!b)) x' / 4) ^ lam) / (2 : ℝ) ^ d) := by
                rw [← Finset.mul_sum, mul_div_assoc]
            _ ≤ Real.exp (lam ^ 2 / 4) * (pb⁻¹ ^ (1 - lam) * pnb⁻¹ ^ lam) :=
                mul_le_mul_of_nonneg_left hdiv_hold (Real.exp_pos _).le
            _ = Real.exp (lam ^ 2 / 4) * pb⁻¹ ^ (1 - lam) * pnb⁻¹ ^ lam := (mul_assoc _ _ _).symm
        have hrhs_eq : (2 : ℝ) ^ (d + 1) / (A.card : ℝ) = 2 / (p0 + p1) := by
          simp only [p0, p1, ← add_div, ← hcard_split, pow_succ]
          field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity),
            (Nat.cast_pos.mpr hA.card_pos).ne']
        rw [hsum_split, hrhs_eq]
        have hpair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
            (Real.exp ((1 - u / v) ^ 2 / 4) * u⁻¹ ^ (1 - (1 - u / v)) * v⁻¹ ^ (1 - u / v) + v⁻¹) /
              2 ≤ 2 / (u + v) := by
          let r := u / v
          have hr0 : 0 < r := div_pos hu hv
          have hr1 : r ≤ 1 := (div_le_one hv).mpr huv
          have h1var := talagrand_one_var hr0 hr1
          have hpow_eq : u⁻¹ ^ (1 - (1 - r)) * v⁻¹ ^ (1 - r) = u⁻¹ * r ^ (1 - r) := by
            have h1 : 1 - (1 - r) = r := by ring
            have h2 : u⁻¹ = r⁻¹ * v⁻¹ := by dsimp only [r]; field_simp [hu.ne', hv.ne']
            have h3 : r⁻¹ ^ r = r⁻¹ * r ^ (1 - r) := by
              rw [Real.inv_rpow hr0.le]
              have hrpow : r ^ (1 - r) * r ^ r = r := by
                rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_one]
              field_simp [(Real.rpow_pos_of_pos hr0 r).ne', hr0.ne']
              linarith
            calc u⁻¹ ^ (1 - (1 - r)) * v⁻¹ ^ (1 - r)
                = (r⁻¹ * v⁻¹) ^ r * v⁻¹ ^ (1 - r) := by rw [h1, h2]
              _ = r⁻¹ ^ r * (v⁻¹ ^ r * v⁻¹ ^ (1 - r)) := by
                  rw [Real.mul_rpow (inv_nonneg.mpr hr0.le) (inv_nonneg.mpr hv.le), mul_assoc]
              _ = r⁻¹ ^ r * v⁻¹ := by
                  rw [← Real.rpow_add (inv_pos.mpr hv), show r + (1 - r) = 1 by ring, Real.rpow_one]
              _ = (r⁻¹ * v⁻¹) * r ^ (1 - r) := by rw [h3]; ring
              _ = u⁻¹ * r ^ (1 - r) := by rw [← h2]
          have hfirst : Real.exp ((1 - r) ^ 2 / 4) * u⁻¹ ^ (1 - (1 - r)) * v⁻¹ ^ (1 - r) ≤
              u⁻¹ * (r * (3 - r) / (1 + r)) := by
            rw [mul_assoc (Real.exp _), hpow_eq]
            calc Real.exp ((1 - r) ^ 2 / 4) * (u⁻¹ * r ^ (1 - r))
                = u⁻¹ * (Real.exp ((1 - r) ^ 2 / 4) * r ^ (1 - r)) := by ring
              _ ≤ u⁻¹ * (r * (3 - r) / (1 + r)) :=
                  mul_le_mul_of_nonneg_left h1var (inv_nonneg.mpr hu.le)
          have hcomb : u⁻¹ * (r * (3 - r) / (1 + r)) + v⁻¹ = 4 / (u + v) := by
            dsimp only [r]
            have huv_pos : 0 < u + v := by linarith
            have h1r : 1 + u / v ≠ 0 := by positivity
            field_simp [hu.ne', hv.ne', huv_pos.ne', h1r]
            ring
          dsimp only [r] at hfirst hcomb
          have hhalf : (4 / (u + v)) / 2 = 2 / (u + v) := by ring
          linarith
        rcases le_total p0 p1 with h01 | h10
        · have h_f := havg_mix false h0ne h1ne hp0_pos hp1_pos hih0 hih1
            (lam := 1 - p0 / p1) (by rw [sub_nonneg, div_le_one hp1_pos]; exact h01)
            (by linarith [div_pos hp0_pos hp1_pos])
          have h_t : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons true x') / 4)) /
              (2 : ℝ) ^ d ≤ p1⁻¹ := by
            calc (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons true x') / 4)) /
                    (2 : ℝ) ^ d
                ≤ (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice true) x' / 4)) /
                    (2 : ℝ) ^ d :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ =>
                    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                      (by simpa using hdist_from_slice true true h1ne x') (by norm_num)))
                    (by positivity)
              _ ≤ p1⁻¹ := hih1
          linarith [hpair hp0_pos hp1_pos h01]
        · have h_t := havg_mix true h1ne h0ne hp1_pos hp0_pos hih1 hih0
            (lam := 1 - p1 / p0) (by rw [sub_nonneg, div_le_one hp0_pos]; exact h10)
            (by linarith [div_pos hp1_pos hp0_pos])
          have h_f : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons false x') / 4)) /
              (2 : ℝ) ^ d ≤ p0⁻¹ := by
            calc (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons false x') / 4)) /
                    (2 : ℝ) ^ d
                ≤ (∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice false) x' / 4)) /
                    (2 : ℝ) ^ d :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ =>
                    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                      (by simpa using hdist_from_slice false false h0ne x') (by norm_num)))
                    (by positivity)
              _ ≤ p0⁻¹ := hih0
          have hp := hpair hp1_pos hp0_pos h10
          rw [add_comm p1 p0] at hp
          linarith
      · have h1emp : slice true = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1ne
        have hcard_eq : (A.card : ℝ) = ((slice false).card : ℝ) := by
          rw [hcard_split, h1emp, Finset.card_empty, Nat.cast_zero, add_zero]
        have ih0 := talagrand_convexDistSq_exp_avg_le (slice false) h0ne
        have h_f : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons false x') / 4)) /
            (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d / ((slice false).card : ℝ) :=
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ =>
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (by simpa using hdist_from_slice false false h0ne x') (by norm_num)))
            (by positivity)).trans ih0
        have h_t : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons true x') / 4)) /
            (2 : ℝ) ^ d ≤ Real.exp (1 / 4) * ((2 : ℝ) ^ d / ((slice false).card : ℝ)) := by
          have hpt (x' : Fin d → Bool) :
              Real.exp (convexDistSq A (Fin.cons true x') / 4) ≤
                Real.exp (1 / 4) * Real.exp (convexDistSq (slice false) x' / 4) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have := hdist_from_slice true false h0ne x'
            simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ite_true] at this
            linarith
          calc (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons true x') / 4)) /
                  (2 : ℝ) ^ d
              ≤ (∑ x' : Fin d → Bool,
                  Real.exp (1 / 4) * Real.exp (convexDistSq (slice false) x' / 4)) / (2 : ℝ) ^ d :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ => hpt x') (by positivity)
            _ = Real.exp (1 / 4) *
                ((∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice false) x' / 4)) /
                  (2 : ℝ) ^ d) := by rw [← Finset.mul_sum, mul_div_assoc]
            _ ≤ Real.exp (1 / 4) * ((2 : ℝ) ^ d / ((slice false).card : ℝ)) :=
                mul_le_mul_of_nonneg_left ih0 (Real.exp_pos _).le
        have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
          have h := Real.exp_one_lt_d9
          have h4 : (1 / 4 : ℝ) ≤ 1 := by norm_num
          linarith [Real.exp_le_exp.mpr h4]
        rw [hsum_split, hcard_eq, pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ d / ((slice false).card : ℝ) :=
          div_pos (by positivity) (Nat.cast_pos.mpr h0ne.card_pos)
        have hrhs : (2 : ℝ) ^ d * 2 / ((slice false).card : ℝ) =
            2 * ((2 : ℝ) ^ d / ((slice false).card : ℝ)) := by ring
        rw [hrhs]
        nlinarith
    · have h0emp : slice false = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0ne
      have h1ne : (slice true).Nonempty := by
        by_contra h1emp
        have h1e := Finset.not_nonempty_iff_eq_empty.mp h1emp
        rw [h0emp, h1e, Finset.card_empty, Nat.cast_zero, add_zero] at hcard_split
        have : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
        linarith
      have hcard_eq : (A.card : ℝ) = ((slice true).card : ℝ) := by
        rw [hcard_split, h0emp, Finset.card_empty, Nat.cast_zero, zero_add]
      have ih1 := talagrand_convexDistSq_exp_avg_le (slice true) h1ne
      have h_t : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons true x') / 4)) /
          (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d / ((slice true).card : ℝ) :=
        (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ =>
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by simpa using hdist_from_slice true true h1ne x') (by norm_num)))
          (by positivity)).trans ih1
      have h_f : (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons false x') / 4)) /
          (2 : ℝ) ^ d ≤ Real.exp (1 / 4) * ((2 : ℝ) ^ d / ((slice true).card : ℝ)) := by
        have hpt (x' : Fin d → Bool) :
            Real.exp (convexDistSq A (Fin.cons false x') / 4) ≤
              Real.exp (1 / 4) * Real.exp (convexDistSq (slice true) x' / 4) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := hdist_from_slice false true h1ne x'
          simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ite_true] at this
          linarith
        calc (∑ x' : Fin d → Bool, Real.exp (convexDistSq A (Fin.cons false x') / 4)) /
                (2 : ℝ) ^ d
            ≤ (∑ x' : Fin d → Bool,
                Real.exp (1 / 4) * Real.exp (convexDistSq (slice true) x' / 4)) / (2 : ℝ) ^ d :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun x' _ => hpt x') (by positivity)
          _ = Real.exp (1 / 4) *
              ((∑ x' : Fin d → Bool, Real.exp (convexDistSq (slice true) x' / 4)) /
                (2 : ℝ) ^ d) := by rw [← Finset.mul_sum, mul_div_assoc]
          _ ≤ Real.exp (1 / 4) * ((2 : ℝ) ^ d / ((slice true).card : ℝ)) :=
              mul_le_mul_of_nonneg_left ih1 (Real.exp_pos _).le
      have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
        have h := Real.exp_one_lt_d9
        have h4 : (1 / 4 : ℝ) ≤ 1 := by norm_num
        linarith [Real.exp_le_exp.mpr h4]
      rw [hsum_split, hcard_eq, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ d / ((slice true).card : ℝ) :=
        div_pos (by positivity) (Nat.cast_pos.mpr h1ne.card_pos)
      have hrhs : (2 : ℝ) ^ d * 2 / ((slice true).card : ℝ) =
          2 * ((2 : ℝ) ^ d / ((slice true).card : ℝ)) := by ring
      rw [hrhs]
      nlinarith

/-- If `‖P_W (signVec y)‖ ≤ c` for all `y ∈ A` and `c + s ≤ ‖P_W (signVec x)‖` (`s ≥ 0`), then
`s ^ 2 / 4 ≤ convexDistSq A x`. -/
private theorem sq_div_four_le_convexDistSq_of_proj {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {A : Finset (Fin d → Bool)} (hA : A.Nonempty) {c s : ℝ} (hs : 0 ≤ s)
    (hAc : ∀ y ∈ A, ‖W.starProjection (signVec y)‖ ≤ c)
    {x : Fin d → Bool} (hx : c + s ≤ ‖W.starProjection (signVec x)‖) :
    s ^ 2 / 4 ≤ convexDistSq A x := by
  refine le_csInf (convexDistSet_nonempty hA x) ?_
  rintro v ⟨w, hw_nn, hw_sum, rfl⟩
  let avg : EuclideanSpace ℝ (Fin d) := ∑ y ∈ A, w y • signVec y
  have havg_proj : ‖W.starProjection avg‖ ≤ c := by
    rw [map_sum]
    calc ‖∑ y ∈ A, W.starProjection (w y • signVec y)‖
        ≤ ∑ y ∈ A, ‖W.starProjection (w y • signVec y)‖ := norm_sum_le _ _
      _ = ∑ y ∈ A, w y * ‖W.starProjection (signVec y)‖ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [map_smul, norm_smul, Real.norm_of_nonneg (hw_nn y hy)]
      _ ≤ ∑ y ∈ A, w y * c :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hAc y hy) (hw_nn y hy)
      _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hs_le_norm : s ≤ ‖signVec x - avg‖ := by
    calc s ≤ ‖W.starProjection (signVec x)‖ - ‖W.starProjection avg‖ := by linarith
      _ ≤ ‖W.starProjection (signVec x) - W.starProjection avg‖ := norm_sub_norm_le _ _
      _ = ‖W.starProjection (signVec x - avg)‖ := by rw [map_sub]
      _ ≤ ‖W.starProjection‖ * ‖signVec x - avg‖ := W.starProjection.le_opNorm _
      _ ≤ 1 * ‖signVec x - avg‖ :=
          mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le W) (norm_nonneg _)
      _ = ‖signVec x - avg‖ := one_mul _
  have hnorm_sq : ‖signVec x - avg‖ ^ 2 =
      4 * ∑ i : Fin d, (∑ y ∈ A, if x i ≠ y i then w y else 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hcoord : (signVec x - avg) i =
        (if x i then (2 : ℝ) else -2) * ∑ y ∈ A, if x i ≠ y i then w y else 0 := by
      have havg_i : avg i = ∑ y ∈ A, w y * signVec y i := by
        simp [avg, WithLp.ofLp_sum, Finset.sum_apply]
      have hx_eq : signVec x i = (∑ y ∈ A, w y) * signVec x i := by rw [hw_sum, one_mul]
      rw [PiLp.sub_apply, havg_i, hx_eq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [signVec]
      cases x i <;> cases y i <;> simp <;> ring
    rw [hcoord, mul_pow]
    cases x i <;> norm_num
  have hsq := pow_le_pow_left₀ hs hs_le_norm 2
  rw [hnorm_sq] at hsq
  linarith

/-- Two-sided median concentration for `x ↦ ‖P_W (signVec x)‖` from discrete Talagrand. -/
private theorem talagrand_proj_two_sided {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {M : ℝ}
    (hM_le : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin d → Bool =>
        ‖W.starProjection (signVec x)‖ ≤ M).card : ℝ) / (2 : ℝ) ^ d)
    (hM_ge : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin d → Bool =>
        M ≤ ‖W.starProjection (signVec x)‖).card : ℝ) / (2 : ℝ) ^ d)
    {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun x : Fin d → Bool =>
        s ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) / (2 : ℝ) ^ d ≤
      4 * Real.exp (-(s ^ 2) / 16) := by
  classical
  let A_lo := Finset.univ.filter fun x : Fin d → Bool => ‖W.starProjection (signVec x)‖ ≤ M
  let A_hi := Finset.univ.filter fun x : Fin d → Bool => M ≤ ‖W.starProjection (signVec x)‖
  let E_up := Finset.univ.filter fun x : Fin d → Bool => M + s ≤ ‖W.starProjection (signVec x)‖
  let E_dn := Finset.univ.filter fun x : Fin d → Bool => ‖W.starProjection (signVec x)‖ ≤ M - s
  have hAlo_ne : A_lo.Nonempty := by
    by_contra hne
    have h0 : A_lo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcard0 : (A_lo.card : ℝ) / (2 : ℝ) ^ d = 0 := by simp [h0]
    have hM_le' : (1 / 2 : ℝ) ≤ (A_lo.card : ℝ) / (2 : ℝ) ^ d := hM_le
    linarith
  have hup : (E_up.card : ℝ) / (2 : ℝ) ^ d ≤ 2 * Real.exp (-(s ^ 2) / 16) := by
    have htal := talagrand_convexDistSq_exp_avg_le A_lo hAlo_ne
    have hmarkov : (E_up.card : ℝ) * Real.exp (s ^ 2 / 16) ≤
        ∑ x : Fin d → Bool, Real.exp (convexDistSq A_lo x / 4) := by
      calc (E_up.card : ℝ) * Real.exp (s ^ 2 / 16)
          = ∑ _x ∈ E_up, Real.exp (s ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ E_up, Real.exp (convexDistSq A_lo x / 4) := by
            refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
            have h1 := sq_div_four_le_convexDistSq_of_proj W hAlo_ne hs
              (fun y hy => (mem_filter.mp hy).2) (mem_filter.mp hx).2
            linarith
        _ ≤ ∑ x : Fin d → Bool, Real.exp (convexDistSq A_lo x / 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    have hinv : (2 : ℝ) ^ d / (A_lo.card : ℝ) ≤ 2 := by
      have h1 := (le_div_iff₀ (by positivity)).mp hM_le
      rw [div_le_iff₀ (Nat.cast_pos.mpr hAlo_ne.card_pos)]
      linarith
    have h1 : ((E_up.card : ℝ) / (2 : ℝ) ^ d) * Real.exp (s ^ 2 / 16) ≤ 2 := by
      calc ((E_up.card : ℝ) / (2 : ℝ) ^ d) * Real.exp (s ^ 2 / 16)
          = ((E_up.card : ℝ) * Real.exp (s ^ 2 / 16)) / (2 : ℝ) ^ d := by ring
        _ ≤ (∑ x : Fin d → Bool, Real.exp (convexDistSq A_lo x / 4)) / (2 : ℝ) ^ d :=
            div_le_div_of_nonneg_right hmarkov (by positivity)
        _ ≤ 2 := htal.trans hinv
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(s ^ 2) / 16)).le
    rw [mul_assoc, ← Real.exp_add, show s ^ 2 / 16 + -(s ^ 2) / 16 = 0 by ring, Real.exp_zero,
      mul_one] at h2
    exact h2
  have hdn : (E_dn.card : ℝ) / (2 : ℝ) ^ d ≤ 2 * Real.exp (-(s ^ 2) / 16) := by
    by_cases hEdn_ne : E_dn.Nonempty
    · have htal := talagrand_convexDistSq_exp_avg_le E_dn hEdn_ne
      have hmarkov : (A_hi.card : ℝ) * Real.exp (s ^ 2 / 16) ≤
          ∑ y : Fin d → Bool, Real.exp (convexDistSq E_dn y / 4) := by
        calc (A_hi.card : ℝ) * Real.exp (s ^ 2 / 16)
            = ∑ _y ∈ A_hi, Real.exp (s ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ A_hi, Real.exp (convexDistSq E_dn y / 4) := by
              refine Finset.sum_le_sum fun y hy => Real.exp_le_exp.mpr ?_
              have hyM : (M - s) + s ≤ ‖W.starProjection (signVec y)‖ := by
                linarith [(mem_filter.mp hy).2]
              have h1 := sq_div_four_le_convexDistSq_of_proj W hEdn_ne hs
                (fun x hx => (mem_filter.mp hx).2) hyM
              linarith
          _ ≤ ∑ y : Fin d → Bool, Real.exp (convexDistSq E_dn y / 4) :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      have h1 : (1 / 2 : ℝ) * Real.exp (s ^ 2 / 16) ≤ (2 : ℝ) ^ d / (E_dn.card : ℝ) := by
        calc (1 / 2 : ℝ) * Real.exp (s ^ 2 / 16)
            ≤ ((A_hi.card : ℝ) / (2 : ℝ) ^ d) * Real.exp (s ^ 2 / 16) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.exp_pos _).le
          _ = ((A_hi.card : ℝ) * Real.exp (s ^ 2 / 16)) / (2 : ℝ) ^ d := by ring
          _ ≤ (∑ y : Fin d → Bool, Real.exp (convexDistSq E_dn y / 4)) / (2 : ℝ) ^ d :=
              div_le_div_of_nonneg_right hmarkov (by positivity)
          _ ≤ (2 : ℝ) ^ d / (E_dn.card : ℝ) := htal
      have hEdn_pos : (0 : ℝ) < (E_dn.card : ℝ) := Nat.cast_pos.mpr hEdn_ne.card_pos
      have h2 := mul_le_mul_of_nonneg_left h1 hEdn_pos.le
      rw [mul_div_cancel₀ _ hEdn_pos.ne'] at h2
      have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
      rw [div_self (by positivity : (2 : ℝ) ^ d ≠ 0)] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(s ^ 2) / 16)).le
      have hlhs : (E_dn.card : ℝ) * (1 / 2 * Real.exp (s ^ 2 / 16)) / (2 : ℝ) ^ d *
          Real.exp (-(s ^ 2) / 16) = (1 / 2 : ℝ) * ((E_dn.card : ℝ) / (2 : ℝ) ^ d) := by
        have hce : Real.exp (s ^ 2 / 16) * Real.exp (-(s ^ 2) / 16) = 1 := by
          rw [← Real.exp_add, show s ^ 2 / 16 + -(s ^ 2) / 16 = 0 by ring, Real.exp_zero]
        calc (E_dn.card : ℝ) * (1 / 2 * Real.exp (s ^ 2 / 16)) / (2 : ℝ) ^ d *
                Real.exp (-(s ^ 2) / 16)
            = (1 / 2 : ℝ) * ((E_dn.card : ℝ) / (2 : ℝ) ^ d) *
                (Real.exp (s ^ 2 / 16) * Real.exp (-(s ^ 2) / 16)) := by ring
          _ = (1 / 2 : ℝ) * ((E_dn.card : ℝ) / (2 : ℝ) ^ d) := by rw [hce, mul_one]
      rw [hlhs, one_mul] at h4
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEdn_ne, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hsub : (Finset.univ.filter fun x : Fin d → Bool =>
        s ≤ |‖W.starProjection (signVec x)‖ - M|) ⊆ E_up ∪ E_dn := by
    intro x hx
    have h := le_abs.mp (mem_filter.mp hx).2
    rcases h with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
  have hcard_u : ((Finset.univ.filter fun x : Fin d → Bool =>
        s ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) ≤
      (E_up.card : ℝ) + (E_dn.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le E_up E_dn)
  calc ((Finset.univ.filter fun x : Fin d → Bool =>
          s ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) / (2 : ℝ) ^ d
      ≤ ((E_up.card : ℝ) + (E_dn.card : ℝ)) / (2 : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard_u (by positivity)
    _ = (E_up.card : ℝ) / (2 : ℝ) ^ d + (E_dn.card : ℝ) / (2 : ℝ) ^ d := add_div _ _ _
    _ ≤ 4 * Real.exp (-(s ^ 2) / 16) := by linarith

end DiscreteTalagrand

/-! ### Projection Lower-Tail Concentration -/

section ProjectionConcentration

/-- Squared norm of orthogonal projection onto `W` equals sum of squared inner products with any
orthonormal basis of `W`. -/
theorem norm_sq_starProjection_eq_sum_inner {ι : Type*} [Fintype ι] {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis ι ℝ W)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖W.starProjection x‖ ^ 2 = ∑ j : ι, ⟪(b j : EuclideanSpace ℝ (Fin d)), x⟫ ^ 2 := by
  have h1 : ‖W.starProjection x‖ ^ 2 = ‖W.orthogonalProjectionOnto x‖ ^ 2 := by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
  rw [h1, ← b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  have hcoe : ⟪b j, W.orthogonalProjectionOnto x⟫ =
      ⟪(b j : EuclideanSpace ℝ (Fin d)), W.starProjection x⟫ := rfl
  rw [hcoe, ← Submodule.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff (K := W)).mpr (b j).2]

private theorem expect_sq_proj_signVec {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (∑ x : Fin d → Bool, ‖W.starProjection (signVec x)‖ ^ 2) / (2 : ℝ) ^ d =
      (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  simp_rw [norm_sq_starProjection_eq_sum_inner W b]
  rw [Finset.sum_comm, Finset.sum_div]
  have hper (j : Fin (Module.finrank ℝ W)) :
      (∑ x : Fin d → Bool, ⟪(b j : EuclideanSpace ℝ (Fin d)), signVec x⟫ ^ 2) / (2 : ℝ) ^ d =
        1 := by
    let v : EuclideanSpace ℝ (Fin d) := b j
    have hv_norm : ∑ i : Fin d, (v i) ^ 2 = 1 := by
      have h1 : ‖v‖ = 1 := by
        dsimp only [v]
        rw [Submodule.norm_coe]
        exact b.orthonormal.1 j
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    have hexp (x : Fin d → Bool) :
        ⟪v, signVec x⟫ ^ 2 =
          ∑ i₁ : Fin d, ∑ i₂ : Fin d,
            (v i₁ * v i₂) * ((if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1)) := by
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [signVec, RCLike.inner_apply, conj_trivial]
      ring
    change (∑ x : Fin d → Bool, ⟪v, signVec x⟫ ^ 2) / (2 : ℝ) ^ d = 1
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ i₁ : Fin d, ∑ x : Fin d → Bool, ∑ i₂ : Fin d,
          (v i₁ * v i₂) * ((if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1))) =
        ∑ i₁ : Fin d, ∑ i₂ : Fin d, (v i₁ * v i₂) *
          ∑ x : Fin d → Bool,
            (if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have horth (i₁ i₂ : Fin d) :
        ∑ x : Fin d → Bool,
            (if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1) =
          if i₁ = i₂ then (2 : ℝ) ^ d else 0 := by
      by_cases h12 : i₁ = i₂
      · subst h12
        have hsq (x : Fin d → Bool) :
            (if x i₁ then (1 : ℝ) else -1) * (if x i₁ then (1 : ℝ) else -1) = 1 := by
          cases x i₁ <;> norm_num
        simp_rw [hsq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, ite_true]
        norm_cast
      · rw [ite_eq_right h12]
        let flip (x : Fin d → Bool) : Fin d → Bool := Function.update x i₁ (!x i₁)
        have hinv : Function.Involutive flip := fun x => by
          funext i
          by_cases hi : i = i₁
          · subst hi; simp [flip]
          · simp [flip, hi]
        have hsum := Fintype.sum_equiv hinv.toPerm
          (fun x : Fin d → Bool =>
            (if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1))
          (fun x : Fin d → Bool =>
            -((if x i₁ then (1 : ℝ) else -1) * (if x i₂ then (1 : ℝ) else -1)))
          (fun x => by
            simp only [Function.Involutive.coe_toPerm, flip, Function.update_self,
              Function.update_of_ne (Ne.symm h12)]
            cases x i₁ <;> cases x i₂ <;> norm_num)
        rw [Finset.sum_neg_distrib] at hsum
        linarith
    simp_rw [horth]
    have hdiag : (∑ i₁ : Fin d, ∑ i₂ : Fin d,
          (v i₁ * v i₂) * (if i₁ = i₂ then (2 : ℝ) ^ d else 0)) =
        (2 : ℝ) ^ d * ∑ i₁ : Fin d, (v i₁) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      simp [sq, mul_comm]
    rw [hdiag, hv_norm, mul_one, div_self (by positivity)]
  simp_rw [hper, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]

private theorem exists_median_finset {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∃ M : ℝ,
      (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun x => g x ≤ M).card : ℝ) / (Fintype.card α : ℝ) ∧
      (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun x => M ≤ g x).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  let N := Fintype.card α
  have hNpos : 0 < N := Fintype.card_pos
  let S : Finset ℝ := Finset.univ.image g
  let good : Finset ℝ := S.filter fun m => N ≤ 2 * (Finset.univ.filter fun x => g x ≤ m).card
  have hgood_ne : good.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty α›
    have hSne : S.Nonempty := ⟨g x0, mem_image_of_mem g (mem_univ x0)⟩
    refine ⟨S.max' hSne, mem_filter.mpr ⟨max'_mem S hSne, ?_⟩⟩
    have hall : (Finset.univ.filter fun x => g x ≤ S.max' hSne) = Finset.univ := by
      ext x; simp [le_max' S (g x) (mem_image_of_mem g (mem_univ x))]
    rw [hall, Finset.card_univ]
    omega
  let M := good.min' hgood_ne
  have hM_mem : M ∈ good := min'_mem good hgood_ne
  have hM_le : N ≤ 2 * (Finset.univ.filter fun x => g x ≤ M).card := (mem_filter.mp hM_mem).2
  have hM_ge : N ≤ 2 * (Finset.univ.filter fun x => M ≤ g x).card := by
    let ltSet := Finset.univ.filter fun x => g x < M
    have hlt_le : 2 * ltSet.card < N := by
      by_cases hne : ltSet.Nonempty
      · let Slt := ltSet.image g
        have hSlt_ne : Slt.Nonempty := hne.image g
        let m' := Slt.max' hSlt_ne
        have hm'_lt : m' < M := by
          obtain ⟨x, hx, hgx⟩ := mem_image.mp (max'_mem Slt hSlt_ne)
          change Slt.max' hSlt_ne < M
          rw [← hgx]
          exact (mem_filter.mp hx).2
        have hm'_not : m' ∉ good := fun hm => (min'_le good m' hm).not_gt hm'_lt
        have hm'_S : m' ∈ S := by
          obtain ⟨x, _, hgx⟩ := mem_image.mp (max'_mem Slt hSlt_ne)
          change Slt.max' hSlt_ne ∈ S
          rw [← hgx]
          exact mem_image_of_mem g (mem_univ x)
        have hnot_le : ¬(N ≤ 2 * (Finset.univ.filter fun x => g x ≤ m').card) := fun h =>
          hm'_not (mem_filter.mpr ⟨hm'_S, h⟩)
        have hsub : ltSet ⊆ Finset.univ.filter fun x => g x ≤ m' := fun x hx =>
          mem_filter.mpr ⟨mem_univ _, le_max' Slt (g x) (mem_image_of_mem g hx)⟩
        have hc := Finset.card_le_card hsub
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    have hpart : ltSet.card + (Finset.univ.filter fun x => M ≤ g x).card = N := by
      have hu : ltSet ∪ (Finset.univ.filter fun x => M ≤ g x) = Finset.univ := by
        ext x; simp [ltSet, lt_or_ge]
      have hd : Disjoint ltSet (Finset.univ.filter fun x => M ≤ g x) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (mem_filter.mp hx1).2.not_ge (mem_filter.mp hx2).2
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    omega
  refine ⟨M, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hNpos)]
    exact_mod_cast (by omega : 1 * N ≤ (Finset.univ.filter fun x => g x ≤ M).card * 2)
  · rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hNpos)]
    exact_mod_cast (by omega : 1 * N ≤ (Finset.univ.filter fun x => M ≤ g x).card * 2)

/-- Elementary `x ^ 3 / 6 ≤ exp x` for `x ≥ 0`. -/
theorem cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  norm_num at h
  have h1 : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
  linarith

/-- **Talagrand Projection Concentration**: for any subspace `W ⊆ ℝ^d` of dimension `r ≥ 5000`,
at most `4 * exp (-r / 256)` fraction of `{±1}^d` has `‖P_W x‖ ≤ √r / 2`. -/
theorem prob_proj_norm_le_half_sqrt_dim {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hr : 5000 ≤ Module.finrank ℝ W) :
    let r := Module.finrank ℝ W
    ((Finset.univ.filter fun x : Fin d → Bool =>
        ‖W.starProjection (signVec x)‖ ≤ Real.sqrt r / 2).card : ℝ) / (2 : ℝ) ^ d ≤
      4 * Real.exp (-(r : ℝ) / 256) := by
  classical
  intro r
  obtain ⟨M, hM_le_card, hM_ge_card⟩ :=
    exists_median_finset (fun x : Fin d → Bool => ‖W.starProjection (signVec x)‖)
  have hcard_tot : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
    simp [Fintype.card_fin]
  have hM_le : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin d → Bool =>
        ‖W.starProjection (signVec x)‖ ≤ M).card : ℝ) / (2 : ℝ) ^ d := by
    simpa only [hcard_tot] using hM_le_card
  have hM_ge : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin d → Bool =>
        M ≤ ‖W.starProjection (signVec x)‖).card : ℝ) / (2 : ℝ) ^ d := by
    simpa only [hcard_tot] using hM_ge_card
  have htal (s : ℝ) (hs : 0 ≤ s) :
      ((Finset.univ.filter fun x : Fin d → Bool =>
          s ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) / (2 : ℝ) ^ d ≤
        4 * Real.exp (-(s ^ 2) / 16) :=
    talagrand_proj_two_sided W hM_le hM_ge hs
  have hdev_sq :
      (∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2) / (2 : ℝ) ^ d ≤ 289 := by
    let N : ℕ := Nat.ceil (Real.sqrt d + |M|) + 16
    have hpt (x : Fin d → Bool) :
        (‖W.starProjection (signVec x)‖ - M) ^ 2 ≤
          256 + ∑ k ∈ Finset.Ico 16 (N + 1),
            ((2 * k + 1 : ℕ) : ℝ) *
              if (k : ℝ) ≤ |‖W.starProjection (signVec x)‖ - M| then (1 : ℝ) else 0 := by
      let y := |‖W.starProjection (signVec x)‖ - M|
      have hy_nn : 0 ≤ y := abs_nonneg _
      have hy_le_N : y < (N : ℝ) + 1 := by
        have hnx : ‖W.starProjection (signVec x)‖ ≤ Real.sqrt d := by
          calc ‖W.starProjection (signVec x)‖
              ≤ ‖W.starProjection‖ * ‖signVec x‖ := W.starProjection.le_opNorm _
            _ ≤ 1 * ‖signVec x‖ :=
                mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le W) (norm_nonneg _)
            _ = Real.sqrt d := by
                rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), norm_sq_signVec]
        have habs : y ≤ Real.sqrt d + |M| := by
          calc |‖W.starProjection (signVec x)‖ - M|
              ≤ |‖W.starProjection (signVec x)‖| + |M| := abs_sub _ _
            _ = ‖W.starProjection (signVec x)‖ + |M| := by rw [abs_of_nonneg (norm_nonneg _)]
            _ ≤ Real.sqrt d + |M| := by linarith
        have hceil := Nat.le_ceil (Real.sqrt d + |M|)
        have hN : (Nat.ceil (Real.sqrt d + |M|) : ℝ) + 16 = (N : ℝ) := by simp [N]
        linarith
      have hsq_eq : (‖W.starProjection (signVec x)‖ - M) ^ 2 = y ^ 2 := (sq_abs _).symm
      rw [hsq_eq]
      by_cases hy16 : y < 16
      · have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 16 (N + 1),
            ((2 * k + 1 : ℕ) : ℝ) * if (k : ℝ) ≤ y then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        nlinarith
      · push Not at hy16
        let m : ℕ := Nat.floor y
        have hm16 : 16 ≤ m := Nat.le_floor hy16
        have hmN : m ≤ N := by
          have : (m : ℝ) < (N : ℝ) + 1 := (Nat.floor_le hy_nn).trans_lt hy_le_N
          have : m < N + 1 := by exact_mod_cast this
          omega
        have hy_lt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
        have htele : 256 + ∑ k ∈ Finset.Ico 16 (m + 1), ((2 * k + 1 : ℕ) : ℝ) =
            ((m : ℝ) + 1) ^ 2 := by
          have hnat : ∀ n : ℕ, 16 ≤ n →
              256 + ∑ k ∈ Finset.Ico 16 n, (2 * k + 1) = n ^ 2 := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ j hj ih =>
              rw [Finset.sum_Ico_succ_top hj, ← add_assoc, ih]; ring
          have h := hnat (m + 1) (by omega)
          exact_mod_cast h
        have hsub : ∑ k ∈ Finset.Ico 16 (m + 1), ((2 * k + 1 : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.Ico 16 (N + 1),
              ((2 * k + 1 : ℕ) : ℝ) * if (k : ℝ) ≤ y then (1 : ℝ) else 0 := by
          calc ∑ k ∈ Finset.Ico 16 (m + 1), ((2 * k + 1 : ℕ) : ℝ)
              = ∑ k ∈ Finset.Ico 16 (m + 1),
                  ((2 * k + 1 : ℕ) : ℝ) * if (k : ℝ) ≤ y then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkm : k ≤ m := by simp only [Finset.mem_Ico] at hk; omega
                have hky : (k : ℝ) ≤ y := (Nat.cast_le.mpr hkm).trans (Nat.floor_le hy_nn)
                simp [hky]
            _ ≤ ∑ k ∈ Finset.Ico 16 (N + 1),
                  ((2 * k + 1 : ℕ) : ℝ) * if (k : ℝ) ≤ y then (1 : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                  fun k _ _ => by split_ifs <;> positivity
        nlinarith
    have hsum_avg :
        (∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2) / (2 : ℝ) ^ d ≤
          256 + ∑ k ∈ Finset.Ico 16 (N + 1),
            ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16)) := by
      calc (∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2) / (2 : ℝ) ^ d
          ≤ (∑ x : Fin d → Bool, (256 + ∑ k ∈ Finset.Ico 16 (N + 1),
              ((2 * k + 1 : ℕ) : ℝ) *
                if (k : ℝ) ≤ |‖W.starProjection (signVec x)‖ - M| then (1 : ℝ) else 0)) /
              (2 : ℝ) ^ d :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
        _ = 256 + ∑ k ∈ Finset.Ico 16 (N + 1), ((2 * k + 1 : ℕ) : ℝ) *
              (((Finset.univ.filter fun x : Fin d → Bool =>
                (k : ℝ) ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) / (2 : ℝ) ^ d) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              hcard_tot, add_div, mul_div_cancel_left₀ _ (by positivity), Finset.sum_comm,
              Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, Finset.sum_boole, mul_div_assoc]
        _ ≤ 256 + ∑ k ∈ Finset.Ico 16 (N + 1),
              ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16)) := by
            gcongr with k _
            exact htal k (Nat.cast_nonneg k)
    have htail : ∑ k ∈ Finset.Ico 16 (N + 1),
          ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16)) ≤ 33 := by
      have hterm (k : ℕ) (hk : k ∈ Finset.Ico 16 (N + 1)) :
          ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16)) ≤
            144 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := by
        have hk16 : 16 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkR : (16 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk16
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        have hexp : Real.exp (-((k : ℝ) ^ 2) / 16) ≤ 6 * 4096 / (k : ℝ) ^ 6 := by
          have hpos : (0 : ℝ) ≤ (k : ℝ) ^ 2 / 16 := by positivity
          have hcub := cube_div_six_le_exp hpos
          rw [neg_div, Real.exp_neg, inv_eq_one_div,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          have h1 : ((k : ℝ) ^ 2 / 16) ^ 3 / 6 = (k : ℝ) ^ 6 / (6 * 4096) := by ring
          rw [h1] at hcub
          have h2 : (k : ℝ) ^ 6 ≤ 6 * 4096 * Real.exp ((k : ℝ) ^ 2 / 16) := by linarith
          linarith
        have hdiff : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1) =
            1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp [hkpos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
          ring
        rw [hdiff]
        have h2k : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by push_cast; linarith
        have hnum : ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16)) ≤
            3 * (k : ℝ) * (4 * (6 * 4096 / (k : ℝ) ^ 6)) := by gcongr
        have hsimp : 3 * (k : ℝ) * (4 * (6 * 4096 / (k : ℝ) ^ 6)) =
            294912 / (k : ℝ) ^ 5 := by field_simp [hkpos.ne']; ring
        rw [hsimp] at hnum
        refine hnum.trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hk3 : (4096 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
        have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
        have hprod : 294912 * ((k : ℝ) * ((k : ℝ) + 1)) ≤ 294912 * (2 * (k : ℝ) ^ 2) := by
          nlinarith
        have hpow : (k : ℝ) ^ 5 = (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := by ring
        nlinarith
      have hsum_tele : ∑ k ∈ Finset.Ico 16 (N + 1),
            ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 / 16 := by
        have hnat : ∀ n : ℕ, 16 ≤ n →
            ∑ k ∈ Finset.Ico 16 n, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
              (1 : ℝ) / 16 - (1 : ℝ) / (n : ℝ) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ j hj ih =>
            rw [Finset.sum_Ico_succ_top hj, ih]; push_cast; ring
        rw [hnat (N + 1) (by omega)]
        have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
      calc ∑ k ∈ Finset.Ico 16 (N + 1),
              ((2 * k + 1 : ℕ) : ℝ) * (4 * Real.exp (-((k : ℝ) ^ 2) / 16))
          ≤ ∑ k ∈ Finset.Ico 16 (N + 1),
              144 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
        _ = 144 * ∑ k ∈ Finset.Ico 16 (N + 1),
              ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 144 * (1 / 16) := by gcongr
        _ ≤ 33 := by norm_num
    linarith
  have hM_lb : Real.sqrt r - 17 ≤ M := by
    have hsqrt_le : Real.sqrt r ≤ |M| + 17 := by
      have hexp := expect_sq_proj_signVec W
      have hcs :
          (∑ x : Fin d → Bool, |‖W.starProjection (signVec x)‖ - M|) / (2 : ℝ) ^ d ≤ 17 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool))
          (fun _ => (1 : ℝ)) (fun x => |‖W.starProjection (signVec x)‖ - M|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
          hcard_tot, sq_abs] at h1
        have hsq : ((∑ x : Fin d → Bool, |‖W.starProjection (signVec x)‖ - M|) / (2 : ℝ) ^ d) ^ 2 ≤
            17 ^ 2 := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          have h2 : ∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2 ≤
              289 * (2 : ℝ) ^ d := (div_le_iff₀ (by positivity)).mp hdev_sq
          nlinarith
        have hnn : 0 ≤ (∑ x : Fin d → Bool, |‖W.starProjection (signVec x)‖ - M|) / (2 : ℝ) ^ d :=
          div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        nlinarith
      have htri : (r : ℝ) ≤ (|M| + 17) ^ 2 := by
        have hexpand (x : Fin d → Bool) :
            ‖W.starProjection (signVec x)‖ ^ 2 ≤
              (|M| + |‖W.starProjection (signVec x)‖ - M|) ^ 2 := by
          have hle : ‖W.starProjection (signVec x)‖ ≤
            |M| + |‖W.starProjection (signVec x)‖ - M| := by
            have h1 : ‖W.starProjection (signVec x)‖ ≤
                |‖W.starProjection (signVec x)‖ - M| + |M| := by
              have h2 := norm_add_le (‖W.starProjection (signVec x)‖ - M) M
              simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h2
            linarith
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hsum_le : (r : ℝ) ≤
            (∑ x : Fin d → Bool,
              (|M| + |‖W.starProjection (signVec x)‖ - M|) ^ 2) / (2 : ℝ) ^ d := by
          rw [← hexp]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hexpand x) (by positivity)
        have hquad : (∑ x : Fin d → Bool, (|M| + |‖W.starProjection (signVec x)‖ - M|) ^ 2) /
              (2 : ℝ) ^ d =
            |M| ^ 2 + 2 * |M| * ((∑ x : Fin d → Bool,
                |‖W.starProjection (signVec x)‖ - M|) / (2 : ℝ) ^ d) +
              (∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2) / (2 : ℝ) ^ d := by
          have h1 : ∑ x : Fin d → Bool, (|M| + |‖W.starProjection (signVec x)‖ - M|) ^ 2 =
              (2 : ℝ) ^ d * |M| ^ 2 +
              2 * |M| * ∑ x : Fin d → Bool, |‖W.starProjection (signVec x)‖ - M| +
              ∑ x : Fin d → Bool, (‖W.starProjection (signVec x)‖ - M) ^ 2 := by
            have hexp2 (x : Fin d → Bool) :
                (|M| + |‖W.starProjection (signVec x)‖ - M|) ^ 2 =
                  |M| ^ 2 + 2 * |M| * |‖W.starProjection (signVec x)‖ - M| +
                    (‖W.starProjection (signVec x)‖ - M) ^ 2 := by
              rw [add_sq, sq_abs (‖W.starProjection (signVec x)‖ - M)]
            simp_rw [hexp2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              nsmul_eq_mul, Finset.card_univ, hcard_tot]
          rw [h1]
          field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity)]
        rw [hquad] at hsum_le
        nlinarith [abs_nonneg M]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, htri⟩
    have hM_nn : 0 ≤ M := by
      by_contra hneg; push Not at hneg
      have hzero : (Finset.univ.filter fun x : Fin d → Bool =>
          ‖W.starProjection (signVec x)‖ ≤ M) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        exact hneg.trans_le (norm_nonneg _)
      rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div] at hM_le
      linarith
    rw [abs_of_nonneg hM_nn] at hsqrt_le
    linarith
  have hr_sqrt : 70 ≤ Real.sqrt r := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (5000 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hs_ge : Real.sqrt r / 4 ≤ M - Real.sqrt r / 2 := by linarith
  have hsub : (Finset.univ.filter fun x : Fin d → Bool =>
        ‖W.starProjection (signVec x)‖ ≤ Real.sqrt r / 2) ⊆
      Finset.univ.filter fun x : Fin d → Bool =>
        Real.sqrt r / 4 ≤ |‖W.starProjection (signVec x)‖ - M| := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have : Real.sqrt r / 4 ≤ M - ‖W.starProjection (signVec x)‖ := by linarith
    exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  calc ((Finset.univ.filter fun x : Fin d → Bool =>
          ‖W.starProjection (signVec x)‖ ≤ Real.sqrt r / 2).card : ℝ) / (2 : ℝ) ^ d
      ≤ ((Finset.univ.filter fun x : Fin d → Bool =>
          Real.sqrt r / 4 ≤ |‖W.starProjection (signVec x)‖ - M|).card : ℝ) / (2 : ℝ) ^ d :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
    _ ≤ 4 * Real.exp (-((Real.sqrt r / 4) ^ 2) / 16) := htal _ (by positivity)
    _ = 4 * Real.exp (-(r : ℝ) / 256) := by
        congr 2
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
        ring

end ProjectionConcentration

end Papers.arxiv_2102_08476

end
