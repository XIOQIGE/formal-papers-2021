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

public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Mutual-Information and Product-Rectangle Hellinger Inequalities

This module establishes the information-theoretic inequalities used by the `k`-party blackboard
`DISJ(m, k)` lower bound in `Papers.arxiv_2102_08476.BlackboardDisj`:
1. The Jensen-Shannon / squared-Hellinger inequality `h²(p, q) / (2 log 2) ≤ I(B; L)` for a fair
   binary mixture;
2. The product-rectangle squared-Hellinger bound
   `h²(P 0^k, P 1^k) ≤ 4 / 7 + (79 / 7) ∑ j, h²(P 0^k, P e_j)` for any `k`-party product leaf
   family `P x ℓ = ∏ j, if x j then b j ℓ else a j ℓ`.

## Main results

* `Papers.arxiv_2102_08476.hellingerSq_div_two_log_two_le_mutualInfo_binary`: lower bound on
  fair-coin binary mutual information by squared Hellinger distance.
* `Papers.arxiv_2102_08476.product_hellingerSq_lower_bound`: product-rectangle squared Hellinger
  bound for `k`-party multiparty protocols.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Probability

private theorem log_ge_sub_sub_sq {t : ℝ} (ht : 1 / 2 ≤ t) :
    (t - 1) - (t - 1) ^ 2 ≤ Real.log t := by
  let f : ℝ → ℝ := fun x => Real.log x - (x - 1) + (x - 1) ^ 2
  have hf_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt f ((2 * x - 1) * (x - 1) / x) x := by
    have h1 := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const 1
    have h3 : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
      have hm := h2.mul h2
      convert hm using 1
      · funext y; simp only [Pi.mul_apply]; ring
      · ring
    convert (h1.sub h2).add h3 using 1
    field_simp [hx.ne']
    ring
  have hf1 : f 1 = 0 := by simp [f]
  have hge : 0 ≤ f t := by
    rcases le_total t 1 with hle | hge1
    · have hanti : AntitoneOn f (Set.Icc (1 / 2 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact fun x hx =>
            (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          have h := hf_deriv x (by linarith [(interior_subset hx).1])
          exact h.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hf_deriv x (by linarith [hx.1])).deriv]
          have hnum : (2 * x - 1) * (x - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hx.1])
      rw [← hf1]
      exact hanti ⟨ht, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
        · exact fun x hx =>
            (hf_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
        · intro x hx
          have h := hf_deriv x (by linarith [Set.mem_Ici.mp (interior_subset hx)])
          exact h.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hf_deriv x (by linarith [Set.mem_Ioi.mp hx])).deriv]
          have h1 : 0 ≤ 2 * x - 1 := by linarith [Set.mem_Ioi.mp hx]
          have h2 : 0 ≤ x - 1 := by linarith [Set.mem_Ioi.mp hx]
          have h3 : 0 ≤ x := by linarith [Set.mem_Ioi.mp hx]
          positivity
      rw [← hf1]
      exact hmono le_rfl hge1 hge1
  dsimp only [f] at hge
  linarith

private theorem log_mix78_ge (t : ℝ) :
    (7 / 4 : ℝ) * (t - 1) - 2 * (t - 1) ^ 2 ≤ Real.log ((1 + 7 * t ^ 2) / 8) := by
  let g : ℝ → ℝ := fun x => Real.log ((1 + 7 * x ^ 2) / 8) - (7 / 4) * (x - 1) + 2 * (x - 1) ^ 2
  have hden_pos (x : ℝ) : 0 < 1 + 7 * x ^ 2 := by positivity
  have hg_deriv (x : ℝ) :
      HasDerivAt g ((x - 1) * (112 * x ^ 2 - 49 * x + 23) / (4 * (1 + 7 * x ^ 2))) x := by
    have hinner : HasDerivAt (fun y : ℝ => (1 + 7 * y ^ 2) / 8) ((14 * x) / 8) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
        convert hm using 1
        · funext y; simp [sq]
        · dsimp only [id]; ring
      have h7 := (hsq.const_mul (7 : ℝ)).const_add (1 : ℝ)
      convert h7.div_const (8 : ℝ) using 1
      ring
    have hlog := hinner.log (by positivity)
    have hlin : HasDerivAt (fun y : ℝ => (7 / 4 : ℝ) * (y - 1)) (7 / 4) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (7 / 4 : ℝ)
    have hquad : HasDerivAt (fun y : ℝ => 2 * (y - 1) ^ 2) (4 * (x - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
      have h2 := (h1.mul h1).const_mul (2 : ℝ)
      convert h2 using 1
      · funext y; simp only [Pi.mul_apply]; ring
      · ring
    convert (hlog.sub hlin).add hquad using 1
    have hd : (1 + 7 * x ^ 2) ≠ 0 := (hden_pos x).ne'
    field_simp [hd]
    ring
  have hquad_pos (x : ℝ) : 0 < 112 * x ^ 2 - 49 * x + 23 := by
    nlinarith [sq_nonneg (224 * x - 49)]
  have hg1 : g 1 = 0 := by norm_num [g]
  have hge : 0 ≤ g t := by
    rcases le_total t 1 with hle | hge1
    · have hanti : AntitoneOn g (Set.Iic (1 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic _) ?_ ?_ ?_
        · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Iic] at hx
          rw [(hg_deriv x).deriv]
          have hnum : (x - 1) * (112 * x ^ 2 - 49 * x + 23) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hx]) (hquad_pos x).le
          exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      rw [← hg1]
      exact hanti hle le_rfl hle
    · have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
        · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hg_deriv x).deriv]
          have h1 : 0 ≤ x - 1 := by linarith [Set.mem_Ioi.mp hx]
          have h2 : 0 ≤ 112 * x ^ 2 - 49 * x + 23 := (hquad_pos x).le
          have h3 : 0 ≤ 4 * (1 + 7 * x ^ 2) := by positivity
          exact div_nonneg (mul_nonneg h1 h2) h3
      rw [← hg1]
      exact hmono le_rfl hge1 hge1
  dsimp only [g] at hge
  linarith

private theorem half_log_div_add_ge_sq_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 / 2 : ℝ) * (Real.sqrt u - Real.sqrt v) ^ 2 ≤
      u * Real.log (u / ((u + v) / 2)) + v * Real.log (v / ((u + v) / 2)) := by
  set m := (u + v) / 2
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at h
    exact h.le
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · simp
    · have hm : v / ((0 + v) / 2) = 2 := by field_simp [hvpos.ne']; ring
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hvpos.le, zero_mul, zero_add, hm]
      nlinarith
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · have hm : u / ((u + 0) / 2) = 2 := by field_simp [hupos.ne']; ring
      rw [Real.sqrt_zero, sub_zero, Real.sq_sqrt hupos.le, zero_mul, add_zero, hm]
      nlinarith
    · have hmpos : 0 < m := by positivity
      have hterm {x : ℝ} (hx : 0 < x) :
          (x - m) + (Real.sqrt x - Real.sqrt m) ^ 2 ≤ x * Real.log (x / m) := by
        have ht : 0 < x / m := div_pos hx hmpos
        have hs : 0 < (Real.sqrt (x / m))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
        have h1 := Real.log_le_sub_one_of_pos hs
        rw [Real.log_inv, Real.log_sqrt ht.le] at h1
        have h2 : -(Real.log (x / m)) ≤ 2 * ((Real.sqrt (x / m))⁻¹ - 1) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hx.le
        have h4 : x * (Real.sqrt (x / m))⁻¹ = Real.sqrt x * Real.sqrt m := by
          rw [Real.sqrt_div hx.le, inv_div, ← mul_div_assoc,
            div_eq_iff (Real.sqrt_pos.mpr hx).ne']
          calc x * Real.sqrt m = (Real.sqrt x * Real.sqrt x) * Real.sqrt m := by
                rw [Real.mul_self_sqrt hx.le]
            _ = Real.sqrt x * Real.sqrt m * Real.sqrt x := by ring
        have h5 : (Real.sqrt x - Real.sqrt m) ^ 2 = x - 2 * (Real.sqrt x * Real.sqrt m) + m := by
          nlinarith [Real.mul_self_sqrt hx.le, Real.mul_self_sqrt hmpos.le]
        have h6 : -x * Real.log (x / m) ≤ 2 * (Real.sqrt x * Real.sqrt m) - 2 * x := by
          linarith [show x * (2 * ((Real.sqrt (x / m))⁻¹ - 1)) =
            2 * (x * (Real.sqrt (x / m))⁻¹) - 2 * x by ring]
        linarith
      have hu1 := hterm hupos
      have hv1 := hterm hvpos
      have hcs : (1 / 2 : ℝ) * (Real.sqrt u - Real.sqrt v) ^ 2 ≤
          (Real.sqrt u - Real.sqrt m) ^ 2 + (Real.sqrt v - Real.sqrt m) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt u + Real.sqrt v - 2 * Real.sqrt m)]
      have hm_eq : (u - m) + (v - m) = 0 := by dsimp only [m]; ring
      linarith

/-- Lower bound on mutual information of a fair-coin binary mixture by squared Hellinger distance:
`I(B; L) ≥ h²(p, q) / (2 * log 2)`. -/
theorem hellingerSq_div_two_log_two_le_mutualInfo_binary {L : Type*} [Finite L]
    (p q : PMF L) :
    PMF.hellingerSq p q / (2 * Real.log 2) ≤
      PMF.mutualInfo ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then q else p).map (b, ·)) := by
  have : Fintype L := Fintype.ofFinite L
  let joint : PMF (Bool × L) :=
    (PMF.uniformOfFintype Bool).bind fun b => (if b then q else p).map (b, ·)
  let m : PMF L := joint.map Prod.snd
  have hm_apply (ℓ : L) : (m ℓ).toReal = ((p ℓ).toReal + (q ℓ).toReal) / 2 := by
    have hm_eq : m = (PMF.uniformOfFintype Bool).bind fun b => if b then q else p := by
      simp only [m, joint, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact PMF.map_id _
    rw [hm_eq, PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Bool.false_eq_true, ite_true, ite_false]
    ring
  have hmi : PMF.mutualInfo joint = PMF.entropy m - (PMF.entropy p + PMF.entropy q) / 2 := by
    rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.conditionalEntropy_bind_pair,
      Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Bool.false_eq_true, ite_true, ite_false]
    change PMF.entropy m - _ = _
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hmi, PMF.entropy_eq_sum, PMF.entropy_eq_sum, PMF.entropy_eq_sum, PMF.hellingerSq_eq_sum]
  have hdiff :
      (∑ ℓ : L, Real.negMulLog (m ℓ).toReal) / Real.log 2 -
        ((∑ ℓ : L, Real.negMulLog (p ℓ).toReal) / Real.log 2 +
          (∑ ℓ : L, Real.negMulLog (q ℓ).toReal) / Real.log 2) / 2 =
      (∑ ℓ : L, ((p ℓ).toReal * Real.log ((p ℓ).toReal / (m ℓ).toReal) +
          (q ℓ).toReal * Real.log ((q ℓ).toReal / (m ℓ).toReal))) / (2 * Real.log 2) := by
    have hpt (ℓ : L) :
        2 * Real.negMulLog (m ℓ).toReal -
          (Real.negMulLog (p ℓ).toReal + Real.negMulLog (q ℓ).toReal) =
        (p ℓ).toReal * Real.log ((p ℓ).toReal / (m ℓ).toReal) +
          (q ℓ).toReal * Real.log ((q ℓ).toReal / (m ℓ).toReal) := by
      have hp0 : 0 ≤ (p ℓ).toReal := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ (q ℓ).toReal := ENNReal.toReal_nonneg
      have hm0 : (m ℓ).toReal = ((p ℓ).toReal + (q ℓ).toReal) / 2 := hm_apply ℓ
      simp only [Real.negMulLog]
      rcases eq_or_lt_of_le hp0 with hpz | hppos
      · rcases eq_or_lt_of_le hq0 with hqz | hqpos
        · have hmz : (m ℓ).toReal = 0 := by linarith
          simp [← hpz, ← hqz, hmz]
        · have hmpos : 0 < (m ℓ).toReal := by linarith
          rw [← hpz, zero_mul, neg_zero, zero_mul, zero_add, zero_add,
            Real.log_div hqpos.ne' hmpos.ne']
          have h2m : 2 * (m ℓ).toReal = (q ℓ).toReal := by linarith
          calc 2 * (-(m ℓ).toReal * Real.log (m ℓ).toReal) - -(q ℓ).toReal * Real.log (q ℓ).toReal
              = -(2 * (m ℓ).toReal) * Real.log (m ℓ).toReal +
                  (q ℓ).toReal * Real.log (q ℓ).toReal := by ring
            _ = (q ℓ).toReal * (Real.log (q ℓ).toReal - Real.log (m ℓ).toReal) := by
                rw [h2m]; ring
      · rcases eq_or_lt_of_le hq0 with hqz | hqpos
        · have hmpos : 0 < (m ℓ).toReal := by linarith
          rw [← hqz, zero_mul, neg_zero, zero_mul, add_zero, add_zero,
            Real.log_div hppos.ne' hmpos.ne']
          have h2m : 2 * (m ℓ).toReal = (p ℓ).toReal := by linarith
          calc 2 * (-(m ℓ).toReal * Real.log (m ℓ).toReal) - -(p ℓ).toReal * Real.log (p ℓ).toReal
              = -(2 * (m ℓ).toReal) * Real.log (m ℓ).toReal +
                  (p ℓ).toReal * Real.log (p ℓ).toReal := by ring
            _ = (p ℓ).toReal * (Real.log (p ℓ).toReal - Real.log (m ℓ).toReal) := by
                rw [h2m]; ring
        · have hmpos : 0 < (m ℓ).toReal := by linarith
          rw [Real.log_div hppos.ne' hmpos.ne', Real.log_div hqpos.ne' hmpos.ne']
          have h2m : 2 * (m ℓ).toReal = (p ℓ).toReal + (q ℓ).toReal := by linarith
          calc 2 * (-(m ℓ).toReal * Real.log (m ℓ).toReal) -
                (-(p ℓ).toReal * Real.log (p ℓ).toReal + -(q ℓ).toReal * Real.log (q ℓ).toReal)
              = -(2 * (m ℓ).toReal) * Real.log (m ℓ).toReal +
                  (p ℓ).toReal * Real.log (p ℓ).toReal + (q ℓ).toReal * Real.log (q ℓ).toReal := by
                  ring
            _ = (p ℓ).toReal * (Real.log (p ℓ).toReal - Real.log (m ℓ).toReal) +
                  (q ℓ).toReal * (Real.log (q ℓ).toReal - Real.log (m ℓ).toReal) := by
                  rw [h2m]; ring
    have hsum : 2 * ∑ ℓ : L, Real.negMulLog (m ℓ).toReal -
        ((∑ ℓ : L, Real.negMulLog (p ℓ).toReal) + ∑ ℓ : L, Real.negMulLog (q ℓ).toReal) =
        ∑ ℓ : L, ((p ℓ).toReal * Real.log ((p ℓ).toReal / (m ℓ).toReal) +
          (q ℓ).toReal * Real.log ((q ℓ).toReal / (m ℓ).toReal)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => hpt ℓ
    have hlg : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hlg]
    linarith
  rw [hdiff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [hm_apply ℓ]
  simpa [div_eq_inv_mul] using
    half_log_div_add_ge_sq_sqrt_sub (ENNReal.toReal_nonneg (a := p ℓ))
      (ENNReal.toReal_nonneg (a := q ℓ))

/-- **Product-Rectangle Hellinger Bound**: for any `k`-party product leaf family
`P x ℓ = ∏ j, if x j then b j ℓ else a j ℓ` (where every `P x` is a PMF on `L`),
`h²(P 0^k, P 1^k) ≤ 4 / 7 + (79 / 7) * ∑ j, h²(P 0^k, P e_j)`. -/
theorem product_hellingerSq_lower_bound {k : ℕ} {L : Type*} [Finite L]
    (a b : Fin k → L → ℝ) (ha : ∀ j ℓ, 0 ≤ a j ℓ) (hb : ∀ j ℓ, 0 ≤ b j ℓ)
    (P : (Fin k → Bool) → PMF L)
    (hP : ∀ x ℓ, (P x ℓ).toReal = ∏ j : Fin k, if x j then b j ℓ else a j ℓ) :
    PMF.hellingerSq (P fun _ => false) (P fun _ => true) ≤
      4 / 7 + (79 / 7) * ∑ j : Fin k,
        PMF.hellingerSq (P fun _ => false) (P fun i => decide (i = j)) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  let z0 : Fin k → Bool := fun _ => false
  let z1 : Fin k → Bool := fun _ => true
  let ej (j : Fin k) : Fin k → Bool := fun i => decide (i = j)
  let p0 (ℓ : L) : ℝ := (P z0 ℓ).toReal
  let q (ℓ : L) : ℝ := (P z1 ℓ).toReal
  let pj (j : Fin k) (ℓ : L) : ℝ := (P (ej j) ℓ).toReal
  let M (ℓ : L) : ℝ := ∏ j : Fin k, ((1 / 8 : ℝ) * a j ℓ + (7 / 8 : ℝ) * b j ℓ)
  have hM_nn (ℓ : L) : 0 ≤ M ℓ :=
    Finset.prod_nonneg fun j _ => add_nonneg (mul_nonneg (by norm_num) (ha j ℓ))
      (mul_nonneg (by norm_num) (hb j ℓ))
  have hM_sum : ∑ ℓ : L, M ℓ = 1 := by
    have hM_exp (ℓ : L) :
        M ℓ = ∑ x : Fin k → Bool,
          (∏ j : Fin k, if x j then (7 / 8 : ℝ) else 1 / 8) * (P x ℓ).toReal := by
      have h1 : M ℓ = ∏ j : Fin k, ∑ c : Bool,
          if c then (7 / 8 : ℝ) * b j ℓ else (1 / 8 : ℝ) * a j ℓ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ite_true, ite_false]
        ring
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hP x ℓ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases x j <;> simp
    simp_rw [hM_exp]
    rw [Finset.sum_comm]
    have hsumP (x : Fin k → Bool) : ∑ ℓ : L, (P x ℓ).toReal = 1 := PMF.sum_toReal (P x)
    simp_rw [← Finset.mul_sum, hsumP, mul_one]
    have htot : ∑ x : Fin k → Bool, ∏ j : Fin k, (if x j then (7 / 8 : ℝ) else 1 / 8) =
        ∏ _j : Fin k, ∑ c : Bool, (if c then (7 / 8 : ℝ) else 1 / 8) :=
      (Fintype.prod_sum (fun (_ : Fin k) (c : Bool) => if c then (7 / 8 : ℝ) else 1 / 8)).symm
    rw [htot]
    simp; norm_num
  have hp0_eq (ℓ : L) : p0 ℓ = ∏ j : Fin k, a j ℓ := by simpa [p0, z0] using hP z0 ℓ
  have hq_eq (ℓ : L) : q ℓ = ∏ j : Fin k, b j ℓ := by simpa [q, z1] using hP z1 ℓ
  have hpj_eq (j : Fin k) (ℓ : L) : pj j ℓ = b j ℓ * ∏ i ∈ Finset.univ.erase j, a i ℓ := by
    have h1 := hP (ej j) ℓ
    dsimp only [pj]
    rw [h1, ← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
    simp only [ej, decide_eq_true_eq, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := (mem_erase.mp hi).1
    simp only [hne, ite_false]
  have ha_pos {ℓ : L} (hpos : 0 < p0 ℓ) (j : Fin k) : 0 < a j ℓ := by
    by_contra hle; push Not at hle
    have hz : a j ℓ = 0 := le_antisymm hle (ha j ℓ)
    have hpz : p0 ℓ = 0 := by rw [hp0_eq ℓ]; exact Finset.prod_eq_zero (mem_univ j) hz
    linarith
  let xj (j : Fin k) (ℓ : L) : ℝ := Real.sqrt (b j ℓ / a j ℓ)
  have hxj_nn (j : Fin k) (ℓ : L) : 0 ≤ xj j ℓ := Real.sqrt_nonneg _
  have hxj_sq {ℓ : L} (hpos : 0 < p0 ℓ) (j : Fin k) : p0 ℓ * (xj j ℓ) ^ 2 = pj j ℓ := by
    have haj : 0 < a j ℓ := ha_pos hpos j
    rw [Real.sq_sqrt (div_nonneg (hb j ℓ) haj.le), hp0_eq ℓ, hpj_eq j ℓ,
      ← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
    field_simp [haj.ne']
  have hsqrt_p0_pj {ℓ : L} (hpos : 0 < p0 ℓ) (j : Fin k) :
      Real.sqrt (p0 ℓ * pj j ℓ) = p0 ℓ * xj j ℓ := by
    rw [← hxj_sq hpos j, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpos.le, Real.sqrt_sq (hxj_nn j ℓ)]
  have hsqrt_p0_q {ℓ : L} (hpos : 0 < p0 ℓ) :
      Real.sqrt (p0 ℓ * q ℓ) = p0 ℓ * ∏ j : Fin k, xj j ℓ := by
    have hprod : p0 ℓ * (∏ j : Fin k, xj j ℓ) ^ 2 = q ℓ := by
      rw [← Finset.prod_pow, hp0_eq ℓ, hq_eq ℓ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have haj : 0 < a j ℓ := ha_pos hpos j
      rw [Real.sq_sqrt (div_nonneg (hb j ℓ) haj.le)]
      field_simp [haj.ne']
    rw [← hprod, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpos.le, Real.sqrt_sq (Finset.prod_nonneg fun j _ => hxj_nn j ℓ)]
  have hM_ratio {ℓ : L} (hpos : 0 < p0 ℓ) :
      M ℓ = p0 ℓ * ∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8) := by
    rw [hp0_eq ℓ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have haj : 0 < a j ℓ := ha_pos hpos j
    rw [Real.sq_sqrt (div_nonneg (hb j ℓ) haj.le)]
    field_simp [haj.ne']
  let S_pos : Finset L := Finset.univ.filter fun ℓ => 0 < p0 ℓ
  let G : Finset L := S_pos.filter fun ℓ => ∀ j : Fin k, 1 / 2 ≤ xj j ℓ
  let B : Finset L := S_pos.filter fun ℓ => ¬∀ j : Fin k, 1 / 2 ≤ xj j ℓ
  have hp0_sum_pos : ∑ ℓ ∈ S_pos, p0 ℓ = 1 := by
    rw [← PMF.sum_toReal (P z0)]
    refine (Finset.sum_subset (subset_univ S_pos) fun ℓ _ hnot => ?_)
    have hle : p0 ℓ ≤ 0 := not_lt.mp fun hp => hnot (mem_filter.mpr ⟨mem_univ _, hp⟩)
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hhj_eq (j : Fin k) :
      PMF.hellingerSq (P z0) (P (ej j)) = ∑ ℓ ∈ S_pos, p0 ℓ * (1 - xj j ℓ) := by
    have hbc : ∑ ℓ : L, Real.sqrt (p0 ℓ * pj j ℓ) = ∑ ℓ ∈ S_pos, p0 ℓ * xj j ℓ := by
      have h1 : ∑ ℓ ∈ S_pos, Real.sqrt (p0 ℓ * pj j ℓ) =
          ∑ ℓ : L, Real.sqrt (p0 ℓ * pj j ℓ) := by
        refine Finset.sum_subset (subset_univ S_pos) fun ℓ _ hnot => ?_
        have hpz : p0 ℓ = 0 :=
          le_antisymm (not_lt.mp fun hp => hnot (mem_filter.mpr ⟨mem_univ _, hp⟩))
            ENNReal.toReal_nonneg
        simp [hpz]
      rw [← h1]
      exact Finset.sum_congr rfl fun ℓ hℓ => hsqrt_p0_pj (mem_filter.mp hℓ).2 j
    calc PMF.hellingerSq (P z0) (P (ej j))
        = 1 - ∑ ℓ : L, Real.sqrt (p0 ℓ * pj j ℓ) := by
            rw [PMF.hellingerSq_eq_one_sub_bhattacharyya, PMF.bhattacharyya_eq_sum]
      _ = ∑ ℓ ∈ S_pos, p0 ℓ - ∑ ℓ ∈ S_pos, p0 ℓ * xj j ℓ := by rw [hp0_sum_pos, hbc]
      _ = ∑ ℓ ∈ S_pos, p0 ℓ * (1 - xj j ℓ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hsq_le (j : Fin k) :
      ∑ ℓ ∈ S_pos, p0 ℓ * (xj j ℓ - 1) ^ 2 ≤ 2 * PMF.hellingerSq (P z0) (P (ej j)) := by
    have hexp : ∑ ℓ ∈ S_pos, p0 ℓ * (xj j ℓ - 1) ^ 2 =
        (∑ ℓ ∈ S_pos, p0 ℓ * (xj j ℓ) ^ 2) - 2 * (∑ ℓ ∈ S_pos, p0 ℓ * xj j ℓ) +
          ∑ ℓ ∈ S_pos, p0 ℓ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    have h1 : ∑ ℓ ∈ S_pos, p0 ℓ * (xj j ℓ) ^ 2 ≤ 1 := by
      rw [Finset.sum_congr rfl fun ℓ hℓ => hxj_sq (mem_filter.mp hℓ).2 j]
      exact (Finset.sum_le_univ_sum_of_nonneg fun ℓ => ENNReal.toReal_nonneg).trans_eq
        (PMF.sum_toReal (P (ej j)))
    have h2 : ∑ ℓ ∈ S_pos, p0 ℓ * xj j ℓ = 1 - PMF.hellingerSq (P z0) (P (ej j)) := by
      calc ∑ ℓ ∈ S_pos, p0 ℓ * xj j ℓ
          = ∑ ℓ ∈ S_pos, (p0 ℓ - p0 ℓ * (1 - xj j ℓ)) :=
              Finset.sum_congr rfl fun ℓ _ => by ring
        _ = ∑ ℓ ∈ S_pos, p0 ℓ - ∑ ℓ ∈ S_pos, p0 ℓ * (1 - xj j ℓ) := Finset.sum_sub_distrib ..
        _ = 1 - PMF.hellingerSq (P z0) (P (ej j)) := by rw [hp0_sum_pos, hhj_eq j]
    linarith
  have hhq_eq :
      PMF.hellingerSq (P z0) (P z1) = ∑ ℓ ∈ S_pos, p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) := by
    have hbc : ∑ ℓ : L, Real.sqrt (p0 ℓ * q ℓ) = ∑ ℓ ∈ S_pos, p0 ℓ * ∏ j : Fin k, xj j ℓ := by
      have h1 : ∑ ℓ ∈ S_pos, Real.sqrt (p0 ℓ * q ℓ) = ∑ ℓ : L, Real.sqrt (p0 ℓ * q ℓ) := by
        refine Finset.sum_subset (subset_univ S_pos) fun ℓ _ hnot => ?_
        have hpz : p0 ℓ = 0 :=
          le_antisymm (not_lt.mp fun hp => hnot (mem_filter.mpr ⟨mem_univ _, hp⟩))
            ENNReal.toReal_nonneg
        simp [hpz]
      rw [← h1]
      exact Finset.sum_congr rfl fun ℓ hℓ => hsqrt_p0_q (mem_filter.mp hℓ).2
    calc PMF.hellingerSq (P z0) (P z1)
        = 1 - ∑ ℓ : L, Real.sqrt (p0 ℓ * q ℓ) := by
            rw [PMF.hellingerSq_eq_one_sub_bhattacharyya, PMF.bhattacharyya_eq_sum]
      _ = ∑ ℓ ∈ S_pos, p0 ℓ - ∑ ℓ ∈ S_pos, p0 ℓ * ∏ j : Fin k, xj j ℓ := by
            rw [hp0_sum_pos, hbc]
      _ = ∑ ℓ ∈ S_pos, p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hG_pt (ℓ : L) (hℓ : ℓ ∈ G) :
      p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) ≤
        p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ) + p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 := by
    obtain ⟨hS, hge⟩ := mem_filter.mp hℓ
    have hp0 : 0 < p0 ℓ := (mem_filter.mp hS).2
    have hxj_pos (j : Fin k) : 0 < xj j ℓ := lt_of_lt_of_le (by norm_num) (hge j)
    have hprod_pos : 0 < ∏ j : Fin k, xj j ℓ := Finset.prod_pos fun j _ => hxj_pos j
    have hlog : ∑ j : Fin k, ((xj j ℓ - 1) - (xj j ℓ - 1) ^ 2) ≤
        Real.log (∏ j : Fin k, xj j ℓ) := by
      rw [Real.log_prod fun j _ => (hxj_pos j).ne']
      exact Finset.sum_le_sum fun j _ => log_ge_sub_sub_sq (hge j)
    have hexp : 1 + ∑ j : Fin k, ((xj j ℓ - 1) - (xj j ℓ - 1) ^ 2) ≤ ∏ j : Fin k, xj j ℓ := by
      calc 1 + ∑ j : Fin k, ((xj j ℓ - 1) - (xj j ℓ - 1) ^ 2)
          ≤ Real.exp (∑ j : Fin k, ((xj j ℓ - 1) - (xj j ℓ - 1) ^ 2)) := by
            linarith [Real.add_one_le_exp (∑ j : Fin k, ((xj j ℓ - 1) - (xj j ℓ - 1) ^ 2))]
        _ ≤ Real.exp (Real.log (∏ j : Fin k, xj j ℓ)) := Real.exp_le_exp.mpr hlog
        _ = ∏ j : Fin k, xj j ℓ := Real.exp_log hprod_pos
    have hsub : 1 - ∏ j : Fin k, xj j ℓ ≤
        (∑ j : Fin k, (1 - xj j ℓ)) + ∑ j : Fin k, (xj j ℓ - 1) ^ 2 := by
      rw [Finset.sum_sub_distrib] at hexp
      have hneg : ∑ j : Fin k, (1 - xj j ℓ) = -∑ j : Fin k, (xj j ℓ - 1) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsub hp0.le]
  have hB_pt1 (ℓ : L) (hℓ : ℓ ∈ B) :
      p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) ≤ 4 * (p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2) := by
    obtain ⟨hS, hnot⟩ := mem_filter.mp hℓ
    have hp0 : 0 < p0 ℓ := (mem_filter.mp hS).2
    push Not at hnot
    obtain ⟨j0, hj0⟩ := hnot
    have hsq1 : (1 / 4 : ℝ) ≤ (xj j0 ℓ - 1) ^ 2 := by nlinarith
    have hsq2 : (1 / 4 : ℝ) ≤ ∑ j : Fin k, (xj j ℓ - 1) ^ 2 :=
      hsq1.trans (Finset.single_le_sum (f := fun j => (xj j ℓ - 1) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ j0))
    have hprod_nn : 0 ≤ ∏ j : Fin k, xj j ℓ := Finset.prod_nonneg fun j _ => hxj_nn j ℓ
    nlinarith
  have hB_pt2 (ℓ : L) (hℓ : ℓ ∈ B) :
      p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ≤
        (4 / 7 : ℝ) * M ℓ + (8 / 7 : ℝ) * (p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2) := by
    have hp0 : 0 < p0 ℓ := (mem_filter.mp (mem_filter.mp hℓ).1).2
    have hfac_pos (j : Fin k) : 0 < (1 + 7 * (xj j ℓ) ^ 2) / 8 := by positivity
    have hprod_pos : 0 < ∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8) :=
      Finset.prod_pos fun j _ => hfac_pos j
    have hlog : ∑ j : Fin k, ((7 / 4 : ℝ) * (xj j ℓ - 1) - 2 * (xj j ℓ - 1) ^ 2) ≤
        Real.log (∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8)) := by
      rw [Real.log_prod fun j _ => (hfac_pos j).ne']
      exact Finset.sum_le_sum fun j _ => log_mix78_ge (xj j ℓ)
    have hexp : 1 + ∑ j : Fin k, ((7 / 4 : ℝ) * (xj j ℓ - 1) - 2 * (xj j ℓ - 1) ^ 2) ≤
        ∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8) := by
      calc 1 + ∑ j : Fin k, ((7 / 4 : ℝ) * (xj j ℓ - 1) - 2 * (xj j ℓ - 1) ^ 2)
          ≤ Real.exp (∑ j : Fin k, ((7 / 4 : ℝ) * (xj j ℓ - 1) - 2 * (xj j ℓ - 1) ^ 2)) := by
            linarith [Real.add_one_le_exp
              (∑ j : Fin k, ((7 / 4 : ℝ) * (xj j ℓ - 1) - 2 * (xj j ℓ - 1) ^ 2))]
        _ ≤ Real.exp (Real.log (∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8))) :=
            Real.exp_le_exp.mpr hlog
        _ = ∏ j : Fin k, ((1 + 7 * (xj j ℓ) ^ 2) / 8) := Real.exp_log hprod_pos
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hp0.le
    rw [← hM_ratio hp0] at hmul
    linarith
  have hsplit (f : L → ℝ) : ∑ ℓ ∈ S_pos, f ℓ = (∑ ℓ ∈ G, f ℓ) + ∑ ℓ ∈ B, f ℓ :=
    (Finset.sum_filter_add_sum_filter_not S_pos (fun ℓ => ∀ j : Fin k, 1 / 2 ≤ xj j ℓ) f).symm
  have hG_sum : ∑ ℓ ∈ G, p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) ≤
      (∑ ℓ ∈ G, p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ)) +
        ∑ ℓ ∈ G, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hG_pt
  have hB_sum1 : ∑ ℓ ∈ B, p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ) ≤
      4 * ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hB_pt1
  have hB_sum2 : ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ≤
      (4 / 7 : ℝ) * (∑ ℓ ∈ B, M ℓ) +
        (8 / 7 : ℝ) * ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hB_pt2
  have hG_lin : ∑ ℓ ∈ G, p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ) =
      (∑ j : Fin k, PMF.hellingerSq (P z0) (P (ej j))) +
        ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) := by
    have hS_lin : ∑ ℓ ∈ S_pos, p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ) =
        ∑ j : Fin k, PMF.hellingerSq (P z0) (P (ej j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (hhj_eq j).symm
    have hnegB : ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ) =
        -∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    linarith [hsplit (fun ℓ => p0 ℓ * ∑ j : Fin k, (1 - xj j ℓ))]
  have hM_B : ∑ ℓ ∈ B, M ℓ ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg hM_nn).trans_eq hM_sum
  have hsq_tot : ∑ ℓ ∈ S_pos, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 ≤
      2 * ∑ j : Fin k, PMF.hellingerSq (P z0) (P (ej j)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hsq_le j
  have hsq_G_nn : 0 ≤ ∑ ℓ ∈ G, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 :=
    Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (mem_filter.mp (mem_filter.mp hℓ).1).2.le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_B_nn : 0 ≤ ∑ ℓ ∈ B, p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2 :=
    Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (mem_filter.mp (mem_filter.mp hℓ).1).2.le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_split := hsplit (fun ℓ => p0 ℓ * ∑ j : Fin k, (xj j ℓ - 1) ^ 2)
  have hhq_split := hsplit (fun ℓ => p0 ℓ * (1 - ∏ j : Fin k, xj j ℓ))
  linarith

end Papers.arxiv_2102_08476

end
