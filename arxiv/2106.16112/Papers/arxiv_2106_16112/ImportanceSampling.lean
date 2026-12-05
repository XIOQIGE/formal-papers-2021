module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2106_16112.Defs

import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.MachineLearning.PACLearning.DoubleSample
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Importance Sampling Framework for `(k, z)`-Clustering (Theorem 3.2 of `arXiv:2106.16112`)

This module proves **Theorem 3.2 (`\label{thm:framework_full}`, adapted from [FSS20, Theorem 31])**
unconditionally under standard Lean axioms, via:
1. A finite-domain relative `(ν, η)`-approximation theorem proved by double-sample symmetrization
   (`Cslib.MachineLearning.PACLearning.DoubleSample`) and Rademacher Hoeffding bounds
   (`Cslib.BitString.expect_exp_mul_sum_mul_signVal_le`).
2. A finite step-function layer-cake identity reducing weighted cost approximation for every
   `k`-center set `C ⊂ ℝ^d` to relative approximation on complements of `k`-fold unions of
   weighted metric balls.
3. The growth-function bound `≤ (max 2 |H|)^{k · sdim_max(ℝ_?^d)}` from Definition 3.1.

## Main definitions

- `importancePMF`: the importance sampling distribution `p(x) = σ(x) / ∑_{y ∈ X} σ(y)` on `X`.
- `sampledSupport`, `sampledWeight`: the weighted coreset `(S, w)` returned by Algorithm 1.
- `frameworkSampleCount`: the explicit sample size
  `N = ⌈(64 * T / ε²) * (D * log(64 * T * D / ε²) + log(4 / δ))⌉₊ + 1` where `D = k * sdim`.

## Main results

- `relative_vc_approx_prob`: relative `(ν, η)`-approximation bound for range spaces of polynomial
  growth `≤ (max 2 |H|)^D`.
- `importance_sampling_framework`: **Theorem 3.2**, showing that
  `N ≥ frameworkSampleCount k sdim (∑_{x ∈ X} σ(x)) ε δ` i.i.d. importance samples yield an
  `ε`-coreset for `(k, z)`-clustering with probability at least `1 - δ` (and size `≤ N`).
-/

public section

open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace Papers.arxiv_2106_16112

/-! ### Step 1: Finite-domain relative `(ν, η)`-approximation via double-sample symmetrization -/

section RelativeApprox

variable {α : Type*}

/-- Empirical frequency of a finite range `R : Finset α` in an `N`-sample `S : Fin N → α`. -/
noncomputable def empFreq {N : ℕ} (R : Finset α) (S : Fin N → α) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin N ↦ S i ∈ R).card : ℝ) / (N : ℝ)

/-- Trace (projection) `{R ∩ H | R ∈ ℛ}` of a range family `ℛ` onto a finite subset `H`. -/
noncomputable def traceFamily (ℛ : Set (Finset α)) (H : Finset α) : Finset (Finset α) := by
  classical
  exact H.powerset.filter fun A ↦ ∃ R ∈ ℛ, R ∩ H = A

/-- Population probability of a finite range `R : Finset α` under `p : PMF α`. -/
noncomputable def trueProb (p : PMF α) (R : Finset α) : ℝ :=
  ∑ x ∈ R, (p x).toReal

private lemma trueProb_nonneg (p : PMF α) (R : Finset α) : 0 ≤ trueProb p R :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma sum_toReal_pmf [Fintype α] (p : PMF α) : ∑ x : α, (p x).toReal = 1 := by
  have htsum : ∑' x : α, p x = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hfin : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]

private lemma trueProb_le_one [Finite α] (p : PMF α) (R : Finset α) : trueProb p R ≤ 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  calc trueProb p R
      ≤ ∑ x : α, (p x).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := sum_toReal_pmf p

private lemma empFreq_eq_sum_div [DecidableEq α] {N : ℕ} (R : Finset α) (S : Fin N → α) :
    empFreq R S = (∑ i : Fin N, if S i ∈ R then (1 : ℝ) else 0) / (N : ℝ) := by
  classical
  unfold empFreq
  rw [Finset.sum_boole]
  congr 3
  ext i
  simp

/-- Chebyshev variance identity for i.i.d. Bernoulli indicators under `PMF.pi`. -/
private lemma chebyshev_empFreq_tail [Finite α] (p : PMF α) (R : Finset α) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N ↦ p).toOuterMeasure
      {S : Fin N → α | t < |empFreq R S - trueProb p R|}).toReal ≤
      trueProb p R / ((N : ℝ) * t ^ 2) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  set P := Cslib.Probability.PMF.pi fun _ : Fin N ↦ p
  set q := trueProb p R
  let f : α → ℝ := fun x ↦ (if x ∈ R then (1 : ℝ) else 0) - q
  have hf_mean : ∑ x : α, (p x).toReal * f x = 0 := by
    have h1 : ∑ x : α, (p x).toReal * (if x ∈ R then (1 : ℝ) else 0) = q := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    have h2 : ∑ x : α, (p x).toReal * q = q := by
      rw [← Finset.sum_mul, sum_toReal_pmf p, one_mul]
    calc ∑ x : α, (p x).toReal * f x
        = ∑ x : α, ((p x).toReal * (if x ∈ R then (1 : ℝ) else 0) - (p x).toReal * q) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [f]; ring
      _ = (∑ x : α, (p x).toReal * (if x ∈ R then (1 : ℝ) else 0)) -
            (∑ x : α, (p x).toReal * q) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hf_sq : ∑ x : α, (p x).toReal * f x ^ 2 = q * (1 - q) := by
    have h1 : ∑ x : α, (p x).toReal * (if x ∈ R then (1 : ℝ) else 0) = q := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    have h2 : ∑ x : α, (p x).toReal * q = q := by
      rw [← Finset.sum_mul, sum_toReal_pmf p, one_mul]
    have h3 : ∑ x : α, (p x).toReal * q ^ 2 = q ^ 2 := by
      rw [← Finset.sum_mul, sum_toReal_pmf p, one_mul]
    have hpt : ∀ x : α, f x ^ 2 = (1 - 2 * q) * (if x ∈ R then (1 : ℝ) else 0) + q ^ 2 := by
      intro x
      dsimp only [f]
      split_ifs <;> ring
    calc ∑ x : α, (p x).toReal * f x ^ 2
        = ∑ x : α, ((1 - 2 * q) * ((p x).toReal * (if x ∈ R then (1 : ℝ) else 0)) +
            (p x).toReal * q ^ 2) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpt x]; ring
      _ = (1 - 2 * q) * (∑ x : α, (p x).toReal * (if x ∈ R then (1 : ℝ) else 0)) +
            (∑ x : α, (p x).toReal * q ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - 2 * q) * q + q ^ 2 := by rw [h1, h3]
      _ = q * (1 - q) := by ring
  -- Off-diagonal product expectation vanishes by independence of coordinates under `PMF.pi`.
  have hoff_zero : ∀ i j : Fin N, i ≠ j →
      ∑ S : Fin N → α, (P S).toReal * (f (S i) * f (S j)) = 0 := by
    intro i j hij
    -- Factor out coordinate `i` via `PMF.pi_bind_update`.
    have hfactor : ∀ S : Fin N → α,
        (P S).toReal = (p (S i)).toReal *
          ∏ r ∈ Finset.univ.erase i, (p (S r)).toReal := by
      intro S
      change ((Cslib.Probability.PMF.pi fun _ : Fin N ↦ p) S).toReal = _
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    -- Decouple coordinate `i` from the remaining coordinates via an explicit equivalence.
    let e : (Fin N → α) ≃ α × (∀ r : {r : Fin N // r ≠ i}, α) :=
      { toFun := fun S ↦ (S i, fun r ↦ S r.1)
        invFun := fun x r ↦ if h : r = i then x.1 else x.2 ⟨r, h⟩
        left_inv := fun S ↦ by ext r; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun ⟨a, rest⟩ ↦ by
          ext
          · simp
          · rename_i r; simp [r.2] }
    rw [← Equiv.sum_comp e.symm]
    have hterm : ∀ x : α × (∀ r : {r : Fin N // r ≠ i}, α),
        (P (e.symm x)).toReal * (f (e.symm x i) * f (e.symm x j)) =
          ((p x.1).toReal * f x.1) *
            ((∏ r ∈ Finset.univ.erase i, (p (e.symm x r)).toReal) * f (x.2 ⟨j, hij.symm⟩)) := by
      intro x
      rw [hfactor (e.symm x)]
      have hi_eq : e.symm x i = x.1 := by simp [e]
      have hj_eq : e.symm x j = x.2 ⟨j, hij.symm⟩ := by simp [e, hij.symm]
      rw [hi_eq, hj_eq]
      ring
    have hprod_indep : ∀ (a : α) (rest : ∀ r : {r : Fin N // r ≠ i}, α),
        ∏ r ∈ Finset.univ.erase i, (p (e.symm (a, rest) r)).toReal =
          ∏ r : {r : Fin N // r ≠ i}, (p (rest r)).toReal := by
      intro a rest
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      refine Finset.prod_equiv (Equiv.subtypeEquivRight fun r ↦ by simp) (fun _ ↦ by simp) ?_
      intro r _
      have hne : r.1 ≠ i := (Finset.mem_erase.1 r.2).1
      have hval : e.symm (a, rest) r.1 = rest ⟨r.1, hne⟩ := by simp [e, hne]
      rw [hval]
      rfl
    calc ∑ x : α × (∀ r : {r : Fin N // r ≠ i}, α),
            (P (e.symm x)).toReal * (f (e.symm x i) * f (e.symm x j))
        = ∑ a : α, ∑ rest : (∀ r : {r : Fin N // r ≠ i}, α),
            ((p a).toReal * f a) *
              ((∏ r : {r : Fin N // r ≠ i}, (p (rest r)).toReal) * f (rest ⟨j, hij.symm⟩)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun rest _ ↦ ?_
          rw [hterm (a, rest), hprod_indep a rest]
      _ = (∑ a : α, (p a).toReal * f a) *
            (∑ rest : (∀ r : {r : Fin N // r ≠ i}, α),
              (∏ r : {r : Fin N // r ≠ i}, (p (rest r)).toReal) * f (rest ⟨j, hij.symm⟩)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hf_mean, zero_mul]
  -- Compute exact expected squared sum `𝔼[(∑ i, f (S i))²] = N * q * (1 - q)`.
  have hexp_sq : ∑ S : Fin N → α, (P S).toReal * (∑ i : Fin N, f (S i)) ^ 2 =
      (N : ℝ) * (q * (1 - q)) := by
    have hexpand : ∀ S : Fin N → α,
        (∑ i : Fin N, f (S i)) ^ 2 =
          (∑ i : Fin N, f (S i) ^ 2) +
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (S i) * f (S j) := by
      intro S
      rw [sq, Finset.sum_mul]
      have hsplit : ∀ i : Fin N,
          f (S i) * ∑ j : Fin N, f (S j) =
            f (S i) ^ 2 + ∑ j ∈ Finset.univ.erase i, f (S i) * f (S j) := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
    have hdiag : ∑ S : Fin N → α, (P S).toReal * ∑ i : Fin N, f (S i) ^ 2 =
        (N : ℝ) * (q * (1 - q)) := by
      dsimp only [P]
      rw [Cslib.Probability.PMF.sum_pi_mul_sum (p := fun _ : Fin N ↦ p)
        (score := fun _ x ↦ f x ^ 2)]
      simp_rw [hf_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff : ∑ S : Fin N → α,
        (P S).toReal * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (S i) * f (S j) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hoff_zero i j (Finset.mem_erase.1 hj).1.symm
    rw [hdiag, hoff, add_zero]
  -- Apply finite Markov's inequality on `{S | (N * t)² ≤ (∑ i, f (S i))²}`.
  set bad : Finset (Fin N → α) :=
    Finset.univ.filter fun S ↦ t < |empFreq R S - q|
  have hmeas_bad : (P.toOuterMeasure {S : Fin N → α | t < |empFreq R S - q|}).toReal =
      ∑ S ∈ bad, (P S).toReal := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
    have hset : {S : Fin N → α | t < |empFreq R S - q|} = (bad : Set (Fin N → α)) := by
      ext S; simp [bad]
    rw [hset, PMF.toMeasure_apply_finset]
    exact ENNReal.toReal_sum fun S _ ↦ P.apply_ne_top S
  rw [hmeas_bad]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hbound : ((N : ℝ) * t) ^ 2 * ∑ S ∈ bad, (P S).toReal ≤
      ∑ S : Fin N → α, (P S).toReal * (∑ i : Fin N, f (S i)) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ bad, ((N : ℝ) * t) ^ 2 * (P S).toReal
        ≤ ∑ S ∈ bad, (P S).toReal * (∑ i : Fin N, f (S i)) ^ 2 := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hlt : t < |empFreq R S - q| := (Finset.mem_filter.1 hS).2
          have hsum_eq : ∑ i : Fin N, f (S i) = (N : ℝ) * (empFreq R S - q) := by
            rw [empFreq_eq_sum_div]
            simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp
          have habs : (N : ℝ) * t ≤ |∑ i : Fin N, f (S i)| := by
            rw [hsum_eq, abs_mul, abs_of_pos hNpos]
            exact mul_le_mul_of_nonneg_left hlt.le hNpos.le
          have hsq : ((N : ℝ) * t) ^ 2 ≤ (∑ i : Fin N, f (S i)) ^ 2 := by
            rw [← sq_abs (∑ i : Fin N, f (S i))]
            exact pow_le_pow_left₀ (by positivity) habs 2
          rw [mul_comm (((N : ℝ) * t) ^ 2)]
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      _ ≤ ∑ S : Fin N → α, (P S).toReal * (∑ i : Fin N, f (S i)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [hexp_sq] at hbound
  have h1q : q * (1 - q) ≤ q := by
    have hq0 : 0 ≤ q := trueProb_nonneg p R
    nlinarith [trueProb_le_one p R]
  have hden : 0 < ((N : ℝ) * t) ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hstep : (N : ℝ) * t ^ 2 * ∑ S ∈ bad, (P S).toReal ≤ q * (1 - q) := by
    have hmul : (N : ℝ) * ((N : ℝ) * t ^ 2 * ∑ S ∈ bad, (P S).toReal) ≤
        (N : ℝ) * (q * (1 - q)) := by
      have : (N : ℝ) * ((N : ℝ) * t ^ 2 * ∑ S ∈ bad, (P S).toReal) =
          ((N : ℝ) * t) ^ 2 * ∑ S ∈ bad, (P S).toReal := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hNpos
  linarith

/-- Two-sided Rademacher Hoeffding tail bound on `Fin N → Bool` using
`Cslib.BitString.expect_exp_mul_sum_mul_signVal_le`. -/
private lemma rademacher_tail_le {N : ℕ} (a : Fin N → ℝ) {V t : ℝ} (hV : 0 < V)
    (ha : ∑ i : Fin N, a i ^ 2 ≤ V) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun σ : Fin N → Bool ↦
      t < |∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)|).card : ℝ) ≤
      (2 : ℝ) ^ N * (2 * Real.exp (-(t ^ 2 / (2 * V)))) := by
  -- One-sided bound for any vector `b` with `∑ b i ^ 2 ≤ V`.
  have one_sided : ∀ b : Fin N → ℝ, ∑ i : Fin N, b i ^ 2 ≤ V →
      ((Finset.univ.filter fun σ : Fin N → Bool ↦
        t < ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)).card : ℝ) ≤
        (2 : ℝ) ^ N * Real.exp (-(t ^ 2 / (2 * V))) := by
    intro b hb
    set s : ℝ := t / V
    have hs : 0 ≤ s := div_nonneg ht hV.le
    have hmgf := Cslib.BitString.expect_exp_mul_sum_mul_signVal_le b s
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at hmgf
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hsum_le : ∑ σ : Fin N → Bool,
        Real.exp (s * ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)) ≤
        (2 : ℝ) ^ N * Real.exp (s ^ 2 * V / 2) := by
      have h1 := (div_le_iff₀ h2N).1 hmgf
      have h2 : Real.exp (s ^ 2 * (∑ i : Fin N, b i ^ 2) / 2) ≤ Real.exp (s ^ 2 * V / 2) := by
        apply Real.exp_le_exp.2
        have : s ^ 2 * (∑ i : Fin N, b i ^ 2) ≤ s ^ 2 * V :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg s)
        linarith
      calc ∑ σ : Fin N → Bool, Real.exp (s * ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i))
          ≤ Real.exp (s ^ 2 * (∑ i : Fin N, b i ^ 2) / 2) * (2 : ℝ) ^ N := h1
        _ ≤ Real.exp (s ^ 2 * V / 2) * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_right h2 h2N.le
        _ = (2 : ℝ) ^ N * Real.exp (s ^ 2 * V / 2) := mul_comm _ _
    set F := Finset.univ.filter fun σ : Fin N → Bool ↦
      t < ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)
    have hmarkov : (F.card : ℝ) * Real.exp (s * t) ≤
        ∑ σ : Fin N → Bool, Real.exp (s * ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)) := by
      calc (F.card : ℝ) * Real.exp (s * t)
          = ∑ _σ ∈ F, Real.exp (s * t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ F, Real.exp (s * ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)) := by
            refine Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.2 ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hσ).2.le hs
        _ ≤ ∑ σ : Fin N → Bool,
              Real.exp (s * ∑ i : Fin N, b i * Cslib.BitString.signVal (σ i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hcomb := hmarkov.trans hsum_le
    rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at hcomb
    have hexp_eq : s ^ 2 * V / 2 - s * t = -(t ^ 2 / (2 * V)) := by
      dsimp only [s]
      field_simp
      ring
    rwa [hexp_eq] at hcomb
  have hsub :
      (Finset.univ.filter fun σ : Fin N → Bool ↦
        t < |∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)|) ⊆
      (Finset.univ.filter fun σ : Fin N → Bool ↦
        t < ∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)) ∪
      (Finset.univ.filter fun σ : Fin N → Bool ↦
        t < ∑ i : Fin N, (-a i) * Cslib.BitString.signVal (σ i)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    rcases lt_or_ge (∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)) 0 with hlt | hge
    · right
      rw [abs_of_neg hlt] at hσ
      simpa only [neg_mul, Finset.sum_neg_distrib] using hσ
    · left
      rwa [abs_of_nonneg hge] at hσ
  have hcard_le :
      ((Finset.univ.filter fun σ : Fin N → Bool ↦
        t < |∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)|).card : ℝ) ≤
      ((Finset.univ.filter fun σ : Fin N → Bool ↦
        t < ∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)).card : ℝ) +
      ((Finset.univ.filter fun σ : Fin N → Bool ↦
        t < ∑ i : Fin N, (-a i) * Cslib.BitString.signVal (σ i)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hneg_sq : ∑ i : Fin N, (-a i) ^ 2 ≤ V := by
    simpa only [neg_sq] using ha
  linarith [hcard_le, one_sided a ha, one_sided (fun i ↦ -a i) hneg_sq]

/-- **Relative `(ν, η)`-Approximation Theorem** (Vapnik–Chervonenkis / Li–Long–Srinivasan /
Har-Peled–Sharir):
Let `p : PMF α` on a finite type `α`, and let `ℛ ⊆ Finset α` have polynomial trace bound
`|{R ∩ H : R ∈ ℛ}| ≤ (max 2 |H|)^D` for all nonempty `H ⊆ α`. For `η ∈ (0, 1/2]`, `ν > 0`, and
`N ≥ 1` with `8 ≤ N * η² * ν`, the probability that `N` i.i.d. draws from `p` fail to satisfy
`|empFreq R S - trueProb p R| ≤ η * (trueProb p R + ν)` for all `R ∈ ℛ` is at most
`4 * (2N)^D * exp (-η² ν N / 4)`. -/
theorem relative_vc_approx_prob [Finite α] (p : PMF α) {ℛ : Set (Finset α)} {D N : ℕ}
    (hℛ : ∀ H : Finset α, H.Nonempty → (traceFamily ℛ H).card ≤ (max 2 H.card) ^ D)
    {η ν : ℝ} (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) (hν : 0 < ν) (hN : 1 ≤ N)
    (hNmin : 8 ≤ (N : ℝ) * η ^ 2 * ν) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N ↦ p).toOuterMeasure
      {S : Fin N → α | ∃ R ∈ ℛ, η * (trueProb p R + ν) < |empFreq R S - trueProb p R|}).toReal ≤
      4 * ((2 * N : ℕ) : ℝ) ^ D * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  set μ : Measure α := p.toMeasure
  set νN : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  have hpi_eq : (Cslib.Probability.PMF.pi fun _ : Fin N ↦ p).toMeasure = νN :=
    Cslib.Probability.PMF.toMeasure_pi (fun _ : Fin N ↦ p)
  set A : Set (Fin N → α) :=
    {S | ∃ R ∈ ℛ, η * (trueProb p R + ν) < |empFreq R S - trueProb p R|}
  set J : Set ((Fin N → α) × (Fin N → α)) :=
    {z | ∃ R ∈ ℛ,
      (η / 4) * (empFreq R z.1 + empFreq R z.2 + 2 * ν) < |empFreq R z.1 - empFreq R z.2|}
  -- Step 1: Double-sample symmetrization `νN A ≤ 2 * (νN.prod νN) J`.
  have hsymm : νN A ≤ 2 * (νN.prod νN) J := by
    refine Cslib.MachineLearning.PACLearning.measure_le_two_mul_measure_prod νN νN A
      (MeasurableSet.of_discrete) fun S hS ↦ ?_
    obtain ⟨R, hR, hgt⟩ := hS
    set q := trueProb p R
    have hq0 : 0 ≤ q := trueProb_nonneg p R
    have ha0 : 0 ≤ empFreq R S := by unfold empFreq; positivity
    set t : ℝ := (η / 4) * (q + ν)
    have ht_pos : 0 < t := by positivity
    have hfib_sub : {S' : Fin N → α | |empFreq R S' - q| ≤ t} ⊆ Prod.mk S ⁻¹' J := by
      intro S' hS'
      simp only [Set.mem_ofPred_eq] at hS'
      refine ⟨R, hR, ?_⟩
      dsimp only
      have hb0 : 0 ≤ empFreq R S' := by unfold empFreq; positivity
      -- Pure real algebra in both cases of `|empFreq R S - q| > η (q + ν)`.
      rcases le_or_gt q (empFreq R S) with hge | hlt
      · rw [abs_of_nonneg (sub_nonneg.2 hge)] at hgt
        have hS'_le : empFreq R S' ≤ q + t := (abs_le.1 hS').2 |> fun h ↦ by linarith
        have hdiff_pos : 0 < empFreq R S - empFreq R S' := by
          dsimp only [t] at hS'_le
          nlinarith
        rw [abs_of_pos hdiff_pos]
        dsimp only [t] at hS'_le
        nlinarith
      · rw [abs_of_neg (sub_neg.2 hlt)] at hgt
        have hS'_ge : q - t ≤ empFreq R S' := (abs_le.1 hS').1 |> fun h ↦ by linarith
        have hS'_le : empFreq R S' ≤ q + t := (abs_le.1 hS').2 |> fun h ↦ by linarith
        have hdiff_neg : empFreq R S - empFreq R S' < 0 := by
          dsimp only [t] at hS'_ge
          nlinarith
        rw [abs_of_neg hdiff_neg]
        dsimp only [t] at hS'_ge hS'_le
        nlinarith
    have htail := chebyshev_empFreq_tail p R hN ht_pos
    have htail_half : q / ((N : ℝ) * t ^ 2) ≤ 1 / 2 := by
      have hamgm : 4 * ν * q ≤ (q + ν) ^ 2 := by nlinarith [sq_nonneg (q - ν)]
      have hden : 0 < (N : ℝ) * t ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      dsimp only [t]
      nlinarith [sq_nonneg η]
    have hbad_le : (νN {S' | t < |empFreq R S' - q|}).toReal ≤ 1 / 2 := by
      rw [← hpi_eq, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
      exact htail.trans htail_half
    have hgood_ge : (1 / 2 : ℝ≥0∞) ≤ νN {S' | |empFreq R S' - q| ≤ t} := by
      have hcompl : {S' : Fin N → α | |empFreq R S' - q| ≤ t} =
          {S' : Fin N → α | t < |empFreq R S' - q|}ᶜ := by
        ext S'; simp [not_lt]
      rw [hcompl, prob_compl_eq_one_sub MeasurableSet.of_discrete]
      have hle_enn : νN {S' : Fin N → α | t < |empFreq R S' - q|} ≤ ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hbad_le
      have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hhalf_eq] at hle_enn
      have h1 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
      calc (1 / 2 : ℝ≥0∞)
          = (1 / 2 + 1 / 2) - 1 / 2 := (ENNReal.add_sub_cancel_right (by norm_num)).symm
        _ = 1 - 1 / 2 := by rw [h1]
        _ ≤ 1 - νN {S' : Fin N → α | t < |empFreq R S' - q|} := tsub_le_tsub_left hle_enn 1
    exact hgood_ge.trans (measure_mono hfib_sub)
  -- Step 2: Conditional swap-sign bound for every fixed `z = (S, S')`.
  set Kbound : ℝ := 2 * ((2 * N : ℕ) : ℝ) ^ D * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4))
  have hswap : ∀ z : (Fin N → α) × (Fin N → α),
      ((Finset.univ.filter fun σ : Fin N → Bool ↦
        Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card : ℝ≥0∞) ≤
        (2 : ℝ≥0∞) ^ N * ENNReal.ofReal Kbound := by
    intro z
    set H : Finset α := (Finset.univ.image z.1) ∪ (Finset.univ.image z.2)
    have hH_ne : H.Nonempty :=
      ⟨z.1 ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    have hH_card : H.card ≤ 2 * N := by
      calc H.card ≤ (Finset.univ.image z.1).card + (Finset.univ.image z.2).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin N)).card + (Finset.univ : Finset (Fin N)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * N := by rw [Finset.card_univ, Fintype.card_fin]; omega
    set trace : Finset (Finset α) := H.powerset.filter fun B ↦ ∃ R ∈ ℛ, R ∩ H = B
    have htrace_eq : trace = traceFamily ℛ H := by
      unfold traceFamily
      ext B
      simp [trace]
    have htrace_card : trace.card ≤ (2 * N) ^ D := by
      calc trace.card = (traceFamily ℛ H).card := by rw [htrace_eq]
        _ ≤ (max 2 H.card) ^ D := hℛ H hH_ne
        _ ≤ (2 * N) ^ D := Nat.pow_le_pow_left (max_le (by omega) hH_card) D
    -- For each `σ`, membership in `J` only depends on `R ∩ H ∈ trace`.
    have hfilter_sub :
        (Finset.univ.filter fun σ : Fin N → Bool ↦
          Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J) ⊆
        trace.biUnion fun B ↦ Finset.univ.filter fun σ : Fin N → Bool ↦
          (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
            empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
            |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
              empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2| := by
      intro σ hσ
      obtain ⟨R, hR, hgt⟩ := (Finset.mem_filter.1 hσ).2
      have hRH_mem : R ∩ H ∈ trace :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right, R, hR, rfl⟩
      refine Finset.mem_biUnion.2 ⟨R ∩ H, hRH_mem, Finset.mem_filter.2 ⟨Finset.mem_univ σ, ?_⟩⟩
      have h1 : empFreq (R ∩ H) (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 =
          empFreq R (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 := by
        unfold empFreq
        congr 3
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        have him : (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 i ∈ H := by
          rw [Cslib.MachineLearning.PACLearning.fst_swapSamples_apply]
          split_ifs
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, him⟩⟩
      have h2 : empFreq (R ∩ H) (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 =
          empFreq R (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 := by
        unfold empFreq
        congr 3
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        have him : (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 i ∈ H := by
          rw [Cslib.MachineLearning.PACLearning.snd_swapSamples_apply]
          split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, him⟩⟩
      rw [h1, h2]
      exact hgt
    -- Bound the fiber for each fixed trace set `B ∈ trace` via `rademacher_tail_le`.
    have hsingle : ∀ B ∈ trace,
        ((Finset.univ.filter fun σ : Fin N → Bool ↦
          (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
            empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
            |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
              empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2|).card : ℝ) ≤
          (2 : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4))) := by
      intro B _
      let u : Fin N → ℝ := fun i ↦ if z.1 i ∈ B then 1 else 0
      let v : Fin N → ℝ := fun i ↦ if z.2 i ∈ B then 1 else 0
      let a : Fin N → ℝ := fun i ↦ u i - v i
      set K : ℝ := ∑ i : Fin N, (u i + v i)
      have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by
        dsimp only [u, v]; split_ifs <;> norm_num
      have ha_sq : ∑ i : Fin N, a i ^ 2 ≤ K := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [a, u, v]; split_ifs <;> norm_num
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hswap_sum : ∀ σ : Fin N → Bool,
          empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
            empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 = K / (N : ℝ) := by
        intro σ
        rw [empFreq_eq_sum_div, empFreq_eq_sum_div, ← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Cslib.MachineLearning.PACLearning.fst_swapSamples_apply,
          Cslib.MachineLearning.PACLearning.snd_swapSamples_apply]
        dsimp only [u, v]
        cases σ i <;> simp [add_comm]
      have hswap_diff : ∀ σ : Fin N → Bool,
          empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
            empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 =
            (∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)) / (N : ℝ) := by
        intro σ
        rw [empFreq_eq_sum_div, empFreq_eq_sum_div, ← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Cslib.MachineLearning.PACLearning.fst_swapSamples_apply,
          Cslib.MachineLearning.PACLearning.snd_swapSamples_apply]
        dsimp only [a, u, v]
        cases σ i <;> simp [Cslib.BitString.signVal]
      by_cases hK0 : K = 0
      · have ha0 : ∀ i, a i = 0 := by
          intro i
          have hsq0 : ∑ j : Fin N, a j ^ 2 ≤ 0 := hK0 ▸ ha_sq
          have hterm0 : a i ^ 2 ≤ 0 :=
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans hsq0
          exact sq_eq_zero_iff.1 (le_antisymm hterm0 (sq_nonneg _))
        have hempty :
            (Finset.univ.filter fun σ : Fin N → Bool ↦
              (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
                empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
                |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
                  empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2|) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _
          rw [hswap_sum σ, hswap_diff σ]
          simp only [ha0, zero_mul, Finset.sum_const_zero, zero_div, abs_zero, not_lt]
          rw [hK0, zero_div, zero_add]
          positivity
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hKpos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
        set t : ℝ := (η / 4) * (K + 2 * (N : ℝ) * ν)
        have ht_nonneg : 0 ≤ t := by positivity
        have hfilt_eq :
            (Finset.univ.filter fun σ : Fin N → Bool ↦
              (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
                empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
                |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
                  empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2|) =
            (Finset.univ.filter fun σ : Fin N → Bool ↦
              t < |∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)|) := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hswap_sum σ, hswap_diff σ, abs_div, abs_of_pos hNpos, lt_div_iff₀ hNpos]
          have hmul_eq : (η / 4) * (K / (N : ℝ) + 2 * ν) * (N : ℝ) = t := by
            dsimp only [t]
            field_simp
          rw [hmul_eq]
        rw [hfilt_eq]
        have hrad := rademacher_tail_le a hKpos ha_sq ht_nonneg
        have hexp_mono : Real.exp (-(t ^ 2 / (2 * K))) ≤
            Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4)) := by
          apply Real.exp_le_exp.2
          rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
          dsimp only [t]
          have hamgm : 8 * (N : ℝ) * ν * K ≤ (K + 2 * (N : ℝ) * ν) ^ 2 := by
            nlinarith [sq_nonneg (K - 2 * (N : ℝ) * ν)]
          nlinarith [sq_nonneg η]
        calc ((Finset.univ.filter fun σ : Fin N → Bool ↦
                t < |∑ i : Fin N, a i * Cslib.BitString.signVal (σ i)|).card : ℝ)
            ≤ (2 : ℝ) ^ N * (2 * Real.exp (-(t ^ 2 / (2 * K)))) := hrad
          _ ≤ (2 : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4))) := by
              gcongr
    -- Sum over `B ∈ trace`.
    have hcard_real :
        ((Finset.univ.filter fun σ : Fin N → Bool ↦
          Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card : ℝ) ≤
          (2 : ℝ) ^ N * Kbound := by
      have hunion_nat :
          (Finset.univ.filter fun σ : Fin N → Bool ↦
            Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card ≤
          ∑ B ∈ trace,
            (Finset.univ.filter fun σ : Fin N → Bool ↦
              (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
                empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
                |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
                  empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2|).card :=
        (Finset.card_le_card hfilter_sub).trans Finset.card_biUnion_le
      calc ((Finset.univ.filter fun σ : Fin N → Bool ↦
              Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card : ℝ)
          ≤ ∑ B ∈ trace,
              ((Finset.univ.filter fun σ : Fin N → Bool ↦
                (η / 4) * (empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 +
                  empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2 + 2 * ν) <
                  |empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).1 -
                    empFreq B (Cslib.MachineLearning.PACLearning.swapSamples σ z).2|).card :
                  ℝ) := by
            exact_mod_cast hunion_nat
        _ ≤ ∑ _B ∈ trace, (2 : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4))) :=
            Finset.sum_le_sum hsingle
        _ = (trace.card : ℝ) * ((2 : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((2 * N) ^ D : ℕ) : ℝ) *
              ((2 : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4)))) := by
            gcongr
        _ = (2 : ℝ) ^ N * Kbound := by
            dsimp only [Kbound]
            push_cast
            ring
    have hKnonneg : 0 ≤ Kbound := by positivity
    calc ((Finset.univ.filter fun σ : Fin N → Bool ↦
            Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card : ℝ≥0∞)
        = ENNReal.ofReal ((Finset.univ.filter fun σ : Fin N → Bool ↦
            Cslib.MachineLearning.PACLearning.swapSamples σ z ∈ J).card : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N * Kbound) := ENNReal.ofReal_le_ofReal hcard_real
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ENNReal.ofReal Kbound :=
          ENNReal.ofReal_mul (by positivity)
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal Kbound := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  -- Step 3: Combine via `measure_prod_le_of_card_filter_swapSamples_mem_le`.
  have hprod_le : (νN.prod νN) J ≤ ENNReal.ofReal Kbound :=
    Cslib.MachineLearning.PACLearning.measure_prod_le_of_card_filter_swapSamples_mem_le μ
      MeasurableSet.of_discrete (ENNReal.ofReal Kbound) (fun z ↦ by convert hswap z)
  have hA_le : νN A ≤ ENNReal.ofReal (2 * Kbound) := by
    calc νN A ≤ 2 * (νN.prod νN) J := hsymm
      _ ≤ 2 * ENNReal.ofReal Kbound := mul_le_mul_of_nonneg_left hprod_le zero_le
      _ = ENNReal.ofReal (2 * Kbound) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete), hpi_eq]
  calc (νN A).toReal
      ≤ (ENNReal.ofReal (2 * Kbound)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_le
    _ = 2 * Kbound := ENNReal.toReal_ofReal (by positivity)
    _ = 4 * ((2 * N : ℕ) : ℝ) ^ D * Real.exp (-(η ^ 2 * ν * (N : ℝ) / 4)) := by
        dsimp only [Kbound]; ring

end RelativeApprox

/-! ### Step 2: Finite step-function layer-cake reduction -/

/-- Exact telescoping representation of a function `f : α → [0, 1]` on a finite set `X` in terms of
its strict superlevel sets `{x ∈ X | r < f x}`. -/
private lemma finite_layer_cake {α : Type*} (X : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ X, 0 ≤ f x) (hf1 : ∀ x ∈ X, f x ≤ 1)
    (w₁ w₂ : α → ℝ) {η ν : ℝ} (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hlevel : ∀ r : ℝ, 0 ≤ r →
      |∑ x ∈ X.filter (fun x ↦ r < f x), w₁ x -
        ∑ x ∈ X.filter (fun x ↦ r < f x), w₂ x| ≤
        η * (∑ x ∈ X.filter (fun x ↦ r < f x), w₂ x + ν)) :
    |∑ x ∈ X, w₁ x * f x - ∑ x ∈ X, w₂ x * f x| ≤
      η * (∑ x ∈ X, w₂ x * f x + ν) := by
  classical
  -- Sort distinct values `V = insert 0 (X.image f)` strictly increasingly: `v_0 < ... < v_m`.
  let V : Finset ℝ := insert 0 (X.image f)
  let L : List ℝ := V.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    ((V.pairwise_sort (· ≤ ·)).and (V.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ y : ℝ, y ∈ L ↔ y ∈ V := fun y ↦ Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ L := (hL_mem 0).2 (Finset.mem_insert_self 0 _)
  have hL_pos : 0 < L.length := List.length_pos_of_mem h0_mem
  have hL_nonneg : ∀ y ∈ L, 0 ≤ y := by
    intro y hy
    rcases Finset.mem_insert.1 ((hL_mem y).1 hy) with rfl | himg
    · exact le_rfl
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 himg
      exact hf0 x hx
  have hL_le_one : ∀ y ∈ L, y ≤ 1 := by
    intro y hy
    rcases Finset.mem_insert.1 ((hL_mem y).1 hy) with rfl | himg
    · exact zero_le_one
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 himg
      exact hf1 x hx
  have hL_mono : ∀ i j : Fin L.length, i < j → L.get i < L.get j := by
    intro i j hij
    exact List.pairwise_iff_get.1 hL_sorted i j hij
  have hL0 : L.get ⟨0, hL_pos⟩ = 0 := by
    have hge : 0 ≤ L.get ⟨0, hL_pos⟩ := hL_nonneg _ (List.get_mem L _)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 h0_mem
    rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
    · have : idx = ⟨0, hL_pos⟩ := Fin.ext h0
      rw [← this, hidx]
    · have hlt := hL_mono ⟨0, hL_pos⟩ idx hpos
      rw [hidx] at hlt
      linarith
  set m : ℕ := L.length - 1
  have hm_eq : L.length = m + 1 := by omega
  let v : Fin (m + 1) → ℝ := fun i ↦ L.get (i.cast hm_eq.symm)
  have hv0 : v 0 = 0 := hL0
  have hv_mono : ∀ i j : Fin (m + 1), i < j → v i < v j := fun i j hij ↦
    hL_mono _ _ hij
  have hv_nonneg : ∀ i : Fin (m + 1), 0 ≤ v i := fun i ↦ hL_nonneg _ (List.get_mem L _)
  have hv_le_one : ∀ i : Fin (m + 1), v i ≤ 1 := fun i ↦ hL_le_one _ (List.get_mem L _)
  -- Step-function identity: `f x = ∑ t, (v t.succ - v t.castSucc) * 1_{v t.castSucc < f x}`.
  have hstep : ∀ x ∈ X,
      f x = ∑ t : Fin m,
        (v t.succ - v t.castSucc) * (if v t.castSucc < f x then (1 : ℝ) else 0) := by
    intro x hx
    have hfx_mem : f x ∈ L :=
      (hL_mem (f x)).2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx))
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hfx_mem
    let s : Fin (m + 1) := idx.cast hm_eq
    have hvs : v s = f x := by
      dsimp only [v, s]
      simpa using hidx
    rw [← hvs]
    have hsplit : ∀ t : Fin m,
        (v t.succ - v t.castSucc) * (if v t.castSucc < v s then (1 : ℝ) else 0) =
          if t.1 < s.1 then v t.succ - v t.castSucc else 0 := by
      intro t
      by_cases hts : t.1 < s.1
      · have hlt : v t.castSucc < v s := hv_mono t.castSucc s hts
        simp [hts, hlt]
      · have hge : v s ≤ v t.castSucc := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hts) with heq | hlt
          · have : s = t.castSucc := Fin.ext heq
            rw [this]
          · exact (hv_mono s t.castSucc hlt).le
        simp [hts, not_lt.2 hge]
    simp_rw [hsplit]
    -- Evaluate telescoping sum `∑_{t < s} (v (t+1) - v t) = v s - v 0 = v s`.
    have htele : ∀ k : ℕ, (hk : k ≤ m) →
        ∑ t : Fin m, (if t.1 < k then v t.succ - v t.castSucc else 0) = v ⟨k, by omega⟩ - v 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hstep_sum :
            ∑ t : Fin m, (if t.1 < k + 1 then v t.succ - v t.castSucc else 0) =
              (∑ t : Fin m, (if t.1 < k then v t.succ - v t.castSucc else 0)) +
                (v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩) := by
          let tk : Fin m := ⟨k, by omega⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tk)]
          have htk_eq : (if tk.1 < k + 1 then v tk.succ - v tk.castSucc else 0) =
              v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩ := by
            simp [tk]
          rw [htk_eq]
          have hrest :
              ∑ t ∈ Finset.univ.erase tk,
                  (if t.1 < k + 1 then v t.succ - v t.castSucc else 0) =
                ∑ t : Fin m, (if t.1 < k then v t.succ - v t.castSucc else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tk)]
            have htk0 : (if tk.1 < k then v tk.succ - v tk.castSucc else 0) = 0 := by
              simp [tk]
            rw [htk0, zero_add]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hne : t.1 ≠ k := fun h ↦ (Finset.mem_erase.1 ht).1 (Fin.ext h)
            have hiff : t.1 < k + 1 ↔ t.1 < k := by omega
            simp [hiff]
          rw [hrest, add_comm]
        rw [hstep_sum, ih (by omega)]
        ring
    rw [htele s.1 (by omega), hv0, sub_zero]
  -- Swap sums and apply triangle inequality on each level `v t.castSucc`.
  have hrewrite : ∀ w : α → ℝ,
      ∑ x ∈ X, w x * f x =
        ∑ t : Fin m, (v t.succ - v t.castSucc) *
          ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w x := by
    intro w
    calc ∑ x ∈ X, w x * f x
        = ∑ x ∈ X, ∑ t : Fin m,
            (v t.succ - v t.castSucc) * (if v t.castSucc < f x then w x else 0) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          conv_lhs => rw [hstep x hx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ t : Fin m, ∑ x ∈ X,
            (v t.succ - v t.castSucc) * (if v t.castSucc < f x then w x else 0) :=
          Finset.sum_comm
      _ = ∑ t : Fin m, (v t.succ - v t.castSucc) *
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w x := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_filter]
  rw [hrewrite w₁, hrewrite w₂, ← Finset.sum_sub_distrib]
  have hdiff_sum :
      ∑ t : Fin m, ((v t.succ - v t.castSucc) *
          ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₁ x -
        (v t.succ - v t.castSucc) *
          ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x) =
      ∑ t : Fin m, (v t.succ - v t.castSucc) *
        (∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₁ x -
          ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x) :=
    Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hdiff_sum]
  have hsum_diffs : ∑ t : Fin m, (v t.succ - v t.castSucc) ≤ 1 := by
    have htele : ∀ k : ℕ, (hk : k ≤ m) →
        ∑ t : Fin m, (if t.1 < k then v t.succ - v t.castSucc else 0) = v ⟨k, by omega⟩ - v 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let tk : Fin m := ⟨k, by omega⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tk)]
        have htk : (if tk.1 < k + 1 then v tk.succ - v tk.castSucc else 0) =
            v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩ := by simp [tk]
        rw [htk]
        have hrest :
            ∑ t ∈ Finset.univ.erase tk,
                (if t.1 < k + 1 then v t.succ - v t.castSucc else 0) =
              ∑ t : Fin m, (if t.1 < k then v t.succ - v t.castSucc else 0) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tk)]
          have htk0 : (if tk.1 < k then v tk.succ - v tk.castSucc else 0) = 0 := by simp [tk]
          rw [htk0, zero_add]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hne : t.1 ≠ k := fun h ↦ (Finset.mem_erase.1 ht).1 (Fin.ext h)
          have hiff : t.1 < k + 1 ↔ t.1 < k := by omega
          simp [hiff]
        rw [hrest, ih (by omega)]
        ring
    have heq : ∑ t : Fin m, (v t.succ - v t.castSucc) = v ⟨m, by omega⟩ - v 0 := by
      have h := htele m le_rfl
      have hall : ∀ t : Fin m, (if t.1 < m then v t.succ - v t.castSucc else 0) =
          v t.succ - v t.castSucc := fun t ↦ by simp [t.2]
      simp_rw [hall] at h
      exact h
    rw [heq, hv0, sub_zero]
    exact hv_le_one ⟨m, by omega⟩
  calc |∑ t : Fin m, (v t.succ - v t.castSucc) *
          (∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₁ x -
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x)|
      ≤ ∑ t : Fin m, |(v t.succ - v t.castSucc) *
          (∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₁ x -
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin m, (v t.succ - v t.castSucc) *
          |∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₁ x -
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x| := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [abs_mul, abs_of_pos (sub_pos.2 (hv_mono t.castSucc t.succ (by simp)))]
    _ ≤ ∑ t : Fin m, (v t.succ - v t.castSucc) *
          (η * (∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x + ν)) := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
          (hlevel (v t.castSucc) (hv_nonneg t.castSucc))
          (sub_pos.2 (hv_mono t.castSucc t.succ (by simp))).le
    _ = η * ((∑ t : Fin m, (v t.succ - v t.castSucc) *
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x) +
          (∑ t : Fin m, (v t.succ - v t.castSucc)) * ν) := by
        rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ η * ((∑ t : Fin m, (v t.succ - v t.castSucc) *
            ∑ x ∈ X.filter (fun x ↦ v t.castSucc < f x), w₂ x) + ν) := by
        have h1 : (∑ t : Fin m, (v t.succ - v t.castSucc)) * ν ≤ 1 * ν :=
          mul_le_mul_of_nonneg_right hsum_diffs hν
        nlinarith

/-! ### Step 3: Importance sampling algorithm & Theorem 3.2 -/

/-- The importance sampling probability distribution `p(x) = σ(x) / ∑_{y ∈ X} σ(y)` on a finite
dataset `X` with nonnegative scores `σ` having positive total sum `T > 0`. -/
noncomputable def importancePMF {d : ℕ} (X : Finset (MissingPoint d)) (σ : MissingPoint d → ℝ)
    (hσ : ∀ x ∈ X, 0 ≤ σ x) (hT : 0 < ∑ y ∈ X, σ y) : PMF X :=
  ⟨fun x ↦ ENNReal.ofReal (σ x.1 / ∑ y ∈ X, σ y), by
    convert hasSum_fintype (fun x : X ↦ ENNReal.ofReal (σ x.1 / ∑ y ∈ X, σ y))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hσ x.1 x.2) hT.le)]
    have hsum : ∑ x : X, σ x.1 / ∑ y ∈ X, σ y = 1 := by
      rw [← Finset.sum_div, Finset.sum_coe_sort X σ, div_self hT.ne']
    rw [hsum, ENNReal.ofReal_one]⟩

/-- Support set `S ⊆ X` of an `N`-tuple of importance samples `S : Fin N → X`. -/
noncomputable def sampledSupport {d N : ℕ} {X : Finset (MissingPoint d)} (S : Fin N → X) :
    Finset (MissingPoint d) := by
  classical
  exact Finset.univ.image fun i : Fin N ↦ (S i).1

/-- Aggregated importance weight `w(x) = (#{i | S i = x} / N) * (T / σ(x))` assigned to each point
of `sampledSupport S` (Algorithm 1, `main.tex:484-494`). -/
noncomputable def sampledWeight {d N : ℕ} (X : Finset (MissingPoint d)) (σ : MissingPoint d → ℝ)
    (S : Fin N → X) (x : MissingPoint d) : ℝ := by
  classical
  exact if σ x = 0 then 0
    else ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ) *
      (∑ y ∈ X, σ y) / (σ x * (N : ℝ))

theorem sampledSupport_subset {d N : ℕ} {X : Finset (MissingPoint d)} (S : Fin N → X) :
    sampledSupport S ⊆ X := by
  classical
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
  exact (S i).2

theorem card_sampledSupport_le {d N : ℕ} {X : Finset (MissingPoint d)} (S : Fin N → X) :
    (sampledSupport S).card ≤ N := by
  classical
  exact (Finset.card_image_le).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

theorem sampledWeight_nonneg {d N : ℕ} {X : Finset (MissingPoint d)} {σ : MissingPoint d → ℝ}
    (hσ : ∀ x ∈ X, 0 ≤ σ x) (S : Fin N → X) {x : MissingPoint d} (hx : x ∈ X) :
    0 ≤ sampledWeight X σ S x := by
  classical
  unfold sampledWeight
  split_ifs with h0
  · exact le_rfl
  · have hsum : 0 ≤ ∑ y ∈ X, σ y := Finset.sum_nonneg hσ
    have hx0 : 0 ≤ σ x := hσ x hx
    positivity

/-- Explicit sample size `N` sufficient for Theorem 3.2:
`N = ⌈(64 * T / ε²) * (D * log (64 * T * D / ε²) + log (4 / δ))⌉₊ + 1` where `D = k * sdim`.
This is `O((T / ε²) * (k * sdim * log(T * k * sdim / ε²) + log(1 / δ))) = Õ(ε⁻² k sdim T)`. -/
noncomputable def frameworkSampleCount (k sdim : ℕ) (T ε δ : ℝ) : ℕ :=
  let D : ℝ := (k * sdim : ℕ)
  let M : ℝ := 16 * T / ε ^ 2
  ⌈2 * M * (D * Real.log (2 * M * D) + Real.log (4 / δ))⌉₊ + 1

/-- Monotonicity of `frameworkSampleCount` in the total sensitivity upper bound `T`. -/
theorem frameworkSampleCount_mono_T {k sdim : ℕ} (hk : 1 ≤ k) (hsdim : 1 ≤ sdim)
    {T₁ T₂ ε δ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hε : 0 < ε) :
    frameworkSampleCount k sdim T₁ ε δ ≤ frameworkSampleCount k sdim T₂ ε δ := by
  unfold frameworkSampleCount
  apply Nat.add_le_add_right
  set D : ℝ := ((k * sdim : ℕ) : ℝ)
  set M₁ : ℝ := 16 * T₁ / ε ^ 2
  set M₂ : ℝ := 16 * T₂ / ε ^ 2
  have hD : 0 < D := Nat.cast_pos.2 (Nat.mul_pos hk hsdim)
  have hM₁ : 0 < M₁ := by dsimp only [M₁]; positivity
  have hM_le : M₁ ≤ M₂ := by dsimp only [M₁, M₂]; gcongr
  by_cases hneg : 2 * M₁ * (D * Real.log (2 * M₁ * D) + Real.log (4 / δ)) ≤ 0
  · rw [Nat.ceil_eq_zero.2 hneg]
    exact Nat.zero_le _
  · push Not at hneg
    have hfac_pos : 0 < D * Real.log (2 * M₁ * D) + Real.log (4 / δ) := by
      by_contra hle
      push Not at hle
      have : 2 * M₁ * (D * Real.log (2 * M₁ * D) + Real.log (4 / δ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    have hlog_le : Real.log (2 * M₁ * D) ≤ Real.log (2 * M₂ * D) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hfac_le : D * Real.log (2 * M₁ * D) + Real.log (4 / δ) ≤
        D * Real.log (2 * M₂ * D) + Real.log (4 / δ) := by gcongr
    exact Nat.ceil_mono (mul_le_mul (by linarith) hfac_le hfac_pos.le (by linarith))

/-- Algebraic helper: `4 * (2N)^D * exp (-N / M) ≤ δ` whenever `M > 0`, `D ≥ 1`, `δ > 0`, and
`N ≥ 2 M (D log(2 M D) + log(4 / δ))` with `N ≥ 1`. -/
private lemma sample_count_tail_le {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (hNge : 2 * M * ((D : ℝ) * Real.log (2 * M * (D : ℝ)) + Real.log (4 / δ)) ≤ (N : ℝ)) :
    4 * ((2 * N : ℕ) : ℝ) ^ D * Real.exp (-((N : ℝ) / M)) ≤ δ := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  -- Elementary bound: `log u ≤ u / 2` for `u > 0` (since `log(u / 2) ≤ u / 2 - 1` and `log 2 ≤ 1`).
  have hlog_half : ∀ u : ℝ, 0 < u → Real.log u ≤ u / 2 := by
    intro u hu
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 2)
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsplit : Real.log u = Real.log (u / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    linarith
  have hlog2N :
      Real.log (2 * (N : ℝ)) ≤ Real.log (2 * M * (D : ℝ)) + (N : ℝ) / (2 * M * (D : ℝ)) := by
    have heq : 2 * (N : ℝ) = (2 * M * (D : ℝ)) * ((N : ℝ) / (M * (D : ℝ))) := by field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity)]
    have h := hlog_half ((N : ℝ) / (M * (D : ℝ))) (by positivity)
    have hdiv : (N : ℝ) / (M * (D : ℝ)) / 2 = (N : ℝ) / (2 * M * (D : ℝ)) := by ring
    linarith
  have hexp_arg :
      (D : ℝ) * Real.log (2 * (N : ℝ)) + Real.log (4 / δ) ≤ (N : ℝ) / M := by
    have h1 : (D : ℝ) * Real.log (2 * (N : ℝ)) ≤
        (D : ℝ) * Real.log (2 * M * (D : ℝ)) + (N : ℝ) / (2 * M) := by
      have hm := mul_le_mul_of_nonneg_left hlog2N hDpos.le
      have hcancel : (D : ℝ) * ((N : ℝ) / (2 * M * (D : ℝ))) = (N : ℝ) / (2 * M) := by
        field_simp
      linarith
    have h2 : (D : ℝ) * Real.log (2 * M * (D : ℝ)) + Real.log (4 / δ) ≤ (N : ℝ) / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hadd : (N : ℝ) / (2 * M) + (N : ℝ) / (2 * M) = (N : ℝ) / M := by ring
    linarith
  have h2N_eq : ((2 * N : ℕ) : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log (2 * (N : ℝ))) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h2N_eq]
  calc 4 * Real.exp ((D : ℝ) * Real.log (2 * (N : ℝ))) * Real.exp (-((N : ℝ) / M))
      = 4 * Real.exp ((D : ℝ) * Real.log (2 * (N : ℝ)) - (N : ℝ) / M) := by
        rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 4 * Real.exp (-Real.log (4 / δ)) := by
        gcongr
        linarith
    _ = 4 * (4 / δ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = δ := by field_simp

/-- Growth-function bound for complements of `k`-fold unions of weighted balls on any nonempty
subset `H ⊆ X`: at most `(max 2 |H|)^(k * sdim)` distinct trace intersections. -/
private lemma card_kFold_weightedBall_compl_trace_le {d k sdim : ℕ} (hk : 1 ≤ k) (hsdim : 1 ≤ sdim)
    (v : MissingPoint d → ℝ≥0) (hv : HasShatteringDimBound v sdim)
    (X : Finset (MissingPoint d)) (H : Finset X) (hH : H.Nonempty) :
    let ℛ : Set (Finset X) :=
      {R | ∃ (C : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ), C.card = k ∧ 0 ≤ τ ∧
        R = Finset.univ.filter fun x : X ↦ ∀ c ∈ C, τ < (v x.1 : ℝ) * centerDist x.1 c}
    (traceFamily ℛ H).card ≤ (max 2 H.card) ^ (k * sdim) := by
  classical
  intro ℛ
  have htf : traceFamily ℛ H = H.powerset.filter fun A ↦ ∃ R ∈ ℛ, R ∩ H = A := by
    unfold traceFamily
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
    intro _
    convert Iff.rfl
  rw [htf]
  by_cases hH2 : 2 ≤ H.card
  · have hmax : max 2 H.card = H.card := max_eq_right hH2
    rw [hmax]
    let Hpts : Finset (MissingPoint d) := H.image Subtype.val
    have hHpts_card : Hpts.card = H.card :=
      Finset.card_image_of_injective H Subtype.val_injective
    have hballs : (weightedBallFamily v Hpts).card ≤ H.card ^ sdim := by
      rw [← hHpts_card]
      exact (hasShatteringDimBound_iff.1 hv) Hpts (hHpts_card ▸ hH2)
    -- Map `k`-tuples of weighted balls on `Hpts` to the complement in `H`.
    let decode : (Fin k → Finset (MissingPoint d)) → Finset X :=
      fun B ↦ H.filter fun x : X ↦ ∀ i : Fin k, x.1 ∉ B i
    let dom : Finset (Fin k → Finset (MissingPoint d)) :=
      Fintype.piFinset fun _ : Fin k ↦ weightedBallFamily v Hpts
    have hsub : (H.powerset.filter fun A ↦ ∃ R ∈ ℛ, R ∩ H = A) ⊆ dom.image decode := by
      intro A hA
      obtain ⟨_, R, ⟨C, τ, hCcard, hτ, rfl⟩, rfl⟩ := Finset.mem_filter.1 hA
      have hequiv : Fin k ≃ C := (Fintype.equivFinOfCardEq (by simp [hCcard])).symm
      let B : Fin k → Finset (MissingPoint d) :=
        fun i ↦ weightedBall v Hpts (hequiv i).1 τ
      refine Finset.mem_image.2 ⟨B, Fintype.mem_piFinset.2 fun i ↦
        mem_weightedBallFamily.2 ⟨(hequiv i).1, τ, hτ, rfl⟩, ?_⟩
      ext x
      simp only [decode, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxH, hall⟩
        refine ⟨fun c hc ↦ ?_, hxH⟩
        have hnot := hall (hequiv.symm ⟨c, hc⟩)
        simp only [B, Equiv.apply_symm_apply, mem_weightedBall, not_and, not_le] at hnot
        exact hnot (Finset.mem_image_of_mem Subtype.val hxH)
      · intro ⟨hall, hxH⟩
        refine ⟨hxH, fun i hmem ↦ ?_⟩
        have hle := (mem_weightedBall.1 hmem).2
        have hgt := hall (hequiv i).1 (hequiv i).2
        linarith
    calc (H.powerset.filter fun A ↦ ∃ R ∈ ℛ, R ∩ H = A).card
        ≤ (dom.image decode).card := Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = (weightedBallFamily v Hpts).card ^ k := by
          simp only [dom, Fintype.card_piFinset_const]
      _ ≤ (H.card ^ sdim) ^ k := Nat.pow_le_pow_left hballs k
      _ = H.card ^ (k * sdim) := by rw [← pow_mul, mul_comm]
  · have hH1 : H.card = 1 := by
      have := Finset.card_pos.2 hH
      omega
    have hmax : max 2 H.card = 2 := by omega
    rw [hmax]
    calc (H.powerset.filter fun A ↦ ∃ R ∈ ℛ, R ∩ H = A).card
        ≤ H.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ H.card := Finset.card_powerset H
      _ = 2 ^ 1 := by rw [hH1]
      _ ≤ 2 ^ (k * sdim) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos hk hsdim)

/-- **Theorem 3.2 (`\label{thm:framework_full}`, Importance Sampling Framework)**:
Let `X ⊂ ℝ_?^d` be a finite dataset, `k ≥ 1`, `z ≥ 1`, `0 < ε ≤ 1/2`, `0 < δ < 1`, and suppose
`maxShatteringDim d ≤ sdim` (with `1 ≤ sdim`). Let `σ : MissingPoint d → ℝ` be sensitivity
overestimates (`∀ x ∈ X, sensitivity k z X x ≤ σ x`) with total sum `T = ∑ x ∈ X, σ x > 0`.
Then drawing `N ≥ frameworkSampleCount k sdim T ε δ` i.i.d. samples from `importancePMF X σ`
produces an `ε`-coreset `(sampledSupport S, sampledWeight X σ S)` for `(k, z)`-clustering of `X`
(of size `≤ N`) with failure probability at most `δ` (success probability at least `1 - δ`). -/
theorem importance_sampling_framework {d k sdim N : ℕ} (hk : 1 ≤ k) (hsdim : 1 ≤ sdim)
    (hsdim_bound : maxShatteringDim d ≤ (sdim : ℕ∞))
    {z ε δ : ℝ} (hz : 1 ≤ z) (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hδ : 0 < δ)
    (X : Finset (MissingPoint d)) (σ : MissingPoint d → ℝ)
    (hσ_ge : ∀ x ∈ X, sensitivity k z X x ≤ σ x)
    (hT : 0 < ∑ y ∈ X, σ y)
    (hN : frameworkSampleCount k sdim (∑ y ∈ X, σ y) ε δ ≤ N) :
    let hσ_nonneg : ∀ x ∈ X, 0 ≤ σ x :=
      fun x hx ↦ (sensitivity_nonneg k z X x).trans (hσ_ge x hx)
    ((Cslib.Probability.PMF.iid (importancePMF X σ hσ_nonneg hT) N).toOuterMeasure
      {S | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)}).toReal ≤ δ := by
  classical
  intro hσ_nonneg
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  set T : ℝ := ∑ y ∈ X, σ y
  set p : PMF X := importancePMF X σ hσ_nonneg hT
  by_cases hδ1 : 1 ≤ δ
  · have hle1 : ((Cslib.Probability.PMF.iid p N).toOuterMeasure
        {S | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)}) ≤ 1 := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans (by simpa using hδ1)
  push Not at hδ1
  have hp_toReal : ∀ x : X, (p x).toReal = σ x.1 / T := fun x ↦ by
    change (ENNReal.ofReal (σ x.1 / T)).toReal = σ x.1 / T
    exact ENNReal.toReal_ofReal (div_nonneg (hσ_nonneg x.1 x.2) hT.le)
  -- Case split: either every `k`-center set has `cost_z(X, C) = 0` (trivial) or some has `> 0`
  -- (which forces `1 ≤ T`).
  by_cases hex_pos : ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k ∧ 0 < clusteringCost z X C
  · -- First deduce `1 ≤ T`.
    have hT1 : 1 ≤ T := by
      obtain ⟨C₀, hC₀, hpos₀⟩ := hex_pos
      have h1 : (1 : ℝ) = ∑ x ∈ X, distToSet x C₀ ^ z / clusteringCost z X C₀ := by
        rw [← Finset.sum_div, ← clusteringCost_eq_sum, div_self hpos₀.ne']
      rw [h1]
      exact Finset.sum_le_sum fun x hx ↦ (ratio_le_sensitivity hx hC₀ hpos₀).trans (hσ_ge x hx)
    -- Define the weight function `v(x) = σ(x)^(-1/z)` on `{x | σ(x) > 0}`, `0` otherwise.
    let v : MissingPoint d → ℝ≥0 := fun x ↦
      if 0 < σ x then Real.toNNReal ((σ x) ^ (-(1 / z))) else 0
    have hv_pos : ∀ x : MissingPoint d, 0 < σ x → (v x : ℝ) = (σ x) ^ (-(1 / z)) := fun x hx ↦ by
      simp only [v, hx, ↓reduceIte, Real.coe_toNNReal']
      exact max_eq_left (Real.rpow_nonneg hx.le _)
    have hv_bound : HasShatteringDimBound v sdim :=
      hasShatteringDimBound_of_maxShatteringDim_le hsdim_bound v
    let ℛ : Set (Finset X) :=
      {R | ∃ (C : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ), C.card = k ∧ 0 ≤ τ ∧
        R = Finset.univ.filter fun x : X ↦ ∀ c ∈ C, τ < (v x.1 : ℝ) * centerDist x.1 c}
    set η : ℝ := ε / 2
    set ν : ℝ := 1 / T
    have hη0 : 0 < η := by positivity
    have hηhalf : η ≤ 1 / 2 := by dsimp only [η]; linarith
    have hν0 : 0 < ν := by positivity
    have hN1 : 1 ≤ N := by
      have : 1 ≤ frameworkSampleCount k sdim T ε δ := Nat.le_add_left 1 _
      omega
    have hD1 : 1 ≤ k * sdim := Nat.mul_pos hk hsdim
    set M : ℝ := 16 * T / ε ^ 2
    have hMpos : 0 < M := by positivity
    have hN_ge_real :
        2 * M * (((k * sdim : ℕ) : ℝ) * Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) +
          Real.log (4 / δ)) ≤ (N : ℝ) := by
      unfold frameworkSampleCount at hN
      have hceil : 2 * M * (((k * sdim : ℕ) : ℝ) * Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) +
          Real.log (4 / δ)) ≤
          (⌈2 * M * (((k * sdim : ℕ) : ℝ) * Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) +
            Real.log (4 / δ))⌉₊ : ℝ) := Nat.le_ceil _
      have hNcast :
          (⌈2 * M * (((k * sdim : ℕ) : ℝ) * Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) +
            Real.log (4 / δ))⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans hN
      exact hceil.trans hNcast
    have hNmin : 8 ≤ (N : ℝ) * η ^ 2 * ν := by
      have hM_ge : 64 ≤ M := by
        dsimp only [M]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hD_real : (1 : ℝ) ≤ ((k * sdim : ℕ) : ℝ) := by exact_mod_cast hD1
      have h2MD : Real.exp 1 ≤ 2 * M * ((k * sdim : ℕ) : ℝ) := by
        have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith
      have hlog1 : 1 ≤ Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos 1) h2MD
        rwa [Real.log_exp] at this
      have hlog4 : 0 ≤ Real.log (4 / δ) :=
        Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      have h2M_le_N : 2 * M ≤ (N : ℝ) := by
        have hfac : 1 ≤ ((k * sdim : ℕ) : ℝ) * Real.log (2 * M * ((k * sdim : ℕ) : ℝ)) +
            Real.log (4 / δ) := by nlinarith
        nlinarith
      have hM_eq : (2 * M) * η ^ 2 * ν = 8 := by
        dsimp only [M, η, ν]
        field_simp
        ring
      have hmul : (2 * M) * η ^ 2 * ν ≤ (N : ℝ) * η ^ 2 * ν := by gcongr
      linarith
    -- Reduce coreset failure to relative `(ν, η)`-approximation failure on `ℛ`.
    have hsub_bad :
        {S : Fin N → X | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)} ⊆
        {S : Fin N → X | ∃ R ∈ ℛ, η * (trueProb p R + ν) < |empFreq R S - trueProb p R|} := by
      intro S hnot
      by_contra hall
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hall
      apply hnot
      rw [isEpsCoreset_iff]
      refine ⟨sampledSupport_subset S,
        fun x hx ↦ sampledWeight_nonneg hσ_nonneg S (sampledSupport_subset S hx), fun C hC ↦ ?_⟩
      have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
      rcases eq_or_lt_of_le (clusteringCost_nonneg z X C) with hcost0 | hcost_pos
      · have hcost0' : clusteringCost z X C = 0 := hcost0.symm
        have hpt0 : ∀ x ∈ X, distToSet x C ^ z = 0 := by
          intro x hx
          have hle := Finset.single_le_sum (f := fun y ↦ distToSet y C ^ z)
            (fun y _ ↦ Real.rpow_nonneg (distToSet_nonneg y C) z) hx
          rw [← clusteringCost_eq_sum, hcost0'] at hle
          exact le_antisymm hle (Real.rpow_nonneg (distToSet_nonneg x C) z)
        have hw0 : weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C = 0 := by
          rw [weightedClusteringCost_eq_sum]
          exact Finset.sum_eq_zero fun x hx ↦ by
            rw [hpt0 x (sampledSupport_subset S hx), mul_zero]
        rw [hcost0', hw0, mul_zero, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
      · -- Positive cost case: apply `finite_layer_cake` to `f(x) = dist(x, C)^z / (σ(x) * cost)`.
        have hzpos : 0 < z := by linarith
        let f : X → ℝ := fun x ↦
          if σ x.1 = 0 then 0 else distToSet x.1 C ^ z / (σ x.1 * clusteringCost z X C)
        have hf0 : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ f x := by
          intro x _
          dsimp only [f]
          split_ifs with h0
          · exact le_rfl
          · have hσp : 0 < σ x.1 := lt_of_le_of_ne (hσ_nonneg x.1 x.2) (Ne.symm h0)
            have hd : 0 ≤ distToSet x.1 C ^ z := Real.rpow_nonneg (distToSet_nonneg x.1 C) z
            positivity
        have hf1 : ∀ x ∈ (Finset.univ : Finset X), f x ≤ 1 := by
          intro x _
          dsimp only [f]
          split_ifs with h0
          · exact zero_le_one
          · have hσp : 0 < σ x.1 := lt_of_le_of_ne (hσ_nonneg x.1 x.2) (Ne.symm h0)
            have hrat := (ratio_le_sensitivity x.2 hC hcost_pos).trans (hσ_ge x.1 x.2)
            rw [div_le_iff₀ (mul_pos hσp hcost_pos)]
            have := (div_le_iff₀ hcost_pos).1 hrat
            linarith
        have hzero_dist : ∀ x : X, σ x.1 = 0 → distToSet x.1 C ^ z = 0 := by
          intro x h0
          have hrat := (ratio_le_sensitivity x.2 hC hcost_pos).trans (hσ_ge x.1 x.2)
          rw [h0, div_le_iff₀ hcost_pos, zero_mul] at hrat
          exact le_antisymm hrat (Real.rpow_nonneg (distToSet_nonneg x.1 C) z)
        let w₁ : X → ℝ := fun x ↦
          ((Finset.univ.filter fun i : Fin N ↦ S i = x).card : ℝ) / (N : ℝ)
        let w₂ : X → ℝ := fun x ↦ (p x).toReal
        have hw₁_sum : ∀ R : Finset X, ∑ x ∈ R, w₁ x = empFreq R S := by
          intro R
          dsimp only [w₁, empFreq]
          rw [← Finset.sum_div]
          congr 1
          have hbi : Finset.univ.filter (fun i : Fin N ↦ S i ∈ R) =
              R.biUnion (fun x ↦ Finset.univ.filter fun i : Fin N ↦ S i = x) := by
            ext i
            simp
          have hdisj : Set.PairwiseDisjoint (R : Set X)
              (fun x ↦ Finset.univ.filter fun i : Fin N ↦ S i = x) := by
            intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := (Finset.mem_filter.1 hi1).2
            have h2 := (Finset.mem_filter.1 hi2).2
            exact hxy (h1.symm.trans h2)
          rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj, ← hbi]
          congr 2
          ext i
          simp
        have hw₂_sum : ∀ R : Finset X, ∑ x ∈ R, w₂ x = trueProb p R := fun _ ↦ rfl
        have hlevel : ∀ r : ℝ, 0 ≤ r →
            |∑ x ∈ (Finset.univ : Finset X).filter (fun x ↦ r < f x), w₁ x -
              ∑ x ∈ (Finset.univ : Finset X).filter (fun x ↦ r < f x), w₂ x| ≤
              η * (∑ x ∈ (Finset.univ : Finset X).filter (fun x ↦ r < f x), w₂ x + ν) := by
          intro r hr
          set R : Finset X := Finset.univ.filter fun x ↦ r < f x
          rw [hw₁_sum R, hw₂_sum R]
          refine hall R ⟨C, (r * clusteringCost z X C) ^ (1 / z), hC,
            Real.rpow_nonneg (mul_nonneg hr hcost_pos.le) _, ?_⟩
          ext x
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h0 : σ x.1 = 0
          · have hv0 : (v x.1 : ℝ) = 0 := by simp [v, h0]
            have hf0' : f x = 0 := by simp [f, h0]
            rw [hf0', hv0]
            constructor
            · intro hlt; linarith
            · intro hallc
              obtain ⟨c, hc⟩ := hCne
              have hlt := hallc c hc
              rw [zero_mul] at hlt
              have hτ0 : 0 ≤ (r * clusteringCost z X C) ^ (1 / z) :=
                Real.rpow_nonneg (mul_nonneg hr hcost_pos.le) _
              linarith
          · have hσp : 0 < σ x.1 := lt_of_le_of_ne (hσ_nonneg x.1 x.2) (Ne.symm h0)
            have hvx : (v x.1 : ℝ) = (σ x.1) ^ (-(1 / z)) := hv_pos x.1 hσp
            have hvx_pos : 0 < (v x.1 : ℝ) := by rw [hvx]; exact Real.rpow_pos_of_pos hσp _
            have hf_eq : f x = distToSet x.1 C ^ z / (σ x.1 * clusteringCost z X C) := by
              simp [f, h0]
            rw [hf_eq]
            have hinf_iff :
                (∀ c ∈ C, (r * clusteringCost z X C) ^ (1 / z) < (v x.1 : ℝ) * centerDist x.1 c) ↔
                (r * clusteringCost z X C) ^ (1 / z) < (v x.1 : ℝ) * distToSet x.1 C := by
              constructor
              · intro hallc
                obtain ⟨c, hc, hmin⟩ := exists_centerDist_eq_distToSet x.1 hCne
                rw [← hmin]
                exact hallc c hc
              · intro hlt c hc
                exact hlt.trans_le (mul_le_mul_of_nonneg_left
                  (distToSet_le_centerDist hc) hvx_pos.le)
            rw [hinf_iff]
            have hpow_iff := Real.rpow_lt_rpow_iff
              (Real.rpow_nonneg (mul_nonneg hr hcost_pos.le) (1 / z))
              (mul_nonneg hvx_pos.le (distToSet_nonneg x.1 C)) hzpos
            rw [← hpow_iff, ← Real.rpow_mul (mul_nonneg hr hcost_pos.le),
              one_div_mul_cancel hzpos.ne', Real.rpow_one,
              Real.mul_rpow hvx_pos.le (distToSet_nonneg x.1 C), hvx,
              ← Real.rpow_mul hσp.le]
            have hneg1 : -(1 / z) * z = -1 := by field_simp
            rw [hneg1, Real.rpow_neg_one, inv_mul_eq_div]
            constructor
            · intro hlt
              rw [lt_div_iff₀ (mul_pos hσp hcost_pos)] at hlt
              rw [lt_div_iff₀ hσp]
              linarith
            · intro hlt
              rw [lt_div_iff₀ hσp] at hlt
              rw [lt_div_iff₀ (mul_pos hσp hcost_pos)]
              linarith
        have hcake := finite_layer_cake Finset.univ f hf0 hf1 w₁ w₂ hη0.le hν0.le hlevel
        -- Evaluate `∑ w₂ * f = 1 / T` and `∑ w₁ * f = wcost / (T * cost)`.
        have hsum_w₂ : ∑ x ∈ (Finset.univ : Finset X), w₂ x * f x = 1 / T := by
          have hterm : ∀ x : X, w₂ x * f x = distToSet x.1 C ^ z / (T * clusteringCost z X C) := by
            intro x
            dsimp only [w₂, f]
            rw [hp_toReal x]
            split_ifs with h0
            · rw [h0, zero_div, zero_mul, hzero_dist x h0, zero_div]
            · field_simp [h0, hT.ne', hcost_pos.ne']
          simp_rw [hterm]
          rw [← Finset.sum_div, Finset.sum_coe_sort X (fun y ↦ distToSet y C ^ z),
            ← clusteringCost_eq_sum]
          field_simp [hT.ne', hcost_pos.ne']
        have hsum_w₁ :
            ∑ x ∈ (Finset.univ : Finset X), w₁ x * f x =
              weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C /
                (T * clusteringCost z X C) := by
          have hterm : ∀ x : X,
              w₁ x * f x = sampledWeight X σ S x.1 * distToSet x.1 C ^ z /
                (T * clusteringCost z X C) := by
            intro x
            dsimp only [w₁, f]
            unfold sampledWeight
            have hcard_eq : (Finset.univ.filter fun i : Fin N ↦ S i = x).card =
                (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x.1).card := by
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
            rw [hcard_eq]
            split_ifs with h0
            · simp [hzero_dist x h0]
            · have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              change ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x.1).card : ℝ) / (N : ℝ) *
                  (distToSet x.1 C ^ z / (σ x.1 * clusteringCost z X C)) =
                ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x.1).card : ℝ) * T /
                  (σ x.1 * (N : ℝ)) * distToSet x.1 C ^ z / (T * clusteringCost z X C)
              field_simp [h0, hT.ne', hcost_pos.ne', hNpos]
          simp_rw [hterm]
          rw [← Finset.sum_div, Finset.sum_coe_sort X
            (fun y ↦ sampledWeight X σ S y * distToSet y C ^ z)]
          congr 1
          rw [weightedClusteringCost_eq_sum]
          refine (Finset.sum_subset (sampledSupport_subset S) fun y _ hy ↦ ?_).symm
          have hcnt0 : (Finset.univ.filter fun i : Fin N ↦ (S i).1 = y).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi
            exact hy (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
          unfold sampledWeight
          split_ifs
          · simp
          · simp [hcnt0]
        rw [hsum_w₁, hsum_w₂] at hcake
        have hTc : 0 < T * clusteringCost z X C := mul_pos hT hcost_pos
        have hdiff_eq :
            |weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C /
                (T * clusteringCost z X C) - 1 / T| =
            |weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C -
                clusteringCost z X C| / (T * clusteringCost z X C) := by
          have hsub :
              weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C /
                  (T * clusteringCost z X C) - 1 / T =
                (weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C -
                  clusteringCost z X C) / (T * clusteringCost z X C) := by
            field_simp [hT.ne', hcost_pos.ne']
          rw [hsub, abs_div, abs_of_pos hTc]
        rw [hdiff_eq, div_le_iff₀ hTc] at hcake
        have hrhs : η * (1 / T + ν) * (T * clusteringCost z X C) = ε * clusteringCost z X C := by
          dsimp only [η, ν]
          field_simp [hT.ne']
          ring
        rw [hrhs] at hcake
        rw [abs_le] at hcake
        constructor <;> linarith
    -- Bound the outer measure via `relative_vc_approx_prob` and `sample_count_tail_le`.
    have hmono :
        ((Cslib.Probability.PMF.iid p N).toOuterMeasure
          {S | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)}).toReal ≤
        ((Cslib.Probability.PMF.iid p N).toOuterMeasure
          {S | ∃ R ∈ ℛ, η * (trueProb p R + ν) < |empFreq R S - trueProb p R|}).toReal := by
      have hne : (Cslib.Probability.PMF.iid p N).toOuterMeasure
          {S | ∃ R ∈ ℛ, η * (trueProb p R + ν) < |empFreq R S - trueProb p R|} ≠ ⊤ := by
        rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
        exact MeasureTheory.measure_ne_top _ _
      exact ENNReal.toReal_mono hne
        ((Cslib.Probability.PMF.iid p N).toOuterMeasure.mono hsub_bad)
    have hrel := relative_vc_approx_prob p (ℛ := ℛ) (D := k * sdim) (N := N)
      (fun H hH ↦ by convert card_kFold_weightedBall_compl_trace_le hk hsdim v hv_bound X H hH)
      hη0 hηhalf hν0 hN1 hNmin
    have hexp_eq : η ^ 2 * ν * (N : ℝ) / 4 = (N : ℝ) / M := by
      dsimp only [η, ν, M]
      field_simp [hT.ne', hε0.ne']
      ring
    rw [hexp_eq] at hrel
    rw [Cslib.Probability.PMF.iid_eq_pi] at hmono ⊢
    exact (hmono.trans hrel).trans (sample_count_tail_le hD1 hN1 hMpos hδ hN_ge_real)
  · -- Degenerate case: every `k`-center set has `cost_z(X, C) = 0`.
    have hall_zero : ∀ S : Fin N → X,
        IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S) := by
      intro S
      rw [isEpsCoreset_iff]
      refine ⟨sampledSupport_subset S,
        fun x hx ↦ sampledWeight_nonneg hσ_nonneg S (sampledSupport_subset S hx), fun C hC ↦ ?_⟩
      have hcost0 : clusteringCost z X C = 0 := by
        apply le_antisymm _ (clusteringCost_nonneg z X C)
        by_contra hlt
        push Not at hlt
        exact hex_pos ⟨C, hC, hlt⟩
      have hpt0 : ∀ x ∈ X, distToSet x C ^ z = 0 := by
        intro x hx
        have hle := Finset.single_le_sum (f := fun y ↦ distToSet y C ^ z)
          (fun y _ ↦ Real.rpow_nonneg (distToSet_nonneg y C) z) hx
        rw [← clusteringCost_eq_sum, hcost0] at hle
        exact le_antisymm hle (Real.rpow_nonneg (distToSet_nonneg x C) z)
      have hw0 : weightedClusteringCost z (sampledSupport S) (sampledWeight X σ S) C = 0 := by
        rw [weightedClusteringCost_eq_sum]
        exact Finset.sum_eq_zero fun x hx ↦ by
          rw [hpt0 x (sampledSupport_subset S hx), mul_zero]
      rw [hcost0, hw0, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    have hempty : {S : Fin N → X |
        ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)} = ∅ := by
      ext S
      simp [hall_zero S]
    rw [hempty, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.empty),
      measure_empty, ENNReal.toReal_zero]
    exact hδ.le

end Papers.arxiv_2106_16112
