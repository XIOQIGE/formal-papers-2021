module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Ronen Shaltiel, and Nithin
   Varma, "Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even
   for Small Rate and Huge Lists)", lipics-itcs-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_itcs_2021_33.Defs
import Cslib.Probability.PMF
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2021_33.IIDCoinBounds
import Papers.lipics_itcs_2021_33.IIDSwitching

/-!
# Query Complexity Lower Bound for Small `ε` (Theorem 6)

This module formalizes **Theorem 6** of Ron-Zewi, Shaltiel, and Varma (ITCS 2021):
there exist universal constants `β, c₁, c₂ > 0` such that for any code
`enc : BitString k → BitString n` (`n > 0`), list size `L ≤ β * 2^k`, error `δ < 1/3`,
and radius parameter `ε ∈ [β / √n, 1/2]`, every `(1/2 - ε, L, q, δ)`-local list-decoder
makes at least `q ≥ 1 / (c₁ * log k * √ε) - c₂ * log L` queries.

The proof amplifies the local error `δ < 1/3` to `1 / (10 k)` via majority of `O(log k)`
independent runs, turns the existence of a decoding list index `j ∈ [L]` into a depth-3
(`OR ∘ AND ∘ OR`) distinguisher between `BSC_{1/2 - 101 ε}^n` and `BSC_{1/2}^n`, and
applies `coinProblem_or_cnf_le` together with AM-GM.
-/

public section

namespace Papers.lipics_itcs_2021_33

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Probability Finset
open scoped unitInterval

/-! ### Sequential composition and majority of decision trees -/

/-- Sequential composition of decision trees: run `t`, then run `k (t.eval x)`. -/
def bindTree {ι β γ : Type*} :
    DecisionTree ι β → (β → DecisionTree ι γ) → DecisionTree ι γ
  | .leaf b, k => k b
  | .node i t₀ t₁, k => .node i (bindTree t₀ k) (bindTree t₁ k)

@[simp] theorem eval_bindTree {ι β γ : Type*} (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) (x : ι → Bool) :
    (bindTree t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [bindTree, DecisionTree.eval_node]
    cases x i <;> simp [ih₀, ih₁]

theorem depth_bindTree_le {ι β γ : Type*} (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) {d : ℕ} (hd : ∀ b, (k b).depth ≤ d) :
    (bindTree t k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [bindTree] using hd b
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [bindTree, DecisionTree.depth_node]
    omega

/-- Auxiliary majority tree for a list of Boolean decision trees. -/
def majTreeAux {ι : Type*} (thresh : ℕ) :
    List (DecisionTree ι Bool) → ℕ → DecisionTree ι Bool
  | [], acc => .leaf (decide (thresh ≤ acc))
  | t :: ts, acc => bindTree t fun b => majTreeAux thresh ts (acc + if b then 1 else 0)

theorem eval_majTreeAux {ι : Type*} (thresh : ℕ) (ts : List (DecisionTree ι Bool))
    (acc : ℕ) (x : ι → Bool) :
    (majTreeAux thresh ts acc).eval x =
      decide (thresh ≤ acc + (ts.map (·.eval x)).count true) := by
  induction ts generalizing acc with
  | nil => simp [majTreeAux]
  | cons t ts ih =>
    simp only [majTreeAux, eval_bindTree, ih, List.map_cons, List.count_cons]
    cases t.eval x <;> simp [Nat.add_assoc, Nat.add_comm]

theorem depth_majTreeAux_le {ι : Type*} (thresh : ℕ) (ts : List (DecisionTree ι Bool))
    (acc : ℕ) :
    (majTreeAux thresh ts acc).depth ≤ (ts.map DecisionTree.depth).sum := by
  induction ts generalizing acc with
  | nil => simp [majTreeAux]
  | cons t ts ih =>
    simp only [majTreeAux, List.map_cons, List.sum_cons]
    refine depth_bindTree_le t _ fun b => ih _

/-- Majority vote over `m` Boolean decision trees: returns `true` iff at least `m / 2 + 1`
trees output `true`. -/
def majTree {ι : Type*} (m : ℕ) (ts : Fin m → DecisionTree ι Bool) :
    DecisionTree ι Bool :=
  majTreeAux (m / 2 + 1) (List.ofFn ts) 0

theorem eval_majTree {ι : Type*} {m : ℕ} (ts : Fin m → DecisionTree ι Bool) (x : ι → Bool) :
    (majTree m ts).eval x =
      decide (m / 2 + 1 ≤ #{l : Fin m | (ts l).eval x = true}) := by
  unfold majTree
  rw [eval_majTreeAux, zero_add]
  congr 1
  have hcnt : (List.map (fun t : DecisionTree ι Bool => t.eval x) (List.ofFn ts)).count true =
      #{l : Fin m | (ts l).eval x = true} := by
    rw [List.map_ofFn]
    change (List.ofFn fun l : Fin m => (ts l).eval x).count true = _
    rw [List.count_ofFn]
  rw [hcnt]

theorem depth_majTree_le {ι : Type*} {m q : ℕ} (ts : Fin m → DecisionTree ι Bool)
    (hq : ∀ l, (ts l).depth ≤ q) :
    (majTree m ts).depth ≤ m * q := by
  unfold majTree
  refine (depth_majTreeAux_le _ _ _).trans ?_
  rw [List.map_ofFn]
  have hsum : (List.ofFn fun l : Fin m => (ts l).depth).sum ≤ m * q := by
    rw [List.sum_ofFn]
    calc ∑ l : Fin m, (ts l).depth ≤ ∑ _l : Fin m, q := Finset.sum_le_sum fun l _ => hq l
      _ = m * q := by simp
  exact hsum

/-- Evaluate `t` on `c + z` using a decision tree querying `z`. -/
def shiftOracleTree {n : ℕ} {β : Type*} (c : BitString n) :
    DecisionTree (Fin n) β → DecisionTree (Fin n) β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if c i then .node i (shiftOracleTree c t₁) (shiftOracleTree c t₀)
    else .node i (shiftOracleTree c t₀) (shiftOracleTree c t₁)

@[simp] theorem eval_shiftOracleTree {n : ℕ} {β : Type*} (c : BitString n)
    (t : DecisionTree (Fin n) β) (z : BitString n) :
    (shiftOracleTree c t).eval z = t.eval (c + z) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [shiftOracleTree]
    by_cases hci : c i = true
    · simp only [hci, ↓reduceIte, DecisionTree.eval_node, ih₀, ih₁]
      change cond (z i) (t₀.eval (c + z)) (t₁.eval (c + z)) =
        cond (c i ^^ z i) (t₁.eval (c + z)) (t₀.eval (c + z))
      cases z i <;> simp [hci]
    · have hc0 : c i = false := Bool.eq_false_iff.2 hci
      simp only [hc0, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, ih₀, ih₁]
      change cond (z i) (t₁.eval (c + z)) (t₀.eval (c + z)) =
        cond (c i ^^ z i) (t₁.eval (c + z)) (t₀.eval (c + z))
      cases z i <;> simp [hc0]

@[simp] theorem depth_shiftOracleTree {n : ℕ} {β : Type*} (c : BitString n)
    (t : DecisionTree (Fin n) β) :
    (shiftOracleTree c t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [shiftOracleTree]
    split_ifs <;> simp [DecisionTree.depth_node, ih₀, ih₁, max_comm]

/-! ### Amplification of randomized local computation via Chernoff -/

private theorem majTree_failure_le {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Bool) (target : Bool) {δ : ℝ} (hδ : δ < 1 / 3)
    (hP : 1 - δ ≤ ((univ.filter fun r : R => P r = target).card : ℝ) / Fintype.card R)
    (t : ℕ) (_ht_odd : Odd t) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin t => PMF.uniformOfFintype R)).toOuterMeasure
      {rs : Fin t → R | decide (t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true}) ≠ target}).toReal ≤
      Real.exp (-(t : ℝ) / 48) := by
  let p : Fin t → PMF R := fun _ => PMF.uniformOfFintype R
  let score : Fin t → R → ℝ := fun _ r => if P r = target then 1 else 0
  have hscore : ∀ l r, r ∈ (p l).support → score l r ∈ Set.Icc (0 : ℝ) 1 := by
    intro l r _
    dsimp [score]
    split_ifs <;> norm_num
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hmean_coord : ∀ l : Fin t, 2 / 3 ≤ ∑ r : R, (p l r).toReal * score l r := by
    intro l
    have heq : ∑ r : R, (p l r).toReal * score l r =
        ((univ.filter fun r : R => P r = target).card : ℝ) / Fintype.card R := by
      simp only [p, score, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [← div_eq_mul_inv]
    rw [heq]
    linarith
  have hmean : (2 / 3 : ℝ) * t ≤ ∑ l : Fin t, ∑ r : R, (p l r).toReal * score l r := by
    calc (2 / 3 : ℝ) * t = ∑ _l : Fin t, (2 / 3 : ℝ) := by simp; ring
      _ ≤ ∑ l : Fin t, ∑ r : R, (p l r).toReal * score l r :=
        Finset.sum_le_sum fun l _ => hmean_coord l
  have hsub : {rs : Fin t → R |
        decide (t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true}) ≠ target} ⊆
      {rs : Fin t → R | ∑ l : Fin t, score l (rs l) ≤ (1 - 1 / 4) * ((2 / 3 : ℝ) * t)} := by
    intro rs hrs
    simp only [Set.mem_ofPred_eq] at hrs ⊢
    have hsplit : #{l : Fin t | P (rs l) = target} + #{l : Fin t | P (rs l) ≠ target} = t := by
      simpa using Finset.card_filter_add_card_filter_not (s :=
        univ) (fun l : Fin t => P (rs l) = target)
    have hle_half : #{l : Fin t | P (rs l) = target} ≤ t / 2 := by
      cases target
      · have hne : t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true} := by
          simpa using hrs
        have hfalse : #{l : Fin t | P (rs l) = false} + #{l : Fin t | P (rs l) = true} = t := by
          simpa [Bool.not_eq_false] using hsplit
        omega
      · have hlt : #{l : Fin t | P (rs l) = true} < t / 2 + 1 := by
          simpa using hrs
        omega
    have hsum_eq : ∑ l : Fin t, score l (rs l) = (#{l : Fin t | P (rs l) = target} : ℝ) := by
      simp only [score, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have h1 : (#{l : Fin t | P (rs l) = target} : ℝ) ≤ (t / 2 : ℕ) := by exact_mod_cast hle_half
    have h2 : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
      have : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.mul_div_le t 2
      linarith
    linarith
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hmean (δ :=
    1 / 4) (by norm_num)
  refine hch.trans (Real.exp_le_exp.2 ?_)
  linarith

private theorem exp_neg_t_le_inv_ten_mul {k : ℕ} (hk : 4 ≤ k) :
    let m := Nat.clog 2 (10 * k)
    let t := 48 * m + 1
    Real.exp (-(t : ℝ) / 48) ≤ 1 / (10 * (k : ℝ)) := by
  intro m t
  have hm : (m : ℝ) ≤ (t : ℝ) / 48 := by
    dsimp [t]; push_cast; linarith
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ m ≤ Real.exp m := by
    calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) hexp_ge2 m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hclog : 10 * (k : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (10 * k)
  have hpos : (0 : ℝ) < 10 * k := by positivity
  calc Real.exp (-(t : ℝ) / 48)
      ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (m : ℝ))⁻¹ := Real.exp_neg _
    _ ≤ ((2 : ℝ) ^ m)⁻¹ := by
        rw [inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        exact hpow
    _ ≤ (10 * (k : ℝ))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hpos]
        exact hclog
    _ = 1 / (10 * (k : ℝ)) := (one_div _).symm

private lemma small_eps_algebra {k L q t m : ℕ} {ε γ : ℝ}
    (hk4 : 4 ≤ k) (hlogk_gt : 1 < Real.log k) (hL1 : 1 ≤ L) (hlogL_nonneg : 0 ≤ Real.log L)
    (hq1 : 1 ≤ q) (hε_pos : 0 < ε) (hε_big : ε ≤ 1 / 10000000000)
    (hγ_eq : γ = 101 * ε) (hγ0 : 0 < γ)
    (hm_eq : m = Nat.clog 2 (10 * k)) (ht_eq : t = 48 * m + 1)
    (hcoin : 1 ≤ 128 * γ *
      ((16 * ((t * q : ℕ) : ℝ) + 1) * (16 * ((Nat.clog 2 L + 8 : ℕ) : ℝ) + 1))) :
    1 / (10000000000 * Real.log k * Real.sqrt ε) - Real.log L ≤ q := by
  set A : ℝ := 16 * ((t * q : ℕ) : ℝ) + 1
  set B : ℝ := 16 * ((Nat.clog 2 L + 8 : ℕ) : ℝ) + 1
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hprod : 1 ≤ 128 * γ * (A * B) := hcoin
  have hamgm : 4 / (128 * γ) ≤ (A + B) ^ 2 := by
    have : 4 / (128 * γ) ≤ 4 * (A * B) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg (A - B)]
  have hsqrt_pos : 0 < Real.sqrt (32 * γ) := by positivity
  have hsum_ge : 1 / Real.sqrt (32 * γ) ≤ A + B := by
    have hsq : (1 / Real.sqrt (32 * γ)) ^ 2 ≤ (A + B) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have heq : (1 : ℝ) / (32 * γ) = 4 / (128 * γ) := by ring
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hm_le : (m : ℝ) ≤ 7 * Real.log k := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hm_lt : (m : ℝ) < Real.log (10 * k) / Real.log 2 + 1 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
        have hdiv0 : 0 < Real.log (10 * (k : ℝ)) / Real.log 2 :=
          div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
        rw [hm0]; simp only [Nat.cast_zero]; linarith
      · have hm1 : 2 ^ (m - 1) < 10 * k := by
          rw [hm_eq]
          exact Nat.pow_pred_clog_lt_self 2 (by omega)
        have hm1R : (2 : ℝ) ^ (m - 1) < 10 * k := by exact_mod_cast hm1
        have hlog : ((m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (10 * k) := by
          rw [← Real.log_pow]
          exact Real.log_lt_log (by positivity) hm1R
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hmpos]; norm_num
        rw [hm_sub] at hlog
        have hlt_div : (m : ℝ) - 1 < Real.log (10 * k) / Real.log 2 :=
          (lt_div_iff₀ hlog2).2 hlog
        linarith
    have hlog10 : Real.log (10 * (k : ℝ)) ≤ 3 * Real.log k := by
      rw [Real.log_mul (by norm_num) hk_pos.ne']
      have h10 : Real.log 10 ≤ 2 * Real.log 4 := by
        have h1 : Real.log 10 ≤ Real.log (4 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
        rwa [Real.log_pow] at h1
      have hlog4k : Real.log 4 ≤ Real.log k :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk4)
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hdiv : Real.log (10 * (k : ℝ)) / Real.log 2 ≤ 6 * Real.log k := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hclogL_le : (Nat.clog 2 L : ℝ) ≤ 2 * Real.log L + 1 := by
    rcases eq_or_lt_of_le hL1 with rfl | hL2
    · simp
    · have hcpos : 0 < Nat.clog 2 L := Nat.clog_pos (by norm_num) hL2
      have hc1 : 2 ^ (Nat.clog 2 L - 1) < L := Nat.pow_pred_clog_lt_self 2 hL2
      have hc1R : (2 : ℝ) ^ (Nat.clog 2 L - 1) < L := by exact_mod_cast hc1
      have hlog : ((Nat.clog 2 L - 1 : ℕ) : ℝ) * Real.log 2 < Real.log L := by
        rw [← Real.log_pow]
        exact Real.log_lt_log (by positivity) hc1R
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hsub : ((Nat.clog 2 L - 1 : ℕ) : ℝ) = (Nat.clog 2 L : ℝ) - 1 := by
        rw [Nat.cast_sub hcpos]; norm_num
      nlinarith
  have hA_le : A ≤ 5400 * Real.log k * q := by
    have ht_le : (t : ℝ) ≤ 337 * Real.log k := by
      rw [ht_eq]; push_cast; linarith
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    dsimp [A]
    push_cast
    nlinarith
  have hB_le : B ≤ 32 * Real.log L + 145 := by
    dsimp [B]
    push_cast
    linarith
  have hsqrt_le : Real.sqrt (32 * γ) ≤ 57 * Real.sqrt ε := by
    have hsq : 32 * γ ≤ (57 * Real.sqrt ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε_pos.le, hγ_eq]
      linarith
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  have hsqrt_inv : 1 / (57 * Real.sqrt ε) ≤ 1 / Real.sqrt (32 * γ) := by
    rw [one_div_le_one_div (by positivity) hsqrt_pos]
    exact hsqrt_le
  have h145 : (145 : ℝ) ≤ 1 / (114 * Real.sqrt ε) := by
    have hsqrt_le_small : Real.sqrt ε ≤ 1 / 100000 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hmain : 1 / (114 * Real.sqrt ε) ≤ 5400 * Real.log k * q + 32 * Real.log L := by
    have h57 : 1 / (57 * Real.sqrt ε) ≤ 5400 * Real.log k * q + 32 * Real.log L + 145 := by
      linarith
    have hhalf : 1 / (57 * Real.sqrt ε) - 1 / (114 * Real.sqrt ε) = 1 / (114 * Real.sqrt ε) := by
      field_simp; ring
    linarith
  have hdiv_main : 1 / (615600 * Real.log k * Real.sqrt ε) ≤
      q + (32 / (5400 * Real.log k)) * Real.log L := by
    have hk5400 : 0 < 5400 * Real.log k := by positivity
    have heq1 : 1 / (615600 * Real.log k * Real.sqrt ε) =
        (1 / (114 * Real.sqrt ε)) / (5400 * Real.log k) := by
      field_simp; ring
    have heq2 : (q : ℝ) + (32 / (5400 * Real.log k)) * Real.log L =
        (5400 * Real.log k * q + 32 * Real.log L) / (5400 * Real.log k) := by
      field_simp
    rw [heq1, heq2, div_le_div_iff_of_pos_right hk5400]
    exact hmain
  have hcoeffL : (32 / (5400 * Real.log k)) * Real.log L ≤ 1 * Real.log L := by
    have h32 : 32 / (5400 * Real.log k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hcoeff_eps : 1 / (10000000000 * Real.log k * Real.sqrt ε) ≤
      1 / (615600 * Real.log k * Real.sqrt ε) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [Real.sqrt_pos.2 hε_pos]
  linarith

/-! ### Theorem 6: Query lower bound for small `ε` -/

/-- **Theorem 6 (Lower bounds for small `ε`)**: There exist universal constants
`β, c₁, c₂ > 0` such that for any `k, n, L, q` with `0 < n`, any `enc : BitString k → BitString n`,
any `L ≤ β * 2^k`, `0 ≤ δ < 1/3`, and `β / √n ≤ ε ≤ 1/2`, every `(1/2 - ε, L, q, δ)`-local
list-decoder for `enc` must satisfy `q ≥ 1 / (c₁ * log k * √ε) - c₂ * log L`. -/
theorem query_lower_bound_small_eps :
    ∃ β c₁ c₂ : ℝ, 0 < β ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {k n L q : ℕ} (_hn : 0 < n) (enc : BitString k → BitString n)
        {ε δ : ℝ} (_hL : (L : ℝ) ≤ β * (2 : ℝ) ^ k) (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1 / 3)
        (_hε_lo : β / Real.sqrt n ≤ ε) (_hε_hi : ε ≤ 1 / 2)
        (D : LocalListDecoder k n L q),
        IsLocalListDecoder enc (1 / 2 - ε) δ D →
        1 / (c₁ * Real.log k * Real.sqrt ε) - c₂ * Real.log L ≤ q := by
  refine ⟨1 / 10, 10000000000, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k n L q hn enc ε δ hL hδ0 hδ1 hε_lo hε_hi D hD
  have hα : 0 ≤ 1 / 2 - ε := by linarith
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨hL1, _⟩ := two_pow_le_of_isLocalListDecoder hD hα hδhalf
  rw [isLocalListDecoder_iff] at hD
  classical
  have h2k : (10 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hk4 : 4 ≤ k := by
    by_contra! hklt
    have : (2 : ℝ) ^ k ≤ 8 := by
      have hk3 : k ≤ 3 := by omega
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
        _ = 8 := by norm_num
    linarith
  have hlogk_gt : 1 < Real.log k := by
    have hkR : Real.exp 1 < k := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) hkR
    simpa [Real.log_exp] using this
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  -- `q ≥ 1`: a 0-query decoder cannot handle `L ≤ (1/10) * 2^k`
  have hq1 : 1 ≤ q := by
    classical
    by_contra! hq0
    have hq_eq : q = 0 := by omega
    subst hq_eq
    have hS_pos : (0 : ℝ) < Fintype.card D.RShared := by
      exact_mod_cast Fintype.card_pos (α := D.RShared)
    have hconst (i : Fin k) (j : Fin L) (rS : D.RShared) (rL : D.RLocal) (w : BitString n) :
        (D.dec i j rS rL).eval w = (D.dec i j rS rL).eval (fun _ => false) := by
      have hd : (D.dec i j rS rL).depth = 0 := Nat.le_zero.1 (D.depth_le i j rS rL)
      cases htree : D.dec i j rS rL with
      | leaf b => simp
      | node _ _ _ => simp [htree] at hd
    have hsum_ge : (2 / 3 : ℝ) * (2 : ℝ) ^ k * Fintype.card D.RShared ≤
        ∑ m : BitString k, ((univ.filter fun rS : D.RShared =>
          ∃ j : Fin L, LocallyComputes
            (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ).card : ℝ) := by
      have h1 : ∀ m : BitString k, (2 / 3 : ℝ) * Fintype.card D.RShared ≤
          ((univ.filter fun rS : D.RShared =>
            ∃ j : Fin L, LocallyComputes
              (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ).card : ℝ) := by
        intro m
        have hm := hD (enc m) m (self_mem_listOf enc hα m)
        have heq : (@Finset.filter D.RShared (fun rS : D.RShared =>
            ∃ j : Fin L, LocallyComputes (fun i rL => (D.dec i j rS rL).eval (enc m)) m δ)
            (Classical.decPred _) univ) =
            univ.filter fun rS : D.RShared =>
            ∃ j : Fin L, LocallyComputes
              (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ := by
          ext rS
          simp only [mem_filter, mem_univ, true_and]
          refine exists_congr fun j => ?_
          simp only [locallyComputes_iff, hconst _ j rS _ (enc m)]
        rw [← heq]
        exact (le_div_iff₀ hS_pos).1 hm
      calc (2 / 3 : ℝ) * (2 : ℝ) ^ k * Fintype.card D.RShared
          = ∑ _m : BitString k, ((2 / 3 : ℝ) * Fintype.card D.RShared) := by
            simp [Fintype.card_bool]; ring
        _ ≤ _ := Finset.sum_le_sum fun m _ => h1 m
    have hsum_le : (∑ m : BitString k, ((univ.filter fun rS : D.RShared =>
          ∃ j : Fin L, LocallyComputes
            (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ).card : ℝ)) ≤
        (Fintype.card D.RShared : ℝ) * L := by
      norm_cast
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have heach (rS : D.RShared) :
          (∑ m : BitString k, if ∃ j : Fin L,
            LocallyComputes
              (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ then 1 else 0) ≤ L := by
        rw [← Finset.card_filter]
        refine (Finset.card_le_card_of_injOn (fun m => some m) (t := Finset.univ.image
          fun j : Fin L => if h : ∃ m',
            LocallyComputes (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m' δ
            then some h.choose else none) ?_
          (fun _ _ _ _ h => Option.some.inj h)).trans ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          obtain ⟨j, hj⟩ := hm
          have hex : ∃ m',
            LocallyComputes (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m' δ := ⟨m, hj⟩
          exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, by
            simp only [hex, ↓reduceDIte]; congr 1; exact hex.choose_spec.unique hδhalf hj⟩
        · exact Finset.card_image_le.trans (by simp)
      calc (∑ rS : D.RShared, ∑ m : BitString k,
              if ∃ j : Fin L,
                LocallyComputes (fun i rL => (D.dec i j rS rL).eval (fun _ => false)) m δ
              then 1 else 0)
          ≤ ∑ _rS : D.RShared, L := Finset.sum_le_sum fun rS _ => heach rS
        _ = Fintype.card D.RShared * L := by simp
    have hleL : (2 / 3 : ℝ) * (2 : ℝ) ^ k ≤ L :=
      le_of_mul_le_mul_right (by linarith) hS_pos
    linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  -- If `1 / 10^10 < ε`, the RHS is already `≤ 1 ≤ q`
  by_cases hε_big : 1 / 10000000000 < ε
  · have hsqrt : 1 / 100000 < Real.sqrt ε := by
      have : (1 / 100000 : ℝ) ^ 2 < ε := by linarith
      exact (Real.lt_sqrt_of_sq_lt this)
    have hden : 1 ≤ 10000000000 * Real.log k * Real.sqrt ε := by
      nlinarith
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hdiv1 : 1 / (10000000000 * Real.log k * Real.sqrt ε) ≤ 1 :=
      div_le_one_of_le₀ hden (by positivity)
    linarith
  · push Not at hε_big
    let γ : ℝ := 101 * ε
    have hγ0 : 0 < γ := by dsimp [γ]; positivity
    have hγ1 : γ ≤ 1 / 4 := by dsimp [γ]; linarith
    let m : ℕ := Nat.clog 2 (10 * k)
    let t : ℕ := 48 * m + 1
    have ht_odd : Odd t := ⟨24 * m, by dsimp [t]; ring⟩
    -- Build the amplified distinguisher on `(m, rS, rs)`
    let qI : I := ⟨1 / 2 - γ, by linarith, by linarith⟩
    let qHalf : I := ⟨1 / 2, by norm_num⟩
    let mkTree (msg : BitString k) (rS : D.RShared) (rs : Fin t → D.RLocal)
        (j : Fin L) (i : Fin k) : DecisionTree (Fin n) Bool :=
      let maj := majTree t (fun l => D.dec i j rS (rs l))
      let shifted := shiftOracleTree (enc msg) maj
      if msg i then shifted else shifted.map not
    let mkDNF (msg : BitString k) (rS : D.RShared) (rs : Fin t → D.RLocal)
        (j : Fin L) : DNF (Fin n) :=
      (List.ofFn fun i : Fin k => ((mkTree msg rS rs j i).map not).toDNF).flatten
    let distFn (msg : BitString k) (rS : D.RShared) (rs : Fin t → D.RLocal)
        (z : BitString n) : Bool :=
      decide (∃ j : Fin L, DNF.eval z (mkDNF msg rS rs j) = false)
    have hmkTree_eval (msg rS rs j i z) :
        (mkTree msg rS rs j i).eval z =
          decide ((majTree t (fun l => D.dec i j rS (rs l))).eval (enc msg + z) = msg i) := by
      dsimp [mkTree]
      cases msg i <;> simp
    have hmkDNF_iff (msg rS rs j z) :
        DNF.eval z (mkDNF msg rS rs j) = false ↔
          ∀ i : Fin k, (majTree t (fun l => D.dec i j rS (rs l))).eval (enc msg + z) = msg i := by
      rw [Bool.eq_false_iff, ne_eq, DNF.eval_eq_true_iff]
      simp only [mkDNF, List.mem_flatten, List.mem_ofFn, not_exists, not_and]
      constructor
      · intro h i
        by_contra hne
        have hev : DNF.eval z ((mkTree msg rS rs j i).map not).toDNF = true := by
          rw [DecisionTree.eval_toDNF, DecisionTree.eval_map, hmkTree_eval]
          simp [hne]
        obtain ⟨u, hu, huz⟩ := (DNF.eval_eq_true_iff _ _).1 hev
        exact h u ⟨_, ⟨i, rfl⟩, hu⟩ huz
      · intro hall u ⟨_, ⟨i, rfl⟩, hu⟩ huz
        have hev : DNF.eval z ((mkTree msg rS rs j i).map not).toDNF = true :=
          (DNF.eval_eq_true_iff _ _).2 ⟨u, hu, huz⟩
        rw [DecisionTree.eval_toDNF, DecisionTree.eval_map, hmkTree_eval] at hev
        simp [hall i] at hev
    have hmkDNF_width (msg rS rs j u) (hu : u ∈ mkDNF msg rS rs j) :
        u.length ≤ t * q ∧ (u.map Prod.fst).Nodup := by
      obtain ⟨_, hl, hu'⟩ := List.mem_flatten.1 hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      refine ⟨(DecisionTree.length_le_depth_of_mem_toDNF hu').trans ?_,
        DecisionTree.nodup_of_mem_toDNF hu'⟩
      rw [DecisionTree.depth_map]
      dsimp [mkTree]
      split_ifs <;> simp only [DecisionTree.depth_map, depth_shiftOracleTree]
      · exact depth_majTree_le _ fun l => D.depth_le i j rS (rs l)
      · exact depth_majTree_le _ fun l => D.depth_le i j rS (rs l)
    -- Step A: `BSC_{qI}` puts `weight z / n ≤ 1/2 - ε` with probability ≥ `1 - 1/400`
    have htail : ((bscNoisePMF n qI).toOuterMeasure
        {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n}).toReal ≤ 1 / 400 := by
      let rMax : ℕ := Nat.floor ((1 / 2 - ε) * n)
      have hsub : {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n} ⊆
          {z : BitString n | rMax < BitString.weight z} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        rw [lt_div_iff₀ hnR] at hz
        by_contra! hle
        have hleR : (BitString.weight z : ℝ) ≤ rMax := by exact_mod_cast hle
        have hfl : (rMax : ℝ) ≤ (1 / 2 - ε) * n := Nat.floor_le (by positivity)
        linarith
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
      have hr1 : (Fintype.card (Fin n) : ℝ) * (qI : ℝ) ≤ (rMax : ℝ) + 1 := by
        rw [Fintype.card_fin]
        have hlt : (1 / 2 - ε) * n < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
        have hqI_le : (qI : ℝ) ≤ 1 / 2 - ε := by dsimp [qI, γ]; linarith
        nlinarith [show (0 : ℝ) ≤ n from by positivity]
      have hhoeff := Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal_le
        (ι := Fin n) qI hr1
      rw [bscNoisePMF_eq]
      refine hhoeff.trans ?_
      rw [Fintype.card_fin]
      have hgap_ge : 100 * ε * n ≤ (rMax : ℝ) + 1 - n * (qI : ℝ) := by
        have hlt : (1 / 2 - ε) * n < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [qI, γ]
        linarith
      have hn_eps_sq : (1 / 100 : ℝ) ≤ n * ε ^ 2 := by
        have hnsq : (1 / 10 : ℝ) / Real.sqrt n ≤ ε := hε_lo
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hsq : (1 / 10 : ℝ) ≤ ε * Real.sqrt n := (div_le_iff₀ (Real.sqrt_pos.2 hnR)).1 hnsq
        nlinarith [Real.sq_sqrt hnR.le]
      have hexp_arg : -2 * ((rMax : ℝ) + 1 - n * (qI : ℝ)) ^ 2 / n ≤ -200 := by
        have h1 : (100 * ε * n) ^ 2 ≤ ((rMax : ℝ) + 1 - n * (qI : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgap_ge 2
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have h2 : 20000 * (n * ε ^ 2) ≤ 2 * ((rMax : ℝ) + 1 - n * (qI : ℝ)) ^ 2 / n := by
          rw [le_div_iff₀ hnR]
          nlinarith
        have h3 : (200 : ℝ) ≤ 2 * ((rMax : ℝ) + 1 - n * (qI : ℝ)) ^ 2 / n := by linarith
        rw [neg_mul, neg_div]
        linarith
      have h_exp200 : Real.exp (-200) ≤ 1 / 400 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow9 : (512 : ℝ) ≤ (Real.exp 1) ^ 9 := by
          calc (512 : ℝ) = 2 ^ 9 := by norm_num
            _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) hexp1 9
        have h9' : (Real.exp 1) ^ 9 ≤ Real.exp 9 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have h9 : Real.exp (-9) ≤ 1 / 512 := by
          calc Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg 9
            _ ≤ ((Real.exp 1) ^ 9)⁻¹ := inv_anti₀ (by positivity) h9'
            _ ≤ 512⁻¹ := inv_anti₀ (by norm_num) hpow9
            _ = 1 / 512 := by norm_num
        exact (Real.exp_le_exp.2 (by norm_num : (-200 : ℝ) ≤ -9)).trans (h9.trans (by norm_num))
      exact (Real.exp_le_exp.2 hexp_arg).trans h_exp200
    -- Step B: Average acceptance under `BSC_{qI}` vs `BSC_{1/2}`
    let rsPMF : PMF (Fin t → D.RLocal) :=
      Cslib.Probability.PMF.pi fun _ => PMF.uniformOfFintype D.RLocal
    let samplePMF : PMF (BitString k × D.RShared × (Fin t → D.RLocal)) :=
      (PMF.uniformOfFintype (BitString k)).bind fun msg =>
        (PMF.uniformOfFintype D.RShared).bind fun rS =>
          rsPMF.map fun rs => (msg, rS, rs)
    let accQ (p : I) (s : BitString k × D.RShared × (Fin t → D.RLocal)) : ℝ :=
      ((bscNoisePMF n p).toOuterMeasure {z | distFn s.1 s.2.1 s.2.2 z = true}).toReal
    -- For fixed `(msg, z)` with `weight z / n ≤ 1/2 - ε`, `acc` over `(rS, rs)` is ≥ `3/5`
    have hgood_z (msg : BitString k) (z : BitString n)
        (hz : (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε) :
        (3 / 5 : ℝ) ≤ ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
          ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
            if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
      have hmem : msg ∈ listOf enc (1 / 2 - ε) (enc msg + z) := by
        rw [mem_listOf, relHammingDist_add_left]
        exact hz
      have hS := hD (enc msg + z) msg hmem
      have hS_pos : (0 : ℝ) < Fintype.card D.RShared := by
        exact_mod_cast Fintype.card_pos (α := D.RShared)
      have heach (rS : D.RShared)
          (hrS : ∃ j : Fin L, LocallyComputes
            (fun i rL => (D.dec i j rS rL).eval (enc msg + z)) msg δ) :
          (9 / 10 : ℝ) ≤ ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
            if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
        obtain ⟨j, hj⟩ := hrS
        rw [locallyComputes_iff] at hj
        have hfail_i (i : Fin k) :
            (rsPMF.toOuterMeasure {rs | (majTree t fun l => D.dec i j rS (rs l)).eval
              (enc msg + z) ≠ msg i}).toReal ≤ 1 / (10 * (k : ℝ)) := by
          have hset : {rs : Fin t → D.RLocal |
              (majTree t fun l => D.dec i j rS (rs l)).eval (enc msg + z) ≠ msg i} =
              {rs | decide (t / 2 + 1 ≤
                #{l : Fin t | (D.dec i j rS (rs l)).eval (enc msg + z) = true}) ≠ msg i} := by
            ext rs; simp [eval_majTree]
          rw [hset]
          exact (majTree_failure_le (fun rL => (D.dec i j rS rL).eval (enc msg + z)) (msg i)
            hδ1 (hj i) t ht_odd).trans (exp_neg_t_le_inv_ten_mul hk4)
        have hfail_all : (rsPMF.toOuterMeasure
            {rs : Fin t → D.RLocal | distFn msg rS rs z ≠ true}).toReal ≤ 1 / 10 := by
          have hsub : {rs : Fin t → D.RLocal | distFn msg rS rs z ≠ true} ⊆
              {rs | ∃ i : Fin k, (majTree t fun l => D.dec i j rS (rs l)).eval
                (enc msg + z) ≠ msg i} := by
            intro rs hrs
            simp only [Set.mem_ofPred_eq] at hrs ⊢
            by_contra! hall
            apply hrs
            simp only [distFn, decide_eq_true_eq]
            exact ⟨j, (hmkDNF_iff msg rS rs j z).2 hall⟩
          refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine (Finset.sum_le_sum (g := fun rs => ∑ i : Fin k,
              if (majTree t fun l => D.dec i j rS (rs l)).eval (enc msg + z) ≠ msg i
              then (rsPMF rs).toReal else 0) fun rs _ => ?_).trans ?_
          · split_ifs with hrs
            · simp only [Set.mem_ofPred_eq] at hrs
              obtain ⟨i₀, hi₀⟩ := hrs
              refine le_trans (le_of_eq ?_)
                (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                  (Finset.mem_univ i₀))
              simp [hi₀]
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · rw [Finset.sum_comm]
            have hstep2 : (∑ i : Fin k, ∑ rs : Fin t → D.RLocal,
                if (majTree t fun l => D.dec i j rS (rs l)).eval (enc msg + z) ≠ msg i
                then (rsPMF rs).toReal else 0) ≤
                ∑ _i : Fin k, (1 / (10 * (k : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi := hfail_i i
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hi
              refine le_trans (Finset.sum_le_sum fun rs _ => ?_) hi
              simp only [Set.mem_ofPred_eq]
              by_cases h : (majTree t fun l => D.dec i j rS (rs l)).eval (enc msg + z) ≠ msg i <;>
                simp [h]
            refine hstep2.trans_eq ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hfail_all
        have hfail_all' : (∑ rs : Fin t → D.RLocal,
            if distFn msg rS rs z ≠ true then (rsPMF rs).toReal else 0) ≤ 1 / 10 := by
          refine le_trans ?_ hfail_all
          refine Finset.sum_le_sum fun rs _ => ?_
          simp only [Set.mem_ofPred_eq]
          by_cases h : distFn msg rS rs z = true <;> simp [h]
        have hsum1 : (∑ rs : Fin t → D.RLocal,
            if distFn msg rS rs z = true then (rsPMF rs).toReal else 0) +
            (∑ rs : Fin t → D.RLocal,
            if distFn msg rS rs z ≠ true then (rsPMF rs).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ rs, (if distFn msg rS rs z = true then (rsPMF rs).toReal else 0) +
              (if distFn msg rS rs z ≠ true then (rsPMF rs).toReal else 0) = (rsPMF rs).toReal := by
            intro rs
            by_cases h : distFn msg rS rs z = true <;> simp [h]
          simp_rw [h1]
          exact Cslib.Probability.PMF.sum_toReal _
        have heq_mul : (∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
            if distFn msg rS rs z = true then (1 : ℝ) else 0) =
            ∑ rs : Fin t →
              D.RLocal, if distFn msg rS rs z = true then (rsPMF rs).toReal else 0 := by
          refine Finset.sum_congr rfl fun rs _ => by
            by_cases h : distFn msg rS rs z = true <;> simp [h]
        rw [heq_mul]
        linarith
      -- Average over `rS`
      calc (3 / 5 : ℝ) = (2 / 3 : ℝ) * (9 / 10 : ℝ) := by norm_num
        _ ≤ ((univ.filter fun rS : D.RShared =>
              ∃ j : Fin L, LocallyComputes
                (fun i rL => (D.dec i j rS rL).eval (enc msg + z)) msg δ).card : ℝ) /
              Fintype.card D.RShared * (9 / 10 : ℝ) := by
            have hS' : (2 / 3 : ℝ) ≤ ((univ.filter fun rS : D.RShared =>
                ∃ j : Fin L, LocallyComputes
                  (fun i rL => (D.dec i j rS rL).eval (enc msg + z)) msg δ).card : ℝ) /
                Fintype.card D.RShared := by
              have hcard_eq : (univ.filter fun rS : D.RShared =>
                  ∃ j : Fin L, LocallyComputes
                    (fun i rL => (D.dec i j rS rL).eval (enc msg + z)) msg δ).card =
                  (@Finset.filter D.RShared (fun rS => ∃ j : Fin L, LocallyComputes
                    (fun i rL => (D.dec i j rS rL).eval (enc msg + z)) msg δ)
                    (Classical.decPred _) univ).card := by
                congr 2
              rw [hcard_eq]
              exact hS
            gcongr
        _ = ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              if ∃ j : Fin L, LocallyComputes
                (fun i rL => (D.dec i j rS rL).eval (enc msg +
                  z)) msg δ then (9 / 10 : ℝ) else 0 := by
            rw [div_eq_mul_inv, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun rS _ => ?_
            simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            split_ifs <;> simp [mul_comm]
        _ ≤ ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun rS _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with h
            · exact heach rS h
            · exact Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    -- Helper for `samplePMF` point probability
    have hsample_apply (msg : BitString k) (rS : D.RShared) (rs : Fin t → D.RLocal) :
        (samplePMF (msg, rS, rs)).toReal =
          ((PMF.uniformOfFintype (BitString k)) msg).toReal *
            (((PMF.uniformOfFintype D.RShared) rS).toReal * (rsPMF rs).toReal) := by
      simp only [samplePMF, pmf_bind_apply_toReal]
      rw [Finset.sum_eq_single msg]
      · rw [Finset.sum_eq_single rS]
        · rw [pmf_map_apply_toReal, Finset.sum_eq_single rs]
          · simp
          · intro rs' _ hrs'; simp [hrs'.symm]
          · intro h; exact absurd (Finset.mem_univ rs) h
        · intro rS' _ hrS'
          simp only [pmf_map_apply_toReal, Prod.mk.injEq, hrS'.symm, false_and, and_false,
            ↓reduceIte, Finset.sum_const_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ rS) h
      · intro msg' _ hmsg'
        simp only [pmf_map_apply_toReal, Prod.mk.injEq, hmsg'.symm, false_and, ↓reduceIte,
          Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ msg) h
    -- Average `accQ qI` over `samplePMF`
    have hmean_qI : (1 / 2 : ℝ) ≤
        ∑ s : BitString k × D.RShared × (Fin t → D.RLocal), (samplePMF s).toReal * accQ qI s := by
      have hsample_eq (F : BitString k × D.RShared × (Fin t → D.RLocal) → ℝ) :
          (∑ s, (samplePMF s).toReal * F s) =
            ∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
              ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
                ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal * F (msg, rS, rs) := by
        simp only [Fintype.sum_prod_type, hsample_apply]
        simp only [Finset.mul_sum, mul_assoc]
      rw [hsample_eq]
      have hswap_z (msg : BitString k) :
          (∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
            ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal * accQ qI (msg, rS, rs)) =
          ∑ z : BitString n, (bscNoisePMF n qI z).toReal *
            ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
        have hacc (rS : D.RShared) (rs : Fin t → D.RLocal) :
            accQ qI (msg, rS, rs) = ∑ z : BitString n, (bscNoisePMF n qI z).toReal *
              if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
          simp only [accQ, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases h : distFn msg rS rs z = true <;> simp [h]
        calc _ = ∑ rS : D.RShared, ∑ z : BitString n, ∑ rs : Fin t → D.RLocal,
              ((PMF.uniformOfFintype D.RShared) rS).toReal * ((rsPMF rs).toReal *
                ((bscNoisePMF n qI z).toReal *
                  if distFn msg rS rs z = true then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun rS _ => ?_
              simp_rw [hacc, Finset.mul_sum]
              exact Finset.sum_comm
          _ = ∑ z : BitString n, ∑ rS : D.RShared, ∑ rs : Fin t → D.RLocal,
              ((PMF.uniformOfFintype D.RShared) rS).toReal * ((rsPMF rs).toReal *
                ((bscNoisePMF n qI z).toReal *
                  if distFn msg rS rs z = true then (1 : ℝ) else 0)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun rS _ => Finset.sum_congr rfl fun rs _ => by ring
      simp_rw [hswap_z]
      have hmsg_ge (msg : BitString k) :
          (3 / 5 : ℝ) * (1 - 1 / 400) ≤
            ∑ z : BitString n, (bscNoisePMF n qI z).toReal *
              ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
                ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                  if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
        have hgood_wt : (1 - 1 / 400 : ℝ) ≤
            ∑ z : BitString n, if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
              then (bscNoisePMF n qI z).toReal else 0 := by
          have h1 : (∑ z : BitString n, if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
                then (bscNoisePMF n qI z).toReal else 0) +
              (∑ z : BitString n, if 1 / 2 - ε < (BitString.weight z : ℝ) / n
                then (bscNoisePMF n qI z).toReal else 0) = 1 := by
            rw [← Finset.sum_add_distrib]
            have hpt : ∀ z : BitString n,
                (if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
                  then (bscNoisePMF n qI z).toReal else 0) +
                (if 1 / 2 - ε < (BitString.weight z : ℝ) / n
                  then (bscNoisePMF n qI z).toReal else 0) = (bscNoisePMF n qI z).toReal := by
              intro z
              rcases le_or_gt ((BitString.weight z : ℝ) / n) (1 / 2 - ε) with h | h
              · simp only [h, not_lt.2 h, ↓reduceIte, add_zero]
              · simp only [not_le.2 h, h, ↓reduceIte, zero_add]
            simp_rw [hpt]
            exact Cslib.Probability.PMF.sum_toReal _
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at htail
          simp only [Set.mem_ofPred_eq] at htail
          linarith
        calc (3 / 5 : ℝ) * (1 - 1 / 400)
            ≤ (3 / 5 : ℝ) * ∑ z : BitString n, if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
                then (bscNoisePMF n qI z).toReal else 0 := by gcongr
          _ = ∑ z : BitString n, (bscNoisePMF n qI z).toReal *
                if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε then (3 / 5 : ℝ) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          _ ≤ _ := by
              refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              split_ifs with hz
              · exact hgood_z msg z hz
              · exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                  (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                    (by split_ifs <;> norm_num))
      have htot : (3 / 5 : ℝ) * (1 - 1 / 400) ≤
          ∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
            ∑ z : BitString n, (bscNoisePMF n qI z).toReal *
              ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
                ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                  if distFn msg rS rs z = true then (1 : ℝ) else 0 := by
        calc (3 / 5 : ℝ) * (1 - 1 / 400)
            = ∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
                ((3 / 5 : ℝ) * (1 - 1 / 400)) := by
              rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun msg _ =>
              mul_le_mul_of_nonneg_left (hmsg_ge msg) ENNReal.toReal_nonneg
      linarith
    -- Now average `accQ qHalf` over `samplePMF`: it is `≤ L / 2^k ≤ 1 / 10`!
    have hmean_qHalf :
        ∑ s : BitString k × D.RShared × (Fin t → D.RLocal), (samplePMF s).toReal * accQ qHalf s ≤
          1 / 10 := by
      have hsample_eq (F : BitString k × D.RShared × (Fin t → D.RLocal) → ℝ) :
          (∑ s, (samplePMF s).toReal * F s) =
            ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                ∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
                  F (msg, rS, rs) := by
        simp only [Fintype.sum_prod_type, hsample_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rS _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rs _ => Finset.sum_congr rfl fun msg _ => ?_
        ring
      rw [hsample_eq]
      have hfixed (rS : D.RShared) (rs : Fin t → D.RLocal) :
          (∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
            accQ qHalf (msg, rS, rs)) ≤ 1 / 10 := by
        have hqH : bscNoisePMF n qHalf = PMF.uniformOfFintype (BitString n) :=
          bscNoisePMF_half_eq_uniform n
        simp only [accQ, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq, hqH]
        have hbij_w (msg : BitString k) :
            (∑ z : BitString n, if distFn msg rS rs z = true
              then ((PMF.uniformOfFintype (BitString n)) z).toReal else 0) =
            ∑ w : BitString n, ((PMF.uniformOfFintype (BitString n)) w).toReal *
              if ∃ j : Fin L, ∀ i : Fin k,
                (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i then 1 else 0 := by
          refine Fintype.sum_equiv (Equiv.addLeft (enc msg)) _ _ fun z => ?_
          have h2 : distFn msg rS rs z = true ↔ ∃ j : Fin L, ∀ i : Fin k,
              (majTree t (fun l => D.dec i j rS (rs l))).eval (enc msg + z) = msg i := by
            simp only [distFn, decide_eq_true_eq]
            exact exists_congr fun j => hmkDNF_iff msg rS rs j z
          simp only [Equiv.coe_addLeft]
          by_cases hex : ∃ j : Fin L, ∀ i : Fin k,
              (majTree t (fun l => D.dec i j rS (rs l))).eval (enc msg + z) = msg i
          · simp [PMF.uniformOfFintype_apply, h2, hex]
          · simp [PMF.uniformOfFintype_apply, h2, hex]
        simp_rw [hbij_w, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hper_w (w : BitString n) :
            (∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
              (((PMF.uniformOfFintype (BitString n)) w).toReal *
                if ∃ j : Fin L, ∀ i : Fin k,
                  (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i then 1 else 0)) ≤
              ((PMF.uniformOfFintype (BitString n)) w).toReal * (1 / 10 : ℝ) := by
          have hcard : #{msg : BitString k | ∃ j : Fin L, ∀ i : Fin k,
              (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i} ≤ L := by
            refine (Finset.card_le_card_of_injOn (fun msg => msg) (fun _ h => h)
              (fun _ _ _ _ h => h)).trans ?_
            have hsub : (univ.filter fun msg : BitString k => ∃ j : Fin L, ∀ i : Fin k,
                (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i) ⊆
                (univ.image fun j : Fin L => fun i : Fin k =>
                  (majTree t (fun l => D.dec i j rS (rs l))).eval w) := by
              intro msg hm
              obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hm).2
              exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, funext fun i => hj i⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have hsum_msg : (∑ msg : BitString k,
              if ∃ j : Fin L, ∀ i : Fin k,
                (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i then (1 : ℝ) else 0) ≤
              (L : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hcard
          calc (∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
                  (((PMF.uniformOfFintype (BitString n)) w).toReal *
                    if ∃ j : Fin L, ∀ i : Fin k,
                      (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i then 1 else 0))
              = ((PMF.uniformOfFintype (BitString n)) w).toReal *
                  ((2 : ℝ) ^ k)⁻¹ *
                  ∑ msg : BitString k,
                    if ∃ j : Fin L, ∀ i : Fin k,
                      (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i
                    then (1 : ℝ) else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun msg _ => ?_
                have hk_card : ((PMF.uniformOfFintype (BitString k)) msg).toReal =
                    ((2 : ℝ) ^ k)⁻¹ := by
                  simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
                rw [hk_card]
                ring
            _ ≤ ((PMF.uniformOfFintype (BitString n)) w).toReal * ((2 : ℝ) ^ k)⁻¹ * L := by
                gcongr
            _ ≤ ((PMF.uniformOfFintype (BitString n)) w).toReal * (1 / 10 : ℝ) := by
                have hL2k : ((2 : ℝ) ^ k)⁻¹ * L ≤ 1 / 10 := by
                  rw [inv_mul_le_iff₀ (by positivity)]
                  linarith
                nlinarith [ENNReal.toReal_nonneg (a := PMF.uniformOfFintype (BitString n) w)]
        calc (∑ w : BitString n, ∑ msg : BitString k,
                ((PMF.uniformOfFintype (BitString k)) msg).toReal *
                  (((PMF.uniformOfFintype (BitString n)) w).toReal *
                    if ∃ j : Fin L, ∀ i : Fin k,
                      (majTree t (fun l => D.dec i j rS (rs l))).eval w = msg i then 1 else 0))
            ≤ ∑ w : BitString n, ((PMF.uniformOfFintype (BitString n)) w).toReal * (1 / 10 : ℝ) :=
              Finset.sum_le_sum fun w _ => hper_w w
          _ = 1 / 10 := by
              rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      calc (∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal *
                ∑ msg : BitString k, ((PMF.uniformOfFintype (BitString k)) msg).toReal *
                  accQ qHalf (msg, rS, rs))
          ≤ ∑ rS : D.RShared, ((PMF.uniformOfFintype D.RShared) rS).toReal *
              ∑ rs : Fin t → D.RLocal, (rsPMF rs).toReal * (1 / 10 : ℝ) := by
            refine Finset.sum_le_sum fun rS _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun rs _ => mul_le_mul_of_nonneg_left (hfixed rS rs)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        _ = 1 / 10 := by
            simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    -- By averaging, pick `(msg*, rS*, rs*)` with `accQ qI - accQ qHalf ≥ 1/4`
    have hdiff_avg : (1 / 4 : ℝ) ≤
        ∑ s : BitString k × D.RShared × (Fin t → D.RLocal),
          (samplePMF s).toReal * (accQ qI s - accQ qHalf s) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hexists : ∃ s : BitString k × D.RShared × (Fin t → D.RLocal),
        (1 / 4 : ℝ) ≤ accQ qI s - accQ qHalf s := by
      by_contra! hlt
      have hlt_sum : (∑ s : BitString k × D.RShared × (Fin t → D.RLocal),
            (samplePMF s).toReal * (accQ qI s - accQ qHalf s)) <
          ∑ s : BitString k × D.RShared × (Fin t → D.RLocal),
            (samplePMF s).toReal * (1 / 4 : ℝ) := by
        -- at least one `s` has positive weight
        have hne : ∃ s₀, 0 < (samplePMF s₀).toReal := by
          by_contra! hle0
          have h0 : ∑ s, (samplePMF s).toReal = 0 :=
            Finset.sum_eq_zero fun s _ => le_antisymm (hle0 s) ENNReal.toReal_nonneg
          rw [Cslib.Probability.PMF.sum_toReal] at h0
          norm_num at h0
        obtain ⟨s₀, hs₀⟩ := hne
        exact Finset.sum_lt_sum
          (fun s _ => mul_le_mul_of_nonneg_left (hlt s).le ENNReal.toReal_nonneg)
          ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left (hlt s₀) hs₀⟩
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt_sum
      linarith
    obtain ⟨⟨msg, rS, rs⟩, hs⟩ := hexists
    have hadv : (1 / 4 : ℝ) ≤
        |((bscNoisePMF n qI).toOuterMeasure {z | distFn msg rS rs z = true}).toReal -
          ((bscNoisePMF n qHalf).toOuterMeasure {z | distFn msg rS rs z = true}).toReal| :=
      hs.trans (le_abs_self _)
    have hcoin := coinProblem_or_cnf_le hL1 (distFn msg rS rs) (mkDNF msg rS rs)
      (fun j u hu => hmkDNF_width msg rS rs j u hu) (fun z => rfl) hγ0 (by linarith) hadv
    simpa using small_eps_algebra hk4 hlogk_gt hL1 hlogL_nonneg hq1 hε_pos hε_big
      rfl hγ0 rfl rfl hcoin

end Papers.lipics_itcs_2021_33
