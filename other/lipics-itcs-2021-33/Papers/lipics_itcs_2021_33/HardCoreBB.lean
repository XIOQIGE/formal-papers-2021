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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_itcs_2021_33.Defs
import Cslib.Probability.PMF
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2021_33.IIDCoinBounds
import Papers.lipics_itcs_2021_33.IIDSwitching

/-!
# Query Lower Bounds for Nonuniform Hard-Core Proofs (Theorem 19 & Informal Theorem 9)

This module formalizes **Theorem 19** and the resulting **Informal Theorem 9** circuit-size
impossibility corollary of Ron-Zewi, Shaltiel, and Varma (ITCS 2021):

* `hardcore_bb_query_lower_bound` (Theorem 19): there exist universal constants `β, c₁, c₂ > 0`
  (explicitly `β = 1 / 3`, `c₁ = 1 / 300`, `c₂ = 1`) such that for all `ℓ ≥ 48`, `ℓ' ≥ 15`,
  `2^(-ℓ'/3) ≤ ε ≤ 1/2`, `t ≤ 2^(ℓ/3)`, and `2^(-ℓ/3) ≤ ρ`, any `q`-query `t`-bit-advice
  nonuniform black-box proof for hard-core predicates of hard-to-compute functions satisfies
  `q ≥ c₁ * ε ^ (-β) - c₂ * (t + ℓ)`.
* `hardcore_bb_size_impossibility` (Informal Theorem 9): consequently, any black-box hard-core
  predicate construction yielding target circuit hardness `s ≥ q + t` must satisfy
  `c₁ * ε ^ (-β) - c₂ * ℓ ≤ (c₂ + 1) * s`, ruling out `ε = s^(-ω(1))` even when `s = 2^{o(ℓ)}`.
-/

public section

namespace Papers.lipics_itcs_2021_33

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Probability Finset
open scoped unitInterval

/-! ### Lifting oracle decision trees to `BitString (2^ℓ')` -/

/-- Translate a `BitString ℓ → ...` reduction tree `tr` querying `h : BitString ℓ' → Bool` into
a Boolean decision tree on `z : BitString N` (`N = 2^ℓ'`) testing whether `tr` evaluated on
`c ⊕ z` equals `target`. -/
def redCheckTree {ℓ ℓ' N : ℕ} (e : BitString ℓ' ≃ Fin N)
    (c : BitString N) (target : BitString ℓ) :
    DecisionTree (BitString ℓ') (BitString ℓ) → DecisionTree (Fin N) Bool
  | .leaf ans => .leaf (decide (ans = target))
  | .node y t₀ t₁ =>
    let i := e y
    if c i then .node i (redCheckTree e c target t₁) (redCheckTree e c target t₀)
    else .node i (redCheckTree e c target t₀) (redCheckTree e c target t₁)

@[simp] theorem depth_redCheckTree {ℓ ℓ' N : ℕ} (e : BitString ℓ' ≃ Fin N)
    (c : BitString N) (target : BitString ℓ) (tr : DecisionTree (BitString ℓ') (BitString ℓ)) :
    (redCheckTree e c target tr).depth = tr.depth := by
  induction tr with
  | leaf _ => rfl
  | node y t₀ t₁ ih₀ ih₁ =>
    simp only [redCheckTree]
    split_ifs <;> simp [DecisionTree.depth_node, ih₀, ih₁, max_comm]

theorem eval_redCheckTree {ℓ ℓ' N : ℕ} (e : BitString ℓ' ≃ Fin N)
    (c : BitString N) (target : BitString ℓ) (tr : DecisionTree (BitString ℓ') (BitString ℓ))
    (z : BitString N) :
    (redCheckTree e c target tr).eval z =
      decide (tr.eval (fun y => c (e y) ^^ z (e y)) = target) := by
  induction tr with
  | leaf _ => rfl
  | node y t₀ t₁ ih₀ ih₁ =>
    simp only [redCheckTree, DecisionTree.eval_node]
    by_cases hci : c (e y) = true
    · simp only [hci, ↓reduceIte, DecisionTree.eval_node, ih₀, ih₁]
      cases hzi : z (e y) <;> simp
    · have hc0 : c (e y) = false := Bool.eq_false_iff.2 hci
      simp only [hc0, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, ih₀, ih₁]
      cases hzi : z (e y) <;> simp

/-! ### Elementary uniform product and union-bound helpers -/

private theorem two_pow_pred_le_factorial : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ Nat.factorial n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := two_pow_pred_le_factorial (n + 1) (by omega)
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h2] at ih
    rw [h1, Nat.factorial_succ, pow_succ']
    calc 2 * 2 ^ n ≤ (n + 2) * Nat.factorial (n + 1) :=
      Nat.mul_le_mul (by omega) ih

private theorem uniform_hit_subset_prob {ℓ : ℕ}
    (S : Finset (BitString ℓ)) (pred : BitString ℓ → BitString ℓ) :
    ∑ g : BitString ℓ → BitString ℓ,
        (if ∀ x ∈ S, g x = pred x
          then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) =
      (((2 : ℝ) ^ ℓ)⁻¹) ^ S.card := by
  classical
  let q : ℝ := ((2 : ℝ) ^ ℓ)⁻¹
  have hcard : ((Fintype.card (BitString ℓ → BitString ℓ) : ℝ)⁻¹) =
      ∏ _x : BitString ℓ, q := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun]
    have hcard_bs : Fintype.card (BitString ℓ) = 2 ^ ℓ := by
      simp [Fintype.card_bool]
    rw [hcard_bs]
    push_cast [q]
    rw [← inv_pow]
  have hterm (g : BitString ℓ → BitString ℓ) :
      (if ∀ x ∈ S, g x = pred x
        then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) =
      ∏ x : BitString ℓ,
        if x ∈ S then (if g x = pred x then q else 0) else q := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
    split_ifs with hS
    · refine Finset.prod_congr rfl fun x _ => ?_
      split_ifs with hx hg
      · rfl
      · exact absurd (hS x hx) hg
      · rfl
    · push Not at hS
      obtain ⟨x₀, hx₀, hg₀⟩ := hS
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      simp [hx₀, hg₀]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun x y => if x ∈ S then (if y = pred x then q else 0) else q)]
  have hcoord (x : BitString ℓ) :
      (∑ y : BitString ℓ, if x ∈ S then (if y = pred x then q else 0) else q) =
        if x ∈ S then q else 1 := by
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [hx, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, q]
      have hcard_bs : (Fintype.card (BitString ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by
        simp [Fintype.card_bool]
      rw [hcard_bs, mul_inv_cancel₀ (by positivity)]
  simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  exact congrArg Finset.card (by ext x; simp)

private theorem uniform_ge_count_prob_le {ℓ s0 : ℕ} (hs0 : 1 ≤ s0)
    (pred : BitString ℓ → BitString ℓ) :
    ∑ g : BitString ℓ → BitString ℓ,
        (if s0 ≤ #{x : BitString ℓ | pred x = g x}
          then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) ≤
      (2 : ℝ)⁻¹ ^ (s0 - 1) := by
  classical
  let sets := (Finset.univ : Finset (BitString ℓ)).powersetCard s0
  have hle_sum :
      (∑ g : BitString ℓ → BitString ℓ,
        if s0 ≤ #{x : BitString ℓ | pred x = g x}
        then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) ≤
      ∑ g : BitString ℓ → BitString ℓ, ∑ S ∈ sets,
        if ∀ x ∈ S, g x = pred x
        then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0 := by
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hg : s0 ≤ #{x : BitString ℓ | pred x = g x}
    · simp only [hg, ↓reduceIte]
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hg
      have hSmem : S ∈ sets := Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩
      have hSall : ∀ x ∈ S, g x = pred x := fun x hx =>
        ((Finset.mem_filter.1 (hSsub hx)).2).symm
      have hLHS : ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal =
          if ∀ x ∈ S, g x = pred x
          then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0 :=
        (ite_eq_left hSall).symm
      exact le_trans (le_of_eq hLHS)
        (Finset.single_le_sum
          (f := fun S => if ∀ x ∈ S, g x = pred x
            then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0)
          (fun _ _ => by split_ifs <;> positivity) hSmem)
    · simp only [hg, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  refine hle_sum.trans ?_
  rw [Finset.sum_comm]
  have heach :
      ∑ S ∈ sets, ∑ g : BitString ℓ → BitString ℓ,
        (if ∀ x ∈ S, g x = pred x
          then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) =
      (sets.card : ℝ) * (((2 : ℝ) ^ ℓ)⁻¹) ^ s0 := by
    have hconst : ∀ S ∈ sets,
        (∑ g : BitString ℓ → BitString ℓ,
          if ∀ x ∈ S, g x = pred x
          then ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal else 0) =
        (((2 : ℝ) ^ ℓ)⁻¹) ^ s0 := fun S hS => by
      rw [uniform_hit_subset_prob, (Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [heach]
  have hcard_sets : sets.card = (2 ^ ℓ).choose s0 := by
    simp [sets, Finset.card_powersetCard, Fintype.card_bool]
  have hdesc : (2 ^ ℓ).choose s0 * Nat.factorial s0 ≤ (2 ^ ℓ) ^ s0 := by
    rw [← (Nat.descFactorial_eq_factorial_mul_choose (2 ^ ℓ) s0).trans
      (Nat.mul_comm _ _)]
    exact Nat.descFactorial_le_pow (2 ^ ℓ) s0
  have hfac : 2 ^ (s0 - 1) ≤ Nat.factorial s0 := two_pow_pred_le_factorial s0 hs0
  have hchoose_pow : ((2 ^ ℓ).choose s0 : ℝ) * (2 ^ (s0 - 1) : ℝ) ≤ ((2 ^ ℓ : ℝ)) ^ s0 := by
    exact_mod_cast (Nat.mul_le_mul_left _ hfac).trans hdesc
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (s0 - 1) := by positivity
  calc (sets.card : ℝ) * (((2 : ℝ) ^ ℓ)⁻¹) ^ s0
      = ((2 ^ ℓ).choose s0 : ℝ) / ((2 : ℝ) ^ ℓ) ^ s0 := by
        rw [hcard_sets, inv_pow, div_eq_mul_inv]
    _ ≤ ((2 : ℝ) ^ (s0 - 1))⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h2pow_pos]
        exact hchoose_pow
    _ = (2 : ℝ)⁻¹ ^ (s0 - 1) := (inv_pow 2 (s0 - 1)).symm

private theorem uniform_forall_fin_prob {m : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ∑ xs : Fin m → α,
        (if ∀ u : Fin m, P (xs u)
          then ((PMF.uniformOfFintype (Fin m → α)) xs).toReal else 0) =
      (∑ x : α, if P x then ((PMF.uniformOfFintype α) x).toReal else 0) ^ m := by
  let q : ℝ := (Fintype.card α : ℝ)⁻¹
  have hcard : ((Fintype.card (Fin m → α) : ℝ)⁻¹) = ∏ _u : Fin m, q := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast [q]
    rw [← inv_pow]
  have hterm (xs : Fin m → α) :
      (if ∀ u : Fin m, P (xs u)
        then ((PMF.uniformOfFintype (Fin m → α)) xs).toReal else 0) =
      ∏ u : Fin m, if P (xs u) then q else 0 := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
    by_cases hP : ∀ u : Fin m, P (xs u)
    · trans ∏ _u : Fin m, q
      · simp [hP]
      · refine Finset.prod_congr rfl fun u _ => by simp [hP u]
    · simp only [hP, ↓reduceIte]
      push Not at hP
      obtain ⟨u₀, hu₀⟩ := hP
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])
  simp_rw [hterm]
  rw [← Fintype.sum_pow (fun x => if P x then q else 0)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [PMF.uniformOfFintype_apply, q]

private theorem linear_le_two_pow_div_three (ℓ : ℕ) (hℓ : 48 ≤ ℓ) :
    8 * ((ℓ : ℝ) + 2) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
  have hk_step : ∀ k : ℕ, 16 ≤ k → 24 * k + 32 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      calc 24 * (k + 1) + 32 = (24 * k + 32) + 24 := by ring
        _ ≤ 2 * (24 * k + 32) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  let k : ℕ := ℓ / 3
  have hk16 : 16 ≤ k := by omega
  have hℓk : ℓ ≤ 3 * k + 2 := by omega
  have hk_nat : 8 * (ℓ + 2) ≤ 2 ^ k := (by omega : 8 * (ℓ + 2) ≤ 24 * k + 32).trans (hk_step k hk16)
  have hk_real : 8 * ((ℓ : ℝ) + 2) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hk_nat
  have hk_le : (k : ℝ) ≤ (ℓ : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self ℓ 3
  exact hk_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le)

private lemma hardcore_bb_no_fixed_h {ℓ ℓ' q t m B M : ℕ} {ρ : ℝ}
    (hℓ : 48 ≤ ℓ) (hρ_pos : 0 < ρ) (hρ_lo : (2 : ℝ) ^ (-((ℓ : ℝ) / 3)) ≤ ρ)
    (ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3))
    (hm_eq : m = t + 10) (hm1 : 1 ≤ m)
    (hB_eq : B = Nat.ceil (Real.log (2 * m) / ρ) + 1)
    (hM_eq : M = 2 ^ t)
    (P : NonuniformBBProof ℓ ℓ' q t) {N : ℕ} (ofVec : BitString N → BitString ℓ' → Bool)
    (eT : Fin M ≃ BitString t) (hvec : BitString N) :
    (∑ g : BitString ℓ → BitString ℓ,
      ((PMF.uniformOfFintype (BitString ℓ → BitString ℓ)) g).toReal *
        ∑ x : Fin m → Fin B → BitString ℓ,
          ((PMF.uniformOfFintype (Fin m → Fin B → BitString ℓ)) x).toReal *
            if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
              (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
            then (1 : ℝ) else 0) ≤ 1 / 100 := by
  classical
  let XSpace := Fin m → Fin B → BitString ℓ
  let GSpace := BitString ℓ → BitString ℓ
  let badG (g : GSpace) : Prop :=
    ∃ a : Fin M, m ≤ #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y}
  have hbad_prob : (∑ g : GSpace,
      if badG g then ((PMF.uniformOfFintype GSpace) g).toReal else 0) ≤ 1 / 512 := by
    have hle_sum : (∑ g : GSpace,
        if badG g then ((PMF.uniformOfFintype GSpace) g).toReal else 0) ≤
        ∑ a : Fin M, ∑ g : GSpace,
          if m ≤ #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y}
          then ((PMF.uniformOfFintype GSpace) g).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : badG g
      · obtain ⟨a₀, ha₀⟩ := hg
        have hga : ∃ a, m ≤ #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y} :=
          ⟨a₀, ha₀⟩
        simp only [badG, hga, ↓reduceIte]
        exact le_trans
          (le_of_eq (by simp [ha₀]))
          (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ a₀))
      · simp only [hg, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    refine hle_sum.trans ?_
    have ha_le (a : Fin M) :
        (∑ g : GSpace,
          if m ≤ #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y}
          then ((PMF.uniformOfFintype GSpace) g).toReal else 0) ≤ (2 : ℝ)⁻¹ ^ (t + 9) := by
      have h' := uniform_ge_count_prob_le hm1 fun y => (P.red y (eT a)).eval (ofVec hvec)
      rw [hm_eq] at h' ⊢
      exact h'.trans_eq (by congr 1)
    calc (∑ a : Fin M, ∑ g : GSpace,
            if m ≤ #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y}
            then ((PMF.uniformOfFintype GSpace) g).toReal else 0)
        ≤ ∑ _a : Fin M, (2 : ℝ)⁻¹ ^ (t + 9) := Finset.sum_le_sum fun a _ => ha_le a
      _ = (M : ℝ) * (2 : ℝ)⁻¹ ^ (t + 9) := by simp
      _ = 1 / 512 := by
          rw [hM_eq]; push_cast
          rw [inv_pow, pow_add, mul_inv, ← mul_assoc]
          have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
          field_simp
          norm_num
  have hgood_g (g : GSpace) (hg : ¬badG g) :
      (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
        if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
          (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
        then (1 : ℝ) else 0) ≤ 1 / 1000 := by
    have hle_a : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
        if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
          (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
        then (1 : ℝ) else 0) ≤
        ∑ a : Fin M, ∑ x : XSpace,
          if ∀ u : Fin m, ∃ v : Fin B,
            (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
          then ((PMF.uniformOfFintype XSpace) x).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
          (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
      · obtain ⟨a₀, ha₀⟩ := hx
        have hx' : ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
            (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v) := ⟨a₀, ha₀⟩
        simp only [hx', ↓reduceIte, mul_one]
        exact le_trans
          (le_of_eq (by simp [ha₀]))
          (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ a₀))
      · simp only [hx, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have heach_a (a : Fin M) :
        (∑ x : XSpace,
          if ∀ u : Fin m, ∃ v : Fin B,
            (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
          then ((PMF.uniformOfFintype XSpace) x).toReal else 0) ≤
        (2 : ℝ)⁻¹ ^ (t + 10) * (2 : ℝ)⁻¹ ^ (t + 10) := by
      rw [uniform_forall_fin_prob
        fun xu : Fin B → BitString ℓ => ∃ v : Fin B,
          (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)]
      let μ : ℝ := ((Finset.univ.filter fun y : BitString ℓ =>
          (P.red y (eT a)).eval (ofVec hvec) = g y).card : ℝ) / (2 : ℝ) ^ ℓ
      have hμ_bound : (B : ℝ) * μ ≤ 1 / 4 := by
        have hm_lt : #{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y} < m := by
          by_contra! hge
          exact hg ⟨a, hge⟩
        have hm_le_rpow : (m : ℝ) ≤ 2 * (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
          have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
            have hlin := linear_le_two_pow_div_three ℓ hℓ
            have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
            linarith
          rw [hm_eq]; push_cast; linarith
        have hμ_le : μ ≤ 2 * (2 : ℝ) ^ (-2 * ((ℓ : ℝ) / 3)) := by
          have hmR : (#{y : BitString ℓ | (P.red y (eT a)).eval (ofVec hvec) = g y} : ℝ) ≤
              m := by exact_mod_cast hm_lt.le
          have h2l : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ : ℝ) := by rw [Real.rpow_natCast]
          calc μ ≤ (m : ℝ) / (2 : ℝ) ^ ℓ := div_le_div_of_nonneg_right hmR (by positivity)
            _ ≤ (2 * (2 : ℝ) ^ ((ℓ : ℝ) / 3)) / (2 : ℝ) ^ (ℓ : ℝ) := by
                rw [h2l]; exact div_le_div_of_nonneg_right hm_le_rpow (by positivity)
            _ = 2 * (2 : ℝ) ^ (-2 * ((ℓ : ℝ) / 3)) := by
                rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]
                congr 2; ring
        have hlog2m : Real.log (2 * (m : ℝ)) ≤ ℓ := by
          have h2m_le : 2 * (m : ℝ) ≤ (2 : ℝ) ^ ℓ := by
            have h1 : 2 * (m : ℝ) ≤ 4 * (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by linarith
            have h4 : (4 : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) / 3) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
              have h2e : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
              rw [← h2e, ← Real.rpow_add (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
              linarith
            rw [Real.rpow_natCast] at h4
            linarith
          have h2pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
          have hl := Real.log_le_log h2pos h2m_le
          rw [Real.log_pow] at hl
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          nlinarith
        have hB_le : (B : ℝ) ≤ ((ℓ : ℝ) + 2) * (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
          have hceil : (Nat.ceil (Real.log (2 * (m : ℝ)) / ρ) : ℝ) <
              Real.log (2 * (m : ℝ)) / ρ + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
              have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
              linarith)) hρ_pos.le)
          have hinvρ : 1 / ρ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3) :=
            (one_div_le hρ_pos (by positivity)).2 (by
              simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div] using hρ_lo)
          have hdiv_le : Real.log (2 * (m : ℝ)) / ρ ≤ (ℓ : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul hlog2m hinvρ (by positivity) (by positivity)
          have h2ge1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3) := by
            have := linear_le_two_pow_div_three ℓ hℓ
            have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
            linarith
          rw [hB_eq]; push_cast; linarith
        calc (B : ℝ) * μ
            ≤ (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ((ℓ : ℝ) / 3)) *
                (2 * (2 : ℝ) ^ (-2 * ((ℓ : ℝ) / 3))) :=
              mul_le_mul hB_le hμ_le (by positivity) (by positivity)
          _ = 2 * ((ℓ : ℝ) + 2) * ((2 : ℝ) ^ ((ℓ : ℝ) / 3) * (2 : ℝ) ^ (-2 * ((ℓ : ℝ) / 3))) := by
              ring
          _ = 2 * ((ℓ : ℝ) + 2) * (2 : ℝ) ^ (-((ℓ : ℝ) / 3)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
          _ ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) / 3)) * (2 : ℝ) ^ (-((ℓ : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right (by linarith [linear_le_two_pow_div_three ℓ hℓ])
                (by positivity)
          _ = 1 / 4 := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel,
                Real.rpow_zero, mul_one]
      have hxu_le : (∑ xu : Fin B → BitString ℓ,
          if ∃ v : Fin B, (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
          then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0) ≤
          (B : ℝ) * μ := by
        have hunion : (∑ xu : Fin B → BitString ℓ,
            if ∃ v : Fin B, (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
            then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0) ≤
            ∑ v : Fin B, ∑ xu : Fin B → BitString ℓ,
              if (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
              then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun xu _ => ?_
          by_cases hxu : ∃ v : Fin B, (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
          · obtain ⟨v₀, hv₀⟩ := hxu
            have hxu' : ∃ v : Fin B, (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v) :=
              ⟨v₀, hv₀⟩
            simp only [hxu', ↓reduceIte]
            exact le_trans
              (le_of_eq (by simp [hv₀]))
              (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ v₀))
          · simp only [hxu, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hv_eq (v : Fin B) :
            (∑ xu : Fin B → BitString ℓ,
              if (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
              then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0) = μ := by
          let w : ℝ := ((2 : ℝ) ^ ℓ)⁻¹
          have hcard_fn : ((Fintype.card (Fin B → BitString ℓ) : ℝ)⁻¹) =
              ∏ _v : Fin B, w := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            have hc : Fintype.card (BitString ℓ) = 2 ^ ℓ := by simp [Fintype.card_bool]
            rw [hc]; push_cast [w]; rw [← inv_pow]
          have hterm (xu : Fin B → BitString ℓ) :
              (if (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
                then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0) =
              ∏ v' : Fin B, if v' = v
                then (if (P.red (xu v') (eT a)).eval (ofVec hvec) = g (xu v') then w else 0)
                else w := by
            rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_fn]
            split_ifs with h
            · refine Finset.prod_congr rfl fun v' _ => by split_ifs <;> simp_all
            · symm; exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [h])
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun v' y => if v' = v
              then (if (P.red y (eT a)).eval (ofVec hvec) = g y then w else 0) else w),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
          have hw1 : ∑ _y : BitString ℓ, w = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hc : (Fintype.card (BitString ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by
              simp [Fintype.card_bool]
            rw [hc]; exact mul_inv_cancel₀ (by positivity)
          have hrest : (∏ v' ∈ Finset.univ.erase v,
              ∑ y : BitString ℓ, if v' = v
                then (if (P.red y (eT a)).eval (ofVec hvec) = g y then w else 0)
                else w) = 1 := by
            refine Finset.prod_eq_one fun v' hv' => ?_
            simpa [Finset.ne_of_mem_erase hv'] using hw1
          rw [hrest, mul_one]
          simp only [↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, w]
          dsimp [μ]
          rw [div_eq_mul_inv]
        refine hunion.trans_eq ?_
        rw [Finset.sum_congr rfl fun v _ => hv_eq v, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      have hnonneg : 0 ≤ ∑ xu : Fin B → BitString ℓ,
          if ∃ v : Fin B, (P.red (xu v) (eT a)).eval (ofVec hvec) = g (xu v)
          then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      calc _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ hnonneg (hxu_le.trans hμ_bound) m
        _ = (2 : ℝ)⁻¹ ^ (t + 10) * (2 : ℝ)⁻¹ ^ (t + 10) := by
            rw [hm_eq, ← mul_pow]; congr 1; norm_num
    refine hle_a.trans ?_
    calc (∑ a : Fin M, ∑ x : XSpace,
            if ∀ u : Fin m, ∃ v : Fin B,
              (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
            then ((PMF.uniformOfFintype XSpace) x).toReal else 0)
        ≤ ∑ _a : Fin M, ((2 : ℝ)⁻¹ ^ (t + 10) * (2 : ℝ)⁻¹ ^ (t + 10)) :=
          Finset.sum_le_sum fun a _ => heach_a a
      _ = (M : ℝ) * ((2 : ℝ)⁻¹ ^ (t + 10) * (2 : ℝ)⁻¹ ^ (t + 10)) := by simp
      _ ≤ 1 / 1000 := by
          have h2t : (M : ℝ) * (2 : ℝ)⁻¹ ^ (t + 10) = (2 : ℝ)⁻¹ ^ 10 := by
            rw [hM_eq]; push_cast
            rw [inv_pow, pow_add, mul_inv, ← mul_assoc]
            field_simp
          rw [← mul_assoc, h2t]
          have hle1 : (2 : ℝ)⁻¹ ^ (t + 10) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have h10 : (2 : ℝ)⁻¹ ^ 10 ≤ 1 / 1000 := by norm_num
          nlinarith
  have htot_g : (∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
      ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
        if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
          (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
        then (1 : ℝ) else 0) ≤
      (∑ g : GSpace, if badG g then ((PMF.uniformOfFintype GSpace) g).toReal else 0) +
        (∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal * (1 / 1000 : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hg : badG g
    · simp only [hg, ↓reduceIte]
      have hx_le1 : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
            (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
          then (1 : ℝ) else 0) ≤ 1 := by
        calc _ ≤ ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
                (by split_ifs <;> norm_num)
          _ = 1 := Cslib.Probability.PMF.sum_toReal _
      nlinarith [ENNReal.toReal_nonneg (a := PMF.uniformOfFintype GSpace g)]
    · simp only [hg, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (hgood_g g hg) ENNReal.toReal_nonneg
  refine htot_g.trans ?_
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  linarith

private lemma hardcore_bb_coin_algebra {ℓ q t m M : ℕ} {ε γ : ℝ}
    (hℓ : 48 ≤ ℓ) (hε_pos : 0 < ε) (hγ_eq : γ = 2 * ε)
    (hm_eq : m = t + 10) (hM_eq : M = 2 ^ t)
    (hcoin : 1 ≤ 128 * γ * ((16 * (q : ℝ) + 1) *
      (16 * ((Nat.clog 2 (M * m) + 8 : ℕ) : ℝ) + 1) *
      (16 * ((Nat.clog 2 M + 8 : ℕ) : ℝ) + 1))) :
    (1 / 300 : ℝ) * ε ^ (-(1 / 3 : ℝ)) - ((t : ℝ) + ℓ) ≤ q := by
  set S : ℝ := (q : ℝ) + ((t : ℝ) + ℓ)
  have hS0 : 0 < S := by
    have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    dsimp [S]; positivity
  have hclogM : Nat.clog 2 M = t := by rw [hM_eq]; exact Nat.clog_pow 2 t (by norm_num)
  have hm_le_pow : m ≤ 2 ^ (t + 4) := by
    have h4 : 16 ≤ 2 ^ 4 := by norm_num
    have h2t : t + 1 ≤ 2 ^ t := by
      have aux : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          calc (k + 1) + 1 ≤ 2 * (k + 1) := by omega
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := by rw [pow_succ']
      exact aux t
    rw [hm_eq]
    calc t + 10 ≤ (t + 1) * 16 := by omega
      _ ≤ 2 ^ t * 2 ^ 4 := Nat.mul_le_mul h2t h4
      _ = 2 ^ (t + 4) := by rw [← pow_add]
  have hclogMm : Nat.clog 2 (M * m) ≤ 2 * t + 4 := by
    refine Nat.clog_le_of_le_pow ?_
    rw [hM_eq]
    calc 2 ^ t * m ≤ 2 ^ t * 2 ^ (t + 4) := Nat.mul_le_mul_left (2 ^ t) hm_le_pow
      _ = 2 ^ (2 * t + 4) := by rw [← pow_add]; congr 1; omega
  have hfac1 : 16 * (q : ℝ) + 1 ≤ 40 * S := by
    have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    dsimp [S]; linarith [show (0 : ℝ) ≤ t from by positivity]
  have hfac2 : 16 * ((Nat.clog 2 (M * m) + 8 : ℕ) : ℝ) + 1 ≤ 40 * S := by
    have h1 : (Nat.clog 2 (M * m) : ℝ) ≤ 2 * t + 4 := by exact_mod_cast hclogMm
    have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    dsimp [S]; push_cast; linarith [show (0 : ℝ) ≤ q from by positivity]
  have hfac3 : 16 * ((Nat.clog 2 M + 8 : ℕ) : ℝ) + 1 ≤ 40 * S := by
    have h1 : (Nat.clog 2 M : ℝ) ≤ t := by exact_mod_cast hclogM.le
    have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    dsimp [S]; push_cast; linarith [show (0 : ℝ) ≤ q from by positivity]
  have hprod_le :
      (16 * (q : ℝ) + 1) * (16 * ((Nat.clog 2 (M * m) + 8 : ℕ) : ℝ) + 1) *
        (16 * ((Nat.clog 2 M + 8 : ℕ) : ℝ) + 1) ≤ (40 * S) ^ 3 := by
    calc _ ≤ (40 * S) * (40 * S) * (40 * S) := by
          refine mul_le_mul (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
            hfac3 (by positivity) (by positivity)
      _ = (40 * S) ^ 3 := by ring
  have h1_le_cube : 1 ≤ ε * (300 * S) ^ 3 := by
    have h128 : 128 * γ * ((40 * S) ^ 3) = ε * 16384000 * S ^ 3 := by
      rw [hγ_eq]; ring
    have h300 : ε * (300 * S) ^ 3 = ε * 27000000 * S ^ 3 := by ring
    have hmono := hcoin.trans (mul_le_mul_of_nonneg_left hprod_le (by rw [hγ_eq]; positivity))
    rw [h128] at hmono
    rw [h300]
    nlinarith [pow_pos hS0 3]
  have hcube : ((1 / 300 : ℝ) * ε ^ (-(1 / 3 : ℝ))) ^ 3 ≤ S ^ 3 := by
    have hr : (ε ^ (-(1 / 3 : ℝ))) ^ 3 = ε⁻¹ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε_pos.le]
      norm_num
      exact Real.rpow_neg_one ε
    rw [mul_pow, hr]
    have hinv : ε⁻¹ ≤ (300 * S) ^ 3 := by
      rw [inv_le_iff_one_le_mul₀ hε_pos, mul_comm]
      exact h1_le_cube
    calc ((1 / 300 : ℝ) ^ 3) * ε⁻¹ ≤ (1 / 300 : ℝ) ^ 3 * (300 * S) ^ 3 := by gcongr
      _ = S ^ 3 := by ring
  have hlin : (1 / 300 : ℝ) * ε ^ (-(1 / 3 : ℝ)) ≤ S :=
    le_of_pow_le_pow_left₀ (by norm_num) hS0.le hcube
  dsimp [S] at hlin
  linarith

/-! ### Theorem 19: Query lower bound for nonuniform black-box hard-core proofs -/

/-- **Theorem 19 (Query lower bound for nonuniform black-box hard-core proofs)**:
There exist universal constants `β, c₁, c₂ > 0` such that for all sufficiently large `ℓ, ℓ'`
(`ℓ ≥ 48`, `ℓ' ≥ 15`), all `2^(-ℓ'/3) ≤ ε ≤ 1/2`, `t ≤ 2^(ℓ/3)`, and `ρ ≥ 2^(-ℓ/3)`, every
`q`-query `t`-bit-advice nonuniform black-box proof `(Con, Red)` for hard-core predicates of
hard-to-compute functions satisfies `q ≥ c₁ * ε^(-β) - c₂ * (t + ℓ)`. -/
theorem hardcore_bb_query_lower_bound :
    ∃ β c₁ c₂ : ℝ, 0 < β ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ℓ ℓ' q t : ℕ} (_hℓ : 48 ≤ ℓ) (_hℓ' : 15 ≤ ℓ') {ρ ε : ℝ}
        (_hε_lo : (2 : ℝ) ^ (-((ℓ' : ℝ) / 3)) ≤ ε) (_hε_hi : ε ≤ 1 / 2)
        (_ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3))
        (_hρ_lo : (2 : ℝ) ^ (-((ℓ : ℝ) / 3)) ≤ ρ)
        (P : NonuniformBBProof ℓ ℓ' q t),
        IsNonuniformBBProof ρ ε P →
        c₁ * ε ^ (-β) - c₂ * ((t : ℝ) + ℓ) ≤ q := by
  classical
  refine ⟨1 / 3, 1 / 300, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ℓ ℓ' q t hℓ hℓ' ρ ε hε_lo hε_hi ht_hi hρ_lo P hP
  rw [isNonuniformBBProof_iff] at hP
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hρ_lo
  -- `ρ ≤ 1` follows unconditionally by testing `P` on `h = P.con g`
  have hρ_le_one : ρ ≤ 1 := by
    let g0 : BitString ℓ → BitString ℓ := fun _ _ => false
    have h1 : (1 / 2 + ε : ℝ) ≤
        ((Finset.univ.filter fun y : BitString ℓ' => P.con g0 y = P.con g0 y).card : ℝ) /
          (2 : ℝ) ^ ℓ' := by
      have hcard : (Finset.univ.filter fun y : BitString ℓ' => P.con g0 y = P.con g0 y).card =
          2 ^ ℓ' := by
        simp [Fintype.card_bool]
      rw [hcard]
      push_cast
      rw [div_self (by positivity)]
      linarith
    obtain ⟨α, hα⟩ := hP g0 (P.con g0) (by convert h1)
    have hcard_le : ((Finset.univ.filter fun x : BitString ℓ =>
        (P.red x α).eval (P.con g0) = g0 x).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have hc : (Finset.univ.filter fun x : BitString ℓ =>
          (P.red x α).eval (P.con g0) = g0 x).card ≤ 2 ^ ℓ :=
        (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_bool])
      exact_mod_cast hc
    refine hα.trans ((div_le_one (by positivity)).2 ?_)
    convert hcard_le
  -- Large-`ε` regime (`1/100 < ε`): `(1/300) * ε^(-1/3) ≤ 1 ≤ t + ℓ`
  by_cases hε_big : 1 / 100 < ε
  · have hcube_lt : ε ^ (-(1 / 3 : ℝ)) < 5 := by
      have h3 : (ε ^ (-(1 / 3 : ℝ))) ^ 3 < 5 ^ 3 := by
        rw [← Real.rpow_natCast (ε ^ (-(1 / 3 : ℝ))) 3,
          ← Real.rpow_mul hε_pos.le]
        norm_num
        rw [Real.rpow_neg_one, inv_lt_comm₀ hε_pos (by norm_num)]
        linarith
      by_contra! hge
      have h3' : 5 ^ 3 ≤ (ε ^ (-(1 / 3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hℓ48 : (48 : ℝ) ≤ (t : ℝ) + ℓ := by
      have hℓR : (48 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith [show (0 : ℝ) ≤ t from by positivity]
    have hq0 : (0 : ℝ) ≤ q := by positivity
    linarith
  · push Not at hε_big
    let N : ℕ := 2 ^ ℓ'
    have hN_card : Fintype.card (BitString ℓ') = N := by
      simp [N, Fintype.card_bool]
    let e : BitString ℓ' ≃ Fin N := Fintype.equivFinOfCardEq (by simp [hN_card])
    let toVec (f : BitString ℓ' → Bool) : BitString N := fun i => f (e.symm i)
    let ofVec (v : BitString N) : BitString ℓ' → Bool := fun y => v (e y)
    have ofVec_toVec (f : BitString ℓ' → Bool) : ofVec (toVec f) = f := by
      funext y; simp [ofVec, toVec]
    have toVec_ofVec (v : BitString N) : toVec (ofVec v) = v := by
      funext i; simp [ofVec, toVec]
    have hev_vec (g : BitString ℓ → BitString ℓ) (z : BitString N) :
        ofVec (toVec (P.con g) + z) = fun y => P.con g y ^^ z (e y) := by
      funext y; simp [ofVec, toVec, Pi.add_apply, Bool.add_eq_xor]
    let γ : ℝ := 2 * ε
    have hγ0 : 0 < γ := by dsimp [γ]; positivity
    have hγ1 : γ ≤ 1 / 50 := by dsimp [γ]; linarith
    let qI : I := ⟨1 / 2 - γ, by linarith, by linarith⟩
    let qHalf : I := ⟨1 / 2, by norm_num⟩
    let m : ℕ := t + 10
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    let B : ℕ := Nat.ceil (Real.log (2 * m) / ρ) + 1
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    let M : ℕ := 2 ^ t
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    let eT : Fin M ≃ BitString t := (Fintype.equivFinOfCardEq (by
      simp [M, Fintype.card_bool])).symm
    let XSpace := Fin m → Fin B → BitString ℓ
    let GSpace := BitString ℓ → BitString ℓ
    let dnfs (g : GSpace) (x : XSpace) (a : Fin M) (u : Fin m) : DNF (Fin N) :=
      (List.ofFn fun v : Fin B =>
        (redCheckTree e (toVec (P.con g)) (g (x u v)) (P.red (x u v) (eT a))).toDNF).flatten
    let distFn (g : GSpace) (x : XSpace) (z : BitString N) : Bool :=
      decide (∃ a : Fin M, ∀ u : Fin m, DNF.eval z (dnfs g x a u) = true)
    have hdnfs_iff (g : GSpace) (x : XSpace) (a : Fin M) (u : Fin m) (z : BitString N) :
        DNF.eval z (dnfs g x a u) = true ↔
          ∃ v : Fin B, (P.red (x u v) (eT a)).eval (ofVec (toVec (P.con g) + z)) = g (x u v) := by
      rw [DNF.eval_eq_true_iff]
      simp only [dnfs, List.mem_flatten, List.mem_ofFn]
      constructor
      · rintro ⟨term, ⟨_, ⟨v, rfl⟩, hterm⟩, htz⟩
        refine ⟨v, ?_⟩
        have hev : (redCheckTree e (toVec (P.con g)) (g (x u v))
            (P.red (x u v) (eT a))).eval z = true := by
          rw [← DecisionTree.eval_toDNF, DNF.eval_eq_true_iff]
          exact ⟨term, hterm, htz⟩
        rw [eval_redCheckTree, decide_eq_true_eq] at hev
        rw [hev_vec]
        simpa [toVec] using hev
      · rintro ⟨v, hv⟩
        have hev : DNF.eval z (redCheckTree e (toVec (P.con g)) (g (x u v))
            (P.red (x u v) (eT a))).toDNF = true := by
          rw [DecisionTree.eval_toDNF, eval_redCheckTree, decide_eq_true_eq]
          rw [hev_vec] at hv
          simpa [toVec] using hv
        obtain ⟨term, hterm, htz⟩ := (DNF.eval_eq_true_iff _ _).1 hev
        exact ⟨term, ⟨_, ⟨v, rfl⟩, hterm⟩, htz⟩
    have hdnfs_width (g : GSpace) (x : XSpace) (a : Fin M) (u : Fin m) (term)
        (hterm : term ∈ dnfs g x a u) :
        term.length ≤ q ∧ (term.map Prod.fst).Nodup := by
      obtain ⟨_, hl, ht'⟩ := List.mem_flatten.1 hterm
      obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
      refine ⟨(DecisionTree.length_le_depth_of_mem_toDNF ht').trans ?_,
        DecisionTree.nodup_of_mem_toDNF ht'⟩
      rw [depth_redCheckTree]
      exact P.depth_le _ _
    -- Tail bound under `BSC_{1/2 - 2ε}^N`
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN_eps_sq : (32 : ℝ) ≤ N * ε ^ 2 := by
      have h2l3 : (2 : ℝ) ^ (-((ℓ' : ℝ) / 3)) ≤ ε := hε_lo
      have hsq : (2 : ℝ) ^ (-2 * ((ℓ' : ℝ) / 3)) ≤ ε ^ 2 := by
        calc (2 : ℝ) ^ (-2 * ((ℓ' : ℝ) / 3))
            = ((2 : ℝ) ^ (-((ℓ' : ℝ) / 3))) ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
          _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) h2l3 2
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (ℓ' : ℝ) := by
        dsimp [N]; push_cast; exact (Real.rpow_natCast 2 ℓ').symm
      have hmul : (2 : ℝ) ^ ((ℓ' : ℝ) / 3) ≤ N * ε ^ 2 := by
        calc (2 : ℝ) ^ ((ℓ' : ℝ) / 3)
            = (2 : ℝ) ^ (ℓ' : ℝ) * (2 : ℝ) ^ (-2 * ((ℓ' : ℝ) / 3)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1; ring
          _ = N * (2 : ℝ) ^ (-2 * ((ℓ' : ℝ) / 3)) := by rw [hN_rpow]
          _ ≤ N * ε ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h5 : (5 : ℝ) ≤ (ℓ' : ℝ) / 3 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : 15 ≤ ℓ')
      have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ ((ℓ' : ℝ) / 3) := by
        calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((ℓ' : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h5
      exact h32.trans hmul
    have htail : ((bscNoisePMF N qI).toOuterMeasure
        {z : BitString N | 1 / 2 - ε < (BitString.weight z : ℝ) / N}).toReal ≤ 1 / 100 := by
      let rMax : ℕ := Nat.floor ((1 / 2 - ε) * N)
      have hsub : {z : BitString N | 1 / 2 - ε < (BitString.weight z : ℝ) / N} ⊆
          {z : BitString N | rMax < BitString.weight z} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        rw [lt_div_iff₀ hN_pos] at hz
        by_contra! hle
        have hleR : (BitString.weight z : ℝ) ≤ rMax := by exact_mod_cast hle
        have hfl : (rMax : ℝ) ≤ (1 / 2 - ε) * N := Nat.floor_le (by positivity)
        linarith
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
      have hr1 : (Fintype.card (Fin N) : ℝ) * (qI : ℝ) ≤ (rMax : ℝ) + 1 := by
        rw [Fintype.card_fin]
        have hlt : (1 / 2 - ε) * N < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
        have hqI_le : (qI : ℝ) ≤ 1 / 2 - ε := by dsimp [qI, γ]; linarith
        nlinarith [hN_pos.le]
      have hhoeff := Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal_le
        (ι := Fin N) qI hr1
      rw [bscNoisePMF_eq]
      refine hhoeff.trans ?_
      rw [Fintype.card_fin]
      have hgap_ge : ε * N ≤ (rMax : ℝ) + 1 - N * (qI : ℝ) := by
        have hlt : (1 / 2 - ε) * N < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [qI, γ]
        linarith
      have hexp_arg : -2 * ((rMax : ℝ) + 1 - N * (qI : ℝ)) ^ 2 / N ≤ -64 := by
        have h1 : (ε * N) ^ 2 ≤ ((rMax : ℝ) + 1 - N * (qI : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgap_ge 2
        have h2 : 2 * (N * ε ^ 2) ≤ 2 * ((rMax : ℝ) + 1 - N * (qI : ℝ)) ^ 2 / N := by
          rw [le_div_iff₀ hN_pos]
          nlinarith
        have h3 : (64 : ℝ) ≤ 2 * ((rMax : ℝ) + 1 - N * (qI : ℝ)) ^ 2 / N := by linarith
        rw [neg_mul, neg_div]
        linarith
      have h_exp9 : Real.exp (-64) ≤ 1 / 100 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow9 : (512 : ℝ) ≤ (Real.exp 1) ^ 9 := by
          calc (512 : ℝ) = 2 ^ 9 := by norm_num
            _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) hexp1 9
        have h9' : (Real.exp 1) ^ 9 ≤ Real.exp 9 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h9 : Real.exp (-9) ≤ 1 / 512 := by
          calc Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg 9
            _ ≤ ((Real.exp 1) ^ 9)⁻¹ := inv_anti₀ (by positivity) h9'
            _ ≤ 512⁻¹ := inv_anti₀ (by norm_num) hpow9
            _ = 1 / 512 := by norm_num
        exact (Real.exp_le_exp.2 (by norm_num : (-64 : ℝ) ≤ -9)).trans (h9.trans (by norm_num))
      exact (Real.exp_le_exp.2 hexp_arg).trans h_exp9
    -- Acceptance probability for fixed `(g, x)` under `p`
    let accQ (p : I) (g : GSpace) (x : XSpace) : ℝ :=
      ((bscNoisePMF N p).toOuterMeasure {z | distFn g x z = true}).toReal
    -- YES case: for every `g` and good `z`, `Pr_x[distFn g x z = true] ≥ 1/2`
    have hyes_good (g : GSpace) (z : BitString N)
        (hz : (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε) :
        (1 / 2 : ℝ) ≤ ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          (if distFn g x z = true then 1 else 0) := by
      let h : BitString ℓ' → Bool := ofVec (toVec (P.con g) + z)
      have hagree : (1 / 2 + ε : ℝ) ≤
          ((Finset.univ.filter fun y : BitString ℓ' => h y = P.con g y).card : ℝ) /
            (2 : ℝ) ^ ℓ' := by
        have hiff : ∀ y : BitString ℓ', (h y = P.con g y) ↔ z (e y) = false := by
          intro y
          have hy : h y = (P.con g y ^^ z (e y)) := by
            simp only [h, hev_vec]
          rw [hy]
          cases P.con g y <;> cases z (e y) <;> simp
        have hcard_eq : (Finset.univ.filter fun y : BitString ℓ' => h y = P.con g y).card =
            N - BitString.weight z := by
          have h1 : (Finset.univ.filter fun y : BitString ℓ' => h y = P.con g y).card =
              (Finset.univ.filter fun i : Fin N => z i = false).card := by
            refine Finset.card_bij (fun y _ => e y) (fun y hy => ?_)
              (fun y₁ _ y₂ _ h12 => e.injective h12) (fun i hi => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact (hiff y).1 hy
            · refine ⟨e.symm i, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact (hiff (e.symm i)).2 (by simpa using hi)
          have hwt : BitString.weight z + (Finset.univ.filter fun i : Fin N => z i = false).card =
              N := by
            have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
              fun i => z i = true
            have hwt_eq : BitString.weight z = (Finset.univ.filter fun i : Fin N => z i =
              true).card := by
              simp [BitString.weight]
            have hf_eq : (Finset.univ.filter fun i : Fin N => ¬z i = true) =
                Finset.univ.filter fun i : Fin N => z i = false := by
              ext i; simp
            rw [← hwt_eq, hf_eq, Finset.card_univ, Fintype.card_fin] at hsp
            exact hsp
          omega
        have hwt_le_N : BitString.weight z ≤ N := by
          have := Cslib.BitString.weight_le_length z
          simpa [N] using this
        rw [hcard_eq, Nat.cast_sub hwt_le_N]
        have hN_pow : ((N : ℝ)) = (2 : ℝ) ^ ℓ' := by dsimp [N]; norm_cast
        rw [← hN_pow]
        rw [le_div_iff₀ hN_pos]
        rw [div_le_iff₀ hN_pos] at hz
        linarith
      obtain ⟨α, hα⟩ := hP g h (by convert hagree)
      let failU (xu : Fin B → BitString ℓ) : Prop :=
        ∀ v : Fin B, (P.red (xu v) α).eval h ≠ g (xu v)
      have hfail_single : (∑ y : BitString ℓ,
          if (P.red y α).eval h ≠ g y then ((PMF.uniformOfFintype (BitString ℓ)) y).toReal else 0) ≤
          1 - ρ := by
        have hsp : (Finset.univ.filter fun y : BitString ℓ => (P.red y α).eval h = g y).card +
            (Finset.univ.filter fun y : BitString ℓ => (P.red y α).eval h ≠ g y).card =
            2 ^ ℓ := by
          simpa [Fintype.card_bool] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString ℓ)))
              fun y => (P.red y α).eval h = g y
        have hhit_ge : ρ * (2 : ℝ) ^ ℓ ≤
            ((Finset.univ.filter fun y : BitString ℓ => (P.red y α).eval h = g y).card : ℝ) :=
          (le_div_iff₀ (by positivity)).1 (by convert hα)
        have hspR : ((Finset.univ.filter fun y : BitString ℓ =>
              (P.red y α).eval h = g y).card : ℝ) +
            ((Finset.univ.filter fun y : BitString ℓ =>
              (P.red y α).eval h ≠ g y).card : ℝ) = (2 : ℝ) ^ ℓ := by
          exact_mod_cast hsp
        have hfail_card : ((Finset.univ.filter fun y : BitString ℓ =>
            (P.red y α).eval h ≠ g y).card : ℝ) ≤ (1 - ρ) * (2 : ℝ) ^ ℓ := by linarith
        have hsum_eq : (∑ y : BitString ℓ,
            if (P.red y α).eval h ≠
              g y then ((PMF.uniformOfFintype (BitString ℓ)) y).toReal else 0) =
            ((Finset.univ.filter fun y : BitString ℓ =>
              (P.red y α).eval h ≠ g y).card : ℝ) / (2 : ℝ) ^ ℓ := by
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          norm_cast
        rw [hsum_eq, div_le_iff₀ (by positivity)]
        exact hfail_card
      have hfail_u : (∑ xu : Fin B → BitString ℓ,
          if failU xu then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0) ≤
          1 / (2 * (m : ℝ)) := by
        rw [uniform_forall_fin_prob (fun y => (P.red y α).eval h ≠ g y)]
        have hnonneg : 0 ≤ ∑ y : BitString ℓ,
            if (P.red y α).eval h ≠
              g y then ((PMF.uniformOfFintype (BitString ℓ)) y).toReal else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hpow : (∑ y : BitString ℓ,
            if (P.red y α).eval h ≠
              g y then ((PMF.uniformOfFintype (BitString ℓ)) y).toReal else 0) ^ B ≤
            (1 - ρ) ^ B := pow_le_pow_left₀ hnonneg hfail_single B
        have hexp1 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
        have hpow_exp : (1 - ρ) ^ B ≤ Real.exp (-ρ * B) := by
          calc (1 - ρ) ^ B ≤ (Real.exp (-ρ)) ^ B := pow_le_pow_left₀ (by linarith) hexp1 B
            _ = Real.exp ((B : ℝ) * (-ρ)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-ρ * B) := by ring_nf
        have hB_ge : Real.log (2 * (m : ℝ)) / ρ ≤ B := by
          dsimp [B]
          exact (Nat.le_ceil _).trans (by push_cast; linarith)
        have hlog_le : Real.log (2 * (m : ℝ)) ≤ ρ * B := by
          have := (div_le_iff₀ hρ_pos).1 hB_ge
          linarith
        have hexp_bound : Real.exp (-ρ * B) ≤ 1 / (2 * (m : ℝ)) := by
          calc Real.exp (-ρ * B) ≤ Real.exp (-Real.log (2 * (m : ℝ))) :=
                Real.exp_le_exp.2 (by linarith)
            _ = (2 * (m : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = 1 / (2 * (m : ℝ)) := (one_div _).symm
        exact hpow.trans (hpow_exp.trans hexp_bound)
      -- Now fail of `∀ u, ∃ v` is union over `u : Fin m` of `failU (x u)`
      let failAll (x : XSpace) : Prop := ∃ u : Fin m, failU (x u)
      have hfail_all : (∑ x : XSpace,
        if failAll x then ((PMF.uniformOfFintype XSpace) x).toReal else 0) ≤
          1 / 2 := by
        have hle_sum : (∑ x : XSpace,
          if failAll x then ((PMF.uniformOfFintype XSpace) x).toReal else 0) ≤
            ∑ u : Fin m, ∑ x : XSpace,
              if failU (x u) then ((PMF.uniformOfFintype XSpace) x).toReal else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : failAll x
          · obtain ⟨u₀, hu₀⟩ := hx
            simp only [failAll]
            have hxu : ∃ u, failU (x u) := ⟨u₀, hu₀⟩
            simp only [hxu, ↓reduceIte]
            exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ u₀)).trans_eq' (by simp [hu₀])
          · simp only [hx, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hcoord_u (u : Fin m) :
            (∑ x : XSpace, if failU (x u) then ((PMF.uniformOfFintype XSpace) x).toReal else 0) =
            ∑ xu : Fin B → BitString ℓ,
              if failU xu then ((PMF.uniformOfFintype (Fin B → BitString ℓ)) xu).toReal else 0 := by
          -- Split `Fin m → α` into `(u, Fin m \ {u})` or use `Fintype.prod_sum`
          let w : ℝ := (Fintype.card (Fin B → BitString ℓ) : ℝ)⁻¹
          have hcardX : ((Fintype.card XSpace : ℝ)⁻¹) = ∏ _u : Fin m, w := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            push_cast [w]
            rw [← inv_pow]
          have htermX (x : XSpace) :
              (if failU (x u) then ((PMF.uniformOfFintype XSpace) x).toReal else 0) =
              ∏ u' : Fin m, if u' = u then (if failU (x u') then w else 0) else w := by
            rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX]
            by_cases hfu : failU (x u)
            · simp only [hfu, ↓reduceIte]
              refine Finset.prod_congr rfl fun u' _ => by
                split_ifs with hu' <;> simp_all
            · simp only [hfu, ↓reduceIte]
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hfu])
          simp_rw [htermX]
          rw [← Fintype.prod_sum (fun u' xu => if u' = u then (if failU xu then w else 0) else w)]
          have hw_sum : ∑ xu : Fin B → BitString ℓ, w = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_inv_cancel₀ (by positivity)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
          have hrest : (∏ u' ∈ Finset.univ.erase u,
              ∑ xu : Fin B → BitString ℓ,
                if u' = u then (if failU xu then w else 0) else w) = 1 := by
            refine Finset.prod_eq_one fun u' hv' => ?_
            have hne : u' ≠ u := Finset.ne_of_mem_erase hv'
            simpa [hne] using hw_sum
          rw [hrest, mul_one]
          refine Finset.sum_congr rfl fun xu _ => ?_
          simp [PMF.uniformOfFintype_apply, w]
        refine hle_sum.trans ?_
        calc (∑ u : Fin m, ∑ x : XSpace,
                if failU (x u) then ((PMF.uniformOfFintype XSpace) x).toReal else 0)
            = ∑ _u : Fin m, ∑ xu : Fin B → BitString ℓ,
                if failU xu then ((PMF.uniformOfFintype (Fin B →
                  BitString ℓ)) xu).toReal else 0 := by
              refine Finset.sum_congr rfl fun u _ => hcoord_u u
          _ ≤ ∑ _u : Fin m, (1 / (2 * (m : ℝ))) := Finset.sum_le_sum fun _ _ => hfail_u
          _ = (m : ℝ) * (1 / (2 * (m : ℝ))) := by simp
          _ = 1 / 2 := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              field_simp
      have hsucc_sub : ∀ x : XSpace, ¬failAll x → distFn g x z = true := by
        intro x hx
        simp only [distFn, decide_eq_true_eq]
        refine ⟨eT.symm α, fun u => (hdnfs_iff g x (eT.symm α) u z).2 ?_⟩
        by_contra! hnone
        apply hx
        refine ⟨u, fun v => ?_⟩
        simpa [eT.apply_symm_apply] using hnone v
      have hsum1 : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          if failAll x then (1 : ℝ) else 0) +
          (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          if ¬failAll x then (1 : ℝ) else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
            (if failAll x then (1 : ℝ) else 0) +
            ((PMF.uniformOfFintype XSpace) x).toReal *
            (if ¬failAll x then (1 : ℝ) else 0) = ((PMF.uniformOfFintype XSpace) x).toReal := by
          intro x; split_ifs <;> ring
        simp_rw [hpt]
        exact Cslib.Probability.PMF.sum_toReal _
      have hfail_eq : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          if failAll x then (1 : ℝ) else 0) =
          ∑ x : XSpace, if failAll x then ((PMF.uniformOfFintype XSpace) x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      have hsucc_le : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
          if ¬failAll x then (1 : ℝ) else 0) ≤
          ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
            if distFn g x z = true then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases h1 : failAll x
        · simp only [h1, not_true_eq_false, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [h1, not_false_eq_true, ↓reduceIte, ite_eq_left (hsucc_sub x h1), le_rfl]
      linarith
    have hyes_avg : (99 / 200 : ℝ) ≤
        ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
          ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qI g x := by
      have hgood_wt : (99 / 100 : ℝ) ≤
          ∑ z : BitString N, if (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε
            then (bscNoisePMF N qI z).toReal else 0 := by
        have h1 : (∑ z : BitString N, if (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε
              then (bscNoisePMF N qI z).toReal else 0) +
            (∑ z : BitString N, if 1 / 2 - ε < (BitString.weight z : ℝ) / N
              then (bscNoisePMF N qI z).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ z : BitString N,
              (if (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε
                then (bscNoisePMF N qI z).toReal else 0) +
              (if 1 / 2 - ε < (BitString.weight z : ℝ) / N
                then (bscNoisePMF N qI z).toReal else 0) = (bscNoisePMF N qI z).toReal := by
            intro z
            rcases le_or_gt ((BitString.weight z : ℝ) / N) (1 / 2 - ε) with h | h
            · simp only [h, not_lt.2 h, ↓reduceIte, add_zero]
            · simp only [not_le.2 h, h, ↓reduceIte, zero_add]
          simp_rw [hpt]
          exact Cslib.Probability.PMF.sum_toReal _
        have htail' : (∑ z : BitString N,
            if 1 / 2 - ε < (BitString.weight z : ℝ) / N
            then (bscNoisePMF N qI z).toReal else 0) ≤ 1 / 100 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at htail
          refine le_trans (Finset.sum_le_sum fun z _ => ?_) htail
          simp only [Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        linarith
      have hfor_g (g : GSpace) :
          (99 / 200 : ℝ) ≤
            ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qI g x := by
        have hswap : (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qI g x) =
            ∑ z : BitString N, (bscNoisePMF N qI z).toReal *
              ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
                if distFn g x z = true then (1 : ℝ) else 0 := by
          have hrew (x : XSpace) : accQ qI g x =
              ∑ z : BitString N, (bscNoisePMF N qI z).toReal *
                if distFn g x z = true then (1 : ℝ) else 0 := by
            dsimp [accQ]
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Set.mem_ofPred_eq]
            by_cases h : distFn g x z = true <;> simp [h]
          simp_rw [hrew, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
        rw [hswap]
        calc (99 / 200 : ℝ) = (1 / 2 : ℝ) * (99 / 100) := by norm_num
          _ ≤ (1 / 2 : ℝ) * ∑ z : BitString N,
                if (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε
                then (bscNoisePMF N qI z).toReal else 0 := by gcongr
          _ = ∑ z : BitString N, (bscNoisePMF N qI z).toReal *
                if (BitString.weight z : ℝ) / N ≤ 1 / 2 - ε then (1 / 2 : ℝ) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          _ ≤ _ := by
              refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              split_ifs with hz
              · exact hyes_good g z hz
              · exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                  (by split_ifs <;> norm_num)
      calc (99 / 200 : ℝ) =
        ∑ _g : GSpace, ((PMF.uniformOfFintype GSpace) _g).toReal * (99 / 200 : ℝ) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (hfor_g g) ENNReal.toReal_nonneg
    -- NO case (`U_N`): `avg ≤ 1/100`
    have hno_avg :
        ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
          ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qHalf g x ≤ 1 / 100 := by
      have hswap_gh :
          (∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
            ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qHalf g x) =
          ∑ hvec : BitString N, ((PMF.uniformOfFintype (BitString N)) hvec).toReal *
            ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
              ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
                if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                  (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
                then (1 : ℝ) else 0 := by
        have hqH : bscNoisePMF N qHalf = PMF.uniformOfFintype (BitString N) :=
          bscNoisePMF_half_eq_uniform N
        have h1 : (∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
            ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * accQ qHalf g x) =
            ∑ g : GSpace, ∑ hvec : BitString N,
              ((PMF.uniformOfFintype (BitString N)) hvec).toReal *
                (((PMF.uniformOfFintype GSpace) g).toReal *
                  ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
                    if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                      (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
                    then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          have hrew (x : XSpace) : accQ qHalf g x = ∑ hvec : BitString N,
              ((PMF.uniformOfFintype (BitString N)) hvec).toReal *
                if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                  (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
                then (1 : ℝ) else 0 := by
            simp only [accQ, hqH, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
              Set.mem_ofPred_eq]
            refine Fintype.sum_equiv (Equiv.addLeft (toVec (P.con g))) _ _ fun z => ?_
            have h2' : distFn g x z = true ↔ ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                (P.red (x u v) (eT a)).eval (ofVec (toVec (P.con g) + z)) = g (x u v) := by
              simp only [distFn, decide_eq_true_eq]
              exact exists_congr fun a => forall_congr' fun u => hdnfs_iff g x a u z
            simp only [Equiv.coe_addLeft]
            by_cases hex : distFn g x z = true
            · have hex' := h2'.1 hex
              simp [PMF.uniformOfFintype_apply, hex, hex']
            · have hex' : ¬∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                  (P.red (x u v) (eT a)).eval (ofVec (toVec (P.con g) + z)) = g (x u v) :=
                fun h => hex (h2'.2 h)
              simp [PMF.uniformOfFintype_apply, hex, hex']
          simp_rw [hrew, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun hvec _ => ?_
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun hvec _ => ?_
        rw [← Finset.mul_sum]
      rw [hswap_gh]
      calc (∑ hvec : BitString N, ((PMF.uniformOfFintype (BitString N)) hvec).toReal *
              ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
                ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
                  if ∃ a : Fin M, ∀ u : Fin m, ∃ v : Fin B,
                    (P.red (x u v) (eT a)).eval (ofVec hvec) = g (x u v)
                  then (1 : ℝ) else 0)
          ≤ ∑ hvec : BitString N,
            ((PMF.uniformOfFintype (BitString N)) hvec).toReal * (1 / 100 : ℝ) :=
            Finset.sum_le_sum fun hvec _ => mul_le_mul_of_nonneg_left
              (hardcore_bb_no_fixed_h hℓ hρ_pos hρ_lo ht_hi rfl hm1 rfl rfl P ofVec eT hvec)
              ENNReal.toReal_nonneg
        _ = 1 / 100 := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    -- Average `(accQ qI - accQ qHalf)` over `(g, x)` to pick `(g*, x*)` with advantage ≥ `1/4`
    have hdiff_avg : (1 / 4 : ℝ) ≤
        ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
          ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
            (accQ qI g x - accQ qHalf g x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hexists : ∃ (g : GSpace) (x : XSpace), (1 / 4 : ℝ) ≤ accQ qI g x - accQ qHalf g x := by
      by_contra! hlt
      have hlt_sum : (∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal *
            ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
              (accQ qI g x - accQ qHalf g x)) < 1 / 4 := by
        let g0 : GSpace := fun _ _ => false
        let x0 : XSpace := fun _ _ _ => false
        have hg0 : 0 < ((PMF.uniformOfFintype GSpace) g0).toReal := by
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; positivity
        have hx0 : 0 < ((PMF.uniformOfFintype XSpace) x0).toReal := by
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; positivity
        have hlt_g (g : GSpace) :
            (∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal *
              (accQ qI g x - accQ qHalf g x)) < 1 / 4 := by
          calc _ < ∑ x : XSpace, ((PMF.uniformOfFintype XSpace) x).toReal * (1 / 4 : ℝ) :=
                Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hlt g x).le
                  ENNReal.toReal_nonneg)
                  ⟨x0, Finset.mem_univ x0, mul_lt_mul_of_pos_left (hlt g x0) hx0⟩
            _ = 1 / 4 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        calc _ < ∑ g : GSpace, ((PMF.uniformOfFintype GSpace) g).toReal * (1 / 4 : ℝ) :=
              Finset.sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left (hlt_g g).le
                ENNReal.toReal_nonneg)
                ⟨g0, Finset.mem_univ g0, mul_lt_mul_of_pos_left (hlt_g g0) hg0⟩
          _ = 1 / 4 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      linarith
    obtain ⟨g, x, hgx⟩ := hexists
    have hadv : (1 / 4 : ℝ) ≤
        |((bscNoisePMF N qI).toOuterMeasure {z | distFn g x z = true}).toReal -
          ((bscNoisePMF N qHalf).toOuterMeasure {z | distFn g x z = true}).toReal| :=
      hgx.trans (le_abs_self _)
    have hcoin := coinProblem_or_and_dnf_le hM1 hm1 (distFn g x) (dnfs g x)
      (fun a u term ht => hdnfs_width g x a u term ht) (fun z => rfl) hγ0 (by linarith) hadv
    have hres := hardcore_bb_coin_algebra hℓ hε_pos rfl rfl rfl hcoin
    linarith

/-! ### Informal Theorem 9: Black-box impossibility for hard-core predicates -/

/-- **Informal Theorem 9 (Black-box circuit-size impossibility for hard-core predicates)**:
For the universal constants `β, c₁, c₂ > 0` from Theorem 19, any nonuniform black-box proof
yielding target circuit hardness `s ≥ q + t` forces `c₁ * ε^(-β) - c₂ * ℓ ≤ (c₂ + 1) * s`,
ruling out negligible distinguishing advantage `ε = s^(-ω(1))` even for subexponential
hardness `s = 2^{o(ℓ)}`. -/
theorem hardcore_bb_size_impossibility :
    ∃ β c₁ c₂ : ℝ, 0 < β ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ℓ ℓ' q t s : ℕ} (_hℓ : 48 ≤ ℓ) (_hℓ' : 15 ≤ ℓ') {ρ ε : ℝ}
        (_hε_lo : (2 : ℝ) ^ (-((ℓ' : ℝ) / 3)) ≤ ε) (_hε_hi : ε ≤ 1 / 2)
        (_ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3))
        (_hρ_lo : (2 : ℝ) ^ (-((ℓ : ℝ) / 3)) ≤ ρ)
        (P : NonuniformBBProof ℓ ℓ' q t),
        IsNonuniformBBProof ρ ε P →
        q + t ≤ s →
        c₁ * ε ^ (-β) - c₂ * ℓ ≤ (c₂ + 1) * s := by
  obtain ⟨β, c₁, c₂, hβ, hc₁, hc₂, hthm19⟩ := hardcore_bb_query_lower_bound
  refine ⟨β, c₁, c₂, hβ, hc₁, hc₂, ?_⟩
  intro ℓ ℓ' q t s hℓ hℓ' ρ ε hε_lo hε_hi ht_hi hρ_lo P hP hsqt
  have hlb := hthm19 hℓ hℓ' hε_lo hε_hi ht_hi hρ_lo P hP
  have hsqtR : (q : ℝ) + t ≤ s := by exact_mod_cast hsqt
  have htR : (t : ℝ) ≤ s := by linarith [show (0 : ℝ) ≤ q from by positivity]
  nlinarith

end Papers.lipics_itcs_2021_33
