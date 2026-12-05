module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2106_14816.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximation Algorithm for General 2-Value Instances (Section 6, Theorem 11)

Formalizes Section 6 of arXiv:2106.14816 (`main.tex:826-881`):
- The rounding approximation factor `approxFactor p = max (⌊p⌋ / p) (p / ⌈p⌉)` and its sharp
  bounds `1 / √2 ≤ approxFactor p ≤ 1` for all real `p > 1` (noting that `main.tex:107, 828`
  contains a minor typographical slip writing `≥ √2` for `≥ 1 / √2`).
- Algorithm 3 (`ApproximationTwoValueMaxNSW`, `main.tex:831-848`) for arbitrary real `p > 1`.
- Multi-tape Turing-machine polynomial-time implementation `approxTwoValueMaxNSWList` for rational
  2-value instances `(n, m, p, heavy)` with `p : ℚ`, `1 < p`.
- **Theorem 11** (`\label{APXResult}`, `main.tex:850-852`).
- Concrete non-degenerate joint non-vacuity witnesses for both Theorem 10 and Theorem 11.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### Approximation Factor Bounds -/

section ApproxFactor

/-- The rounding approximation ratio `max (⌊p⌋ / p) (p / ⌈p⌉)` of Section 6 (`main.tex:828`). -/
noncomputable def approxFactor (p : ℝ) : ℝ :=
  max ((⌊p⌋ : ℝ) / p) (p / (⌈p⌉ : ℝ))

theorem approxFactor_eq (p : ℝ) :
    approxFactor p = max ((⌊p⌋ : ℝ) / p) (p / (⌈p⌉ : ℝ)) := by
  rfl

theorem approxFactor_le_one {p : ℝ} (hp : 1 < p) : approxFactor p ≤ 1 := by
  rw [approxFactor_eq]
  have hp0 : 0 < p := by linarith
  have hceil_pos : (0 : ℝ) < (⌈p⌉ : ℝ) := lt_of_lt_of_le hp0 (Int.le_ceil p)
  exact max_le ((div_le_one hp0).2 (Int.floor_le p)) ((div_le_one hceil_pos).2 (Int.le_ceil p))

theorem approxFactor_pos {p : ℝ} (hp : 1 < p) : 0 < approxFactor p := by
  rw [approxFactor_eq]
  have hp0 : 0 < p := by linarith
  have hfl : (1 : ℝ) ≤ (⌊p⌋ : ℝ) := by
    have : (1 : ℤ) ≤ ⌊p⌋ := Int.le_floor.2 (by exact_mod_cast hp.le)
    exact_mod_cast this
  exact lt_of_lt_of_le (div_pos (by linarith) hp0) (le_max_left _ _)

/-- Sharp universal lower bound: for every real `p > 1`, `1 / √2 ≤ max (⌊p⌋ / p) (p / ⌈p⌉)`. -/
theorem one_div_sqrt_two_le_approxFactor {p : ℝ} (hp : 1 < p) :
    1 / Real.sqrt 2 ≤ approxFactor p := by
  rw [approxFactor_eq]
  have hp0 : 0 < p := by linarith
  have hfl_ge1 : (1 : ℝ) ≤ (⌊p⌋ : ℝ) := by
    have : (1 : ℤ) ≤ ⌊p⌋ := Int.le_floor.2 (by exact_mod_cast hp.le)
    exact_mod_cast this
  have hfl_le : (⌊p⌋ : ℝ) ≤ p := Int.floor_le p
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rcases eq_or_lt_of_le hfl_le with hEq | hlt
  · have hdiv1 : (⌊p⌋ : ℝ) / p = 1 := by rw [hEq, div_self hp0.ne']
    have hinv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hsqrt_pos).2 h1_le_sqrt
    exact hinv.trans (hdiv1 ▸ le_max_left _ _)
  · have hceil_eq : ⌈p⌉ = ⌊p⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · push_cast; linarith
      · push_cast; exact (Int.lt_floor_add_one p).le
    have hceil_cast : (⌈p⌉ : ℝ) = (⌊p⌋ : ℝ) + 1 := by rw [hceil_eq]; push_cast; rfl
    set a := (⌊p⌋ : ℝ) / p
    set b := p / (⌈p⌉ : ℝ)
    set M := max a b
    have hM_nn : 0 ≤ M := le_trans (div_nonneg (by linarith) hp0.le) (le_max_left a b)
    have hab : a * b = (⌊p⌋ : ℝ) / ((⌊p⌋ : ℝ) + 1) := by
      dsimp only [a, b]
      rw [hceil_cast]
      field_simp [hp0.ne']
    have hhalf : (1 / 2 : ℝ) ≤ a * b := by
      rw [hab, le_div_iff₀ (by linarith)]
      linarith
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ M ^ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h2 : a * b ≤ M * M :=
        mul_le_mul (le_max_left a b) (le_max_right a b)
          (div_nonneg hp0.le (by rw [hceil_cast]; linarith)) hM_nn
      rw [h1, sq]; exact hhalf.trans h2
    have hdiff : 0 ≤ (M - 1 / Real.sqrt 2) * (M + 1 / Real.sqrt 2) := by nlinarith
    have hsum_pos : 0 < M + 1 / Real.sqrt 2 := by positivity
    nlinarith

/-- Witness showing `max (⌊p⌋ / p) (p / ⌈p⌉) < √2` for all `p > 1` (confirming that
`main.tex:107, 828` writes `≥ √2` as a reciprocal typo for `≥ 1 / √2`). -/
theorem approxFactor_lt_sqrt_two {p : ℝ} (hp : 1 < p) : approxFactor p < Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (approxFactor_le_one hp).trans_lt h1

end ApproxFactor

/-! ### Valuation Scaling and Real-Valued Algorithm 3 -/

section RealApproximation

variable {n m : ℕ}

/-- Monotonicity and scaling of real geometric-mean Nash social welfare under pointwise weight
bounds `c * W₁.weight i g ≤ W₂.weight i g`. -/
theorem mul_nashSocialWelfare_le_of_mul_weight_le (hn : 0 < n)
    {W₁ W₂ : AdditiveValuation n m ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ (i : Fin n) (g : Fin m), c * W₁.weight i g ≤ W₂.weight i g)
    (A : BundleAllocation n m) :
    c * nashSocialWelfare W₁ A ≤ nashSocialWelfare W₂ A := by
  have hbundle : ∀ i : Fin n, c * W₁.bundleVal i (A.bundle i) ≤ W₂.bundleVal i (A.bundle i) := by
    intro i
    rw [AdditiveValuation.bundleVal, AdditiveValuation.bundleVal, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hscale i g
  have hprod : c ^ n * (∏ i : Fin n, W₁.bundleVal i (A.bundle i)) ≤
      ∏ i : Fin n, W₂.bundleVal i (A.bundle i) := by
    have hmul : c ^ n * (∏ i : Fin n, W₁.bundleVal i (A.bundle i)) =
        ∏ i : Fin n, (c * W₁.bundleVal i (A.bundle i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hmul]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg hc (W₁.bundleVal_nonneg i _))
      (fun i _ => hbundle i)
  have hP1_nn : 0 ≤ ∏ i : Fin n, W₁.bundleVal i (A.bundle i) :=
    Finset.prod_nonneg fun i _ => W₁.bundleVal_nonneg i _
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
  have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc n) hP1_nn) hprod
    (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  rw [Real.mul_rpow (pow_nonneg hc n) hP1_nn, ← Real.rpow_natCast c n,
    ← Real.rpow_mul hc, mul_inv_cancel₀ hnR, Real.rpow_one] at hrpow
  rw [nashSocialWelfare_eq, nashSocialWelfare_eq]
  exact hrpow

/-- Integer rounded heavy parameter chosen by Algorithm 3 (`main.tex:837-843`). -/
noncomputable def roundedParam (p : ℝ) : ℕ :=
  @ite _ (p / (⌈p⌉ : ℝ) ≤ (⌊p⌋ : ℝ) / p) (Classical.propDecidable _)
    (Int.toNat ⌊p⌋) (Int.toNat ⌈p⌉)

/-- Rounded integral valuation `u'` constructed by Algorithm 3 (`main.tex:839-844`). -/
noncomputable def roundedValuation (W : AdditiveValuation n m ℝ) (p : ℝ) :
    AdditiveValuation n m ℤ where
  weight i g := @ite _ (W.weight i g = p) (Classical.propDecidable _) (roundedParam p : ℤ) 1
  weight_nonneg i g := by
    classical
    split_ifs <;> omega

/-- **Algorithm 3 (`ApproximationTwoValueMaxNSW`, `main.tex:831-848`)** for arbitrary real `p > 1`:
rounds `p` to `⌊p⌋` or `⌈p⌉` according to which maximizes `{⌊p⌋ / p, p / ⌈p⌉}` and runs
Algorithm 2 (`twoValueMaxNSW`). -/
noncomputable def approxTwoValueMaxNSW (W : AdditiveValuation n m ℝ) (p : ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  twoValueMaxNSW (roundedValuation W p) (roundedParam p : ℤ) hn

/-- Core rounding approximation argument (Section 6, `main.tex:854-881`): given ANY allocation `APX`
maximizing NSW for an integral 2-value valuation `W'` obtained by rounding `p > 1` to
`q ∈ {⌊p⌋, ⌈p⌉}` according to `p / ⌈p⌉ ≤ ⌊p⌋ / p`, `APX` achieves an `approxFactor p`-approximation
for `W`. -/
theorem nashSocialWelfare_rounding_ratio {W : AdditiveValuation n m ℝ} {p : ℝ}
    (h2v : IsTwoValueValuation W p) (hp : 1 < p) (hn : 0 < n)
    {W' : AdditiveValuation n m ℤ} {q : ℕ}
    (hq : (q : ℝ) = if p / (⌈p⌉ : ℝ) ≤ (⌊p⌋ : ℝ) / p then (⌊p⌋ : ℝ) else (⌈p⌉ : ℝ))
    (hW' : ∀ (i : Fin n) (g : Fin m),
      ((W'.weight i g : ℤ) : ℝ) = if W.weight i g = p then (q : ℝ) else 1)
    {APX : BundleAllocation n m} (hAPX : W'.IsMaxNashWelfare APX)
    {OPT : BundleAllocation n m} (hOPT : OPT.IsComplete) :
    approxFactor p * nashSocialWelfare W OPT ≤ nashSocialWelfare W APX := by
  have hp0 : 0 < p := by linarith
  have hfl_ge1 : (1 : ℝ) ≤ (⌊p⌋ : ℝ) := by
    have : (1 : ℤ) ≤ ⌊p⌋ := Int.le_floor.2 (by exact_mod_cast hp.le)
    exact_mod_cast this
  have hfl_le : (⌊p⌋ : ℝ) ≤ p := Int.floor_le p
  have hle_ce : p ≤ (⌈p⌉ : ℝ) := Int.le_ceil p
  have hce_pos : (0 : ℝ) < (⌈p⌉ : ℝ) := lt_of_lt_of_le hp0 hle_ce
  have hoptR : nashSocialWelfare (toRealValuation W') OPT ≤
      nashSocialWelfare (toRealValuation W') APX :=
    nashSocialWelfare_le_of_isMaxNashWelfare hn (isMaxNashWelfare_toReal_iff.2 hAPX) hOPT
  rw [approxFactor_eq]
  by_cases hcase : p / (⌈p⌉ : ℝ) ≤ (⌊p⌋ : ℝ) / p
  · have hq_eq : (q : ℝ) = (⌊p⌋ : ℝ) := by rw [hq, ite_eq_left hcase]
    rw [max_eq_left hcase]
    have h1 : ((⌊p⌋ : ℝ) / p) * nashSocialWelfare W OPT ≤
        nashSocialWelfare (toRealValuation W') OPT := by
      refine mul_nashSocialWelfare_le_of_mul_weight_le hn (div_nonneg (by linarith) hp0.le)
        (fun i g => ?_) OPT
      rw [toRealValuation_weight, hW' i g, hq_eq]
      rcases isTwoValueValuation_iff.1 h2v i g with hw1 | hwp
      · rw [hw1, ite_eq_right (by linarith), mul_one]
        exact (div_le_one hp0).2 hfl_le
      · rw [hwp, ite_eq_left rfl, div_mul_cancel₀ _ hp0.ne']
    have h2 : nashSocialWelfare (toRealValuation W') APX ≤ nashSocialWelfare W APX := by
      have hle : ∀ i g, 1 * (toRealValuation W').weight i g ≤ W.weight i g := by
        intro i g
        rw [one_mul, toRealValuation_weight, hW' i g, hq_eq]
        rcases isTwoValueValuation_iff.1 h2v i g with hw1 | hwp
        · rw [hw1, ite_eq_right (by linarith)]
        · rw [hwp, ite_eq_left rfl]; exact hfl_le
      simpa only [one_mul] using
        mul_nashSocialWelfare_le_of_mul_weight_le hn zero_le_one hle APX
    exact (h1.trans hoptR).trans h2
  · have hq_eq : (q : ℝ) = (⌈p⌉ : ℝ) := by rw [hq, ite_eq_right hcase]
    rw [max_eq_right (le_of_not_ge hcase)]
    have h1 : nashSocialWelfare W OPT ≤ nashSocialWelfare (toRealValuation W') OPT := by
      have hle : ∀ i g, 1 * W.weight i g ≤ (toRealValuation W').weight i g := by
        intro i g
        rw [one_mul, toRealValuation_weight, hW' i g, hq_eq]
        rcases isTwoValueValuation_iff.1 h2v i g with hw1 | hwp
        · rw [hw1, ite_eq_right (by linarith)]
        · rw [hwp, ite_eq_left rfl]; exact hle_ce
      simpa only [one_mul] using
        mul_nashSocialWelfare_le_of_mul_weight_le hn zero_le_one hle OPT
    have h2 : (p / (⌈p⌉ : ℝ)) * nashSocialWelfare (toRealValuation W') APX ≤
        nashSocialWelfare W APX := by
      refine mul_nashSocialWelfare_le_of_mul_weight_le hn (div_nonneg hp0.le hce_pos.le)
        (fun i g => ?_) APX
      rw [toRealValuation_weight, hW' i g, hq_eq]
      rcases isTwoValueValuation_iff.1 h2v i g with hw1 | hwp
      · rw [hw1, ite_eq_right (by linarith), mul_one]
        exact (div_le_one hce_pos).2 hle_ce
      · rw [hwp, ite_eq_left rfl, div_mul_cancel₀ _ hce_pos.ne']
    have hfac_nn : 0 ≤ p / (⌈p⌉ : ℝ) := div_nonneg hp0.le hce_pos.le
    exact (mul_le_mul_of_nonneg_left (h1.trans hoptR) hfac_nn).trans h2

theorem approxTwoValueMaxNSW_spec {W : AdditiveValuation n m ℝ} {p : ℝ}
    (h2v : IsTwoValueValuation W p) (hp : 1 < p) (hn : 0 < n) :
    (approxTwoValueMaxNSW W p hn).IsComplete ∧
      ∀ OPT : BundleAllocation n m, OPT.IsComplete →
        approxFactor p * nashSocialWelfare W OPT ≤
          nashSocialWelfare W (approxTwoValueMaxNSW W p hn) := by
  have hfl_ge1 : (1 : ℤ) ≤ ⌊p⌋ := Int.le_floor.2 (by exact_mod_cast hp.le)
  have hce_ge1 : (1 : ℤ) ≤ ⌈p⌉ := le_trans hfl_ge1 (Int.floor_le_ceil p)
  have hq_ge1 : (1 : ℤ) ≤ (roundedParam p : ℤ) := by
    unfold roundedParam
    split_ifs <;> omega
  have hq_real : (roundedParam p : ℝ) =
      if p / (⌈p⌉ : ℝ) ≤ (⌊p⌋ : ℝ) / p then (⌊p⌋ : ℝ) else (⌈p⌉ : ℝ) := by
    unfold roundedParam
    split_ifs with h
    · have : ((Int.toNat ⌊p⌋ : ℕ) : ℤ) = ⌊p⌋ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    · have : ((Int.toNat ⌈p⌉ : ℕ) : ℤ) = ⌈p⌉ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
  have h2v' : IsTwoValueValuation (roundedValuation W p) (roundedParam p : ℤ) := by
    rw [isTwoValueValuation_iff]; intro i g
    by_cases hw : W.weight i g = p
    · exact Or.inr (by simp [roundedValuation, hw])
    · exact Or.inl (by simp [roundedValuation, hw])
  have hopt' : (roundedValuation W p).IsMaxNashWelfare (approxTwoValueMaxNSW W p hn) :=
    twoValueMaxNSW_isMaxNashWelfare h2v' hq_ge1 hn
  refine ⟨hopt'.1, fun OPT hOPT =>
    nashSocialWelfare_rounding_ratio h2v hp hn hq_real (fun i g => ?_) hopt' hOPT⟩
  by_cases hw : W.weight i g = p
  · simp [roundedValuation, hw]
  · simp [roundedValuation, hw]

end RealApproximation

/-! ### Polynomial-Time Rational 2-Value Approximation (Theorem 11) -/

section RationalPolyTime

/-- Encoded input for a general rational 2-value NSW instance: `(n, m, p, heavy)` with `p : ℚ`. -/
abbrev RationalInstance := ℕ × ℕ × ℚ × List (List Bool)

/-- Multi-tape Turing-machine encoding for `RationalInstance`: `n, m` unary, `p` rational
(`encRat`), `heavy` as a framed Boolean incidence matrix. -/
abbrev encRationalInstance : RationalInstance ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encRat encHeavyMatrix))

/-- Well-formedness predicate for `RationalInstance`: at least one agent, `1 < p`, and `heavy` is
an `n × m` matrix. -/
def WellFormedRationalInstance (inst : RationalInstance) : Prop :=
  let (n, m, p, heavy) := inst
  0 < n ∧ (1 : ℚ) < p ∧ heavy.length = n ∧ ∀ row ∈ heavy, row.length = m

theorem wellFormedRationalInstance_iff (n m : ℕ) (p : ℚ) (heavy : List (List Bool)) :
    WellFormedRationalInstance (n, m, p, heavy) ↔
      0 < n ∧ (1 : ℚ) < p ∧ heavy.length = n ∧ ∀ row ∈ heavy, row.length = m := by
  rfl

/-- Decode `(n, m, p, heavy)` into a real-valued `AdditiveValuation n m ℝ` (for `1 < p`, weights
are `(p : ℝ)` on heavy edges and `1` on light edges). -/
def decodeRationalValuation (n m : ℕ) (p : ℚ) (heavy : List (List Bool)) :
    AdditiveValuation n m ℝ where
  weight i g := if heavyEdge heavy i.1 g.1 then max (p : ℝ) 1 else 1
  weight_nonneg i g := by
    split_ifs
    · exact le_trans zero_le_one (le_max_right _ _)
    · exact zero_le_one

theorem decodeRationalValuation_weight {n m : ℕ} {p : ℚ} (hp : (1 : ℚ) < p)
    (heavy : List (List Bool)) (i : Fin n) (g : Fin m) :
    (decodeRationalValuation n m p heavy).weight i g =
      if heavyEdge heavy i.1 g.1 then (p : ℝ) else 1 := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  change (if heavyEdge heavy i.1 g.1 then max (p : ℝ) 1 else 1) = _
  rw [max_eq_left hpR.le]

theorem decodeRationalValuation_isTwoValue {n m : ℕ} {p : ℚ} (hp : (1 : ℚ) < p)
    (heavy : List (List Bool)) :
    IsTwoValueValuation (decodeRationalValuation n m p heavy) (p : ℝ) := by
  rw [isTwoValueValuation_iff]; intro i g
  rw [decodeRationalValuation_weight hp]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Polynomial-time rational rounding `p ↦ ⌊p⌋` or `⌈p⌉` (`main.tex:837-843`). -/
def roundRatParam (p : ℚ) : ℕ :=
  let fl := p.floor.toNat
  let ce := if decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ)) then fl else fl + 1
  if p / (ce : ℚ) ≤ (fl : ℚ) / p then fl else ce

/-- Multi-tape TM polynomial-time implementation of Algorithm 3 (`ApproximationTwoValueMaxNSW`). -/
def approxTwoValueMaxNSWList (inst : RationalInstance) : List (Option ℕ) :=
  let (n, m, p, heavy) := inst
  twoValueMaxNSWList (n, m, roundRatParam p, heavy)

private theorem roundRatParam_polyTime :
    ComputableInPolyTime roundRatParam encRat encNat := by
  unfold roundRatParam
  have hfl : ComputableInPolyTime (fun p : ℚ => p.floor.toNat) encRat encNat :=
    ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.rat_floor
  have hflQ : ComputableInPolyTime (fun p : ℚ => (p.floor : ℚ)) encRat encRat :=
    ComputableInPolyTime.rat_intCast.comp ComputableInPolyTime.rat_floor
  have heq : ComputableInPolyTime
      (fun p : ℚ => decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ))) encRat encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.rat_le' hflQ ComputableInPolyTime.id')
      (ComputableInPolyTime.rat_le' ComputableInPolyTime.id' hflQ)
  have hce : ComputableInPolyTime
      (fun p : ℚ =>
        if decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ)) then p.floor.toNat
        else p.floor.toNat + 1) encRat encNat :=
    ComputableInPolyTime.ite' heq hfl
      (ComputableInPolyTime.binary_add' hfl (ComputableInPolyTime.const 1))
  have hflNQ : ComputableInPolyTime (fun p : ℚ => (p.floor.toNat : ℚ)) encRat encRat :=
    ComputableInPolyTime.rat_natCast.comp hfl
  have hceQ : ComputableInPolyTime
      (fun p : ℚ =>
        ((if decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ)) then p.floor.toNat
          else p.floor.toNat + 1 : ℕ) : ℚ)) encRat encRat :=
    ComputableInPolyTime.rat_natCast.comp hce
  have hcmp : ComputableInPolyTime
      (fun p : ℚ =>
        decide (p / ((if decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ))
            then p.floor.toNat else p.floor.toNat + 1 : ℕ) : ℚ) ≤ (p.floor.toNat : ℚ) / p))
      encRat encBool :=
    ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_div' ComputableInPolyTime.id' hceQ)
      (ComputableInPolyTime.rat_div' hflNQ ComputableInPolyTime.id')
  exact ComputableInPolyTime.ite_decide hcmp hfl hce

theorem approxTwoValueMaxNSWList_polyTime :
    ComputableInPolyTime approxTwoValueMaxNSWList encRationalInstance encAlloc := by
  unfold approxTwoValueMaxNSWList
  have h1 : ComputableInPolyTime (fun x : RationalInstance => x.1) encRationalInstance encUnary :=
    ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun x : RationalInstance => x.2.1) encRationalInstance encUnary :=
    (ComputableInPolyTime.snd _ _).fst'
  have h3 : ComputableInPolyTime (fun x : RationalInstance => roundRatParam x.2.2.1)
      encRationalInstance encNat :=
    roundRatParam_polyTime.comp (ComputableInPolyTime.snd _ _).snd'.fst'
  have h4 : ComputableInPolyTime (fun x : RationalInstance => x.2.2.2)
      encRationalInstance encHeavyMatrix :=
    (ComputableInPolyTime.snd _ _).snd'.snd'
  have harg : ComputableInPolyTime
      (fun x : RationalInstance => (x.1, x.2.1, roundRatParam x.2.2.1, x.2.2.2))
      encRationalInstance encIntegralInstance :=
    h1.prod (h2.prod (h3.prod h4))
  exact twoValueMaxNSWList_polyTime.comp' harg

private theorem roundRatParam_spec {p : ℚ} (hp : (1 : ℚ) < p) :
    1 ≤ roundRatParam p ∧
      ((roundRatParam p : ℕ) : ℝ) =
        if (p : ℝ) / (⌈(p : ℝ)⌉ : ℝ) ≤ (⌊(p : ℝ)⌋ : ℝ) / (p : ℝ)
        then (⌊(p : ℝ)⌋ : ℝ) else (⌈(p : ℝ)⌉ : ℝ) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hfl_eq : (⌊(p : ℝ)⌋ : ℤ) = p.floor := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Rat.floor_le p, by exact_mod_cast Rat.lt_floor_add_one p⟩
  have hfl_ge1 : (1 : ℤ) ≤ p.floor := by
    rw [← hfl_eq]; exact Int.le_floor.2 (by exact_mod_cast hpR.le)
  have hfl_nat : (p.floor.toNat : ℤ) = p.floor := Int.toNat_of_nonneg (by omega)
  have hfl_R : ((p.floor.toNat : ℕ) : ℝ) = (⌊(p : ℝ)⌋ : ℝ) := by rw [hfl_eq]; exact_mod_cast hfl_nat
  set ce := if decide ((p.floor : ℚ) ≤ p) && decide (p ≤ (p.floor : ℚ))
    then p.floor.toNat else p.floor.toNat + 1
  have hce_R : ((ce : ℕ) : ℝ) = (⌈(p : ℝ)⌉ : ℝ) := by
    dsimp only [ce]
    split_ifs with heq
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
      have hpeq : (p.floor : ℚ) = p := le_antisymm heq.1 heq.2
      have hpeqR : (p : ℝ) = (⌊(p : ℝ)⌋ : ℝ) := by rw [hfl_eq]; exact_mod_cast hpeq.symm
      rw [hpeqR, Int.ceil_intCast, hfl_R]
    · have hltQ : (p.floor : ℚ) < p := by
        have hle := Rat.floor_le p
        by_contra hge
        have hle2 : p ≤ (p.floor : ℚ) := not_lt.1 hge
        exact heq (by simp [hle, hle2])
      have hltR : (⌊(p : ℝ)⌋ : ℝ) < (p : ℝ) := by rw [hfl_eq]; exact_mod_cast hltQ
      have hceil_eq : ⌈(p : ℝ)⌉ = ⌊(p : ℝ)⌋ + 1 := by
        rw [Int.ceil_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; exact (Int.lt_floor_add_one (p : ℝ)).le⟩
      rw [hceil_eq]; push_cast; rw [hfl_R]
  have hcmp_iff : (p / (ce : ℚ) ≤ (p.floor.toNat : ℚ) / p) ↔
      ((p : ℝ) / (⌈(p : ℝ)⌉ : ℝ) ≤ (⌊(p : ℝ)⌋ : ℝ) / (p : ℝ)) := by
    have h1 : ((p / (ce : ℚ) : ℚ) : ℝ) = (p : ℝ) / (⌈(p : ℝ)⌉ : ℝ) := by
      push_cast; rw [hce_R]
    have h2 : (((p.floor.toNat : ℚ) / p : ℚ) : ℝ) = (⌊(p : ℝ)⌋ : ℝ) / (p : ℝ) := by
      push_cast; rw [hfl_R]
    rw [← h1, ← h2]
    exact Rat.cast_le.symm
  have hdef : roundRatParam p =
      if p / (ce : ℚ) ≤ (p.floor.toNat : ℚ) / p then p.floor.toNat else ce := rfl
  rw [hdef]
  by_cases h1 : p / (ce : ℚ) ≤ (p.floor.toNat : ℚ) / p
  · rw [ite_eq_left h1, ite_eq_left (hcmp_iff.1 h1)]
    exact ⟨by omega, hfl_R⟩
  · rw [ite_eq_right h1, ite_eq_right (mt hcmp_iff.2 h1)]
    have hce1 : 1 ≤ ce := by dsimp only [ce]; split_ifs <;> omega
    exact ⟨hce1, hce_R⟩

/-- **Theorem 11** (`\label{APXResult}`, `main.tex:850-852`): There exists a polynomial-time
multi-tape Turing-machine algorithm (`ComputableInPolyTime`) achieving a
`max (⌊p⌋ / p) (p / ⌈p⌉)`-approximation (at least `1 / √2`) for the Nash Social Welfare problem on
all general 2-value instances `(1, p)` with `p > 1`. -/
theorem theorem_11_apxResult :
    ∃ alg : RationalInstance → List (Option ℕ),
      ComputableInPolyTime alg encRationalInstance encAlloc ∧
      ∀ inst : RationalInstance, WellFormedRationalInstance inst →
        let (n, m, p, heavy) := inst
        let W := decodeRationalValuation n m p heavy
        let APX := decodeAlloc n m (alg inst)
        ValidAssign n m (alg inst) ∧
        APX.IsComplete ∧
        (1 / Real.sqrt 2 ≤ approxFactor (p : ℝ)) ∧
        ∀ OPT : BundleAllocation n m, OPT.IsComplete →
          approxFactor (p : ℝ) * nashSocialWelfare W OPT ≤ nashSocialWelfare W APX := by
  refine ⟨approxTwoValueMaxNSWList, approxTwoValueMaxNSWList_polyTime, ?_⟩
  rintro ⟨n, m, p, heavy⟩ ⟨hn, hp, hlen, hrows⟩
  obtain ⟨hq1, hqR⟩ := roundRatParam_spec hp
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hwfInt : WellFormedIntegralInstance (n, m, roundRatParam p, heavy) :=
    (wellFormedIntegralInstance_iff n m (roundRatParam p) heavy).2 ⟨hn, hq1, hlen, hrows⟩
  obtain ⟨hv, hopt⟩ := twoValueMaxNSWList_isMaxNashWelfare hwfInt
  have h2v := decodeRationalValuation_isTwoValue (n := n) (m := m) hp heavy
  refine ⟨hv, hopt.1, one_div_sqrt_two_le_approxFactor hpR, fun OPT hOPT =>
    nashSocialWelfare_rounding_ratio h2v hpR hn hqR (fun i g => ?_) hopt hOPT⟩
  rw [decodeIntegralValuation_weight, decodeRationalValuation_weight hp]
  cases hb : heavyEdge heavy i.1 g.1
  · simp [hpR.ne]
  · simp

end RationalPolyTime

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate integral 2-value instance (`n = 3, m = 5, p = 3`) witnessing joint
non-vacuity of `WellFormedIntegralInstance`, `theorem_10_integerResult`, and
`twoValueMaxNSWList_isMaxNashWelfare`. -/
def sampleIntegralInstance : IntegralInstance :=
  (3, 5, 3,
    [ [true, true, false, false, false],
      [true, false, true, false, false],
      [false, false, false, true, false] ])

theorem sampleIntegralInstance_wellFormed :
    WellFormedIntegralInstance sampleIntegralInstance := by
  rw [sampleIntegralInstance, wellFormedIntegralInstance_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> rfl

/-- Concrete non-degenerate rational 2-value instance (`n = 3, m = 5, p = 5 / 2`) witnessing joint
non-vacuity of `WellFormedRationalInstance`, `theorem_11_apxResult`, and `approxFactor (5/2) = 5/6`.
-/
def sampleRationalInstance : RationalInstance :=
  (3, 5, (5 : ℚ) / 2,
    [ [true, true, false, false, false],
      [true, false, true, false, false],
      [false, false, false, true, false] ])

theorem sampleRationalInstance_wellFormed :
    WellFormedRationalInstance sampleRationalInstance := by
  rw [sampleRationalInstance, wellFormedRationalInstance_iff]
  refine ⟨by decide, by norm_num, by decide, ?_⟩
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> rfl

end NonVacuityWitnesses

end Papers.arxiv_2106_14816
