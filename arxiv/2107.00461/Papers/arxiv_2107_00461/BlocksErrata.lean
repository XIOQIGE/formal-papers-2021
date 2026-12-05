module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_00461.BlocksStructure
public import Papers.arxiv_2107_00461.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order
import Papers.arxiv_2107_00461.ContinuantBounds

/-!
# Genuine-Carrier Counterexamples to Unguarded Block Lower Estimates

This module constructs an explicit periodic continued fraction `x = [0; \overline{C, 1, …, 1}]`
with `C ≥ 12` and `n ≥ 1` ones per period, accompanying `README.md#formalization-notes` for
Dmitry Gayfulin, *On the derivative of the Minkowski question-mark function* (`arXiv:2107.00461`),
Section 4 (Lemmas 4.3 `\label{philowest}` and 4.4 `\label{mainlowest}`).

For any `ε > 0`, choosing `(C, n)` so that the periodic block `P = C :: List.replicate n 1`
satisfies `φ⁽¹⁾(P) ∈ ((1/4) κ₁ (n + 1) ε⁵, (3/4) κ₁ (n + 1) ε⁵)` and
`2 ⟨P⟩ < (√2)^{C + n}`, the real number `x = periodicCF C n` satisfies every standing assumption
of Section 4:

1. `0 < x < 1` and `Irrational x`;
2. every partial quotient lies in `{1} ∪ [12, ∞)`;
3. `HasDerivAt Real.minkowskiQuestionMark 0 x`;
4. block uniformity `|φ⁽¹⁾(B_k)| < κ₁ |B_k| ε⁵` holds for all `k ∈ Icc 1 (N + 1)` and all
   sufficiently large `t₀` divisible by `lam.den ^ N`;
5. yet because `M_k = C` is bounded (so `c_k = C / √(t_{k-1} log t₀)` violates any polynomial
   lower bound `c_k ≥ t₀ ^ (-ε⁵)`), BOTH the unguarded block estimate (`\label{philowest}`, for
   every `k ∈ Icc 1 (N + 1)`) and the unguarded main estimate (`\label{mainlowest}`, for every
   `i ∈ Icc 1 (N - 1)`, in particular `i = 1`) fail strictly for any positive constant factor
   `μ > 0` and all sufficiently large `t₀`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.00461».periodicCFSeq`, `Papers.«arxiv-2107.00461».periodicCF`
- `Papers.«arxiv-2107.00461».periodicCF_pos`, `Papers.«arxiv-2107.00461».periodicCF_lt_one`,
  `Papers.«arxiv-2107.00461».periodicCF_irrational`
- `Papers.«arxiv-2107.00461».cfDigit_periodicCF`,
  `Papers.«arxiv-2107.00461».cfDigit_periodicCF_one_or_ge`
- `Papers.«arxiv-2107.00461».hasDerivAt_minkowskiQuestionMark_zero_periodicCF`
- `Papers.«arxiv-2107.00461».counterexample_blocks_unguarded`
- `Papers.«arxiv-2107.00461».counterexample_philowest_unguarded`
- `Papers.«arxiv-2107.00461».counterexample_mainlowest_unguarded`

## Source correspondence

Accompanies `README.md#formalization-notes` for `main.tex`
(`arXiv:2107.00461`), Section 4, Lemmas 4.3 (`\label{philowest}`) and 4.4 (`\label{mainlowest}`),
demonstrating that these intermediate lemmas require a lower bound on the normalized block maxima
`c_k` (such as `(t₀ : ℝ) ^ (-ε ^ 5) ≤ c_k`, formalized in `lemma_philowest_guarded` and
`lemma_mainlowest_guarded` in `BlocksStructure.lean`).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract Finset Filter Topology

/-! ### Purely Periodic Continued Fraction `[0; \overline{C, 1, …, 1}]` -/

/-- The purely periodic sequence of partial quotients repeating `(C, 1, …, 1)` of period `n + 1`,
with leading integer part `0`. -/
def periodicCFSeq (C n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i % (n + 1) = 0 then C else 1

/-- Defining equation for `periodicCFSeq`. -/
theorem periodicCFSeq_def (C n : ℕ) :
    periodicCFSeq C n = fun k ↦
      match k with
      | 0 => 0
      | i + 1 => if i % (n + 1) = 0 then C else 1 := by
  funext k; cases k <;> rfl

/-- `periodicCFSeq C n 0 = 0`. -/
@[simp]
theorem periodicCFSeq_zero (C n : ℕ) : periodicCFSeq C n 0 = 0 := by rfl

/-- Successor formula for `periodicCFSeq`. -/
@[simp]
theorem periodicCFSeq_succ (C n i : ℕ) :
    periodicCFSeq C n (i + 1) = if i % (n + 1) = 0 then C else 1 := by rfl

/-- The real number `[0; \overline{C, 1, …, 1}]` defined by the infinite simple continued fraction
`periodicCFSeq C n`. -/
noncomputable def periodicCF (C n : ℕ) : ℝ :=
  GenContFract.infEvalInt 0 (periodicCFSeq C n)

/-- Defining equation for `periodicCF`. -/
theorem periodicCF_def (C n : ℕ) :
    periodicCF C n = GenContFract.infEvalInt 0 (periodicCFSeq C n) := by rfl

private theorem one_le_periodicCFSeq {C n : ℕ} (hC : 1 ≤ C) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ periodicCFSeq C n i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [periodicCFSeq_succ]
  split_ifs <;> omega

/-- Positivity `0 < periodicCF C n` for `1 ≤ C`. -/
theorem periodicCF_pos {C n : ℕ} (hC : 1 ≤ C) : 0 < periodicCF C n :=
  GenContFract.infEvalInt_zero_pos fun _ hi ↦ one_le_periodicCFSeq hC hi

/-- Upper bound `periodicCF C n < 1` for `1 ≤ C`. -/
theorem periodicCF_lt_one {C n : ℕ} (hC : 1 ≤ C) : periodicCF C n < 1 :=
  GenContFract.infEvalInt_zero_lt_one fun _ hi ↦ one_le_periodicCFSeq hC hi

/-- Irrationality of `periodicCF C n` for `1 ≤ C`. -/
theorem periodicCF_irrational {C n : ℕ} (hC : 1 ≤ C) : Irrational (periodicCF C n) :=
  GenContFract.irrational_infEvalInt 0 fun _ hi ↦ one_le_periodicCFSeq hC hi

/-- Partial quotients of `periodicCF C n` agree with `periodicCFSeq C n` for `1 ≤ i`. -/
theorem cfDigit_periodicCF {C n i : ℕ} (hC : 1 ≤ C) (hi : 1 ≤ i) :
    GenContFract.cfDigit (periodicCF C n) i = periodicCFSeq C n i :=
  GenContFract.cfDigit_infEvalInt_zero (fun _ hj ↦ one_le_periodicCFSeq hC hj) hi

/-- When `12 ≤ C`, every partial quotient of `periodicCF C n` is `1` or at least `12`. -/
theorem cfDigit_periodicCF_one_or_ge {C n : ℕ} (hC : 12 ≤ C) {i : ℕ} (hi : 1 ≤ i) :
    GenContFract.cfDigit (periodicCF C n) i = 1 ∨ 12 ≤ GenContFract.cfDigit (periodicCF C n) i := by
  rw [cfDigit_periodicCF (by omega) hi]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [periodicCFSeq_succ]
  split_ifs
  · exact Or.inr hC
  · exact Or.inl rfl

/-! ### Periodic Block Structure, Continuant Bounds, and Zero Derivative -/

private theorem cfDigit_periodicCF_le {C n : ℕ} (hC : 1 ≤ C) {i : ℕ} (hi : 1 ≤ i) :
    GenContFract.cfDigit (periodicCF C n) i ≤ C := by
  rw [cfDigit_periodicCF hC hi]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [periodicCFSeq_succ]
  split_ifs <;> omega

private theorem fib_succ_le_goldenRatio_pow (m : ℕ) :
    (Nat.fib (m + 1) : ℝ) ≤ Real.goldenRatio ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => norm_num
    | 1 =>
      norm_num [Nat.fib]
      exact Real.one_lt_goldenRatio.le
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        calc
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by ring
      have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 1)
      rw [hphi, hfib]
      linarith

private theorem continuant_le_pow_of_forall_le {C : ℕ} :
    ∀ {B : List ℕ}, (∀ d ∈ B, d ≤ C) → GenContFract.continuant B ≤ (C + 1) ^ B.length := by
  intro B
  generalize hm : B.length = m
  induction m using Nat.strong_induction_on generalizing B with
  | ind m ih =>
    subst hm
    match B with
    | [] => intro _; simp [GenContFract.continuant_nil]
    | [a] =>
      intro hB
      have ha : a ≤ C := hB a List.mem_cons_self
      simp only [GenContFract.continuant_singleton, List.length_singleton, pow_one]
      omega
    | a :: b :: rest =>
      intro hB
      have ha : a ≤ C := hB a List.mem_cons_self
      have h1 := ih (b :: rest).length (by simp) rfl fun d hd ↦
        hB d (List.mem_cons_of_mem a hd)
      have h2 := ih rest.length (by simp) rfl fun d hd ↦
        hB d (List.mem_cons_of_mem a (List.mem_cons_of_mem b hd))
      have hpow_le : (C + 1) ^ rest.length ≤ (C + 1) ^ (b :: rest).length := by
        simp only [List.length_cons]
        exact Nat.pow_le_pow_right (Nat.succ_pos C) (Nat.le_succ _)
      rw [GenContFract.continuant_cons_cons]
      have hmul : a * GenContFract.continuant (b :: rest) ≤ C * (C + 1) ^ (b :: rest).length :=
        Nat.mul_le_mul ha h1
      calc
        a * GenContFract.continuant (b :: rest) + GenContFract.continuant rest
          ≤ C * (C + 1) ^ (b :: rest).length + (C + 1) ^ (b :: rest).length :=
            Nat.add_le_add hmul (h2.trans hpow_le)
        _ = (C + 1) * (C + 1) ^ (b :: rest).length := by ring
        _ = (C + 1) ^ (a :: b :: rest).length := by
            simp only [List.length_cons, pow_succ]; ring

private theorem cfBlock_period_eq {C n : ℕ} (hC : 1 ≤ C) (q : ℕ) :
    cfBlock (periodicCF C n) (q * (n + 1)) ((q + 1) * (n + 1)) = C :: List.replicate n 1 := by
  refine List.ext_getElem (by
      simp only [cfBlock_length, List.length_cons, List.length_replicate]
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]) fun j hj _ ↦ ?_
  simp only [cfBlock_length] at hj
  have hjp : j < n + 1 := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left] at hj; exact hj
  simp only [cfBlock_def, List.getElem_map, List.getElem_range]
  rw [cfDigit_periodicCF hC (by omega), periodicCFSeq_succ]
  cases j with
  | zero => simp
  | succ j' =>
    have hmod : (q * (n + 1) + (j' + 1)) % (n + 1) = j' + 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp]
    simp [hmod]

private theorem cfBlock_period_rem_eq {C n : ℕ} (hC : 1 ≤ C) (q : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < n + 1) :
    cfBlock (periodicCF C n) (q * (n + 1)) (q * (n + 1) + r) = C :: List.replicate (r - 1) 1 := by
  refine List.ext_getElem (by
      simp only [cfBlock_length, List.length_cons, List.length_replicate]; omega) fun j hj _ ↦ ?_
  simp only [cfBlock_length] at hj
  have hjr : j < r := by omega
  simp only [cfBlock_def, List.getElem_map, List.getElem_range]
  rw [cfDigit_periodicCF hC (by omega), periodicCFSeq_succ]
  cases j with
  | zero => simp
  | succ j' =>
    have hmod : (q * (n + 1) + (j' + 1)) % (n + 1) = j' + 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]

private theorem partialQuotSum_periodicCF_mul {C n : ℕ} (hC : 1 ≤ C) (q : ℕ) :
    partialQuotSum (periodicCF C n) (q * (n + 1)) = q * (C + n) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle : q * (n + 1) ≤ (q + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.le_succ q)
    rw [← sum_cfBlock_add (periodicCF C n) hle, ih, cfBlock_period_eq hC q]
    simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
    ring

private theorem partialQuotSum_mono {x : ℝ} {u v : ℕ} (huv : u ≤ v) :
    partialQuotSum x u ≤ partialQuotSum x v := by
  rw [← sum_cfBlock_add x huv]; exact Nat.le_add_right _ _

private theorem continuant_cfPrefix_mono {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {u v : ℕ} (huv : u ≤ v) :
    GenContFract.continuant (cfPrefix x u) ≤ GenContFract.continuant (cfPrefix x v) := by
  have hp : cfPrefix x u ++ cfBlock x u v = cfPrefix x v := by
    simpa [cfBlock_zero] using cfBlock_append x (Nat.zero_le u) huv
  rw [← hp]
  have h1 : 1 ≤ GenContFract.continuant (cfBlock x u v) :=
    GenContFract.one_le_continuant fun a ha ↦ one_le_of_mem_cfBlock hx0.le hx1 hirr ha
  calc
    GenContFract.continuant (cfPrefix x u)
      = GenContFract.continuant (cfPrefix x u) * 1 := (mul_one _).symm
    _ ≤ GenContFract.continuant (cfPrefix x u) * GenContFract.continuant (cfBlock x u v) :=
        Nat.mul_le_mul_left _ h1
    _ ≤ GenContFract.continuant (cfPrefix x u ++ cfBlock x u v) := continuant_append_ge_mul _ _

private theorem continuant_cfPrefix_periodicCF_mul_le {C n : ℕ} (hC : 1 ≤ C) (q : ℕ) :
    GenContFract.continuant (cfPrefix (periodicCF C n) (q * (n + 1))) ≤
      (2 * GenContFract.continuant (C :: List.replicate n 1)) ^ q := by
  set x := periodicCF C n
  have hx0 : 0 < x := periodicCF_pos hC
  have hx1 : x < 1 := periodicCF_lt_one hC
  have hirr : Irrational x := periodicCF_irrational hC
  induction q with
  | zero => simp [GenContFract.continuant_nil]
  | succ q ih =>
    have hle : q * (n + 1) ≤ (q + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.le_succ q)
    have hp : cfPrefix x ((q + 1) * (n + 1)) =
        cfPrefix x (q * (n + 1)) ++ (C :: List.replicate n 1) := by
      rw [← cfBlock_period_eq hC q]
      simpa [cfBlock_zero] using (cfBlock_append x (Nat.zero_le _) hle).symm
    have hA : ∀ a ∈ cfPrefix x (q * (n + 1)), 1 ≤ a := fun _ ha ↦
      one_le_of_mem_cfPrefix hx0.le hx1 hirr ha
    have hP : ∀ a ∈ C :: List.replicate n 1, 1 ≤ a := by
      intro a ha
      simp only [List.mem_cons, List.mem_replicate] at ha
      rcases ha with rfl | ⟨_, rfl⟩ <;> omega
    rw [hp]
    calc
      GenContFract.continuant (cfPrefix x (q * (n + 1)) ++ (C :: List.replicate n 1))
        ≤ 2 * (GenContFract.continuant (cfPrefix x (q * (n + 1))) *
            GenContFract.continuant (C :: List.replicate n 1)) :=
          continuant_append_le_two_mul hA hP
      _ ≤ 2 * ((2 * GenContFract.continuant (C :: List.replicate n 1)) ^ q *
            GenContFract.continuant (C :: List.replicate n 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ih)
      _ = (2 * GenContFract.continuant (C :: List.replicate n 1)) ^ (q + 1) := by
          rw [pow_succ]; ring

private theorem cfDenSeq_succ_le_mul_of_le {a : ℕ → ℕ} {C : ℕ}
    (ha1 : ∀ i, 1 ≤ i → 1 ≤ a i) (haC : ∀ i, 1 ≤ i → a i ≤ C) (j : ℕ) :
    cfDenSeq a (j + 1) ≤ (C + 1) * cfDenSeq a j := by
  cases j with
  | zero =>
    rw [cfDenSeq_one, cfDenSeq_zero, mul_one]
    exact (haC 1 le_rfl).trans (Nat.le_succ C)
  | succ j =>
    rw [cfDenSeq_add_two]
    have hmono : cfDenSeq a j ≤ cfDenSeq a (j + 1) :=
      cfDenSeq_mono (fun _ hi _ ↦ ha1 _ hi) (Nat.le_succ j)
    have hmul : a (j + 2) * cfDenSeq a (j + 1) ≤ C * cfDenSeq a (j + 1) :=
      Nat.mul_le_mul_right _ (haC (j + 2) (by omega))
    calc
      a (j + 2) * cfDenSeq a (j + 1) + cfDenSeq a j
        ≤ C * cfDenSeq a (j + 1) + cfDenSeq a (j + 1) := Nat.add_le_add hmul hmono
      _ = (C + 1) * cfDenSeq a (j + 1) := by ring

private theorem hasDerivAt_minkowskiQuestionMark_zero_of_bounded {x : ℝ} {C : ℕ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hC : ∀ i, 1 ≤ i → GenContFract.cfDigit x i ≤ C)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (𝓝 0)) :
    HasDerivAt Real.minkowskiQuestionMark 0 x := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ GenContFract.cfDigit x i := fun i hi ↦
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr i hi
  have hx_eq : x = GenContFract.infEvalInt 0 (GenContFract.cfDigit x) :=
    GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨hx0.le, hx1⟩ hd
  set c : ℕ → ℝ := GenContFract.finEvalInt 0 (GenContFract.cfDigit x)
  have hev : ∀ k, c (2 * k) < x := fun k ↦ by
    have h := GenContFract.finEvalInt_even_lt_infEvalInt (a₀ := 0) hd k
    rwa [← hx_eq] at h
  have hodd : ∀ k, x < c (2 * k + 1) := fun k ↦ by
    have h := GenContFract.infEvalInt_lt_finEvalInt_odd (a₀ := 0) hd k
    rwa [← hx_eq] at h
  have htend : Filter.Tendsto c Filter.atTop (𝓝 x) := by
    have h := GenContFract.tendsto_finEvalInt 0 hd; rwa [← hx_eq] at h
  set M : ℝ := 2 * ((C : ℝ) + 2) * ((C : ℝ) + 1) ^ 4
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_tend : Filter.Tendsto
      (fun t : ℕ ↦ M * (((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t)) ^ 2)
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (hlim.pow 2).const_mul M
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hM_tend ε hε
  refine ⟨min (x - c (2 * T)) (c (2 * T + 1) - x),
    lt_min (sub_pos.mpr (hev T)) (sub_pos.mpr (hodd T)), fun δ hδ hdist ↦ ?_⟩
  have hδ_ne : δ ≠ 0 := by simpa using hδ
  have hδ_lt : |δ| < min (x - c (2 * T)) (c (2 * T + 1) - x) := by
    simpa [Real.dist_eq] using hdist
  have hlo : c (2 * T) < x + δ := by
    linarith [(abs_lt.mp hδ_lt).1, min_le_left (x - c (2 * T)) (c (2 * T + 1) - x)]
  have hhi : x + δ < c (2 * T + 1) := by
    linarith [(abs_lt.mp hδ_lt).2, min_le_right (x - c (2 * T)) (c (2 * T + 1) - x)]
  classical
  have hex_bracket : ∃ m ≥ T,
      |Real.minkowskiQuestionMark (x + δ) - Real.minkowskiQuestionMark x| ≤
        |Real.minkowskiQuestionMark x - Real.minkowskiQuestionMark (c m)| ∧
      |x - c (m + 2)| ≤ |δ| := by
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · have hex : ∃ k : ℕ, x + δ ≤ c (2 * k) := by
        have ht2 := htend.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun a ha ↦ by omega⟩ : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop)
        obtain ⟨k, hk⟩ := (ht2.eventually (eventually_gt_nhds (by linarith : x + δ < x))).exists
        exact ⟨k, hk.le⟩
      let k₀ := Nat.find hex
      have hk₀ : x + δ ≤ c (2 * k₀) := Nat.find_spec hex
      have hk₀_gt : T < k₀ := by
        by_contra hle
        linarith [(GenContFract.strictMono_finEvalInt_even (a₀ := 0) hd).monotone
          (by omega : k₀ ≤ T)]
      have hprev : c (2 * (k₀ - 1)) < x + δ := not_le.mp (Nat.find_min hex (by omega))
      refine ⟨2 * (k₀ - 1), by omega, ?_, ?_⟩
      · have hq1 := Real.minkowskiQuestionMark_monotone hprev.le
        have hq2 := Real.minkowskiQuestionMark_monotone (by linarith : x + δ ≤ x)
        rw [abs_of_nonpos (sub_nonpos.mpr hq2),
          abs_of_nonneg (sub_nonneg.mpr (hq1.trans hq2))]; linarith
      · rw [show 2 * (k₀ - 1) + 2 = 2 * k₀ by omega, abs_of_pos (sub_pos.mpr (hev k₀)),
          abs_of_neg hneg]; linarith
    · have hex : ∃ k : ℕ, c (2 * k + 1) ≤ x + δ := by
        have ht2 := htend.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun a ha ↦ by omega⟩ :
          Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop)
        obtain ⟨k, hk⟩ := (ht2.eventually (eventually_lt_nhds (by linarith : x < x + δ))).exists
        exact ⟨k, hk.le⟩
      let k₀ := Nat.find hex
      have hk₀ : c (2 * k₀ + 1) ≤ x + δ := Nat.find_spec hex
      have hk₀_gt : T < k₀ := by
        by_contra hle
        linarith [(GenContFract.strictAnti_finEvalInt_odd (a₀ := 0) hd).antitone
          (by omega : k₀ ≤ T)]
      have hprev : x + δ < c (2 * (k₀ - 1) + 1) := not_le.mp (Nat.find_min hex (by omega))
      refine ⟨2 * (k₀ - 1) + 1, by omega, ?_, ?_⟩
      · have hq1 := Real.minkowskiQuestionMark_monotone (by linarith : x ≤ x + δ)
        have hq2 := Real.minkowskiQuestionMark_monotone hprev.le
        rw [abs_of_nonneg (sub_nonneg.mpr hq1),
          abs_of_nonpos (sub_nonpos.mpr (hq1.trans hq2))]; linarith
      · rw [show 2 * (k₀ - 1) + 1 + 2 = 2 * k₀ + 1 by omega,
          abs_of_neg (sub_neg.mpr (hodd k₀)), abs_of_pos hpos]; linarith
  obtain ⟨m, hmT, hqm_le, hdx_ge⟩ := hex_bracket
  have hqm_bd := (Real.minkowskiQuestionMark_sub_finEvalInt_bounds hx0 hx1 hirr m).2
  rw [← partialQuotSum_def] at hqm_bd
  have hS1 : 1 ≤ partialQuotSum x (m + 1) := by
    have := le_partialQuotSum hx0.le hx1 hirr (m + 1); omega
  have hqm_ub : |Real.minkowskiQuestionMark (x + δ) - Real.minkowskiQuestionMark x| <
      2 / (2 : ℝ) ^ (partialQuotSum x m) := by
    have h2S : 1 / (2 : ℝ) ^ (partialQuotSum x (m + 1) - 1) =
        2 / (2 : ℝ) ^ (partialQuotSum x (m + 1)) := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hS1
      rw [hs, Nat.add_sub_cancel, pow_succ]
      field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
    have hpow_le : (2 : ℝ) ^ (partialQuotSum x m) ≤ (2 : ℝ) ^ (partialQuotSum x (m + 1)) :=
      pow_le_pow_right₀ (by norm_num) (partialQuotSum_mono (Nat.le_succ m))
    have hdiv_le : 2 / (2 : ℝ) ^ (partialQuotSum x (m + 1)) ≤ 2 / (2 : ℝ) ^ (partialQuotSum x m) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
    linarith
  set q : ℕ → ℝ := fun j ↦ (GenContFract.cfDenSeq (GenContFract.cfDigit x) j : ℝ)
  have hq_pos : ∀ j, 0 < q j := fun j ↦
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun _ hi _ ↦ hd _ hi)
  have hq_step : ∀ j, q (j + 1) ≤ ((C : ℝ) + 1) * q j := fun j ↦ by
    dsimp [q]; exact_mod_cast cfDenSeq_succ_le_mul_of_le hd hC j
  have hq2_le : q (m + 2) ≤ ((C : ℝ) + 1) ^ 2 * q m := by
    have h1 := hq_step m; have h2 := hq_step (m + 1); nlinarith
  have hq3_le : q (m + 3) + q (m + 2) ≤ ((C : ℝ) + 2) * q (m + 2) := by
    have h3 := hq_step (m + 2); linarith
  have hprod_le : q (m + 2) * (q (m + 3) + q (m + 2)) ≤
      ((C : ℝ) + 2) * ((C : ℝ) + 1) ^ 4 * (q m) ^ 2 := by
    have h1 : q (m + 2) * (q (m + 3) + q (m + 2)) ≤ ((C : ℝ) + 2) * (q (m + 2)) ^ 2 := by
      have := hq_pos (m + 2); nlinarith
    have h2 : (q (m + 2)) ^ 2 ≤ ((C : ℝ) + 1) ^ 4 * (q m) ^ 2 := by
      have := hq_pos (m + 2); have := hq_pos m; nlinarith
    nlinarith
  have hdx_lb : 1 / (q (m + 2) * (q (m + 3) + q (m + 2))) < |δ| := by
    have h := GenContFract.one_div_lt_abs_infEvalInt_sub_finEvalInt 0 hd (m + 2)
    rw [← hx_eq] at h; exact lt_of_lt_of_le h hdx_ge
  have hinv_ub : |δ|⁻¹ < q (m + 2) * (q (m + 3) + q (m + 2)) := by
    have hq_prod_pos : 0 < q (m + 2) * (q (m + 3) + q (m + 2)) :=
      mul_pos (hq_pos (m + 2)) (add_pos (hq_pos (m + 3)) (hq_pos (m + 2)))
    rw [inv_lt_comm₀ (abs_pos.mpr hδ_ne) hq_prod_pos, inv_eq_one_div]
    exact hdx_lb
  have hslope_lt : |Real.minkowskiQuestionMark (x + δ) - Real.minkowskiQuestionMark x| / |δ| <
      M * (((GenContFract.continuant (cfPrefix x m) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x m)) ^ 2 := by
    have hstep1 : |Real.minkowskiQuestionMark (x + δ) - Real.minkowskiQuestionMark x| / |δ| <
        (2 / (2 : ℝ) ^ (partialQuotSum x m)) * (q (m + 2) * (q (m + 3) + q (m + 2))) := by
      rw [div_eq_mul_inv]
      exact mul_lt_mul'' hqm_ub hinv_ub (abs_nonneg _) (by positivity)
    have hstep2 : (2 / (2 : ℝ) ^ (partialQuotSum x m)) * (q (m + 2) * (q (m + 3) + q (m + 2))) ≤
        M * (((GenContFract.continuant (cfPrefix x m) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum x m)) ^ 2 := by
      have hsq2 : ((Real.sqrt 2) ^ (partialQuotSum x m)) ^ 2 = (2 : ℝ) ^ (partialQuotSum x m) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [continuant_cfPrefix, div_pow, hsq2]
      have hmul := mul_le_mul_of_nonneg_left hprod_le
        (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (partialQuotSum x m))
      refine hmul.trans_eq ?_
      dsimp [M, q]; ring
    exact lt_of_lt_of_le hstep1 hstep2
  have hTm := hT m hmT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hTm
  simp only [smul_eq_mul, inv_mul_eq_div, Real.dist_eq, sub_zero, abs_div]
  exact hslope_lt.trans hTm

/-- If the periodic block `P = C :: List.replicate n 1` satisfies the exponential decay inequality
`2 * ⟨P⟩ < (√2) ^ (C + n)`, then Minkowski's question-mark function has derivative `0` at
`periodicCF C n`. -/
theorem hasDerivAt_minkowskiQuestionMark_zero_periodicCF {C n : ℕ} (hC : 1 ≤ C)
    (hdecay : 2 * ((GenContFract.continuant (C :: List.replicate n 1) : ℕ) : ℝ) <
      (Real.sqrt 2) ^ (C + n)) :
    HasDerivAt Real.minkowskiQuestionMark 0 (periodicCF C n) := by
  set x := periodicCF C n
  have hx0 : 0 < x := periodicCF_pos hC
  have hx1 : x < 1 := periodicCF_lt_one hC
  have hirr : Irrational x := periodicCF_irrational hC
  refine hasDerivAt_minkowskiQuestionMark_zero_of_bounded hx0 hx1 hirr
    (fun _ hi ↦ cfDigit_periodicCF_le hC hi) ?_
  set P := C :: List.replicate n 1
  set A : ℝ := 2 * ((GenContFract.continuant P : ℕ) : ℝ)
  set ρ : ℝ := A / (Real.sqrt 2) ^ (C + n)
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ, A]; positivity
  have hρ_lt1 : ρ < 1 := (div_lt_one (pow_pos hsq2_pos _)).mpr hdecay
  have hdiv_atTop : Filter.Tendsto (fun t : ℕ ↦ t / (n + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * (n + 1), fun t ht ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr ht⟩
  have hupper_tend : Filter.Tendsto (fun t : ℕ ↦ A * ρ ^ (t / (n + 1))) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).comp
      hdiv_atTop).const_mul A
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) hupper_tend
  set q := t / (n + 1)
  have hq_le : q * (n + 1) ≤ t := by
    simpa [mul_comm] using Nat.mul_div_le t (n + 1)
  have ht_le : t ≤ (q + 1) * (n + 1) := by
    have hlt : t < (n + 1) * (q + 1) := Nat.lt_mul_div_succ t (Nat.succ_pos n)
    rw [mul_comm] at hlt; exact hlt.le
  have hnum : ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) ≤ A ^ (q + 1) := by
    have hnat := (continuant_cfPrefix_mono hx0 hx1 hirr ht_le).trans
      (continuant_cfPrefix_periodicCF_mul_le hC (q + 1))
    dsimp [A, P]; exact_mod_cast hnat
  have hden : (Real.sqrt 2) ^ (q * (C + n)) ≤ (Real.sqrt 2) ^ (partialQuotSum x t) := by
    have hS := (partialQuotSum_periodicCF_mul hC q).symm.le.trans
      (partialQuotSum_mono (x := x) hq_le)
    exact pow_le_pow_right₀ hsq2_ge1 hS
  have hquot : A ^ (q + 1) / (Real.sqrt 2) ^ (q * (C + n)) = A * ρ ^ q := by
    dsimp [ρ]
    rw [pow_succ', div_pow, mul_comm q (C + n), pow_mul, mul_div_assoc]
  calc
    ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) / (Real.sqrt 2) ^ (partialQuotSum x t)
      ≤ A ^ (q + 1) / (Real.sqrt 2) ^ (q * (C + n)) :=
        div_le_div₀ (by positivity) hnum (pow_pos hsq2_pos _) hden
    _ = A * ρ ^ q := hquot

/-! ### Linear Deviation Bounds and Parameter Existence -/

private theorem phi1_periodicCF_bounds {C n : ℕ} (hC : 1 ≤ C) (t : ℕ) :
    let α := phi1List (C :: List.replicate n 1) / ((n + 1 : ℕ) : ℝ)
    0 ≤ phi1 (periodicCF C n) t - α * (t : ℝ) ∧
      phi1 (periodicCF C n) t - α * (t : ℝ) ≤ (C : ℝ) := by
  intro α
  set x := periodicCF C n
  set p := n + 1
  set q := t / p
  set r := t % p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have ht_eq : t = q * p + r := by
    simpa [q, r, mul_comm] using (Nat.div_add_mod t p).symm
  have hr_lt : r < p := Nat.mod_lt t (Nat.succ_pos n)
  have hP_phi : phi1List (C :: List.replicate n 1) = ((C : ℝ) + (n : ℝ)) - kappa1 * (p : ℝ) := by
    simp only [phi1List_def, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one,
      List.length_cons, List.length_replicate, p]
    push_cast; ring
  have hp_cast : (p : ℝ) = (n : ℝ) + 1 := by simp [p]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have ht_mul : t = q * p := by omega
    have hphi_eq : phi1 x t = α * (t : ℝ) := by
      rw [ht_mul, phi1_def, partialQuotSum_periodicCF_mul hC q]
      dsimp [α]; rw [hP_phi]; push_cast; rw [hp_cast]
      field_simp [(by linarith : (n : ℝ) + 1 ≠ 0)]
    rw [hphi_eq, sub_self]
    exact ⟨le_rfl, Nat.cast_nonneg C⟩
  · have hsum_t : partialQuotSum x t = q * (C + n) + C + (r - 1) := by
      have hle : q * p ≤ q * p + r := Nat.le_add_right _ _
      rw [ht_eq, ← sum_cfBlock_add x hle, partialQuotSum_periodicCF_mul hC q,
        cfBlock_period_rem_eq hC q hr_pos hr_lt]
      simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]; omega
    have hdiff : phi1 x t - α * (t : ℝ) = ((C : ℝ) - 1) * (1 - (r : ℝ) / (p : ℝ)) := by
      rw [phi1_def, hsum_t, ht_eq]
      dsimp [α]; rw [hP_phi]
      have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      push_cast; rw [hr_cast, hp_cast]
      field_simp [(by linarith : (n : ℝ) + 1 ≠ 0)]; ring
    rw [hdiff]
    have hC1 : (0 : ℝ) ≤ (C : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      linarith
    have hr_le : (r : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hr_lt.le)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (p : ℝ) := by positivity
    exact ⟨mul_nonneg hC1 (by linarith), by nlinarith⟩

private theorem abs_phi1List_cfBlock_periodicCF_sub_le {C n : ℕ} (hC : 1 ≤ C) {u v : ℕ}
    (huv : u ≤ v) :
    let α := phi1List (C :: List.replicate n 1) / ((n + 1 : ℕ) : ℝ)
    |phi1List (cfBlock (periodicCF C n) u v) - α * ((v - u : ℕ) : ℝ)| ≤ (C : ℝ) := by
  intro α
  obtain ⟨hu0, huC⟩ := phi1_periodicCF_bounds hC u
  obtain ⟨hv0, hvC⟩ := phi1_periodicCF_bounds hC v
  have hsub : phi1List (cfBlock (periodicCF C n) u v) - α * ((v - u : ℕ) : ℝ) =
      (phi1 (periodicCF C n) v - α * (v : ℝ)) - (phi1 (periodicCF C n) u - α * (u : ℝ)) := by
    rw [← phi1_sub_eq_phi1List_cfBlock (periodicCF C n) huv, Nat.cast_sub huv]; ring
  rw [hsub, abs_le]; constructor <;> linarith

private theorem phi1_periodicCF_le_mul {C n : ℕ} (hC : 1 ≤ C) (t : ℕ) :
    phi1 (periodicCF C n) t ≤ (C : ℝ) * (t : ℝ) := by
  have hsum : partialQuotSum (periodicCF C n) t ≤ t * C := by
    rw [partialQuotSum_def]
    calc
      ∑ i ∈ Finset.range t, GenContFract.cfDigit (periodicCF C n) (i + 1)
        ≤ ∑ _i ∈ Finset.range t, C :=
          Finset.sum_le_sum fun i _ ↦ cfDigit_periodicCF_le hC (Nat.succ_pos i)
      _ = t * C := by simp
  have hsum_r : (partialQuotSum (periodicCF C n) t : ℝ) ≤ (C : ℝ) * (t : ℝ) := by
    have hcast : (partialQuotSum (periodicCF C n) t : ℝ) ≤ (t : ℝ) * (C : ℝ) := by
      exact_mod_cast hsum
    linarith
  rw [phi1_def]
  have hk_nn : 0 ≤ kappa1 * (t : ℝ) := mul_nonneg kappa1_pos.le (Nat.cast_nonneg t)
  linarith

private theorem blockMaxDigit_periodicCF_eq {C n : ℕ} (hC : 1 ≤ C) {u v : ℕ}
    (huv : u + (n + 1) ≤ v) : blockMaxDigit (periodicCF C n) u v = C := by
  refine le_antisymm ?_ ?_
  · rw [blockMaxDigit_def]
    exact Finset.sup_le fun j _ ↦ cfDigit_periodicCF_le hC (Nat.succ_pos j)
  · set p := n + 1
    set j₀ := if u % p = 0 then u else u + (p - u % p)
    have hj₀_ge : u ≤ j₀ := by dsimp [j₀]; split_ifs <;> omega
    have hj₀_lt : j₀ < v := by
      have hmod_lt : u % p < p := Nat.mod_lt u (Nat.succ_pos n)
      dsimp [j₀]; split_ifs <;> omega
    have hj₀_mod : j₀ % p = 0 := by
      dsimp [j₀]; split_ifs with h
      · exact h
      · have hmod_lt : u % p < p := Nat.mod_lt u (Nat.succ_pos n)
        have hdiv : u + (p - u % p) = (u / p + 1) * p := by
          rw [Nat.add_mul, one_mul, mul_comm (u / p) p]
          have := Nat.div_add_mod u p; omega
        rw [hdiv, Nat.mul_mod_left]
    have hdig : GenContFract.cfDigit (periodicCF C n) (j₀ + 1) = C := by
      rw [cfDigit_periodicCF hC (Nat.succ_pos j₀), periodicCFSeq_succ]
      exact ite_eq_left_iff.mpr fun hne ↦ absurd hj₀_mod hne
    have hle := cfDigit_le_blockMaxDigit (x := periodicCF C n) (u := u) (v := v)
      (Finset.mem_Ico.mpr ⟨hj₀_ge, hj₀_lt⟩)
    rwa [hdig] at hle

private theorem exists_counterexample_params {eps : ℝ} (heps : 0 < eps) :
    ∃ C n : ℕ, 12 ≤ C ∧ 1 ≤ n ∧
      (1 / 4) * kappa1 * ((n + 1 : ℕ) : ℝ) * eps ^ 5 < phi1List (C :: List.replicate n 1) ∧
      phi1List (C :: List.replicate n 1) < (3 / 4) * kappa1 * ((n + 1 : ℕ) : ℝ) * eps ^ 5 ∧
      2 * ((GenContFract.continuant (C :: List.replicate n 1) : ℕ) : ℝ) <
        (Real.sqrt 2) ^ (C + n) := by
  have hk1 : 0 < kappa1 := kappa1_pos
  have hk1_sub : 0 < kappa1 - 1 := kappa1_sub_one_pos
  have hlog_sq2 : 0 < Real.log (Real.sqrt 2) :=
    Real.log_pos ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  set δ : ℝ := (1 / 4) * kappa1 * eps ^ 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  set r_lo : ℝ := (kappa1 - 1) + δ
  set r_hi : ℝ := (kappa1 - 1) + 3 * δ
  have hr_lo : 0 < r_lo := by linarith
  have hr_hi : 0 < r_hi := by linarith
  set c : ℝ := δ * Real.log (Real.sqrt 2)
  have hc : 0 < c := mul_pos hδ hlog_sq2
  set p : ℕ := max 2 (max (⌊1 / (2 * δ)⌋₊ + 1)
    (max (⌊11 / r_lo⌋₊ + 1) (⌊8 * (r_hi + 1) / c ^ 2⌋₊ + 1)))
  have hp2 : 2 ≤ p := le_max_left _ _
  have hp_gap : 1 < 2 * δ * (p : ℝ) := by
    have h1 : 1 / (2 * δ) < (p : ℝ) := by
      have hlt := Nat.lt_floor_add_one (1 / (2 * δ))
      have hle : (⌊1 / (2 * δ)⌋₊ + 1 : ℕ) ≤ p := le_trans (le_max_left _ _) (le_max_right _ _)
      have hcast : ((⌊1 / (2 * δ)⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      push_cast at hcast; linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1 |>.trans_eq (mul_comm _ _)
  have hp_12 : 11 < r_lo * (p : ℝ) := by
    have h1 : 11 / r_lo < (p : ℝ) := by
      have hlt := Nat.lt_floor_add_one (11 / r_lo)
      have hle : (⌊11 / r_lo⌋₊ + 1 : ℕ) ≤ p :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hcast : ((⌊11 / r_lo⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      push_cast at hcast; linarith
    exact (div_lt_iff₀ hr_lo).mp h1 |>.trans_eq (mul_comm _ _)
  have hp_exp : 4 * (r_hi + 1) < (c ^ 2 / 2) * (p : ℝ) := by
    have h1 : 8 * (r_hi + 1) / c ^ 2 < (p : ℝ) := by
      have hlt := Nat.lt_floor_add_one (8 * (r_hi + 1) / c ^ 2)
      have hle : (⌊8 * (r_hi + 1) / c ^ 2⌋₊ + 1 : ℕ) ≤ p :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hcast : ((⌊8 * (r_hi + 1) / c ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      push_cast at hcast; linarith
    have h2 := (div_lt_iff₀ (pow_pos hc 2)).mp h1
    linarith
  set n : ℕ := p - 1
  have hn1 : 1 ≤ n := by omega
  have hnp : n + 1 = p := by omega
  set C : ℕ := ⌊r_lo * (p : ℝ) + 1⌋₊ + 1
  have hC_gt : r_lo * (p : ℝ) + 1 < (C : ℝ) := by
    dsimp [C]; push_cast; exact Nat.lt_floor_add_one _
  have hC_le : (C : ℝ) ≤ r_lo * (p : ℝ) + 2 := by
    dsimp [C]; push_cast
    have hfl := Nat.floor_le (by positivity : 0 ≤ r_lo * (p : ℝ) + 1)
    linarith
  have hC_lt : (C : ℝ) < r_hi * (p : ℝ) + 1 := by
    have hdiff : (r_hi - r_lo) * (p : ℝ) = 2 * δ * (p : ℝ) := by dsimp [r_lo, r_hi]; ring
    linarith
  have hC12 : 12 ≤ C := by
    have : (12 : ℝ) < (C : ℝ) := by linarith
    exact_mod_cast this.le
  have hP_phi : phi1List (C :: List.replicate n 1) =
      ((C : ℝ) - 1) - (kappa1 - 1) * (p : ℝ) := by
    simp only [phi1List_def, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one,
      List.length_cons, List.length_replicate, hnp]
    have hn_r : (n : ℝ) = (p : ℝ) - 1 := by rw [← hnp]; push_cast; ring
    push_cast; rw [hn_r]; ring
  have hphi_lo : δ * (p : ℝ) < phi1List (C :: List.replicate n 1) := by
    rw [hP_phi]; dsimp [r_lo] at hC_gt; linarith
  have hphi_hi : phi1List (C :: List.replicate n 1) < 3 * δ * (p : ℝ) := by
    rw [hP_phi]; dsimp [r_hi] at hC_lt; linarith
  have hcont_le : 2 * ((GenContFract.continuant (C :: List.replicate n 1) : ℕ) : ℝ) ≤
      4 * (C : ℝ) * Real.goldenRatio ^ p := by
    have hP_split : C :: List.replicate n 1 = [C] ++ List.replicate n 1 := rfl
    have hmul_nat : GenContFract.continuant (C :: List.replicate n 1) ≤
        2 * (C * Nat.fib (n + 1)) := by
      rw [hP_split]
      have h1 := continuant_append_le_two_mul
        (A := [C]) (B := List.replicate n 1)
        (fun a ha ↦ by simp only [List.mem_singleton] at ha; omega)
        (fun a ha ↦ by simp only [List.mem_replicate] at ha; omega)
      rwa [GenContFract.continuant_singleton, GenContFract.continuant_replicate_one] at h1
    have hmul_r : 2 * ((GenContFract.continuant (C :: List.replicate n 1) : ℕ) : ℝ) ≤
        4 * (C : ℝ) * (Nat.fib (n + 1) : ℝ) := by
      have hcast : ((GenContFract.continuant (C :: List.replicate n 1) : ℕ) : ℝ) ≤
          2 * ((C : ℝ) * (Nat.fib (n + 1) : ℝ)) := by exact_mod_cast hmul_nat
      linarith
    have hfib_le : (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ p :=
      (fib_succ_le_goldenRatio_pow n).trans
        (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
    exact hmul_r.trans (mul_le_mul_of_nonneg_left hfib_le (by positivity))
  have h4C_lt : 4 * (C : ℝ) < (Real.sqrt 2) ^ (phi1List (C :: List.replicate n 1)) := by
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have h4C_lin : 4 * (C : ℝ) < (c * (p : ℝ)) ^ 2 / 2 := by
      have h1 : 4 * (C : ℝ) < 4 * (r_hi + 1) * (p : ℝ) := by nlinarith
      have h2 : 4 * (r_hi + 1) * (p : ℝ) < (c ^ 2 / 2) * (p : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_right hp_exp (by linarith : (0 : ℝ) < (p : ℝ))
        nlinarith
      have h3 : (c ^ 2 / 2) * (p : ℝ) ^ 2 = (c * (p : ℝ)) ^ 2 / 2 := by ring
      linarith
    have hquad_lt_exp : (c * (p : ℝ)) ^ 2 / 2 < Real.exp (c * (p : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * (p : ℝ)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      nlinarith [mul_pos hc (by linarith : (0 : ℝ) < (p : ℝ))]
    have hexp_eq : Real.exp (c * (p : ℝ)) = (Real.sqrt 2) ^ (δ * (p : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      congr 1; dsimp [c]; ring
    have hrpow_le : (Real.sqrt 2) ^ (δ * (p : ℝ)) ≤
        (Real.sqrt 2) ^ (phi1List (C :: List.replicate n 1)) :=
      Real.rpow_le_rpow_of_exponent_le
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) hphi_lo.le
    linarith
  have hrhs_eq : (Real.sqrt 2) ^ (C + n) =
      Real.goldenRatio ^ p * (Real.sqrt 2) ^ (phi1List (C :: List.replicate n 1)) := by
    have hsum_r : ((C + n : ℕ) : ℝ) = kappa1 * (p : ℝ) + phi1List (C :: List.replicate n 1) := by
      rw [hP_phi]
      have hn_r : (n : ℝ) = (p : ℝ) - 1 := by rw [← hnp]; push_cast; ring
      push_cast; rw [hn_r]; ring
    rw [← Real.rpow_natCast, hsum_r, Real.rpow_add (Real.sqrt_pos.mpr (by norm_num)),
      sqrt_two_rpow_kappa1_mul_nat]
  refine ⟨C, n, hC12, hn1, ?_, ?_, ?_⟩
  · rw [hnp]; dsimp [δ] at hphi_lo; linarith
  · rw [hnp]; dsimp [δ] at hphi_hi; linarith
  · rw [hrhs_eq]
    have hgt := mul_lt_mul_of_pos_left h4C_lt (pow_pos Real.goldenRatio_pos p)
    linarith

/-! ### Main Counterexamples to Unguarded Block Lower Estimates -/

private theorem periodicCF_blocks_uniform {C n : ℕ} (hC : 1 ≤ C) {eps : ℝ} (heps : 0 < eps)
    (hphi_lo : (1 / 4) * kappa1 * ((n + 1 : ℕ) : ℝ) * eps ^ 5 <
      phi1List (C :: List.replicate n 1))
    (hphi_hi : phi1List (C :: List.replicate n 1) <
      (3 / 4) * kappa1 * ((n + 1 : ℕ) : ℝ) * eps ^ 5)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      ∀ k ∈ Icc 1 (N + 1),
        |phi1List (cfBlock (periodicCF C n) (t k) (t (k - 1)))| <
          kappa1 * ((cfBlock (periodicCF C n) (t k) (t (k - 1))).length : ℝ) * eps ^ 5 := by
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have h1lam : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_r1
  have hk1_pos : 0 < kappa1 := kappa1_pos
  have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  set α : ℝ := phi1List (C :: List.replicate n 1) / ((n + 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := div_pos (lt_trans (by positivity) hphi_lo) hp_pos
  have hα_lt : α < (3 / 4) * kappa1 * eps ^ 5 := by
    dsimp [α]; rw [div_lt_iff₀ hp_pos]; linarith
  set s_blk : ℝ := (1 - (lam : ℝ)) * (lam : ℝ) ^ N
  have hs_blk : 0 < s_blk := by dsimp [s_blk]; positivity
  set K_unif : ℝ := (1 / 4) * kappa1 * eps ^ 5 * s_blk
  have hK_unif : 0 < K_unif := by dsimp [K_unif]; positivity
  refine ⟨max 1 (⌊(C : ℝ) / K_unif⌋₊ + 1), fun t₀ ht₀ hdvd k hk ↦ ?_⟩
  set t := blockTime lam N t₀
  have hle := blockTime_le_pred hlam0 hlam1 hdvd hk
  have habs_diff := abs_phi1List_cfBlock_periodicCF_sub_le (n := n) hC hle
  dsimp only at habs_diff
  have hphi_abs : |phi1List (cfBlock (periodicCF C n) (t k) (t (k - 1)))| ≤
      α * ((t (k - 1) - t k : ℕ) : ℝ) + (C : ℝ) := by
    have htri := abs_add_le (phi1List (cfBlock (periodicCF C n) (t k) (t (k - 1))) -
      α * ((t (k - 1) - t k : ℕ) : ℝ)) (α * ((t (k - 1) - t k : ℕ) : ℝ))
    rw [sub_add_cancel, abs_of_nonneg (mul_nonneg hα_pos.le (Nat.cast_nonneg _))] at htri
    linarith
  have hlen_ge : s_blk * (t₀ : ℝ) ≤ ((t (k - 1) - t k : ℕ) : ℝ) :=
    blockTime_sub_ge hlam0 hlam1 hdvd hk
  have ht_gt : (C : ℝ) / K_unif < (t₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((C : ℝ) / K_unif)
    have hcast : ((⌊(C : ℝ) / K_unif⌋₊ + 1 : ℕ) : ℝ) ≤ (t₀ : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) ht₀)
    push_cast at hcast; linarith
  have hC_lt_gap : (C : ℝ) < (1 / 4) * kappa1 * eps ^ 5 * ((t (k - 1) - t k : ℕ) : ℝ) := by
    have h1 : (C : ℝ) < K_unif * (t₀ : ℝ) := by
      have := (div_lt_iff₀ hK_unif).mp ht_gt; linarith
    have h2 : K_unif * (t₀ : ℝ) ≤ (1 / 4) * kappa1 * eps ^ 5 * ((t (k - 1) - t k : ℕ) : ℝ) := by
      dsimp [K_unif]; nlinarith [show 0 < (1 / 4) * kappa1 * eps ^ 5 by positivity]
    linarith
  have hlen_pos : (0 : ℝ) < ((t (k - 1) - t k : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hs_blk (Nat.cast_pos.mpr (by omega))) hlen_ge
  rw [cfBlock_length]
  nlinarith [mul_lt_mul_of_pos_right hα_lt hlen_pos]

private theorem periodicCF_block_len_ge {n : ℕ} {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {N t₀ k : ℕ} (ht₀ : ⌊((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N)⌋₊ + 1 ≤ t₀)
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    n + 1 ≤ blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k := by
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hs_blk : 0 < (1 - (lam : ℝ)) * (lam : ℝ) ^ N :=
    mul_pos (sub_pos.mpr hlam_r1) (pow_pos hlam_r0 N)
  have hge := blockTime_sub_ge hlam0 hlam1 hdvd hk
  have ht_gt : ((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N) < (t₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N))
    have hcast : ((⌊((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N)⌋₊ + 1 : ℕ) : ℝ) ≤
        (t₀ : ℝ) := by exact_mod_cast ht₀
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith
  have hp_lt : ((n + 1 : ℕ) : ℝ) < (1 - (lam : ℝ)) * (lam : ℝ) ^ N * (t₀ : ℝ) := by
    have := (div_lt_iff₀ hs_blk).mp ht_gt; linarith
  exact_mod_cast (hp_lt.le.trans hge)

private theorem periodicCF_philowest_fails {C n : ℕ} (hC : 1 ≤ C)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ → ∀ k ∈ Icc 1 (N + 1),
      phi1List (cfBlock (periodicCF C n) (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))) <
        ((kappa1 - 1) * ((blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k : ℕ) : ℝ) *
            Real.sqrt (Real.log (t₀ : ℝ)) * μ) /
          (blockCoeff (periodicCF C n) lam N t₀ k *
            Real.sqrt (blockTime lam N t₀ (k - 1) : ℝ) * Real.log 2) -
        blockF (periodicCF C n) (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))
            (Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
  set x := periodicCF C n
  have hx0 : 0 < x := periodicCF_pos hC
  have hx1 : x < 1 := periodicCF_lt_one hC
  have hirr : Irrational x := periodicCF_irrational hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_sq2 : 0 < Real.log (Real.sqrt 2) :=
    Real.log_pos ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have hk1_pos : 0 < kappa1 := kappa1_pos
  have hk1_sub : 0 < kappa1 - 1 := kappa1_sub_one_pos
  set K_43 : ℝ := (kappa1 - 1) * μ / ((C : ℝ) * Real.log 2)
  have hK_43 : 0 < K_43 := by dsimp [K_43]; positivity
  set U_43 : ℝ := Real.log ((C : ℝ) + 1) / Real.log (Real.sqrt 2)
  obtain ⟨T_log, hT_log⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (U_43 / K_43))
  set T_len : ℕ := ⌊((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N)⌋₊ + 1
  refine ⟨max 3 (max T_len T_log), fun t₀ ht₀ hdvd k hk ↦ ?_⟩
  set t := blockTime lam N t₀
  set B := cfBlock x (t k) (t (k - 1))
  set c := blockCoeff x lam N t₀ k
  set f := blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)))
  have hk' := mem_Icc.mp hk
  have ht0_pos : 0 < t₀ := by omega
  have hlogt0_pos : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  have htk1_pos : (0 : ℝ) < (t (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (blockTime_pos hlam0 ht0_pos hdvd (by omega))
  have hL_pos : 0 < Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos htk1_pos hlogt0_pos)
  have hblk_ge : n + 1 ≤ blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k :=
    periodicCF_block_len_ge hlam0 hlam1 (by omega) hdvd hk
  have hle : blockTime lam N t₀ k ≤ blockTime lam N t₀ (k - 1) :=
    blockTime_le_pred hlam0 hlam1 hdvd hk
  have hlen_pos : (0 : ℝ) < ((t (k - 1) - t k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k)
  have hc_eq : c = (C : ℝ) / Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
    rw [show c = blockCoeff x lam N t₀ k by rfl, blockCoeff_def,
      blockMaxDigit_periodicCF_eq hC (by omega)]
  have hB_le : ∀ d ∈ B, d ≤ C := fun d hd ↦ by
    rw [show B = cfBlock x (t k) (t (k - 1)) by rfl, cfBlock_def, List.mem_map] at hd
    obtain ⟨j, _, rfl⟩ := hd; exact cfDigit_periodicCF_le hC (by omega)
  have hcont_pos : (0 : ℝ) < ((GenContFract.continuant B : ℕ) : ℝ) := by
    exact_mod_cast GenContFract.continuant_pos fun a ha ↦ one_le_of_mem_cfBlock hx0.le hx1 hirr ha
  have hlog_ub : Real.log ((GenContFract.continuant B : ℕ) : ℝ) ≤
      (B.length : ℝ) * Real.log ((C : ℝ) + 1) := by
    have hcont_ub : ((GenContFract.continuant B : ℕ) : ℝ) ≤ ((C : ℝ) + 1) ^ B.length := by
      exact_mod_cast continuant_le_pow_of_forall_le hB_le
    simpa [Real.log_pow] using Real.log_le_log hcont_pos hcont_ub
  have hlhs_ub : phi1List B + f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤
      U_43 * ((t (k - 1) - t k : ℕ) : ℝ) := by
    have hfmul := blockF_mul x (t k) (t (k - 1)) hL_pos.ne'
    have hsum_cancel : phi1List B + f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        Real.log ((GenContFract.continuant B : ℕ) : ℝ) / Real.log (Real.sqrt 2) -
          kappa1 * (B.length : ℝ) := by
      rw [phi1List_def, show f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        Real.log ((GenContFract.continuant B : ℕ) : ℝ) / Real.log (Real.sqrt 2) - (B.sum : ℝ)
        from hfmul]
      ring
    rw [hsum_cancel]
    have hdiv := div_le_div_of_nonneg_right hlog_ub hlog_sq2.le
    have hkn : 0 ≤ kappa1 * (B.length : ℝ) := mul_nonneg hk1_pos.le (Nat.cast_nonneg _)
    have hlen_eq : (B.length : ℝ) = ((t (k - 1) - t k : ℕ) : ℝ) := by simp [B]
    dsimp [U_43]; rw [hlen_eq] at hdiv hkn ⊢
    linarith [show ((t (k - 1) - t k : ℕ) : ℝ) * Real.log ((C : ℝ) + 1) / Real.log (Real.sqrt 2) =
      Real.log ((C : ℝ) + 1) / Real.log (Real.sqrt 2) * ((t (k - 1) - t k : ℕ) : ℝ) by ring]
  have hrhs_eq :
      ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) * μ) /
          (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) =
        K_43 * Real.log (t₀ : ℝ) * ((t (k - 1) - t k : ℕ) : ℝ) := by
    dsimp [K_43]
    rw [hc_eq, Real.sqrt_mul htk1_pos.le]
    have hst : Real.sqrt (t (k - 1) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htk1_pos).ne'
    have hsl : Real.sqrt (Real.log (t₀ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogt0_pos).ne'
    field_simp [hC_pos.ne', hlog2_pos.ne', hst, hsl]
    rw [Real.sq_sqrt hlogt0_pos.le]
  have hU_lt : U_43 < K_43 * Real.log (t₀ : ℝ) := by
    have h1 : U_43 / K_43 < Real.log (t₀ : ℝ) := hT_log t₀ (by omega)
    have := (div_lt_iff₀ hK_43).mp h1; linarith
  have hstrict := mul_lt_mul_of_pos_right hU_lt hlen_pos
  linarith

private theorem periodicCF_mainlowest_fails {C n : ℕ} (hC : 1 ≤ C)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      ∀ i ∈ Icc 1 (N - 1),
        phi1 (periodicCF C n) (blockMaxIdx (periodicCF C n) (t i) (t (i - 1))) <
          (((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
              (∑ k ∈ Icc (i + 1) N,
                (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff (periodicCF C n) lam N t₀ k) +
            blockCoeff (periodicCF C n) lam N t₀ i) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * μ := by
  set x := periodicCF C n
  have hx0 : 0 < x := periodicCF_pos hC
  have hx1 : x < 1 := periodicCF_lt_one hC
  have hirr : Irrational x := periodicCF_irrational hC
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have h1lam : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_r1
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk1_sub : 0 < kappa1 - 1 := kappa1_sub_one_pos
  set K_44 : ℝ := (kappa1 - 1) * (1 - (lam : ℝ)) * (lam : ℝ) ^ N * μ / ((C : ℝ) * Real.log 2)
  have hK_44 : 0 < K_44 := by dsimp [K_44]; positivity
  obtain ⟨T_log, hT_log⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop ((C : ℝ) / K_44))
  set T_len : ℕ := ⌊((n + 1 : ℕ) : ℝ) / ((1 - (lam : ℝ)) * (lam : ℝ) ^ N)⌋₊ + 1
  refine ⟨max 3 (max T_len T_log), fun t₀ ht₀ hdvd i hi ↦ ?_⟩
  set t := blockTime lam N t₀
  have hi' := mem_Icc.mp hi
  have hiN : i < N := by omega
  have ht0_pos : 0 < t₀ := by omega
  have ht0_pos_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht0_pos
  have hlogt0_pos : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  have hi1_mem : i + 1 ∈ Icc (i + 1) N := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hi1_N1 : i + 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hi_N1 : i ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨hi'.1, by omega⟩
  have hphi_ub : phi1 x (blockMaxIdx x (t i) (t (i - 1))) ≤ (C : ℝ) * (t₀ : ℝ) := by
    have hlt := blockTime_strictAnti hlam0 hlam1 ht0_pos hdvd hi_N1
    have hm_le : blockMaxIdx x (t i) (t (i - 1)) ≤ t₀ :=
      (blockMaxIdx_le hlt).trans (blockTime_le_top hlam0 hlam1 hdvd (i - 1))
    have hm_le_r : (blockMaxIdx x (t i) (t (i - 1)) : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hm_le
    exact (phi1_periodicCF_le_mul hC _).trans (mul_le_mul_of_nonneg_left hm_le_r hC_pos.le)
  have hterm_nn : ∀ k ∈ Icc (i + 1) N,
      0 ≤ (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    have hc_pos := blockCoeff_pos hx0.le hx1 hirr hlam0 hlam1 (by omega) hdvd (k := k)
      (mem_Icc.mpr ⟨by omega, by omega⟩)
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hc_pos.le
  have hsum_ge : Real.sqrt (lam : ℝ) / blockCoeff x lam N t₀ (i + 1) ≤
      ∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k := by
    have hsingle := Finset.single_le_sum hterm_nn hi1_mem
    simpa [Nat.add_sub_cancel_left] using hsingle
  have hci_pos : 0 < blockCoeff x lam N t₀ i :=
    blockCoeff_pos hx0.le hx1 hirr hlam0 hlam1 (by omega) hdvd hi_N1
  have hc_i1 : blockCoeff x lam N t₀ (i + 1) =
      (C : ℝ) / Real.sqrt ((t i : ℝ) * Real.log (t₀ : ℝ)) := by
    have hblk_ge : n + 1 ≤ blockTime lam N t₀ i - blockTime lam N t₀ (i + 1) := by
      simpa [Nat.add_sub_cancel] using periodicCF_block_len_ge hlam0 hlam1 (by omega) hdvd hi1_N1
    have hle : blockTime lam N t₀ (i + 1) ≤ blockTime lam N t₀ i := by
      simpa [Nat.add_sub_cancel] using blockTime_le_pred hlam0 hlam1 hdvd hi1_N1
    rw [blockCoeff_def, Nat.add_sub_cancel, blockMaxDigit_periodicCF_eq hC (by omega)]
  have hsqrt_prod :
      Real.sqrt (lam : ℝ) * Real.sqrt ((t i : ℝ) * Real.log (t₀ : ℝ)) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        (lam : ℝ) ^ i * (t₀ : ℝ) * Real.log (t₀ : ℝ) := by
    have hti_eq : (t i : ℝ) = (lam : ℝ) ^ i * (t₀ : ℝ) := blockTime_cast_real hlam0 hdvd (by omega)
    have hti1_eq : (t (i - 1) : ℝ) = (lam : ℝ) ^ (i - 1) * (t₀ : ℝ) :=
      blockTime_cast_real hlam0 hdvd (by omega)
    have hmul_eq : (lam : ℝ) * ((t i : ℝ) * Real.log (t₀ : ℝ)) *
        ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        ((lam : ℝ) ^ i * (t₀ : ℝ) * Real.log (t₀ : ℝ)) ^ 2 := by
      rw [hti_eq, hti1_eq]
      have hpow_l : (lam : ℝ) * (lam : ℝ) ^ i * (lam : ℝ) ^ (i - 1) = ((lam : ℝ) ^ i) ^ 2 := by
        rw [← pow_succ', ← pow_add, show i + 1 + (i - 1) = 2 * i by omega, pow_mul', sq]
      calc
        (lam : ℝ) * ((lam : ℝ) ^ i * (t₀ : ℝ) * Real.log (t₀ : ℝ)) *
            ((lam : ℝ) ^ (i - 1) * (t₀ : ℝ) * Real.log (t₀ : ℝ))
          = ((lam : ℝ) * (lam : ℝ) ^ i * (lam : ℝ) ^ (i - 1)) *
              ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ^ 2 := by ring
        _ = ((lam : ℝ) ^ i) ^ 2 * ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ^ 2 := by rw [hpow_l]
        _ = ((lam : ℝ) ^ i * (t₀ : ℝ) * Real.log (t₀ : ℝ)) ^ 2 := by ring
    rw [← Real.sqrt_mul hlam_r0.le, ← Real.sqrt_mul (by positivity), hmul_eq,
      Real.sqrt_sq (by positivity)]
  have hsingle_val :
      (Real.sqrt (lam : ℝ) / blockCoeff x lam N t₀ (i + 1)) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        (lam : ℝ) ^ i * (t₀ : ℝ) * Real.log (t₀ : ℝ) / (C : ℝ) := by
    rw [hc_i1, div_div_eq_mul_div, div_mul_eq_mul_div, hsqrt_prod]
  have hlam_pow_ge : (lam : ℝ) ^ N ≤ (lam : ℝ) ^ i :=
    pow_le_pow_of_le_one hlam_r0.le hlam_r1.le (by omega)
  have hfac_pos : 0 < (kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2 := by positivity
  have h1 : ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
      (Real.sqrt (lam : ℝ) / blockCoeff x lam N t₀ (i + 1)) ≤
      ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
        (∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) +
      blockCoeff x lam N t₀ i := by
    have := mul_le_mul_of_nonneg_left hsum_ge hfac_pos.le
    linarith
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)))) hμ.le
  have hlhs_eq : ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
      (Real.sqrt (lam : ℝ) / blockCoeff x lam N t₀ (i + 1)) *
      Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * μ =
      ((kappa1 - 1) * (1 - (lam : ℝ)) * (lam : ℝ) ^ i * μ / ((C : ℝ) * Real.log 2)) *
        Real.log (t₀ : ℝ) * (t₀ : ℝ) := by
    rw [mul_assoc ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2), hsingle_val]; ring
  have h3 : K_44 * Real.log (t₀ : ℝ) * (t₀ : ℝ) ≤
      ((kappa1 - 1) * (1 - (lam : ℝ)) * (lam : ℝ) ^ i * μ / ((C : ℝ) * Real.log 2)) *
        Real.log (t₀ : ℝ) * (t₀ : ℝ) := by
    dsimp [K_44]
    have hnum_le : (kappa1 - 1) * (1 - (lam : ℝ)) * (lam : ℝ) ^ N * μ ≤
        (kappa1 - 1) * (1 - (lam : ℝ)) * (lam : ℝ) ^ i * μ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam_pow_ge (mul_nonneg hk1_sub.le h1lam.le)) hμ.le
    have hdiv_le := div_le_div_of_nonneg_right hnum_le (mul_pos hC_pos hlog2_pos).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le hlogt0_pos.le) ht0_pos_r.le
  have hC_lt : (C : ℝ) < K_44 * Real.log (t₀ : ℝ) := by
    have hlog_gt : (C : ℝ) / K_44 < Real.log (t₀ : ℝ) := hT_log t₀ (by omega)
    have hmul := (div_lt_iff₀ hK_44).mp hlog_gt
    rwa [mul_comm] at hmul
  have hstrict : (C : ℝ) * (t₀ : ℝ) < K_44 * Real.log (t₀ : ℝ) * (t₀ : ℝ) :=
    mul_lt_mul_of_pos_right hC_lt ht0_pos_r
  exact lt_of_le_of_lt hphi_ub (lt_of_lt_of_le hstrict (h3.trans (hlhs_eq ▸ h2)))

/-- Universal genuine-carrier counterexample to BOTH the unguarded block lower estimate
(`\label{philowest}`) and the unguarded main lower estimate (`\label{mainlowest}`): for any
`ε > 0`, there exists a purely periodic irrational `x ∈ (0, 1)` with partial quotients in
`{1} ∪ [12, ∞)` and `?'(x) = 0` such that for every rational `0 < λ < 1`, every `N ≥ 1`, and
every positive constant factor `μ > 0`, all sufficiently large `t₀` divisible by `λ.den ^ N`
simultaneously satisfy:
1. block uniformity `|φ⁽¹⁾(B_k)| < κ₁ |B_k| ε⁵` for all `k ∈ Icc 1 (N + 1)`;
2. strict failure of the unguarded block estimate on every block `k ∈ Icc 1 (N + 1)`;
3. strict failure of the unguarded main estimate for every index `i ∈ Icc 1 (N - 1)`. -/
theorem counterexample_blocks_unguarded {eps : ℝ} (heps : 0 < eps) :
    ∃ x : ℝ,
      0 < x ∧ x < 1 ∧ Irrational x ∧
      (∀ i, 1 ≤ i → GenContFract.cfDigit x i = 1 ∨ 12 ≤ GenContFract.cfDigit x i) ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∀ {lam : ℚ}, 0 < lam → lam < 1 → ∀ {N : ℕ}, 1 ≤ N → ∀ {μ : ℝ}, 0 < μ →
        ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
          let t := blockTime lam N t₀
          (∀ k ∈ Icc 1 (N + 1),
            |phi1List (cfBlock x (t k) (t (k - 1)))| <
              kappa1 * ((cfBlock x (t k) (t (k - 1))).length : ℝ) * eps ^ 5) ∧
          (∀ k ∈ Icc 1 (N + 1),
            let B := cfBlock x (t k) (t (k - 1))
            let c := blockCoeff x lam N t₀ k
            let f := blockF x (t k) (t (k - 1))
              (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)))
            phi1List B <
              ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) *
                  Real.sqrt (Real.log (t₀ : ℝ)) * μ) /
                (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) -
              f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) ∧
          (∀ i ∈ Icc 1 (N - 1),
            phi1 x (blockMaxIdx x (t i) (t (i - 1))) <
              (((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
                  (∑ k ∈ Icc (i + 1) N,
                    (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) +
                blockCoeff x lam N t₀ i) *
              Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * μ) := by
  obtain ⟨C, n, hC12, _, hphi_lo, hphi_hi, hdecay⟩ := exists_counterexample_params heps
  have hC1 : 1 ≤ C := by omega
  refine ⟨periodicCF C n, periodicCF_pos hC1, periodicCF_lt_one hC1, periodicCF_irrational hC1,
    fun _ hi ↦ cfDigit_periodicCF_one_or_ge hC12 hi,
    hasDerivAt_minkowskiQuestionMark_zero_periodicCF hC1 hdecay, ?_⟩
  intro lam hlam0 hlam1 N _ μ hμ
  obtain ⟨T₁, hT₁⟩ := periodicCF_blocks_uniform hC1 heps hphi_lo hphi_hi hlam0 hlam1 N
  obtain ⟨T₂, hT₂⟩ := periodicCF_philowest_fails hC1 hlam0 hlam1 N hμ
  obtain ⟨T₃, hT₃⟩ := periodicCF_mainlowest_fails hC1 hlam0 hlam1 N hμ
  refine ⟨max T₁ (max T₂ T₃), fun t₀ ht₀ hdvd ↦ ⟨hT₁ t₀ (by omega) hdvd,
    hT₂ t₀ (by omega) hdvd, hT₃ t₀ (by omega) hdvd⟩⟩

/-- Standalone genuine-carrier counterexample to the unguarded block lower estimate
(`\label{philowest}`): for any `ε > 0`, rational `0 < λ < 1`, `N ≥ 1`, and positive constant
factor `μ > 0`, there exists an irrational `x ∈ (0, 1)` with partial quotients in `{1} ∪ [12, ∞)`
and `?'(x) = 0` such that for all sufficiently large `t₀` divisible by `λ.den ^ N`, block
uniformity holds for all `k ∈ Icc 1 (N + 1)` while the unguarded block lower bound fails strictly
for every `k ∈ Icc 1 (N + 1)`. -/
theorem counterexample_philowest_unguarded {eps : ℝ} (heps : 0 < eps)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : ℝ,
      0 < x ∧ x < 1 ∧ Irrational x ∧
      (∀ i, 1 ≤ i → GenContFract.cfDigit x i = 1 ∨ 12 ≤ GenContFract.cfDigit x i) ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
        let t := blockTime lam N t₀
        (∀ k ∈ Icc 1 (N + 1),
          |phi1List (cfBlock x (t k) (t (k - 1)))| <
            kappa1 * ((cfBlock x (t k) (t (k - 1))).length : ℝ) * eps ^ 5) ∧
        (∀ k ∈ Icc 1 (N + 1),
          let B := cfBlock x (t k) (t (k - 1))
          let c := blockCoeff x lam N t₀ k
          let f := blockF x (t k) (t (k - 1))
            (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)))
          phi1List B <
            ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) *
                Real.sqrt (Real.log (t₀ : ℝ)) * μ) /
              (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) -
            f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) := by
  obtain ⟨x, hx0, hx1, hirr, h12, hderiv, hall⟩ := counterexample_blocks_unguarded heps
  obtain ⟨T₀, hT₀⟩ := hall hlam0 hlam1 hN hμ
  exact ⟨x, hx0, hx1, hirr, h12, hderiv, T₀, fun t₀ ht₀ hdvd ↦
    ⟨(hT₀ t₀ ht₀ hdvd).1, (hT₀ t₀ ht₀ hdvd).2.1⟩⟩

/-- Standalone genuine-carrier counterexample to the unguarded main lower estimate
(`\label{mainlowest}`): for any `ε > 0`, rational `0 < λ < 1`, `N ≥ 2`, and positive constant
factor `μ > 0`, there exists an irrational `x ∈ (0, 1)` with partial quotients in `{1} ∪ [12, ∞)`
and `?'(x) = 0` such that for all sufficiently large `t₀` divisible by `λ.den ^ N`, block
uniformity holds for all `k ∈ Icc 1 (N + 1)` while the unguarded main lower bound fails strictly
at `i = 1`. -/
theorem counterexample_mainlowest_unguarded {eps : ℝ} (heps : 0 < eps)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ} (hN : 2 ≤ N)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : ℝ,
      0 < x ∧ x < 1 ∧ Irrational x ∧
      (∀ i, 1 ≤ i → GenContFract.cfDigit x i = 1 ∨ 12 ≤ GenContFract.cfDigit x i) ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
        let t := blockTime lam N t₀
        (∀ k ∈ Icc 1 (N + 1),
          |phi1List (cfBlock x (t k) (t (k - 1)))| <
            kappa1 * ((cfBlock x (t k) (t (k - 1))).length : ℝ) * eps ^ 5) ∧
        phi1 x (blockMaxIdx x (t 1) (t 0)) <
          (((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
              (∑ k ∈ Icc 2 N, (Real.sqrt (lam : ℝ)) ^ (k - 1) / blockCoeff x lam N t₀ k) +
            blockCoeff x lam N t₀ 1) *
          Real.sqrt ((t 0 : ℝ) * Real.log (t₀ : ℝ)) * μ := by
  obtain ⟨x, hx0, hx1, hirr, h12, hderiv, hall⟩ := counterexample_blocks_unguarded heps
  obtain ⟨T₀, hT₀⟩ := hall hlam0 hlam1 (by omega : 1 ≤ N) hμ
  refine ⟨x, hx0, hx1, hirr, h12, hderiv, T₀, fun t₀ ht₀ hdvd ↦ ?_⟩
  refine ⟨(hT₀ t₀ ht₀ hdvd).1, ?_⟩
  simpa using (hT₀ t₀ ht₀ hdvd).2.2 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)

end Papers.arxiv_2107_00461
