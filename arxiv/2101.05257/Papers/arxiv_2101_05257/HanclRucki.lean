module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angeliki Koutsoukou-Argyraki, Wenda Li,
   Lawrence C. Paulson, "Irrationality and Transcendence Criteria for Infinite Series in
   Isabelle/HOL", arXiv:2101.05257, https://arxiv.org/abs/2101.05257, DOI:
   https://doi.org/10.1080/10586458.2021.1980465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Roth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hančl–Rucki Transcendence Criteria for Infinite Series

This module formalizes Section 5 of Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson,
*Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL*
(`arXiv:2101.05257`), covering Roth's theorem on rational approximations to algebraic irrationals,
the two Hančl–Rucki transcendence criteria for infinite series, and the counterexample refuting the
universal `∀ A > 1` intermediate claim from the original 2005 proof.

All results are proved unconditionally under standard Lean axioms, using the formalized proof of
Roth's theorem via `PaperLib.NumberTheory.DiophantineApproximation.Roth`.

## Main declarations

- `Papers.«arxiv-2101.05257».roth_theorem_pair`: Roth's theorem in coprime integer-natural pair
  form, proved from `IsAlgebraic.finite_int_nat_abs_sub_div_le_rpow_neg`.
- `Papers.«arxiv-2101.05257».summable_of_liminf_gt_one`: geometric ratio summability under
  $\liminf_{k \to \infty} (\alpha_{k+1} / \alpha_k)(b_k / b_{k+1}) > 1$.
- `Papers.«arxiv-2101.05257».hancl_rucki_thm_2_1`: first Hančl–Rucki transcendence criterion.
- `Papers.«arxiv-2101.05257».summable_of_rpow_step_ge_add_one`: $p$-series comparison summability
  under $(\alpha_{k+1}/b_{k+1})^{1/(1+\varepsilon)} \ge (\alpha_k/b_k)^{1/(1+\varepsilon)} + 1$.
- `Papers.«arxiv-2101.05257».hancl_rucki_thm_2_2`: second Hančl–Rucki transcendence criterion.
- `Papers.«arxiv-2101.05257».counterexA`, `Papers.«arxiv-2101.05257».counterexA_transcendental`,
  `Papers.«arxiv-2101.05257».not_forall_gt_one_eventually_ratio_counterexA`: sequence satisfying all
  hypotheses of the first criterion while refuting the universal `∀ A > 1` ratio claim.
- `Papers.«arxiv-2101.05257».hancl_rucki_thm_2_1_witness`,
  `Papers.«arxiv-2101.05257».hancl_rucki_thm_2_2_witness`: concrete joint-satisfiability witnesses
  for both transcendence criteria.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.05257`), Section 5:

- Theorem 5.1 (`\cite[Theorem 2.1]{hanclrucki}`): `hancl_rucki_thm_2_1` (with summability in
  `summable_of_liminf_gt_one`).
- Theorem 5.2 (`\cite[Theorem 2.2]{hanclrucki}`): `hancl_rucki_thm_2_2` (with summability in
  `summable_of_rpow_step_ge_add_one`).
- Theorem 5.3 (`\cite{Roth}`): `roth_theorem_pair`.
- Section 5.2.2 ("A small issue in the original proof"): `counterexA`, `counterexA_limsup`,
  `counterexA_liminf`, `counterexA_transcendental`, `not_forall_gt_one_eventually_ratio_counterexA`.

## Formalization notes

None in `arXiv:2101.05257` itself; Section 5.2.2 of the paper documents and resolves a discrepancy
in Hančl and Rucki (2005, p. 534), formalized here via `counterexA` and
`not_forall_gt_one_eventually_ratio_counterexA`.
-/

public section

open Filter

namespace Papers.arxiv_2101_05257

/-! ### Roth's theorem in coprime pair form -/

/-- **Roth's theorem in coprime pair form**: if `a : ℝ` is algebraic over `ℚ` and irrational, and
infinitely many coprime integer-natural pairs `(p, q)` with `q > 0` satisfy
`|a - p / q| < 1 / q ^ κ`, then `κ ≤ 2`. -/
theorem roth_theorem_pair (a κ : ℝ) (halg : IsAlgebraic ℚ a) (hirr : Irrational a)
    (hinf : {pq : ℤ × ℕ | 0 < pq.2 ∧ pq.1.natAbs.Coprime pq.2 ∧
      |a - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ κ}.Infinite) : κ ≤ 2 := by
  by_contra! hκ
  have hε : 0 < (κ - 2) / 2 := by linarith
  obtain ⟨c, hc, hbound⟩ := halg.exists_pos_mul_rpow_neg_le_abs_sub_div hirr hε
  set Q : ℕ := ⌈(max c⁻¹ 1) ^ (2 / (κ - 2))⌉₊
  set P : ℤ := (⌈(|a| + 1) * (Q : ℝ)⌉₊ : ℤ)
  have hsub : {pq : ℤ × ℕ | 0 < pq.2 ∧ pq.1.natAbs.Coprime pq.2 ∧
      |a - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ κ} ⊆
      ↑((Finset.Icc (-P) P) ×ˢ (Finset.Icc 0 Q)) := by
    rintro ⟨p, q⟩ ⟨hq, -, hlt⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlow := hbound p q hq
    have hlt' : c * (q : ℝ) ^ (-(2 + (κ - 2) / 2)) < (q : ℝ) ^ (-κ) := by
      calc c * (q : ℝ) ^ (-(2 + (κ - 2) / 2)) ≤ |a - (p : ℝ) / (q : ℝ)| := hlow
        _ < 1 / (q : ℝ) ^ κ := hlt
        _ = (q : ℝ) ^ (-κ) := by rw [one_div, Real.rpow_neg hq_pos.le]
    have hq_pow_lt : (q : ℝ) ^ ((κ - 2) / 2) < c⁻¹ := by
      have hmul : c * (q : ℝ) ^ ((κ - 2) / 2) < 1 := by
        have hpos_pow : 0 < (q : ℝ) ^ κ := Real.rpow_pos_of_pos hq_pos κ
        have h1 := mul_lt_mul_of_pos_right hlt' hpos_pow
        rw [mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, neg_add_cancel,
          Real.rpow_zero, show -(2 + (κ - 2) / 2) + κ = (κ - 2) / 2 by ring] at h1
        exact h1
      rwa [mul_comm, ← lt_div_iff₀ hc, one_div] at hmul
    have hq_le_real : (q : ℝ) ≤ (max c⁻¹ 1) ^ (2 / (κ - 2)) := by
      have hle_max : (q : ℝ) ^ ((κ - 2) / 2) ≤ max c⁻¹ 1 :=
        hq_pow_lt.le.trans (le_max_left _ _)
      have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hle_max
        (by positivity : 0 ≤ 2 / (κ - 2))
      rw [← Real.rpow_mul hq_pos.le,
        show (κ - 2) / 2 * (2 / (κ - 2)) = 1 by field_simp [(by linarith : κ - 2 ≠ 0)],
        Real.rpow_one] at hpow_le
      exact hpow_le
    have hq_le : q ≤ Q := by
      exact_mod_cast hq_le_real.trans (Nat.le_ceil _)
    have hdiff_lt : |a - (p : ℝ) / (q : ℝ)| < 1 := by
      refine hlt.trans_le ?_
      rw [one_div]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq_ge1 (by linarith))
    have hpq_le : |(p : ℝ) / (q : ℝ)| ≤ |a| + 1 := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) a
      rw [abs_sub_comm] at this
      linarith
    have hp_le_real : |(p : ℝ)| ≤ (|a| + 1) * (Q : ℝ) := by
      rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpq_le
      exact hpq_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_le) (by positivity))
    have hp_abs : |p| ≤ P := by
      rw [← Int.cast_le (R := ℝ), Int.cast_abs]
      exact hp_le_real.trans (by exact_mod_cast Nat.le_ceil _)
    have hp_mem : p ∈ Finset.Icc (-P) P := Finset.mem_Icc.mpr (abs_le.mp hp_abs)
    exact Finset.mem_coe.mpr
      (Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨Nat.zero_le q, hq_le⟩⟩)
  exact (((Finset.Icc (-P) P) ×ˢ (Finset.Icc 0 Q)).finite_toSet.subset hsub).not_infinite hinf

/-! ### Common series-to-Roth transcendence reduction -/

private lemma range_succ_eq_Iic (n : ℕ) : Finset.range (n + 1) = Finset.Iic n := by
  ext x
  simp

private lemma partialProd_pos {a : ℕ → ℤ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    0 < ∏ i ∈ Finset.Iic k, (a i).natAbs :=
  Finset.prod_pos fun i _ ↦ Int.natAbs_pos.mpr (ha i).ne'

private lemma partialProd_cast_real {a : ℕ → ℤ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    ((∏ i ∈ Finset.Iic k, (a i).natAbs : ℕ) : ℝ) = ∏ i ∈ Finset.Iic k, (a i : ℝ) := by
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (ha i).le]

private lemma partialProd_cast_rat {a : ℕ → ℤ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    ((∏ i ∈ Finset.Iic k, (a i).natAbs : ℕ) : ℚ) = ∏ i ∈ Finset.Iic k, (a i : ℚ) := by
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (ha i).le]

private lemma partialSum_eq_rat_div (a b : ℕ → ℤ) (ha : ∀ n, 0 < a n) (k : ℕ) :
    let p : ℤ := ∑ i ∈ Finset.Iic k, b i * ∏ j ∈ (Finset.Iic k).erase i, a j
    let q : ℕ := ∏ i ∈ Finset.Iic k, (a i).natAbs
    ∑ i ∈ Finset.Iic k, (b i : ℚ) / (a i : ℚ) = (p : ℚ) / (q : ℚ) := by
  intro p q
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (partialProd_pos ha k).ne'
  rw [eq_div_iff hq0, Finset.sum_mul]
  have hp : (p : ℚ) = ∑ i ∈ Finset.Iic k, (b i : ℚ) *
      ∏ j ∈ (Finset.Iic k).erase i, (a j : ℚ) := by
    simp [p]
  rw [hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hai : (a i : ℚ) ≠ 0 := by exact_mod_cast (ha i).ne'
  have hprod : (a i : ℚ) * ∏ j ∈ (Finset.Iic k).erase i, (a j : ℚ) = (q : ℚ) := by
    rw [Finset.mul_prod_erase (Finset.Iic k) (fun j ↦ (a j : ℚ)) hi]
    exact (partialProd_cast_rat ha k).symm
  calc (b i : ℚ) / (a i : ℚ) * (q : ℚ)
      = (b i : ℚ) / (a i : ℚ) * ((a i : ℚ) * ∏ j ∈ (Finset.Iic k).erase i, (a j : ℚ)) := by
          rw [hprod]
    _ = (b i : ℚ) * ∏ j ∈ (Finset.Iic k).erase i, (a j : ℚ) := by
          field_simp [hai]

private lemma partialSum_strictMono {a b : ℕ → ℤ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) :
    StrictMono (fun k : ℕ ↦ ∑ i ∈ Finset.Iic k, (b i : ℚ) / (a i : ℚ)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← range_succ_eq_Iic (k + 1), ← range_succ_eq_Iic k]
  rw [Finset.sum_range_succ (n := k + 1)]
  have hpos : (0 : ℚ) < (b (k + 1) : ℚ) / (a (k + 1) : ℚ) :=
    div_pos (by exact_mod_cast hb (k + 1)) (by exact_mod_cast ha (k + 1))
  linarith

private lemma tail_pos_of_pos {a b : ℕ → ℤ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hsum : Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ))) (k : ℕ) :
    0 < (∑' i, (b i : ℝ) / (a i : ℝ)) - ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) := by
  have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
  rw [range_succ_eq_Iic k] at hsplit
  have htail :
      (∑' i, (b i : ℝ) / (a i : ℝ)) - ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) =
        ∑' i, (b (i + (k + 1)) : ℝ) / (a (i + (k + 1)) : ℝ) := by
    linarith
  rw [htail]
  refine Summable.tsum_pos ((summable_nat_add_iff (k + 1)).mpr hsum) (fun i ↦ ?_) 0 ?_
  · positivity [show (0 : ℝ) < a (i + (k + 1)) by exact_mod_cast ha _,
      show (0 : ℝ) < b (i + (k + 1)) by exact_mod_cast hb _]
  · exact div_pos (by exact_mod_cast hb (0 + (k + 1))) (by exact_mod_cast ha (0 + (k + 1)))

private lemma tendsto_partialProd_atTop {a : ℕ → ℤ} (ha : ∀ n, 0 < a n)
    (hunb : ∀ M : ℝ, ∃ k : ℕ, M < (a k : ℝ)) :
    Tendsto (fun k : ℕ ↦ ∏ i ∈ Finset.Iic k, (a i : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨k₀, hk₀⟩ := hunb M
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk₀_mem : k₀ ∈ Finset.Iic k := Finset.mem_Iic.mpr hk
  have h1 : ∀ i ∈ Finset.Iic k, (1 : ℝ) ≤ (a i : ℝ) := fun i _ ↦ by
    exact_mod_cast Int.add_one_le_of_lt (ha i)
  have hle : (a k₀ : ℝ) ≤ ∏ i ∈ Finset.Iic k, (a i : ℝ) := by
    calc (a k₀ : ℝ) = (a k₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (a k₀ : ℝ) * ∏ j ∈ (Finset.Iic k).erase k₀, (a j : ℝ) := by
          gcongr
          · exact_mod_cast (ha k₀).le
          · exact Finset.one_le_prod₀ fun j hj ↦ h1 j (Finset.erase_subset _ _ hj)
      _ = ∏ i ∈ Finset.Iic k, (a i : ℝ) :=
          Finset.mul_prod_erase (Finset.Iic k) (fun i ↦ (a i : ℝ)) hk₀_mem
  exact hk₀.le.trans hle

private lemma transcendental_of_series_frequently_lt
    {a b : ℕ → ℤ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hsum : Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ)))
    (hunb : ∀ M : ℝ, ∃ k : ℕ, M < (a k : ℝ))
    {κ : ℝ} (hκ : 2 < κ)
    (hfreq : ∃ᶠ k in atTop,
      (∑' i, (b i : ℝ) / (a i : ℝ)) - ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) <
        1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ) :
    Transcendental ℚ (∑' k, (b k : ℝ) / (a k : ℝ)) := by
  set α : ℝ := ∑' k, (b k : ℝ) / (a k : ℝ)
  set r : ℕ → ℚ := fun k ↦ ∑ i ∈ Finset.Iic k, (b i : ℚ) / (a i : ℚ)
  have hr_cast : ∀ k, (r k : ℝ) = ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) := fun k ↦ by
    simp [r]
  have hq_tend : Tendsto (fun k : ℕ ↦ ∏ i ∈ Finset.Iic k, (a i : ℝ)) atTop atTop :=
    tendsto_partialProd_atTop ha hunb
  have hirr : Irrational α := by
    rintro ⟨q₀, hq₀⟩
    have hq0_pos : (0 : ℝ) < q₀.den := by exact_mod_cast q₀.pos
    have hev_den : ∀ᶠ k in atTop, (q₀.den : ℝ) ≤ ∏ i ∈ Finset.Iic k, (a i : ℝ) :=
      hq_tend.eventually_ge_atTop (q₀.den : ℝ)
    obtain ⟨k, hlt, hden_le⟩ := (hfreq.and_eventually hev_den).exists
    set p : ℤ := ∑ i ∈ Finset.Iic k, b i * ∏ j ∈ (Finset.Iic k).erase i, a j
    set q : ℕ := ∏ i ∈ Finset.Iic k, (a i).natAbs
    have hq_pos : 0 < q := partialProd_pos ha k
    have hq_real : (q : ℝ) = ∏ i ∈ Finset.Iic k, (a i : ℝ) := partialProd_cast_real ha k
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hrk : (r k : ℝ) = (p : ℝ) / (q : ℝ) := by
      have hrat := partialSum_eq_rat_div a b ha k
      have hcast : ((r k : ℚ) : ℝ) = (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := congrArg ((↑) : ℚ → ℝ) hrat
      simpa using hcast
    have htail_pos : 0 < α - (r k : ℝ) := by
      rw [hr_cast k]
      exact tail_pos_of_pos ha hb hsum k
    have hdiff_int : 0 < q₀.num * (q : ℤ) - p * (q₀.den : ℤ) := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      have hα_eq : α = (q₀.num : ℝ) / (q₀.den : ℝ) := by
        rw [← hq₀, Rat.cast_def]
      have hmul : 0 < (α - (r k : ℝ)) * ((q₀.den : ℝ) * (q : ℝ)) := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hq0_ne : (q₀.den : ℝ) ≠ 0 := hq0_pos.ne'
      calc (0 : ℝ) < (α - (r k : ℝ)) * ((q₀.den : ℝ) * (q : ℝ)) := hmul
        _ = ((q₀.num : ℝ) / (q₀.den : ℝ) - (p : ℝ) / (q : ℝ)) * ((q₀.den : ℝ) * (q : ℝ)) := by
            rw [hα_eq, hrk]
        _ = (q₀.num : ℝ) * (q : ℝ) - (p : ℝ) * (q₀.den : ℝ) := by
            field_simp [hq0_ne, hq_ne]
    have h1_le : (1 : ℝ) ≤ (q₀.num : ℝ) * (q : ℝ) - (p : ℝ) * (q₀.den : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt hdiff_int
    have hlo : 1 / ((q₀.den : ℝ) * (q : ℝ)) ≤ α - (r k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hα_eq : α = (q₀.num : ℝ) / (q₀.den : ℝ) := by rw [← hq₀, Rat.cast_def]
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hq0_ne : (q₀.den : ℝ) ≠ 0 := hq0_pos.ne'
      calc (1 : ℝ) ≤ (q₀.num : ℝ) * (q : ℝ) - (p : ℝ) * (q₀.den : ℝ) := h1_le
        _ = (α - (r k : ℝ)) * ((q₀.den : ℝ) * (q : ℝ)) := by
            rw [hα_eq, hrk]; field_simp [hq0_ne, hq_ne]
    have hhi : α - (r k : ℝ) < 1 / (q : ℝ) ^ κ := by
      simpa [α, hr_cast k, hq_real] using hlt
    have hpow_lt : (q : ℝ) ^ κ < (q₀.den : ℝ) * (q : ℝ) := by
      have hlt_frac : 1 / ((q₀.den : ℝ) * (q : ℝ)) < 1 / (q : ℝ) ^ κ := hlo.trans_lt hhi
      exact (one_div_lt_one_div (by positivity : (0 : ℝ) < (q₀.den : ℝ) * (q : ℝ))
        (Real.rpow_pos_of_pos (Nat.cast_pos'.mpr hq_pos) κ)).mp hlt_frac
    have hsplit : (q : ℝ) ^ κ = (q : ℝ) * (q : ℝ) ^ (κ - 1) := by
      calc (q : ℝ) ^ κ = (q : ℝ) ^ (1 + (κ - 1)) := by ring_nf
        _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (κ - 1) := Real.rpow_add (by positivity) 1 (κ - 1)
        _ = (q : ℝ) * (q : ℝ) ^ (κ - 1) := by rw [Real.rpow_one]
    have hq_lt_den : (q : ℝ) ^ (κ - 1) < (q₀.den : ℝ) := by
      rw [hsplit] at hpow_lt
      exact lt_of_mul_lt_mul_left (hpow_lt.trans_eq (mul_comm _ _)) (by positivity)
    have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (κ - 1) :=
      Real.self_le_rpow_of_one_le hq_ge1 (by linarith)
    rw [← hq_real] at hden_le
    linarith [hq_le_pow.trans_lt hq_lt_den]
  intro halg
  have hS_inf : {k : ℕ | α - (r k : ℝ) < 1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨k, hk, hkN⟩ := (hfreq.and_eventually (eventually_ge_atTop (N + 1))).exists
    exact ⟨k, by simpa [α, hr_cast k] using hk, by omega⟩
  have hinj : Function.Injective (fun k : ℕ ↦ ((r k).num, (r k).den)) := by
    intro k₁ k₂ heq
    have hrat_eq : r k₁ = r k₂ := by
      rw [← Rat.num_div_den (r k₁), ← Rat.num_div_den (r k₂)]
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2]
    exact (partialSum_strictMono ha hb).injective hrat_eq
  have hinf_pairs :
      {pq : ℤ × ℕ | 0 < pq.2 ∧ pq.1.natAbs.Coprime pq.2 ∧
        |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ κ}.Infinite := by
    refine (hS_inf.image hinj.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    have htail_pos : 0 < α - (r k : ℝ) := by
      rw [hr_cast k]
      exact tail_pos_of_pos ha hb hsum k
    have hden_le : ((r k).den : ℝ) ≤ ∏ i ∈ Finset.Iic k, (a i : ℝ) := by
      set qk : ℕ := ∏ i ∈ Finset.Iic k, (a i).natAbs
      set pk : ℤ := ∑ i ∈ Finset.Iic k, b i * ∏ j ∈ (Finset.Iic k).erase i, a j
      have hrk_eq : r k = Rat.divInt pk (qk : ℤ) := by
        dsimp only [r]
        rw [partialSum_eq_rat_div a b ha k, Rat.divInt_eq_div, Int.cast_natCast]
      have hdvd : ((r k).den : ℤ) ∣ (qk : ℤ) := by
        rw [hrk_eq]
        exact Rat.den_dvd pk (qk : ℤ)
      have hden_nat_le : (r k).den ≤ qk :=
        Nat.le_of_dvd (partialProd_pos ha k) (Int.natCast_dvd_natCast.mp hdvd)
      rw [← partialProd_cast_real ha k]
      exact_mod_cast hden_nat_le
    have hden_pos : (0 : ℝ) < (r k).den := by exact_mod_cast (r k).pos
    have hpow_le : 1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ ≤ 1 / ((r k).den : ℝ) ^ κ := by
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hden_pos κ) ?_
      exact Real.rpow_le_rpow hden_pos.le hden_le (by linarith)
    refine ⟨(r k).pos, (r k).reduced, ?_⟩
    have hcast_rk : (((r k).num : ℝ) / ((r k).den : ℝ)) = (r k : ℝ) := by
      conv_rhs => rw [← Rat.num_div_den (r k)]
      simp
    rw [hcast_rk, abs_of_pos htail_pos]
    exact hk.trans_le hpow_le
  have hle : κ ≤ 2 := roth_theorem_pair α κ halg hirr hinf_pairs
  linarith

private lemma unbounded_of_limsup_div_rpow_eq_top
    {a b : ℕ → ℤ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {p : ℝ} (hp : 0 ≤ p)
    (hlimsup : Filter.limsup (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p) *
        (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop = ⊤) :
    ∀ M : ℝ, ∃ k : ℕ, M < (a k : ℝ) := by
  intro M
  set u : ℕ → ℝ := fun k ↦
    (a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p) * (1 / (b (k + 1) : ℝ))
  have hfreqM : ∃ᶠ k in atTop, ((max M 1 : ℝ) : EReal) < (u k : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hlimsup]; exact EReal.coe_lt_top _)
  obtain ⟨k, hk⟩ := hfreqM.exists
  have hku : max M 1 < u k := EReal.coe_lt_coe_iff.mp hk
  have hq_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Iic k, (a i : ℝ) :=
    Finset.one_le_prod₀ fun i _ ↦ by exact_mod_cast Int.add_one_le_of_lt (ha i)
  have hb_ge1 : (1 : ℝ) ≤ (b (k + 1) : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (hb (k + 1))
  have hpow_ge1 : (1 : ℝ) ≤ (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p :=
    Real.one_le_rpow hq_ge1 hp
  have hmul_ge1 : (1 : ℝ) ≤ (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p * (b (k + 1) : ℝ) :=
    one_le_mul_of_one_le_of_one_le hpow_ge1 hb_ge1
  have ha_eq : (a (k + 1) : ℝ) =
      u k * ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p * (b (k + 1) : ℝ)) := by
    have hb_ne : (b (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (hb (k + 1)).ne'
    have hp_ne : (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    simp only [u]; field_simp [hb_ne, hp_ne]
  refine ⟨k + 1, ?_⟩
  have h1 : max M 1 < (a (k + 1) : ℝ) := by
    rw [ha_eq]
    have hu_pos : 0 ≤ u k := by linarith [le_max_right M 1]
    calc max M 1 < u k := hku
      _ = u k * 1 := (mul_one _).symm
      _ ≤ u k * ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ p * (b (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_ge1 hu_pos
  exact (le_max_left M 1).trans_lt h1

private lemma exists_gt_one_eventually_ratio_lt_of_liminf_gt_one {a b : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hliminf : (1 : EReal) < Filter.liminf (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / (a k : ℝ) * ((b k : ℝ) / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop) :
    ∃ A : ℝ, 1 < A ∧ ∀ᶠ k in atTop,
      (b (k + 1) : ℝ) / (a (k + 1) : ℝ) < (1 / A) * ((b k : ℝ) / (a k : ℝ)) := by
  obtain ⟨c, hc1, hc_lim⟩ := exists_between hliminf
  have hc_ne_bot : c ≠ ⊥ := (lt_trans (EReal.bot_lt_coe 1) hc1).ne'
  have hc_ne_top : c ≠ ⊤ := hc_lim.ne_top
  lift c to ℝ using ⟨hc_ne_top, hc_ne_bot⟩
  have hc_gt : 1 < c := by exact_mod_cast hc1
  have hev := Filter.eventually_lt_of_lt_liminf hc_lim
  refine ⟨c, hc_gt, hev.mono fun k hk ↦ ?_⟩
  have hlt : c < (a (k + 1) : ℝ) / (a k : ℝ) * ((b k : ℝ) / (b (k + 1) : ℝ)) :=
    EReal.coe_lt_coe_iff.mp hk
  have ha0 : (0 : ℝ) < a k := by exact_mod_cast ha k
  have ha1 : (0 : ℝ) < a (k + 1) := by exact_mod_cast ha (k + 1)
  have hb0 : (0 : ℝ) < b k := by exact_mod_cast hb k
  have hb1 : (0 : ℝ) < b (k + 1) := by exact_mod_cast hb (k + 1)
  have hc0 : 0 < c := by linarith
  have h1 : c * ((a k : ℝ) * (b (k + 1) : ℝ)) < (a (k + 1) : ℝ) * (b k : ℝ) := by
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos ha0 hb1)] at hlt
    exact hlt
  rw [one_div, inv_mul_eq_div, div_div, div_lt_div_iff₀ ha1 (mul_pos ha0 hc0)]
  nlinarith

/-- **Summability under a strict ratio limit inferior**: if `a, b : ℕ → ℤ` are positive and
`liminf_{k → ∞} ((a (k + 1) / a k) * (b k / b (k + 1))) > 1`, then `∑' k, b k / a k` is
summable. -/
theorem summable_of_liminf_gt_one (a b : ℕ → ℤ) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hliminf : (1 : EReal) < Filter.liminf (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / (a k : ℝ) * ((b k : ℝ) / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop) :
    Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ)) := by
  obtain ⟨A, hA, hev⟩ := exists_gt_one_eventually_ratio_lt_of_liminf_gt_one ha hb hliminf
  refine summable_of_ratio_norm_eventually_le (r := 1 / A)
    (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hA) (hev.mono fun k hk ↦ ?_)
  have ha0 : (0 : ℝ) < a k := by exact_mod_cast ha k
  have ha1 : (0 : ℝ) < a (k + 1) := by exact_mod_cast ha (k + 1)
  have hb0 : (0 : ℝ) < b k := by exact_mod_cast hb k
  have hb1 : (0 : ℝ) < b (k + 1) := by exact_mod_cast hb (k + 1)
  rw [Real.norm_of_nonneg (div_pos hb1 ha1).le, Real.norm_of_nonneg (div_pos hb0 ha0).le]
  exact hk.le

private lemma tail_le_of_eventually_ratio_lt {a b : ℕ → ℤ}
    (hsum : Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ))) {A : ℝ} (hA : 1 < A)
    {N : ℕ} (hN : ∀ k ≥ N, (b (k + 1) : ℝ) / (a (k + 1) : ℝ) ≤ (1 / A) * ((b k : ℝ) / (a k : ℝ))) :
    ∀ n ≥ N, ∑' j, (b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ) ≤
      (1 - 1 / A)⁻¹ * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
  intro n hn
  set r : ℝ := 1 / A
  have hr0 : 0 ≤ r := div_nonneg zero_le_one (by linarith)
  have hr1 : r < 1 := by simpa [r, one_div] using inv_lt_one_of_one_lt₀ hA
  have hgeom : ∀ j : ℕ, (b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ) ≤
      r ^ j * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : j + (n + 1) ≥ N := by omega
      calc (b ((j + 1) + (n + 1)) : ℝ) / (a ((j + 1) + (n + 1)) : ℝ)
          = (b ((j + (n + 1)) + 1) : ℝ) / (a ((j + (n + 1)) + 1) : ℝ) := by ring_nf
        _ ≤ r * ((b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ)) := hN _ hj
        _ ≤ r * (r ^ j * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (j + 1) * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by rw [pow_succ']; ring
  have hsum_tail : Summable (fun j : ℕ ↦ (b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ)) :=
    (summable_nat_add_iff (n + 1)).mpr hsum
  have hsum_geom : Summable (fun j : ℕ ↦ r ^ j * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ))) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right _
  calc ∑' j, (b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ)
      ≤ ∑' j, r ^ j * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) :=
        hsum_tail.tsum_le_tsum hgeom hsum_geom
    _ = (∑' j : ℕ, r ^ j) * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := tsum_mul_right
    _ = (1 - r)⁻¹ * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
        rw [tsum_geometric_of_lt_one hr0 hr1]

/-- **First Hančl–Rucki transcendence criterion**: if `δ > 0`, `a, b : ℕ → ℤ` are positive,
`limsup_{k → ∞} a(k+1) / ((∏ i ≤ k, a i) ^ (2 + δ) * b(k+1)) = ⊤`, and
`liminf_{k → ∞} ((a(k+1) / a k) * (b k / b(k+1))) > 1`, then `∑' k, b k / a k` is transcendental
over `ℚ`. -/
theorem hancl_rucki_thm_2_1 (δ : ℝ) (a b : ℕ → ℤ) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hδ : 0 < δ)
    (hlimsup : Filter.limsup (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ)) *
        (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop = ⊤)
    (hliminf : (1 : EReal) < Filter.liminf (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / (a k : ℝ) * ((b k : ℝ) / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop) :
    Transcendental ℚ (∑' k, (b k : ℝ) / (a k : ℝ)) := by
  have hsum : Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ)) :=
    summable_of_liminf_gt_one a b ha hb hliminf
  obtain ⟨A, hA, hev⟩ := exists_gt_one_eventually_ratio_lt_of_liminf_gt_one ha hb hliminf
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  set C : ℝ := (1 - 1 / A)⁻¹
  have hC_pos : 0 < C := by
    have hr1 : 1 / A < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hA
    exact inv_pos.mpr (sub_pos.mpr hr1)
  have htail : ∀ n ≥ N, ∑' j, (b (j + (n + 1)) : ℝ) / (a (j + (n + 1)) : ℝ) ≤
      C * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) :=
    tail_le_of_eventually_ratio_lt hsum hA fun k hk ↦ (hN k hk).le
  set u : ℕ → ℝ := fun k ↦
    (a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ)) * (1 / (b (k + 1) : ℝ))
  have hunb : ∀ M : ℝ, ∃ k : ℕ, M < (a k : ℝ) :=
    unbounded_of_limsup_div_rpow_eq_top ha hb (by linarith) hlimsup
  have hfreqC : ∃ᶠ k in atTop, (C : EReal) < (u k : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hlimsup]; exact EReal.coe_lt_top C)
  refine transcendental_of_series_frequently_lt ha hb hsum hunb (by linarith : 2 < 2 + δ) ?_
  refine (hfreqC.and_eventually (eventually_ge_atTop N)).mono fun k ⟨hkC, hkN⟩ ↦ ?_
  have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
  rw [range_succ_eq_Iic k] at hsplit
  have htail_eq :
      (∑' i, (b i : ℝ) / (a i : ℝ)) - ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) =
        ∑' j, (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ) := by
    linarith
  rw [htail_eq]
  have huC : C < u k := EReal.coe_lt_coe_iff.mp hkC
  have hq_pos : 0 < ∏ i ∈ Finset.Iic k, (a i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast ha i
  have hpow_pos : 0 < (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ) :=
    Real.rpow_pos_of_pos hq_pos (2 + δ)
  have ha1 : (0 : ℝ) < a (k + 1) := by exact_mod_cast ha (k + 1)
  have hb1 : (0 : ℝ) < b (k + 1) := by exact_mod_cast hb (k + 1)
  have hC_lt : C * ((b (k + 1) : ℝ) / (a (k + 1) : ℝ)) <
      1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ) := by
    have hprod_eq : C * ((b (k + 1) : ℝ) / (a (k + 1) : ℝ)) =
        (C / u k) * (1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ)) := by
      simp only [u]; field_simp [ha1.ne', hb1.ne', hpow_pos.ne']
    rw [hprod_eq]
    have hcu : C / u k < 1 := (div_lt_one (hC_pos.trans huC)).mpr huC
    simpa [one_mul] using mul_lt_mul_of_pos_right hcu (one_div_pos.mpr hpow_pos)
  exact (htail k hkN).trans_lt hC_lt

/-! ### Second Hančl–Rucki transcendence criterion -/

/-- **Summability under polynomial-type root growth**: if `ε > 0`, `a, b : ℕ → ℤ` are positive, and
eventually `((a (k + 1) / b (k + 1)) ^ (1 / (1 + ε))) ≥ ((a k / b k) ^ (1 / (1 + ε))) + 1`, then
`∑' k, b k / a k` is summable. -/
theorem summable_of_rpow_step_ge_add_one (ε : ℝ) (a b : ℕ → ℤ)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hε : 0 < ε)
    (hstep : ∀ᶠ k in Filter.atTop,
      ((a (k + 1) : ℝ) / (b (k + 1) : ℝ)) ^ (1 / (1 + ε)) ≥
        ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε)) + 1) :
    Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ)) := by
  rw [eventually_atTop] at hstep
  obtain ⟨t, ht⟩ := hstep
  set y : ℕ → ℝ := fun k ↦ ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε))
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by
    refine Real.rpow_pos_of_pos (div_pos ?_ ?_) _
    · exact_mod_cast ha k
    · exact_mod_cast hb k
  have hy_step : ∀ j : ℕ, y t + (j : ℝ) ≤ y (t + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have htj := ht (t + j) (Nat.le_add_right t j)
      have hj_eq : t + (j + 1) = (t + j) + 1 := by ring
      rw [hj_eq]
      calc y t + ((j + 1 : ℕ) : ℝ) = (y t + (j : ℝ)) + 1 := by push_cast; ring
        _ ≤ y (t + j) + 1 := by linarith
        _ ≤ y ((t + j) + 1) := htj
  have hcomp : Summable (fun j : ℕ ↦ 1 / |(j : ℝ) + y t| ^ (1 + ε)) :=
    (Real.summable_one_div_nat_add_rpow (y t) (1 + ε)).mpr (by linarith)
  rw [← summable_nat_add_iff t]
  refine hcomp.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
  · positivity [show (0 : ℝ) < a (j + t) by exact_mod_cast ha _,
      show (0 : ℝ) < b (j + t) by exact_mod_cast hb _]
  · have ha_pos : (0 : ℝ) < a (j + t) := by exact_mod_cast ha (j + t)
    have hb_pos : (0 : ℝ) < b (j + t) := by exact_mod_cast hb (j + t)
    have hsum_pos : 0 < (j : ℝ) + y t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) (hy_pos t)
    rw [abs_of_pos hsum_pos]
    have hle_y : (j : ℝ) + y t ≤ y (j + t) := by
      simpa [add_comm] using hy_step j
    have hpow_le : ((j : ℝ) + y t) ^ (1 + ε) ≤ (y (j + t)) ^ (1 + ε) :=
      Real.rpow_le_rpow hsum_pos.le hle_y (by linarith)
    have hy_pow : (y (j + t)) ^ (1 + ε) = (a (j + t) : ℝ) / (b (j + t) : ℝ) := by
      simp only [y]
      rw [← Real.rpow_mul (div_pos ha_pos hb_pos).le, one_div_mul_cancel (by linarith),
        Real.rpow_one]
    rw [hy_pow] at hpow_le
    calc (b (j + t) : ℝ) / (a (j + t) : ℝ)
        = 1 / ((a (j + t) : ℝ) / (b (j + t) : ℝ)) := by field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ 1 / ((j : ℝ) + y t) ^ (1 + ε) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hsum_pos (1 + ε)) hpow_le

private lemma rpow_neg_sub_succ_ge (ε x : ℝ) (hε : 0 < ε) (hx : 0 < x) :
    ε / (x + 1) ^ (1 + ε) ≤ x ^ (-ε) - (x + 1) ^ (-ε) := by
  have hx1 : 0 < x + 1 := by positivity
  have hfrac : 0 < x / (x + 1) := div_pos hx hx1
  have hexp1 : x / (x + 1) ≤ Real.exp (-1 / (x + 1)) := by
    have h1 : -1 / (x + 1) + 1 = x / (x + 1) := by field_simp [hx1.ne']; ring
    linarith [Real.add_one_le_exp (-1 / (x + 1))]
  have hlog : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
    have hle := (Real.log_le_iff_le_exp hfrac).mpr hexp1
    rw [Real.log_div hx.ne' hx1.ne', neg_div] at hle
    rw [Real.log_div hx1.ne' hx.ne']
    linarith
  have hexp2 : 1 + ε / (x + 1) ≤ ((x + 1) / x) ^ ε := by
    rw [Real.rpow_def_of_pos (div_pos hx1 hx)]
    calc 1 + ε / (x + 1) = ε * (1 / (x + 1)) + 1 := by ring
      _ ≤ ε * Real.log ((x + 1) / x) + 1 := by gcongr
      _ ≤ Real.exp (ε * Real.log ((x + 1) / x)) := by
          linarith [Real.add_one_le_exp (ε * Real.log ((x + 1) / x))]
      _ = Real.exp (Real.log ((x + 1) / x) * ε) := by rw [mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.rpow_pos_of_pos hx1 (-ε)).le
  have hlhs : (x + 1) ^ (-ε) * (1 + ε / (x + 1)) = (x + 1) ^ (-ε) + ε / (x + 1) ^ (1 + ε) := by
    rw [mul_add, mul_one, mul_div_assoc', Real.rpow_neg hx1.le, Real.rpow_add hx1 1 ε,
      Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hx1 ε).ne', hx1.ne']
  have hrhs : (x + 1) ^ (-ε) * ((x + 1) / x) ^ ε = x ^ (-ε) := by
    rw [Real.div_rpow hx1.le hx.le, Real.rpow_neg hx1.le, Real.rpow_neg hx.le]
    field_simp [(Real.rpow_pos_of_pos hx1 ε).ne', (Real.rpow_pos_of_pos hx ε).ne']
  linarith [hmul, hlhs, hrhs]

private lemma tsum_one_div_add_rpow_le (ε Y : ℝ) (hε : 0 < ε) (hY : 1 ≤ Y) :
    ∑' j : ℕ, 1 / (Y + (j : ℝ)) ^ (1 + ε) ≤ (1 + 1 / ε) * Y ^ (-ε) := by
  have hY_pos : 0 < Y := by positivity
  have hsum : Summable (fun j : ℕ ↦ 1 / (Y + (j : ℝ)) ^ (1 + ε)) := by
    have hcomp := (Real.summable_one_div_nat_add_rpow Y (1 + ε)).mpr (by linarith)
    refine hcomp.congr fun j ↦ ?_
    have hpos : 0 < (j : ℝ) + Y := by positivity
    rw [abs_of_pos hpos, add_comm]
  have hpartial : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, 1 / (Y + (j : ℝ) + 1) ^ (1 + ε) ≤ Y ^ (-ε) / ε := by
    intro M
    have hterm : ∀ j : ℕ,
        1 / (Y + (j : ℝ) + 1) ^ (1 + ε) ≤
          ((Y + (j : ℝ)) ^ (-ε) - (Y + ((j + 1 : ℕ) : ℝ)) ^ (-ε)) / ε := fun j ↦ by
      have hj := rpow_neg_sub_succ_ge ε (Y + (j : ℝ)) hε (by positivity)
      rw [le_div_iff₀ hε]
      calc 1 / (Y + (j : ℝ) + 1) ^ (1 + ε) * ε
          = ε / (Y + (j : ℝ) + 1) ^ (1 + ε) := by ring
        _ ≤ (Y + (j : ℝ)) ^ (-ε) - (Y + (j : ℝ) + 1) ^ (-ε) := hj
        _ = (Y + (j : ℝ)) ^ (-ε) - (Y + ((j + 1 : ℕ) : ℝ)) ^ (-ε) := by push_cast; ring_nf
    have htelescope : ∀ M : ℕ,
        ∑ j ∈ Finset.range M, ((Y + (j : ℝ)) ^ (-ε) - (Y + ((j + 1 : ℕ) : ℝ)) ^ (-ε)) =
          Y ^ (-ε) - (Y + (M : ℝ)) ^ (-ε) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    calc ∑ j ∈ Finset.range M, 1 / (Y + (j : ℝ) + 1) ^ (1 + ε)
        ≤ ∑ j ∈ Finset.range M, ((Y + (j : ℝ)) ^ (-ε) - (Y + ((j + 1 : ℕ) : ℝ)) ^ (-ε)) / ε :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j ∈ Finset.range M, ((Y + (j : ℝ)) ^ (-ε) - (Y + ((j + 1 : ℕ) : ℝ)) ^ (-ε))) / ε :=
          (Finset.sum_div _ _ _).symm
      _ = (Y ^ (-ε) - (Y + (M : ℝ)) ^ (-ε)) / ε := by rw [htelescope M]
      _ ≤ Y ^ (-ε) / ε := by
          gcongr
          linarith [Real.rpow_nonneg (by positivity : 0 ≤ Y + (M : ℝ)) (-ε)]
  have hshift_le : ∑' j : ℕ, 1 / (Y + (j : ℝ) + 1) ^ (1 + ε) ≤ Y ^ (-ε) / ε :=
    Real.tsum_le_of_sum_range_le (fun j ↦ by positivity) hpartial
  have hsplit := hsum.tsum_eq_zero_add
  have h0_le : 1 / Y ^ (1 + ε) ≤ Y ^ (-ε) := by
    rw [one_div, ← Real.rpow_neg hY_pos.le, neg_add']
    calc Y ^ (-1 - ε) = Y ^ (-1 : ℝ) * Y ^ (-ε) := Real.rpow_add hY_pos (-1) (-ε)
      _ ≤ 1 * Y ^ (-ε) := by
          gcongr
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ hY
      _ = Y ^ (-ε) := one_mul _
  calc ∑' j : ℕ, 1 / (Y + (j : ℝ)) ^ (1 + ε)
      = 1 / Y ^ (1 + ε) + ∑' j : ℕ, 1 / (Y + ((j + 1 : ℕ) : ℝ)) ^ (1 + ε) := by
          simpa using hsplit
    _ = 1 / Y ^ (1 + ε) + ∑' j : ℕ, 1 / (Y + (j : ℝ) + 1) ^ (1 + ε) := by
          congr 1; refine tsum_congr fun j ↦ ?_; push_cast; ring_nf
    _ ≤ Y ^ (-ε) + Y ^ (-ε) / ε := add_le_add h0_le hshift_le
    _ = (1 + 1 / ε) * Y ^ (-ε) := by ring

/-- **Second Hančl–Rucki transcendence criterion**: if `δ, ε > 0`, `a, b : ℕ → ℤ` are positive,
`limsup_{k → ∞} a(k+1) / ((∏ i ≤ k, a i) ^ (2 + 2 / ε + δ) * b(k+1)) = ⊤`, and eventually
`((a (k + 1) / b (k + 1)) ^ (1 / (1 + ε))) ≥ ((a k / b k) ^ (1 / (1 + ε))) + 1`, then
`∑' k, b k / a k` is transcendental over `ℚ`. -/
theorem hancl_rucki_thm_2_2 (δ ε : ℝ) (a b : ℕ → ℤ) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hlimsup : Filter.limsup (fun k : ℕ ↦
      (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ)) *
        (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) atTop = ⊤)
    (hstep : ∀ᶠ k in Filter.atTop,
      ((a (k + 1) : ℝ) / (b (k + 1) : ℝ)) ^ (1 / (1 + ε)) ≥
        ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε)) + 1) :
    Transcendental ℚ (∑' k, (b k : ℝ) / (a k : ℝ)) := by
  have hsum : Summable (fun k : ℕ ↦ (b k : ℝ) / (a k : ℝ)) :=
    summable_of_rpow_step_ge_add_one ε a b ha hb hε hstep
  rw [eventually_atTop] at hstep
  obtain ⟨t, ht⟩ := hstep
  set y : ℕ → ℝ := fun k ↦ ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε))
  set v : ℕ → ℝ := fun k ↦
    (a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ)) *
      (1 / (b (k + 1) : ℝ))
  have hunb : ∀ M : ℝ, ∃ k : ℕ, M < (a k : ℝ) :=
    unbounded_of_limsup_div_rpow_eq_top ha hb (by positivity) hlimsup
  set γ : ℝ := ε / (1 + ε)
  have hγ_pos : 0 < γ := div_pos hε (by linarith)
  set κ : ℝ := 2 + ε * δ / (1 + ε)
  have hκ_gt : 2 < κ := by
    have hpos : 0 < ε * δ / (1 + ε) := div_pos (mul_pos hε hδ) (by linarith)
    linarith
  set M : ℝ := (1 + 1 / ε) ^ ((1 + ε) / ε)
  have hM_pos : 0 < M := by positivity
  have hfreqM : ∃ᶠ k in atTop, (M : EReal) < (v k : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hlimsup]; exact EReal.coe_lt_top M)
  refine transcendental_of_series_frequently_lt ha hb hsum hunb hκ_gt ?_
  refine (hfreqM.and_eventually (eventually_ge_atTop t)).mono fun k ⟨hkM, hkt⟩ ↦ ?_
  have hk_step : ∀ j : ℕ, y (k + 1) + (j : ℝ) ≤ y (j + (k + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : j + (k + 1) ≥ t := by omega
      have htj := ht (j + (k + 1)) hj
      have hj_eq : (j + 1) + (k + 1) = (j + (k + 1)) + 1 := by ring
      rw [hj_eq]
      calc y (k + 1) + ((j + 1 : ℕ) : ℝ) = (y (k + 1) + (j : ℝ)) + 1 := by push_cast; ring
        _ ≤ y (j + (k + 1)) + 1 := by linarith
        _ ≤ y ((j + (k + 1)) + 1) := htj
  have hy_k_pos : 0 < y k := Real.rpow_pos_of_pos
    (div_pos (by exact_mod_cast ha k) (by exact_mod_cast hb k)) _
  have hy_ge1 : 1 ≤ y (k + 1) := by linarith [ht k hkt]
  have hterm_le : ∀ j : ℕ,
      (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ) ≤
        1 / (y (k + 1) + (j : ℝ)) ^ (1 + ε) := fun j ↦ by
    have ha_pos : (0 : ℝ) < a (j + (k + 1)) := by exact_mod_cast ha (j + (k + 1))
    have hb_pos : (0 : ℝ) < b (j + (k + 1)) := by exact_mod_cast hb (j + (k + 1))
    have hbase_pos : 0 < y (k + 1) + (j : ℝ) := by positivity
    have hpow : (y (k + 1) + (j : ℝ)) ^ (1 + ε) ≤ (y (j + (k + 1))) ^ (1 + ε) :=
      Real.rpow_le_rpow hbase_pos.le (hk_step j) (by linarith)
    have hypow : (y (j + (k + 1))) ^ (1 + ε) = (a (j + (k + 1)) : ℝ) / (b (j + (k + 1)) : ℝ) := by
      simp only [y]
      rw [← Real.rpow_mul (div_pos ha_pos hb_pos).le, one_div_mul_cancel (by linarith),
        Real.rpow_one]
    rw [hypow] at hpow
    calc (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ)
        = 1 / ((a (j + (k + 1)) : ℝ) / (b (j + (k + 1)) : ℝ)) := by
            field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ 1 / (y (k + 1) + (j : ℝ)) ^ (1 + ε) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hbase_pos (1 + ε)) hpow
  have hsum_tail : Summable (fun j : ℕ ↦ (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ)) :=
    (summable_nat_add_iff (k + 1)).mpr hsum
  have hsum_dom : Summable (fun j : ℕ ↦ 1 / (y (k + 1) + (j : ℝ)) ^ (1 + ε)) := by
    have hcomp := (Real.summable_one_div_nat_add_rpow (y (k + 1)) (1 + ε)).mpr (by linarith)
    refine hcomp.congr fun j ↦ ?_
    have hpos : 0 < (j : ℝ) + y (k + 1) := by positivity
    rw [abs_of_pos hpos, add_comm]
  have htail_bound :
      ∑' j, (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ) ≤
        (1 + 1 / ε) * (y (k + 1)) ^ (-ε) :=
    (hsum_tail.tsum_le_tsum hterm_le hsum_dom).trans
      (tsum_one_div_add_rpow_le ε (y (k + 1)) hε hy_ge1)
  have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
  rw [range_succ_eq_Iic k] at hsplit
  have htail_eq :
      (∑' i, (b i : ℝ) / (a i : ℝ)) - ∑ i ∈ Finset.Iic k, (b i : ℝ) / (a i : ℝ) =
        ∑' j, (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ) := by
    linarith
  rw [htail_eq]
  have ha1 : (0 : ℝ) < a (k + 1) := by exact_mod_cast ha (k + 1)
  have hb1 : (0 : ℝ) < b (k + 1) := by exact_mod_cast hb (k + 1)
  have hq_pos : 0 < ∏ i ∈ Finset.Iic k, (a i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast ha i
  have hvk : M < v k := EReal.coe_lt_coe_iff.mp hkM
  have hy_pow_eq : (y (k + 1)) ^ (-ε) =
      ((b (k + 1) : ℝ) / (a (k + 1) : ℝ)) ^ γ := by
    simp only [y]
    have hdiv_pos : 0 < (a (k + 1) : ℝ) / (b (k + 1) : ℝ) := div_pos ha1 hb1
    rw [← Real.rpow_mul hdiv_pos.le,
      show 1 / (1 + ε) * -ε = -γ by simp [γ]; ring,
      Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le, inv_div]
  have hratio_eq : (b (k + 1) : ℝ) / (a (k + 1) : ℝ) =
      (v k)⁻¹ * ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ))⁻¹ := by
    have hp_ne : (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ) ≠ 0 :=
      (Real.rpow_pos_of_pos hq_pos _).ne'
    simp only [v]; field_simp [ha1.ne', hb1.ne', hp_ne]
  have hvk_pos : 0 < v k := hM_pos.trans hvk
  have hp_pos : 0 < (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ) :=
    Real.rpow_pos_of_pos hq_pos _
  have hexp_eq : (2 + 2 / ε + δ) * γ = κ := by
    simp only [γ, κ]
    field_simp [hε.ne', (by linarith : 1 + ε ≠ 0)]
    ring
  have hpow_rewrite : ((b (k + 1) : ℝ) / (a (k + 1) : ℝ)) ^ γ =
      (v k) ^ (-γ) * (1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ) := by
    rw [hratio_eq, Real.mul_rpow (inv_nonneg.mpr hvk_pos.le) (inv_nonneg.mpr hp_pos.le)]
    congr 1
    · rw [Real.inv_rpow hvk_pos.le, Real.rpow_neg hvk_pos.le]
    · rw [Real.inv_rpow hp_pos.le, ← Real.rpow_mul hq_pos.le, hexp_eq, one_div]
  have hcoeff_lt : (1 + 1 / ε) * (v k) ^ (-γ) < 1 := by
    have h1ε_pos : 0 < 1 + 1 / ε := by positivity
    have hM_lt_pow : (1 + 1 / ε) < (v k) ^ γ := by
      have hpow_lt := Real.rpow_lt_rpow hM_pos.le hvk hγ_pos
      have hM_γ : M ^ γ = 1 + 1 / ε := by
        simp only [M, γ]
        rw [← Real.rpow_mul h1ε_pos.le,
          show (1 + ε) / ε * (ε / (1 + ε)) = 1 by field_simp [hε.ne', (by linarith : 1 + ε ≠ 0)],
          Real.rpow_one]
      rwa [hM_γ] at hpow_lt
    rw [Real.rpow_neg hvk_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hvk_pos γ)]
    exact hM_lt_pow
  calc ∑' j, (b (j + (k + 1)) : ℝ) / (a (j + (k + 1)) : ℝ)
      ≤ (1 + 1 / ε) * (y (k + 1)) ^ (-ε) := htail_bound
    _ = ((1 + 1 / ε) * (v k) ^ (-γ)) * (1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ) := by
        rw [hy_pow_eq, hpow_rewrite]; ring
    _ < 1 * (1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ) := by
        exact mul_lt_mul_of_pos_right hcoeff_lt
          (one_div_pos.mpr (Real.rpow_pos_of_pos hq_pos κ))
    _ = 1 / (∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ κ := one_mul _

/-! ### Section 5.2.2 counterexample to the universal `∀ A > 1` claim -/

private noncomputable def counterexAux (δ : ℝ) : ℕ → ℤ × ℤ
  | 0 => (2, 2)
  | k + 1 =>
    let prev := counterexAux δ k
    let next : ℤ := if k % 2 = 1 then (k + 1 : ℤ) * prev.2 ^ ⌈2 + δ⌉₊ else 2 * prev.1
    (next, prev.2 * next)

/-- Recursive integer sequence used as a counterexample to the universal ratio step claim:
`counterexA δ 0 = 2`, `counterexA δ (k + 1) = (k + 1) * (∏ i ≤ k, counterexA δ i) ^ ⌈2 + δ⌉₊`
when `k` is odd, and `counterexA δ (k + 1) = 2 * counterexA δ k` when `k` is even. -/
noncomputable def counterexA (δ : ℝ) (n : ℕ) : ℤ := (counterexAux δ n).1

private lemma counterexAux_snd (δ : ℝ) (n : ℕ) :
    (counterexAux δ n).2 = ∏ i ∈ Finset.Iic n, counterexA δ i := by
  induction n with
  | zero =>
    rw [← range_succ_eq_Iic 0]
    simp [counterexAux, counterexA]
  | succ k ih =>
    rw [← range_succ_eq_Iic (k + 1), Finset.prod_range_succ, range_succ_eq_Iic k, ← ih]
    rfl

@[simp]
theorem counterexA_zero (δ : ℝ) : counterexA δ 0 = 2 := by
  simp [counterexA, counterexAux]

/-- Odd-step recurrence for `counterexA`: when `k` is odd, `counterexA δ (k + 1)` equals
`(k + 1) * (∏ i ≤ k, counterexA δ i) ^ ⌈2 + δ⌉₊`. -/
theorem counterexA_succ_odd (δ : ℝ) {k : ℕ} (hk : k % 2 = 1) :
    counterexA δ (k + 1) = (k + 1 : ℤ) * (∏ i ∈ Finset.Iic k, counterexA δ i) ^ ⌈2 + δ⌉₊ := by
  simp [counterexA, counterexAux, hk, counterexAux_snd]

/-- Even-step recurrence for `counterexA`: when `k` is even, `counterexA δ (k + 1)` equals
`2 * counterexA δ k`. -/
theorem counterexA_succ_even (δ : ℝ) {k : ℕ} (hk : k % 2 ≠ 1) :
    counterexA δ (k + 1) = 2 * counterexA δ k := by
  simp [counterexA, counterexAux, hk]

/-- Lower bound on `counterexA`: every term `counterexA δ n` is at least `2`. -/
theorem counterexA_ge_two (δ : ℝ) (n : ℕ) : 2 ≤ counterexA δ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      by_cases hk : k % 2 = 1
      · rw [counterexA_succ_odd δ hk]
        have hk1 : (2 : ℤ) ≤ (k + 1 : ℤ) := by omega
        have hprod : (1 : ℤ) ≤ ∏ i ∈ Finset.Iic k, counterexA δ i :=
          Finset.one_le_prod₀ fun i hi ↦ by
            have := ih i (Nat.lt_succ_of_le (Finset.mem_Iic.mp hi))
            omega
        have hpow : (1 : ℤ) ≤ (∏ i ∈ Finset.Iic k, counterexA δ i) ^ ⌈2 + δ⌉₊ :=
          one_le_pow₀ hprod
        nlinarith
      · rw [counterexA_succ_even δ hk]
        have := ih k (Nat.lt_succ_self k)
        omega

/-- Positivity of `counterexA`: every term `counterexA δ n` is strictly positive. -/
theorem counterexA_pos (δ : ℝ) (n : ℕ) : 0 < counterexA δ n := by
  linarith [counterexA_ge_two δ n]

/-- For every `δ : ℝ`, the sequence `counterexA δ` and numerator sequence `1` satisfy
`limsup_{k → ∞} counterexA δ (k + 1) / ((∏ i ≤ k, counterexA δ i) ^ (2 + δ) * 1) = ⊤`
in `EReal`. -/
theorem counterexA_limsup (δ : ℝ) :
    Filter.limsup (fun k : ℕ ↦
      (((counterexA δ (k + 1) : ℝ) /
        ((∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (2 + δ)) *
          (1 / ((1 : ℤ) : ℝ)) : ℝ) : EReal)) Filter.atTop = ⊤ := by
  rw [eq_top_iff, le_limsup_iff]
  intro y hy
  rcases eq_bot_or_bot_lt y with rfl | hy_bot
  · exact Frequently.of_forall fun k ↦ EReal.bot_lt_coe _
  have hy_top : y ≠ ⊤ := hy.ne
  lift y to ℝ using ⟨hy_top, hy_bot.ne'⟩
  rw [frequently_atTop]
  intro N
  set m : ℕ := N + ⌈max y 0⌉₊
  set k : ℕ := 2 * m + 1
  have hkN : N ≤ k := by omega
  have hodd : k % 2 = 1 := by omega
  refine ⟨k, hkN, EReal.coe_lt_coe_iff.mpr ?_⟩
  have hP_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ) :=
    Finset.one_le_prod₀ fun i _ ↦ by
      have := counterexA_ge_two δ i
      exact_mod_cast (by omega : (1 : ℤ) ≤ counterexA δ i)
  have hP_pos : 0 < ∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ) := by linarith
  have hceil_ge : 2 + δ ≤ (⌈2 + δ⌉₊ : ℝ) := Nat.le_ceil (2 + δ)
  have hpow_le : (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (2 + δ) ≤
      (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ ⌈2 + δ⌉₊ := by
    calc (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (2 + δ)
        ≤ (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (⌈2 + δ⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP_ge1 hceil_ge
      _ = (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ ⌈2 + δ⌉₊ := Real.rpow_natCast _ _
  have hnum_ge : (k + 1 : ℝ) * (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (2 + δ) ≤
      (counterexA δ (k + 1) : ℝ) := by
    rw [counterexA_succ_odd δ hodd]
    push_cast
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hdiv_ge : (k + 1 : ℝ) ≤ (counterexA δ (k + 1) : ℝ) /
      ((∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ (2 + δ)) * (1 / ((1 : ℤ) : ℝ)) := by
    rw [Int.cast_one, div_one, mul_one,
      le_div_iff₀ (Real.rpow_pos_of_pos hP_pos (2 + δ))]
    exact hnum_ge
  have hy_lt_k : y < (k + 1 : ℝ) := by
    have h1 : y ≤ ⌈max y 0⌉₊ := (le_max_left y 0).trans (Nat.le_ceil (max y 0))
    have h2 : (⌈max y 0⌉₊ : ℝ) < (k + 1 : ℝ) := by
      exact_mod_cast (by omega : ⌈max y 0⌉₊ < k + 1)
    exact h1.trans_lt h2
  exact hy_lt_k.trans_le hdiv_ge

/-- For any `δ > 0`, the sequence `counterexA δ` and numerator sequence `1` satisfy
`1 < liminf_{k → ∞} ((counterexA δ (k + 1) / counterexA δ k) * (1 / 1))` in `EReal`. -/
theorem counterexA_liminf {δ : ℝ} (hδ : 0 < δ) :
    (1 : EReal) < Filter.liminf (fun k : ℕ ↦
      (((counterexA δ (k + 1) : ℝ) / (counterexA δ k : ℝ) *
        (((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) : ℝ) : EReal)) Filter.atTop := by
  have hge2 : ∀ k : ℕ, ((2 : ℝ) : EReal) ≤
      (((counterexA δ (k + 1) : ℝ) / (counterexA δ k : ℝ) *
        (((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) : ℝ) : EReal) := by
    intro k
    rw [EReal.coe_le_coe_iff]
    have hak_pos : (0 : ℝ) < counterexA δ k := by exact_mod_cast counterexA_pos δ k
    rw [Int.cast_one, div_one, mul_one, le_div_iff₀ hak_pos]
    by_cases hk : k % 2 = 1
    · rw [counterexA_succ_odd δ hk]
      have hk1 : 1 ≤ k := by omega
      have h2k : (2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hceil_pos : 1 ≤ ⌈2 + δ⌉₊ := Nat.ceil_pos.mpr (by linarith)
      have hak_mem : k ∈ Finset.Iic k := Finset.mem_Iic.mpr le_rfl
      have hP_ge : (counterexA δ k : ℝ) ≤ ∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ) := by
        calc (counterexA δ k : ℝ) = (counterexA δ k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (counterexA δ k : ℝ) * ∏ i ∈ (Finset.Iic k).erase k, (counterexA δ i : ℝ) := by
              gcongr
              · exact Finset.one_le_prod₀ fun i _ ↦ by
                  exact_mod_cast (by linarith [counterexA_ge_two δ i] : (1 : ℤ) ≤ counterexA δ i)
          _ = ∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ) :=
              Finset.mul_prod_erase (Finset.Iic k) (fun i ↦ (counterexA δ i : ℝ)) hak_mem
      have hP_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ) := by
        have : (2 : ℝ) ≤ counterexA δ k := by exact_mod_cast counterexA_ge_two δ k
        linarith
      have hpow_ge : (counterexA δ k : ℝ) ≤
          (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ ⌈2 + δ⌉₊ := by
        calc (counterexA δ k : ℝ) ≤ (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ 1 := by
              simpa using hP_ge
          _ ≤ (∏ i ∈ Finset.Iic k, (counterexA δ i : ℝ)) ^ ⌈2 + δ⌉₊ :=
              pow_le_pow_right₀ hP_ge1 hceil_pos
      push_cast
      exact mul_le_mul h2k hpow_ge hak_pos.le (by positivity)
    · rw [counterexA_succ_even δ hk]
      push_cast
      exact le_rfl
  have hlim : ((2 : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦
      (((counterexA δ (k + 1) : ℝ) / (counterexA δ k : ℝ) *
        (((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) : ℝ) : EReal)) Filter.atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hge2)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)) hlim

/-- **Transcendence of the counterexample series**: for any `δ > 0`, `counterexA δ` and
`fun _ ↦ 1` satisfy all hypotheses of the first Hančl–Rucki criterion, so the resulting series
is transcendental over `ℚ`. -/
theorem counterexA_transcendental {δ : ℝ} (hδ : 0 < δ) :
    Transcendental ℚ (∑' k, ((1 : ℤ) : ℝ) / (counterexA δ k : ℝ)) :=
  hancl_rucki_thm_2_1 δ (counterexA δ) (fun _ ↦ 1) (counterexA_pos δ) (fun _ ↦ one_pos) hδ
    (counterexA_limsup δ) (counterexA_liminf hδ)

/-- **Refutation of the universal ratio step claim**: for `counterexA δ` and `b = fun _ ↦ 1`, it is
false that for every `A > 1`, eventually
`1 / counterexA δ (k + 1) < (1 / A) * (1 / counterexA δ k)`, witnessed explicitly at `A = 3` and
even indices `k = 2 * N`. -/
theorem not_forall_gt_one_eventually_ratio_counterexA (δ : ℝ) :
    ¬ (∀ A : ℝ, 1 < A → ∀ᶠ k in Filter.atTop,
      (1 : ℝ) / (counterexA δ (k + 1) : ℝ) < (1 / A) * ((1 : ℝ) / (counterexA δ k : ℝ))) := by
  intro h
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (h 3 (by norm_num)))
  have heven : (2 * N) % 2 ≠ 1 := by omega
  have hlt := hN (2 * N) (by omega)
  rw [counterexA_succ_even δ heven] at hlt
  push_cast at hlt
  have hak_pos : (0 : ℝ) < counterexA δ (2 * N) := by exact_mod_cast counterexA_pos δ (2 * N)
  have hmul := mul_lt_mul_of_pos_right hlt hak_pos
  field_simp [hak_pos.ne'] at hmul
  linarith

/-! ### Concrete joint-satisfiability witnesses -/

/-- Concrete intended-domain witness showing all hypotheses and conclusion of `hancl_rucki_thm_2_1`
are jointly satisfiable (`δ = 1`, `a = counterexA 1`, `b = fun _ ↦ 1`). -/
theorem hancl_rucki_thm_2_1_witness :
    let δ : ℝ := 1
    let a : ℕ → ℤ := counterexA δ
    let b : ℕ → ℤ := fun _ ↦ 1
    (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧ 0 < δ ∧
      Filter.limsup (fun k : ℕ ↦
        (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + δ)) *
          (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) Filter.atTop = ⊤ ∧
      (1 : EReal) < Filter.liminf (fun k : ℕ ↦
        (((a (k + 1) : ℝ) / (a k : ℝ) * ((b k : ℝ) / (b (k + 1) : ℝ)) : ℝ) : EReal))
          Filter.atTop ∧
      Transcendental ℚ (∑' k, (b k : ℝ) / (a k : ℝ)) := by
  refine ⟨counterexA_pos 1, fun _ ↦ one_pos, one_pos, counterexA_limsup 1,
    counterexA_liminf one_pos, counterexA_transcendental one_pos⟩

/-- Concrete intended-domain witness showing all hypotheses and conclusion of `hancl_rucki_thm_2_2`
are jointly satisfiable (`δ = 1`, `ε = 1`, `a n = 2 ^ (7 ^ n)`, `b _ = 1`). -/
theorem hancl_rucki_thm_2_2_witness :
    let δ : ℝ := 1
    let ε : ℝ := 1
    let a : ℕ → ℤ := fun n ↦ (2 : ℤ) ^ (7 ^ n)
    let b : ℕ → ℤ := fun _ ↦ 1
    (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧ 0 < δ ∧ 0 < ε ∧
      Filter.limsup (fun k : ℕ ↦
        (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ)) *
          (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) Filter.atTop = ⊤ ∧
      (∀ᶠ k in Filter.atTop,
        ((a (k + 1) : ℝ) / (b (k + 1) : ℝ)) ^ (1 / (1 + ε)) ≥
          ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε)) + 1) ∧
      Transcendental ℚ (∑' k, (b k : ℝ) / (a k : ℝ)) := by
  intro δ ε a b
  have ha : ∀ n, 0 < a n := fun n ↦ by positivity
  have hb : ∀ n, 0 < b n := fun _ ↦ one_pos
  have hsum_id : ∀ k : ℕ, 6 * (∑ i ∈ Finset.Iic k, 7 ^ i) + 1 = 7 ^ (k + 1) := by
    intro k
    induction k with
    | zero => rw [← range_succ_eq_Iic 0]; simp
    | succ k ih =>
      rw [← range_succ_eq_Iic (k + 1), Finset.sum_range_succ, range_succ_eq_Iic k]
      linarith [show 7 ^ (k + 2) = 7 * 7 ^ (k + 1) by ring]
  have hle_seven_pow : ∀ m : ℕ, m ≤ 7 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpow : 1 ≤ 7 ^ m := Nat.one_le_pow m 7 (by norm_num)
      nlinarith [show 7 ^ (m + 1) = 7 * 7 ^ m by ring]
  have hlimsup :
      Filter.limsup (fun k : ℕ ↦
        (((a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ)) *
          (1 / (b (k + 1) : ℝ)) : ℝ) : EReal)) Filter.atTop = ⊤ := by
    rw [eq_top_iff, le_limsup_iff]
    intro y hy
    rcases eq_bot_or_bot_lt y with rfl | hy_bot
    · exact Frequently.of_forall fun k ↦ EReal.bot_lt_coe _
    have hy_top : y ≠ ⊤ := hy.ne
    lift y to ℝ using ⟨hy_top, hy_bot.ne'⟩
    rw [frequently_atTop]
    intro N
    set S : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.Iic k, 7 ^ i
    have hS_ge : ∀ k : ℕ, k ≤ S k := fun k ↦ by
      have hk_mem : k ∈ Finset.Iic k := Finset.mem_Iic.mpr le_rfl
      have h1 : 7 ^ k ≤ S k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_mem
      exact (hle_seven_pow k).trans h1
    set k : ℕ := N + ⌈max y 0⌉₊
    refine ⟨k, by omega, EReal.coe_lt_coe_iff.mpr ?_⟩
    have hexp : (2 + 2 / ε + δ) = ((5 : ℕ) : ℝ) := by simp only [δ, ε]; norm_num
    have hprod_eq : ∏ i ∈ Finset.Iic k, (a i : ℝ) = (2 : ℝ) ^ S k := by
      simp only [a, S]
      push_cast
      rw [Finset.prod_pow_eq_pow_sum]
    have hdiff_exp : 7 ^ (k + 1) = 5 * S k + (S k + 1) := by
      have hid : 6 * S k + 1 = 7 ^ (k + 1) := hsum_id k
      omega
    have hval_eq :
        (a (k + 1) : ℝ) / ((∏ i ∈ Finset.Iic k, (a i : ℝ)) ^ (2 + 2 / ε + δ)) *
          (1 / (b (k + 1) : ℝ)) = (2 : ℝ) ^ (S k + 1) := by
      rw [hexp, Real.rpow_natCast, hprod_eq, ← pow_mul]
      simp only [a, b, Int.cast_one, div_one, mul_one]
      push_cast
      rw [hdiff_exp, pow_add, mul_comm (5 : ℕ) (S k)]
      field_simp [pow_ne_zero (S k * 5) (two_ne_zero)]
    rw [hval_eq]
    have hlt_nat : ⌈max y 0⌉₊ < 2 ^ (S k + 1) := by
      have h1 : ⌈max y 0⌉₊ ≤ k := by omega
      have h2 : k ≤ S k := hS_ge k
      have h3 : S k + 1 < 2 ^ (S k + 1) := Nat.lt_two_pow_self
      omega
    have h1 : y ≤ ⌈max y 0⌉₊ := (le_max_left y 0).trans (Nat.le_ceil (max y 0))
    exact h1.trans_lt (by exact_mod_cast hlt_nat)
  have hstep : ∀ᶠ k in Filter.atTop,
      ((a (k + 1) : ℝ) / (b (k + 1) : ℝ)) ^ (1 / (1 + ε)) ≥
        ((a k : ℝ) / (b k : ℝ)) ^ (1 / (1 + ε)) + 1 := by
    refine Eventually.of_forall fun k ↦ ?_
    have hexp : (1 / (1 + ε) : ℝ) = 1 / 2 := by simp only [ε]; norm_num
    rw [hexp]
    simp only [a, b, Int.cast_one, div_one, ge_iff_le]
    push_cast
    set s : ℝ := ((2 : ℝ) ^ (7 ^ k)) ^ ((1 : ℝ) / 2)
    have hs_nonneg : 0 ≤ s := by positivity
    have hs_sq : s ^ 2 = (2 : ℝ) ^ (7 ^ k) := by
      rw [← Real.rpow_natCast s 2]
      dsimp only [s]
      rw [← Real.rpow_mul (by positivity), show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (7 ^ k) := by
      have h1 : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by norm_num)
      exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1)
    have hs_ge1 : 1 ≤ s := by nlinarith
    have h7 : ((2 : ℝ) ^ (7 ^ k)) ^ 7 = (2 : ℝ) ^ (7 ^ (k + 1)) := by
      rw [← pow_mul, show 7 ^ k * 7 = 7 ^ (k + 1) by ring]
    have hsq_le : (s + 1) ^ 2 ≤ (2 : ℝ) ^ (7 ^ (k + 1)) := by
      rw [← h7, ← hs_sq]
      have hs2_ge2 : (2 : ℝ) ≤ s ^ 2 := by linarith
      have h4 : (s + 1) ^ 2 ≤ (s ^ 2) ^ 3 := by
        calc (s + 1) ^ 2 ≤ (2 * s) ^ 2 := by gcongr; linarith
          _ = 4 * s ^ 2 := by ring
          _ ≤ (s ^ 2) ^ 2 * s ^ 2 := by gcongr; nlinarith
          _ = (s ^ 2) ^ 3 := by ring
      exact h4.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 7))
    have hpow_le := Real.rpow_le_rpow (by positivity : 0 ≤ (s + 1) ^ 2) hsq_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((s + 1) ^ 2) ^ ((1 : ℝ) / 2) = s + 1 := by
      rw [← Real.rpow_natCast (s + 1) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    linarith
  exact ⟨ha, hb, one_pos, one_pos, hlimsup, hstep,
    hancl_rucki_thm_2_2 δ ε a b ha hb one_pos one_pos hlimsup hstep⟩

end Papers.arxiv_2101_05257
