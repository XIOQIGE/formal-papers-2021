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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Combinatorial Key Lemmas (Section 5)

This module formalizes the purely combinatorial and elementary real-analytic optimization lemmas
of Section 5 (*Key lemmas*) of Dmitry Gayfulin, *On the derivative of the Minkowski question-mark
function* (`arXiv:2107.00461`).

## Main declarations

- `Papers.«arxiv-2107.00461».combPhi`, `Papers.«arxiv-2107.00461».combPhiPrime`,
  `Papers.«arxiv-2107.00461».combTildePhi`: the sequence functionals $\varphi_i$, $\varphi'_i$,
  and $\tilde{\varphi}'_i$.
- `Papers.«arxiv-2107.00461».geomWeight`: exact geometric-sum weight
  $(1 - \lambda) \sum_{j=1}^M (\sqrt{\lambda})^j$.
- `Papers.«arxiv-2107.00461».lemma_phi1lem` (Lemma 5.2),
  `Papers.«arxiv-2107.00461».lemma_iterlem2` (Lemma 5.3),
  `Papers.«arxiv-2107.00461».lemma_sumlem` and
  `Papers.«arxiv-2107.00461».lemma_sumlem_asymptotic` (Lemma 5.1): lower bounds on
  $\max_{1 \le i \le N} \varphi_i$ approaching $\sqrt{8 \eta}$.
- `Papers.«arxiv-2107.00461».optE`, `Papers.«arxiv-2107.00461».optD`,
  `Papers.«arxiv-2107.00461».gridX`: the minimizing sequence $d_k$, its normalized form $e_k$,
  and the non-uniform grid $X_n = \sum_{k=1}^n (1 - \lambda) \lambda^k$.
- `Papers.«arxiv-2107.00461».lemma_minmaxphilem` (Lemma 5.5),
  `Papers.«arxiv-2107.00461».lemma_recal` (Lemma 5.6),
  `Papers.«arxiv-2107.00461».lemma_dnconv` (Lemma 5.7),
  `Papers.«arxiv-2107.00461».lemma_sumlemprime`,
  `Papers.«arxiv-2107.00461».lemma_sumlemprime_explicit`, and
  `Papers.«arxiv-2107.00461».lemma_sumlemprime_asymptotic` (Lemma 5.4): exact characterization
  of the minimax sequence for $\tilde{\varphi}'_i$ and lower/upper bounds on `optE` and `optD`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 5:
Lemmas 5.1 (`\label{sumlem}`), 5.2 (`\label{phi1lem}`), 5.3 (`\label{iterlem2}`),
5.4 (`\label{sumlemprime}`), 5.5 (`\label{minmaxphilem}`), 5.6 (`\label{recal}`), and
5.7 (`\label{dnconv}`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_00461

open Finset Real

private theorem sum_Icc_succ_right (f : ℕ → ℝ) {a n : ℕ} (h : a ≤ n + 1) :
    ∑ k ∈ Icc a (n + 1), f k = (∑ k ∈ Icc a n, f k) + f (n + 1) := by
  have hIcc : Icc a (n + 1) = insert (n + 1) (Icc a n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : n + 1 ∉ Icc a n := by simp only [mem_Icc]; omega
  rw [hIcc, sum_insert hnot, add_comm]

/-! ### Part A: The Functional $\varphi_i$ and Lemmas 5.1–5.3 -/

/-- The combinatorial functional
$\varphi_i = (1 - \lambda) \sum_{k=i+1}^N \frac{\sqrt{\lambda}^{k-i}}{c_k} + \eta c_i$. -/
noncomputable def combPhi (lam eta : ℝ) (N : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - lam) * (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k) + eta * c i

/-- Defining equation for `combPhi`. -/
theorem combPhi_def (lam eta : ℝ) (N : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    combPhi lam eta N c i =
      (1 - lam) * (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k) + eta * c i := by
  rfl

/-- Exact geometric-sum weight
$s_M(\lambda) = (1 - \lambda) \sum_{j=1}^M (\sqrt{\lambda})^j
= (1 + \sqrt{\lambda}) \sqrt{\lambda} (1 - (\sqrt{\lambda})^M)$. -/
noncomputable def geomWeight (lam : ℝ) (M : ℕ) : ℝ :=
  (1 + Real.sqrt lam) * Real.sqrt lam * (1 - (Real.sqrt lam) ^ M)

/-- Defining equation for `geomWeight`. -/
theorem geomWeight_def (lam : ℝ) (M : ℕ) :
    geomWeight lam M = (1 + Real.sqrt lam) * Real.sqrt lam * (1 - (Real.sqrt lam) ^ M) := by
  rfl

private theorem sum_Icc_one_geom (r : ℝ) (hr : r ≠ 1) (M : ℕ) :
    ∑ j ∈ Icc 1 M, r ^ j = r * (1 - r ^ M) / (1 - r) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_right _ (by omega), ih]
    have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [hsub]
    ring

/-- The weighted geometric sum `(1 - lam) * ∑_{j=1}^M (√lam)^j` equals `geomWeight lam M`. -/
theorem geomWeight_eq_sum {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (M : ℕ) :
    (1 - lam) * (∑ j ∈ Icc 1 M, (Real.sqrt lam) ^ j) = geomWeight lam M := by
  have hrlt : Real.sqrt lam < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hsub : 1 - Real.sqrt lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrlt)
  rw [sum_Icc_one_geom (Real.sqrt lam) (ne_of_lt hrlt) M, geomWeight_def]
  have hfac : 1 - lam = (1 - Real.sqrt lam) * (1 + Real.sqrt lam) := by
    nlinarith [Real.sq_sqrt hlam0]
  rw [hfac]
  field_simp [hsub]

/-- Strict upper bound `geomWeight lam M < 2` for `0 < lam < 1`. -/
theorem geomWeight_lt_two {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (M : ℕ) :
    geomWeight lam M < 2 := by
  rw [geomWeight_def]
  have hr0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hr1 : Real.sqrt lam < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hpow : 0 < (Real.sqrt lam) ^ M := pow_pos hr0 M
  have h1 : (1 + Real.sqrt lam) * Real.sqrt lam < 2 := by nlinarith
  have h2 : 0 < (1 + Real.sqrt lam) * Real.sqrt lam := by positivity
  nlinarith

/-- Nonnegativity `0 ≤ geomWeight lam M` for `lam ≤ 1`. -/
theorem geomWeight_nonneg {lam : ℝ} (hlam1 : lam ≤ 1) (M : ℕ) : 0 ≤ geomWeight lam M := by
  rw [geomWeight_def]
  have hpow : (Real.sqrt lam) ^ M ≤ 1 :=
    pow_le_one₀ (Real.sqrt_nonneg lam) (Real.sqrt_le_one.mpr hlam1)
  have hsub : 0 ≤ 1 - (Real.sqrt lam) ^ M := sub_nonneg.mpr hpow
  positivity

/-- Trivial lower bound `eta * c i ≤ combPhi lam eta N c i` when `c` is positive on `(i, N]`. -/
theorem eta_mul_le_combPhi {lam eta : ℝ} (hlam1 : lam ≤ 1)
    {N i : ℕ} {c : ℕ → ℝ} (hc : ∀ k ∈ Icc (i + 1) N, 0 < c k) :
    eta * c i ≤ combPhi lam eta N c i := by
  rw [combPhi_def]
  have hsum : 0 ≤ ∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k :=
    sum_nonneg fun k hk ↦ div_nonneg (pow_nonneg (Real.sqrt_nonneg lam) _) (hc k hk).le
  linarith [mul_nonneg (sub_nonneg.mpr hlam1) hsum]

private theorem combPhi_ge_window {lam : ℝ} (eta : ℝ) (hlam1 : lam ≤ 1)
    {N i L : ℕ} (hiL : i + L ≤ N) {c : ℕ → ℝ} (hc : ∀ k ∈ Icc (i + 1) N, 0 < c k) :
    (1 - lam) * (∑ j ∈ Icc 1 L, (Real.sqrt lam) ^ j / c (i + j)) + eta * c i ≤
      combPhi lam eta N c i := by
  rw [combPhi_def]
  have hshift :
      ∑ j ∈ Icc 1 L, (Real.sqrt lam) ^ j / c (i + j) =
        ∑ k ∈ Icc (i + 1) (i + L), (Real.sqrt lam) ^ (k - i) / c k := by
    refine sum_nbij (fun j ↦ i + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk
      simp only [mem_Icc, Set.mem_image, mem_coe] at hk ⊢
      exact ⟨k - i, ⟨by omega, by omega⟩, by omega⟩
    · intro j _; simp only [Nat.add_sub_cancel_left]
  rw [hshift]
  have hle :
      ∑ k ∈ Icc (i + 1) (i + L), (Real.sqrt lam) ^ (k - i) / c k ≤
        ∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hiL) fun k hk _ ↦
      div_nonneg (pow_nonneg (Real.sqrt_nonneg lam) _) (hc k hk).le
  nlinarith [sub_nonneg.mpr hlam1]

/-- **Lemma 5.2** (`\label{phi1lem}`): if `combPhi lam eta N c i < B` for all `1 ≤ i ≤ N` with
`B ≤ 2 * √eta * geomWeight lam (M - 1)` and `B ≤ 3 * √eta`, then there exists `1 ≤ i₁ ≤ M` with
`c i₁ ≥ 1 / (2 * √eta)`, and moreover `c i < 3 / √eta` for all `1 ≤ i ≤ N`. -/
theorem lemma_phi1lem {lam eta B : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {c : ℕ → ℝ} (hc : ∀ i ∈ Icc 1 N, 0 < c i)
    (hB1 : B ≤ 2 * Real.sqrt eta * geomWeight lam (M - 1)) (hB2 : B ≤ 3 * Real.sqrt eta)
    (hphi : ∀ i ∈ Icc 1 N, combPhi lam eta N c i < B) :
    (∃ i1 ∈ Icc 1 M, 1 / (2 * Real.sqrt eta) ≤ c i1) ∧
      (∀ i ∈ Icc 1 N, c i < 3 / Real.sqrt eta) := by
  have hsq : 0 < Real.sqrt eta := Real.sqrt_pos.mpr heta
  constructor
  · by_contra hno
    push Not at hno
    have h1N : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hwin := combPhi_ge_window eta hlam1.le (i := 1) (L := M - 1) (N := N) (by omega)
      (fun k hk ↦ hc k (Icc_subset_Icc_left (by omega) hk))
    have hc1 : 0 ≤ eta * c 1 := mul_nonneg heta.le (hc 1 h1N).le
    have hterm :
        (∑ j ∈ Icc 1 (M - 1), (Real.sqrt lam) ^ j) * (2 * Real.sqrt eta) ≤
          ∑ j ∈ Icc 1 (M - 1), (Real.sqrt lam) ^ j / c (1 + j) := by
      rw [sum_mul]
      refine sum_le_sum fun j hj ↦ ?_
      have hjM : 1 + j ∈ Icc 1 M := by simp only [mem_Icc] at hj ⊢; omega
      have hcj_pos : 0 < c (1 + j) := hc (1 + j) (Icc_subset_Icc_right hMN hjM)
      have hinv : 2 * Real.sqrt eta ≤ 1 / c (1 + j) := by
        rw [le_div_iff₀ hcj_pos]
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt eta)).mp (hno (1 + j) hjM)]
      calc (Real.sqrt lam) ^ j * (2 * Real.sqrt eta)
          ≤ (Real.sqrt lam) ^ j * (1 / c (1 + j)) :=
            mul_le_mul_of_nonneg_left hinv (pow_nonneg (Real.sqrt_nonneg lam) _)
        _ = (Real.sqrt lam) ^ j / c (1 + j) := by ring
    have hgw := geomWeight_eq_sum hlam0 hlam1 (M - 1)
    have hlow : 2 * Real.sqrt eta * geomWeight lam (M - 1) ≤ combPhi lam eta N c 1 := by
      have hmul := mul_le_mul_of_nonneg_left hterm (sub_nonneg.mpr hlam1.le)
      have hre : 2 * Real.sqrt eta * geomWeight lam (M - 1) =
          (1 - lam) * ((∑ j ∈ Icc 1 (M - 1), (Real.sqrt lam) ^ j) * (2 * Real.sqrt eta)) := by
        rw [← hgw]; ring
      linarith
    linarith [hphi 1 h1N]
  · intro i hi
    have hle := eta_mul_le_combPhi (eta := eta) hlam1.le (N := N) (i := i)
      (fun k hk ↦ hc k (Icc_subset_Icc_left (by simp only [mem_Icc] at hi; omega) hk))
    have hlt : eta * c i < 3 * Real.sqrt eta := lt_of_le_of_lt hle (lt_of_lt_of_le (hphi i hi) hB2)
    rw [lt_div_iff₀ hsq]
    nlinarith [Real.mul_self_sqrt heta.le]

/-- **Lemma 5.3** (`\label{iterlem2}`): if `combPhi lam eta N c i < B` for all `1 ≤ i ≤ N` with
`B ≤ √(4 * eta * geomWeight lam M / (1 + δ))`, then for every `1 ≤ i` with `i + M ≤ N` there
exists `i < j ≤ i + M` such that `(1 + δ) * c i < c j`. -/
theorem lemma_iterlem2 {lam eta delta B : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (heta : 0 < eta) (hdelta : 0 < delta) {M N : ℕ} {c : ℕ → ℝ}
    (hc : ∀ i ∈ Icc 1 N, 0 < c i)
    (hB : B ≤ Real.sqrt (4 * eta * geomWeight lam M / (1 + delta)))
    (hphi : ∀ i ∈ Icc 1 N, combPhi lam eta N c i < B)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i + M ≤ N) :
    ∃ j ∈ Icc (i + 1) (i + M), (1 + delta) * c i < c j := by
  by_contra hno
  push Not at hno
  have hiN : i ∈ Icc 1 N := mem_Icc.mpr ⟨hi1, by omega⟩
  have hci : 0 < c i := hc i hiN
  have hdpos : 0 < 1 + delta := by linarith
  have hwin := combPhi_ge_window eta hlam1.le (i := i) (L := M) (N := N) hiM
    (fun k hk ↦ hc k (Icc_subset_Icc_left (by omega) hk))
  have hterm :
      (∑ j ∈ Icc 1 M, (Real.sqrt lam) ^ j) / ((1 + delta) * c i) ≤
        ∑ j ∈ Icc 1 M, (Real.sqrt lam) ^ j / c (i + j) := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    rw [← div_eq_mul_inv]
    have hij_mem : i + j ∈ Icc (i + 1) (i + M) := by simp only [mem_Icc] at hj ⊢; omega
    have hij_N : i + j ∈ Icc 1 N := by simp only [mem_Icc] at hj ⊢; omega
    exact div_le_div_of_nonneg_left (pow_nonneg (Real.sqrt_nonneg lam) _)
      (hc (i + j) hij_N) (hno (i + j) hij_mem)
  have hgw := geomWeight_eq_sum hlam0 hlam1 M
  have hlow1 : geomWeight lam M / ((1 + delta) * c i) + eta * c i ≤ combPhi lam eta N c i := by
    have hmul := mul_le_mul_of_nonneg_left hterm (sub_nonneg.mpr hlam1.le)
    have hre : geomWeight lam M / ((1 + delta) * c i) =
        (1 - lam) * ((∑ j ∈ Icc 1 M, (Real.sqrt lam) ^ j) / ((1 + delta) * c i)) := by
      rw [← hgw]; ring
    linarith
  have hgw0 : 0 ≤ geomWeight lam M := geomWeight_nonneg hlam1.le M
  have hamgm :
      Real.sqrt (4 * eta * geomWeight lam M / (1 + delta)) ≤
        geomWeight lam M / ((1 + delta) * c i) + eta * c i := by
    rw [Real.sqrt_le_left (by positivity)]
    have hprod :
        4 * (geomWeight lam M / ((1 + delta) * c i)) * (eta * c i) =
          4 * eta * geomWeight lam M / (1 + delta) := by
      field_simp [ne_of_gt hci, ne_of_gt hdpos]
    nlinarith [sq_nonneg (geomWeight lam M / ((1 + delta) * c i) - eta * c i)]
  linarith [hphi i hiN]

private theorem iter_step_chain {lam eta delta B : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (heta : 0 < eta) (hdelta : 0 < delta) {M N : ℕ} {c : ℕ → ℝ}
    (hc : ∀ i ∈ Icc 1 N, 0 < c i)
    (hB : B ≤ Real.sqrt (4 * eta * geomWeight lam M / (1 + delta)))
    (hphi : ∀ i ∈ Icc 1 N, combPhi lam eta N c i < B)
    {i1 : ℕ} (hi1_lo : 1 ≤ i1) (hi1_hi : i1 ≤ M) (P : ℕ) (hN : M * (P + 1) ≤ N) :
    ∃ j ∈ Icc 1 (M * (P + 1)), (1 + delta) ^ P * c i1 ≤ c j := by
  induction P with
  | zero => exact ⟨i1, mem_Icc.mpr ⟨hi1_lo, by omega⟩, by simp⟩
  | succ p ih =>
    obtain ⟨j, hj, hcj⟩ := ih (by nlinarith)
    simp only [mem_Icc] at hj
    obtain ⟨j', hj', hcj'⟩ := lemma_iterlem2 hlam0 hlam1 heta hdelta hc hB hphi hj.1 (by nlinarith)
    simp only [mem_Icc] at hj'
    refine ⟨j', mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩
    calc (1 + delta) ^ (p + 1) * c i1
        = (1 + delta) * ((1 + delta) ^ p * c i1) := by ring
      _ ≤ (1 + delta) * c j := mul_le_mul_of_nonneg_left hcj (by linarith)
      _ ≤ c j' := hcj'.le

/-- **Lemma 5.1** (`\label{sumlem}`), explicit non-asymptotic form: whenever `0 < lam < 1`,
`0 < eta`, `0 < delta`, `2 ≤ M`, `M * (P + 1) ≤ N`, `1 ≤ geomWeight lam (M - 1)`, and
`6 < (1 + delta) ^ P`, every sequence `c` positive on `Icc 1 N` satisfies
`∃ i ∈ Icc 1 N, √(4 * eta * geomWeight lam (M - 1) / (1 + delta)) ≤ combPhi lam eta N c i`. -/
theorem lemma_sumlem {lam eta delta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) (hdelta : 0 < delta) {M P N : ℕ} (hM : 2 ≤ M)
    (hN : M * (P + 1) ≤ N) (hgw : 1 ≤ geomWeight lam (M - 1))
    (hP : 6 < (1 + delta) ^ P) {c : ℕ → ℝ} (hc : ∀ i ∈ Icc 1 N, 0 < c i) :
    ∃ i ∈ Icc 1 N,
      Real.sqrt (4 * eta * geomWeight lam (M - 1) / (1 + delta)) ≤ combPhi lam eta N c i := by
  by_contra hno
  push Not at hno
  set B := Real.sqrt (4 * eta * geomWeight lam (M - 1) / (1 + delta)) with hB_def
  have hdpos : 0 < 1 + delta := by linarith
  have hgw_lt2 : geomWeight lam (M - 1) < 2 := geomWeight_lt_two hlam0 hlam1 (M - 1)
  have hgw_mono : geomWeight lam (M - 1) ≤ geomWeight lam M := by
    rw [geomWeight_def, geomWeight_def]
    have hr0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
    have hr1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam1.le
    have hpow : (Real.sqrt lam) ^ M ≤ (Real.sqrt lam) ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg hr0 (M - 1)]
    have hpref : 0 ≤ (1 + Real.sqrt lam) * Real.sqrt lam := by positivity
    nlinarith
  have hB1 : B ≤ 2 * Real.sqrt eta * geomWeight lam (M - 1) := by
    rw [hB_def, Real.sqrt_le_left (by positivity), div_le_iff₀ hdpos]
    have hsq : (2 * Real.sqrt eta * geomWeight lam (M - 1)) ^ 2 =
        4 * eta * (geomWeight lam (M - 1)) ^ 2 := by
      calc (2 * Real.sqrt eta * geomWeight lam (M - 1)) ^ 2
          = 4 * (Real.sqrt eta) ^ 2 * (geomWeight lam (M - 1)) ^ 2 := by ring
        _ = 4 * eta * (geomWeight lam (M - 1)) ^ 2 := by rw [Real.sq_sqrt heta.le]
    rw [hsq]
    have h1 : geomWeight lam (M - 1) ≤ (geomWeight lam (M - 1)) ^ 2 * (1 + delta) := by nlinarith
    nlinarith
  have hB2 : B ≤ 3 * Real.sqrt eta := by
    rw [hB_def, Real.sqrt_le_left (by positivity), div_le_iff₀ hdpos]
    have hsq : (3 * Real.sqrt eta) ^ 2 = 9 * eta := by
      calc (3 * Real.sqrt eta) ^ 2 = 9 * (Real.sqrt eta) ^ 2 := by ring
        _ = 9 * eta := by rw [Real.sq_sqrt heta.le]
    rw [hsq]
    nlinarith
  have hBM : B ≤ Real.sqrt (4 * eta * geomWeight lam M / (1 + delta)) := by
    rw [hB_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hdpos.le)
  obtain ⟨⟨i1, hi1, hci1⟩, hupper⟩ :=
    lemma_phi1lem hlam0.le hlam1 heta hM (by nlinarith) hc hB1 hB2 hno
  simp only [mem_Icc] at hi1
  obtain ⟨j, hj, hcj⟩ :=
    iter_step_chain hlam0.le hlam1 heta hdelta hc hBM hno hi1.1 hi1.2 P hN
  have hj_lt : c j < 3 / Real.sqrt eta := hupper j (Icc_subset_Icc_right hN hj)
  have hsq : 0 < Real.sqrt eta := Real.sqrt_pos.mpr heta
  have hstep1 : 3 / Real.sqrt eta < (1 + delta) ^ P * (1 / (2 * Real.sqrt eta)) := by
    rw [show (3 : ℝ) / Real.sqrt eta = 6 / (2 * Real.sqrt eta) by ring,
        show (1 + delta) ^ P * (1 / (2 * Real.sqrt eta)) = (1 + delta) ^ P / (2 * Real.sqrt eta)
          by ring]
    exact div_lt_div_of_pos_right hP (by positivity)
  have hstep2 : (1 + delta) ^ P * (1 / (2 * Real.sqrt eta)) ≤ (1 + delta) ^ P * c i1 :=
    mul_le_mul_of_nonneg_left hci1 (pow_nonneg hdpos.le P)
  linarith

private theorem exists_pow_lt {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : 0 < a) :
    ∃ n : ℕ, r ^ n < a := by
  by_cases hr : r = 0
  · exact ⟨1, by simp [hr, ha]⟩
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hlog : Real.log r < 0 := Real.log_neg hrpos hr1
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log a / Real.log r)
    refine ⟨n, ?_⟩
    have hmul : (n : ℝ) * Real.log r < Real.log a := by
      linarith [(div_lt_iff_of_neg hlog).mp hn]
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log ha, ← Real.log_pow, Real.exp_log (pow_pos hrpos n)] at hexp
    exact hexp

private theorem exists_pow_gt {b a : ℝ} (hb : 1 < b) (ha : 0 < a) : ∃ n : ℕ, a < b ^ n := by
  have hb0 : 0 < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log a / Real.log b)
  refine ⟨n, ?_⟩
  have hmul : Real.log a < (n : ℝ) * Real.log b := by linarith [(div_lt_iff₀ hlog).mp hn]
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log ha, ← Real.log_pow, Real.exp_log (pow_pos hb0 n)] at hexp
  exact hexp

/-- **Lemma 5.1** (`\label{sumlem}`), asymptotic `1 - ε` corollary: for any `ε ∈ (0, 1)`, any
`lam ∈ ((1 - ε / 8) ^ 2, 1)`, there exist `M ≥ 2` and `P` such that for all `N ≥ M * (P + 1)`,
all `eta > 0`, and every sequence `c` positive on `Icc 1 N`,
`∃ i ∈ Icc 1 N, √(8 * eta) * (1 - ε) ≤ combPhi lam eta N c i`. -/
theorem lemma_sumlem_asymptotic {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∀ {lam : ℝ}, (1 - eps / 8) ^ 2 < lam → lam < 1 →
      ∃ M P : ℕ, 2 ≤ M ∧ ∀ {N : ℕ}, M * (P + 1) ≤ N → ∀ {eta : ℝ}, 0 < eta →
        ∀ {c : ℕ → ℝ}, (∀ i ∈ Icc 1 N, 0 < c i) →
          ∃ i ∈ Icc 1 N, Real.sqrt (8 * eta) * (1 - eps) ≤ combPhi lam eta N c i := by
  intro lam hlam_lo hlam1
  have h18 : 0 < 1 - eps / 8 := by linarith
  have hlam0 : 0 < lam := lt_of_le_of_lt (sq_nonneg _) hlam_lo
  have hsqrt_lo : 1 - eps / 8 < Real.sqrt lam := (Real.lt_sqrt h18.le).mpr hlam_lo
  have hsqrt_lt1 : Real.sqrt lam < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  obtain ⟨m0, hm0⟩ := exists_pow_lt (Real.sqrt_nonneg lam) hsqrt_lt1 (by linarith : 0 < eps / 8)
  set M := max 2 (m0 + 1)
  have hdelta : 0 < eps / 2 := by linarith
  obtain ⟨P, hP⟩ := exists_pow_gt (by linarith : 1 < 1 + eps / 2) (by norm_num : (0 : ℝ) < 6)
  refine ⟨M, P, le_max_left _ _, ?_⟩
  intro N hN eta heta c hc
  have hpow_lt : (Real.sqrt lam) ^ (M - 1) < eps / 8 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (Real.sqrt_nonneg lam) hsqrt_lt1.le (by omega)) hm0
  have hgw_ge : 2 * (1 - eps / 8) ^ 3 ≤ geomWeight lam (M - 1) := by
    rw [geomWeight_def]
    have hprod1 : 2 * (1 - eps / 8) * (1 - eps / 8) ≤ (1 + Real.sqrt lam) * Real.sqrt lam :=
      mul_le_mul (by linarith) hsqrt_lo.le h18.le (by positivity)
    have hprod2 := mul_le_mul hprod1 (by linarith : 1 - eps / 8 ≤ 1 - (Real.sqrt lam) ^ (M - 1))
      h18.le (by positivity)
    linarith
  have hgw1 : 1 ≤ geomWeight lam (M - 1) := by
    have h78 : (7 / 8 : ℝ) < 1 - eps / 8 := by linarith
    have hcub : (1 : ℝ) < 2 * (1 - eps / 8) ^ 3 := by nlinarith [sq_nonneg (1 - eps / 8)]
    linarith
  obtain ⟨i, hi, hcomb⟩ := lemma_sumlem hlam0 hlam1 heta hdelta (le_max_left _ _) hN hgw1 hP hc
  refine ⟨i, hi, ?_⟩
  have hratio : 8 * eta * (1 - eps) ^ 2 ≤ 4 * eta * geomWeight lam (M - 1) / (1 + eps / 2) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + eps / 2)]
    have hpoly : (1 - eps) ^ 2 * (1 + eps / 2) ≤ (1 - eps / 8) ^ 3 := by
      have hdiff : (1 - eps / 8) ^ 3 - (1 - eps) ^ 2 * (1 + eps / 2) =
          eps * (9 / 8 + 3 / 64 * eps - 257 / 512 * eps ^ 2) := by ring
      have hquad : 0 ≤ 9 / 8 + 3 / 64 * eps - 257 / 512 * eps ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hsq_le :
      Real.sqrt (8 * eta) * (1 - eps) ≤
        Real.sqrt (4 * eta * geomWeight lam (M - 1) / (1 + eps / 2)) := by
    have hlhs : Real.sqrt (8 * eta * (1 - eps) ^ 2) = Real.sqrt (8 * eta) * (1 - eps) := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
    rw [← hlhs]
    exact Real.sqrt_le_sqrt hratio
  exact hsq_le.trans hcomb

/-! ### Part B: The Functionals $\varphi'_i$, $\tilde{\varphi}'_i$, and Lemmas 5.4–5.7 -/

/-- The weighted combinatorial functional $\varphi'_i(C) = (\sqrt{\lambda})^i \varphi_i(C)$. -/
noncomputable def combPhiPrime (lam eta : ℝ) (N : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Real.sqrt lam) ^ i * combPhi lam eta N c i

/-- Defining equation for `combPhiPrime`. -/
theorem combPhiPrime_def (lam eta : ℝ) (N : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    combPhiPrime lam eta N c i = (Real.sqrt lam) ^ i * combPhi lam eta N c i := by
  rfl

/-- The substituted functional
$\tilde{\varphi}'_i(D) = (1 - \lambda) \sum_{k=i+1}^N \frac{\lambda^k}{d_k} + \eta d_i$. -/
noncomputable def combTildePhi (lam eta : ℝ) (N : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - lam) * (∑ k ∈ Icc (i + 1) N, lam ^ k / d k) + eta * d i

/-- Defining equation for `combTildePhi`. -/
theorem combTildePhi_def (lam eta : ℝ) (N : ℕ) (d : ℕ → ℝ) (i : ℕ) :
    combTildePhi lam eta N d i =
      (1 - lam) * (∑ k ∈ Icc (i + 1) N, lam ^ k / d k) + eta * d i := by
  rfl

/-- Exact substitution identity `combPhiPrime lam eta N c i = combTildePhi lam eta N d i`
for `d k = (√lam)^k * c k` when `0 < lam`. -/
theorem combPhiPrime_eq_combTildePhi {lam eta : ℝ} (hlam0 : 0 < lam) (N : ℕ)
    (c : ℕ → ℝ) (i : ℕ) :
    combPhiPrime lam eta N c i =
      combTildePhi lam eta N (fun k ↦ (Real.sqrt lam) ^ k * c k) i := by
  rw [combPhiPrime_def, combPhi_def, combTildePhi_def]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hrpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hsum :
      (Real.sqrt lam) ^ i * (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k) =
        ∑ k ∈ Icc (i + 1) N, lam ^ k / ((Real.sqrt lam) ^ k * c k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have hpow1 : (Real.sqrt lam) ^ i * (Real.sqrt lam) ^ (k - i) = (Real.sqrt lam) ^ k := by
      rw [← pow_add, show i + (k - i) = k by omega]
    have hpow2 : lam ^ k = (Real.sqrt lam) ^ k * (Real.sqrt lam) ^ k := by
      conv_lhs => rw [← hsq]
      rw [← pow_mul, two_mul, pow_add]
    rw [mul_div_assoc', hpow1, hpow2, mul_div_mul_left _ _ (ne_of_gt (pow_pos hrpos k))]
  calc (Real.sqrt lam) ^ i *
        ((1 - lam) * (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k) + eta * c i)
      = (1 - lam) * ((Real.sqrt lam) ^ i *
          (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k)) +
          eta * ((Real.sqrt lam) ^ i * c i) := by ring
    _ = (1 - lam) * (∑ k ∈ Icc (i + 1) N, lam ^ k / ((Real.sqrt lam) ^ k * c k)) +
          eta * ((Real.sqrt lam) ^ i * c i) := by rw [hsum]

/-- Normalized recurrence sequence $e_k$ (`\label{rec1}`):
$e_0 = e_1 = 0$, $e_{k+1} = \frac{e_k + \sqrt{e_k^2 + 4(1 - \lambda)\lambda^{k+1}}}{2}$ for
$k \ge 1$. -/
noncomputable def optE (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let prev := optE lam (k + 1)
    (prev + Real.sqrt (prev ^ 2 + 4 * (1 - lam) * lam ^ (k + 2))) / 2

/-- `optE lam 0 = 0`. -/
@[simp]
theorem optE_zero (lam : ℝ) : optE lam 0 = 0 := by rfl

/-- `optE lam 1 = 0`. -/
@[simp]
theorem optE_one (lam : ℝ) : optE lam 1 = 0 := by rfl

/-- Recurrence equation for `optE lam (k + 1)` when `1 ≤ k`. -/
theorem optE_succ {lam : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    optE lam (k + 1) =
      (optE lam k + Real.sqrt ((optE lam k) ^ 2 + 4 * (1 - lam) * lam ^ (k + 1))) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Explicit value `optE lam 2 = √((1 - lam) * lam ^ 2)`. -/
theorem optE_two (lam : ℝ) : optE lam 2 = Real.sqrt ((1 - lam) * lam ^ 2) := by
  rw [optE_succ (k := 1) le_rfl, optE_one]
  have h1 : (0 : ℝ) ^ 2 + 4 * (1 - lam) * lam ^ 2 = 4 * ((1 - lam) * lam ^ 2) := by ring
  rw [zero_add, h1, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- The non-uniform grid $X_n = \sum_{k=1}^n (1 - \lambda) \lambda^k$. -/
noncomputable def gridX (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (1 - lam) * lam ^ k

/-- Defining equation for `gridX`. -/
theorem gridX_def (lam : ℝ) (n : ℕ) :
    gridX lam n = ∑ k ∈ Icc 1 n, (1 - lam) * lam ^ k := by rfl

/-- `gridX lam 0 = 0`. -/
@[simp]
theorem gridX_zero (lam : ℝ) : gridX lam 0 = 0 := by simp [gridX]

/-- Step relation `gridX lam (n + 1) = gridX lam n + (1 - lam) * lam ^ (n + 1)`. -/
theorem gridX_succ (lam : ℝ) (n : ℕ) :
    gridX lam (n + 1) = gridX lam n + (1 - lam) * lam ^ (n + 1) := by
  rw [gridX_def, gridX_def, sum_Icc_succ_right _ (by omega)]

/-- Closed form `gridX lam n = lam * (1 - lam ^ n)` for all `lam : ℝ` and `n : ℕ`. -/
theorem gridX_eq (lam : ℝ) (n : ℕ) : gridX lam n = lam * (1 - lam ^ n) := by
  induction n with
  | zero => simp
  | succ m ih => rw [gridX_succ, ih]; ring

/-- Positivity `0 < gridX lam n` for `0 < lam < 1` and `1 ≤ n`. -/
theorem gridX_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < gridX lam n := by
  rw [gridX_eq]
  have hsub : 0 < 1 - lam ^ n := sub_pos.mpr (pow_lt_one₀ hlam0.le hlam1 (by omega))
  positivity

/-- Nonnegativity `0 ≤ optE lam n` for all `lam : ℝ` and `n : ℕ`. -/
theorem optE_nonneg (lam : ℝ) (n : ℕ) : 0 ≤ optE lam n := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [optE_succ (by omega)]
      linarith [Real.sqrt_nonneg ((optE lam m) ^ 2 + 4 * (1 - lam) * lam ^ (m + 1))]

/-- Strict positivity `0 < optE lam n` for `0 < lam < 1` and `2 ≤ n`. -/
theorem optE_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) :
    0 < optE lam n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [optE_succ (k := k + 1) (by omega)]
  have hdelta : 0 < 4 * (1 - lam) * lam ^ (k + 2) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlam1)) (pow_pos hlam0 _)
  have hsq : 0 < Real.sqrt ((optE lam (k + 1)) ^ 2 + 4 * (1 - lam) * lam ^ (k + 2)) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (optE lam (k + 1))])
  linarith [optE_nonneg lam (k + 1)]

/-- Quadratic recurrence identity for `optE`:
`optE lam (k + 1) * (optE lam (k + 1) - optE lam k) = (1 - lam) * lam ^ (k + 1)` for `1 ≤ k`. -/
theorem optE_mul_sub {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    optE lam (k + 1) * (optE lam (k + 1) - optE lam k) = (1 - lam) * lam ^ (k + 1) := by
  rw [optE_succ hk]
  set e := optE lam k
  set d := (1 - lam) * lam ^ (k + 1)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hlam1) (pow_nonneg hlam0 _)
  have hsq : Real.sqrt (e ^ 2 + 4 * d) ^ 2 = e ^ 2 + 4 * d :=
    Real.sq_sqrt (by nlinarith [sq_nonneg e])
  rw [show 4 * (1 - lam) * lam ^ (k + 1) = 4 * d by ring]
  nlinarith

/-- Step difference identity for `optE`:
`optE lam (k + 1) - optE lam k = (1 - lam) * lam ^ (k + 1) / optE lam (k + 1)`
for `0 < lam < 1` and `1 ≤ k`. -/
theorem optE_sub_eq_div {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {k : ℕ} (hk : 1 ≤ k) :
    optE lam (k + 1) - optE lam k = (1 - lam) * lam ^ (k + 1) / optE lam (k + 1) := by
  rw [eq_div_iff (ne_of_gt (optE_pos hlam0 hlam1 (by omega))), mul_comm]
  exact optE_mul_sub hlam0.le hlam1.le hk

/-- Strict monotonicity `optE lam k < optE lam (k + 1)` for `0 < lam < 1` and `1 ≤ k`. -/
theorem optE_strictMono_step {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {k : ℕ} (hk : 1 ≤ k) :
    optE lam k < optE lam (k + 1) := by
  have hdiff := optE_sub_eq_div hlam0 hlam1 hk
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have h2 : 0 < optE lam (k + 1) := optE_pos hlam0 hlam1 (by omega)
  have hpos : 0 < (1 - lam) * lam ^ (k + 1) / optE lam (k + 1) := by positivity
  linarith

/-- **Lemma 5.7** (`\label{dnconv}`): for `0 < lam < 1` and all `n ≥ 1`,
`optE lam n < √(2 * gridX lam n)` and
`√(2 * gridX lam (n + 2)) - √(2 * gridX lam (n + 1)) < optE lam (n + 1) - optE lam n`. -/
theorem lemma_dnconv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∀ n, 1 ≤ n → optE lam n < Real.sqrt (2 * gridX lam n)) ∧
      (∀ n, 1 ≤ n →
        Real.sqrt (2 * gridX lam (n + 2)) - Real.sqrt (2 * gridX lam (n + 1)) <
          optE lam (n + 1) - optE lam n) := by
  have hpart1 : ∀ n, 1 ≤ n → optE lam n < Real.sqrt (2 * gridX lam n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; rw [optE_one]
        exact Real.sqrt_pos.mpr (by linarith [gridX_pos hlam0 hlam1 (n := 1) le_rfl])
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1
        rw [optE_succ hm1]
        set a := 2 * gridX lam m
        set d := (1 - lam) * lam ^ (m + 1)
        have ha : 0 < a := by linarith [gridX_pos hlam0 hlam1 hm1]
        have hd : 0 < d := mul_pos (sub_pos.mpr hlam1) (pow_pos hlam0 _)
        have he_sq : (optE lam m) ^ 2 < a := by
          nlinarith [Real.sq_sqrt ha.le, optE_nonneg lam m]
        have hrad_lt : Real.sqrt ((optE lam m) ^ 2 + 4 * d) < Real.sqrt (a + 4 * d) :=
          Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
        have hmid : (Real.sqrt a + Real.sqrt (a + 4 * d)) / 2 < Real.sqrt (a + 2 * d) := by
          rw [Real.lt_sqrt (by positivity)]
          have hne : Real.sqrt a ≠ Real.sqrt (a + 4 * d) :=
            ne_of_lt (Real.sqrt_lt_sqrt ha.le (by linarith))
          have hpos_sq : 0 < (Real.sqrt (a + 4 * d) - Real.sqrt a) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
          nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ a + 4 * d by linarith)]
        rw [show 2 * gridX lam (m + 1) = a + 2 * d by rw [gridX_succ]; ring,
            show 4 * (1 - lam) * lam ^ (m + 1) = 4 * d by ring]
        linarith
  refine ⟨hpart1, ?_⟩
  intro n hn
  have he_lt : optE lam (n + 1) < Real.sqrt (2 * gridX lam (n + 1)) := hpart1 (n + 1) (by omega)
  have he_pos : 0 < optE lam (n + 1) := optE_pos hlam0 hlam1 (by omega)
  have hX1_pos : 0 < 2 * gridX lam (n + 1) := by
    linarith [gridX_pos hlam0 hlam1 (n := n + 1) (by omega)]
  have hX2_eq : 2 * gridX lam (n + 2) =
      2 * gridX lam (n + 1) + 2 * ((1 - lam) * lam ^ (n + 2)) := by
    rw [gridX_succ]; ring
  have hd2_pos : 0 < (1 - lam) * lam ^ (n + 2) :=
    mul_pos (sub_pos.mpr hlam1) (pow_pos hlam0 _)
  have hX1_lt_X2 : 2 * gridX lam (n + 1) < 2 * gridX lam (n + 2) := by linarith
  have hsq1_lt_sq2 : Real.sqrt (2 * gridX lam (n + 1)) < Real.sqrt (2 * gridX lam (n + 2)) :=
    Real.sqrt_lt_sqrt hX1_pos.le hX1_lt_X2
  have hdenom_pos : 0 < Real.sqrt (2 * gridX lam (n + 2)) + Real.sqrt (2 * gridX lam (n + 1)) := by
    positivity
  have hrat :
      Real.sqrt (2 * gridX lam (n + 2)) - Real.sqrt (2 * gridX lam (n + 1)) =
        2 * ((1 - lam) * lam ^ (n + 2)) /
          (Real.sqrt (2 * gridX lam (n + 2)) + Real.sqrt (2 * gridX lam (n + 1))) := by
    rw [eq_div_iff (ne_of_gt hdenom_pos)]
    nlinarith [Real.sq_sqrt hX1_pos.le, Real.sq_sqrt (lt_trans hX1_pos hX1_lt_X2).le]
  rw [hrat, optE_sub_eq_div hlam0 hlam1 hn]
  have hd_lt : (1 - lam) * lam ^ (n + 2) < (1 - lam) * lam ^ (n + 1) :=
    mul_lt_mul_of_pos_left
      (by rw [pow_succ]; nlinarith [pow_pos hlam0 (n + 1)]) (sub_pos.mpr hlam1)
  calc 2 * ((1 - lam) * lam ^ (n + 2)) /
        (Real.sqrt (2 * gridX lam (n + 2)) + Real.sqrt (2 * gridX lam (n + 1)))
      < 2 * ((1 - lam) * lam ^ (n + 1)) /
          (Real.sqrt (2 * gridX lam (n + 2)) + Real.sqrt (2 * gridX lam (n + 1))) :=
        div_lt_div_of_pos_right (by linarith) hdenom_pos
    _ < 2 * ((1 - lam) * lam ^ (n + 1)) / (2 * optE lam (n + 1)) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    _ = (1 - lam) * lam ^ (n + 1) / optE lam (n + 1) := by ring

/-- Upper bound `optE lam n < √(2 * gridX lam n)` for `0 < lam < 1` and `n ≥ 1`. -/
theorem optE_lt_sqrt_two_gridX {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ}
    (hn : 1 ≤ n) : optE lam n < Real.sqrt (2 * gridX lam n) :=
  (lemma_dnconv hlam0 hlam1).1 n hn

/-- Uniform upper bound `optE lam n < √2` for `0 < lam < 1` and all `n : ℕ`. -/
theorem optE_lt_sqrt_two {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    optE lam n < Real.sqrt 2 := by
  by_cases hn : n = 0
  · subst hn; rw [optE_zero]; exact Real.sqrt_pos.mpr (by norm_num)
  · have h1 := optE_lt_sqrt_two_gridX hlam0 hlam1 (by omega : 1 ≤ n)
    have hX : gridX lam n < 1 := by rw [gridX_eq]; nlinarith [pow_pos hlam0 n]
    exact lt_trans h1
      (Real.sqrt_lt_sqrt (by linarith [gridX_pos hlam0 hlam1 (by omega : 1 ≤ n)]) (by linarith))

/-- Decreasing gap bound: for `0 < lam < 1` and `2 ≤ N`,
`√(2 * gridX lam N) - √(2 * gridX lam 2) ≤ optE lam (N - 1)`. -/
theorem sqrt_two_gridX_sub_le_optE_pred {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (2 * gridX lam N) - Real.sqrt (2 * gridX lam 2) ≤ optE lam (N - 1) := by
  have hstep := (lemma_dnconv hlam0 hlam1).2
  have hdec : ∀ k, 1 ≤ k →
      Real.sqrt (2 * gridX lam (k + 1)) - optE lam k ≤
        Real.sqrt (2 * gridX lam 2) - optE lam 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact le_rfl
      · linarith [hstep m (by omega), ih (by omega)]
  have hle := hdec (N - 1) (by omega)
  rw [show N - 1 + 1 = N by omega, optE_one, sub_zero] at hle
  linarith

/-- Explicit lower bound on `optE lam N` for `0 < lam < 1` and `2 ≤ N`:
`√(2 * lam * (1 - lam ^ N)) - 2 * √(1 - lam) < optE lam N`. -/
theorem optE_gt_explicit {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (2 * lam * (1 - lam ^ N)) - 2 * Real.sqrt (1 - lam) < optE lam N := by
  have hle := sqrt_two_gridX_sub_le_optE_pred hlam0 hlam1 hN
  have hmono : optE lam (N - 1) < optE lam N := by
    have h := optE_strictMono_step hlam0 hlam1 (k := N - 1) (by omega)
    rwa [show N - 1 + 1 = N by omega] at h
  have hX2 : 2 * gridX lam 2 < 4 * (1 - lam) := by
    rw [gridX_eq, show 2 * (lam * (1 - lam ^ 2)) = 2 * (1 - lam) * (lam + lam ^ 2) by ring]
    have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
    have h2 : lam + lam ^ 2 < 2 := by nlinarith
    nlinarith
  have hsq2 : Real.sqrt (2 * gridX lam 2) < 2 * Real.sqrt (1 - lam) := by
    have h4 : 2 * Real.sqrt (1 - lam) = Real.sqrt (4 * (1 - lam)) := by
      rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by linarith [gridX_pos hlam0 hlam1 (n := 2) (by omega)]) hX2
  rw [show 2 * lam * (1 - lam ^ N) = 2 * gridX lam N by rw [gridX_eq]; ring]
  linarith

/-- The optimal minimax sequence $d_k = e_k / \sqrt{\eta}$ (`\label{recal}`). -/
noncomputable def optD (lam eta : ℝ) (k : ℕ) : ℝ :=
  optE lam k / Real.sqrt eta

/-- Defining equation for `optD`. -/
theorem optD_def (lam eta : ℝ) (k : ℕ) :
    optD lam eta k = optE lam k / Real.sqrt eta := by rfl

/-- `optD lam eta 0 = 0`. -/
@[simp]
theorem optD_zero (lam eta : ℝ) : optD lam eta 0 = 0 := by simp [optD]

/-- `optD lam eta 1 = 0`. -/
@[simp]
theorem optD_one (lam eta : ℝ) : optD lam eta 1 = 0 := by simp [optD]

/-- Explicit value `optD lam eta 2 = √((1 - lam) * lam ^ 2) / √eta`. -/
theorem optD_two (lam eta : ℝ) :
    optD lam eta 2 = Real.sqrt ((1 - lam) * lam ^ 2) / Real.sqrt eta := by
  rw [optD_def, optE_two]

/-- Strict positivity `0 < optD lam eta k` for `0 < lam < 1`, `0 < eta`, and `2 ≤ k`. -/
theorem optD_pos {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {k : ℕ} (hk : 2 ≤ k) : 0 < optD lam eta k :=
  div_pos (optE_pos hlam0 hlam1 hk) (Real.sqrt_pos.mpr heta)

/-- Nonnegativity `0 ≤ optD lam eta k`. -/
theorem optD_nonneg (lam eta : ℝ) (k : ℕ) : 0 ≤ optD lam eta k :=
  div_nonneg (optE_nonneg lam k) (Real.sqrt_nonneg eta)

/-- Recurrence equation (`\label{recal}`) for `optD lam eta (k + 1)` when `1 ≤ k`. -/
theorem optD_succ {lam eta : ℝ} (heta : 0 < eta) {k : ℕ} (hk : 1 ≤ k) :
    optD lam eta (k + 1) =
      (optD lam eta k +
        Real.sqrt ((optD lam eta k) ^ 2 + 4 * (1 - lam) * lam ^ (k + 1) / eta)) / 2 := by
  rw [optD_def, optD_def, optE_succ hk]
  have hrad :
      Real.sqrt ((optE lam k) ^ 2 + 4 * (1 - lam) * lam ^ (k + 1)) / Real.sqrt eta =
        Real.sqrt ((optE lam k / Real.sqrt eta) ^ 2 + 4 * (1 - lam) * lam ^ (k + 1) / eta) := by
    rw [← Real.sqrt_div' _ heta.le]
    congr 1
    rw [div_pow, Real.sq_sqrt heta.le]
    ring
  rw [← hrad]
  ring

/-- Difference relation (`\label{ckqadreq}`) for `optD`:
`eta * (optD lam eta (k + 1) - optD lam eta k) =
  (1 - lam) * lam ^ (k + 1) / optD lam eta (k + 1)`. -/
theorem optD_diff_eq {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {k : ℕ} (hk : 1 ≤ k) :
    eta * (optD lam eta (k + 1) - optD lam eta k) =
      (1 - lam) * lam ^ (k + 1) / optD lam eta (k + 1) := by
  rw [optD_def, optD_def]
  have hsq_ne : Real.sqrt eta ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr heta)
  have hEne : optE lam (k + 1) ≠ 0 := ne_of_gt (optE_pos hlam0 hlam1 (by omega))
  calc eta * (optE lam (k + 1) / Real.sqrt eta - optE lam k / Real.sqrt eta)
      = (Real.sqrt eta * Real.sqrt eta) *
          (optE lam (k + 1) / Real.sqrt eta - optE lam k / Real.sqrt eta) := by
        rw [Real.mul_self_sqrt heta.le]
    _ = Real.sqrt eta * (optE lam (k + 1) - optE lam k) := by field_simp [hsq_ne]
    _ = Real.sqrt eta * ((1 - lam) * lam ^ (k + 1) / optE lam (k + 1)) := by
        rw [optE_sub_eq_div hlam0 hlam1 hk]
    _ = (1 - lam) * lam ^ (k + 1) / (optE lam (k + 1) / Real.sqrt eta) := by
        field_simp [hsq_ne, hEne]

/-- Constant value of `combTildePhi` on `optD`: for all `1 ≤ i ≤ N`,
`combTildePhi lam eta N (optD lam eta) i = eta * optD lam eta N = √eta * optE lam N`. -/
theorem combTildePhi_optD_eq {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    combTildePhi lam eta N (optD lam eta) i = eta * optD lam eta N := by
  rw [combTildePhi_def]
  have hsum :
      (1 - lam) * (∑ k ∈ Icc (i + 1) N, lam ^ k / optD lam eta k) =
        ∑ k ∈ Icc (i + 1) N, (eta * optD lam eta k - eta * optD lam eta (k - 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have hd := optD_diff_eq hlam0 hlam1 heta (k := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hd
    linarith [mul_div_assoc (1 - lam) (lam ^ k) (optD lam eta k)]
  rw [hsum]
  have htele :
      ∀ m, i ≤ m →
        ∑ k ∈ Icc (i + 1) m, (eta * optD lam eta k - eta * optD lam eta (k - 1)) =
          eta * optD lam eta m - eta * optD lam eta i := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hir : i ≤ r
      · rw [sum_Icc_succ_right _ (by omega), ih hir, Nat.add_sub_cancel]; ring
      · have heq : i = r + 1 := by omega
        rw [heq, Icc_eq_empty (by omega), sum_empty, sub_self]
  rw [htele N hiN]
  ring

/-- Normalization identity `eta * optD lam eta N = √eta * optE lam N` for `0 < eta`. -/
theorem eta_mul_optD_eq {lam eta : ℝ} (heta : 0 < eta) (N : ℕ) :
    eta * optD lam eta N = Real.sqrt eta * optE lam N := by
  rw [optD_def]
  have hne : Real.sqrt eta ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr heta)
  calc eta * (optE lam N / Real.sqrt eta)
      = (Real.sqrt eta * Real.sqrt eta) * (optE lam N / Real.sqrt eta) := by
        rw [Real.mul_self_sqrt heta.le]
    _ = Real.sqrt eta * optE lam N := by field_simp [hne]

/-- Strict upper bound `eta * optD lam eta N < √(2 * eta)` for `0 < lam < 1`, `0 < eta`. -/
theorem eta_mul_optD_lt_sqrt_two_eta {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) (N : ℕ) :
    eta * optD lam eta N < Real.sqrt (2 * eta) := by
  rw [eta_mul_optD_eq heta N, Real.sqrt_mul (by norm_num), mul_comm (Real.sqrt 2)]
  exact mul_lt_mul_of_pos_left (optE_lt_sqrt_two hlam0 hlam1 N) (Real.sqrt_pos.mpr heta)

/-- Modified-first-entry identity for Section 7 (`Superblocks`): setting `dMod 1 = optD lam eta 2`
and `dMod k = optD lam eta k` for `k ≥ 2` yields
`combTildePhi lam eta N dMod 1 = eta * optD lam eta N + eta * optD lam eta 2` and
`combTildePhi lam eta N dMod i = eta * optD lam eta N` for `2 ≤ i ≤ N`. -/
theorem combTildePhi_optD_mod1 {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 2 ≤ N) :
    let dMod : ℕ → ℝ := fun k ↦ if k = 1 then optD lam eta 2 else optD lam eta k
    combTildePhi lam eta N dMod 1 = eta * optD lam eta N + eta * optD lam eta 2 ∧
      ∀ i ∈ Icc 2 N, combTildePhi lam eta N dMod i = eta * optD lam eta N := by
  intro dMod
  have hsum_eq : ∀ i, 1 ≤ i →
      ∑ k ∈ Icc (i + 1) N, lam ^ k / dMod k =
        ∑ k ∈ Icc (i + 1) N, lam ^ k / optD lam eta k := by
    intro i hi
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have hk1 : k ≠ 1 := by omega
    simp only [dMod, ite_eq_right_iff.mpr (fun h ↦ (hk1 h).elim)]
  constructor
  · have h1 := combTildePhi_optD_eq hlam0 hlam1 heta (i := 1) (N := N) le_rfl (by omega)
    rw [combTildePhi_def, hsum_eq 1 le_rfl]
    rw [combTildePhi_def, optD_one, mul_zero, add_zero] at h1
    simp only [dMod, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    linarith
  · intro i hi
    simp only [mem_Icc] at hi
    have hi_ne : i ≠ 1 := by omega
    have hopt := combTildePhi_optD_eq hlam0 hlam1 heta (i := i) (N := N) (by omega) hi.2
    rw [combTildePhi_def, hsum_eq i (by omega)]
    rw [combTildePhi_def] at hopt
    simp only [dMod, ite_eq_right_iff.mpr (fun h ↦ (hi_ne h).elim)]
    exact hopt

/-- Uniform upper bound on `combTildePhi` for the Section 7 modified sequence `dMod`:
for all `1 ≤ i ≤ N`, `combTildePhi lam eta N dMod i < √(2 * eta) + √(eta * (1 - lam))`. -/
theorem combTildePhi_optD_mod1_lt {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 2 ≤ N) :
    let dMod : ℕ → ℝ := fun k ↦ if k = 1 then optD lam eta 2 else optD lam eta k
    ∀ i ∈ Icc 1 N,
      combTildePhi lam eta N dMod i < Real.sqrt (2 * eta) + Real.sqrt (eta * (1 - lam)) := by
  intro dMod i hi
  obtain ⟨h1, hge2⟩ := combTildePhi_optD_mod1 hlam0 hlam1 heta hN
  have hopt_lt := eta_mul_optD_lt_sqrt_two_eta hlam0 hlam1 heta N
  simp only [mem_Icc] at hi
  by_cases hi1 : i = 1
  · subst hi1
    rw [h1, eta_mul_optD_eq heta 2, optE_two]
    have hlam2 : (1 - lam) * lam ^ 2 ≤ 1 - lam := by
      have h1ml : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
      nlinarith [pow_le_one₀ hlam0.le hlam1.le (n := 2)]
    have hprod : Real.sqrt eta * Real.sqrt ((1 - lam) * lam ^ 2) ≤
        Real.sqrt (eta * (1 - lam)) := by
      rw [← Real.sqrt_mul heta.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlam2 heta.le)
    linarith
  · rw [hge2 i (mem_Icc.mpr ⟨by omega, hi.2⟩)]
    linarith [Real.sqrt_nonneg (eta * (1 - lam))]

private theorem backward_le_optD {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {d : ℕ → ℝ} (hd_pos : ∀ k ∈ Icc 2 N, 0 < d k)
    (hle : ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N) :
    ∀ k ∈ Icc 1 N, d k ≤ optD lam eta k := by
  suffices h : ∀ r, r ≤ N - 1 → d (N - r) ≤ optD lam eta (N - r) by
    intro k hk
    simp only [mem_Icc] at hk
    have hr := h (N - k) (by omega)
    rwa [show N - (N - k) = k by omega] at hr
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    set k := N - r
    have hopt := combTildePhi_optD_eq hlam0 hlam1 heta (i := k) (N := N) (by omega) (by omega)
    have hdk := hle k (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← hopt, combTildePhi_def, combTildePhi_def] at hdk
    have hsum_le :
        ∑ j ∈ Icc (k + 1) N, lam ^ j / optD lam eta j ≤
          ∑ j ∈ Icc (k + 1) N, lam ^ j / d j := by
      refine sum_le_sum fun j hj ↦ ?_
      simp only [mem_Icc] at hj
      have hj_le : d j ≤ optD lam eta j := by
        have hres := ih (N - j) (by omega) (by omega)
        rwa [show N - (N - j) = j by omega] at hres
      exact div_le_div_of_nonneg_left (pow_nonneg hlam0.le j)
        (hd_pos j (mem_Icc.mpr ⟨by omega, hj.2⟩)) hj_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hlam1.le)
    exact le_of_mul_le_mul_left (by linarith : eta * d k ≤ eta * optD lam eta k) heta

private theorem backward_lt_propagate {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {d : ℕ → ℝ} (hd_pos : ∀ k ∈ Icc 2 N, 0 < d k)
    (hle : ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N)
    (hd_le : ∀ k ∈ Icc 1 N, d k ≤ optD lam eta k)
    {k0 : ℕ} (hk0_lo : 1 ≤ k0) (hk0_hi : k0 ≤ N) (hstrict : d k0 < optD lam eta k0) :
    d 1 < optD lam eta 1 := by
  by_cases h1 : k0 = 1
  · rwa [h1] at hstrict
  · have hopt1 := combTildePhi_optD_eq hlam0 hlam1 heta (i := 1) (N := N) le_rfl hN
    have hd1 := hle 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
    rw [← hopt1, combTildePhi_def, combTildePhi_def] at hd1
    have hsum_lt :
        ∑ j ∈ Icc (1 + 1) N, lam ^ j / optD lam eta j <
          ∑ j ∈ Icc (1 + 1) N, lam ^ j / d j := by
      refine sum_lt_sum ?_ ⟨k0, mem_Icc.mpr ⟨by omega, hk0_hi⟩, ?_⟩
      · intro j hj
        simp only [mem_Icc] at hj
        exact div_le_div_of_nonneg_left (pow_nonneg hlam0.le j)
          (hd_pos j (mem_Icc.mpr ⟨by omega, hj.2⟩))
          (hd_le j (mem_Icc.mpr ⟨by omega, hj.2⟩))
      · exact div_lt_div_of_pos_left (pow_pos hlam0 k0)
          (hd_pos k0 (mem_Icc.mpr ⟨by omega, hk0_hi⟩)) hstrict
    have hmul := mul_lt_mul_of_pos_left hsum_lt (sub_pos.mpr hlam1)
    exact lt_of_mul_lt_mul_left (by linarith : eta * d 1 < eta * optD lam eta 1) heta.le

private theorem eq_optD_of_le_min {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {d : ℕ → ℝ} (hd1 : 0 ≤ d 1)
    (hd_pos : ∀ k ∈ Icc 2 N, 0 < d k)
    (hmin : ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N) :
    ∀ k ∈ Icc 1 N, d k = optD lam eta k := by
  have hd_le := backward_le_optD hlam0 hlam1 heta hN hd_pos hmin
  intro k hk
  by_contra hne
  have hlt : d k < optD lam eta k := lt_of_le_of_ne (hd_le k hk) hne
  simp only [mem_Icc] at hk
  have hd1_lt := backward_lt_propagate hlam0 hlam1 heta hN hd_pos hmin hd_le hk.1 hk.2 hlt
  rw [optD_one] at hd1_lt
  linarith

/-- Exact minimax lower bound for `combTildePhi`: for any `0 < lam < 1`, `0 < eta`, `1 ≤ N`,
and any sequence `d` with `0 ≤ d 1` and `∀ k ∈ Icc 2 N, 0 < d k`, there exists `i ∈ Icc 1 N`
with `eta * optD lam eta N ≤ combTildePhi lam eta N d i`. -/
theorem combTildePhi_minimax_lower {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {d : ℕ → ℝ} (hd1 : 0 ≤ d 1)
    (hd_pos : ∀ k ∈ Icc 2 N, 0 < d k) :
    ∃ i ∈ Icc 1 N, eta * optD lam eta N ≤ combTildePhi lam eta N d i := by
  by_contra hno
  push Not at hno
  have hle : ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N :=
    fun i hi ↦ (hno i hi).le
  have hd_le := backward_le_optD hlam0 hlam1 heta hN hd_pos hle
  have hN_lt := hno N (mem_Icc.mpr ⟨hN, le_rfl⟩)
  rw [combTildePhi_def, Icc_eq_empty (by omega), sum_empty, mul_zero, zero_add] at hN_lt
  have hdN_lt : d N < optD lam eta N := lt_of_mul_lt_mul_left hN_lt heta.le
  have hd1_lt := backward_lt_propagate hlam0 hlam1 heta hN hd_pos hle hd_le hN le_rfl hdN_lt
  rw [optD_one] at hd1_lt
  linarith

/-- **Lemma 5.5** (`\label{minmaxphilem}`): if an admissible sequence `d` (`0 ≤ d 1`,
`∀ k ∈ Icc 2 N, 0 < d k`) minimizes `max_{1 ≤ i ≤ N} combTildePhi lam eta N d i` among all
admissible sequences `d'`, then `combTildePhi lam eta N d i = eta * optD lam eta N` for all
`1 ≤ i ≤ N`. -/
theorem lemma_minmaxphilem {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {d : ℕ → ℝ} (hd1 : 0 ≤ d 1)
    (hd_pos : ∀ k ∈ Icc 2 N, 0 < d k)
    (hmin : ∀ d' : ℕ → ℝ, 0 ≤ d' 1 → (∀ k ∈ Icc 2 N, 0 < d' k) →
      ∀ i ∈ Icc 1 N, ∃ j ∈ Icc 1 N, combTildePhi lam eta N d i ≤ combTildePhi lam eta N d' j) :
    ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i = eta * optD lam eta N := by
  have hle : ∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := hmin (optD lam eta) (by simp)
      (fun k hk ↦ optD_pos hlam0 hlam1 heta (mem_Icc.mp hk).1) i hi
    simp only [mem_Icc] at hj
    rwa [combTildePhi_optD_eq hlam0 hlam1 heta hj.1 hj.2] at hij
  have hd_eq := eq_optD_of_le_min hlam0 hlam1 heta hN hd1 hd_pos hle
  intro i hi
  simp only [mem_Icc] at hi
  rw [← combTildePhi_optD_eq hlam0 hlam1 heta hi.1 hi.2, combTildePhi_def, combTildePhi_def,
      hd_eq i (mem_Icc.mpr hi)]
  congr 2
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [mem_Icc] at hk
  rw [hd_eq k (mem_Icc.mpr ⟨by omega, hk.2⟩)]

/-- **Lemma 5.6** (`\label{recal}`): `optD lam eta` is the unique admissible sequence on
`Icc 1 N` minimizing `max_{1 ≤ i ≤ N} combTildePhi lam eta N d i` (achieving the minimax value
`y_min = eta * optD lam eta N`); moreover `optD lam eta 1 = 0` and it satisfies the recurrence
`optD lam eta (k + 1) = (optD lam eta k + √((optD lam eta k)^2 + 4(1-λ)λ^{k+1}/η))/2`. -/
theorem lemma_recal {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) :
    (0 ≤ optD lam eta 1 ∧ (∀ k ∈ Icc 2 N, 0 < optD lam eta k) ∧
      (∀ i ∈ Icc 1 N, combTildePhi lam eta N (optD lam eta) i = eta * optD lam eta N)) ∧
    (∀ d : ℕ → ℝ, 0 ≤ d 1 → (∀ k ∈ Icc 2 N, 0 < d k) →
      (∀ i ∈ Icc 1 N, combTildePhi lam eta N d i ≤ eta * optD lam eta N) →
      ∀ k ∈ Icc 1 N, d k = optD lam eta k) ∧
    (optD lam eta 1 = 0 ∧ ∀ k, 1 ≤ k →
      optD lam eta (k + 1) =
        (optD lam eta k +
          Real.sqrt ((optD lam eta k) ^ 2 + 4 * (1 - lam) * lam ^ (k + 1) / eta)) / 2) :=
  ⟨⟨by simp, fun _ hk ↦ optD_pos hlam0 hlam1 heta (mem_Icc.mp hk).1,
    fun _ hi ↦ combTildePhi_optD_eq hlam0 hlam1 heta (mem_Icc.mp hi).1 (mem_Icc.mp hi).2⟩,
   fun _ hd1 hd_pos hmin ↦ eq_optD_of_le_min hlam0 hlam1 heta hN hd1 hd_pos hmin,
   ⟨optD_one lam eta, fun _ hk ↦ optD_succ heta hk⟩⟩

/-- **Lemma 5.4** (`\label{sumlemprime}`), exact minimax form: for `0 < lam < 1`, `0 < eta`,
`1 ≤ N`, and any sequence `c` with `0 ≤ c 1` and `∀ k ∈ Icc 2 N, 0 < c k`, there exists
`i ∈ Icc 1 N` such that `√eta * optE lam N ≤ combPhiPrime lam eta N c i`. -/
theorem lemma_sumlemprime {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ} (hc1 : 0 ≤ c 1)
    (hc_pos : ∀ k ∈ Icc 2 N, 0 < c k) :
    ∃ i ∈ Icc 1 N, Real.sqrt eta * optE lam N ≤ combPhiPrime lam eta N c i := by
  have hrpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  obtain ⟨i, hi, hlow⟩ := combTildePhi_minimax_lower hlam0 hlam1 heta hN
    (d := fun k ↦ (Real.sqrt lam) ^ k * c k)
    (mul_nonneg (pow_nonneg hrpos.le 1) hc1)
    (fun k hk ↦ mul_pos (pow_pos hrpos k) (hc_pos k hk))
  refine ⟨i, hi, ?_⟩
  rw [combPhiPrime_eq_combTildePhi hlam0 N c i, ← eta_mul_optD_eq heta N]
  exact hlow

/-- **Lemma 5.4** (`\label{sumlemprime}`), explicit quantitative lower bound: for `0 < lam < 1`,
`0 < eta`, `2 ≤ N`, and any `c` with `0 ≤ c 1` and `∀ k ∈ Icc 2 N, 0 < c k`, there exists
`i ∈ Icc 1 N` such that
`√eta * (√(2 * lam * (1 - lam ^ N)) - 2 * √(1 - lam)) ≤ combPhiPrime lam eta N c i`. -/
theorem lemma_sumlemprime_explicit {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℝ} (hc1 : 0 ≤ c 1)
    (hc_pos : ∀ k ∈ Icc 2 N, 0 < c k) :
    ∃ i ∈ Icc 1 N,
      Real.sqrt eta * (Real.sqrt (2 * lam * (1 - lam ^ N)) - 2 * Real.sqrt (1 - lam)) ≤
        combPhiPrime lam eta N c i := by
  obtain ⟨i, hi, hlow⟩ := lemma_sumlemprime hlam0 hlam1 heta (by omega) hc1 hc_pos
  exact ⟨i, hi, le_trans
    (mul_le_mul_of_nonneg_left (optE_gt_explicit hlam0 hlam1 hN).le (Real.sqrt_nonneg eta)) hlow⟩

/-- **Lemma 5.4** (`\label{sumlemprime}`), asymptotic `1 - ε` corollary: for any `ε ∈ (0, 1)`,
any `lam ∈ (1 - ε ^ 2 / 16, 1)`, and any `N ≥ 2` with `lam ^ N ≤ ε / 4`, every sequence `c`
with `0 ≤ c 1` and `∀ k ∈ Icc 2 N, 0 < c k` satisfies
`∃ i ∈ Icc 1 N, √(2 * eta) * (1 - ε) ≤ combPhiPrime lam eta N c i`. -/
theorem lemma_sumlemprime_asymptotic {eps lam eta : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hlam_lo : 1 - eps ^ 2 / 16 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {N : ℕ} (hN : 2 ≤ N) (hlamN : lam ^ N ≤ eps / 4)
    {c : ℕ → ℝ} (hc1 : 0 ≤ c 1) (hc_pos : ∀ k ∈ Icc 2 N, 0 < c k) :
    ∃ i ∈ Icc 1 N, Real.sqrt (2 * eta) * (1 - eps) ≤ combPhiPrime lam eta N c i := by
  have hlam0 : 0 < lam := by nlinarith
  obtain ⟨i, hi, hlow⟩ := lemma_sumlemprime_explicit hlam0 hlam1 heta hN hc1 hc_pos
  refine ⟨i, hi, ?_⟩
  have hsq_err : 2 * Real.sqrt (1 - lam) < eps / 2 := by
    have hlt : Real.sqrt (1 - lam) < eps / 4 := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    linarith
  have hprod : (1 - eps / 2) ^ 2 ≤ lam * (1 - lam ^ N) := by
    have h3 : (1 - eps / 2) ^ 2 ≤ (1 - eps ^ 2 / 16) * (1 - eps / 4) := by
      have hdiff : (1 - eps ^ 2 / 16) * (1 - eps / 4) - (1 - eps / 2) ^ 2 =
          eps * (3 / 4 - 5 / 16 * eps + 1 / 64 * eps ^ 2) := by ring
      have hq : 0 ≤ 3 / 4 - 5 / 16 * eps + 1 / 64 * eps ^ 2 := by nlinarith
      nlinarith
    have h4 : (1 - eps ^ 2 / 16) * (1 - eps / 4) ≤ lam * (1 - lam ^ N) :=
      mul_le_mul hlam_lo.le (by linarith) (by linarith) (by nlinarith)
    linarith
  have hsq_main : Real.sqrt 2 * (1 - eps / 2) ≤ Real.sqrt (2 * lam * (1 - lam ^ N)) := by
    have hlhs : Real.sqrt (2 * (1 - eps / 2) ^ 2) = Real.sqrt 2 * (1 - eps / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    rw [← hlhs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hcomb : Real.sqrt 2 * (1 - eps) ≤
      Real.sqrt (2 * lam * (1 - lam ^ N)) - 2 * Real.sqrt (1 - lam) := by nlinarith
  have hsplit : Real.sqrt (2 * eta) * (1 - eps) = Real.sqrt eta * (Real.sqrt 2 * (1 - eps)) := by
    rw [Real.sqrt_mul (by norm_num)]; ring
  rw [hsplit]
  exact le_trans (mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg eta)) hlow

end Papers.arxiv_2107_00461
