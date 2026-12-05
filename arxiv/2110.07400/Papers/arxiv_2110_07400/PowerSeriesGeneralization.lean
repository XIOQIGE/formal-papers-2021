module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On the sum of the values of a
   polynomial at natural numbers which form a decreasing arithmetic progression",
   arXiv:2110.07400 (v1), https://arxiv.org/abs/2110.07400. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07400.Defs
public import PaperLib.Combinatorics.Enumerative.PolynomialGenerating
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic

/-!
# Formal Power Series Approach and Generalization to $\mathscr{E}_D$

This module formalizes the final subsection (*"Study of the spaces $\mathscr{E}_d$ through formal
power series and generalization"*) of Bakir Farhi, *"On the sum of the values of a polynomial at
natural numbers which form a decreasing arithmetic progression"* (`arXiv:2110.07400v1`). All
results are proved under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2110.07400».seqConv`, `Papers.«arxiv-2110.07400».diracSeq`,
  `Papers.«arxiv-2110.07400».ogf`, `Papers.«arxiv-2110.07400».periodicDeltaSeq`: ordinary
  convolution of real sequences, the Dirac delta sequence $\boldsymbol{\delta}$, the ordinary
  generating series $\sigma(\mathbf{u}) \in \mathbb{R}\llbracket X \rrbracket$, and the periodic
  multiple-of-$d$ indicator sequence $\boldsymbol{\delta}^{(d)}$.
* `Papers.«arxiv-2110.07400».geomSumPoly`: the geometric-sum polynomial
  $1 + X + X^2 + \dots + X^{d - 1} \in \mathbb{R}[X]$.
* `Papers.«arxiv-2110.07400».genProgSubspace`: the generalized $\mathbb{R}$-linear subspace
  $\mathscr{E}_D = \{P \in \mathbb{R}[X] \mid D \mid A_P\}$ attached to $D \in \mathbb{R}[X]$.
* `Papers.«arxiv-2110.07400».polySeqConv`: the polynomial sequence convolution $P * Q \in
  \mathbb{R}[X]$ whose evaluation at every $n \in \mathbb{N}$ equals $\sum_{k=0}^n P(k) Q(n - k)$.
* `Papers.«arxiv-2110.07400».genProgGen`, `Papers.«arxiv-2110.07400».genBasisElem`,
  `Papers.«arxiv-2110.07400».genProgPolyBasis`: the canonical generator $h \in \mathbb{R}[X]$
  satisfying $(1 - X)^d \sum_{n \ge 0} h(n) X^n = D(X)$ and the resulting $\mathbb{R}$-basis
  $(h, h * 1, h * X, h * X^2, \dots)$ of $\mathscr{E}_D$.
* `Papers.«arxiv-2110.07400».binomConvShiftEquiv`: the $\mathbb{R}$-linear isomorphism
  $\mathbb{R}[X] \simeqₗ[\mathbb{R}] \{g \in \mathbb{R}[X] \mid g(-1) = 0\}$ sending $f$ to the
  unique polynomial $g$ with $g(-1) = 0$ and
  $(\binom{X + d}{d} - \binom{X}{d}) * f = \binom{X + d}{d} g(X + d) - \binom{X}{d} g(X)$.

## Main Results

* `Papers.«arxiv-2110.07400».ogf_seqConv`,
  `Papers.«arxiv-2110.07400».one_sub_X_pow_mul_ogf_periodicDeltaSeq`,
  `Papers.«arxiv-2110.07400».progSum_eq_seqConv_periodicDeltaSeq`: convolution algebra laws,
  $\sigma(\boldsymbol{\delta}^{(d)}) = (1 - X^d)^{-1}$, and $S_{P, d} = \boldsymbol{\delta}^{(d)}
  * P$.
* `Papers.«arxiv-2110.07400».ogf_polynomial_iff` and
  `Papers.«arxiv-2110.07400».eq_genSeriesNum_and_natDegree_of_ogf_eq`: rational ordinary
  generating function characterization of nonzero real polynomial sequences and canonical
  numerator $A_P = P.\text{genSeriesNum}$.
* `Papers.«arxiv-2110.07400».mem_progPolySubspace_iff_geomSumPoly_dvd_genSeriesNum`:
  $P \in \mathscr{E}_d \iff (1 + X + \dots + X^{d - 1}) \mid A_P$, and
  `Papers.«arxiv-2110.07400».progPolySubspace_eq_genProgSubspace`:
  $\mathscr{E}_d = \mathscr{E}_{1 + X + \dots + X^{d - 1}}$.
* `Papers.«arxiv-2110.07400».genProgPolyBasis` (repaired $\alpha = d$ basis theorem for
  $\mathscr{E}_D$), together with genuine-carrier counterexamples
  `Papers.«arxiv-2110.07400».not_exists_evalNatPowerSeries_alpha_lt_d` ($\alpha < d$) and
  `Papers.«arxiv-2110.07400».span_genBasisElem_ne_genProgSubspace_alpha_gt_d` ($\alpha > d$)
  demonstrating that the unbound exponent $\alpha$ in the source display must equal $d$.
* `Papers.«arxiv-2110.07400».geomSumPoly_mul_invOneSubPow_eq_binomPoly_sub`,
  `Papers.«arxiv-2110.07400».existsUnique_eval_neg_one_eq_zero_and_polySeqConv_eq`, and
  `Papers.«arxiv-2110.07400».bijective_binomConvShiftToHyperplane`: both identities deriving the
  main structure theorem on $\mathscr{E}_d$ from the general basis theorem on $\mathscr{E}_D$.
* `Papers.«arxiv-2110.07400».isCompl_genProgSubspace_degreeLT`,
  `Papers.«arxiv-2110.07400».isCompl_genProgSubspace_degreeLE`, and
  `Papers.«arxiv-2110.07400».codim_genProgSubspace`:
  $\mathscr{E}_D \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ and
  $\mathrm{codim}_{\mathbb{R}[X]} \mathscr{E}_D = d - 1$.
-/

public section

namespace Papers.arxiv_2110_07400

open Polynomial Finset

/-! ### Ordinary sequence convolution, Dirac sequences, and ordinary generating series -/

/-- Ordinary Cauchy convolution $(\mathbf{a} * \mathbf{b})_n = \sum_{k=0}^n a_k b_{n - k}$ of two
real sequences. -/
def seqConv (a b : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ ∑ k ∈ range (n + 1), a k * b (n - k)

/-- Unapplied unfolding equation for `seqConv`. -/
theorem seqConv_def (a b : ℕ → ℝ) :
    seqConv a b = fun n ↦ ∑ k ∈ range (n + 1), a k * b (n - k) := by rfl

@[simp, grind =] theorem seqConv_apply (a b : ℕ → ℝ) (n : ℕ) :
    seqConv a b n = ∑ k ∈ range (n + 1), a k * b (n - k) := by rfl

/-- The Dirac delta sequence $\boldsymbol{\delta} = (\delta_n)_{n \in \mathbb{N}}$ with
$\delta_0 = 1$ and $\delta_n = 0$ for $n \ge 1$. -/
def diracSeq : ℕ → ℝ :=
  fun n ↦ if n = 0 then 1 else 0

/-- Unapplied unfolding equation for `diracSeq`. -/
theorem diracSeq_def : diracSeq = fun n ↦ if n = 0 then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem diracSeq_apply (n : ℕ) : diracSeq n = if n = 0 then 1 else 0 := by rfl

/-- The Dirac delta sequence equals $1$ at index $0$. -/
theorem diracSeq_zero : diracSeq 0 = 1 := by rfl

/-- The Dirac delta sequence vanishes at every nonzero index. -/
theorem diracSeq_of_ne_zero {n : ℕ} (hn : n ≠ 0) : diracSeq n = 0 := by simp [hn]

/-- The ordinary generating series $\sigma(\mathbf{u}) = \sum_{n=0}^{\infty} u_n X^n \in
\mathbb{R}\llbracket X \rrbracket$ of a real sequence. -/
def ogf (u : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk u

/-- Unapplied unfolding equation for `ogf`. -/
theorem ogf_def (u : ℕ → ℝ) : ogf u = PowerSeries.mk u := by rfl

@[simp, grind =] theorem coeff_ogf (u : ℕ → ℝ) (n : ℕ) : PowerSeries.coeff n (ogf u) = u n := by
  simp [ogf]

@[simp] theorem constantCoeff_ogf (u : ℕ → ℝ) : PowerSeries.constantCoeff (ogf u) = u 0 := by
  simp [ogf]

/-- Two real sequences have equal ordinary generating series if and only if they are equal. -/
theorem ogf_injective : Function.Injective ogf := fun u v huv ↦ by
  ext n; simpa using congrArg (PowerSeries.coeff n) huv

@[simp] theorem ogf_inj {u v : ℕ → ℝ} : ogf u = ogf v ↔ u = v := ogf_injective.eq_iff

@[simp] theorem ogf_zero : ogf 0 = 0 := by ext n; simp

@[simp] theorem ogf_diracSeq : ogf diracSeq = 1 := by
  ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [*, PowerSeries.coeff_one]

/-- Evaluating a polynomial $P \in \mathbb{R}[X]$ along $\mathbb{N}$ gives
`P.evalNatPowerSeries`. -/
@[simp] theorem ogf_eval_nat (P : ℝ[X]) :
    ogf (fun n : ℕ ↦ P.eval (n : ℝ)) = P.evalNatPowerSeries := by
  rw [ogf_def, Polynomial.evalNatPowerSeries_def]

/-- Fundamental multiplication bridge $\sigma(\mathbf{a} * \mathbf{b}) = \sigma(\mathbf{a}) \cdot
\sigma(\mathbf{b})$. -/
theorem ogf_seqConv (a b : ℕ → ℝ) : ogf (seqConv a b) = ogf a * ogf b := by
  ext n
  rw [coeff_ogf, seqConv_apply, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- Commutativity of ordinary sequence convolution. -/
theorem seqConv_comm (a b : ℕ → ℝ) : seqConv a b = seqConv b a :=
  ogf_injective (by rw [ogf_seqConv, ogf_seqConv, mul_comm])

/-- Associativity of ordinary sequence convolution. -/
theorem seqConv_assoc (a b c : ℕ → ℝ) :
    seqConv (seqConv a b) c = seqConv a (seqConv b c) :=
  ogf_injective (by rw [ogf_seqConv, ogf_seqConv, ogf_seqConv, ogf_seqConv, mul_assoc])

/-- Left identity law $\boldsymbol{\delta} * \mathbf{a} = \mathbf{a}$. -/
@[simp] theorem diracSeq_seqConv (a : ℕ → ℝ) : seqConv diracSeq a = a :=
  ogf_injective (by rw [ogf_seqConv, ogf_diracSeq, one_mul])

/-- Right identity law $\mathbf{a} * \boldsymbol{\delta} = \mathbf{a}$. -/
@[simp] theorem seqConv_diracSeq (a : ℕ → ℝ) : seqConv a diracSeq = a :=
  ogf_injective (by rw [ogf_seqConv, ogf_diracSeq, mul_one])

/-- Every real sequence $(a_n)_{n \in \mathbb{N}}$ with $a_0 \neq 0$ admits a two-sided
convolution inverse. -/
theorem exists_seqConv_inv {a : ℕ → ℝ} (ha : a 0 ≠ 0) :
    ∃ b : ℕ → ℝ, seqConv a b = diracSeq ∧ seqConv b a = diracSeq := by
  have hu : IsUnit (ogf a) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ogf]; exact isUnit_iff_ne_zero.mpr ha
  obtain ⟨u, huv⟩ := hu
  have hmk :
      ogf (fun n ↦ PowerSeries.coeff n (↑u⁻¹ : PowerSeries ℝ)) = (↑u⁻¹ : PowerSeries ℝ) := by
    ext n; simp
  exact ⟨fun n ↦ PowerSeries.coeff n (↑u⁻¹ : PowerSeries ℝ),
    ogf_injective (by rw [ogf_seqConv, hmk, ← huv, Units.mul_inv, ogf_diracSeq]),
    ogf_injective (by rw [ogf_seqConv, hmk, ← huv, Units.inv_mul, ogf_diracSeq])⟩

/-- The periodic multiple-of-$d$ indicator sequence $\boldsymbol{\delta}^{(d)}$ defined by
$\delta_n^{(d)} = 1$ if $d \mid n$ and $0$ otherwise. -/
def periodicDeltaSeq (d : ℕ) : ℕ → ℝ :=
  fun n ↦ if d ∣ n then 1 else 0

/-- Unapplied unfolding equation for `periodicDeltaSeq`. -/
theorem periodicDeltaSeq_def (d : ℕ) :
    periodicDeltaSeq d = fun n ↦ if d ∣ n then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem periodicDeltaSeq_apply (d n : ℕ) :
    periodicDeltaSeq d n = if d ∣ n then 1 else 0 := by rfl

/-- At step $d = 1$, $\boldsymbol{\delta}^{(1)}$ is the constant sequence $1$. -/
@[simp] theorem periodicDeltaSeq_one : periodicDeltaSeq 1 = fun _ ↦ 1 := by ext n; simp

/-- At $d = 0$, $\boldsymbol{\delta}^{(0)}$ coincides with the Dirac sequence
$\boldsymbol{\delta}$. -/
@[simp] theorem periodicDeltaSeq_zero : periodicDeltaSeq 0 = diracSeq := by ext n; simp

/-- Closed-form generating series identity $(1 - X^d) \sigma(\boldsymbol{\delta}^{(d)}) = 1$ for
every positive integer $d$. -/
theorem one_sub_X_pow_mul_ogf_periodicDeltaSeq {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * ogf (periodicDeltaSeq d) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [coeff_ogf, periodicDeltaSeq_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · have hlt : ¬ d ≤ 0 := by omega
    simp [hlt]
  · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    by_cases hle : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
      have hdvd : d ∣ n ↔ d ∣ n - d := ⟨fun h ↦ Nat.dvd_sub h dvd_rfl,
        fun h ↦ by simpa [Nat.sub_add_cancel hle] using dvd_add h dvd_rfl⟩
      by_cases hdn : d ∣ n
      · simp [hdn, hdvd.mp hdn]
      · simp [hdn, mt hdvd.mpr hdn]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
      have hndvd : ¬ d ∣ n := fun h ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hndvd]

/-- Commuted form $\sigma(\boldsymbol{\delta}^{(d)}) (1 - X^d) = 1$ for $d > 0$. -/
theorem ogf_periodicDeltaSeq_mul_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    ogf (periodicDeltaSeq d) * (1 - PowerSeries.X ^ d) = 1 := by
  rw [mul_comm, one_sub_X_pow_mul_ogf_periodicDeltaSeq hd]

/-- Fundamental convolution representation $S_{P, d}(n) = (\boldsymbol{\delta}^{(d)} * P)(n)$ for
$d > 0$. -/
theorem progSum_apply_eq_seqConv_periodicDeltaSeq {d : ℕ} (hd : 0 < d) (P : ℝ[X]) (n : ℕ) :
    progSum P d n = seqConv (periodicDeltaSeq d) (fun m : ℕ ↦ P.eval (m : ℝ)) n := by
  rw [progSum_def, seqConv_apply]
  simp only [periodicDeltaSeq_apply, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k * d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [mem_filter, mem_range]
    have hk' : k ≤ n / d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact ⟨Nat.lt_succ_of_le ((Nat.mul_le_mul_right d hk').trans (Nat.div_mul_le_self n d)),
      ⟨k, mul_comm k d⟩⟩
  · intro _ _ _ _ hmul; exact Nat.eq_of_mul_eq_mul_right hd hmul
  · intro m hm
    rw [mem_filter, mem_range] at hm
    obtain ⟨hmlt, k, rfl⟩ := hm
    have hkdiv : k ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr
      (by simpa [mul_comm] using Nat.lt_succ_iff.mp hmlt)
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le hkdiv), mul_comm k d⟩

/-- Unapplied sequence equality $S_{P, d} = \boldsymbol{\delta}^{(d)} * P$ for $d > 0$. -/
theorem progSum_eq_seqConv_periodicDeltaSeq {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    progSum P d = seqConv (periodicDeltaSeq d) (fun m : ℕ ↦ P.eval (m : ℝ)) :=
  funext (progSum_apply_eq_seqConv_periodicDeltaSeq hd P)

/-! ### Rational ordinary generating series of real polynomial sequences and $A_P$ -/

/-- Rational ordinary generating function characterization of nonzero real polynomial sequences
(Stanley's Corollary 4.3.1 over $\mathbb{R}$): a nonzero sequence $a : \mathbb{N} \to \mathbb{R}$
is polynomial in $n$ if and only if $\sigma(a) = U(X) (1 - X)^{-\alpha}$ with $\alpha > 0$,
$\deg U < \alpha$, and $U(1) \neq 0$. -/
theorem ogf_polynomial_iff {a : ℕ → ℝ} (ha : a ≠ 0) :
    (∃ P : ℝ[X], ∀ n : ℕ, a n = P.eval (n : ℝ)) ↔
      ∃ (α : ℕ) (U : ℝ[X]), 0 < α ∧ U.degree < (α : WithBot ℕ) ∧ U.eval 1 ≠ 0 ∧
        ogf a = (U : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ α).val := by
  rw [ogf_def]; exact PowerSeries.exists_polynomial_eval_eq_iff_invOneSubPow ha

/-- Exact degree conclusion in Stanley's rational generating function characterization over
$\mathbb{R}$: if $\sigma(n \mapsto P(n)) = U(X) (1 - X)^{-\alpha}$ with $\alpha > 0$ and
$U(1) \neq 0$, then $P \neq 0$, $\deg P = \alpha - 1$, and $U = A_P$. -/
theorem eq_genSeriesNum_and_natDegree_of_ogf_eq {P U : ℝ[X]} {α : ℕ} (hα : 0 < α)
    (hU1 : U.eval 1 ≠ 0)
    (h : ogf (fun n : ℕ ↦ P.eval (n : ℝ)) =
      (U : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ α).val) :
    P ≠ 0 ∧ α = P.natDegree + 1 ∧ P.natDegree = α - 1 ∧
      P.degree = ((α - 1 : ℕ) : WithBot ℕ) ∧ U = P.genSeriesNum := by
  rw [ogf_eval_nat] at h
  exact Polynomial.eq_genSeriesNum_and_natDegree_of_evalNatPowerSeries_eq hα hU1 h

/-- Uniqueness and canonical representation of the numerator polynomial $A_P \in \mathbb{R}[X]$
satisfying $\sum_{n \ge 0} P(n) X^n = A_P(X) (1 - X)^{-(\deg P + 1)}$. -/
theorem existsUnique_ogf_eval_nat_eq_mul_invOneSubPow (P : ℝ[X]) :
    ∃! A : ℝ[X],
      ogf (fun n : ℕ ↦ P.eval (n : ℝ)) =
        (A : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val := by
  refine ⟨P.genSeriesNum, ?_, ?_⟩
  · rw [ogf_eval_nat]; exact P.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow
  · intro A hA
    rw [ogf_eval_nat, Polynomial.evalNatPowerSeries_eq_mul_invOneSubPow_iff] at hA
    exact Polynomial.eq_genSeriesNum_of_one_sub_X_pow_mul hA

/-- For every nonzero real polynomial $P$, the canonical numerator $A_P = P.\text{genSeriesNum}$
satisfies $A_P \neq 0$, $A_P(1) \neq 0$, and $\deg A_P \le \deg P$. -/
theorem genSeriesNum_ne_zero_and_eval_one_and_degree_le {P : ℝ[X]} (hP : P ≠ 0) :
    P.genSeriesNum ≠ 0 ∧ P.genSeriesNum.eval 1 ≠ 0 ∧
      P.genSeriesNum.natDegree ≤ P.natDegree ∧ P.genSeriesNum.degree ≤ P.degree :=
  ⟨Polynomial.genSeriesNum_ne_zero hP, Polynomial.eval_one_genSeriesNum_ne_zero hP,
    P.natDegree_genSeriesNum_le, Polynomial.degree_genSeriesNum_le_of_ne_zero hP⟩

/-! ### Cyclotomic-sum polynomial, coprimality with $(1 - X)^\alpha$, and $\mathscr{E}_d$ -/

/-- The geometric-sum polynomial $1 + X + X^2 + \dots + X^{d - 1} \in \mathbb{R}[X]$. -/
noncomputable def geomSumPoly (d : ℕ) : ℝ[X] :=
  ∑ i ∈ range d, (X : ℝ[X]) ^ i

/-- Unapplied unfolding equation for `geomSumPoly`. -/
theorem geomSumPoly_def (d : ℕ) : geomSumPoly d = ∑ i ∈ range d, (X : ℝ[X]) ^ i := by rfl

@[simp] theorem geomSumPoly_zero : geomSumPoly 0 = 0 := by simp [geomSumPoly_def]

@[simp] theorem geomSumPoly_one : geomSumPoly 1 = 1 := by simp [geomSumPoly_def]

/-- Algebraic factorization $(1 - X)(1 + X + X^2 + \dots + X^{d - 1}) = 1 - X^d$ in
$\mathbb{R}[X]$. -/
theorem one_sub_X_mul_geomSumPoly (d : ℕ) :
    (1 - (X : ℝ[X])) * geomSumPoly d = 1 - X ^ d := by
  rw [geomSumPoly_def, mul_comm]; have h := geom_sum_mul (X : ℝ[X]) d; linear_combination -h

/-- Evaluating $1 + X + \dots + X^{d - 1}$ at $X = 1$ gives $d$. -/
@[simp] theorem eval_one_geomSumPoly (d : ℕ) : (geomSumPoly d).eval 1 = (d : ℝ) := by
  rw [geomSumPoly_def]; simp

/-- For $d > 0$, evaluating $1 + X + \dots + X^{d - 1}$ at $X = 1$ yields a nonzero real number. -/
theorem eval_one_geomSumPoly_ne_zero {d : ℕ} (hd : 0 < d) :
    (geomSumPoly d).eval 1 ≠ 0 := by
  rw [eval_one_geomSumPoly]; exact Nat.cast_ne_zero.mpr hd.ne'

/-- For $d > 0$, the geometric-sum polynomial $1 + X + \dots + X^{d - 1}$ is nonzero. -/
theorem geomSumPoly_ne_zero {d : ℕ} (hd : 0 < d) : geomSumPoly d ≠ 0 := fun h0 ↦
  eval_one_geomSumPoly_ne_zero hd (by simp [h0])

@[simp] theorem degree_geomSumPoly {d : ℕ} (hd : 0 < d) :
    (geomSumPoly d).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_sub_one, geomSumPoly_def]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · rw [ih (Nat.succ_pos m), degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)

@[simp] theorem natDegree_geomSumPoly {d : ℕ} (hd : 0 < d) :
    (geomSumPoly d).natDegree = d - 1 :=
  natDegree_eq_of_degree_eq_some (degree_geomSumPoly hd)

/-- Any real polynomial $D$ with $D(1) \neq 0$ is coprime in $\mathbb{R}[X]$ to $(1 - X)^\alpha$
for every $\alpha \in \mathbb{N}$: Bézout identity via polynomial division by $X - 1$. -/
theorem isCoprime_of_eval_one_ne_zero_pow_one_sub_X {D : ℝ[X]} (hD : D.eval 1 ≠ 0) (α : ℕ) :
    IsCoprime D ((1 - (X : ℝ[X])) ^ α) := by
  have h1 : IsCoprime D (1 - (X : ℝ[X])) := by
    refine ⟨C (D.eval 1)⁻¹, C (D.eval 1)⁻¹ * (D /ₘ (X - 1)), ?_⟩
    have hmod := Polynomial.modByMonic_add_div D (X - C (1 : ℝ))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, C_1] at hmod
    have hC : C (D.eval 1) = D + (1 - X) * (D /ₘ (X - 1)) := by linear_combination hmod
    calc C (D.eval 1)⁻¹ * D + C (D.eval 1)⁻¹ * (D /ₘ (X - 1)) * (1 - X)
        = C (D.eval 1)⁻¹ * (D + (1 - X) * (D /ₘ (X - 1))) := by ring
      _ = C (D.eval 1)⁻¹ * C (D.eval 1) := by rw [← hC]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  exact h1.pow_right

/-- Power-series clearing formula for $S_{P, d}$: for $d > 0$ and any $P \in \mathbb{R}[X]$,
$(1 + X + \dots + X^{d - 1})(1 - X)^{\deg P + 2} \sigma(S_{P, d}) = A_P(X)$. -/
theorem geomSumPoly_mul_one_sub_X_pow_mul_ogf_progSum {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    (((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ)) *
      ogf (progSum P d) = (P.genSeriesNum : PowerSeries ℝ) := by
  have hfact : geomSumPoly d * (1 - X) ^ (P.natDegree + 2) =
      (1 - X) ^ (P.natDegree + 1) * (1 - X ^ d) := by
    calc geomSumPoly d * (1 - X) ^ (P.natDegree + 2)
        = (1 - X) ^ (P.natDegree + 1) * ((1 - X) * geomSumPoly d) := by ring
      _ = (1 - X) ^ (P.natDegree + 1) * (1 - X ^ d) := by rw [one_sub_X_mul_geomSumPoly]
  have hcoe :
      (((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ)) =
        (1 - PowerSeries.X) ^ (P.natDegree + 1) * (1 - PowerSeries.X ^ d) := by
    rw [hfact]; push_cast; rfl
  rw [hcoe, progSum_eq_seqConv_periodicDeltaSeq hd, ogf_seqConv, ogf_eval_nat, mul_assoc,
    ← mul_assoc (1 - PowerSeries.X ^ d), one_sub_X_pow_mul_ogf_periodicDeltaSeq hd, one_mul,
    Polynomial.one_sub_X_pow_mul_evalNatPowerSeries]

/-- Divisibility characterization of $\mathscr{E}_d$ via $A_P$: for every positive integer $d$
and every real polynomial $P \in \mathbb{R}[X]$, $P \in \mathscr{E}_d$ if and only if
$(1 + X + X^2 + \dots + X^{d - 1}) \mid A_P$ in $\mathbb{R}[X]$. -/
theorem mem_progPolySubspace_iff_geomSumPoly_dvd_genSeriesNum {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    P ∈ progPolySubspace d ↔ geomSumPoly d ∣ P.genSeriesNum := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [(progPolySubspace d).zero_mem]
  constructor
  · intro hmem
    have hprog_ne : progSum P d ≠ 0 := by
      intro h0; apply hP0
      have hshift : ∀ m : ℕ, P.eval (((m + d : ℕ) : ℝ)) = 0 := fun m ↦ by
        have hm0 : progSum P d m = 0 := congrFun h0 m
        have hmd0 : progSum P d (m + d) = 0 := congrFun h0 (m + d)
        have hs := progSum_add_step hd P m; linarith
      have hinj : Function.Injective (fun m : ℕ ↦ ((m + d : ℕ) : ℝ)) := fun a b hab ↦ by
        have hab' : a + d = b + d := Nat.cast_injective hab; omega
      have hPzero : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0
        ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨m, rfl⟩; simpa using hshift m))
      simp [hPzero]
    rw [mem_progPolySubspace_iff] at hmem
    obtain ⟨α, U, _, _, _, hogf⟩ := (ogf_polynomial_iff hprog_ne).mp hmem
    have hclear : (((1 - X : ℝ[X]) ^ α : ℝ[X]) : PowerSeries ℝ) * ogf (progSum P d) =
        (U : PowerSeries ℝ) := by
      rw [ogf_def] at hogf ⊢; exact PowerSeries.eq_coe_mul_invOneSubPow_iff.mp hogf
    have hdelta := geomSumPoly_mul_one_sub_X_pow_mul_ogf_progSum hd P
    have hcross :
        (((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) * U : ℝ[X]) : PowerSeries ℝ)) =
          ((((1 - X) ^ α * P.genSeriesNum : ℝ[X]) : PowerSeries ℝ)) := by
      push_cast
      calc (geomSumPoly d : PowerSeries ℝ) * (1 - PowerSeries.X) ^ (P.natDegree + 2) *
            (U : PowerSeries ℝ)
          = (((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ)) *
              ((((1 - X : ℝ[X]) ^ α : ℝ[X]) : PowerSeries ℝ) * ogf (progSum P d)) := by
            rw [hclear]; push_cast; rfl
        _ = ((((1 - X : ℝ[X]) ^ α : ℝ[X]) : PowerSeries ℝ)) *
              ((((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ)) *
                ogf (progSum P d)) := by ring
        _ = (1 - PowerSeries.X) ^ α * (P.genSeriesNum : PowerSeries ℝ) := by
            rw [hdelta]; push_cast; rfl
    have hpoly : geomSumPoly d * ((1 - X) ^ (P.natDegree + 2) * U) =
        (1 - X) ^ α * P.genSeriesNum := by
      have hinj := Polynomial.coe_inj.mp hcross; linear_combination hinj
    exact (isCoprime_of_eval_one_ne_zero_pow_one_sub_X
      (eval_one_geomSumPoly_ne_zero hd) α).dvd_of_dvd_mul_left
      ⟨(1 - X) ^ (P.natDegree + 2) * U, hpoly.symm⟩
  · rintro ⟨U, hU⟩
    have hU0 : U ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hU; exact Polynomial.genSeriesNum_ne_zero hP0 hU
    have hUdeg : U.degree < ((P.natDegree + 2 : ℕ) : WithBot ℕ) := by
      have hmul := Polynomial.natDegree_mul (geomSumPoly_ne_zero hd) hU0
      have hle := P.natDegree_genSeriesNum_le; rw [hU, hmul] at hle
      have hlt : U.natDegree < P.natDegree + 2 := by omega
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
    have hdelta := geomSumPoly_mul_one_sub_X_pow_mul_ogf_progSum hd P
    have hcancel :
        (((1 - X : ℝ[X]) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ) * ogf (progSum P d) =
          (U : PowerSeries ℝ) := by
      have h1 :
          (geomSumPoly d : PowerSeries ℝ) *
              ((((1 - X : ℝ[X]) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ) *
                ogf (progSum P d)) =
            (geomSumPoly d : PowerSeries ℝ) * (U : PowerSeries ℝ) := by
        calc (geomSumPoly d : PowerSeries ℝ) *
              ((((1 - X : ℝ[X]) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ) *
                ogf (progSum P d))
            = (((geomSumPoly d * (1 - X) ^ (P.natDegree + 2) : ℝ[X]) : PowerSeries ℝ)) *
                ogf (progSum P d) := by push_cast; ring
          _ = (P.genSeriesNum : PowerSeries ℝ) := hdelta
          _ = (geomSumPoly d : PowerSeries ℝ) * (U : PowerSeries ℝ) := by rw [hU]; push_cast; rfl
      exact mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr (geomSumPoly_ne_zero hd)) h1
    have hogf : ogf (progSum P d) =
        (U : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (P.natDegree + 2)).val := by
      rw [ogf_def] at hcancel ⊢; exact PowerSeries.eq_coe_mul_invOneSubPow_iff.mpr hcancel
    rw [mem_progPolySubspace_iff]
    exact PowerSeries.exists_polynomial_eval_eq_iff.mpr
      ⟨P.natDegree + 2, U, hUdeg, by simpa [ogf_def] using hogf⟩

/-! ### Generalized subspace $\mathscr{E}_D$ and polynomial sequence convolution $P * Q$ -/

/-- Generalized $\mathbb{R}$-linear subspace $\mathscr{E}_D = \{P \in \mathbb{R}[X] \mid
D \mid A_P\}$. When $D(1) = 0$, no nonzero polynomial satisfies $D \mid A_P$ since
$A_P(1) \neq 0$, so $\mathscr{E}_D = \{0\}$; when $D(1) \neq 0$, coprimality of $D$ with powers
of $1 - X$ ensures closure under addition across distinct degrees. -/
noncomputable def genProgSubspace (D : ℝ[X]) : Submodule ℝ ℝ[X] where
  carrier := {P : ℝ[X] | D ∣ P.genSeriesNum}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ
    by_cases hD1 : D.eval 1 = 0
    · have h0 : ∀ R : ℝ[X], D ∣ R.genSeriesNum → R = 0 := fun R ⟨K, hK⟩ ↦ by
        by_contra hne
        exact Polynomial.eval_one_genSeriesNum_ne_zero hne (by rw [hK, eval_mul, hD1, zero_mul])
      rw [h0 P hP, h0 Q hQ]; simp
    · let m := max (max P.natDegree Q.natDegree) (P + Q).natDegree
      have hserP := Polynomial.one_sub_X_pow_mul_evalNatPowerSeries_of_natDegree_le
        (le_trans (le_max_left _ _) (le_max_left _ _) : P.natDegree ≤ m)
      have hserQ := Polynomial.one_sub_X_pow_mul_evalNatPowerSeries_of_natDegree_le
        (le_trans (le_max_right _ _) (le_max_left _ _) : Q.natDegree ≤ m)
      have hserPQ := Polynomial.one_sub_X_pow_mul_evalNatPowerSeries_of_natDegree_le
        (le_max_right _ _ : (P + Q).natDegree ≤ m)
      have hsum :
          ((((1 - X) ^ (m - (P + Q).natDegree) * (P + Q).genSeriesNum : ℝ[X]) :
              PowerSeries ℝ)) =
            ((((1 - X) ^ (m - P.natDegree) * P.genSeriesNum +
              (1 - X) ^ (m - Q.natDegree) * Q.genSeriesNum : ℝ[X]) : PowerSeries ℝ)) := by
        rw [Polynomial.coe_add, ← hserPQ, ← hserP, ← hserQ, Polynomial.evalNatPowerSeries_add,
          mul_add]
      have hdvd_rhs :
          D ∣ (1 - X) ^ (m - P.natDegree) * P.genSeriesNum +
              (1 - X) ^ (m - Q.natDegree) * Q.genSeriesNum :=
        dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hQ _)
      rw [← Polynomial.coe_inj.mp hsum] at hdvd_rhs
      exact (isCoprime_of_eval_one_ne_zero_pow_one_sub_X hD1 _).dvd_of_dvd_mul_left hdvd_rhs
  smul_mem' := by
    intro c P hP
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rcases eq_or_ne P 0 with rfl | _
      · simp
      · have hdeg : (c • P).natDegree = P.natDegree := by
          rw [smul_eq_C_mul, Polynomial.natDegree_C_mul hc]
        have hser : (1 - PowerSeries.X) ^ ((c • P).natDegree + 1) * (c • P).evalNatPowerSeries =
            (((c • P.genSeriesNum : ℝ[X]) : PowerSeries ℝ)) := by
          rw [hdeg, Polynomial.evalNatPowerSeries_smul, mul_smul_comm,
            Polynomial.one_sub_X_pow_mul_evalNatPowerSeries, Polynomial.coe_smul]
        change D ∣ (c • P).genSeriesNum
        rw [← Polynomial.eq_genSeriesNum_of_one_sub_X_pow_mul hser, smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hP (C c)

@[simp, grind =] theorem mem_genProgSubspace_iff {D P : ℝ[X]} :
    P ∈ genProgSubspace D ↔ D ∣ P.genSeriesNum := by rfl

/-- For every positive integer $d$, $\mathscr{E}_d = \mathscr{E}_{1 + X + \dots + X^{d - 1}}$. -/
theorem progPolySubspace_eq_genProgSubspace {d : ℕ} (hd : 0 < d) :
    progPolySubspace d = genProgSubspace (geomSumPoly d) := by
  ext P; rw [mem_progPolySubspace_iff_geomSumPoly_dvd_genSeriesNum hd, mem_genProgSubspace_iff]

/-- Every nonzero polynomial $P \in \mathscr{E}_D$ has $\deg D \le \deg A_P \le \deg P$. -/
theorem natDegree_le_of_mem_genProgSubspace {D P : ℝ[X]} (hmem : P ∈ genProgSubspace D)
    (hP : P ≠ 0) : D.natDegree ≤ P.natDegree :=
  le_trans (Polynomial.natDegree_le_of_dvd hmem (Polynomial.genSeriesNum_ne_zero hP))
    P.natDegree_genSeriesNum_le

/-- Degree bound $\deg(A_P A_Q) < \deg P + \deg Q + 2$ for the numerator of $P * Q$. -/
theorem degree_genSeriesNum_mul_lt (P Q : ℝ[X]) :
    (P.genSeriesNum * Q.genSeriesNum).degree <
      ((P.natDegree + Q.natDegree + 2 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne P 0 with rfl | _
  · simp only [Polynomial.genSeriesNum_zero, zero_mul, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  rcases eq_or_ne Q 0 with rfl | _
  · simp only [Polynomial.genSeriesNum_zero, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hlt : P.natDegree + Q.natDegree < P.natDegree + Q.natDegree + 2 := by omega
  calc (P.genSeriesNum * Q.genSeriesNum).degree
      = P.genSeriesNum.degree + Q.genSeriesNum.degree := Polynomial.degree_mul
    _ ≤ (P.genSeriesNum.natDegree : WithBot ℕ) + (Q.genSeriesNum.natDegree : WithBot ℕ) :=
      add_le_add Polynomial.degree_le_natDegree Polynomial.degree_le_natDegree
    _ ≤ (P.natDegree : WithBot ℕ) + (Q.natDegree : WithBot ℕ) :=
      add_le_add (WithBot.coe_le_coe.mpr P.natDegree_genSeriesNum_le)
        (WithBot.coe_le_coe.mpr Q.natDegree_genSeriesNum_le)
    _ = ((P.natDegree + Q.natDegree : ℕ) : WithBot ℕ) := by norm_cast
    _ < ((P.natDegree + Q.natDegree + 2 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt

/-- Polynomial sequence convolution $P * Q \in \mathbb{R}[X]$: the unique real polynomial whose
evaluation at every $n \in \mathbb{N}$ equals $\sum_{k=0}^n P(k) Q(n - k)$, constructed via
`Polynomial.degreeLTGenSeriesEquiv`. -/
noncomputable def polySeqConv (P Q : ℝ[X]) : ℝ[X] :=
  ((Polynomial.degreeLTGenSeriesEquiv ℝ (P.natDegree + Q.natDegree + 2)).symm
    ⟨P.genSeriesNum * Q.genSeriesNum,
      Polynomial.mem_degreeLT.mpr (degree_genSeriesNum_mul_lt P Q)⟩ : ℝ[X])

/-- Unapplied unfolding equation for `polySeqConv`. -/
theorem polySeqConv_def (P Q : ℝ[X]) :
    polySeqConv P Q =
      ((Polynomial.degreeLTGenSeriesEquiv ℝ (P.natDegree + Q.natDegree + 2)).symm
        ⟨P.genSeriesNum * Q.genSeriesNum,
          Polynomial.mem_degreeLT.mpr (degree_genSeriesNum_mul_lt P Q)⟩ : ℝ[X]) := by rfl

/-- Multiplicativity of ordinary generating series under polynomial sequence convolution:
$\sum_{n \ge 0} (P * Q)(n) X^n = (\sum_{n \ge 0} P(n) X^n) (\sum_{n \ge 0} Q(n) X^n)$. -/
theorem evalNatPowerSeries_polySeqConv (P Q : ℝ[X]) :
    (polySeqConv P Q).evalNatPowerSeries = P.evalNatPowerSeries * Q.evalNatPowerSeries := by
  rw [polySeqConv_def, Polynomial.evalNatPowerSeries_degreeLTGenSeriesEquiv_symm]
  have hinv :
      (PowerSeries.invOneSubPow ℝ (P.natDegree + Q.natDegree + 2)).val =
        (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val *
          (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val := by
    have hpow : P.natDegree + Q.natDegree + 2 = (P.natDegree + 1) + (Q.natDegree + 1) := by omega
    have hmul := PowerSeries.eq_coe_mul_invOneSubPow_iff
      (F := (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val *
        (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val)
      (U := (1 : ℝ[X])) (α := P.natDegree + Q.natDegree + 2)
    have hclear :
        (((1 - Polynomial.X : ℝ[X]) ^ (P.natDegree + Q.natDegree + 2) : ℝ[X]) : PowerSeries ℝ) *
          ((PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val *
            (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val) = ((1 : ℝ[X]) : PowerSeries ℝ) := by
      have hcoe : (((1 - Polynomial.X : ℝ[X]) ^ (P.natDegree + Q.natDegree + 2) : ℝ[X]) :
          PowerSeries ℝ) =
        (1 - PowerSeries.X) ^ (P.natDegree + 1) * (1 - PowerSeries.X) ^ (Q.natDegree + 1) := by
        rw [hpow, pow_add]; push_cast; rfl
      rw [hcoe]
      calc (1 - PowerSeries.X) ^ (P.natDegree + 1) * (1 - PowerSeries.X) ^ (Q.natDegree + 1) *
            ((PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val *
              (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val)
          = ((1 - PowerSeries.X) ^ (P.natDegree + 1) *
              (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val) *
            ((1 - PowerSeries.X) ^ (Q.natDegree + 1) *
              (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val) := by ring
        _ = ((1 : ℝ[X]) : PowerSeries ℝ) := by
            rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
              (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).inv_val,
              ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
              (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).inv_val]; simp
    simpa using (hmul.mpr hclear).symm
  calc (((P.genSeriesNum * Q.genSeriesNum : ℝ[X]) : PowerSeries ℝ)) *
        (PowerSeries.invOneSubPow ℝ (P.natDegree + Q.natDegree + 2)).val
      = ((P.genSeriesNum : PowerSeries ℝ) *
          (PowerSeries.invOneSubPow ℝ (P.natDegree + 1)).val) *
        ((Q.genSeriesNum : PowerSeries ℝ) *
          (PowerSeries.invOneSubPow ℝ (Q.natDegree + 1)).val) := by
        rw [hinv, Polynomial.coe_mul]; ring
    _ = P.evalNatPowerSeries * Q.evalNatPowerSeries := by
        rw [← P.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow,
          ← Q.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow]

/-- Evaluating `polySeqConv P Q` at any natural number $n$ computes the Cauchy convolution
$\sum_{k=0}^n P(k) Q(n - k)$. -/
@[simp, grind =] theorem eval_polySeqConv_nat (P Q : ℝ[X]) (n : ℕ) :
    (polySeqConv P Q).eval (n : ℝ) =
      seqConv (fun k : ℕ ↦ P.eval (k : ℝ)) (fun k : ℕ ↦ Q.eval (k : ℝ)) n := by
  have h := congrArg (PowerSeries.coeff n) (evalNatPowerSeries_polySeqConv P Q)
  have hogf := ogf_seqConv (fun k : ℕ ↦ P.eval (k : ℝ)) (fun k : ℕ ↦ Q.eval (k : ℝ))
  rw [ogf_eval_nat, ogf_eval_nat] at hogf
  rw [← hogf] at h
  simpa using h

@[simp] theorem polySeqConv_zero_left (Q : ℝ[X]) : polySeqConv 0 Q = 0 :=
  Polynomial.evalNatPowerSeries_injective
    (by rw [evalNatPowerSeries_polySeqConv, Polynomial.evalNatPowerSeries_zero, zero_mul])

@[simp] theorem polySeqConv_zero_right (P : ℝ[X]) : polySeqConv P 0 = 0 :=
  Polynomial.evalNatPowerSeries_injective
    (by rw [evalNatPowerSeries_polySeqConv, Polynomial.evalNatPowerSeries_zero, mul_zero])

/-- Commutativity of polynomial sequence convolution: $P * Q = Q * P$. -/
theorem polySeqConv_comm (P Q : ℝ[X]) : polySeqConv P Q = polySeqConv Q P :=
  Polynomial.evalNatPowerSeries_injective
    (by rw [evalNatPowerSeries_polySeqConv, evalNatPowerSeries_polySeqConv, mul_comm])

/-- Right-additivity of polynomial sequence convolution: $P * (Q_1 + Q_2) = P * Q_1 + P * Q_2$. -/
theorem polySeqConv_add_right (P Q₁ Q₂ : ℝ[X]) :
    polySeqConv P (Q₁ + Q₂) = polySeqConv P Q₁ + polySeqConv P Q₂ :=
  Polynomial.evalNatPowerSeries_injective (by
    rw [evalNatPowerSeries_polySeqConv, Polynomial.evalNatPowerSeries_add,
      Polynomial.evalNatPowerSeries_add, mul_add, evalNatPowerSeries_polySeqConv,
      evalNatPowerSeries_polySeqConv])

/-- Right scalar homogeneity of polynomial sequence convolution: $P * (c Q) = c (P * Q)$. -/
theorem polySeqConv_smul_right (P : ℝ[X]) (c : ℝ) (Q : ℝ[X]) :
    polySeqConv P (c • Q) = c • polySeqConv P Q :=
  Polynomial.evalNatPowerSeries_injective (by
    rw [evalNatPowerSeries_polySeqConv, Polynomial.evalNatPowerSeries_smul,
      Polynomial.evalNatPowerSeries_smul, mul_smul_comm, evalNatPowerSeries_polySeqConv])

/-- For nonzero $P, Q \in \mathbb{R}[X]$, $P * Q$ is nonzero of exact degree
$\deg P + \deg Q + 1$, and its canonical numerator satisfies $A_{P * Q} = A_P \cdot A_Q$. -/
theorem genSeriesNum_and_natDegree_polySeqConv {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polySeqConv P Q ≠ 0 ∧
      (polySeqConv P Q).natDegree = P.natDegree + Q.natDegree + 1 ∧
      (polySeqConv P Q).genSeriesNum = P.genSeriesNum * Q.genSeriesNum := by
  have hPQ_ser :
      (polySeqConv P Q).evalNatPowerSeries =
        (((P.genSeriesNum * Q.genSeriesNum : ℝ[X]) : PowerSeries ℝ)) *
          (PowerSeries.invOneSubPow ℝ (P.natDegree + Q.natDegree + 2)).val := by
    rw [polySeqConv_def, Polynomial.evalNatPowerSeries_degreeLTGenSeriesEquiv_symm]
  have h1 : (P.genSeriesNum * Q.genSeriesNum).eval 1 ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (Polynomial.eval_one_genSeriesNum_ne_zero hP)
      (Polynomial.eval_one_genSeriesNum_ne_zero hQ)
  have hpos : 0 < P.natDegree + Q.natDegree + 2 := by omega
  obtain ⟨hne, _, hnat, _, hnum⟩ :=
    Polynomial.eq_genSeriesNum_and_natDegree_of_evalNatPowerSeries_eq hpos h1 hPQ_ser
  exact ⟨hne, by omega, hnum.symm⟩

/-! ### Basis theorem for $\mathscr{E}_D$ (Theorem 2.10, $\alpha = d$) and counterexamples -/

/-- The canonical generating polynomial $h \in \mathbb{R}[X]$ attached to $D \in \mathbb{R}[X]$
at denominator exponent $d$, satisfying $(1 - X)^d \sum_{n \ge 0} h(n) X^n = D(X)$ whenever
$\deg D < d$. -/
noncomputable def genProgGen (d : ℕ) (D : ℝ[X]) : ℝ[X] :=
  ((Polynomial.degreeLTGenSeriesEquiv ℝ d).symm
    ⟨D %ₘ (X : ℝ[X]) ^ d, Polynomial.mem_degreeLT.mpr (by
      simpa [Polynomial.degree_X_pow] using
        Polynomial.degree_modByMonic_lt D (Polynomial.monic_X_pow d))⟩ : ℝ[X])

/-- Unapplied unfolding equation for `genProgGen`. -/
theorem genProgGen_def (d : ℕ) (D : ℝ[X]) :
    genProgGen d D =
      ((Polynomial.degreeLTGenSeriesEquiv ℝ d).symm
        ⟨D %ₘ (X : ℝ[X]) ^ d, Polynomial.mem_degreeLT.mpr (by
          simpa [Polynomial.degree_X_pow] using
            Polynomial.degree_modByMonic_lt D (Polynomial.monic_X_pow d))⟩ : ℝ[X]) := by
  rfl

/-- Generating series identity $\sum_{n \ge 0} h(n) X^n = D(X) (1 - X)^{-d}$ for
`h = genProgGen d D` whenever $\deg D < d$. -/
theorem evalNatPowerSeries_genProgGen {d : ℕ} {D : ℝ[X]} (hDdeg : D.degree < (d : WithBot ℕ)) :
    (genProgGen d D).evalNatPowerSeries =
      (D : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ d).val := by
  have hmod : D %ₘ (X : ℝ[X]) ^ d = D :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow d)).mpr
      (by simpa [Polynomial.degree_X_pow] using hDdeg)
  rw [genProgGen_def, Polynomial.evalNatPowerSeries_degreeLTGenSeriesEquiv_symm]
  simp [hmod]

/-- Cleared-denominator identity $(1 - X)^d \sum_{n \ge 0} h(n) X^n = D(X)$ when $\deg D < d$. -/
theorem one_sub_X_pow_mul_evalNatPowerSeries_genProgGen {d : ℕ} {D : ℝ[X]}
    (hDdeg : D.degree < (d : WithBot ℕ)) :
    (1 - PowerSeries.X) ^ d * (genProgGen d D).evalNatPowerSeries = (D : PowerSeries ℝ) :=
  Polynomial.evalNatPowerSeries_eq_mul_invOneSubPow_iff.mp (evalNatPowerSeries_genProgGen hDdeg)

/-- Structural properties of $h = \text{genProgGen } d\ D$ when $d > 0$, $\deg D = d - 1$, and
$D(1) \neq 0$: $h \neq 0$, $\deg h = d - 1$, and $A_h = D$. -/
theorem genProgGen_ne_zero_and_natDegree_and_genSeriesNum {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    genProgGen d D ≠ 0 ∧ (genProgGen d D).natDegree = d - 1 ∧
      (genProgGen d D).genSeriesNum = D := by
  have hlt_nat : d - 1 < d := by omega
  have hDdeg : D.degree < ((d : ℕ) : WithBot ℕ) := by
    rw [hdeg]; exact WithBot.coe_lt_coe.mpr hlt_nat
  obtain ⟨hne, _, hnat, _, hnum⟩ :=
    Polynomial.eq_genSeriesNum_and_natDegree_of_evalNatPowerSeries_eq hd hD1
      (evalNatPowerSeries_genProgGen hDdeg)
  exact ⟨hne, hnat, hnum.symm⟩

/-- The sequence of basis generators $(h, h * 1, h * X, h * X^2, \dots)$ indexed by
$m \in \mathbb{N}$. -/
noncomputable def genBasisElem (h : ℝ[X]) : ℕ → ℝ[X]
  | 0 => h
  | k + 1 => polySeqConv h ((X : ℝ[X]) ^ k)

@[simp, grind =] theorem genBasisElem_zero (h : ℝ[X]) : genBasisElem h 0 = h := by rfl

@[simp, grind =] theorem genBasisElem_succ (h : ℝ[X]) (k : ℕ) :
    genBasisElem h (k + 1) = polySeqConv h ((X : ℝ[X]) ^ k) := by rfl

/-- Every element of $(h, h * 1, h * X, h * X^2, \dots)$ is nonzero of exact degree
$\deg h + m$ whenever $h \neq 0$. -/
theorem genBasisElem_ne_zero_and_natDegree {h : ℝ[X]} (hh : h ≠ 0) (m : ℕ) :
    genBasisElem h m ≠ 0 ∧ (genBasisElem h m).natDegree = h.natDegree + m := by
  cases m with
  | zero => exact ⟨hh, by simp⟩
  | succ k =>
    obtain ⟨hne, hnat, _⟩ :=
      genSeriesNum_and_natDegree_polySeqConv hh (pow_ne_zero k Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_X_pow] at hnat
    exact ⟨hne, by simp [hnat]; omega⟩

/-- Every element of $(h, h * 1, h * X, h * X^2, \dots)$ belongs to $\mathscr{E}_D$. -/
theorem genBasisElem_mem_genProgSubspace {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) (m : ℕ) :
    genBasisElem (genProgGen d D) m ∈ genProgSubspace D := by
  obtain ⟨hh, _, hnum⟩ := genProgGen_ne_zero_and_natDegree_and_genSeriesNum hd hdeg hD1
  rw [mem_genProgSubspace_iff]
  cases m with
  | zero => rw [genBasisElem_zero, hnum]
  | succ k =>
    obtain ⟨_, _, hnum_conv⟩ :=
      genSeriesNum_and_natDegree_polySeqConv hh (pow_ne_zero k Polynomial.X_ne_zero)
    rw [genBasisElem_succ, hnum_conv, hnum]
    exact dvd_mul_right D _

private lemma natDegree_sum_smul_genBasisElem_lt {h : ℝ[X]} (hh : h ≠ 0)
    (s : Finset ℕ) (f : ℕ → ℝ) {B : ℕ} (hB : 0 < B) (hs : ∀ m ∈ s, m < B) :
    (∑ m ∈ s, f m • genBasisElem h m).natDegree < h.natDegree + B := by
  induction s using Finset.induction_on with
  | empty => simp; omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : a < B := hs a (Finset.mem_insert_self a s)
    have ha_deg : (f a • genBasisElem h a).natDegree < h.natDegree + B := by
      rcases eq_or_ne (f a) 0 with hfa | hfa
      · simp [hfa]; omega
      · rw [smul_eq_C_mul, Polynomial.natDegree_C_mul hfa,
          (genBasisElem_ne_zero_and_natDegree hh a).2]
        omega
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt ha_deg (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)))

private lemma natDegree_finsupp_sum_genBasisElem {h : ℝ[X]} (hh : h ≠ 0)
    {l : ℕ →₀ ℝ} (hl0 : l ≠ 0) :
    (l.sum fun m c ↦ c • genBasisElem h m).natDegree =
      h.natDegree + l.support.max' (Finsupp.support_nonempty_iff.mpr hl0) := by
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  let M := l.support.max' hsupp
  have hM_mem : M ∈ l.support := Finset.max'_mem l.support hsupp
  have hlM : l M ≠ 0 := Finsupp.mem_support_iff.mp hM_mem
  have hsplit : (l.sum fun m c ↦ c • genBasisElem h m) =
      l M • genBasisElem h M + ∑ m ∈ l.support.erase M, l m • genBasisElem h m := by
    rw [Finsupp.sum, ← Finset.add_sum_erase l.support (fun m ↦ l m • genBasisElem h m) hM_mem]
  have htop_deg : (l M • genBasisElem h M).natDegree = h.natDegree + M := by
    rw [smul_eq_C_mul, Polynomial.natDegree_C_mul hlM,
      (genBasisElem_ne_zero_and_natDegree hh M).2]
  rcases eq_or_ne M 0 with hM0 | hMpos
  · have herase : l.support.erase M = ∅ := by
      ext m; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro _ hm; have hle := Finset.le_max' l.support m hm; omega
    rw [hsplit, herase, Finset.sum_empty, add_zero]; exact htop_deg
  · have hrest_lt :
        (∑ m ∈ l.support.erase M, l m • genBasisElem h m).natDegree < h.natDegree + M :=
      natDegree_sum_smul_genBasisElem_lt hh (l.support.erase M) l (Nat.pos_of_ne_zero hMpos)
        fun m hm ↦ lt_of_le_of_ne
          (Finset.le_max' l.support m (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact htop_deg

/-- Linear independence of $(h, h * 1, h * X, h * X^2, \dots)$ over $\mathbb{R}$ for any
nonzero $h \in \mathbb{R}[X]$, proved from strictly increasing degrees $\deg h + m$. -/
theorem linearIndependent_genBasisElem {h : ℝ[X]} (hh : h ≠ 0) :
    LinearIndependent ℝ (genBasisElem h) := by
  rw [linearIndependent_iff]
  intro l hsum
  by_contra hl0
  have hdeg := natDegree_finsupp_sum_genBasisElem hh hl0
  rw [Finsupp.linearCombination_apply] at hsum
  rw [hsum, Polynomial.natDegree_zero] at hdeg
  have hM0 : l.support.max' (Finsupp.support_nonempty_iff.mpr hl0) = 0 := by omega
  have hsupp_sub : l.support ⊆ {0} := fun m hm ↦ by
    have hle := Finset.le_max' l.support m hm
    rw [Finset.mem_singleton]; omega
  have hsum0 : (l.sum fun m c ↦ c • genBasisElem h m) = l 0 • genBasisElem h 0 := by
    rw [Finsupp.sum, Finset.sum_subset (f := fun m ↦ l m • genBasisElem h m) hsupp_sub,
      Finset.sum_singleton]
    intro m _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  rw [hsum0] at hsum
  have hl_zero : l 0 = 0 :=
    (smul_eq_zero.mp hsum).resolve_right (genBasisElem_ne_zero_and_natDegree hh 0).1
  apply hl0; ext m
  rcases eq_or_ne m 0 with rfl | hm0
  · exact hl_zero
  · by_contra hlm
    have hle := Finset.le_max' l.support m (Finsupp.mem_support_iff.mpr hlm); omega

private lemma sub_div_leadingCoeff_smul_degree_lt {P g : ℝ[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree = P.natDegree) :
    (P - (P.leadingCoeff / g.leadingCoeff) • g).degree < (P.natDegree : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      ← Polynomial.leadingCoeff, ← hdeg, ← Polynomial.leadingCoeff,
      div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hg), sub_self]
  · rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]

/-- Every polynomial $P \in \mathbb{R}[X]$ differs by an element of
$\mathrm{span}_{\mathbb{R}}\{h, h * 1, h * X, \dots\}$ from a unique remainder
$R \in \mathrm{degreeLT}\ \mathbb{R}\ (d - 1)$. -/
theorem exists_sub_mem_span_genBasisElem_degreeLT {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) (P : ℝ[X]) :
    ∃ R ∈ Polynomial.degreeLT ℝ (d - 1),
      P - R ∈ Submodule.span ℝ (Set.range (genBasisElem (genProgGen d D))) := by
  obtain ⟨hh, hhnat, _⟩ := genProgGen_ne_zero_and_natDegree_and_genSeriesNum hd hdeg hD1
  induction hN : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind N ih =>
    by_cases hlt : P.degree < ((d - 1 : ℕ) : WithBot ℕ)
    · exact ⟨P, Polynomial.mem_degreeLT.mpr hlt, by simp⟩
    · have hP0 : P ≠ 0 := by intro h0; subst h0; simp at hlt
      have hd_le : d - 1 ≤ P.natDegree := not_lt.mp fun h ↦
        hlt (by rw [Polynomial.degree_eq_natDegree hP0]; exact WithBot.coe_lt_coe.mpr h)
      let m := P.natDegree - (d - 1)
      let g := genBasisElem (genProgGen d D) m
      obtain ⟨hg0, hgnat⟩ := genBasisElem_ne_zero_and_natDegree hh m
      have hgnat_eq : g.natDegree = P.natDegree := by dsimp [g, m]; rw [hgnat, hhnat]; omega
      let c := P.leadingCoeff / g.leadingCoeff
      let P' := P - c • g
      have hcg_mem : c • g ∈ Submodule.span ℝ (Set.range (genBasisElem (genProgGen d D))) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)
      rcases eq_or_ne P' 0 with h0 | hne
      · refine ⟨0, (Polynomial.degreeLT ℝ (d - 1)).zero_mem, ?_⟩
        have hPeq : P = c • g := sub_eq_zero.mp h0
        simpa [hPeq] using hcg_mem
      · have hsub_deg := sub_div_leadingCoeff_smul_degree_lt hg0 hgnat_eq
        rw [Polynomial.degree_eq_natDegree hne] at hsub_deg
        have hlt' : P'.natDegree < P.natDegree := WithBot.coe_lt_coe.mp hsub_deg
        obtain ⟨R, hR, hmem'⟩ := ih P'.natDegree (by omega) P' rfl
        refine ⟨R, hR, ?_⟩
        rw [show P - R = (P' - R) + c • g by dsimp [P']; abel]
        exact Submodule.add_mem _ hmem' hcg_mem

/-- Spanning identity for **Theorem 2.10** (repaired $\alpha = d$):
$\mathrm{span}_{\mathbb{R}}\{h, h * 1, h * X, h * X^2, \dots\} = \mathscr{E}_D$. -/
theorem span_genBasisElem_eq_genProgSubspace {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    Submodule.span ℝ (Set.range (genBasisElem (genProgGen d D))) = genProgSubspace D := by
  have hle : Submodule.span ℝ (Set.range (genBasisElem (genProgGen d D))) ≤ genProgSubspace D := by
    rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact genBasisElem_mem_genProgSubspace hd hdeg hD1 m
  apply le_antisymm hle
  intro P hP
  obtain ⟨R, hR_lt, hsub_mem⟩ := exists_sub_mem_span_genBasisElem_degreeLT hd hdeg hD1 P
  have hR_E : R ∈ genProgSubspace D := by
    rw [show R = P - (P - R) by abel]
    exact (genProgSubspace D).sub_mem hP (hle hsub_mem)
  have hR0 : R = 0 := by
    by_contra hRne
    have hle' := natDegree_le_of_mem_genProgSubspace hR_E hRne
    have hDnat : D.natDegree = d - 1 := natDegree_eq_of_degree_eq_some hdeg
    have hlt := Polynomial.mem_degreeLT.mp hR_lt
    rw [Polynomial.degree_eq_natDegree hRne] at hlt
    have hlt' : R.natDegree < d - 1 := WithBot.coe_lt_coe.mp hlt; omega
  subst hR0; simpa using hsub_mem

/-- **Basis of $\mathscr{E}_D$** (Theorem 2.10, with corrected denominator exponent $\alpha = d$):
for $d > 0$ and $D \in \mathbb{R}[X]$ of degree $d - 1$ with $D(1) \neq 0$, the family
$(h, h * 1, h * X, h * X^2, \dots)$ forms an $\mathbb{R}$-basis of $\mathscr{E}_D$. -/
noncomputable def genProgPolyBasis {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    Module.Basis ℕ ℝ (genProgSubspace D) :=
  Module.Basis.mk
    (v := fun m ↦ ⟨genBasisElem (genProgGen d D) m,
      genBasisElem_mem_genProgSubspace hd hdeg hD1 m⟩)
    (by
      obtain ⟨hh, _, _⟩ := genProgGen_ne_zero_and_natDegree_and_genSeriesNum hd hdeg hD1
      exact (linearIndependent_genBasisElem hh).of_comp (genProgSubspace D).subtype)
    (by
      rintro ⟨P, hP⟩ _
      have hP' : P ∈ Submodule.span ℝ (Set.range (genBasisElem (genProgGen d D))) := by
        rw [span_genBasisElem_eq_genProgSubspace hd hdeg hD1]; exact hP
      have hrange :
          ((genProgSubspace D).subtype ''
            Set.range fun m ↦ (⟨genBasisElem (genProgGen d D) m,
              genBasisElem_mem_genProgSubspace hd hdeg hD1 m⟩ : genProgSubspace D)) =
          Set.range (genBasisElem (genProgGen d D)) := by ext Q; simp
      rw [← hrange, ← Submodule.map_span] at hP'
      rcases Submodule.mem_map.mp hP' with ⟨y, hy, hyP⟩
      have heq : y = ⟨P, hP⟩ := Subtype.ext hyP
      rwa [← heq])

@[simp]
theorem coe_genProgPolyBasis_apply {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) (m : ℕ) :
    ((genProgPolyBasis hd hdeg hD1 m : genProgSubspace D) : ℝ[X]) =
      genBasisElem (genProgGen d D) m := by
  simp [genProgPolyBasis]

/-- Counterexample showing that Theorem 2.10 fails for $\alpha < d$: for $d = 2$,
$D(X) = 1 + X$ ($\deg D = 1 = d - 1$, $D(1) = 2 \neq 0$), and $\alpha = 1 < d$, there exists no
polynomial $h \in \mathbb{R}[X]$ satisfying $(1 - X)^1 \sum_{n \ge 0} h(n) X^n = 1 + X$. -/
theorem not_exists_evalNatPowerSeries_alpha_lt_d :
    ¬ ∃ h : ℝ[X],
      (1 - PowerSeries.X) ^ 1 * h.evalNatPowerSeries = (geomSumPoly 2 : PowerSeries ℝ) := by
  rintro ⟨h, hh⟩
  obtain ⟨_, _, hnat, _, hnum⟩ :=
    Polynomial.eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul (by decide : 0 < 1)
      (eval_one_geomSumPoly_ne_zero (by decide : 0 < 2)) hh
  have hle := h.natDegree_genSeriesNum_le
  rw [← hnum, natDegree_geomSumPoly (by decide : 0 < 2)] at hle
  omega

/-- Counterexample showing that Theorem 2.10 fails for $\alpha > d$: for $d = 1$, $D(X) = 1$
($\deg D = 0 = d - 1$, $D(1) = 1 \neq 0$), and $\alpha = 2 > d$, the polynomial $h(X) = X + 1$
satisfies $(1 - X)^2 \sum_{n \ge 0} h(n) X^n = 1$, yet $(h, h * 1, h * X, \dots)$ fails to span
$\mathscr{E}_1 = \mathbb{R}[X]$ because $1 \in \mathscr{E}_1 \setminus \mathrm{span}(h, h * 1,
\dots)$. -/
theorem span_genBasisElem_ne_genProgSubspace_alpha_gt_d :
    ((1 - PowerSeries.X) ^ 2 * ((X : ℝ[X]) + 1).evalNatPowerSeries =
        ((1 : ℝ[X]) : PowerSeries ℝ)) ∧
      (1 : ℝ[X]) ∈ genProgSubspace 1 ∧
      (1 : ℝ[X]) ∉ Submodule.span ℝ (Set.range (genBasisElem ((X : ℝ[X]) + 1))) := by
  refine ⟨?_, by simp, ?_⟩
  · ext n
    have hc2 : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat PowerSeries.C 2
    have hsq : (1 - (PowerSeries.X : PowerSeries ℝ)) ^ 2 =
        1 - PowerSeries.C (2 : ℝ) * PowerSeries.X + PowerSeries.X ^ 2 := by rw [hc2]; ring
    have hX1 : PowerSeries.X * ((X : ℝ[X]) + 1).evalNatPowerSeries =
        PowerSeries.X ^ 1 * ((X : ℝ[X]) + 1).evalNatPowerSeries := by rw [pow_one]
    rw [Polynomial.coe_one, hsq, add_mul, sub_mul, one_mul, mul_assoc (PowerSeries.C (2 : ℝ)),
      map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', hX1,
      PowerSeries.coeff_X_pow_mul']
    rcases n with _ | _ | m
    · simp
    · simp; norm_num
    · have hne0 : m + 1 + 1 ≠ 0 := by omega
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      simp only [Polynomial.coeff_evalNatPowerSeries, eval_add, eval_X, eval_one, Nat.cast_add,
        Nat.cast_one]
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 + 1 - 2 = m := by omega
      rw [h1, h2]; push_cast; ring
  · intro hmem
    have hne : ((X : ℝ[X]) + 1) ≠ 0 := Polynomial.X_add_C_ne_zero 1
    have hnat1 : ((X : ℝ[X]) + 1).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨l, hl⟩ := hmem
    by_cases hl0 : l = 0
    · subst hl0; simp at hl
    · have hdeg := natDegree_finsupp_sum_genBasisElem hne hl0
      rw [hl, Polynomial.natDegree_one, hnat1] at hdeg; omega

/-! ### Deriving the structure of $\mathscr{E}_d$ from Theorem 2.10 (Remark 2.11) -/

private lemma coe_one_sub_X_mul_geomSumPoly (d : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℝ)) * (geomSumPoly d : PowerSeries ℝ) =
      1 - PowerSeries.X ^ d := by
  have hpoly : (((1 - (X : ℝ[X])) * geomSumPoly d : ℝ[X]) : PowerSeries ℝ) =
      (((1 - (X : ℝ[X]) ^ d : ℝ[X]) : PowerSeries ℝ)) :=
    congrArg _ (one_sub_X_mul_geomSumPoly d)
  push_cast at hpoly; exact hpoly

/-- **Remark 2.11, first identity**: for every positive integer $d$,
$\frac{1 + X + X^2 + \dots + X^{d - 1}}{(1 - X)^d} =
\sum_{n = 0}^{+\infty} \left(\binom{n + d}{d} - \binom{n}{d}\right) X^n$,
so the canonical generator of $\mathscr{E}_d$ is $h_d(X) = \binom{X + d}{d} - \binom{X}{d}$. -/
theorem geomSumPoly_mul_invOneSubPow_eq_binomPoly_sub (d : ℕ) :
    (geomSumPoly d : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ d).val =
      ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries := by
  rw [eq_comm, PowerSeries.eq_coe_mul_invOneSubPow_iff]
  have hunit : IsUnit (1 - (PowerSeries.X : PowerSeries ℝ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hunit.mul_left_cancel
  have hL :
      (1 - PowerSeries.X) *
          ((((1 - X : ℝ[X]) ^ d : ℝ[X]) : PowerSeries ℝ) *
            ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries) =
        (1 - PowerSeries.X) ^ (d + 1) *
          ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries := by
    push_cast; ring
  rw [hL, coe_one_sub_X_mul_geomSumPoly d]
  have hser :
      ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries =
        (1 - PowerSeries.X ^ d) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    ext n
    rw [Polynomial.coeff_evalNatPowerSeries, eval_sub, eval_comp, eval_add, eval_X, eval_C,
      ← Nat.cast_add, eval_binomPoly_nat, eval_binomPoly_nat, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    simp only [PowerSeries.coeff_mk, Nat.add_comm d]
    by_cases hle : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, Nat.sub_add_cancel hle]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, Nat.choose_eq_zero_of_lt (not_le.mp hle),
        Nat.cast_zero, sub_zero]
  rw [hser, ← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, mul_right_comm,
    (PowerSeries.invOneSubPow ℝ (d + 1)).inv_val, one_mul]

/-- Polynomial form of the canonical generator of $\mathscr{E}_d$:
`genProgGen d (geomSumPoly d) = (binomPoly d).comp (X + C (d : ℝ)) - binomPoly d`. -/
theorem genProgGen_geomSumPoly_eq_binomPoly_sub {d : ℕ} (hd : 0 < d) :
    genProgGen d (geomSumPoly d) = (binomPoly d).comp (X + C (d : ℝ)) - binomPoly d := by
  apply Polynomial.evalNatPowerSeries_injective
  have hlt_nat : d - 1 < d := by omega
  have hdeg : (geomSumPoly d).degree < ((d : ℕ) : WithBot ℕ) := by
    rw [degree_geomSumPoly hd]; exact WithBot.coe_lt_coe.mpr hlt_nat
  rw [evalNatPowerSeries_genProgGen hdeg, geomSumPoly_mul_invOneSubPow_eq_binomPoly_sub d]

private noncomputable def bwdDiff (Q : ℝ[X]) : ℝ[X] :=
  Q - Q.comp (X - 1)

private lemma one_sub_X_mul_evalNatPowerSeries (Q : ℝ[X]) :
    (1 - PowerSeries.X) * Q.evalNatPowerSeries =
      (bwdDiff Q).evalNatPowerSeries + PowerSeries.C (Q.eval (-1)) := by
  ext n
  rw [sub_mul, one_mul, ← pow_one PowerSeries.X, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m <;> simp [bwdDiff, eval_comp]

private lemma one_sub_X_pow_succ_mul_evalNatPowerSeries_of_vanish :
    ∀ (m : ℕ) (Q : ℝ[X]),
      (∀ j : ℕ, j ≤ m → Q.eval (-((j + 1 : ℕ) : ℝ)) = 0) →
      (1 - PowerSeries.X) ^ (m + 1) * Q.evalNatPowerSeries =
        ((bwdDiff^[m + 1]) Q).evalNatPowerSeries
  | 0, Q, hQ => by
    have h0 : Q.eval (-1) = 0 := by simpa using hQ 0 (le_refl 0)
    rw [pow_one, Function.iterate_one, one_sub_X_mul_evalNatPowerSeries, h0, map_zero, add_zero]
  | m + 1, Q, hQ => by
    have h0 : Q.eval (-1) = 0 := by simpa using hQ 0 (Nat.zero_le _)
    have hbwd : ∀ j : ℕ, j ≤ m → (bwdDiff Q).eval (-((j + 1 : ℕ) : ℝ)) = 0 := by
      intro j hj
      have harg : -((j + 1 : ℕ) : ℝ) - 1 = -((j + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      simp only [bwdDiff, eval_sub, eval_comp, eval_X, eval_one, harg]
      rw [hQ j (by omega), hQ (j + 1) (by omega), sub_self]
    have ih := one_sub_X_pow_succ_mul_evalNatPowerSeries_of_vanish m (bwdDiff Q) hbwd
    rw [pow_succ, mul_assoc, one_sub_X_mul_evalNatPowerSeries, h0, map_zero, add_zero, ih,
      ← Function.iterate_succ_apply]

private noncomputable def polyShiftBinom (d : ℕ) (g : ℝ[X]) : ℝ[X] :=
  (binomPoly d).comp (X + C (d : ℝ)) * g.comp (X + C (d : ℝ))

private lemma polyShiftBinom_vanish_of_eval_neg_one_eq_zero {d : ℕ} {g : ℝ[X]}
    (hg : g.eval (-1) = 0) (j : ℕ) (hj : j ≤ d) :
    (polyShiftBinom d g).eval (-((j + 1 : ℕ) : ℝ)) = 0 := by
  simp only [polyShiftBinom, eval_mul, eval_comp, eval_add, eval_X, eval_C]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · have harg : -((j + 1 : ℕ) : ℝ) + (j : ℝ) = -1 := by push_cast; ring
    rw [harg, hg, mul_zero]
  · have harg : -((j + 1 : ℕ) : ℝ) + (d : ℝ) = ((d - (j + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [harg, eval_binomPoly_of_lt (by omega), zero_mul]

private lemma one_sub_X_pow_mul_evalNatPowerSeries_polyShiftBinom (d : ℕ) (F : ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ d) * F.evalNatPowerSeries) =
      if d ≤ n then F.eval (n : ℝ) - F.eval ((n - d : ℕ) : ℝ) else F.eval (n : ℝ) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_evalNatPowerSeries]
  split_ifs <;> simp [Polynomial.coeff_evalNatPowerSeries]

private lemma polySeqConv_binomSub_bwdDiff_polyShiftBinom (d : ℕ) {g : ℝ[X]}
    (hg : g.eval (-1) = 0) :
    polySeqConv ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d)
        ((bwdDiff^[d + 1]) (polyShiftBinom d g)) =
      binomShiftDiff d g := by
  apply Polynomial.evalNatPowerSeries_injective
  have hh :
      ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries =
        (1 - PowerSeries.X ^ d) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    have hmul := PowerSeries.eq_coe_mul_invOneSubPow_iff
      (F := ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries)
      (U := (1 - X ^ d : ℝ[X])) (α := d + 1)
    have h1 := geomSumPoly_mul_invOneSubPow_eq_binomPoly_sub d
    rw [eq_comm, PowerSeries.eq_coe_mul_invOneSubPow_iff] at h1
    have hclear :
        (((1 - X : ℝ[X]) ^ (d + 1) : ℝ[X]) : PowerSeries ℝ) *
          ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries =
        ((1 - X ^ d : ℝ[X]) : PowerSeries ℝ) := by
      have hfact : (((1 - X : ℝ[X]) ^ (d + 1) : ℝ[X]) : PowerSeries ℝ) =
          (1 - PowerSeries.X) * (((1 - X : ℝ[X]) ^ d : ℝ[X]) : PowerSeries ℝ) := by
        rw [pow_succ']; push_cast; rfl
      rw [hfact, mul_assoc, h1, coe_one_sub_X_mul_geomSumPoly d]; push_cast; rfl
    simpa using hmul.mpr hclear
  have hf := one_sub_X_pow_succ_mul_evalNatPowerSeries_of_vanish d (polyShiftBinom d g)
    (polyShiftBinom_vanish_of_eval_neg_one_eq_zero hg)
  rw [evalNatPowerSeries_polySeqConv, hh, ← hf, mul_assoc,
    ← mul_assoc (PowerSeries.invOneSubPow ℝ (d + 1)).val,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow ℝ (d + 1)).val_inv, one_mul]
  ext n
  rw [one_sub_X_pow_mul_evalNatPowerSeries_polyShiftBinom, Polynomial.coeff_evalNatPowerSeries,
    eval_binomShiftDiff_nat]
  by_cases hle : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
    simp only [polyShiftBinom, eval_mul, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
      eval_binomPoly_nat, Nat.sub_add_cancel hle]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, Nat.choose_eq_zero_of_lt (not_le.mp hle),
      Nat.cast_zero, zero_mul, sub_zero]
    simp only [polyShiftBinom, eval_mul, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
      eval_binomPoly_nat]

private lemma natDegree_bwdDiff_lt {Q : ℝ[X]} (hQ : Q ≠ 0) (hQpos : 1 ≤ Q.natDegree) :
    (bwdDiff Q).natDegree < Q.natDegree := by
  rcases eq_or_ne (bwdDiff Q) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero]; omega
  · have hX1 : (X - (1 : ℝ[X])) = X - C 1 := by simp
    have hnat1 : (X - C (1 : ℝ)).natDegree ≠ 0 := by rw [Polynomial.natDegree_X_sub_C]; decide
    have hdeg : (bwdDiff Q).degree < Q.degree := by
      refine Polynomial.degree_sub_lt_left ?_ hQ ?_
      · rw [hX1, Polynomial.degree_comp (by simp [hX1]), Polynomial.degree_X_sub_C, mul_one]
      · rw [hX1, Polynomial.leadingCoeff_comp hnat1, Polynomial.leadingCoeff_X_sub_C, one_pow,
          mul_one]
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hQ] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

private lemma natDegree_bwdDiff_iterate_le :
    ∀ (k : ℕ) (Q : ℝ[X]), (bwdDiff^[k]) Q ≠ 0 → ((bwdDiff^[k]) Q).natDegree ≤ Q.natDegree - k
  | 0, Q, _ => by simp
  | k + 1, Q, hne => by
    rw [Function.iterate_succ_apply'] at hne ⊢
    have hprev_ne : (bwdDiff^[k]) Q ≠ 0 := fun h0 ↦ by rw [h0] at hne; simp [bwdDiff] at hne
    have hle_prev := natDegree_bwdDiff_iterate_le k Q hprev_ne
    rcases eq_or_ne ((bwdDiff^[k]) Q).natDegree 0 with hdeg0 | hdeg_pos
    · have h0' : bwdDiff ((bwdDiff^[k]) Q) = 0 := by
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0; rw [← hc]; simp [bwdDiff]
      exact absurd h0' hne
    · have hlt := natDegree_bwdDiff_lt hprev_ne (Nat.pos_of_ne_zero hdeg_pos); omega

/-- The hyperplane $\{g \in \mathbb{R}[X] \mid g(-1) = 0\}$ as an $\mathbb{R}$-linear submodule of
$\mathbb{R}[X]$. -/
noncomputable def vanishNegOneSubmodule : Submodule ℝ ℝ[X] where
  carrier := {g : ℝ[X] | g.eval (-1) = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change a.eval (-1) = 0 at ha; change b.eval (-1) = 0 at hb
    change (a + b).eval (-1) = 0; simp [ha, hb]
  smul_mem' := fun c {a} ha ↦ by
    change a.eval (-1) = 0 at ha; change (c • a).eval (-1) = 0; simp [ha]

@[simp, grind =] theorem mem_vanishNegOneSubmodule_iff {g : ℝ[X]} :
    g ∈ vanishNegOneSubmodule ↔ g.eval (-1) = 0 := by rfl

private lemma bwdDiff_iterate_add :
    ∀ (k : ℕ) (A B : ℝ[X]), (bwdDiff^[k]) (A + B) = (bwdDiff^[k]) A + (bwdDiff^[k]) B
  | 0, _, _ => rfl
  | k + 1, A, B => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', bwdDiff_iterate_add k]
    simp only [bwdDiff, add_comp]; ring

private lemma bwdDiff_iterate_smul :
    ∀ (k : ℕ) (c : ℝ) (A : ℝ[X]), (bwdDiff^[k]) (c • A) = c • (bwdDiff^[k]) A
  | 0, _, _ => rfl
  | k + 1, c, A => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bwdDiff_iterate_smul k]
    simp only [bwdDiff, smul_eq_C_mul, mul_comp, C_comp]; ring

private noncomputable def shiftBinomToConvMap (d : ℕ) : vanishNegOneSubmodule →ₗ[ℝ] ℝ[X] where
  toFun g := (bwdDiff^[d + 1]) (polyShiftBinom d g.1)
  map_add' g₁ g₂ := by
    have hshift : polyShiftBinom d (g₁.1 + g₂.1) =
        polyShiftBinom d g₁.1 + polyShiftBinom d g₂.1 := by
      simp only [polyShiftBinom, add_comp]; ring
    rw [Submodule.coe_add, hshift, bwdDiff_iterate_add]
  map_smul' c g := by
    have hshift : polyShiftBinom d (c • g.1) = c • polyShiftBinom d g.1 := by
      simp only [polyShiftBinom, smul_eq_C_mul, mul_comp, C_comp]; ring
    simp only [Submodule.coe_smul, RingHom.id_apply, hshift, bwdDiff_iterate_smul]

private lemma injective_shiftBinomToConvMap (d : ℕ) :
    Function.Injective (shiftBinomToConvMap d) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨g, hg⟩ h0
  have hf := one_sub_X_pow_succ_mul_evalNatPowerSeries_of_vanish d (polyShiftBinom d g)
    (polyShiftBinom_vanish_of_eval_neg_one_eq_zero hg)
  change (bwdDiff^[d + 1]) (polyShiftBinom d g) = 0 at h0
  rw [h0, Polynomial.evalNatPowerSeries_zero] at hf
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) :=
    IsUnit.pow (d + 1) (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
  have hF0 : (polyShiftBinom d g).evalNatPowerSeries = (0 : ℝ[X]).evalNatPowerSeries := by
    rw [Polynomial.evalNatPowerSeries_zero]; exact hunit.mul_right_eq_zero.mp hf
  have hFpoly : polyShiftBinom d g = 0 := Polynomial.evalNatPowerSeries_injective hF0
  have hg_eval : ∀ n : ℕ, g.eval (((n + d : ℕ) : ℝ)) = 0 := by
    intro n
    have hev := congrArg (Polynomial.eval (n : ℝ)) hFpoly
    simp only [polyShiftBinom, eval_mul, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
      eval_binomPoly_nat, eval_zero, mul_eq_zero] at hev
    rcases hev with hch | hg_ev
    · exfalso
      have hpos : 0 < Nat.choose (n + d) d := Nat.choose_pos (Nat.le_add_left d n)
      exact (Nat.cast_ne_zero.mpr hpos.ne') hch
    · exact hg_ev
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + d : ℕ) : ℝ)) := fun a b hab ↦ by
    have hab' : a + d = b + d := Nat.cast_injective hab; omega
  have hg0 : g = 0 := Polynomial.eq_of_infinite_eval_eq g 0
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨n, rfl⟩; simpa using hg_eval n))
  exact Subtype.ext hg0

private lemma natDegree_shiftBinomToConvMap_le (d : ℕ) (g : vanishNegOneSubmodule) :
    (shiftBinomToConvMap d g).natDegree ≤ g.1.natDegree - 1 := by
  rcases eq_or_ne (shiftBinomToConvMap d g) 0 with h0 | hne
  · simp [h0]
  · have hF_deg : (polyShiftBinom d g.1).natDegree ≤ d + g.1.natDegree := by
      calc (polyShiftBinom d g.1).natDegree
          ≤ ((binomPoly d).comp (X + C (d : ℝ))).natDegree +
              (g.1.comp (X + C (d : ℝ))).natDegree := Polynomial.natDegree_mul_le
        _ = d + g.1.natDegree := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp,
              Polynomial.natDegree_X_add_C, natDegree_binomPoly]; ring
    have hle := natDegree_bwdDiff_iterate_le (d + 1) (polyShiftBinom d g.1) hne
    change (shiftBinomToConvMap d g).natDegree ≤ (polyShiftBinom d g.1).natDegree - (d + 1) at hle
    omega

private lemma exists_preimage_natDegree_le (d : ℕ) :
    ∀ (N : ℕ) (f : ℝ[X]), f.natDegree ≤ N →
      ∃ g : vanishNegOneSubmodule, g.1.natDegree ≤ N + 1 ∧ shiftBinomToConvMap d g = f
  | 0, f, hf => by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hf)
    let g₁ : vanishNegOneSubmodule := ⟨(X : ℝ[X]) + 1, by simp⟩
    have hg₁_deg : g₁.1.natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun x : vanishNegOneSubmodule ↦ x.1.natDegree) h0; simp [hg₁_deg] at h1
    have hf₁_ne : shiftBinomToConvMap d g₁ ≠ 0 := fun h0 ↦
      hg₁_ne (injective_shiftBinomToConvMap d (h0.trans (map_zero _).symm))
    have hf₁_deg : (shiftBinomToConvMap d g₁).natDegree = 0 := by
      have hle := natDegree_shiftBinomToConvMap_le d g₁; omega
    obtain ⟨c₁, hc₁⟩ := Polynomial.natDegree_eq_zero.mp hf₁_deg
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hc₁; exact hf₁_ne hc₁.symm
    refine ⟨(c / c₁) • g₁, le_trans (Polynomial.natDegree_smul_le _ _) (by omega), ?_⟩
    rw [map_smul, ← hc₁, smul_eq_C_mul, ← C_mul, div_mul_cancel₀ _ hc₁_ne]
  | N + 1, f, hf => by
    by_cases hlt : f.natDegree ≤ N
    · obtain ⟨g, hg_deg, hTg⟩ := exists_preimage_natDegree_le d N f hlt; exact ⟨g, by omega, hTg⟩
    · have hf_deg : f.natDegree = N + 1 := by omega
      let g_top : vanishNegOneSubmodule := ⟨((X : ℝ[X]) + 1) ^ (N + 2), by simp⟩
      have hg_top_deg : g_top.1.natDegree = N + 2 := by
        dsimp [g_top]
        rw [show (X : ℝ[X]) + 1 = X + C 1 by simp, Polynomial.natDegree_pow,
          Polynomial.natDegree_X_add_C, mul_one]
      have hg_top_ne : g_top ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun x : vanishNegOneSubmodule ↦ x.1.natDegree) h0
        simp [hg_top_deg] at h1
      let f_top := shiftBinomToConvMap d g_top
      have hf_top_ne : f_top ≠ 0 := fun h0 ↦
        hg_top_ne (injective_shiftBinomToConvMap d (h0.trans (map_zero _).symm))
      have hf_top_deg : f_top.natDegree = N + 1 := by
        have hle := natDegree_shiftBinomToConvMap_le d g_top
        change f_top.natDegree ≤ g_top.1.natDegree - 1 at hle
        rw [hg_top_deg] at hle
        by_contra hne_deg
        obtain ⟨g', hg'_deg, hTg'⟩ := exists_preimage_natDegree_le d N f_top (by omega)
        have heq_g : g' = g_top := injective_shiftBinomToConvMap d hTg'
        rw [heq_g, hg_top_deg] at hg'_deg; omega
      let α := f.leadingCoeff / f_top.leadingCoeff
      let f' := f - α • f_top
      have hf'_le : f'.natDegree ≤ N := by
        have hsub_deg :=
          sub_div_leadingCoeff_smul_degree_lt hf_top_ne (hf_top_deg.trans hf_deg.symm)
        rcases eq_or_ne f' 0 with h0 | hne'
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree hne'] at hsub_deg
          have hlt' : f'.natDegree < f.natDegree := WithBot.coe_lt_coe.mp hsub_deg; omega
      obtain ⟨g', hg'_deg, hTg'⟩ := exists_preimage_natDegree_le d N f' hf'_le
      refine ⟨g' + α • g_top, le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by omega) (le_trans (Polynomial.natDegree_smul_le _ _) (by omega))), ?_⟩
      rw [map_add, map_smul, hTg']; dsimp [f', f_top]; abel

private lemma surjective_shiftBinomToConvMap (d : ℕ) :
    Function.Surjective (shiftBinomToConvMap d) := fun f ↦ by
  obtain ⟨g, _, hTg⟩ := exists_preimage_natDegree_le d f.natDegree f (le_refl _)
  exact ⟨g, hTg⟩

/-- Existence and uniqueness for the convolution-to-shift correspondence: for every positive
integer $d$ and every polynomial $f \in \mathbb{R}[X]$, there exists a unique polynomial
$g \in \mathbb{R}[X]$ vanishing at $-1$ such that
$(\binom{X + d}{d} - \binom{X}{d}) * f = \binom{X + d}{d} g(X + d) - \binom{X}{d} g(X)$. -/
theorem existsUnique_eval_neg_one_eq_zero_and_polySeqConv_eq {d : ℕ} (hd : 0 < d) (f : ℝ[X]) :
    ∃! g : ℝ[X],
      g.eval (-1) = 0 ∧
        polySeqConv ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d) f = binomShiftDiff d g := by
  obtain ⟨⟨g, hg_neg⟩, hTg⟩ := surjective_shiftBinomToConvMap d f
  refine ⟨g, ⟨hg_neg, ?_⟩, ?_⟩
  · rw [← hTg]; exact polySeqConv_binomSub_bwdDiff_polyShiftBinom d hg_neg
  · rintro g' ⟨hg'_neg, heq'⟩
    have h1 := polySeqConv_binomSub_bwdDiff_polyShiftBinom d hg_neg
    change polySeqConv _ (shiftBinomToConvMap d ⟨g, hg_neg⟩) = _ at h1
    rw [hTg] at h1
    have hconv_eq :
        polySeqConv ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d)
            (shiftBinomToConvMap d ⟨g, hg_neg⟩) =
          polySeqConv ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d)
            (shiftBinomToConvMap d ⟨g', hg'_neg⟩) := by
      change polySeqConv _ ((bwdDiff^[d + 1]) (polyShiftBinom d g)) =
        polySeqConv _ ((bwdDiff^[d + 1]) (polyShiftBinom d g'))
      rw [polySeqConv_binomSub_bwdDiff_polyShiftBinom d hg_neg,
        polySeqConv_binomSub_bwdDiff_polyShiftBinom d hg'_neg, h1.symm.trans heq']
    have hser_eq := congrArg Polynomial.evalNatPowerSeries hconv_eq
    rw [evalNatPowerSeries_polySeqConv, evalNatPowerSeries_polySeqConv] at hser_eq
    have hunit :
        IsUnit ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d).evalNatPowerSeries := by
      rw [← geomSumPoly_mul_invOneSubPow_eq_binomPoly_sub d]
      refine IsUnit.mul ?_ (PowerSeries.invOneSubPow ℝ d).isUnit
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [geomSumPoly_def, Nat.pos_iff_ne_zero.mp hd]
    have hT_eq : shiftBinomToConvMap d ⟨g, hg_neg⟩ = shiftBinomToConvMap d ⟨g', hg'_neg⟩ :=
      Polynomial.evalNatPowerSeries_injective (hunit.mul_left_cancel hser_eq)
    exact (congrArg Subtype.val (injective_shiftBinomToConvMap d hT_eq)).symm

/-- Canonical $\mathbb{R}$-linear isomorphism
$\mathbb{R}[X] \simeq_{\mathbb{R}} \{g \in \mathbb{R}[X] \mid g(-1) = 0\}$ sending $f$ to the
unique polynomial $g$ with $g(-1) = 0$ and
$(\binom{X + d}{d} - \binom{X}{d}) * f = \binom{X + d}{d} g(X + d) - \binom{X}{d} g(X)$. -/
noncomputable def binomConvShiftEquiv {d : ℕ} (_hd : 0 < d) :
    ℝ[X] ≃ₗ[ℝ] vanishNegOneSubmodule :=
  (LinearEquiv.ofBijective (shiftBinomToConvMap d)
    ⟨injective_shiftBinomToConvMap d, surjective_shiftBinomToConvMap d⟩).symm

/-- Defining equation of `binomConvShiftEquiv`: for every $f \in \mathbb{R}[X]$,
$(\binom{X + d}{d} - \binom{X}{d}) * f = \binom{X + d}{d} g(X + d) - \binom{X}{d} g(X)$
where $g = \text{binomConvShiftEquiv } hd\ f$. -/
theorem polySeqConv_binomSub_binomConvShiftEquiv {d : ℕ} (hd : 0 < d) (f : ℝ[X]) :
    polySeqConv ((binomPoly d).comp (X + C (d : ℝ)) - binomPoly d) f =
      binomShiftDiff d (binomConvShiftEquiv hd f : ℝ[X]) := by
  have hsec := (binomConvShiftEquiv hd).symm_apply_apply f
  have h1 := polySeqConv_binomSub_bwdDiff_polyShiftBinom d (binomConvShiftEquiv hd f).2
  change polySeqConv _ ((binomConvShiftEquiv hd).symm (binomConvShiftEquiv hd f)) = _ at h1
  rwa [hsec] at h1

/-- Bijectivity of the correspondence $f \mapsto g$ from $\mathbb{R}[X]$ to
$\{g \in \mathbb{R}[X] \mid g(-1) = 0\}$. -/
theorem bijective_binomConvShiftToHyperplane {d : ℕ} (hd : 0 < d) :
    Function.Bijective (binomConvShiftEquiv hd) :=
  (binomConvShiftEquiv hd).bijective

/-! ### Direct-sum decomposition and codimension of $\mathscr{E}_D$ (Corollary 2.12) -/

/-- Direct-sum decomposition of $\mathbb{R}[X]$ for $\mathscr{E}_D$ (valid for all $d \ge 1$):
for $d > 0$ and $D \in \mathbb{R}[X]$ of degree $d - 1$ with $D(1) \neq 0$,
$\mathscr{E}_D \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ (with $\mathbb{R}_{-1}[X] = \{0\}$ at
$d = 1$). -/
theorem isCompl_genProgSubspace_degreeLT {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    IsCompl (genProgSubspace D) (Polynomial.degreeLT ℝ (d - 1)) := by
  constructor
  · rw [disjoint_iff, eq_bot_iff]; intro R hR
    rw [Submodule.mem_inf] at hR; rw [Submodule.mem_bot]
    by_contra hRne
    have hle := natDegree_le_of_mem_genProgSubspace hR.1 hRne
    have hDnat : D.natDegree = d - 1 := natDegree_eq_of_degree_eq_some hdeg
    have hlt := Polynomial.mem_degreeLT.mp hR.2
    rw [Polynomial.degree_eq_natDegree hRne] at hlt
    have hlt' : R.natDegree < d - 1 := WithBot.coe_lt_coe.mp hlt; omega
  · rw [codisjoint_iff, eq_top_iff]; intro P _
    obtain ⟨R, hR_lt, hsub_mem⟩ := exists_sub_mem_span_genBasisElem_degreeLT hd hdeg hD1 P
    rw [span_genBasisElem_eq_genProgSubspace hd hdeg hD1] at hsub_mem
    rw [show P = (P - R) + R by abel]
    exact Submodule.add_mem_sup hsub_mem hR_lt

/-- Degree-$\le (d - 2)$ direct-sum decomposition for $d \ge 2$:
$\mathscr{E}_D \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$. -/
theorem isCompl_genProgSubspace_degreeLE {d : ℕ} (hd : 2 ≤ d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    IsCompl (genProgSubspace D) (Polynomial.degreeLE ℝ ((d - 2 : ℕ) : WithBot ℕ)) := by
  rw [← degreeLT_pred_eq_degreeLE hd]; exact isCompl_genProgSubspace_degreeLT (by omega) hdeg hD1

/-- Finite-dimensionality of the quotient $\mathbb{R}[X] / \mathscr{E}_D$. -/
theorem finiteDimensional_quotient_genProgSubspace {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    FiniteDimensional ℝ (ℝ[X] ⧸ genProgSubspace D) :=
  finiteDimensional_quotient_of_isCompl_degreeLT (isCompl_genProgSubspace_degreeLT hd hdeg hD1)

/-- Codimension of $\mathscr{E}_D$ in $\mathbb{R}[X]$:
$\mathrm{codim}_{\mathbb{R}[X]} \mathscr{E}_D = d - 1$. -/
theorem codim_genProgSubspace {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    Module.finrank ℝ (ℝ[X] ⧸ genProgSubspace D) = d - 1 :=
  finrank_quotient_of_isCompl_degreeLT (isCompl_genProgSubspace_degreeLT hd hdeg hD1)

/-- Cardinal rank form of the codimension of $\mathscr{E}_D$:
$\mathrm{rank}_{\mathbb{R}}(\mathbb{R}[X] / \mathscr{E}_D) = d - 1$. -/
theorem rank_quotient_genProgSubspace {d : ℕ} (hd : 0 < d) {D : ℝ[X]}
    (hdeg : D.degree = ((d - 1 : ℕ) : WithBot ℕ)) (hD1 : D.eval 1 ≠ 0) :
    Module.rank ℝ (ℝ[X] ⧸ genProgSubspace D) = (d - 1 : ℕ) :=
  rank_quotient_of_isCompl_degreeLT (isCompl_genProgSubspace_degreeLT hd hdeg hD1)

end Papers.arxiv_2110_07400
