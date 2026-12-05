module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2106_00287.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Proxies for Coordinate and Subset Normalized Influences

Formalizes Theorem 4.11 (`theorem:ninf-ub-lb`, `main-no-comments.tex:716-725`, proved in §4.5
`main-no-comments.tex:897-1053`) and Theorem 5.1 (`theorem:ninf-ub-lb-set`,
`main-no-comments.tex:1025-1035`, proved in §5.3 `main-no-comments.tex:1408-1493`) of
Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`):

* `lambdaCoordTerm` ($\lambda_i^{\approx 2^m}[f]$) and `lambdaCoord` ($\lambda_i[f]$), satisfying
  $\frac{1}{2}\,\mathbf{NInf}_i^{\le k}[f] \le \lambda_i[f] \le 2\,\mathbf{NInf}_i[f]$
  (`theorem_ninf_ub_lb`).
* `lambdaSetTerm` ($\lambda_U^{\approx p^{-m}}[f]$) and `lambdaSet` ($\lambda_U[f]$) with
  $p = 1 - \frac{1}{2|U|}$, satisfying
  $\frac{1}{2}\,\mathbf{NInf}_U^{\le k}[f] \le \lambda_U[f] \le 3\,\mathbf{NInf}_U[f]$ for every
  nonempty $U$ with $|U| \le k$ (`theorem_ninf_ub_lb_set`).
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib.BitString PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Converts a Boolean coordinate mask `J : ι → Bool` into the `Finset` of selected coordinates
`{j | J j = true}`. -/
@[expose] def maskFinset (J : ι → Bool) : Finset ι :=
  univ.filter fun j ↦ J j = true

omit [DecidableEq ι] in
/-- Membership in `maskFinset J` holds iff `J j = true`. -/
@[simp]
theorem mem_maskFinset {J : ι → Bool} {j : ι} : j ∈ maskFinset J ↔ J j = true := by
  simp [maskFinset]

/-- Coordinate random-restriction Fourier weight at scale $2^{-m}$,
$\lambda_i^{\approx 2^m}[f] = \mathbb{E}_{(J,z) \sim \mathcal{R}_{2^{-m}}}
[\widehat{f_{\overline{J} \to z}}(\{i\})^2]$ (`main-no-comments.tex:722-723`). -/
@[expose] noncomputable def lambdaCoordTerm (m : ℕ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage ((1 / 2 : ℝ) ^ m) fun J ↦
    𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z f) {i} ^ 2

/-- Dyadic horizon $\lceil \log_2(10 k) \rceil$ used in $\lambda_i[f]$ and $\lambda_U[f]$
(`main-no-comments.tex:720,1029`). -/
@[expose] def lambdaCoordHorizon (k : ℕ) : ℕ :=
  Nat.clog 2 (10 * k)

/-- Elementary linear upper bound `lambdaCoordHorizon k ≤ 10 * k`. -/
theorem lambdaCoordHorizon_le_ten_mul (k : ℕ) : lambdaCoordHorizon k ≤ 10 * k := by
  simpa [lambdaCoordHorizon, Nat.clog_pow 2 (10 * k) (by norm_num)] using
    Nat.clog_mono_right 2 (Nat.lt_two_pow_self (n := 10 * k)).le

/-- Coordinate normalized-influence proxy
$\lambda_i[f] = \sum_{m=0}^{\lceil \log_2(10 k) \rceil} \lambda_i^{\approx 2^m}[f]$
(`main-no-comments.tex:720-721`). -/
@[expose] noncomputable def lambdaCoord (k : ℕ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ m ∈ range (lambdaCoordHorizon k + 1), lambdaCoordTerm m i f

/-- Expressing `lambdaCoord` as a `Fin (lambdaCoordHorizon k + 1)` sum. -/
theorem lambdaCoord_eq_sum_fin (k : ℕ) (i : ι) (f : (ι → Bool) → ℝ) :
    lambdaCoord k i f =
      ∑ d : Fin (lambdaCoordHorizon k + 1), lambdaCoordTerm d.val i f := by
  rw [lambdaCoord, Fin.sum_univ_eq_sum_range (fun d ↦ lambdaCoordTerm d i f)]

omit [Fintype ι] [DecidableEq ι] in
/-- Retention rate $p = 1 - \frac{1}{2|U|}$ for subset normalized-influence estimation
(`main-no-comments.tex:1033`). -/
@[expose] noncomputable def lambdaSetRate (U : Finset ι) : ℝ :=
  1 - 1 / (2 * (#U : ℝ))

omit [Fintype ι] [DecidableEq ι] in
/-- For nonempty `U`, `0 ≤ lambdaSetRate U ≤ 1`. -/
theorem lambdaSetRate_mem_Icc {U : Finset ι} (hU : U.Nonempty) :
    0 ≤ lambdaSetRate U ∧ lambdaSetRate U ≤ 1 := by
  have h1 : (1 : ℝ) ≤ #U := Nat.one_le_cast.mpr hU.card_pos
  have hub : 1 / (2 * (#U : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlb : 0 ≤ 1 / (2 * (#U : ℝ)) := by positivity
  rw [lambdaSetRate]
  exact ⟨by linarith, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Rational expression `(2 * κ - 1) / (2 * κ)` for `lambdaSetRate U` when `#U = κ ≥ 1`. -/
theorem lambdaSetRate_of_card_eq {κ : ℕ} (hκ : 1 ≤ κ) {U : Finset ι} (hU : #U = κ) :
    (((2 * κ - 1 : ℕ) : ℝ) / ((2 * κ : ℕ) : ℝ)) = lambdaSetRate U := by
  rw [lambdaSetRate, hU, Nat.cast_sub (by omega : 1 ≤ 2 * κ), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  have hne : (2 : ℝ) * (κ : ℝ) ≠ 0 := by positivity
  field_simp

/-- Subset random-restriction Fourier weight at scale $p^m$,
$\lambda_U^{\approx p^{-m}}[f] = \mathbb{E}_{(J,z) \sim \mathcal{R}_{p^m}}
[\widehat{f_{\overline{J} \to z}}(U)^2]$ (`main-no-comments.tex:1030`). -/
@[expose] noncomputable def lambdaSetTerm (m : ℕ) (U : Finset ι) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage (lambdaSetRate U ^ m) fun J ↦
    𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z f) U ^ 2

omit [Fintype ι] [DecidableEq ι] in
/-- Horizon $2 |U| \lceil \log_2(10 k) \rceil$ for subset normalized-influence estimation
(`main-no-comments.tex:1029`). -/
@[expose] def lambdaSetHorizon (k : ℕ) (U : Finset ι) : ℕ :=
  2 * #U * Nat.clog 2 (10 * k)

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluating `lambdaSetHorizon k U` on a subset of cardinality `#U = κ`. -/
theorem lambdaSetHorizon_of_card_eq (k : ℕ) {κ : ℕ} {U : Finset ι} (hU : #U = κ) :
    lambdaSetHorizon k U = 2 * κ * Nat.clog 2 (10 * k) := by
  rw [lambdaSetHorizon, hU]

/-- Subset normalized-influence proxy
$\lambda_U[f] = \sum_{m=0}^{2|U|\lceil \log_2(10k) \rceil} \lambda_U^{\approx p^{-m}}[f]$
(`main-no-comments.tex:1029`). -/
@[expose] noncomputable def lambdaSet (k : ℕ) (U : Finset ι) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ m ∈ range (lambdaSetHorizon k U + 1), lambdaSetTerm m U f

/-- Expressing `lambdaSet` as a `Fin (H + 1)` sum when `lambdaSetHorizon k U = H`. -/
theorem lambdaSet_eq_sum_fin {k H : ℕ} {U : Finset ι} (hH : lambdaSetHorizon k U = H)
    (f : (ι → Bool) → ℝ) :
    lambdaSet k U f = ∑ d : Fin (H + 1), lambdaSetTerm d.val U f := by
  rw [lambdaSet, hH, Fin.sum_univ_eq_sum_range (fun d ↦ lambdaSetTerm d U f)]

/-- If every restricted `U`-Fourier coefficient vanishes, then `lambdaSet k U f = 0`. -/
theorem lambdaSet_eq_zero_of_forall_fourierCoeff_zero {k : ℕ} {U : Finset ι}
    {f : (ι → Bool) → ℝ}
    (hf : ∀ J z : ι → Bool, fourierCoeff (restrictCompl (maskFinset J) z f) U = 0) :
    lambdaSet k U f = 0 := by
  rw [lambdaSet]
  refine sum_eq_zero fun d _ ↦ ?_
  rw [lambdaSetTerm]
  have hexp0 (J : ι → Bool) :
      (𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z f) U ^ 2) = 0 := by
    simp_rw [hf J]; simp
  simp_rw [hexp0]
  simp [bernoulliAverage]

/-- Uniform perturbation stability for a single scale `lambdaCoordTerm`. -/
theorem abs_lambdaCoordTerm_sub_le (d : ℕ) (i : ι) {h₁ h₂ : (ι → Bool) → ℝ} {η : ℝ}
    (hb₁ : ∀ x, |h₁ x| ≤ 1) (hb₂ : ∀ x, |h₂ x| ≤ 1)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ η) :
    |lambdaCoordTerm d i h₁ - lambdaCoordTerm d i h₂| ≤ 2 * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hdiff fun _ ↦ false)
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
  have hp1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfc_le (g : (ι → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) (S : Finset ι) :
      |fourierCoeff g S| ≤ 1 := by
    refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
      (expect_const univ_nonempty 1).le)
    rw [abs_mul, chi, Finset.abs_prod]
    simpa [abs_signVal] using hg x
  simp only [lambdaCoordTerm]
  rw [show bernoulliAverage ((1 / 2 : ℝ) ^ d)
        (fun J ↦ 𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₁) {i} ^ 2) -
      bernoulliAverage ((1 / 2 : ℝ) ^ d)
        (fun J ↦ 𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₂) {i} ^ 2) =
      bernoulliAverage ((1 / 2 : ℝ) ^ d)
        (fun J ↦ (𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₁) {i} ^ 2) -
          𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₂) {i} ^ 2) by
    simp [bernoulliAverage, ← sum_sub_distrib, ← mul_sub]]
  simp only [bernoulliAverage, bernoulliWeight]
  have hprod_nn (x : ι → Bool) :
      0 ≤ ∏ j : ι, (if x j = true then (1 / 2 : ℝ) ^ d else 1 - (1 / 2 : ℝ) ^ d) :=
    prod_nonneg fun j _ ↦ by split_ifs <;> linarith
  have hprod_sum :
      (∑ x : ι → Bool,
        ∏ j : ι, (if x j = true then (1 / 2 : ℝ) ^ d else 1 - (1 / 2 : ℝ) ^ d)) = 1 := by
    simpa [bernoulliAverage, bernoulliWeight] using
      bernoulliAverage_const (ι := ι) ((1 / 2 : ℝ) ^ d) (1 : ℝ)
  calc |∑ J : ι → Bool, (∏ j, _) * (_ - _)|
      ≤ ∑ J : ι → Bool, |(∏ j, _) * (_ - _)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : ι → Bool, (∏ j, (if J j = true then (1 / 2 : ℝ) ^ d else 1 - (1 / 2 : ℝ) ^ d)) *
          (2 * η) := by
        refine sum_le_sum fun J _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hprod_nn J)]
        refine mul_le_mul_of_nonneg_left ?_ (hprod_nn J)
        rw [← expect_sub_distrib]
        refine (abs_expect_le _ _).trans
          ((expect_le_expect (g := fun _ ↦ 2 * η) fun z _ ↦ ?_).trans
            (expect_const univ_nonempty (2 * η)).le)
        set a := fourierCoeff (restrictCompl (maskFinset J) z h₁) {i}
        set b := fourierCoeff (restrictCompl (maskFinset J) z h₂) {i}
        have ha1 : |a| ≤ 1 := hfc_le _ (fun x ↦ hb₁ _) {i}
        have hb1' : |b| ≤ 1 := hfc_le _ (fun x ↦ hb₂ _) {i}
        have hab : |a - b| ≤ η := by
          rw [show a - b = _ from fourierCoeff_restrictCompl_sub (maskFinset J) z h₁ h₂ {i}]
          refine (abs_expect_le _ _).trans
            ((expect_le_expect (g := fun _ ↦ η) fun x _ ↦ ?_).trans
              (expect_const univ_nonempty η).le)
          rw [abs_mul, chi, Finset.abs_prod]
          simpa [abs_signVal] using hdiff _
        calc |a ^ 2 - b ^ 2|
            = |a - b| * |a + b| := by rw [← abs_mul]; ring_nf
          _ ≤ η * (|a| + |b|) := mul_le_mul hab (abs_add_le a b) (abs_nonneg _) hη0
          _ ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) hη0
          _ = 2 * η := by ring
    _ = 2 * η := by rw [← sum_mul, hprod_sum, one_mul]

/-- Uniform perturbation stability for a single scale `lambdaSetTerm` (`U.Nonempty`). -/
theorem abs_lambdaSetTerm_sub_le (d : ℕ) {U : Finset ι} (hU : U.Nonempty)
    {h₁ h₂ : (ι → Bool) → ℝ} {η : ℝ}
    (hb₁ : ∀ x, |h₁ x| ≤ 1) (hb₂ : ∀ x, |h₂ x| ≤ 1)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ η) :
    |lambdaSetTerm d U h₁ - lambdaSetTerm d U h₂| ≤ 2 * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hdiff fun _ ↦ false)
  obtain ⟨hrate0, hrate1⟩ := lambdaSetRate_mem_Icc hU
  have hp0 : 0 ≤ lambdaSetRate U ^ d := pow_nonneg hrate0 d
  have hp1 : lambdaSetRate U ^ d ≤ 1 := pow_le_one₀ hrate0 hrate1
  have hfc_le (g : (ι → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) (S : Finset ι) :
      |fourierCoeff g S| ≤ 1 := by
    refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
      (expect_const univ_nonempty 1).le)
    rw [abs_mul, chi, Finset.abs_prod]
    simpa [abs_signVal] using hg x
  simp only [lambdaSetTerm]
  rw [show bernoulliAverage (lambdaSetRate U ^ d)
        (fun J ↦ 𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₁) U ^ 2) -
      bernoulliAverage (lambdaSetRate U ^ d)
        (fun J ↦ 𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₂) U ^ 2) =
      bernoulliAverage (lambdaSetRate U ^ d)
        (fun J ↦ (𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₁) U ^ 2) -
          𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z h₂) U ^ 2) by
    simp [bernoulliAverage, ← sum_sub_distrib, ← mul_sub]]
  simp only [bernoulliAverage, bernoulliWeight]
  have hprod_nn (x : ι → Bool) :
      0 ≤ ∏ j : ι, (if x j = true then lambdaSetRate U ^ d else 1 - lambdaSetRate U ^ d) :=
    prod_nonneg fun j _ ↦ by split_ifs <;> linarith
  have hprod_sum :
      (∑ x : ι → Bool,
        ∏ j : ι, (if x j = true then lambdaSetRate U ^ d else 1 - lambdaSetRate U ^ d)) = 1 := by
    simpa [bernoulliAverage, bernoulliWeight] using
      bernoulliAverage_const (ι := ι) (lambdaSetRate U ^ d) (1 : ℝ)
  calc |∑ J : ι → Bool, (∏ j, _) * (_ - _)|
      ≤ ∑ J : ι → Bool, |(∏ j, _) * (_ - _)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : ι → Bool,
          (∏ j, (if J j = true then lambdaSetRate U ^ d else 1 - lambdaSetRate U ^ d)) *
            (2 * η) := by
        refine sum_le_sum fun J _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hprod_nn J)]
        refine mul_le_mul_of_nonneg_left ?_ (hprod_nn J)
        rw [← expect_sub_distrib]
        refine (abs_expect_le _ _).trans
          ((expect_le_expect (g := fun _ ↦ 2 * η) fun z _ ↦ ?_).trans
            (expect_const univ_nonempty (2 * η)).le)
        set a := fourierCoeff (restrictCompl (maskFinset J) z h₁) U
        set b := fourierCoeff (restrictCompl (maskFinset J) z h₂) U
        have ha1 : |a| ≤ 1 := hfc_le _ (fun x ↦ hb₁ _) U
        have hb1' : |b| ≤ 1 := hfc_le _ (fun x ↦ hb₂ _) U
        have hab : |a - b| ≤ η := by
          rw [show a - b = _ from fourierCoeff_restrictCompl_sub (maskFinset J) z h₁ h₂ U]
          refine (abs_expect_le _ _).trans
            ((expect_le_expect (g := fun _ ↦ η) fun x _ ↦ ?_).trans
              (expect_const univ_nonempty η).le)
          rw [abs_mul, chi, Finset.abs_prod]
          simpa [abs_signVal] using hdiff _
        calc |a ^ 2 - b ^ 2|
            = |a - b| * |a + b| := by rw [← abs_mul]; ring_nf
          _ ≤ η * (|a| + |b|) := mul_le_mul hab (abs_add_le a b) (abs_nonneg _) hη0
          _ ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) hη0
          _ = 2 * η := by ring
    _ = 2 * η := by rw [← sum_mul, hprod_sum, one_mul]

end Definitions

/-! ### Exact Fourier Expansion of Random-Restriction Expectations -/

section FourierExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def coordMaskFactor (S U : Finset ι) (j : ι) (b : Bool) : ℝ :=
  if j ∈ U then (if b then 1 else 0)
  else if j ∈ S \ U then (if b then 0 else 1) else 1

private theorem indicator_inter_maskFinset_eq_prod {S U : Finset ι} (hUS : U ⊆ S)
    (J : ι → Bool) :
    (if S ∩ maskFinset J = U then (1 : ℝ) else 0) =
      ∏ j : ι, coordMaskFactor S U j (J j) := by
  by_cases h : S ∩ maskFinset J = U
  · rw [ite_eq_left h]
    symm
    refine prod_eq_one fun j _ ↦ ?_
    simp only [coordMaskFactor]
    by_cases hjU : j ∈ U
    · simp only [hjU, ite_true]
      have hjJ : J j = true := by
        have hjinter : j ∈ S ∩ maskFinset J := h.symm ▸ hjU
        exact (mem_filter.mp (mem_inter.mp hjinter).2).2
      simp [hjJ]
    · simp only [hjU, ite_false]
      by_cases hjS : j ∈ S \ U
      · simp only [hjS, ite_true]
        have hjnot : J j = false := by
          by_contra htrue
          have hjJ : J j = true := Bool.eq_true_of_not_eq_false htrue
          have hjinter : j ∈ S ∩ maskFinset J :=
            mem_inter.mpr ⟨(mem_sdiff.mp hjS).1, mem_filter.mpr ⟨mem_univ j, hjJ⟩⟩
          exact hjU (h ▸ hjinter)
        simp [hjnot]
      · simp [hjS]
  · rw [ite_eq_right h]
    symm
    have hexists : ∃ j, (j ∈ U ∧ J j = false) ∨ (j ∈ S \ U ∧ J j = true) := by
      by_contra hall
      push Not at hall
      apply h
      ext j
      simp only [mem_inter, maskFinset, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hjS, hjJ⟩
        by_contra hjU
        have hfalse := (hall j).2 (mem_sdiff.mpr ⟨hjS, hjU⟩)
        exact absurd hjJ (by simp [hfalse])
      · intro hjU
        refine ⟨hUS hjU, ?_⟩
        have htrue := (hall j).1 hjU
        exact Bool.eq_true_of_not_eq_false htrue
    obtain ⟨j, hj⟩ := hexists
    refine prod_eq_zero (mem_univ j) ?_
    simp only [coordMaskFactor]
    rcases hj with ⟨hjU, hjJ⟩ | ⟨hjS, hjJ⟩
    · simp [hjU, hjJ]
    · have hjU : j ∉ U := (mem_sdiff.mp hjS).2
      simp [hjU, hjS, hjJ]

private theorem bernoulliAverage_inter_maskFinset_eq {S U : Finset ι} (hUS : U ⊆ S) (q : ℝ) :
    bernoulliAverage q (fun J ↦ if S ∩ maskFinset J = U then (1 : ℝ) else 0) =
      q ^ #U * (1 - q) ^ (#S - #U) := by
  have hcongr : (fun J : ι → Bool ↦ if S ∩ maskFinset J = U then (1 : ℝ) else 0) =
      fun J ↦ ∏ j : ι, coordMaskFactor S U j (J j) :=
    funext (indicator_inter_maskFinset_eq_prod hUS)
  rw [hcongr, bernoulliAverage_prod q (coordMaskFactor S U)]
  have hterm (j : ι) :
      ((1 - q) * coordMaskFactor S U j false + q * coordMaskFactor S U j true) =
        if j ∈ U then q else if j ∈ S \ U then 1 - q else 1 := by
    simp only [coordMaskFactor]
    by_cases hjU : j ∈ U
    · simp [hjU]
    · by_cases hjS : j ∈ S \ U <;> simp [hjU, hjS]
  simp_rw [hterm]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ U)]
  have hleft : (∏ x ∈ univ.filter (· ∈ U),
      if x ∈ U then q else if x ∈ S \ U then 1 - q else 1) = q ^ #U := by
    have h1 : univ.filter (· ∈ U) = U := by ext x; simp
    rw [h1, prod_congr rfl (g := fun _ ↦ q) fun x hx ↦ by simp [hx], prod_const]
  have hright : (∏ x ∈ univ.filter (· ∉ U),
      if x ∈ U then q else if x ∈ S \ U then 1 - q else 1) = (1 - q) ^ (#S - #U) := by
    have hcongr2 : (∏ x ∈ univ.filter (· ∉ U),
        if x ∈ U then q else if x ∈ S \ U then 1 - q else 1) =
        ∏ x ∈ univ.filter (· ∉ U), if x ∈ S \ U then 1 - q else 1 :=
      prod_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
    rw [hcongr2, ← prod_filter_mul_prod_filter_not (univ.filter (· ∉ U)) (· ∈ S \ U)]
    have hf1 : (univ.filter (· ∉ U)).filter (· ∈ S \ U) = S \ U := by
      ext x; simp [mem_sdiff]
    have hp2 : (∏ x ∈ (univ.filter (· ∉ U)).filter (· ∉ S \ U),
        if x ∈ S \ U then 1 - q else 1) = 1 :=
      prod_eq_one fun x hx ↦ by simp [(mem_filter.mp hx).2]
    rw [hf1, hp2, mul_one, prod_congr rfl (g := fun _ ↦ 1 - q) fun x hx ↦ by simp [hx],
      prod_const, card_sdiff_of_subset hUS]
  rw [hleft, hright]

/-- Exact Fourier expansion of the expected squared `U`-Fourier coefficient under a `q`-random
restriction (`main-no-comments.tex:910,1416`). -/
theorem bernoulliAverage_expect_fourierCoeff_restrictCompl_sq (q : ℝ) (U : Finset ι)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage q (fun J ↦ 𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z f) U ^ 2) =
      ∑ S with U ⊆ S, fourierCoeff f S ^ 2 * (q ^ #U * (1 - q) ^ (#S - #U)) := by
  have dinner (J : ι → Bool) :
      (𝔼 z, fourierCoeff (restrictCompl (maskFinset J) z f) U ^ 2) =
        ∑ S with U ⊆ S, fourierCoeff f S ^ 2 * (if S ∩ maskFinset J = U then 1 else 0) := by
    rw [show (fun z ↦ fourierCoeff (restrictCompl (maskFinset J) z f) U ^ 2) =
        fun z ↦ fourierCoeff (fun x ↦ f ((maskFinset J).piecewise x z)) U ^ 2 from rfl,
      expect_fourierCoeff_piecewise_sq]
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hUS : U ⊆ S
    · simp [hUS, mul_ite]
    · have hne : S ∩ maskFinset J ≠ U := fun heq ↦ hUS (heq ▸ inter_subset_left)
      simp [hUS, hne]
  simp_rw [dinner]
  rw [bernoulliAverage_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [bernoulliAverage_const_mul, bernoulliAverage_inter_maskFinset_eq (mem_filter.mp hS).2]

end FourierExpansion

/-! ### Proof of Theorem 4.11 (Coordinate Normalized-Influence Sandwich) -/

section CoordinateBounds

private theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem dyadic_step_upper (s m : ℕ) (_hs : 2 ≤ s) :
    (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1) ≤
      ((1 - (1 / 2 : ℝ) ^ (m + 1)) ^ s - (1 - (1 / 2 : ℝ) ^ m) ^ s) / s := by
  set u : ℝ := 1 - (1 / 2 : ℝ) ^ (m + 1)
  set v : ℝ := 1 - (1 / 2 : ℝ) ^ m
  have huv_diff : u - v = (1 / 2 : ℝ) ^ (m + 1) := by simp only [u, v, pow_succ]; ring
  have hv0 : 0 ≤ v := by linarith [half_pow_le_one m]
  have hvu : v ≤ u := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  have hspos : (0 : ℝ) < s := by positivity
  rw [le_div_iff₀ hspos, ← geom_sum₂_mul u v s, huv_diff]
  have hsum : (s : ℝ) * v ^ (s - 1) ≤ ∑ i ∈ range s, u ^ i * v ^ (s - 1 - i) := by
    have hconst : (∑ _i ∈ range s, v ^ (s - 1)) = (s : ℝ) * v ^ (s - 1) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← hconst]
    exact sum_le_sum fun i hi ↦ by
      have hi_le : i ≤ s - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
      have hpow : v ^ i ≤ u ^ i := pow_le_pow_left₀ hv0 hvu i
      calc v ^ (s - 1)
          = v ^ i * v ^ (s - 1 - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
        _ ≤ u ^ i * v ^ (s - 1 - i) :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg hv0 _)
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]

private theorem dyadic_step_lower (s m : ℕ) (_hs : 1 ≤ s) :
    ((1 - (1 / 2 : ℝ) ^ (m + 1)) ^ s - (1 - (1 / 2 : ℝ) ^ m) ^ s) / s ≤
      (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (s - 1) := by
  set u : ℝ := 1 - (1 / 2 : ℝ) ^ (m + 1)
  set v : ℝ := 1 - (1 / 2 : ℝ) ^ m
  have huv_diff : u - v = (1 / 2 : ℝ) ^ (m + 1) := by simp only [u, v, pow_succ]; ring
  have hv0 : 0 ≤ v := by linarith [half_pow_le_one m]
  have hvu : v ≤ u := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  have hu0 : 0 ≤ u := hv0.trans hvu
  have hspos : (0 : ℝ) < s := by positivity
  rw [div_le_iff₀ hspos, ← geom_sum₂_mul u v s, huv_diff]
  have hsum : ∑ i ∈ range s, u ^ i * v ^ (s - 1 - i) ≤ (s : ℝ) * u ^ (s - 1) := by
    have hconst : (∑ _i ∈ range s, u ^ (s - 1)) = (s : ℝ) * u ^ (s - 1) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← hconst]
    refine sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ s - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
    have hpow : v ^ (s - 1 - i) ≤ u ^ (s - 1 - i) := pow_le_pow_left₀ hv0 hvu _
    calc u ^ i * v ^ (s - 1 - i)
        ≤ u ^ i * u ^ (s - 1 - i) := mul_le_mul_of_nonneg_left hpow (pow_nonneg hu0 _)
      _ = u ^ (s - 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]

private theorem dyadic_sum_le_two_div (M s : ℕ) (hs : 1 ≤ s) :
    (∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)) ≤ 2 / s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, div_one]
    have hgeom : (∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m) * (1 / 2 - 1) =
        (1 / 2 : ℝ) ^ (M + 1) - 1 := geom_sum_mul (1 / 2 : ℝ) (M + 1)
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
    linarith
  · have hrewrite (m : ℕ) :
        (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1) =
          2 * ((1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)) := by
      rw [pow_succ]; ring
    simp_rw [hrewrite, ← mul_sum]
    have hsum_le : (∑ m ∈ range (M + 1),
          (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)) ≤ 1 / s := by
      calc ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)
          ≤ ∑ m ∈ range (M + 1),
              (((1 - (1 / 2 : ℝ) ^ (m + 1)) ^ s - (1 - (1 / 2 : ℝ) ^ m) ^ s) / s) :=
            sum_le_sum fun m _ ↦ dyadic_step_upper s m hs2
        _ = ((1 - (1 / 2 : ℝ) ^ (M + 1)) ^ s - (1 - (1 / 2 : ℝ) ^ 0) ^ s) / s := by
            rw [← sum_div, sum_range_sub (fun m ↦ (1 - (1 / 2 : ℝ) ^ m) ^ s)]
        _ ≤ 1 / s := by
            have hs0 : s ≠ 0 := by omega
            rw [pow_zero, sub_self, zero_pow hs0, sub_zero]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact pow_le_one₀ (by linarith [half_pow_le_one (M + 1)])
              (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) by positivity])
    calc 2 * ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)
        ≤ 2 * (1 / (s : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = 2 / s := by ring

private theorem dyadic_sum_ge_half_div {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (1 / 2 : ℝ) / (s : ℝ) ≤
      ∑ m ∈ range (lambdaCoordHorizon k + 1),
        (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1) := by
  set M := lambdaCoordHorizon k
  have hk1 : 1 ≤ k := hs1.trans hsk
  have htele : ((1 - (1 / 2 : ℝ) ^ M) ^ s - (1 - (1 / 2 : ℝ) ^ 0) ^ s) / s ≤
      ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1) := by
    calc ((1 - (1 / 2 : ℝ) ^ M) ^ s - (1 - (1 / 2 : ℝ) ^ 0) ^ s) / s
        = ∑ m ∈ range M,
            (((1 - (1 / 2 : ℝ) ^ (m + 1)) ^ s - (1 - (1 / 2 : ℝ) ^ m) ^ s) / s) := by
          rw [← sum_div, sum_range_sub (fun m ↦ (1 - (1 / 2 : ℝ) ^ m) ^ s)]
      _ ≤ ∑ m ∈ range M, (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (s - 1) :=
          sum_le_sum fun m _ ↦ dyadic_step_lower s m hs1
      _ ≤ ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1) := by
          rw [sum_range_succ' (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (s - 1)) M]
          have h0_nonneg : 0 ≤ (1 / 2 : ℝ) ^ 0 * (1 - (1 / 2 : ℝ) ^ 0) ^ (s - 1) := by simp
          linarith
  have hbern : (9 / 10 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ M) ^ s := by
    have hpow : (10 * k : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (10 * k)
    have h2M : (1 / 2 : ℝ) ^ M ≤ 1 / (10 * (k : ℝ)) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have ha : (-2 : ℝ) ≤ -((1 / 2 : ℝ) ^ M) := by linarith [half_pow_le_one M]
    have h1 := one_add_mul_le_pow ha s
    rw [← sub_eq_add_neg, mul_neg] at h1
    have hs_le : (s : ℝ) * (1 / 2 : ℝ) ^ M ≤ 1 / 10 := by
      calc (s : ℝ) * (1 / 2 : ℝ) ^ M
          ≤ (k : ℝ) * (1 / (10 * (k : ℝ))) :=
            mul_le_mul (Nat.cast_le.mpr hsk) h2M (by positivity) (by positivity)
        _ = 1 / 10 := by
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            field_simp
    linarith
  have hs0 : s ≠ 0 := by omega
  rw [pow_zero, sub_self, zero_pow hs0, sub_zero] at htele
  have hhalf : (1 / 2 : ℝ) / (s : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ M) ^ s / s :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact hhalf.trans htele

/-- Theorem 4.11 (`theorem:ninf-ub-lb`, `main-no-comments.tex:716-725`): for every real-valued
function `f : (ι → Bool) → ℝ`, coordinate `i : ι`, and degree cutoff `k : ℕ`,
$\frac{1}{2}\,\mathbf{NInf}_i^{\le k}[f] \le \lambda_i[f] \le 2\,\mathbf{NInf}_i[f]$. -/
theorem theorem_ninf_ub_lb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (i : ι) (f : (ι → Bool) → ℝ) :
    (1 / 2 : ℝ) * lowDegNormInf k i f ≤ lambdaCoord k i f ∧
      lambdaCoord k i f ≤ 2 * normInf i f := by
  have hexpand : lambdaCoord k i f =
      ∑ S with i ∈ S, fourierCoeff f S ^ 2 *
        ∑ m ∈ range (lambdaCoordHorizon k + 1),
          (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ (#S - 1) := by
    simp only [lambdaCoord, lambdaCoordTerm,
      bernoulliAverage_expect_fourierCoeff_restrictCompl_sq, singleton_subset_iff, card_singleton,
      pow_one]
    rw [sum_comm]
    exact sum_congr rfl fun S _ ↦ (mul_sum _ _ _).symm
  rw [hexpand]
  refine ⟨?_, ?_⟩
  · exact mul_lowDegreeNormalizedInfluence_le_sum
      (fun s _ ↦ sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (by linarith [half_pow_le_one m]) _))
      (fun _s hs1 hsk ↦ dyadic_sum_ge_half_div hs1 hsk) i f
  · exact sum_le_mul_normalizedInfluence
      (fun s hs1 ↦ dyadic_sum_le_two_div (lambdaCoordHorizon k) s hs1) i f

end CoordinateBounds

/-! ### Proof of Theorem 5.1 (Subset Normalized-Influence Sandwich) -/

section SubsetBounds

private def binomProb (t : ℕ) (q : ℝ) (a : ℕ) : ℝ :=
  (t.choose a : ℝ) * q ^ a * (1 - q) ^ (t - a)

private theorem binomProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t a : ℕ) :
    0 ≤ binomProb t q a := by
  rw [binomProb]
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  positivity

private theorem sum_binomProb_eq_one (t : ℕ) (q : ℝ) :
    ∑ a ∈ range (t + 1), binomProb t q a = 1 := by
  have h := (add_pow q (1 - q) t).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  exact sum_congr rfl fun a _ ↦ by simp only [binomProb]; ring

private theorem binomProb_comp (t κ : ℕ) (p q : ℝ) :
    ∑ a ∈ range (t + 1), binomProb t p a * binomProb a q κ = binomProb t (p * q) κ := by
  by_cases hκt : κ ≤ t
  · have hsplit : ∑ a ∈ range (t + 1), binomProb t p a * binomProb a q κ =
        ∑ j ∈ range (t - κ + 1), binomProb t p (κ + j) * binomProb (κ + j) q κ := by
      have hlen : t + 1 = κ + (t - κ + 1) := by omega
      rw [hlen, sum_range_add]
      have hzero : ∑ a ∈ range κ, binomProb t p a * binomProb a q κ = 0 := by
        refine sum_eq_zero fun a ha ↦ ?_
        simp [binomProb, Nat.choose_eq_zero_of_lt (mem_range.mp ha)]
      rw [hzero, zero_add]
    rw [hsplit]
    have hterm (j : ℕ) (hj : j ∈ range (t - κ + 1)) :
        binomProb t p (κ + j) * binomProb (κ + j) q κ =
          (t.choose κ : ℝ) * (p * q) ^ κ *
            (((t - κ).choose j : ℝ) * (p * (1 - q)) ^ j * (1 - p) ^ (t - κ - j)) := by
      have _hj_le : κ + j ≤ t := by have := mem_range.mp hj; omega
      have hchoose : (t.choose (κ + j) : ℝ) * ((κ + j).choose κ : ℝ) =
          (t.choose κ : ℝ) * ((t - κ).choose j : ℝ) := by
        have hnat := Nat.choose_mul (n := t) (k := κ + j) (s := κ) (Nat.le_add_right κ j)
        rw [Nat.add_sub_cancel_left] at hnat
        exact_mod_cast hnat
      have hsub1 : t - (κ + j) = t - κ - j := by omega
      have hsub2 : κ + j - κ = j := Nat.add_sub_cancel_left κ j
      simp only [binomProb, hsub1, hsub2]
      calc (t.choose (κ + j) : ℝ) * p ^ (κ + j) * (1 - p) ^ (t - κ - j) *
            (((κ + j).choose κ : ℝ) * q ^ κ * (1 - q) ^ j)
          = ((t.choose (κ + j) : ℝ) * ((κ + j).choose κ : ℝ)) *
              (p ^ (κ + j) * q ^ κ * (1 - q) ^ j * (1 - p) ^ (t - κ - j)) := by ring
        _ = (t.choose κ : ℝ) * ((t - κ).choose j : ℝ) *
              (p ^ κ * p ^ j * q ^ κ * (1 - q) ^ j * (1 - p) ^ (t - κ - j)) := by
            rw [hchoose, pow_add]
        _ = (t.choose κ : ℝ) * (p * q) ^ κ *
              (((t - κ).choose j : ℝ) * (p * (1 - q)) ^ j * (1 - p) ^ (t - κ - j)) := by
            rw [mul_pow, mul_pow]; ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hpow := (add_pow (p * (1 - q)) (1 - p) (t - κ)).symm
    have hbase : p * (1 - q) + (1 - p) = 1 - p * q := by ring
    rw [hbase] at hpow
    have hsum_eq : (∑ j ∈ range (t - κ + 1),
          ((t - κ).choose j : ℝ) * (p * (1 - q)) ^ j * (1 - p) ^ (t - κ - j)) =
        (1 - p * q) ^ (t - κ) := by
      rw [← hpow]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, binomProb]
  · have hgt : t < κ := Nat.lt_of_not_ge hκt
    rw [binomProb, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun a ha ↦ ?_
    have ha_lt : a < κ := (Nat.lt_succ_iff.mp (mem_range.mp ha)).trans_lt hgt
    simp [binomProb, Nat.choose_eq_zero_of_lt ha_lt]

private theorem sum_binomProb_pow_le_three {κ : ℕ} (hκ : 1 ≤ κ) (H t : ℕ) :
    (∑ m ∈ range (H + 1), binomProb t ((1 - 1 / (2 * (κ : ℝ))) ^ m) κ) ≤ 3 := by
  set p : ℝ := 1 - 1 / (2 * (κ : ℝ))
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp_pos : 0 < p := by
    have h1 : 1 / (2 * (κ : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp_lt_one : p < 1 := by
    have h1 : 0 < 1 / (2 * (κ : ℝ)) := by positivity
    linarith
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases lt_trichotomy t κ with hlt | rfl | hgt
    · have hzero : (∑ m ∈ range (H + 1), binomProb t (p ^ m) κ) = 0 :=
        sum_eq_zero fun m _ ↦ by simp [binomProb, Nat.choose_eq_zero_of_lt hlt]
      linarith
    · have hterm (m : ℕ) : binomProb t (p ^ m) t = (p ^ t) ^ m := by
        simp [binomProb, pow_right_comm]
      simp_rw [hterm]
      have hp_pow_le : p ^ t ≤ 2 / 3 := by
        have hinv : 1 / p = 1 + 1 / (2 * (t : ℝ) - 1) := by
          have hden1 : (2 * (t : ℝ) - 1) ≠ 0 := by linarith
          have hden2 : (2 * (t : ℝ)) ≠ 0 := by positivity
          have hp_ne : p ≠ 0 := hp_pos.ne'
          simp only [p]
          field_simp
          ring
        have ha_pos : 0 < 2 * (t : ℝ) - 1 := by linarith
        have hbern : 1 + (t : ℝ) * (1 / (2 * (t : ℝ) - 1)) ≤
            (1 + 1 / (2 * (t : ℝ) - 1)) ^ t :=
          one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (2 * (t : ℝ) - 1) by positivity]) t
        rw [← hinv, one_div_pow] at hbern
        have h32 : (3 / 2 : ℝ) ≤ 1 + (t : ℝ) * (1 / (2 * (t : ℝ) - 1)) := by
          have hfrac : (1 / 2 : ℝ) ≤ (t : ℝ) / (2 * (t : ℝ) - 1) := by
            rw [le_div_iff₀ ha_pos]
            linarith
          linarith [show (t : ℝ) * (1 / (2 * (t : ℝ) - 1)) = (t : ℝ) / (2 * (t : ℝ) - 1) by ring]
        have hpos_pow : 0 < p ^ t := pow_pos hp_pos t
        have h32_le : (3 / 2 : ℝ) ≤ 1 / p ^ t := h32.trans hbern
        rw [le_div_iff₀ hpos_pow] at h32_le
        linarith
      have hgeom := geom_sum_mul (p ^ t) (H + 1)
      have hnonneg : 0 ≤ (p ^ t) ^ (H + 1) := by positivity
      nlinarith
    · set F := fun n ↦ ∑ m ∈ range (H + 1), binomProb n (p ^ m) κ
      have hstep : F t ≤ ∑ a ∈ range (t + 1), binomProb t p a * F a := by
        have hle_succ : F t ≤ F t + binomProb t (p ^ (H + 1)) κ := by
          linarith [binomProb_nonneg (pow_nonneg hp_pos.le (H + 1))
            (pow_le_one₀ hp_pos.le hp_lt_one.le) t κ]
        have hident : F t + binomProb t (p ^ (H + 1)) κ =
            binomProb t 1 κ + ∑ a ∈ range (t + 1), binomProb t p a * F a := by
          have hsum_succ := sum_range_succ' (fun m ↦ binomProb t (p ^ m) κ) (H + 1)
          rw [pow_zero] at hsum_succ
          have hsum2 : ∑ m ∈ range (H + 1), binomProb t (p ^ (m + 1)) κ =
              ∑ a ∈ range (t + 1), binomProb t p a * F a := by
            simp_rw [pow_succ', ← binomProb_comp]
            rw [sum_comm]
            exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
          rw [← hsum2]
          linarith [sum_range_succ (fun m ↦ binomProb t (p ^ m) κ) (H + 1)]
        have hb1 : binomProb t 1 κ = 0 := by
          have hsub : t - κ ≠ 0 := by omega
          simp [binomProb, zero_pow hsub]
        linarith
      rw [sum_range_succ] at hstep
      have hbt : binomProb t p t = p ^ t := by simp [binomProb]
      rw [hbt] at hstep
      have hlt_one : p ^ t < 1 := pow_lt_one₀ hp_pos.le hp_lt_one (by omega)
      have hsum_lt : ∑ a ∈ range t, binomProb t p a * F a ≤
          3 * ∑ a ∈ range t, binomProb t p a := by
        rw [mul_sum]
        refine sum_le_sum fun a ha ↦ ?_
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left (ih a (mem_range.mp ha))
          (binomProb_nonneg hp_pos.le hp_lt_one.le t a)
      have hprob_sum : ∑ a ∈ range t, binomProb t p a = 1 - p ^ t := by
        have h1 := sum_binomProb_eq_one t p
        rw [sum_range_succ, hbt] at h1
        linarith
      nlinarith

private noncomputable def hitProb (κ : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, t => if t = κ then 1 else 0
  | h + 1, t => if t = κ then 1 else ∑ a ∈ range (t + 1), binomProb t p a * hitProb κ p h a

private theorem hitProb_nonneg {κ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h t : ℕ) :
    0 ≤ hitProb κ p h t := by
  induction h generalizing t with
  | zero =>
    simp only [hitProb]
    split_ifs <;> norm_num
  | succ h ih =>
    simp only [hitProb]
    split_ifs
    · norm_num
    · exact sum_nonneg fun a _ ↦ mul_nonneg (binomProb_nonneg hp0 hp1 t a) (ih a)

private theorem hitProb_le_sum_binomProb {κ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h t : ℕ) :
    hitProb κ p h t ≤ ∑ m ∈ range (h + 1), binomProb t (p ^ m) κ := by
  induction h generalizing t with
  | zero =>
    rw [range_one, sum_singleton, pow_zero]
    simp only [hitProb, binomProb]
    split_ifs with ht
    · subst ht; simp
    · rcases lt_or_gt_of_ne ht with hlt | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · have hsub : t - κ ≠ 0 := by omega
        simp [zero_pow hsub]
  | succ h ih =>
    rw [sum_range_succ' (fun m ↦ binomProb t (p ^ m) κ) (h + 1), pow_zero]
    simp only [hitProb]
    split_ifs with ht
    · subst ht
      have hb0 : binomProb t 1 t = 1 := by simp [binomProb]
      have hrest : 0 ≤ ∑ k ∈ range (h + 1), binomProb t (p ^ (k + 1)) t :=
        sum_nonneg fun k _ ↦ binomProb_nonneg (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1) t t
      linarith
    · have hb0 : 0 ≤ binomProb t 1 κ := binomProb_nonneg zero_le_one le_rfl t κ
      have hcomp : ∑ m ∈ range (h + 1), binomProb t (p ^ (m + 1)) κ =
          ∑ a ∈ range (t + 1), binomProb t p a * ∑ m ∈ range (h + 1), binomProb a (p ^ m) κ := by
        simp_rw [pow_succ', ← binomProb_comp]
        rw [sum_comm]
        exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
      rw [hcomp]
      have hle : ∑ a ∈ range (t + 1), binomProb t p a * hitProb κ p h a ≤
          ∑ a ∈ range (t + 1), binomProb t p a * ∑ m ∈ range (h + 1), binomProb a (p ^ m) κ :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih a) (binomProb_nonneg hp0 hp1 t a)
      linarith

private theorem two_mul_sum_binomProb_lt_le {κ t : ℕ} (hκ : 2 ≤ κ) (ht : κ + 1 ≤ t) :
    2 * ∑ i ∈ range κ, binomProb t (1 - 1 / (2 * (κ : ℝ))) i ≤
      binomProb t (1 - 1 / (2 * (κ : ℝ))) κ := by
  set p : ℝ := 1 - 1 / (2 * (κ : ℝ))
  have hκ2 : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp34 : (3 / 4 : ℝ) ≤ p := by
    have h1 : 1 / (2 * (κ : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 1 / (2 * (κ : ℝ)) := by positivity
    linarith
  have hratio (i : ℕ) (hi : i < κ) : 3 * binomProb t p i ≤ binomProb t p (i + 1) := by
    have hi_pos : (0 : ℝ) < i + 1 := by positivity
    rw [← mul_le_mul_iff_right₀ hi_pos]
    have hchoose : ((i + 1 : ℕ) : ℝ) * (t.choose (i + 1) : ℝ) =
        ((t - i : ℕ) : ℝ) * (t.choose i : ℝ) := by
      have hnat := Nat.choose_mul (n := t) (k := i + 1) (s := i) (Nat.le_succ i)
      rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Nat.choose_one_right] at hnat
      exact_mod_cast (mul_comm (t.choose (i + 1)) (i + 1)).symm.trans
        (hnat.trans (mul_comm (t.choose i) (t - i)))
    have hsub : t - i = t - (i + 1) + 1 := by omega
    have hrhs : ((i : ℝ) + 1) * binomProb t p (i + 1) =
        ((t - i : ℕ) : ℝ) * p *
          ((t.choose i : ℝ) * p ^ i * (1 - p) ^ (t - (i + 1))) := by
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, binomProb]
      calc ((i + 1 : ℕ) : ℝ) * ((t.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - (i + 1)))
          = (((i + 1 : ℕ) : ℝ) * (t.choose (i + 1) : ℝ)) *
              (p ^ (i + 1) * (1 - p) ^ (t - (i + 1))) := by ring
        _ = ((t - i : ℕ) : ℝ) * (t.choose i : ℝ) *
              (p ^ i * p * (1 - p) ^ (t - (i + 1))) := by rw [hchoose, pow_succ]
        _ = ((t - i : ℕ) : ℝ) * p *
              ((t.choose i : ℝ) * p ^ i * (1 - p) ^ (t - (i + 1))) := by ring
    have hlhs : ((i : ℝ) + 1) * (3 * binomProb t p i) =
        3 * ((i : ℝ) + 1) * (1 - p) *
          ((t.choose i : ℝ) * p ^ i * (1 - p) ^ (t - (i + 1))) := by
      rw [binomProb, hsub, pow_succ]
      ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · have hiκ : (i : ℝ) + 1 ≤ κ := by exact_mod_cast Nat.succ_le_of_lt hi
      have hti : (2 : ℝ) ≤ ((t - i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - i by omega)
      have h1mp : 1 - p = 1 / (2 * (κ : ℝ)) := by simp [p]
      have hprod1 : 3 * ((i : ℝ) + 1) * (1 - p) ≤ 3 / 2 := by
        rw [h1mp]
        have hκ_ne : (κ : ℝ) ≠ 0 := by positivity
        calc 3 * ((i : ℝ) + 1) * (1 / (2 * (κ : ℝ)))
            ≤ 3 * (κ : ℝ) * (1 / (2 * (κ : ℝ))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 3 / 2 := by field_simp
      have hprod2 : (3 / 2 : ℝ) ≤ ((t - i : ℕ) : ℝ) * p := by nlinarith
      exact hprod1.trans hprod2
    · have h1mp0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
  have hind : ∀ m ≤ κ, 2 * ∑ i ∈ range m, binomProb t p i + binomProb t p 0 ≤
      binomProb t p m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [sum_range_succ]
      have hm_lt : m < κ := Nat.lt_of_succ_le hm
      linarith [ihm hm_lt.le, hratio m hm_lt]
  linarith [hind κ le_rfl, binomProb_nonneg hp0 hp1 t 0]

private theorem hitProb_plus_survive_ge_two_thirds {κ : ℕ} (hκ : 2 ≤ κ) (h : ℕ) :
    ∀ t ≥ κ, (2 / 3 : ℝ) ≤ hitProb κ (1 - 1 / (2 * (κ : ℝ))) h t +
      (1 - (1 - (1 - 1 / (2 * (κ : ℝ))) ^ h) ^ t) := by
  set p : ℝ := 1 - 1 / (2 * (κ : ℝ))
  have hκ2 : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp0 : 0 ≤ p := by
    have h1 : 1 / (2 * (κ : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 1 / (2 * (κ : ℝ)) := by positivity
    linarith
  induction h with
  | zero =>
    intro t ht
    have ht0 : t ≠ 0 := by omega
    simp only [hitProb, pow_zero, sub_self, zero_pow ht0]
    split_ifs <;> norm_num
  | succ h ih =>
    intro t ht
    rcases eq_or_lt_of_le ht with h_eq | hgt
    · subst h_eq
      simp only [hitProb, ↓reduceIte]
      have hsurv : 0 ≤ 1 - (1 - p ^ (h + 1)) ^ κ := by
        have hpow1 : (1 - p ^ (h + 1)) ^ κ ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp0 hp1))
            (by linarith [pow_nonneg hp0 (h + 1)])
        linarith
      linarith
    · have hne : t ≠ κ := by omega
      simp only [hitProb, hne, ↓reduceIte]
      have hsurv_step : 1 - (1 - p ^ (h + 1)) ^ t =
          ∑ a ∈ range (t + 1), binomProb t p a * (1 - (1 - p ^ h) ^ a) := by
        have hcomp0 := binomProb_comp t 0 p (p ^ h)
        have hb0 (n : ℕ) (q : ℝ) : binomProb n q 0 = (1 - q) ^ n := by simp [binomProb]
        simp_rw [hb0] at hcomp0
        rw [← pow_succ'] at hcomp0
        have hsum1 := sum_binomProb_eq_one t p
        simp only [mul_sub, mul_one, sum_sub_distrib, hsum1, hcomp0]
      rw [hsurv_step, ← sum_add_distrib]
      set g := fun a ↦ hitProb κ p h a + (1 - (1 - p ^ h) ^ a)
      have hg_eq (a : ℕ) :
          binomProb t p a * hitProb κ p h a + binomProb t p a * (1 - (1 - p ^ h) ^ a) =
            binomProb t p a * g a := (mul_add _ _ _).symm
      simp_rw [hg_eq]
      have hg0 (a : ℕ) : 0 ≤ g a := by
        have hh0 := hitProb_nonneg (κ := κ) hp0 hp1 h a
        have hs0 : (1 - p ^ h) ^ a ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp0 hp1))
            (by linarith [pow_nonneg hp0 h])
        dsimp [g]; linarith
      have hgκ : 1 ≤ g κ := by
        have hhκ : hitProb κ p h κ = 1 := by cases h <;> simp [hitProb]
        have hs0 : (1 - p ^ h) ^ κ ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp0 hp1))
            (by linarith [pow_nonneg hp0 h])
        dsimp [g]; linarith
      have hsplit1 : range (t + 1) = range κ ∪ Ico κ (t + 1) := by
        ext a; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj1 : Disjoint (range κ) (Ico κ (t + 1)) := by
        rw [disjoint_left]; intro a ha1 ha2
        exact absurd (mem_Ico.mp ha2).1 (not_le.mpr (mem_range.mp ha1))
      rw [hsplit1, sum_union hdisj1]
      have h1 : 0 ≤ ∑ a ∈ range κ, binomProb t p a * g a :=
        sum_nonneg fun a _ ↦ mul_nonneg (binomProb_nonneg hp0 hp1 t a) (hg0 a)
      have hIco : Ico κ (t + 1) = insert κ (Ico (κ + 1) (t + 1)) := by
        ext a; simp only [mem_Ico, mem_insert]; omega
      have hnotmem : κ ∉ Ico (κ + 1) (t + 1) := by simp
      rw [hIco, sum_insert hnotmem]
      have hκ_term : binomProb t p κ ≤ binomProb t p κ * g κ :=
        le_mul_of_one_le_right (binomProb_nonneg hp0 hp1 t κ) hgκ
      have hrest : (2 / 3 : ℝ) * ∑ a ∈ Ico (κ + 1) (t + 1), binomProb t p a ≤
          ∑ a ∈ Ico (κ + 1) (t + 1), binomProb t p a * g a := by
        rw [mul_sum]
        refine sum_le_sum fun a ha ↦ ?_
        rw [mul_comm (2 / 3 : ℝ)]
        exact mul_le_mul_of_nonneg_left (ih a (by have := (mem_Ico.mp ha).1; omega))
          (binomProb_nonneg hp0 hp1 t a)
      have hprob_total : (∑ a ∈ range κ, binomProb t p a) + binomProb t p κ +
          ∑ a ∈ Ico (κ + 1) (t + 1), binomProb t p a = 1 := by
        have htot := sum_binomProb_eq_one t p
        rw [hsplit1, sum_union hdisj1, hIco, sum_insert hnotmem] at htot
        linarith
      have htail : 2 * ∑ i ∈ range κ, binomProb t p i ≤ binomProb t p κ :=
        two_mul_sum_binomProb_lt_le hκ (show κ + 1 ≤ t by omega)
      linarith

private theorem sum_binomProb_pow_ge_half {k κ t : ℕ} (hκ : 2 ≤ κ) (hκt : κ ≤ t) (htk : t ≤ k) :
    (1 / 2 : ℝ) ≤ ∑ m ∈ range (2 * κ * Nat.clog 2 (10 * k) + 1),
      binomProb t ((1 - 1 / (2 * (κ : ℝ))) ^ m) κ := by
  set p : ℝ := 1 - 1 / (2 * (κ : ℝ))
  set M : ℕ := Nat.clog 2 (10 * k)
  set H : ℕ := 2 * κ * M
  have hκ2 : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp0 : 0 ≤ p := by
    have h1 : 1 / (2 * (κ : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 1 / (2 * (κ : ℝ)) := by positivity
    linarith
  have hk_pos : (0 : ℝ) < k := by
    have : 2 ≤ k := hκ.trans (hκt.trans htk)
    positivity
  have hpH : p ^ H ≤ 1 / (10 * (k : ℝ)) := by
    have hp_exp : p ≤ Real.exp (-(1 / (2 * (κ : ℝ)))) := by
      have h := Real.add_one_le_exp (-(1 / (2 * (κ : ℝ))))
      linarith
    have hpH_exp : p ^ H ≤ Real.exp (-(M : ℝ)) := by
      calc p ^ H
          ≤ (Real.exp (-(1 / (2 * (κ : ℝ))))) ^ H := pow_le_pow_left₀ hp0 hp_exp H
        _ = Real.exp ((H : ℝ) * (-(1 / (2 * (κ : ℝ))))) := (Real.exp_nat_mul _ H).symm
        _ = Real.exp (-(M : ℝ)) := by
            congr 1
            have hκ_ne : (κ : ℝ) ≠ 0 := by positivity
            simp only [H, Nat.cast_mul, Nat.cast_ofNat]
            field_simp
    have h10k_le_exp : (10 * (k : ℝ)) ≤ Real.exp (M : ℝ) := by
      calc (10 * (k : ℝ))
          ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.le_pow_clog (by norm_num) (10 * k)
        _ ≤ (Real.exp 1) ^ M :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) M
        _ = Real.exp (M : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_inv : Real.exp (-(M : ℝ)) ≤ 1 / (10 * (k : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h10k_le_exp
    exact hpH_exp.trans hexp_inv
  have hsurv_le : 1 - (1 - p ^ H) ^ t ≤ 1 / 10 := by
    have ha : (-2 : ℝ) ≤ -(p ^ H) := by linarith [pow_le_one₀ hp0 hp1 (n := H)]
    have hbern := one_add_mul_le_pow ha t
    rw [← sub_eq_add_neg, mul_neg] at hbern
    have htpH : (t : ℝ) * p ^ H ≤ 1 / 10 := by
      calc (t : ℝ) * p ^ H
          ≤ (k : ℝ) * (1 / (10 * (k : ℝ))) :=
            mul_le_mul (Nat.cast_le.mpr htk) hpH (pow_nonneg hp0 H) (by positivity)
        _ = 1 / 10 := by
            have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
            field_simp
    linarith
  have h23 : (2 / 3 : ℝ) ≤ hitProb κ p H t + (1 - (1 - p ^ H) ^ t) :=
    hitProb_plus_survive_ge_two_thirds hκ H t hκt
  have hhit_le := hitProb_le_sum_binomProb (κ := κ) hp0 hp1 H t
  linarith

/-- Theorem 5.1 (`theorem:ninf-ub-lb-set`, `main-no-comments.tex:1025-1035`): for every
real-valued function `f : (ι → Bool) → ℝ`, degree cutoff `k : ℕ`, and nonempty subset
`U : Finset ι` of size `#U ≤ k`,
$\frac{1}{2}\,\mathbf{NInf}_U^{\le k}[f] \le \lambda_U[f] \le 3\,\mathbf{NInf}_U[f]$. -/
theorem theorem_ninf_ub_lb_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {U : Finset ι} (hU_ne : U.Nonempty) (hUk : #U ≤ k) (f : (ι → Bool) → ℝ) :
    (1 / 2 : ℝ) * lowDegSetNormInf k U f ≤ lambdaSet k U f ∧
      lambdaSet k U f ≤ 3 * setNormInf U f := by
  have hexpand : lambdaSet k U f =
      ∑ S with U ⊆ S, (fourierCoeff f S ^ 2 / ((#S).choose #U : ℝ)) *
        ∑ m ∈ range (lambdaSetHorizon k U + 1),
          binomProb #S (lambdaSetRate U ^ m) #U := by
    simp only [lambdaSet, lambdaSetTerm,
      bernoulliAverage_expect_fourierCoeff_restrictCompl_sq]
    rw [sum_comm]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [← mul_sum]
    have hchoose_pos : 0 < (#S).choose #U :=
      Nat.choose_pos (card_le_card (mem_filter.mp hS).2)
    have hchoose_ne : ((#S).choose #U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
    have dinner (m : ℕ) :
        (lambdaSetRate U ^ m) ^ #U * (1 - lambdaSetRate U ^ m) ^ (#S - #U) =
          binomProb #S (lambdaSetRate U ^ m) #U / ((#S).choose #U : ℝ) := by
      simp only [binomProb]
      field_simp
    simp_rw [dinner, ← sum_div]
    ring
  have h1_le_card : 1 ≤ #U := hU_ne.card_pos
  have hub : lambdaSet k U f ≤ 3 * setNormInf U f := by
    rw [hexpand]
    exact sum_le_mul_setNormalizedInfluence
      (fun s _ ↦ sum_binomProb_pow_le_three h1_le_card (lambdaSetHorizon k U) s) f
  refine ⟨?_, hub⟩
  rcases eq_or_lt_of_le h1_le_card with hcard1 | hcard2
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard1.symm
    have hrate : lambdaSetRate ({i} : Finset ι) = 1 / 2 := by
      simp [lambdaSetRate]; norm_num
    have hterm_eq (m : ℕ) : lambdaSetTerm m {i} f = lambdaCoordTerm m i f := by
      simp [lambdaSetTerm, lambdaCoordTerm, hrate]
    have hhor : lambdaCoordHorizon k + 1 ≤ lambdaSetHorizon k {i} + 1 := by
      simp only [lambdaSetHorizon, lambdaCoordHorizon, card_singleton]
      omega
    calc (1 / 2 : ℝ) * lowDegSetNormInf k {i} f
        = (1 / 2 : ℝ) * lowDegNormInf k i f :=
          congrArg ((1 / 2 : ℝ) * ·) (lowDegreeSetNormalizedInfluence_singleton k i f)
      _ ≤ lambdaCoord k i f := (theorem_ninf_ub_lb k i f).1
      _ = ∑ m ∈ range (lambdaCoordHorizon k + 1), lambdaSetTerm m {i} f := by
          simp only [lambdaCoord, hterm_eq]
      _ ≤ lambdaSet k {i} f := by
          refine sum_le_sum_of_subset_of_nonneg (range_mono hhor) fun m _ _ ↦ ?_
          rw [lambdaSetTerm, bernoulliAverage_expect_fourierCoeff_restrictCompl_sq, hrate]
          refine sum_nonneg fun S _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ?_)
          exact pow_nonneg (by linarith [half_pow_le_one m]) _
  · rw [hexpand]
    have hcard2R : (2 : ℝ) ≤ #U := by exact_mod_cast hcard2
    have hp0 : 0 ≤ lambdaSetRate U := by
      have h1 : 1 / (2 * (#U : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      simp only [lambdaSetRate]; linarith
    have hp1 : lambdaSetRate U ≤ 1 := by
      have : 0 ≤ 1 / (2 * (#U : ℝ)) := by positivity
      simp only [lambdaSetRate]; linarith
    exact mul_lowDegreeSetNormalizedInfluence_le_sum
      (fun s _ ↦ sum_nonneg fun m _ ↦ binomProb_nonneg (pow_nonneg hp0 m)
        (pow_le_one₀ hp0 hp1) s #U)
      (fun s hUs hsk ↦ sum_binomProb_pow_ge_half hcard2 hUs hsk) f

end SubsetBounds

end Papers.arxiv_2106_00287
