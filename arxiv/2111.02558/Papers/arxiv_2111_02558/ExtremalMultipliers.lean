/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng, Christopher Felder, "On the
   geometry of the multiplier space of $\ell_A^p$", arXiv:2111.02558v1,
   https://arxiv.org/abs/2111.02558v1, DOI: https://doi.org/10.1515/conop-2022-0126. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02558.OrthogonalityAndMultipliers

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Extremal Multipliers on $\ell^p_A$ (`arXiv:2111.02558`)

This module formalizes Section 7 of Raymond Cheng and Christopher Felder, *On the geometry of the
multiplier space of $\ell_A^p$* under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Extremal multipliers and conjugate extremality**: `IsExtremalMultiplier`
  ($\|\varphi\|_{\mathscr{M}_p} = \|\varphi\|_p$) and `isExtremal_ofFuncConjPow_of_isExtremal`
  showing that extremality of $\varphi \in \mathscr{M}_p$ implies
  $\|\varphi^{\langle p-1\rangle}\|_{\mathscr{M}_p^*} = \|\varphi^{\langle p-1\rangle}\|_{p'}$.
* **Monomial characterization (`ExtremMultMonom`)**:
  - `isExtremalMultiplier_smul_monomial`: every scalar multiple of a monomial is extremal for
    $1 \le p \le \infty$.
  - `isExtremalMultiplier_iff_monomial_of_two_lt`: for $2 < p < \infty$,
    $\varphi \in \mathscr{M}_p$ is extremal if and only if $\varphi = \gamma z^k$.
  - `not_isExtremalMultiplier_iff_monomial_of_one_lt_lt_two` and `not_extremMultMonom`: a
    complete disproof of the forward implication of `ExtremMultMonom` for every $1 < p < 2$ via
    the explicit non-monomial extremal multiplier $\varphi(z) = (1 + 2rz)/(1 + rz)$ with
    $r = 2^{-1/p}$, together with the standing-hypothesis non-vacuity theorem
    `extremMultMonom_standingHypotheses_nonempty`.
* **Rational $p$-inner example**: `pInnerRational`
  ($B(z) = (1 - z/w)/(1 - w^{\langle p'-1 \rangle} z)$ for $0 < |w| < 1$), verification that
  $B$ is $p$-inner (`isPInner_pInnerRational`), its $\ell^p_A$ norm formula
  (`norm_pInnerRational_toEllpA_rpow`), failure of extremality at $p = 4$
  (`norm_toEllpA_lt_norm_pInnerRational_four` and `not_isExtremal_pInnerRational_four`), and
  `norm_pInnerRational_testFunc_rpow` documenting the exponent typo in the test function norm.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open Complex (AnalyticEllpSpace)
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_02558

private lemma holderConjugate_symm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    q.HolderConjugate p := hpq.symm

private lemma toReal_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    p.toReal.HolderConjugate q.toReal :=
  ENNReal.HolderConjugate.toReal hp1

private lemma conj_toReal_gt_one {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    1 < q.toReal :=
  (toReal_holderConjugate hp1).symm.lt

private lemma conj_ne_top {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    q ≠ ∞ := by
  intro hq
  have h1 : 1 < (0 : ℝ) := by simpa [hq] using conj_toReal_gt_one (p := p) (q := q) hp1
  linarith

private lemma tsum_eq_sum_range_add_one {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (K : ℕ) (f : ℕ → α) (hf : ∀ n : ℕ, K < n → f n = 0) :
    ∑' n : ℕ, f n = ∑ n ∈ Finset.range (K + 1), f n :=
  tsum_eq_sum fun n hn ↦ hf n (by rw [Finset.mem_range, not_lt] at hn; omega)

/-! ### Section 1: Extremal Multipliers and Conjugate Norm Identity -/

section ExtremalDefinition

/-- A multiplier $\varphi \in \mathscr{M}_p$ is extremal if
$\|\varphi\|_{\mathscr{M}_p} = \|\varphi\|_p$. -/
def IsExtremalMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) : Prop :=
  ‖φ‖ = ‖φ.toEllpA‖

@[simp] theorem isExtremalMultiplier_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : MultiplierSpace p} :
    IsExtremalMultiplier φ ↔ ‖φ‖ = ‖φ.toEllpA‖ :=
  Iff.rfl

theorem isExtremalMultiplier_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) :
    IsExtremalMultiplier φ = (‖φ‖ = ‖φ.toEllpA‖) := by
  rfl

/-- If $\varphi \in \mathscr{M}_p$ ($1 < p < \infty$) is extremal, then its conjugate functional
$\lambda = \varphi^{\langle p-1 \rangle} \in \mathscr{S}_p$ satisfies
$\|\lambda\|_{\mathscr{M}_p^*} = \|\lambda\|_{p'}$. -/
theorem isExtremal_ofFuncConjPow_of_isExtremal {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p)
    (hφ : IsExtremalMultiplier φ) :
    ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ‖ =
      ‖funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA‖ := by
  have hle : ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ‖ ≤
      ‖funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA‖ := by
    calc
      ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ‖
        ≤ ‖φ‖ ^ (p.toReal - 1) := FunctionalSeq.norm_ofFuncConjPow_le (q := q) hp1 hp_top φ
      _ = ‖φ.toEllpA‖ ^ (p.toReal - 1) := by rw [isExtremalMultiplier_iff.mp hφ]
      _ = ‖funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA‖ :=
          (norm_funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA).symm
  refine le_antisymm hle ?_
  by_cases h0 : φ.toEllpA = 0
  · rw [norm_funcConjPowHolder, h0, norm_zero, Real.zero_rpow (sub_pos.mpr hp1).ne']
    exact norm_nonneg _
  · have hpos : 0 < ‖φ.toEllpA‖ := norm_pos_iff.mpr h0
    have hpair := FunctionalSeq.ofFuncConjPow_self (q := q) hp1 hp_top φ
    have hop : ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ φ‖ ≤
        ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ‖ * ‖φ‖ := by
      rw [FunctionalSeq.apply_def, FunctionalSeq.norm_def]
      exact (FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ).toDual.le_opNorm φ
    have hpow :
        ‖FunctionalSeq.ofFuncConjPow (q := q) hp1 hp_top φ φ‖ = ‖φ.toEllpA‖ ^ p.toReal := by
      rw [hpair, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hpow, isExtremalMultiplier_iff.mp hφ] at hop
    have hsplit : ‖φ.toEllpA‖ ^ p.toReal = ‖φ.toEllpA‖ ^ (p.toReal - 1) * ‖φ.toEllpA‖ := by
      rw [← Real.rpow_add_one hpos.ne' (p.toReal - 1), sub_add_cancel]
    rw [hsplit] at hop
    rw [norm_funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA]
    exact le_of_mul_le_mul_right hop hpos

end ExtremalDefinition

/-! ### Section 2: Monomial Characterization for $2 < p < \infty$ and Counterexample for
$1 < p < 2$ -/

section MonomialExtremals

private lemma toEllpA_monomial (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    (MultiplierSpace.monomial p k).toEllpA = AnalyticEllpSpace.monomial p k :=
  AnalyticEllpSpace.ext_coeff fun n ↦ by simp

/-- Every scalar multiple of a monomial $\gamma z^k$ is an extremal multiplier in
$\mathscr{M}_p$ for all $1 \le p \le \infty$. -/
theorem isExtremalMultiplier_smul_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (γ : ℂ) (k : ℕ) :
    IsExtremalMultiplier (γ • MultiplierSpace.monomial p k) := by
  rw [isExtremalMultiplier_iff, MultiplierSpace.toEllpA_smul, toEllpA_monomial, norm_smul,
    norm_smul, MultiplierSpace.norm_monomial, AnalyticEllpSpace.norm_monomial]

/-- For $2 < p < \infty$, a multiplier $\varphi \in \mathscr{M}_p$ is extremal if and only if
$\varphi = \gamma z^k$ for some $\gamma \in \mathbb{C}$ and $k \in \mathbb{N}$. -/
theorem isExtremalMultiplier_iff_monomial_of_two_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    IsExtremalMultiplier φ ↔ ∃ (γ : ℂ) (k : ℕ), φ = γ • MultiplierSpace.monomial p k := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hp1 : 1 < p.toReal := by linarith
    let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hpq : p.HolderConjugate q := by
      rw [ENNReal.holderConjugate_iff, _root_.inv_inv]
      exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)
    have _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
    have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
    have hpq_real := toReal_holderConjugate (p := p) (q := q) hp1
    have hq_lt_p : q < p := by
      have hinv := hpq_real.inv_add_inv_eq_one
      have hpinv : p.toReal⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hp2
      have hqinv : (2 : ℝ)⁻¹ < q.toReal⁻¹ := by linarith
      have hq_pos : 0 < q.toReal := zero_lt_one.trans hpq_real.symm.lt
      have hq_lt_two : q.toReal < 2 := (inv_lt_inv₀ (by norm_num) hq_pos).mp hqinv
      exact (ENNReal.toReal_lt_toReal hq_top hp_top).mp (hq_lt_two.trans hp2)
    let ψ : MultiplierSpace q := MultiplierSpace.dualIso (q := q) hp1 hp_top φ
    have hinc : AnalyticEllpSpace.inclusionCLM hq_lt_p.le ψ.toEllpA = φ.toEllpA :=
      AnalyticEllpSpace.ext_coeff fun n ↦ by
        rw [AnalyticEllpSpace.coeff_inclusionCLM, MultiplierSpace.coeff_toEllpA,
          MultiplierSpace.coeff_dualIso, MultiplierSpace.coeff_toEllpA]
    have hle1 : ‖φ.toEllpA‖ ≤ ‖ψ.toEllpA‖ := by
      simpa only [hinc] using (elemresellp hq_lt_p ψ.toEllpA).1
    have hle2 : ‖ψ.toEllpA‖ ≤ ‖φ.toEllpA‖ := by
      calc
        ‖ψ.toEllpA‖ ≤ ‖ψ‖ := ψ.norm_toEllpA_le
        _ = ‖φ‖ := (MultiplierSpace.dualIso (q := q) hp1 hp_top).norm_map φ
        _ = ‖φ.toEllpA‖ := isExtremalMultiplier_iff.mp hφ
    have heq_norm : ‖AnalyticEllpSpace.inclusionCLM hq_lt_p.le ψ.toEllpA‖ = ‖ψ.toEllpA‖ := by
      rw [hinc]
      exact le_antisymm hle1 hle2
    obtain ⟨γ, k, hψ_mon⟩ := ((elemresellp hq_lt_p ψ.toEllpA).2).mp heq_norm
    refine ⟨γ, k, MultiplierSpace.ext_coeff fun n ↦ ?_⟩
    have hcoeff := congrArg (fun f : ellpA q ↦ f.coeff n) hψ_mon
    simpa [ψ] using hcoeff
  · rintro ⟨γ, k, rfl⟩
    exact isExtremalMultiplier_smul_monomial γ k

private lemma norm_add_rpow_add_norm_sub_rpow_le_of_le_two {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    (x y : ℂ) :
    ‖x + y‖ ^ q + ‖x - y‖ ^ q ≤ 2 * (‖x‖ ^ q + ‖y‖ ^ q) := by
  have hs0 : 0 < q / 2 := by positivity
  have hs1 : q / 2 ≤ 1 := by linarith
  have hinv : 1 ≤ 2 / q := (one_le_div hq0).mpr hq2
  let a : ℝ := ‖x + y‖ ^ 2
  let b : ℝ := ‖x - y‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hrpow : ∀ u : ℝ, 0 ≤ u → (u ^ 2) ^ (q / 2) = u ^ q := fun u hu ↦ by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu]
    congr 1
    ring
  have hjensen : (a ^ (q / 2) + b ^ (q / 2)) / 2 ≤ ((a + b) / 2) ^ (q / 2) := by
    have havg := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
      (fun _ ↦ (1 / 2 : ℝ)) (fun i ↦ if i = 0 then a ^ (q / 2) else b ^ (q / 2))
      (fun _ _ ↦ by norm_num) (by norm_num)
      (fun i _ ↦ by fin_cases i <;> exact Real.rpow_nonneg (by positivity) _) hinv
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero] at havg
    have hmq : (2 / q) * (q / 2) = 1 := by field_simp
    have hqm : (q / 2) * (2 / q) = 1 := by field_simp
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, hqm, Real.rpow_one, Real.rpow_one] at havg
    have hpow := Real.rpow_le_rpow (by positivity) havg hs0.le
    rw [← Real.rpow_mul (by positivity), hmq, Real.rpow_one] at hpow
    calc
      (a ^ (q / 2) + b ^ (q / 2)) / 2
        = 1 / 2 * a ^ (q / 2) + 1 / 2 * b ^ (q / 2) := by ring
      _ ≤ (1 / 2 * a + 1 / 2 * b) ^ (q / 2) := hpow
      _ = ((a + b) / 2) ^ (q / 2) := by ring_nf
  have hpara : (a + b) / 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℂ x y
    dsimp only [a, b]
    linarith
  have hsub : (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2) ≤ (‖x‖ ^ 2) ^ (q / 2) + (‖y‖ ^ 2) ^ (q / 2) :=
    Real.rpow_add_le_add_rpow (sq_nonneg _) (sq_nonneg _) hs0.le hs1
  have hle : (a ^ (q / 2) + b ^ (q / 2)) / 2 ≤ ‖x‖ ^ q + ‖y‖ ^ q := by
    calc
      (a ^ (q / 2) + b ^ (q / 2)) / 2 ≤ ((a + b) / 2) ^ (q / 2) := hjensen
      _ = (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2) := by rw [hpara]
      _ ≤ (‖x‖ ^ 2) ^ (q / 2) + (‖y‖ ^ 2) ^ (q / 2) := hsub
      _ = ‖x‖ ^ q + ‖y‖ ^ q := by rw [hrpow ‖x‖ (norm_nonneg x), hrpow ‖y‖ (norm_nonneg y)]
  rw [hrpow ‖x + y‖ (norm_nonneg _), hrpow ‖x - y‖ (norm_nonneg _)] at hle
  linarith

private noncomputable def cexSeq (r : ℝ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => ((-1 : ℂ) ^ k) * ((r : ℂ) ^ (k + 1))

private lemma norm_cexSeq {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : ‖cexSeq r k‖ = r ^ k := by
  cases k with
  | zero => simp [cexSeq]
  | succ k =>
    simp [cexSeq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma memℓp_one_cexSeq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Memℓp (cexSeq r) 1 := by
  rw [memℓp_gen_iff one_pos]
  simp only [ENNReal.toReal_one, Real.rpow_one, norm_cexSeq hr0]
  exact summable_geometric_of_lt_one hr0 hr1

private noncomputable def cexRec {p : ℝ≥0∞} (r : ℝ) (f : ellpA p) : ℕ → ℂ
  | 0 => f.coeff 0
  | m + 1 => f.coeff (m + 1) - (r : ℂ) * cexRec r f m

private lemma cexRec_eq_sum {p : ℝ≥0∞} (r : ℝ) (f : ellpA p) (m : ℕ) :
    cexRec r f m = ∑ j ∈ Finset.range (m + 1), (-(r : ℂ)) ^ j * f.coeff (m - j) := by
  induction m with
  | zero => simp [cexRec]
  | succ m ih =>
    rw [cexRec, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Nat.succ_sub_succ_eq_sub]
    ring

private lemma mul_cexSeq_coeff_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ellpA p) :
    ((MultiplierSpace.ofEllOne p
      (AnalyticEllpSpace.ofCoeff (cexSeq r) (memℓp_one_cexSeq hr0 hr1))).mul f).coeff 0 =
      f.coeff 0 := by
  rw [MultiplierSpace.mul_ofEllOne, AnalyticEllpSpace.coeff_mulOfEllOne]
  simp [cexSeq]

private lemma mul_cexSeq_coeff_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ellpA p) (m : ℕ) :
    ((MultiplierSpace.ofEllOne p
      (AnalyticEllpSpace.ofCoeff (cexSeq r) (memℓp_one_cexSeq hr0 hr1))).mul f).coeff (m + 1) =
      f.coeff (m + 1) + (r : ℂ) * cexRec r f m := by
  rw [MultiplierSpace.mul_ofEllOne, AnalyticEllpSpace.coeff_mulOfEllOne, Finset.sum_range_succ']
  simp only [AnalyticEllpSpace.coeff_ofCoeff, cexSeq, Nat.sub_zero, one_mul,
    Nat.succ_sub_succ_eq_sub]
  rw [add_comm, cexRec_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ']
  ring

private lemma cexRec_add_of_supp {p : ℝ≥0∞} (r : ℝ) (f : ellpA p) (N : ℕ)
    (hsupp : ∀ k : ℕ, N < k → f.coeff k = 0) (t : ℕ) :
    cexRec r f (N + t) = (-(r : ℂ)) ^ t * cexRec r f N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, cexRec, hsupp (N + t + 1) (by omega), zero_sub, ih, pow_succ']
    ring

/-- For every exponent $1 < p < 2$, there exists an extremal multiplier
$\varphi \in \mathscr{M}_p$ that is not a scalar multiple of a monomial, refuting the forward
implication of `ExtremMultMonom` in the regime $1 < p < 2$. -/
theorem not_isExtremalMultiplier_iff_monomial_of_one_lt_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2) :
    ∃ φ : MultiplierSpace p,
      IsExtremalMultiplier φ ∧ ¬ ∃ (γ : ℂ) (k : ℕ), φ = γ • MultiplierSpace.monomial p k := by
  have hp_top : p ≠ ∞ := by
    intro h
    rw [h, ENNReal.toReal_top] at hp1
    linarith
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  let r : ℝ := (2 : ℝ) ^ (-(1 / p.toReal))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (one_div_pos.mpr hp_pos))
  have hr_rpow : r ^ p.toReal = 1 / 2 := by
    dsimp only [r]
    rw [← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]
    norm_num
  have hr_mul_rpow : 2 * r ^ p.toReal = 1 := by rw [hr_rpow]; norm_num
  let a : ellpA 1 := AnalyticEllpSpace.ofCoeff (cexSeq r) (memℓp_one_cexSeq hr_pos.le hr_lt)
  let φ : MultiplierSpace p := MultiplierSpace.ofEllOne p a
  have hφ_not_mon : ¬ ∃ (γ : ℂ) (k : ℕ), φ = γ • MultiplierSpace.monomial p k := by
    rintro ⟨γ, k, hγ⟩
    have hc0 := congrArg (fun ψ : MultiplierSpace p ↦ ψ.coeff 0) hγ
    have hc1 := congrArg (fun ψ : MultiplierSpace p ↦ ψ.coeff 1) hγ
    simp only [φ, MultiplierSpace.coeff_ofEllOne, a, AnalyticEllpSpace.coeff_ofCoeff, cexSeq,
      MultiplierSpace.coeff_smul, MultiplierSpace.coeff_monomial] at hc0 hc1
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, pow_zero, zero_add, pow_one,
        one_mul] at hc1
      exact Complex.ofReal_ne_zero.mpr hr_pos.ne' hc1
    | succ k =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero] at hc0
      exact one_ne_zero hc0
  have hnorm_toEllpA_rpow : ‖φ.toEllpA‖ ^ p.toReal = 2 := by
    rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top]
    have hterm : (fun k : ℕ ↦ ‖φ.toEllpA.coeff k‖ ^ p.toReal) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k
      rw [MultiplierSpace.coeff_toEllpA, MultiplierSpace.coeff_ofEllOne]
      simp only [a, AnalyticEllpSpace.coeff_ofCoeff, norm_cexSeq hr_pos.le]
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le, mul_comm (k : ℝ) p.toReal,
        Real.rpow_mul hr_pos.le, hr_rpow, Real.rpow_natCast]
    rw [hterm, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hnorm_toEllpA : ‖φ.toEllpA‖ = (2 : ℝ) ^ (1 / p.toReal) := by
    have h := congrArg (fun x : ℝ ↦ x ^ (1 / p.toReal)) hnorm_toEllpA_rpow
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h
  have hbound_supp : ∀ f : ellpA p, (∃ N : ℕ, ∀ k : ℕ, N < k → f.coeff k = 0) →
      ‖φ.mul f‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖f‖ := by
    rintro f ⟨N, hsupp⟩
    have htail : (∑' t : ℕ, ‖(φ.mul f).coeff (t + (N + 1))‖ ^ p.toReal) =
        ‖cexRec r f N‖ ^ p.toReal := by
      have hterm : (fun t : ℕ ↦ ‖(φ.mul f).coeff (t + (N + 1))‖ ^ p.toReal) =
          fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * ((1 / 2 : ℝ) * ‖cexRec r f N‖ ^ p.toReal) := by
        ext t
        rw [Nat.add_comm t (N + 1), show N + 1 + t = (N + t) + 1 by omega,
          mul_cexSeq_coeff_succ hr_pos.le hr_lt f (N + t), hsupp (N + t + 1) (by omega), zero_add,
          cexRec_add_of_supp r f N hsupp t, norm_mul, norm_mul, norm_pow, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Real.mul_rpow hr_pos.le (by positivity),
          Real.mul_rpow (pow_nonneg hr_pos.le _) (norm_nonneg _), hr_rpow,
          ← Real.rpow_natCast r t, ← Real.rpow_mul hr_pos.le, mul_comm (t : ℝ) p.toReal,
          Real.rpow_mul hr_pos.le, hr_rpow, Real.rpow_natCast]
        ring
      rw [hterm, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hsplit_mul : ‖φ.mul f‖ ^ p.toReal =
        (∑ n ∈ Finset.range (N + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
          ‖cexRec r f N‖ ^ p.toReal := by
      rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top]
      have hs := (φ.mul f).hasSum_norm hp_top |>.summable
      rw [← hs.sum_add_tsum_nat_add (N + 1), htail]
    have hind : ∀ M : ℕ,
        (∑ n ∈ Finset.range (M + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
          ‖cexRec r f M‖ ^ p.toReal ≤
          2 * ∑ k ∈ Finset.range (M + 1), ‖f.coeff k‖ ^ p.toReal := by
      intro M
      induction M with
      | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_one, mul_cexSeq_coeff_zero hr_pos.le hr_lt f,
          cexRec]
        ring_nf
        exact le_rfl
      | succ m ih =>
        have hstep : ‖(φ.mul f).coeff (m + 1)‖ ^ p.toReal + ‖cexRec r f (m + 1)‖ ^ p.toReal ≤
            2 * ‖f.coeff (m + 1)‖ ^ p.toReal + ‖cexRec r f m‖ ^ p.toReal := by
          rw [mul_cexSeq_coeff_succ hr_pos.le hr_lt f m, cexRec]
          have hcl := norm_add_rpow_add_norm_sub_rpow_le_of_le_two hp_pos hp2.le
            (f.coeff (m + 1)) ((r : ℂ) * cexRec r f m)
          have hnorm_rc : ‖(r : ℂ) * cexRec r f m‖ ^ p.toReal =
              r ^ p.toReal * ‖cexRec r f m‖ ^ p.toReal := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Real.mul_rpow hr_pos.le (norm_nonneg _)]
          rw [hnorm_rc] at hcl
          calc
            ‖f.coeff (m + 1) + (r : ℂ) * cexRec r f m‖ ^ p.toReal +
                ‖f.coeff (m + 1) - (r : ℂ) * cexRec r f m‖ ^ p.toReal
              ≤ 2 * (‖f.coeff (m + 1)‖ ^ p.toReal +
                  r ^ p.toReal * ‖cexRec r f m‖ ^ p.toReal) := hcl
            _ = 2 * ‖f.coeff (m + 1)‖ ^ p.toReal +
                  (2 * r ^ p.toReal) * ‖cexRec r f m‖ ^ p.toReal := by ring
            _ = 2 * ‖f.coeff (m + 1)‖ ^ p.toReal + ‖cexRec r f m‖ ^ p.toReal := by
                  rw [hr_mul_rpow, one_mul]
        calc
          (∑ n ∈ Finset.range (m + 1 + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
              ‖cexRec r f (m + 1)‖ ^ p.toReal
            = (∑ n ∈ Finset.range (m + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
                (‖(φ.mul f).coeff (m + 1)‖ ^ p.toReal + ‖cexRec r f (m + 1)‖ ^ p.toReal) := by
                rw [Finset.sum_range_succ]; ring
          _ ≤ (∑ n ∈ Finset.range (m + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
                (2 * ‖f.coeff (m + 1)‖ ^ p.toReal + ‖cexRec r f m‖ ^ p.toReal) :=
                add_le_add le_rfl hstep
          _ = ((∑ n ∈ Finset.range (m + 1), ‖(φ.mul f).coeff n‖ ^ p.toReal) +
                ‖cexRec r f m‖ ^ p.toReal) + 2 * ‖f.coeff (m + 1)‖ ^ p.toReal := by ring
          _ ≤ 2 * (∑ k ∈ Finset.range (m + 1), ‖f.coeff k‖ ^ p.toReal) +
                2 * ‖f.coeff (m + 1)‖ ^ p.toReal := add_le_add ih le_rfl
          _ = 2 * ∑ k ∈ Finset.range (m + 1 + 1), ‖f.coeff k‖ ^ p.toReal := by
                rw [Finset.sum_range_succ _ (m + 1)]; ring
    have hf_sum : ∑ k ∈ Finset.range (N + 1), ‖f.coeff k‖ ^ p.toReal = ‖f‖ ^ p.toReal := by
      rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top]
      symm
      exact tsum_eq_sum_range_add_one N _ fun k hk ↦ by
        rw [hsupp k hk, norm_zero, Real.zero_rpow hp_pos.ne']
    have hmul_rpow : ‖φ.mul f‖ ^ p.toReal ≤ ((2 : ℝ) ^ (1 / p.toReal) * ‖f‖) ^ p.toReal := by
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (norm_nonneg f),
        ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← hf_sum,
        hsplit_mul]
      exact hind N
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg f)) hp_pos).mp hmul_rpow
  have hspan :
      ∀ f ∈ (Submodule.span ℂ (Set.range (AnalyticEllpSpace.monomial p)) : Set (ellpA p)),
        ‖φ.mul f‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖f‖ := by
    intro f hf
    refine hbound_supp f ?_
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨m, rfl⟩
      exact ⟨m, fun k hk ↦ by simp [show k ≠ m by omega]⟩
    | zero => exact ⟨0, fun k _ ↦ by simp⟩
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨N₁, h₁⟩
      rcases ih₂ with ⟨N₂, h₂⟩
      exact ⟨max N₁ N₂, fun k hk ↦ by
        rw [AnalyticEllpSpace.coeff_add, h₁ k (lt_of_le_of_lt (le_max_left N₁ N₂) hk),
          h₂ k (lt_of_le_of_lt (le_max_right N₁ N₂) hk), add_zero]⟩
    | smul c g _ ih =>
      rcases ih with ⟨N, hN⟩
      exact ⟨N, fun k hk ↦ by rw [AnalyticEllpSpace.coeff_smul, hN k hk, mul_zero]⟩
  have hcont : Continuous fun g : ellpA p ↦ ‖φ.mul g‖ := by
    simpa only [Function.comp_def, MultiplierSpace.mulCLM_apply] using
      continuous_norm.comp φ.mulCLM.continuous
  have hclosed : IsClosed {f : ellpA p | ‖φ.mul f‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖f‖} :=
    isClosed_le hcont (continuous_const.mul continuous_norm)
  have hall : ∀ f : ellpA p, ‖φ.mul f‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖f‖ := fun f ↦ by
    have huniv : (Set.univ : Set (ellpA p)) ⊆
        {g : ellpA p | ‖φ.mul g‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖g‖} := by
      rw [← (AnalyticEllpSpace.dense_span_monomial p hp_top).closure_eq]
      exact hclosed.closure_subset_iff.mpr hspan
    exact huniv (Set.mem_univ f)
  have hnorm_φ : ‖φ‖ = (2 : ℝ) ^ (1 / p.toReal) :=
    le_antisymm (MultiplierSpace.norm_le_of_bound (Real.rpow_nonneg zero_le_two _) hall)
      (hnorm_toEllpA ▸ φ.norm_toEllpA_le)
  exact ⟨φ, isExtremalMultiplier_iff.mpr (hnorm_φ.trans hnorm_toEllpA.symm), hφ_not_mon⟩

/-- Standard-Lean-axioms disproof of the literal `ExtremMultMonom` statement for
$p \in (1, \infty) \setminus \{2\}$: the theorem fails for every $1 < p < 2$. -/
theorem not_extremMultMonom :
    ¬ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p.toReal → p ≠ ∞ → p ≠ 2 →
      ∀ φ : MultiplierSpace p,
        IsExtremalMultiplier φ ↔ ∃ (γ : ℂ) (k : ℕ), φ = γ • MultiplierSpace.monomial p k := by
  intro hall
  let p : ℝ≥0∞ := ENNReal.ofReal (3 / 2)
  have _ : Fact (1 ≤ p) := ⟨by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
  have hp_real : p.toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hp1 : 1 < p.toReal := by rw [hp_real]; norm_num
  have hp2_lt : p.toReal < 2 := by rw [hp_real]; norm_num
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne_two : p ≠ 2 := fun h ↦ by
    have h2 : p.toReal = (2 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h
    rw [hp_real, ENNReal.toReal_ofNat] at h2
    norm_num at h2
  obtain ⟨φ, hφ_ext, hφ_not⟩ := not_isExtremalMultiplier_iff_monomial_of_one_lt_lt_two hp1 hp2_lt
  exact hφ_not ((hall p hp1 hp_top hp_ne_two φ).mp hφ_ext)

/-- Non-vacuity witness showing that all standing hypotheses of `ExtremMultMonom`
(`Fact (1 ≤ p)`, `1 < p.toReal`, `p ≠ ∞`, `p ≠ 2`, `Nontrivial (MultiplierSpace p)`) are jointly
inhabited by the genuine carrier `MultiplierSpace 3`. -/
theorem extremMultMonom_standingHypotheses_nonempty :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)),
      1 < p.toReal ∧ p ≠ ∞ ∧ p ≠ 2 ∧ Nontrivial (MultiplierSpace p) ∧
        ∃ φ : MultiplierSpace p, φ ≠ 0 := by
  have h13 : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine ⟨3, h13, ?_, ?_, ?_, MultiplierSpace.instNontrivial,
    MultiplierSpace.monomial 3 0, MultiplierSpace.monomial_ne_zero 0⟩
  · rw [ENNReal.toReal_ofNat]; norm_num
  · simp
  · intro h
    have h2 := congrArg ENNReal.toReal h
    norm_num at h2

end MonomialExtremals

/-! ### Section 3: Rational $p$-Inner Example -/

section PInnerRationalExample

private noncomputable def pInnerRatCoeff (q : ℝ≥0∞) (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (conjPow (q.toReal - 1) w - w⁻¹) * (conjPow (q.toReal - 1) w) ^ k

private lemma pInnerRat_u_norm_lt_one {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    {w : ℂ} (hw1 : ‖w‖ < 1) :
    ‖conjPow (q.toReal - 1) w‖ < 1 := by
  have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
  rw [norm_conjPow (sub_pos.mpr hq1)]
  exact Real.rpow_lt_one (norm_nonneg w) hw1 (sub_pos.mpr hq1)

private lemma memℓp_one_pInnerRatCoeff {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    {w : ℂ} (hw1 : ‖w‖ < 1) :
    Memℓp (pInnerRatCoeff q w) 1 := by
  rw [memℓp_gen_iff one_pos]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  rw [summable_nat_add_iff 1 |>.symm]
  have hu_lt : ‖conjPow (q.toReal - 1) w‖ < 1 := pInnerRat_u_norm_lt_one hp1 hw1
  have hgeom : Summable fun k : ℕ ↦ ‖conjPow (q.toReal - 1) w - w⁻¹‖ *
      ‖conjPow (q.toReal - 1) w‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg _) hu_lt).mul_left _
  refine hgeom.congr fun k ↦ ?_
  simp [pInnerRatCoeff, norm_pow]

/-- The rational $p$-inner multiplier
$B(z) = \frac{1 - z/w}{1 - w^{\langle p'-1 \rangle} z}$ for $1 < p < \infty$ and
$0 < |w| < 1$. -/
def pInnerRational {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    (_hp_top : p ≠ ∞) (w : ℂ) (_hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) : MultiplierSpace p :=
  MultiplierSpace.ofEllOne p
    (AnalyticEllpSpace.ofCoeff (pInnerRatCoeff q w)
      (memℓp_one_pInnerRatCoeff (p := p) (q := q) hp1 hw1))

@[simp, grind =] theorem coeff_pInnerRational_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖)
    (hw1 : ‖w‖ < 1) :
    (pInnerRational (q := q) hp1 hp_top w hw0 hw1).coeff 0 = 1 := by
  rw [pInnerRational, MultiplierSpace.coeff_ofEllOne, AnalyticEllpSpace.coeff_ofCoeff]
  rfl

@[simp, grind =] theorem coeff_pInnerRational_succ {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖)
    (hw1 : ‖w‖ < 1) (k : ℕ) :
    (pInnerRational (q := q) hp1 hp_top w hw0 hw1).coeff (k + 1) =
      (conjPow (q.toReal - 1) w - w⁻¹) * (conjPow (q.toReal - 1) w) ^ k := by
  rw [pInnerRational, MultiplierSpace.coeff_ofEllOne, AnalyticEllpSpace.coeff_ofCoeff]
  rfl

/-- Pointwise evaluation formula for `pInnerRational` on the open unit disc:
$B(z) = (1 - z/w) / (1 - w^{\langle p'-1 \rangle} z)$. -/
theorem pInnerRational_apply_of_mem {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    pInnerRational (q := q) hp1 hp_top w hw0 hw1 z =
      (1 - z / w) / (1 - conjPow (q.toReal - 1) w * z) := by
  let B := pInnerRational (q := q) hp1 hp_top w hw0 hw1
  let u : ℂ := conjPow (q.toReal - 1) w
  have hu_lt : ‖u‖ < 1 := pInnerRat_u_norm_lt_one hp1 hw1
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have huz_lt : ‖u * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg u, norm_nonneg z]
  have hden : 1 - u * z ≠ 0 := by
    intro h
    have h1 : ‖u * z‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
    linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
  have hsum := B.hasSum_coeff_mul_pow hz
  have htsum : B z = 1 + ∑' k : ℕ, B.coeff (k + 1) * z ^ (k + 1) := by
    rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
    simp [B]
  have hgeom : ∑' k : ℕ, B.coeff (k + 1) * z ^ (k + 1) =
      (u - w⁻¹) * z * (1 - u * z)⁻¹ := by
    have hterm : (fun k : ℕ ↦ B.coeff (k + 1) * z ^ (k + 1)) =
        fun k : ℕ ↦ ((u - w⁻¹) * z) * (u * z) ^ k := funext fun k ↦ by
      rw [coeff_pInnerRational_succ, mul_pow, pow_succ']
      dsimp only [u]
      ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one huz_lt]
  change B z = (1 - z / w) / (1 - u * z)
  rw [htsum, hgeom]
  field_simp [hden, hw_ne]
  ring

/-- For $1 < p < \infty$ and $0 < |w| < 1$, `pInnerRational` is $p$-inner in $\ell^p_A$. -/
theorem isPInner_pInnerRational {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    IsPInner p (pInnerRational (q := q) hp1 hp_top w hw0 hw1).toEllpA := by
  let B := pInnerRational (q := q) hp1 hp_top w hw0 hw1
  rw [isPInner_iff_pairing (q := q) hp1 hp_top B.toEllpA]
  refine ⟨fun h0 ↦ ?_, fun m hm ↦ ?_⟩
  · have hc0 := congrArg (fun f : ellpA p ↦ f.coeff 0) h0
    simp [B] at hc0
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let u : ℂ := conjPow (q.toReal - 1) w
    have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
    have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
    have hconj_u : conjPow (p.toReal - 1) u = w := by
      have _ : q.HolderConjugate p := holderConjugate_symm inferInstance
      exact conjPow_conjPow hq1 hq_top w
    have huw : u * w = ((‖w‖ ^ q.toReal : ℝ) : ℂ) := by
      have h := conjPow_mul_self (sub_pos.mpr hq1).le w
      simpa only [sub_add_cancel] using h
    have hw_mul : w * (u - w⁻¹) = -(((1 - ‖w‖ ^ q.toReal : ℝ) : ℂ)) := by
      rw [mul_sub, mul_comm w u, huw, mul_inv_cancel₀ hw_ne]
      push_cast
      ring
    have ht_nn : 0 ≤ ‖w‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg w) _
    have ht_lt : ‖w‖ ^ q.toReal < 1 :=
      Real.rpow_lt_one (norm_nonneg w) hw1 (zero_lt_one.trans hq1)
    have hsumm : Summable fun n : ℕ ↦
        (AnalyticEllpSpace.forwardShiftPow (d + 1) B.toEllpA).coeff n *
          (funcConjPowHolder (q := q) hp1 hp_top B.toEllpA).coeff n := by
      have hs := summable_conjPow_mul hp1 hp_top B.toEllpA
        (AnalyticEllpSpace.forwardShiftPow (d + 1) B.toEllpA)
      refine hs.congr fun n ↦ ?_
      rw [coeff_funcConjPowHolder, mul_comm]
    rw [pairing_def, ← hsumm.sum_add_tsum_nat_add (d + 1)]
    have hinit : ∑ i ∈ Finset.range (d + 1),
        (AnalyticEllpSpace.forwardShiftPow (d + 1) B.toEllpA).coeff i *
          (funcConjPowHolder (q := q) hp1 hp_top B.toEllpA).coeff i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [AnalyticEllpSpace.coeff_forwardShiftPow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
    rw [hinit, zero_add]
    have hshift : (fun k : ℕ ↦
        (AnalyticEllpSpace.forwardShiftPow (d + 1) B.toEllpA).coeff (k + (d + 1)) *
          (funcConjPowHolder (q := q) hp1 hp_top B.toEllpA).coeff (k + (d + 1))) =
        fun k : ℕ ↦ B.coeff k * conjPow (p.toReal - 1) (B.coeff (k + d + 1)) := funext fun k ↦ by
      rw [AnalyticEllpSpace.coeff_forwardShiftPow,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left (d + 1) k) h,
        Nat.add_sub_cancel, MultiplierSpace.coeff_toEllpA, coeff_funcConjPowHolder,
        MultiplierSpace.coeff_toEllpA, Nat.add_assoc]
    rw [hshift]
    have hsumm_k : Summable fun k : ℕ ↦
        B.coeff k * conjPow (p.toReal - 1) (B.coeff (k + d + 1)) := by
      simpa only [hshift] using (summable_nat_add_iff (d + 1)).mpr hsumm
    rw [hsumm_k.tsum_eq_zero_add]
    let C : ℂ := conjPow (p.toReal - 1) (u - w⁻¹) * w ^ d
    have h0 : B.coeff 0 * conjPow (p.toReal - 1) (B.coeff (0 + d + 1)) = C := by
      simp only [zero_add, coeff_pInnerRational_zero, one_mul, coeff_pInnerRational_succ,
        conjPow_mul, conjPow_pow, hconj_u, C, u, B]
    have hj :
        (fun j : ℕ ↦ B.coeff (j + 1) * conjPow (p.toReal - 1) (B.coeff (j + 1 + d + 1))) =
          fun j : ℕ ↦
            C * -(((1 - ‖w‖ ^ q.toReal : ℝ) : ℂ)) * (((‖w‖ ^ q.toReal : ℝ) : ℂ)) ^ j := by
      ext j
      rw [coeff_pInnerRational_succ, show j + 1 + d + 1 = (j + d + 1) + 1 by omega,
        coeff_pInnerRational_succ, conjPow_mul, conjPow_pow, hconj_u]
      change (u - w⁻¹) * u ^ j * (conjPow (p.toReal - 1) (u - w⁻¹) * w ^ (j + d + 1)) = _
      have hcalc : (u - w⁻¹) * u ^ j * (conjPow (p.toReal - 1) (u - w⁻¹) * w ^ (j + d + 1)) =
          (conjPow (p.toReal - 1) (u - w⁻¹) * w ^ d) * (w * (u - w⁻¹)) * (u * w) ^ j := by
        rw [mul_pow, pow_add, pow_add, pow_one]
        ring
      rw [hcalc, hw_mul, huw]
    rw [h0, hj, tsum_mul_left]
    have hgeom : ∑' j : ℕ, (((‖w‖ ^ q.toReal : ℝ) : ℂ)) ^ j =
        (((1 - ‖w‖ ^ q.toReal : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hnorm : ‖((‖w‖ ^ q.toReal : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_nn]
        exact ht_lt
      rw [tsum_geometric_of_norm_lt_one hnorm]
      push_cast
      rfl
    rw [hgeom]
    have hne : (1 - ‖w‖ ^ q.toReal : ℝ) ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
    have hprod :
        -(((1 - ‖w‖ ^ q.toReal : ℝ) : ℂ)) * (((1 - ‖w‖ ^ q.toReal : ℝ)⁻¹ : ℝ) : ℂ) = -1 := by
      rw [neg_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
    rw [mul_assoc, hprod, mul_neg_one]
    ring

/-- Exact $\ell^p_A$ norm formula for `pInnerRational`:
$\|B\|_p^p = 1 + (1 - |w|^{p'})^{p-1} / |w|^p$. -/
theorem norm_pInnerRational_toEllpA_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    ‖(pInnerRational (q := q) hp1 hp_top w hw0 hw1).toEllpA‖ ^ p.toReal =
      1 + (1 - ‖w‖ ^ q.toReal) ^ (p.toReal - 1) / ‖w‖ ^ p.toReal := by
  let B := pInnerRational (q := q) hp1 hp_top w hw0 hw1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hqm : (q.toReal - 1) * p.toReal = q.toReal := by
    have hinv := hpq.inv_add_inv_eq_one
    have hp0 : p.toReal ≠ 0 := hpq.pos.ne'
    have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv
    linarith
  let u : ℂ := conjPow (q.toReal - 1) w
  have huw : u * w = ((‖w‖ ^ q.toReal : ℝ) : ℂ) := by
    have h := conjPow_mul_self (sub_pos.mpr hq1).le w
    simpa only [sub_add_cancel] using h
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
  have hsub_pos : 0 < 1 - ‖w‖ ^ q.toReal :=
    sub_pos.mpr (Real.rpow_lt_one (norm_nonneg w) hw1 (zero_lt_one.trans hq1))
  have hdiff_norm : ‖u - w⁻¹‖ = (1 - ‖w‖ ^ q.toReal) / ‖w‖ := by
    have hmul : (u - w⁻¹) * w = -(((1 - ‖w‖ ^ q.toReal : ℝ) : ℂ)) := by
      rw [sub_mul, huw, inv_mul_cancel₀ hw_ne]
      push_cast
      ring
    have hnorm := congrArg norm hmul
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hsub_pos.le] at hnorm
    exact (eq_div_iff hw0.ne').mpr hnorm
  have hu_rpow : ‖u‖ ^ p.toReal = ‖w‖ ^ q.toReal := by
    dsimp only [u]
    rw [norm_conjPow (sub_pos.mpr hq1), ← Real.rpow_mul (norm_nonneg w), hqm]
  rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top]
  have hs := B.toEllpA.hasSum_norm hp_top |>.summable
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, MultiplierSpace.coeff_toEllpA,
    coeff_pInnerRational_zero, norm_one, Real.one_rpow]
  have htail : (fun k : ℕ ↦ ‖B.toEllpA.coeff (k + 1)‖ ^ p.toReal) =
      fun k : ℕ ↦ ‖u - w⁻¹‖ ^ p.toReal * (‖w‖ ^ q.toReal) ^ k := funext fun k ↦ by
    rw [MultiplierSpace.coeff_toEllpA, coeff_pInnerRational_succ, norm_mul, norm_pow,
      Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast ‖u‖ k, ← Real.rpow_mul (norm_nonneg u), mul_comm (k : ℝ) p.toReal,
      Real.rpow_mul (norm_nonneg u), hu_rpow, Real.rpow_natCast]
  rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg w) _)
    (Real.rpow_lt_one (norm_nonneg w) hw1 (zero_lt_one.trans hq1)), hdiff_norm,
    Real.div_rpow hsub_pos.le (norm_nonneg w)]
  have hrpow_sub : (1 - ‖w‖ ^ q.toReal) ^ p.toReal * (1 - ‖w‖ ^ q.toReal)⁻¹ =
      (1 - ‖w‖ ^ q.toReal) ^ (p.toReal - 1) := by
    rw [← Real.rpow_neg_one (1 - ‖w‖ ^ q.toReal), ← Real.rpow_add hsub_pos, ← sub_eq_add_neg]
  rw [div_eq_mul_inv, mul_comm ((1 - ‖w‖ ^ q.toReal) ^ p.toReal), mul_assoc, hrpow_sub,
    div_eq_mul_inv]
  ring

/-- Test-function norm identities for `pInnerRational`: for
$f(z) = 1 - w^{\langle p'-1 \rangle} z$, one has $\|f\|_p^p = 1 + |w|^{p'}$ (documenting the
exponent typo $1 + 1/|w|^p$ in the source) and $\|B f\|_p^p = 1 + 1/|w|^p$. -/
theorem norm_pInnerRational_testFunc_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    let f : ellpA p :=
      AnalyticEllpSpace.monomial p 0 - conjPow (q.toReal - 1) w • AnalyticEllpSpace.monomial p 1
    ‖f‖ ^ p.toReal = 1 + ‖w‖ ^ q.toReal ∧
      ‖f‖ ^ p.toReal ≠ 1 + 1 / ‖w‖ ^ p.toReal ∧
        ‖(pInnerRational (q := q) hp1 hp_top w hw0 hw1).mul f‖ ^ p.toReal =
          1 + 1 / ‖w‖ ^ p.toReal := by
  intro f
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hqm : (q.toReal - 1) * p.toReal = q.toReal := by
    have hinv := hpq.inv_add_inv_eq_one
    have hp0 : p.toReal ≠ 0 := hpq.pos.ne'
    have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv
    linarith
  have hf_norm : ‖f‖ ^ p.toReal = 1 + ‖w‖ ^ q.toReal := by
    rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
      tsum_eq_sum_range_add_one 1 _ fun k hk ↦ by
        simp [f, show k ≠ 0 by omega, show k ≠ 1 by omega, Real.zero_rpow hp_pos.ne'],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [f, AnalyticEllpSpace.coeff_sub, AnalyticEllpSpace.coeff_monomial,
      AnalyticEllpSpace.coeff_smul, zero_ne_one, ↓reduceIte, mul_zero, sub_zero, norm_one,
      Real.one_rpow, Nat.one_ne_zero, mul_one, zero_sub, norm_neg]
    rw [norm_conjPow (sub_pos.mpr hq1), ← Real.rpow_mul (norm_nonneg w), hqm]
  have hne : ‖f‖ ^ p.toReal ≠ 1 + 1 / ‖w‖ ^ p.toReal := by
    rw [hf_norm]
    have hlt1 : ‖w‖ ^ q.toReal < 1 :=
      Real.rpow_lt_one (norm_nonneg w) hw1 (zero_lt_one.trans hq1)
    have hlt2 : 1 < 1 / ‖w‖ ^ p.toReal :=
      one_lt_one_div (Real.rpow_pos_of_pos hw0 _) (Real.rpow_lt_one hw0.le hw1 hp_pos)
    linarith
  have hBf_eq : (pInnerRational (q := q) hp1 hp_top w hw0 hw1).mul f =
      AnalyticEllpSpace.monomial p 0 - w⁻¹ • AnalyticEllpSpace.monomial p 1 := by
    refine AnalyticEllpSpace.ext fun z hz ↦ ?_
    have hu_lt : ‖conjPow (q.toReal - 1) w‖ < 1 := pInnerRat_u_norm_lt_one hp1 hw1
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have huz_lt : ‖conjPow (q.toReal - 1) w * z‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg (conjPow (q.toReal - 1) w), norm_nonneg z]
    have hden : 1 - conjPow (q.toReal - 1) w * z ≠ 0 := by
      intro h
      have h1 : ‖conjPow (q.toReal - 1) w * z‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
      linarith
    rw [MultiplierSpace.mul_apply_of_mem _ _ hz,
      pInnerRational_apply_of_mem hp1 hp_top w hw0 hw1 hz]
    simp only [f, AnalyticEllpSpace.sub_apply, AnalyticEllpSpace.smul_apply,
      AnalyticEllpSpace.monomial_apply_of_mem p 0 hz,
      AnalyticEllpSpace.monomial_apply_of_mem p 1 hz, pow_zero, pow_one]
    rw [div_mul_cancel₀ _ hden]
    ring
  have hBf_norm : ‖(pInnerRational (q := q) hp1 hp_top w hw0 hw1).mul f‖ ^ p.toReal =
      1 + 1 / ‖w‖ ^ p.toReal := by
    rw [hBf_eq, AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
      tsum_eq_sum_range_add_one 1 _ fun k hk ↦ by
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega, Real.zero_rpow hp_pos.ne'],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [AnalyticEllpSpace.coeff_sub, AnalyticEllpSpace.coeff_monomial,
      AnalyticEllpSpace.coeff_smul, zero_ne_one, ↓reduceIte, mul_zero, sub_zero, norm_one,
      Real.one_rpow, Nat.one_ne_zero, mul_one, zero_sub, norm_neg, norm_inv]
    rw [Real.inv_rpow (norm_nonneg w), one_div]
  exact ⟨hf_norm, hne, hBf_norm⟩

local instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At $p = 4$ and $0 < |w| < 1$, the rational $p$-inner multiplier `pInnerRational` satisfies the
strict norm inequality $\|B\|_4 < \|B\|_{\mathscr{M}_4}$. -/
theorem norm_toEllpA_lt_norm_pInnerRational_four {q : ℝ≥0∞}
    [(4 : ℝ≥0∞).HolderConjugate q] (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    ‖(pInnerRational (p := 4) (q := q) (by simp) (by simp) w hw0 hw1).toEllpA‖ <
      ‖pInnerRational (p := 4) (q := q) (by simp) (by simp) w hw0 hw1‖ := by
  have hp1 : 1 < (4 : ℝ≥0∞).toReal := by simp
  have hp_top : (4 : ℝ≥0∞) ≠ ∞ := by simp
  have hp_real : (4 : ℝ≥0∞).toReal = 4 := by simp
  have hpq : (4 : ℝ≥0∞).toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hq_real : q.toReal = 4 / 3 := by
    have hinv := hpq.inv_add_inv_eq_one
    rw [hp_real] at hinv
    have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv
    linarith
  let B := pInnerRational (p := 4) (q := q) hp1 hp_top w hw0 hw1
  let f : ellpA 4 :=
    AnalyticEllpSpace.monomial 4 0 - conjPow (q.toReal - 1) w • AnalyticEllpSpace.monomial 4 1
  obtain ⟨hf_norm, _, hBf_norm⟩ :=
    norm_pInnerRational_testFunc_rpow (q := q) hp1 hp_top w hw0 hw1
  change ‖f‖ ^ (4 : ℝ≥0∞).toReal = 1 + ‖w‖ ^ q.toReal at hf_norm
  change ‖B.mul f‖ ^ (4 : ℝ≥0∞).toReal = 1 + 1 / ‖w‖ ^ (4 : ℝ≥0∞).toReal at hBf_norm
  have hB_norm := norm_pInnerRational_toEllpA_rpow (p := 4) (q := q) hp1 hp_top w hw0 hw1
  change ‖B.toEllpA‖ ^ (4 : ℝ≥0∞).toReal =
    1 + (1 - ‖w‖ ^ q.toReal) ^ ((4 : ℝ≥0∞).toReal - 1) / ‖w‖ ^ (4 : ℝ≥0∞).toReal at hB_norm
  let a : ℝ := ‖w‖ ^ (4 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hw0 _
  have ha_lt : a < 1 := Real.rpow_lt_one hw0.le hw1 (by norm_num)
  have ha_cub : a ^ 3 = ‖w‖ ^ (4 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast (‖w‖ ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hw0.le]
    norm_num
  have helem : 1 + (1 - a) ^ 3 / a ^ 3 < (1 + 1 / a ^ 3) / (1 + a) := by
    have ha3 : 0 < a ^ 3 := pow_pos ha_pos 3
    have h1a : 0 < 1 + a := by linarith
    rw [lt_div_iff₀ h1a]
    have hdiff : (1 + 1 / a ^ 3) - (1 + (1 - a) ^ 3 / a ^ 3) * (1 + a) =
        2 * a * (1 - a) * (1 + a) / a ^ 3 := by
      field_simp [ha3.ne']
      ring
    have hpos : 0 < 2 * a * (1 - a) * (1 + a) / a ^ 3 := by positivity
    linarith
  have hB_lt : ‖B.toEllpA‖ ^ (4 : ℝ) < ‖B.mul f‖ ^ (4 : ℝ) / ‖f‖ ^ (4 : ℝ) := by
    rw [← hp_real, hB_norm, hBf_norm, hf_norm, hp_real, hq_real]
    simpa only [a, ha_cub, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      using helem
  have hf_pos : 0 < ‖f‖ := by
    have hpow_pos : 0 < ‖f‖ ^ (4 : ℝ) := by
      rw [← hp_real, hf_norm]
      positivity
    by_contra hle
    have hf0 : ‖f‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg f)
    rw [hf0, Real.zero_rpow (by norm_num)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  have hmul_le : ‖B.mul f‖ ^ (4 : ℝ) / ‖f‖ ^ (4 : ℝ) ≤ ‖B‖ ^ (4 : ℝ) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hf_pos 4), ← Real.mul_rpow (norm_nonneg B) hf_pos.le]
    exact Real.rpow_le_rpow (norm_nonneg _) (B.mul_norm_le f) (by norm_num)
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0 : ℝ) < 4)).mp
    (hB_lt.trans_le hmul_le)

/-- At $p = 4$ and $0 < |w| < 1$, `pInnerRational` fails to be an extremal multiplier. -/
theorem not_isExtremal_pInnerRational_four {q : ℝ≥0∞}
    [(4 : ℝ≥0∞).HolderConjugate q] (w : ℂ) (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    ¬ IsExtremalMultiplier
      (pInnerRational (p := 4) (q := q) (by simp) (by simp) w hw0 hw1) := by
  intro h
  exact (norm_toEllpA_lt_norm_pInnerRational_four (q := q) w hw0 hw1).ne'
    (isExtremalMultiplier_iff.mp h)

end PInnerRationalExample

end Papers.arxiv_2111_02558
