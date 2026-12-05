module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2101_03162.CharacteristicBER
public import Papers.arxiv_2101_03162.CharacteristicFunction
public import Papers.arxiv_2101_03162.SystemModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Gauss–Chebyshev Quadrature for the Single-Element RIS Characteristic Function and BER

This module formalizes the $n$-point Gauss–Chebyshev quadrature (GCQ) approximation to the
single-element RIS effective gain characteristic function, its uniform $O(|t|^{-1})$ decay bound,
exact quadrature convergence to `elementGainCHF` and `sqrtSNR` characteristic functions,
dominated convergence of the GCQ average BPSK BER approximation to `avgBER`, and discrepancies in
the literal source formula `\label{p3}` (Eq. (16)), under standard Lean axioms.

## Main declarations

* `gcqNode`, `gcqNode_mem_Ioo`, `sqrt_one_sub_gcqNode_sq`, `sin_gcqAngle_pos` — GCQ nodes.
* `gcqElementGainCHF`, `gcqElementGainCHF_neg`, `norm_gcqElementGainCHF_le`,
  `tendsto_gcqElementGainCHF_atTop`, `tendsto_gcqSqrtSNRCHF_atTop` — repaired GCQ CHF, uniform
  $O((2 + |t|)^{-1})$ decay bound, and quadrature convergence.
* `gcqAvgBER`, `integrable_gcqAvgBER_integrand`, `tendsto_gcqAvgBER_atTop` — GCQ BER convergence.
* `literalEq16GCQ`, `gcqNode_zero_eq_one`, `star_literalEq16GCQ_zero_ne`,
  `tendsto_literalEq16GCQ_atTop`, `literalEq16GCQ_limit_ne_elementGainCHF`,
  `tendsto_neg_I_mul_elementGainCHF_atTop`, `tendsto_neg_I_mul_gcqElementGainCHF_atTop`,
  `tendsto_gcq_relError_atTop` — $k = 0$ index, sign discrepancy, and relative-error divergence.

## Source correspondence

Formalizes Section 3 (`RIS_TWCL.tex` lines 193–205, `\label{p3}`, Eq. (16)) of
`RIS_TWCL.tex` (`arXiv:2101.03162v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03162

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

private def elemRate (L ψ : ℝ) : ℝ :=
  2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)

@[fun_prop]
private lemma measurable_elemRate (L : ℝ) : Measurable (elemRate L) := by
  change Measurable (fun ψ ↦
    2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)); fun_prop

private lemma two_le_elemRate (L ψ : ℝ) : 2 ≤ elemRate L ψ := by
  have h1 : 1 ≤ Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  dsimp only [elemRate]; linarith

private lemma gcqAngle_mem_Ioo {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ Finset.Icc 1 n) :
    Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1) ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hkn' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  refine ⟨mul_pos (div_pos Real.pi_pos (by positivity)) (by linarith), ?_⟩
  exact (mul_lt_mul_of_pos_left (show 2 * (k : ℝ) - 1 < 2 * (n : ℝ) by linarith)
    (div_pos Real.pi_pos (by positivity))).trans_eq (by field_simp [hn0.ne'])

private lemma norm_sub_I_mul (a t : ℝ) : ‖(a - I * t : ℂ)‖ = Real.sqrt (a ^ 2 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1; simp [Complex.sub_re, Complex.sub_im]; ring

private lemma inv_norm_sub_I_mul_le {a : ℝ} (ha : 2 ≤ a) (t : ℝ) :
    ‖(a - I * t : ℂ)⁻¹‖ ≤ Real.sqrt 2 / (2 + |t|) := by
  have hsq : ((2 + |t|) / Real.sqrt 2) ^ 2 ≤ a ^ 2 + t ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, div_le_iff₀ zero_lt_two]
    nlinarith [sq_nonneg (2 - |t|), sq_abs t, show (4 : ℝ) ≤ a ^ 2 by nlinarith]
  rw [norm_inv, norm_sub_I_mul]
  exact (inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le hsq)).trans_eq (inv_div _ _)

private lemma norm_sqrt_one_sub_sq_le (x : ℝ) : ‖((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [sq_nonneg x]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma tendsto_finset_sum' {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma midpoint_riemann_sum_tendsto (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
      ((Real.pi / (n : ℝ) : ℝ) : ℂ) * F (Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1)))
      atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, F θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).uniformContinuousOn_of_continuous
      hF.continuousOn) (ε / (2 * Real.pi)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ Real.pi_pos)
  refine ⟨N + 1, fun n hn ↦ ?_⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let hstep : ℝ := Real.pi / (n : ℝ); have hstep_pos : 0 < hstep := div_pos Real.pi_pos hn_pos
  have hstep_lt : hstep < δ := by
    have hdiv : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
    exact (show hstep = Real.pi * (1 / (n : ℝ)) by dsimp only [hstep]; ring).trans_lt
      ((mul_lt_mul_of_pos_left (hdiv.trans_lt hN) Real.pi_pos).trans_eq
        (by field_simp [Real.pi_ne_zero]))
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * hstep; let m : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) * hstep
  have han : a n = Real.pi := by dsimp only [a, hstep]; field_simp [hn_pos.ne']
  have hlen : ∀ j, a (j + 1) - a j = hstep := fun j ↦ by dsimp only [a]; push_cast; ring
  rw [dist_eq_norm, show ∫ θ in (0 : ℝ)..Real.pi, F θ =
      ∑ j ∈ Finset.range n, ∫ θ in a j..a (j + 1), F θ by
      rw [← (by simp [a] : a 0 = 0), ← han, intervalIntegral.sum_integral_adjacent_intervals
        fun j _ ↦ hF.intervalIntegrable _ _], ← Finset.sum_sub_distrib]
  have hterm_le : ∀ j ∈ Finset.range n,
      ‖(hstep : ℂ) * F (Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1)) -
        ∫ θ in a j..a (j + 1), F θ‖ ≤ (ε / (2 * Real.pi)) * hstep := fun j hj ↦ by
    rw [show Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1) = m j by dsimp only [m, hstep]; ring,
      show (hstep : ℂ) * F (m j) = ∫ _ in a j..a (j + 1), F (m j) by
        rw [intervalIntegral.integral_const, hlen j, Complex.real_smul],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _)]
    have han_le : a (j + 1) ≤ Real.pi :=
      han ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj)) hstep_pos.le
    have hbound : ∀ θ ∈ Ι (a j) (a (j + 1)), ‖F (m j) - F θ‖ ≤ ε / (2 * Real.pi) := fun θ hθ ↦ by
      rw [uIoc_of_le (by linarith [hlen j] : a j ≤ a (j + 1))] at hθ
      have ha_nn : 0 ≤ a j := by dsimp only [a]; positivity
      have hm_lo : a j ≤ m j := by dsimp only [a, m]; nlinarith
      have hm_hi : m j ≤ a (j + 1) := by dsimp only [a, m]; push_cast; nlinarith
      have hdist : dist (m j) θ < δ := by
        rw [Real.dist_eq, abs_lt]; refine ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2, hm_lo, hm_hi, hlen j]
      rw [← Complex.dist_eq]
      exact (hδ_unif (m j) ⟨ha_nn.trans hm_lo, hm_hi.trans han_le⟩ θ
        ⟨ha_nn.trans hθ.1.le, hθ.2.trans han_le⟩ hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [abs_of_nonneg (by linarith [hlen j]), hlen j] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hterm_le).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (show (n : ℝ) * (ε / (2 * Real.pi) * hstep) = ε / 2 by
    dsimp only [hstep]; field_simp [hn_pos.ne', Real.pi_ne_zero]).trans_lt (half_lt_self hε)

private lemma measurable_chfBERKernel : Measurable chfBERKernel := by
  have hb : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont_k : Continuous (fun t : ℝ ↦
      Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ))) :=
    (Complex.analyticOnNhd_kummerM 1 hb).continuousOn.comp_continuous (by fun_prop)
      fun _ ↦ Set.mem_univ _
  rw [show chfBERKernel = fun t : ℝ ↦ (1 / (2 * Real.sqrt Real.pi) : ℂ) *
      Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ)) +
      if t = 0 then 0 else I * ((1 - Real.exp (-t ^ 2 / 4)) / (2 * t) : ℝ) from
      funext chfBERKernel_def]
  exact (measurable_const.mul hcont_k.measurable).add
    (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop))

private lemma tendsto_neg_I_mul_div_sub (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ (-I * t) / ((r : ℂ) - I * t)) atTop (𝓝 1) := by
  have hne : ∀ t : ℝ, (r : ℂ) - I * t ≠ 0 := fun t ht ↦ by
    have hre := congrArg Complex.re ht; simp [Complex.sub_re] at hre; linarith
  rw [show (fun t : ℝ ↦ (-I * t) / ((r : ℂ) - I * t)) =
      fun t : ℝ ↦ 1 - (r : ℂ) / ((r : ℂ) - I * t) by ext t; field_simp [hne t]; ring]
  have hzero : Tendsto (fun t : ℝ ↦ (r : ℂ) / ((r : ℂ) - I * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_sub_I_mul r, div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero)))).const_mul r
  simpa using tendsto_const_nhds.sub hzero

private lemma tendsto_neg_I_mul_lead (L : ℝ) :
    Tendsto (fun t : ℝ ↦ (-I * t) * ((L : ℂ) / (2 - I * t))) atTop (𝓝 (L : ℂ)) := by
  rw [show (fun t : ℝ ↦ (-I * t) * ((L : ℂ) / (2 - I * t))) =
      fun t : ℝ ↦ (L : ℂ) * ((-I * t) / (((2 : ℝ) : ℂ) - I * t)) by ext t; norm_num; ring]
  simpa using (tendsto_neg_I_mul_div_sub 2 zero_lt_two).const_mul (L : ℂ)

/-! ### Gauss–Chebyshev quadrature nodes -/

/-- The `k`-th Gauss–Chebyshev node of order `n`, given by `cos (π / (2 * n) * (2 * k - 1))`. -/
def gcqNode (n k : ℕ) : ℝ := Real.cos (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1))

/-- Defining equation for `gcqNode`. -/
theorem gcqNode_def (n k : ℕ) :
    gcqNode n k = Real.cos (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1)) := (rfl)

/-- Every interior Gauss–Chebyshev node `gcqNode n k` (`1 ≤ k ≤ n`) lies strictly in `(-1, 1)`. -/
theorem gcqNode_mem_Ioo {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ Finset.Icc 1 n) :
    gcqNode n k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hθ := gcqAngle_mem_Ioo hn hk
  have hsq : (gcqNode n k) ^ 2 < 1 := by
    rw [gcqNode_def]; nlinarith [Real.sin_sq_add_cos_sq
      (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1)),
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
  exact Set.mem_Ioo.mpr (abs_lt_of_sq_lt_sq' (by simpa using hsq) zero_le_one)

/-- On `1 ≤ k ≤ n` (`1 ≤ n`), `√(1 - (gcqNode n k)^2) = sin (π / (2 * n) * (2 * k - 1))`. -/
theorem sqrt_one_sub_gcqNode_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ Finset.Icc 1 n) :
    Real.sqrt (1 - (gcqNode n k) ^ 2) =
      Real.sin (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1)) := by
  have hθ := gcqAngle_mem_Ioo hn hk
  rw [gcqNode_def, show 1 - Real.cos (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1)) ^ 2 =
      Real.sin (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (n : ℝ)) * (2 * (k : ℝ) - 1))],
    Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le]

/-- For `1 ≤ n` and `1 ≤ k ≤ n`, `0 < sin (π / 4 * (gcqNode n k + 1))`. -/
theorem sin_gcqAngle_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ Finset.Icc 1 n) :
    0 < Real.sin (Real.pi / 4 * (gcqNode n k + 1)) := by
  have ha := gcqNode_mem_Ioo hn hk
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (by linarith [ha.1]))
    (by nlinarith [ha.2, Real.pi_pos])

/-- The `k = 0` Gauss–Chebyshev node coincides with the `k = 1` node `gcqNode n 1`. -/
theorem gcqNode_zero_eq_one (n : ℕ) : gcqNode n 0 = gcqNode n 1 := by
  rw [gcqNode_def, gcqNode_def, ← Real.cos_neg]; congr 1; norm_num

/-! ### Repaired n-point Gauss–Chebyshev CHF and uniform decay bound -/

/-- Repaired `n`-point Gauss–Chebyshev quadrature approximation to `elementGainCHF L t`. -/
def gcqElementGainCHF (L : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (L : ℂ) / (2 - I * t) -
    ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 n,
        ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
          ((2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
            (Real.sin (Real.pi / 4 * (gcqNode n k + 1))) ^ 2) : ℝ) - I * t)

/-- Defining equation for `gcqElementGainCHF`. -/
theorem gcqElementGainCHF_def (L : ℝ) (n : ℕ) (t : ℝ) :
    gcqElementGainCHF L n t =
      (L : ℂ) / (2 - I * t) -
        ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 n,
            ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
              ((2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
                (Real.sin (Real.pi / 4 * (gcqNode n k + 1))) ^ 2) : ℝ) - I * t) := (rfl)

/-- Conjugation symmetry `gcqElementGainCHF L n (-t) = star (gcqElementGainCHF L n t)`. -/
theorem gcqElementGainCHF_neg (L : ℝ) (n : ℕ) (t : ℝ) :
    gcqElementGainCHF L n (-t) = star (gcqElementGainCHF L n t) := by
  rw [gcqElementGainCHF_def, gcqElementGainCHF_def, Complex.star_def, map_sub, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, map_sum]
  congr 1
  · simp [sub_neg_eq_add, mul_neg, map_ofNat]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [sub_neg_eq_add, mul_neg, map_ofNat]

private lemma measurable_gcqElementGainCHF (L : ℝ) (n : ℕ) :
    Measurable (gcqElementGainCHF L n) := by
  rw [show gcqElementGainCHF L n = fun t : ℝ ↦ (L : ℂ) / (2 - I * t) -
      ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 n,
        ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
          ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t) from
    funext (gcqElementGainCHF_def L n)]
  fun_prop

/-- Uniform $O((2 + |t|)^{-1})$ decay bound on `gcqElementGainCHF` for `2 < L` and `1 ≤ n`. -/
theorem norm_gcqElementGainCHF_le {L : ℝ} (hL : 2 < L) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖gcqElementGainCHF L n t‖ ≤ Real.sqrt 2 * L * (1 + Real.pi / 2) / (2 + |t|) := by
  have hLpos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ‖(L : ℂ) / (2 - I * t)‖ ≤ Real.sqrt 2 * L / (2 + |t|) := by
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    exact (mul_le_mul_of_nonneg_left (inv_norm_sub_I_mul_le le_rfl t) hLpos.le).trans_eq (by ring)
  have hsum : ‖∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
      ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)‖ ≤
      (n : ℝ) * (Real.sqrt 2 / (2 + |t|)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ Real.sqrt 2 / (2 + |t|))
      fun k _ ↦ ?_).trans_eq ?_)
    · rw [div_eq_mul_inv, norm_mul]
      exact (mul_le_mul (norm_sqrt_one_sub_sq_le _)
        (inv_norm_sub_I_mul_le (two_le_elemRate _ _) t) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
  have h2 : ‖((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 n,
      ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
        ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)‖ ≤
      Real.sqrt 2 * L * (Real.pi / 2) / (2 + |t|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  rw [gcqElementGainCHF_def]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### Exact quadrature convergence -/

/-- As the quadrature order `n → ∞`, `gcqElementGainCHF L n t` converges to `elementGainCHF L t`
for every `2 < L` and `t : ℝ`. -/
theorem tendsto_gcqElementGainCHF_atTop {L : ℝ} (hL : 2 < L) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ gcqElementGainCHF L n t) atTop (𝓝 (elementGainCHF L t)) := by
  let c : ℝ := Real.tan (Real.pi / L)
  let s : ℝ → ℝ := fun θ ↦ Real.sin (Real.pi / 4 * (Real.cos θ + 1))
  let H : ℝ → ℂ := fun θ ↦ ((Real.sin θ * s θ : ℝ) : ℂ) /
    ((2 * Real.sqrt ((s θ) ^ 2 + c ^ 2) : ℝ) - I * t * (s θ : ℂ))
  have hD_ne : ∀ θ : ℝ, ((2 * Real.sqrt ((s θ) ^ 2 + c ^ 2) : ℝ) : ℂ) - I * t * (s θ : ℂ) ≠ 0 :=
    fun θ h0 ↦ by
      have hre := congrArg Complex.re h0; simp [Complex.sub_re] at hre
      have hc_pos : 0 < c := Real.tan_pos_of_pos_of_lt_pi_div_two
        (div_pos Real.pi_pos (by linarith)) (div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL)
      linarith [show 0 < 2 * Real.sqrt ((s θ) ^ 2 + c ^ 2) by positivity]
  have hH_cont : Continuous H :=
    (Complex.continuous_ofReal.comp (by fun_prop)).div (by fun_prop) hD_ne
  have hH_of_pos : ∀ θ : ℝ, 0 < s θ → H θ = ((Real.sin θ : ℝ) : ℂ) /
      ((elemRate L (Real.pi / 4 * (Real.cos θ + 1)) : ℝ) - I * t) := fun θ hs ↦ by
    have hsq : Real.sqrt ((s θ) ^ 2 + c ^ 2) = s θ * Real.sqrt (1 + c ^ 2 / (s θ) ^ 2) := by
      rw [show (s θ) ^ 2 + c ^ 2 = (s θ) ^ 2 * (1 + c ^ 2 / (s θ) ^ 2) by field_simp [hs.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    dsimp only [H, elemRate, c]; rw [hsq]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hden : (2 : ℂ) * ((s θ : ℂ) * (Real.sqrt (1 + Real.tan (Real.pi / L) ^ 2 /
        (s θ) ^ 2) : ℂ)) - I * (t : ℂ) * (s θ : ℂ) =
        (s θ : ℂ) * ((2 : ℂ) * (Real.sqrt (1 + Real.tan (Real.pi / L) ^ 2 /
          (s θ) ^ 2) : ℂ) - I * (t : ℂ)) := by ring
    change ((Real.sin θ : ℂ) * (s θ : ℂ)) / _ = _
    rw [mul_comm (Real.sin θ : ℂ) (s θ : ℂ), hden]
    exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr hs.ne')
  have hsum_eq : ∀ n : ℕ, 1 ≤ n → ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
        ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t) =
      ((L / 2 : ℝ) : ℂ) * ∑ j ∈ Finset.range n,
        ((Real.pi / (n : ℝ) : ℝ) : ℂ) * H (Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1)) := by
    intro n hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [sum_Icc_one_eq_sum_range]
    have hterm : ∀ j ∈ Finset.range n, ((Real.sqrt (1 - (gcqNode n (j + 1)) ^ 2) : ℝ) : ℂ) /
          ((elemRate L (Real.pi / 4 * (gcqNode n (j + 1) + 1)) : ℝ) - I * t) =
        H (Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1)) := fun j hj ↦ by
      have hk : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
      have hang : Real.pi / (2 * (n : ℝ)) * (2 * ((j + 1 : ℕ) : ℝ) - 1) =
          Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1) := by push_cast; ring
      have hs_pos : 0 < s (Real.pi / (2 * (n : ℝ)) * (2 * (j : ℝ) + 1)) := by
        simpa only [s, gcqNode_def, hang] using sin_gcqAngle_pos hn hk
      rw [hH_of_pos _ hs_pos, sqrt_one_sub_gcqNode_sq hn hk, hang]; simp only [gcqNode_def, hang]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; field_simp [hn_pos.ne']
  have hint_eq :
      (2 * L / Real.pi : ℂ) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), ((elemRate L ψ : ℝ) - I * t)⁻¹ =
      ((L / 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, H θ := by
    let φ : ℝ → ℝ := fun θ ↦ Real.pi / 4 * (Real.cos θ + 1)
    let φ' : ℝ → ℝ := fun θ ↦ -(Real.pi / 4) * Real.sin θ
    have hφ_img : φ '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      ext ψ; simp only [Set.mem_image, Set.mem_Ioo, φ]; constructor
      · rintro ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩
        have h1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθπ.le⟩ hθ0
        have h2 := Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩ (right_mem_Icc.mpr Real.pi_pos.le) hθπ
        rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2; constructor <;> nlinarith [Real.pi_pos]
      · rintro ⟨hψ0, hψπ⟩; let y : ℝ := 4 * ψ / Real.pi - 1
        have hy1 : -1 < y := by
          dsimp only [y]; linarith [div_pos (by linarith : 0 < 4 * ψ) Real.pi_pos]
        have hy2 : y < 1 := by
          dsimp only [y]; rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith
        refine ⟨Real.arccos y, ⟨Real.arccos_pos.mpr hy2, Real.arccos_lt_pi.mpr hy1⟩, ?_⟩
        rw [Real.cos_arccos hy1.le hy2.le]; dsimp only [y]; field_simp [Real.pi_ne_zero]; ring
    have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivWithinAt φ (φ' θ) (Set.Ioo 0 Real.pi) θ := fun θ _ ↦
      (((Real.hasDerivAt_cos θ).add_const 1).const_mul (Real.pi / 4)).congr_deriv
        (by dsimp only [φ']; ring) |>.hasDerivWithinAt
    have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) Real.pi) := fun θ₁ hθ₁ θ₂ hθ₂ h ↦
      Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩
        (by dsimp only [φ] at h; nlinarith [Real.pi_pos])
    let g : ℝ → ℂ := fun ψ ↦ ((elemRate L ψ : ℝ) - I * t)⁻¹
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hφ_inj g
    rw [hφ_img] at hjac
    have hIoo_theta : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |φ' θ| • g (φ θ) =
        (Real.pi / 4 : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, H θ := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      obtain ⟨hφ0, hφ_hi⟩ : φ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
        hφ_img ▸ Set.mem_image_of_mem φ hθ
      dsimp only [φ] at hφ0 hφ_hi
      have hs_pos : 0 < s θ :=
        Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [hφ_hi, Real.pi_pos])
      have habs : |φ' θ| = Real.pi / 4 * Real.sin θ := by
        dsimp only [φ']
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos])
          (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)]; ring
      rw [habs, Complex.real_smul, hH_of_pos θ hs_pos]; dsimp only [g, φ]
      simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    rw [show (fun ψ : ℝ ↦ ((elemRate L ψ : ℝ) - I * t)⁻¹) = g from rfl,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, hjac, hIoo_theta, ← mul_assoc]
    congr 1; simp only [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
    congr 1; field_simp [Real.pi_ne_zero]; norm_num
  have hlim_sum : Tendsto (fun n : ℕ ↦ ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
        ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t))
      atTop (𝓝 ((2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2), ((elemRate L ψ : ℝ) - I * t)⁻¹)) := by
    rw [hint_eq]
    refine ((midpoint_riemann_sum_tendsto H hH_cont).const_mul ((L / 2 : ℝ) : ℂ)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hsum_eq n hn).symm
  simp_rw [gcqElementGainCHF_def, elementGainCHF_def]
  exact tendsto_const_nhds.sub (by simpa only [elemRate, Complex.ofReal_mul, Complex.ofReal_ofNat]
    using hlim_sum)

/-- For `[IsRISPhaseErrorChannel P L h g θ]` with `2 < L` and `0 ≤ ρ`, the `N`-th power of the
`n`-point Gauss–Chebyshev CHF converges to `charFun (P.map sqrtSNR) t` as `n → ∞`. -/
theorem tendsto_gcqSqrtSNRCHF_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 2 < L) {h g θ : Fin N → Ω → ℝ}
    [IsRISPhaseErrorChannel P L h g θ] (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N) atTop
      (𝓝 (MeasureTheory.charFun
        (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t)) := by
  rw [sqrtSNR_charFun_eq_pow_elementGainCHF hρ hL t]
  exact (tendsto_gcqElementGainCHF_atTop hL (Real.sqrt ρ * t)).pow N

/-! ### Gauss–Chebyshev BER approximation and convergence -/

/-- `n`-point Gauss–Chebyshev quadrature approximation to the average BPSK BER. -/
def gcqAvgBER (L ρ : ℝ) (N n : ℕ) : ℝ :=
  ((1 / (2 * Real.pi) : ℂ) *
    ∫ t : ℝ, chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N)).re

/-- Defining equation for `gcqAvgBER`. -/
theorem gcqAvgBER_def (L ρ : ℝ) (N n : ℕ) :
    gcqAvgBER L ρ N n = ((1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N)).re := (rfl)

private lemma gcq_integrand_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 2 < L) {CK : ℝ} (hCK_pos : 0 < CK)
    (hCK : ∀ t : ℝ, ‖chfBERKernel t‖ ≤ CK / (1 + |t|)) (t : ℝ) :
    ‖chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N)‖ ≤
      (CK * (Real.sqrt 2 * L * (1 + Real.pi / 2)) *
        ((Real.sqrt 2 * L * (1 + Real.pi / 2) / 2) ^ (N - 1)) / min 2 (Real.sqrt ρ)) *
        (1 + t ^ 2)⁻¹ := by
  let M : ℝ := Real.sqrt 2 * L * (1 + Real.pi / 2); let m : ℝ := min 2 (Real.sqrt ρ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hm_pos : 0 < m := lt_min zero_lt_two (Real.sqrt_pos.mpr hρ)
  have hgcq : ‖gcqElementGainCHF L n (Real.sqrt ρ * t)‖ ≤ M / (2 + Real.sqrt ρ * |t|) := by
    simpa only [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hρ)] using
      norm_gcqElementGainCHF_le hL hn (Real.sqrt ρ * t)
  have hpow : ‖(gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N‖ ≤
      (M / (2 + Real.sqrt ρ * |t|)) * (M / 2) ^ (N - 1) := by
    have hle_half : ‖gcqElementGainCHF L n (Real.sqrt ρ * t)‖ ≤ M / 2 :=
      hgcq.trans (div_le_div_of_nonneg_left hM_pos.le zero_lt_two
        (le_add_of_nonneg_right (by positivity)))
    rw [norm_pow]; conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    exact mul_le_mul hgcq (pow_le_pow_left₀ (norm_nonneg _) hle_half _)
      (by positivity) (by positivity)
  have hdiv_m : M / (2 + Real.sqrt ρ * |t|) ≤ M / (m * (1 + |t|)) :=
    div_le_div_of_nonneg_left hM_pos.le (by positivity)
      (by nlinarith [min_le_left 2 (Real.sqrt ρ), min_le_right 2 (Real.sqrt ρ), abs_nonneg t])
  have hring : (CK / (1 + |t|)) * ((M / (m * (1 + |t|))) * (M / 2) ^ (N - 1)) =
      (CK * M * (M / 2) ^ (N - 1) / m) * ((1 + |t|) ^ 2)⁻¹ := by
    have hm0 : m ≠ 0 := hm_pos.ne'; have h1t : 1 + |t| ≠ 0 := by positivity
    field_simp [hm0, h1t]
  rw [norm_mul, norm_star]
  refine (mul_le_mul (hCK t) (hpow.trans (mul_le_mul_of_nonneg_right hdiv_m (by positivity)))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [hring]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (by nlinarith [abs_nonneg t, sq_abs t])) (by positivity)

private lemma integrable_gcqMajorant (C' : ℝ) : Integrable (fun t : ℝ ↦ C' * (1 + t ^ 2)⁻¹) :=
  ((TauCeti.integrable_one_add_sq_rpow (s := 1) (by norm_num)).congr
    (Eventually.of_forall fun t ↦ by simp [Real.rpow_neg_one])).const_mul C'

private lemma measurable_gcqIntegrand (L ρ : ℝ) (N n : ℕ) :
    Measurable
      (fun t : ℝ ↦ chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N)) :=
  measurable_chfBERKernel.mul (continuous_star.measurable.comp
    (((measurable_gcqElementGainCHF L n).comp (measurable_const.mul measurable_id)).pow_const N))

/-- For `1 ≤ N`, `1 ≤ n`, `0 < ρ`, and `2 < L`, the integrand of `gcqAvgBER` is integrable. -/
theorem integrable_gcqAvgBER_integrand {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 2 < L) :
    Integrable (fun t : ℝ ↦
      chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N)) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := norm_chfBERKernel_le
  exact (integrable_gcqMajorant _).mono' (measurable_gcqIntegrand L ρ N n).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ gcq_integrand_bound hN hn hρ hL hCK_pos hCK t)

/-- As `n → ∞`, `gcqAvgBER L ρ N n` converges to `avgBER P ρ h g θ`. -/
theorem tendsto_gcqAvgBER_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 < L) {h g θ : Fin N → Ω → ℝ}
    [IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun n : ℕ ↦ gcqAvgBER L ρ N n) atTop (𝓝 (avgBER P ρ h g θ)) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := norm_chfBERKernel_le
  let C' : ℝ := CK * (Real.sqrt 2 * L * (1 + Real.pi / 2)) *
    ((Real.sqrt 2 * L * (1 + Real.pi / 2) / 2) ^ (N - 1)) / min 2 (Real.sqrt ρ)
  have hint_tend : Tendsto (fun n : ℕ ↦
      ∫ t : ℝ, chfBERKernel t * star ((gcqElementGainCHF L n (Real.sqrt ρ * t)) ^ N))
      atTop (𝓝 (∫ t : ℝ, chfBERKernel t * star ((elementGainCHF L (Real.sqrt ρ * t)) ^ N))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ C' * (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun n ↦ (measurable_gcqIntegrand L ρ N n).aestronglyMeasurable)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact Eventually.of_forall fun t ↦ gcq_integrand_bound hN hn hρ hL hCK_pos hCK t)
      (integrable_gcqMajorant C') (Eventually.of_forall fun t ↦
        ((tendsto_gcqElementGainCHF_atTop hL (Real.sqrt ρ * t)).pow N).star.const_mul _)
  have hber := avgBER_eq_charFun_integral hN hρ hL.le (P := P) (h := h) (g := g) (θ := θ)
  simp_rw [sqrtSNR_charFun_eq_pow_elementGainCHF hρ.le hL] at hber
  simpa only [Function.comp_def, Complex.ofReal_re, gcqAvgBER_def] using
    (Complex.continuous_re.tendsto (avgBER P ρ h g θ : ℂ)).comp (hber ▸ hint_tend.const_mul _)

/-! ### Source discrepancies in literal Eq. (16) and fixed-order relative error -/

/-- Literal printed Gauss–Chebyshev CHF expression with the `+ I * t` denominator sign and
summation starting at `k = 0`. -/
def literalEq16GCQ (L : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (L : ℂ) / (I * t + 2) -
    ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range (n + 1),
        ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
          (I * t + (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
            (Real.sin (Real.pi / 4 * (gcqNode n k + 1))) ^ 2) : ℝ))

/-- Defining equation for `literalEq16GCQ`. -/
theorem literalEq16GCQ_def (L : ℝ) (n : ℕ) (t : ℝ) :
    literalEq16GCQ L n t =
      (L : ℂ) / (I * t + 2) -
        ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (n + 1),
            ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
              (I * t + (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
                (Real.sin (Real.pi / 4 * (gcqNode n k + 1))) ^ 2) : ℝ)) := (rfl)

private lemma star_literalEq16GCQ_eq (L : ℝ) (n : ℕ) (t : ℝ) :
    star (literalEq16GCQ L n t) =
      gcqElementGainCHF L n t -
        ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (1 - (gcqNode n 0) ^ 2) : ℝ) : ℂ) /
            ((elemRate L (Real.pi / 4 * (gcqNode n 0 + 1)) : ℝ) - I * t)) := by
  let summand : ℕ → ℂ := fun k ↦ ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
    ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)
  have hstar : star (literalEq16GCQ L n t) = (L : ℂ) / (2 - I * t) -
      ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Finset.range (n + 1), summand k := by
    rw [literalEq16GCQ_def, Complex.star_def, map_sub, map_div₀, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, map_sum]
    congr 1
    · simp [add_comm, sub_eq_add_neg, neg_mul, map_ofNat]
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [summand, elemRate, add_comm, sub_eq_add_neg, neg_mul, map_ofNat]
  rw [hstar, Finset.sum_range_succ', ← sum_Icc_one_eq_sum_range, mul_add, gcqElementGainCHF_def]
  dsimp only [summand, elemRate]; ring

/-- At `t = 0`, `star (literalEq16GCQ L n 0)` strictly differs from `gcqElementGainCHF L n 0` for
every `2 < L` and `1 ≤ n` due to the extra `k = 0` summand. -/
theorem star_literalEq16GCQ_zero_ne {L : ℝ} (hL : 2 < L) {n : ℕ} (hn : 1 ≤ n) :
    star (literalEq16GCQ L n 0) ≠ gcqElementGainCHF L n 0 := by
  rw [star_literalEq16GCQ_eq]; intro heq
  have hk1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hα := gcqAngle_mem_Ioo hn hk1
  have hsqrt_pos : 0 < Real.sqrt (1 - (gcqNode n 0) ^ 2) := by
    rw [gcqNode_zero_eq_one, sqrt_one_sub_gcqNode_sq hn hk1]
    exact Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hden_pos : 0 < elemRate L (Real.pi / 4 * (gcqNode n 0 + 1)) := by
    linarith [two_le_elemRate L (Real.pi / 4 * (gcqNode n 0 + 1))]
  have hre := congrArg Complex.re (sub_eq_self.mp heq)
  simp only [ofReal_zero, mul_zero, sub_zero, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ofReal_re, zero_re] at hre
  have hLpos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith [show 0 < L * Real.pi / (2 * (n : ℝ)) *
      (Real.sqrt (1 - (gcqNode n 0) ^ 2) / elemRate L (Real.pi / 4 * (gcqNode n 0 + 1))) by
    positivity]

/-- As `n → ∞`, `literalEq16GCQ L n t` converges to `star (elementGainCHF L t)` (since the `k = 0`
summand vanishes as `O(n⁻²)` while the `+ I * t` sign conjugates the limit). -/
theorem tendsto_literalEq16GCQ_atTop {L : ℝ} (hL : 2 < L) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ literalEq16GCQ L n t) atTop (𝓝 (star (elementGainCHF L t))) := by
  have hLpos : 0 < L := by linarith
  have hk0_tend : Tendsto (fun n : ℕ ↦ ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      (((Real.sqrt (1 - (gcqNode n 0) ^ 2) : ℝ) : ℂ) /
        ((elemRate L (Real.pi / 4 * (gcqNode n 0 + 1)) : ℝ) - I * t))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (L * Real.pi * Real.sqrt 2 / 4))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden : ‖((elemRate L (Real.pi / 4 * (gcqNode n 0 + 1)) : ℂ) - I * t)⁻¹‖ ≤
        Real.sqrt 2 / 2 :=
      (inv_norm_sub_I_mul_le (two_le_elemRate _ _) t).trans (div_le_div_of_nonneg_left
        (Real.sqrt_nonneg 2) zero_lt_two (le_add_of_nonneg_right (abs_nonneg t)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div,
      div_eq_mul_inv (‖((Real.sqrt _ : ℝ) : ℂ)‖), ← norm_inv]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (norm_sqrt_one_sub_sq_le _) hden
      (norm_nonneg _) zero_le_one) (by positivity)).trans_eq (by field_simp [hn_pos.ne']; ring)
  simpa only [star_star] using (show Tendsto (fun n : ℕ ↦ star (literalEq16GCQ L n t)) atTop
      (𝓝 (elementGainCHF L t)) by
    simpa only [sub_zero, ← star_literalEq16GCQ_eq] using
      (tendsto_gcqElementGainCHF_atTop hL t).sub hk0_tend).star

/-- For `2 < L` and `0 < t`, `star (elementGainCHF L t) ≠ elementGainCHF L t`. -/
theorem literalEq16GCQ_limit_ne_elementGainCHF {L : ℝ} (hL : 2 < L) {t : ℝ} (ht : 0 < t) :
    star (elementGainCHF L t) ≠ elementGainCHF L t := by
  intro heq; have him := congrArg Complex.im heq
  rw [Complex.star_def, Complex.conj_im] at him; linarith [im_elementGainCHF_pos hL ht]

/-- Leading $O(t^{-1})$ cancellation `(-I * t) * elementGainCHF L t → 0` as `t → +∞`. -/
theorem tendsto_neg_I_mul_elementGainCHF_atTop (L : ℝ) :
    Tendsto (fun t : ℝ ↦ (-I * t) * elementGainCHF L t) atTop (𝓝 0) := by
  have hconst : ((Real.pi / 2 : ℝ) : ℂ) = ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℂ) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have hint : Tendsto (fun t : ℝ ↦
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (-I * t) / ((elemRate L ψ : ℝ) - I * t))
      atTop (𝓝 ((Real.pi / 2 : ℝ) : ℂ)) := hconst ▸
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ (by fun_prop : Measurable fun ψ : ℝ ↦
        (-I * t) / ((elemRate L ψ : ℝ) - I * t)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun ψ _ ↦ by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_sub_I_mul (elemRate L ψ) t]
        exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le
          (by nlinarith [sq_nonneg (elemRate L ψ), sq_abs t])) (Real.sqrt_nonneg _))
      intervalIntegrable_const (Eventually.of_forall fun ψ _ ↦
        tendsto_neg_I_mul_div_sub _ (by linarith [two_le_elemRate L ψ]))
  have h2 : Tendsto (fun t : ℝ ↦ (-I * t) * ((2 * L / Real.pi : ℂ) *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), ((elemRate L ψ : ℝ) - I * t)⁻¹)) atTop (𝓝 (L : ℂ)) := by
    have heq : (fun t : ℝ ↦ (-I * t) * ((2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2), ((elemRate L ψ : ℝ) - I * t)⁻¹)) =
        fun t : ℝ ↦ (2 * L / Real.pi : ℂ) * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (-I * t) / ((elemRate L ψ : ℝ) - I * t) := by
      ext t; rw [← mul_assoc, mul_comm (-I * (t : ℂ)) _, mul_assoc,
        ← intervalIntegral.integral_const_mul]; rfl
    rw [heq]; conv_rhs => rw [show (L : ℂ) = (2 * L / Real.pi : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) by
      (push_cast; field_simp [Real.pi_ne_zero])]
    exact hint.const_mul _
  have heq_main : (fun t : ℝ ↦ (-I * t) * elementGainCHF L t) =
      fun t : ℝ ↦ (-I * t) * ((L : ℂ) / (2 - I * t)) - (-I * t) * ((2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2), ((elemRate L ψ : ℝ) - I * t)⁻¹) := by
    ext t; rw [elementGainCHF_def, mul_sub]; simp only [elemRate, ofReal_mul, ofReal_ofNat]
  rw [heq_main]; simpa only [sub_self] using (tendsto_neg_I_mul_lead L).sub h2

private lemma sum_sqrt_one_sub_gcqNode_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Real.sqrt (1 - (gcqNode n k) ^ 2) =
      (Real.sin (Real.pi / (2 * (n : ℝ))))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; let α : ℝ := Real.pi / (2 * (n : ℝ))
  have hsin_eq : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (1 - (gcqNode n k) ^ 2) =
      ∑ j ∈ Finset.range n, Real.sin ((2 * (j : ℝ) + 1) * α) := by
    rw [sum_Icc_one_eq_sum_range]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sqrt_one_sub_gcqNode_sq hn (Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩)]
    congr 1; dsimp only [α]; push_cast; ring
  have htele : 2 * Real.sin α * ∑ j ∈ Finset.range n, Real.sin ((2 * (j : ℝ) + 1) * α) = 2 := by
    rw [Finset.mul_sum]
    have hdiff : ∀ j : ℕ, 2 * Real.sin α * Real.sin ((2 * (j : ℝ) + 1) * α) =
        Real.cos (2 * (j : ℝ) * α) - Real.cos (2 * ((j + 1 : ℕ) : ℝ) * α) := fun j ↦ by
      rw [← show (2 * (j : ℝ) + 1) * α - α = 2 * (j : ℝ) * α by ring,
        ← show (2 * (j : ℝ) + 1) * α + α = 2 * ((j + 1 : ℕ) : ℝ) * α by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
    simp_rw [hdiff, Finset.sum_range_sub' (fun j : ℕ ↦ Real.cos (2 * (j : ℝ) * α)) n]
    have h2nα : 2 * (n : ℝ) * α = Real.pi := by dsimp only [α]; field_simp [hn_pos.ne']
    simp [h2nα]; norm_num
  rw [hsin_eq]; exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Nonzero leading coefficient of `(-I * t) * gcqElementGainCHF L n t` as `t → +∞`. -/
theorem tendsto_neg_I_mul_gcqElementGainCHF_atTop (L : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ (-I * t) * gcqElementGainCHF L n t) atTop
      (𝓝 ((L * (1 - (Real.pi / (2 * (n : ℝ))) /
        Real.sin (Real.pi / (2 * (n : ℝ)))) : ℝ) : ℂ)) := by
  let α : ℝ := Real.pi / (2 * (n : ℝ))
  have hsum_tend : Tendsto (fun t : ℝ ↦
      ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) *
        ((-I * t) / ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)))
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ))) :=
    tendsto_finset_sum' _ _ _ fun k _ ↦ by
      simpa only [mul_one] using (tendsto_neg_I_mul_div_sub _
        (by linarith [two_le_elemRate L (Real.pi / 4 * (gcqNode n k + 1))])).const_mul _
  have hlim_sum_C : ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) =
      ((L * (α / Real.sin α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, sum_sqrt_one_sub_gcqNode_sq hn]
    congr 1; dsimp only [α]; ring
  have h2 : Tendsto (fun t : ℝ ↦ (-I * t) * (((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
        ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)))
      atTop (𝓝 ((L * (α / Real.sin α) : ℝ) : ℂ)) := by
    have heq : (fun t : ℝ ↦ (-I * t) * (((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
          ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t))) =
        fun t : ℝ ↦ ((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) *
            ((-I * t) / ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)) := by
      ext t; rw [← mul_assoc, mul_comm (-I * (t : ℂ)) _, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [heq, ← hlim_sum_C]; exact hsum_tend.const_mul _
  have hlim : (L : ℂ) - ((L * (α / Real.sin α) : ℝ) : ℂ) =
      ((L * (1 - (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]; congr 1; dsimp only [α]; ring
  have heq_main : (fun t : ℝ ↦ (-I * t) * gcqElementGainCHF L n t) =
      fun t : ℝ ↦ (-I * t) * ((L : ℂ) / (2 - I * t)) -
        (-I * t) * (((L * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 n, ((Real.sqrt (1 - (gcqNode n k) ^ 2) : ℝ) : ℂ) /
            ((elemRate L (Real.pi / 4 * (gcqNode n k + 1)) : ℝ) - I * t)) := by
    ext t; rw [gcqElementGainCHF_def, mul_sub]; rfl
  rw [heq_main, ← hlim]; exact (tendsto_neg_I_mul_lead L).sub h2

/-- For every fixed `1 ≤ n` and `2 < L`, the relative error between `gcqElementGainCHF L n t` and
`elementGainCHF L t` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_gcq_relError_atTop {L : ℝ} (hL : 2 < L) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ ‖gcqElementGainCHF L n t - elementGainCHF L t‖ / ‖elementGainCHF L t‖)
      atTop atTop := by
  have hα_pos : 0 < Real.pi / (2 * (n : ℝ)) := div_pos Real.pi_pos (by positivity)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) := Real.sin_pos_of_pos_of_lt_pi hα_pos
    (by rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos, show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])
  let c₀ : ℝ := L * (1 - (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ))))
  have hc₀_neg : c₀ < 0 := mul_neg_of_pos_of_neg (by linarith)
    (by linarith [(one_lt_div hsin_pos).mpr (Real.sin_lt hα_pos)])
  have hnum_tend : Tendsto
      (fun t : ℝ ↦ ‖(-I * t) * gcqElementGainCHF L n t - (-I * t) * elementGainCHF L t‖)
      atTop (𝓝 ‖(c₀ : ℂ)‖) := by
    simpa only [sub_zero] using ((tendsto_neg_I_mul_gcqElementGainCHF_atTop L hn).sub
      (tendsto_neg_I_mul_elementGainCHF_atTop L)).norm
  have hden_tend : Tendsto (fun t : ℝ ↦ ‖(-I * t) * elementGainCHF L t‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [norm_zero] using (tendsto_neg_I_mul_elementGainCHF_atTop L).norm) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Set.mem_Ioi, norm_mul (-I * (t : ℂ)), norm_mul (-I) (t : ℂ), norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_pos ht (norm_pos_iff.mpr (elementGainCHF_ne_zero hL t))
  refine (hnum_tend.pos_mul_atTop (norm_pos_iff.mpr (ofReal_ne_zero.mpr hc₀_neg.ne))
    (tendsto_inv_nhdsGT_zero.comp hden_tend)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have hIt : ‖-I * (t : ℂ)‖ ≠ 0 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact ht.ne'
  dsimp only [Function.comp_def]
  rw [← mul_sub, norm_mul (-I * (t : ℂ)) (_ - _), norm_mul (-I * (t : ℂ)) (elementGainCHF L t),
    ← div_eq_mul_inv, mul_div_mul_left _ _ hIt]

end Papers.arxiv_2101_03162
