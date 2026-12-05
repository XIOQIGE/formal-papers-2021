module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2111_01060.Defs

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Shearer

/-!
# Preliminary Entropy, Fourier, and Good-Query Lemmas

This module formalizes the entropy, Boolean Fourier, and information-theoretic good-query bounds
from Section 2 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for
Locally Decodable and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under
standard Lean axioms:

1. **Binary Entropy Quadratic Upper Bound**:
   $\mathcal{H}(1/2 + x) \le 1 - \frac{2 (\ln 2)^2}{3} x^2$ for $x \in (0, 1/2)$ (derived from the
   sharper Pinsker-type bound $\mathcal{H}(1/2 + x) \le 1 - \frac{2}{\ln 2} x^2$).
2. **Boolean Fourier Decoding Bound**: If every subset $S \subseteq Q$ ($|Q| = q$) has parity
   correlation strictly less than $\varepsilon / 2^q$ with a Boolean target $f$, then every
   combiner $g : \{0, 1\}^Q \to \{0, 1\}$ predicts $f$ with probability strictly less than
   $(1 + \varepsilon) / 2$.
3. **Good Query Tuples $\mathsf{Good}_i$ and Heavy Message Sets $H_Q$**: Information-theoretic
   upper bound $|H_Q| \le \frac{q}{1 - \mathcal{H}(1/2 + \varepsilon / 4)}$ via mutual information,
   conditional entropy subadditivity, and binary Fano's inequality.

## Main declarations

* `Papers.arxiv_2111_01060.binEntropy2_half_add_le`: Quadratic upper bound on `binEntropy2`.
* `Papers.arxiv_2111_01060.boolCorr`, `Papers.arxiv_2111_01060.fourier_decoding_bound_pmf`,
  `Papers.arxiv_2111_01060.fourier_decoding_bound`: Boolean correlation and Fourier decoding
  upper bound.
* `Papers.arxiv_2111_01060.augmentWord`, `Papers.arxiv_2111_01060.goodSet`,
  `Papers.arxiv_2111_01060.heavyBitSet`, `Papers.arxiv_2111_01060.card_heavyBitSet_le`:
  Augmented codewords, good $q$-query sets $\mathsf{Good}_i$, and the bound on $|H_Q|$.

## Source correspondence

* Proposition 1 (`\label{prop:entropy-estimate}`, `prelim.tex:18-20`) ↔
  `binEntropy2_half_add_le`, `binEntropy2_half_add_le_inv_log`.
* Correlation & Proposition 2 (`\label{prop:Fourier}`, `prelim.tex:25-58`) ↔
  `boolCorr`, `boolCorr_eq_abs_two_mul_prob_sub_one`, `fourier_decoding_bound`,
  `fourier_decoding_bound_pmf`.
* Definition 5 (`\label{def:good-set}`, `prelim.tex:67-77`) ↔ `goodSet`, `stdGoodSet`,
  `heavyBitSet`, `stdHeavyBitSet`.
* Proposition 3 (`\label{prop:info-theory}`, `prelim.tex:79-95`) ↔ `card_heavyBitSet_le`,
  `card_stdHeavyBitSet_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Binary entropy monotonicity and quadratic upper bound -/

/-- `Real.binEntropy` is monotone nondecreasing on `[0, 1 / 2]`. -/
theorem binEntropy_monoOn_Icc : MonotoneOn Real.binEntropy (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    Real.binEntropy_continuous.continuousOn
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [interior_Icc] at hp
    exact (Real.differentiableAt_binEntropy hp.1.ne' (by linarith [hp.2])).differentiableWithinAt
  · rw [interior_Icc] at hp
    rw [Real.deriv_binEntropy, sub_nonneg]
    exact Real.log_le_log hp.1 (by linarith [hp.2])

/-- Natural-log binary entropy quadratic upper bound: for `|x| ≤ 1 / 2`,
`Real.binEntropy (1 / 2 + x) ≤ Real.log 2 - 2 * x ^ 2`. -/
theorem binEntropy_half_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.binEntropy (1 / 2 + x) ≤ Real.log 2 - 2 * x ^ 2 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Real.binEntropy (1 / 2 + t) ≤ Real.log 2 - 2 * t ^ 2 by
    rcases le_total 0 x with hx0 | hx0
    · exact hnonneg x hx0 (abs_le.mp hx).2
    · have h1 : Real.binEntropy (1 / 2 + x) = Real.binEntropy (1 / 2 + (-x)) := by
        rw [← Real.binEntropy_one_sub]
        ring_nf
      rw [h1]
      simpa using hnonneg (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
  intro t ht0 ht1
  let h (s : ℝ) : ℝ := Real.log (1 / 2 + s) - Real.log (1 / 2 - s) - 4 * s
  have hh_deriv : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
      HasDerivAt h (4 * s ^ 2 / ((1 / 2 + s) * (1 / 2 - s))) s := by
    intro s hs
    rw [Set.mem_Ico] at hs
    have hp1 : 0 < 1 / 2 + s := by linarith
    have hp2 : 0 < 1 / 2 - s := by linarith
    have hd1 : HasDerivAt (fun u ↦ Real.log (1 / 2 + u)) ((1 / 2 + s)⁻¹) s :=
      (((hasDerivAt_id s).const_add (1 / 2 : ℝ)).log hp1.ne').congr_deriv (by dsimp only [id]; ring)
    have hd2 : HasDerivAt (fun u ↦ Real.log (1 / 2 - u)) (-((1 / 2 - s)⁻¹)) s :=
      (((hasDerivAt_id s).const_sub (1 / 2 : ℝ)).log hp2.ne').congr_deriv (by dsimp only [id]; ring)
    have hd3 : HasDerivAt (fun u ↦ 4 * u) 4 s :=
      ((hasDerivAt_id s).const_mul (4 : ℝ)).congr_deriv (by ring)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hne1 : 1 / 2 + s ≠ 0 := hp1.ne'
    have hne2 : 1 / 2 - s ≠ 0 := hp2.ne'
    have hne1' : 1 + 2 * s ≠ 0 := by linarith
    have hne2' : 1 - 2 * s ≠ 0 := by linarith
    calc
      (1 / 2 + s)⁻¹ - -((1 / 2 - s)⁻¹) - 4
        = (1 / (1 / 2 + s)) + (1 / (1 / 2 - s)) - 4 := by ring
      _ = 4 * s ^ 2 / ((1 / 2 + s) * (1 / 2 - s)) := by
        field_simp [hne1, hne2, hne1', hne2']
        ring
  have hh_mono : MonotoneOn h (Set.Ico 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2))
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' : s ∈ Set.Ico (0 : ℝ) (1 / 2) := interior_subset hs
    rw [(hh_deriv s hs').deriv]
    rw [Set.mem_Ico] at hs'
    have hp1 : 0 < 1 / 2 + s := by linarith
    have hp2 : 0 < 1 / 2 - s := by linarith
    positivity
  have hh0 : h 0 = 0 := by simp [h]
  let g (s : ℝ) : ℝ := Real.log 2 - 2 * s ^ 2 - Real.binEntropy (1 / 2 + s)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    dsimp only [g]
    have hc : Continuous g := by
      have := Real.binEntropy_continuous
      fun_prop
    exact hc.continuousOn
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (h s) s := by
    intro s hs
    rw [Set.mem_Ioo] at hs
    have hd_quad : HasDerivAt (fun u ↦ Real.log 2 - 2 * u ^ 2) (-4 * s) s := by
      have hsq : HasDerivAt (fun u ↦ 2 * u ^ 2) (2 * ((2 : ℝ) * s ^ 1)) s :=
        (hasDerivAt_pow 2 s).const_mul 2
      exact ((hasDerivAt_const s (Real.log 2)).sub hsq).congr_deriv (by ring)
    have hp0 : 1 / 2 + s ≠ 0 := by linarith
    have hp1 : 1 / 2 + s ≠ 1 := by linarith
    have hd_ent : HasDerivAt (fun u ↦ Real.binEntropy (1 / 2 + u))
        (Real.log (1 / 2 - s) - Real.log (1 / 2 + s)) s := by
      have hdiff := (Real.differentiableAt_binEntropy hp0 hp1).hasDerivAt
      rw [Real.deriv_binEntropy] at hdiff
      have hin : HasDerivAt (fun u ↦ (1 / 2 : ℝ) + u) 1 s :=
        (hasDerivAt_id s).const_add (1 / 2 : ℝ)
      refine (hdiff.comp s hin).congr_deriv ?_
      have hsub_eq : 1 - (1 / 2 + s) = 1 / 2 - s := by ring
      rw [hsub_eq, mul_one]
    exact (hd_quad.sub hd_ent).congr_deriv (by dsimp only [h]; ring)
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hg_deriv s hs).deriv, ← hh0]
      exact hh_mono ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [add_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    ring
  have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Sharper base-2 binary entropy upper bound: for `|x| ≤ 1 / 2`,
`binEntropy2 (1 / 2 + x) ≤ 1 - 2 / Real.log 2 * x ^ 2`. -/
theorem binEntropy2_half_add_le_inv_log {x : ℝ} (hx : |x| ≤ 1 / 2) :
    binEntropy2 (1 / 2 + x) ≤ 1 - 2 / Real.log 2 * x ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropy2_def, div_le_iff₀ hlog]
  have h := binEntropy_half_add_le hx
  calc
    Real.binEntropy (1 / 2 + x) ≤ Real.log 2 - 2 * x ^ 2 := h
    _ = (1 - 2 / Real.log 2 * x ^ 2) * Real.log 2 := by
        field_simp [hlog.ne']

/-- Base-2 binary entropy quadratic upper bound for `|x| ≤ 1 / 2`:
`binEntropy2 (1 / 2 + x) ≤ 1 - (2 * (Real.log 2) ^ 2 / 3) * x ^ 2`. -/
theorem binEntropy2_half_add_le_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    binEntropy2 (1 / 2 + x) ≤ 1 - 2 * (Real.log 2) ^ 2 / 3 * x ^ 2 := by
  have h1 := binEntropy2_half_add_le_inv_log hx
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le_one : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsq_le : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
  have hcube : (Real.log 2) ^ 3 ≤ 3 := by
    calc
      (Real.log 2) ^ 3 = (Real.log 2) ^ 2 * Real.log 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul hsq_le hlog_le_one hlog_pos.le zero_le_one
      _ ≤ 3 := by norm_num
  have hcoeff : 2 * (Real.log 2) ^ 2 / 3 ≤ 2 / Real.log 2 := by
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    linarith
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Base-2 binary entropy quadratic upper bound for `x ∈ (0, 1 / 2)`. -/
theorem binEntropy2_half_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    binEntropy2 (1 / 2 + x) ≤ 1 - 2 * (Real.log 2) ^ 2 / 3 * x ^ 2 :=
  binEntropy2_half_add_le_of_abs_le (abs_le.mpr ⟨by linarith, hx1.le⟩)

/-- Lower bound on `1 - binEntropy2 (1 / 2 + x)` for `|x| ≤ 1 / 2`. -/
theorem one_sub_binEntropy2_half_add_ge {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * (Real.log 2) ^ 2 / 3 * x ^ 2 ≤ 1 - binEntropy2 (1 / 2 + x) := by
  linarith [binEntropy2_half_add_le_of_abs_le hx]

theorem one_sub_binEntropy2_half_add_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < 1 - binEntropy2 (1 / 2 + x) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge := one_sub_binEntropy2_half_add_ge (abs_le.mpr ⟨by linarith, hx1⟩)
  have hpos : 0 < 2 * (Real.log 2) ^ 2 / 3 * x ^ 2 := by positivity
  linarith

/-! ### Boolean correlation and Fourier decoding bound -/

/-- Real `±1` sign of a Boolean value (`false ↦ 1`, `true ↦ -1`), reusing
`Cslib.BitString.signVal`. -/
abbrev boolSign (b : Bool) : ℝ :=
  Cslib.BitString.signVal b

theorem boolSign_false : boolSign false = 1 :=
  Cslib.BitString.signVal_false

theorem boolSign_true : boolSign true = -1 :=
  Cslib.BitString.signVal_true

theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b :=
  Cslib.BitString.signVal_not b

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 :=
  Cslib.BitString.abs_signVal b

/-- Correlation `|𝔼_{x ∈ {0,1}^n} [(-1)^{f(x)} (-1)^{g(x)}]|` between two Boolean functions. -/
noncomputable def boolCorr {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  |((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, boolSign (f x) * boolSign (g x)|

theorem boolSign_mul_boolSign_eq (a b : Bool) :
    boolSign a * boolSign b = if a = b then 1 else -1 :=
  Cslib.BitString.signVal_mul_signVal a b

theorem boolCorr_eq_abs_two_mul_prob_sub_one {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    boolCorr f g =
      |2 * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, if f x = g x then 1 else 0) - 1| := by
  dsimp only [boolCorr]
  congr 1
  simp_rw [boolSign_mul_boolSign_eq]
  have hterm : ∀ x : Fin n → Bool,
      (if f x = g x then (1 : ℝ) else -1) = 2 * (if f x = g x then (1 : ℝ) else 0) - 1 := by
    intro x
    split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one]
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]

/-- General Fourier decoding upper bound over an arbitrary finite probability space `μ : PMF Ω`:
if every subset `S ⊆ Q` (`Q.card = q`) has parity correlation strictly less than `ε / 2^q` with `f`,
then every `q`-bit combiner `g : (Q → Bool) → Bool` agrees with `f` with probability strictly less
than `(1 + ε) / 2`. -/
theorem fourier_decoding_bound_pmf {Ω : Type*} [Fintype Ω] {M q : ℕ} (μ : PMF Ω)
    (f : Ω → Bool) (Y : Ω → (Fin M → Bool)) (Q : Finset (Fin M)) (hQ : Q.card = q)
    {ε : ℝ}
    (hcorr : ∀ S ⊆ Q,
      |∑ ω : Ω, (μ ω).toReal * (boolSign (f ω) * ∏ j ∈ S, boolSign (Y ω j))| < ε / (2 : ℝ) ^ q)
    (g : (Q → Bool) → Bool) :
    (∑ ω : Ω, if g (fun j ↦ Y ω j.1) = f ω then (μ ω).toReal else 0) < (1 + ε) / 2 := by
  let G : (Q → Bool) → ℝ := fun u ↦ Cslib.BitString.signVal (g u)
  let emb : Q ↪ Fin M := ⟨Subtype.val, Subtype.val_injective⟩
  have hg_eval : ∀ ω : Ω,
      boolSign (g (fun j ↦ Y ω j.1)) =
        ∑ T : Finset Q,
          Cslib.BitString.fourierCoeff G T *
            Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1) :=
    fun ω ↦ (Cslib.BitString.sum_fourierCoeff_mul_chi G (fun j : Q ↦ Y ω j.1)).symm
  have hchi_map : ∀ (T : Finset Q) (ω : Ω),
      Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1) =
        ∏ j ∈ T.map emb, boolSign (Y ω j) := fun T ω ↦ by
    rw [Cslib.BitString.chi_eq_prod_signVal, Finset.prod_map]
    rfl
  have hexp_lt : |∑ ω : Ω, (μ ω).toReal *
      (boolSign (g (fun j ↦ Y ω j.1)) * boolSign (f ω))| < ε := by
    have hrew : (∑ ω : Ω, (μ ω).toReal *
        (boolSign (g (fun j ↦ Y ω j.1)) * boolSign (f ω))) =
        ∑ T : Finset Q, Cslib.BitString.fourierCoeff G T *
          ∑ ω : Ω, (μ ω).toReal *
            (boolSign (f ω) * Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1)) := by
      simp_rw [hg_eval, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦
        Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hrew]
    calc
      |∑ T : Finset Q, Cslib.BitString.fourierCoeff G T *
          ∑ ω : Ω, (μ ω).toReal *
            (boolSign (f ω) * Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1))|
        ≤ ∑ T : Finset Q, |Cslib.BitString.fourierCoeff G T| *
            |∑ ω : Ω, (μ ω).toReal *
              (boolSign (f ω) * Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ T : Finset Q,
            |∑ ω : Ω, (μ ω).toReal *
              (boolSign (f ω) * Cslib.BitString.chi ℝ T (fun j : Q ↦ Y ω j.1))| := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          exact mul_le_of_le_one_left (abs_nonneg _)
            (Cslib.BitString.abs_fourierCoeff_signVal_le_one g T)
      _ < ∑ _T : Finset Q, (ε / (2 : ℝ) ^ q) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun T _ ↦ ?_
          simp_rw [hchi_map T]
          refine hcorr (T.map emb) ?_
          intro j hj
          rcases Finset.mem_map.mp hj with ⟨r, _, rfl⟩
          exact r.2
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe, hQ,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : ((2 : ℝ) ^ q) ≠ 0 := by positivity
          field_simp [hpow]
  have hsum_mu : (∑ ω : Ω, (μ ω).toReal) = 1 := Cslib.Probability.PMF.sum_toReal μ
  let p_succ : ℝ := ∑ ω : Ω, if g (fun j ↦ Y ω j.1) = f ω then (μ ω).toReal else 0
  have hrel : (∑ ω : Ω, (μ ω).toReal *
      (boolSign (g (fun j ↦ Y ω j.1)) * boolSign (f ω))) = 2 * p_succ - 1 := by
    simp_rw [boolSign_mul_boolSign_eq]
    have hterm : ∀ ω : Ω,
        (μ ω).toReal * (if g (fun j ↦ Y ω j.1) = f ω then (1 : ℝ) else -1) =
          2 * (if g (fun j ↦ Y ω j.1) = f ω then (μ ω).toReal else 0) - (μ ω).toReal := by
      intro ω
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_mu]
  rw [hrel] at hexp_lt
  linarith [(abs_lt.mp hexp_lt).2]

/-- Boolean Fourier decoding bound under uniform `x ∈ {0, 1}^n`: if every subset `S ⊆ Q`
(`Q.card = q`) satisfies `|𝔼_x [(-1)^{f(x)} ∏_{j ∈ S} (-1)^{C(x)_j}]| < ε / 2^q`, then every
`g : (Q → Bool) → Bool` satisfies `Pr_x[g(C(x)|_Q) = f(x)] < (1 + ε) / 2`. -/
theorem fourier_decoding_bound {n M q : ℕ} (f : (Fin n → Bool) → Bool)
    (C : (Fin n → Bool) → (Fin M → Bool)) (Q : Finset (Fin M)) (hQ : Q.card = q) {ε : ℝ}
    (hcorr : ∀ S ⊆ Q,
      |((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        boolSign (f x) * ∏ j ∈ S, boolSign (C x j)| < ε / (2 : ℝ) ^ q)
    (g : (Q → Bool) → Bool) :
    ((2 : ℝ) ^ n)⁻¹ *
      (∑ x : Fin n → Bool, if g (fun j ↦ C x j.1) = f x then 1 else 0) < (1 + ε) / 2 := by
  let μ : PMF (Fin n → Bool) := uniformFintype (Fin n → Bool)
  have hμ : ∀ x : Fin n → Bool, (μ x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    simp [μ, Fintype.card_fin, Fintype.card_bool]
  have h := fourier_decoding_bound_pmf μ f C Q hQ (ε := ε) (fun S hSQ ↦ by
    simpa [hμ, ← Finset.mul_sum] using hcorr S hSQ) g
  have hLHS : (∑ x : Fin n → Bool, if g (fun j ↦ C x j.1) = f x then (μ x).toReal else 0) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, if g (fun j ↦ C x j.1) = f x then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hμ x]
    split_ifs <;> ring
  rwa [hLHS] at h

/-! ### Augmented codewords, good query sets $\mathsf{Good}_i$, and upper bound on $|H_Q|$ -/

/-- Augment a word `y : Fin m → α` to length `2 * m` by appending `pad : Fin m → α`. -/
def augmentWord {m : ℕ} {α : Type*} (y pad : Fin m → α) : Fin (2 * m) → α :=
  fun j ↦ if h : j.1 < m then y ⟨j.1, h⟩ else pad ⟨j.1 - m, by omega⟩

@[simp]
theorem augmentWord_left {m : ℕ} {α : Type*} (y pad : Fin m → α) {j : Fin (2 * m)}
    (hj : j.1 < m) :
    augmentWord y pad j = y ⟨j.1, hj⟩ := by
  simp [augmentWord, hj]

@[simp]
theorem augmentWord_right {m : ℕ} {α : Type*} (y pad : Fin m → α) {j : Fin (2 * m)}
    (hj : m ≤ j.1) :
    augmentWord y pad j = pad ⟨j.1 - m, by omega⟩ := by
  have hnot : ¬ j.1 < m := by omega
  simp [augmentWord, hnot]

/-- Joint distribution of a uniformly random message `x ∈ {0, 1}^n` and an independent padding
sample `pad ~ padDist`. -/
noncomputable def msgPadPMF (n : ℕ) {Pad : Type*} (padDist : PMF Pad) :
    PMF ((Fin n → Bool) × Pad) :=
  (uniformFintype (Fin n → Bool)).bind fun x ↦ padDist.map fun pad ↦ (x, pad)

theorem msgPadPMF_toReal (n : ℕ) {Pad : Type*} (padDist : PMF Pad)
    (x : Fin n → Bool) (pad : Pad) :
    (msgPadPMF n padDist (x, pad)).toReal = ((2 : ℝ) ^ n)⁻¹ * (padDist pad).toReal := by
  dsimp only [msgPadPMF]
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x' _ ↦
    ENNReal.mul_ne_top ((uniformFintype _).apply_ne_top x') ((padDist.map _).apply_ne_top _))]
  have hsingle : ∀ x' : Fin n → Bool, x' ≠ x →
      ((uniformFintype (Fin n → Bool) x') *
        (padDist.map (fun p ↦ (x', p)) (x, pad))).toReal = 0 := by
    intro x' hne
    have h0 : padDist.map (fun p ↦ (x', p)) (x, pad) = 0 := by
      rw [PMF.map_apply]
      simp [hne.symm]
    simp [h0]
  rw [Finset.sum_eq_single x (fun x' _ hne ↦ hsingle x' hne)
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ x))), ENNReal.toReal_mul]
  congr 1
  · simp [Fintype.card_fin, Fintype.card_bool]
  · classical
    rw [PMF.map_apply]
    congr 1
    refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq pad padDist)
    by_cases h : pad = a
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Predicate defining membership `Q ∈ Good_i`: there exists a Boolean combiner
`g : (Q → Bool) → Bool` predicting `x i` from `C'(x, pad)|_Q` with probability at least
`1 / 2 + ε / 4` over uniform `x` and `pad ~ padDist`. -/
def IsGoodQuery {n m q : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (ε : ℝ) (i : Fin n)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) : Prop :=
  ∃ g : (Q.1 → Bool) → Bool,
    (∑ ω : (Fin n → Bool) × Pad,
      if g (fun j ↦ C' ω.1 ω.2 j.1) = ω.1 i then (msgPadPMF n padDist ω).toReal else 0) ≥
      1 / 2 + ε / 4

theorem isGoodQuery_def {n m q : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (ε : ℝ) (i : Fin n)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    IsGoodQuery padDist C' ε i Q ↔
      ∃ g : (Q.1 → Bool) → Bool,
        (∑ ω : (Fin n → Bool) × Pad,
          if g (fun j ↦ C' ω.1 ω.2 j.1) = ω.1 i then (msgPadPMF n padDist ω).toReal else 0) ≥
          1 / 2 + ε / 4 := by
  rfl

/-- Good `q`-query set `Good_i ⊆ {Q ⊆ Fin (2 * m) // Q.card = q}` for message bit `i`. -/
noncomputable def goodSet {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) (ε : ℝ) (i : Fin n) :
    Finset {Q : Finset (Fin (2 * m)) // Q.card = q} := by
  classical
  exact Finset.univ.filter (IsGoodQuery padDist C' ε i)

theorem mem_goodSet_iff {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) (ε : ℝ) (i : Fin n)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    Q ∈ goodSet padDist C' q ε i ↔ IsGoodQuery padDist C' ε i Q := by
  classical
  simp [goodSet]

/-- Set `H_Q ⊆ Fin n` of message coordinates `i` for which `Q ∈ Good_i`. -/
noncomputable def heavyBitSet {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) (ε : ℝ)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ Q ∈ goodSet padDist C' q ε i

theorem mem_heavyBitSet_iff {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) (ε : ℝ)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) (i : Fin n) :
    i ∈ heavyBitSet padDist C' q ε Q ↔ Q ∈ goodSet padDist C' q ε i := by
  simp [heavyBitSet]

/-- Standard augmented codeword appending `m` uniformly random bits to `C x`. -/
noncomputable abbrev stdGoodSet {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) : Finset {Q : Finset (Fin (2 * m)) // Q.card = q} :=
  goodSet (uniformFintype (Fin m → Bool)) (fun x pad ↦ augmentWord (C x) pad) q ε i

/-- Standard heavy message coordinate set `H_Q` for uniformly random `m`-bit augmentation. -/
noncomputable abbrev stdHeavyBitSet {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) : Finset (Fin n) :=
  heavyBitSet (uniformFintype (Fin m → Bool)) (fun x pad ↦ augmentWord (C x) pad) q ε Q

private theorem conditionalSnd_map_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) (f : β → γ) {a : α} (ha : a ∈ (joint.map Prod.fst).support) :
    (Cslib.Probability.PMF.conditionalSnd joint a).map f =
      Cslib.Probability.PMF.conditionalSnd (joint.map fun p ↦ (p.1, f p.2)) a := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  have hfst : (joint.map fun p ↦ (p.1, f p.2)).map Prod.fst = joint.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  ext c
  rw [PMF.map_apply, Cslib.Probability.PMF.conditionalSnd_apply _ _ (hfst.symm ▸ ha), hfst]
  simp only [Cslib.Probability.PMF.conditionalSnd_apply _ _ ha]
  have hdiv (b : β) : (if c = f b then joint (a, b) / (joint.map Prod.fst) a else 0) =
      (if c = f b then joint (a, b) else 0) * ((joint.map Prod.fst) a)⁻¹ := by
    split_ifs <;> simp [div_eq_mul_inv]
  simp_rw [hdiv, ENNReal.tsum_mul_right, div_eq_mul_inv]
  congr 1
  rw [PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ ↦ by by_cases hc : c = f b <;> simp [hc]
  · exact fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

private theorem conditionalEntropy_pi_le_sum {Ω κ R : Type*} {α : κ → Type*}
    [Finite Ω] [Fintype κ] [∀ i, Finite (α i)] [Finite R]
    (ν : PMF Ω) (Y : Ω → R) (X : Ω → ∀ i, α i) :
    Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, X ω)) ≤
      ∑ i, Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, X ω i)) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite R
  let : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  let J := ν.map fun ω ↦ (Y ω, X ω)
  have hfst (i : κ) : (ν.map fun ω ↦ (Y ω, X ω i)).map Prod.fst = J.map Prod.fst := by
    simp only [J, PMF.map_comp]; rfl
  rw [Cslib.Probability.PMF.conditionalEntropy_eq_sum]
  calc ∑ y, ((J.map Prod.fst) y).toReal *
          Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.conditionalSnd J y)
      ≤ ∑ y, ((J.map Prod.fst) y).toReal *
          ∑ i, Cslib.Probability.PMF.entropy
            ((Cslib.Probability.PMF.conditionalSnd J y).map fun z ↦ z i) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval _) ENNReal.toReal_nonneg
    _ = ∑ i, ∑ y, ((J.map Prod.fst) y).toReal *
          Cslib.Probability.PMF.entropy
            ((Cslib.Probability.PMF.conditionalSnd J y).map fun z ↦ z i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ i, Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, X ω i)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Cslib.Probability.PMF.conditionalEntropy_eq_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hfst i]
          by_cases hy : y ∈ (J.map Prod.fst).support
          · have hmap : J.map (fun p ↦ (p.1, p.2 i)) = ν.map fun ω ↦ (Y ω, X ω i) := by
              simp only [J, PMF.map_comp]
              rfl
            rw [conditionalSnd_map_snd J (fun z ↦ z i) hy, hmap]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

/-- Randomized information-theoretic bit-recovery bound via discrete Shannon entropy and Fano's
inequality (`Cslib.Probability.PMF.entropy`, `conditionalEntropy`): if `(X, Y)` under `ν : PMF Ω`
has uniform marginal on `T : Finset ι` and every coordinate `i ∈ T` is predicted from `Y` with
probability at least `1 / 2 + η` (`0 ≤ η`), then
`(1 - binEntropy2 (1 / 2 + η)) * T.card ≤ Real.logb 2 (Fintype.card R)`. -/
theorem pmf_mul_card_le_logb_card {Ω ι R : Type*} [Fintype Ω] [DecidableEq ι]
    [Fintype R] [Nonempty R] (ν : PMF Ω) (X : Ω → (ι → Bool)) (Y : Ω → R)
    (T : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hunif : ν.map (fun ω ↦ T.restrict (X ω)) = uniformFintype (T → Bool))
    (hg : ∀ i ∈ T, ∃ gi : R → Bool,
      1 / 2 + η ≤ ∑ ω : Ω, if gi (Y ω) = X ω i then (ν ω).toReal else 0) :
    (1 - binEntropy2 (1 / 2 + η)) * (T.card : ℝ) ≤ Real.logb 2 (Fintype.card R) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Fintype.card_pos)
  obtain ⟨g₀, hg₀⟩ := hg i₀ hi₀
  have hsum_one : ∑ ω : Ω, (ν ω).toReal = 1 := Cslib.Probability.PMF.sum_toReal ν
  have hη_le : η ≤ 1 / 2 := by
    have hle1 : (∑ ω : Ω, if g₀ (Y ω) = X ω i₀ then (ν ω).toReal else 0) ≤ 1 := by
      refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans_eq hsum_one
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    linarith
  have hHXT : Cslib.Probability.PMF.entropy (ν.map fun ω ↦ T.restrict (X ω)) = T.card := by
    rw [hunif, Cslib.Probability.PMF.entropy_uniform]
    simp [Real.logb_pow]
  have hMI : (T.card : ℝ) -
      Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, T.restrict (X ω))) ≤
      Real.logb 2 (Fintype.card R) := by
    have hswap : Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (Y ω, T.restrict (X ω))) =
        Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (T.restrict (X ω), Y ω)) := by
      rw [← Cslib.Probability.PMF.entropy_map_of_injective _ Prod.swap_injective, PMF.map_comp]
      rfl
    have hnonneg : 0 ≤
        Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (T.restrict (X ω), Y ω)) :=
      Cslib.Probability.PMF.conditionalEntropy_nonneg _
    have hfst1 : (ν.map fun ω ↦ (Y ω, T.restrict (X ω))).map Prod.fst = ν.map Y := by
      rw [PMF.map_comp]; rfl
    have hfst2 : (ν.map fun ω ↦ (T.restrict (X ω), Y ω)).map Prod.fst =
        ν.map (fun ω ↦ T.restrict (X ω)) := by
      rw [PMF.map_comp]; rfl
    rw [Cslib.Probability.PMF.conditionalEntropy, hfst1, hswap]
    rw [Cslib.Probability.PMF.conditionalEntropy, hfst2, hHXT] at hnonneg
    linarith [Cslib.Probability.PMF.entropy_le_log_card (ν.map Y)]
  have hbit (i : T) :
      Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, X ω i.1)) ≤
        binEntropy2 (1 / 2 + η) := by
    obtain ⟨gi, hgi⟩ := hg i.1 i.2
    have hfano := Cslib.Probability.PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb
      ν (fun ω ↦ X ω i.1) Y gi
    rw [show Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 by norm_num,
      mul_zero, add_zero] at hfano
    rw [binEntropy2_def]
    refine hfano.trans (div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le)
    set Pe := (ν.toOuterMeasure {ω | gi (Y ω) ≠ X ω i.1}).toReal
    have hcomp : (ν.toOuterMeasure {ω | gi (Y ω) = X ω i.1}).toReal + Pe = 1 := by
      simpa only [Set.compl_ofPred, ne_eq] using
        Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν {ω | gi (Y ω) = X ω i.1}
    have hsucc : (ν.toOuterMeasure {ω | gi (Y ω) = X ω i.1}).toReal =
        ∑ ω : Ω, if gi (Y ω) = X ω i.1 then (ν ω).toReal else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : gi (Y ω) = X ω i.1 <;> simp [h]
    have hPe_le : Pe ≤ 1 / 2 - η := by linarith
    have hmono := binEntropy_monoOn_Icc
      ⟨ENNReal.toReal_nonneg, by linarith⟩ ⟨by linarith, by linarith⟩ hPe_le
    have hsymm : Real.binEntropy (1 / 2 - η) = Real.binEntropy (1 / 2 + η) := by
      rw [← Real.binEntropy_one_sub]
      ring_nf
    linarith
  have hcond :
      Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, T.restrict (X ω))) ≤
        (T.card : ℝ) * binEntropy2 (1 / 2 + η) := by
    calc
      Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, T.restrict (X ω)))
        ≤ ∑ i : T, Cslib.Probability.PMF.conditionalEntropy (ν.map fun ω ↦ (Y ω, X ω i.1)) :=
          conditionalEntropy_pi_le_sum ν Y (fun ω ↦ T.restrict (X ω))
      _ ≤ ∑ _i : T, binEntropy2 (1 / 2 + η) := Finset.sum_le_sum fun i _ ↦ hbit i
      _ = (T.card : ℝ) * binEntropy2 (1 / 2 + η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  linarith

/-- Product form of the information-theoretic bound on `heavyBitSet`:
`(1 - binEntropy2 (1 / 2 + ε / 4)) * |H_Q| ≤ q` whenever `0 ≤ ε`. -/
theorem mul_card_heavyBitSet_le {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    (1 - binEntropy2 (1 / 2 + ε / 4)) * ((heavyBitSet padDist C' q ε Q).card : ℝ) ≤ (q : ℝ) := by
  let H := heavyBitSet padDist C' q ε Q
  let ν := msgPadPMF n padDist
  have hfst : ν.map Prod.fst = uniformFintype (Fin n → Bool) := by
    dsimp only [ν, msgPadPMF]
    rw [PMF.map_bind]
    have hconst : (fun x : Fin n → Bool ↦ (padDist.map fun pad ↦ (x, pad)).map Prod.fst) =
        PMF.pure := by
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const padDist x
    rw [hconst, PMF.bind_pure]
  have hunif : ν.map (fun ω ↦ H.restrict ω.1) = uniformFintype (H → Bool) := by
    have hcomp : ν.map (fun ω ↦ H.restrict ω.1) = (ν.map Prod.fst).map H.restrict := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hfst]
    exact Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict (π := fun _ ↦ Bool) H
  have hle := pmf_mul_card_le_logb_card ν Prod.fst
    (fun ω (j : Q.1) ↦ C' ω.1 ω.2 j.1) H (by linarith : (0 : ℝ) ≤ ε / 4) hunif
    (fun i hi ↦ by
      have hgood := (mem_heavyBitSet_iff padDist C' q ε Q i).mp hi
      rwa [mem_goodSet_iff, isGoodQuery_def] at hgood)
  have hlog : Real.logb 2 (Fintype.card (Q.1 → Bool)) = (q : ℝ) := by
    simp [Q.2, Real.logb_pow]
  rwa [hlog] at hle

/-- Information-theoretic upper bound on `|H_Q|`: for `0 < ε`,
`|H_Q| ≤ q / (1 - binEntropy2 (1 / 2 + ε / 4))`. -/
theorem card_heavyBitSet_le {n m : ℕ} {Pad : Type*} [Fintype Pad] (padDist : PMF Pad)
    (C' : (Fin n → Bool) → Pad → (Fin (2 * m) → Bool)) (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    ((heavyBitSet padDist C' q ε Q).card : ℝ) ≤
      (q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4)) := by
  by_cases hε2 : ε ≤ 2
  · have hden : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
      one_sub_binEntropy2_half_add_pos (by linarith) (by linarith)
    rw [le_div_iff₀ hden, mul_comm]
    exact mul_card_heavyBitSet_le padDist C' q hε.le Q
  · have hempty : heavyBitSet padDist C' q ε Q = ∅ := by
      ext i
      simp only [mem_heavyBitSet_iff, mem_goodSet_iff, Finset.notMem_empty, iff_false]
      rintro ⟨g, hg⟩
      have hsum_le : (∑ ω : (Fin n → Bool) × Pad,
          if g (fun j ↦ C' ω.1 ω.2 j.1) = ω.1 i then
            (msgPadPMF n padDist ω).toReal
          else 0) ≤ 1 := by
        calc
          (∑ ω : (Fin n → Bool) × Pad,
              if g (fun j ↦ C' ω.1 ω.2 j.1) = ω.1 i then
                (msgPadPMF n padDist ω).toReal
              else 0)
            ≤ ∑ ω : (Fin n → Bool) × Pad, (msgPadPMF n padDist ω).toReal :=
              Finset.sum_le_sum fun ω _ ↦ by
                split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          _ = 1 := by
              have hts := (msgPadPMF n padDist).tsum_coe
              rw [tsum_fintype] at hts
              rw [← ENNReal.toReal_sum (fun ω _ ↦ (msgPadPMF n padDist).apply_ne_top ω),
                hts, ENNReal.toReal_one]
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hgt1 : 1 < 1 / 2 + ε / 4 := by linarith
    have hnonpos : binEntropy2 (1 / 2 + ε / 4) ≤ 0 := by
      rw [binEntropy2_def]
      exact div_nonpos_of_nonpos_of_nonneg (Real.binEntropy_nonpos_of_one_le hgt1.le)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hden_pos : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) := by linarith
    exact div_nonneg (Nat.cast_nonneg q) hden_pos.le

/-- Specialization of `card_heavyBitSet_le` to uniformly random `m`-bit augmentation. -/
theorem card_stdHeavyBitSet_le {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    {ε : ℝ} (hε : 0 < ε) (Q : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    ((stdHeavyBitSet C q ε Q).card : ℝ) ≤ (q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4)) :=
  card_heavyBitSet_le _ _ q hε Q

end Papers.arxiv_2111_01060
