module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Feng, Biqian Feng, Yongpeng Wu, Li
   Shen, Wenjun Zhang, "MIMO Transmission Under Discrete Input Signal Constraints",
   arXiv:2106.15836 (v1), https://arxiv.org/abs/2106.15836. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15836.SystemModel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Discrete-Input MIMO Mutual Information, Capacity Upper Bound, and Feasible Strategies

This module formalizes Eqs. (5a)–(5b), Eqs. (7a)–(7d), and the feasibility theorem of Section II
in `arXiv:2106.15836v1` (`ICCC210629.tex`):
1. Pairwise exponent difference
   $a_{i,p} = \sigma^{-2}(\|\mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}
   (\mathbf{x}_i - \mathbf{x}_p) + \mathbf{v}\|^2 - \|\mathbf{v}\|^2)$ and its relation to the
   Gaussian conditional transition density $p(\bar{\mathbf{y}} \mid \mathbf{x}_p)$.
2. The discrete-input MIMO mutual information $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ in
   bits (`Real.logb 2`), its equivalence with the conditional-density log-likelihood ratio
   $\log_2(p(\bar{\mathbf{y}} \mid \mathbf{x}_i) / p(\bar{\mathbf{y}}))$, and the discrete
   constellation upper bound $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) \le H_2(\mathbf{x}) \le
   N_t \log_2(L^2)$.
3. The joint optimization constraints (7b)–(7d) (`IsFeasibleStrategy`) and proof that the
   uniform $M$-QAM strategy $\mathbf{\Sigma}_G = \sqrt{P/N_t}\,\mathbf{I}_{N_t}$,
   $\mathbf{\Phi} = \mathbf{I}_{N_t}$, $\mathbf{\Delta} = \sqrt{\frac{3}{2(M-1)}}\,\mathbf{I}_{N_t}$
   is feasible.

## Main declarations

* `pairwiseExponent`, `complexGaussianPDF_mul_exp_neg_pairwiseExponent`,
  `integral_complexGaussianPDF_mul_exp_neg_pairwiseExponent`: pairwise exponent difference $a_{i,p}$
  and Gaussian shift identity.
* `mimoMutualInfo`, `mimoMutualInfo_le_shannonEntropy`, `mimoMutualInfo_le_logb_card`:
  discrete-input MIMO mutual information and constellation capacity upper bound.
* `inputCovariance`, `IsFeasibleStrategy`, `uniformConstellationPMF`,
  `uniform_feasible_strategy`: joint optimization constraints and feasibility of the uniform
  $M$-QAM strategy.

## Source correspondence

* `\label{I}` (`ICCC210629.tex:61-68`): `pairwiseExponent`, `mimoMutualInfo`,
  `mimoMutualInfo_le_shannonEntropy`, `mimoMutualInfo_le_logb_card`.
* `\label{constraintPhi}`, `\label{constraintDelta1}`
  (`ICCC210629.tex:134-141`): `inputCovariance`, `IsFeasibleStrategy`.
* Feasibility construction (`ICCC210629.tex:162`): `uniformConstellationPMF`,
  `uniform_feasible_strategy`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder ENNReal
open MeasureTheory

namespace Papers.arxiv_2106_15836

/-! ### 1. Pairwise Exponent $a_{i,p}$ and Discrete-Input MIMO Mutual Information -/

section MutualInfoFormula

/-- Pairwise exponent difference $a_{i,p} = \sigma^{-2}\left(
\|\mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}(\mathbf{x}_i - \mathbf{x}_p)
+ \mathbf{v}\|^2 - \|\mathbf{v}\|^2\right)$ (Eq. (5b)). -/
noncomputable def pairwiseExponent {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) : ℝ :=
  σ⁻¹ ^ 2 *
    (vecNormSq (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ (x_i - x_p)))) + v) - vecNormSq v)

/-- Definitional expansion of `pairwiseExponent`. -/
theorem pairwiseExponent_def {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    pairwiseExponent Sigma_H Sigma_G Φ Δ σ x_i x_p v =
      σ⁻¹ ^ 2 *
        (vecNormSq (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ (x_i - x_p)))) + v) -
          vecNormSq v) := rfl

/-- When $\mathbf{x}_p = \mathbf{x}_i$, the pairwise exponent $a_{i,i}$ vanishes identically. -/
@[simp]
theorem pairwiseExponent_self {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    pairwiseExponent Sigma_H Sigma_G Φ Δ σ x x v = 0 := by
  simp [pairwiseExponent_def]

/-- **Gaussian shift identity connecting Eq. (4) and Eq. (5)**:
multiplying $p(\mathbf{v})$ by $\exp(-a_{i,p})$ yields the conditional transition density
$p(\bar{\mathbf{y}}_i \mid \mathbf{x}_p)$ evaluated at
$\bar{\mathbf{y}}_i = \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}\mathbf{x}_i
+ \mathbf{v}$. -/
theorem complexGaussianPDF_mul_exp_neg_pairwiseExponent {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    complexGaussianPDF N_r σ v *
        Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ x_i x_p v) =
      condChannelPDF Sigma_H Sigma_G Φ Δ σ x_p
        (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x_i))) + v) := by
  have hlin :
      (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x_i))) + v) -
        Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x_p))) =
      Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ (x_i - x_p)))) + v := by
    simp only [Matrix.mulVec_sub]
    abel
  simp only [complexGaussianPDF_def, condChannelPDF_def, pairwiseExponent_def, hlin]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For every pair $(\mathbf{x}_i, \mathbf{x}_p)$ and $\sigma \ne 0$,
$\mathbb{E}_{\mathbf{v}}[\exp(-a_{i,p})] = 1$. -/
theorem integral_complexGaussianPDF_mul_exp_neg_pairwiseExponent {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_i x_p : Fin N_t → ℂ) :
    ∫ v : Fin N_r → ℂ,
      complexGaussianPDF N_r σ v *
        Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ x_i x_p v) = 1 := by
  simp_rw [complexGaussianPDF_mul_exp_neg_pairwiseExponent]
  rw [integral_add_left_eq_self (fun v ↦ condChannelPDF Sigma_H Sigma_G Φ Δ σ x_p v)
    (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x_i))))]
  exact integral_condChannelPDF Sigma_H Sigma_G Φ Δ hσ x_p

/-- Discrete-input MIMO mutual information $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ in bits
(Eq. (5a)):
$\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) = -\sum_i p(\mathbf{x}_i)\left(\log_2 p(\mathbf{x}_i)
+ \mathbb{E}_{\mathbf{v}}\left[\log_2\left(\sum_q \frac{p(\mathbf{x}_q)}{p(\mathbf{x}_i)}
e^{-a_{i,q}}\right)\right]\right)$. -/
noncomputable def mimoMutualInfo {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) : ℝ :=
  -∑ idx : Fin N_t → Fin L × Fin L,
    (p idx).toReal *
      (Real.logb 2 (p idx).toReal +
        ∫ v : Fin N_r → ℂ,
          complexGaussianPDF N_r σ v *
            Real.logb 2
              (∑ q : Fin N_t → Fin L × Fin L,
                ((p q).toReal / (p idx).toReal) *
                  Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
                    (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v)))

/-- Definitional expansion of `mimoMutualInfo`. -/
theorem mimoMutualInfo_def {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) :
    mimoMutualInfo p Sigma_H Sigma_G Φ Δ σ =
      -∑ idx : Fin N_t → Fin L × Fin L,
        (p idx).toReal *
          (Real.logb 2 (p idx).toReal +
            ∫ v : Fin N_r → ℂ,
              complexGaussianPDF N_r σ v *
                Real.logb 2
                  (∑ q : Fin N_t → Fin L × Fin L,
                    ((p q).toReal / (p idx).toReal) *
                      Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
                        (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v))) := rfl

/-- Pointwise inner log-sum inside `mimoMutualInfo` is always nonnegative whenever
$p(\mathbf{x}_i) > 0$, because the diagonal term $q = i$ contributes
$\frac{p(\mathbf{x}_i)}{p(\mathbf{x}_i)} e^0 = 1$. -/
theorem logb_inner_sum_nonneg {L N_r N_t : ℕ}
    {p : PMF (Fin N_t → Fin L × Fin L)} {idx : Fin N_t → Fin L × Fin L}
    (hp : 0 < (p idx).toReal)
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (v : Fin N_r → ℂ) :
    0 ≤ Real.logb 2
      (∑ q : Fin N_t → Fin L × Fin L,
        ((p q).toReal / (p idx).toReal) *
          Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
            (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v)) := by
  refine Real.logb_nonneg (by norm_num) ?_
  have hterm :
      ((p idx).toReal / (p idx).toReal) *
          Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
            (mimoSymbol L N_t idx) (mimoSymbol L N_t idx) v) ≤
        ∑ q : Fin N_t → Fin L × Fin L,
          ((p q).toReal / (p idx).toReal) *
            Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
              (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v) :=
    Finset.single_le_sum
      (f := fun q ↦ ((p q).toReal / (p idx).toReal) *
        Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
          (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v))
      (fun q _ ↦ mul_nonneg (div_nonneg ENNReal.toReal_nonneg (le_of_lt hp)) (Real.exp_nonneg _))
      (Finset.mem_univ idx)
  have hdiag :
      ((p idx).toReal / (p idx).toReal) *
        Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
          (mimoSymbol L N_t idx) (mimoSymbol L N_t idx) v) = 1 := by
    rw [div_self (ne_of_gt hp), pairwiseExponent_self, neg_zero, Real.exp_zero, mul_one]
  linarith

/-- **Input Shannon entropy upper bound**: the discrete-input MIMO mutual information is bounded
above by the base-2 Shannon entropy of the input distribution:
$\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) \le -\sum_i p(\mathbf{x}_i) \log_2 p(\mathbf{x}_i)$. -/
theorem mimoMutualInfo_le_shannonEntropy {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) :
    mimoMutualInfo p Sigma_H Sigma_G Φ Δ σ ≤
      -∑ idx : Fin N_t → Fin L × Fin L, (p idx).toReal * Real.logb 2 (p idx).toReal := by
  rw [mimoMutualInfo_def]
  refine neg_le_neg (Finset.sum_le_sum fun idx _ ↦ ?_)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p idx).toReal) with hp0 | hp_pos
  · simp [← hp0]
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
    have hint : 0 ≤ ∫ v : Fin N_r → ℂ,
        complexGaussianPDF N_r σ v *
          Real.logb 2
            (∑ q : Fin N_t → Fin L × Fin L,
              ((p q).toReal / (p idx).toReal) *
                Real.exp (-pairwiseExponent Sigma_H Sigma_G Φ Δ σ
                  (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v)) :=
      integral_nonneg fun v ↦
        mul_nonneg (complexGaussianPDF_nonneg N_r σ v)
          (logb_inner_sum_nonneg hp_pos Sigma_H Sigma_G Φ Δ σ v)
    linarith

/-- **Constellation capacity upper bound**: for any $M$-QAM input distribution ($M = L^2$,
$L \ge 1$) over $N_t$ transmit antennas,
$\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) \le N_t \log_2(L^2)$. -/
theorem mimoMutualInfo_le_logb_card {L N_r N_t : ℕ} (hL : 1 ≤ L)
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) :
    mimoMutualInfo p Sigma_H Sigma_G Φ Δ σ ≤ (N_t : ℝ) * Real.logb 2 ((L : ℝ) ^ 2) := by
  have hcard : (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ) = ((L : ℝ) ^ 2) ^ N_t := by
    simp [Fintype.card_pi, sq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ) := by
    rw [hcard]
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_enn : ∑ idx : Fin N_t → Fin L × Fin L, p idx = 1 :=
    (p.2.unique (hasSum_fintype p.1)).symm
  have hsum_pmf : ∑ idx : Fin N_t → Fin L × Fin L, (p idx).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun idx _ ↦ PMF.apply_ne_top p idx), hsum_enn, ENNReal.toReal_one]
  have hent :
      -∑ idx : Fin N_t → Fin L × Fin L, (p idx).toReal * Real.logb 2 (p idx).toReal ≤
        Real.logb 2 (Fintype.card (Fin N_t → Fin L × Fin L)) := by
    simp only [Real.logb, ← mul_div_assoc]
    rw [← Finset.sum_div, ← neg_div, div_le_div_iff_of_pos_right hlog2_pos,
      ← Finset.sum_neg_distrib]
    let N : ℝ := Fintype.card (Fin N_t → Fin L × Fin L)
    have hterm : ∀ idx : Fin N_t → Fin L × Fin L,
        -((p idx).toReal * Real.log (p idx).toReal) ≤
          (p idx).toReal * Real.log N + (1 / N - (p idx).toReal) := fun idx ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p idx).toReal) with hp0 | hp_pos
      · simp only [← hp0, zero_mul, neg_zero, zero_add, sub_zero]
        exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hp_pos))
        rw [Real.log_div one_ne_zero (ne_of_gt (mul_pos hcard_pos hp_pos)),
          Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hp_pos), Real.log_one, zero_sub] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
        have hcancel : (p idx).toReal * (1 / (N * (p idx).toReal) - 1) =
            1 / N - (p idx).toReal := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hcard_pos]
        linarith
    calc ∑ idx : Fin N_t → Fin L × Fin L, -((p idx).toReal * Real.log (p idx).toReal)
        ≤ ∑ idx : Fin N_t → Fin L × Fin L,
            ((p idx).toReal * Real.log N + (1 / N - (p idx).toReal)) :=
          Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = (∑ idx : Fin N_t → Fin L × Fin L, (p idx).toReal) * Real.log N +
            ((Fintype.card (Fin N_t → Fin L × Fin L) : ℝ) * (1 / N) -
              ∑ idx : Fin N_t → Fin L × Fin L, (p idx).toReal) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.log N := by
          rw [hsum_pmf]
          have hN : N ≠ 0 := ne_of_gt hcard_pos
          dsimp only [N]
          field_simp [hN]
          ring
  refine (mimoMutualInfo_le_shannonEntropy p Sigma_H Sigma_G Φ Δ σ).trans ?_
  refine hent.trans_eq ?_
  rw [hcard, Real.logb_pow]

end MutualInfoFormula

/-! ### 2. Optimization Constraints (Eq. (7)) and Uniform-Input Feasibility Theorem -/

section Feasibility

/-- Input covariance matrix $\mathbb{E}_{\mathbf{x}}[\mathbf{\Delta}\mathbf{x}
(\mathbf{\Delta}\mathbf{x})^H] = \sum_i p(\mathbf{x}_i)\,(\mathbf{\Delta}\mathbf{x}_i)
(\mathbf{\Delta}\mathbf{x}_i)^H$ (Eq. (7d)). -/
noncomputable def inputCovariance {L N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Δ : Matrix (Fin N_t) (Fin N_t) ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  ∑ idx : Fin N_t → Fin L × Fin L,
    ((p idx).toReal : ℂ) •
      Matrix.vecMulVec (Δ *ᵥ mimoSymbol L N_t idx) (star (Δ *ᵥ mimoSymbol L N_t idx))

/-- Definitional expansion of `inputCovariance`. -/
theorem inputCovariance_def {L N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Δ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    inputCovariance p Δ =
      ∑ idx : Fin N_t → Fin L × Fin L,
        ((p idx).toReal : ℂ) •
          Matrix.vecMulVec (Δ *ᵥ mimoSymbol L N_t idx) (star (Δ *ᵥ mimoSymbol L N_t idx)) := rfl

/-- Feasibility predicate for the joint mutual information maximization problem (Eqs. (7b)–(7d)):
1. $\mathbf{\Phi} \in U(N_t)$ (`Matrix.unitaryGroup (Fin N_t) ℂ`),
2. $\mathbf{\Sigma}_G \succeq 0$ (`Matrix.PosSemidef`) and $\mathrm{trace}(\mathbf{\Sigma}_G
   \mathbf{\Sigma}_G^H) = P$,
3. $\mathbb{E}_{\mathbf{x}}[\mathbf{\Delta}\mathbf{x}(\mathbf{\Delta}\mathbf{x})^H] =
   \mathbf{I}_{N_t}$. -/
def IsFeasibleStrategy {L N_t : ℕ} (P : ℝ)
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ) : Prop :=
  Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ ∧
  Sigma_G.PosSemidef ∧
  (Sigma_G * Sigma_Gᴴ).trace = (P : ℂ) ∧
  inputCovariance p Δ = 1

/-- Definitional expansion of `IsFeasibleStrategy`. -/
theorem isFeasibleStrategy_def {L N_t : ℕ} (P : ℝ)
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    IsFeasibleStrategy P p Sigma_G Φ Δ ↔
      Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ ∧
      Sigma_G.PosSemidef ∧
      (Sigma_G * Sigma_Gᴴ).trace = (P : ℂ) ∧
      inputCovariance p Δ = 1 := Iff.rfl

/-- Sum of all 2D QAM constellation symbols vanishes by reflection symmetry. -/
theorem sum_qamSymbol_eq_zero (L : ℕ) :
    ∑ s : Fin L × Fin L, qamSymbol L s = 0 := by
  let rev2 : (Fin L × Fin L) ≃ (Fin L × Fin L) :=
    { toFun := fun s ↦ (s.1.rev, s.2.rev)
      invFun := fun s ↦ (s.1.rev, s.2.rev)
      left_inv := fun s ↦ Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)
      right_inv := fun s ↦ Prod.ext (Fin.rev_rev _) (Fin.rev_rev _) }
  have hrev := Equiv.sum_comp rev2 (fun s : Fin L × Fin L ↦ qamSymbol L s)
  change ∑ s : Fin L × Fin L, qamSymbol L (s.1.rev, s.2.rev) =
    ∑ s : Fin L × Fin L, qamSymbol L s at hrev
  simp only [qamSymbol_rev, Finset.sum_neg_distrib] at hrev
  calc ∑ s : Fin L × Fin L, qamSymbol L s
      = (2 : ℂ)⁻¹ * (∑ s : Fin L × Fin L, qamSymbol L s + ∑ s : Fin L × Fin L, qamSymbol L s) := by
        ring
    _ = 0 := by
        conv_lhs => rhs; lhs; rw [← hrev]
        ring

/-- Uniform probability mass function $p(\mathbf{x}_i) = M^{-N_t}$ over all $N_t$-antenna
$M$-QAM constellation vectors ($M = L^2$, $L \ge 1$). -/
noncomputable def uniformConstellationPMF {L : ℕ} (hL : 0 < L) (N_t : ℕ) :
    PMF (Fin N_t → Fin L × Fin L) :=
  have : Nonempty (Fin N_t → Fin L × Fin L) := ⟨fun _ ↦ (⟨0, hL⟩, ⟨0, hL⟩)⟩
  ⟨fun _ ↦ (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ≥0∞)⁻¹, by
    have hsum1 :
        ∑ _ : Fin N_t → Fin L × Fin L,
          (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ≥0∞)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)]
    exact hsum1 ▸ hasSum_fintype _⟩

/-- Evaluation of `uniformConstellationPMF`. -/
@[simp]
theorem uniformConstellationPMF_apply {L : ℕ} (hL : 0 < L) (N_t : ℕ)
    (idx : Fin N_t → Fin L × Fin L) :
    uniformConstellationPMF hL N_t idx =
      (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ≥0∞)⁻¹ := rfl

/-- **Feasibility of the Uniform $M$-QAM Initialization (Section II, p. 3)**:
for $N_t \ge 1$, $P \ge 0$, and $L \ge 2$ ($M = L^2$), the uniform input distribution
$p(\mathbf{x}_i) = M^{-N_t}$ together with
$\mathbf{\Sigma}_G = \sqrt{\frac{P}{N_t}}\,\mathbf{I}_{N_t}$,
$\mathbf{\Phi} = \mathbf{I}_{N_t}$, and
$\mathbf{\Delta} = \sqrt{\frac{3}{2(M-1)}}\,\mathbf{I}_{N_t}$
satisfies all constraints (7b)–(7d). -/
theorem uniform_feasible_strategy {L N_t : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N_t) {P : ℝ} (hP : 0 ≤ P) :
    IsFeasibleStrategy P
      (uniformConstellationPMF (by omega : 0 < L) N_t)
      ((Real.sqrt (P / (N_t : ℝ)) : ℂ) • (1 : Matrix (Fin N_t) (Fin N_t) ℂ))
      (1 : Matrix (Fin N_t) (Fin N_t) ℂ)
      ((Real.sqrt (3 / (2 * ((L : ℝ) ^ 2 - 1))) : ℂ) • (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) := by
  have hL_pos : 0 < L := by omega
  refine ⟨Submonoid.one_mem _, ?_, ?_, ?_⟩
  · have hpos : ((Real.sqrt (P / (N_t : ℝ)) : ℂ)) • (1 : Matrix (Fin N_t) (Fin N_t) ℂ) =
        Real.sqrt (P / (N_t : ℝ)) • (1 : Matrix (Fin N_t) (Fin N_t) ℂ) :=
      Complex.coe_smul (Real.sqrt (P / (N_t : ℝ))) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)
    rw [hpos]
    exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg (P / (N_t : ℝ)))
  · have hN_ne : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv_nn : 0 ≤ P / (N_t : ℝ) := div_nonneg hP (Nat.cast_nonneg _)
    have hsq : Real.sqrt (P / (N_t : ℝ)) * Real.sqrt (P / (N_t : ℝ)) = P / (N_t : ℝ) :=
      Real.mul_self_sqrt hdiv_nn
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, hsq]
    norm_cast
    field_simp [hN_ne]
  · set α : ℝ := Real.sqrt (3 / (2 * ((L : ℝ) ^ 2 - 1)))
    have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hdenom_pos : 0 < 2 * ((L : ℝ) ^ 2 - 1) := by nlinarith
    have hα_sq : α * α = 3 / (2 * ((L : ℝ) ^ 2 - 1)) :=
      Real.mul_self_sqrt (div_nonneg (by norm_num) (le_of_lt hdenom_pos))
    have hcard_pos : 0 < Fintype.card (Fin N_t → Fin L × Fin L) := by
      have : Nonempty (Fin N_t → Fin L × Fin L) := ⟨fun _ ↦ (⟨0, hL_pos⟩, ⟨0, hL_pos⟩)⟩
      exact Fintype.card_pos
    have hcard_val : (Fintype.card (Fin N_t → Fin L × Fin L) : ℝ) = ((L : ℝ) ^ 2) ^ N_t := by
      simp [Fintype.card_pi, sq]
    ext j k
    simp only [inputCovariance_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      mimoSymbol_apply, uniformConstellationPMF_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, RCLike.star_def, star_mul', Complex.conj_ofReal, Matrix.one_apply]
    trans (((Fintype.card (Fin N_t → Fin L × Fin L) : ℝ)⁻¹ : ℂ) * ((α : ℂ) * (α : ℂ)) *
        ∑ idx : Fin N_t → Fin L × Fin L,
          qamSymbol L (idx j) * starRingEnd ℂ (qamSymbol L (idx k)))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      push_cast
      ring
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hdiag_sum :
          ∑ idx : Fin N_t → Fin L × Fin L,
            qamSymbol L (idx j) * starRingEnd ℂ (qamSymbol L (idx j)) =
          (((L : ℝ) ^ 2) ^ (N_t - 1) *
            ∑ s : Fin L × Fin L, Complex.normSq (qamSymbol L s) : ℝ) := by
        have hterm : ∀ idx : Fin N_t → Fin L × Fin L,
            qamSymbol L (idx j) * starRingEnd ℂ (qamSymbol L (idx j)) =
            (Complex.normSq (qamSymbol L (idx j)) : ℂ) := fun idx ↦ by
          rw [mul_comm, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        simp_rw [hterm]
        rw [← Complex.ofReal_sum Finset.univ
          (fun idx : Fin N_t → Fin L × Fin L ↦ Complex.normSq (qamSymbol L (idx j)))]
        congr 1
        refine (Fintype.sum_fiberwise (M := ℝ) (fun idx : Fin N_t → Fin L × Fin L ↦ idx j)
          (fun idx : Fin N_t → Fin L × Fin L ↦
            Complex.normSq (qamSymbol L (idx j)))).symm.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) rfl fun s _ ↦ ?_
        have hconst :
            ∑ i : {idx : Fin N_t → Fin L × Fin L // idx j = s},
              Complex.normSq (qamSymbol L (i.1 j)) =
            (Fintype.card {idx : Fin N_t → Fin L × Fin L // idx j = s} : ℝ) *
              Complex.normSq (qamSymbol L s) := by
          simp_rw [fun i : {idx : Fin N_t → Fin L × Fin L // idx j = s} ↦ i.2]
          simp
        rw [hconst]
        congr 1
        let equivFiber : {idx : Fin N_t → Fin L × Fin L // idx j = s} ≃
            ({i : Fin N_t // i ≠ j} → Fin L × Fin L) :=
          { toFun := fun idx i ↦ idx.1 i.1
            invFun := fun f ↦
              ⟨fun i ↦ if hi : i = j then s else f ⟨i, hi⟩, by simp⟩
            left_inv := fun idx ↦ by
              apply Subtype.ext
              funext i
              by_cases hi : i = j
              · subst hi; simp [idx.2]
              · simp [hi]
            right_inv := fun f ↦ by
              funext i
              simp [i.2] }
        have hcard_fiber :
            Fintype.card {idx : Fin N_t → Fin L × Fin L // idx j = s} =
            (L ^ 2) ^ (N_t - 1) := by
          rw [Fintype.card_congr equivFiber, Fintype.card_fun,
            Fintype.card_prod, Fintype.card_subtype_compl (· = j), Fintype.card_fin,
            @Fintype.card_unique {i : Fin N_t // i = j} _]
          simp [sq]
        rw [hcard_fiber]
        push_cast
        ring
      rw [hdiag_sum, hcard_val, ← Complex.ofReal_mul, hα_sq, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]
      norm_cast
      push_cast
      have havg := avg_normSq_qamSymbol hL_pos
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
      have hpow : ((L : ℝ) ^ 2) ^ N_t = ((L : ℝ) ^ 2) ^ (N_t - 1) * (L : ℝ) ^ 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_add, pow_one]
      rw [hpow]
      have hsum_val : ∑ s : Fin L × Fin L, Complex.normSq (qamSymbol L s) =
          (2 * ((L : ℝ) ^ 2 - 1) / 3) * (L : ℝ) ^ 2 := by
        rw [← havg]
        field_simp [hL_ne]
      rw [hsum_val]
      have hpow_ne : ((L : ℝ) ^ 2) ^ (N_t - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hL_ne)
      have hsub_ne : (-1 + (L : ℝ) ^ 2) ≠ 0 := by linarith
      field_simp [hL_ne, hpow_ne, ne_of_gt hdenom_pos, hsub_ne]
      exact div_self (by linarith)
    · simp only [hjk, ↓reduceIte]
      have hoff :
          ∑ idx : Fin N_t → Fin L × Fin L,
            qamSymbol L (idx j) * starRingEnd ℂ (qamSymbol L (idx k)) = 0 := by
        let equivPair : (Fin N_t → Fin L × Fin L) ≃
            ((Fin L × Fin L) × (Fin L × Fin L)) ×
              ({i : Fin N_t // i ≠ j ∧ i ≠ k} → Fin L × Fin L) :=
          { toFun := fun idx ↦ ((idx j, idx k), fun i ↦ idx i.1)
            invFun := fun p i ↦
              if hij : i = j then p.1.1
              else if hik : i = k then p.1.2
              else p.2 ⟨i, ⟨hij, hik⟩⟩
            left_inv := fun idx ↦ by
              funext i
              by_cases hij : i = j
              · subst hij; simp
              · by_cases hik : i = k
                · subst hik; simp [hij]
                · simp [hij, hik]
            right_inv := fun p ↦ by
              refine Prod.ext (Prod.ext ?_ ?_) (funext fun i ↦ ?_)
              · simp
              · simp [Ne.symm hjk]
              · simp [i.2.1, i.2.2] }
        rw [← Equiv.sum_comp equivPair.symm]
        simp only [equivPair, Equiv.coe_fn_symm_mk, ↓reduceDIte, Ne.symm hjk]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_qamSymbol_eq_zero, mul_zero, zero_mul]
      rw [hoff, mul_zero]

end Feasibility

end Papers.arxiv_2106_15836
