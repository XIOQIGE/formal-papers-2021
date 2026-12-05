module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11449.Completions
public import Papers.arxiv_2103_11449.KondratievScale

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Våge Inequality and Strong Topological Algebra $\mathfrak{S}_{-1}$

Våge-type product norm inequalities and strong topological algebra structure on the Kondratiev
distribution space $\mathfrak{S}_{-1}$ for Section 3.1 of Daniel Alpay, Paula Cerejeiras, and
Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic processes*,
`arXiv:2103.11449`.

## Main declarations

- `vageConst`, `vageConst_pos`, `vageConst_antitone`, `vageConst_expBase3Weight_sq`,
  `vageConst_expBase3Weight_sq_le`: Våge constant $C_d = \bigl(\sum_\nu c_\nu^{-2d}\bigr)^{1/2}$
  and its explicit evaluation and bound for the canonical base-3 exponential weight.
- `weightedMul`, `weightedMulRight`, `norm_weightedMul_le`, `norm_weightedMulRight_le`:
  Theorem `` (`\eqref{vage_ineq}`), both left and right Våge inequalities proved
  directly via Cauchy–Schwarz without assuming $\|fg\|_{-p} = \|gf\|_{-p}$.
- `counterexample_norm_weightedMul_ne_right`,
  `counterexample_norm_weightedMul_ne_right_expBase3`: concrete counterexamples showing that
  $\|fg\|_{\mathcal{H}_{-p}} \ne \|gf\|_{\mathcal{H}_{-p}}$ in general.
- `KondratievDual.instRing`, `KondratievDual.instAlgebraComplex`, `KondratievDual.leftMulCLM`,
  `KondratievDual.rightMulCLM`, `KondratievDual.instContinuousMul`,
  `KondratievDual.instIsTopologicalRing`: Proposition ``, proving that
  $\mathfrak{S}_{-1}$ is a jointly continuous associative topological $\mathbb{C}$-algebra
  receiving canonical algebra embeddings from $\mathcal{G}_3$ (`embedGrassmannToDual`) and
  $\overline{\mathcal{G}}_3^{(1)}$ (`embedBanachToDual`).

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_11449

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Våge constant $C_d$ -/

/-- The Våge constant $C_d(\mathbf{c}) = \bigl(\sum_{\nu \in \mathcal{I}} c_\nu^{-2d}\bigr)^{1/2}$
associated with a Kondratiev weight $\mathbf{c}$ and gap $d \in \mathbb{N}$. -/
def vageConst (w : KondratievWeight) (d : ℕ) : ℝ :=
  Real.sqrt (∑' ν : TernaryIndex ℕ, w.val ν ^ (-(2 * (d : ℤ))))

theorem vageConst_def (w : KondratievWeight) (d : ℕ) :
    vageConst w d = Real.sqrt (∑' ν : TernaryIndex ℕ, w.val ν ^ (-(2 * (d : ℤ)))) := by rfl

theorem vageConst_nonneg (w : KondratievWeight) (d : ℕ) : 0 ≤ vageConst w d :=
  Real.sqrt_nonneg _

theorem vageConst_sq (w : KondratievWeight) (d : ℕ) :
    vageConst w d ^ 2 = ∑' ν : TernaryIndex ℕ, w.val ν ^ (-(2 * (d : ℤ))) :=
  Real.sq_sqrt (tsum_nonneg fun ν ↦ w.zpow_nonneg ν _)

theorem vageConst_pos (w : KondratievWeight) {d : ℕ} (hd : 1 ≤ d) : 0 < vageConst w d := by
  rw [vageConst_def, Real.sqrt_pos]
  have hsum := w.summable_pow_neg_two d hd
  have h0 : 0 < w.val 0 ^ (-(2 * (d : ℤ))) := w.zpow_pos 0 _
  exact lt_of_lt_of_le h0
    (hsum.le_tsum (0 : TernaryIndex ℕ) fun ν _ ↦ w.zpow_nonneg ν _)

theorem one_le_vageConst_of_zero (w : KondratievWeight) (hw0 : w.val 0 = 1)
    {d : ℕ} (hd : 1 ≤ d) : 1 ≤ vageConst w d := by
  have hsum := w.summable_pow_neg_two d hd
  have h1 : (1 : ℝ) ≤ ∑' ν : TernaryIndex ℕ, w.val ν ^ (-(2 * (d : ℤ))) := by
    have h0 : w.val 0 ^ (-(2 * (d : ℤ))) = 1 := by rw [hw0, one_zpow]
    rw [← h0]
    exact hsum.le_tsum (0 : TernaryIndex ℕ) fun ν _ ↦ w.zpow_nonneg ν _
  rw [vageConst_def]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1

theorem vageConst_antitone (w : KondratievWeight) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    vageConst w d₂ ≤ vageConst w d₁ := by
  rw [vageConst_def, vageConst_def]
  apply Real.sqrt_le_sqrt
  exact (w.summable_pow_neg_two d₂ (hd₁.trans h)).tsum_le_tsum
    (fun ν ↦ w.zpow_le_zpow ν (by omega)) (w.summable_pow_neg_two d₁ hd₁)

theorem vageConst_expBase3Weight_sq (d : ℕ) (hd : 1 ≤ d) :
    vageConst expBase3Weight d ^ 2 = (1 - Real.exp (-(2 * (d : ℝ))))⁻¹ := by
  rw [vageConst_sq, tsum_expBase3Weight_pow_neg_two d hd]

/-- Explicit upper bound from the proof of Theorem `` for `expBase3Weight`:
$C_d^2 \le (1 - e^{-2d}) / (1 - 2 e^{-2d})$ for all $d \ge 1$. -/
theorem vageConst_expBase3Weight_sq_le (d : ℕ) (hd : 1 ≤ d) :
    vageConst expBase3Weight d ^ 2 ≤
      (1 - Real.exp (-(2 * (d : ℝ)))) / (1 - 2 * Real.exp (-(2 * (d : ℝ)))) := by
  rw [vageConst_expBase3Weight_sq d hd]
  set x : ℝ := Real.exp (-(2 * (d : ℝ)))
  have hx_pos : 0 < x := Real.exp_pos _
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_ge : 3 ≤ Real.exp (2 * (d : ℝ)) := by
    have h1 := Real.add_one_le_exp (2 * (d : ℝ))
    linarith
  have hx_inv : x = (Real.exp (2 * (d : ℝ)))⁻¹ := Real.exp_neg _
  have hx_lt_half : 2 * x < 1 := by
    rw [hx_inv, mul_inv_lt_iff₀ (by linarith)]
    linarith
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x := by linarith
  rw [inv_eq_one_div, div_le_div_iff₀ h1 h2]
  nlinarith [sq_nonneg x]

/-! ### Våge inequality (``, ``) -/

private theorem norm_ternaryConv_le_sum (a b : TernaryIndex ℕ → ℂ) (γ : TernaryIndex ℕ) :
    ‖ternaryConv a b γ‖ ≤
      ∑ ν ∈ γ.leFinset,
        if h : ν.Le γ then ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ else 0 := by
  rw [ternaryConv_def]
  calc
    ‖∑ ν ∈ γ.leFinset, if h : ν.Le γ then
        TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * a ν *
          b (TernaryIndex.subOfLe h) else 0‖
      ≤ ∑ ν ∈ γ.leFinset, ‖if h : ν.Le γ then
          TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * a ν *
            b (TernaryIndex.subOfLe h) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ ν ∈ γ.leFinset,
          if h : ν.Le γ then ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ else 0 := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        split_ifs with h
        · rw [norm_mul, norm_mul]
          calc
            ‖TernaryIndex.sigma ν (TernaryIndex.subOfLe h)‖ * ‖a ν‖ *
                ‖b (TernaryIndex.subOfLe h)‖
              ≤ 1 * ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ := by
                gcongr; exact TernaryIndex.norm_sigma_le_one _ _
            _ = ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ := by ring
        · simp

private theorem norm_ternaryConv_swap_le_sum (a b : TernaryIndex ℕ → ℂ) (γ : TernaryIndex ℕ) :
    ‖ternaryConv b a γ‖ ≤
      ∑ ν ∈ γ.leFinset,
        if h : ν.Le γ then ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ else 0 := by
  have h1 := norm_ternaryConv_le_sum b a γ
  have hbij :
      (∑ μ ∈ γ.leFinset,
          if h : μ.Le γ then ‖b μ‖ * ‖a (TernaryIndex.subOfLe h)‖ else 0) =
      ∑ ν ∈ γ.leFinset,
        if h : ν.Le γ then ‖a ν‖ * ‖b (TernaryIndex.subOfLe h)‖ else 0 :=
    Finset.sum_nbij'
      (fun μ ↦ if h : μ.Le γ then TernaryIndex.subOfLe h else 0)
      (fun ν ↦ if h : ν.Le γ then TernaryIndex.subOfLe h else 0)
      (fun μ hμ ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hμ
        simp only [hle, ↓reduceDIte]; exact TernaryIndex.subOfLe_mem_leFinset hle)
      (fun ν hν ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hν
        simp only [hle, ↓reduceDIte]; exact TernaryIndex.subOfLe_mem_leFinset hle)
      (fun μ hμ ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hμ
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe])
      (fun ν hν ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hν
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe])
      (fun μ hμ ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hμ
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe]
        ring)
  exact h1.trans_eq hbij

private theorem zpow_neg_le_mul_of_le (w : KondratievWeight) {ν γ : TernaryIndex ℕ} (h : ν.Le γ)
    (p : ℕ) :
    w.val γ ^ (-↑p : ℤ) ≤ w.val ν ^ (-↑p : ℤ) * w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ) := by
  have hsub := w.submul (TernaryIndex.canAdd_subOfLe h)
  rw [TernaryIndex.addOfCanAdd_subOfLe h] at hsub
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, ← mul_inv,
    ← mul_pow]
  exact inv_anti₀ (pow_pos (mul_pos (w.pos ν) (w.pos _)) p)
    (pow_le_pow_left₀ (mul_nonneg (w.pos ν).le (w.pos _).le) hsub p)

private theorem vage_partial_sum_bound {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p))
    {c : TernaryIndex ℕ → ℂ}
    (hc : ∀ γ, ‖c γ‖ ≤ ∑ ν ∈ γ.leFinset,
      if h : ν.Le γ then ‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖ else 0)
    (S : Finset (TernaryIndex ℕ)) :
    ∑ γ ∈ S, ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ))) ≤
      (vageConst w (p - q) * ‖f‖ * ‖g‖) ^ 2 := by
  classical
  have hd : 1 ≤ p - q := by omega
  have hpoint : ∀ γ : TernaryIndex ℕ,
      ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ))) ≤
        vageConst w (p - q) ^ 2 *
          ∑ ν ∈ γ.leFinset,
            if h : ν.Le γ then
              (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (q : ℤ)))) *
                (‖g.coeff (TernaryIndex.subOfLe h)‖ ^ 2 *
                  w.val (TernaryIndex.subOfLe h) ^ (-(2 * (p : ℤ))))
            else 0 := by
    intro γ
    have hmul : ‖c γ‖ * w.val γ ^ (-↑p : ℤ) ≤
        ∑ ν ∈ γ.leFinset,
          w.val ν ^ (-(↑(p - q) : ℤ)) *
            if h : ν.Le γ then
              (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
                (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                  w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
            else 0 := by
      calc
        ‖c γ‖ * w.val γ ^ (-↑p : ℤ)
          ≤ (∑ ν ∈ γ.leFinset,
              if h : ν.Le γ then ‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖ else 0) *
                w.val γ ^ (-↑p : ℤ) :=
            mul_le_mul_of_nonneg_right (hc γ) (w.zpow_nonneg γ _)
        _ = ∑ ν ∈ γ.leFinset,
              (if h : ν.Le γ then ‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖ else 0) *
                w.val γ ^ (-↑p : ℤ) := Finset.sum_mul _ _ _
        _ ≤ ∑ ν ∈ γ.leFinset,
              w.val ν ^ (-(↑(p - q) : ℤ)) *
                if h : ν.Le γ then
                  (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
                    (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                      w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
                else 0 := by
            refine Finset.sum_le_sum fun ν _ ↦ ?_
            split_ifs with h
            · have hsub := zpow_neg_le_mul_of_le w h p
              have hsplit : w.val ν ^ (-↑p : ℤ) =
                  w.val ν ^ (-(↑(p - q) : ℤ)) * w.val ν ^ (-↑q : ℤ) := by
                rw [← zpow_add₀ (w.ne_zero ν)]; congr 1; omega
              calc
                (‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖) * w.val γ ^ (-↑p : ℤ)
                  ≤ (‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖) *
                      (w.val ν ^ (-↑p : ℤ) * w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ)) :=
                    mul_le_mul_of_nonneg_left hsub (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ = w.val ν ^ (-(↑(p - q) : ℤ)) *
                      ((‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
                        (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                          w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))) := by
                    rw [hsplit]; ring
            · simp
    have hsq_eq : ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ))) =
        (‖c γ‖ * w.val γ ^ (-↑p : ℤ)) ^ 2 := by
      rw [mul_pow]; congr 1
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq γ.leFinset
      (fun ν ↦ w.val ν ^ (-(↑(p - q) : ℤ)))
      (fun ν ↦ if h : ν.Le γ then
        (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
          (‖g.coeff (TernaryIndex.subOfLe h)‖ *
            w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
      else 0)
    have hC : ∑ ν ∈ γ.leFinset, (w.val ν ^ (-(↑(p - q) : ℤ))) ^ 2 ≤ vageConst w (p - q) ^ 2 := by
      rw [vageConst_sq]
      have hterm : ∀ ν : TernaryIndex ℕ,
          (w.val ν ^ (-(↑(p - q) : ℤ))) ^ 2 = w.val ν ^ (-(2 * ((p - q : ℕ) : ℤ))) := fun ν ↦ by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      simp_rw [hterm]
      exact (w.summable_pow_neg_two (p - q) hd).sum_le_tsum γ.leFinset
        fun ν _ ↦ w.zpow_nonneg ν _
    have hsq_rhs :
        (∑ ν ∈ γ.leFinset,
          (if h : ν.Le γ then
            (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
              (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
          else 0) ^ 2) =
        ∑ ν ∈ γ.leFinset,
          if h : ν.Le γ then
            (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (q : ℤ)))) *
              (‖g.coeff (TernaryIndex.subOfLe h)‖ ^ 2 *
                w.val (TernaryIndex.subOfLe h) ^ (-(2 * (p : ℤ))))
          else 0 := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs with h
      · have hq2 : (w.val ν ^ (-↑q : ℤ)) ^ 2 = w.val ν ^ (-(2 * (q : ℤ))) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
        have hp2 : (w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ)) ^ 2 =
            w.val (TernaryIndex.subOfLe h) ^ (-(2 * (p : ℤ))) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, mul_pow, hq2, hp2]
      · simp
    calc
      ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ)))
        = (‖c γ‖ * w.val γ ^ (-↑p : ℤ)) ^ 2 := hsq_eq
      _ ≤ (∑ ν ∈ γ.leFinset, w.val ν ^ (-(↑(p - q) : ℤ)) *
            if h : ν.Le γ then
              (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
                (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                  w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
            else 0) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (w.zpow_nonneg γ _)) hmul 2
      _ ≤ (∑ ν ∈ γ.leFinset, (w.val ν ^ (-(↑(p - q) : ℤ))) ^ 2) *
            (∑ ν ∈ γ.leFinset,
              (if h : ν.Le γ then
                (‖f.coeff ν‖ * w.val ν ^ (-↑q : ℤ)) *
                  (‖g.coeff (TernaryIndex.subOfLe h)‖ *
                    w.val (TernaryIndex.subOfLe h) ^ (-↑p : ℤ))
              else 0) ^ 2) := hcs
      _ = (∑ ν ∈ γ.leFinset, (w.val ν ^ (-(↑(p - q) : ℤ))) ^ 2) *
            ∑ ν ∈ γ.leFinset,
              if h : ν.Le γ then
                (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (q : ℤ)))) *
                  (‖g.coeff (TernaryIndex.subOfLe h)‖ ^ 2 *
                    w.val (TernaryIndex.subOfLe h) ^ (-(2 * (p : ℤ))))
              else 0 := by rw [hsq_rhs]
      _ ≤ vageConst w (p - q) ^ 2 *
            ∑ ν ∈ γ.leFinset,
              if h : ν.Le γ then
                (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (q : ℤ)))) *
                  (‖g.coeff (TernaryIndex.subOfLe h)‖ ^ 2 *
                    w.val (TernaryIndex.subOfLe h) ^ (-(2 * (p : ℤ))))
              else 0 := by
          refine mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun ν _ ↦ ?_)
          split_ifs
          · exact mul_nonneg (mul_nonneg (sq_nonneg _) (w.zpow_nonneg _ _))
              (mul_nonneg (sq_nonneg _) (w.zpow_nonneg _ _))
          · exact le_rfl
  let A : TernaryIndex ℕ → ℝ := fun ν ↦ ‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (q : ℤ)))
  let G : TernaryIndex ℕ → ℝ := fun μ ↦ ‖g.coeff μ‖ ^ 2 * w.val μ ^ (-(2 * (p : ℤ)))
  have hA_nn : ∀ ν, 0 ≤ A ν := fun ν ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg ν _)
  have hG_nn : ∀ μ, 0 ≤ G μ := fun μ ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg μ _)
  let T : Finset (TernaryIndex ℕ) := S.biUnion TernaryIndex.leFinset
  have hsum_le :
      (∑ γ ∈ S, ∑ ν ∈ γ.leFinset, if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0) ≤
        ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
    have hexpand :
        (∑ γ ∈ S, ∑ ν ∈ γ.leFinset, if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0) =
        ∑ ν ∈ T, A ν * ∑ γ ∈ S, if h : ν.Le γ then G (TernaryIndex.subOfLe h) else 0 := by
      have hsub : ∀ γ ∈ S,
          (∑ ν ∈ γ.leFinset, if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0) =
            ∑ ν ∈ T, if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0 := fun γ hγS ↦ by
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem _ hγS) fun ν _ hnot ↦ ?_
        have hle : ¬ ν.Le γ := fun h ↦ hnot (TernaryIndex.mem_leFinset_iff.mpr h)
        simp [hle]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      split_ifs <;> ring
    have hinner : ∀ ν : TernaryIndex ℕ,
        (∑ γ ∈ S, if h : ν.Le γ then G (TernaryIndex.subOfLe h) else 0) ≤ ‖g‖ ^ 2 := by
      intro ν
      let sub : TernaryIndex ℕ → TernaryIndex ℕ := fun γ ↦
        if h : ν.Le γ then TernaryIndex.subOfLe h else 0
      have hinj : Set.InjOn sub (S.filter (fun γ ↦ ν.Le γ) : Set (TernaryIndex ℕ)) := by
        intro γ₁ h₁ γ₂ h₂ heq
        have hle₁ := (Finset.mem_filter.mp h₁).2
        have hle₂ := (Finset.mem_filter.mp h₂).2
        simp only [sub, hle₁, hle₂, ↓reduceDIte] at heq
        calc
          γ₁ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe hle₁) :=
            (TernaryIndex.addOfCanAdd_subOfLe hle₁).symm
          _ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe hle₂) := by
            ext i; simp [heq]
          _ = γ₂ := TernaryIndex.addOfCanAdd_subOfLe hle₂
      have hfilt : (∑ γ ∈ S, if h : ν.Le γ then G (TernaryIndex.subOfLe h) else 0) =
          ∑ γ ∈ S.filter (fun γ ↦ ν.Le γ), G (sub γ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        split_ifs with h <;> simp [sub, h]
      rw [hfilt, ← Finset.sum_image (f := G) hinj, g.norm_sq_neg_eq_tsum]
      exact g.summable_coeff_sq_neg.sum_le_tsum _ fun μ _ ↦ hG_nn μ
    rw [hexpand]
    calc
      ∑ ν ∈ T, A ν * (∑ γ ∈ S, if h : ν.Le γ then G (TernaryIndex.subOfLe h) else 0)
        ≤ ∑ ν ∈ T, A ν * ‖g‖ ^ 2 :=
          Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_left (hinner ν) (hA_nn ν)
      _ = (∑ ν ∈ T, A ν) * ‖g‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [f.norm_sq_neg_eq_tsum]
          exact f.summable_coeff_sq_neg.sum_le_tsum T fun ν _ ↦ hA_nn ν
  calc
    ∑ γ ∈ S, ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ)))
      ≤ ∑ γ ∈ S, vageConst w (p - q) ^ 2 *
          ∑ ν ∈ γ.leFinset, if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0 :=
        Finset.sum_le_sum fun γ _ ↦ hpoint γ
    _ = vageConst w (p - q) ^ 2 *
          ∑ γ ∈ S, ∑ ν ∈ γ.leFinset,
            if h : ν.Le γ then A ν * G (TernaryIndex.subOfLe h) else 0 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ vageConst w (p - q) ^ 2 * (‖f‖ ^ 2 * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (vageConst w (p - q) * ‖f‖ * ‖g‖) ^ 2 := by ring

private theorem summable_weighted_of_bound {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p))
    {c : TernaryIndex ℕ → ℂ}
    (hc : ∀ γ, ‖c γ‖ ≤ ∑ ν ∈ γ.leFinset,
      if h : ν.Le γ then ‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖ else 0) :
    Summable (fun γ : TernaryIndex ℕ ↦ ‖c γ‖ ^ 2 * w.val γ ^ (2 * (-↑p : ℤ))) := by
  have hsum : Summable (fun γ : TernaryIndex ℕ ↦ ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ)))) :=
    summable_of_sum_le (fun γ ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg γ _))
      (fun S ↦ vage_partial_sum_bound hqp f g hc S)
  exact hsum.congr fun γ ↦ by simp [mul_neg]

private theorem norm_ofCoeff_le_vage {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p))
    {c : TernaryIndex ℕ → ℂ}
    (hc : ∀ γ, ‖c γ‖ ≤ ∑ ν ∈ γ.leFinset,
      if h : ν.Le γ then ‖f.coeff ν‖ * ‖g.coeff (TernaryIndex.subOfLe h)‖ else 0)
    (hsum : Summable (fun γ : TernaryIndex ℕ ↦ ‖c γ‖ ^ 2 * w.val γ ^ (2 * (-↑p : ℤ)))) :
    ‖WeightedHilbert.ofCoeff c hsum‖ ≤ vageConst w (p - q) * ‖f‖ * ‖g‖ := by
  have hsq : ‖WeightedHilbert.ofCoeff c hsum‖ ^ 2 ≤ (vageConst w (p - q) * ‖f‖ * ‖g‖) ^ 2 := by
    rw [WeightedHilbert.norm_sq_neg_eq_tsum]
    have hcongr :
        (∑' γ : TernaryIndex ℕ,
          ‖(WeightedHilbert.ofCoeff c hsum).coeff γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ)))) =
        ∑' γ : TernaryIndex ℕ, ‖c γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ))) :=
      tsum_congr fun γ ↦ by rw [WeightedHilbert.coeff_ofCoeff]
    rw [hcongr]
    exact Real.tsum_le_of_sum_le (fun γ ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg γ _))
      (fun S ↦ vage_partial_sum_bound hqp f g hc S)
  have hrhs : 0 ≤ vageConst w (p - q) * ‖f‖ * ‖g‖ :=
    mul_nonneg (mul_nonneg (vageConst_nonneg w (p - q)) (norm_nonneg f)) (norm_nonneg g)
  nlinarith [norm_nonneg (WeightedHilbert.ofCoeff c hsum)]

/-- Step-level left multiplication `f * g ∈ H_{-p}` for `f ∈ H_{-q}` and `g ∈ H_{-p}`
with `q < p`. -/
def weightedMul {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) :
    WeightedHilbert w (-↑p) :=
  WeightedHilbert.ofCoeff (ternaryConv f.coeff g.coeff)
    (summable_weighted_of_bound hqp f g (norm_ternaryConv_le_sum f.coeff g.coeff))

/-- Step-level right multiplication `g * f ∈ H_{-p}` for `g ∈ H_{-p}` and `f ∈ H_{-q}`
with `q < p`. -/
def weightedMulRight {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (g : WeightedHilbert w (-↑p)) (f : WeightedHilbert w (-↑q)) :
    WeightedHilbert w (-↑p) :=
  WeightedHilbert.ofCoeff (ternaryConv g.coeff f.coeff)
    (summable_weighted_of_bound hqp f g (norm_ternaryConv_swap_le_sum f.coeff g.coeff))

@[simp] theorem coeff_weightedMul {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) (γ : TernaryIndex ℕ) :
    (weightedMul hqp f g).coeff γ = ternaryConv f.coeff g.coeff γ :=
  WeightedHilbert.coeff_ofCoeff _ _ γ

@[simp] theorem coeff_weightedMulRight {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (g : WeightedHilbert w (-↑p)) (f : WeightedHilbert w (-↑q)) (γ : TernaryIndex ℕ) :
    (weightedMulRight hqp g f).coeff γ = ternaryConv g.coeff f.coeff γ :=
  WeightedHilbert.coeff_ofCoeff _ _ γ

/-- Left Våge inequality:
$\|fg\|_{\mathcal{H}_{-p}} \le C_{p-q} \|f\|_{\mathcal{H}_{-q}} \|g\|_{\mathcal{H}_{-p}}$
for $f \in \mathcal{H}_{-q}$, $g \in \mathcal{H}_{-p}$, and $q < p$. -/
theorem norm_weightedMul_le {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) :
    ‖weightedMul hqp f g‖ ≤ vageConst w (p - q) * ‖f‖ * ‖g‖ :=
  norm_ofCoeff_le_vage hqp f g (norm_ternaryConv_le_sum f.coeff g.coeff) _

/-- Right Våge inequality:
$\|gf\|_{\mathcal{H}_{-p}} \le C_{p-q} \|f\|_{\mathcal{H}_{-q}} \|g\|_{\mathcal{H}_{-p}}$
for $f \in \mathcal{H}_{-q}$, $g \in \mathcal{H}_{-p}$, and $q < p$. -/
theorem norm_weightedMulRight_le {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (g : WeightedHilbert w (-↑p)) (f : WeightedHilbert w (-↑q)) :
    ‖weightedMulRight hqp g f‖ ≤ vageConst w (p - q) * ‖f‖ * ‖g‖ :=
  norm_ofCoeff_le_vage hqp f g (norm_ternaryConv_swap_le_sum f.coeff g.coeff) _

/-- Step-level left multiplication as a bounded linear operator on $\mathcal{H}_{-p}$ for fixed
$f \in \mathcal{H}_{-q}$ ($q < p$). -/
def weightedMulLeftCLM {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) :
    WeightedHilbert w (-↑p) →L[ℂ] WeightedHilbert w (-↑p) :=
  LinearMap.mkContinuous
    { toFun := weightedMul hqp f
      map_add' g₁ g₂ := by
        ext γ
        simp only [coeff_weightedMul, WeightedHilbert.coeff_add]
        have h : (g₁ + g₂).coeff = g₁.coeff + g₂.coeff :=
          funext fun ν ↦ WeightedHilbert.coeff_add g₁ g₂ ν
        rw [h, ternaryConv_add_right]
      map_smul' c g := by
        ext γ
        simp only [coeff_weightedMul, WeightedHilbert.coeff_smul, RingHom.id_apply]
        have h : (c • g).coeff = c • g.coeff := funext fun ν ↦ WeightedHilbert.coeff_smul c g ν
        rw [h, ternaryConv_smul_right] }
    (vageConst w (p - q) * ‖f‖)
    (fun g ↦ norm_weightedMul_le hqp f g)

@[simp] theorem weightedMulLeftCLM_apply {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) :
    weightedMulLeftCLM hqp f g = weightedMul hqp f g := by rfl

/-- Step-level right multiplication as a bounded linear operator on $\mathcal{H}_{-p}$ for fixed
$f \in \mathcal{H}_{-q}$ ($q < p$). -/
def weightedMulRightCLM {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) :
    WeightedHilbert w (-↑p) →L[ℂ] WeightedHilbert w (-↑p) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ weightedMulRight hqp g f
      map_add' g₁ g₂ := by
        ext γ
        simp only [coeff_weightedMulRight, WeightedHilbert.coeff_add]
        have h : (g₁ + g₂).coeff = g₁.coeff + g₂.coeff :=
          funext fun ν ↦ WeightedHilbert.coeff_add g₁ g₂ ν
        rw [h, ternaryConv_add_left]
      map_smul' c g := by
        ext γ
        simp only [coeff_weightedMulRight, WeightedHilbert.coeff_smul, RingHom.id_apply]
        have h : (c • g).coeff = c • g.coeff := funext fun ν ↦ WeightedHilbert.coeff_smul c g ν
        rw [h, ternaryConv_smul_left] }
    (vageConst w (p - q) * ‖f‖)
    (fun g ↦ norm_weightedMulRight_le hqp g f)

@[simp] theorem weightedMulRightCLM_apply {w : KondratievWeight} {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) :
    weightedMulRightCLM hqp f g = weightedMulRight hqp g f := by rfl

/-! ### Counterexample to $\|fg\|_{\mathcal{H}_{-p}} = \|gf\|_{\mathcal{H}_{-p}}$ -/

/-- The ternary multi-index $\mathrm{gen}\ 0 + \mathrm{gen}\ 1$ used in the non-commutativity
norm-asymmetry counterexample. -/
def idx01 : TernaryIndex ℕ :=
  TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_gen_gen_of_ne (by decide : (0 : ℕ) ≠ 1))

private theorem idx01_apply (k : ℕ) :
    idx01 k = (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) := by
  simp only [idx01, TernaryIndex.addOfCanAdd_apply, TernaryIndex.gen_apply]
  congr 1 <;> simp [eq_comm]

private theorem ternaryConv_gen01_pair (a₀ a₁ b₀ b₁ : ℂ) (γ : TernaryIndex ℕ) :
    ternaryConv
      (fun ν : TernaryIndex ℕ ↦
        (if ν = TernaryIndex.gen 0 then a₀ else 0) +
        (if ν = TernaryIndex.gen 1 then a₁ else 0))
      (fun μ : TernaryIndex ℕ ↦
        (if μ = TernaryIndex.gen 0 then b₀ else 0) +
        (if μ = TernaryIndex.gen 1 then b₁ else 0)) γ =
      (if γ = TernaryIndex.genSq 0 then a₀ * b₀ else 0) +
      (if γ = TernaryIndex.genSq 1 then a₁ * b₁ else 0) +
      (if γ = idx01 then a₀ * b₁ + omega3 ^ 2 * a₁ * b₀ else 0) := by
  let z : InfiniteTernaryGrassmann :=
    a₀ • TernaryGrassmann.basis (TernaryIndex.gen 0) +
    a₁ • TernaryGrassmann.basis (TernaryIndex.gen 1)
  let w : InfiniteTernaryGrassmann :=
    b₀ • TernaryGrassmann.basis (TernaryIndex.gen 0) +
    b₁ • TernaryGrassmann.basis (TernaryIndex.gen 1)
  have hz : z.coeff = fun ν : TernaryIndex ℕ ↦
      (if ν = TernaryIndex.gen 0 then a₀ else 0) +
      (if ν = TernaryIndex.gen 1 then a₁ else 0) := funext fun ν ↦ by
    simp [z, TernaryGrassmann.coeff_basis, eq_comm]
  have hw : w.coeff = fun μ : TernaryIndex ℕ ↦
      (if μ = TernaryIndex.gen 0 then b₀ else 0) +
      (if μ = TernaryIndex.gen 1 then b₁ else 0) := funext fun μ ↦ by
    simp [w, TernaryGrassmann.coeff_basis, eq_comm]
  rw [← hz, ← hw, ← coeff_mul_eq_ternaryConv]
  have hmul : z * w =
      (a₀ * b₀) • TernaryGrassmann.basis (TernaryIndex.genSq 0) +
      (a₁ * b₁) • TernaryGrassmann.basis (TernaryIndex.genSq 1) +
      (a₀ * b₁ + omega3 ^ 2 * a₁ * b₀) • TernaryGrassmann.basis idx01 := by
    have h00 : TernaryGrassmann.basis (TernaryIndex.gen 0) *
        TernaryGrassmann.basis (TernaryIndex.gen 0) =
        TernaryGrassmann.basis (TernaryIndex.genSq 0) := by
      rw [TernaryGrassmann.basis_mul_basis,
        dite_eq_left (TernaryIndex.canAdd_gen_self 0)]; simp
    have h11 : TernaryGrassmann.basis (TernaryIndex.gen 1) *
        TernaryGrassmann.basis (TernaryIndex.gen 1) =
        TernaryGrassmann.basis (TernaryIndex.genSq 1) := by
      rw [TernaryGrassmann.basis_mul_basis,
        dite_eq_left (TernaryIndex.canAdd_gen_self 1)]; simp
    have h01 : TernaryGrassmann.basis (TernaryIndex.gen 0) *
        TernaryGrassmann.basis (TernaryIndex.gen 1) =
        TernaryGrassmann.basis idx01 := by
      rw [TernaryGrassmann.basis_mul_basis,
        dite_eq_left (TernaryIndex.canAdd_gen_gen_of_ne (by decide : (0 : ℕ) ≠ 1))]
      simp [idx01]
    have h10 : TernaryGrassmann.basis (TernaryIndex.gen 1) *
        TernaryGrassmann.basis (TernaryIndex.gen 0) =
        omega3 ^ 2 • TernaryGrassmann.basis idx01 := by
      rw [TernaryGrassmann.basis_mul_basis,
        dite_eq_left (TernaryIndex.canAdd_gen_gen_of_ne (by decide : (1 : ℕ) ≠ 0)),
        TernaryIndex.sigma_gen_gen_gt (by decide : (0 : ℕ) < 1)]
      have hcomm : TernaryIndex.addOfCanAdd
          (TernaryIndex.canAdd_gen_gen_of_ne (by decide : (1 : ℕ) ≠ 0)) = idx01 := by
        ext k; simp [idx01, add_comm]
      rw [hcomm]
    dsimp only [z, w]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h00, h11, h01, h10,
      add_smul, smul_add]
    have hc1 : b₀ * a₀ = a₀ * b₀ := by ring
    have hc2 : b₁ * a₁ = a₁ * b₁ := by ring
    have hc3 : b₁ * a₀ = a₀ * b₁ := by ring
    have hc4 : b₀ * (a₁ * omega3 ^ 2) = omega3 ^ 2 * a₁ * b₀ := by ring
    rw [hc1, hc2, hc3, hc4]
    abel
  rw [hmul]
  simp only [TernaryGrassmann.coeff_add, TernaryGrassmann.coeff_smul,
    TernaryGrassmann.coeff_basis, mul_ite, mul_one, mul_zero, eq_comm]

/-- Counterexample showing that $\|fg\|_{\mathcal{H}_{-p}} = \|gf\|_{\mathcal{H}_{-p}}$ fails for
every Kondratiev weight $w$ and every $q < p$: for $f = \mathbf{e}^{\mathrm{gen}\ 0} +
\mathbf{e}^{\mathrm{gen}\ 1}$ and $g = \mathbf{e}^{\mathrm{gen}\ 0} +
\omega \mathbf{e}^{\mathrm{gen}\ 1}$, the cross-term at $\mathrm{gen}\ 0 + \mathrm{gen}\ 1$ has
modulus $|-1| = 1$ in $fg$ versus $|2| = 2$ in $gf$, yielding
$\|gf\|_{\mathcal{H}_{-p}}^2 - \|fg\|_{\mathcal{H}_{-p}}^2 =
3 c_{\mathrm{gen}\ 0 + \mathrm{gen}\ 1}^{-2p} > 0$. -/
theorem counterexample_norm_weightedMul_ne_right (w : KondratievWeight) {p q : ℕ} (hqp : q < p) :
    let f : WeightedHilbert w (-↑q) :=
      WeightedHilbert.basis (TernaryIndex.gen 0) + WeightedHilbert.basis (TernaryIndex.gen 1)
    let g : WeightedHilbert w (-↑p) :=
      WeightedHilbert.basis (TernaryIndex.gen 0) +
      omega3 • WeightedHilbert.basis (TernaryIndex.gen 1)
    ‖weightedMulRight hqp g f‖ ^ 2 - ‖weightedMul hqp f g‖ ^ 2 =
      3 * w.val idx01 ^ (-(2 * (p : ℤ))) ∧
    ‖weightedMul hqp f g‖ < ‖weightedMulRight hqp g f‖ ∧
    ‖weightedMul hqp f g‖ ≠ ‖weightedMulRight hqp g f‖ := by
  intro f g
  have hf : f.coeff = fun ν : TernaryIndex ℕ ↦
      (if ν = TernaryIndex.gen 0 then (1 : ℂ) else 0) +
      (if ν = TernaryIndex.gen 1 then (1 : ℂ) else 0) := funext fun ν ↦ by
    simp [f, WeightedHilbert.coeff_basis]
  have hg : g.coeff = fun μ : TernaryIndex ℕ ↦
      (if μ = TernaryIndex.gen 0 then (1 : ℂ) else 0) +
      (if μ = TernaryIndex.gen 1 then omega3 else 0) := funext fun μ ↦ by
    simp [g, WeightedHilbert.coeff_basis]
  have hfg : ∀ γ : TernaryIndex ℕ, (weightedMul hqp f g).coeff γ =
      (if γ = TernaryIndex.genSq 0 then (1 : ℂ) else 0) +
      (if γ = TernaryIndex.genSq 1 then omega3 else 0) +
      (if γ = idx01 then (-1 : ℂ) else 0) := fun γ ↦ by
    rw [coeff_weightedMul, hf, hg, ternaryConv_gen01_pair]
    have hphase : omega3 + omega3 ^ 2 = -1 := by
      linear_combination one_add_omega3_add_sq
    simp only [mul_one, one_mul, hphase]
  have hgf : ∀ γ : TernaryIndex ℕ, (weightedMulRight hqp g f).coeff γ =
      (if γ = TernaryIndex.genSq 0 then (1 : ℂ) else 0) +
      (if γ = TernaryIndex.genSq 1 then omega3 else 0) +
      (if γ = idx01 then (2 : ℂ) else 0) := fun γ ↦ by
    rw [coeff_weightedMulRight, hf, hg, ternaryConv_gen01_pair]
    have hphase : 1 + omega3 ^ 2 * omega3 = (2 : ℂ) := by
      rw [omega3_sq_mul]; norm_num
    simp only [mul_one, hphase]
  have hne0 : idx01 ≠ TernaryIndex.genSq 0 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp [idx01_apply] at this
  have hne1 : idx01 ≠ TernaryIndex.genSq 1 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp [idx01_apply] at this
  have hdiff : ‖weightedMulRight hqp g f‖ ^ 2 - ‖weightedMul hqp f g‖ ^ 2 =
      3 * w.val idx01 ^ (-(2 * (p : ℤ))) := by
    rw [WeightedHilbert.norm_sq_neg_eq_tsum, WeightedHilbert.norm_sq_neg_eq_tsum,
      ← (weightedMulRight hqp g f).summable_coeff_sq_neg.tsum_sub
        (weightedMul hqp f g).summable_coeff_sq_neg]
    have hterm : (fun γ : TernaryIndex ℕ ↦
        ‖(weightedMulRight hqp g f).coeff γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ))) -
        ‖(weightedMul hqp f g).coeff γ‖ ^ 2 * w.val γ ^ (-(2 * (p : ℤ)))) =
        fun γ ↦ if γ = idx01 then 3 * w.val idx01 ^ (-(2 * (p : ℤ))) else 0 := funext fun γ ↦ by
      rw [hfg γ, hgf γ]
      by_cases hγ : γ = idx01
      · subst hγ
        simp only [hne0, hne1, ↓reduceIte, zero_add, norm_neg, norm_one, one_pow]
        norm_num; ring
      · simp only [hγ, ↓reduceIte, add_zero, sub_self]
    rw [hterm, tsum_ite_eq]
  have hpos : 0 < 3 * w.val idx01 ^ (-(2 * (p : ℤ))) := by
    positivity [w.zpow_pos idx01 (-(2 * (p : ℤ)))]
  have hlt : ‖weightedMul hqp f g‖ < ‖weightedMulRight hqp g f‖ := by
    nlinarith [norm_nonneg (weightedMul hqp f g), norm_nonneg (weightedMulRight hqp g f)]
  exact ⟨hdiff, hlt, hlt.ne⟩

/-- Concrete specialization of `counterexample_norm_weightedMul_ne_right` to `expBase3Weight`
at $(q, p) = (0, 1)$. -/
theorem counterexample_norm_weightedMul_ne_right_expBase3 :
    let f : WeightedHilbert expBase3Weight 0 :=
      WeightedHilbert.basis (TernaryIndex.gen 0) + WeightedHilbert.basis (TernaryIndex.gen 1)
    let g : WeightedHilbert expBase3Weight (-1) :=
      WeightedHilbert.basis (TernaryIndex.gen 0) +
      omega3 • WeightedHilbert.basis (TernaryIndex.gen 1)
    ‖weightedMul (by omega : 0 < 1) f g‖ ≠ ‖weightedMulRight (by omega : 0 < 1) g f‖ := by
  simpa using (counterexample_norm_weightedMul_ne_right expBase3Weight (by omega : 0 < 1)).2.2

/-! ### Strong topological algebra structure on $\mathfrak{S}_{-1}$ (``) -/

namespace KondratievDual

variable {w : KondratievWeight}

instance instOne : One (KondratievDual w) where
  one := ⟨oneSeq, ⟨0, by
    refine (summable_of_ne_finset_zero (s := {0}) fun ν hν ↦ ?_)
    have hne : ν ≠ 0 := by simpa using hν
    simp [hne]⟩⟩

@[simp] theorem coeff_one (ν : TernaryIndex ℕ) : (1 : KondratievDual w).coeff ν = oneSeq ν := by
  rfl

instance instMul : Mul (KondratievDual w) where
  mul f g := ⟨ternaryConv f.coeff g.coeff, by
    obtain ⟨q, x, rfl⟩ := f.exists_embedStepCLM_eq
    obtain ⟨p, y, rfl⟩ := g.exists_embedStepCLM_eq
    let r := max p q + 1
    have hqr : q < r := by omega
    have hpr : (-↑r : ℤ) ≤ -↑p := by omega
    let yr : WeightedHilbert w (-↑r) := WeightedHilbert.embedLe w hpr y
    refine ⟨r, ?_⟩
    have hsum := (weightedMul hqr x yr).summable_coeff_sq_neg
    refine hsum.congr fun γ ↦ ?_
    have hcoeff : (weightedMul hqr x yr).coeff γ =
        ternaryConv (embedStepCLM q x).coeff (embedStepCLM p y).coeff γ := by
      rw [coeff_weightedMul]
      have hx : x.coeff = (embedStepCLM q x).coeff :=
        funext fun ν ↦ (coeff_embedStepCLM q x ν).symm
      have hy : yr.coeff = (embedStepCLM p y).coeff := funext fun ν ↦ by simp [yr]
      rw [hx, hy]
    rw [hcoeff]⟩

@[simp] theorem coeff_mul (f g : KondratievDual w) (γ : TernaryIndex ℕ) :
    (f * g).coeff γ = ternaryConv f.coeff g.coeff γ := by rfl

instance instRing : Ring (KondratievDual w) where
  left_distrib f g h := ext fun γ ↦ ternaryConv_add_right f.coeff g.coeff h.coeff γ
  right_distrib f g h := ext fun γ ↦ ternaryConv_add_left f.coeff g.coeff h.coeff γ
  zero_mul f := ext fun γ ↦ ternaryConv_zero_left f.coeff γ
  mul_zero f := ext fun γ ↦ ternaryConv_zero_right f.coeff γ
  mul_assoc f g h := ext fun γ ↦ ternaryConv_assoc f.coeff g.coeff h.coeff γ
  one_mul f := ext fun γ ↦ ternaryConv_one_left f.coeff γ
  mul_one f := ext fun γ ↦ ternaryConv_one_right f.coeff γ

instance instAlgebraComplex : Algebra ℂ (KondratievDual w) :=
  Algebra.ofModule
    (fun c f g ↦ ext fun γ ↦ ternaryConv_smul_left c f.coeff g.coeff γ)
    (fun c f g ↦ ext fun γ ↦ ternaryConv_smul_right c f.coeff g.coeff γ)

@[simp] theorem coeff_algebraMap (c : ℂ) (ν : TernaryIndex ℕ) :
    (algebraMap ℂ (KondratievDual w) c).coeff ν = c * oneSeq ν := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]

@[simp] theorem embedStepCLM_basis_zero (p : ℕ) :
    embedStepCLM (w := w) p (WeightedHilbert.basis 0) = 1 := by
  ext ν
  rw [coeff_embedStepCLM, WeightedHilbert.coeff_basis, coeff_one, oneSeq_apply]

theorem embedStepCLM_embedLe {p q : ℕ} (hqp : q ≤ p) (f : WeightedHilbert w (-↑q)) :
    embedStepCLM p (WeightedHilbert.embedLe w (by omega : (-↑p : ℤ) ≤ -↑q) f) =
      embedStepCLM q f := by
  ext ν; simp

theorem embedStepCLM_weightedMul {p q : ℕ} (hqp : q < p)
    (f : WeightedHilbert w (-↑q)) (g : WeightedHilbert w (-↑p)) :
    embedStepCLM p (weightedMul hqp f g) = embedStepCLM q f * embedStepCLM p g := by
  ext γ
  simp only [coeff_embedStepCLM, coeff_weightedMul, coeff_mul]
  congr 1 <;> (funext ν; simp)

theorem embedStepCLM_weightedMulRight {p q : ℕ} (hqp : q < p)
    (g : WeightedHilbert w (-↑p)) (f : WeightedHilbert w (-↑q)) :
    embedStepCLM p (weightedMulRight hqp g f) = embedStepCLM p g * embedStepCLM q f := by
  ext γ
  simp only [coeff_embedStepCLM, coeff_weightedMulRight, coeff_mul]
  congr 1 <;> (funext ν; simp)

private theorem coeff_embedStepCLM_zero_mk (x : lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2)
    (ν : TernaryIndex ℕ) :
    (embedStepCLM (w := w) 0 ⟨x⟩).coeff ν = x ν := by
  rw [coeff_embedStepCLM, WeightedHilbert.coeff_def]
  simp

/-- Canonical algebra embedding $\mathcal{G}_3 \hookrightarrow \mathfrak{S}_{-1}$. -/
def embedGrassmannToDual (w : KondratievWeight) :
    InfiniteTernaryGrassmann →ₐ[ℂ] KondratievDual w where
  toFun z := embedStepCLM (w := w) 0 ⟨embedToCompletion 2 (by norm_num) z⟩
  map_one' := by
    ext ν
    rw [coeff_embedStepCLM_zero_mk, embedToCompletion_apply, TernaryGrassmann.coeff_one,
      coeff_one, oneSeq_apply]
  map_mul' z₁ z₂ := by
    ext γ
    have hcoeff : ∀ z : InfiniteTernaryGrassmann,
        (embedStepCLM (w := w) 0 ⟨embedToCompletion 2 (by norm_num) z⟩).coeff = z.coeff :=
      fun z ↦ funext fun ν ↦ by rw [coeff_embedStepCLM_zero_mk, embedToCompletion_apply]
    rw [coeff_mul, hcoeff, hcoeff, hcoeff, coeff_mul_eq_ternaryConv]
  map_zero' := by
    ext ν; rw [coeff_embedStepCLM_zero_mk, embedToCompletion_apply, TernaryGrassmann.coeff_zero,
      coeff_zero]
  map_add' z₁ z₂ := by
    ext ν; simp only [coeff_embedStepCLM_zero_mk, embedToCompletion_apply,
      TernaryGrassmann.coeff_add, coeff_add]
  commutes' c := by
    ext ν
    rw [Algebra.algebraMap_eq_smul_one, coeff_embedStepCLM_zero_mk, embedToCompletion_apply,
      TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_one, coeff_algebraMap, oneSeq_apply]

@[simp] theorem coeff_embedGrassmannToDual (z : InfiniteTernaryGrassmann) (ν : TernaryIndex ℕ) :
    (embedGrassmannToDual w z).coeff ν = z.coeff ν := by
  exact (coeff_embedStepCLM_zero_mk _ ν).trans (embedToCompletion_apply 2 (by norm_num) z ν)

theorem embedGrassmannToDual_injective (w : KondratievWeight) :
    Function.Injective (embedGrassmannToDual w) := fun _ _ h ↦
  TernaryGrassmann.ext fun ν ↦ by
    simpa only [coeff_embedGrassmannToDual] using
      congr_arg (fun x : KondratievDual w ↦ x.coeff ν) h

/-- Canonical algebra embedding $\overline{\mathcal{G}}_3^{(1)} \hookrightarrow \mathfrak{S}_{-1}$
factoring through $\mathcal{H}_0(\mathbf{c})$. -/
def embedBanachToDual (w : KondratievWeight) :
    TernaryBanachAlgebra →ₐ[ℂ] KondratievDual w where
  toFun z :=
    embedStepCLM (w := w) 0 ⟨⟨z.toLp, (lp.memℓp z.toLp).of_exponent_ge (by norm_num)⟩⟩
  map_one' := by
    ext ν
    rw [coeff_embedStepCLM_zero_mk, coeff_one, oneSeq_apply]
    change (1 : TernaryBanachAlgebra).toLp ν = _
    rw [TernaryBanachAlgebra.toLp_one, lp.single_apply]
    by_cases h : ν = 0
    · subst h; simp
    · simp [h]
  map_mul' z₁ z₂ := by
    ext γ
    have hcoeff : ∀ z : TernaryBanachAlgebra,
        (embedStepCLM (w := w) 0
          ⟨⟨z.toLp, (lp.memℓp z.toLp).of_exponent_ge (by norm_num)⟩⟩).coeff = z.toLp :=
      fun z ↦ funext fun ν ↦ coeff_embedStepCLM_zero_mk _ ν
    rw [coeff_mul, hcoeff, hcoeff, hcoeff, TernaryBanachAlgebra.toLp_mul_apply]
  map_zero' := by
    ext ν; rw [coeff_embedStepCLM_zero_mk, coeff_zero]; rfl
  map_add' z₁ z₂ := by
    ext ν; simp only [coeff_embedStepCLM_zero_mk, coeff_add]; rfl
  commutes' c := by
    ext ν
    rw [coeff_embedStepCLM_zero_mk, coeff_algebraMap, oneSeq_apply]
    change (algebraMap ℂ TernaryBanachAlgebra c).toLp ν = _
    rw [Algebra.algebraMap_eq_smul_one, TernaryBanachAlgebra.toLp_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, TernaryBanachAlgebra.toLp_one, lp.single_apply]
    by_cases h : ν = 0
    · subst h; simp
    · simp [h]

@[simp] theorem coeff_embedBanachToDual (z : TernaryBanachAlgebra) (ν : TernaryIndex ℕ) :
    (embedBanachToDual w z).coeff ν = z.toLp ν :=
  coeff_embedStepCLM_zero_mk _ ν

theorem embedBanachToDual_injective (w : KondratievWeight) :
    Function.Injective (embedBanachToDual w) := fun _ _ h ↦
  TernaryBanachAlgebra.toLp_injective <| by
    ext ν
    simpa only [coeff_embedBanachToDual] using
      congr_arg (fun x : KondratievDual w ↦ x.coeff ν) h

/-- Universal continuity criterion for linear maps out of $\mathfrak{S}_{-1}$ into any locally
convex space. -/
theorem continuous_linearMap_of_comp {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (ψ : KondratievDual w →ₗ[ℝ] G)
    (hψ : ∀ p : ℕ, Continuous (ψ ∘ embedStepCLM (w := w) p)) : Continuous ψ := by
  refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun p : ℕ ↦ (embedStep (w := w) p).restrictScalars ℝ) ψ).mpr fun p ↦ ?_
  have hfun : (⇑((embedStep (w := w) p).restrictScalars ℝ) :
      WeightedHilbert w (-↑p) → KondratievDual w) = ⇑(embedStepCLM (w := w) p) :=
    funext fun x ↦ ext fun ν ↦ by simp
  rw [hfun]
  exact hψ p

/-- Continuous left multiplication operator $g \mapsto fg$ on $\mathfrak{S}_{-1}$. -/
def leftMulCLM (f : KondratievDual w) : KondratievDual w →L[ℂ] KondratievDual w where
  toLinearMap :=
    { toFun := fun g ↦ f * g
      map_add' := mul_add f
      map_smul' := fun c g ↦ by simp }
  cont := by
    obtain ⟨q, x, rfl⟩ := f.exists_embedStepCLM_eq
    let ψ : KondratievDual w →ₗ[ℝ] KondratievDual w :=
      { toFun := fun g ↦ embedStepCLM q x * g
        map_add' := mul_add _
        map_smul' := fun r g ↦ by
          change embedStepCLM q x * ((r : ℂ) • g) = (r : ℂ) • (embedStepCLM q x * g)
          rw [mul_smul_comm] }
    exact continuous_linearMap_of_comp ψ fun p ↦ by
      let r := max p q + 1
      have hqr : q < r := by omega
      have hpr : (-↑r : ℤ) ≤ -↑p := by omega
      have hcomp : (⇑ψ ∘ ⇑(embedStepCLM (w := w) p)) =
          ⇑((embedStepCLM r).comp
            ((weightedMulLeftCLM hqr x).comp (WeightedHilbert.embedLe w hpr))) := funext fun y ↦ by
        simp only [Function.comp_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.comp_apply, weightedMulLeftCLM_apply,
          embedStepCLM_weightedMul, embedStepCLM_embedLe (by omega : p ≤ r)]
      rw [hcomp]
      exact ((embedStepCLM r).comp
        ((weightedMulLeftCLM hqr x).comp (WeightedHilbert.embedLe w hpr))).continuous

@[simp] theorem leftMulCLM_apply (f g : KondratievDual w) : leftMulCLM f g = f * g := by rfl

/-- Continuous right multiplication operator $f \mapsto fg$ on $\mathfrak{S}_{-1}$. -/
def rightMulCLM (g : KondratievDual w) : KondratievDual w →L[ℂ] KondratievDual w where
  toLinearMap :=
    { toFun := fun f ↦ f * g
      map_add' := fun f₁ f₂ ↦ add_mul f₁ f₂ g
      map_smul' := fun c f ↦ by simp }
  cont := by
    obtain ⟨q, y, rfl⟩ := g.exists_embedStepCLM_eq
    let ψ : KondratievDual w →ₗ[ℝ] KondratievDual w :=
      { toFun := fun f ↦ f * embedStepCLM q y
        map_add' := fun f₁ f₂ ↦ add_mul f₁ f₂ _
        map_smul' := fun r f ↦ by
          change ((r : ℂ) • f) * embedStepCLM q y = (r : ℂ) • (f * embedStepCLM q y)
          rw [smul_mul_assoc] }
    exact continuous_linearMap_of_comp ψ fun p ↦ by
      let r := max p q + 1
      have hqr : q < r := by omega
      have hpr : (-↑r : ℤ) ≤ -↑p := by omega
      have hcomp : (⇑ψ ∘ ⇑(embedStepCLM (w := w) p)) =
          ⇑((embedStepCLM r).comp
            ((weightedMulRightCLM hqr y).comp (WeightedHilbert.embedLe w hpr))) := funext fun x ↦ by
        simp only [Function.comp_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.comp_apply, weightedMulRightCLM_apply,
          embedStepCLM_weightedMulRight, embedStepCLM_embedLe (by omega : p ≤ r)]
      rw [hcomp]
      exact ((embedStepCLM r).comp
        ((weightedMulRightCLM hqr y).comp (WeightedHilbert.embedLe w hpr))).continuous

@[simp] theorem rightMulCLM_apply (g f : KondratievDual w) : rightMulCLM g f = f * g := by rfl

private theorem exists_mul_step_norm_le {k l : ℕ}
    (u : WeightedHilbert w (-↑k)) (v : WeightedHilbert w (-↑l)) :
    ∃ z : WeightedHilbert w (-↑(max k l + 1)),
      embedStepCLM (max k l + 1) z = embedStepCLM k u * embedStepCLM l v ∧
      ‖z‖ ≤ vageConst w 1 * ‖u‖ * ‖v‖ := by
  let m := max k l + 1
  by_cases hkl : k ≤ l
  · have hkm : k < m := by omega
    have hlm : (-↑m : ℤ) ≤ -↑l := by omega
    let vm : WeightedHilbert w (-↑m) := WeightedHilbert.embedLe w hlm v
    refine ⟨weightedMul hkm u vm, ?_, ?_⟩
    · rw [embedStepCLM_weightedMul, embedStepCLM_embedLe (by omega : l ≤ m)]
    · calc
        ‖weightedMul hkm u vm‖
          ≤ vageConst w (m - k) * ‖u‖ * ‖vm‖ := norm_weightedMul_le hkm u vm
        _ ≤ vageConst w 1 * ‖u‖ * ‖v‖ := by
            have hC : vageConst w (m - k) ≤ vageConst w 1 :=
              vageConst_antitone w le_rfl (by omega)
            have hv : ‖vm‖ ≤ ‖v‖ := WeightedHilbert.norm_embedLe_le hlm v
            have h1 : vageConst w (m - k) * ‖u‖ ≤ vageConst w 1 * ‖u‖ :=
              mul_le_mul_of_nonneg_right hC (norm_nonneg u)
            exact mul_le_mul h1 hv (norm_nonneg vm)
              (mul_nonneg (vageConst_nonneg w 1) (norm_nonneg u))
  · have hlm : l < m := by omega
    have hkm : (-↑m : ℤ) ≤ -↑k := by omega
    let um : WeightedHilbert w (-↑m) := WeightedHilbert.embedLe w hkm u
    refine ⟨weightedMulRight hlm um v, ?_, ?_⟩
    · rw [embedStepCLM_weightedMulRight, embedStepCLM_embedLe (by omega : k ≤ m)]
    · calc
        ‖weightedMulRight hlm um v‖
          ≤ vageConst w (m - l) * ‖v‖ * ‖um‖ := norm_weightedMulRight_le hlm um v
        _ ≤ vageConst w 1 * ‖v‖ * ‖u‖ := by
            have hC : vageConst w (m - l) ≤ vageConst w 1 :=
              vageConst_antitone w le_rfl (by omega)
            have hu : ‖um‖ ≤ ‖u‖ := WeightedHilbert.norm_embedLe_le hkm u
            have h1 : vageConst w (m - l) * ‖v‖ ≤ vageConst w 1 * ‖v‖ :=
              mul_le_mul_of_nonneg_right hC (norm_nonneg v)
            exact mul_le_mul h1 hu (norm_nonneg um)
              (mul_nonneg (vageConst_nonneg w 1) (norm_nonneg v))
        _ = vageConst w 1 * ‖u‖ * ‖v‖ := by ring

private theorem embedStepCLM_eq_embedStep (p : ℕ) (x : WeightedHilbert w (-↑p)) :
    embedStepCLM (w := w) p x = embedStep p x :=
  ext fun ν ↦ by simp

private theorem continuousAt_mul_zero :
    ContinuousAt (fun p : KondratievDual w × KondratievDual w ↦ p.1 * p.2) (0, 0) := by
  have : PolynormableSpace ℂ (KondratievDual w) :=
    TauCeti.FinalLocallyConvexTopology.polynormableSpace (embedStep (w := w))
  rw [ContinuousAt, mul_zero,
    (PolynormableSpace.hasBasis_zero_ball ℂ (KondratievDual w)).tendsto_right_iff]
  intro q hq_cont
  have hbound : ∀ m : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ z : WeightedHilbert w (-↑m), q (embedStepCLM m z) ≤ M * ‖z‖ := fun m ↦ by
    have hcomp_cont : Continuous (q.comp (embedStep (w := w) m)) := by
      have hfn : (q.comp (embedStep (w := w) m) : WeightedHilbert w (-↑m) → ℝ) =
          q ∘ embedStepCLM (w := w) m :=
        funext fun z ↦ by simp [Seminorm.comp_apply, embedStepCLM_eq_embedStep]
      rw [hfn]
      exact hq_cont.comp (embedStepCLM m).continuous
    obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace
      (q.comp (embedStep (w := w) m)) hcomp_cont
    refine ⟨(C : ℝ) + 1, by positivity, fun z ↦ ?_⟩
    have hz := hC z
    rw [Seminorm.comp_apply, ← embedStepCLM_eq_embedStep] at hz
    exact hz.trans (by nlinarith [norm_nonneg z])
  choose M hM_pos hM_le using hbound
  let C₁ : ℝ := vageConst w 1
  have hC₁_pos : 0 < C₁ := vageConst_pos w le_rfl
  let a : ℕ → ℝ := fun n ↦ max 1 (2 * C₁ * M (n + 1))
  have ha_ge_one : ∀ n, 1 ≤ a n := fun n ↦ le_max_left _ _
  have ha_pos : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le zero_lt_one (ha_ge_one n)
  let B : Set (KondratievDual w) :=
    ⋃ k : ℕ, embedStepCLM (w := w) k '' Metric.closedBall 0 (a k)⁻¹
  let S : Set (KondratievDual w) := convexHull ℝ B
  have hB_bal : Balanced ℝ B := by
    intro r hr x hx
    rcases mem_smul_set.mp hx with ⟨y, hy, rfl⟩
    rcases mem_iUnion.mp hy with ⟨k, u, hu, rfl⟩
    refine mem_iUnion.mpr ⟨k, r • u, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hr (norm_nonneg u)).trans (by simpa using hu)
    · rw [embedStepCLM_eq_embedStep, embedStepCLM_eq_embedStep]
      exact ((embedStep (w := w) k).restrictScalars ℝ).map_smul r u
  have hS_bal : Balanced ℝ S := hB_bal.convexHull
  have hS_conv : Convex ℝ S := convex_convexHull ℝ B
  have h0_mem_B : (0 : KondratievDual w) ∈ B :=
    mem_iUnion.mpr ⟨0, 0, Metric.mem_closedBall_self (inv_nonneg.mpr (ha_pos 0).le), map_zero _⟩
  have h0_mem_S : (0 : KondratievDual w) ∈ S := subset_convexHull ℝ B h0_mem_B
  have hS_abs : Absorbent ℝ S := by
    rw [absorbent_iff_eventually_nhdsNE_zero]
    intro x
    obtain ⟨k, u, rfl⟩ := x.exists_embedStepCLM_eq
    refine Filter.mem_of_superset
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity :
        (0 : ℝ) < ((‖u‖ + 1) * a k)⁻¹)))
      fun c hc ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hc
    have hnorm : ‖c • u‖ ≤ (a k)⁻¹ := by
      rw [norm_smul]
      have h1 : ‖c‖ * ‖u‖ ≤ ((‖u‖ + 1) * a k)⁻¹ * (‖u‖ + 1) :=
        mul_le_mul hc.le (by linarith) (norm_nonneg u) (by positivity)
      have h2 : ((‖u‖ + 1) * a k)⁻¹ * (‖u‖ + 1) = (a k)⁻¹ := by
        have hne : ‖u‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hmem : embedStepCLM k (c • u) ∈ S :=
      subset_convexHull ℝ B (mem_iUnion.mpr ⟨k, c • u, by simpa using hnorm, rfl⟩)
    rw [embedStepCLM_eq_embedStep] at hmem ⊢
    have hsmul : embedStep k (c • u) = c • embedStep k u :=
      ((embedStep (w := w) k).restrictScalars ℝ).map_smul c u
    rw [hsmul] at hmem
    exact hmem
  let p : Seminorm ℝ (KondratievDual w) := gaugeSeminorm hS_bal hS_conv hS_abs
  have hp_cont : Continuous p := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_bddAbove_image_real]
    intro k
    refine ⟨a k, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hmem : embedStepCLM k ((a k)⁻¹ • u) ∈ S := by
      refine subset_convexHull ℝ B (mem_iUnion.mpr ⟨k, (a k)⁻¹ • u, ?_, rfl⟩)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (ha_pos k).le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (ha_pos k).le) hu
    have hle1 : p (embedStepCLM k ((a k)⁻¹ • u)) ≤ 1 := gauge_le_one_of_mem hmem
    rw [embedStepCLM_eq_embedStep] at hle1
    have hsmul : embedStep k ((a k)⁻¹ • u) = (a k)⁻¹ • embedStep k u :=
      ((embedStep (w := w) k).restrictScalars ℝ).map_smul _ _
    rw [hsmul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos k).le)] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (ha_pos k).le
    rw [← mul_assoc, mul_inv_cancel₀ (ha_pos k).ne', one_mul, mul_one] at hmul
    exact hmul
  have hB_mul : ∀ u ∈ B, ∀ v ∈ B, q (u * v) ≤ (2 : ℝ)⁻¹ := by
    intro x hx y hy
    rcases mem_iUnion.mp hx with ⟨k, u, hu, rfl⟩
    rcases mem_iUnion.mp hy with ⟨l, v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    obtain ⟨z, hz_eq, hz_norm⟩ := exists_mul_step_norm_le u v
    rw [← hz_eq]
    have hM_bound : 2 * C₁ * M (max k l + 1) ≤ a k * a l := by
      by_cases hkl : k ≤ l
      · have hmax : max k l = l := max_eq_right hkl
        rw [hmax]
        calc
          2 * C₁ * M (l + 1) ≤ a l := le_max_right _ _
          _ = 1 * a l := (one_mul _).symm
          _ ≤ a k * a l := mul_le_mul_of_nonneg_right (ha_ge_one k) (ha_pos l).le
      · have hmax : max k l = k := max_eq_left (Nat.le_of_not_le hkl)
        rw [hmax]
        calc
          2 * C₁ * M (k + 1) ≤ a k := le_max_right _ _
          _ = a k * 1 := (mul_one _).symm
          _ ≤ a k * a l := mul_le_mul_of_nonneg_left (ha_ge_one l) (ha_pos k).le
    calc
      q (embedStepCLM (max k l + 1) z)
        ≤ M (max k l + 1) * ‖z‖ := hM_le (max k l + 1) z
      _ ≤ M (max k l + 1) * (C₁ * ‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hz_norm (hM_pos _).le
      _ ≤ M (max k l + 1) * (C₁ * (a k)⁻¹ * (a l)⁻¹) := by
          have h1 : C₁ * ‖u‖ ≤ C₁ * (a k)⁻¹ := mul_le_mul_of_nonneg_left hu hC₁_pos.le
          have h2 : C₁ * ‖u‖ * ‖v‖ ≤ C₁ * (a k)⁻¹ * (a l)⁻¹ :=
            mul_le_mul h1 hv (norm_nonneg v) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (hM_pos _).le
      _ = (2 * C₁ * M (max k l + 1)) / (2 * (a k * a l)) := by field_simp
      _ ≤ (a k * a l) / (2 * (a k * a l)) :=
          div_le_div_of_nonneg_right hM_bound (by positivity)
      _ = (2 : ℝ)⁻¹ := by
          have hab : a k * a l ≠ 0 := (mul_pos (ha_pos k) (ha_pos l)).ne'
          field_simp [hab]; exact div_self hab
  have hq_sum : ∀ {ι : Type} (t : Finset ι) (f : ι → KondratievDual w),
      q (∑ i ∈ t, f i) ≤ ∑ i ∈ t, q (f i) := by
    intro ι t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)
  have hS_mul : ∀ x ∈ S, ∀ y ∈ S, q (x * y) ≤ (2 : ℝ)⁻¹ := by
    intro x hx y hy
    obtain ⟨ι₁, _, α, u, hα_nn, hα_sum, huB, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    obtain ⟨ι₂, _, β, v, hβ_nn, hβ_sum, hvB, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    have hmul_sum :
        (∑ i : ι₁, α i • u i) * (∑ j : ι₂, β j • v j) =
          ∑ i : ι₁, ∑ j : ι₂, (α i * β j) • (u i * v j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((α i : ℂ) • u i) * ((β j : ℂ) • v j) = (((α i * β j : ℝ) : ℂ) • (u i * v j))
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]
    rw [hmul_sum]
    calc
      q (∑ i : ι₁, ∑ j : ι₂, (α i * β j) • (u i * v j))
        ≤ ∑ i : ι₁, q (∑ j : ι₂, (α i * β j) • (u i * v j)) := hq_sum _ _
      _ ≤ ∑ i : ι₁, ∑ j : ι₂, q ((α i * β j) • (u i * v j)) :=
          Finset.sum_le_sum fun i _ ↦ hq_sum _ _
      _ ≤ ∑ i : ι₁, ∑ j : ι₂, (α i * β j) * (2 : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          change q (((α i * β j : ℝ) : ℂ) • (u i * v j)) ≤ _
          rw [map_smul_eq_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (hα_nn i) (hβ_nn j))]
          exact mul_le_mul_of_nonneg_left (hB_mul _ (huB i) _ (hvB j))
            (mul_nonneg (hα_nn i) (hβ_nn j))
      _ = (∑ i : ι₁, α i) * (∑ j : ι₂, β j) * (2 : ℝ)⁻¹ := by
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_mul_sum]
      _ = (2 : ℝ)⁻¹ := by rw [hα_sum, hβ_sum, one_mul, one_mul]
  have hU_mem : p.ball 0 1 ∈ 𝓝 (0 : KondratievDual w) :=
    Seminorm.ball_mem_nhds hp_cont zero_lt_one
  have hprod_mem : p.ball 0 1 ×ˢ p.ball 0 1 ∈ 𝓝 ((0, 0) : KondratievDual w × KondratievDual w) := by
    rw [nhds_prod_eq]; exact prod_mem_prod hU_mem hU_mem
  refine Filter.mem_of_superset hprod_mem fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  have hxS : x ∈ S := setOfPred_gauge_lt_one_subset_self hS_conv h0_mem_S hS_abs
    (by simpa [p, Seminorm.mem_ball_zero] using hx)
  have hyS : y ∈ S := setOfPred_gauge_lt_one_subset_self hS_conv h0_mem_S hS_abs
    (by simpa [p, Seminorm.mem_ball_zero] using hy)
  change x * y ∈ q.ball 0 1
  rw [Seminorm.mem_ball_zero]
  exact (hS_mul x hxS y hyS).trans_lt (by norm_num)

/-- Proposition ``: multiplication on the Kondratiev distribution Silva space
$\mathfrak{S}_{-1}$ is jointly continuous. -/
instance instContinuousMul : ContinuousMul (KondratievDual w) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨f₀, g₀⟩
    have hdecomp : (fun p : KondratievDual w × KondratievDual w ↦ p.1 * p.2) =
        fun p ↦ (p.1 - f₀) * (p.2 - g₀) + rightMulCLM g₀ p.1 + leftMulCLM f₀ p.2 - f₀ * g₀ := by
      ext ⟨f, g⟩
      simp only [rightMulCLM_apply, leftMulCLM_apply]
      noncomm_ring
    rw [hdecomp]
    have hsub : ContinuousAt
        (fun p : KondratievDual w × KondratievDual w ↦ (p.1 - f₀, p.2 - g₀)) (f₀, g₀) :=
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)).continuousAt
    have hmul0 : ContinuousAt
        (fun p : KondratievDual w × KondratievDual w ↦ (p.1 - f₀) * (p.2 - g₀)) (f₀, g₀) :=
      ContinuousAt.comp (g := fun p : KondratievDual w × KondratievDual w ↦ p.1 * p.2)
        (f := fun p : KondratievDual w × KondratievDual w ↦ (p.1 - f₀, p.2 - g₀))
        (by simpa using continuousAt_mul_zero) hsub
    have hlin1 : ContinuousAt
        (fun p : KondratievDual w × KondratievDual w ↦ rightMulCLM g₀ p.1) (f₀, g₀) :=
      ((rightMulCLM g₀).continuous.comp continuous_fst).continuousAt
    have hlin2 : ContinuousAt
        (fun p : KondratievDual w × KondratievDual w ↦ leftMulCLM f₀ p.2) (f₀, g₀) :=
      ((leftMulCLM f₀).continuous.comp continuous_snd).continuousAt
    exact ((hmul0.add hlin1).add hlin2).sub continuousAt_const

/-- $\mathfrak{S}_{-1}$ is a topological ring with respect to its inductive limit topology. -/
instance instIsTopologicalRing : IsTopologicalRing (KondratievDual w) where

end KondratievDual

end
end
end Papers.arxiv_2103_11449
