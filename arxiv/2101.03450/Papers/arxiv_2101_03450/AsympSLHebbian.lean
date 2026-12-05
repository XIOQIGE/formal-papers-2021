module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.BasicProperties
import Papers.arxiv_2101_03450.Existence
import Papers.arxiv_2101_03450.ODETools

/-!
# Asymptotically Stuart–Landau Coupling Gains: Hebbian Exponential Aggregation

Exponential decay of the squared state diameter `stateDiamSqHalf` and asymptotic complete
aggregation for the Lohe hermitian sphere model with adaptive couplings in the asymptotically
Stuart–Landau regime (`IsAsympSLSol`) under the Hebbian coupling law (`hebbianLaw`), formalized
under standard Lean axioms.

## Main declarations

- `asympSL_hebbian_stateDiamSqHalf_le_exp`: quantitative exponential upper bound on
  `stateDiamSqHalf` and global lower bound `κm < κ_{ij}(t)` under an a priori upper bound
  `κ_{ij}(t) ≤ κM` (repaired `P5.1`).
- `asympSL_hebbian_diameter_exp_decay_of_bdd`: existential exponential decay formulation of
  Proposition 5.1 (`P5.1`, repaired for `hebbianLaw`).
- `asympSL_hebbian_diameter_exp_decay`: unconditional initial-data exponential decay of
  `stateDiamSqHalf` and `CompleteAggregation` (`T3.4`).
- `exists_asympSL_hebbian_witness`: concrete non-degenerate `N = 2, d = 1` global trajectory
  witness on `ℍ𝕊¹` with nonzero `lamTilde0` and distinct complex initial states.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 3.2.2 (`T3.4`, `NE-4`, `Y-0`)
  - Section 5.2 (`P5.1`, `NE-5`, `E-7`, `E-8`, `E-8-0`, proof of `T3.4`, lines 1950–2120)

## Formalization Notes

- In `arXiv:2101.03450v1` (`main.tex`, line 1973), Proposition 5.1
  writes `\eqref{E-2}` (the anti-Hebbian system `(5.2)`) in place of the intended Hebbian system
  `\eqref{NE-5}` (`(5.22)`, introduced at line 1952 and used at line 2048 and in Theorem 3.4).
  Here Proposition 5.1 is stated and proved for `hebbianLaw`; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Set Topology
open scoped ComplexConjugate InnerProductSpace

section Proposition5_1

variable {N d : ℕ}

private lemma isClosed_Icc_exists_le_hebbian {ι : Type*} [Finite ι]
    {f : ι → ℝ → ℝ} {b C : ℝ} (hf : ∀ p, ContinuousOn (f p) (Icc 0 b)) :
    IsClosed {t ∈ Icc 0 b | ∃ p : ι, f p t ≤ C} := by
  have heq : {t ∈ Icc 0 b | ∃ p : ι, f p t ≤ C} =
      ⋃ p : ι, (Icc 0 b ∩ {t | f p t ≤ C}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_and_left]
  rw [heq]
  exact isClosed_iUnion_of_finite fun p ↦
    (hf p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

private lemma inv_nat_mul_sum_const [NeZero N] (c : ℝ) :
    (N : ℝ)⁻¹ * ∑ _k : Fin N, c = c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN_ne, one_mul]

/-- Pointwise Riccati differential inequality for `pairDistSqHalf` at any diameter-maximizing
pair `(i, j)` when `κm ≤ κ_{ab}(t) ≤ κM`. -/
private lemma pairDistSqHalf_deriv_riccati_le [NeZero N] {γ μ κm κM lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 < γ) (hκm : 0 < κm)
    (hsol : IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    {t : ℝ} (ht : t > 0)
    (hκ_lo : ∀ a b : Fin N, κm ≤ κ a b t)
    (hκ_hi : ∀ a b : Fin N, κ a b t ≤ κM)
    {i j : Fin N}
    (hmax : pairDistSqHalf (fun l ↦ z l t) i j = stateDiamSqHalf (fun l ↦ z l t)) :
    (-(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
            κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
            pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t - κ j k t) *
            (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k) +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
            lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j)) ≤
      -2 * (2 * κm - κM - 4 * |lamTilde0|) * stateDiamSqHalf (fun l ↦ z l t) +
        2 * κM * stateDiamSqHalf (fun l ↦ z l t) ^ 2 := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  have hsol' := hsol
  rw [isAsympSLSol_iff] at hsol'
  obtain ⟨_, _, hlam_cont, _, _, hlam_deriv⟩ := hsol'
  have hN_inv_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  set D : ℝ := stateDiamSqHalf (fun l ↦ z l t)
  have hD_nn : 0 ≤ D := stateDiamSqHalf_nonneg (fun l ↦ z l t)
  have hκM_ge_κm : κm ≤ κM := le_trans (hκ_lo 0 0) (hκ_hi 0 0)
  have hκ_nn : ∀ a b : Fin N, 0 ≤ κ a b t := fun a b ↦ le_trans hκm.le (hκ_lo a b)
  have hJ21 : -(N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j ≤ -2 * κm * D := by
    rw [hmax]
    have hsum_ge : ∑ _k : Fin N, (2 * κm * D) ≤ ∑ k : Fin N, (κ i k t + κ j k t) * D :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (by linarith [hκ_lo i k, hκ_lo j k]) hD_nn
    have hm := mul_le_mul_of_nonneg_left hsum_ge hN_inv_nn
    rw [inv_nat_mul_sum_const] at hm
    linarith
  have hJ22 : (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
        κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
        pairDistSqHalf (fun l ↦ z l t) i j ≤ 2 * κM * D ^ 2 := by
    rw [hmax]
    have hsum_le : ∑ k : Fin N,
          (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
            κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) * D ≤
        ∑ _k : Fin N, (2 * κM * D ^ 2) := Finset.sum_le_sum fun k _ ↦ by
      have hik := mul_le_mul (hκ_hi i k) (pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l t) i k)
        (pairDistSqHalf_nonneg _ _ _) (le_trans hκm.le hκM_ge_κm)
      have hjk := mul_le_mul (hκ_hi j k) (pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l t) j k)
        (pairDistSqHalf_nonneg _ _ _) (le_trans hκm.le hκM_ge_κm)
      have h2 := mul_le_mul_of_nonneg_right (by linarith [hκ_nn i k] :
        κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
          κ j k t * pairDistSqHalf (fun l ↦ z l t) j k ≤ 2 * κM * D) hD_nn
      linarith [show (2 * κM * D) * D = 2 * κM * D ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsum_le hN_inv_nn
    rwa [inv_nat_mul_sum_const] at hm
  have hJ23 : (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k t - κ j k t) *
        (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k) ≤
      2 * (κM - κm) * D := by
    have hsum_le : ∑ k : Fin N,
          (κ i k t - κ j k t) *
            (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k) ≤
        ∑ _k : Fin N, (2 * (κM - κm) * D) := Finset.sum_le_sum fun k _ ↦ by
      have hκ_abs : |κ i k t - κ j k t| ≤ κM - κm :=
        abs_le.mpr ⟨by linarith [hκ_lo i k, hκ_hi j k], by linarith [hκ_hi i k, hκ_lo j k]⟩
      have hD_abs : |pairDistSqHalf (fun l ↦ z l t) j k -
          pairDistSqHalf (fun l ↦ z l t) i k| ≤ 2 * D := abs_le.mpr
        ⟨by linarith [pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l t) i k,
            pairDistSqHalf_nonneg (fun l ↦ z l t) j k],
          by linarith [pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l t) j k,
            pairDistSqHalf_nonneg (fun l ↦ z l t) i k]⟩
      have hp := mul_le_mul hκ_abs hD_abs (abs_nonneg _) (sub_nonneg.mpr hκM_ge_κm)
      rw [← abs_mul] at hp
      linarith [le_abs_self ((κ i k t - κ j k t) *
        (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k))]
    have hm := mul_le_mul_of_nonneg_left hsum_le hN_inv_nn
    rwa [inv_nat_mul_sum_const] at hm
  have hI_le : ∀ a b : Fin N, |imPair (fun l ↦ z l t) a b| ≤ Real.sqrt (2 * D) := fun a b ↦ by
    calc |imPair (fun l ↦ z l t) a b|
        ≤ Real.sqrt (2 * (1 - rePair (fun l ↦ z l t) a b)) :=
          abs_imPair_le_sqrt (z := fun l ↦ z l t) (hnorm a t ht.le) (hnorm b t ht.le)
      _ = Real.sqrt (2 * pairDistSqHalf (fun l ↦ z l t) a b) := by
          rw [pairDistSqHalf_eq_one_sub_rePair (z := fun l ↦ z l t)
            (hnorm a t ht.le) (hnorm b t ht.le)]
      _ ≤ Real.sqrt (2 * D) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l t) a b) (by norm_num))
  have hlam_abs : ∀ a b : Fin N, |lamTilde a b t| ≤ |lamTilde0| := fun a b ↦ by
    have hode := linear_ode_eq_exp (γ := γ) (hlam_cont a b)
      (fun s hs ↦ (hlam_deriv a b s hs).congr_deriv (by ring)) t ht.le
    rw [hode, hlam0 a b, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hexp_le (abs_nonneg lamTilde0)]
  have hJ24 : (N : ℝ)⁻¹ * ∑ k : Fin N,
      2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
        lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j) ≤
      8 * |lamTilde0| * D := by
    have hprod_bound : ∀ a b : Fin N,
        |lamTilde a b t| * (|imPair (fun l ↦ z l t) b a| * |imPair (fun l ↦ z l t) i j|) ≤
          2 * |lamTilde0| * D := fun a b ↦ by
      have hIp : |imPair (fun l ↦ z l t) b a| * |imPair (fun l ↦ z l t) i j| ≤ 2 * D := by
        calc |imPair (fun l ↦ z l t) b a| * |imPair (fun l ↦ z l t) i j|
            ≤ Real.sqrt (2 * D) * Real.sqrt (2 * D) :=
              mul_le_mul (hI_le b a) (hI_le i j) (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 * D := Real.mul_self_sqrt (by positivity)
      linarith [mul_le_mul (hlam_abs a b) hIp (by positivity) (abs_nonneg _)]
    have hsum_le : ∑ k : Fin N,
          2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
            lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j) ≤
        ∑ _k : Fin N, (8 * |lamTilde0| * D) := Finset.sum_le_sum fun k _ ↦ by
      have ht1 : lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j ≤
          2 * |lamTilde0| * D := by
        have hb := hprod_bound j k
        have heq_im : |imPair (fun l ↦ z l t) j k| = |imPair (fun l ↦ z l t) k j| := by
          rw [imPair_antisymm (fun l ↦ z l t) j k, abs_neg]
        rw [← heq_im, ← mul_assoc, ← abs_mul, ← abs_mul] at hb
        exact (le_abs_self _).trans hb
      have ht2 : lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j ≤
          2 * |lamTilde0| * D := by
        have hb := hprod_bound i k
        rw [← mul_assoc, ← abs_mul, ← abs_mul] at hb
        exact (le_abs_self _).trans hb
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_le hN_inv_nn
    rwa [inv_nat_mul_sum_const] at hm
  linarith

/-- Quantitative exponential diameter decay for `IsAsympSLSol` under `hebbianLaw`: with
`Γtilde = 0`, uniform initial `lamTilde0`, `κM / 2 + 2 |lamTilde0| < κm`,
`κm ≤ (2 μ / γ) * ((κM - κm + 2 |lamTilde0|) / κM)`, initial bounds `κm < κ_{ij}(0)` and
`stateDiamSqHalf (z · 0) < (2 κm - 4 |lamTilde0|) / κM - 1`, and the a priori bound
`κ_{ij}(t) ≤ κM`, all gains stay strictly above `κm` on `[0, ∞)` and `stateDiamSqHalf` decays
exponentially at rate `2 * (2 * κm - κM - 4 * |lamTilde0|) - 2 * κM * D(0) > 0`. -/
theorem asympSL_hebbian_stateDiamSqHalf_le_exp [NeZero N] {γ μ κm κM lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hκm : 0 < κm) (hκM : 0 < κM)
    (hparam1 : κM / 2 + 2 * |lamTilde0| < κm)
    (hparam2 : κm ≤ (2 * μ / γ) * ((κM - κm + 2 * |lamTilde0|) / κM))
    (hsol : IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hκ0_gt : ∀ i j : Fin N, κm < κ i j 0)
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < (2 * κm - 4 * |lamTilde0|) / κM - 1)
    (hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM) :
    (∀ t ≥ 0,
      stateDiamSqHalf (fun j ↦ z j t) ≤
        stateDiamSqHalf (fun j ↦ z j 0) *
          Real.exp (-(2 * (2 * κm - κM - 4 * |lamTilde0|) -
            2 * κM * stateDiamSqHalf (fun j ↦ z j 0)) * t)) ∧
    (∀ t ≥ 0, ∀ i j : Fin N, κm < κ i j t) := by
  have hsol' := hsol
  rw [isAsympSLSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, _, _, hκ_deriv, _⟩ := hsol'
  set α : ℝ := 2 * (2 * κm - κM - 4 * |lamTilde0|)
  set β : ℝ := 2 * κM
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hratio_eq : α / β = (2 * κm - 4 * |lamTilde0|) / κM - 1 := by
    rw [div_eq_iff hβ_pos.ne']
    have hmul : ((2 * κm - 4 * |lamTilde0|) / κM - 1) * (2 * κM) =
        2 * ((2 * κm - 4 * |lamTilde0|) / κM * κM) - 2 * κM := by ring
    dsimp [α, β]
    rw [hmul, div_mul_cancel₀ _ hκM.ne']
    ring
  have hD0_lt_ratio : stateDiamSqHalf (fun j ↦ z j 0) < α / β := by rwa [hratio_eq]
  have hf_cont : ∀ p : Fin N × Fin N,
      ContinuousOn (fun t ↦ pairDistSqHalf (fun l ↦ z l t) p.1 p.2) (Ici 0) := fun p ↦ by
    have heq : (fun t ↦ pairDistSqHalf (fun l ↦ z l t) p.1 p.2) =
        fun t ↦ ‖z p.1 t - z p.2 t‖ ^ 2 / 2 := by
      ext t; exact pairDistSqHalf_apply (fun l ↦ z l t) p.1 p.2
    rw [heq]
    exact (((hz_cont p.1).sub (hz_cont p.2)).norm.pow 2).div_const 2
  let f' : Fin N × Fin N → ℝ → ℝ := fun p t ↦
    -(N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ p.1 k t + κ p.2 k t) * pairDistSqHalf (fun l ↦ z l t) p.1 p.2 +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ p.1 k t * pairDistSqHalf (fun l ↦ z l t) p.1 k +
          κ p.2 k t * pairDistSqHalf (fun l ↦ z l t) p.2 k) *
          pairDistSqHalf (fun l ↦ z l t) p.1 p.2 +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ p.1 k t - κ p.2 k t) *
          (pairDistSqHalf (fun l ↦ z l t) p.2 k - pairDistSqHalf (fun l ↦ z l t) p.1 k) +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        2 * (lamTilde p.2 k t * imPair (fun l ↦ z l t) p.2 k *
            imPair (fun l ↦ z l t) p.1 p.2 +
          lamTilde p.1 k t * imPair (fun l ↦ z l t) k p.1 *
            imPair (fun l ↦ z l t) p.1 p.2)
  have hF0_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ pairDistSqHalf (fun l ↦ z l 0) p.1 p.2) := by
    rw [← stateDiamSqHalf_def]; exact stateDiamSqHalf_nonneg _
  have hF0_lt : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ pairDistSqHalf (fun l ↦ z l 0) p.1 p.2) < α / β := by
    rw [← stateDiamSqHalf_def]; exact hD0_lt_ratio
  have hbarrier_on_Icc : ∀ b ≥ 0, (∀ s ∈ Icc 0 b, ∀ a c : Fin N, κm ≤ κ a c s) →
      ∀ s ∈ Icc 0 b,
        stateDiamSqHalf (fun j ↦ z j s) ≤
          stateDiamSqHalf (fun j ↦ z j 0) *
            Real.exp (-(α - β * stateDiamSqHalf (fun j ↦ z j 0)) * s) := by
    intro b hb hκ_lo_on s hs
    have h := finset_sup_riccati_le_exp (ι := Fin N × Fin N)
      (f := fun p t ↦ pairDistSqHalf (fun l ↦ z l t) p.1 p.2) (f' := f')
      hb hα_pos hβ_pos (fun p ↦ (hf_cont p).mono Icc_subset_Ici_self)
      (fun p t ht ↦ hasDerivAt_pairDistSqHalf_asympSL hsol hz0 p.1 p.2 ht.1)
      hF0_nn hF0_lt
      (fun t ht p hp ↦ by
        rw [← stateDiamSqHalf_def] at hp ⊢
        have hr := pairDistSqHalf_deriv_riccati_le hγ hκm hsol hz0 hlam0 ht.1
          (hκ_lo_on t (Ioc_subset_Icc_self ht)) (hκ_bdd t ht.1.le) hp
        dsimp only [f']
        have hcoef : -α * stateDiamSqHalf (fun l ↦ z l t) +
            β * stateDiamSqHalf (fun l ↦ z l t) ^ 2 =
            -2 * (2 * κm - κM - 4 * |lamTilde0|) * stateDiamSqHalf (fun l ↦ z l t) +
              2 * κM * stateDiamSqHalf (fun l ↦ z l t) ^ 2 := by dsimp only [α, β]; ring
        linarith) s hs
    rwa [← stateDiamSqHalf_def, ← stateDiamSqHalf_def] at h
  have hκ_gt_all : ∀ t ≥ 0, ∀ i j : Fin N, κm < κ i j t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, i₀, j₀, hij₀⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 t₀ | ∃ p : Fin N × Fin N, κ p.1 p.2 t ≤ κm}
    have hS_ne : S.Nonempty := ⟨t₀, right_mem_Icc.mpr ht₀, (i₀, j₀), hij₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc_exists_le_hebbian fun p ↦ (hκ_cont p.1 p.2).mono Icc_subset_Ici_self
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have h0_not : (0 : ℝ) ∉ S := by rintro ⟨_, ⟨i, j⟩, hij⟩; linarith [hκ0_gt i j]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hbefore : ∀ s ∈ Ico 0 t₁, ∀ a b : Fin N, κm < κ a b s := by
      intro s hs a b
      by_contra hle; push Not at hle
      have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le ht₁_mem.1.2⟩, (a, b), hle⟩
      linarith [csInf_le hS_bdd hsS, hs.2]
    have hκ_ge_Icc : ∀ s ∈ Icc 0 t₁, ∀ a b : Fin N, κm ≤ κ a b s := by
      intro s hs a b
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hwithin : ContinuousWithinAt (κ a b) (Icc 0 t₁) t₁ :=
          ((hκ_cont a b).mono Icc_subset_Ici_self) t₁ (right_mem_Icc.mpr ht₁_pos.le)
        have hlim : Tendsto (κ a b) (𝓝[<] t₁) (𝓝 (κ a b t₁)) :=
          hwithin.mono_of_mem_nhdsWithin (by
            filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr using ⟨hr.1.le, hr.2.le⟩)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩ a b).le
      · exact (hbefore s ⟨hs.1, hlt⟩ a b).le
    have hD_decay := hbarrier_on_Icc t₁ ht₁_pos.le hκ_ge_Icc
    have hr_pos : 0 < α - β * stateDiamSqHalf (fun j ↦ z j 0) := by
      have := (lt_div_iff₀ hβ_pos).mp hD0_lt_ratio; linarith
    have hD_le_D0 : ∀ s ∈ Icc 0 t₁,
        stateDiamSqHalf (fun j ↦ z j s) ≤ stateDiamSqHalf (fun j ↦ z j 0) := fun s hs ↦ by
      have hexp_le : Real.exp (-(α - β * stateDiamSqHalf (fun j ↦ z j 0)) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      calc stateDiamSqHalf (fun j ↦ z j s)
          ≤ stateDiamSqHalf (fun j ↦ z j 0) *
              Real.exp (-(α - β * stateDiamSqHalf (fun j ↦ z j 0)) * s) := hD_decay s hs
        _ ≤ stateDiamSqHalf (fun j ↦ z j 0) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (stateDiamSqHalf_nonneg _)
        _ = stateDiamSqHalf (fun j ↦ z j 0) := mul_one _
    obtain ⟨⟨i, j⟩, hij_le⟩ := ht₁_mem.2
    set c_lo : ℝ := 2 * μ * ((κM - κm + 2 * |lamTilde0|) / κM)
    have hκ_lo_t1 := linear_ode_const_lower_Icc hγ.ne'
      ((hκ_cont i j).mono Icc_subset_Ici_self) (fun s hs ↦ hκ_deriv i j s hs.1) (c := c_lo)
      (fun s hs ↦ by
        have hDij_le : pairDistSqHalf (fun l ↦ z l s) i j ≤
            (2 * κm - 4 * |lamTilde0|) / κM - 1 :=
          (pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l s) i j).trans
            ((hD_le_D0 s (Ioo_subset_Icc_self hs)).trans hD0.le)
        have halg : 1 - ((2 * κm - 4 * |lamTilde0|) / κM - 1) =
            2 * ((κM - κm + 2 * |lamTilde0|) / κM) := by
          rw [← mul_div_assoc, eq_div_iff hκM.ne']
          calc (1 - ((2 * κm - 4 * |lamTilde0|) / κM - 1)) * κM
              = 2 * κM - (2 * κm - 4 * |lamTilde0|) / κM * κM := by ring
            _ = 2 * (κM - κm + 2 * |lamTilde0|) := by
                rw [div_mul_cancel₀ _ hκM.ne']; ring
        have hheb : 2 * ((κM - κm + 2 * |lamTilde0|) / κM) ≤ hebbianLaw (z i s) (z j s) := by
          rw [← halg, hebbianLaw_apply]
          rw [pairDistSqHalf_apply] at hDij_le
          linarith
        have hm := mul_le_mul_of_nonneg_left hheb hμ.le
        dsimp [c_lo]; linarith)
      t₁ (right_mem_Icc.mpr ht₁_pos.le)
    rw [sub_zero] at hκ_lo_t1
    have hc_div_ge : κm ≤ c_lo / γ := by
      have heq : c_lo / γ = (2 * μ / γ) * ((κM - κm + 2 * |lamTilde0|) / κM) := by
        dsimp [c_lo]; ring
      rwa [heq]
    have hexp_pos : 0 < Real.exp (-γ * t₁) := Real.exp_pos _
    have hexp_lt_one : Real.exp (-γ * t₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1 := mul_lt_mul_of_pos_right (hκ0_gt i j) hexp_pos
    have h2 := mul_le_mul_of_nonneg_right hc_div_ge (by linarith : 0 ≤ 1 - Real.exp (-γ * t₁))
    linarith
  refine ⟨fun t ht ↦ ?_, hκ_gt_all⟩
  exact hbarrier_on_Icc t ht (fun s hs a b ↦ (hκ_gt_all s hs.1 a b).le) t (right_mem_Icc.mpr ht)

/-- Existential exponential diameter decay under `hebbianLaw`: under the hypotheses of
`asympSL_hebbian_stateDiamSqHalf_le_exp`, there exist positive constants `D₂ > 0` and `D₃ > 0`
such that `stateDiamSqHalf (fun j ↦ z j t) ≤ D₂ * exp (-D₃ * t)` for all `t > 0`. -/
theorem asympSL_hebbian_diameter_exp_decay_of_bdd [NeZero N] {γ μ κm κM lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hκm : 0 < κm) (hκM : 0 < κM)
    (hparam1 : κM / 2 + 2 * |lamTilde0| < κm)
    (hparam2 : κm ≤ (2 * μ / γ) * ((κM - κm + 2 * |lamTilde0|) / κM))
    (hsol : IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hκ0_gt : ∀ i j : Fin N, κm < κ i j 0)
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < (2 * κm - 4 * |lamTilde0|) / κM - 1)
    (hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM) :
    ∃ D₂ > 0, ∃ D₃ > 0,
      ∀ t > 0, stateDiamSqHalf (fun j ↦ z j t) ≤ D₂ * Real.exp (-D₃ * t) := by
  have hquant := (asympSL_hebbian_stateDiamSqHalf_le_exp hγ hμ hκm hκM hparam1 hparam2
    hsol hz0 hlam0 hκ0_gt hD0 hκ_bdd).1
  set D0 : ℝ := stateDiamSqHalf (fun j ↦ z j 0)
  have hD0_nn : 0 ≤ D0 := stateDiamSqHalf_nonneg _
  set D₃ : ℝ := 2 * (2 * κm - κM - 4 * |lamTilde0|) - 2 * κM * D0
  have hD₃_pos : 0 < D₃ := by
    have hmul := (lt_div_iff₀ hκM).mp
      (by linarith [hD0] : D0 + 1 < (2 * κm - 4 * |lamTilde0|) / κM)
    dsimp [D₃]; linarith
  refine ⟨D0 + 1, by linarith, D₃, hD₃_pos, fun t ht ↦ ?_⟩
  exact (hquant t ht.le).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end Proposition5_1

section Theorem3_4AndWitness

variable {N d : ℕ}

/-- Exponential diameter decay and complete aggregation for the Hebbian asymptotically
Stuart–Landau system: when `γ > 0`, `μ > 0`, `Γtilde = 0`, initial `lamTilde` is uniform
(`lamTilde0`), and `κ_const` satisfies `2 |lamTilde0| < κ_const < min (μ/γ) (inf κ⁰)`,
`max (sup κ⁰) (μ/γ) ≤ 2 μ (κ_const - 2 |lamTilde0|) / (2 μ - γ κ_const)`, and
`stateDiamSqHalf (z · 0) < 1 - (γ / μ) * κ_const`, `stateDiamSqHalf` decays exponentially on
`(0, ∞)` and `CompleteAggregation z` holds. -/
theorem asympSL_hebbian_diameter_exp_decay [NeZero N] {γ μ lamTilde0 κ_const : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    (hsol : IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hκ_gt_lam : 2 * |lamTilde0| < κ_const)
    (hκ_lt : κ_const < min (μ / γ)
      (Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0))
    (hκ_max : max (Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (μ / γ) ≤
      2 * μ * (κ_const - 2 * |lamTilde0|) / (2 * μ - γ * κ_const))
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 1 - (γ / μ) * κ_const) :
    (∃ C₂ > 0, ∃ C₃ > 0,
      ∀ t > 0, stateDiamSqHalf (fun j ↦ z j t) ≤ C₂ * Real.exp (-C₃ * t)) ∧
    CompleteAggregation z := by
  have hsol' := hsol
  rw [isAsympSLSol_iff] at hsol'
  obtain ⟨_, hκ_cont, _, _, hκ_deriv, _⟩ := hsol'
  have hκ_lt_ratio : κ_const < μ / γ := (lt_min_iff.mp hκ_lt).1
  have hκ_lt_inf : κ_const <
      Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0 :=
    (lt_min_iff.mp hκ_lt).2
  have hγ_mul_lt : γ * κ_const < μ := by
    have hm := (lt_div_iff₀ hγ).mp hκ_lt_ratio; linarith
  have hdenom_pos : 0 < 2 * μ - γ * κ_const := by linarith
  have hnum_diff_pos : 0 < κ_const - 2 * |lamTilde0| := by linarith
  have hκm_pos : 0 < κ_const := by linarith [abs_nonneg lamTilde0]
  set κM : ℝ := 2 * μ * (κ_const - 2 * |lamTilde0|) / (2 * μ - γ * κ_const)
  have hκM_pos : 0 < κM := div_pos (by positivity) hdenom_pos
  have hκM_mul : κM * (2 * μ - γ * κ_const) = 2 * μ * (κ_const - 2 * |lamTilde0|) :=
    div_mul_cancel₀ _ hdenom_pos.ne'
  have hparam1 : κM / 2 + 2 * |lamTilde0| < κ_const := by
    have hprod_pos : 0 < 2 * (κ_const - 2 * |lamTilde0|) * (μ - γ * κ_const) :=
      mul_pos (by linarith) (by linarith)
    have hident : 2 * (κ_const - (κM / 2 + 2 * |lamTilde0|)) * (2 * μ - γ * κ_const) =
        2 * (κ_const - 2 * |lamTilde0|) * (μ - γ * κ_const) := by linarith [hκM_mul]
    nlinarith
  have hparam2 : κ_const ≤ (2 * μ / γ) * ((κM - κ_const + 2 * |lamTilde0|) / κM) := by
    have hpoly : (2 * μ * (κM - κ_const + 2 * |lamTilde0|) - γ * κ_const * κM) *
        (2 * μ - γ * κ_const) = 0 := by
      calc (2 * μ * (κM - κ_const + 2 * |lamTilde0|) - γ * κ_const * κM) *
            (2 * μ - γ * κ_const)
          = (2 * μ - γ * κ_const) * (κM * (2 * μ - γ * κ_const)) -
              2 * μ * (κ_const - 2 * |lamTilde0|) * (2 * μ - γ * κ_const) := by ring
        _ = 0 := by rw [hκM_mul]; ring
    have hrel : 2 * μ * (κM - κ_const + 2 * |lamTilde0|) = γ * κ_const * κM := by
      rcases mul_eq_zero.mp hpoly with h0 | h0
      · linarith
      · exfalso; exact hdenom_pos.ne' h0
    have heq : (2 * μ / γ) * ((κM - κ_const + 2 * |lamTilde0|) / κM) = κ_const := by
      rw [div_mul_div_comm, hrel, mul_comm γ, mul_assoc,
        div_eq_iff (mul_ne_zero hγ.ne' hκM_pos.ne')]
    linarith
  have hκ0_gt : ∀ i j : Fin N, κ_const < κ i j 0 := fun i j ↦
    (Finset.lt_inf'_iff _).mp hκ_lt_inf (i, j) (Finset.mem_univ _)
  have hD0_rewrite : (2 * κ_const - 4 * |lamTilde0|) / κM - 1 = 1 - (γ / μ) * κ_const := by
    have h1 : (2 * κ_const - 4 * |lamTilde0|) / κM = (2 * μ - γ * κ_const) / μ := by
      rw [div_eq_div_iff hκM_pos.ne' hμ.ne']
      linarith [hκM_mul]
    rw [h1, sub_div, mul_div_cancel_right₀ _ hμ.ne', div_mul_eq_mul_div]
    ring
  have hD0' : stateDiamSqHalf (fun j ↦ z j 0) < (2 * κ_const - 4 * |lamTilde0|) / κM - 1 := by
    rwa [hD0_rewrite]
  have hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM := fun t ht i j ↦ by
    have hup := linear_ode_const_upper hγ.ne' (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
      (C := μ) (fun s _ ↦ by
        have hheb_le : hebbianLaw (z i s) (z j s) ≤ 1 := by
          rw [hebbianLaw_apply]
          have : 0 ≤ ‖z i s - z j s‖ ^ 2 / 2 := by positivity
          linarith
        nlinarith) t ht
    set M0 : ℝ := max (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (μ / γ)
    have hκ0_le : κ i j 0 ≤ M0 := le_trans
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (Finset.mem_univ (i, j)))
      (le_max_left _ _)
    have hμγ_le : μ / γ ≤ M0 := le_max_right _ _
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    have hexp_le_one : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hconv1 := mul_le_mul_of_nonneg_right hκ0_le hexp_pos.le
    have hconv2 := mul_le_mul_of_nonneg_right hμγ_le (by linarith : 0 ≤ 1 - Real.exp (-γ * t))
    linarith [hκ_max]
  obtain ⟨C₂, hC₂, C₃, hC₃, hdecay⟩ := asympSL_hebbian_diameter_exp_decay_of_bdd
    hγ hμ hκm_pos hκM_pos hparam1 hparam2 hsol hz0 hlam0 hκ0_gt hD0' hκ_bdd
  refine ⟨⟨C₂, hC₂, C₃, hC₃, hdecay⟩, completeAggregation_of_tendsto_stateDiamSqHalf ?_⟩
  have hexp0 : Tendsto (fun t : ℝ ↦ C₂ * Real.exp (-C₃ * t)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₃))
    simpa using h0.const_mul C₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _ using
      stateDiamSqHalf_nonneg (fun j ↦ z j t)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hdecay t ht

/-- Concrete `N = 2, d = 1` global trajectory witness on the two-dimensional complex sphere `ℍ𝕊¹`
with nonzero `lamTilde0 = 1 / 20`, `κ_const = 4 / 5`, `κ0 = 1`, and distinct complex initial states
`z0 0 = !₂[1, 0]`, `z0 1 = !₂[9/10, √(19/100) i]`, jointly satisfying all hypotheses of
`asympSL_hebbian_diameter_exp_decay` and exhibiting exponential diameter decay and
`CompleteAggregation`. -/
theorem exists_asympSL_hebbian_witness :
    ∃ (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin (1 + 1)))
      (κ lamTilde : Fin 2 → Fin 2 → ℝ → ℝ)
      (lamTilde0 κ_const : ℝ),
      lamTilde0 ≠ 0 ∧
      z 0 0 ≠ z 1 0 ∧
      IsAsympSLSol 1 1 hebbianLaw (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j : Fin 2, ‖z j 0‖ = 1) ∧
      (∀ i j : Fin 2, lamTilde i j 0 = lamTilde0) ∧
      2 * |lamTilde0| < κ_const ∧
      κ_const < min (1 / 1)
        (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) ∧
      max (Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) (1 / 1) ≤
        2 * 1 * (κ_const - 2 * |lamTilde0|) / (2 * 1 - 1 * κ_const) ∧
      stateDiamSqHalf (fun j ↦ z j 0) < 1 - (1 / 1) * κ_const ∧
      (∃ C₂ > 0, ∃ C₃ > 0,
        ∀ t > 0, stateDiamSqHalf (fun j ↦ z j t) ≤ C₂ * Real.exp (-C₃ * t)) ∧
      CompleteAggregation z := by
  let u0 : EuclideanSpace ℂ (Fin (1 + 1)) := WithLp.toLp 2 ![1, 0]
  let u1 : EuclideanSpace ℂ (Fin (1 + 1)) :=
    WithLp.toLp 2 ![(9 / 10 : ℂ), ((Real.sqrt (19 / 100) : ℝ) : ℂ) * Complex.I]
  let z0 : Fin 2 → EuclideanSpace ℂ (Fin (1 + 1)) := ![u0, u1]
  have hu0_norm : ‖u0‖ = 1 := by
    have hsq : ‖u0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [u0]
    nlinarith [norm_nonneg u0]
  have hu1_norm : ‖u1‖ = 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : ‖(9 / 10 : ℂ)‖ ^ 2 = (81 / 100 : ℝ) := by
        rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
      have h1 : ‖((Real.sqrt (19 / 100) : ℝ) : ℂ) * Complex.I‖ ^ 2 = (19 / 100 : ℝ) := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by norm_num)]
      change ‖(9 / 10 : ℂ)‖ ^ 2 + ‖((Real.sqrt (19 / 100) : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1
      linarith
    nlinarith [norm_nonneg u1]
  have hz0_norm : ∀ j : Fin 2, ‖z0 j‖ = 1 := fun j ↦ by
    fin_cases j
    · exact hu0_norm
    · exact hu1_norm
  obtain ⟨z, κ, lamTilde, hsol, hz_init, hκ_init, hlam_init⟩ :=
    exists_isAsympSLSol_hebbian (N := 2) (d := 1) (γ := 1) (μ := 1)
      one_pos one_pos z0 hz0_norm (fun _ _ ↦ 1) (fun _ _ ↦ (1 / 20 : ℝ))
  have hz0_unit : ∀ j : Fin 2, ‖z j 0‖ = 1 := fun j ↦ by rw [hz_init j, hz0_norm j]
  have hz_neq : z 0 0 ≠ z 1 0 := by
    rw [hz_init 0, hz_init 1]; intro heq
    have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin (1 + 1)) ↦ (v 0).re) heq
    simp [z0, u0, u1] at hcoord; norm_num at hcoord
  have hgt_lam : 2 * |(1 / 20 : ℝ)| < (4 / 5 : ℝ) := by norm_num
  have hinf_eq : (Finset.univ.inf' Finset.univ_nonempty
      fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) = 1 := by
    refine le_antisymm ?_ ?_
    · have h := Finset.inf'_le (f := fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0)
        (Finset.mem_univ (0, 0))
      rw [hκ_init 0 0] at h; exact h
    · rw [Finset.le_inf'_iff]; intro p _; simp [hκ_init]
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro p _; simp [hκ_init]
    · have h := Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0)
        (Finset.mem_univ (0, 0))
      rw [hκ_init 0 0] at h; exact h
  have hκ_lt : (4 / 5 : ℝ) < min (1 / 1)
      (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) := by
    rw [hinf_eq]; norm_num
  have hκ_max : max (Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) (1 / 1) ≤
      2 * 1 * ((4 / 5 : ℝ) - 2 * |(1 / 20 : ℝ)|) / (2 * 1 - 1 * (4 / 5 : ℝ)) := by
    rw [hsup_eq]; norm_num
  have hR01 : rePair (fun j ↦ z j 0) 0 1 = 9 / 10 := by
    rw [rePair_apply, hz_init 0, hz_init 1, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp [z0, u0, u1]
  have hD0_lt : stateDiamSqHalf (fun j ↦ z j 0) < 1 - (1 / 1) * (4 / 5 : ℝ) := by
    rw [stateDiamSqHalf_lt_iff]; intro i j
    rw [pairDistSqHalf_eq_one_sub_rePair (z := fun j ↦ z j 0) (hz0_unit i) (hz0_unit j)]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [rePair_self_of_norm_eq_one (z := fun j ↦ z j 0) (hz0_unit 0)]; norm_num
    · rw [hR01]; norm_num
    · rw [rePair_symm, hR01]; norm_num
    · rw [rePair_self_of_norm_eq_one (z := fun j ↦ z j 0) (hz0_unit 1)]; norm_num
  have hmain := asympSL_hebbian_diameter_exp_decay (N := 2) (d := 1) (γ := 1) (μ := 1)
    (lamTilde0 := 1 / 20) (κ_const := 4 / 5)
    one_pos one_pos hsol hz0_unit hlam_init hgt_lam hκ_lt hκ_max hD0_lt
  exact ⟨z, κ, lamTilde, 1 / 20, 4 / 5, by norm_num, hz_neq, hsol, hz0_unit, hlam_init,
    hgt_lam, hκ_lt, hκ_max, hD0_lt, hmain.1, hmain.2⟩

end Theorem3_4AndWitness

end Papers.arxiv_2101_03450
