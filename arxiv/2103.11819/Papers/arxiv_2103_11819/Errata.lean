module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.CriticalAsymptotics
public import Papers.arxiv_2103_11819.PhaseDiagram
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled Counterexamples for Typographical Discrepancies in `arXiv:2103.11819v1`

This module provides explicit, zero-`sorry` Lean 4 counterexamples (under standard Lean axioms)
for thirteen typographical sign, index, and prefactor discrepancies identified in the compiled LaTeX
source (`manuscript.tex`) of Nicholas Pomata, *Order, Disorder, and
Transitions in Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`).

Each discrepancy is documented in detail with exact `manuscript.tex` line numbers and the
corrected formula in `Papers/arxiv_2103_11819/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_11819

open Filter Finset Matrix Topology

/-- **Erratum 1** (`manuscript.tex:577`, Section 2.2): The marginal power-law iteration ansatz
states `g(ε) = 1 - C ε^r + O(ε^{r + 1})` rather than `g(ε) = ε - C ε^r + O(ε^{r + 1})`. For
`g(ε) = 1 - C ε^r` with `C > 0` and `r ≥ 2`, `g(x_M) - x_{M + 1} → 1 ≠ 0` as `M → ∞`, rather than
decaying as `O(M^{-r / (r - 1)})`. -/
theorem erratum_marginal_ansatz_counterexample {C : ℝ} (hC : 0 < C) {r : ℕ} (hr : 2 ≤ r) :
    let x : ℕ → ℝ := marginalAnsatz r C
    let gPrinted : ℝ → ℝ := fun ε ↦ 1 - C * ε ^ r
    Filter.Tendsto (fun M : ℕ ↦ gPrinted (x M) - x (M + 1)) Filter.atTop (nhds 1) := by
  dsimp only
  set p : ℝ := ((r - 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr (by omega)
  have hpC_pos : 0 < p * C := mul_pos hp_pos hC
  set α : ℝ := 1 / p
  have hα_pos : 0 < α := div_pos zero_lt_one hp_pos
  have hx_tendsto : Tendsto (marginalAnsatz r C) atTop (nhds 0) := by
    have hM_rpow : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun M : ℕ ↦ (p * C) ^ (-α) * (M : ℝ) ^ (-α)) atTop (nhds 0) := by
      simpa using hM_rpow.const_mul ((p * C) ^ (-α))
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [marginalAnsatz_def, show -(1 : ℝ) / p = -α by dsimp [α]; ring,
      Real.mul_rpow (le_of_lt hpC_pos) (le_of_lt hM_pos)]
  have hx_shift : Tendsto (fun M : ℕ ↦ marginalAnsatz r C (M + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx_tendsto
  have hpow : Tendsto (fun M : ℕ ↦ 1 - C * (marginalAnsatz r C M) ^ r) atTop (nhds 1) := by
    have h1 := ((hx_tendsto.pow r).const_mul C).const_sub 1
    have h0 : 1 - C * (0 : ℝ) ^ r = 1 := by
      simp [Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < 2) hr)]
    rwa [h0] at h1
  simpa using hpow.sub hx_shift

/-- **Erratum 2** (`manuscript.tex:802, 804`, Section 3, `eq:YZwithloop`): The factored forms of
`Y_1^{(0)}` and `Z_1^{(0)}` print prefactors `e^{-τ(z/2 + 1)} Z^z` and `e^{-τ z/2} Z^z` instead
of `e^{τ(z/2 - 1)} Z^{z - 1}` and `e^{τ z/2} Z^{z - 1}`. At `z = 3, τ = 1, Y = 1, Z = 2`, both
printed expressions differ from `loopBareY` and `loopBareZ`. -/
theorem erratum_YZwithloop_prefactor_counterexample :
    loopBareY 3 1 1 2 ≠
        ((3 - 1).factorial : ℝ) * Real.exp (-1 * ((3 : ℝ) / 2 + 1)) * (2 : ℝ) ^ 3 *
          ∑ m ∈ range 3, ((m : ℝ) + 1) * (Real.exp (-1) * ((1 : ℝ) / 2)) ^ m ∧
      loopBareZ 3 1 1 2 ≠
        ((3 - 1).factorial : ℝ) * Real.exp (-1 * ((3 : ℝ) / 2)) * (2 : ℝ) ^ 3 *
          ∑ m ∈ range 3, ((3 : ℝ) - (m : ℝ)) * (Real.exp (-1) * ((1 : ℝ) / 2)) ^ m := by
  have hs1_pos :
      0 < ∑ m ∈ range 3, ((m : ℝ) + 1) * (Real.exp (-1) * ((1 : ℝ) / 2)) ^ m := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    positivity
  have hs2_pos :
      0 < ∑ m ∈ range 3, ((3 : ℝ) - (m : ℝ)) * (Real.exp (-1) * ((1 : ℝ) / 2)) ^ m := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    norm_num
    positivity
  have hfac : ((3 - 1).factorial : ℝ) = 2 := by
    exact_mod_cast (by decide : (3 - 1).factorial = 2)
  have h4le : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ)
    linarith
  constructor
  · rw [loopBareY_eq (by omega) 1 1 (by norm_num : (2 : ℝ) ≠ 0), hfac]
    norm_num
    have hmul := mul_le_mul_of_nonneg_right h4le (Real.exp_nonneg (-5 / 2 : ℝ))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    exact ⟨by intro h; linarith, ne_of_gt hs1_pos⟩
  · rw [loopBareZ_eq (by omega) 1 1 (by norm_num : (2 : ℝ) ≠ 0), hfac]
    norm_num
    have hmul := mul_le_mul_of_nonneg_right h4le (Real.exp_nonneg (-3 / 2 : ℝ))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    have hexp_pos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    exact ⟨by intro h; linarith, ne_of_gt hs2_pos⟩

/-- **Erratum 3** (`manuscript.tex:813`, Section 3): In the display for `f̃_{n,z}(W, τ)`, the
innermost argument of `f_{0,z}` is printed as `e^{-τ W}` rather than `e^{-τ} W`. At
`n = 0, z = 3, W = 0, τ = 1`, the printed expression evaluates to `e^{-1}` instead of `e^{-1} / 3`.
-/
theorem erratum_loopRecurMap_counterexample :
    loopRecurMap 0 3 0 1 = Real.exp (-1) / 3 ∧
      (recurMap 0 2)^[0] (Real.exp (-1) * recurMap 0 3 (Real.exp (-1 * 0))) = Real.exp (-1) ∧
      loopRecurMap 0 3 0 1 ≠
        (recurMap 0 2)^[0] (Real.exp (-1) * recurMap 0 3 (Real.exp (-1 * 0))) := by
  have h1 : loopRecurMap 0 3 0 1 = Real.exp (-1) / 3 := by
    rw [loopRecurMap_def, Function.iterate_zero, id_eq, mul_zero, recurMap_zero 0 (by omega)]
    norm_num
    ring
  have h2 :
      (recurMap 0 2)^[0] (Real.exp (-1) * recurMap 0 3 (Real.exp (-1 * 0))) = Real.exp (-1) := by
    simp [recurMap_one 0 (by omega : 1 ≤ 3)]
  have hexp : Real.exp (-1 : ℝ) ≠ 0 := Real.exp_ne_zero _
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  apply hexp
  linarith

/-- **Erratum 4** (`manuscript.tex:852, 864, 867`, Section 3): The small-`τ` disordered loop
expectation `L_{M,τ ẑ}[S_z^{(0)}]` and two-point correlator `⟨S_z^{(0)} S_z^{(p)}⟩_∞` print
`z(z + 1) / 3` and `(z^2 - 1) / 3` instead of `z(z + 2) / 12` and `(z + 2)(z - 1) / 12` (coming
from `m_z(1 - ε) ≈ (z(z + 2) / 12) ε` in `eq:S-order1`). At `n = 0, z = 3, M = 1`, the exact
derivative is `25 / 18`, whereas the printed formula gives `40 / 9`. -/
theorem erratum_loop_correlator_prefactor_counterexample :
    let alpha : ℝ := ((3 : ℝ) + 2) / (3 : ℝ) ^ (0 + 1)
    deriv (fun τ ↦ magnetization 3 ((recurMap 0 3)^[1] (loopRecurMap 0 3 1 τ))) 0 = 25 / 18 ∧
      alpha * ((3 : ℝ) * ((3 : ℝ) + 1) / 3) * (((3 : ℝ) - 1) / (3 : ℝ) ^ (0 + 1)) ^ 1 = 40 / 9 ∧
      deriv (fun τ ↦ magnetization 3 ((recurMap 0 3)^[1] (loopRecurMap 0 3 1 τ))) 0 ≠
        alpha * ((3 : ℝ) * ((3 : ℝ) + 1) / 3) * (((3 : ℝ) - 1) / (3 : ℝ) ^ (0 + 1)) ^ 1 := by
  dsimp only
  rw [deriv_loop_magnetization_tau_zero 0 (by omega) 1]
  simp only [Nat.cast_ofNat]
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num

/-- **Erratum 5** (`manuscript.tex:991–998`, Section 4.2): In the `4 × 4` matrix `A`, entry
`(4, 4)` is printed as `0` instead of `1`. With `A_{4,4} = 0`, `s_2` and `A` fail to commute. -/
theorem erratum_matrix_A44_counterexample :
    let APrinted : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 1 / 2;
         0, 0, 1 / 2, 0;
         0, 1 / 2, 0, 0;
         1 / 2, 0, 0, 0]
    singletPairMat * APrinted ≠ APrinted * singletPairMat := by
  dsimp only
  intro hcomm
  have h03 := congrFun (congrFun hcomm 0) 3
  rw [singletPairMat_def] at h03
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h03

/-- **Erratum 6** (`manuscript.tex:1140`, Section 4.3, `eq:xi-divergence`): The signs of
`log(1 - γ_c)` and `log(1 + γ_c)` are printed reversed. At `z = 6` (`γ_c = 1/4`) and `γ = γ_c`,
the printed expression evaluates to `2 log(5/3) ≠ 0` instead of `0`. -/
theorem erratum_xi_divergence_counterexample :
    let γc : ℝ := critGamma 6
    let xiInvPrinted : ℝ :=
      Real.log (1 + γc) - Real.log (1 - γc) - Real.log (1 - γc) + Real.log (1 + γc)
    contInvCorrLength γc 6 = 0 ∧
      xiInvPrinted = 2 * Real.log (5 / 3) ∧
      xiInvPrinted ≠ contInvCorrLength γc 6 := by
  dsimp only
  have hγc : critGamma 6 = 1 / 4 := by
    rw [critGamma_def]
    norm_num
  have hcorr : contInvCorrLength (critGamma 6) 6 = 0 := by
    rw [contInvCorrLength_def]
    ring
  have hprinted :
      Real.log (1 + critGamma 6) - Real.log (1 - critGamma 6) -
        Real.log (1 - critGamma 6) + Real.log (1 + critGamma 6) = 2 * Real.log (5 / 3) := by
    rw [hγc, show 1 + (1 / 4 : ℝ) = 5 / 4 by norm_num,
      show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlog_pos : 0 < Real.log (5 / 3) := Real.log_pos (by norm_num)
  refine ⟨hcorr, hprinted, ?_⟩
  rw [hcorr, hprinted]
  linarith

/-- **Erratum 7** (`manuscript.tex:1203`, Section 4.3, `eq:orderedapprox`): The denominator of
`ε_c` prints `(z - 2)(30 Γ + z + 2)` with `Γ = Γ_c + ΔΓ` in place of `(z - 2)(30 ΔΓ + z + 2)`. At
`z = 3, ΔΓ = -1/10`, the printed expression fails the quadratic truncation equation. -/
theorem erratum_orderedapprox_counterexample :
    let z : ℕ := 3
    let ΔΓ : ℝ := -(1 / 10 : ℝ)
    let Γ : ℝ := gammaParam (critGamma z) + ΔΓ
    let εPrinted : ℝ :=
      (45 * ΔΓ +
        6 * Real.sqrt (-5 * ΔΓ / ((z : ℝ) - 1)) *
          Real.sqrt ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))) /
        (((z : ℝ) - 2) * (30 * Γ + (z : ℝ) + 2))
    (z : ℝ) * ((z : ℝ) + 1) * ΔΓ -
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (ΔΓ / 2) * εPrinted +
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
        (ΔΓ / 6 + ((z : ℝ) + 2) / 180) * εPrinted ^ 2 ≠ 0 := by
  dsimp only
  have hΓ : gammaParam (critGamma 3) = 2 / 3 := by
    rw [gammaParam_critGamma]
    norm_num
  rw [hΓ]
  simp only [Nat.cast_ofNat]
  have h1 : -5 * -(1 / 10 : ℝ) / (3 - 1) = (1 / 2 : ℝ) ^ 2 := by norm_num
  have h2 : (15 / 4 : ℝ) * (5 * 3 - 13) * -(1 / 10 : ℝ) + (3 ^ 2 - 4) = 17 / 4 := by norm_num
  rw [h1, h2, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt (17 / 4 : ℝ) ^ 2 = 17 / 4 := Real.sq_sqrt (by norm_num)
  intro hzero
  have hexp :
      (3 : ℝ) * (3 + 1) * -(1 / 10) -
        3 * (3 ^ 2 - 1) * (-(1 / 10) / 2) *
          ((45 * -(1 / 10) + 6 * (1 / 2) * Real.sqrt (17 / 4)) /
            ((3 - 2) * (30 * (2 / 3 + -(1 / 10)) + 3 + 2))) +
        3 * (3 ^ 2 - 1) * (3 - 2) * (-(1 / 10) / 6 + (3 + 2) / 180) *
          ((45 * -(1 / 10) + 6 * (1 / 2) * Real.sqrt (17 / 4)) /
            ((3 - 2) * (30 * (2 / 3 + -(1 / 10)) + 3 + 2))) ^ 2 =
      -(3471 / 2420 : ℝ) + (18 / 121 : ℝ) * Real.sqrt (17 / 4) +
        (3 / 605 : ℝ) * Real.sqrt (17 / 4) ^ 2 := by
    ring
  rw [hexp, hsq] at hzero
  have hval : Real.sqrt (17 / 4 : ℝ) = 19 / 2 := by linarith
  have hsq' := congrArg (fun t : ℝ ↦ t ^ 2) hval
  rw [hsq] at hsq'
  norm_num at hsq'

/-- **Erratum 8** (`manuscript.tex:1321–1322`, Section 5): The intermediate combinatorial quotient
for `V_{M+1}^{(1)}` prints the numerator and denominator inverted and uses `(j + 3) / 2` in place
of `(j + 1) / 2` for odd `j`. At `z = 3, γ = 1, V = 1`, the printed quotient evaluates to
`2 ≠ 1 / 4 = g_{1,3}(1)`. -/
theorem erratum_Vrecur_intermediate_counterexample :
    let vPrinted : ℝ :=
      ((1 + (1 : ℝ)) *
        ∑ j ∈ range 4,
          ((1 + (-1 : ℝ) ^ j) / 2) * (((j : ℝ) + 2) / 2) *
            ((4 : ℕ).choose (j + 2) : ℝ) * (1 : ℝ) ^ j) /
      ((1 : ℝ) *
        ∑ j ∈ range 4,
          ((1 - (-1 : ℝ) ^ j) / 2) * (((j : ℝ) + 3) / 2) *
            ((4 : ℕ).choose (j + 2) : ℝ) * (1 : ℝ) ^ j)
    basalRecurMap 1 3 1 = 1 / 4 ∧ vPrinted = 2 ∧ vPrinted ≠ basalRecurMap 1 3 1 := by
  dsimp only
  have hbasal : basalRecurMap 1 3 1 = 1 / 4 := by
    rw [basalRecurMap_def]
    simp only [Nat.cast_ofNat]
    norm_num
  have hc2 : ((4 : ℕ).choose 2 : ℝ) = 6 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 2 = 6)
  have hc3 : ((4 : ℕ).choose 3 : ℝ) = 4 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 3 = 4)
  have hc4 : ((4 : ℕ).choose 4 : ℝ) = 1 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 4 = 1)
  have hc5 : ((4 : ℕ).choose 5 : ℝ) = 0 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 5 = 0)
  have hprinted :
      ((1 + (1 : ℝ)) *
        ∑ j ∈ range 4,
          ((1 + (-1 : ℝ) ^ j) / 2) * (((j : ℝ) + 2) / 2) *
            ((4 : ℕ).choose (j + 2) : ℝ) * (1 : ℝ) ^ j) /
      ((1 : ℝ) *
        ∑ j ∈ range 4,
          ((1 - (-1 : ℝ) ^ j) / 2) * (((j : ℝ) + 3) / 2) *
            ((4 : ℕ).choose (j + 2) : ℝ) * (1 : ℝ) ^ j) = 2 := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, hc2, hc3, hc4, hc5]
    norm_num
  refine ⟨hbasal, hprinted, ?_⟩
  rw [hbasal, hprinted]
  norm_num

/-- **Erratum 9** (`manuscript.tex:1359–1360`, Section 5.1, `eq:fhadamard`): The
Hadamard-transformed recurrence `g̃_{z,γ}(V)` prints `f_{γ,z}((V + 1)/(V - 1))` instead of
`f_{γ,z}((1 - V)/(1 + V))` and negates the numerator to
`(1 - z V)(1 + V)^z - (1 + z V)(1 - V)^z`. At `γ = 1/2, z = 3, V = 1/2`, the printed definitions
evaluate to `-4 / 21` and `-4 / 39`, both differing from `4 / 39`. -/
theorem erratum_fhadamard_counterexample :
    let γ : ℝ := 1 / 2
    let z : ℕ := 3
    let V : ℝ := 1 / 2
    let gHadamardDefPrinted : ℝ :=
      (1 - contRecurMap γ z ((V + 1) / (V - 1))) /
        (1 + contRecurMap γ z ((V + 1) / (V - 1)))
    let gHadamardClosedPrinted : ℝ :=
      ((1 - γ) / (1 + γ)) * (1 / (1 + (z : ℝ))) *
        (((1 - (z : ℝ) * V) * (1 + V) ^ z - (1 + (z : ℝ) * V) * (1 - V) ^ z) /
          (V * (1 + V) ^ z - V * (1 - V) ^ z))
    hadamardConjugateMap γ z V = 4 / 39 ∧
      gHadamardDefPrinted = -(4 / 21) ∧
      gHadamardClosedPrinted = -(4 / 39) ∧
      gHadamardDefPrinted ≠ hadamardConjugateMap γ z V ∧
      gHadamardClosedPrinted ≠ hadamardConjugateMap γ z V := by
  dsimp only
  have htrue : hadamardConjugateMap (1 / 2) 3 (1 / 2) = 4 / 39 := by
    rw [hadamardConjugateMap_def, contRecurMap_def, contRecurNum_def, contRecurDen_def]
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have hdef :
      (1 - contRecurMap (1 / 2) 3 (((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) - 1))) /
        (1 + contRecurMap (1 / 2) 3 (((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) - 1))) = -(4 / 21) := by
    rw [contRecurMap_def, contRecurNum_def, contRecurDen_def]
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have hclosed :
      ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) * (1 / (1 + (3 : ℝ))) *
        (((1 - (3 : ℝ) * (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) ^ 3 -
            (1 + (3 : ℝ) * (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) ^ 3) /
          ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ)) ^ 3 - (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 3)) =
        -(4 / 39) := by
    norm_num
  refine ⟨htrue, hdef, hclosed, ?_, ?_⟩
  · rw [htrue, hdef]
    norm_num
  · rw [htrue]
    simp only [Nat.cast_ofNat]
    rw [hclosed]
    norm_num

/-- **Erratum 10** (`manuscript.tex:1424–1425`, Section 5.1, item 6): For `z = 10` (`γ_x = γ_z =
1/2`), the prose states that symmetry-axis order occurs when `γ > 1/2` rather than `γ < 1/2`.
At `γ = 3/4 > 1/2`, `|f'_{3/4, 10}(1)| = 3 / 7 < 1`, so `W = 1` is linearly stable rather than
unstable. -/
theorem erratum_z10_regime_counterexample :
    |deriv (contRecurMap (3 / 4) 10) 1| = 3 / 7 ∧
      |deriv (contRecurMap (3 / 4) 10) 1| < 1 := by
  rw [deriv_contRecurMap_one (by norm_num : (3 / 4 : ℝ) ≠ -1) (by omega : 1 ≤ 10)]
  norm_num

/-- **Erratum 11** (`manuscript.tex:1111`, Section 4.2.1): The virtual-pair to singlet-triplet
map on `span{|s⟩, |+⟩, |-⟩, |0⟩}` prints `|0⟩(⟨↑↓| - ⟨↓↑|) + δ|+⟩⟨↓↓| + δ|-⟩⟨↑↑| -
δ √(1/2) |0⟩(⟨↑↓| + ⟨↓↑|)` with `|0⟩` instead of `|s⟩` in the first term. At `δ = √2` (`γ = 1`),
in the basis `(row: |s⟩, |+⟩, |-⟩, |0⟩; col: |↑↑⟩, |↑↓⟩, |↓↑⟩, |↓↓⟩)`, the printed matrix `UPrinted`
is not proportional to a unitary transformation: neither `UPrinted * UPrintedᵀ` nor
`UPrintedᵀ * UPrinted` equals `c • 1` for any `c : ℝ`. -/
theorem erratum_decoupling_unit_map_counterexample :
    let UPrinted : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 0, 0, 0;
         0, 0, 0, Real.sqrt 2;
         Real.sqrt 2, 0, 0, 0;
         0, 1 - Real.sqrt 2 / Real.sqrt 2, -1 - Real.sqrt 2 / Real.sqrt 2, 0]
    ∀ c : ℝ, UPrinted * UPrintedᵀ ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      UPrintedᵀ * UPrinted ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  dsimp only
  intro c
  constructor
  · intro h
    have h00 : (0 : ℝ) = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 0
    have h11 : Real.sqrt 2 * Real.sqrt 2 = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 1
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · intro h
    have h11 :
        (1 - Real.sqrt 2 / Real.sqrt 2) * (1 - Real.sqrt 2 / Real.sqrt 2) = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 1
    have h00 : Real.sqrt 2 * Real.sqrt 2 = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 0
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hdiv0 : (1 - Real.sqrt 2 / Real.sqrt 2) * (1 - Real.sqrt 2 / Real.sqrt 2) = 0 := by
      rw [div_self hsqrt_ne]
      norm_num
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hdiv0]

/-- **Erratum 12** (`manuscript.tex:538`, Section 2.1, `eq:numorder3`): The left-hand side of the
cubic expansion of `recurDiffNum n z ε` prints `recurNum n z (1 - ε) - recurDen n z (1 - ε)`,
omitting the `(1 - ε)` multiplier on the second sum. At `n = 0, z = 2, ε = 1 / 2`, the printed
left-hand side evaluates to `-1`, whereas both `recurDiffNum 0 2 (1 / 2)` and the printed
right-hand side evaluate to `3 / 2`. -/
theorem erratum_numorder3_lhs_counterexample :
    let ε : ℝ := 1 / 2
    let lhsPrinted : ℝ := recurNum 0 2 (1 - ε) - recurDen 0 2 (1 - ε)
    let rhsPrinted : ℝ :=
      (2 : ℝ) * ((2 : ℝ) + 1) / 3 * ((3 : ℝ) ^ (0 + 1) - 2 + 1) * ε -
        (2 : ℝ) * ((2 : ℝ) ^ 2 - 1) / 6 * ((3 : ℝ) ^ (0 + 1) - 2 + 1) * ε ^ 2 +
        (2 : ℝ) * ((2 : ℝ) ^ 2 - 1) * ((2 : ℝ) - 2) / 60 *
          (10 * (3 : ℝ) ^ 0 - 3 * 2 + 4) * ε ^ 3
    lhsPrinted = -1 ∧ recurDiffNum 0 2 ε = 3 / 2 ∧ rhsPrinted = 3 / 2 ∧
      lhsPrinted ≠ recurDiffNum 0 2 ε ∧ lhsPrinted ≠ rhsPrinted := by
  dsimp only
  have hnum : recurNum 0 2 (1 - (1 / 2 : ℝ)) = 4 := by
    rw [recurNum_def, sum_range_succ, sum_range_one]
    norm_num
  have hden : recurDen 0 2 (1 - (1 / 2 : ℝ)) = 5 := by
    rw [recurDen_def, sum_range_succ, sum_range_one]
    norm_num
  have hdiff : recurDiffNum 0 2 (1 / 2) = 3 / 2 := by
    rw [recurDiffNum_def, hnum, hden]
    norm_num
  rw [hnum, hden, hdiff]
  norm_num

/-- **Erratum 13** (`manuscript.tex:894, 901`, Section 3): Around an ordered fixed point
`W₀ ∈ (0, 1)`, line 894 omits the strictly negative factor `deriv (magnetization z) W₀` in the
small-`τ` response, and line 901 prints `ξ_A⁻¹ = 1 - f'_{n,z}(W₀)` instead of
`-Real.log (f'_{n,z}(W₀))`. At `n = 0, z = 5`, an ordered fixed point `W₀ ∈ (0, 1)` satisfies
`0 < f'_{0,5}(W₀) < 1`, whence `1 - f'_{0,5}(W₀) < orderedInvCorrLength 0 5 W₀`, while the
small-`τ` magnetization derivative is strictly negative and `exp(-(1 - f'_{0,5}(W₀))) > 0`. -/
theorem erratum_ordered_loop_corr_length_counterexample :
    ∃ W₀ ∈ Set.Ioo (0 : ℝ) 1,
      recurMap 0 5 W₀ = W₀ ∧
      0 < deriv (recurMap 0 5) W₀ ∧
      deriv (recurMap 0 5) W₀ < 1 ∧
      1 - deriv (recurMap 0 5) W₀ < orderedInvCorrLength 0 5 W₀ ∧
      deriv (fun τ ↦ magnetization 5 ((recurMap 0 5)^[1] (W₀ + 1 * τ))) 0 < 0 ∧
      0 < Real.exp (-(1 : ℝ) * (1 - deriv (recurMap 0 5) W₀)) := by
  obtain ⟨W₀, hW₀, hfix, _⟩ := exists_ordered_fixedPoint 0 5 (by norm_num)
  have h0 : 0 < W₀ := hW₀.1
  have h1 : 0 < 1 - W₀ := sub_pos.mpr hW₀.2
  let pN : ℝ → ℝ := fun W ↦ 1 + 2 * W + 3 * W ^ 2 + 4 * W ^ 3 + 5 * W ^ 4
  let pD : ℝ → ℝ := fun W ↦ 5 + 4 * W + 3 * W ^ 2 + 2 * W ^ 3 + W ^ 4
  have hmap : recurMap 0 5 = pN / pD := by
    funext W
    change recurMap 0 5 W = pN W / pD W
    rw [recurMap_def, recurNum_def, recurDen_def]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    have hN :
        ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) + 2 * (0 : ℕ) + 1 - (5 : ℕ)) * W ^ 0 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) + 2 * (1 : ℕ) + 1 - (5 : ℕ)) * W ^ 1 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) + 2 * (2 : ℕ) + 1 - (5 : ℕ)) * W ^ 2 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) + 2 * (3 : ℕ) + 1 - (5 : ℕ)) * W ^ 3 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) + 2 * (4 : ℕ) + 1 - (5 : ℕ)) * W ^ 4 =
          2 * pN W := by
      dsimp only [pN]
      norm_num
      ring
    have hD :
        ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) - 2 * (0 : ℕ) - 1 + (5 : ℕ)) * W ^ 0 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) - 2 * (1 : ℕ) - 1 + (5 : ℕ)) * W ^ 1 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) - 2 * (2 : ℕ) - 1 + (5 : ℕ)) * W ^ 2 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) - 2 * (3 : ℕ) - 1 + (5 : ℕ)) * W ^ 3 +
          ((3 : ℝ) ^ 0 * ((5 : ℕ) + 1) - 2 * (4 : ℕ) - 1 + (5 : ℕ)) * W ^ 4 =
          2 * pD W := by
      dsimp only [pD]
      norm_num
      ring
    rw [hN, hD, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hD_pos : 0 < pD W₀ := by
    dsimp only [pD]
    positivity
  have hND : pN W₀ = W₀ * pD W₀ := by
    have hfix' : pN W₀ / pD W₀ = W₀ := by
      simpa [hmap] using hfix
    exact (div_eq_iff (ne_of_gt hD_pos)).mp hfix'
  have hpoly : 1 - 2 * W₀ - 3 * W₀ ^ 2 - 2 * W₀ ^ 3 + W₀ ^ 4 = 0 := by
    have hfac :
        (1 - W₀) * (1 - 2 * W₀ - 3 * W₀ ^ 2 - 2 * W₀ ^ 3 + W₀ ^ 4) =
          pN W₀ - W₀ * pD W₀ := by
      dsimp only [pN, pD]
      ring
    rw [hND, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt h1)
  have hderivN : HasDerivAt pN (2 + 6 * W₀ + 12 * W₀ ^ 2 + 20 * W₀ ^ 3) W₀ := by
    have h :=
      ((((hasDerivAt_const W₀ (1 : ℝ)).add
          ((hasDerivAt_const W₀ (2 : ℝ)).mul (hasDerivAt_id W₀))).add
          ((hasDerivAt_const W₀ (3 : ℝ)).mul (hasDerivAt_pow 2 W₀))).add
        ((hasDerivAt_const W₀ (4 : ℝ)).mul (hasDerivAt_pow 3 W₀))).add
      ((hasDerivAt_const W₀ (5 : ℝ)).mul (hasDerivAt_pow 4 W₀))
    convert h using 1
    · rfl
    · simp only [id_eq]
      norm_num
      ring
  have hderivD : HasDerivAt pD (4 + 6 * W₀ + 6 * W₀ ^ 2 + 4 * W₀ ^ 3) W₀ := by
    have h :=
      ((((hasDerivAt_const W₀ (5 : ℝ)).add
          ((hasDerivAt_const W₀ (4 : ℝ)).mul (hasDerivAt_id W₀))).add
          ((hasDerivAt_const W₀ (3 : ℝ)).mul (hasDerivAt_pow 2 W₀))).add
        ((hasDerivAt_const W₀ (2 : ℝ)).mul (hasDerivAt_pow 3 W₀))).add
      (hasDerivAt_pow 4 W₀)
    convert h using 1
    · rfl
    · simp only [id_eq]
      norm_num
      ring
  have hderiv :
      deriv (recurMap 0 5) W₀ =
        (2 + 2 * W₀ + 6 * W₀ ^ 2 + 14 * W₀ ^ 3 - 4 * W₀ ^ 4) / pD W₀ := by
    rw [hmap, (hderivN.div hderivD (ne_of_gt hD_pos)).deriv, hND]
    have hD_ne : pD W₀ ≠ 0 := ne_of_gt hD_pos
    field_simp
    ring
  have hd_pos : 0 < deriv (recurMap 0 5) W₀ := by
    rw [hderiv]
    refine div_pos ?_ hD_pos
    have hnum_eq :
        2 + 2 * W₀ + 6 * W₀ ^ 2 + 14 * W₀ ^ 3 - 4 * W₀ ^ 4 =
          2 + 2 * W₀ + 6 * W₀ ^ 2 + 10 * W₀ ^ 3 + 4 * W₀ ^ 3 * (1 - W₀) := by
      ring
    rw [hnum_eq]
    positivity
  have hd_lt : deriv (recurMap 0 5) W₀ < 1 := by
    rw [hderiv, div_lt_one hD_pos]
    have hdiff_eq :
        pD W₀ - (2 + 2 * W₀ + 6 * W₀ ^ 2 + 14 * W₀ ^ 3 - 4 * W₀ ^ 4) =
          (1 - W₀) * (2 + 6 * W₀ + 2 * W₀ ^ 2 + 4 * W₀ ^ 2 * (1 - W₀)) +
            (1 - 2 * W₀ - 3 * W₀ ^ 2 - 2 * W₀ ^ 3 + W₀ ^ 4) := by
      dsimp only [pD]
      ring
    have hdiff_pos : 0 < pD W₀ - (2 + 2 * W₀ + 6 * W₀ ^ 2 + 14 * W₀ ^ 3 - 4 * W₀ ^ 4) := by
      rw [hdiff_eq, hpoly, add_zero]
      positivity
    linarith
  have hcorr_lt : 1 - deriv (recurMap 0 5) W₀ < orderedInvCorrLength 0 5 W₀ := by
    rw [orderedInvCorrLength_def]
    have hlog := Real.log_lt_sub_one_of_pos hd_pos (ne_of_lt hd_lt)
    linarith
  have hloop_neg :
      deriv (fun τ ↦ magnetization 5 ((recurMap 0 5)^[1] (W₀ + 1 * τ))) 0 < 0 := by
    rw [deriv_ordered_loop_magnetization_tau_zero 0 (by omega) (le_of_lt h0) hfix 1 1,
      one_mul, pow_one]
    exact mul_neg_of_neg_of_pos (deriv_magnetization_neg (by omega) (le_of_lt h0)) hd_pos
  exact ⟨W₀, hW₀, hfix, hd_pos, hd_lt, hcorr_lt, hloop_neg, Real.exp_pos _⟩

end Papers.arxiv_2103_11819
