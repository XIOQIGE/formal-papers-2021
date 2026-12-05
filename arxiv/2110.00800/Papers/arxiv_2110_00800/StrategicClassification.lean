module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2110_00800.StrategicBestResponse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Strategic Classification: RBCD Convergence, Poisson Solution, and Loss Models

Formalization of random block coordinate gradient ascent (`RBCD`) geometric ergodicity,
asymptotic convergence, constructive Poisson equation series solution, and the credit scoring
regularized logistic loss and quadratic/logistic agent utility models from Sections 2.1, 5,
Appendix A.2, and Appendix D of Qiang Li and Hoi-To Wai, *"State Dependent
Performative Prediction with Stochastic Approximation"* (`arXiv:2110.00800v1`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gradAscentStepRate`, `rbcdRate`, `iteratedKernelExpect_abrDKernel_norm_le`,
  `iteratedKernelExpect_abrDKernel_pow_norm_le`, `norm_iteratedKernelExpect_abrKernel_sub_le`,
  `tendsto_iteratedKernelExpect_abrKernel`, `abrPoissonSol`, `isPoissonSolution_abrPoissonSol`.
- `credLoss`, `credGrad`, `strongConvexOn_credLoss`, `hasLipschitzGrad_credLoss`, `quadUtil`,
  `bestResponse_quadUtil`, `isEpsilonSensitive_quadShiftedEmpiricalDist`, `logisticUtil`,
  `strongConvexOn_neg_logisticUtil`, `hasLipschitzGrad_neg_logisticUtil`
  (all in `Papers.arxiv_2110_00800`).

## Source correspondence

- `main.tex`: §2.1 lines 290–326, §5 lines 597–632, Appendix A.2 lines 675–718, Appendix D lines
  1459–1542.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 3. RBCD Linear Convergence, Geometric Ergodicity, Limit, and Poisson Solution -/

/-- Single-agent gradient-ascent contraction factor `√(1 - 2 α μ_U + α ^ 2 L_U ^ 2)`. -/
def gradAscentStepRate (α μ_U L_U : ℝ) : ℝ := Real.sqrt (1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2)

@[simp, grind =]
theorem gradAscentStepRate_apply (α μ_U L_U : ℝ) :
    gradAscentStepRate α μ_U L_U = Real.sqrt (1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2) := by rfl

theorem gradAscentStepRate_nonneg (α μ_U L_U : ℝ) : 0 ≤ gradAscentStepRate α μ_U L_U :=
  Real.sqrt_nonneg _

/-- Whenever `0 < α` and `α * L_U ^ 2 < 2 * μ_U`, `gradAscentStepRate α μ_U L_U < 1`. -/
theorem gradAscentStepRate_lt_one {α μ_U L_U : ℝ} (hα : 0 < α) (hstep : α * L_U ^ 2 < 2 * μ_U) :
    gradAscentStepRate α μ_U L_U < 1 := by
  rw [gradAscentStepRate_apply]
  have hlt1 : 1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2 < 1 := by nlinarith
  by_cases hpos : 0 ≤ 1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2
  · exact (Real.sqrt_lt_sqrt hpos hlt1).trans_eq Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hpos)]; exact zero_lt_one

/-- **Single-agent gradient-ascent contraction** toward `bestResponse U d₀ θ`. -/
theorem norm_gradAscent_sub_bestResponse_le {Z E : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z}
    {μ_U L_U α : ℝ} {d₀ : Z} {θ : E} (hμ : 0 < μ_U) (hα : 0 ≤ α)
    (hconv : StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' d₀ θ))
    (hsmooth : TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' d₀ θ) (fun z' ↦ -gradU z' d₀ θ))
    (z : Z) :
    ‖(z + α • gradU z d₀ θ) - bestResponse U d₀ θ‖ ≤
      gradAscentStepRate α μ_U L_U * ‖z - bestResponse U d₀ θ‖ := by
  let zStar := bestResponse U d₀ θ
  have hg0 : -gradU zStar d₀ θ = 0 := by
    simp only [zStar, gradU_bestResponse_eq_zero hμ hconv hsmooth, neg_zero]
  have hmono : μ_U * ‖z - zStar‖ ^ 2 ≤ ⟪-gradU z d₀ θ, z - zStar⟫_ℝ := by
    have h := Performative.strong_monotone_of_strongConvexOn (g := fun z' ↦ -gradU z' d₀ θ)
      hconv (hsmooth.hasFDerivAt z) (hsmooth.hasFDerivAt zStar)
    rwa [hg0, sub_zero] at h
  have hlip : ‖-gradU z d₀ θ‖ ≤ L_U * ‖z - zStar‖ := by
    have h := hsmooth.lipschitz z zStar; rwa [hg0, sub_zero] at h
  have hlip_sq : ‖-gradU z d₀ θ‖ ^ 2 ≤ L_U ^ 2 * ‖z - zStar‖ ^ 2 := by
    nlinarith [hsmooth.nonneg, norm_nonneg (-gradU z d₀ θ), norm_nonneg (z - zStar)]
  have hrew : (z + α • gradU z d₀ θ) - zStar = (z - zStar) - α • (-gradU z d₀ θ) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hsq : ‖(z + α • gradU z d₀ θ) - zStar‖ ^ 2 ≤
      (1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2) * ‖z - zStar‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα,
      inner_smul_right, real_inner_comm]; nlinarith
  by_cases hz0 : ‖z - zStar‖ = 0
  · have hlhs0 : ‖(z + α • gradU z d₀ θ) - zStar‖ ^ 2 ≤ 0 := by rw [hz0] at hsq; linarith
    rw [sq_eq_zero_iff.mp (le_antisymm hlhs0 (sq_nonneg _)), hz0, mul_zero]
  · have hrad_nn : 0 ≤ 1 - 2 * α * μ_U + α ^ 2 * L_U ^ 2 := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (sq_pos_of_ne_zero hz0)
      linarith [sq_nonneg ‖(z + α • gradU z d₀ θ) - zStar‖]
    rw [gradAscentStepRate_apply, ← Real.sqrt_sq (norm_nonneg ((z + α • gradU z d₀ θ) - zStar)),
      ← Real.sqrt_sq (norm_nonneg (z - zStar)), ← Real.sqrt_mul hrad_nn]
    exact Real.sqrt_le_sqrt hsq

/-- RBCD expected contraction factor `(1 - b / m) + (b / m) * q`. -/
def rbcdRate (m b : ℕ) (q : ℝ) : ℝ := (1 - (b : ℝ) / (m : ℝ)) + ((b : ℝ) / (m : ℝ)) * q

@[simp, grind =]
theorem rbcdRate_apply (m b : ℕ) (q : ℝ) :
    rbcdRate m b q = (1 - (b : ℝ) / (m : ℝ)) + ((b : ℝ) / (m : ℝ)) * q := by rfl

/-- When `1 ≤ b ≤ m` and `0 ≤ q < 1`, `0 ≤ rbcdRate m b q < 1`. -/
theorem rbcdRate_mem_Ico {m b : ℕ} {q : ℝ} (hb1 : 1 ≤ b) (hbm : b ≤ m) (hq0 : 0 ≤ q)
    (hq1 : q < 1) : 0 ≤ rbcdRate m b q ∧ rbcdRate m b q < 1 := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (hb1.trans hbm)
  have hp_pos : 0 < (b : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hb1) hm_pos
  have hp_le : (b : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hbm)
  rw [rbcdRate_apply]; exact ⟨by nlinarith, by nlinarith⟩

section GeometricErgodicity

variable {Z E : Type*} [MeasurableSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- **`k`-step RBCD linear convergence**: for `1 ≤ b ≤ m`, `k`-step expected coordinate distance
to `bestResponse U (d_bar j) θ` contracts by `rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k`. -/
theorem iteratedKernelExpect_abrDKernel_norm_le {m b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α : ℝ} {θ : E} (hμ : 0 < μ_U) (hα : 0 ≤ α)
    (hconv : ∀ j : Fin m, StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ))
    (j : Fin m) (k : ℕ) (d : Fin m → Z) :
    iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) k
        (fun d' ↦ ‖d' j - bestResponse U (d_bar j) θ‖) d ≤
      rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k * ‖d j - bestResponse U (d_bar j) θ‖ := by
  let q := gradAscentStepRate α μ_U L_U
  let ρ := rbcdRate m b q
  have hρ_nn : 0 ≤ ρ := by
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (hb1.trans hbm)
    have hp_le : (b : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hbm)
    dsimp [ρ]; rw [rbcdRate_apply]
    nlinarith [gradAscentStepRate_nonneg α μ_U L_U, show 0 ≤ (b : ℝ) / (m : ℝ) by positivity]
  induction k generalizing d with
  | zero => rw [iteratedKernelExpect_zero]; simp
  | succ k ih =>
    rw [iteratedKernelExpect_abrDKernel_succ, smul_eq_mul]
    have hch_pos : 0 < (m.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbm)
    have hsum_le : ∑ I ∈ batchSubsets m b,
          iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) k
            (fun d' ↦ ‖d' j - bestResponse U (d_bar j) θ‖) (abrNextD gradU d_bar α θ d I) ≤
        ∑ I ∈ batchSubsets m b, ρ ^ k *
          (if j ∈ I then q * ‖d j - bestResponse U (d_bar j) θ‖
            else ‖d j - bestResponse U (d_bar j) θ‖) :=
      Finset.sum_le_sum fun I _ ↦ (ih _).trans <| mul_le_mul_of_nonneg_left
        (by by_cases hj : j ∈ I <;> simp only [abrNextD_apply, hj, ↓reduceIte, le_rfl]
            exact norm_gradAscent_sub_bestResponse_le hμ hα (hconv j) (hsmooth j) (d j))
        (pow_nonneg hρ_nn k)
    have hsplit : ∑ I ∈ batchSubsets m b,
          (if j ∈ I then q * ‖d j - bestResponse U (d_bar j) θ‖
            else ‖d j - bestResponse U (d_bar j) θ‖) =
        (m.choose b : ℝ) * ρ * ‖d j - bestResponse U (d_bar j) θ‖ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_mem_batchSubsets hb1 j]
      have hadd := Finset.card_filter_add_card_filter_not (s := batchSubsets m b) (j ∈ ·)
      rw [card_batchSubsets, card_filter_mem_batchSubsets hb1 j] at hadd
      have hcompl : ((batchSubsets m b).filter (fun I ↦ j ∉ I)).card =
          m.choose b - (m - 1).choose (b - 1) := by omega
      have hle_ch : (m - 1).choose (b - 1) ≤ m.choose b := by omega
      have hch_mul : ((m - 1).choose (b - 1) : ℝ) = (m.choose b : ℝ) * ((b : ℝ) / (m : ℝ)) := by
        have hdiv := choose_pred_div_choose hb1 hbm
        rwa [div_eq_iff hch_pos.ne', mul_comm] at hdiv
      rw [hcompl, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hle_ch, hch_mul]
      dsimp [ρ]; rw [rbcdRate_apply]; ring
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hch_pos.le)).trans_eq ?_
    rw [← Finset.mul_sum, hsplit, pow_succ]; field_simp [hch_pos.ne']; ring

/-- **Multi-round best-response (`BR` rounds) contraction** per outer SA iteration. -/
theorem iteratedKernelExpect_abrDKernel_pow_norm_le {m b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α : ℝ} {θ : E} (hμ : 0 < μ_U) (hα : 0 ≤ α)
    (hconv : ∀ j : Fin m, StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ))
    (brRounds : ℕ) (j : Fin m) (k : ℕ) (d : Fin m → Z) :
    iteratedKernelExpect ((abrDKernel gradU d_bar b hgrad_m α θ) ^ brRounds) k
        (fun d' ↦ ‖d' j - bestResponse U (d_bar j) θ‖) d ≤
      (rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ brRounds) ^ k *
        ‖d j - bestResponse U (d_bar j) θ‖ := by
  rw [iteratedKernelExpect_apply, ← pow_mul, ← iteratedKernelExpect_apply, ← pow_mul]
  exact iteratedKernelExpect_abrDKernel_norm_le hb1 hbm hgrad_m hμ hα hconv hsmooth j
    (brRounds * k) d

/-- Intertwining identity `P_θ^k f(d, z) = (1 / m) ∑ i, E_{d^k}[f(d^k, d_i^k)]` for `k ≥ 1`. -/
theorem iteratedKernelExpect_abrKernel_eq_avg_abrDKernel {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) (θ : E)
    (f : ((Fin m → Z) × Z) → F) {k : ℕ} (hk : 1 ≤ k) (s : (Fin m → Z) × Z) :
    iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k f s =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) k
          (fun d' ↦ f (d', d' i)) s.1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hmul : ((m.choose b * m : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (m.choose b : ℝ)⁻¹ := by
    push_cast; rw [mul_inv, mul_comm]
  induction n generalizing s with
  | zero =>
    rw [zero_add, iteratedKernelExpect_apply, pow_one, ← kernelExpect_apply,
      kernelExpect_sliceKernel_abrKernel, Finset.sum_product, Finset.sum_comm, hmul, mul_smul,
      Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD := iteratedKernelExpect_abrDKernel_succ gradU d_bar b hgrad_m α θ
      (fun d' ↦ f (d', d' i)) 0 s.1
    rw [zero_add] at hD; simp_rw [iteratedKernelExpect_zero] at hD
    rw [hD]; simp only [abrNextState_apply]
  | succ n ih =>
    rw [iteratedKernelExpect_sliceKernel_abrKernel_succ,
      Finset.sum_congr rfl (fun p _ ↦ ih _ (Nat.succ_pos n)), Finset.sum_product]
    by_cases hm0 : m = 0
    · subst hm0; simp
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hinner : ∀ I : Finset (Fin m),
        ∑ _j : Fin m, (m : ℝ)⁻¹ • ∑ i : Fin m,
            iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) (n + 1)
              (fun d' ↦ f (d', d' i)) (abrNextD gradU d_bar α θ s.1 I) =
          ∑ i : Fin m, iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) (n + 1)
            (fun d' ↦ f (d', d' i)) (abrNextD gradU d_bar α θ s.1 I) := fun I ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    simp only [abrNextState_apply, hinner]
    rw [Finset.sum_comm, hmul, mul_smul, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      (iteratedKernelExpect_abrDKernel_succ gradU d_bar b hgrad_m α θ _ (n + 1) s.1).symm

/-- **Geometric ergodicity of `abrKernel`** (Appendix A.2, `main.tex:710-716`): for any
`L_f`-Lipschitz observable `f` and `k ≥ 1`,
`‖P_θ^k f(d, z) - 𝔼_{z' ~ 𝒟(θ)}[f(d*(θ), z')]‖ ≤ L_f (1 + 1/m) (∑ j, ‖d_j - d*_j‖) ρ^k`. -/
theorem norm_iteratedKernelExpect_abrKernel_sub_le {m b : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α L_f : ℝ} {θ : E} (hμ : 0 < μ_U) (hα : 0 ≤ α) (hLf : 0 ≤ L_f)
    (hconv : ∀ j : Fin m, StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ))
    {f : ((Fin m → Z) × Z) → F}
    (hf : ∀ d₁ z₁ d₂ z₂, ‖f (d₁, z₁) - f (d₂, z₂)‖ ≤
      L_f * ((∑ j : Fin m, ‖d₁ j - d₂ j‖) + ‖z₁ - z₂‖))
    {k : ℕ} (hk : 1 ≤ k) (d : Fin m → Z) (z : Z) :
    ‖iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k f (d, z) -
        ∫ z', f (bestResponseVec U d_bar θ, z') ∂(shiftedEmpiricalDist U d_bar θ)‖ ≤
      L_f * (1 + 1 / (m : ℝ)) * (∑ j : Fin m, ‖d j - bestResponseVec U d_bar θ j‖) *
        rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (hb1.trans hbm)
  let dStar := bestResponseVec U d_bar θ
  let κD := abrDKernel gradU d_bar b hgrad_m α θ
  let _ : IsMarkovKernel κD := isMarkovKernel_abrDKernel hbm gradU d_bar hgrad_m α θ
  rw [iteratedKernelExpect_abrKernel_eq_avg_abrDKernel gradU d_bar b hgrad_m α θ f hk (d, z),
    shiftedEmpiricalDist_apply, integral_empiricalDist, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
  let S_k : ℝ := ∑ j : Fin m, iteratedKernelExpect κD k (fun d' ↦ ‖d' j - dStar j‖) d
  have hterm : ∀ i : Fin m,
      ‖iteratedKernelExpect κD k (fun d' ↦ f (d', d' i)) d - f (dStar, dStar i)‖ ≤
        L_f * (S_k + iteratedKernelExpect κD k (fun d' ↦ ‖d' i - dStar i‖) d) := fun i ↦ by
    have hint_f : Integrable (fun d' : Fin m → Z ↦ f (d', d' i)) ((κD ^ k) d) :=
      integrable_abrDKernel_pow gradU d_bar b hgrad_m α θ _ k d
    have hint_n (j : Fin m) : Integrable (fun d' : Fin m → Z ↦ ‖d' j - dStar j‖) ((κD ^ k) d) :=
      integrable_abrDKernel_pow gradU d_bar b hgrad_m α θ _ k d
    have hint_s : Integrable (fun d' : Fin m → Z ↦ ∑ j : Fin m, ‖d' j - dStar j‖) ((κD ^ k) d) :=
      integrable_finsetSum _ fun j _ ↦ hint_n j
    have hconst : f (dStar, dStar i) = ∫ _d', f (dStar, dStar i) ∂((κD ^ k) d) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [iteratedKernelExpect_apply, hconst, ← integral_sub hint_f (integrable_const _)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (hint_f.sub (integrable_const _)).norm ((hint_s.add (hint_n i)).const_mul L_f)
      (fun d' ↦ hf d' (d' i) _ _)).trans_eq ?_)
    simp only [Pi.add_apply]; dsimp [S_k]; simp_rw [iteratedKernelExpect_apply]
    rw [integral_const_mul, integral_add hint_s (hint_n i),
      integral_finsetSum _ (fun j _ ↦ hint_n j)]
  have hSk : S_k ≤ (∑ j : Fin m, ‖d j - dStar j‖) *
      rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [dStar, bestResponseVec_apply, mul_comm] using
      iteratedKernelExpect_abrDKernel_norm_le hb1 hbm hgrad_m hμ hα hconv hsmooth j k d
  calc
    (m : ℝ)⁻¹ * ‖∑ i : Fin m,
        (iteratedKernelExpect κD k (fun d' ↦ f (d', d' i)) d - f (dStar, dStar i))‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
            (L_f * (S_k + iteratedKernelExpect κD k (fun d' ↦ ‖d' i - dStar i‖) d)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
        (inv_nonneg.mpr hm_pos.le)
    _ = L_f * (1 + 1 / (m : ℝ)) * S_k := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change (m : ℝ)⁻¹ * (L_f * ((m : ℝ) * S_k + S_k)) = L_f * (1 + 1 / (m : ℝ)) * S_k
      field_simp [hm_pos.ne']
    _ ≤ L_f * (1 + 1 / (m : ℝ)) * (∑ j : Fin m, ‖d j - dStar j‖) *
          rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k :=
      (mul_le_mul_of_nonneg_left hSk (by positivity)).trans_eq (by ring)

/-- **Asymptotic ergodicity limit** (Appendix A.2, `main.tex:701-704`):
`P_θ^k f(d, z) → 𝔼_{z' ~ 𝒟(θ)}[f(d*(θ), z')]`. -/
theorem tendsto_iteratedKernelExpect_abrKernel {m b : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α L_f : ℝ} {θ : E} (hμ : 0 < μ_U) (hα : 0 < α) (hstep : α * L_U ^ 2 < 2 * μ_U)
    (hLf : 0 ≤ L_f)
    (hconv : ∀ j : Fin m, StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ))
    {f : ((Fin m → Z) × Z) → F}
    (hf : ∀ d₁ z₁ d₂ z₂, ‖f (d₁, z₁) - f (d₂, z₂)‖ ≤
      L_f * ((∑ j : Fin m, ‖d₁ j - d₂ j‖) + ‖z₁ - z₂‖))
    (d : Fin m → Z) (z : Z) :
    Tendsto (fun k : ℕ ↦ iteratedKernelExpect
        (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k f (d, z))
      atTop (𝓝 (∫ z', f (bestResponseVec U d_bar θ, z') ∂(shiftedEmpiricalDist U d_bar θ))) := by
  obtain ⟨hρ0, hρ1⟩ := rbcdRate_mem_Ico hb1 hbm (gradAscentStepRate_nonneg α μ_U L_U)
    (gradAscentStepRate_lt_one hα hstep)
  let C : ℝ := L_f * (1 + 1 / (m : ℝ)) * ∑ j : Fin m, ‖d j - bestResponseVec U d_bar θ j‖
  have hpow : Tendsto (fun k : ℕ ↦ C * rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k)
      atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact norm_iteratedKernelExpect_abrKernel_sub_le hb1 hbm hgrad_m hμ hα.le hLf hconv hsmooth
    hf hk d z

/-- Lifted target distribution on `(Fin m → Z) × Z` pairing `bestResponseVec U d_bar θ`
with `𝒟(θ)`. -/
def abrTargetDist {m : ℕ} (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E) :
    Measure ((Fin m → Z) × Z) :=
  empiricalDist (fun i : Fin m ↦ (bestResponseVec U d_bar θ, bestResponseVec U d_bar θ i))

/-- Sample gradient lifted to the joint agent-learner state `s = (d, z)` via `s.2`. -/
def abrSampleGrad {m : ℕ} (gradL : E → Z → E) (θ : E) (s : (Fin m → Z) × Z) : E := gradL θ s.2

omit [MeasurableSpace E] [InnerProductSpace ℝ Z] in
theorem decoupledGrad_abrTargetDist {m : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (gradL : E → Z → E) (θ₁ θ₂ : E) :
    Performative.decoupledGrad (abrTargetDist U d_bar) (abrSampleGrad gradL) θ₁ θ₂ =
      Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL θ₁ θ₂ := by
  rw [Performative.decoupledGrad_apply, Performative.decoupledGrad_apply, abrTargetDist,
    shiftedEmpiricalDist_apply, integral_empiricalDist, integral_empiricalDist]; rfl

/-- Constructive series solution `∑' k : ℕ, P_θ^k (gradL θ ·.2 - ∇f(θ; θ)) (d, z)` of the
Poisson equation for `abrKernel`. -/
def abrPoissonSol {m : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Z → Z → E → ℝ) (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ)
    (gradL : E → Z → E) (θ : E) (s : (Fin m → Z) × Z) : E :=
  ∑' k : ℕ, iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k
    (fun s' ↦ gradL θ s'.2 -
      Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL θ θ) s

/-- Norm-summability of the Poisson series terms under strong concavity and gradient
Lipschitzness. -/
theorem summable_abrPoissonSol_term {m b : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α L : ℝ} {gradL : E → Z → E} (hμ : 0 < μ_U) (hα : 0 < α)
    (hstep : α * L_U ^ 2 < 2 * μ_U) (hlip : IsJointLipschitzGrad L gradL)
    (hconv : ∀ (θ : E) (j : Fin m), StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ (θ : E) (j : Fin m), TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ))
    (θ : E) (s : (Fin m → Z) × Z) :
    Summable fun k : ℕ ↦
      ‖iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k
        (fun s' ↦ gradL θ s'.2 -
          Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL θ θ) s‖ := by
  have hm1 : 1 ≤ m := hb1.trans hbm
  let _ : NeZero m := ⟨by omega⟩
  let _ := isMarkovKernel_abrKernel hbm gradU d_bar hgrad_m α
  let κ := sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ
  have _ : IsMarkovKernel κ := by dsimp [κ]; rw [sliceKernel_def]; infer_instance
  obtain ⟨hρ0, hρ1⟩ := rbcdRate_mem_Ico hb1 hbm (gradAscentStepRate_nonneg α μ_U L_U)
    (gradAscentStepRate_lt_one hα hstep)
  let C : ℝ := L * (1 + 1 / (m : ℝ)) * ∑ j : Fin m, ‖s.1 j - bestResponseVec U d_bar θ j‖
  have hgeom : Summable fun k : ℕ ↦ C * rbcdRate m b (gradAscentStepRate α μ_U L_U) ^ k :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  rw [← summable_nat_add_iff 1] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  have hint : Integrable (fun s' : (Fin m → Z) × Z ↦ gradL θ s'.2) ((κ ^ (k + 1)) s) :=
    integrable_sliceKernel_abrKernel_pow gradU d_bar b hgrad_m α θ _ (k + 1) s
  have heq : iteratedKernelExpect κ (k + 1)
        (fun s' ↦ gradL θ s'.2 -
          Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL θ θ) s =
      iteratedKernelExpect κ (k + 1) (fun s' ↦ gradL θ s'.2) s -
        ∫ z', gradL θ z' ∂(shiftedEmpiricalDist U d_bar θ) := by
    simp_rw [iteratedKernelExpect_apply]
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
      Performative.decoupledGrad_apply]
  rw [heq]
  have hL : 0 ≤ L := (isJointLipschitzGrad_iff.mp hlip).1
  exact norm_iteratedKernelExpect_abrKernel_sub_le hb1 hbm hgrad_m hμ hα.le hL (hconv θ)
    (hsmooth θ) (fun _ z₁ _ z₂ ↦ (hlip.norm_sub_right_le θ z₁ z₂).trans (by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hL))
    (Nat.le_add_left 1 k) s.1 s.2

/-- **Constructive solution of the Poisson equation (`IsPoissonSolution`)** for `abrKernel`. -/
theorem isPoissonSolution_abrPoissonSol {m b : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    {μ_U L_U α L : ℝ} {gradL : E → Z → E} (hμ : 0 < μ_U) (hα : 0 < α)
    (hstep : α * L_U ^ 2 < 2 * μ_U) (hlip : IsJointLipschitzGrad L gradL)
    (hgradL_m : StronglyMeasurable (Function.uncurry gradL))
    (hbr_m : ∀ i : Fin m, Measurable (bestResponse U (d_bar i)))
    (hconv : ∀ (θ : E) (j : Fin m), StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar j) θ))
    (hsmooth : ∀ (θ : E) (j : Fin m), TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar j) θ)
      (fun z' ↦ -gradU z' (d_bar j) θ)) :
    IsPoissonSolution (abrTargetDist U d_bar) (abrKernel gradU d_bar b hgrad_m α)
      (abrSampleGrad gradL) (abrPoissonSol U gradU d_bar b hgrad_m α gradL) := by
  rw [isPoissonSolution_iff]
  let g : E → ((Fin m → Z) × Z) → E := fun θ s' ↦
    gradL θ s'.2 - Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL θ θ
  have hsum : ∀ (θ : E) (s : (Fin m → Z) × Z),
      Summable fun k : ℕ ↦
        iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k (g θ) s :=
    fun θ s ↦ Summable.of_norm
      (summable_abrPoissonSol_term hb1 hbm hgrad_m hμ hα hstep hlip hconv hsmooth θ s)
  have hterm_sm : ∀ k : ℕ, StronglyMeasurable (fun q : E × ((Fin m → Z) × Z) ↦
      iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) q.1)
        k (g q.1) q.2) := by
    intro k; induction k with
    | zero =>
      have hg1 : StronglyMeasurable fun q : E × ((Fin m → Z) × Z) ↦ gradL q.1 q.2.2 :=
        hgradL_m.comp_measurable (measurable_fst.prodMk measurable_snd.snd)
      have hfn : (fun q : E × ((Fin m → Z) × Z) ↦
            Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL q.1 q.1) =
          fun q ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, gradL q.1 (bestResponse U (d_bar i) q.1) := by
        ext q; rw [Performative.decoupledGrad_apply, shiftedEmpiricalDist_apply,
          integral_empiricalDist]; simp only [bestResponseVec_apply]
      have hg2 : StronglyMeasurable fun q : E × ((Fin m → Z) × Z) ↦
          Performative.decoupledGrad (shiftedEmpiricalDist U d_bar) gradL q.1 q.1 := by
        rw [hfn]
        exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          hgradL_m.comp_measurable
            (measurable_fst.prodMk ((hbr_m i).comp measurable_fst))).fun_const_smul (m : ℝ)⁻¹
      simpa only [iteratedKernelExpect_zero, g] using hg1.fun_sub hg2
    | succ k ih =>
      simp_rw [iteratedKernelExpect_sliceKernel_abrKernel_succ]
      exact (Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ih.comp_measurable
        (measurable_fst.prodMk (measurable_abrNextState_joint hgrad_m α p))).fun_const_smul _
  refine ⟨stronglyMeasurable_of_tendsto atTop
    (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hterm_sm k)
    (tendsto_pi_nhds.mpr fun q ↦ (hsum q.1 q.2).hasSum.tendsto_sum_nat), fun θ s ↦ ?_⟩
  rw [decoupledGrad_abrTargetDist, abrSampleGrad, kernelExpect_sliceKernel_abrKernel]
  simp only [abrPoissonSol]
  rw [← Summable.tsum_finsetSum (fun p _ ↦ hsum θ _),
    ← tsum_const_smul'' ((m.choose b * m : ℕ) : ℝ)⁻¹]
  simp_rw [← iteratedKernelExpect_sliceKernel_abrKernel_succ]
  change g θ s = (∑' k : ℕ, iteratedKernelExpect _ k (g θ) s) -
    ∑' k : ℕ, iteratedKernelExpect _ (k + 1) (g θ) s
  rw [(hsum θ s).tsum_eq_zero_add, iteratedKernelExpect_zero, add_sub_cancel_right]

end GeometricErgodicity

/-! ### 4. Credit Scoring Loss and Agent Utility Functions -/

section CreditScoring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma abs_sigmoid_sub_le (t₁ t₂ : ℝ) :
    |Real.sigmoid t₁ - Real.sigmoid t₂| ≤ (1 / 4 : ℝ) * |t₁ - t₂| := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.sigmoid (Real.sigmoid t * (1 - Real.sigmoid t)) Set.univ t :=
    fun t _ ↦ (Real.hasDerivAt_sigmoid t).hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖Real.sigmoid t * (1 - Real.sigmoid t)‖ ≤ 1 / 4 := by
    intro t _; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg t)
      (sub_nonneg.mpr (Real.sigmoid_le_one t)))]; nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.mem_univ t₂) (Set.mem_univ t₁)

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hm : MonotoneOn (deriv fun t : ℝ ↦ Real.log (1 + Real.exp t)) (interior Set.univ) := by
    rw [Real.deriv_log_one_add_exp]; exact Real.sigmoid_monotone.monotoneOn _
  exact hm.convexOn_of_deriv convex_univ
    (fun t _ ↦ (Real.hasDerivAt_log_one_add_exp t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (Real.hasDerivAt_log_one_add_exp t).differentiableAt.differentiableWithinAt)

private lemma convexOn_affine_inner (v : X) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x' : X ↦ c + ⟪v, x'⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  linarith [show a * c + b * c = (a + b) * c by ring, congrArg (· * c) hab]

private lemma hasLipschitzGrad_log_one_add_exp_inner (v : X) :
    TauCeti.HasLipschitzGrad (‖v‖ ^ 2 / 4) (fun x : X ↦ Real.log (1 + Real.exp ⟪v, x⟫_ℝ))
      (fun x ↦ Real.sigmoid ⟪v, x⟫_ℝ • v) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · refine ((Real.hasDerivAt_log_one_add_exp ⟪v, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ v).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul]
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      |Real.sigmoid ⟪v, x₁⟫_ℝ - Real.sigmoid ⟪v, x₂⟫_ℝ| * ‖v‖
          ≤ ((1 / 4 : ℝ) * |⟪v, x₁ - x₂⟫_ℝ|) * ‖v‖ := by
        gcongr; simpa only [inner_sub_right] using abs_sigmoid_sub_le ⟪v, x₁⟫_ℝ ⟪v, x₂⟫_ℝ
      _ ≤ ((1 / 4 : ℝ) * (‖v‖ * ‖x₁ - x₂‖)) * ‖v‖ := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (‖v‖ ^ 2 / 4) * ‖x₁ - x₂‖ := by ring

/-- Credit-scoring regularized logistic loss (`\label{eq:obj_cred}`, `main.tex:602-604`). -/
def credLoss (β : ℝ) (θ : X) (z : X × ℝ) : ℝ :=
  (β / 2) * ‖θ‖ ^ 2 + Real.log (1 + Real.exp ⟪θ, z.1⟫_ℝ) - z.2 * ⟪θ, z.1⟫_ℝ

theorem credLoss_def (β : ℝ) : credLoss (X := X) β = fun θ z ↦
    (β / 2) * ‖θ‖ ^ 2 + Real.log (1 + Real.exp ⟪θ, z.1⟫_ℝ) - z.2 * ⟪θ, z.1⟫_ℝ := by rfl

@[simp, grind =]
theorem credLoss_apply (β : ℝ) (θ : X) (z : X × ℝ) : credLoss β θ z =
    (β / 2) * ‖θ‖ ^ 2 + Real.log (1 + Real.exp ⟪θ, z.1⟫_ℝ) - z.2 * ⟪θ, z.1⟫_ℝ := by rfl

/-- Parameter gradient `β • θ + ((1 + exp (-⟪θ, z.1⟫_ℝ))⁻¹ - z.2) • z.1` of `credLoss`. -/
def credGrad (β : ℝ) (θ : X) (z : X × ℝ) : X :=
  β • θ + ((1 + Real.exp (-⟪θ, z.1⟫_ℝ))⁻¹ - z.2) • z.1

theorem credGrad_def (β : ℝ) : credGrad (X := X) β =
    fun θ z ↦ β • θ + ((1 + Real.exp (-⟪θ, z.1⟫_ℝ))⁻¹ - z.2) • z.1 := by rfl

@[simp, grind =]
theorem credGrad_apply (β : ℝ) (θ : X) (z : X × ℝ) :
    credGrad β θ z = β • θ + ((1 + Real.exp (-⟪θ, z.1⟫_ℝ))⁻¹ - z.2) • z.1 := by rfl

/-- `credLoss β · z` is `β`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_credLoss (β : ℝ) (z : X × ℝ) :
    StrongConvexOn Set.univ β (fun θ ↦ credLoss β θ z) := by
  rw [strongConvexOn_iff_convex]
  have hlog : ConvexOn ℝ Set.univ (fun θ : X ↦ Real.log (1 + Real.exp ⟪θ, z.1⟫_ℝ)) := by
    simpa only [Set.preimage_univ, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm z.1] using
      convexOn_log_one_add_exp.comp_linearMap (innerSL ℝ z.1).toLinearMap
  refine (hlog.add (convexOn_affine_inner (-z.2 • z.1) 0)).congr fun θ _ ↦ ?_
  simp only [Pi.add_apply, credLoss_apply, inner_smul_left, conj_trivial, real_inner_comm z.1]
  ring

/-- When `0 ≤ β`, `credLoss β · z` is `(β + ‖z.1‖ ^ 2 / 4)`-smooth with gradient
`credGrad β · z`. -/
theorem hasLipschitzGrad_credLoss {β : ℝ} (hβ : 0 ≤ β) (z : X × ℝ) :
    TauCeti.HasLipschitzGrad (β + ‖z.1‖ ^ 2 / 4) (fun θ ↦ credLoss β θ z)
      (fun θ ↦ credGrad β θ z) := by
  have hlog := hasLipschitzGrad_log_one_add_exp_inner z.1; rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hnorm := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt θ).const_mul β
    have hlin : HasFDerivAt (fun θ' : X ↦ z.2 * ⟪z.1, θ'⟫_ℝ) (z.2 • innerSL ℝ z.1) θ := by
      simpa only [smul_eq_mul, innerSL_apply_apply] using
        (innerSL ℝ z.1).hasFDerivAt.const_mul z.2
    have hfn : (fun θ' : X ↦ credLoss β θ' z) = fun θ' ↦
        β * (‖θ'‖ ^ 2 / 2) + Real.log (1 + Real.exp ⟪z.1, θ'⟫_ℝ) - z.2 * ⟪z.1, θ'⟫_ℝ := by
      ext θ'; simp only [credLoss_apply, real_inner_comm z.1]; ring
    rw [hfn]; refine ((hnorm.add (hlog.hasFDerivAt θ)).sub hlin).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, credGrad_apply,
      Real.sigmoid_def, real_inner_comm z.1 θ, inner_add_left, inner_smul_left, conj_trivial,
      smul_eq_mul, id_eq]; ring
  · have hdiff : credGrad β θ₁ z - credGrad β θ₂ z = β • (θ₁ - θ₂) +
        (Real.sigmoid ⟪z.1, θ₁⟫_ℝ • z.1 - Real.sigmoid ⟪z.1, θ₂⟫_ℝ • z.1) := by
      simp only [credGrad_apply, Real.sigmoid_def, real_inner_comm z.1]; module
    rw [hdiff]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]; linarith [hlog.lipschitz θ₁ θ₂]

/-- When `0 < β`, the credit-scoring regularized logistic loss `credLoss β` satisfies
Assumption 1 (`IsStronglyConvexLoss β (credLoss β) (credGrad β)`, `main.tex:603-605`). -/
theorem isStronglyConvexLoss_credLoss {β : ℝ} (hβ : 0 < β) :
    IsStronglyConvexLoss β (credLoss (X := X) β) (credGrad (X := X) β) :=
  isStronglyConvexLoss_iff.mpr
    ⟨hβ, fun θ z ↦ (hasLipschitzGrad_credLoss hβ.le z).hasFDerivAt θ,
      fun z ↦ strongConvexOn_credLoss β z⟩

/-- Quadratic-cost strategic utility `U_q(x'; x, θ) = ⟪θ, x'⟫_ℝ - ‖x' - x‖ ^ 2 / (2 * ε)`. -/
def quadUtil (ε : ℝ) (x' x θ : X) : ℝ := ⟪θ, x'⟫_ℝ - ‖x' - x‖ ^ 2 / (2 * ε)

@[simp, grind =]
theorem quadUtil_apply (ε : ℝ) (x' x θ : X) :
    quadUtil ε x' x θ = ⟪θ, x'⟫_ℝ - ‖x' - x‖ ^ 2 / (2 * ε) := by rfl

/-- First-argument gradient `θ - (1 / ε) • (x' - x)` of `quadUtil`. -/
def quadUtilGrad (ε : ℝ) (x' x θ : X) : X := θ - (1 / ε) • (x' - x)

@[simp, grind =]
theorem quadUtilGrad_apply (ε : ℝ) (x' x θ : X) :
    quadUtilGrad ε x' x θ = θ - (1 / ε) • (x' - x) := by rfl

/-- `-quadUtil ε · x θ` is `(1 / ε)`-strongly convex on `Set.univ` for every `ε ≠ 0`. -/
theorem strongConvexOn_neg_quadUtil {ε : ℝ} (hε : ε ≠ 0) (x θ : X) :
    StrongConvexOn Set.univ (1 / ε) (fun x' ↦ -quadUtil ε x' x θ) := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_affine_inner (-(1 / ε) • x - θ) (‖x‖ ^ 2 / (2 * ε))).congr fun x' _ ↦ ?_
  simp only [quadUtil_apply, norm_sub_sq_real, inner_sub_left, inner_smul_left, conj_trivial,
    real_inner_comm x x']; field_simp [hε]; ring

/-- When `0 < ε`, `-quadUtil ε · x θ` is `(1 / ε)`-smooth with gradient
`-quadUtilGrad ε · x θ`. -/
theorem hasLipschitzGrad_neg_quadUtil {ε : ℝ} (hε : 0 < ε) (x θ : X) :
    TauCeti.HasLipschitzGrad (1 / ε) (fun x' ↦ -quadUtil ε x' x θ)
      (fun x' ↦ -quadUtilGrad ε x' x θ) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by positivity, fun x' ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hshift : HasFDerivAt (fun y : X ↦ ‖y - x‖ ^ 2 / 2) (innerSL ℝ (x' - x)) x' := by
      have hcomp := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x' - x)).comp x'
        ((hasFDerivAt_id x').sub_const x)
      refine hcomp.congr_fderiv ?_; ext v; simp
    have hfn : (fun y : X ↦ -quadUtil ε y x θ) =
        fun y ↦ (1 / ε) * (‖y - x‖ ^ 2 / 2) - ⟪θ, y⟫_ℝ := by
      ext y; rw [quadUtil_apply]; field_simp [hε.ne']; ring
    rw [hfn]; refine ((hshift.const_mul (1 / ε)).sub (innerSL ℝ θ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, innerSL_apply_apply, quadUtilGrad_apply, neg_sub,
      inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul]
  · have hdiff : (-quadUtilGrad ε x₁ x θ) - (-quadUtilGrad ε x₂ x θ) = (1 / ε) • (x₁ - x₂) := by
      simp only [quadUtilGrad_apply]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]

/-- Closed-form global maximizer of `quadUtil`: optimal iff `x' = x + ε • θ` (`0 < ε`). -/
theorem isMaxOn_quadUtil_iff {ε : ℝ} (hε : 0 < ε) (x θ x' : X) :
    IsMaxOn (fun y ↦ quadUtil ε y x θ) Set.univ x' ↔ x' = x + ε • θ := by
  have hcomplete : ∀ y : X, quadUtil ε y x θ =
      ⟪θ, x⟫_ℝ + (ε / 2) * ‖θ‖ ^ 2 - ‖y - (x + ε • θ)‖ ^ 2 / (2 * ε) := fun y ↦ by
    have hsub : y - (x + ε • θ) = (y - x) - ε • θ := by abel
    have hyθ : ⟪y, θ⟫_ℝ = ⟪θ, y⟫_ℝ := real_inner_comm _ _
    have hxθ : ⟪x, θ⟫_ℝ = ⟪θ, x⟫_ℝ := real_inner_comm _ _
    rw [quadUtil_apply, hsub]; simp_rw [norm_sub_sq_real]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, inner_smul_right, inner_sub_left, hyθ, hxθ]
    field_simp [hε.ne']; ring
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_univ, true_implies, hcomplete]
  refine ⟨fun hmax ↦ ?_, fun h y ↦ ?_⟩
  · have h0 := hmax (x + ε • θ)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at h0
    have hsq0 : ‖x' - (x + ε • θ)‖ ^ 2 ≤ 0 :=
      (div_nonpos_iff.mp (by linarith : ‖x' - (x + ε • θ)‖ ^ 2 / (2 * ε) ≤ 0)).resolve_left
        (fun h ↦ by linarith [h.2]) |>.1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  · subst h; rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    linarith [show 0 ≤ ‖y - (x + ε • θ)‖ ^ 2 / (2 * ε) by positivity]

/-- Closed-form evaluation `bestResponse (quadUtil ε) x θ = x + ε • θ` for `0 < ε`. -/
@[simp]
theorem bestResponse_quadUtil [CompleteSpace X] {ε : ℝ} (hε : 0 < ε) (x θ : X) :
    bestResponse (quadUtil ε) x θ = x + ε • θ :=
  (isMaxOn_quadUtil_iff hε x θ _).mp (isMaxOn_bestResponse (one_div_pos.mpr hε)
    (strongConvexOn_neg_quadUtil hε.ne' x θ) (hasLipschitzGrad_neg_quadUtil hε x θ))

/-- Under `quadUtil` (`0 < ε`), the shifted empirical distribution is `ε`-sensitive in `W₁`. -/
theorem isEpsilonSensitive_quadShiftedEmpiricalDist [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (x_bar : Fin m → X) :
    Performative.IsEpsilonSensitive (shiftedEmpiricalDist (quadUtil ε) x_bar) ε := by
  rw [Performative.isEpsilonSensitive_iff]; simp only [shiftedEmpiricalDist_apply]
  refine ⟨hε.le, fun θ θ' ↦ (wassersteinEDist_empiricalDist_le
    continuous_edist.measurable _ _).trans ?_⟩
  have hterm : ∀ i : Fin m, edist (bestResponseVec (quadUtil ε) x_bar θ i)
      (bestResponseVec (quadUtil ε) x_bar θ' i) = ENNReal.ofReal (ε * dist θ θ') := fun i ↦ by
    simp only [bestResponseVec_apply, bestResponse_quadUtil hε, edist_dist, dist_eq_norm]
    rw [show (x_bar i + ε • θ) - (x_bar i + ε • θ') = ε • (θ - θ') by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
      (ENNReal.natCast_ne_top m), one_mul]

/-- Logistic-cost strategic utility `U_lg(x'; x, θ)`. -/
def logisticUtil (ε y : ℝ) (x' x θ : X) : ℝ :=
  y * ⟪θ, x'⟫_ℝ - Real.log (1 + Real.exp ⟪θ, x'⟫_ℝ) - ‖x' - x‖ ^ 2 / (2 * ε)

@[simp, grind =]
theorem logisticUtil_apply (ε y : ℝ) (x' x θ : X) : logisticUtil ε y x' x θ =
    y * ⟪θ, x'⟫_ℝ - Real.log (1 + Real.exp ⟪θ, x'⟫_ℝ) - ‖x' - x‖ ^ 2 / (2 * ε) := by rfl

/-- First-argument gradient `(y - (1 + exp (-⟪θ, x'⟫_ℝ))⁻¹) • θ - (1 / ε) • (x' - x)` of
`logisticUtil`. -/
def logisticUtilGrad (ε y : ℝ) (x' x θ : X) : X :=
  (y - (1 + Real.exp (-⟪θ, x'⟫_ℝ))⁻¹) • θ - (1 / ε) • (x' - x)

@[simp, grind =]
theorem logisticUtilGrad_apply (ε y : ℝ) (x' x θ : X) : logisticUtilGrad ε y x' x θ =
    (y - (1 + Real.exp (-⟪θ, x'⟫_ℝ))⁻¹) • θ - (1 / ε) • (x' - x) := by rfl

/-- For every `ε ≠ 0`, `-logisticUtil ε y · x θ` is `(1 / ε)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_neg_logisticUtil {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) (x θ : X) :
    StrongConvexOn Set.univ (1 / ε) (fun x' ↦ -logisticUtil ε y x' x θ) := by
  rw [strongConvexOn_iff_convex]
  have hlog : ConvexOn ℝ Set.univ (fun x' : X ↦ Real.log (1 + Real.exp ⟪θ, x'⟫_ℝ)) := by
    simpa only [Set.preimage_univ, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
      convexOn_log_one_add_exp.comp_linearMap (innerSL ℝ θ).toLinearMap
  refine (hlog.add (convexOn_affine_inner (-(1 / ε) • x - y • θ) (‖x‖ ^ 2 / (2 * ε)))).congr
    fun x' _ ↦ ?_
  simp only [Pi.add_apply, logisticUtil_apply, norm_sub_sq_real, inner_sub_left, inner_smul_left,
    conj_trivial, real_inner_comm x x']; field_simp [hε]; ring

/-- When `0 < ε`, `-logisticUtil ε y · x θ` is `(1 / ε + ‖θ‖ ^ 2 / 4)`-smooth. -/
theorem hasLipschitzGrad_neg_logisticUtil {ε : ℝ} (hε : 0 < ε) (y : ℝ) (x θ : X) :
    TauCeti.HasLipschitzGrad (1 / ε + ‖θ‖ ^ 2 / 4) (fun x' ↦ -logisticUtil ε y x' x θ)
      (fun x' ↦ -logisticUtilGrad ε y x' x θ) := by
  have hq := hasLipschitzGrad_neg_quadUtil hε x θ
  have hlog := hasLipschitzGrad_log_one_add_exp_inner θ
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x' ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x'' : X ↦ (1 - y) * ⟪θ, x''⟫_ℝ) ((1 - y) • innerSL ℝ θ) x' := by
      simpa only [smul_eq_mul, innerSL_apply_apply] using
        (innerSL ℝ θ).hasFDerivAt.const_mul (1 - y)
    have hfn : (fun x'' : X ↦ -logisticUtil ε y x'' x θ) = fun x'' ↦
        (-quadUtil ε x'' x θ) + Real.log (1 + Real.exp ⟪θ, x''⟫_ℝ) + (1 - y) * ⟪θ, x''⟫_ℝ := by
      ext x''; rw [logisticUtil_apply, quadUtil_apply]; ring
    rw [hfn]
    refine (((hq.hasFDerivAt x').add (hlog.hasFDerivAt x')).add hlin).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, innerSL_apply_apply, quadUtilGrad_apply,
      logisticUtilGrad_apply, Real.sigmoid_def, neg_sub, inner_sub_left, inner_smul_left,
      conj_trivial, smul_eq_mul]; ring
  · have hdiff : (-logisticUtilGrad ε y x₁ x θ) - (-logisticUtilGrad ε y x₂ x θ) =
        ((-quadUtilGrad ε x₁ x θ) - (-quadUtilGrad ε x₂ x θ)) +
          (Real.sigmoid ⟪θ, x₁⟫_ℝ • θ - Real.sigmoid ⟪θ, x₂⟫_ℝ • θ) := by
      simp only [logisticUtilGrad_apply, quadUtilGrad_apply, Real.sigmoid_def]; module
    rw [hdiff]
    linarith [norm_add_le ((-quadUtilGrad ε x₁ x θ) - (-quadUtilGrad ε x₂ x θ))
      (Real.sigmoid ⟪θ, x₁⟫_ℝ • θ - Real.sigmoid ⟪θ, x₂⟫_ℝ • θ),
      hq.lipschitz x₁ x₂, hlog.lipschitz x₁ x₂]

/-- Existence and uniqueness of the exact best response for `logisticUtil` when `0 < ε`. -/
theorem existsUnique_isMaxOn_logisticUtil [CompleteSpace X] {ε : ℝ} (hε : 0 < ε)
    (y : ℝ) (x θ : X) :
    ∃! xStar : X, IsMaxOn (fun x' ↦ logisticUtil ε y x' x θ) Set.univ xStar :=
  existsUnique_isMaxOn_utility (one_div_pos.mpr hε) (strongConvexOn_neg_logisticUtil hε.ne' y x θ)
    (hasLipschitzGrad_neg_logisticUtil hε y x θ)

end CreditScoring

end Papers.arxiv_2110_00800
end
