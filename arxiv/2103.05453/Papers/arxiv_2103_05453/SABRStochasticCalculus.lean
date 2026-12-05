module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05453.SABRGreeksAndIto
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SABR Stochastic Calculus, Product Itô Rule, and Drift Discrepancies

Formalizes the stochastic-process derivations of Section 4.1 of Hagan,
Lesniewski, Skoufis, and Woodward (2021), *Portfolio risk allocation through Shapley value*
(`arXiv:2103.05453v1`), under standard Lean axioms:

1. General correlated multi-Brownian squaring and product Itô rules (`isMultiLocalItoProcess_sq`,
   `isMultiLocalItoProcess_mul`) and local stochastic-integral constructor
   (`isMultiLocalItoProcess_of_localItoIntegral`).
2. Concrete correlated normal-SABR `IsMultiLocalItoProcess` SDE solutions (`sabrExpVol`,
   `sabrNormalForward`) and the `main.tex:510` orthogonalized-diffusion counterexample
   (omitted `√(1 - ρ²)` in `dσ^⊥_t`).
3. Bilinear product SDE `sabr_forward_mul_vol_ito`, smooth cross-smile `dσ^imp_t` Itô expansion
   (`sabr_crossSmile_ito`), `MultiWienerSpace (Fin 2)` quadratic-variation drift integral, and
   `main.tex:514, 519, 547` counterexamples on `IsMultiLocalItoProcess` and
   `normalCallPrice` + `compositeOptionValue` brackets.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2103_05453

/-! ### 1. Multi-Brownian local Itô integral constructor and correlated product rule -/

/-- A `ℱ 0`-strongly measurable initial value plus a multi-Brownian local Itô integral is an
`IsMultiLocalItoProcess` with zero drift and diffusion `b`. -/
theorem isMultiLocalItoProcess_of_localItoIntegral {κ : Type*} [Fintype κ]
    {X₀ : MultiWienerSpace κ → ℝ} (hX₀ : StronglyMeasurable[multiWienerFiltration κ 0] X₀)
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    IsMultiLocalItoProcess (fun t ω ↦ X₀ ω + multiWienerLocalItoIntegral b t ω) X₀
      (fun _ _ ↦ 0) b :=
  ⟨(IsMultiLocalItoProcess.const hX₀).isStronglyPredictable_X.add
      (isStronglyPredictable_multiWienerLocalItoIntegral b),
    (ae_continuous_multiWienerLocalItoIntegral hb).mono fun _ h ↦ continuous_const.add h,
    stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, hb,
    .of_forall fun ω t ↦ by simp⟩

/-- Squaring rule for `IsMultiLocalItoProcess`, derived from
`IsMultiLocalItoProcess.comp_contDiff`. -/
theorem isMultiLocalItoProcess_sq {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- General correlated multi-Brownian Itô product rule for `IsMultiLocalItoProcess`, derived by
polarizing `isMultiLocalItoProcess_sq`. -/
theorem isMultiLocalItoProcess_mul {κ : Type*} [Fintype κ]
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * d k t ω)
      (fun k t ω ↦ X t ω * d k t ω + Y t ω * b k t ω) := by
  let ℱ := multiWienerFiltration κ
  have hpol := (((isMultiLocalItoProcess_sq (hX.add hY)).sub
    (isMultiLocalItoProcess_sq hX)).sub (isMultiLocalItoProcess_sq hY)).smul (1 / 2)
  have hcov_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ b k t ω * d k t ω) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable
  refine hpol.congr_ae (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    (((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift)).add hcov_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable).add
      (hY.isStronglyPredictable_X.mul
        (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable))
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]
      have hss : ∑ k : κ, (b k s ω + d k s ω) ^ 2 - ∑ k : κ, (b k s ω) ^ 2 -
          ∑ k : κ, (d k s ω) ^ 2 = 2 * ∑ k : κ, b k s ω * d k s ω := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [hss])
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)

/-! ### 2. Correlated SABR SDE solutions and orthogonalized diffusion discrepancy -/

/-- Exact exponential SABR stochastic-volatility process
`σ_t = σ₀ exp(α Z_t - (1 / 2) α² t)` on `MultiWienerSpace (Fin 2)`. -/
def sabrExpVol (σ₀ ρ α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  σ₀ * Real.exp (α * sabrBrownianZ ρ t ω - (1 / 2) * α ^ 2 * (t : ℝ))
theorem sabrExpVol_def (σ₀ ρ α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrExpVol σ₀ ρ α t ω =
      σ₀ * Real.exp (α * sabrBrownianZ ρ t ω - (1 / 2) * α ^ 2 * (t : ℝ)) := by
  simp only [sabrExpVol]

/-- `sabrExpVol σ₀ ρ α` solves the driftless SABR volatility SDE `dσ_t = α σ_t dZ_t` as an
`IsMultiLocalItoProcess` on `MultiWienerSpace (Fin 2)` for `ρ ∈ [-1, 1]`. -/
theorem isMultiLocalItoProcess_sabrExpVol (σ₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (α : ℝ) :
    IsMultiLocalItoProcess (sabrExpVol σ₀ ρ α) (fun _ ↦ σ₀) (fun _ _ ↦ 0)
      (sabrVolDiff ρ α (sabrExpVol σ₀ ρ α)) := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have hZ := ((isMultiLocalItoProcess_sabrBrownianZ ρ).smul α).comp_contDiff
    (Real.contDiff_exp.of_le le_top)
  have hexp := ((hZ.exp_mul (-(1 / 2) * α ^ 2)).smul σ₀)
  have heq : (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
      σ₀ * (Real.exp (-(1 / 2) * α ^ 2 * (t : ℝ)) *
        Real.exp (α * sabrBrownianZ ρ t ω))) = sabrExpVol σ₀ ρ α := by
    ext t ω; rw [sabrExpVol_def, ← Real.exp_add]; congr 2; ring
  have heq_pt (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
      σ₀ * (Real.exp (-(1 / 2) * α ^ 2 * (s : ℝ)) *
        Real.exp (α * sabrBrownianZ ρ s ω)) = sabrExpVol σ₀ ρ α s ω :=
    congrFun (congrFun heq s) ω
  have hpred_σ : IsStronglyPredictable (multiWienerFiltration (Fin 2)) (sabrExpVol σ₀ ρ α) := by
    rw [← heq]; exact hexp.isStronglyPredictable_X
  refine hexp.congr_ae hpred_σ stronglyMeasurable_const
    (fun k ↦ by
      fin_cases k <;> dsimp
      · rw [show sabrVolDiff ρ α (sabrExpVol σ₀ ρ α) 0 =
            fun t ω ↦ (α * ρ) * sabrExpVol σ₀ ρ α t ω by
          ext t ω; simp only [sabrVolDiff_def, ↓reduceIte]; ring]
        exact hpred_σ.const_mul _
      · rw [show sabrVolDiff ρ α (sabrExpVol σ₀ ρ α) 1 =
            fun t ω ↦ (α * Real.sqrt (1 - ρ ^ 2)) * sabrExpVol σ₀ ρ α t ω by
          ext t ω; simp only [sabrVolDiff_def, Fin.isValue, one_ne_zero, ↓reduceIte]; ring]
        exact hpred_σ.const_mul _)
    (.of_forall fun ω t ↦ by rw [← heq]) (.of_forall fun ω ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
      simp only [Real.deriv_exp, mul_zero, zero_add, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      have hss : (α * ρ) ^ 2 + (α * Real.sqrt (1 - ρ ^ 2)) ^ 2 = α ^ 2 := by
        calc (α * ρ) ^ 2 + (α * Real.sqrt (1 - ρ ^ 2)) ^ 2
            = α ^ 2 * (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2) := by ring
          _ = α ^ 2 := by rw [hsq]; ring
      rw [hss]; ring)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
      rename_i ω
      simp only [Real.deriv_exp, sabrVolDiff_def]
      rw [← heq_pt s ω]
      fin_cases k
      · simp only [Fin.zero_eta, ↓reduceIte]; ring
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; ring)

/-- Concrete normal-backbone SABR forward process `F_t = F₀ + ∫₀ᵗ σ_s dW_s` paired with
`sabrExpVol σ₀ ρ α`. -/
def sabrNormalForward (F₀ σ₀ ρ α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  F₀ + multiWienerLocalItoIntegral (sabrForwardDiff (fun _ ↦ 1) (fun _ _ ↦ 0) (sabrExpVol σ₀ ρ α))
    t ω
theorem sabrNormalForward_def (F₀ σ₀ ρ α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrNormalForward F₀ σ₀ ρ α t ω = F₀ + multiWienerLocalItoIntegral
      (sabrForwardDiff (fun _ ↦ 1) (fun _ _ ↦ 0) (sabrExpVol σ₀ ρ α)) t ω := by
  simp only [sabrNormalForward]

/-- `sabrNormalForward F₀ σ₀ ρ α` solves `dF_t = σ_t dW_t` (`C = 1`) as an
`IsMultiLocalItoProcess` on `MultiWienerSpace (Fin 2)`. -/
theorem isMultiLocalItoProcess_sabrNormalForward (F₀ σ₀ : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α : ℝ) :
    IsMultiLocalItoProcess (sabrNormalForward F₀ σ₀ ρ α) (fun _ ↦ F₀) (fun _ _ ↦ 0)
      (sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α) (sabrExpVol σ₀ ρ α)) := by
  have hσ := isMultiLocalItoProcess_sabrExpVol σ₀ hρ α
  have h1 : LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := multiWienerMeasure (Fin 2))).mpr
      stronglyMeasurable_const
  have hloc_σ : LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (sabrExpVol σ₀ ρ α) := by
    simpa only [mul_one] using h1.mul_continuous_predictable hσ.isStronglyPredictable_X
      hσ.ae_continuous_X
  have hb : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2))
      (sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α) (sabrExpVol σ₀ ρ α) k) := by
    intro k; fin_cases k <;> dsimp
    · rw [show sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α)
          (sabrExpVol σ₀ ρ α) 0 = sabrExpVol σ₀ ρ α by
        ext s ω; simp [sabrForwardDiff_def]]
      exact hloc_σ
    · rw [show sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α)
          (sabrExpVol σ₀ ρ α) 1 = fun _ _ ↦ 0 by
        ext s ω; simp [sabrForwardDiff_def]]
      exact (locallyBrownianIntegrable_const_iff (P := multiWienerMeasure (Fin 2))).mpr
        stronglyMeasurable_zero
  have hbase := isMultiLocalItoProcess_of_localItoIntegral (κ := Fin 2)
    (X₀ := fun _ ↦ F₀) stronglyMeasurable_const hb
  have heq : sabrForwardDiff (fun _ ↦ 1) (fun _ _ ↦ 0) (sabrExpVol σ₀ ρ α) =
      sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α) (sabrExpVol σ₀ ρ α) := by
    ext k s ω'; fin_cases k <;> simp [sabrForwardDiff_def]
  have hF_eq : sabrNormalForward F₀ σ₀ ρ α = fun t ω ↦ F₀ +
      multiWienerLocalItoIntegral
        (sabrForwardDiff (fun _ ↦ 1) (sabrNormalForward F₀ σ₀ ρ α) (sabrExpVol σ₀ ρ α)) t ω := by
    ext t ω; simp only [sabrNormalForward_def, heq]
  have hpred_F : IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (sabrNormalForward F₀ σ₀ ρ α) := by
    rw [hF_eq]; exact hbase.isStronglyPredictable_X
  refine hbase.congr_ae hpred_F stronglyMeasurable_const
    (fun k ↦ (hb k).isStronglyPredictable)
    (.of_forall fun ω t ↦ (congrFun (congrFun hF_eq t) ω).symm) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)

/-- Repaired orthogonalized volatility diffusion `b_σ^⊥ = (0, α σ_t √(1 - ρ²))`. -/
def sabrOrthVegaDiff (ρ α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  if k = 0 then 0 else α * σProc t ω * Real.sqrt (1 - ρ ^ 2)
theorem sabrOrthVegaDiff_def (ρ α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrOrthVegaDiff ρ α σProc k t ω =
      if k = 0 then 0 else α * σProc t ω * Real.sqrt (1 - ρ ^ 2) := by
  simp only [sabrOrthVegaDiff]

/-- Literal `main.tex:510` diffusion `b_σ^{⊥,lit} = (0, α σ_t)` omitting `√(1 - ρ²)`. -/
def sabrOrthVegaDiffPaperLiteral (α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  if k = 0 then 0 else α * σProc t ω
theorem sabrOrthVegaDiffPaperLiteral_def (α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrOrthVegaDiffPaperLiteral α σProc k t ω = if k = 0 then 0 else α * σProc t ω := by
  simp only [sabrOrthVegaDiffPaperLiteral]

/-- Exact diffusion residual identity `b_σ - (ρ α / C(F)) b_F = sabrOrthVegaDiff` for `C(F) ≠ 0`. -/
theorem sabrOrthVegaDiff_eq_residual (C : ℝ → ℝ) (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (ρ α : ℝ) {k : Fin 2} {t : ℝ≥0} {ω : MultiWienerSpace (Fin 2)} (hC : C (F t ω) ≠ 0) :
    sabrVolDiff ρ α σProc k t ω - (ρ * α / C (F t ω)) * sabrForwardDiff C F σProc k t ω =
      sabrOrthVegaDiff ρ α σProc k t ω := by
  fin_cases k <;> dsimp
  · simp only [sabrVolDiff_def, sabrForwardDiff_def, sabrOrthVegaDiff_def, ↓reduceIte]
    field_simp [hC]; ring
  · simp only [sabrVolDiff_def, sabrForwardDiff_def, sabrOrthVegaDiff_def, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    ring

/-- Exact quadratic variation `⟨σ^⊥⟩_t = (1 - ρ²) ∫₀ᵗ α² σ_s² ds` (`ρ ∈ [-1, 1]`). -/
theorem sabrOrthVega_itoQuadVar (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    ∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiff ρ α σProc k) t ω =
      (1 - ρ ^ 2) * ∫ s in Set.Ioc 0 t, α ^ 2 * (σProc s ω) ^ 2 ∂nnvolume := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [Fin.sum_univ_two]
  simp only [itoQuadVar_apply, sabrOrthVegaDiff_def, ↓reduceIte, Fin.isValue, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, zero_add, one_ne_zero]
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    calc (α * σProc s ω * Real.sqrt (1 - ρ ^ 2)) ^ 2
        = Real.sqrt (1 - ρ ^ 2) ^ 2 * (α ^ 2 * (σProc s ω) ^ 2) := by ring
      _ = (1 - ρ ^ 2) * (α ^ 2 * (σProc s ω) ^ 2) := by rw [hsq]

/-- Counterexample on `MultiWienerSpace (Fin 2)` showing that omitting `√(1 - ρ²)` in `main.tex:510`
produces quadratic variation `1` instead of `3 / 4` (for `ρ = 1/2`, `α = 1`, `σ = 1`, `t = 1`). -/
theorem sabrOrthVega_literal_typo_counterexample (ω : MultiWienerSpace (Fin 2)) :
    let σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun _ _ ↦ 1
    (∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiff (1 / 2) 1 σProc k) 1 ω) = 3 / 4 ∧
      (∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiffPaperLiteral 1 σProc k) 1 ω) = 1 ∧
      (∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiff (1 / 2) 1 σProc k) 1 ω) ≠
        (∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiffPaperLiteral 1 σProc k) 1 ω) := by
  intro σProc
  have htrue : ∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiff (1 / 2) 1 σProc k) 1 ω = 3 / 4 := by
    rw [sabrOrthVega_itoQuadVar σProc ⟨by norm_num, by norm_num⟩ 1 1 ω]
    simp [σProc, Measure.real_def, nnvolume_Ioc]; norm_num
  have hlit : ∑ k : Fin 2, itoQuadVar (sabrOrthVegaDiffPaperLiteral 1 σProc k) 1 ω = 1 := by
    rw [Fin.sum_univ_two]
    simp [itoQuadVar_apply, sabrOrthVegaDiffPaperLiteral_def, σProc, Measure.real_def, nnvolume_Ioc]
  exact ⟨htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-! ### 3. SABR Itô drift expansions (`dσ^imp_t`, `dV_t`) and `main.tex:514` counterexamples -/

/-- Exact Itô SDE for `F_t * σ_t` under any `IsMultiLocalItoProcess` SABR pair `(F, σProc)`:
the cross-variation drift equals `ρ α σ_t² C(F_t)`. -/
theorem sabr_forward_mul_vol_ito {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc)) :
    IsMultiLocalItoProcess (fun t ω ↦ F t ω * σProc t ω) (fun ω ↦ F₀ ω * σ₀ ω)
      (fun t ω ↦ ρ * α * (σProc t ω) ^ 2 * C (F t ω))
      (fun k t ω ↦ F t ω * sabrVolDiff ρ α σProc k t ω +
        σProc t ω * sabrForwardDiff C F σProc k t ω) := by
  have hmul := isMultiLocalItoProcess_mul hF hσ
  have hdrift_eq : (fun t ω ↦ ρ * α * (σProc t ω) ^ 2 * C (F t ω)) =
      fun t ω ↦ sabrForwardDiff C F σProc 0 t ω * sabrVolDiff ρ α σProc 0 t ω := by
    ext t ω; simp only [sabrForwardDiff_def, sabrVolDiff_def, ↓reduceIte]; ring
  have hpred_drift : IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (fun t ω ↦ ρ * α * (σProc t ω) ^ 2 * C (F t ω)) := by
    rw [hdrift_eq]
    exact (hF.locallyBrownianIntegrable_diff 0).isStronglyPredictable.mul
      (hσ.locallyBrownianIntegrable_diff 0).isStronglyPredictable
  refine hmul.congr_ae hmul.isStronglyPredictable_X hpred_drift
    (fun k ↦ hmul.locallyBrownianIntegrable_diff k |>.isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [mul_zero, zero_add, Fin.sum_univ_two, sabrForwardDiff_def,
        sabrVolDiff_def, ↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, add_zero]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)

/-- Smooth bilinear-cross implied volatility smile `σ^imp(τ, F, σ) = σ + cCross * F * σ`. -/
def crossSmileVol (cCross : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := p.2.2 + cCross * p.2.1 * p.2.2
@[simp, grind =] theorem crossSmileVol_def (cCross : ℝ) (p : ℝ × ℝ × ℝ) :
    crossSmileVol cCross p = p.2.2 + cCross * p.2.1 * p.2.2 := by simp only [crossSmileVol]

/-- Exact Itô SDE (`dσ^imp_t`, `main.tex:513–514`) for `crossSmileVol cCross` along any
`IsMultiLocalItoProcess` SABR pair `(F, σProc)`: the second-order drift equals
`ρ α cCross σ_t² C(F_t)` (`= (1 / 2) σ_t² (2 ρ α C(F_t) ∂²σ^imp/(∂F∂σ))`). -/
theorem sabr_crossSmile_ito {C : ℝ → ℝ}
    {F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {F₀ σ₀ : MultiWienerSpace (Fin 2) → ℝ}
    {ρ α : ℝ} (cCross T : ℝ)
    (hF : IsMultiLocalItoProcess F F₀ (fun _ _ ↦ 0) (sabrForwardDiff C F σProc))
    (hσ : IsMultiLocalItoProcess σProc σ₀ (fun _ _ ↦ 0) (sabrVolDiff ρ α σProc)) :
    IsMultiLocalItoProcess (fun t ω ↦ crossSmileVol cCross (T - (t : ℝ), F t ω, σProc t ω))
      (fun ω ↦ crossSmileVol cCross (T, F₀ ω, σ₀ ω))
      (fun t ω ↦ cCross * (ρ * α * (σProc t ω) ^ 2 * C (F t ω)))
      (fun k t ω ↦ (cCross * σProc t ω) * sabrForwardDiff C F σProc k t ω +
        (1 + cCross * F t ω) * sabrVolDiff ρ α σProc k t ω) := by
  have hprod := hσ.add ((sabr_forward_mul_vol_ito hF hσ).smul cCross)
  have hx_eq : (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
      crossSmileVol cCross (T - (t : ℝ), F t ω, σProc t ω)) =
      fun t ω ↦ σProc t ω + cCross * (F t ω * σProc t ω) := by
    ext t ω; simp only [crossSmileVol_def]; ring
  have hx_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (fun t ω ↦ crossSmileVol cCross (T - (t : ℝ), F t ω, σProc t ω)) := by
    rw [hx_eq]; exact hprod.isStronglyPredictable_X
  have hdrift_eq : (fun t ω ↦ cCross * (ρ * α * (σProc t ω) ^ 2 * C (F t ω))) =
      fun t ω ↦ 0 + cCross * (ρ * α * (σProc t ω) ^ 2 * C (F t ω)) := by ext t ω; ring
  have hpred_d : IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (fun t ω ↦ cCross * (ρ * α * (σProc t ω) ^ 2 * C (F t ω))) := by
    rw [hdrift_eq]; exact hprod.isStronglyPredictable_drift
  have hpred_b (k : Fin 2) : IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (fun t ω ↦ (cCross * σProc t ω) * sabrForwardDiff C F σProc k t ω +
        (1 + cCross * F t ω) * sabrVolDiff ρ α σProc k t ω) :=
    ((hσ.isStronglyPredictable_X.const_mul cCross).mul
      (hF.locallyBrownianIntegrable_diff k).isStronglyPredictable).add
      ((stronglyMeasurable_const.add (hF.isStronglyPredictable_X.const_mul cCross)).mul
        (hσ.locallyBrownianIntegrable_diff k).isStronglyPredictable)
  refine hprod.congr_ae hx_pred hpred_d hpred_b
    (.of_forall fun _ _ ↦ by simp only [Pi.add_apply, crossSmileVol_def]; ring)
    (.of_forall fun _ ↦ by simp only [Pi.add_apply, crossSmileVol_def]; ring)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring)

/-- Exact second-order Itô drift `-Θ + (1/2) σ² (C(F)² Γ + 2 ρ α C(F) VA + α² VO)` for SABR. -/
def sabrTrueDrift (Θ Γ VA VO σ ρ α C_F : ℝ) : ℝ :=
  -Θ + (1 / 2) * σ ^ 2 * (C_F ^ 2 * Γ + 2 * ρ * α * C_F * VA + α ^ 2 * VO)
theorem sabrTrueDrift_def (Θ Γ VA VO σ ρ α C_F : ℝ) : sabrTrueDrift Θ Γ VA VO σ ρ α C_F =
    -Θ + (1 / 2) * σ ^ 2 * (C_F ^ 2 * Γ + 2 * ρ * α * C_F * VA + α ^ 2 * VO) := by
  simp only [sabrTrueDrift]

/-- Second-order drift `-Θ + (1/2) σ² (C(F)² Γ + 2 C(F) VA + α² VO)` printed in `main.tex:519,
547` with `ρ α` omitted from the vanna cross-variation term. -/
def sabrPaperDrift (Θ Γ VA VO σ α C_F : ℝ) : ℝ :=
  -Θ + (1 / 2) * σ ^ 2 * (C_F ^ 2 * Γ + 2 * C_F * VA + α ^ 2 * VO)
theorem sabrPaperDrift_def (Θ Γ VA VO σ α C_F : ℝ) :
    sabrPaperDrift Θ Γ VA VO σ α C_F = -Θ +
      (1 / 2) * σ ^ 2 * (C_F ^ 2 * Γ + 2 * C_F * VA + α ^ 2 * VO) := by simp only [sabrPaperDrift]

/-- Exact Itô second-order drift expansion from `(dF)²`, `dF dσ`, and `(dσ)²`. -/
theorem sabr_ito_second_order_drift (Θ Γ VA VO σ ρ α C_F : ℝ) :
    (1 / 2) * (Γ * (σ ^ 2 * C_F ^ 2) + 2 * VA * (ρ * α * σ ^ 2 * C_F) + VO * (α ^ 2 * σ ^ 2)) -
        Θ = sabrTrueDrift Θ Γ VA VO σ ρ α C_F := by rw [sabrTrueDrift_def]; ring

/-- Pathwise `MultiWienerSpace (Fin 2)` Itô second-order integral identity linking the cumulative
brackets of `sabrForwardDiff` and `sabrVolDiff` to the exact SABR second-order drift integrand. -/
theorem sabr_itoQuadVar_second_order_integral (C : ℝ → ℝ)
    (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) (Γ VA VO : ℝ)
    (hσ : IntegrableOn (fun s ↦ (σProc s ω) ^ 2) (Set.Ioc 0 t) nnvolume)
    (hFσ : IntegrableOn (fun s ↦ (σProc s ω) ^ 2 * C (F s ω)) (Set.Ioc 0 t) nnvolume)
    (hF : IntegrableOn (fun s ↦ (σProc s ω * C (F s ω)) ^ 2) (Set.Ioc 0 t) nnvolume) :
    (1 / 2) * (Γ * (∑ k : Fin 2, itoQuadVar (sabrForwardDiff C F σProc k) t ω) +
        2 * VA * (∑ k : Fin 2,
          itoCovariation (sabrForwardDiff C F σProc k) (sabrVolDiff ρ α σProc k) t ω) +
        VO * (∑ k : Fin 2, itoQuadVar (sabrVolDiff ρ α σProc k) t ω)) =
      ∫ s in Set.Ioc 0 t, (1 / 2) * (σProc s ω) ^ 2 *
        (C (F s ω) ^ 2 * Γ + 2 * ρ * α * C (F s ω) * VA + α ^ 2 * VO) ∂nnvolume := by
  rw [sabrForward_itoQuadVar, sabrForward_vol_itoCovariation, sabrVol_itoQuadVar σProc hρ hσ]
  have h1 := hF.const_mul Γ
  have h2 : IntegrableOn (fun s ↦ 2 * VA * (ρ * α * (σProc s ω) ^ 2 * C (F s ω)))
      (Set.Ioc 0 t) nnvolume :=
    (hFσ.const_mul (2 * VA * (ρ * α))).congr (Filter.Eventually.of_forall fun s ↦ by ring)
  have h3 : IntegrableOn (fun s ↦ VO * (α ^ 2 * (σProc s ω) ^ 2)) (Set.Ioc 0 t) nnvolume :=
    (hσ.const_mul (VO * α ^ 2)).congr (Filter.Eventually.of_forall fun s ↦ by ring)
  have h12 : IntegrableOn (fun s ↦ Γ * (σProc s ω * C (F s ω)) ^ 2 +
      2 * VA * (ρ * α * (σProc s ω) ^ 2 * C (F s ω))) (Set.Ioc 0 t) nnvolume := h1.add h2
  simp_rw [← integral_const_mul]
  rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring

private lemma sabrExpVol_sq_continuous (σ₀ ρ α : ℝ) (ω : MultiWienerSpace (Fin 2)) :
    Continuous (fun s : ℝ≥0 ↦ (sabrExpVol σ₀ ρ α s ω) ^ 2) := by
  simp_rw [sabrExpVol_def, sabrBrownianZ_def]
  exact (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_const.mul (continuous_multiWienerCoord 0 ω)).add
      (continuous_const.mul (continuous_multiWienerCoord 1 ω)))).sub
      (continuous_const.mul NNReal.continuous_coe)))).pow 2

private lemma sabrExpVol_sq_integrableOn (σ₀ ρ α : ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 2)) :
    IntegrableOn (fun s ↦ (sabrExpVol σ₀ ρ α s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
  ((sabrExpVol_sq_continuous σ₀ ρ α ω).continuousOn.integrableOn_Icc (μ := nnvolume)).mono_set
    Set.Ioc_subset_Icc_self

private lemma sabrExpVol_sq_integral_pos {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ρ α : ℝ)
    (ω : MultiWienerSpace (Fin 2)) :
    0 < ∫ s in Set.Ioc (0 : ℝ≥0) 1, (sabrExpVol σ₀ ρ α s ω) ^ 2 ∂nnvolume := by
  have hcont := sabrExpVol_sq_continuous σ₀ ρ α ω
  obtain ⟨s₀, -, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  have hm_pos : 0 < (sabrExpVol σ₀ ρ α s₀ ω) ^ 2 := by
    rw [sabrExpVol_def]; exact sq_pos_of_ne_zero (mul_ne_zero hσ₀ (Real.exp_ne_zero _))
  have hc_int : IntegrableOn (fun _ : ℝ≥0 ↦ (sabrExpVol σ₀ ρ α s₀ ω) ^ 2)
      (Set.Ioc 0 1) nnvolume :=
    integrableOn_const (hs := by simp [nnvolume_Ioc])
  have hle := setIntegral_mono_on hc_int (sabrExpVol_sq_integrableOn σ₀ ρ α 1 ω)
    measurableSet_Ioc fun s hs ↦ hs₀_min ⟨hs.1.le, hs.2⟩
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, NNReal.coe_one, one_mul] at hle
  exact hm_pos.trans_le hle

/-- Genuine `IsMultiLocalItoProcess` counterexample to the `main.tex:514` implied-volatility
drift (which omits `α`): for `crossSmileVol 1` evaluated along the correlated normal-SABR solution
`(sabrNormalForward 1 1 (1 / 2) 2, sabrExpVol 1 (1 / 2) 2)`, the true Itô drift has factor
`ρ α = 1`, and `crossSmileVol 1` is **not** an `IsMultiLocalItoProcess` with the paper's drift
omitting `α`. -/
theorem sabr_impVol_vanna_ito_counterexample :
    let F := sabrNormalForward 1 1 (1 / 2) 2
    let σProc := sabrExpVol 1 (1 / 2) 2
    IsMultiLocalItoProcess (fun t ω ↦ crossSmileVol 1 (1 - (t : ℝ), F t ω, σProc t ω))
        (fun _ ↦ crossSmileVol 1 (1, 1, 1))
        (fun t ω ↦ 1 * ((1 / 2) * 2 * (σProc t ω) ^ 2 * 1))
        (fun k t ω ↦ (1 * σProc t ω) * sabrForwardDiff (fun _ ↦ 1) F σProc k t ω +
          (1 + 1 * F t ω) * sabrVolDiff (1 / 2) 2 σProc k t ω) ∧
      ¬ IsMultiLocalItoProcess (fun t ω ↦ crossSmileVol 1 (1 - (t : ℝ), F t ω, σProc t ω))
          (fun _ ↦ crossSmileVol 1 (1, 1, 1))
          (fun t ω ↦ (1 / 2) * (σProc t ω) ^ 2)
          (fun k t ω ↦ (1 * σProc t ω) * sabrForwardDiff (fun _ ↦ 1) F σProc k t ω +
            (1 + 1 * F t ω) * sabrVolDiff (1 / 2) 2 σProc k t ω) := by
  intro F σProc
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF := isMultiLocalItoProcess_sabrNormalForward 1 1 hρ 2
  have hσ := isMultiLocalItoProcess_sabrExpVol 1 hρ 2
  have hgood := sabr_crossSmile_ito (C := fun _ ↦ 1) 1 1 hF hσ
  refine ⟨hgood, fun hbad ↦ ?_⟩
  have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      ∫ s in Set.Ioc (0 : ℝ≥0) 1, (σProc s ω) ^ 2 ∂nnvolume = 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    dsimp only [F, σProc] at h2
    have hgi : ∫ s in Set.Ioc (0 : ℝ≥0) 1,
          1 * ((1 / 2 : ℝ) * 2 * (σProc s ω) ^ 2 * 1) ∂nnvolume =
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, (σProc s ω) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    have hconst : ∫ s in Set.Ioc (0 : ℝ≥0) 1, (1 / 2 : ℝ) * (σProc s ω) ^ 2 ∂nnvolume =
        (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) 1, (σProc s ω) ^ 2 ∂nnvolume :=
      integral_const_mul (1 / 2) _
    linarith
  obtain ⟨ω, hω⟩ := hae.exists
  exact (sabrExpVol_sq_integral_pos one_ne_zero (1 / 2) 2 ω).ne' hω

/-- Genuine `MultiWienerSpace (Fin 2)` + `normalCallPrice` + `compositeOptionValue`
counterexample (`main.tex:519, 547`): using exact `compositeOptionValue` second derivatives
`Γ, VA, VO` of `normalCallPrice` at `(K = 1, T = 1, t = 0, F = 2, σ = 1)` and the genuine
correlated SABR brackets of `sabrExpVol 1 (1 / 2) 1` (`ρ = 1 / 2 ∈ [-1, 1]`, `α = 1`, `C = 1`),
the true second-order bracket drift strictly disagrees with the printed formula omitting `ρ α`. -/
theorem sabr_vanna_bracket_normalCall_counterexample :
    let B : ℝ × ℝ × ℝ → ℝ := fun p ↦ normalCallPrice p.1 p.2.1 1 p.2.2
    let σImp : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
    let F := sabrNormalForward 2 1 (1 / 2) 1
    let σProc := sabrExpVol 1 (1 / 2) 1
    let Γ := deriv (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u 1) F') 2
    let VA := deriv (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) 1
    let VO := deriv (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 2 u) σ') 1
    VA = -gaussianPDFReal 0 1 1 ∧ VA < 0 ∧
      ∀ ω : MultiWienerSpace (Fin 2),
        (1 / 2) * (Γ * (∑ k : Fin 2, itoQuadVar (sabrForwardDiff (fun _ ↦ 1) F σProc k) 1 ω) +
            2 * VA * (∑ k : Fin 2,
              itoCovariation (sabrForwardDiff (fun _ ↦ 1) F σProc k)
                (sabrVolDiff (1 / 2) 1 σProc k) 1 ω) +
            VO * (∑ k : Fin 2, itoQuadVar (sabrVolDiff (1 / 2) 1 σProc k) 1 ω)) ≠
          ∫ s in Set.Ioc (0 : ℝ≥0) 1,
            (1 / 2) * (σProc s ω) ^ 2 * (1 ^ 2 * Γ + 2 * 1 * VA + 1 ^ 2 * VO) ∂nnvolume := by
  intro B σImp F σProc Γ VA VO
  have hd_eq : ∀ σ' ∈ Set.Ioi (0 : ℝ),
      deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2 =
        cdf (gaussianReal 0 1) (normalDPlus 1 2 1 σ') := fun σ' hσ' ↦ by
    simpa only [compositeOptionValue_def, B, σImp, sub_zero] using
      (hasDerivAt_normalCallPrice_forward (τ := 1) (F := 2) (K := 1) (σ := σ')
        zero_lt_one hσ').deriv
  have hVA_eq : VA = -gaussianPDFReal 0 1 1 := by
    have hev : (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) =ᶠ[𝓝 1]
        fun σ' ↦ cdf (gaussianReal 0 1) (normalDPlus 1 2 1 σ') :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one) hd_eq
    have hd := ((hasDerivAt_normalCallDelta_vol (τ := 1) (F := 2) (K := 1) (σ := 1)
      zero_lt_one zero_lt_one).congr_of_eventuallyEq hev).deriv
    have hn : normalDPlus 1 2 1 1 = 1 := by rw [normalDPlus_def]; norm_num
    rw [hn] at hd; simpa only [VA] using hd.trans (by norm_num)
  have hVA_neg : VA < 0 := by
    rw [hVA_eq]; exact neg_lt_zero.mpr (gaussianPDFReal_pos 0 1 1 one_ne_zero)
  refine ⟨hVA_eq, hVA_neg, fun ω ↦ ?_⟩
  have hσ_int := sabrExpVol_sq_integrableOn 1 (1 / 2) 1 1 ω
  have hbr := sabr_itoQuadVar_second_order_integral (fun _ ↦ 1) F σProc (ρ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ 1 1 ω Γ VA VO hσ_int
    (hσ_int.congr (Filter.Eventually.of_forall fun _ ↦ by ring))
    (hσ_int.congr (Filter.Eventually.of_forall fun _ ↦ by ring))
  rw [hbr]
  have hI_pos := sabrExpVol_sq_integral_pos one_ne_zero (1 / 2) 1 ω
  have hlhs : ∫ s in Set.Ioc (0 : ℝ≥0) 1, (1 / 2) * (σProc s ω) ^ 2 *
        ((1 : ℝ) ^ 2 * Γ + 2 * (1 / 2) * 1 * 1 * VA + 1 ^ 2 * VO) ∂nnvolume =
      ((1 / 2) * (Γ + VA + VO)) * ∫ s in Set.Ioc (0 : ℝ≥0) 1, (σProc s ω) ^ 2 ∂nnvolume := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  have hrhs : ∫ s in Set.Ioc (0 : ℝ≥0) 1,
        (1 / 2) * (σProc s ω) ^ 2 * ((1 : ℝ) ^ 2 * Γ + 2 * 1 * VA + 1 ^ 2 * VO) ∂nnvolume =
      ((1 / 2) * (Γ + 2 * VA + VO)) * ∫ s in Set.Ioc (0 : ℝ≥0) 1, (σProc s ω) ^ 2 ∂nnvolume := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  rw [hlhs, hrhs]; intro heq; nlinarith

/-- Parametric drift-coefficient check (`main.tex:519, 547`): omitting `ρ * α` in
`2 * C(F) * VA` disagrees with `sabrTrueDrift` when `σ ≠ 0`, `C(F) ≠ 0`, `VA ≠ 0`, and
`ρ * α ≠ 1`. -/
theorem sabr_vanna_drift_coeff_counterexample {Θ Γ VA VO σ ρ α C_F : ℝ}
    (hσ : σ ≠ 0) (hC : C_F ≠ 0) (hVA : VA ≠ 0) (hρα : ρ * α ≠ 1) :
    sabrTrueDrift Θ Γ VA VO σ ρ α C_F ≠ sabrPaperDrift Θ Γ VA VO σ α C_F := by
  intro heq; rw [sabrTrueDrift_def, sabrPaperDrift_def] at heq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ) hC) hVA)
    (sub_ne_zero.mpr hρα) (by linarith)

end Papers.arxiv_2103_05453
