module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_03451.PracticalAggregation.GeneralNetwork
import Papers.arxiv_2101_03451.PracticalAggregation.PairwiseCalculus
import Papers.arxiv_2101_03451.SystemReductions
import Papers.arxiv_2101_03451.WellPosedness

/-!
# Counterexample to the Inner `lim_{τ → 0⁺}` Limit in `Theorem T4.2`

This module constructs a genuine-carrier family on `HS 3` with `N = 2` particles satisfying every
hypothesis of `Theorem T4.2` (`general_practicalPairDeficit` / `general_practicalAggregation`,
with symmetric weights `a ≡ 1`, distinct skew-Hermitian free-flow matrices `Ω₀ ≠ Ω₁`, `κ₁ = 0`,
initial point `z0` satisfying `L(0) = 0 < 1`, and continuous unit-sphere initial histories
`φ κ₀ τ` on `[-τ, 0]` anchored at `φ κ₀ τ 0 = z0`) for which, for every `κ₀ ≥ 8`, neither
`limsup_{t → ∞} ensemblePairDeficit (z κ₀ τ) t` nor `limsup_{t → ∞} ensembleDiam (z κ₀ τ t)`
admits an ordinary limit as `τ → 0⁺`:

1. Along `τ_n = 1 / (2 * n + 1)`, `φ` is constant in the `x₁–x₂` plane, forcing `w ≡ 0` and
   yielding `limsup_{t → ∞} ensembleDiam ≥ 1 / (2 * κ₀)` and
   `limsup_{t → ∞} ensemblePairDeficit ≥ 1 / (8 * κ₀ ^ 2)`.
2. Along `τ'_n = 1 / (2 * n + 2)`, `φ` tilts positively into the third coordinate `w ≥ 0`, giving
   `w(t) ≥ δ > 0` for `t ≥ τ'_n` and `L²`-integrability of `‖x_0(t) - x_1(t - τ'_n)‖` via a
   Lyapunov–Krasovskii energy; Barbalat's lemma forces
   `limsup_{t → ∞} ensembleDiam ≤ (3 + κ₀) * τ'_n → 0` and
   `limsup_{t → ∞} ensemblePairDeficit → 0`.

## Main declarations

* `general_practical_inner_limit_counterexample`

## Source correspondence

* `arXiv:2101.03451v1`, Section 1 (`\eqref{A-3}`) and Section 4.2 (`Theorem T4.2`):
  `general_practical_inner_limit_counterexample`.

## Formalization notes

* `Theorem T4.2` allows arbitrary `τ`-dependent continuous histories `φ(κ₀, τ)` anchored only at
  `φ(0) = z0`; hence `lim_{τ → 0⁺} limsup_{t → ∞} L(t)` need not exist even when
  `limsup_{τ → 0⁺} limsup_{t → ∞} L(t) → 0` (`lim_{κ₀ → ∞}`). The valid theorems replace the inner
  limit by `limsup_{τ → 0⁺}` (`general_practicalPairDeficit`, `general_practicalAggregation`) or
  quantitative `(κ₀, τ)` bounds (`general_practicalPairDeficit_quant`,
  `general_practicalAggregation_quant`).
-/

public section

open Filter Finset Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

private lemma hN2 : 0 < 2 := by decide

private noncomputable def ce4OmegaMatReal : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

private noncomputable def ce4OmegaReal : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun j ↦ if j = 0 then ce4OmegaMatReal else -ce4OmegaMatReal

private noncomputable def ce4Omega : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun j ↦ (ce4OmegaReal j).map Complex.ofReal

private lemma ce4OmegaReal_mem_skewAdjoint (j : Fin 2) :
    ce4OmegaReal j ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [ce4OmegaReal, ce4OmegaMatReal]

private lemma ce4Omega_mem_skewAdjoint (j : Fin 2) :
    ce4Omega j ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ) :=
  mem_skewAdjoint_map_ofReal (ce4OmegaReal_mem_skewAdjoint j)

private lemma ce4Omega_ne : ce4Omega 0 ≠ ce4Omega 1 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [ce4Omega, ce4OmegaReal, ce4OmegaMatReal] at h01
  norm_num at h01

private noncomputable def ce4Z0Real : RealSphereVec 3 :=
  WithLp.toLp 2 ![1, 0, 0]

private noncomputable def ce4Z0 : Ensemble 3 2 :=
  fun _ ↦ realToHS ce4Z0Real

private lemma ce4Z0_norm (j : Fin 2) : ‖ce4Z0 j‖ = 1 := by
  dsimp [ce4Z0]
  rw [realToHS.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  norm_num [ce4Z0Real]

private noncomputable def ce4Amp (τ : ℝ) : ℝ :=
  (1 + Real.cos (Real.pi / τ)) / 2

private noncomputable def ce4PhiReal (τ s : ℝ) (_ : Fin 2) : RealSphereVec 3 :=
  let θ := ce4Amp τ * (-Real.pi * s / (4 * τ))
  WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ]

private noncomputable def ce4Phi (_ τ s : ℝ) : Ensemble 3 2 :=
  fun j ↦ realToHS (ce4PhiReal τ s j)

private lemma ce4Phi_continuous (κ₀ τ : ℝ) : Continuous (ce4Phi κ₀ τ) := by
  refine continuous_pi fun _ ↦ realToHS.continuous.comp ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun α ↦ ?_)
  have hθ : Continuous (fun s : ℝ ↦ ce4Amp τ * (-Real.pi * s / (4 * τ))) :=
    continuous_const.mul ((continuous_const.mul continuous_id).div_const _)
  fin_cases α
  · exact Real.continuous_cos.comp hθ
  · exact continuous_const
  · exact Real.continuous_sin.comp hθ

private lemma ce4Phi_norm (κ₀ τ s : ℝ) (j : Fin 2) : ‖ce4Phi κ₀ τ s j‖ = 1 := by
  dsimp [ce4Phi, ce4PhiReal]
  rw [realToHS.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma ce4Phi_zero (κ₀ τ : ℝ) : ce4Phi κ₀ τ 0 = ce4Z0 := by
  ext j α
  fin_cases α <;> simp [ce4Phi, ce4PhiReal, ce4Z0, ce4Z0Real]

private lemma ce4Phi_im (κ₀ τ s : ℝ) (j : Fin 2) (α : Fin 3) : (ce4Phi κ₀ τ s j α).im = 0 := by
  simp [ce4Phi]

private lemma ce4Phi_re_eq (κ₀ τ : ℝ) :
    (fun t j ↦ WithLp.toLp 2 (fun α ↦ (ce4Phi κ₀ τ t j α).re)) = ce4PhiReal τ := by
  funext t j; ext α; simp [ce4Phi]

private noncomputable def ce4Z (κ₀ τ : ℝ) (t : ℝ) : Ensemble 3 2 :=
  if h : 0 < κ₀ ∧ 0 < τ then
    (existsUnique_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega ce4Omega_mem_skewAdjoint
      (ce4Phi κ₀ τ) h.2 (ce4Phi_continuous κ₀ τ).continuousOn).choose t
  else ce4Z0

private lemma ce4Z_sol {κ₀ τ : ℝ} (hκ₀ : 0 < κ₀) (hτ : 0 < τ) :
    IsGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega (ce4Phi κ₀ τ) τ (ce4Z κ₀ τ) := by
  have heq : ce4Z κ₀ τ =
      (existsUnique_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega ce4Omega_mem_skewAdjoint
        (ce4Phi κ₀ τ) hτ (ce4Phi_continuous κ₀ τ).continuousOn).choose := by
    funext t
    simp [ce4Z, hκ₀, hτ]
  rw [heq]
  exact (existsUnique_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega ce4Omega_mem_skewAdjoint
    (ce4Phi κ₀ τ) hτ (ce4Phi_continuous κ₀ τ).continuousOn).choose_spec.1

private lemma ce4_generalEntryDelayConst_le (κ₀ : ℝ) (_hκ₀ : 0 ≤ κ₀) :
    generalEntryDelayConst κ₀ 0 (fun _ _ : Fin 2 ↦ (1 : ℝ)) ce4Omega ≤ 3 + κ₀ := by
  rw [generalEntryDelayConst_def]
  have hsup : Finset.univ.sup
      (fun i : Fin 2 ↦ ‖Matrix.entryMaxNorm ((ce4Omega i).map norm)‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hle : Matrix.entryMaxNorm ((ce4Omega i).map norm) ≤ 1 := by
      rw [Matrix.entryMaxNorm_le_iff]
      refine ⟨zero_le_one, fun α β ↦ ?_⟩
      fin_cases i <;> fin_cases α <;> fin_cases β <;>
        simp [ce4Omega, ce4OmegaReal, ce4OmegaMatReal]
    exact NNReal.coe_le_coe.mp (by
      simpa [Real.norm_of_nonneg (Matrix.entryMaxNorm_nonneg _)] using hle)
  have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    refine le_antisymm
      ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
    simpa using Matrix.abs_entry_le_entryMaxNorm (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) 0 0
  have h1 : ((Finset.univ.sup
      (fun i : Fin 2 ↦ ‖Matrix.entryMaxNorm ((ce4Omega i).map norm)‖₊) : ℝ≥0) : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr hsup).trans_eq (by norm_num)
  rw [hmax1, abs_zero, add_zero]
  nlinarith

private noncomputable def ce4X (κ₀ τ : ℝ) (t : ℝ) (j : Fin 2) : RealSphereVec 3 :=
  WithLp.toLp 2 (fun α ↦ (ce4Z κ₀ τ t j α).re)

private noncomputable def ce4Refl2 : RealSphereVec 3 →ₗᵢ[ℝ] RealSphereVec 3 where
  toFun y := WithLp.toLp 2 ![y 0, -y 1, y 2]
  map_add' x y := by ext α; fin_cases α <;> simp; ring
  map_smul' r y := by ext α; fin_cases α <;> simp
  norm_map' y := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

private noncomputable def ce4Refl3 : RealSphereVec 3 →ₗᵢ[ℝ] RealSphereVec 3 where
  toFun y := WithLp.toLp 2 ![y 0, y 1, -y 2]
  map_add' x y := by ext α; fin_cases α <;> simp; ring
  map_smul' r y := by ext α; fin_cases α <;> simp
  norm_map' y := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

private lemma ce4Refl2_omega0 (y : RealSphereVec 3) :
    ce4Refl2 ((ce4OmegaReal 0).toEuclideanLin y) =
      (ce4OmegaReal 1).toEuclideanLin (ce4Refl2 y) := by
  ext α
  change (ce4Refl2 (WithLp.toLp 2 (ce4OmegaReal 0 *ᵥ y.ofLp))) α =
    (ce4OmegaReal 1 *ᵥ (ce4Refl2 y).ofLp) α
  fin_cases α <;>
    simp [ce4Refl2, ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma ce4Refl2_omega1 (y : RealSphereVec 3) :
    ce4Refl2 ((ce4OmegaReal 1).toEuclideanLin y) =
      (ce4OmegaReal 0).toEuclideanLin (ce4Refl2 y) := by
  ext α
  change (ce4Refl2 (WithLp.toLp 2 (ce4OmegaReal 1 *ᵥ y.ofLp))) α =
    (ce4OmegaReal 0 *ᵥ (ce4Refl2 y).ofLp) α
  fin_cases α <;>
    simp [ce4Refl2, ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma ce4Refl3_omega (j : Fin 2) (y : RealSphereVec 3) :
    ce4Refl3 ((ce4OmegaReal j).toEuclideanLin y) =
      (ce4OmegaReal j).toEuclideanLin (ce4Refl3 y) := by
  ext α
  change (ce4Refl3 (WithLp.toLp 2 (ce4OmegaReal j *ᵥ y.ofLp))) α =
    (ce4OmegaReal j *ᵥ (ce4Refl3 y).ofLp) α
  fin_cases j <;> fin_cases α <;>
    simp [ce4Refl3, ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma abs_coord_le_norm (α : Fin 3) (y : RealSphereVec 3) : |y α| ≤ ‖y‖ := by
  have hsq : y α ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.single_le_sum (f := fun β : Fin 3 ↦ ‖y β‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans_eq' ?_
    rw [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg y, abs_nonneg (y α), sq_abs (y α)]

private lemma abs_coord_sub_le (α : Fin 3) (x y : RealSphereVec 3) :
    |x α - y α| ≤ ‖x - y‖ := by
  simpa [PiLp.sub_apply] using abs_coord_le_norm α (x - y)

private noncomputable def ce4CoordProj (α : Fin 3) : RealSphereVec 3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y α
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun y ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_coord_le_norm α y)

private lemma ce4_setup {κ₀ τ : ℝ} (hκ₀ : 0 < κ₀) (hτ : 0 < τ) :
    IsGlobalDelayedLSSol κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ) ∧
    (∀ t ≥ -τ, ∀ j : Fin 2, realToHS (ce4X κ₀ τ t j) = ce4Z κ₀ τ t j) ∧
    (∀ t ≥ -τ, ∀ j : Fin 2, ‖ce4X κ₀ τ t j‖ = 1) ∧
    (∀ t ≥ -τ, ce4X κ₀ τ t 1 = ce4Refl2 (ce4X κ₀ τ t 0)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j : Fin 2,
      ‖ce4X κ₀ τ t j - ce4X κ₀ τ s j‖ ≤ (t - s) * (3 + κ₀)) := by
  have hz := ce4Z_sol hκ₀ hτ
  have hφ_im : ∀ t ∈ Set.Icc (-τ) 0, ∀ j α, (ce4Phi κ₀ τ t j α).im = 0 :=
    fun t _ j α ↦ ce4Phi_im κ₀ τ t j α
  have hφ_norm : ∀ j : Fin 2, ∀ t ∈ Set.Icc (-τ) 0, ‖ce4Phi κ₀ τ t j‖ = 1 :=
    fun j t _ ↦ ce4Phi_norm κ₀ τ t j
  have hz_im := im_eq_zero_on_Ici_of_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4OmegaReal
    (ce4Phi κ₀ τ) hτ hφ_im hz
  have hx_realToHS : ∀ t ≥ -τ, ∀ j : Fin 2, realToHS (ce4X κ₀ τ t j) = ce4Z κ₀ τ t j :=
    fun t ht j ↦ realToHS_toLp_re_of_im_eq_zero (hz_im t ht j)
  have hx_sol_raw := isGlobalDelayedLSSol_of_real_lhs κ₀ 0 ce4OmegaReal (ce4Phi κ₀ τ) hτ hφ_im hz
  have hx_sol : IsGlobalDelayedLSSol κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ) := by
    rw [ce4Phi_re_eq] at hx_sol_raw
    exact hx_sol_raw
  have hx_norm : ∀ t ≥ -τ, ∀ j : Fin 2, ‖ce4X κ₀ τ t j‖ = 1 := by
    intro t ht j
    rw [← realToHS.norm_map, hx_realToHS t ht j]
    rcases le_or_gt t 0 with ht0 | ht0
    · have hinit := ((isGlobalLHSSol_iff κ₀ 0 (fun _ _ ↦ 1) ce4Omega (ce4Phi κ₀ τ) τ
        (ce4Z κ₀ τ)).mp hz).1
      rw [hinit t ⟨ht, ht0⟩]
      exact ce4Phi_norm κ₀ τ t j
    · exact norm_eq_one_of_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega ce4Omega_mem_skewAdjoint
        (ce4Phi κ₀ τ) τ hτ.le hφ_norm hz j t ht0.le
  have hx_symm : ∀ t ≥ -τ, ce4X κ₀ τ t 1 = ce4Refl2 (ce4X κ₀ τ t 0) := by
    let x_refl : ℝ → Fin 2 → RealSphereVec 3 := fun t j ↦
      if j = 0 then ce4Refl2 (ce4X κ₀ τ t 1) else ce4Refl2 (ce4X κ₀ τ t 0)
    have hx0 : ∀ s : ℝ, x_refl s 0 = ce4Refl2 (ce4X κ₀ τ s 1) := fun _ ↦ rfl
    have hx1 : ∀ s : ℝ, x_refl s 1 = ce4Refl2 (ce4X κ₀ τ s 0) := fun _ ↦ rfl
    have hsol_iff := (isGlobalDelayedLSSol_iff κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ)).mp
      hx_sol
    have hrefl_sol : IsGlobalDelayedLSSol κ₀ ce4OmegaReal (ce4PhiReal τ) τ x_refl := by
      rw [isGlobalDelayedLSSol_iff]
      refine ⟨fun t ht ↦ funext fun j ↦ ?_, fun j ↦ ?_, fun j t ht ↦ ?_⟩
      · fin_cases j <;> dsimp
        · rw [hx0, hsol_iff.1 t ht]
          ext α; fin_cases α <;> simp [ce4Refl2, ce4PhiReal]
        · rw [hx1, hsol_iff.1 t ht]
          ext α; fin_cases α <;> simp [ce4Refl2, ce4PhiReal]
      · fin_cases j
        · exact ce4Refl2.continuous.comp_continuousOn (hsol_iff.2.1 1)
        · exact ce4Refl2.continuous.comp_continuousOn (hsol_iff.2.1 0)
      · fin_cases j <;> dsimp
        · have hd := ce4Refl2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
            (hsol_iff.2.2 1 t ht)
          refine hd.congr_deriv ?_
          have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          change ce4Refl2 _ = _
          rw [her1, her0, Finset.sum_singleton, Finset.sum_singleton, map_add, map_smul,
            ce4Refl2_omega1, map_sub, map_smul, map_smul, hx0, hx1, ce4Refl2.norm_map,
            LinearIsometry.inner_map_map]
          simp
        · have hd := ce4Refl2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
            (hsol_iff.2.2 0 t ht)
          refine hd.congr_deriv ?_
          have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          change ce4Refl2 _ = _
          rw [her0, her1, Finset.sum_singleton, Finset.sum_singleton, map_add, map_smul,
            ce4Refl2_omega0, map_sub, map_smul, map_smul, hx0, hx1, ce4Refl2.norm_map,
            LinearIsometry.inner_map_map]
          simp
    have hz_refl := (isGlobalDelayedLSSol_iff_isGlobalLHSSol κ₀ 0 ce4OmegaReal (ce4PhiReal τ) τ
      x_refl).mp hrefl_sol
    have hphi_eq : (fun t j ↦ realToHS (ce4PhiReal τ t j)) = ce4Phi κ₀ τ := rfl
    rw [hphi_eq] at hz_refl
    have heq := eqOn_of_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega (ce4Phi κ₀ τ) hτ hz_refl hz
    intro t ht
    have h0 := congr_fun (heq ht) 0
    have h0' : realToHS (x_refl t 0) = realToHS (ce4X κ₀ τ t 0) :=
      h0.trans (hx_realToHS t ht 0).symm
    have h0'' : ce4Refl2 (ce4X κ₀ τ t 1) = ce4X κ₀ τ t 0 := realToHS.injective h0'
    have h1 := congr_arg ce4Refl2 h0''
    have hinv : ce4Refl2 (ce4Refl2 (ce4X κ₀ τ t 1)) = ce4X κ₀ τ t 1 := by
      ext α; fin_cases α <;> simp [ce4Refl2]
    exact hinv.symm.trans h1
  have hx_lip : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j : Fin 2,
      ‖ce4X κ₀ τ t j - ce4X κ₀ τ s j‖ ≤ (t - s) * (3 + κ₀) := by
    intro s t hs hst j
    rw [← realToHS.norm_map, realToHS.map_sub, hx_realToHS t (by linarith) j,
      hx_realToHS s (by linarith) j]
    have hlip := norm_sub_le_mul_generalOpDelayConst κ₀ 0 (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
      ce4Omega ce4Omega_mem_skewAdjoint (ce4Phi κ₀ τ) τ hτ.le hκ₀.le hφ_norm hz j hs hst
    have hC := (generalOpDelayConst_le_generalEntryDelayConst κ₀ 0 (fun _ _ ↦ 1) ce4Omega).trans
      (ce4_generalEntryDelayConst_le κ₀ hκ₀.le)
    exact hlip.trans (mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hst))
  exact ⟨hx_sol, hx_realToHS, hx_norm, hx_symm, hx_lip⟩

private lemma ce4_coord_odes {κ₀ τ : ℝ} (_hκ₀ : 0 < κ₀) (_hτ : 0 < τ)
    (hx_sol : IsGlobalDelayedLSSol κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ))
    (hx_norm : ∀ t ≥ -τ, ∀ j : Fin 2, ‖ce4X κ₀ τ t j‖ = 1)
    (hx_symm : ∀ t ≥ -τ, ce4X κ₀ τ t 1 = ce4Refl2 (ce4X κ₀ τ t 0)) :
    let u : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 0
    let v : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 1
    let w : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 2
    (∀ t ≥ -τ, u t ^ 2 + v t ^ 2 + w t ^ 2 = 1) ∧
    ContinuousOn u (Set.Ici (-τ)) ∧ ContinuousOn v (Set.Ici (-τ)) ∧
    ContinuousOn w (Set.Ici (-τ)) ∧
    (∀ t > 0,
      let c := inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0)
      HasDerivAt u (-v t + (κ₀ / 2) * (u (t - τ) - c * u t)) t ∧
      HasDerivAt v (u t + (κ₀ / 2) * (-v (t - τ) - c * v t)) t ∧
      HasDerivAt w ((κ₀ / 2) * (w (t - τ) - c * w t)) t) := by
  have hiff := (isGlobalDelayedLSSol_iff κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ)).mp hx_sol
  refine ⟨fun t ht ↦ ?_, (ce4CoordProj 0).continuous.comp_continuousOn (hiff.2.1 0),
    (ce4CoordProj 1).continuous.comp_continuousOn (hiff.2.1 0),
    (ce4CoordProj 2).continuous.comp_continuousOn (hiff.2.1 0), fun t ht ↦ ?_⟩
  · have hsq : ‖ce4X κ₀ τ t 0‖ ^ 2 = 1 := by rw [hx_norm t ht 0]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · have hd := hiff.2.2 0 t ht
    have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hnorm0 : ‖ce4X κ₀ τ t 0‖ ^ 2 = 1 := by rw [hx_norm t (by linarith) 0]; norm_num
    have hx1_del : ce4X κ₀ τ (t - τ) 1 = ce4Refl2 (ce4X κ₀ τ (t - τ) 0) :=
      hx_symm (t - τ) (by linarith)
    rw [her0, Finset.sum_singleton, hnorm0, one_smul] at hd
    have h0 := (ce4CoordProj 0).hasFDerivAt.comp_hasDerivAt t hd
    have h1 := (ce4CoordProj 1).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (ce4CoordProj 2).hasFDerivAt.comp_hasDerivAt t hd
    refine ⟨?_, ?_, ?_⟩
    · refine h0.congr_deriv ?_
      change ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0) + (κ₀ / (2 : ℕ)) •
        (ce4X κ₀ τ (t - τ) 1 - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) •
          ce4X κ₀ τ t 0)) 0 = _
      have hm0 : ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0)) 0 = -ce4X κ₀ τ t 0 1 := by
        change (ce4OmegaReal 0 *ᵥ (ce4X κ₀ τ t 0).ofLp) 0 = _
        simp [ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hm0, hx1_del]
      norm_num [ce4Refl2]
    · refine h1.congr_deriv ?_
      change ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0) + (κ₀ / (2 : ℕ)) •
        (ce4X κ₀ τ (t - τ) 1 - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) •
          ce4X κ₀ τ t 0)) 1 = _
      have hm1 : ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0)) 1 = ce4X κ₀ τ t 0 0 := by
        change (ce4OmegaReal 0 *ᵥ (ce4X κ₀ τ t 0).ofLp) 1 = _
        simp [ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hm1, hx1_del]
      norm_num [ce4Refl2]
    · refine h2.congr_deriv ?_
      change ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0) + (κ₀ / (2 : ℕ)) •
        (ce4X κ₀ τ (t - τ) 1 - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) •
          ce4X κ₀ τ t 0)) 2 = _
      have hm2 : ((ce4OmegaReal 0).toEuclideanLin (ce4X κ₀ τ t 0)) 2 = 0 := by
        change (ce4OmegaReal 0 *ᵥ (ce4X κ₀ τ t 0).ofLp) 2 = _
        simp [ce4OmegaReal, ce4OmegaMatReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hm2, hx1_del]
      norm_num [ce4Refl2]

/-! ### 1. Subsequence `τ_n = 1 / (2 * n + 1)`: Persistent Non-Synchronization -/

private lemma ce4Amp_odd (n : ℕ) : ce4Amp (1 / ((2 : ℝ) * n + 1)) = 0 := by
  have hpi : Real.pi / (1 / ((2 : ℝ) * n + 1)) = Real.pi + (n : ℝ) * (2 * Real.pi) := by
    rw [one_div, div_inv_eq_mul]; ring
  rw [ce4Amp, hpi, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  norm_num

private lemma ce4_odd_subseq_lower {κ₀ : ℝ} (hκ₀ : 8 ≤ κ₀) (n : ℕ)
    (hτ_le : 1 / ((2 : ℝ) * n + 1) ≤ 1 / (16 * κ₀ ^ 2)) :
    let τ : ℝ := 1 / ((2 : ℝ) * n + 1)
    (1 / (2 * κ₀) ≤ limsup (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) atTop) ∧
    (1 / (8 * κ₀ ^ 2) ≤ limsup (fun t ↦ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t) atTop) := by
  let τ : ℝ := 1 / ((2 : ℝ) * n + 1)
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hamp0 : ce4Amp τ = 0 := ce4Amp_odd n
  have hφ_const : ∀ s : ℝ, ∀ j : Fin 2, ce4PhiReal τ s j = ce4Z0Real := fun s j ↦ by
    ext α; fin_cases α <;> simp [ce4PhiReal, hamp0, ce4Z0Real]
  obtain ⟨hx_sol, hx_realToHS, hx_norm, hx_symm, hx_lip⟩ := ce4_setup hκ₀_pos hτ_pos
  have hsol_iff := (isGlobalDelayedLSSol_iff κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ)).mp
    hx_sol
  have hz_sol := ce4Z_sol hκ₀_pos hτ_pos
  have hw_zero : ∀ t ≥ -τ, ce4X κ₀ τ t 0 2 = 0 := by
    let x_refl3 : ℝ → Fin 2 → RealSphereVec 3 := fun t j ↦ ce4Refl3 (ce4X κ₀ τ t j)
    have hrefl3_sol : IsGlobalDelayedLSSol κ₀ ce4OmegaReal (ce4PhiReal τ) τ x_refl3 := by
      rw [isGlobalDelayedLSSol_iff]
      refine ⟨fun t ht ↦ funext fun j ↦ ?_, fun j ↦ ce4Refl3.continuous.comp_continuousOn
        (hsol_iff.2.1 j), fun j t ht ↦ ?_⟩
      · simp [x_refl3, hsol_iff.1 t ht, hφ_const t j, ce4Refl3, ce4Z0Real]
      · have hd := ce4Refl3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hsol_iff.2.2 j t ht)
        refine hd.congr_deriv ?_
        fin_cases j
        · have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          simp [x_refl3, her0, ce4Refl3_omega, ce4Refl3.norm_map]
        · have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          simp [x_refl3, her1, ce4Refl3_omega, ce4Refl3.norm_map]
    have hz_refl3 := (isGlobalDelayedLSSol_iff_isGlobalLHSSol κ₀ 0 ce4OmegaReal (ce4PhiReal τ) τ
      x_refl3).mp hrefl3_sol
    have hphi_eq : (fun t j ↦ realToHS (ce4PhiReal τ t j)) = ce4Phi κ₀ τ := rfl
    rw [hphi_eq] at hz_refl3
    have heq := eqOn_of_isGlobalLHSSol κ₀ 0 (fun _ _ ↦ 1) ce4Omega (ce4Phi κ₀ τ) hτ_pos hz_refl3
      hz_sol
    intro t ht
    have h0 := realToHS.injective ((congr_fun (heq ht) 0).trans (hx_realToHS t ht 0).symm)
    have h2 := congr_arg (fun y : RealSphereVec 3 ↦ y 2) h0
    simp only [x_refl3, ce4Refl3, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    linarith
  obtain ⟨hsq_all, hu_cont, hv_cont, -, hodes⟩ := ce4_coord_odes hκ₀_pos hτ_pos hx_sol hx_norm
    hx_symm
  let u : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 0
  let v : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 1
  have huv_sq : ∀ t ≥ -τ, u t ^ 2 + v t ^ 2 = 1 := fun t ht ↦ by
    have h := hsq_all t ht
    dsimp only at h
    rw [hw_zero t ht] at h
    change u t ^ 2 + v t ^ 2 + 0 ^ 2 = 1 at h
    linarith
  have hu_init : ∀ s ∈ Set.Icc (-τ) 0, u s = 1 := fun s hs ↦ by
    have h := congr_arg (fun f : Fin 2 → RealSphereVec 3 ↦ f 0 0) (hsol_iff.1 s hs)
    simpa [u, hφ_const s 0, ce4Z0Real] using h
  have hv_init : ∀ s ∈ Set.Icc (-τ) 0, v s = 0 := fun s hs ↦ by
    have h := congr_arg (fun f : Fin 2 → RealSphereVec 3 ↦ f 0 1) (hsol_iff.1 s hs)
    simpa [v, hφ_const s 0, ce4Z0Real] using h
  have hv_ode : ∀ t > 0,
      HasDerivAt v (u t * (1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t))) t := by
    intro t ht
    have hd := (hodes t ht).2.1
    have hc : inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) =
        u (t - τ) * u t - v (t - τ) * v t := by
      rw [hx_symm (t - τ) (by linarith), PiLp.inner_apply, Fin.sum_univ_three]
      simp [ce4Refl2, hw_zero (t - τ) (by linarith), hw_zero t (by linarith), u, v,
        RCLike.inner_apply]
      ring
    have hsq := huv_sq t (by linarith)
    change HasDerivAt v (u t + (κ₀ / 2) * (-v (t - τ) -
      inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) * v t)) t at hd
    refine hd.congr_deriv ?_
    rw [hc]
    linear_combination (κ₀ / 2) * v (t - τ) * hsq
  have hstep_bound : τ * (3 + κ₀) ≤ 1 / (8 * κ₀) := by
    have h1 : τ * (3 + κ₀) ≤ (1 / (16 * κ₀ ^ 2)) * (3 + κ₀) :=
      mul_le_mul_of_nonneg_right hτ_le (by positivity)
    have h2 : (1 / (16 * κ₀ ^ 2)) * (3 + κ₀) ≤ 1 / (8 * κ₀) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans h2
  have huv_abs : ∀ t ≥ -τ, |u t| ≤ 1 ∧ |v t| ≤ 1 := fun t ht ↦ by
    have h := huv_sq t ht
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hdel_diff : ∀ t ≥ 0,
      |u t - u (t - τ)| ≤ 1 / (8 * κ₀) ∧ |v t - v (t - τ)| ≤ 1 / (8 * κ₀) := fun t ht ↦ by
    have hnorm_diff : ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 0‖ ≤ 1 / (8 * κ₀) := by
      rcases le_or_gt t τ with htτ | htτ
      · have h0 : ce4X κ₀ τ (t - τ) 0 = ce4X κ₀ τ 0 0 := by
          rw [hsol_iff.1 (t - τ) ⟨by linarith, by linarith⟩,
            hsol_iff.1 0 ⟨by linarith, le_rfl⟩, hφ_const (t - τ) 0, hφ_const 0 0]
        rw [h0]
        calc ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ 0 0‖
            ≤ (t - 0) * (3 + κ₀) := hx_lip 0 t le_rfl ht 0
          _ ≤ τ * (3 + κ₀) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 1 / (8 * κ₀) := hstep_bound
      · calc ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 0‖
            ≤ (t - (t - τ)) * (3 + κ₀) := hx_lip (t - τ) t (by linarith) (by linarith) 0
          _ = τ * (3 + κ₀) := by ring
          _ ≤ 1 / (8 * κ₀) := hstep_bound
    exact ⟨(abs_coord_sub_le 0 _ _).trans hnorm_diff,
      (abs_coord_sub_le 1 _ _).trans hnorm_diff⟩
  have herr_del : ∀ t > 0,
      |(v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t| ≤ 1 / (4 * κ₀) := fun t ht ↦ by
    obtain ⟨hu1, hv1⟩ := huv_abs t (by linarith)
    obtain ⟨hdu, hdv⟩ := hdel_diff t ht.le
    calc |(v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t|
        ≤ |(v (t - τ) - v t) * u t| + |(u (t - τ) - u t) * v t| := abs_add_le _ _
      _ = |v t - v (t - τ)| * |u t| + |u t - u (t - τ)| * |v t| := by
          rw [abs_mul, abs_mul, abs_sub_comm (v (t - τ)), abs_sub_comm (u (t - τ))]
      _ ≤ (1 / (8 * κ₀)) * 1 + (1 / (8 * κ₀)) * 1 :=
          add_le_add (mul_le_mul hdv hu1 (abs_nonneg _) (by positivity))
            (mul_le_mul hdu hv1 (abs_nonneg _) (by positivity))
      _ = 1 / (4 * κ₀) := by ring
  have hv_deriv_lo : ∀ t > 0, 4 / 5 ≤ u t → v t ≤ 1 / (4 * κ₀) →
      1 / 2 ≤ u t * (1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t)) := by
    intro t ht hu_lo hv_hi
    obtain ⟨hu1, -⟩ := huv_abs t (by linarith)
    have herr_mul : -(1 / 8 : ℝ) ≤
        -(κ₀ / 2) * ((v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t) := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (herr_del t ht)).2 (by positivity : 0 ≤ κ₀ / 2)
      have heq : κ₀ / 2 * (1 / (4 * κ₀)) = 1 / 8 := by field_simp [hκ₀_pos.ne']; norm_num
      linarith
    have huv_prod : κ₀ * (u t * v t) ≤ 1 / 4 := by
      have h1 : u t * v t ≤ 1 / (4 * κ₀) :=
        (mul_le_mul_of_nonneg_left hv_hi (by linarith)).trans
          ((mul_le_mul_of_nonneg_right (abs_le.mp hu1).2
            (by positivity : 0 ≤ 1 / (4 * κ₀))).trans_eq (one_mul _))
      have h2 := mul_le_mul_of_nonneg_left h1 hκ₀_pos.le
      have heq : κ₀ * (1 / (4 * κ₀)) = 1 / 4 := by field_simp [hκ₀_pos.ne']
      linarith
    have hbrack : 5 / 8 ≤ 1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t) := by
      have hid : 1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t) =
          (1 - κ₀ * (u t * v t)) +
            -(κ₀ / 2) * ((v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t) := by ring
      rw [hid]; linarith
    nlinarith
  have hv_deriv_hi : ∀ t > 0, 4 / 5 ≤ u t → 3 / (2 * κ₀) ≤ v t →
      u t * (1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t)) ≤ 0 := by
    intro t ht hu_lo hv_lo
    have herr_mul : -(κ₀ / 2) * ((v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t) ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (herr_del t ht)).1 (by positivity : 0 ≤ κ₀ / 2)
      have heq : κ₀ / 2 * (1 / (4 * κ₀)) = 1 / 8 := by field_simp [hκ₀_pos.ne']; norm_num
      linarith
    have huv_prod : 6 / 5 ≤ κ₀ * (u t * v t) := by
      have h1 : (4 / 5) * (3 / (2 * κ₀)) ≤ u t * v t :=
        mul_le_mul hu_lo hv_lo (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hκ₀_pos.le
      have heq : κ₀ * ((4 / 5) * (3 / (2 * κ₀))) = 6 / 5 := by field_simp [hκ₀_pos.ne']; norm_num
      linarith
    have hbrack : 1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t) ≤ 0 := by
      have hid : 1 - (κ₀ / 2) * (v (t - τ) * u t + u (t - τ) * v t) =
          (1 - κ₀ * (u t * v t)) +
            -(κ₀ / 2) * ((v (t - τ) - v t) * u t + (u (t - τ) - u t) * v t) := by ring
      rw [hid]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hbrack
  have htrap : ∀ t ≥ 0, 0 ≤ v t ∧ v t ≤ 2 / κ₀ ∧ 4 / 5 ≤ u t := by
    by_contra hnot
    push Not at hnot
    let P : ℝ → Prop := fun t ↦ 0 ≤ v t ∧ v t ≤ 2 / κ₀ ∧ 4 / 5 ≤ u t
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ P t}
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨t, ht, hbad⟩
      refine ⟨t, ht, fun hp ↦ ?_⟩
      exact absurd (hbad hp.1 hp.2.1) (not_lt.mpr hp.2.2)
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
    let t_star : ℝ := sInf S
    have ht_star_nn : 0 ≤ t_star := le_csInf hS_ne fun _ hs ↦ hs.1
    have hu_cont_Ioi : ContinuousOn u (Set.Ioi (-τ)) := hu_cont.mono Ioi_subset_Ici_self
    have hv_cont_Ioi : ContinuousOn v (Set.Ioi (-τ)) := hv_cont.mono Ioi_subset_Ici_self
    have h2over : (1 : ℝ) / (4 * κ₀) ≤ 2 / κ₀ := by
      rw [div_le_div_iff₀ (by positivity) hκ₀_pos]; nlinarith
    have ht_star_pos : 0 < t_star := by
      have hu0 : u 0 = 1 := hu_init 0 ⟨by linarith, le_rfl⟩
      have hv0 : v 0 = 0 := hv_init 0 ⟨by linarith, le_rfl⟩
      have h0_mem : (0 : ℝ) ∈ Set.Ioi (-τ) := by simpa using hτ_pos
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 4 / 5 < u s ∧ v s < 1 / (4 * κ₀) :=
        ((hu_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds h0_mem)).eventually
          (Ioi_mem_nhds (by linarith : (4 / 5 : ℝ) < u 0))).and
          ((hv_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds h0_mem)).eventually
            (Iio_mem_nhds (by rw [hv0]; positivity)))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
      have hgood : ∀ s ∈ Set.Icc (0 : ℝ) (δ / 2), P s := fun s hs ↦ by
        have hball : ∀ r ∈ Set.Icc (0 : ℝ) (δ / 2), 4 / 5 < u r ∧ v r < 1 / (4 * κ₀) :=
          fun r hr ↦ hδ (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
            linarith [hr.2])
        have hv_mono : MonotoneOn v (Set.Icc (0 : ℝ) (δ / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 (δ / 2))
            (hv_cont.mono (Set.Icc_subset_Ici_iff (by linarith) |>.mpr (by linarith)))
            (fun r hr ↦ (hv_ode r (by rw [interior_Icc] at hr; exact hr.1)).differentiableAt
              |>.differentiableWithinAt)
            (fun r hr ↦ by
              rw [interior_Icc] at hr
              rw [(hv_ode r hr.1).deriv]
              have hbr := hball r ⟨hr.1.le, hr.2.le⟩
              linarith [hv_deriv_lo r hr.1 hbr.1.le hbr.2.le])
        have hvs_nn : 0 ≤ v s := hv0 ▸ hv_mono (left_mem_Icc.mpr (by linarith)) hs hs.1
        have hbr := hball s hs
        exact ⟨hvs_nn, hbr.2.le.trans h2over, hbr.1.le⟩
      have hδ_le : δ / 2 ≤ t_star := le_csInf hS_ne fun s hs ↦ by
        by_contra hlt
        exact hs.2 (hgood s ⟨hs.1, (not_le.mp hlt).le⟩)
      linarith
    have hP_pre : ∀ s ∈ Set.Ico (0 : ℝ) t_star, P s := fun s hs ↦ by
      by_contra hbad
      exact absurd (csInf_le hS_bdd ⟨hs.1, hbad⟩) (not_le.mpr hs.2)
    have ht_mem_Ioi : t_star ∈ Set.Ioi (-τ) := Set.mem_Ioi.mpr (by linarith)
    have hu_at : ContinuousAt u t_star := hu_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht_mem_Ioi)
    have hv_at : ContinuousAt v t_star := hv_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht_mem_Ioi)
    have hseq_tend : Tendsto (fun m : ℕ ↦ t_star - t_star / (2 * ((m : ℝ) + 1)))
        atTop (𝓝 t_star) := by
      have hdiv : Tendsto (fun m : ℕ ↦ t_star / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
            (by positivity))
      simpa using tendsto_const_nhds.sub hdiv
    have hseq_mem : ∀ m : ℕ, t_star - t_star / (2 * ((m : ℝ) + 1)) ∈ Set.Ico (0 : ℝ) t_star :=
      fun m ↦ ⟨by
        have hden : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hle : t_star / (2 * ((m : ℝ) + 1)) ≤ t_star / 2 :=
          div_le_div_of_nonneg_left ht_star_pos.le (by positivity) (by linarith)
        linarith, sub_lt_self _ (by positivity)⟩
    have hv_star_nn : 0 ≤ v t_star :=
      ge_of_tendsto (hv_at.tendsto.comp hseq_tend)
        (Eventually.of_forall fun m ↦ (hP_pre _ (hseq_mem m)).1)
    have hv_star_hi : v t_star ≤ 2 / κ₀ :=
      le_of_tendsto (hv_at.tendsto.comp hseq_tend)
        (Eventually.of_forall fun m ↦ (hP_pre _ (hseq_mem m)).2.1)
    have hu_star_ge : 4 / 5 ≤ u t_star :=
      ge_of_tendsto (hu_at.tendsto.comp hseq_tend)
        (Eventually.of_forall fun m ↦ (hP_pre _ (hseq_mem m)).2.2)
    have hu_star_gt : 4 / 5 < u t_star := by
      have hsq := huv_sq t_star (by linarith)
      have hv_q : v t_star ≤ 1 / 4 := hv_star_hi.trans (by
        rw [div_le_div_iff₀ hκ₀_pos (by positivity)]; nlinarith)
      have hv_sq : v t_star ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have hex_S : ∀ ε > 0, ∃ s ∈ S, s < t_star + ε := fun ε hε ↦ by
      by_contra hnone
      push Not at hnone
      have hle := le_csInf hS_ne hnone
      linarith
    rcases lt_or_eq_of_le hv_star_nn with hv_pos | hv_eq0
    · rcases lt_or_eq_of_le hv_star_hi with hv_lt | hv_eq2
      · have hev : ∀ᶠ s in 𝓝 t_star, 0 < v s ∧ v s < 2 / κ₀ ∧ 4 / 5 < u s :=
          (hv_at.eventually (Ioi_mem_nhds hv_pos)).and
            ((hv_at.eventually (Iio_mem_nhds hv_lt)).and
              (hu_at.eventually (Ioi_mem_nhds hu_star_gt)))
        obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
        obtain ⟨s, hsS, hs_lt⟩ := hex_S ε hε_pos
        have hts : t_star ≤ s := csInf_le hS_bdd hsS
        have hs_ball := hε (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
          linarith)
        exact hsS.2 ⟨hs_ball.1.le, hs_ball.2.1.le, hs_ball.2.2.le⟩
      · have h3_lt : 3 / (2 * κ₀) < v t_star := by
          rw [hv_eq2, div_lt_div_iff₀ (by positivity) hκ₀_pos]; nlinarith
        have hev : ∀ᶠ s in 𝓝 t_star, 4 / 5 < u s ∧ 3 / (2 * κ₀) < v s :=
          (hu_at.eventually (Ioi_mem_nhds hu_star_gt)).and
            (hv_at.eventually (Ioi_mem_nhds h3_lt))
        obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
        have hball : ∀ r ∈ Set.Icc t_star (t_star + ε / 2), 4 / 5 < u r ∧ 3 / (2 * κ₀) < v r :=
          fun r hr ↦ hε (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            linarith [hr.2])
        have hv_anti : AntitoneOn v (Set.Icc t_star (t_star + ε / 2)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (hv_cont.mono (Set.Icc_subset_Ici_iff (by linarith) |>.mpr (by linarith)))
            (fun r hr ↦ (hv_ode r (by rw [interior_Icc] at hr; linarith [hr.1])).differentiableAt
              |>.differentiableWithinAt)
            (fun r hr ↦ by
              rw [interior_Icc] at hr
              rw [(hv_ode r (by linarith [hr.1])).deriv]
              have hbr := hball r ⟨hr.1.le, hr.2.le⟩
              exact hv_deriv_hi r (by linarith [hr.1]) hbr.1.le hbr.2.le)
        obtain ⟨s, hsS, hs_lt⟩ := hex_S (ε / 2) (half_pos hε_pos)
        have hts : t_star ≤ s := csInf_le hS_bdd hsS
        have hs_mem : s ∈ Set.Icc t_star (t_star + ε / 2) := ⟨hts, hs_lt.le⟩
        have hbr := hball s hs_mem
        have hvs_le := (hv_anti (left_mem_Icc.mpr (by linarith)) hs_mem hts).trans_eq hv_eq2
        exact hsS.2 ⟨(by positivity : 0 ≤ 3 / (2 * κ₀)).trans hbr.2.le, hvs_le, hbr.1.le⟩
    · have hv_lt4 : v t_star < 1 / (4 * κ₀) := by rw [← hv_eq0]; positivity
      have hev : ∀ᶠ s in 𝓝 t_star, 4 / 5 < u s ∧ v s < 1 / (4 * κ₀) :=
        (hu_at.eventually (Ioi_mem_nhds hu_star_gt)).and
          (hv_at.eventually (Iio_mem_nhds hv_lt4))
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
      have hball : ∀ r ∈ Set.Icc t_star (t_star + ε / 2), 4 / 5 < u r ∧ v r < 1 / (4 * κ₀) :=
        fun r hr ↦ hε (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2])
      have hv_mono : MonotoneOn v (Set.Icc t_star (t_star + ε / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hv_cont.mono (Set.Icc_subset_Ici_iff (by linarith) |>.mpr (by linarith)))
          (fun r hr ↦ (hv_ode r (by rw [interior_Icc] at hr; linarith [hr.1])).differentiableAt
            |>.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [(hv_ode r (by linarith [hr.1])).deriv]
            have hbr := hball r ⟨hr.1.le, hr.2.le⟩
            linarith [hv_deriv_lo r (by linarith [hr.1]) hbr.1.le hbr.2.le])
      obtain ⟨s, hsS, hs_lt⟩ := hex_S (ε / 2) (half_pos hε_pos)
      have hts : t_star ≤ s := csInf_le hS_bdd hsS
      have hs_mem : s ∈ Set.Icc t_star (t_star + ε / 2) := ⟨hts, hs_lt.le⟩
      have hbr := hball s hs_mem
      have hvs_nn : 0 ≤ v s := hv_eq0 ▸ hv_mono (left_mem_Icc.mpr (by linarith)) hs_mem hts
      exact hsS.2 ⟨hvs_nn, hbr.2.le.trans h2over, hbr.1.le⟩
  have hv_ge_one : ∀ t ≥ (1 : ℝ), 1 / (4 * κ₀) ≤ v t := by
    have hex_t0 : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, 1 / (4 * κ₀) < v t₀ := by
      by_contra hnone
      push Not at hnone
      let g : ℝ → ℝ := fun s ↦ v s - s / 2
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
        (hv_cont.mono (Set.Icc_subset_Ici_iff (by norm_num) |>.mpr (by linarith))).sub
          (continuousOn_id.div_const 2)
      have hg_deriv : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
          HasDerivAt g (u s * (1 - (κ₀ / 2) * (v (s - τ) * u s + u (s - τ) * v s)) - 1 / 2) s :=
        fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hv_ode s hs.1).fun_sub ((hasDerivAt_id s).div_const 2)
      have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont
          (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg_deriv s hs).deriv]
            rw [interior_Icc] at hs
            have hp := htrap s hs.1.le
            linarith [hv_deriv_lo s hs.1 hp.2.2 (hnone s ⟨hs.1.le, hs.2.le⟩)])
      have h1_ge := hg_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        zero_le_one
      have hv0 : v 0 = 0 := hv_init 0 ⟨by linarith, le_rfl⟩
      have hv1_hi : v 1 ≤ 2 / κ₀ := (htrap 1 zero_le_one).2.1
      have h2_lt : 2 / κ₀ < 1 / 2 := by rw [div_lt_div_iff₀ hκ₀_pos (by norm_num)]; nlinarith
      dsimp [g] at h1_ge; linarith
    obtain ⟨t₀, ht₀, hv_t0⟩ := hex_t0
    intro t ht
    by_contra hlt
    push Not at hlt
    let A : Set ℝ := {s ∈ Set.Icc t₀ t | 1 / (4 * κ₀) ≤ v s}
    have ht₀_t : t₀ ≤ t := ht₀.2.trans ht
    have hA_ne : A.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_t⟩, hv_t0.le⟩
    have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hA_closed : IsClosed A := by
      have hsub : Set.Icc t₀ t ⊆ Set.Ici (-τ) :=
        Set.Icc_subset_Ici_iff ht₀_t |>.mpr (by linarith [ht₀.1])
      have hA_eq : A = Set.Icc t₀ t ∩ v ⁻¹' Set.Ici (1 / (4 * κ₀)) := by
        ext s; simp [A]
      rw [hA_eq]
      exact (hv_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hs_mem := hA_closed.csSup_mem hA_ne hA_bdd
    set s_star : ℝ := sSup A
    have hs_lt_t : s_star < t := lt_of_le_of_ne hs_mem.1.2 fun heq ↦ by
      rw [heq] at hs_mem; linarith [hs_mem.2]
    have hv_lt_tail : ∀ r ∈ Set.Ioo s_star t, v r < 1 / (4 * κ₀) := fun r hr ↦ by
      by_contra hge
      have hrA : r ∈ A := ⟨⟨hs_mem.1.1.trans hr.1.le, hr.2.le⟩, not_lt.mp hge⟩
      exact absurd (le_csSup hA_bdd hrA) (not_le.mpr hr.1)
    have hv_mono : MonotoneOn v (Set.Icc s_star t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hv_cont.mono (Set.Icc_subset_Ici_iff hs_lt_t.le |>.mpr
          (by linarith [ht₀.1, hs_mem.1.1])))
        (fun r hr ↦ (hv_ode r (by rw [interior_Icc] at hr; linarith [ht₀.1, hs_mem.1.1, hr.1]))
          |>.differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hr_pos : 0 < r := by linarith [ht₀.1, hs_mem.1.1, hr.1]
          rw [(hv_ode r hr_pos).deriv]
          have hp := htrap r hr_pos.le
          linarith [hv_deriv_lo r hr_pos hp.2.2 (hv_lt_tail r hr).le])
    have hv_le_t := hs_mem.2.trans (hv_mono (left_mem_Icc.mpr hs_lt_t.le)
      (right_mem_Icc.mpr hs_lt_t.le) hs_lt_t.le)
    linarith
  have hdiam_lo : ∀ t ≥ (1 : ℝ), 1 / (2 * κ₀) ≤ ensembleDiam hN2 (ce4Z κ₀ τ t) := fun t ht ↦ by
    have hv_lo := hv_ge_one t ht
    have hdiff : 1 / (2 * κ₀) ≤ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1‖ := by
      have hcoord : (ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1) 1 = 2 * v t := by
        rw [PiLp.sub_apply, hx_symm t (by linarith)]
        change v t - (-v t) = 2 * v t
        ring
      have h1 := abs_coord_le_norm 1 (ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1)
      rw [hcoord, abs_of_nonneg (by linarith [show 0 < 1 / (4 * κ₀) by positivity])] at h1
      have heq : 2 * (1 / (4 * κ₀)) = 1 / (2 * κ₀) := by ring
      linarith
    have hZ : ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ = ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1‖ := by
      rw [← hx_realToHS t (by linarith) 0, ← hx_realToHS t (by linarith) 1,
        ← realToHS.map_sub, realToHS.norm_map]
    exact (hdiff.trans_eq hZ.symm).trans (norm_sub_le_ensembleDiam hN2 (ce4Z κ₀ τ t) 0 1)
  have hdef_lo : ∀ t ≥ (1 : ℝ), 1 / (8 * κ₀ ^ 2) ≤ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t :=
    fun t ht ↦ by
      have hdiam := hdiam_lo t ht
      have hz01 : ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ = ensembleDiam hN2 (ce4Z κ₀ τ t) := by
        refine le_antisymm (norm_sub_le_ensembleDiam hN2 _ 0 1) (ensembleDiam_le hN2 fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> first | (simp; done) | exact (norm_sub_rev _ _).le
      have h0n : ‖ce4Z κ₀ τ t 0‖ = 1 := by
        rw [← hx_realToHS t (by linarith) 0, realToHS.norm_map]; exact hx_norm t (by linarith) 0
      have h1n : ‖ce4Z κ₀ τ t 1‖ = 1 := by
        rw [← hx_realToHS t (by linarith) 1, realToHS.norm_map]; exact hx_norm t (by linarith) 1
      have hsq := norm_sub_sq_of_norm_eq_one h0n h1n
      have hre_le : 1 - (inner ℂ (ce4Z κ₀ τ t 0) (ce4Z κ₀ τ t 1)).re ≤
          ‖pairDeficit (ce4Z κ₀ τ) 0 1 t‖ := by
        rw [pairDeficit_def]
        simpa [Complex.sub_re] using
          Complex.re_le_norm (1 - inner ℂ (ce4Z κ₀ τ t 0) (ce4Z κ₀ τ t 1))
      have hsq_lo : 1 / (8 * κ₀ ^ 2) ≤ ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ ^ 2 / 2 := by
        have hlo : 1 / (2 * κ₀) ≤ ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ := hdiam.trans_eq hz01.symm
        have hsq' : (1 / (2 * κ₀)) ^ 2 ≤ ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlo 2
        linarith [show (1 / (2 * κ₀)) ^ 2 / 2 = 1 / (8 * κ₀ ^ 2) by ring]
      have hle_half : ‖ce4Z κ₀ τ t 0 - ce4Z κ₀ τ t 1‖ ^ 2 / 2 ≤
          1 - (inner ℂ (ce4Z κ₀ τ t 0) (ce4Z κ₀ τ t 1)).re := by linarith
      exact (hsq_lo.trans hle_half).trans
        (hre_le.trans (norm_pairDeficit_le hN2 (ce4Z κ₀ τ) t 0 1))
  have hunit : ∀ t ≥ (0 : ℝ), ∀ j : Fin 2, ‖ce4Z κ₀ τ t j‖ = 1 := fun t ht j ↦ by
    rw [← hx_realToHS t (by linarith) j, realToHS.norm_map]; exact hx_norm t (by linarith) j
  have hbdd_diam : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) :=
    ⟨2, Filter.eventually_map.mpr (eventually_atTop.mpr ⟨0, fun t ht ↦ ensembleDiam_le hN2 fun i j ↦
      (norm_sub_le _ _).trans (by rw [hunit t ht i, hunit t ht j]; norm_num)⟩)⟩
  have hbdd_def : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun t ↦ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t) :=
    ⟨2, Filter.eventually_map.mpr (eventually_atTop.mpr ⟨0, fun t ht ↦
      (limsup_pairDeficit_bounds hN2 hunit).1.trans' le_rfl |> fun _ ↦
        ensemblePairDeficit_le hN2 fun i j ↦ by
          rw [pairDeficit_def]
          calc ‖(1 : ℂ) - inner ℂ (ce4Z κ₀ τ t i) (ce4Z κ₀ τ t j)‖
              ≤ ‖(1 : ℂ)‖ + ‖inner ℂ (ce4Z κ₀ τ t i) (ce4Z κ₀ τ t j)‖ := norm_sub_le _ _
            _ ≤ 1 + ‖ce4Z κ₀ τ t i‖ * ‖ce4Z κ₀ τ t j‖ :=
                add_le_add (by simp) (norm_inner_le_norm _ _)
            _ = 2 := by rw [hunit t ht i, hunit t ht j]; norm_num⟩)⟩
  exact ⟨Filter.le_limsup_of_frequently_le
      ((eventually_atTop.mpr ⟨1, hdiam_lo⟩).frequently) hbdd_diam,
    Filter.le_limsup_of_frequently_le
      ((eventually_atTop.mpr ⟨1, hdef_lo⟩).frequently) hbdd_def⟩

/-! ### 2. Subsequence `τ'_n = 1 / (2 * n + 2)`: Barbalat Aggregation -/

private lemma ce4Amp_even (n : ℕ) : ce4Amp (1 / ((2 : ℝ) * n + 2)) = 1 := by
  have hpi : Real.pi / (1 / ((2 : ℝ) * n + 2)) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [one_div, div_inv_eq_mul]; push_cast; ring
  rw [ce4Amp, hpi, Real.cos_nat_mul_two_pi]
  norm_num

private lemma ce4_even_subseq_upper {κ₀ : ℝ} (hκ₀ : 8 ≤ κ₀) (n : ℕ) :
    let τ : ℝ := 1 / ((2 : ℝ) * n + 2)
    limsup (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) atTop ≤ τ * (3 + κ₀) ∧
    limsup (fun t ↦ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t) atTop ≤ τ * (3 + κ₀) := by
  let τ : ℝ := 1 / ((2 : ℝ) * n + 2)
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hamp1 : ce4Amp τ = 1 := ce4Amp_even n
  obtain ⟨hx_sol, hx_realToHS, hx_norm, hx_symm, hx_lip⟩ := ce4_setup hκ₀_pos hτ_pos
  have hsol_iff := (isGlobalDelayedLSSol_iff κ₀ ce4OmegaReal (ce4PhiReal τ) τ (ce4X κ₀ τ)).mp
    hx_sol
  obtain ⟨-, -, -, hw_cont, hodes⟩ := ce4_coord_odes hκ₀_pos hτ_pos hx_sol hx_norm hx_symm
  let w : ℝ → ℝ := fun t ↦ ce4X κ₀ τ t 0 2
  have hw_abs : ∀ t ≥ -τ, |w t| ≤ 1 := fun t ht ↦
    (abs_coord_le_norm 2 (ce4X κ₀ τ t 0)).trans_eq (hx_norm t ht 0)
  have hw_init_eq : ∀ s ∈ Set.Icc (-τ) 0, w s = Real.sin (-Real.pi * s / (4 * τ)) := fun s hs ↦ by
    have h := congr_arg (fun f : Fin 2 → RealSphereVec 3 ↦ f 0 2) (hsol_iff.1 s hs)
    simpa [w, ce4PhiReal, hamp1] using h
  have hw_init_nn : ∀ s ∈ Set.Icc (-τ) 0, 0 ≤ w s := fun s hs ↦ by
    rw [hw_init_eq s hs]
    refine Real.sin_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : 0 ≤ -Real.pi * s :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.pi_pos]) hs.2
      exact div_nonneg this (by positivity)
    · have h1 : -Real.pi * s ≤ Real.pi * τ := by nlinarith [hs.1, Real.pi_pos]
      calc -Real.pi * s / (4 * τ) ≤ (Real.pi * τ) / (4 * τ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = Real.pi / 4 := by field_simp [hτ_pos.ne']
        _ ≤ Real.pi := by linarith [Real.pi_pos]
  have hw_init_half : ∀ s ∈ Set.Icc (-τ) (-(2 * τ / 3)), 1 / 2 ≤ w s := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc (-τ) 0 := ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [hw_init_eq s hs_mem, ← Real.sin_pi_div_six]
    refine Real.strictMonoOn_sin.monotoneOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · have h1 : (2 * τ / 3) * Real.pi ≤ -Real.pi * s := by nlinarith [hs.2, Real.pi_pos]
      have h2 : Real.pi / 6 ≤ -Real.pi * s / (4 * τ) := by
        calc Real.pi / 6 = ((2 * τ / 3) * Real.pi) / (4 * τ) := by field_simp [hτ_pos.ne']; ring
          _ ≤ -Real.pi * s / (4 * τ) := div_le_div_of_nonneg_right h1 (by positivity)
      linarith [Real.pi_pos]
    · have h1 : -Real.pi * s ≤ Real.pi * τ := by nlinarith [hs.1, Real.pi_pos]
      calc -Real.pi * s / (4 * τ) ≤ (Real.pi * τ) / (4 * τ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = Real.pi / 4 := by field_simp [hτ_pos.ne']
        _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    · have h1 : (2 * τ / 3) * Real.pi ≤ -Real.pi * s := by nlinarith [hs.2, Real.pi_pos]
      calc Real.pi / 6 = ((2 * τ / 3) * Real.pi) / (4 * τ) := by field_simp [hτ_pos.ne']; ring
        _ ≤ -Real.pi * s / (4 * τ) := div_le_div_of_nonneg_right h1 (by positivity)
  have hw_zero : w 0 = 0 := by
    rw [hw_init_eq 0 ⟨by linarith, le_rfl⟩]; simp
  have hw_ode : ∀ t > 0,
      HasDerivAt w ((κ₀ / 2) * (w (t - τ) -
        inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) * w t)) t :=
    fun t ht ↦ (hodes t ht).2.2
  have hw_nonneg : ∀ t ≥ -τ, 0 ≤ w t := by
    have hbar : ∀ ε > 0, ∀ t ≥ -τ, 0 ≤ w t + ε * Real.exp (κ₀ * t) := by
      intro ε hε
      by_contra hnot
      push Not at hnot
      let F : ℝ → ℝ := fun s ↦ w s + ε * Real.exp (κ₀ * s)
      let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ F s ≤ 0}
      have hS_ne : S.Nonempty := by
        rcases hnot with ⟨t, ht, hneg⟩
        have ht_nn : 0 ≤ t := by
          by_contra hlt
          have hnn := hw_init_nn t ⟨ht, (not_le.mp hlt).le⟩
          have hexp : 0 < ε * Real.exp (κ₀ * t) := by positivity
          linarith
        exact ⟨t, ht_nn, hneg.le⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
      let t_star : ℝ := sInf S
      have hw_cont_Ioi : ContinuousOn w (Set.Ioi (-τ)) := hw_cont.mono Ioi_subset_Ici_self
      have hF_cont_Ici : ContinuousOn F (Set.Ici (-τ)) :=
        hw_cont.add
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).const_mul ε).continuousOn
      have hF_cont_Ioi : ContinuousOn F (Set.Ioi (-τ)) := hF_cont_Ici.mono Ioi_subset_Ici_self
      have ht_star_pos : 0 < t_star := by
        have hF0 : F 0 = ε := by simp [F, hw_zero]
        have h0_mem : (0 : ℝ) ∈ Set.Ioi (-τ) := by simpa using hτ_pos
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < F s :=
          (hF_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds h0_mem)).eventually
            (Ioi_mem_nhds (by linarith))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
        have hδ_le : δ / 2 ≤ t_star := le_csInf hS_ne fun s hs ↦ by
          by_contra hlt
          have hs_ball := hδ (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            linarith [not_le.mp hlt])
          dsimp at hs_ball
          linarith [hs.2, hs_ball]
        linarith
      have ht_mem_Ioi : t_star ∈ Set.Ioi (-τ) := Set.mem_Ioi.mpr (by linarith)
      have hF_at : ContinuousAt F t_star :=
        hF_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht_mem_Ioi)
      have hF_le0 : F t_star ≤ 0 := by
        by_contra hpos
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
          (hF_at.eventually (Ioi_mem_nhds (not_le.mp hpos)))
        have hex : ∃ s ∈ S, s < t_star + δ := by
          by_contra hnone; push Not at hnone
          linarith [le_csInf hS_ne hnone]
        obtain ⟨s, hsS, hs_lt⟩ := hex
        have hs_ball := hδ (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hsS))]
          linarith)
        dsimp at hs_ball
        linarith [hsS.2, hs_ball]
      have hF_ge0 : 0 ≤ F t_star := by
        have hseq_tend : Tendsto (fun m : ℕ ↦ t_star - t_star / (2 * ((m : ℝ) + 1)))
            atTop (𝓝 t_star) := by
          have hdiv : Tendsto (fun m : ℕ ↦ t_star / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
                tendsto_const_nhds).const_mul_atTop (by positivity))
          simpa using tendsto_const_nhds.sub hdiv
        refine ge_of_tendsto (hF_at.tendsto.comp hseq_tend) (Eventually.of_forall fun m ↦ ?_)
        set r := t_star - t_star / (2 * ((m : ℝ) + 1))
        have hr_nn : 0 ≤ r := by
          have hden : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hle : t_star / (2 * ((m : ℝ) + 1)) ≤ t_star / 2 :=
            div_le_div_of_nonneg_left ht_star_pos.le (by positivity) (by linarith)
          linarith
        have hr_lt : r < t_star := sub_lt_self _ (by positivity)
        by_contra hbad
        exact absurd (csInf_le hS_bdd ⟨hr_nn, (not_le.mp hbad).le⟩) (not_le.mpr hr_lt)
      have hF_eq0 : F t_star = 0 := le_antisymm hF_le0 hF_ge0
      have hw_star_eq : w t_star = -ε * Real.exp (κ₀ * t_star) := by
        dsimp [F] at hF_eq0; linarith
      have hw_star_neg : w t_star < 0 := by rw [hw_star_eq]; nlinarith [Real.exp_pos (κ₀ * t_star)]
      have hw_del_gt : w t_star < w (t_star - τ) := by
        have hexp_le : Real.exp (κ₀ * (t_star - τ)) ≤ Real.exp (κ₀ * t_star) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rcases le_or_gt (t_star - τ) 0 with hdel0 | hdel0
        · have hnn := hw_init_nn (t_star - τ) ⟨by linarith, hdel0⟩
          linarith
        · have hlt : t_star - τ < t_star := by linarith
          have hpos_F : 0 < F (t_star - τ) := by
            by_contra hle
            exact absurd (csInf_le hS_bdd ⟨hdel0.le, not_lt.mp hle⟩) (not_le.mpr hlt)
          have h1 : -ε * Real.exp (κ₀ * (t_star - τ)) < w (t_star - τ) := by
            dsimp [F] at hpos_F; linarith
          have h2 : -ε * Real.exp (κ₀ * t_star) ≤ -ε * Real.exp (κ₀ * (t_star - τ)) := by
            nlinarith
          linarith [hw_star_eq]
      let c := inner ℝ (ce4X κ₀ τ (t_star - τ) 1) (ce4X κ₀ τ t_star 0)
      have hc_ge : -1 ≤ c := by
        have hnorm_in : |c| ≤ 1 := by
          calc |c| ≤ ‖ce4X κ₀ τ (t_star - τ) 1‖ * ‖ce4X κ₀ τ t_star 0‖ := abs_real_inner_le_norm _ _
            _ = 1 * 1 := by
              rw [hx_norm (t_star - τ) (by linarith) 1, hx_norm t_star (by linarith) 0]
            _ = 1 := one_mul 1
        exact (abs_le.mp hnorm_in).1
      have hF_deriv : HasDerivAt F ((κ₀ / 2) * (w (t_star - τ) - (c + 2) * w t_star)) t_star := by
        have hexp_d : HasDerivAt (fun s ↦ ε * Real.exp (κ₀ * s))
            (ε * (Real.exp (κ₀ * t_star) * κ₀)) t_star :=
          (((hasDerivAt_id t_star).const_mul κ₀).exp.const_mul ε).congr_deriv (by simp)
        refine ((hw_ode t_star ht_star_pos).add hexp_d).congr_deriv ?_
        have heps : ε * Real.exp (κ₀ * t_star) = -w t_star := by linarith [hw_star_eq]
        change (κ₀ / 2) * (w (t_star - τ) - c * w t_star) + ε * (Real.exp (κ₀ * t_star) * κ₀) = _
        calc (κ₀ / 2) * (w (t_star - τ) - c * w t_star) + ε * (Real.exp (κ₀ * t_star) * κ₀)
            = (κ₀ / 2) * (w (t_star - τ) - c * w t_star) +
                (ε * Real.exp (κ₀ * t_star)) * κ₀ := by ring
          _ = (κ₀ / 2) * (w (t_star - τ) - (c + 2) * w t_star) := by rw [heps]; ring
      have hF'_pos : 0 < (κ₀ / 2) * (w (t_star - τ) - (c + 2) * w t_star) := by
        have h1 : -(c + 2) * w t_star ≥ -w t_star := by nlinarith
        have h2 : 0 < w (t_star - τ) - (c + 2) * w t_star := by linarith
        exact mul_pos (by positivity) h2
      have htend := hF_deriv.tendsto_slope_zero_left
      have hev_neg : ∀ᶠ h in 𝓝[<] (0 : ℝ),
          0 < h⁻¹ • (F (t_star + h) - F t_star) ∧ h ∈ Set.Ioo (-t_star) 0 :=
        (htend.eventually (Ioi_mem_nhds hF'_pos)).and (Ioo_mem_nhdsLT (by linarith))
      obtain ⟨h, hslope, hh_mem⟩ := hev_neg.exists
      rw [smul_eq_mul, hF_eq0, sub_zero] at hslope
      have hh_neg : h < 0 := hh_mem.2
      have hF_neg : F (t_star + h) < 0 := by
        by_contra hge
        have hprod : h⁻¹ * F (t_star + h) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh_neg.le) (not_lt.mp hge)
        linarith
      exact absurd (csInf_le hS_bdd ⟨by linarith [hh_mem.1], hF_neg.le⟩) (by linarith)
    intro t ht
    by_contra hwt_neg
    have hε_pos : 0 < (-w t) / (2 * Real.exp (κ₀ * t)) :=
      div_pos (by linarith [not_le.mp hwt_neg]) (by positivity)
    have hbar_t := hbar _ hε_pos t ht
    have hcalc : (-w t) / (2 * Real.exp (κ₀ * t)) * Real.exp (κ₀ * t) = -w t / 2 := by
      field_simp [(Real.exp_pos (κ₀ * t)).ne']
    linarith [not_le.mp hwt_neg]
  have hw_window_le : ∀ t ≥ τ, ∀ s ∈ Set.Icc (t - τ) t, w s ≤ Real.exp (κ₀ * τ / 2) * w t := by
    intro t ht s hs
    let g : ℝ → ℝ := fun r ↦ Real.exp ((κ₀ / 2) * r) * w r
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hw_cont.mono (Set.Icc_subset_Ici_iff (by linarith) |>.mpr (by linarith)))
    have hg_deriv : ∀ r ∈ interior (Set.Icc 0 t),
        HasDerivAt g (Real.exp ((κ₀ / 2) * r) * ((κ₀ / 2) *
          (w (r - τ) + (1 - inner ℝ (ce4X κ₀ τ (r - τ) 1) (ce4X κ₀ τ r 0)) * w r))) r :=
      fun r hr ↦ by
        rw [interior_Icc] at hr
        have hexp : HasDerivAt (fun u ↦ Real.exp ((κ₀ / 2) * u))
            (Real.exp ((κ₀ / 2) * r) * (κ₀ / 2)) r := by
          simpa using ((hasDerivAt_id r).const_mul (κ₀ / 2)).exp
        refine (hexp.mul (hw_ode r hr.1)).congr_deriv ?_
        ring
    have hg_mono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont
        (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [(hg_deriv r hr).deriv]
          rw [interior_Icc] at hr
          have hc_le : inner ℝ (ce4X κ₀ τ (r - τ) 1) (ce4X κ₀ τ r 0) ≤ 1 := by
            have h := (abs_le.mp (by
              calc |inner ℝ (ce4X κ₀ τ (r - τ) 1) (ce4X κ₀ τ r 0)|
                  ≤ ‖ce4X κ₀ τ (r - τ) 1‖ * ‖ce4X κ₀ τ r 0‖ := abs_real_inner_le_norm _ _
                _ = 1 * 1 := by
                  rw [hx_norm (r - τ) (by linarith [hr.1]) 1, hx_norm r (by linarith [hr.1]) 0]
                _ = 1 := one_mul 1)).2
            exact h
          have hw1 := hw_nonneg (r - τ) (by linarith [hr.1])
          have hw2 := hw_nonneg r (by linarith [hr.1])
          have hbrack : 0 ≤ w (r - τ) +
              (1 - inner ℝ (ce4X κ₀ τ (r - τ) 1) (ce4X κ₀ τ r 0)) * w r :=
            add_nonneg hw1 (mul_nonneg (by linarith) hw2)
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) hbrack))
    have hs_mem : s ∈ Set.Icc 0 t := ⟨by linarith [hs.1], hs.2⟩
    have hgs := hg_mono hs_mem (right_mem_Icc.mpr (by linarith)) hs.2
    have hpos_e : 0 < Real.exp ((κ₀ / 2) * s) := Real.exp_pos _
    have hws_le : w s ≤ Real.exp ((κ₀ / 2) * (t - s)) * w t := by
      have hid : Real.exp ((κ₀ / 2) * t) =
          Real.exp ((κ₀ / 2) * s) * Real.exp ((κ₀ / 2) * (t - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [g] at hgs
      rw [hid, mul_assoc] at hgs
      exact (mul_le_mul_iff_right₀ hpos_e).mp hgs
    have hexp_mon : Real.exp ((κ₀ / 2) * (t - s)) ≤ Real.exp (κ₀ * τ / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact hws_le.trans (mul_le_mul_of_nonneg_right hexp_mon (hw_nonneg t (by linarith)))
  let W : ℝ → ℝ := fun t ↦ w t + (κ₀ / 2) * ∫ s in (t - τ)..t, w s
  have hw_cont_Ioi : ContinuousOn w (Set.Ioi (-τ)) := hw_cont.mono Ioi_subset_Ici_self
  have hw_ii : ∀ a b : ℝ, -τ ≤ a → -τ ≤ b → IntervalIntegrable w volume a b := fun a b ha hb ↦
    (hw_cont.mono fun x hx ↦ (Set.mem_uIcc.mp hx).elim
      (fun h ↦ ha.trans h.1) (fun h ↦ hb.trans h.1)).intervalIntegrable
  have hW_cont : ∀ T ≥ (0 : ℝ), ContinuousOn W (Set.Icc 0 T) := fun T hT ↦ by
    have hprim : ContinuousOn (fun r ↦ ∫ s in (-τ)..r, w s) (Set.Icc (-τ) T) := by
      have heq_uIcc : Set.uIcc (-τ) T = Set.Icc (-τ) T := Set.uIcc_of_le (by linarith)
      rw [← heq_uIcc]
      refine intervalIntegral.continuousOn_primitive_interval'
        (hw_ii (-τ) T le_rfl (by linarith)) ?_
      rw [heq_uIcc]; exact left_mem_Icc.mpr (by linarith)
    have hI_eq : Set.EqOn W (fun r ↦ w r + (κ₀ / 2) *
        ((∫ s in (-τ)..r, w s) - ∫ s in (-τ)..(r - τ), w s)) (Set.Icc 0 T) := fun r hr ↦ by
      dsimp [W]
      rw [intervalIntegral.integral_interval_sub_left (hw_ii (-τ) r le_rfl (by linarith [hr.1]))
        (hw_ii (-τ) (r - τ) le_rfl (by linarith [hr.1]))]
    refine ContinuousOn.congr ?_ hI_eq
    refine (hw_cont.mono (Set.Icc_subset_Ici_iff hT |>.mpr (by linarith))).add
      (continuousOn_const.mul ((hprim.mono (Set.Icc_subset_Icc_left (by linarith))).sub ?_))
    exact hprim.comp (continuousOn_id.sub continuousOn_const) fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hW_deriv : ∀ t > (0 : ℝ),
      HasDerivAt W ((κ₀ / 4) * ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ ^ 2 * w t) t := by
    intro t ht
    have hprim_r : HasDerivAt (fun r ↦ ∫ s in (-τ)..r, w s) (w t) t :=
      intervalIntegral.integral_hasDerivAt_right (hw_ii (-τ) t le_rfl (by linarith))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hw_cont_Ioi _
          (Set.mem_Ioi.mpr (by linarith)))
        (hw_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))))
    have hprim_l_base : HasDerivAt (fun r ↦ ∫ s in (-τ)..r, w s) (w (t - τ)) (t - τ) :=
      intervalIntegral.integral_hasDerivAt_right (hw_ii (-τ) (t - τ) le_rfl (by linarith))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hw_cont_Ioi _
          (Set.mem_Ioi.mpr (by linarith)))
        (hw_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))))
    have hprim_l : HasDerivAt (fun r ↦ ∫ s in (-τ)..(r - τ), w s) (w (t - τ)) t := by
      simpa [Function.comp_def] using hprim_l_base.comp t ((hasDerivAt_id t).sub_const τ)
    have hsub : HasDerivAt (fun r ↦ ∫ s in (r - τ)..r, w s) (w t - w (t - τ)) t := by
      refine (hprim_r.fun_sub hprim_l).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r (hr : 0 < r)
      exact (intervalIntegral.integral_interval_sub_left
        (hw_ii (-τ) r le_rfl (by linarith [hr, hτ_pos]))
        (hw_ii (-τ) (r - τ) le_rfl (by linarith [hr]))).symm
    have hc_norm : 1 - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) =
        (1 / 2 : ℝ) * ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ ^ 2 := by
      have hsq := norm_sub_sq_real (ce4X κ₀ τ t 0) (ce4X κ₀ τ (t - τ) 1)
      rw [hx_norm t (by linarith) 0, hx_norm (t - τ) (by linarith) 1,
        real_inner_comm (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0)] at hsq
      linarith
    refine ((hw_ode t ht).add (hsub.const_mul (κ₀ / 2))).congr_deriv ?_
    have h1 : (κ₀ / 2) * (w (t - τ) - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0) * w t) +
        (κ₀ / 2) * (w t - w (t - τ)) =
        (κ₀ / 2) * (1 - inner ℝ (ce4X κ₀ τ (t - τ) 1) (ce4X κ₀ τ t 0)) * w t := by ring
    rw [h1, hc_norm]
    ring
  have hW_0_ge : κ₀ * τ / 12 ≤ W 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hw_ii (-τ) (-(2 * τ / 3)) le_rfl (by linarith))
      (hw_ii (-(2 * τ / 3)) 0 (by linarith) (by linarith))
    have h1 : τ / 6 ≤ ∫ s in (-τ)..(-(2 * τ / 3)), w s := by
      have hint_const : ∫ _ in (-τ)..(-(2 * τ / 3)), (1 / 2 : ℝ) = τ / 6 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hint_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hw_ii (-τ) (-(2 * τ / 3)) le_rfl (by linarith))
        hw_init_half
    have h2 : 0 ≤ ∫ s in (-(2 * τ / 3))..0, w s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        hw_init_nn s ⟨by linarith [hs.1], hs.2⟩
    dsimp [W]
    rw [hw_zero, zero_sub, ← hsplit]
    nlinarith [h1, h2]
  have hW_mono : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → W a ≤ W b := fun a b ha hab ↦
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hW_cont b (ha.trans hab))
      (fun r hr ↦ (hW_deriv r (by rw [interior_Icc] at hr; exact hr.1)).differentiableAt
        |>.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hW_deriv r hr.1).deriv]
        exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (hw_nonneg r (by linarith [hr.1])))
      ⟨ha, hab⟩ (right_mem_Icc.mpr (ha.trans hab)) hab
  have hW_le_top : ∀ t ≥ (0 : ℝ), W t ≤ 1 + κ₀ * τ / 2 := fun t ht ↦ by
    have h1 : w t ≤ 1 := (abs_le.mp (hw_abs t (by linarith))).2
    have h2 : ∫ s in (t - τ)..t, w s ≤ τ := by
      have hint_const : ∫ _ in (t - τ)..t, (1 : ℝ) = τ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      conv_rhs => rw [← hint_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        (hw_ii (t - τ) t (by linarith) (by linarith)) intervalIntegrable_const
        fun s hs ↦ (abs_le.mp (hw_abs s (by linarith [hs.1]))).2
    dsimp [W]; nlinarith
  let M : ℝ := 1 + (κ₀ * τ / 2) * Real.exp (κ₀ * τ / 2)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := (κ₀ * τ / 12) / M
  have hδ_pos : 0 < δ := div_pos (by positivity) hM_pos
  have hw_ge_delta : ∀ t ≥ τ, δ ≤ w t := fun t ht ↦ by
    have hW_lo : κ₀ * τ / 12 ≤ W t := hW_0_ge.trans (hW_mono le_rfl (by linarith))
    have hint_le : ∫ s in (t - τ)..t, w s ≤ τ * (Real.exp (κ₀ * τ / 2) * w t) := by
      have hint_const : ∫ _ in (t - τ)..t, (Real.exp (κ₀ * τ / 2) * w t) =
          τ * (Real.exp (κ₀ * τ / 2) * w t) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hint_const]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hw_ii (t - τ) t (by linarith) (by linarith)) intervalIntegrable_const
        (hw_window_le t ht)
    have hW_hi : W t ≤ M * w t := by
      dsimp [W, M]
      nlinarith
    exact (div_le_iff₀ hM_pos).mpr (hW_lo.trans (hW_hi.trans_eq (mul_comm M (w t))))
  let g_diff : ℝ → ℝ := fun t ↦ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ ^ 2
  have hg_cont : ContinuousOn g_diff (Set.Ici τ) := by
    have h0 : ContinuousOn (fun t ↦ ce4X κ₀ τ t 0) (Set.Ici τ) :=
      (hsol_iff.2.1 0).mono (Set.Ici_subset_Ici.mpr (by linarith))
    have h1 : ContinuousOn (fun t ↦ ce4X κ₀ τ (t - τ) 1) (Set.Ici τ) :=
      (hsol_iff.2.1 1).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ by
        change -τ ≤ t - τ; linarith [show τ ≤ t from ht]
    exact ((h0.sub h1).norm).pow 2
  have hg_int : IntegrableOn g_diff (Set.Ici τ) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    let b : ℕ → ℝ := fun m ↦ τ + m
    have hb_tend : Tendsto b atTop atTop :=
      Filter.tendsto_atTop_mono (fun m ↦ by dsimp [b]; linarith) tendsto_natCast_atTop_atTop
    have hfi : ∀ m : ℕ, IntegrableOn g_diff (Set.Ioc τ (b m)) volume := fun m ↦
      ((hg_cont.mono (Set.Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((1 + κ₀ * τ / 2) / ((κ₀ / 4) * δ)) τ hfi hb_tend (Eventually.of_forall fun m ↦ ?_)
    have hbm_ge : τ ≤ b m := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hderiv_W : ∀ r ∈ Set.uIcc τ (b m),
        HasDerivAt W ((κ₀ / 4) * g_diff r * w r) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hbm_ge] at hr
      exact hW_deriv r (by linarith [hr.1])
    have hW_cont_ii : ContinuousOn (fun r ↦ (κ₀ / 4) * g_diff r * w r) (Set.uIcc τ (b m)) := by
      rw [Set.uIcc_of_le hbm_ge]
      exact ((continuousOn_const.mul (hg_cont.mono Set.Icc_subset_Ici_self)).mul
        (hw_cont.mono (Set.Icc_subset_Ici_iff hbm_ge |>.mpr (by linarith))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_W
      hW_cont_ii.intervalIntegrable
    have hg_cont_uIcc : ContinuousOn (fun r ↦ ((κ₀ / 4) * δ) * g_diff r) (Set.uIcc τ (b m)) := by
      rw [Set.uIcc_of_le hbm_ge]
      exact continuousOn_const.mul (hg_cont.mono Set.Icc_subset_Ici_self)
    have hint_mono : ∫ r in τ..(b m), ((κ₀ / 4) * δ) * g_diff r ≤
        ∫ r in τ..(b m), (κ₀ / 4) * g_diff r * w r := by
      refine intervalIntegral.integral_mono_on hbm_ge
        hg_cont_uIcc.intervalIntegrable hW_cont_ii.intervalIntegrable fun r hr ↦ ?_
      have h1 : ((κ₀ / 4) * δ) * g_diff r = (κ₀ / 4) * g_diff r * δ := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hw_ge_delta r hr.1)
        (mul_nonneg (by positivity) (sq_nonneg _))
    have hW_tau_nn : 0 ≤ W τ := (show (0 : ℝ) ≤ κ₀ * τ / 12 by positivity).trans
      (hW_0_ge.trans (hW_mono le_rfl hτ_pos.le))
    have hbound : ((κ₀ / 4) * δ) * ∫ r in τ..(b m), ‖g_diff r‖ ≤ 1 + κ₀ * τ / 2 := by
      have hnorm_eq : ∀ r : ℝ, ‖g_diff r‖ = g_diff r := fun r ↦ Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hnorm_eq]
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ r in τ..(b m), ((κ₀ / 4) * δ) * g_diff r
          ≤ ∫ r in τ..(b m), (κ₀ / 4) * g_diff r * w r := hint_mono
        _ = W (b m) - W τ := hftc
        _ ≤ 1 + κ₀ * τ / 2 := by linarith [hW_le_top (b m) (by linarith)]
    exact (le_div_iff₀' (mul_pos (by positivity) hδ_pos)).mpr hbound
  have hg_uc : UniformContinuousOn g_diff (Set.Ici τ) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (8 * (3 + κ₀) + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
    have hdiff_le : ∀ a b : ℝ, τ ≤ a → a ≤ b → |g_diff b - g_diff a| ≤ 8 * (3 + κ₀) * (b - a) :=
      fun a b ha hab ↦ by
        have hxa : ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖ ≤ 2 :=
          (norm_sub_le (ce4X κ₀ τ a 0) (ce4X κ₀ τ (a - τ) 1)).trans (by
            rw [hx_norm a (by linarith) 0, hx_norm (a - τ) (by linarith) 1]; norm_num)
        have hxb : ‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ ≤ 2 :=
          (norm_sub_le (ce4X κ₀ τ b 0) (ce4X κ₀ τ (b - τ) 1)).trans (by
            rw [hx_norm b (by linarith) 0, hx_norm (b - τ) (by linarith) 1]; norm_num)
        have hlip_pair :
            |‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ - ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖| ≤
              2 * (b - a) * (3 + κ₀) := by
          calc |‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ - ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖|
              ≤ ‖(ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1) -
                  (ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(ce4X κ₀ τ b 0 - ce4X κ₀ τ a 0) -
                  (ce4X κ₀ τ (b - τ) 1 - ce4X κ₀ τ (a - τ) 1)‖ := by congr 1; abel
            _ ≤ ‖ce4X κ₀ τ b 0 - ce4X κ₀ τ a 0‖ +
                  ‖ce4X κ₀ τ (b - τ) 1 - ce4X κ₀ τ (a - τ) 1‖ := norm_sub_le _ _
            _ ≤ (b - a) * (3 + κ₀) + ((b - τ) - (a - τ)) * (3 + κ₀) :=
                add_le_add (hx_lip a b (by linarith) hab 0)
                  (hx_lip (a - τ) (b - τ) (by linarith) (by linarith) 1)
            _ = 2 * (b - a) * (3 + κ₀) := by ring
        have hsq_id : |g_diff b - g_diff a| =
            (‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ +
              ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖) *
            |‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ -
              ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖| := by
          dsimp [g_diff]
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hsq_id]
        calc (‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ +
              ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖) *
            |‖ce4X κ₀ τ b 0 - ce4X κ₀ τ (b - τ) 1‖ -
              ‖ce4X κ₀ τ a 0 - ce4X κ₀ τ (a - τ) 1‖|
            ≤ 4 * (2 * (b - a) * (3 + κ₀)) :=
              mul_le_mul (by linarith) hlip_pair (abs_nonneg _) (by norm_num)
          _ = 8 * (3 + κ₀) * (b - a) := by ring
    have hdist_le : dist (g_diff y) (g_diff x) ≤ 8 * (3 + κ₀) * dist x y := by
      rcases le_total x y with hle | hle
      · rw [Real.dist_eq, dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hdiff_le x y hx hle
      · rw [dist_comm (g_diff y), Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hdiff_le y x hy hle
    have hmul_lt : 8 * (3 + κ₀) * dist x y < ε := by
      have h1 : dist x y < ε / (8 * (3 + κ₀) + 1) := hxy
      calc 8 * (3 + κ₀) * dist x y
          ≤ (8 * (3 + κ₀) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
        _ < (8 * (3 + κ₀) + 1) * (ε / (8 * (3 + κ₀) + 1)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε := by field_simp
    rw [dist_comm]
    exact hdist_le.trans_lt hmul_lt
  have hg_tend : Tendsto g_diff atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hg_int hg_uc
  have hnorm_tend : Tendsto (fun t ↦ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hg_tend
    simpa [g_diff, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hdiam_bound : ∀ t ≥ τ,
      ensembleDiam hN2 (ce4Z κ₀ τ t) ≤ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ + τ * (3 + κ₀) :=
    fun t ht ↦ by
      have h01 : ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1‖ ≤
          ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ + τ * (3 + κ₀) := by
        have hstep : ‖ce4X κ₀ τ (t - τ) 1 - ce4X κ₀ τ t 1‖ ≤ τ * (3 + κ₀) := by
          rw [norm_sub_rev]
          exact (hx_lip (t - τ) t (by linarith) (by linarith) 1).trans_eq (by ring)
        calc ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ t 1‖
            = ‖(ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1) +
                (ce4X κ₀ τ (t - τ) 1 - ce4X κ₀ τ t 1)‖ := by congr 1; abel
          _ ≤ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ +
                ‖ce4X κ₀ τ (t - τ) 1 - ce4X κ₀ τ t 1‖ := norm_add_le _ _
          _ ≤ _ := add_le_add le_rfl hstep
      refine ensembleDiam_le hN2 fun i j ↦ ?_
      rw [← hx_realToHS t (by linarith) i, ← hx_realToHS t (by linarith) j,
        ← realToHS.map_sub, realToHS.norm_map]
      fin_cases i <;> fin_cases j
      · simpa using add_nonneg (norm_nonneg _) (mul_nonneg hτ_pos.le (by positivity))
      · exact h01
      · rw [norm_sub_rev]; exact h01
      · simpa using add_nonneg (norm_nonneg _) (mul_nonneg hτ_pos.le (by positivity))
  have hdef_le_diam : ∀ t ≥ τ,
      ensemblePairDeficit hN2 (ce4Z κ₀ τ) t ≤ ensembleDiam hN2 (ce4Z κ₀ τ t) := fun t ht ↦ by
    refine ensemblePairDeficit_le hN2 fun i j ↦ ?_
    have hni : ‖ce4Z κ₀ τ t i‖ = 1 := by
      rw [← hx_realToHS t (by linarith) i, realToHS.norm_map]; exact hx_norm t (by linarith) i
    have hid : pairDeficit (ce4Z κ₀ τ) i j t =
        inner ℂ (ce4Z κ₀ τ t i) (ce4Z κ₀ τ t i - ce4Z κ₀ τ t j) := by
      rw [pairDeficit_def, inner_sub_right, inner_self_eq_norm_sq_to_K, hni]
      norm_num
    rw [hid]
    calc ‖inner ℂ (ce4Z κ₀ τ t i) (ce4Z κ₀ τ t i - ce4Z κ₀ τ t j)‖
        ≤ ‖ce4Z κ₀ τ t i‖ * ‖ce4Z κ₀ τ t i - ce4Z κ₀ τ t j‖ := norm_inner_le_norm _ _
      _ = ‖ce4Z κ₀ τ t i - ce4Z κ₀ τ t j‖ := by rw [hni, one_mul]
      _ ≤ ensembleDiam hN2 (ce4Z κ₀ τ t) := norm_sub_le_ensembleDiam hN2 _ i j
  have hrhs_tend : Tendsto
      (fun t ↦ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ + τ * (3 + κ₀)) atTop (𝓝 (τ * (3 + κ₀))) := by
    simpa using hnorm_tend.add tendsto_const_nhds
  have hdiam_sup_le : limsup (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) atTop ≤ τ * (3 + κ₀) := by
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop
        (eventually_atTop.mpr ⟨0, fun t _ ↦ ensembleDiam_nonneg hN2 _⟩)
    have hbdd_rhs : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ + τ * (3 + κ₀)) :=
      hrhs_tend.isBoundedUnder_le
    calc limsup (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) atTop
        ≤ limsup (fun t ↦ ‖ce4X κ₀ τ t 0 - ce4X κ₀ τ (t - τ) 1‖ + τ * (3 + κ₀)) atTop :=
          Filter.limsup_le_limsup (eventually_atTop.mpr ⟨τ, hdiam_bound⟩) hcobdd hbdd_rhs
      _ = τ * (3 + κ₀) := hrhs_tend.limsup_eq
  have hdef_sup_le : limsup (fun t ↦ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t) atTop ≤
      τ * (3 + κ₀) := by
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun t ↦ ensemblePairDeficit hN2 (ce4Z κ₀ τ) t) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop
        (eventually_atTop.mpr ⟨0, fun t _ ↦ ensemblePairDeficit_nonneg hN2 _ t⟩)
    have hunit : ∀ t ≥ (0 : ℝ), ∀ j : Fin 2, ‖ce4Z κ₀ τ t j‖ = 1 := fun t ht j ↦ by
      rw [← hx_realToHS t (by linarith) j, realToHS.norm_map]; exact hx_norm t (by linarith) j
    have hbdd_diam : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ ensembleDiam hN2 (ce4Z κ₀ τ t)) :=
      ⟨2, Filter.eventually_map.mpr (eventually_atTop.mpr ⟨0, fun t ht ↦
        ensembleDiam_le hN2 fun i j ↦
          (norm_sub_le _ _).trans (by rw [hunit t ht i, hunit t ht j]; norm_num)⟩)⟩
    exact (Filter.limsup_le_limsup (eventually_atTop.mpr ⟨τ, hdef_le_diam⟩) hcobdd
      hbdd_diam).trans hdiam_sup_le
  exact ⟨hdiam_sup_le, hdef_sup_le⟩

/-! ### 3. Main Counterexample for `Theorem T4.2` Inner Limit `lim_{τ → 0⁺}` -/

/-- Genuine-carrier family on `HS 3` with `N = 2` particles satisfying every hypothesis of
`Theorem T4.2` (`general_practicalPairDeficit` / `general_practicalAggregation`, with symmetric
positive weights `a ≡ 1`, distinct skew-Hermitian free-flow matrices `Ω 0 ≠ Ω 1`, `κ₁ = 0`, initial
anchor `z0` with `ensemblePairDeficit = 0 < 1`, and continuous unit-sphere initial histories
`φ κ₀ τ` on `[-τ, 0]` with `φ κ₀ τ 0 = z0`) such that for every `κ₀ ≥ 8`, neither
`τ ↦ limsup_{t → ∞} ensemblePairDeficit hN2 (z κ₀ τ) t` nor
`τ ↦ limsup_{t → ∞} ensembleDiam hN2 (z κ₀ τ t)` converges as `τ → 0⁺`. Thus the inner limit
in `Theorem T4.2` requires `limsup_{τ → 0⁺}` (as in `general_practicalPairDeficit` and
`general_practicalAggregation`) rather than an ordinary limit `lim_{τ → 0⁺}`. -/
theorem general_practical_inner_limit_counterexample :
    ∃ (a : Fin 2 → Fin 2 → ℝ) (Ω : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
      (z0 : Ensemble 3 2) (φ z : ℝ → ℝ → ℝ → Ensemble 3 2),
      (∀ i j : Fin 2, 0 ≤ a i j) ∧
      (∀ i j : Fin 2, 0 < ∑ k : Fin 2, (a i k + a j k)) ∧
      (∀ j : Fin 2, Ω j ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ)) ∧
      Ω 0 ≠ Ω 1 ∧
      (∀ j : Fin 2, ‖z0 j‖ = 1) ∧
      (∀ i j : Fin 2,
        ensemblePairDeficit (by decide : 0 < 2) (fun _ ↦ z0) 0 <
          1 - (2 * ∑ k : Fin 2, |a i k - a j k|) / (∑ k : Fin 2, (a i k + a j k))) ∧
      (∀ κ₀ τ : ℝ, Continuous (φ κ₀ τ)) ∧
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        φ κ₀ τ 0 = z0 ∧
        (∀ j : Fin 2, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
        IsGlobalLHSSol κ₀ 0 a Ω (φ κ₀ τ) τ (z κ₀ τ)) ∧
      (∀ κ₀ : ℝ, 8 ≤ κ₀ →
        (¬ ∃ l : ℝ, Tendsto
            (fun τ ↦ limsup
              (fun t ↦ ensemblePairDeficit (by decide : 0 < 2) (z κ₀ τ) t) atTop)
            (𝓝[>] 0) (𝓝 l)) ∧
        (¬ ∃ l : ℝ, Tendsto
            (fun τ ↦ limsup (fun t ↦ ensembleDiam (by decide : 0 < 2) (z κ₀ τ t)) atTop)
            (𝓝[>] 0) (𝓝 l))) := by
  refine ⟨fun _ _ ↦ 1, ce4Omega, ce4Z0, ce4Phi, ce4Z,
    fun _ _ ↦ zero_le_one, fun _ _ ↦ by norm_num, ce4Omega_mem_skewAdjoint, ce4Omega_ne,
    ce4Z0_norm, fun i j ↦ ?_, ce4Phi_continuous, fun κ₀ τ hκ₀ hτ ↦
      ⟨ce4Phi_zero κ₀ τ, fun j t _ ↦ ce4Phi_norm κ₀ τ t j, ce4Z_sol hκ₀ hτ⟩,
    fun κ₀ hκ₀ ↦ ?_⟩
  · have hdef0 : ensemblePairDeficit hN2 (fun _ ↦ ce4Z0) 0 = 0 := by
      refine le_antisymm (ensemblePairDeficit_le hN2 fun r s ↦ ?_)
        (ensemblePairDeficit_nonneg hN2 _ 0)
      rw [pairDeficit_def]
      have hinner : inner ℂ (ce4Z0 r) (ce4Z0 s) = 1 := by
        dsimp [ce4Z0]
        rw [inner_self_eq_norm_sq_to_K, realToHS.norm_map,
          show ‖ce4Z0Real‖ = 1 by
            simpa [ce4Z0] using (by rw [← realToHS.norm_map]; exact ce4Z0_norm 0)]
        norm_num
      rw [hinner, sub_self, norm_zero]
    rw [hdef0]
    norm_num
  · let u_seq : ℕ → ℝ := fun n ↦ 1 / ((2 : ℝ) * n + 1)
    let v_seq : ℕ → ℝ := fun n ↦ 1 / ((2 : ℝ) * n + 2)
    have hu_nhds : Tendsto u_seq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (by positivity)).atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by dsimp [u_seq]; positivity)⟩
    have hv_nhds : Tendsto v_seq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (by positivity)).atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by dsimp [v_seq]; positivity)⟩
    have hu_small : ∀ᶠ n : ℕ in atTop, u_seq n ≤ 1 / (16 * κ₀ ^ 2) :=
      (tendsto_nhdsWithin_iff.mp hu_nhds).1.eventually (Iic_mem_nhds (by positivity))
    have hv_zero : Tendsto (fun n : ℕ ↦ v_seq n * (3 + κ₀)) atTop (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_iff.mp hv_nhds).1.mul_const (3 + κ₀)
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl⟩
      have hlo : 1 / (8 * κ₀ ^ 2) ≤ l := by
        refine ge_of_tendsto (hl.comp hu_nhds) ?_
        filter_upwards [hu_small] with n hn
        exact (ce4_odd_subseq_lower hκ₀ n hn).2
      have hhi : l ≤ 0 := by
        refine le_of_tendsto_of_tendsto (hl.comp hv_nhds) hv_zero ?_
        filter_upwards with n
        exact (ce4_even_subseq_upper hκ₀ n).2
      have hpos : (0 : ℝ) < 1 / (8 * κ₀ ^ 2) := by positivity
      linarith
    · rintro ⟨l, hl⟩
      have hlo : 1 / (2 * κ₀) ≤ l := by
        refine ge_of_tendsto (hl.comp hu_nhds) ?_
        filter_upwards [hu_small] with n hn
        exact (ce4_odd_subseq_lower hκ₀ n hn).1
      have hhi : l ≤ 0 := by
        refine le_of_tendsto_of_tendsto (hl.comp hv_nhds) hv_zero ?_
        filter_upwards with n
        exact (ce4_even_subseq_upper hκ₀ n).1
      have hpos : (0 : ℝ) < 1 / (2 * κ₀) := by positivity
      linarith

end Papers.arxiv_2101_03451
