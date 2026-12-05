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

public import Papers.arxiv_2103_05453.ShapleyFoundations
public import Papers.arxiv_2103_05453.SABRGreeksAndIto
public import Papers.arxiv_2103_05453.SABRStochasticCalculus
public import Papers.arxiv_2103_05453.DerivativesAttribution
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Multifactor Derivatives P&L Attribution

Formalizes Section 4.2 of Hagan, Lesniewski, Skoufis, and Woodward (2021),
*Portfolio risk allocation through Shapley value* (`arXiv:2103.05453v1`), under standard Lean
axioms:

1. Correlated `n`-factor Brownian motions and `IsMultiLocalItoProcess` diffusion brackets on
   `MultiWienerSpace (Fin m)` (`multifactorBrownian`, `multifactor_itoCovariation`), together with
   portfolio valuation gradient `Δ_i = ∇_i V` (`factorDelta`) and the generalized Bartlett
   directional scenario derivative (`hasDerivAt_corrAdjustedScenario`).
2. `L²` residual orthogonality (`covariance_orthResidualMove_self_eq_zero`), conditioning
   invariance (`corrAdjusted_decomposition_eq`), and specialization to Section 4.1 SABR Bartlett
   Greeks (`corrAdjustedSensitivity_fin2_eq_bartlett`).
3. Hessian-weighted quadratic Itô drift (`multifactorHessianDrift`, `multifactorHessianCov`),
   counterexamples to the omitted Hessian `∇²V` in `main.tex:638, 648, 654`, equal-share collapse of
   the literal `main.tex:644, 648` attribution, and repaired symmetric cross-conditioning
   attribution (`repairedFactorMartingalePnL`, `repairedFactorShapleyPnL`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory GameTheory.Coalition TauCeti TauCeti.Probability
open scoped BigOperators NNReal

namespace Papers.arxiv_2103_05453

/-! ### 1. Multifactor correlated Brownian motions, SDE brackets, and portfolio gradients -/

/-- Correlated `n`-factor Brownian motion `W_{t,j} = ∑_l A_{j,l} W^{(l)}_t` on
`MultiWienerSpace (Fin m)` for factor loading matrix `A : Fin n → Fin m → ℝ`. -/
def multifactorBrownian {n m : ℕ} (A : Fin n → Fin m → ℝ) (j : Fin n)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin m)) : ℝ :=
  ∑ l : Fin m, A j l * multiWienerCoord l t ω
theorem multifactorBrownian_def {n m : ℕ} (A : Fin n → Fin m → ℝ) (j : Fin n)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin m)) :
    multifactorBrownian A j t ω = ∑ l : Fin m, A j l * multiWienerCoord l t ω := by
  simp only [multifactorBrownian]

private lemma memLp_multiWienerCoord_gen {m : ℕ} (l : Fin m) (t : ℝ≥0) :
    MemLp (multiWienerCoord l t) 2 (multiWienerMeasure (Fin m)) := by
  convert memLp_sub_multiWienerCoord (κ := Fin m) l (zero_le : (0 : ℝ≥0) ≤ t) (2 : ℝ≥0) using 1
  · ext ω; simp
  · norm_num

private lemma variance_multiWienerCoord_gen {m : ℕ} (l : Fin m) (t : ℝ≥0) :
    Var[multiWienerCoord l t; multiWienerMeasure (Fin m)] = (t : ℝ) := by
  have hlaw : HasLaw (multiWienerCoord l t) (gaussianReal 0 t) (multiWienerMeasure (Fin m)) := by
    simpa only [tsub_zero, show multiWienerCoord l t - multiWienerCoord l 0 = multiWienerCoord l t
      by ext ω; simp] using hasLaw_sub_multiWienerCoord (κ := Fin m) l (zero_le : (0 : ℝ≥0) ≤ t)
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq, variance_id_gaussianReal]

private lemma covariance_multiWienerCoord_gen {m : ℕ} (l₁ l₂ : Fin m) (t : ℝ≥0) :
    cov[multiWienerCoord l₁ t, multiWienerCoord l₂ t; multiWienerMeasure (Fin m)] =
      if l₁ = l₂ then (t : ℝ) else 0 := by
  by_cases h : l₁ = l₂
  · subst h
    simp only [↓reduceIte, covariance_self (memLp_multiWienerCoord_gen l₁ t).aemeasurable,
      variance_multiWienerCoord_gen]
  · simp only [h, ↓reduceIte]
    have hi : multiWienerCoord l₁ t ⟂ᵢ[multiWienerMeasure (Fin m)] multiWienerCoord l₂ t := by
      simpa only [multiWienerCoord_zero, sub_zero] using
        (iIndepFun_sub_multiWienerCoord (κ := Fin m) (s := 0) (t := t)).indepFun h
    exact hi.covariance_eq_zero (memLp_multiWienerCoord_gen l₁ t) (memLp_multiWienerCoord_gen l₂ t)

/-- Each `multifactorBrownian A j` is an `IsMultiLocalItoProcess` on `MultiWienerSpace (Fin m)`
with initial value `0`, drift `0`, and diffusion `l ↦ A j l`. -/
theorem isMultiLocalItoProcess_multifactorBrownian {n m : ℕ} (A : Fin n → Fin m → ℝ) (j : Fin n) :
    IsMultiLocalItoProcess (multifactorBrownian A j) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun l _ _ ↦ A j l) := by
  have hsum : ∀ s : Finset (Fin m),
      IsMultiLocalItoProcess (fun t ω ↦ ∑ l ∈ s, A j l * multiWienerCoord l t ω)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun l _ _ ↦ if l ∈ s then A j l else 0) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte] using
        IsMultiLocalItoProcess.const (κ := Fin m) (ξ := fun _ ↦ (0 : ℝ)) stronglyMeasurable_const
    | insert a s' ha ih =>
      have ha_proc := (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin m) a).smul (A j a)
      have hadd := ha_proc.add ih
      have hpred : IsStronglyPredictable (multiWienerFiltration (Fin m))
          (fun t ω ↦ ∑ l ∈ insert a s', A j l * multiWienerCoord l t ω) := by
        have heq : (fun t ω ↦ ∑ l ∈ insert a s', A j l * multiWienerCoord l t ω) =
            (fun t ω ↦ A j a * multiWienerCoord a t ω) +
              (fun t ω ↦ ∑ l ∈ s', A j l * multiWienerCoord l t ω) := by
          ext t ω; simp only [Pi.add_apply, Finset.sum_insert ha]
        rw [heq]; exact hadd.isStronglyPredictable_X
      refine hadd.congr_ae hpred stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
        (.of_forall fun ω t ↦ ?_) (.of_forall fun _ ↦ by simp)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
        (fun l _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ ?_)
      · simp only [Pi.add_apply, Finset.sum_insert ha]
      · by_cases hla : l = a <;> by_cases hls : l ∈ s' <;>
          simp [Finset.mem_insert, hla, hls, ha]
  have hfin := hsum Finset.univ
  have heq : (fun t ω ↦ ∑ l : Fin m, A j l * multiWienerCoord l t ω) =
      multifactorBrownian A j := by ext t ω; simp [multifactorBrownian_def]
  rw [← heq]
  simpa only [Finset.mem_univ, ↓reduceIte] using hfin

/-- Instantaneous covariance `cov[W_{t,j}, W_{t,k}] = ρ_{j,k} t` when
`∑ l, A_{j,l} A_{k,l} = ρ_{j,k}`. -/
theorem covariance_multifactorBrownian {n m : ℕ} (A : Fin n → Fin m → ℝ) (ρ : Fin n → Fin n → ℝ)
    (hA : ∀ j k, ∑ l : Fin m, A j l * A k l = ρ j k) (j k : Fin n) (t : ℝ≥0) :
    cov[multifactorBrownian A j t, multifactorBrownian A k t; multiWienerMeasure (Fin m)] =
      ρ j k * (t : ℝ) := by
  have hm (r : Fin n) (l : Fin m) :
      MemLp (fun ω ↦ A r l * multiWienerCoord l t ω) 2 (multiWienerMeasure (Fin m)) :=
    (memLp_multiWienerCoord_gen l t).const_mul (A r l)
  have hsum_eq (r : Fin n) : multifactorBrownian A r t =
      ∑ l : Fin m, (fun ω ↦ A r l * multiWienerCoord l t ω) := by
    ext ω; simp [multifactorBrownian_def, Finset.sum_apply]
  rw [hsum_eq j, hsum_eq k,
    covariance_sum_left (hm j) (memLp_finsetSum' Finset.univ fun l _ ↦ hm k l)]
  simp_rw [covariance_sum_right (hm k) (hm j _), covariance_const_mul_left,
    covariance_const_mul_right, covariance_multiWienerCoord_gen]
  have hdiag : ∀ l₁ : Fin m,
      ∑ l₂ : Fin m, A j l₁ * (A k l₂ * if l₁ = l₂ then (t : ℝ) else 0) =
        A j l₁ * A k l₁ * (t : ℝ) := fun l₁ ↦ by
    rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ by simp [hne.symm]) (by simp)]
    simp only [↓reduceIte]; ring
  simp_rw [hdiag]; rw [← Finset.sum_mul, hA j k]

/-- Multifactor diffusion coefficient `(l, t, ω) ↦ D_j(t, ω) * A_{j,l}` for
`dX_{t,j} = D_j dW_{t,j}`. -/
def multifactorDiff {n m : ℕ} (A : Fin n → Fin m → ℝ)
    (D : Fin n → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ)
    (j : Fin n) (l : Fin m) (t : ℝ≥0) (ω : MultiWienerSpace (Fin m)) : ℝ :=
  D j t ω * A j l
theorem multifactorDiff_def {n m : ℕ} (A : Fin n → Fin m → ℝ)
    (D : Fin n → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ)
    (j : Fin n) (l : Fin m) (t : ℝ≥0) (ω : MultiWienerSpace (Fin m)) :
    multifactorDiff A D j l t ω = D j t ω * A j l := by simp only [multifactorDiff]

/-- Exact multifactor quadratic covariation `⟨X_j, X_k⟩_t = ∫₀ᵗ ρ_{j,k} D_j(s) D_k(s) ds`. -/
theorem multifactor_itoCovariation {n m : ℕ} (A : Fin n → Fin m → ℝ) (ρ : Fin n → Fin n → ℝ)
    (hA : ∀ j k, ∑ l : Fin m, A j l * A k l = ρ j k)
    (D : Fin n → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ)
    (j k : Fin n) (t : ℝ≥0) (ω : MultiWienerSpace (Fin m))
    (hD_mul : ∀ j k, IntegrableOn (fun s ↦ D j s ω * D k s ω) (Set.Ioc 0 t) nnvolume) :
    ∑ l : Fin m, itoCovariation (multifactorDiff A D j l) (multifactorDiff A D k l) t ω =
      ∫ s in Set.Ioc 0 t, ρ j k * D j s ω * D k s ω ∂nnvolume := by
  simp_rw [itoCovariation_apply, multifactorDiff_def]
  have hint_l (l : Fin m) :
      IntegrableOn (fun s ↦ (D j s ω * A j l) * (D k s ω * A k l)) (Set.Ioc 0 t) nnvolume :=
    ((hD_mul j k).const_mul (A j l * A k l)).congr
      (Filter.Eventually.of_forall fun s ↦ by ring)
  rw [← integral_finsetSum _ fun l _ ↦ hint_l l]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hsum : ∑ l : Fin m, (D j s ω * A j l) * (D k s ω * A k l) =
      (∑ l : Fin m, A j l * A k l) * D j s ω * D k s ω := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, hA j k]

/-- Non-vacuous 2-factor witness instantiating `multifactorBrownian` as correlated
`IsMultiLocalItoProcess` processes with covariance `ρ t`. -/
theorem finTwo_multifactor_sde_witness {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ≥0) :
    let A : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![ρ₀, Real.sqrt (1 - ρ₀ ^ 2)]]
    IsMultiLocalItoProcess (multifactorBrownian A 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun l _ _ ↦ A 0 l) ∧
      IsMultiLocalItoProcess (multifactorBrownian A 1) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun l _ _ ↦ A 1 l) ∧
      cov[multifactorBrownian A 0 t, multifactorBrownian A 1 t; multiWienerMeasure (Fin 2)] =
        ρ₀ * (t : ℝ) := by
  intro A
  let ρ : Fin 2 → Fin 2 → ℝ := ![![1, ρ₀], ![ρ₀, 1]]
  have hsq : Real.sqrt (1 - ρ₀ ^ 2) ^ 2 = 1 - ρ₀ ^ 2 := Real.sq_sqrt (by nlinarith [hρ₀.1, hρ₀.2])
  have hA : ∀ j k : Fin 2, ∑ l : Fin 2, A j l * A k l = ρ j k := fun j k ↦ by
    fin_cases j <;> fin_cases k
    all_goals
      simp only [A, ρ, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hsq]
  refine ⟨isMultiLocalItoProcess_multifactorBrownian A 0,
    isMultiLocalItoProcess_multifactorBrownian A 1, ?_⟩
  simpa [ρ] using covariance_multifactorBrownian A ρ hA 0 1 t

/-- Partial sensitivity `Δ_i = ∇_i V = ∂V/∂x_i` (`main.tex:615`) of portfolio valuation
`V t x`. -/
def factorDelta {n : ℕ} (V : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv (fun u ↦ V t (Function.update x i u)) (x i)
theorem factorDelta_def {n : ℕ} (V : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    factorDelta V t x i = deriv (fun u ↦ V t (Function.update x i u)) (x i) := by
  simp only [factorDelta]

/-- `factorDelta V t x i` equals the Fréchet directional derivative `L (Pi.single i 1)` when
`HasFDerivAt (V t) L x`. -/
theorem factorDelta_eq_fderiv {n : ℕ} {V : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {x : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] ℝ} (hV : HasFDerivAt (V t) L x) (i : Fin n) :
    factorDelta V t x i = L (Pi.single i (1 : ℝ)) := by
  have hV' : HasFDerivAt (V t) L (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hV
  have hcomp : HasDerivAt (fun u : ℝ ↦ V t (Function.update x i u)) (L (Pi.single i (1 : ℝ)))
      (x i) :=
    hV'.comp_hasDerivAt (x i)
      (hasDerivAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa only [Function.update_self, Pi.single_eq_same, id_eq, one_mul] using
            (hasDerivAt_id (x j)).const_mul (1 : ℝ)
        · simpa only [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
            hasDerivAt_const (x i) (x j))
  rw [factorDelta_def]; exact hcomp.deriv

/-! ### 2. `L²` residual orthogonality and `corrAdjustedSensitivity` -/

/-- Orthogonal residual move `dX^⊥_{i,j} = dX_j - ρ_{j,i} (D_j / D_i) dX_i`. -/
def orthResidualMove {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D dX : Fin n → ℝ) (i j : Fin n) : ℝ :=
  dX j - ρ j i * (D j / D i) * dX i
theorem orthResidualMove_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D dX : Fin n → ℝ) (i j : Fin n) :
    orthResidualMove ρ D dX i j = dX j - ρ j i * (D j / D i) * dX i := by
  simp only [orthResidualMove]

/-- Probabilistic orthogonality of `orthResidualMove` under `pearsonCorr`: for any `L²` factor
vector `dX` with `0 < Var[dX_i; μ]`, the residual `dX^⊥_{i,j}` has zero covariance with `dX_i`. -/
theorem covariance_orthResidualMove_self_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (dX : Fin n → Ω → ℝ) (hdX : ∀ k, MemLp (dX k) 2 μ)
    {i : Fin n} (hVar : 0 < Var[dX i; μ]) (j : Fin n) :
    let D : Fin n → ℝ := fun k ↦ √Var[dX k; μ]
    let ρ : Fin n → Fin n → ℝ := fun a b ↦ ProbabilityTheory.pearsonCorr (dX a) (dX b) μ
    cov[dX i, fun ω ↦ orthResidualMove ρ D (fun k ↦ dX k ω) i j; μ] = 0 := by
  intro D ρ; set c : ℝ := ρ j i * (D j / D i)
  have hfun : (fun ω ↦ orthResidualMove ρ D (fun k ↦ dX k ω) i j) =
      dX j - (fun ω ↦ c * dX i ω) := by ext ω; simp only [orthResidualMove_def, Pi.sub_apply, c]
  rw [hfun, covariance_sub_right (hdX i) (hdX j) ((hdX i).const_mul c),
    covariance_const_mul_right, covariance_self (hdX i).aemeasurable]
  by_cases hVj : Var[dX j; μ] = 0
  · have hle := abs_covariance_le_sqrt_variance_mul (hdX i) (hdX j)
    rw [hVj, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at hle; simp [c, D, hVj, hle]
  · have hVj_pos : 0 < Var[dX j; μ] := (variance_nonneg (dX j) μ).lt_of_ne' hVj
    have hc_eq : c = cov[dX j, dX i; μ] / Var[dX i; μ] := by
      dsimp only [c, ρ, D]; rw [ProbabilityTheory.pearsonCorr_def]
      field_simp [(Real.sqrt_pos.mpr hVar).ne', (Real.sqrt_pos.mpr hVj_pos).ne']
      rw [Real.sq_sqrt hVar.le]
    rw [hc_eq, div_mul_cancel₀ _ hVar.ne', covariance_comm, sub_self]

/-- Correlation-adjusted sensitivity `𝔇_i = Δ_i + ∑_{j ≠ i} ρ_{i,j} (D_j / D_i) Δ_j`. -/
def corrAdjustedSensitivity {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  Δ i + ∑ j ∈ Finset.univ.erase i, ρ i j * (D j / D i) * Δ j
theorem corrAdjustedSensitivity_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ : Fin n → ℝ)
    (i : Fin n) : corrAdjustedSensitivity ρ D Δ i =
      Δ i + ∑ j ∈ Finset.univ.erase i, ρ i j * (D j / D i) * Δ j := by
  simp only [corrAdjustedSensitivity]

/-- Generalized Bartlett directional scenario derivative (`main.tex:620–634`): moving `x_i → x'`
with induced factor shifts `x_j → x_j + ρ_{j,i} (D_j / D_i) (x' - x_i)` has derivative
`corrAdjustedSensitivity ρ D (factorDelta V t x) i` when `D_i ≠ 0` and `ρ` is symmetric. -/
theorem hasDerivAt_corrAdjustedScenario {n : ℕ} {V : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {x : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] ℝ} (hV : HasFDerivAt (V t) L x)
    (ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (i : Fin n)
    (hρ : ∀ j, ρ i j = ρ j i) (hDi : D i ≠ 0) :
    HasDerivAt
      (fun x' : ℝ ↦ V t fun j ↦ if j = i then x' else x j + ρ j i * (D j / D i) * (x' - x i))
      (corrAdjustedSensitivity ρ D (factorDelta V t x) i) (x i) := by
  let v : Fin n → ℝ := fun j ↦ if j = i then 1 else ρ j i * (D j / D i)
  have hx_eq : (fun j ↦ if j = i then x i else x j + ρ j i * (D j / D i) * (x i - x i)) = x := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hV' : HasFDerivAt (V t) L
      (fun j ↦ if j = i then x i else x j + ρ j i * (D j / D i) * (x i - x i)) := by
    rw [hx_eq]; exact hV
  have hcomp : HasDerivAt
      (fun x' : ℝ ↦ V t fun j ↦ if j = i then x' else x j + ρ j i * (D j / D i) * (x' - x i))
      (L v) (x i) :=
    hV'.comp_hasDerivAt (x i)
      (hasDerivAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa only [v, ↓reduceIte, id_eq, one_mul] using (hasDerivAt_id (x j)).const_mul (1 : ℝ)
        · simpa only [v, hj, ↓reduceIte, sub_zero, mul_one, id_eq] using
            (((hasDerivAt_id (x i)).sub_const (x i)).const_mul (ρ j i * (D j / D i))).const_add
              (x j))
  have hv_sum : v = Pi.single i (1 : ℝ) +
      ∑ j ∈ Finset.univ.erase i, (ρ j i * (D j / D i)) • Pi.single j (1 : ℝ) := by
    ext k; simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, Pi.single_eq_same]
      rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm], add_zero]
    · simp only [hki, ↓reduceIte, Pi.single_eq_of_ne hki, zero_add]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
        (fun hk ↦ absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk),
        Pi.single_eq_same, mul_one]
  refine hcomp.congr_deriv ?_
  rw [hv_sum, map_add, map_sum]; simp_rw [map_smul, smul_eq_mul, ← factorDelta_eq_fderiv hV]
  rw [corrAdjustedSensitivity_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ρ j i * (D j / D i) * factorDelta V t x j
      = ρ i j * (D j * factorDelta V t x j) / D i := by rw [hρ j]; ring
    _ = ρ i j * (D j / D i) * factorDelta V t x j := by field_simp [hDi]

/-- Full-sum representation `𝔇_i = ∑_j ρ_{i,j} (D_j / D_i) Δ_j` when `ρ_{i,i} = 1`, `D_i ≠ 0`. -/
theorem corrAdjustedSensitivity_eq_sum_univ {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ : Fin n → ℝ)
    (i : Fin n) (hρ : ρ i i = 1) (hDi : D i ≠ 0) :
    corrAdjustedSensitivity ρ D Δ i = ∑ j : Fin n, ρ i j * (D j / D i) * Δ j := by
  rw [corrAdjustedSensitivity_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hρ,
    div_self hDi]; ring

/-- Conditioning invariance `𝔇_i dX_i + ∑_{j ≠ i} Δ_j dX^⊥_{i,j} = ∑_j Δ_j dX_j` for
symmetric `ρ` and `D_i ≠ 0`. -/
theorem corrAdjusted_decomposition_eq {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX : Fin n → ℝ)
    (i : Fin n) (hρ : ∀ j, ρ i j = ρ j i) (hDi : D i ≠ 0) :
    corrAdjustedSensitivity ρ D Δ i * dX i +
        ∑ j ∈ Finset.univ.erase i, Δ j * orthResidualMove ρ D dX i j =
      ∑ j : Fin n, Δ j * dX j := by
  rw [corrAdjustedSensitivity_def, add_mul, Finset.sum_mul]
  simp_rw [orthResidualMove_def, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcancel : ∑ j ∈ Finset.univ.erase i, ρ i j * (D j / D i) * Δ j * dX i =
      ∑ j ∈ Finset.univ.erase i, Δ j * (ρ j i * (D j / D i) * dX i) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hρ j]; field_simp [hDi]
  linarith

/-- Two-factor specialization (`n = 2`): `𝔇_0, 𝔇_1` for `D = (σ C(F), α σ)` and
`ρ_{0,1} = ρ_{1,0} = ρ` recover Bartlett delta `Δ^B` and Bartlett vega `Λ^B` (`σ ≠ 0`,
`C(F) ≠ 0`, `α ≠ 0`). -/
theorem corrAdjustedSensitivity_fin2_eq_bartlett
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ σ α C_F : ℝ) (hσ : σ ≠ 0) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    corrAdjustedSensitivity ![ ![(1 : ℝ), ρ], ![ρ, (1 : ℝ)] ] ![σ * C_F, α * σ]
        ![sabrNaiveDelta dB_dF dB_dσ dσImp_dF, sabrNaiveVega dB_dσ dσImp_dσ] 0 =
        bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F ∧
      corrAdjustedSensitivity ![ ![(1 : ℝ), ρ], ![ρ, (1 : ℝ)] ] ![σ * C_F, α * σ]
          ![sabrNaiveDelta dB_dF dB_dσ dσImp_dF, sabrNaiveVega dB_dσ dσImp_dσ] 1 =
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F := by
  constructor
  · rw [corrAdjustedSensitivity_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton, bartlettDelta_eq_add_sabrNaiveVega]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hσ, hC]
  · rw [corrAdjustedSensitivity_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, bartlettVega_eq_add_sabrNaiveDelta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hσ, hα]

/-! ### 3. Hessian second-order drift, equal-share collapse & repaired attribution -/

/-- Exact Hessian-weighted second-order Itô drift `(1/2) ∑_{j,k} Γ_{j,k} ρ_{j,k} D_j D_k`. -/
def multifactorHessianDrift {n : ℕ} (Γ ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ j : Fin n, ∑ k : Fin n, Γ j k * (ρ j k * D j * D k)
theorem multifactorHessianDrift_def {n : ℕ} (Γ ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) :
    multifactorHessianDrift Γ ρ D =
      (1 / 2) * ∑ j : Fin n, ∑ k : Fin n, Γ j k * (ρ j k * D j * D k) := by
  simp only [multifactorHessianDrift]

/-- Symmetric factor attribution `(1/2) ∑_k Γ_{i,k} ρ_{i,k} D_i D_k` of the Hessian quadratic
Itô drift. -/
def multifactorHessianCov {n : ℕ} (Γ ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / 2) * ∑ k : Fin n, Γ i k * (ρ i k * D i * D k)
theorem multifactorHessianCov_def {n : ℕ} (Γ ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (i : Fin n) :
    multifactorHessianCov Γ ρ D i = (1 / 2) * ∑ k : Fin n, Γ i k * (ρ i k * D i * D k) := by
  simp only [multifactorHessianCov]

/-- Efficiency of the Hessian-weighted second-order attribution:
`∑_i multifactorHessianCov Γ ρ D i = multifactorHessianDrift Γ ρ D`. -/
theorem sum_multifactorHessianCov {n : ℕ} (Γ ρ : Fin n → Fin n → ℝ) (D : Fin n → ℝ) :
    ∑ i : Fin n, multifactorHessianCov Γ ρ D i = multifactorHessianDrift Γ ρ D := by
  simp only [multifactorHessianCov_def, multifactorHessianDrift_def, ← Finset.mul_sum]

/-- Counterexample on `MultiWienerSpace (Fin 2)` showing `main.tex:638, 648, 654` omit the Hessian
`∇²V` weights in `(1/2) var(dX)` and `(1/2) cov(dX_i, dX)`: for the linear portfolio
`V(x₀, x₁) = x₀` driven by standard 2D Brownian motion (`Γ = 0`, `D = ![1, 1]`, `ρ = I_2`), the
true Hessian drift and attribution are `0`, whereas `(1/2) Var[X₀ + X₁] = t ≠ 0` and
`V(W_t)` is **not** an `IsMultiLocalItoProcess` with drift `1`. -/
theorem multifactor_hessian_drift_omission_counterexample :
    let A : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let ρ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let Γ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 0]]
    let D : Fin 2 → ℝ := ![1, 1]
    let X₀ := multifactorBrownian A 0
    let X₁ := multifactorBrownian A 1
    multifactorHessianDrift Γ ρ D = 0 ∧
      multifactorHessianCov Γ ρ D 0 = 0 ∧
      (1 / 2) * Var[fun ω ↦ X₀ 1 ω + X₁ 1 ω; multiWienerMeasure (Fin 2)] = 1 ∧
      (1 / 2) * cov[X₀ 1, fun ω ↦ X₀ 1 ω + X₁ 1 ω; multiWienerMeasure (Fin 2)] = 1 / 2 ∧
      ¬ IsMultiLocalItoProcess X₀ (fun _ ↦ 0) (fun _ _ ↦ 1) (fun l _ _ ↦ A 0 l) := by
  intro A ρ Γ D X₀ X₁
  have hA : ∀ j k : Fin 2, ∑ l : Fin 2, A j l * A k l = ρ j k := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> norm_num [A, ρ]
  have hc00 : cov[X₀ 1, X₀ 1; multiWienerMeasure (Fin 2)] = 1 := by
    simpa [ρ] using covariance_multifactorBrownian A ρ hA 0 0 1
  have hc01 : cov[X₀ 1, X₁ 1; multiWienerMeasure (Fin 2)] = 0 := by
    simpa [ρ] using covariance_multifactorBrownian A ρ hA 0 1 1
  have hc11 : cov[X₁ 1, X₁ 1; multiWienerMeasure (Fin 2)] = 1 := by
    simpa [ρ] using covariance_multifactorBrownian A ρ hA 1 1 1
  have hm0 : MemLp (X₀ 1) 2 (multiWienerMeasure (Fin 2)) := by
    convert memLp_multiWienerCoord_gen (m := 2) 0 1 using 1
    ext ω; simp [X₀, multifactorBrownian_def, A]
  have hm1 : MemLp (X₁ 1) 2 (multiWienerMeasure (Fin 2)) := by
    convert memLp_multiWienerCoord_gen (m := 2) 1 1 using 1
    ext ω; simp [X₁, multifactorBrownian_def, A]
  have hvar : (1 / 2) * Var[fun ω ↦ X₀ 1 ω + X₁ 1 ω; multiWienerMeasure (Fin 2)] = 1 := by
    rw [show (fun ω ↦ X₀ 1 ω + X₁ 1 ω) = X₀ 1 + X₁ 1 from rfl, variance_add hm0 hm1,
      ← covariance_self hm0.aemeasurable, ← covariance_self hm1.aemeasurable,
      hc00, hc01, hc11]; norm_num
  have hcov : (1 / 2) * cov[X₀ 1, fun ω ↦ X₀ 1 ω + X₁ 1 ω; multiWienerMeasure (Fin 2)] = 1 / 2 := by
    rw [show (fun ω ↦ X₀ 1 ω + X₁ 1 ω) = X₀ 1 + X₁ 1 from rfl,
      covariance_add_right hm0 hm0 hm1, hc00, hc01]; norm_num
  have hgood := isMultiLocalItoProcess_multifactorBrownian A 0
  refine ⟨by norm_num [multifactorHessianDrift_def, Γ], by norm_num [multifactorHessianCov_def, Γ],
    hvar, hcov, fun hbad ↦ ?_⟩
  have hae : ∀ᵐ _ ∂(multiWienerMeasure (Fin 2)), (1 : ℝ) = 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    simp only [zero_add, setIntegral_const, integral_zero, smul_eq_mul, Measure.real_def,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, NNReal.coe_one, one_mul] at h1 h2
    linarith
  obtain ⟨_, h10⟩ := hae.exists; exact one_ne_zero h10

/-- Literal `n`-factor Shapley P&L formula
`(1 / n) (𝔇_i dX_i + ∑_{j ≠ i} Δ_j dX^⊥_{i,j}) + (1 / 2) covTerm_i`. -/
def generalFactorShapleyPnL {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX covTerm : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (1 / (n : ℝ)) * (corrAdjustedSensitivity ρ D Δ i * dX i +
      ∑ j ∈ Finset.univ.erase i, Δ j * orthResidualMove ρ D dX i j) + (1 / 2) * covTerm i
theorem generalFactorShapleyPnL_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX covTerm : Fin n → ℝ)
    (i : Fin n) : generalFactorShapleyPnL ρ D Δ dX covTerm i = (1 / (n : ℝ)) *
      (corrAdjustedSensitivity ρ D Δ i * dX i +
        ∑ j ∈ Finset.univ.erase i, Δ j * orthResidualMove ρ D dX i j) + (1 / 2) * covTerm i := by
  simp only [generalFactorShapleyPnL]

/-- Efficiency of `generalFactorShapleyPnL` (`∀ k, D_k ≠ 0`):
`∑_i Sh_i(dV) = ∑_j Δ_j dX_j + (1 / 2) ∑_i covTerm_i`. -/
theorem sum_generalFactorShapleyPnL {n : ℕ} (hn : 0 < n) (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ dX covTerm : Fin n → ℝ) :
    ∑ i : Fin n, generalFactorShapleyPnL ρ D Δ dX covTerm i =
      ∑ j : Fin n, Δ j * dX j + (1 / 2) * ∑ i : Fin n, covTerm i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [generalFactorShapleyPnL_def]
  have hterm (i : Fin n) : corrAdjustedSensitivity ρ D Δ i * dX i +
      ∑ j ∈ Finset.univ.erase i, Δ j * orthResidualMove ρ D dX i j = ∑ j : Fin n, Δ j * dX j :=
    corrAdjusted_decomposition_eq ρ D Δ dX i (hρ i) (hD i)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]

/-- Pathwise random-vector efficiency identity evaluated on the same `L²` factor vector `δX`
(`∀ k, D_k ≠ 0`). -/
theorem sum_generalFactorShapleyPnL_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ : Fin n → ℝ)
    (δX : Fin n → Ω → ℝ) (hδX : ∀ i, MemLp (δX i) 2 μ) (ω : Ω) :
    ∑ i : Fin n, generalFactorShapleyPnL ρ D Δ (fun k ↦ δX k ω)
        (fun k ↦ cov[δX k, ∑ j : Fin n, δX j; μ]) i =
      ∑ j : Fin n, Δ j * δX j ω + (1 / 2) * Var[∑ j : Fin n, δX j; μ] := by
  rw [sum_generalFactorShapleyPnL hn ρ hρ hD]
  have hsum_mem : MemLp (∑ j : Fin n, δX j) 2 μ := memLp_finsetSum' Finset.univ fun j _ ↦ hδX j
  rw [← covariance_sum_left hδX hsum_mem, covariance_self hsum_mem.aemeasurable]

/-- Unexplained P&L `P&L - ∑_i Sh_i(P&L)` after Shapley attribution across `n` factors. -/
def unexplainedPnL {n : ℕ} (pnl : ℝ) (ρ : Fin n → Fin n → ℝ) (D Δ δX covTerm : Fin n → ℝ) : ℝ :=
  pnl - ∑ i : Fin n, generalFactorShapleyPnL ρ D Δ δX covTerm i
theorem unexplainedPnL_def {n : ℕ} (pnl : ℝ) (ρ : Fin n → Fin n → ℝ)
    (D Δ δX covTerm : Fin n → ℝ) : unexplainedPnL pnl ρ D Δ δX covTerm =
      pnl - ∑ i : Fin n, generalFactorShapleyPnL ρ D Δ δX covTerm i := by
  simp only [unexplainedPnL]

/-- Exact formula for unexplained P&L (`∀ k, D_k ≠ 0`):
`P&L - ∑_i Sh_i(P&L) = P&L - (∑_j Δ_j δX_j + (1 / 2) ∑_i covTerm_i)`. -/
theorem unexplainedPnL_eq {n : ℕ} (hn : 0 < n) (pnl : ℝ) (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ δX covTerm : Fin n → ℝ) :
    unexplainedPnL pnl ρ D Δ δX covTerm =
      pnl - (∑ j : Fin n, Δ j * δX j + (1 / 2) * ∑ i : Fin n, covTerm i) := by
  rw [unexplainedPnL_def, sum_generalFactorShapleyPnL hn ρ hρ hD]

/-- Equal-share collapse of `generalFactorShapleyPnL` (`D_i ≠ 0`): for `ρ_{i,j} = ρ_{j,i}`, it
reduces to `(1 / n) ∑_j Δ_j dX_j + (1 / 2) covTerm_i`. -/
theorem generalFactorShapleyPnL_eq_equal_share {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {D : Fin n → ℝ} (Δ dX covTerm : Fin n → ℝ) (i : Fin n) (hρ : ∀ j, ρ i j = ρ j i)
    (hDi : D i ≠ 0) :
    generalFactorShapleyPnL ρ D Δ dX covTerm i =
      (1 / (n : ℝ)) * (∑ j : Fin n, Δ j * dX j) + (1 / 2) * covTerm i := by
  rw [generalFactorShapleyPnL_def, corrAdjusted_decomposition_eq ρ D Δ dX i hρ hDi]

/-- Identical equal-share collapse of the martingale part across all `i` (`D_i ≠ 0`):
`generalFactorShapleyPnL ρ D Δ dX 0 i = (∑_j Δ_j dX_j) / n`. -/
theorem generalFactorShapleyPnL_martingale_eq_div_n {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {D : Fin n → ℝ} (Δ dX : Fin n → ℝ) (i : Fin n) (hρ : ∀ j, ρ i j = ρ j i) (hDi : D i ≠ 0) :
    generalFactorShapleyPnL ρ D Δ dX 0 i = (∑ j : Fin n, Δ j * dX j) / (n : ℝ) := by
  rw [generalFactorShapleyPnL_eq_equal_share ρ Δ dX 0 i hρ hDi, Pi.zero_apply, mul_zero,
    add_zero, one_div, mul_comm, div_eq_mul_inv]

/-- Uncorrelated `n = 2` counterexample showing `generalFactorShapleyPnL` assigns `(1 / 2, 1 / 2)`
instead of the individual factor attributions `(Δ_0 dX_0, Δ_1 dX_1) = (1, 0)`. -/
theorem generalFactorShapleyPnL_uncorrelated_mismatch_counterexample :
    let ρ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let D : Fin 2 → ℝ := ![1, 1]; let Δ : Fin 2 → ℝ := ![1, 0]
    let dX : Fin 2 → ℝ := ![1, 1]; let covTerm : Fin 2 → ℝ := ![0, 0]
    generalFactorShapleyPnL ρ D Δ dX covTerm 0 = 1 / 2 ∧
      generalFactorShapleyPnL ρ D Δ dX covTerm 0 ≠ Δ 0 * dX 0 ∧
      generalFactorShapleyPnL ρ D Δ dX covTerm 1 = 1 / 2 ∧
      generalFactorShapleyPnL ρ D Δ dX covTerm 1 ≠ Δ 1 * dX 1 := by
  intro ρ D Δ dX covTerm
  have hρsym : ∀ i j : Fin 2, ρ i j = ρ j i := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : ∀ k : Fin 2, D k ≠ 0 := by intro k; fin_cases k <;> norm_num [D]
  have hv (i : Fin 2) : generalFactorShapleyPnL ρ D Δ dX covTerm i = 1 / 2 := by
    rw [generalFactorShapleyPnL_eq_equal_share ρ Δ dX covTerm i (hρsym i) (hD i), Fin.sum_univ_two]
    fin_cases i <;> norm_num [ρ, D, Δ, dX, covTerm]
  exact ⟨hv 0, by rw [hv 0]; norm_num [Δ, dX], hv 1, by rw [hv 1]; norm_num [Δ, dX]⟩

/-- Repaired symmetric cross-conditioning `n`-factor martingale P&L attribution to factor `i`:
`(1 / n) (𝔇_i dX_i + ∑_{j ≠ i} Δ_i dX^⊥_{j,i})`. -/
def repairedFactorMartingalePnL {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (1 / (n : ℝ)) * (corrAdjustedSensitivity ρ D Δ i * dX i +
    ∑ j ∈ Finset.univ.erase i, Δ i * orthResidualMove ρ D dX j i)
theorem repairedFactorMartingalePnL_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX : Fin n → ℝ)
    (i : Fin n) : repairedFactorMartingalePnL ρ D Δ dX i = (1 / (n : ℝ)) *
      (corrAdjustedSensitivity ρ D Δ i * dX i +
        ∑ j ∈ Finset.univ.erase i, Δ i * orthResidualMove ρ D dX j i) := by
  simp only [repairedFactorMartingalePnL]

/-- Repaired symmetric cross-conditioning `n`-factor Shapley P&L attribution to factor `i`:
`repairedFactorMartingalePnL ρ D Δ dX i + (1 / 2) covTerm_i`. -/
def repairedFactorShapleyPnL {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX covTerm : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  repairedFactorMartingalePnL ρ D Δ dX i + (1 / 2) * covTerm i
theorem repairedFactorShapleyPnL_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (D Δ dX covTerm : Fin n → ℝ)
    (i : Fin n) : repairedFactorShapleyPnL ρ D Δ dX covTerm i =
      repairedFactorMartingalePnL ρ D Δ dX i + (1 / 2) * covTerm i := by
  simp only [repairedFactorShapleyPnL]

/-- Uncorrelated reduction (`∀ k, D_k ≠ 0`): if `ρ_{i,j} = 0` for `j ≠ i`, then
`repairedFactorMartingalePnL ρ D Δ dX i = Δ_i dX_i`. -/
theorem repairedFactorMartingalePnL_eq_uncorrelated {n : ℕ} (hn : 0 < n) (ρ : Fin n → Fin n → ℝ)
    {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ dX : Fin n → ℝ) (i : Fin n)
    (hρ : ∀ j, j ≠ i → ρ i j = 0) :
    repairedFactorMartingalePnL ρ D Δ dX i = Δ i * dX i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [repairedFactorMartingalePnL_def, corrAdjustedSensitivity_def]
  have h1 : ∑ j ∈ Finset.univ.erase i, ρ i j * (D j / D i) * Δ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have h0 := hρ j (Finset.ne_of_mem_erase hj); field_simp [hD i]; rw [h0]; ring
  have h2 : ∑ j ∈ Finset.univ.erase i, Δ i * orthResidualMove ρ D dX j i =
      ∑ _j ∈ Finset.univ.erase i, Δ i * dX i := Finset.sum_congr rfl fun j hj ↦ by
    have h0 := hρ j (Finset.ne_of_mem_erase hj)
    rw [orthResidualMove_def]; field_simp [hD j]; rw [h0]; ring
  rw [h1, add_zero, h2, Finset.add_sum_erase Finset.univ (fun _ ↦ Δ i * dX i) (Finset.mem_univ i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]

/-- Exact efficiency of `repairedFactorMartingalePnL` for symmetric `ρ` and `∀ k, D_k ≠ 0`:
`∑_i repairedFactorMartingalePnL ρ D Δ dX i = ∑_j Δ_j dX_j`. -/
theorem sum_repairedFactorMartingalePnL {n : ℕ} (hn : 0 < n) (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ dX : Fin n → ℝ) :
    ∑ i : Fin n, repairedFactorMartingalePnL ρ D Δ dX i = ∑ j : Fin n, Δ j * dX j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let f : Fin n → Fin n → ℝ := fun i j ↦ ρ i j * (D j / D i) * Δ j * dX i
  have hterm (i : Fin n) : corrAdjustedSensitivity ρ D Δ i * dX i +
        ∑ j ∈ Finset.univ.erase i, Δ i * orthResidualMove ρ D dX j i = (n : ℝ) * (Δ i * dX i) +
        (∑ j ∈ Finset.univ.erase i, f i j) - ∑ j ∈ Finset.univ.erase i, f j i := by
    rw [corrAdjustedSensitivity_def, add_mul, Finset.sum_mul]
    simp_rw [orthResidualMove_def, mul_sub, Finset.sum_sub_distrib]
    have hc : Δ i * dX i + ∑ _j ∈ Finset.univ.erase i, Δ i * dX i = (n : ℝ) * (Δ i * dX i) := by
      rw [Finset.add_sum_erase Finset.univ (fun _ ↦ Δ i * dX i) (Finset.mem_univ i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : ∑ j ∈ Finset.univ.erase i, Δ i * (ρ i j * (D i / D j) * dX j) =
        ∑ j ∈ Finset.univ.erase i, f j i :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [f]; rw [hρ j i]; field_simp [hD j]
    rw [hs2]; change Δ i * dX i + ∑ j ∈ Finset.univ.erase i, f i j +
      (∑ _j ∈ Finset.univ.erase i, Δ i * dX i - ∑ j ∈ Finset.univ.erase i, f j i) = _; linarith
  have hcomm : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j i := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := f)]
  simp_rw [repairedFactorMartingalePnL_def]; rw [← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcomm, add_sub_cancel_right]; field_simp [hn_ne]

/-- Exact efficiency of `repairedFactorShapleyPnL` for symmetric `ρ` and `∀ k, D_k ≠ 0`:
`∑_i repairedFactorShapleyPnL ρ D Δ dX covTerm i = ∑_j Δ_j dX_j + (1 / 2) ∑_i covTerm_i`. -/
theorem sum_repairedFactorShapleyPnL {n : ℕ} (hn : 0 < n) (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ dX covTerm : Fin n → ℝ) :
    ∑ i : Fin n, repairedFactorShapleyPnL ρ D Δ dX covTerm i =
      ∑ j : Fin n, Δ j * dX j + (1 / 2) * ∑ i : Fin n, covTerm i := by
  simp_rw [repairedFactorShapleyPnL_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_repairedFactorMartingalePnL hn ρ hρ hD]

/-- Hessian-weighted stochastic efficiency of `repairedFactorShapleyPnL`: evaluating `covTerm` at
`fun k ↦ 2 * multifactorHessianCov Γ ρ D k` sums to `∑ Δ_j δX_j + multifactorHessianDrift Γ ρ D`. -/
theorem sum_repairedFactorShapleyPnL_hessian {n : ℕ} (hn : 0 < n) (Γ ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ i j, ρ i j = ρ j i) {D : Fin n → ℝ} (hD : ∀ k, D k ≠ 0) (Δ dX : Fin n → ℝ) :
    ∑ i : Fin n, repairedFactorShapleyPnL ρ D Δ dX (fun k ↦ 2 * multifactorHessianCov Γ ρ D k) i =
      ∑ j : Fin n, Δ j * dX j + multifactorHessianDrift Γ ρ D := by
  rw [sum_repairedFactorShapleyPnL hn ρ hρ hD, ← Finset.mul_sum, sum_multifactorHessianCov]
  ring

/-- Two-factor specialization (`n = 2`): `repairedFactorMartingalePnL` recovers the exact 2-player
SABR martingale Shapley attributions `Sh_Δ(dM)` and `Sh_Λ(dM)` (`σ ≠ 0`, `C(F) ≠ 0`, `α ≠ 0`). -/
theorem repairedFactorMartingalePnL_fin2_eq_sabr
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ₀ σ α C_F dF dσ : ℝ)
    (hσ : σ ≠ 0) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    let ρ : Fin 2 → Fin 2 → ℝ := ![![1, ρ₀], ![ρ₀, 1]]; let D : Fin 2 → ℝ := ![σ * C_F, α * σ]
    let Δ : Fin 2 → ℝ := ![sabrNaiveDelta dB_dF dB_dσ dσImp_dF, sabrNaiveVega dB_dσ dσImp_dσ]
    let dX : Fin 2 → ℝ := ![dF, dσ]
    repairedFactorMartingalePnL ρ D Δ dX 0 =
        shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ₀ α C_F dF dσ) 0 ∧
      repairedFactorMartingalePnL ρ D Δ dX 1 =
        shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ₀ α C_F dF dσ) 1 := by
  intro ρ D Δ dX
  have hcorr :=
    corrAdjustedSensitivity_fin2_eq_bartlett dB_dF dB_dσ dσImp_dF dσImp_dσ ρ₀ σ α C_F hσ hC hα
  constructor
  · rw [repairedFactorMartingalePnL_def,
      shapleyValue_sabrMartingaleGame_zero _ _ _ _ _ _ _ _ _ hC hα,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, hcorr.1,
      show orthResidualMove ρ D dX 1 0 = sabrOrthDeltaMove ρ₀ α C_F dF dσ by
        rw [orthResidualMove_def, sabrOrthDeltaMove_def]
        simp only [ρ, D, dX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hσ, hα]]; simp [Δ, dX]
  · rw [repairedFactorMartingalePnL_def,
      shapleyValue_sabrMartingaleGame_one _ _ _ _ _ _ _ _ _ hC hα,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, hcorr.2,
      show orthResidualMove ρ D dX 0 1 = sabrOrthVegaMove ρ₀ α C_F dF dσ by
        rw [orthResidualMove_def, sabrOrthVegaMove_def]
        simp only [ρ, D, dX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hσ, hC]]; simp [Δ, dX]

/-- Concrete 3-factor correlated witness demonstrating efficiency, distinct factor attributions,
and non-degeneracy of `repairedFactorShapleyPnL` against equal-share collapse. -/
theorem finThree_repaired_attribution_witness :
    let ρ : Fin 3 → Fin 3 → ℝ := ![![1, 1 / 2, 0], ![1 / 2, 1, 0], ![0, 0, 1]]
    let D : Fin 3 → ℝ := ![1, 1, 1]; let Δ : Fin 3 → ℝ := ![1, 2, 4]
    let dX : Fin 3 → ℝ := ![2, 0, 1]; let covTerm : Fin 3 → ℝ := ![0, 0, 0]
    repairedFactorShapleyPnL ρ D Δ dX covTerm 0 = 8 / 3 ∧
      repairedFactorShapleyPnL ρ D Δ dX covTerm 1 = -2 / 3 ∧
      repairedFactorShapleyPnL ρ D Δ dX covTerm 2 = 4 ∧
      (∀ i : Fin 3, generalFactorShapleyPnL ρ D Δ dX covTerm i = 2) ∧
      (∀ i : Fin 3, repairedFactorShapleyPnL ρ D Δ dX covTerm i ≠
        generalFactorShapleyPnL ρ D Δ dX covTerm i) ∧
      ∑ i : Fin 3, repairedFactorShapleyPnL ρ D Δ dX covTerm i = ∑ j : Fin 3, Δ j * dX j := by
  intro ρ D Δ dX covTerm
  have hρsym : ∀ i j : Fin 3, ρ i j = ρ j i := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : ∀ k : Fin 3, D k ≠ 0 := by intro k; fin_cases k <;> norm_num [D]
  have hr (i : Fin 3) : repairedFactorShapleyPnL ρ D Δ dX covTerm i = ![8 / 3, -2 / 3, 4] i := by
    fin_cases i <;> dsimp <;> rw [repairedFactorShapleyPnL_def, repairedFactorMartingalePnL_def,
      corrAdjustedSensitivity_def] <;>
      [rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide];
       rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide];
       rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]] <;>
      (rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
       simp only [orthResidualMove_def]; norm_num [ρ, D, Δ, dX, covTerm])
  have hg : ∀ i : Fin 3, generalFactorShapleyPnL ρ D Δ dX covTerm i = 2 := fun i ↦ by
    rw [generalFactorShapleyPnL_eq_equal_share ρ Δ dX covTerm i (hρsym i) (hD i),
      Fin.sum_univ_three]
    fin_cases i <;> norm_num [Δ, dX, covTerm]
  have hne : ∀ i : Fin 3, repairedFactorShapleyPnL ρ D Δ dX covTerm i ≠
      generalFactorShapleyPnL ρ D Δ dX covTerm i := fun i ↦ by
    fin_cases i <;> dsimp <;> [rw [hr 0, hg 0]; rw [hr 1, hg 1]; rw [hr 2, hg 2]] <;> norm_num
  have hsum : ∑ i : Fin 3, repairedFactorShapleyPnL ρ D Δ dX covTerm i =
      ∑ j : Fin 3, Δ j * dX j := by
    rw [sum_repairedFactorShapleyPnL (by omega) ρ hρsym hD]
    simp_rw [Fin.sum_univ_three]; norm_num [covTerm]
  exact ⟨by simpa using hr 0, by simpa using hr 1, by simpa using hr 2, hg, hne, hsum⟩

end Papers.arxiv_2103_05453
