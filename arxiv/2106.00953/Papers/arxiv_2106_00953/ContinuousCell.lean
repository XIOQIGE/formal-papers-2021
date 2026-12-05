module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2106_00953.ContinuousCellRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuous Periodic Cell Problem and Energy Identity for `arxiv-2106.00953`

Formalizes the continuous space-time periodic cell problem $\mathcal{L} u = -f$ on
$\mathbb{T} \times \mathbb{T}^d$ for smooth divergence-free mean-zero velocity fields $\mathbf{v}$
and $\sigma \neq 0$, together with the vector corrector, Eulerian effective diffusivity
symmetrization identity, and convection-enhanced diffusion lower bound (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».continuous_cellproblem_exists`,
  `Papers.«arxiv-2106.00953».continuous_cellproblem`
* `Papers.«arxiv-2106.00953».continuousCellCorrector`,
  `Papers.«arxiv-2106.00953».continuousCellCorrector_smooth`,
  `Papers.«arxiv-2106.00953».continuousCellCorrector_meanZero`,
  `Papers.«arxiv-2106.00953».continuousCellCorrector_eq`,
  `Papers.«arxiv-2106.00953».continuousCellCorrector_unique`,
  `Papers.«arxiv-2106.00953».eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym`,
  `Papers.«arxiv-2106.00953».eulerDiffusivity_diag_eq`,
  `Papers.«arxiv-2106.00953».convection_enhanced_diffusion`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* `CellProblem_EffectiveDiffusivity` (line 114), `continuous_cellproblem` (line 552):
  `continuous_cellproblem_exists`, `continuous_cellproblem`, `continuousCellCorrector`.
* `CellProblem_EffectiveDiffusivity2` (line 122), line 125:
  `eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym`, `eulerDiffusivity_diag_eq`,
  `convection_enhanced_diffusion`.

## Formalization notes

* `CellProblem_EffectiveDiffusivity2` omits the factor $D_0 = \sigma^2 / 2$ and symmetrization
  for off-diagonal entries; `eulerDiffusivitySym` and
  `eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym` record the corrected identity.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Matrix Real Topology

namespace Papers.arxiv_2106_00953

section ContinuousCellExistence

/-- **Existence and $C^\infty$ regularity for the continuous periodic cell problem**
(`CellProblem_EffectiveDiffusivity` / `continuous_cellproblem`): for every smooth divergence-free
velocity field $\mathbf{v}$, $\sigma \neq 0$, and smooth spatial mean-zero source $f$, there
exists a smooth spatial mean-zero solution $u$ to $\mathcal{L} u = -f$. -/
theorem continuous_cellproblem_exists {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f)
    (hf_mean : IsMeanZeroSpace d f) :
    ∃ u : SpaceTimeTorus d → ℝ,
      IsSmoothSpaceTime d u ∧ IsMeanZeroSpace d u ∧ ∀ p, kolmogorovOp v σ u p = -f p := by
  obtain ⟨uTil, huTil_sm, huTil_eq⟩ :=
    exists_smooth_kolmogorovOp_eq_neg v hσ hf_smooth hf_mean
  let G (t : ℝ) : ℝ := ∫ x : UnitAddTorus (Fin d), uTil ((t : UnitAddCircle), x)
  obtain ⟨M, -, hM⟩ := (isSmoothSpaceTime_partialTau huTil_sm).exists_abs_le
  have hG (t₀ : ℝ) : HasDerivAt G
      (∫ x : UnitAddTorus (Fin d), partialTau uTil ((t₀ : UnitAddCircle), x)) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (t : ℝ) (x : UnitAddTorus (Fin d)) ↦ uTil ((t : UnitAddCircle), x))
      (F' := fun (t : ℝ) (x : UnitAddTorus (Fin d)) ↦ partialTau uTil ((t : UnitAddCircle), x))
      (bound := fun _ ↦ M) (x₀ := t₀) Filter.univ_mem
      (Eventually.of_forall fun t ↦ (huTil_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((huTil_sm.continuous.comp (continuous_const.prodMk continuous_id)
        ).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((isSmoothSpaceTime_partialTau huTil_sm).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x t _ ↦ by
        simpa [Real.norm_eq_abs] using hM ((t : UnitAddCircle), x))
      (integrable_const M) (Eventually.of_forall fun x t _ ↦ ?_)).2
    have hd := (hasDerivAt_lift_tau huTil_sm ((t : UnitAddCircle), x)).comp_of_eq t
      ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Function.comp_apply, id_eq, ← QuotientAddGroup.mk_add,
        show t + (s - t) = s by ring])
  have hG_zero (τ : UnitAddCircle) :
      ∫ x : UnitAddTorus (Fin d), partialTau uTil (τ, x) = 0 := by
    have hpt (x : UnitAddTorus (Fin d)) : partialTau uTil (τ, x) =
        -f (τ, x) - (∑ i : Fin d, partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x)) -
          (σ ^ 2 / 2) * ∑ i : Fin d, partialSpace i (partialSpace i uTil) (τ, x) := by
      have hl := huTil_eq (τ, x); rw [kolmogorovOp_apply, laplacianSpace_apply] at hl
      have hdiv : ∑ i : Fin d, v.val i (τ, x) * partialSpace i uTil (τ, x) =
          ∑ i : Fin d, partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x) := by
        calc ∑ i : Fin d, v.val i (τ, x) * partialSpace i uTil (τ, x)
            = ∑ i : Fin d, (partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x) -
                partialSpace i (v.val i) (τ, x) * uTil (τ, x)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [partialSpace_mul i (v.smooth i) huTil_sm (τ, x)]; ring
          _ = (∑ i, partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x)) -
                (∑ i, partialSpace i (v.val i) (τ, x)) * uTil (τ, x) := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
          _ = _ := by rw [v.divZero (τ, x), zero_mul, sub_zero]
      linarith
    have hint_f : Integrable (fun x : UnitAddTorus (Fin d) ↦ -f (τ, x)) :=
      (hf_smooth.continuous.comp
        (continuous_const.prodMk continuous_id)).neg.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_a_i (i : Fin d) : Integrable (fun x : UnitAddTorus (Fin d) ↦
        partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x)) :=
      ((isSmoothSpaceTime_partialSpace i
          (isSmoothSpaceTime_mul (v.smooth i) huTil_sm)).continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_l_i (i : Fin d) : Integrable (fun x : UnitAddTorus (Fin d) ↦
        partialSpace i (partialSpace i uTil) (τ, x)) :=
      ((isSmoothSpaceTime_partialSpace i
          (isSmoothSpaceTime_partialSpace i huTil_sm)).continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_a := integrable_finsetSum Finset.univ fun i _ ↦ hint_a_i i
    have hint_l := (integrable_finsetSum Finset.univ fun i _ ↦ hint_l_i i).const_mul (σ ^ 2 / 2)
    have hint_sub : Integrable (fun x : UnitAddTorus (Fin d) ↦
        -f (τ, x) - ∑ i : Fin d, partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x)) :=
      hint_f.sub hint_a
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hint_sub hint_l,
      integral_sub hint_f hint_a, integral_neg, isMeanZeroSpace_iff.mp hf_mean τ, neg_zero,
      integral_finsetSum _ fun i _ ↦ hint_a_i i, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hint_l_i i]
    have hzero_a : ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        partialSpace i (fun q ↦ v.val i q * uTil q) (τ, x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        integral_partialSpace_slice_eq_zero i τ (isSmoothSpaceTime_mul (v.smooth i) huTil_sm)
    have hzero_l : ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        partialSpace i (partialSpace i uTil) (τ, x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        integral_partialSpace_slice_eq_zero i τ (isSmoothSpaceTime_partialSpace i huTil_sm)
    rw [hzero_a, hzero_l]; ring
  have hG_const (t : ℝ) : G t = G 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hG s).differentiableAt) (fun s ↦ by rw [(hG s).deriv, hG_zero]) t 0
  refine ⟨fun p ↦ uTil p - G 0, isSmoothSpaceTime_sub huTil_sm (isSmoothSpaceTime_const (G 0)),
    ?_, fun p ↦ ?_⟩
  · rw [isMeanZeroSpace_iff]; intro τ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    have hi : Integrable (fun x : UnitAddTorus (Fin d) ↦ uTil ((t : UnitAddCircle), x)) :=
      (huTil_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_sub hi (integrable_const (G 0)), integral_const, probReal_univ, one_smul]
    change G t - G 0 = 0; rw [hG_const t, sub_self]
  · rw [kolmogorovOp_sub v σ huTil_sm (isSmoothSpaceTime_const (G 0)) p, huTil_eq p]
    have hconst0 : kolmogorovOp v σ (fun _ ↦ G 0) p = 0 := by
      simp [kolmogorovOp_apply, laplacianSpace_apply, partialTau_apply, partialSpace_apply]
    rw [hconst0, sub_zero]

/-- **Existence and uniqueness for the continuous periodic cell problem**
(`CellProblem_EffectiveDiffusivity` / `continuous_cellproblem`): for $\sigma \neq 0$ and smooth
spatial mean-zero $f$, there exists a unique smooth spatial mean-zero solution $u$ to
$\mathcal{L} u = -f$. -/
theorem continuous_cellproblem {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f)
    (hf_mean : IsMeanZeroSpace d f) :
    ∃! u : SpaceTimeTorus d → ℝ,
      IsSmoothSpaceTime d u ∧ IsMeanZeroSpace d u ∧ ∀ p, kolmogorovOp v σ u p = -f p := by
  obtain ⟨u, hus, hum, huL⟩ := continuous_cellproblem_exists v hσ hf_smooth hf_mean
  exact ⟨u, ⟨hus, hum, huL⟩, fun w ⟨hws, hwm, hwL⟩ ↦
    kolmogorovOp_inj_of_meanZero v hσ hws hus hwm hum fun p ↦ (hwL p).trans (huL p).symm⟩

end ContinuousCellExistence

section EnergyAndConvectionEnhancement

/-- The unique smooth spatial mean-zero vector corrector
$\boldsymbol\chi = (\chi_1, \dots, \chi_d)$ solving the continuous cell problem
$\mathcal{L} \chi_j = -v_j$ (line 114). -/
def continuousCellCorrector {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ) (hσ : σ ≠ 0) :
    Fin d → SpaceTimeTorus d → ℝ :=
  fun j ↦ Classical.choose (continuous_cellproblem_exists v hσ (v.smooth j) (v.meanZero j))

/-- Each component of `continuousCellCorrector` is $C^\infty$ on
$\mathbb{T} \times \mathbb{T}^d$. -/
theorem continuousCellCorrector_smooth {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    (hσ : σ ≠ 0) (j : Fin d) : IsSmoothSpaceTime d (continuousCellCorrector v σ hσ j) :=
  (Classical.choose_spec (continuous_cellproblem_exists v hσ (v.smooth j) (v.meanZero j))).1

/-- Each component of `continuousCellCorrector` has zero spatial mean at every time $\tau$. -/
theorem continuousCellCorrector_meanZero {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    (hσ : σ ≠ 0) (j : Fin d) : IsMeanZeroSpace d (continuousCellCorrector v σ hσ j) :=
  (Classical.choose_spec (continuous_cellproblem_exists v hσ (v.smooth j) (v.meanZero j))).2.1

/-- Each component of `continuousCellCorrector` solves $\mathcal{L} \chi_j = -v_j$. -/
theorem continuousCellCorrector_eq {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ) (hσ : σ ≠ 0)
    (j : Fin d) (p : SpaceTimeTorus d) :
    kolmogorovOp v σ (continuousCellCorrector v σ hσ j) p = -v.val j p :=
  (Classical.choose_spec (continuous_cellproblem_exists v hσ (v.smooth j) (v.meanZero j))).2.2 p

/-- Uniqueness characterization of `continuousCellCorrector`. -/
theorem continuousCellCorrector_unique {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    (hσ : σ ≠ 0) (j : Fin d) {u : SpaceTimeTorus d → ℝ} (hus : IsSmoothSpaceTime d u)
    (hum : IsMeanZeroSpace d u) (huL : ∀ p, kolmogorovOp v σ u p = -v.val j p) :
    u = continuousCellCorrector v σ hσ j :=
  kolmogorovOp_inj_of_meanZero v hσ hus (continuousCellCorrector_smooth v σ hσ j) hum
    (continuousCellCorrector_meanZero v σ hσ j) fun p ↦
      (huL p).trans (continuousCellCorrector_eq v σ hσ j p).symm

/-- **Energy / symmetrization identity (`CellProblem_EffectiveDiffusivity2`)** for the Eulerian
effective diffusivity matrix: $\frac{1}{2}(D^E + (D^E)^T) = D^{E,\mathrm{sym}}$. -/
theorem eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym {d : ℕ}
    (v : GeneralVelocityField d) (σ : ℝ) {χ : Fin d → SpaceTimeTorus d → ℝ}
    (hχs : ∀ j, IsSmoothSpaceTime d (χ j))
    (hχL : ∀ j p, kolmogorovOp v σ (χ j) p = -v.val j p) :
    (1 / 2 : ℝ) • (eulerDiffusivity v χ σ + (eulerDiffusivity v χ σ)ᵀ) =
      eulerDiffusivitySym χ σ := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    eulerDiffusivity_apply, eulerDiffusivitySym_apply]
  have hibp := integral_mul_kolmogorovOp v σ (hχs j) (hχs i)
  have heq : (fun p ↦ χ j p * kolmogorovOp v σ (χ i) p + χ i p * kolmogorovOp v σ (χ j) p) =
      fun p ↦ -(v.val i p * χ j p + v.val j p * χ i p) := funext fun p ↦ by
    rw [hχL i p, hχL j p]; ring
  have hint_ij : Integrable (fun p : SpaceTimeTorus d ↦ v.val i p * χ j p) :=
    integrable_of_cont_st ((v.smooth i).continuous.mul (hχs j).continuous)
  have hint_ji : Integrable (fun p : SpaceTimeTorus d ↦ v.val j p * χ i p) :=
    integrable_of_cont_st ((v.smooth j).continuous.mul (hχs i).continuous)
  rw [heq, integral_neg, integral_add hint_ij hint_ji] at hibp
  have hsymm : (∫ p, ∑ k : Fin d, partialSpace k (χ j) p * partialSpace k (χ i) p) =
      ∫ p, ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p :=
    integral_congr_ae (Eventually.of_forall fun p ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [hsymm] at hibp
  have hsum_int : (∫ p, v.val i p * χ j p) + (∫ p, v.val j p * χ i p) =
      σ ^ 2 * ∫ p, ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p := by linarith
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; linarith
  · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte]; linarith

/-- On the diagonal, $D^E_{ii} = D^{E,\mathrm{sym}}_{ii}$. -/
theorem eulerDiffusivity_diag_eq {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    {χ : Fin d → SpaceTimeTorus d → ℝ} (hχs : ∀ j, IsSmoothSpaceTime d (χ j))
    (hχL : ∀ j p, kolmogorovOp v σ (χ j) p = -v.val j p) (i : Fin d) :
    eulerDiffusivity v χ σ i i = eulerDiffusivitySym χ σ i i := by
  have h := congrFun (congrFun
    (eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym v σ hχs hχL) i) i
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul] at h
  linarith

/-- **Convection-enhanced diffusion** (line 125): for every $\mathbf{e} \in \mathbb{R}^d$,
$D_0 \Vert \mathbf{e} \Vert^2 \le \mathbf{e}^T D^E \mathbf{e}$, where $D_0 = \sigma^2 / 2$. -/
theorem convection_enhanced_diffusion {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    {χ : Fin d → SpaceTimeTorus d → ℝ} (hχs : ∀ j, IsSmoothSpaceTime d (χ j))
    (hχL : ∀ j p, kolmogorovOp v σ (χ j) p = -v.val j p) (e : Fin d → ℝ) :
    (σ ^ 2 / 2) * ∑ i : Fin d, e i ^ 2 ≤ dotProduct e (eulerDiffusivity v χ σ *ᵥ e) := by
  let D := eulerDiffusivity v χ σ
  have hT : dotProduct e (Dᵀ *ᵥ e) = dotProduct e (D *ᵥ e) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      Matrix.dotProduct_mulVec]
  have hsym : dotProduct e (D *ᵥ e) = dotProduct e (eulerDiffusivitySym χ σ *ᵥ e) := by
    have hs := eulerDiffusivity_add_transpose_eq_two_smul_eulerDiffusivitySym v σ hχs hχL
    rw [← hs, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, hT]; ring
  rw [hsym]
  have hint (i j : Fin d) : Integrable (fun p : SpaceTimeTorus d ↦
      (e i * e j) * ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p) :=
    integrable_of_cont_st (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (isSmoothSpaceTime_partialSpace k (hχs i)).continuous.mul
        (isSmoothSpaceTime_partialSpace k (hχs j)).continuous))
  have hquad : dotProduct e (eulerDiffusivitySym χ σ *ᵥ e) =
      (σ ^ 2 / 2) * (∑ i : Fin d, e i ^ 2) + (σ ^ 2 / 2) *
        ∫ p : SpaceTimeTorus d,
          ∑ k : Fin d, (∑ i : Fin d, e i * partialSpace k (χ i) p) ^ 2 := by
    conv_lhs =>
      simp only [dotProduct, Matrix.mulVec, eulerDiffusivitySym_apply, add_mul,
        Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    have hdiag :
        (∑ i : Fin d, ∑ j : Fin d, e i * ((if i = j then σ ^ 2 / 2 else 0) * e j)) =
          (σ ^ 2 / 2) * ∑ i : Fin d, e i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp; ring
    have hcorr : (∑ i : Fin d, ∑ j : Fin d, e i * (((σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
        ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p) * e j)) =
        (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
          ∑ k : Fin d, (∑ i : Fin d, e i * partialSpace k (χ i) p) ^ 2 := by
      have hterm (i j : Fin d) : e i * (((σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
          ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p) * e j) =
          (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
            (e i * e j) * ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p := by
        rw [integral_const_mul]; ring
      have hsum_j (i : Fin d) :
          (∑ j : Fin d, ∫ p : SpaceTimeTorus d,
            (e i * e j) * ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p) =
            ∫ p : SpaceTimeTorus d, ∑ j : Fin d,
              (e i * e j) * ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p :=
        (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
      simp_rw [hterm, ← Finset.mul_sum, hsum_j]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      congr 2; ext p; simp_rw [Finset.mul_sum]
      have hswap : (∑ x : Fin d, ∑ y : Fin d, ∑ k : Fin d,
          e x * e y * (partialSpace k (χ x) p * partialSpace k (χ y) p)) =
          ∑ k : Fin d, ∑ x : Fin d, ∑ y : Fin d,
            (e x * partialSpace k (χ x) p) * (e y * partialSpace k (χ y) p) := by
        calc (∑ x, ∑ y, ∑ k, e x * e y * (partialSpace k (χ x) p * partialSpace k (χ y) p))
            = ∑ x, ∑ k, ∑ y, e x * e y * (partialSpace k (χ x) p * partialSpace k (χ y) p) :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ x, ∑ y, e x * e y * (partialSpace k (χ x) p * partialSpace k (χ y) p) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
              Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hswap]; refine Finset.sum_congr rfl fun k _ ↦ by rw [sq, Finset.sum_mul_sum]
    rw [hdiag, hcorr]
  rw [hquad]
  have hnonneg : 0 ≤ (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
      ∑ k : Fin d, (∑ i : Fin d, e i * partialSpace k (χ i) p) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end EnergyAndConvectionEnhancement

end Papers.arxiv_2106_00953
