module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2107_01562.ConditionalGaussian
public import Papers.arxiv_2107_01562.GaussianFDD

import PaperLib.Probability.Distributions.GaussianConvergence
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2107_01562.Lindeberg
import Papers.arxiv_2107_01562.MomentsAndPrep

/-!
# General-Weights Finite-Dimensional Distributions and Covariance Convergence

Weak convergence of finite-dimensional distributions and explicit covariance convergence for random
fully connected neural networks with arbitrary centered unit-variance all-moments weight
distributions in every layer.

## Main declarations

- `tendsto_integral_of_tendsto_probabilityMeasure_of_bdd_sq`,
  `map_preActOut_row_pair_eq_width_two`.
- `blockDiagCov`, `blockDiagCov_def`, `blockDiagCov_apply`, `blockDiagCov_posSemidef`,
  `map_toBlock_pi_multivariateGaussian`.
- `isProbabilityMeasure_map_netMeasure_of_allMoments`, `fdd_tendsto_block`, `fdd_tendsto`,
  `condCovMatrix_tendsto_mean_and_variance_zero_general`,
  `condCovMatrix_tendsto_inProb_nngpKernelMatrix_general`.
- `cov_preAct_eq_integral_condCovMatrix`, `cov_preAct_tendsto_nngpKernel`.

## Source correspondence

Formalizes Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`), Proposition 2.1 and Section 2.1.3,
extending `Papers.«arxiv-2107.01562».GaussianFDD` to general weights satisfying
`IsCenteredUnitVarAllMoments`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2107_01562

/-! ### 1. Weak convergence with uniform `L²` bound implies expectation convergence -/

section WeakConvergenceL2

/-- If probability measures `P a` converge weakly to `Q` along a filter `l`, `φ` is continuous,
and `φ ^ 2` is integrable under `Q` and eventually uniformly bounded in `L¹(P a)`, then
`∫ φ ∂(P a) → ∫ φ ∂Q`. -/
theorem tendsto_integral_of_tendsto_probabilityMeasure_of_bdd_sq
    {E α : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter α} {P : α → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : Tendsto P l (𝓝 Q)) {φ : E → ℝ} (hφ : Continuous φ)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧
      (∀ᶠ a in l, Integrable (fun z ↦ φ z ^ 2) (P a : Measure E) ∧
        ∫ z, φ z ^ 2 ∂(P a : Measure E) ≤ M) ∧
      Integrable (fun z ↦ φ z ^ 2) (Q : Measure E)) :
    Tendsto (fun a ↦ ∫ z, φ z ∂(P a : Measure E)) l (𝓝 (∫ z, φ z ∂(Q : Measure E))) := by
  obtain ⟨M, hM_nn, hPa_ev, hQ_sq⟩ := hbdd
  set M' : ℝ := max M (∫ z, φ z ^ 2 ∂(Q : Measure E))
  have hM'_nn : 0 ≤ M' := hM_nn.trans (le_max_left _ _)
  have hint_of_sq : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      Integrable (fun z ↦ φ z ^ 2) μ → Integrable φ μ := fun μ _ hsq ↦
    ((integrable_const (1 : ℝ)).add hsq).mono' hφ.aestronglyMeasurable (.of_forall fun z ↦ by
      change |φ z| ≤ 1 + φ z ^ 2; nlinarith [sq_nonneg (|φ z| - 1), sq_abs (φ z)])
  rw [Metric.tendsto_nhds]; intro ε hε
  set R : ℝ := 3 * (M' + 1) / ε
  have hR_pos : 0 < R := by positivity
  have hMR_lt : M' / R < ε / 3 := by
    have h1 : M' / R = ε / 3 * (M' / (M' + 1)) := by dsimp only [R]; field_simp
    rw [h1]; nlinarith [(div_lt_one (by linarith : (0 : ℝ) < M' + 1)).mpr (lt_add_one M')]
  let φR : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ max (-R) (min R (φ z)), continuous_const.max (continuous_const.min hφ)⟩
      (2 * R) fun x y ↦ by
        have hbd : ∀ z, -R ≤ max (-R) (min R (φ z)) ∧ max (-R) (min R (φ z)) ≤ R := fun z ↦
          ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        change |max (-R) (min R (φ x)) - max (-R) (min R (φ y))| ≤ 2 * R
        rw [abs_le]; exact ⟨by linarith [(hbd x).1, (hbd y).2], by linarith [(hbd x).2, (hbd y).1]⟩
  have htrunc_pt : ∀ z : E, |φ z - φR z| ≤ φ z ^ 2 / R := fun z ↦ by
    change |φ z - max (-R) (min R (φ z))| ≤ φ z ^ 2 / R
    by_cases h1 : |φ z| ≤ R
    · have habs := abs_le.mp h1
      rw [min_eq_right habs.2, max_eq_right habs.1, sub_self, abs_zero]; positivity
    · rw [not_le] at h1
      rcases lt_or_ge (φ z) 0 with hneg | hnn
      · have hlt : φ z < -R := by rw [abs_of_neg hneg] at h1; linarith
        rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_of_neg (by linarith),
          le_div_iff₀ hR_pos]; nlinarith
      · have hgt : R < φ z := by rw [abs_of_nonneg hnn] at h1; exact h1
        rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos (by linarith),
          le_div_iff₀ hR_pos]; nlinarith
  have htrunc_err : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      Integrable (fun z ↦ φ z ^ 2) μ → ∫ z, φ z ^ 2 ∂μ ≤ M' →
      |∫ z, φ z ∂μ - ∫ z, φR z ∂μ| ≤ M' / R := fun μ _ hsq hbd ↦ by
    have hφ_int := hint_of_sq μ hsq
    rw [← integral_sub hφ_int (φR.integrable μ)]
    calc |∫ z, (φ z - φR z) ∂μ| ≤ ∫ z, |φ z - φR z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, φ z ^ 2 / R ∂μ :=
          integral_mono (hφ_int.sub (φR.integrable μ)).abs (hsq.div_const R) htrunc_pt
      _ = (∫ z, φ z ^ 2 ∂μ) / R := integral_div R _
      _ ≤ M' / R := div_le_div_of_nonneg_right hbd hR_pos.le
  have hR_ev := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) φR) (ε / 3) (by positivity)
  filter_upwards [hPa_ev, hR_ev] with a ⟨hsq_a, hbd_a⟩ hRa
  rw [Real.dist_eq] at hRa ⊢
  have hPa_err := htrunc_err (P a : Measure E) hsq_a (hbd_a.trans (le_max_left _ _))
  have hQ_err := htrunc_err (Q : Measure E) hQ_sq (le_max_right _ _)
  have h1 := abs_sub_le (∫ z, φ z ∂(P a : Measure E)) (∫ z, φR z ∂(P a : Measure E))
    (∫ z, φ z ∂(Q : Measure E))
  have h2 := abs_sub_le (∫ z, φR z ∂(P a : Measure E)) (∫ z, φR z ∂(Q : Measure E))
    (∫ z, φ z ∂(Q : Measure E))
  rw [abs_sub_comm (∫ z, φR z ∂(Q : Measure E))] at h2
  linarith

end WeakConvergenceL2

/-! ### 2. Two-row marginal invariance -/

section TwoRowInvariance

private theorem measurePreserving_pi_pair {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {m : ℕ} {i₀ i₁ : Fin m} (hi : i₀ ≠ i₁) :
    MeasurePreserving (fun (g : Fin m → α) (r : Fin 2) ↦ g (if r = 0 then i₀ else i₁))
      (Measure.pi fun _ : Fin m ↦ ν) (Measure.pi fun _ : Fin 2 ↦ ν) := by
  let p : Fin m → Prop := fun j ↦ j = i₀ ∨ j = i₁
  let e : Fin 2 ≃ {j : Fin m // p j} :=
    { toFun := fun r ↦ if r = 0 then ⟨i₀, Or.inl rfl⟩ else ⟨i₁, Or.inr rfl⟩
      invFun := fun j ↦ if j.1 = i₀ then 0 else 1
      left_inv := fun r ↦ by fin_cases r <;> simp [hi.symm]
      right_inv := fun j ↦ by ext; rcases j.2 with h | h <;> simp [h, hi.symm] }
  have mp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ν) p
  have mp3 := measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ ν) e.symm
  have hcomp : ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ α) e.symm) ∘
      Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ α) p)) =
      fun (g : Fin m → α) (r : Fin 2) ↦ g (if r = 0 then i₀ else i₁) := by
    ext g r
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin 2 ↦ α) (e := e.symm)
      (fun j : {j : Fin m // p j} ↦ g j.1) (e r)
    rw [Equiv.symm_apply_apply] at h1; rw [h1]; fin_cases r <;> rfl
  rw [← hcomp]; exact mp3.comp (MeasureTheory.measurePreserving_fst.comp mp1)

private theorem measurePreserving_layerMeasure_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C_b : ℝ≥0) {k m : ℕ} {i₀ i₁ : Fin m} (hi : i₀ ≠ i₁) :
    MeasurePreserving
      (fun θ : LayerParams k m ↦
        ((fun r : Fin 2 ↦ θ.1 (if r = 0 then i₀ else i₁)),
         (fun r : Fin 2 ↦ θ.2 (if r = 0 then i₀ else i₁))))
      (layerMeasure μ C_b k m) (layerMeasure μ C_b k 2) := by
  rw [layerMeasure_def, layerMeasure_def]
  exact (measurePreserving_pi_pair (Measure.pi fun _ : Fin k ↦ μ) hi).prod
    (measurePreserving_pi_pair (gaussianReal 0 C_b) hi)

private theorem measurePreserving_layerMeasure_cast' {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (μ : Measure ℝ) (C_b : ℝ≥0) :
    MeasurePreserving (fun θ : LayerParams a b ↦
        (fun i j ↦ θ.1 (i.cast hb.symm) (j.cast ha.symm), fun i ↦ θ.2 (i.cast hb.symm)))
      (layerMeasure μ C_b a b) (layerMeasure μ C_b a' b') := by
  subst ha; subst hb; exact MeasurePreserving.id _

private theorem map_netMeasure_succ_pair {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {d n₀ : ℕ} {n : Fin (d + 3) → ℕ} {nInit : Fin (d + 2) → ℕ} (hn : Fin.init n = nInit)
    (hn0 : n 0 = n₀) (hnInit0 : nInit 0 = n₀)
    {i₀ i₁ : Fin (n (Fin.last (d + 2)))} (hi : i₀ ≠ i₁)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    (netMeasure μ₁ μDeep C_b n).map
        (fun θ ↦ (fun r : Fin 2 ↦ (WithLp.toLp 2 fun α ↦
          preAct σ C_W n θ (WithLp.toLp 2 fun l ↦ x α (l.cast hn0))
            (if r = 0 then i₀ else i₁) : EuclideanSpace ℝ ι))) =
      ((netMeasure μ₁ μDeep C_b nInit).prod
          (layerMeasure μDeep C_b (nInit (Fin.last (d + 1))) 2)).map
        (fun p ↦ (fun r : Fin 2 ↦ (WithLp.toLp 2 fun α ↦ p.2.2 r +
          Real.sqrt (C_W / (nInit (Fin.last (d + 1)) : ℝ)) *
            ∑ j : Fin (nInit (Fin.last (d + 1))),
              p.2.1 r j * σ (preAct σ C_W nInit p.1
                (WithLp.toLp 2 fun l ↦ x α (l.cast hnInit0)) j) :
            EuclideanSpace ℝ ι))) := by
  subst hn
  let pairFn : NetParams (Fin.init n) × LayerParams (n (Fin.last (d + 1)).castSucc) 2 →
      Fin 2 → EuclideanSpace ℝ ι :=
    fun p r ↦ WithLp.toLp 2 fun α ↦ p.2.2 r +
      Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
        ∑ j : Fin (n (Fin.last (d + 1)).castSucc), p.2.1 r j *
          σ (preAct σ C_W (Fin.init n) p.1 (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) j)
  have hpairFn : Measurable pairFn := measurable_pi_iff.mpr fun r ↦
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦
      ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)).add
        (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          Measurable.mul
            (f := fun p : NetParams (Fin.init n) × LayerParams _ 2 ↦ p.2.1 r j)
            (g := fun p ↦ σ (preAct σ C_W (Fin.init n) p.1
              (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) j))
            ((measurable_pi_apply j).comp
              ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)))
            (hσ.comp ((measurable_preAct_apply hσ C_W (Fin.init n) _ j).comp measurable_fst)))))
  have mp := (MeasurePreserving.id (netMeasure μ₁ μDeep C_b (Fin.init n))).prod
    (measurePreserving_layerMeasure_pair μDeep C_b (k := n (Fin.last (d + 1)).castSucc) hi)
  rw [netMeasure_succ]
  change ((netMeasure μ₁ μDeep C_b (Fin.init n)).prod
      (layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))))).map
      (pairFn ∘ Prod.map id (fun p : LayerParams _ _ ↦
        ((fun r : Fin 2 ↦ p.1 (if r = 0 then i₀ else i₁)),
         (fun r : Fin 2 ↦ p.2 (if r = 0 then i₀ else i₁))))) = _
  rw [← Measure.map_map hpairFn mp.measurable, mp.map_eq]; rfl

/-- Marginal distribution of any two distinct rows `(i₀, i₁)` of `preActOut` under `netMeasure`
equals the full two-row distribution at output width `2`. -/
theorem map_preActOut_row_pair_eq_width_two {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {d : ℕ} (n₀ m : ℕ) {i₀ i₁ : Fin m} (hi : i₀ ≠ i₁) (w : Fin d → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    (netMeasure μ₁ μDeep C_b (fullWidths n₀ m w)).map
        (fun θ ↦ (preActOut σ C_W n₀ m w x θ i₀, preActOut σ C_W n₀ m w x θ i₁)) =
      (netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 w)).map
        (fun θ ↦ (preActOut σ C_W n₀ 2 w x θ 0, preActOut σ C_W n₀ 2 w x θ 1)) := by
  cases d with
  | zero =>
    let F : LayerParams n₀ 2 → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun θ ↦
      (WithLp.toLp 2 fun α ↦ θ.2 0 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * x α j,
       WithLp.toLp 2 fun α ↦ θ.2 1 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 1 j * x α j)
    have hF_row : ∀ r : Fin 2, Measurable (fun θ : LayerParams n₀ 2 ↦ (WithLp.toLp 2 fun α ↦
        θ.2 r + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 r j * x α j :
        EuclideanSpace ℝ ι)) := fun r ↦ (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun α ↦ by dsimp only; fun_prop)
    have hF : Measurable F := (hF_row 0).prodMk (hF_row 1)
    let pm : LayerParams (fullWidths n₀ m w 0) (fullWidths n₀ m w 1) → LayerParams n₀ 2 :=
      (fun θ : LayerParams n₀ m ↦ ((fun r : Fin 2 ↦ θ.1 (if r = 0 then i₀ else i₁)),
        (fun r : Fin 2 ↦ θ.2 (if r = 0 then i₀ else i₁)))) ∘
        (fun θ ↦ (fun i j ↦ θ.1 (i.cast (fullWidths_last n₀ m w).symm)
          (j.cast (fullWidths_zero n₀ m w).symm),
          fun i ↦ θ.2 (i.cast (fullWidths_last n₀ m w).symm)))
    let p2 : LayerParams (fullWidths n₀ 2 w 0) (fullWidths n₀ 2 w 1) → LayerParams n₀ 2 :=
      fun θ ↦ (fun i j ↦ θ.1 (i.cast (fullWidths_last n₀ 2 w).symm)
        (j.cast (fullWidths_zero n₀ 2 w).symm), fun i ↦ θ.2 (i.cast (fullWidths_last n₀ 2 w).symm))
    have hpair_m : MeasurePreserving pm
        (layerMeasure μ₁ C_b (fullWidths n₀ m w 0) (fullWidths n₀ m w 1))
        (layerMeasure μ₁ C_b n₀ 2) :=
      (measurePreserving_layerMeasure_pair μ₁ C_b (k := n₀) hi).comp
        (measurePreserving_layerMeasure_cast' (fullWidths_zero n₀ m w)
          (fullWidths_last n₀ m w) μ₁ C_b)
    have hcast_2 : MeasurePreserving p2
        (layerMeasure μ₁ C_b (fullWidths n₀ 2 w 0) (fullWidths n₀ 2 w 1))
        (layerMeasure μ₁ C_b n₀ 2) :=
      measurePreserving_layerMeasure_cast' (fullWidths_zero n₀ 2 w) (fullWidths_last n₀ 2 w) μ₁ C_b
    rw [netMeasure_zero, netMeasure_zero]
    change (layerMeasure μ₁ C_b (fullWidths n₀ m w 0) (fullWidths n₀ m w 1)).map (F ∘ pm) =
      (layerMeasure μ₁ C_b (fullWidths n₀ 2 w 0) (fullWidths n₀ 2 w 1)).map (F ∘ p2)
    rw [← Measure.map_map hF hpair_m.measurable, hpair_m.map_eq,
      ← Measure.map_map hF hcast_2.measurable, hcast_2.map_eq]
  | succ d =>
    have hj : i₀.cast (fullWidths_last n₀ m w).symm ≠ i₁.cast (fullWidths_last n₀ m w).symm :=
      fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
    have hk : (0 : Fin 2).cast (fullWidths_last n₀ 2 w).symm ≠
        (1 : Fin 2).cast (fullWidths_last n₀ 2 w).symm :=
      fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    have hpair_meas : Measurable (fun f : Fin 2 → EuclideanSpace ℝ ι ↦ (f 0, f 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hstep : ∀ (q : ℕ) (a b : Fin q),
        (netMeasure μ₁ μDeep C_b (fullWidths n₀ q w)).map
          (fun θ ↦ (preActOut σ C_W n₀ q w x θ a, preActOut σ C_W n₀ q w x θ b)) =
        ((netMeasure μ₁ μDeep C_b (fullWidths n₀ q w)).map
          (fun θ r ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W (fullWidths n₀ q w) θ
            (WithLp.toLp 2 fun l ↦ x α (l.cast (fullWidths_zero n₀ q w)))
            (if r = 0 then a.cast (fullWidths_last n₀ q w).symm
              else b.cast (fullWidths_last n₀ q w).symm) : EuclideanSpace ℝ ι))).map
          (fun f : Fin 2 → EuclideanSpace ℝ ι ↦ (f 0, f 1)) := fun q a b ↦ by
      have hm_q : Measurable (fun θ : NetParams (fullWidths n₀ q w) ↦
          fun r : Fin 2 ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W (fullWidths n₀ q w) θ
            (WithLp.toLp 2 fun l ↦ x α (l.cast (fullWidths_zero n₀ q w)))
            (if r = 0 then a.cast (fullWidths_last n₀ q w).symm
              else b.cast (fullWidths_last n₀ q w).symm) : EuclideanSpace ℝ ι)) :=
        measurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦
          measurable_preAct_apply hσ C_W (fullWidths n₀ q w) _ _)
      rw [Measure.map_map hpair_meas hm_q]; rfl
    rw [hstep m i₀ i₁, hstep 2 0 1,
      map_netMeasure_succ_pair hσ C_W μ₁ μDeep C_b (init_fullWidths_succ n₀ m w)
        (fullWidths_zero n₀ m w) (fullWidths_zero n₀ (w (Fin.last d)) (Fin.init w)) hj x,
      map_netMeasure_succ_pair hσ C_W μ₁ μDeep C_b (init_fullWidths_succ n₀ 2 w)
        (fullWidths_zero n₀ 2 w) (fullWidths_zero n₀ (w (Fin.last d)) (Fin.init w)) hk x]

end TwoRowInvariance

/-! ### 3. Block-diagonal Gaussian covariance and expectation continuity -/

section BlockDiagGaussian

/-- Block-diagonal covariance matrix on `Fin nOut × ι` consisting of `nOut` independent copies of
the covariance matrix `S : Matrix ι ι ℝ`. -/
@[expose] def blockDiagCov (nOut : ℕ) {ι : Type*} (S : Matrix ι ι ℝ) :
    Matrix (Fin nOut × ι) (Fin nOut × ι) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then S p.2 q.2 else 0

theorem blockDiagCov_def (nOut : ℕ) {ι : Type*} (S : Matrix ι ι ℝ) :
    blockDiagCov nOut S = Matrix.of fun p q ↦ if p.1 = q.1 then S p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem blockDiagCov_apply (nOut : ℕ) {ι : Type*} (S : Matrix ι ι ℝ) (p q : Fin nOut × ι) :
    blockDiagCov nOut S p q = if p.1 = q.1 then S p.2 q.2 else 0 := rfl

private lemma blockDiagCov_quad_eq (nOut : ℕ) {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ)
    (v : Fin nOut × ι → ℝ) :
    v ⬝ᵥ (blockDiagCov nOut S).mulVec v =
      ∑ i : Fin nOut, (fun α ↦ v (i, α)) ⬝ᵥ S.mulVec (fun α ↦ v (i, α)) := by
  simp only [dotProduct, Matrix.mulVec, blockDiagCov_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]; simp

private lemma continuous_toBlock (nOut : ℕ) (ι : Type*) [Finite ι] :
    Continuous (fun z : Fin nOut → EuclideanSpace ℝ ι ↦
      (WithLp.toLp 2 fun p : Fin nOut × ι ↦ z p.1 p.2 : EuclideanSpace ℝ (Fin nOut × ι))) := by
  let := Fintype.ofFinite ι
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).comp (continuous_apply p.1))

/-- If `S` is positive semidefinite, then `blockDiagCov nOut S` is positive semidefinite. -/
theorem blockDiagCov_posSemidef (nOut : ℕ) {ι : Type*} [Finite ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (blockDiagCov nOut S).PosSemidef := by
  let := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagCov_apply]
    split_ifs with h1 h2 h3
    · exact congrFun (congrFun hS.isHermitian.eq p.2) q.2
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  · rw [star_trivial, blockDiagCov_quad_eq]
    exact Finset.sum_nonneg fun i _ ↦ hS.dotProduct_mulVec_nonneg (fun α ↦ v (i, α))

/-- Pushing forward `nOut` i.i.d. centered multivariate Gaussians with covariance `S` to
`EuclideanSpace ℝ (Fin nOut × ι)` yields `multivariateGaussian 0 (blockDiagCov nOut S)`. -/
theorem map_toBlock_pi_multivariateGaussian (nOut : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 S).map
        (fun z : Fin nOut → EuclideanSpace ℝ ι ↦
          (WithLp.toLp 2 fun p : Fin nOut × ι ↦ z p.1 p.2 :
            EuclideanSpace ℝ (Fin nOut × ι))) =
      multivariateGaussian 0 (blockDiagCov nOut S) := by
  let toBlock : (Fin nOut → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut × ι) :=
    fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let ξrow : Fin nOut → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 fun α ↦ ξ (i, α)
  rw [charFun_apply, integral_map (continuous_toBlock nOut ι).measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ z : Fin nOut → EuclideanSpace ℝ ι,
      Complex.exp ((⟪WithLp.toLp 2 (fun p : Fin nOut × ι ↦ z p.1 p.2), ξ⟫ : ℂ) * Complex.I) =
        ∏ i : Fin nOut, Complex.exp ((⟪z i, ξrow i⟫ : ℂ) * Complex.I) := fun z ↦ by
    rw [show ⟪WithLp.toLp 2 (fun p : Fin nOut × ι ↦ z p.1 p.2), ξ⟫ =
        ∑ i : Fin nOut, ⟪z i, ξrow i⟫ from by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ξrow]
      exact Fintype.sum_prod_type _, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hinner, integral_fintype_prod_eq_prod (fun i (u : EuclideanSpace ℝ ι) ↦
    Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I))]
  have hcf_i : ∀ i : Fin nOut,
      ∫ u : EuclideanSpace ℝ ι, Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I)
        ∂multivariateGaussian 0 S =
      Complex.exp (-(((ξrow i).ofLp ⬝ᵥ S.mulVec (ξrow i).ofLp : ℝ) : ℂ) / 2) := fun i ↦ by
    simpa only [charFun_apply, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
      using charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS (ξrow i)
  simp_rw [hcf_i, ← Complex.exp_sum]
  rw [charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin nOut × ι)))
    (blockDiagCov_posSemidef nOut hS) ξ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  have hquad : ξ.ofLp ⬝ᵥ (blockDiagCov nOut S).mulVec ξ.ofLp =
      ∑ i : Fin nOut, (ξrow i).ofLp ⬝ᵥ S.mulVec (ξrow i).ofLp := blockDiagCov_quad_eq nOut S ξ.ofLp
  rw [hquad]; congr 1
  simp only [Complex.ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib]

private theorem continuousOn_integral_blockDiagCov_multivariateGaussian (nOut : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ (Fin nOut × ι) → ℝ} (hg_cont : Continuous g)
    {B : ℝ} (hB_nn : 0 ≤ B) (hg_bd : ∀ v, |g v| ≤ B) :
    ContinuousOn
      (fun M : ι → ι → ℝ ↦
        ∫ v, g v ∂multivariateGaussian 0 (blockDiagCov nOut (Matrix.of M)))
      {M : ι → ι → ℝ | (Matrix.of M).PosSemidef} := by
  have hcont_block : Continuous (fun M : ι → ι → ℝ ↦ blockDiagCov nOut (Matrix.of M)) := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    simp only [blockDiagCov_apply, Matrix.of_apply]
    split_ifs
    · exact (continuous_apply q.2).comp (continuous_apply p.2)
    · exact continuous_const
  exact (continuousOn_integral_multivariateGaussian_of_continuous (ι := Fin nOut × ι)
    (C := B) (k := 0) hg_cont fun v ↦ (hg_bd v).trans (by simp; linarith)).comp
    hcont_block.continuousOn fun M hM ↦ blockDiagCov_posSemidef nOut hM

private theorem preActOutBlock_eq_preActMatrix (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ)
    (w : Fin d → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    preActOutBlock σ C_W n₀ nOut w x = preActMatrix σ C_W w x := rfl

end BlockDiagGaussian

/-! ### 4. General-weights finite-dimensional distributions and conditional covariance limits -/

section GeneralWeightsFDD

/-- Pushforward of `netMeasure` by any map is a probability measure when both `μ₁` and `μDeep`
satisfy `IsCenteredUnitVarAllMoments`. -/
theorem isProbabilityMeasure_map_netMeasure_of_allMoments {μ₁ μDeep : Measure ℝ}
    (hμ₁ : IsCenteredUnitVarAllMoments μ₁) (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    (C_b : ℝ≥0) {L : ℕ} (n : Fin (L + 2) → ℕ) {α : Type*} [MeasurableSpace α]
    (f : NetParams n → α) :
    IsProbabilityMeasure ((netMeasure μ₁ μDeep C_b n).map f) := by
  have := hμDeep.isProbabilityMeasure
  exact isProbabilityMeasure_map_netMeasure hμ₁ C_b n f

private lemma one_add_pow_sq_le (x : ℝ) (k : ℕ) : (1 + x ^ k) ^ 2 ≤ 4 * (1 + x ^ (2 * k)) := by
  have h2k : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  nlinarith [sq_nonneg (x ^ k - 1), h2k]

private theorem exists_uniform_kernelEntry_pow_bound
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut L : ℕ)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Fin L → ℕ), (∀ l, 0 < u l) → ∀ (i : Fin nOut),
      ∫ θ, |((C_b : ℝ) + C_W * σ (preActOut σ C_W n₀ nOut u x θ i α) *
          σ (preActOut σ C_W n₀ nOut u x θ i β))| ^ p
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut u)) ≤ M := by
  let := Fintype.ofFinite ι
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  obtain ⟨Cσ, kσ, hCσ, hσ_bd⟩ := hσ.exists_nat_poly_bound
  have hT : IsCompact (Set.range x) := (Set.finite_range x).isCompact
  obtain ⟨M_mom, _, hM_bd⟩ := exists_uniform_moment_bound_netMeasure hσ hμ₁ hμDeep hCW C_b
    (nOut := nOut) (L := L) hT (2 * p * kσ)
  set A : ℝ := (C_b : ℝ) + C_W * Cσ ^ 2 * 4
  refine ⟨(3 * A) ^ p * (1 + 2 * M_mom), by positivity, fun u hu i ↦ ?_⟩
  let P := netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut u)
  let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)
  obtain ⟨_, _, hφ_meas, hφ_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
  have hL_p : Integrable (fun θ ↦ |φ (preActOut σ C_W n₀ nOut u x θ i)| ^ p) P := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact ((memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b (fullWidths n₀ nOut u) x
        (i.cast (fullWidths_last n₀ nOut u).symm) hφ_meas hφ_bd p).integrable_norm_pow hp).congr
        (.of_forall fun _ ↦ rfl)
  have hint_pow : ∀ γ : ι, Integrable (fun θ ↦
      |preActOut σ C_W n₀ nOut u x θ i γ| ^ (2 * p * kσ)) P := fun γ ↦ by
    rcases eq_or_ne (2 * p * kσ) 0 with h0 | h0
    · simp [h0]
    · exact ((memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b (fullWidths n₀ nOut u) (x γ)
        (i.cast (fullWidths_last n₀ nOut u).symm) (2 * p * kσ)).integrable_norm_pow h0).congr
        (.of_forall fun _ ↦ rfl)
  have hpt : ∀ θ, |φ (preActOut σ C_W n₀ nOut u x θ i)| ^ p ≤
      (3 * A) ^ p * (1 + |preActOut σ C_W n₀ nOut u x θ i α| ^ (2 * p * kσ) +
        |preActOut σ C_W n₀ nOut u x θ i β| ^ (2 * p * kσ)) := fun θ ↦ by
    set a := |preActOut σ C_W n₀ nOut u x θ i α|
    set b := |preActOut σ C_W n₀ nOut u x θ i β|
    have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _
    have hprod : (1 + a ^ kσ) * (1 + b ^ kσ) ≤ 4 * (1 + a ^ (2 * kσ) + b ^ (2 * kσ)) := by
      nlinarith [sq_nonneg ((1 + a ^ kσ) - (1 + b ^ kσ)), one_add_pow_sq_le a kσ,
        one_add_pow_sq_le b kσ, pow_nonneg ha (2 * kσ), pow_nonneg hb (2 * kσ)]
    have hφ_le : |φ (preActOut σ C_W n₀ nOut u x θ i)| ≤ A * (1 + a ^ (2 * kσ) + b ^ (2 * kσ)) := by
      calc |φ (preActOut σ C_W n₀ nOut u x θ i)|
          ≤ (C_b : ℝ) + C_W * |σ (preActOut σ C_W n₀ nOut u x θ i α)| *
              |σ (preActOut σ C_W n₀ nOut u x θ i β)| :=
            (abs_add_le _ _).trans (by
              rw [abs_of_nonneg C_b.coe_nonneg, abs_mul, abs_mul, abs_of_nonneg hCW])
        _ ≤ (C_b : ℝ) + C_W * (Cσ * (1 + a ^ kσ)) * (Cσ * (1 + b ^ kσ)) := by
            gcongr <;> exact hσ_bd _
        _ = (C_b : ℝ) + (C_W * Cσ ^ 2) * ((1 + a ^ kσ) * (1 + b ^ kσ)) := by ring
        _ ≤ (C_b : ℝ) + (C_W * Cσ ^ 2) * (4 * (1 + a ^ (2 * kσ) + b ^ (2 * kσ))) := by gcongr
        _ ≤ A * (1 + a ^ (2 * kσ) + b ^ (2 * kσ)) := by
            dsimp only [A]
            nlinarith [pow_nonneg ha (2 * kσ), pow_nonneg hb (2 * kσ), C_b.coe_nonneg]
    set m := max (1 : ℝ) (max (a ^ (2 * kσ)) (b ^ (2 * kσ)))
    have hm_le : m ^ p ≤ 1 + a ^ (2 * p * kσ) + b ^ (2 * p * kσ) := by
      have hpa : (a ^ (2 * kσ)) ^ p = a ^ (2 * p * kσ) := by rw [← pow_mul]; ring_nf
      have hpb : (b ^ (2 * kσ)) ^ p = b ^ (2 * p * kσ) := by rw [← pow_mul]; ring_nf
      rcases le_total 1 (max (a ^ (2 * kσ)) (b ^ (2 * kσ))) with h | h
      · rw [show m = max (a ^ (2 * kσ)) (b ^ (2 * kσ)) from max_eq_right h]
        rcases le_total (a ^ (2 * kσ)) (b ^ (2 * kσ)) with hab | hab
        · rw [max_eq_right hab, hpb]; linarith [pow_nonneg ha (2 * p * kσ)]
        · rw [max_eq_left hab, hpa]; linarith [pow_nonneg hb (2 * p * kσ)]
      · rw [show m = 1 from max_eq_left h, one_pow]
        linarith [pow_nonneg ha (2 * p * kσ), pow_nonneg hb (2 * p * kσ)]
    have hsum_le : 1 + a ^ (2 * kσ) + b ^ (2 * kσ) ≤ 3 * m := by
      linarith [le_max_left (1 : ℝ) (max (a ^ (2 * kσ)) (b ^ (2 * kσ))),
        (le_max_left (a ^ (2 * kσ)) (b ^ (2 * kσ))).trans
          (le_max_right (1 : ℝ) (max (a ^ (2 * kσ)) (b ^ (2 * kσ)))),
        (le_max_right (a ^ (2 * kσ)) (b ^ (2 * kσ))).trans
          (le_max_right (1 : ℝ) (max (a ^ (2 * kσ)) (b ^ (2 * kσ))))]
    calc |φ (preActOut σ C_W n₀ nOut u x θ i)| ^ p
        ≤ (A * (1 + a ^ (2 * kσ) + b ^ (2 * kσ))) ^ p := pow_le_pow_left₀ (abs_nonneg _) hφ_le p
      _ = A ^ p * (1 + a ^ (2 * kσ) + b ^ (2 * kσ)) ^ p := mul_pow A _ p
      _ ≤ A ^ p * (3 * m) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le p) (by positivity)
      _ = (3 * A) ^ p * m ^ p := by rw [mul_pow, mul_pow]; ring
      _ ≤ (3 * A) ^ p * (1 + a ^ (2 * p * kσ) + b ^ (2 * p * kσ)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
  have h1a : Integrable (fun θ ↦ 1 + |preActOut σ C_W n₀ nOut u x θ i α| ^ (2 * p * kσ)) P :=
    (integrable_const (1 : ℝ)).add (hint_pow α)
  calc ∫ θ, |φ (preActOut σ C_W n₀ nOut u x θ i)| ^ p ∂P
      ≤ ∫ θ, (3 * A) ^ p * (1 + |preActOut σ C_W n₀ nOut u x θ i α| ^ (2 * p * kσ) +
          |preActOut σ C_W n₀ nOut u x θ i β| ^ (2 * p * kσ)) ∂P :=
        integral_mono hL_p ((h1a.add (hint_pow β)).const_mul _) hpt
    _ = (3 * A) ^ p * (1 + ∫ θ, |preActOut σ C_W n₀ nOut u x θ i α| ^ (2 * p * kσ) ∂P +
          ∫ θ, |preActOut σ C_W n₀ nOut u x θ i β| ^ (2 * p * kσ) ∂P) := by
        rw [integral_const_mul, integral_add h1a (hint_pow β),
          integral_add (integrable_const (1 : ℝ)) (hint_pow α), integral_const,
          probReal_univ, one_smul]
    _ ≤ (3 * A) ^ p * (1 + M_mom + M_mom) := by
        gcongr; exacts [hM_bd u hu ⟨x α, ⟨α, rfl⟩⟩ i, hM_bd u hu ⟨x β, ⟨β, rfl⟩⟩ i]
    _ = (3 * A) ^ p * (1 + 2 * M_mom) := by ring

private theorem variance_avg_eq_of_exchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) (Y : Fin m → Ω → ℝ)
    (hY : ∀ j, MemLp (Y j) 2 P) {μ v c : ℝ}
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = μ)
    (hdiag : ∀ j, ∫ ω, (Y j ω - μ) ^ 2 ∂P = v)
    (hoff : ∀ {i j : Fin m}, i ≠ j → ∫ ω, (Y i ω - μ) * (Y j ω - μ) ∂P = c) :
    variance (fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Y j ω) P =
      (m : ℝ)⁻¹ * v + (1 - (m : ℝ)⁻¹) * c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL2 : MemLp (fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Y j ω) 2 P :=
    (memLp_finsetSum _ fun j _ ↦ hY j).const_mul _
  have havg_mean : ∫ ω, (m : ℝ)⁻¹ * ∑ j : Fin m, Y j ω ∂P = μ := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hY j).integrable one_le_two]
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  have hexp : ∀ ω, ((m : ℝ)⁻¹ * ∑ j : Fin m, Y j ω - μ) ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, (Y i ω - μ) * (Y j ω - μ) := fun ω ↦ by
    have hs : (m : ℝ)⁻¹ * ∑ j : Fin m, (Y j ω - μ) = (m : ℝ)⁻¹ * ∑ j : Fin m, Y j ω - μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    rw [← hs, mul_pow, pow_two (∑ j : Fin m, (Y j ω - μ)), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hpair : ∀ i j : Fin m, Integrable (fun ω ↦ (Y i ω - μ) * (Y j ω - μ)) P :=
    fun i j ↦ ((hY i).sub (memLp_const μ)).integrable_mul ((hY j).sub (memLp_const μ))
  rw [variance_eq_integral hL2.aemeasurable, havg_mean]; simp_rw [hexp]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair i j]
  have hrow : ∀ i : Fin m,
      ∫ ω, ∑ j : Fin m, (Y i ω - μ) * (Y j ω - μ) ∂P = v + ((m : ℝ) - 1) * c := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hpair i j]
    have hsplit : ∑ j : Fin m, ∫ ω, (Y i ω - μ) * (Y j ω - μ) ∂P =
        ∑ j : Fin m, ((if i = j then (v - c) else 0) + c) := Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hij
      · subst hij; simpa only [sq, sub_add_cancel] using hdiag i
      · simp [hoff hij]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

private theorem memLp_condCovMatrix_general_entry {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {d n₀ nOut : ℕ} (w : Fin d → ℕ)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    MemLp (fun θ₁ ↦ condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ₁ x α β) 2
      (netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) := by
  let := Fintype.ofFinite ι
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  obtain ⟨_, _, hg_meas, hg_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
  by_cases h0 : nOut = 0
  · have hconst : (fun θ₁ ↦ condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ₁ x α β) =
        fun _ ↦ (C_b : ℝ) := funext fun θ₁ ↦ (condCovMatrix_apply σ C_W C_b
      (fullWidths n₀ nOut w) θ₁ x α β).trans (by simp [fullWidths_last, h0])
    rw [hconst]; exact memLp_const (C_b : ℝ)
  · have hw_pos : 0 < fullWidths n₀ nOut w (Fin.last (d + 1)) := by
      rw [fullWidths_last]; exact Nat.pos_of_ne_zero h0
    refine (memLp_collectiveObs hσ hμ₁ hμDeep C_W C_b
      (fullWidths n₀ nOut w) x hg_meas hg_bd 2).ae_eq (.of_forall fun θ₁ ↦ ?_)
    exact (condCovMatrix_eq_collectiveObs σ C_W C_b (fullWidths n₀ nOut w) hw_pos θ₁ x α β).symm

private theorem condCovMatrix_dist_init_eq_n1' (σ : ℝ → ℝ) (μ₁ μDeep : Measure ℝ) (C_W : ℝ)
    (C_b : ℝ≥0) (n₀ nOut d : ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (ε : ℝ) (K : Matrix ι ι ℝ) (w : Fin (d + 1) → ℕ) :
    (netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))
      {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β) (fun α β ↦ K α β)} =
    (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w)))
      {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b
        (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β) (fun α β ↦ K α β)} := by
  let F : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → ℝ≥0∞ := fun n hn0 ↦
    (netMeasure μ₁ μDeep C_b n) {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b n θ₁
      (fun γ ↦ WithLp.toLp 2 fun l ↦ x γ (l.cast hn0)) α β) (fun α β ↦ K α β)}
  have hnm := init_fullWidths_succ n₀ nOut w
  change F (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _) =
    F (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero])
  congr 1; exact hnm.symm

private theorem kernelEntry_integral_multivariateGaussian {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    ∫ z : EuclideanSpace ℝ ι, ((C_b : ℝ) + C_W * σ (z α) * σ (z β))
        ∂multivariateGaussian 0 (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x) =
      nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β) := by
  rw [nngpKernel_succ_eq_integral_multivariateGaussian hσ hμ₁ hCW C_b n₀ d x α β]
  have hint := integrable_sigma_mul_sigma_multivariateGaussian hσ
    (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x) α β
  rw [show (fun z : EuclideanSpace ℝ ι ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)) =
      fun z ↦ (C_b : ℝ) + C_W * (σ (z α) * σ (z β)) from funext fun z ↦ by ring,
    integral_add (integrable_const _) (hint.const_mul C_W), integral_const, integral_const_mul,
    probReal_univ, one_smul]

private theorem kernelEntry_mean_and_pair_tendsto_of_ih
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι)
    (ih : ∀ nOut' : ℕ,
      let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
      let toBlock : (Fin nOut' → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut' × ι) :=
        fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
      let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut' × ι)) :=
        ⟨(Measure.pi fun _ : Fin nOut' ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
      let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut' × ι)) :=
        fun u ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut' u)).map
            (preActOutBlock σ C_W n₀ nOut' u x),
          isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b
            (fullWidths n₀ nOut' u) _⟩
      Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim)) :
    let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)
    Tendsto (fun u : Fin (d + 1) → ℕ ↦
      ∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0) ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)))
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β))) ∧
    Tendsto (fun u : Fin (d + 1) → ℕ ↦
      ∫ θ, φ (preActOut σ C_W n₀ 2 u x θ 0) * φ (preActOut σ C_W n₀ 2 u x θ 1)
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)))
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β) ^ 2)) := by
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  intro φ
  let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
  have hK_psd : K.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ d x
  have hφ_cont : Continuous φ := continuous_const.add ((continuous_const.mul
    (hσ.continuous.comp (PiLp.continuous_apply 2 _ α))).mul
    (hσ.continuous.comp (PiLp.continuous_apply 2 _ β)))
  obtain ⟨Cφ, kφ, hφ_meas, hφ_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
  have hCφ : 0 ≤ Cφ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ_bd 0)) (by positivity)
  have hrow_bd : ∀ {nOut' : ℕ} (r : Fin nOut') (v : EuclideanSpace ℝ (Fin nOut' × ι)),
      |φ (WithLp.toLp 2 fun γ ↦ v (r, γ))| ≤ Cφ * (1 + ‖v‖ ^ kφ) := fun {nOut'} r v ↦ by
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 fun γ ↦ v (r, γ)
    have hz_le : ‖z‖ ≤ ‖v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg v), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j : Fin nOut' ↦ ∑ γ : ι, v (j, γ) ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun γ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    exact (hφ_bd z).trans (by gcongr)
  constructor
  · let toBlock1 : (Fin 1 → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin 1 × ι) :=
      fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
    let φ₁ : EuclideanSpace ℝ (Fin 1 × ι) → ℝ :=
      fun v ↦ (C_b : ℝ) + C_W * σ (v (0, α)) * σ (v (0, β))
    have hφ₁_cont : Continuous φ₁ := continuous_const.add ((continuous_const.mul
      (hσ.continuous.comp (PiLp.continuous_apply 2 _ (0, α)))).mul
      (hσ.continuous.comp (PiLp.continuous_apply 2 _ (0, β))))
    obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := exists_uniform_kernelEntry_pow_bound hσ hμ₁ hμDeep hCW C_b
      n₀ 1 (d + 1) x α β 2
    have hbdd1 : ∃ M : ℝ, 0 ≤ M ∧
        (∀ᶠ u in widthsFilter (d + 1),
          Integrable (fun v ↦ φ₁ v ^ 2) ((netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)).map
            (preActOutBlock σ C_W n₀ 1 u x)) ∧
          ∫ v, φ₁ v ^ 2 ∂((netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)).map
            (preActOutBlock σ C_W n₀ 1 u x)) ≤ M) ∧
        Integrable (fun v ↦ φ₁ v ^ 2)
          ((Measure.pi fun _ : Fin 1 ↦ multivariateGaussian 0 K).map toBlock1) := by
      refine ⟨M₂, hM₂_nn, (eventually_pos_widthsFilter (d + 1)).mono fun u hu ↦ ?_, ?_⟩
      · let P1 := netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)
        have hsq_int : Integrable (fun θ ↦ φ (preActOut σ C_W n₀ 1 u x θ 0) ^ 2) P1 :=
          ((memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b (fullWidths n₀ 1 u) x
            ((0 : Fin 1).cast (fullWidths_last n₀ 1 u).symm) hφ_meas hφ_bd 2).integrable_norm_pow
            two_ne_zero).congr (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs]; rfl)
        have hm : AEMeasurable (preActOutBlock σ C_W n₀ 1 u x) P1 :=
          (measurable_preActOutBlock hσ.measurable C_W n₀ 1 u x).aemeasurable
        have hf1 : AEStronglyMeasurable (fun v ↦ φ₁ v ^ 2)
            (P1.map (preActOutBlock σ C_W n₀ 1 u x)) := (hφ₁_cont.pow 2).aestronglyMeasurable
        refine ⟨(integrable_map_measure hf1 hm).mpr hsq_int, ?_⟩
        change ∫ v, φ₁ v ^ 2 ∂(P1.map (preActOutBlock σ C_W n₀ 1 u x)) ≤ M₂
        rw [integral_map hm hf1]
        have hbd := hM₂_bd u hu 0; simp only [sq_abs] at hbd; exact hbd
      · rw [map_toBlock_pi_multivariateGaussian 1 hK_psd]
        refine integrable_of_polyBound_multivariateGaussian (C := 4 * Cφ ^ 2) (k := 2 * kφ)
          (hφ₁_cont.pow 2).aestronglyMeasurable fun v ↦ by
          rw [abs_pow]
          calc |φ₁ v| ^ 2 ≤ (Cφ * (1 + ‖v‖ ^ kφ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hrow_bd (0 : Fin 1) v) 2
            _ ≤ 4 * Cφ ^ 2 * (1 + ‖v‖ ^ (2 * kφ)) := by
                rw [mul_pow]; nlinarith [one_add_pow_sq_le ‖v‖ kφ, sq_nonneg Cφ]
    have ht := tendsto_integral_of_tendsto_probabilityMeasure_of_bdd_sq (ih 1) hφ₁_cont hbdd1
    have hlim : ∫ v, φ₁ v ∂((Measure.pi fun _ : Fin 1 ↦ multivariateGaussian 0 K).map toBlock1) =
        nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β) := by
      rw [integral_map (continuous_toBlock 1 ι).measurable.aemeasurable
        hφ₁_cont.aestronglyMeasurable]
      have h1 : ∫ z : Fin 1 → EuclideanSpace ℝ ι, φ (z 0)
          ∂(Measure.pi fun _ : Fin 1 ↦ multivariateGaussian 0 K) =
          ∫ z : EuclideanSpace ℝ ι, φ z ∂multivariateGaussian 0 K := by
        conv_rhs =>
          rw [← (measurePreserving_eval (fun _ : Fin 1 ↦ multivariateGaussian 0 K) 0).map_eq]
        rw [integral_map (measurable_pi_apply 0).aemeasurable hφ_cont.aestronglyMeasurable]
      exact h1.trans (kernelEntry_integral_multivariateGaussian hσ hμ₁ hCW C_b n₀ d x α β)
    rw [← hlim]; refine ht.congr fun u ↦ ?_
    change ∫ v, φ₁ v ∂((netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)).map
      (preActOutBlock σ C_W n₀ 1 u x)) = _
    rw [integral_map (measurable_preActOutBlock hσ.measurable C_W n₀ 1 u x).aemeasurable
      hφ₁_cont.aestronglyMeasurable]; rfl
  · let toBlock2 : (Fin 2 → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin 2 × ι) :=
      fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
    let φ₂ : EuclideanSpace ℝ (Fin 2 × ι) → ℝ := fun v ↦
      ((C_b : ℝ) + C_W * σ (v (0, α)) * σ (v (0, β))) *
      ((C_b : ℝ) + C_W * σ (v (1, α)) * σ (v (1, β)))
    have hφ₂_cont : Continuous φ₂ := by
      have hr : ∀ r : Fin 2, Continuous (fun v : EuclideanSpace ℝ (Fin 2 × ι) ↦
          (C_b : ℝ) + C_W * σ (v (r, α)) * σ (v (r, β))) := fun r ↦ continuous_const.add
        ((continuous_const.mul (hσ.continuous.comp (PiLp.continuous_apply 2 _ (r, α)))).mul
          (hσ.continuous.comp (PiLp.continuous_apply 2 _ (r, β))))
      exact (hr 0).mul (hr 1)
    obtain ⟨M₄, hM₄_nn, hM₄_bd⟩ := exists_uniform_kernelEntry_pow_bound hσ hμ₁ hμDeep hCW C_b
      n₀ 2 (d + 1) x α β 4
    have hbdd2 : ∃ M : ℝ, 0 ≤ M ∧
        (∀ᶠ u in widthsFilter (d + 1),
          Integrable (fun v ↦ φ₂ v ^ 2) ((netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)).map
            (preActOutBlock σ C_W n₀ 2 u x)) ∧
          ∫ v, φ₂ v ^ 2 ∂((netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)).map
            (preActOutBlock σ C_W n₀ 2 u x)) ≤ M) ∧
        Integrable (fun v ↦ φ₂ v ^ 2)
          ((Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 K).map toBlock2) := by
      refine ⟨M₄, hM₄_nn, (eventually_pos_widthsFilter (d + 1)).mono fun u hu ↦ ?_, ?_⟩
      · let P2 := netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)
        have h4 : ∀ r : Fin 2, Integrable (fun θ ↦ |φ (preActOut σ C_W n₀ 2 u x θ r)| ^ 4) P2 :=
          fun r ↦ ((memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b (fullWidths n₀ 2 u) x
            (r.cast (fullWidths_last n₀ 2 u).symm) hφ_meas hφ_bd 4).integrable_norm_pow
            (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun _ ↦ rfl)
        have hpt2 : ∀ θ, (φ (preActOut σ C_W n₀ 2 u x θ 0) *
            φ (preActOut σ C_W n₀ 2 u x θ 1)) ^ 2 ≤
            (|φ (preActOut σ C_W n₀ 2 u x θ 0)| ^ 4 +
              |φ (preActOut σ C_W n₀ 2 u x θ 1)| ^ 4) / 2 := fun θ ↦ by
          rw [mul_pow, ← sq_abs (φ (preActOut σ C_W n₀ 2 u x θ 0)),
            ← sq_abs (φ (preActOut σ C_W n₀ 2 u x θ 1))]
          nlinarith [sq_nonneg (|φ (preActOut σ C_W n₀ 2 u x θ 0)| ^ 2 -
            |φ (preActOut σ C_W n₀ 2 u x θ 1)| ^ 2)]
        have hsq_int : Integrable (fun θ ↦ (φ (preActOut σ C_W n₀ 2 u x θ 0) *
            φ (preActOut σ C_W n₀ 2 u x θ 1)) ^ 2) P2 :=
          (((h4 0).add (h4 1)).div_const 2).mono' ((hφ₂_cont.pow 2).measurable.comp
            (measurable_preActOutBlock hσ.measurable C_W n₀ 2 u x)).aestronglyMeasurable
            (.of_forall fun θ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 θ)
        have hm : AEMeasurable (preActOutBlock σ C_W n₀ 2 u x) P2 :=
          (measurable_preActOutBlock hσ.measurable C_W n₀ 2 u x).aemeasurable
        have hf2 : AEStronglyMeasurable (fun v ↦ φ₂ v ^ 2)
            (P2.map (preActOutBlock σ C_W n₀ 2 u x)) := (hφ₂_cont.pow 2).aestronglyMeasurable
        refine ⟨(integrable_map_measure hf2 hm).mpr hsq_int, ?_⟩
        change ∫ v, φ₂ v ^ 2 ∂(P2.map (preActOutBlock σ C_W n₀ 2 u x)) ≤ M₄
        rw [integral_map hm hf2]
        calc ∫ θ, (φ (preActOut σ C_W n₀ 2 u x θ 0) * φ (preActOut σ C_W n₀ 2 u x θ 1)) ^ 2 ∂P2
            ≤ ∫ θ, (|φ (preActOut σ C_W n₀ 2 u x θ 0)| ^ 4 +
                |φ (preActOut σ C_W n₀ 2 u x θ 1)| ^ 4) / 2 ∂P2 :=
              integral_mono hsq_int (((h4 0).add (h4 1)).div_const 2) hpt2
          _ = (∫ θ, |φ (preActOut σ C_W n₀ 2 u x θ 0)| ^ 4 ∂P2 +
                ∫ θ, |φ (preActOut σ C_W n₀ 2 u x θ 1)| ^ 4 ∂P2) / 2 := by
              rw [integral_div, integral_add (h4 0) (h4 1)]
          _ ≤ M₄ := by linarith [hM₄_bd u hu 0, hM₄_bd u hu 1]
      · rw [map_toBlock_pi_multivariateGaussian 2 hK_psd]
        refine integrable_of_polyBound_multivariateGaussian (C := 64 * Cφ ^ 4) (k := 4 * kφ)
          (hφ₂_cont.pow 2).aestronglyMeasurable fun v ↦ ?_
        rw [abs_pow]
        have h1 : |φ₂ v| ≤ 4 * Cφ ^ 2 * (1 + ‖v‖ ^ (2 * kφ)) := by
          rw [show |φ₂ v| = |φ (WithLp.toLp 2 fun γ ↦ v (0, γ))| *
              |φ (WithLp.toLp 2 fun γ ↦ v (1, γ))| from abs_mul _ _]
          calc _ ≤ (Cφ * (1 + ‖v‖ ^ kφ)) * (Cφ * (1 + ‖v‖ ^ kφ)) :=
                mul_le_mul (hrow_bd (0 : Fin 2) v) (hrow_bd (1 : Fin 2) v) (abs_nonneg _)
                  (by positivity)
            _ ≤ 4 * Cφ ^ 2 * (1 + ‖v‖ ^ (2 * kφ)) := by
                nlinarith [one_add_pow_sq_le ‖v‖ kφ, sq_nonneg Cφ]
        have hsq4 : (1 + ‖v‖ ^ (2 * kφ)) ^ 2 ≤ 4 * (1 + ‖v‖ ^ (4 * kφ)) := by
          simpa only [show 2 * (2 * kφ) = 4 * kφ by ring] using one_add_pow_sq_le ‖v‖ (2 * kφ)
        calc |φ₂ v| ^ 2 ≤ (4 * Cφ ^ 2 * (1 + ‖v‖ ^ (2 * kφ))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ ≤ 64 * Cφ ^ 4 * (1 + ‖v‖ ^ (4 * kφ)) := by nlinarith [sq_nonneg (Cφ ^ 2)]
    have ht := tendsto_integral_of_tendsto_probabilityMeasure_of_bdd_sq (ih 2) hφ₂_cont hbdd2
    have hlim : ∫ v, φ₂ v ∂((Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 K).map toBlock2) =
        nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β) ^ 2 := by
      rw [integral_map (continuous_toBlock 2 ι).measurable.aemeasurable
        hφ₂_cont.aestronglyMeasurable]
      have hprod : (fun z : Fin 2 → EuclideanSpace ℝ ι ↦ φ₂ (toBlock2 z)) =
          fun z ↦ ∏ r : Fin 2, φ (z r) :=
        funext fun z ↦ by simp [φ₂, φ, toBlock2, Fin.prod_univ_two]
      rw [hprod, integral_fintype_prod_eq_prod (fun (_ : Fin 2) (u : EuclideanSpace ℝ ι) ↦ φ u)]
      simp only [Fin.prod_univ_two, ← sq]
      exact congrArg (· ^ 2) (kernelEntry_integral_multivariateGaussian hσ hμ₁ hCW C_b n₀ d x α β)
    rw [← hlim]; refine ht.congr fun u ↦ ?_
    change ∫ v, φ₂ v ∂((netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)).map
      (preActOutBlock σ C_W n₀ 2 u x)) = _
    rw [integral_map (measurable_preActOutBlock hσ.measurable C_W n₀ 2 u x).aemeasurable
      hφ₂_cont.aestronglyMeasurable]; rfl

private theorem condCovMatrix_step_of_fdd_prev
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (ih : ∀ nOut' : ℕ,
      let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
      let toBlock : (Fin nOut' → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut' × ι) :=
        fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
      let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut' × ι)) :=
        ⟨(Measure.pi fun _ : Fin nOut' ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
      let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut' × ι)) :=
        fun u ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut' u)).map
            (preActOutBlock σ C_W n₀ nOut' u x),
          isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b
            (fullWidths n₀ nOut' u) _⟩
      Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim)) :
    (∀ α β : ι,
      Tendsto (fun w : Fin (d + 2) → ℕ ↦
        ∫ θ₁, condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β
          ∂(netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))))
        (widthsFilter (d + 2)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β))) ∧
      Tendsto (fun w : Fin (d + 2) → ℕ ↦
        variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
          (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))))
        (widthsFilter (d + 2)) (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun w : Fin (d + 2) → ℕ ↦
      (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w)))
        {θ₁ | ε < dist
          (fun α β ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ (d + 1) x α β)})
      (widthsFilter (d + 2)) (𝓝 0)) := by
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  let n1 : (Fin (d + 2) → ℕ) → Fin (d + 3) → ℕ :=
    fun w ↦ fullWidths n₀ (w (Fin.last (d + 1))) (Fin.init w)
  have hentry : ∀ α β : ι,
      Tendsto (fun w : Fin (d + 2) → ℕ ↦
        ∫ θ₁, condCovMatrix σ C_W C_b (n1 w) θ₁ x α β ∂(netMeasure μ₁ μDeep C_b (n1 w)))
        (widthsFilter (d + 2)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β))) ∧
      Tendsto (fun w : Fin (d + 2) → ℕ ↦
        variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β)
          (netMeasure μ₁ μDeep C_b (n1 w)))
        (widthsFilter (d + 2)) (𝓝 0) := fun α β ↦ by
    let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)
    have hφ_cont : Continuous φ := continuous_const.add ((continuous_const.mul
      (hσ.continuous.comp (PiLp.continuous_apply 2 _ α))).mul
      (hσ.continuous.comp (PiLp.continuous_apply 2 _ β)))
    obtain ⟨_, _, hφ_meas, hφ_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
    obtain ⟨hmean1, hpair2⟩ :=
      kernelEntry_mean_and_pair_tendsto_of_ih hσ hμ₁ hμDeep hCW C_b n₀ d x α β ih
    obtain ⟨M₂, _, hM₂_bd⟩ := exists_uniform_kernelEntry_pow_bound hσ hμ₁ hμDeep hCW C_b
      n₀ 1 (d + 1) x α β 2
    have hmean_n1 : Tendsto (fun w : Fin (d + 2) → ℕ ↦
        ∫ θ₁, condCovMatrix σ C_W C_b (n1 w) θ₁ x α β ∂(netMeasure μ₁ μDeep C_b (n1 w)))
        (widthsFilter (d + 2)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β))) := by
      refine (hmean1.comp (tendsto_widthsFilter_init (d + 1))).congr' ?_
      filter_upwards [(tendsto_widthsFilter_last (d + 1)).eventually (eventually_gt_atTop 0)]
        with w hw
      have hw_last : 0 < n1 w (Fin.last (d + 2)) := by
        dsimp only [n1]; rw [fullWidths_last]; exact hw
      have hcol : ∫ θ₁, condCovMatrix σ C_W C_b (n1 w) θ₁ x α β ∂(netMeasure μ₁ μDeep C_b (n1 w)) =
          ∫ θ₁, φ (preActOut σ C_W n₀ (w (Fin.last (d + 1))) (Fin.init w) x θ₁ ⟨0, hw⟩)
            ∂(netMeasure μ₁ μDeep C_b (n1 w)) := by
        simp_rw [condCovMatrix_eq_collectiveObs σ C_W C_b (n1 w) hw_last _ x α β]
        exact integral_collectiveObs_eq_row hσ hμ₁ hμDeep C_W C_b (n1 w) hw_last x hφ_meas hφ_bd
      rw [hcol]
      have hmap1 := map_preActOut_row_eq_width_one hσ.measurable C_W μ₁ μDeep C_b n₀
        (w (Fin.last (d + 1))) hw (Fin.init w) x
      have hm_m := (measurable_pi_iff.mp
        (measurable_preActOut hσ.measurable C_W n₀ (w (Fin.last (d + 1))) (Fin.init w) x)) ⟨0, hw⟩
      have hm_1 := (measurable_pi_iff.mp
        (measurable_preActOut hσ.measurable C_W n₀ 1 (Fin.init w) x)) (0 : Fin 1)
      dsimp only [Function.comp_apply, n1]
      rw [← integral_map hm_1.aemeasurable hφ_cont.aestronglyMeasurable, ← hmap1,
        integral_map hm_m.aemeasurable hφ_cont.aestronglyMeasurable]
    have hcov_zero : Tendsto (fun u : Fin (d + 1) → ℕ ↦
        (∫ θ, φ (preActOut σ C_W n₀ 2 u x θ 0) * φ (preActOut σ C_W n₀ 2 u x θ 1)
          ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u))) -
        (∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0)
          ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u))) ^ 2)
        (widthsFilter (d + 1)) (𝓝 0) := by simpa only [sub_self] using hpair2.sub (hmean1.pow 2)
    have hvar_upper : Tendsto (fun w : Fin (d + 2) → ℕ ↦
        (w (Fin.last (d + 1)) : ℝ)⁻¹ * M₂ + (1 - (w (Fin.last (d + 1)) : ℝ)⁻¹) *
          ((∫ θ, φ (preActOut σ C_W n₀ 2 (Fin.init w) x θ 0) *
              φ (preActOut σ C_W n₀ 2 (Fin.init w) x θ 1)
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 (Fin.init w)))) -
          (∫ θ, φ (preActOut σ C_W n₀ 1 (Fin.init w) x θ 0)
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 (Fin.init w)))) ^ 2))
        (widthsFilter (d + 2)) (𝓝 0) := by
      have hinv : Tendsto (fun w : Fin (d + 2) → ℕ ↦ (w (Fin.last (d + 1)) : ℝ)⁻¹)
          (widthsFilter (d + 2)) (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_widthsFilter_last (d + 1)))
      have ht1 : Tendsto (fun w : Fin (d + 2) → ℕ ↦ (w (Fin.last (d + 1)) : ℝ)⁻¹ * M₂)
          (widthsFilter (d + 2)) (𝓝 0) := by simpa only [zero_mul] using hinv.mul_const M₂
      have ht2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
        (hcov_zero.comp (tendsto_widthsFilter_init (d + 1)))
      simpa only [Function.comp_apply, sub_zero, one_mul, mul_zero, add_zero] using ht1.add ht2
    refine ⟨hmean_n1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_upper
      (.of_forall fun _ ↦ variance_nonneg _ _) ?_⟩
    filter_upwards [(tendsto_widthsFilter_last (d + 1)).eventually (eventually_ge_atTop 2),
      (tendsto_widthsFilter_init (d + 1)).eventually (eventually_pos_widthsFilter (d + 1))]
      with w hw2 hu_pos
    let m := w (Fin.last (d + 1)); let u := Fin.init w
    have hm_pos : 0 < m := by omega
    have hw_last : 0 < n1 w (Fin.last (d + 2)) := by
      dsimp only [n1]; rw [fullWidths_last]; exact hm_pos
    let P := netMeasure μ₁ μDeep C_b (n1 w)
    let P1 := netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 u)
    let Y : Fin m → NetParams (n1 w) → ℝ := fun j θ₁ ↦ φ (preActOut σ C_W n₀ m u x θ₁ j)
    have hY_L2 : ∀ j, MemLp (Y j) 2 P := fun j ↦
      memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b (n1 w) x
        (j.cast (fullWidths_last n₀ m u).symm) hφ_meas hφ_bd 2
    let μ_u : ℝ := ∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0) ∂P1
    let v_u : ℝ := ∫ θ, (φ (preActOut σ C_W n₀ 1 u x θ 0) - μ_u) ^ 2 ∂P1
    let c_u : ℝ := (∫ θ, φ (preActOut σ C_W n₀ 2 u x θ 0) * φ (preActOut σ C_W n₀ 2 u x θ 1)
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u))) - μ_u ^ 2
    have hrow_map : ∀ j : Fin m, P.map (fun θ₁ ↦ preActOut σ C_W n₀ m u x θ₁ j) =
        P1.map (fun θ ↦ preActOut σ C_W n₀ 1 u x θ 0) := fun j ↦
      (identDistrib_preAct_row hσ.measurable C_W μ₁ μDeep C_b (n1 w) x
        (j.cast (fullWidths_last n₀ m u).symm)
        ((⟨0, hm_pos⟩ : Fin m).cast (fullWidths_last n₀ m u).symm)).map_eq.trans
        (map_preActOut_row_eq_width_one hσ.measurable C_W μ₁ μDeep C_b n₀ m hm_pos u x)
    have hm_row : ∀ j : Fin m, Measurable (fun θ₁ : NetParams (n1 w) ↦
        preActOut σ C_W n₀ m u x θ₁ j) := fun j ↦
      (measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ m u x)) j
    have hm_row1 := (measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ 1 u x)) 0
    have hY_mean : ∀ j : Fin m, ∫ θ₁, Y j θ₁ ∂P = μ_u := fun j ↦ by
      dsimp only [Y, μ_u]
      rw [← integral_map (hm_row j).aemeasurable hφ_cont.aestronglyMeasurable, hrow_map j,
        integral_map hm_row1.aemeasurable hφ_cont.aestronglyMeasurable]
    have hY_diag : ∀ j : Fin m, ∫ θ₁, (Y j θ₁ - μ_u) ^ 2 ∂P = v_u := fun j ↦ by
      dsimp only [Y, v_u]
      have hc : Continuous (fun z : EuclideanSpace ℝ ι ↦ (φ z - μ_u) ^ 2) :=
        (hφ_cont.sub continuous_const).pow 2
      rw [← integral_map (hm_row j).aemeasurable hc.aestronglyMeasurable, hrow_map j,
        integral_map hm_row1.aemeasurable hc.aestronglyMeasurable]
    have hY_off : ∀ {i j : Fin m}, i ≠ j →
        ∫ θ₁, (Y i θ₁ - μ_u) * (Y j θ₁ - μ_u) ∂P = c_u := fun {i j} hij ↦ by
      have hcov_eq : ∫ θ₁, (Y i θ₁ - μ_u) * (Y j θ₁ - μ_u) ∂P =
          ∫ θ₁, Y i θ₁ * Y j θ₁ ∂P - μ_u ^ 2 := by
        have h1 : cov[Y i, Y j; P] = ∫ θ₁, (Y i θ₁ - μ_u) * (Y j θ₁ - μ_u) ∂P := by
          simp only [covariance, hY_mean]
        rw [← h1, covariance_eq_sub (hY_L2 i) (hY_L2 j), hY_mean i, hY_mean j, ← sq]; rfl
      rw [hcov_eq]
      have hψ_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          φ p.1 * φ p.2) := (hφ_cont.comp continuous_fst).mul (hφ_cont.comp continuous_snd)
      have hm_p2 := ((measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ 2 u x))
        0).prodMk ((measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ 2 u x)) 1)
      have hprod_eq : ∫ θ₁, Y i θ₁ * Y j θ₁ ∂P =
          ∫ θ, φ (preActOut σ C_W n₀ 2 u x θ 0) * φ (preActOut σ C_W n₀ 2 u x θ 1)
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ 2 u)) := by
        rw [← integral_map ((hm_row i).prodMk (hm_row j)).aemeasurable
            hψ_cont.aestronglyMeasurable,
          map_preActOut_row_pair_eq_width_two hσ.measurable C_W μ₁ μDeep C_b n₀ m hij u x,
          integral_map hm_p2.aemeasurable hψ_cont.aestronglyMeasurable]
      rw [hprod_eq]
    have hvar_eq : variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β) P =
        (m : ℝ)⁻¹ * v_u + (1 - (m : ℝ)⁻¹) * c_u := by
      rw [show (fun θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β) =
          fun θ₁ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Y j θ₁ from funext fun θ₁ ↦ by
        rw [condCovMatrix_eq_collectiveObs σ C_W C_b (n1 w) hw_last θ₁ x α β,
          collectiveObs_fullWidths_eq_preActOut, one_div]]
      exact variance_avg_eq_of_exchangeable hw2 Y hY_L2 hY_mean hY_diag hY_off
    have hv_le : v_u ≤ M₂ := by
      have hL2_1 : MemLp (fun θ ↦ φ (preActOut σ C_W n₀ 1 u x θ 0)) 2 P1 :=
        memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b (fullWidths n₀ 1 u) x
          ((0 : Fin 1).cast (fullWidths_last n₀ 1 u).symm) hφ_meas hφ_bd 2
      have hv_eq : v_u = variance (fun θ ↦ φ (preActOut σ C_W n₀ 1 u x θ 0)) P1 :=
        (variance_eq_integral hL2_1.aemeasurable).symm
      rw [hv_eq, variance_eq_sub hL2_1]
      have hbd2 : ∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0) ^ 2 ∂P1 ≤ M₂ := by
        simpa only [sq_abs] using hM₂_bd u hu_pos 0
      change ∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0) ^ 2 ∂P1 - _ ^ 2 ≤ M₂
      nlinarith [sq_nonneg (∫ θ, φ (preActOut σ C_W n₀ 1 u x θ 0) ∂P1)]
    rw [hvar_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr (Nat.cast_nonneg m))) le_rfl
  refine ⟨fun α β ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨hm, hv⟩ := hentry α β
    exact ⟨hm.congr fun w ↦ (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ μDeep C_W C_b w x
        (fun M ↦ M α β)).2.1.symm,
      hv.congr fun w ↦ (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ μDeep C_W C_b w x
        (fun M ↦ M α β)).2.2.symm⟩
  · exact (matrix_inProb_of_entries (fun w ↦ netMeasure μ₁ μDeep C_b (n1 w))
      (fun w θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x)
      (nngpKernelMatrix σ μ₁ C_W C_b n₀ (d + 1) x)
      (fun α β ε' hε' ↦ by
        obtain ⟨hm, hv⟩ := hentry α β
        exact tendsto_inProb_of_tendsto_mean_variance (fun w ↦ netMeasure μ₁ μDeep C_b (n1 w))
          (fun w θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β)
          (fun w ↦ memLp_condCovMatrix_general_entry hσ hμ₁ hμDeep hCW C_b (Fin.init w) x α β)
          (nngpKernel σ μ₁ C_W C_b n₀ (d + 1) (x α) (x β)) hm hv ε' hε') ε hε).congr
      (condCovMatrix_dist_init_eq_n1' σ μ₁ μDeep C_W C_b n₀ nOut (d + 1) x ε
        (nngpKernelMatrix σ μ₁ C_W C_b n₀ (d + 1) x))

/-- **General-weights FDD convergence (block form)**: for any depth `d + 1 ≥ 1`, input dimension
`n₀`, output dimension `nOut`, finite input family `x`, and arbitrary centered unit-variance
all-moments weight distributions `μ₁` (layer `1`) and `μDeep` (layers `≥ 2`), the block output
vector `preActOutBlock σ C_W n₀ nOut w x` converges weakly along `widthsFilter (d + 1)` to `nOut`
i.i.d. centered multivariate Gaussians with covariance `nngpKernelMatrix σ μ₁ C_W C_b n₀ d x`. -/
theorem fdd_tendsto_block
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ : ℕ) :
    ∀ (d nOut : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      (x : ι → EuclideanSpace ℝ (Fin n₀)),
      let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
      let toBlock : (Fin nOut → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut × ι) :=
        fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
      let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
        ⟨(Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
      let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
        fun w ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map
            (preActOutBlock σ C_W n₀ nOut w x),
          isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b
            (fullWidths n₀ nOut w) _⟩
      Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim)
  | 0, nOut, ι, _, _, x => by
    have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
    intro K toBlock μ_lim μ_w
    refine tendsto_probabilityMeasure_of_forall_contDiff_hasCompactSupport fun g hg hg_supp ↦ ?_
    obtain ⟨B₀, hB₀⟩ := hg_supp.exists_bound_of_continuous hg.continuous
    set B : ℝ := max B₀ 0
    have hBg : ∀ v, |g v| ≤ B := fun v ↦ by
      simpa only [Real.norm_eq_abs] using (hB₀ v).trans (le_max_left _ _)
    let g_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin nOut × ι)) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨g, hg.continuous⟩ (2 * B) fun u v ↦ by
        change |g u - g v| ≤ 2 * B
        calc |g u - g v| ≤ |g u| + |g v| := by simpa using abs_sub_le (g u) 0 (g v)
          _ ≤ 2 * B := by linarith [hBg u, hBg v]
    have hswap := lindeberg_swap_bound_uniform (d := 0) hσ hμ₁ hμDeep hCW C_b x
      (hg.of_le (by simp)) hg_supp
    have hgauss := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (fdd_tendsto_gaussian_weights_block hσ hμ₁ hCW C_b n₀ nOut 0 x)) g_bcf
    rw [show ∫ v, g v ∂(μ_lim : Measure _) = (0 : ℝ) + ∫ v, g_bcf v ∂(μ_lim : Measure _) from
      (zero_add _).symm]
    refine (hswap.add hgauss).congr fun w ↦ ?_
    have hhyb : hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (fullWidths n₀ nOut w) =
        netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w) := rfl
    have h1 : ∫ v, g v ∂(μ_w w : Measure _) =
        ∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) := by
      change ∫ v, g v ∂((netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map
        (preActOutBlock σ C_W n₀ nOut w x)) = _
      rw [integral_map (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x).aemeasurable
        hg.continuous.aestronglyMeasurable, preActOutBlock_eq_preActMatrix]
    have h2 : ∫ v, g_bcf v ∂((netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map
        (preActOutBlock σ C_W n₀ nOut w x)) =
        ∫ θ, g (preActMatrix σ C_W w x θ)
          ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) := by
      rw [hhyb, integral_map (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x).aemeasurable
        g_bcf.continuous.aestronglyMeasurable]; rfl
    change (∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) -
      ∫ θ, g (preActMatrix σ C_W w x θ)
        ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (fullWidths n₀ nOut w))) +
      ∫ v, g_bcf v ∂((netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map
        (preActOutBlock σ C_W n₀ nOut w x)) = ∫ v, g v ∂(μ_w w : Measure _)
    rw [h1, h2]; ring
  | d + 1, nOut, ι, _, _, x => by
    have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
    intro K toBlock μ_lim μ_w
    have ih := fun nOut' ↦ fdd_tendsto_block hσ hμ₁ hμDeep hCW C_b n₀ d nOut' x
    have hS_inProb := (condCovMatrix_step_of_fdd_prev hσ hμ₁ hμDeep hCW C_b n₀ nOut d x ih).2
    have hK_psd : K.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ (d + 1) x
    refine tendsto_probabilityMeasure_of_forall_contDiff_hasCompactSupport fun g hg hg_supp ↦ ?_
    obtain ⟨B₀, hB₀⟩ := hg_supp.exists_bound_of_continuous hg.continuous
    set B : ℝ := max B₀ 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hBg : ∀ v, |g v| ≤ B := fun v ↦ by
      simpa only [Real.norm_eq_abs] using (hB₀ v).trans (le_max_left _ _)
    let hg_fn : (ι → ι → ℝ) → ℝ := fun M ↦
      ∫ v, g v ∂multivariateGaussian 0 (blockDiagCov nOut (Matrix.of M))
    have hcont_hg : ContinuousWithinAt hg_fn {M : ι → ι → ℝ | (Matrix.of M).PosSemidef}
        (fun α β ↦ K α β) :=
      continuousOn_integral_blockDiagCov_multivariateGaussian nOut hg.continuous hB_nn hBg
        (fun α β ↦ K α β) hK_psd
    let nFull := fun w : Fin (d + 2) → ℕ ↦ fullWidths n₀ nOut w
    let PInit := fun w : Fin (d + 2) → ℕ ↦ netMeasure μ₁ μDeep C_b (Fin.init (nFull w))
    let SInit := fun (w : Fin (d + 2) → ℕ) (θ₁ : NetParams (Fin.init (nFull w))) ↦
      condCovMatrix σ C_W C_b (Fin.init (nFull w)) θ₁ x
    have hhyb_eq : ∀ w : Fin (d + 2) → ℕ,
        (∫ θ, g (preActMatrix σ C_W w x θ)
            ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (nFull w)) =
          ∫ θ₁, hg_fn (fun α β ↦ SInit w θ₁ α β) ∂(PInit w)) ∧
        AEStronglyMeasurable (fun θ₁ ↦ hg_fn (fun α β ↦ SInit w θ₁ α β)) (PInit w) := fun w ↦ by
      let P_last := layerMeasure (gaussianReal 0 1) C_b
        (nFull w (Fin.last (d + 2)).castSucc) (nFull w (Fin.last (d + 3)))
      have hint_prod : Integrable (fun θ : NetParams (Fin.init (nFull w)) ×
          LayerParams (nFull w (Fin.last (d + 2)).castSucc) (nFull w (Fin.last (d + 3))) ↦
            g (preActMatrix σ C_W w x θ)) ((PInit w).prod P_last) :=
        Integrable.of_bound (hg.continuous.measurable.comp
          (measurable_preActMatrix hσ.measurable C_W w x)).aestronglyMeasurable B
          (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hBg _)
      have hslice : ∀ θ₁ : NetParams (Fin.init (nFull w)),
          ∫ θ₂, g (preActMatrix σ C_W w x (θ₁, θ₂)) ∂P_last =
            hg_fn (fun α β ↦ SInit w θ₁ α β) := fun θ₁ ↦ by
        let k := nFull w (Fin.last (d + 3))
        let e : Fin k ≃ Fin nOut := finCongr (fullWidths_last n₀ nOut w)
        have hpi := map_layerMeasure_preAct_eq_pi_multivariateGaussian (σ := σ) C_W hCW C_b
          (nFull w) x θ₁
        have hmeas_all : Measurable (fun θ₂ (i : Fin k) ↦ (WithLp.toLp 2 fun α ↦
            preAct σ C_W (nFull w) (θ₁, θ₂) (x α) i : EuclideanSpace ℝ ι)) :=
          measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp
            (Measurable.of_eval fun α ↦ by
              let f : LayerParams (nFull w (Fin.last (d + 2)).castSucc) k → ℝ :=
                fun θ₂ ↦ θ₂.2 j + Real.sqrt (C_W / (nFull w (Fin.last (d + 2)).castSucc : ℝ)) *
                  ∑ l, θ₂.1 j l * σ (preAct σ C_W (Fin.init (nFull w)) θ₁ (x α) l)
              rw [show (fun θ₂ ↦ preAct σ C_W (nFull w) (θ₁, θ₂) (x α) j) = f from
                funext fun θ₂ ↦ preAct_succ_apply σ C_W (nFull w) (θ₁, θ₂) (x α) j]
              exact (by fun_prop : Measurable f))
        have hto_m : Measurable toBlock := (continuous_toBlock nOut ι).measurable
        have hmp_e := measurePreserving_piCongrLeft
          (fun _ : Fin nOut ↦ multivariateGaussian 0 (SInit w θ₁)) e
        have hcomp_eq : (fun θ₂ ↦ preActMatrix σ C_W w x (θ₁, θ₂)) =
            toBlock ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin nOut ↦ EuclideanSpace ℝ ι) e) ∘
              (fun θ₂ (i : Fin k) ↦ (WithLp.toLp 2 fun α ↦
                preAct σ C_W (nFull w) (θ₁, θ₂) (x α) i : EuclideanSpace ℝ ι)) := by
          ext θ₂ p
          simp only [Function.comp_apply, toBlock, MeasurableEquiv.coe_piCongrLeft]
          have h1 := Equiv.piCongrLeft_apply_apply
            (P := fun _ : Fin nOut ↦ EuclideanSpace ℝ ι) (e := e)
            (fun i ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W (nFull w) (θ₁, θ₂) (x α) i) (e.symm p.1)
          rw [Equiv.apply_symm_apply] at h1; rw [h1]; rfl
        have hmap_law : P_last.map (fun θ₂ ↦ preActMatrix σ C_W w x (θ₁, θ₂)) =
            multivariateGaussian 0 (blockDiagCov nOut (SInit w θ₁)) := by
          rw [hcomp_eq, ← Measure.map_map hto_m (hmp_e.measurable.comp hmeas_all),
            ← Measure.map_map hmp_e.measurable hmeas_all, hpi, hmp_e.map_eq]
          exact map_toBlock_pi_multivariateGaussian nOut
            (condCovMatrix_posSemidef σ hCW C_b (Fin.init (nFull w)) θ₁ x)
        have hm_slice : Measurable (fun θ₂ ↦ preActMatrix σ C_W w x (θ₁, θ₂)) :=
          hcomp_eq ▸ hto_m.comp (hmp_e.measurable.comp hmeas_all)
        rw [← integral_map hm_slice.aemeasurable hg.continuous.aestronglyMeasurable, hmap_law]; rfl
      refine ⟨?_, hint_prod.integral_prod_left.aestronglyMeasurable.congr (.of_forall hslice)⟩
      change ∫ θ : NetParams (Fin.init (nFull w)) × LayerParams _ _,
        g (preActMatrix σ C_W w x θ) ∂((PInit w).prod P_last) = _
      rw [integral_prod _ hint_prod]; exact integral_congr_ae (.of_forall hslice)
    have hhg_bd : ∀ w θ₁, |hg_fn (fun α β ↦ SInit w θ₁ α β)| ≤ B := fun w θ₁ ↦ by
      set ν := multivariateGaussian 0 (blockDiagCov nOut (Matrix.of fun α β ↦ SInit w θ₁ α β))
      calc |∫ v, g v ∂ν| ≤ ∫ v, |g v| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _, B ∂ν := integral_mono (Integrable.of_bound hg.continuous.aestronglyMeasurable B
            (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hBg v)).abs (integrable_const B) hBg
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    have hhg_L2 : ∀ w : Fin (d + 2) → ℕ,
        MemLp (fun θ₁ ↦ hg_fn (fun α β ↦ SInit w θ₁ α β)) 2 (PInit w) := fun w ↦
      MemLp.of_bound (hhyb_eq w).2 B
        (.of_forall fun θ₁ ↦ by rw [Real.norm_eq_abs]; exact hhg_bd w θ₁)
    have hhg_sq_bdd : ∃ M : ℝ, ∀ᶠ w in widthsFilter (d + 2),
        ∫ θ₁, hg_fn (fun α β ↦ SInit w θ₁ α β) ^ 2 ∂(PInit w) ≤ M :=
      ⟨B ^ 2, .of_forall fun w ↦ by
        calc ∫ θ₁, hg_fn (fun α β ↦ SInit w θ₁ α β) ^ 2 ∂(PInit w)
            ≤ ∫ _, B ^ 2 ∂(PInit w) := integral_mono
              (by simpa only [Real.norm_eq_abs, sq_abs] using
                (hhg_L2 w).integrable_norm_pow two_ne_zero)
              (integrable_const _) fun θ₁ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhg_bd w θ₁) 2
          _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]⟩
    have hhg_inProb := tendsto_prob_comp_of_continuousWithinAt
      (U := {M | (Matrix.of M).PosSemidef}) (y₀ := fun α β ↦ K α β) (g := hg_fn)
      (.of_forall fun w ↦ .of_forall fun θ₁ ↦
        condCovMatrix_posSemidef σ hCW C_b (Fin.init (nFull w)) θ₁ x) hS_inProb hcont_hg
    have hhyb_lim : Tendsto (fun w : Fin (d + 2) → ℕ ↦
        ∫ θ, g (preActMatrix σ C_W w x θ)
          ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (nFull w)))
        (widthsFilter (d + 2)) (𝓝 (∫ v, g v ∂(μ_lim : Measure _))) := by
      have ht := tendsto_integral_of_tendsto_prob_const_of_bdd_sq hhg_L2 hhg_sq_bdd hhg_inProb
      have hlim_eq : hg_fn (fun α β ↦ K α β) = ∫ v, g v ∂(μ_lim : Measure _) := by
        dsimp only [hg_fn, μ_lim, ProbabilityMeasure.coe_mk]
        rw [map_toBlock_pi_multivariateGaussian nOut hK_psd]; rfl
      rw [hlim_eq] at ht; exact ht.congr fun w ↦ (hhyb_eq w).1.symm
    have hcomb := (lindeberg_swap_bound_uniform (d := d + 1) hσ hμ₁ hμDeep hCW C_b x
      (hg.of_le (by simp)) hg_supp).add hhyb_lim
    rw [zero_add] at hcomb
    refine hcomb.congr fun w ↦ ?_
    have h1 : ∫ v, g v ∂(μ_w w : Measure _) =
        ∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b (nFull w)) := by
      change ∫ v, g v ∂((netMeasure μ₁ μDeep C_b (nFull w)).map
        (preActOutBlock σ C_W n₀ nOut w x)) = _
      rw [integral_map (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x).aemeasurable
        hg.continuous.aestronglyMeasurable, preActOutBlock_eq_preActMatrix]
    rw [h1]; ring

/-- **General-weights conditional covariance convergence**: for arbitrary centered unit-variance
all-moments weights `μ₁`, `μDeep`, every entry of `condCovMatrix` converges in mean to
`nngpKernel` and has variance converging to `0` along `widthsFilter (d + 1)`. -/
theorem condCovMatrix_tendsto_mean_and_variance_zero_general
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      ∫ θ₁, condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β
        ∂(netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))))
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β))) ∧
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
        (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))))
      (widthsFilter (d + 1)) (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι
  cases d with
  | zero => exact condCovMatrix_tendsto_mean_and_variance_zero hσ hμ₁ hCW C_b n₀ nOut 0 x α β
  | succ d =>
    exact (condCovMatrix_step_of_fdd_prev hσ hμ₁ hμDeep hCW C_b n₀ nOut d x
      (fun nOut' ↦ fdd_tendsto_block hσ hμ₁ hμDeep hCW C_b n₀ d nOut' x)).1 α β

/-- **General-weights matrix convergence in probability**: for arbitrary centered unit-variance
all-moments weights `μ₁`, `μDeep`, `condCovMatrix` converges in probability to
`nngpKernelMatrix` along `widthsFilter (d + 1)`. -/
theorem condCovMatrix_tendsto_inProb_nngpKernelMatrix_general
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    ∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w)))
        {θ₁ | ε < dist
          (fun α β ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ d x α β)})
      (widthsFilter (d + 1)) (𝓝 0) := by
  classical
  cases d with
  | zero => exact condCovMatrix_tendsto_inProb_nngpKernelMatrix hσ hμ₁ hCW C_b n₀ nOut 0 x
  | succ d =>
    exact (condCovMatrix_step_of_fdd_prev hσ hμ₁ hμDeep hCW C_b n₀ nOut d x
      (fun nOut' ↦ fdd_tendsto_block hσ hμ₁ hμDeep hCW C_b n₀ d nOut' x)).2

/-- **General-weights FDD convergence**: for arbitrary centered unit-variance all-moments weight
distributions `μ₁` and `μDeep`, the joint law of `preActOut σ C_W n₀ nOut w x` converges weakly
along `widthsFilter (d + 1)` to `nOut` i.i.d. centered multivariate Gaussians with covariance
`nngpKernelMatrix σ μ₁ C_W C_b n₀ d x`. -/
theorem fdd_tendsto
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
    let μ_lim : ProbabilityMeasure (Fin nOut → EuclideanSpace ℝ ι) :=
      ⟨Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K, inferInstance⟩
    let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (Fin nOut → EuclideanSpace ℝ ι) :=
      fun w ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map
          (preActOut σ C_W n₀ nOut w x),
        isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b
          (fullWidths n₀ nOut w) _⟩
    Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim) := by
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  intro K μ_lim μ_w
  let toBlock : (Fin nOut → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut × ι) :=
    fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
  let fromBlock : EuclideanSpace ℝ (Fin nOut × ι) → (Fin nOut → EuclideanSpace ℝ ι) :=
    fun z i ↦ WithLp.toLp 2 fun α ↦ z (i, α)
  have hfrom_cont : Continuous fromBlock := continuous_pi fun i ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ PiLp.continuous_apply 2 _ (i, α))
  let μ_b : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
    fun w ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map
      (preActOutBlock σ C_W n₀ nOut w x),
      isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b (fullWidths n₀ nOut w) _⟩
  let μ_b_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
    ⟨(Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
  have hpush : Tendsto (fun w ↦ ProbabilityMeasure.map (μ_b w) fromBlock)
      (widthsFilter (d + 1)) (𝓝 (ProbabilityMeasure.map μ_b_lim fromBlock)) :=
    (ProbabilityMeasure.continuous_map hfrom_cont).continuousAt.tendsto.comp
      (fdd_tendsto_block hσ hμ₁ hμDeep hCW C_b n₀ d nOut x)
  have hlim_eq : ProbabilityMeasure.map μ_b_lim fromBlock = μ_lim := by
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
    change ((Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock).map fromBlock = _
    rw [Measure.map_map hfrom_cont.measurable (continuous_toBlock nOut ι).measurable,
      show fromBlock ∘ toBlock = id from by ext z i α; rfl, Measure.map_id]; rfl
  rw [hlim_eq] at hpush; refine hpush.congr fun w ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
  dsimp only [μ_b, μ_w, ProbabilityMeasure.coe_mk]
  rw [Measure.map_map hfrom_cont.measurable
    (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x)]; rfl

end GeneralWeightsFDD

/-! ### 5. Explicit covariance convergence -/

section CovarianceLimit

private theorem layerMeasure_mean_and_cross_moment {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {m k : ℕ} (i : Fin k) (a b : Fin m → ℝ) :
    let P := layerMeasure μ C_b m k
    let c := Real.sqrt (C_W / (m : ℝ))
    (∫ θ : LayerParams m k, (θ.2 i + c * ∑ j : Fin m, θ.1 i j * a j) ∂P = 0) ∧
    (∫ θ : LayerParams m k,
        (θ.2 i + c * ∑ j : Fin m, θ.1 i j * a j) * (θ.2 i + c * ∑ j : Fin m, θ.1 i j * b j)
        ∂P = (C_b : ℝ) + (C_W / (m : ℝ)) * ∑ j : Fin m, a j * b j) := by
  have := hμ.isProbabilityMeasure; intro P c
  have hmp_b : MeasurePreserving (fun θ : LayerParams m k ↦ θ.2 i) P (gaussianReal 0 C_b) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 C_b) i).comp
      MeasureTheory.measurePreserving_snd
  have hmp_row : MeasurePreserving (fun θ : LayerParams m k ↦ θ.1 i) P
      (Measure.pi fun _ : Fin m ↦ μ) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ) i).comp
      MeasureTheory.measurePreserving_fst
  have hmp_w : ∀ j : Fin m, MeasurePreserving (fun θ : LayerParams m k ↦ θ.1 i j) P μ := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) j).comp hmp_row
  have hb_L2 : MemLp (fun θ : LayerParams m k ↦ θ.2 i) 2 P :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving hmp_b
  have hw_L2 : ∀ j : Fin m, MemLp (fun θ : LayerParams m k ↦ θ.1 i j) 2 P := fun j ↦
    (hμ.2.2.2 2).comp_measurePreserving (hmp_w j)
  have hb_mean : ∫ θ : LayerParams m k, θ.2 i ∂P = 0 := by
    change ∫ θ : LayerParams m k, id (θ.2 i) ∂P = 0
    rw [← integral_map hmp_b.aemeasurable continuous_id.aestronglyMeasurable, hmp_b.map_eq]
    exact integral_id_gaussianReal
  have hw_mean : ∀ j : Fin m, ∫ θ : LayerParams m k, θ.1 i j ∂P = 0 := fun j ↦ by
    change ∫ θ : LayerParams m k, id (θ.1 i j) ∂P = 0
    rw [← integral_map (hmp_w j).aemeasurable continuous_id.aestronglyMeasurable, (hmp_w j).map_eq]
    exact hμ.2.1
  have hb_sq : ∫ θ : LayerParams m k, θ.2 i ^ 2 ∂P = (C_b : ℝ) := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := C_b)
    rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at hvar
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
    rw [← integral_map hmp_b.aemeasurable (continuous_pow 2).aestronglyMeasurable, hmp_b.map_eq]
    linarith
  have hw_sq : ∀ j : Fin m, ∫ θ : LayerParams m k, θ.1 i j ^ 2 ∂P = 1 := fun j ↦ by
    rw [← integral_map (hmp_w j).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      (hmp_w j).map_eq]; exact hμ.2.2.1
  have hbw_zero : ∀ j : Fin m, ∫ θ : LayerParams m k, θ.2 i * θ.1 i j ∂P = 0 := fun j ↦ by
    have hcomm : ∫ θ : LayerParams m k, θ.2 i * θ.1 i j ∂P =
        ∫ θ : (Fin k → Fin m → ℝ) × (Fin k → ℝ),
          (fun w : Fin k → Fin m → ℝ ↦ w i j) θ.1 * (fun b : Fin k → ℝ ↦ b i) θ.2
          ∂((Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ).prod
            (Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b)) :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, integral_prod_mul (f := fun w : Fin k → Fin m → ℝ ↦ w i j)
      (g := fun b : Fin k → ℝ ↦ b i)]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 C_b) i
    have hb0 : ∫ b : Fin k → ℝ, id (b i) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b) = 0 := by
      rw [← integral_map hmp.aemeasurable continuous_id.aestronglyMeasurable, hmp.map_eq]
      exact integral_id_gaussianReal
    change _ * (∫ b : Fin k → ℝ, id (b i) ∂_) = 0; rw [hb0, mul_zero]
  have hww_val : ∀ j l : Fin m,
      ∫ θ : LayerParams m k, θ.1 i j * θ.1 i l ∂P = if j = l then 1 else 0 := fun j l ↦ by
    split_ifs with hjl
    · subst hjl; simpa only [sq] using hw_sq j
    · have hm_eq := integral_map hmp_row.aemeasurable
        ((continuous_apply j).mul (continuous_apply l)).aestronglyMeasurable
      rw [hmp_row.map_eq] at hm_eq
      change (∫ f : Fin m → ℝ, f j * f l ∂(Measure.pi fun _ : Fin m ↦ μ)) =
        ∫ θ : LayerParams m k, θ.1 i j * θ.1 i l ∂P at hm_eq
      rw [← hm_eq]
      have hpi := (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ (t : ℝ) ↦ t)
        fun _ ↦ aemeasurable_id).indepFun hjl
      change ∫ f : Fin m → ℝ, ((fun f : Fin m → ℝ ↦ f j) * (fun f : Fin m → ℝ ↦ f l)) f
        ∂(Measure.pi fun _ : Fin m ↦ μ) = 0
      rw [hpi.integral_mul_eq_mul_integral (continuous_apply j).aestronglyMeasurable
        (continuous_apply l).aestronglyMeasurable]
      have hmp_j := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) j
      have hj0 : ∫ f : Fin m → ℝ, id (f j) ∂(Measure.pi fun _ : Fin m ↦ μ) = 0 := by
        rw [← integral_map hmp_j.aemeasurable continuous_id.aestronglyMeasurable, hmp_j.map_eq]
        exact hμ.2.1
      change (∫ f : Fin m → ℝ, id (f j) ∂_) * _ = 0; rw [hj0, zero_mul]
  refine ⟨?_, ?_⟩
  · have hsum_a : Integrable (fun θ : LayerParams m k ↦ c * ∑ j : Fin m, θ.1 i j * a j) P :=
      (integrable_finsetSum _ fun j _ ↦
        ((hw_L2 j).mul_const (a j)).integrable one_le_two).const_mul c
    rw [integral_add (hb_L2.integrable one_le_two) hsum_a, hb_mean, zero_add, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ ((hw_L2 j).mul_const (a j)).integrable one_le_two]
    simp_rw [integral_mul_const, hw_mean, zero_mul, Finset.sum_const_zero, mul_zero]
  · have hexp : ∀ θ : LayerParams m k,
        (θ.2 i + c * ∑ j : Fin m, θ.1 i j * a j) * (θ.2 i + c * ∑ j : Fin m, θ.1 i j * b j) =
        (θ.2 i ^ 2 + c * ∑ j : Fin m, (θ.2 i * θ.1 i j) * (a j + b j)) +
          c ^ 2 * ∑ j : Fin m, ∑ l : Fin m, (θ.1 i j * θ.1 i l) * (a j * b l) := fun θ ↦ by
      have h1 : (∑ j : Fin m, θ.1 i j * a j) * (∑ l : Fin m, θ.1 i l * b l) =
          ∑ j : Fin m, ∑ l : Fin m, (θ.1 i j * θ.1 i l) * (a j * b l) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have h2 : θ.2 i * (∑ j : Fin m, θ.1 i j * a j) + θ.2 i * (∑ j : Fin m, θ.1 i j * b j) =
          ∑ j : Fin m, (θ.2 i * θ.1 i j) * (a j + b j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linear_combination c * h2 + c ^ 2 * h1
    have hint_b2 : Integrable (fun θ : LayerParams m k ↦ θ.2 i ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hb_L2.integrable_norm_pow two_ne_zero
    have hint_bw : ∀ j, Integrable (fun θ ↦ (θ.2 i * θ.1 i j) * (a j + b j)) P := fun j ↦
      (hb_L2.integrable_mul (hw_L2 j)).mul_const _
    have hint_ww : ∀ j l, Integrable (fun θ ↦ (θ.1 i j * θ.1 i l) * (a j * b l)) P := fun j l ↦
      ((hw_L2 j).integrable_mul (hw_L2 l)).mul_const _
    have ht1 : Integrable (fun θ ↦ c * ∑ j, (θ.2 i * θ.1 i j) * (a j + b j)) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_bw j).const_mul c
    have ht2 : Integrable (fun θ ↦ c ^ 2 * ∑ j, ∑ l, (θ.1 i j * θ.1 i l) * (a j * b l)) P :=
      (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_ww j l).const_mul _
    have hint12 : Integrable (fun θ ↦ θ.2 i ^ 2 + c * ∑ j, (θ.2 i * θ.1 i j) * (a j + b j)) P :=
      hint_b2.add ht1
    simp_rw [hexp]
    rw [integral_add hint12 ht2, integral_add hint_b2 ht1, hb_sq, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_bw j, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_ww j l]
    simp_rw [integral_mul_const, hbw_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hinner : ∀ j : Fin m,
        ∫ θ : LayerParams m k, ∑ l : Fin m, (θ.1 i j * θ.1 i l) * (a j * b l) ∂P =
          a j * b j := fun j ↦ by
      rw [integral_finsetSum _ fun l _ ↦ hint_ww j l]; simp_rw [integral_mul_const, hww_val]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj]) (by simp)]; simp
    simp_rw [hinner]
    rw [show c ^ 2 = C_W / (m : ℝ) from Real.sq_sqrt (div_nonneg hCW (Nat.cast_nonneg m))]

/-- For any depth `d + 1 ≥ 1` and general centered unit-variance all-moments weights `μ₁`, `μDeep`,
the covariance between `preAct ... x i` and `preAct ... y i` equals the expectation of the
corresponding entry of the conditional covariance matrix `condCovMatrix`. -/
theorem cov_preAct_eq_integral_condCovMatrix
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ) (w : Fin (d + 1) → ℕ)
    (i : Fin nOut) (x y : EuclideanSpace ℝ (Fin n₀)) :
    cov[fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ x
          (Fin.cast (fullWidths_last n₀ nOut w).symm i),
        fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ y
          (Fin.cast (fullWidths_last n₀ nOut w).symm i);
        netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)] =
      ∫ θ₁, condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ ![x, y] 0 1
        ∂(netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))) := by
  have := hμ₁.isProbabilityMeasure; have := hμDeep.isProbabilityMeasure
  let n := fullWidths n₀ nOut w
  let i' : Fin (n (Fin.last (d + 2))) := Fin.cast (fullWidths_last n₀ nOut w).symm i
  let P := netMeasure μ₁ μDeep C_b n
  let P_init := netMeasure μ₁ μDeep C_b (Fin.init n)
  let P_last := layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))
  have hX : MemLp (fun θ ↦ preAct σ C_W n θ x i') 2 P := by
    simpa only [Nat.cast_ofNat] using memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b n x i' 2
  have hY : MemLp (fun θ ↦ preAct σ C_W n θ y i') 2 P := by
    simpa only [Nat.cast_ofNat] using memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b n y i' 2
  rw [covariance_eq_sub hX hY]
  have hmean : ∀ u : EuclideanSpace ℝ (Fin n₀), ∫ θ, preAct σ C_W n θ u i' ∂P = 0 := fun u ↦ by
    have hint : Integrable (fun θ : NetParams (Fin.init n) × _ ↦
        preAct σ C_W n θ u i') (P_init.prod P_last) :=
      (memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b n u i' 2).integrable one_le_two
    change ∫ θ : NetParams (Fin.init n) × _, preAct σ C_W n θ u i' ∂(P_init.prod P_last) = 0
    rw [integral_prod _ hint]
    simp_rw [show ∀ θ₁, ∫ θ₂, preAct σ C_W n (θ₁, θ₂) u i' ∂P_last = 0 from fun θ₁ ↦
      (layerMeasure_mean_and_cross_moment hμDeep hCW C_b i'
        (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ u j))
        (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ u j))).1, integral_zero]
  rw [hmean x, hmean y, mul_zero, sub_zero]
  have hprod_int : Integrable (fun θ : NetParams (Fin.init n) × _ ↦
      preAct σ C_W n θ x i' * preAct σ C_W n θ y i') (P_init.prod P_last) := hX.integrable_mul hY
  change ∫ θ : NetParams (Fin.init n) × _,
      preAct σ C_W n θ x i' * preAct σ C_W n θ y i' ∂(P_init.prod P_last) = _
  rw [integral_prod _ hprod_int]
  exact integral_congr_ae (.of_forall fun θ₁ ↦
    (layerMeasure_mean_and_cross_moment hμDeep hCW C_b i'
      (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ x j))
      (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ y j))).2)

/-- **Explicit covariance convergence**: for fixed depth `d + 1 ≥ 1`, dimensions `n₀`, `nOut`,
output neuron `i : Fin nOut`, inputs `x y ∈ ℝ^{n₀}`, and general centered unit-variance
all-moments weights `μ₁`, `μDeep`, the covariance of pre-activations converges along
`widthsFilter (d + 1)` to `nngpKernel σ μ₁ C_W C_b n₀ d x y`. -/
theorem cov_preAct_tendsto_nngpKernel
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ) (i : Fin nOut)
    (x y : EuclideanSpace ℝ (Fin n₀)) :
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      cov[fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ x
            (Fin.cast (fullWidths_last n₀ nOut w).symm i),
          fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ y
            (Fin.cast (fullWidths_last n₀ nOut w).symm i);
          netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)])
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ d x y)) := by
  have hcov_lim := (condCovMatrix_tendsto_mean_and_variance_zero_general hσ hμ₁ hμDeep hCW C_b
    n₀ nOut d (![x, y] : Fin 2 → EuclideanSpace ℝ (Fin n₀)) 0 1).1
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    hcov_lim.congr fun w ↦
      (cov_preAct_eq_integral_condCovMatrix hσ hμ₁ hμDeep hCW C_b n₀ nOut d w i x y).symm

end CovarianceLimit

end Papers.arxiv_2107_01562
