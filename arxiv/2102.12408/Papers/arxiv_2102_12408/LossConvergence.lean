module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Tieyong Zeng, Zecheng Zhang, "A
   deep neural network approach on solving the linear transport model under diffusive scaling",
   arXiv:2102.12408, https://arxiv.org/abs/2102.12408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2102_12408.TransportModel

import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Convergence of the PINN Total Loss Functional for the Linear Transport Model

Formalization of Section 4.1 (`\label{sec:Anal}`, Theorem `\label{Thm1}`) of `arXiv:2102.12408`
(*A deep neural network approach on solving the linear transport model under diffusive scaling*,
by Liu Liu, Tieyong Zeng, and Zecheng Zhang):

1. **Single-hidden-layer ANN bridge (`annRealize3`, `ofShallowParams3`)**: embeds shallow
   network parameters `ShallowNetwork.Params 3 N` into `NeuralNetwork.ANN` with architecture
   `[3, N, 1]`, establishes the realization identity with `ShallowNetwork.eval`, and proves
   `C1OnBox T a b` regularity for `C^1` activations.
2. **Compact $C^1([0, T] \times [a, b] \times [-1, 1])$ universal approximation**: proves
   `exists_ann_c1_approx_box` for arbitrary bounded non-constant `C^1` activations, along with
   specializations `exists_ann_tanh_c1_approx_box` (`Real.tanh`) and
   `exists_ann_sigmoid_c1_approx_box` (`Real.sigmoid`).
3. **Quantitative $O(\eta^2)$ PINN loss bounds**: establishes continuity of parametric interval
   integrals (`continuousOn_intervalIntegral_prod`) and the governing residual
   (`c1OnBox_continuousOn_geResidual`), and proves explicit $O(\eta^2)$ upper bounds
   `lossIC_le_of_c1_bound`, `lossBC_le_of_c1_bound`, `lossBCSpecular_le_of_c1_bound`, and
   `lossGE_le_of_c1_bound`.
4. **Total PINN loss convergence (`tendsto_lossTotal_zero`)**: constructs a sequence of
   single-hidden-layer neural networks whose total PINN loss converges to `0` as `j → ∞`,
   specialized to `Real.tanh` (`exists_ann_tanh_seq_tendsto_lossTotal`) and specular reflection
   boundary conditions (`tendsto_lossTotalSpecular_zero`).

## Main declarations

- `Papers.«arxiv-2102.12408».annRealize3`, `Papers.«arxiv-2102.12408».ofShallowParams3`,
  `Papers.«arxiv-2102.12408».annRealize3_ofShallowParams3`,
  `Papers.«arxiv-2102.12408».c1OnBox_annRealize3`.
- `Papers.«arxiv-2102.12408».exists_ann_c1_approx_box`,
  `Papers.«arxiv-2102.12408».exists_ann_tanh_c1_approx_box`,
  `Papers.«arxiv-2102.12408».exists_ann_sigmoid_c1_approx_box`.
- `Papers.«arxiv-2102.12408».continuousOn_intervalIntegral_prod`,
  `Papers.«arxiv-2102.12408».c1OnBox_continuousOn_geResidual`,
  `Papers.«arxiv-2102.12408».lossIC_le_of_c1_bound`,
  `Papers.«arxiv-2102.12408».lossBC_le_of_c1_bound`,
  `Papers.«arxiv-2102.12408».lossBCSpecular_le_of_c1_bound`,
  `Papers.«arxiv-2102.12408».lossGE_le_of_c1_bound`.
- `Papers.«arxiv-2102.12408».tendsto_lossTotal_zero`,
  `Papers.«arxiv-2102.12408».exists_ann_tanh_seq_tendsto_lossTotal`,
  `Papers.«arxiv-2102.12408».tendsto_lossTotalSpecular_zero`.

## Source correspondence

- `main_final.tex`, Section 4 (`\label{sec:Anal}`), Section 4.1,
  and Theorem `\label{Thm1}` (lines 203–258).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12408

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Interval InnerProductSpace

/-! ### 1. Bridge Between Single-Hidden-Layer ANNs and 3D Spacetime-Velocity Functions -/

section ANNBridge

/-- Realization of a 3-input, 1-output artificial neural network as a scalar function of
spacetime-velocity coordinates `(t, x, v)`. -/
def annRealize3 (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = 3) (hout : Φ.outDim = 1) (t x v : ℝ) : ℝ :=
  Φ.realizeEuclidScalar act hin hout (toEuclid3 t x v)

theorem annRealize3_def (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = 3) (hout : Φ.outDim = 1) (t x v : ℝ) :
    annRealize3 Φ act hin hout t x v =
      Φ.realizeEuclidScalar act hin hout (toEuclid3 t x v) := rfl

/-- Pointwise evaluation formula for `annRealize3`. -/
@[simp, grind =]
theorem annRealize3_apply (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = 3) (hout : Φ.outDim = 1) (t x v : ℝ) :
    annRealize3 Φ act hin hout t x v =
      Φ.realizeEuclidScalar act hin hout (toEuclid3 t x v) := rfl

/-- Construct a single-hidden-layer `NeuralNetwork.ANN` with architecture `[3, N, 1]` from
shallow network parameters `P : ShallowNetwork.Params 3 N` and output bias `b₂`. -/
def ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun i j ↦ (P.dirs i).ofLp j) P.biases
    P.weights b₂

theorem ofShallowParams3_def {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    ofShallowParams3 P b₂ =
      NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun i j ↦ (P.dirs i).ofLp j) P.biases
        P.weights b₂ := rfl

/-- Input dimension of `ofShallowParams3 P b₂` equals `3`. -/
@[simp, grind =]
theorem inDim_ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    (ofShallowParams3 P b₂).inDim = 3 := rfl

/-- Output dimension of `ofShallowParams3 P b₂` equals `1`. -/
@[simp, grind =]
theorem outDim_ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    (ofShallowParams3 P b₂).outDim = 1 := rfl

/-- Layer depth of `ofShallowParams3 P b₂` equals `2`. -/
@[simp, grind =]
theorem length_ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    (ofShallowParams3 P b₂).length = 2 := rfl

/-- Layer dimension list of `ofShallowParams3 P b₂` equals `[3, N, 1]`. -/
@[simp, grind =]
theorem dims_ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0) :
    (ofShallowParams3 P b₂).dims = [3, N, 1] := rfl

/-- Evaluating `annRealize3` on `ofShallowParams3 P b₂` matches `ShallowNetwork.eval` plus `b₂`. -/
theorem annRealize3_ofShallowParams3 {N : ℕ} (P : ShallowNetwork.Params 3 N) (b₂ : ℝ := 0)
    (act : ℝ → ℝ) (t x v : ℝ) :
    annRealize3 (ofShallowParams3 P b₂) act rfl rfl t x v =
      ShallowNetwork.eval act P (toEuclid3 t x v) + b₂ := by
  change (NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun i j ↦ (P.dirs i).ofLp j)
    P.biases P.weights b₂).realizeEuclidScalar act rfl rfl (toEuclid3 t x v) = _
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer, ShallowNetwork.eval_def]
  simp_rw [ShallowNetwork.ridgeAtom_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (P.weights k * act ·) ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Any 3-input, 1-output ANN realization with `C^1` activation is `C1OnBox T a b`. -/
theorem c1OnBox_annRealize3 {T a b : ℝ} (Φ : NeuralNetwork.ANN) {act : ℝ → ℝ}
    (hact : ContDiff ℝ 1 act) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1) :
    C1OnBox T a b (annRealize3 Φ act hin hout) :=
  c1OnBox_of_contDiff (Φ.contDiff_realizeEuclidScalar hact hin hout)

end ANNBridge

/-! ### 2. Compact $C^1([0, T] \times [a, b] \times [-1, 1])$ Universal Approximation -/

section UniversalApproximationBox

/-- Compact `C^1([0, T] × [a, b] × [-1, 1])` universal approximation theorem for
single-hidden-layer artificial neural networks with bounded non-constant `C^1` activation. -/
theorem exists_ann_c1_approx_box (T a b : ℝ) {act : ℝ → ℝ}
    (hact_cd : ContDiff ℝ (1 : ℕ∞) act) (hact_bdd : ∃ M : ℝ, ∀ u : ℝ, |act u| ≤ M)
    (hact_nc : ∃ u₁ u₂ : ℝ, act u₁ ≠ act u₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.dims = [3, N, 1] ∧
      C1OnBox T a b (annRealize3 Φ act hin hout) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 Φ act hin hout t x v - f t x v| < η ∧
        |dt (annRealize3 Φ act hin hout) t x v - dt f t x v| < η ∧
        |dx (annRealize3 Φ act hin hout) t x v - dx f t x v| < η := by
  rcases hf with ⟨U, hU, hsub, hfU⟩
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn
    (k := 1) hact_cd hact_bdd hact_nc hU (isCompact_spacetimeBox T a b) hsub hfU hη
  let f_nn : ℝ → ℝ → ℝ → ℝ := annRealize3 (ofShallowParams3 P 0) act rfl rfl
  have hf_nn : C1OnBox T a b f_nn :=
    c1OnBox_annRealize3 (ofShallowParams3 P 0) hact_cd rfl rfl
  have hdiff_c1 : C1OnBox T a b (fun s y w ↦ f_nn s y w - f s y w) :=
    hf_nn.sub ⟨U, hU, hsub, hfU⟩
  have heq_fn : (fun q : EuclideanSpace ℝ (Fin 3) ↦
      ShallowNetwork.eval act P q - uncurry3 f q) =
      uncurry3 (fun s y w ↦ f_nn s y w - f s y w) := by
    ext q
    have hq := annRealize3_ofShallowParams3 P 0 act (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)
    rw [add_zero, toEuclid3_ofLp_symm] at hq
    change ShallowNetwork.eval act P q - f (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) =
      annRealize3 (ofShallowParams3 P 0) act rfl rfl (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) -
        f (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)
    rw [hq]
  refine ⟨N, ofShallowParams3 P 0, rfl, rfl, rfl, rfl, hf_nn, fun t ht x hx v hv ↦ ?_⟩
  have hp : toEuclid3 t x v ∈ spacetimeBox T a b :=
    (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩
  have h0 := hP 0 (by omega) (toEuclid3 t x v) hp
  have h1 := hP 1 le_rfl (toEuclid3 t x v) hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, uncurry3_toEuclid3] at h0
  have hval_eq : ShallowNetwork.eval act P (toEuclid3 t x v) = f_nn t x v := by
    simpa [f_nn] using (annRealize3_ofShallowParams3 P 0 act t x v).symm
  rw [hval_eq] at h0
  rw [norm_iteratedFDeriv_one, heq_fn] at h1
  refine ⟨h0, ?_, ?_⟩
  · have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (uncurry3 (fun s y w ↦ f_nn s y w - f s y w)) (toEuclid3 t x v))
      (toEuclid3 1 0 0)
    have hbasis : ‖toEuclid3 1 0 0‖ = 1 := by
      simpa using norm_toEuclid3_basis 0
    rw [hbasis, mul_one, Real.norm_eq_abs,
      ← hdiff_c1.dt_eq_fderiv ht hx hv, hf_nn.dt_sub ⟨U, hU, hsub, hfU⟩ ht hx hv] at hle
    exact hle.trans_lt h1
  · have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (uncurry3 (fun s y w ↦ f_nn s y w - f s y w)) (toEuclid3 t x v))
      (toEuclid3 0 1 0)
    have hbasis : ‖toEuclid3 0 1 0‖ = 1 := by
      simpa using norm_toEuclid3_basis 1
    rw [hbasis, mul_one, Real.norm_eq_abs,
      ← hdiff_c1.dx_eq_fderiv ht hx hv, hf_nn.dx_sub ⟨U, hU, hsub, hfU⟩ ht hx hv] at hle
    exact hle.trans_lt h1

/-- Compact `C^1([0, T] × [a, b] × [-1, 1])` universal approximation specialized to `Real.tanh`. -/
theorem exists_ann_tanh_c1_approx_box (T a b : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.dims = [3, N, 1] ∧
      C1OnBox T a b (annRealize3 Φ Real.tanh hin hout) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 Φ Real.tanh hin hout t x v - f t x v| < η ∧
        |dt (annRealize3 Φ Real.tanh hin hout) t x v - dt f t x v| < η ∧
        |dx (annRealize3 Φ Real.tanh hin hout) t x v - dx f t x v| < η :=
  exists_ann_c1_approx_box T a b NeuralNetwork.contDiff_tanh
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩ hf hη

/-- Compact `C^1([0, T] × [a, b] × [-1, 1])` universal approximation specialized to
`Real.sigmoid`. -/
theorem exists_ann_sigmoid_c1_approx_box (T a b : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.dims = [3, N, 1] ∧
      C1OnBox T a b (annRealize3 Φ Real.sigmoid hin hout) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 Φ Real.sigmoid hin hout t x v - f t x v| < η ∧
        |dt (annRealize3 Φ Real.sigmoid hin hout) t x v - dt f t x v| < η ∧
        |dx (annRealize3 Φ Real.sigmoid hin hout) t x v - dx f t x v| < η :=
  exists_ann_c1_approx_box T a b NeuralNetwork.contDiff_sigmoid'
    ⟨1, fun u ↦ abs_le.mpr ⟨by linarith [Real.sigmoid_pos u], Real.sigmoid_le_one u⟩⟩
    ⟨0, 1, (Real.sigmoid_strictMono zero_lt_one).ne⟩ hf hη

end UniversalApproximationBox

/-! ### 3. Quantitative $O(\eta^2)$ Loss Bounds Under $C^1$ Approximation -/

section LossBounds

/-- Parametric interval integral `t ↦ ∫ y in p..q, G (t, y)` is continuous on `[α, β]` whenever
`p ≤ q` and `G` is continuous on `[α, β] × [p, q]`. -/
theorem continuousOn_intervalIntegral_prod {α β p q : ℝ} (hpq : p ≤ q)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Icc α β ×ˢ Icc p q)) :
    ContinuousOn (fun t ↦ ∫ y in p..q, G (t, y)) (Icc α β) := by
  have huc : UniformContinuousOn G (Icc α β ×ˢ Icc p q) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hden : 0 < q - p + 1 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (q - p + 1)) (div_pos hε hden)
  refine ⟨δ, hδpos, fun t ht hdist ↦ ?_⟩
  have hint : ∀ s ∈ Icc α β, IntervalIntegrable (fun y ↦ G (s, y)) volume p q := by
    intro s hs
    have hcs : ContinuousOn (fun y ↦ G (s, y)) (Icc p q) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hs, hy⟩
    rw [← uIcc_of_le hpq] at hcs
    exact hcs.intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint t ht) (hint t₀ ht₀)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
    (C := ε / (q - p + 1)) (f := fun y ↦ G (t, y) - G (t₀, y)) fun y hy ↦ by
      rw [uIoc_of_le hpq] at hy
      have hy' : y ∈ Icc p q := ⟨hy.1.le, hy.2⟩
      have hd : dist (t, y) (t₀, y) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
      simpa [Real.dist_eq] using (hδ (t, y) ⟨ht, hy'⟩ (t₀, y) ⟨ht₀, hy'⟩ hd).le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq)] at hnorm
  have hlt : (ε / (q - p + 1)) * (q - p) < (ε / (q - p + 1)) * (q - p + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hlt
  exact hnorm.trans_lt hlt

private lemma continuousOn_intervalIntegral_prod2 {α₁ β₁ α₂ β₂ p q : ℝ} (hpq : p ≤ q)
    {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContinuousOn G ((Icc α₁ β₁ ×ˢ Icc α₂ β₂) ×ˢ Icc p q)) :
    ContinuousOn (fun tx : ℝ × ℝ ↦ ∫ y in p..q, G (tx, y)) (Icc α₁ β₁ ×ˢ Icc α₂ β₂) := by
  have huc : UniformContinuousOn G ((Icc α₁ β₁ ×ˢ Icc α₂ β₂) ×ˢ Icc p q) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro tx₀ htx₀ ε hε
  have hden : 0 < q - p + 1 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (q - p + 1)) (div_pos hε hden)
  refine ⟨δ, hδpos, fun tx htx hdist ↦ ?_⟩
  have hint : ∀ z ∈ Icc α₁ β₁ ×ˢ Icc α₂ β₂,
      IntervalIntegrable (fun y ↦ G (z, y)) volume p q := by
    intro z hz
    have hcz : ContinuousOn (fun y ↦ G (z, y)) (Icc p q) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hz, hy⟩
    rw [← uIcc_of_le hpq] at hcz
    exact hcz.intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint tx htx) (hint tx₀ htx₀)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
    (C := ε / (q - p + 1)) (f := fun y ↦ G (tx, y) - G (tx₀, y)) fun y hy ↦ by
      rw [uIoc_of_le hpq] at hy
      have hy' : y ∈ Icc p q := ⟨hy.1.le, hy.2⟩
      have hd : dist (tx, y) (tx₀, y) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
      simpa [Real.dist_eq] using (hδ (tx, y) ⟨htx, hy'⟩ (tx₀, y) ⟨htx₀, hy'⟩ hd).le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq)] at hnorm
  have hlt : (ε / (q - p + 1)) * (q - p) < (ε / (q - p + 1)) * (q - p + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hlt
  exact hnorm.trans_lt hlt

private lemma continuous_embedBox :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ toEuclid3 q.1.1 q.1.2 q.2) :=
  continuous_toEuclid3.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

private lemma continuousOn_box_of_c1OnBox {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
  hf.continuousOn.comp continuous_embedBox.continuousOn fun q hq ↦
    (toEuclid3_mem_spacetimeBox_iff T a b q.1.1 q.1.2 q.2).mpr ⟨hq.1.1, hq.1.2, hq.2⟩

private lemma intervalIntegral_le_of_continuousOn {p q : ℝ} (hpq : p ≤ q)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc p q)) {C : ℝ} (hC : ∀ y ∈ Icc p q, φ y ≤ C) :
    ∫ y in p..q, φ y ≤ (q - p) * C := by
  have hint : IntervalIntegrable φ volume p q := by
    rw [← uIcc_of_le hpq] at hφ
    exact hφ.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hpq hint intervalIntegrable_const
    fun y hy ↦ hC y hy
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

private lemma sq_le_sq_of_abs_le {u η : ℝ} (hu : |u| ≤ η) : u ^ 2 ≤ η ^ 2 := by
  simpa [sq] using mul_self_le_mul_self (abs_nonneg u) hu

/-- If `f` is `C1OnBox T a b` and `σ` is continuous on `[a, b]`, then the governing PDE
residual `geResidual ε σ f` is continuous on `[0, T] × [a, b] × [-1, 1]`. -/
theorem c1OnBox_continuousOn_geResidual {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) (hσ : ContinuousOn σ (Icc a b)) :
    ContinuousOn (uncurry3 (geResidual ε σ f)) (spacetimeBox T a b) := by
  have hint_tx : ContinuousOn (fun tx : ℝ × ℝ ↦ ∫ w in (-1 : ℝ)..1, f tx.1 tx.2 w)
      (Icc 0 T ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_prod2 (by norm_num : (-1 : ℝ) ≤ 1)
      (continuousOn_box_of_c1OnBox hf)
  have hint_p : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ∫ w in (-1 : ℝ)..1, f (p.ofLp 0) (p.ofLp 1) w)
      (spacetimeBox T a b) := by
    refine hint_tx.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).continuousOn
      fun p hp ↦ ?_
    rw [mem_spacetimeBox_iff] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hσ_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ σ (p.ofLp 1))
      (spacetimeBox T a b) := by
    refine hσ.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).continuousOn fun p hp ↦ ?_
    rw [mem_spacetimeBox_iff] at hp
    exact hp.2.1
  have hv_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 2)
      (spacetimeBox T a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).continuousOn
  have heq : uncurry3 (geResidual ε σ f) = fun p : EuclideanSpace ℝ (Fin 3) ↦
      -(ε * uncurry3 (dt f) p + p.ofLp 2 * uncurry3 (dx f) p) +
        (1 / ε) * (σ (p.ofLp 1) * ((1 / 2 : ℝ) *
          (∫ w in (-1 : ℝ)..1, f (p.ofLp 0) (p.ofLp 1) w) - uncurry3 f p)) := by
    ext p
    rfl
  rw [heq]
  exact (((continuousOn_const.mul hf.continuousOn_dt).add
    (hv_p.mul hf.continuousOn_dx)).neg).add
    (continuousOn_const.mul (hσ_p.mul ((continuousOn_const.mul hint_p).sub hf.continuousOn)))

/-- Quantitative $O(\eta^2)$ upper bound on the initial condition loss `lossIC`. -/
theorem lossIC_le_of_c1_bound {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f₀ : ℝ → ℝ → ℝ} {f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) (hf_nn : C1OnBox T a b f_nn)
    (hic : HasInitialCond a b f₀ f) {η : ℝ}
    (hbound : ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1, |f_nn 0 x v - f 0 x v| ≤ η) :
    lossIC a b f₀ f_nn ≤ 2 * (b - a) * η ^ 2 := by
  let G : ℝ × ℝ → ℝ := fun xv ↦ (f_nn 0 xv.1 xv.2 - f 0 xv.1 xv.2) ^ 2
  have hG : ContinuousOn G (Icc a b ×ˢ Icc (-1 : ℝ) 1) := by
    have hmap : Continuous (fun xv : ℝ × ℝ ↦ (((0 : ℝ), xv.1), xv.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact ((continuousOn_box_of_c1OnBox (hf_nn.sub hf)).comp
      (hmap.continuousOn (s := Icc a b ×ˢ Icc (-1 : ℝ) 1))
      fun xv hxv ↦ ⟨⟨⟨le_rfl, hT⟩, hxv.1⟩, hxv.2⟩).pow 2
  have hinner_eq : ∀ x ∈ Icc a b,
      (∫ v in (-1 : ℝ)..1, (f_nn 0 x v - f₀ x v) ^ 2) = ∫ v in (-1 : ℝ)..1, G (x, v) := by
    intro x hx
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp [G, hic x hx v hv]
  have hcont_outer : ContinuousOn (fun x ↦ ∫ v in (-1 : ℝ)..1, (f_nn 0 x v - f₀ x v) ^ 2)
      (Icc a b) :=
    (continuousOn_intervalIntegral_prod (by norm_num : (-1 : ℝ) ≤ 1) hG).congr hinner_eq
  have houter := intervalIntegral_le_of_continuousOn hab hcont_outer
    (C := 2 * η ^ 2) fun x hx ↦ by
      rw [hinner_eq x hx]
      have hcv : ContinuousOn (fun v ↦ G (x, v)) (Icc (-1 : ℝ) 1) :=
        hG.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hx, hv⟩
      have hi := intervalIntegral_le_of_continuousOn (by norm_num : (-1 : ℝ) ≤ 1) hcv
        (C := η ^ 2) fun v hv ↦ sq_le_sq_of_abs_le (hbound x hx v hv)
      linarith
  change (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (f_nn 0 x v - f₀ x v) ^ 2) ≤ _
  exact houter.trans_eq (by ring)

/-- Quantitative $O(\eta^2)$ upper bound on the inflow boundary condition loss `lossBC`. -/
theorem lossBC_le_of_c1_bound {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) (hf_nn : C1OnBox T a b f_nn)
    (hbc : HasInflowBC T a b g f) {η : ℝ}
    (hbound : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn t x v - f t x v| ≤ η) :
    lossBC T a b g f_nn ≤ 2 * T * η ^ 2 := by
  let Gb : ℝ × ℝ → ℝ := fun tv ↦ (f_nn tv.1 b tv.2 - f tv.1 b tv.2) ^ 2
  let Ga : ℝ × ℝ → ℝ := fun tv ↦ (f_nn tv.1 a tv.2 - f tv.1 a tv.2) ^ 2
  have hmap_b : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, b), tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hmap_a : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, a), tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hGb : ContinuousOn Gb (Icc 0 T ×ˢ Icc (-1 : ℝ) 0) :=
    ((continuousOn_box_of_c1OnBox (hf_nn.sub hf)).comp
      (hmap_b.continuousOn (s := Icc 0 T ×ˢ Icc (-1 : ℝ) 0))
      fun tv htv ↦ ⟨⟨htv.1, ⟨hab, le_rfl⟩⟩, ⟨htv.2.1, htv.2.2.trans zero_le_one⟩⟩).pow 2
  have hGa : ContinuousOn Ga (Icc 0 T ×ˢ Icc (0 : ℝ) 1) :=
    ((continuousOn_box_of_c1OnBox (hf_nn.sub hf)).comp
      (hmap_a.continuousOn (s := Icc 0 T ×ˢ Icc (0 : ℝ) 1))
      fun tv htv ↦ ⟨⟨htv.1, ⟨le_rfl, hab⟩⟩,
        ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans htv.2.1, htv.2.2⟩⟩).pow 2
  have hb_eq : ∀ t ∈ Icc 0 T,
      (∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) = ∫ v in (-1 : ℝ)..0, Gb (t, v) := by
    intro t ht
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp [Gb, (hbc t ht).1 v hv]
  have ha_eq : ∀ t ∈ Icc 0 T,
      (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2) = ∫ v in (0 : ℝ)..1, Ga (t, v) := by
    intro t ht
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp [Ga, (hbc t ht).2 v hv]
  have hcont_outer : ContinuousOn (fun t ↦
      (∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
      (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) (Icc 0 T) :=
    ((continuousOn_intervalIntegral_prod (by norm_num : (-1 : ℝ) ≤ 0) hGb).add
      (continuousOn_intervalIntegral_prod (by norm_num : (0 : ℝ) ≤ 1) hGa)).congr
      fun t ht ↦ by simp only [Pi.add_apply, hb_eq t ht, ha_eq t ht]
  have houter := intervalIntegral_le_of_continuousOn hT hcont_outer (C := 2 * η ^ 2) fun t ht ↦ by
    rw [hb_eq t ht, ha_eq t ht]
    have hcb : ContinuousOn (fun v ↦ Gb (t, v)) (Icc (-1 : ℝ) 0) :=
      hGb.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨ht, hv⟩
    have hca : ContinuousOn (fun v ↦ Ga (t, v)) (Icc (0 : ℝ) 1) :=
      hGa.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨ht, hv⟩
    have hib := intervalIntegral_le_of_continuousOn (by norm_num : (-1 : ℝ) ≤ 0) hcb
      (C := η ^ 2) fun v hv ↦
        sq_le_sq_of_abs_le (hbound t ht b ⟨hab, le_rfl⟩ v ⟨hv.1, hv.2.trans zero_le_one⟩)
    have hia := intervalIntegral_le_of_continuousOn (by norm_num : (0 : ℝ) ≤ 1) hca
      (C := η ^ 2) fun v hv ↦
        sq_le_sq_of_abs_le
          (hbound t ht a ⟨le_rfl, hab⟩ v ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩)
    linarith
  change (∫ t in (0 : ℝ)..T,
    ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
     (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2))) ≤ _
  exact houter.trans_eq (by ring)

/-- Quantitative $O(\eta^2)$ upper bound on the specular reflection boundary loss
`lossBCSpecular`. -/
theorem lossBCSpecular_le_of_c1_bound {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf_nn : C1OnBox T a b f_nn) (hbc : HasSpecularBC T a b f) {η : ℝ}
    (hbound : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn t x v - f t x v| ≤ η) :
    lossBCSpecular T a b f_nn ≤ 8 * T * η ^ 2 := by
  have hneg_mem : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → -v ∈ Icc (-1 : ℝ) 1 := fun hv ↦
    ⟨neg_le_neg hv.2, neg_le.mp (by simpa using hv.1)⟩
  let Hb : ℝ × ℝ → ℝ := fun tv ↦ (f_nn tv.1 b (-tv.2) - f_nn tv.1 b tv.2) ^ 2
  let Ha : ℝ × ℝ → ℝ := fun tv ↦ (f_nn tv.1 a (-tv.2) - f_nn tv.1 a tv.2) ^ 2
  have hmap_b_neg : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, b), -tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd.neg
  have hmap_b : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, b), tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hmap_a_neg : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, a), -tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd.neg
  have hmap_a : Continuous (fun tv : ℝ × ℝ ↦ ((tv.1, a), tv.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hHb : ContinuousOn Hb (Icc 0 T ×ˢ Icc (-1 : ℝ) 0) := by
    have h1 := (continuousOn_box_of_c1OnBox hf_nn).comp
      (hmap_b_neg.continuousOn (s := Icc 0 T ×ˢ Icc (-1 : ℝ) 0))
      fun tv htv ↦ ⟨⟨htv.1, ⟨hab, le_rfl⟩⟩, hneg_mem ⟨htv.2.1, htv.2.2.trans zero_le_one⟩⟩
    have h2 := (continuousOn_box_of_c1OnBox hf_nn).comp
      (hmap_b.continuousOn (s := Icc 0 T ×ˢ Icc (-1 : ℝ) 0))
      fun tv htv ↦ ⟨⟨htv.1, ⟨hab, le_rfl⟩⟩, ⟨htv.2.1, htv.2.2.trans zero_le_one⟩⟩
    exact (h1.sub h2).pow 2
  have hHa : ContinuousOn Ha (Icc 0 T ×ˢ Icc (0 : ℝ) 1) := by
    have h1 := (continuousOn_box_of_c1OnBox hf_nn).comp
      (hmap_a_neg.continuousOn (s := Icc 0 T ×ˢ Icc (0 : ℝ) 1))
      fun tv htv ↦
        ⟨⟨htv.1, ⟨le_rfl, hab⟩⟩, hneg_mem ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans htv.2.1, htv.2.2⟩⟩
    have h2 := (continuousOn_box_of_c1OnBox hf_nn).comp
      (hmap_a.continuousOn (s := Icc 0 T ×ˢ Icc (0 : ℝ) 1))
      fun tv htv ↦
        ⟨⟨htv.1, ⟨le_rfl, hab⟩⟩, ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans htv.2.1, htv.2.2⟩⟩
    exact (h1.sub h2).pow 2
  have hspec_sq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      f t x (-v) = f t x v → (f_nn t x (-v) - f_nn t x v) ^ 2 ≤ 4 * η ^ 2 := by
    intro t ht x hx v hv hfx
    have habs : |f_nn t x (-v) - f_nn t x v| ≤ 2 * η := by
      have htri : |f_nn t x (-v) - f_nn t x v| ≤
          |f_nn t x (-v) - f t x (-v)| + |f t x v - f_nn t x v| := by
        rw [show f_nn t x (-v) - f_nn t x v =
            (f_nn t x (-v) - f t x (-v)) + (f t x v - f_nn t x v) by rw [hfx]; ring]
        exact abs_add_le _ _
      rw [abs_sub_comm (f t x v)] at htri
      linarith [hbound t ht x hx (-v) (hneg_mem hv), hbound t ht x hx v hv]
    have hsq := sq_le_sq_of_abs_le habs
    linarith
  have hcont_outer : ContinuousOn (fun t ↦
      (∫ v in (-1 : ℝ)..0, Hb (t, v)) + (∫ v in (0 : ℝ)..1, Ha (t, v))) (Icc 0 T) :=
    (continuousOn_intervalIntegral_prod (by norm_num : (-1 : ℝ) ≤ 0) hHb).add
      (continuousOn_intervalIntegral_prod (by norm_num : (0 : ℝ) ≤ 1) hHa)
  have houter := intervalIntegral_le_of_continuousOn hT hcont_outer (C := 8 * η ^ 2) fun t ht ↦ by
    have hcb : ContinuousOn (fun v ↦ Hb (t, v)) (Icc (-1 : ℝ) 0) :=
      hHb.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨ht, hv⟩
    have hca : ContinuousOn (fun v ↦ Ha (t, v)) (Icc (0 : ℝ) 1) :=
      hHa.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨ht, hv⟩
    have hib := intervalIntegral_le_of_continuousOn (by norm_num : (-1 : ℝ) ≤ 0) hcb
      (C := 4 * η ^ 2) fun v hv ↦
        have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨hv.1, hv.2.trans zero_le_one⟩
        hspec_sq t ht b ⟨hab, le_rfl⟩ v hv' (hbc t ht v hv').2
    have hia := intervalIntegral_le_of_continuousOn (by norm_num : (0 : ℝ) ≤ 1) hca
      (C := 4 * η ^ 2) fun v hv ↦
        have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
        hspec_sq t ht a ⟨le_rfl, hab⟩ v hv' (hbc t ht v hv').1
    linarith
  change (∫ t in (0 : ℝ)..T,
    ((∫ v in (-1 : ℝ)..0, (f_nn t b (-v) - f_nn t b v) ^ 2) +
     (∫ v in (0 : ℝ)..1, (f_nn t a (-v) - f_nn t a v) ^ 2))) ≤ _
  exact houter.trans_eq (by ring)

private lemma sq_add_three_le (A B C : ℝ) :
    (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]

private lemma geResidual_sq_pointwise_le {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    {f f_nn : ℝ → ℝ → ℝ → ℝ} (hf : IsTransportPDE ε σ T a b f)
    (hf_nn : C1OnBox T a b f_nn) {η : ℝ}
    {t x v : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1)
    (hdt : |dt f_nn t x v - dt f t x v| ≤ η)
    (hdx : |dx f_nn t x v - dx f t x v| ≤ η) :
    (geResidual ε σ f_nn t x v) ^ 2 ≤
      (3 * ε ^ 2 + 3) * η ^ 2 +
        (3 / ε ^ 2) * (collisionOp σ (fun w ↦ f_nn t x w - f t x w) x v) ^ 2 := by
  have hpde := geResidual_eq_zero_of_isTransportPDE hf ht hx hv
  have hcoll_sub := collisionOp_sub σ (hf_nn.intervalIntegrable_v ht hx)
    (hf.1.intervalIntegrable_v ht hx) x v
  have hdecomp : geResidual ε σ f_nn t x v =
      (-ε * (dt f_nn t x v - dt f t x v)) + (-v * (dx f_nn t x v - dx f t x v)) +
        ((1 / ε) * collisionOp σ (fun w ↦ f_nn t x w - f t x w) x v) := by
    have h1 : geResidual ε σ f_nn t x v =
        geResidual ε σ f_nn t x v - geResidual ε σ f t x v := by linarith
    rw [h1, geResidual_def, geResidual_def]
    change -(ε * dt f_nn t x v + v * dx f_nn t x v) + (1 / ε) * collisionOp σ (f_nn t x) x v -
      (-(ε * dt f t x v + v * dx f t x v) + (1 / ε) * collisionOp σ (f t x) x v) = _
    rw [hcoll_sub]
    ring
  rw [hdecomp]
  have h3 := sq_add_three_le (-ε * (dt f_nn t x v - dt f t x v))
    (-v * (dx f_nn t x v - dx f t x v))
    ((1 / ε) * collisionOp σ (fun w ↦ f_nn t x w - f t x w) x v)
  have hdt_sq : (dt f_nn t x v - dt f t x v) ^ 2 ≤ η ^ 2 := sq_le_sq_of_abs_le hdt
  have hdx_sq : (dx f_nn t x v - dx f t x v) ^ 2 ≤ η ^ 2 := sq_le_sq_of_abs_le hdx
  have hv_sq : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hterm1 : 3 * (-ε * (dt f_nn t x v - dt f t x v)) ^ 2 ≤ 3 * ε ^ 2 * η ^ 2 := by
    rw [show (-ε * (dt f_nn t x v - dt f t x v)) ^ 2 =
        ε ^ 2 * (dt f_nn t x v - dt f t x v) ^ 2 by ring]
    nlinarith [sq_nonneg ε]
  have hterm2 : 3 * (-v * (dx f_nn t x v - dx f t x v)) ^ 2 ≤ 3 * η ^ 2 := by
    rw [show (-v * (dx f_nn t x v - dx f t x v)) ^ 2 =
        v ^ 2 * (dx f_nn t x v - dx f t x v) ^ 2 by ring]
    nlinarith [sq_nonneg η]
  have hterm3 : 3 * ((1 / ε) * collisionOp σ (fun w ↦ f_nn t x w - f t x w) x v) ^ 2 =
      (3 / ε ^ 2) * (collisionOp σ (fun w ↦ f_nn t x w - f t x w) x v) ^ 2 := by ring
  linarith

private lemma intervalIntegral_geResidual_sq_le {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    (hε : ε ≠ 0) (hσ_cont : ContinuousOn σ (Icc a b))
    {M_σ : ℝ} (hσ_bdd : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f f_nn : ℝ → ℝ → ℝ → ℝ} (hf : IsTransportPDE ε σ T a b f)
    (hf_nn : C1OnBox T a b f_nn) {η : ℝ}
    (hbound : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn t x v - f t x v| ≤ η ∧
      |dt f_nn t x v - dt f t x v| ≤ η ∧
      |dx f_nn t x v - dx f t x v| ≤ η)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) :
    (∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) ≤
      (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 := by
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f_nn s y w - f s y w
  have he_c1 : C1OnBox T a b e := hf_nn.sub hf.1
  have he1 : IntervalIntegrable (e t x) volume (-1) 1 := he_c1.intervalIntegrable_v ht hx
  have he_cont : ContinuousOn (e t x) (Icc (-1 : ℝ) 1) :=
    (continuousOn_box_of_c1OnBox he_c1).comp
      ((continuousOn_const.prodMk continuousOn_const).prodMk continuousOn_id)
      fun v hv ↦ ⟨⟨ht, hx⟩, hv⟩
  have he2 : IntervalIntegrable (fun v ↦ e t x v ^ 2) volume (-1) 1 := by
    have hsq := he_cont.pow 2
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hsq
    exact hsq.intervalIntegrable
  have hcoll_cont : ContinuousOn (fun v ↦ collisionOp σ (e t x) x v) (Icc (-1 : ℝ) 1) := by
    simp only [collisionOp_def]
    exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_const).sub he_cont)
  have hcoll2 : IntervalIntegrable (fun v ↦ (collisionOp σ (e t x) x v) ^ 2) volume (-1) 1 := by
    have hsq := hcoll_cont.pow 2
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hsq
    exact hsq.intervalIntegrable
  have hge_cont := c1OnBox_continuousOn_geResidual (ε := ε) hf_nn hσ_cont
  have hge_v_cont : ContinuousOn (fun v ↦ (geResidual ε σ f_nn t x v) ^ 2) (Icc (-1 : ℝ) 1) := by
    have hline : Continuous (fun v : ℝ ↦ toEuclid3 t x v) :=
      continuous_toEuclid3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (hge_cont.comp hline.continuousOn fun v hv ↦
      (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩).pow 2
  have hge_v_int : IntervalIntegrable (fun v ↦ (geResidual ε σ f_nn t x v) ^ 2) volume (-1) 1 := by
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hge_v_cont
    exact hge_v_cont.intervalIntegrable
  have hrhs_int : IntervalIntegrable (fun v ↦
      (3 * ε ^ 2 + 3) * η ^ 2 + (3 / ε ^ 2) * (collisionOp σ (e t x) x v) ^ 2) volume (-1) 1 :=
    intervalIntegrable_const.add (hcoll2.const_mul _)
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    hge_v_int hrhs_int fun v hv ↦
      geResidual_sq_pointwise_le hf hf_nn ht hx hv
        (hbound t ht x hx v hv).2.1 (hbound t ht x hx v hv).2.2
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcoll2.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hint_mono
  have hcoll_le := integral_collisionOp_sq_le σ he1 he2 x
  have he2_le : ∫ v in (-1 : ℝ)..1, e t x v ^ 2 ≤ 2 * η ^ 2 := by
    have hcv2 : ContinuousOn (fun v ↦ e t x v ^ 2) (Icc (-1 : ℝ) 1) := he_cont.pow 2
    have hi := intervalIntegral_le_of_continuousOn (by norm_num : (-1 : ℝ) ≤ 1) hcv2
      (C := η ^ 2) fun v hv ↦ sq_le_sq_of_abs_le (hbound t ht x hx v hv).1
    linarith
  have he2_nonneg : 0 ≤ ∫ v in (-1 : ℝ)..1, e t x v ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hσ_sq : (σ x) ^ 2 ≤ M_σ ^ 2 := sq_le_sq_of_abs_le (hσ_bdd x hx)
  have hprod_le : (σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, e t x v ^ 2) ≤ M_σ ^ 2 * (2 * η ^ 2) :=
    mul_le_mul hσ_sq he2_le he2_nonneg (sq_nonneg M_σ)
  have h3eps : 0 ≤ (3 / ε ^ 2) := by positivity
  have hcoll_final : (3 / ε ^ 2) * (∫ v in (-1 : ℝ)..1, (collisionOp σ (e t x) x v) ^ 2) ≤
      (6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 := by
    calc (3 / ε ^ 2) * (∫ v in (-1 : ℝ)..1, (collisionOp σ (e t x) x v) ^ 2)
        ≤ (3 / ε ^ 2) * ((σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, e t x v ^ 2)) :=
          mul_le_mul_of_nonneg_left hcoll_le h3eps
      _ ≤ (3 / ε ^ 2) * (M_σ ^ 2 * (2 * η ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_le h3eps
      _ = (6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 := by ring
  calc ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2
      ≤ (1 - (-1 : ℝ)) * ((3 * ε ^ 2 + 3) * η ^ 2) +
          (3 / ε ^ 2) * (∫ v in (-1 : ℝ)..1, (collisionOp σ (e t x) x v) ^ 2) := hint_mono
    _ ≤ (1 - (-1 : ℝ)) * ((3 * ε ^ 2 + 3) * η ^ 2) + (6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 :=
        add_le_add le_rfl hcoll_final
    _ = (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 := by ring

private lemma continuousOn_prod_slice_right {α β : ℝ} {s : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc α β ×ˢ s)) {t : ℝ} (ht : t ∈ Icc α β) :
    ContinuousOn (fun x ↦ F (t, x)) s :=
  hF.comp ((continuous_const.prodMk continuous_id).continuousOn (s := s)) fun _ hx ↦ ⟨ht, hx⟩

/-- Quantitative $O(\eta^2)$ upper bound on the governing transport PDE loss `lossGE`. -/
theorem lossGE_le_of_c1_bound {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : ε ≠ 0) (hσ_cont : ContinuousOn σ (Icc a b))
    {M_σ : ℝ} (hσ_bdd : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f f_nn : ℝ → ℝ → ℝ → ℝ} (hf : IsTransportPDE ε σ T a b f)
    (hf_nn : C1OnBox T a b f_nn) {η : ℝ}
    (hbound : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn t x v - f t x v| ≤ η ∧
      |dt f_nn t x v - dt f t x v| ≤ η ∧
      |dx f_nn t x v - dx f t x v| ≤ η) :
    lossGE ε σ T a b f_nn ≤ T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2 := by
  have hge_cont := c1OnBox_continuousOn_geResidual (ε := ε) hf_nn hσ_cont
  have hge_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (geResidual ε σ f_nn q.1.1 q.1.2 q.2) ^ 2)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    (hge_cont.comp (continuous_embedBox.continuousOn (s := (Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1))
      fun q hq ↦ (toEuclid3_mem_spacetimeBox_iff T a b q.1.1 q.1.2 q.2).mpr
        ⟨hq.1.1, hq.1.2, hq.2⟩).pow 2
  have htx_cont : ContinuousOn
      (fun tx : ℝ × ℝ ↦ ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn tx.1 tx.2 v) ^ 2)
      (Icc 0 T ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_prod2 (by norm_num : (-1 : ℝ) ≤ 1) hge_box
  have ht_cont : ContinuousOn
      (fun t ↦ ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) (Icc 0 T) :=
    continuousOn_intervalIntegral_prod hab htx_cont
  have houter_t := intervalIntegral_le_of_continuousOn hT ht_cont
    (C := (b - a) * ((6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2)) fun t ht ↦
      intervalIntegral_le_of_continuousOn hab (continuousOn_prod_slice_right htx_cont ht)
        (fun x hx ↦ intervalIntegral_geResidual_sq_le hε hσ_cont hσ_bdd hf hf_nn hbound ht hx)
  change (∫ t in (0 : ℝ)..T, ∫ x in a..b, ∫ v in (-1 : ℝ)..1,
    (geResidual ε σ f_nn t x v) ^ 2) ≤ _
  exact houter_t.trans_eq (by ring)

end LossBounds

/-! ### 4. Theorem 4.1: Convergence of the Total PINN Loss Functional -/

section LossConvergenceTheorem

private lemma exists_ann_c1_seq_box (T a b : ℝ) {act : ℝ → ℝ}
    (hact_cd : ContDiff ℝ (1 : ℕ∞) act) (hact_bdd : ∃ M : ℝ, ∀ u : ℝ, |act u| ≤ M)
    (hact_nc : ∃ u₁ u₂ : ℝ, act u₁ ≠ act u₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) :
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      (∀ j, C1OnBox T a b (annRealize3 (Φ j) act (hin j) (hout j))) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 (Φ j) act (hin j) (hout j) t x v - f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dt (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dt f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dx (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dx f t x v| < 1 / ((j : ℝ) + 1)) := by
  choose N Φ hin hout hlen hdims hf_nn happrox using fun j : ℕ ↦
    exists_ann_c1_approx_box T a b hact_cd hact_bdd hact_nc hf
      (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
  exact ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox⟩

private lemma tendsto_zero_of_abs_le_const_mul_inv_sq {L : ℕ → ℝ} {C : ℝ}
    (hbound : ∀ j : ℕ, |L j| ≤ C * (1 / ((j : ℝ) + 1)) ^ 2) :
    Tendsto L atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ ↦ C * (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.mul (h1.pow 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j ↦ abs_nonneg (L j)) hbound

/-- Given a classical `C^1` solution `f` to the linear transport IBVP with inflow boundary data and
a bounded non-constant `C^1` activation `act`, there exists a sequence of single-hidden-layer
neural networks `Φ j` converging to `f` in `C^1` on `[0, T] × [a, b] × [-1, 1]` whose total PINN
loss `lossTotal` converges to `0` as `j → ∞`. -/
theorem tendsto_lossTotal_zero {w_g w_i w_b ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : ε ≠ 0) (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    {act : ℝ → ℝ} (hact_cd : ContDiff ℝ (1 : ℕ∞) act)
    (hact_bdd : ∃ M : ℝ, ∀ u : ℝ, |act u| ≤ M)
    (hact_nc : ∃ u₁ u₂ : ℝ, act u₁ ≠ act u₂) :
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      (∀ j, C1OnBox T a b (annRealize3 (Φ j) act (hin j) (hout j))) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 (Φ j) act (hin j) (hout j) t x v - f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dt (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dt f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dx (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dx f t x v| < 1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j : ℕ ↦
        lossTotal w_g w_i w_b ε σ T a b f₀ g (annRealize3 (Φ j) act (hin j) (hout j)))
        atTop (𝓝 0) := by
  obtain ⟨M_σ, hM_σ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hσ_bdd : ∀ x ∈ Icc a b, |σ x| ≤ M_σ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM_σ x hx
  obtain ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox⟩ :=
    exists_ann_c1_seq_box T a b hact_cd hact_bdd hact_nc hf.1.1
  refine ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox, ?_⟩
  let C : ℝ := |w_g| * (T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) +
    |w_i| * (2 * (b - a)) + |w_b| * (2 * T)
  refine tendsto_zero_of_abs_le_const_mul_inv_sq (C := C) fun j ↦ ?_
  let f_nn_j := annRealize3 (Φ j) act (hin j) (hout j)
  let η : ℝ := 1 / ((j : ℝ) + 1)
  have hle : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn_j t x v - f t x v| ≤ η ∧
      |dt f_nn_j t x v - dt f t x v| ≤ η ∧
      |dx f_nn_j t x v - dx f t x v| ≤ η := fun t ht x hx v hv ↦
    ⟨(happrox j t ht x hx v hv).1.le, (happrox j t ht x hx v hv).2.1.le,
      (happrox j t ht x hx v hv).2.2.le⟩
  have hge := lossGE_le_of_c1_bound hT hab hε hσ hσ_bdd hf.1 (hf_nn j) hle
  have hic := lossIC_le_of_c1_bound hT hab hf.1.1 (hf_nn j) hf.2.1
    fun x hx v hv ↦ (hle 0 ⟨le_rfl, hT⟩ x hx v hv).1
  have hbc := lossBC_le_of_c1_bound hT hab hf.1.1 (hf_nn j) hf.2.2
    fun t ht x hx v hv ↦ (hle t ht x hx v hv).1
  have hge0 := lossGE_nonneg ε σ hT hab f_nn_j
  have hic0 := lossIC_nonneg hab f₀ f_nn_j
  have hbc0 := lossBC_nonneg hT a b g f_nn_j
  change |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j +
    w_b * lossBC T a b g f_nn_j| ≤ _
  calc |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j + w_b * lossBC T a b g f_nn_j|
      ≤ |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j| +
          |w_b * lossBC T a b g f_nn_j| := abs_add_le _ _
    _ ≤ (|w_g * lossGE ε σ T a b f_nn_j| + |w_i * lossIC a b f₀ f_nn_j|) +
          |w_b * lossBC T a b g f_nn_j| := add_le_add (abs_add_le _ _) le_rfl
    _ = |w_g| * lossGE ε σ T a b f_nn_j + |w_i| * lossIC a b f₀ f_nn_j +
          |w_b| * lossBC T a b g f_nn_j := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hge0, abs_of_nonneg hic0, abs_of_nonneg hbc0]
    _ ≤ |w_g| * (T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2) +
          |w_i| * (2 * (b - a) * η ^ 2) + |w_b| * (2 * T * η ^ 2) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hge (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hic (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hbc (abs_nonneg _))
    _ = C * η ^ 2 := by simp only [C]; ring

/-- Specialization of `tendsto_lossTotal_zero` to the hyperbolic tangent activation `Real.tanh`. -/
theorem exists_ann_tanh_seq_tendsto_lossTotal {w_g w_i w_b ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : ε ≠ 0) (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f) :
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      (∀ j, C1OnBox T a b (annRealize3 (Φ j) Real.tanh (hin j) (hout j))) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 (Φ j) Real.tanh (hin j) (hout j) t x v - f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dt (annRealize3 (Φ j) Real.tanh (hin j) (hout j)) t x v - dt f t x v| <
          1 / ((j : ℝ) + 1) ∧
        |dx (annRealize3 (Φ j) Real.tanh (hin j) (hout j)) t x v - dx f t x v| <
          1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j : ℕ ↦
        lossTotal w_g w_i w_b ε σ T a b f₀ g (annRealize3 (Φ j) Real.tanh (hin j) (hout j)))
        atTop (𝓝 0) :=
  tendsto_lossTotal_zero hT hab hε hσ hf NeuralNetwork.contDiff_tanh
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩

/-- Convergence of the total PINN loss `lossTotalSpecular` to `0` for specular reflection
boundary conditions. -/
theorem tendsto_lossTotalSpecular_zero {w_g w_i w_b ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : ε ≠ 0) (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsSpecularTransportSol ε σ T a b f₀ f)
    {act : ℝ → ℝ} (hact_cd : ContDiff ℝ (1 : ℕ∞) act)
    (hact_bdd : ∃ M : ℝ, ∀ u : ℝ, |act u| ≤ M)
    (hact_nc : ∃ u₁ u₂ : ℝ, act u₁ ≠ act u₂) :
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      (∀ j, C1OnBox T a b (annRealize3 (Φ j) act (hin j) (hout j))) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 (Φ j) act (hin j) (hout j) t x v - f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dt (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dt f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dx (annRealize3 (Φ j) act (hin j) (hout j)) t x v - dx f t x v| < 1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j : ℕ ↦
        lossTotalSpecular w_g w_i w_b ε σ T a b f₀ (annRealize3 (Φ j) act (hin j) (hout j)))
        atTop (𝓝 0) := by
  obtain ⟨M_σ, hM_σ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hσ_bdd : ∀ x ∈ Icc a b, |σ x| ≤ M_σ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM_σ x hx
  obtain ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox⟩ :=
    exists_ann_c1_seq_box T a b hact_cd hact_bdd hact_nc hf.1.1
  refine ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox, ?_⟩
  let C : ℝ := |w_g| * (T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) +
    |w_i| * (2 * (b - a)) + |w_b| * (8 * T)
  refine tendsto_zero_of_abs_le_const_mul_inv_sq (C := C) fun j ↦ ?_
  let f_nn_j := annRealize3 (Φ j) act (hin j) (hout j)
  let η : ℝ := 1 / ((j : ℝ) + 1)
  have hle : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn_j t x v - f t x v| ≤ η ∧
      |dt f_nn_j t x v - dt f t x v| ≤ η ∧
      |dx f_nn_j t x v - dx f t x v| ≤ η := fun t ht x hx v hv ↦
    ⟨(happrox j t ht x hx v hv).1.le, (happrox j t ht x hx v hv).2.1.le,
      (happrox j t ht x hx v hv).2.2.le⟩
  have hge := lossGE_le_of_c1_bound hT hab hε hσ hσ_bdd hf.1 (hf_nn j) hle
  have hic := lossIC_le_of_c1_bound hT hab hf.1.1 (hf_nn j) hf.2.1
    fun x hx v hv ↦ (hle 0 ⟨le_rfl, hT⟩ x hx v hv).1
  have hbc := lossBCSpecular_le_of_c1_bound hT hab (hf_nn j) hf.2.2
    fun t ht x hx v hv ↦ (hle t ht x hx v hv).1
  have hge0 := lossGE_nonneg ε σ hT hab f_nn_j
  have hic0 := lossIC_nonneg hab f₀ f_nn_j
  have hbc0 := lossBCSpecular_nonneg hT a b f_nn_j
  change |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j +
    w_b * lossBCSpecular T a b f_nn_j| ≤ _
  calc |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j +
          w_b * lossBCSpecular T a b f_nn_j|
      ≤ |w_g * lossGE ε σ T a b f_nn_j + w_i * lossIC a b f₀ f_nn_j| +
          |w_b * lossBCSpecular T a b f_nn_j| := abs_add_le _ _
    _ ≤ (|w_g * lossGE ε σ T a b f_nn_j| + |w_i * lossIC a b f₀ f_nn_j|) +
          |w_b * lossBCSpecular T a b f_nn_j| := add_le_add (abs_add_le _ _) le_rfl
    _ = |w_g| * lossGE ε σ T a b f_nn_j + |w_i| * lossIC a b f₀ f_nn_j +
          |w_b| * lossBCSpecular T a b f_nn_j := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hge0, abs_of_nonneg hic0, abs_of_nonneg hbc0]
    _ ≤ |w_g| * (T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) * η ^ 2) +
          |w_i| * (2 * (b - a) * η ^ 2) + |w_b| * (8 * T * η ^ 2) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hge (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hic (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hbc (abs_nonneg _))
    _ = C * η ^ 2 := by simp only [C]; ring

end LossConvergenceTheorem

end Papers.arxiv_2102_12408
