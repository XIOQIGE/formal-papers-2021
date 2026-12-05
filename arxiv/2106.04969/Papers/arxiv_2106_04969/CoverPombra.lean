module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.SequentialModel

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cover–Pombra Model and Kalman-Innovation Reduction

Finite-horizon Cover–Pombra strictly causal Gaussian feedback input model on `OmegaCP n`,
canonical benchmarks (`CPInput.zero`, `CPInput.iid`), average power and differential-entropy
mutual information, finite-horizon capacity definitions (`coverPombraCapacity`, `nFTFICapacity`),
and the converse reduction showing every Cover–Pombra policy matches a sequential Kalman-filter
policy in mutual information at equal or lower power for `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.CPInput`, `Papers.arxiv_2106_04969.CPInput.zero`,
  `Papers.arxiv_2106_04969.CPInput.iid`, `Papers.arxiv_2106_04969.OmegaCP`,
  `Papers.arxiv_2106_04969.cpProb`, `Papers.arxiv_2106_04969.cpW`,
  `Papers.arxiv_2106_04969.cpZBar`, `Papers.arxiv_2106_04969.cpNoiseState`,
  `Papers.arxiv_2106_04969.cpNoise`, `Papers.arxiv_2106_04969.cpInput`,
  `Papers.arxiv_2106_04969.cpOutput`, `Papers.arxiv_2106_04969.cpPower`,
  `Papers.arxiv_2106_04969.cpMutualInfo`, `Papers.arxiv_2106_04969.coverPombraCapacity`,
  `Papers.arxiv_2106_04969.nFTFICapacity`:
  Cover–Pombra strictly causal Gaussian input model, canonical benchmarks, finite-horizon
  power and mutual information, and capacities.
- `Papers.arxiv_2106_04969.cp_le_seq`, `Papers.arxiv_2106_04969.cpMutualInfo_ereal_eq`:
  Hilbert-space Kalman-innovation reduction and exact real-valued finiteness of Cover–Pombra
  mutual information.

## Source correspondence

- Section 1 (`\ref{cp_11}`, `\ref{cp_in_1}`) and Section 2.1 (`\label{thm_FTFIi}`, `\ref{IH}`) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

None for the Cover–Pombra model and Kalman-innovation reduction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix Submodule
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2106_04969

/-! ### 1. Cover–Pombra strictly causal Gaussian channel inputs and capacity -/

section CoverPombraDefs

/-- A finite-horizon Cover–Pombra strictly causal Gaussian feedback input policy on block
length `n`: $X_t = \sum_{j < t} \Gamma_{t,j} V_j + m_t + \overline{Z}_t$ with
$\overline{Z}^n \sim \mathcal{N}(0, K_{\overline{Z}})$ independent of the channel noise $V^n$. -/
@[ext]
structure CPInput (n : ℕ) where
  /-- Strictly lower-triangular feedback gain matrix $\Gamma \in \mathbb{R}^{n \times n}$. -/
  Γ : Matrix (Fin n) (Fin n) ℝ
  /-- Deterministic mean offset $m \in \mathbb{R}^n$ (incorporating initial state $S_0 = s$). -/
  mean : Fin n → ℝ
  /-- Positive semidefinite covariance matrix $K_{\overline{Z}}$ of $\overline{Z}^n$. -/
  covZ : Matrix (Fin n) (Fin n) ℝ
  /-- Strict causality: $\Gamma_{i,j} = 0$ for all $i \le j$. -/
  strictLower : ∀ i j : Fin n, i.val ≤ j.val → Γ i j = 0
  /-- Positive semidefiniteness of $K_{\overline{Z}}$. -/
  covZ_posSemidef : covZ.PosSemidef

/-- Zero Cover–Pombra channel input policy ($X_t = 0$). -/
def CPInput.zero (n : ℕ) : CPInput n where
  Γ := 0
  mean := 0
  covZ := 0
  strictLower _ _ _ := rfl
  covZ_posSemidef := Matrix.PosSemidef.zero

/-- Non-feedback i.i.d. Gaussian Cover–Pombra channel input policy
($X_t \sim \mathcal{N}(0, \kappa)$). -/
def CPInput.iid (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : CPInput n where
  Γ := 0
  mean := 0
  covZ := κ • (1 : Matrix (Fin n) (Fin n) ℝ)
  strictLower _ _ _ := rfl
  covZ_posSemidef := Matrix.PosSemidef.one.smul hκ

/-- Sample space $(\mathbb{R}^n) \times \mathbb{R}^n$ for the Cover–Pombra model carrying the
i.i.d. driving noise $W^n$ and the correlated Gaussian input innovations $\overline{Z}^n$. -/
abbrev OmegaCP (n : ℕ) : Type := (Fin n → ℝ) × EuclideanSpace ℝ (Fin n)

/-- Product Gaussian measure on `OmegaCP n` under which $W^n \sim \mathcal{N}(0, K_W I_n)$ and
$\overline{Z}^n \sim \mathcal{N}(0, K_{\overline{Z}})$ are independent. -/
noncomputable def cpProb (n : ℕ) (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) :
    Measure (OmegaCP n) :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).prod (multivariateGaussian 0 covZ)

/-- Definitional unfolding of `cpProb`. -/
theorem cpProb_def (n : ℕ) (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) :
    cpProb n kW covZ =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).prod
        (multivariateGaussian 0 covZ) := rfl

instance instIsProbabilityMeasureCpProb (n : ℕ) (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (cpProb n kW covZ) := by
  rw [cpProb_def]; infer_instance

/-- Driving Gaussian noise coordinate $W_t(\omega)$ on `OmegaCP n`. -/
def cpW {n : ℕ} (t : Fin n) (ω : OmegaCP n) : ℝ := ω.1 t

/-- Definitional unfolding of `cpW`. -/
theorem cpW_def {n : ℕ} (t : Fin n) : cpW t = fun ω : OmegaCP n ↦ ω.1 t := rfl

/-- Coordinate evaluation of `cpW`. -/
@[simp, grind =]
theorem cpW_apply {n : ℕ} (t : Fin n) (ω : OmegaCP n) : cpW t ω = ω.1 t := rfl

/-- Auxiliary correlated Gaussian input coordinate $\overline{Z}_t(\omega)$ on `OmegaCP n`. -/
def cpZBar {n : ℕ} (t : Fin n) (ω : OmegaCP n) : ℝ := ω.2 t

/-- Definitional unfolding of `cpZBar`. -/
theorem cpZBar_def {n : ℕ} (t : Fin n) : cpZBar t = fun ω : OmegaCP n ↦ ω.2 t := rfl

/-- Coordinate evaluation of `cpZBar`. -/
@[simp, grind =]
theorem cpZBar_apply {n : ℕ} (t : Fin n) (ω : OmegaCP n) : cpZBar t ω = ω.2 t := rfl

/-- ARMA$(a,c)$ noise state $S_t(\omega)$ on `OmegaCP n` with initial state $S_0 = s$. -/
def cpNoiseState {n : ℕ} (s c : ℝ) (t : Fin n) (ω : OmegaCP n) : ℝ :=
  armaStateSeq s c (fun k ↦ if h : k < n then cpW ⟨k, h⟩ ω else 0) t.val

/-- Definitional unfolding of `cpNoiseState`. -/
theorem cpNoiseState_def {n : ℕ} (s c : ℝ) (t : Fin n) (ω : OmegaCP n) :
    cpNoiseState s c t ω =
      armaStateSeq s c (fun k ↦ if h : k < n then cpW ⟨k, h⟩ ω else 0) t.val := rfl

/-- Initial state $S_0 = s$ of `cpNoiseState`. -/
@[simp, grind =]
theorem cpNoiseState_zero {n : ℕ} (s c : ℝ) (h0 : 0 < n) (ω : OmegaCP n) :
    cpNoiseState s c ⟨0, h0⟩ ω = s := rfl

/-- State transition $S_{k+1} = c S_k + W_k$ of `cpNoiseState`. -/
theorem cpNoiseState_succ {n : ℕ} (s c : ℝ) {k : ℕ} (hk : k + 1 < n) (ω : OmegaCP n) :
    cpNoiseState s c ⟨k + 1, hk⟩ ω =
      c * cpNoiseState s c ⟨k, Nat.lt_of_succ_lt hk⟩ ω + cpW ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  simp only [cpNoiseState_def, armaStateSeq_succ, dite_eq_left (Nat.lt_of_succ_lt hk)]

/-- ARMA$(a,c)$ channel noise process $V_t(\omega) = (c - a) S_t(\omega) + W_t(\omega)$ on
`OmegaCP n`. -/
def cpNoise {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaCP n) : ℝ :=
  (c - a) * cpNoiseState s c t ω + cpW t ω

/-- Definitional unfolding of `cpNoise`. -/
theorem cpNoise_def {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaCP n) :
    cpNoise a c s t ω = (c - a) * cpNoiseState s c t ω + cpW t ω := rfl

/-- Coordinate evaluation of `cpNoise`. -/
@[simp, grind =]
theorem cpNoise_apply {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaCP n) :
    cpNoise a c s t ω = (c - a) * cpNoiseState s c t ω + cpW t ω := rfl

/-- Cover–Pombra strictly causal channel input
$X_t(\omega) = \sum_{j < n} \Gamma_{t,j} V_j(\omega) + m_t + \overline{Z}_t(\omega)$. -/
def cpInput {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) : ℝ :=
  (∑ j : Fin n, inp.Γ t j * cpNoise a c s j ω) + inp.mean t + cpZBar t ω

/-- Definitional unfolding of `cpInput`. -/
theorem cpInput_def {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) :
    cpInput a c s inp t ω =
      (∑ j : Fin n, inp.Γ t j * cpNoise a c s j ω) + inp.mean t + cpZBar t ω := rfl

/-- Coordinate evaluation of `cpInput`. -/
@[simp, grind =]
theorem cpInput_apply {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) :
    cpInput a c s inp t ω =
      (∑ j : Fin n, inp.Γ t j * cpNoise a c s j ω) + inp.mean t + cpZBar t ω := rfl

/-- Cover–Pombra channel output $Y_t(\omega) = X_t(\omega) + V_t(\omega)$. -/
def cpOutput {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) : ℝ :=
  cpInput a c s inp t ω + cpNoise a c s t ω

/-- Definitional unfolding of `cpOutput`. -/
theorem cpOutput_def {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) :
    cpOutput a c s inp t ω = cpInput a c s inp t ω + cpNoise a c s t ω := rfl

/-- Coordinate evaluation of `cpOutput`. -/
@[simp, grind =]
theorem cpOutput_apply {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n) (ω : OmegaCP n) :
    cpOutput a c s inp t ω = cpInput a c s inp t ω + cpNoise a c s t ω := rfl

/-- Finite-horizon average expected squared input power
$\frac{1}{n} \sum_{t=0}^{n-1} \mathbb{E}[X_t^2]$ of a Cover–Pombra input `inp`. -/
noncomputable def cpPower (n : ℕ) (a c s kW : ℝ) (inp : CPInput n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, (cpInput a c s inp t ω) ^ 2 ∂cpProb n kW inp.covZ

/-- Definitional unfolding of `cpPower`. -/
theorem cpPower_def (n : ℕ) (a c s kW : ℝ) (inp : CPInput n) :
    cpPower n a c s kW inp =
      (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, (cpInput a c s inp t ω) ^ 2 ∂cpProb n kW inp.covZ := rfl

/-- Evaluation of `cpPower`. -/
@[simp, grind =]
theorem cpPower_apply (n : ℕ) (a c s kW : ℝ) (inp : CPInput n) :
    cpPower n a c s kW inp =
      (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, (cpInput a c s inp t ω) ^ 2 ∂cpProb n kW inp.covZ := rfl

/-- Real-valued differential-entropy mutual information $(h(Y^n) - h(V^n)).\mathrm{toReal}$
for a Cover–Pombra input `inp` (shown below in `cpMutualInfo_ereal_eq` to coincide exactly
with the untruncated `EReal` difference for every `inp : CPInput n` when $K_W > 0$). -/
noncomputable def cpMutualInfo (n : ℕ) (a c s kW : ℝ) (inp : CPInput n) : ℝ :=
  (InformationTheory.multivariateDiffEntropy
      ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω)) -
    InformationTheory.multivariateDiffEntropy
      ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω))).toReal

/-- Definitional unfolding of `cpMutualInfo`. -/
theorem cpMutualInfo_def (n : ℕ) (a c s kW : ℝ) (inp : CPInput n) :
    cpMutualInfo n a c s kW inp =
      (InformationTheory.multivariateDiffEntropy
          ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω)) -
        InformationTheory.multivariateDiffEntropy
          ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω))).toReal :=
  rfl

/-- Finite-horizon Cover–Pombra $n$-block feedback capacity $C_n(\kappa, s)$. -/
noncomputable def coverPombraCapacity (n : ℕ) (a c s kW κ : ℝ) : ℝ :=
  sSup {I : ℝ | ∃ inp : CPInput n, cpPower n a c s kW inp ≤ κ ∧ I = cpMutualInfo n a c s kW inp}

/-- Definitional unfolding of `coverPombraCapacity`. -/
theorem coverPombraCapacity_def (n : ℕ) (a c s kW κ : ℝ) :
    coverPombraCapacity n a c s kW κ =
      sSup {I : ℝ | ∃ inp : CPInput n,
        cpPower n a c s kW inp ≤ κ ∧ I = cpMutualInfo n a c s kW inp} := rfl

/-- Sequential Kalman-filter $n$-FTFI capacity
$\sup_{(\Lambda_t, K_{Z,t}): \frac{1}{n}\sum (\Lambda_t^2 K_t + K_{Z,t}) \le \kappa}
\frac{1}{2}\sum_{t=0}^{n-1} \log(\mathrm{innovVar}(K_t, \Lambda_t, K_{Z,t}) / K_W)$. -/
noncomputable def nFTFICapacity (n : ℕ) (a c kW κ : ℝ) : ℝ :=
  sSup {I : ℝ | ∃ lamSeq kZSeq : ℕ → ℝ, (∀ t, 0 ≤ kZSeq t) ∧
    seqPower n a c kW lamSeq kZSeq ≤ κ ∧ I = seqInfo a c kW n lamSeq kZSeq}

/-- Definitional unfolding of `nFTFICapacity`. -/
theorem nFTFICapacity_def (n : ℕ) (a c kW κ : ℝ) :
    nFTFICapacity n a c kW κ =
      sSup {I : ℝ | ∃ lamSeq kZSeq : ℕ → ℝ, (∀ t, 0 ≤ kZSeq t) ∧
        seqPower n a c kW lamSeq kZSeq ≤ κ ∧ I = seqInfo a c kW n lamSeq kZSeq} := rfl

end CoverPombraDefs

/-! ### 2. Gaussian, covariance, and Hilbert-space $L^2$ toolkit on `OmegaCP n` -/

section CoverPombraToolkit

/-- The product measure of i.i.d. scalar Gaussians on `Fin n → ℝ` is Gaussian. -/
theorem isGaussian_pi_gaussianReal (n : ℕ) (kW : ℝ) :
    IsGaussian (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 kW.toNNReal
  have h_eval : ∀ t, HasGaussianLaw (fun ω : Fin n → ℝ ↦ ω t) (Measure.pi μ) := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, by
      rw [(measurePreserving_eval μ t).map_eq]; infer_instance⟩
  have h_indep : iIndepFun (fun t (ω : Fin n → ℝ) ↦ ω t) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_id : HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) (Measure.pi μ) :=
    h_indep.hasGaussianLaw h_eval
  simpa using h_id.isGaussian_map

instance instIsGaussianCpProb (n : ℕ) (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) :
    IsGaussian (cpProb n kW covZ) := by
  have : IsGaussian (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) :=
    isGaussian_pi_gaussianReal n kW
  rw [cpProb_def]; infer_instance

/-- Under `cpProb n kW covZ`, `cpW t` has law `gaussianReal 0 kW.toNNReal`. -/
theorem hasLaw_cpW {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    HasLaw (cpW t) (gaussianReal 0 kW.toNNReal) (cpProb n kW covZ) where
  aemeasurable := ((measurable_pi_apply t).comp measurable_fst).aemeasurable
  map_eq := by
    let μ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 kW.toNNReal
    rw [cpW_def, cpProb_def, show (fun ω : OmegaCP n ↦ ω.1 t) = (fun x : Fin n → ℝ ↦ x t) ∘
        Prod.fst from rfl, ← Measure.map_map (measurable_pi_apply t) measurable_fst,
      measurePreserving_fst.map_eq, (measurePreserving_eval μ t).map_eq]

/-- Zero expectation of `cpW t` under `cpProb`. -/
theorem integral_cpW {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∫ ω, cpW t ω ∂cpProb n kW covZ = 0 := by
  rw [(hasLaw_cpW kW covZ t).integral_eq, integral_id_gaussianReal]

/-- Variance `Var[cpW t; cpProb n kW covZ] = kW` when `0 ≤ kW`. -/
theorem variance_cpW {n : ℕ} {kW : ℝ} (hkW : 0 ≤ kW) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n) : Var[cpW t; cpProb n kW covZ] = kW := by
  rw [(hasLaw_cpW kW covZ t).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hkW]

/-- Zero expectation of `cpZBar t` under `cpProb`. -/
theorem integral_cpZBar {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∫ ω, cpZBar t ω ∂cpProb n kW covZ = 0 := by
  have hmp : MeasurePreserving (Prod.snd : OmegaCP n → EuclideanSpace ℝ (Fin n))
      (cpProb n kW covZ) (multivariateGaussian 0 covZ) := by
    rw [cpProb_def]; exact measurePreserving_snd
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) t).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 covZ))
  have hmap : (cpProb n kW covZ).map Prod.snd = multivariateGaussian 0 covZ := hmp.map_eq
  change ∫ (x : EuclideanSpace ℝ (Fin n)), x.ofLp t ∂multivariateGaussian 0 covZ =
      (EuclideanSpace.proj (𝕜 := ℝ) t) (∫ x, x ∂multivariateGaussian 0 covZ) at hc
  rw [integral_id_multivariateGaussian, map_zero, ← hmap,
    integral_map measurable_snd.aemeasurable (by fun_prop)] at hc
  exact hc

/-- Linear map viewing `cpW t` as a continuous linear functional on `OmegaCP n`. -/
def cpWLin {n : ℕ} (t : Fin n) : OmegaCP n →ₗ[ℝ] ℝ where
  toFun := cpW t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map viewing `cpZBar t` as a continuous linear functional on `OmegaCP n`. -/
def cpZBarLin {n : ℕ} (t : Fin n) : OmegaCP n →ₗ[ℝ] ℝ where
  toFun := cpZBar t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any linear functional on the finite-dimensional space `OmegaCP n` is continuous. -/
theorem continuous_linear {n : ℕ} (f : OmegaCP n →ₗ[ℝ] ℝ) : Continuous f :=
  f.continuous_of_finiteDimensional

private lemma measurable_linear {n : ℕ} (f : OmegaCP n →ₗ[ℝ] ℝ) : Measurable f :=
  (continuous_linear f).measurable

private lemma hasGaussianLaw_linear_add_const {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) (c : ℝ) :
    HasGaussianLaw (fun ω ↦ f ω + c) (cpProb n kW covZ) := by
  let Lc : OmegaCP n →L[ℝ] ℝ := ⟨f, continuous_linear f⟩
  have hmap : (cpProb n kW covZ).map (fun ω ↦ f ω + c) =
      ((cpProb n kW covZ).map Lc).map (fun y ↦ y + c) := by
    rw [show (fun ω ↦ f ω + c) = (fun y ↦ y + c) ∘ Lc from rfl,
      ← Measure.map_map (by fun_prop) Lc.continuous.measurable]
  exact ⟨(by fun_prop : Measurable fun ω ↦ Lc ω + c).aemeasurable, by rw [hmap]; infer_instance⟩

/-- Every linear functional on `OmegaCP n` belongs to `L^2(cpProb n kW covZ)`. -/
theorem memLp_two_linear {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) : MemLp f 2 (cpProb n kW covZ) := by
  simpa using (hasGaussianLaw_linear_add_const kW covZ f 0).memLp_two

private lemma memLp_two_linear_add_const {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) (c : ℝ) : MemLp (fun ω ↦ f ω + c) 2 (cpProb n kW covZ) :=
  hasGaussianLaw_linear_add_const kW covZ f c |>.memLp_two

/-- Embedding of a linear functional on `OmegaCP n` into `Lp ℝ 2 (cpProb n kW covZ)`. -/
noncomputable def cpLp {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) : Lp ℝ 2 (cpProb n kW covZ) :=
  (memLp_two_linear kW covZ f).toLp f

private lemma coeFn_cpLp {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) :
    (cpLp kW covZ f : OmegaCP n → ℝ) =ᵐ[cpProb n kW covZ] f :=
  (memLp_two_linear kW covZ f).coeFn_toLp

private lemma cpLp_add {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f g : OmegaCP n →ₗ[ℝ] ℝ) : cpLp kW covZ (f + g) = cpLp kW covZ f + cpLp kW covZ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cpLp kW covZ (f + g),
    Lp.coeFn_add (cpLp kW covZ f) (cpLp kW covZ g),
    coeFn_cpLp kW covZ f, coeFn_cpLp kW covZ g] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, LinearMap.add_apply]

private lemma cpLp_sub {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f g : OmegaCP n →ₗ[ℝ] ℝ) : cpLp kW covZ (f - g) = cpLp kW covZ f - cpLp kW covZ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cpLp kW covZ (f - g),
    Lp.coeFn_sub (cpLp kW covZ f) (cpLp kW covZ g),
    coeFn_cpLp kW covZ f, coeFn_cpLp kW covZ g] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, LinearMap.sub_apply]

private lemma cpLp_smul {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) : cpLp kW covZ (r • f) = r • cpLp kW covZ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cpLp kW covZ (r • f),
    Lp.coeFn_smul r (cpLp kW covZ f), coeFn_cpLp kW covZ f] with ω h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, LinearMap.smul_apply]

private lemma cpLp_zero {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ) :
    cpLp kW covZ 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cpLp kW covZ 0, Lp.coeFn_zero ℝ 2 (cpProb n kW covZ)] with ω h1 h2
  rw [h1, h2, LinearMap.zero_apply, Pi.zero_apply]

private lemma cpLp_sum {n : ℕ} {ι : Type*} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset ι) (f : ι → OmegaCP n →ₗ[ℝ] ℝ) :
    cpLp kW covZ (∑ i ∈ s, f i) = ∑ i ∈ s, cpLp kW covZ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cpLp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cpLp_add, ih]

/-- Inner product of two `cpLp` embeddings equals the integral of their product. -/
theorem inner_cpLp {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f g : OmegaCP n →ₗ[ℝ] ℝ) :
    ⟪cpLp kW covZ f, cpLp kW covZ g⟫_ℝ = ∫ ω, f ω * g ω ∂cpProb n kW covZ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cpLp kW covZ f, coeFn_cpLp kW covZ g] with ω hf hg
  rw [RCLike.inner_apply, conj_trivial, hf, hg, mul_comm]

private lemma norm_sq_cpLp {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) :
    ‖cpLp kW covZ f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂cpProb n kW covZ := by
  rw [← real_inner_self_eq_norm_sq, inner_cpLp]; simp_rw [sq]

/-- Distinct driving noise coordinates `cpWLin t` and `cpWLin j` are orthogonal in `L^2`. -/
theorem inner_cpLp_wLin_ne {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    {t j : Fin n} (htj : t ≠ j) :
    ⟪cpLp kW covZ (cpWLin t), cpLp kW covZ (cpWLin j)⟫_ℝ = 0 := by
  let P := cpProb n kW covZ
  have hpi0 : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind0 : (fun x : Fin n → ℝ ↦ x t) ⟂ᵢ[Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal]
      (fun x : Fin n → ℝ ↦ x j) := hpi0.indepFun htj
  have hmp : MeasurePreserving (Prod.fst : OmegaCP n → Fin n → ℝ) P
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) := by
    rw [show P = cpProb n kW covZ from rfl, cpProb_def]; exact measurePreserving_fst
  have hind : cpW t ⟂ᵢ[P] cpW j := by
    rw [cpW_def, cpW_def]
    refine (indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply t).comp measurable_fst).aemeasurable
      ((measurable_pi_apply j).comp measurable_fst).aemeasurable).mpr ?_
    have h1 : P.map (fun ω ↦ (ω.1 t, ω.1 j)) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ (x t, x j)) := by
      rw [show (fun ω : OmegaCP n ↦ (ω.1 t, ω.1 j)) = (fun x : Fin n → ℝ ↦ (x t, x j)) ∘
          Prod.fst from rfl, ← Measure.map_map (by fun_prop) measurable_fst, hmp.map_eq]
    have h2 : P.map (fun ω ↦ ω.1 t) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ x t) := by
      rw [show (fun ω : OmegaCP n ↦ ω.1 t) = (fun x : Fin n → ℝ ↦ x t) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp.map_eq]
    have h3 : P.map (fun ω ↦ ω.1 j) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ x j) := by
      rw [show (fun ω : OmegaCP n ↦ ω.1 j) = (fun x : Fin n → ℝ ↦ x j) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply j) measurable_fst, hmp.map_eq]
    have h0eq : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ (x t, x j)) =
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ x t)).prod
          ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal).map (fun x ↦ x j)) :=
      hind0.map_prod_eq_prod_map_map (measurable_pi_apply t).aemeasurable
        (measurable_pi_apply j).aemeasurable
    exact h1.trans (h0eq.trans (by
      rw [← h2, ← h3]
      rfl))
  have hcov := hind.covariance_eq_zero (memLp_two_linear kW covZ (cpWLin t))
    (memLp_two_linear kW covZ (cpWLin j))
  change cov[fun ω : OmegaCP n ↦ cpWLin t ω, fun ω ↦ cpWLin j ω; cpProb n kW covZ] = 0 at hcov
  rw [covariance_eq_sub (memLp_two_linear kW covZ (cpWLin t))
      (memLp_two_linear kW covZ (cpWLin j))] at hcov
  have hIt : ∫ ω, cpWLin t ω ∂cpProb n kW covZ = 0 := integral_cpW kW covZ t
  have hIj : ∫ ω, cpWLin j ω ∂cpProb n kW covZ = 0 := integral_cpW kW covZ j
  rw [hIt, hIj, mul_zero, sub_zero] at hcov
  rw [inner_cpLp]
  exact hcov

/-- Noise coordinates `cpWLin t` and auxiliary input innovations `cpZBarLin j` are orthogonal in
`L^2`. -/
theorem inner_cpLp_wLin_zBarLin {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (t j : Fin n) :
    ⟪cpLp kW covZ (cpWLin t), cpLp kW covZ (cpZBarLin j)⟫_ℝ = 0 := by
  let P := cpProb n kW covZ
  have hind : cpW t ⟂ᵢ[P] cpZBar j := by
    rw [show P = cpProb n kW covZ from rfl, cpProb_def]
    exact indepFun_prod (measurable_pi_apply t)
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hcov := hind.covariance_eq_zero (memLp_two_linear kW covZ (cpWLin t))
    (memLp_two_linear kW covZ (cpZBarLin j))
  change cov[fun ω : OmegaCP n ↦ cpWLin t ω, fun ω ↦ cpZBarLin j ω; cpProb n kW covZ] = 0
    at hcov
  rw [covariance_eq_sub (memLp_two_linear kW covZ (cpWLin t))
      (memLp_two_linear kW covZ (cpZBarLin j))] at hcov
  have hIt : ∫ ω, cpWLin t ω ∂cpProb n kW covZ = 0 := integral_cpW kW covZ t
  have hIj : ∫ ω, cpZBarLin j ω ∂cpProb n kW covZ = 0 := integral_cpZBar kW covZ j
  rw [hIt, hIj, mul_zero, sub_zero] at hcov
  rw [inner_cpLp]
  exact hcov

private lemma norm_sq_cpLp_wLin {n : ℕ} {kW : ℝ} (hkW : 0 ≤ kW)
    (covZ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ‖cpLp kW covZ (cpWLin t)‖ ^ 2 = kW := by
  have hv := variance_cpW hkW covZ t
  change Var[fun ω : OmegaCP n ↦ cpWLin t ω; cpProb n kW covZ] = kW at hv
  rw [variance_eq_sub (memLp_two_linear kW covZ (cpWLin t))] at hv
  have hIt : ∫ ω, cpWLin t ω ∂cpProb n kW covZ = 0 := integral_cpW kW covZ t
  rw [hIt, zero_pow (by norm_num), sub_zero] at hv
  rw [norm_sq_cpLp]
  simpa [sq] using hv

private lemma cp_integral_linear_eq_zero {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (f : OmegaCP n →ₗ[ℝ] ℝ) : ∫ ω, f ω ∂cpProb n kW covZ = 0 := by
  let P := cpProb n kW covZ
  have hpiG : IsGaussian (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) :=
    isGaussian_pi_gaussianReal n kW
  have hfst : ∫ ω : OmegaCP n, ω.1 ∂P = 0 := by
    have hmp : MeasurePreserving (Prod.fst : OmegaCP n → Fin n → ℝ) P
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) :=
      by rw [show P = cpProb n kW covZ from rfl, cpProb_def]; exact measurePreserving_fst
    have h1 : ∫ x : Fin n → ℝ, id x ∂(P.map Prod.fst) = ∫ ω : OmegaCP n, id (Prod.fst ω) ∂P :=
      integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
    change ∫ ω : OmegaCP n, Prod.fst ω ∂P = 0
    rw [show (fun ω : OmegaCP n ↦ Prod.fst ω) = fun ω ↦ id (Prod.fst ω) from rfl,
      ← h1, hmp.map_eq]
    ext t
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) t).integral_comp_comm
      (IsGaussian.integrable_id (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal))
    have hlaw : ∫ x : Fin n → ℝ, x t ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 kW.toNNReal) =
        0 := by
      let μ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 kW.toNNReal
      have hmap : ∫ y : ℝ, y ∂((Measure.pi μ).map (fun x : Fin n → ℝ ↦ x t)) =
          ∫ x : Fin n → ℝ, x t ∂(Measure.pi μ) :=
        integral_map (measurable_pi_apply t).aemeasurable aestronglyMeasurable_id
      rw [← hmap, (measurePreserving_eval μ t).map_eq, integral_id_gaussianReal]
    exact hproj.symm.trans hlaw
  have hsnd : ∫ ω : OmegaCP n, ω.2 ∂P = 0 := by
    have hmp : MeasurePreserving (Prod.snd : OmegaCP n → EuclideanSpace ℝ (Fin n)) P
        (multivariateGaussian 0 covZ) := by
      rw [show P = cpProb n kW covZ from rfl, cpProb_def]; exact measurePreserving_snd
    have h1 : ∫ y : EuclideanSpace ℝ (Fin n), id y ∂(P.map Prod.snd) =
        ∫ ω : OmegaCP n, id (Prod.snd ω) ∂P :=
      integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
    change ∫ ω : OmegaCP n, Prod.snd ω ∂P = 0
    rw [show (fun ω : OmegaCP n ↦ Prod.snd ω) = fun ω ↦ id (Prod.snd ω) from rfl,
      ← h1, hmp.map_eq]
    exact integral_id_multivariateGaussian
  have hid : ∫ ω : OmegaCP n, ω ∂P = 0 := by
    have hP_int : Integrable (id : OmegaCP n → OmegaCP n) P := IsGaussian.integrable_id (μ := P)
    have hc1 := (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
      (EuclideanSpace ℝ (Fin n))).integral_comp_comm hP_int
    have hc2 := (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
      (EuclideanSpace ℝ (Fin n))).integral_comp_comm hP_int
    exact Prod.ext (hc1.symm.trans hfst) (hc2.symm.trans hsnd)
  have hL := (⟨f, continuous_linear f⟩ : OmegaCP n →L[ℝ] ℝ).integral_comp_comm
    (IsGaussian.integrable_id (μ := P))
  simpa [hid] using hL

private lemma cp_map_toLp_zeroMean_diag {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → OmegaCP n →ₗ[ℝ] ℝ) (D : Fin n → ℝ) (hD : ∀ t, 0 ≤ D t)
    (hvar : ∀ t, ‖cpLp kW covZ (X t)‖ ^ 2 = D t)
    (hcov : ∀ {i j}, i ≠ j → ⟪cpLp kW covZ (X i), cpLp kW covZ (X j)⟫_ℝ = 0) :
    (cpProb n kW covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ X t ω) =
      multivariateGaussian 0 (Matrix.diagonal D) := by
  let P := cpProb n kW covZ
  let L0 : OmegaCP n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun t ↦ ⟨X t, continuous_linear (X t)⟩
  let L : OmegaCP n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp L0
  have hU_eq : (WithLp.toLp 2 ∘ fun ω t ↦ X t ω) = L := by ext ω t; rfl
  have hU_gauss : HasGaussianLaw (L : OmegaCP n → EuclideanSpace ℝ (Fin n)) P :=
    ⟨L.continuous.measurable.aemeasurable, inferInstance⟩
  have hU_isG : IsGaussian (P.map L) := hU_gauss.isGaussian_map
  rw [hU_eq]
  apply IsGaussian.ext
  · change ∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map L) =
        ∫ x : EuclideanSpace ℝ (Fin n), x ∂multivariateGaussian 0 (Matrix.diagonal D)
    rw [integral_id_multivariateGaussian]
    ext t
    have hmap := integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      hU_gauss.aemeasurable aestronglyMeasurable_id
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) t).integral_comp_comm hU_gauss.integrable
    change (∫ x, x ∂(P.map L)).ofLp t = (0 : EuclideanSpace ℝ (Fin n)).ofLp t
    rw [hmap, PiLp.zero_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) t) (∫ ω, L ω ∂P) = 0
    rw [← hc]
    exact cp_integral_linear_eq_zero kW covZ (X t)
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map L) (IsGaussian.memLp_two_id (μ := P.map L)) x y,
      covarianceBilin_multivariateGaussian (Matrix.posSemidef_diagonal_iff.mpr hD) x y]
    have hcov_mat : TauCeti.covMatrix (P.map L) = Matrix.diagonal D := by
      ext i j
      rw [TauCeti.covMatrix_apply,
        covariance_map_fun (by fun_prop) (by fun_prop) hU_gauss.aemeasurable]
      change cov[fun ω : OmegaCP n ↦ X i ω, fun ω ↦ X j ω; P] = Matrix.diagonal D i j
      rw [covariance_eq_sub (memLp_two_linear kW covZ (X i)) (memLp_two_linear kW covZ (X j)),
        cp_integral_linear_eq_zero, cp_integral_linear_eq_zero, mul_zero, sub_zero]
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.diagonal_apply_eq]
        have hv := hvar i
        rw [norm_sq_cpLp] at hv
        change ∫ ω, (X i ω * X i ω) ∂P = D i
        simpa only [sq] using hv
      · rw [Matrix.diagonal_apply_ne _ hij]
        simpa [inner_cpLp] using hcov hij
    rw [hcov_mat]
    simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma diffEntropy_lowerUnitriangular_ae {n : ℕ} {P : Measure (OmegaCP n)}
    {U T : OmegaCP n → EuclideanSpace ℝ (Fin n)} {D : Fin n → ℝ}
    (hD : ∀ t, 0 < D t) {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (hLdiag : ∀ t, L t t = 1) (c : EuclideanSpace ℝ (Fin n)) (hUm : Measurable U)
    (hU : P.map U = multivariateGaussian 0 (Matrix.diagonal D))
    (hTU : T =ᵐ[P] fun ω ↦ L.toEuclideanLin (U ω) + c) :
    InformationTheory.multivariateDiffEntropy (P.map T) =
      (((Fintype.card (Fin n) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * ∑ t : Fin n, Real.log (D t) : ℝ) : EReal) := by
  have hD_pd : (Matrix.diagonal D).PosDef := Matrix.posDef_diagonal_iff.mpr hD
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_eq_one fun t _ ↦ hLdiag t
  have hL_inj : Function.Injective L.vecMul :=
    Matrix.vecMul_injective_of_isUnit (L.isUnit_iff_isUnit_det.mpr (hL_det ▸ isUnit_one))
  have hS_pd : (L * Matrix.diagonal D * Lᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_pd.mul_mul_conjTranspose_same hL_inj
  have hT_map : P.map T = multivariateGaussian c (L * Matrix.diagonal D * Lᵀ) := by
    rw [Measure.map_congr hTU,
      show (fun ω ↦ L.toEuclideanLin (U ω) + c) = (fun x ↦ L.toEuclideanLin x + c) ∘ U from rfl,
      ← Measure.map_map (by fun_prop) hUm, hU]
    simpa using TauCeti.Probability.map_affine_multivariateGaussian 0 hD_pd.posSemidef L c
  have hS_det : (L * Matrix.diagonal D * Lᵀ).det = ∏ t : Fin n, D t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, Matrix.det_diagonal]; ring
  rw [hT_map, InformationTheory.multivariateDiffEntropy_multivariateGaussian c hS_pd, hS_det,
    Real.log_prod fun t _ ↦ (hD t).ne']

/-- Linear expansion of `armaStateSeq s c W k` in terms of `s` and `W 0, ..., W (k - 1)`. -/
theorem cpArmaStateSeq_linear_rep (s c : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaStateSeq s c W k =
      c ^ k * s + ∑ j ∈ Finset.range k, c ^ (k - 1 - j) * W j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [armaStateSeq_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_mul, mul_add, Finset.mul_sum]
      have hpow : ∑ j ∈ Finset.range k, c * (c ^ (k - 1 - j) * W j) =
          ∑ j ∈ Finset.range k, c ^ (k - j) * W j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - j = (k - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hpow]; ring

end CoverPombraToolkit

/-! ### 3. Converse: every Cover–Pombra policy reduces to a sequential Kalman policy -/

section ConverseKalmanReduction

private noncomputable def cpSCenNat {n : ℕ} (c : ℝ) : ℕ → OmegaCP n →ₗ[ℝ] ℝ
  | 0 => 0
  | k + 1 => c • cpSCenNat c k + if h : k < n then cpWLin ⟨k, h⟩ else 0

private lemma cpSCenNat_zero {n : ℕ} (c : ℝ) : cpSCenNat (n := n) c 0 = 0 := rfl

private lemma cpSCenNat_succ {n : ℕ} (c : ℝ) (k : ℕ) :
    cpSCenNat (n := n) c (k + 1) =
      c • cpSCenNat c k + if h : k < n then cpWLin ⟨k, h⟩ else 0 := rfl

private lemma cpNoiseState_eq_cpSCenNat {n : ℕ} (s c : ℝ) (t : Fin n) (ω : OmegaCP n) :
    cpNoiseState s c t ω = cpSCenNat c t.val ω + c ^ t.val * s := by
  obtain ⟨k, hk⟩ := t
  dsimp only [cpNoiseState_def]
  induction k with
  | zero => simp [cpSCenNat_zero]
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [armaStateSeq_succ, ih hk', cpSCenNat_succ, dite_eq_left hk',
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dite_eq_left hk',
        show (cpWLin ⟨k, hk'⟩ : OmegaCP n → ℝ) ω = cpW ⟨k, hk'⟩ ω from rfl, pow_succ']
      ring

private noncomputable def cpVCenLin {n : ℕ} (a c : ℝ) (t : Fin n) : OmegaCP n →ₗ[ℝ] ℝ :=
  (c - a) • cpSCenNat c t.val + cpWLin t

private lemma cpNoise_eq_cpVCenLin {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaCP n) :
    cpNoise a c s t ω = cpVCenLin a c t ω + (c - a) * c ^ t.val * s := by
  simp only [cpNoise_apply, cpVCenLin, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    cpNoiseState_eq_cpSCenNat]
  change (c - a) * (cpSCenNat c t.val ω + c ^ t.val * s) + cpW t ω =
    (c - a) * cpSCenNat c t.val ω + cpW t ω + (c - a) * c ^ t.val * s
  ring

private noncomputable def cpXCenLin {n : ℕ} (a c : ℝ) (inp : CPInput n) (t : Fin n) :
    OmegaCP n →ₗ[ℝ] ℝ :=
  (∑ j : Fin n, inp.Γ t j • cpVCenLin a c j) + cpZBarLin t

private lemma cpInput_eq_cpXCenLin {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n)
    (ω : OmegaCP n) :
    cpInput a c s inp t ω =
      cpXCenLin a c inp t ω +
        (inp.mean t + ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)) := by
  simp only [cpInput_apply, cpXCenLin, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, cpNoise_eq_cpVCenLin, mul_add, Finset.sum_add_distrib]
  change (∑ j : Fin n, inp.Γ t j * cpVCenLin a c j ω) +
      (∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)) + inp.mean t + cpZBar t ω =
    (∑ j : Fin n, inp.Γ t j * cpVCenLin a c j ω) + cpZBar t ω +
      (inp.mean t + ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s))
  ring

private noncomputable def cpYCenLin {n : ℕ} (a c : ℝ) (inp : CPInput n) (t : Fin n) :
    OmegaCP n →ₗ[ℝ] ℝ :=
  cpXCenLin a c inp t + cpVCenLin a c t

private lemma cpOutput_eq_cpYCenLin {n : ℕ} (a c s : ℝ) (inp : CPInput n) (t : Fin n)
    (ω : OmegaCP n) :
    cpOutput a c s inp t ω =
      cpYCenLin a c inp t ω +
        (inp.mean t + (c - a) * c ^ t.val * s +
          ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)) := by
  simp only [cpOutput_apply, cpYCenLin, LinearMap.add_apply, cpInput_eq_cpXCenLin,
    cpNoise_eq_cpVCenLin]
  ring

private lemma inner_cpWLin_cpSCenNat_of_le {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (t : Fin n) {k : ℕ} (hkt : k ≤ t.val) :
    ⟪cpLp kW covZ (cpWLin t), cpLp kW covZ (cpSCenNat c k)⟫_ℝ = 0 := by
  induction k with
  | zero => simp [cpSCenNat_zero, cpLp_zero]
  | succ k ih =>
      have hk' : k ≤ t.val := Nat.le_of_succ_le hkt
      rw [cpSCenNat_succ, cpLp_add, cpLp_smul, inner_add_right, inner_smul_right, ih hk',
        mul_zero, zero_add]
      split_ifs with hk
      · exact inner_cpLp_wLin_ne kW covZ (Fin.ne_of_val_ne (by dsimp; omega))
      · simp [cpLp_zero]

private lemma inner_cpWLin_cpVCenLin_of_lt {n : ℕ} (kW : ℝ) (covZ : Matrix (Fin n) (Fin n) ℝ)
    (a c : ℝ) {t j : Fin n} (hjt : j.val < t.val) :
    ⟪cpLp kW covZ (cpWLin t), cpLp kW covZ (cpVCenLin a c j)⟫_ℝ = 0 := by
  rw [cpVCenLin, cpLp_add, cpLp_smul, inner_add_right, inner_smul_right,
    inner_cpWLin_cpSCenNat_of_le kW covZ c t hjt.le,
    inner_cpLp_wLin_ne kW covZ (Fin.ne_of_val_ne hjt.ne')]
  ring

private lemma inner_cpWLin_cpXCenLin {n : ℕ} (kW : ℝ) (a c : ℝ) (inp : CPInput n) (t : Fin n) :
    ⟪cpLp kW inp.covZ (cpWLin t), cpLp kW inp.covZ (cpXCenLin a c inp t)⟫_ℝ = 0 := by
  rw [cpXCenLin, cpLp_add, cpLp_sum, inner_add_right, inner_sum,
    inner_cpLp_wLin_zBarLin kW inp.covZ t t, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [cpLp_smul, inner_smul_right]
  rcases lt_or_ge j.val t.val with hlt | hge
  · rw [inner_cpWLin_cpVCenLin_of_lt kW inp.covZ a c hlt, mul_zero]
  · rw [inp.strictLower t j hge, zero_mul]

private lemma inner_cpWLin_cpYCenLin_of_lt {n : ℕ} (kW : ℝ) (a c : ℝ) (inp : CPInput n)
    {t j : Fin n} (hjt : j.val < t.val) :
    ⟪cpLp kW inp.covZ (cpWLin t), cpLp kW inp.covZ (cpYCenLin a c inp j)⟫_ℝ = 0 := by
  rw [cpYCenLin, cpLp_add, inner_add_right]
  have h1 : ⟪cpLp kW inp.covZ (cpWLin t), cpLp kW inp.covZ (cpXCenLin a c inp j)⟫_ℝ = 0 := by
    rw [cpXCenLin, cpLp_add, cpLp_sum, inner_add_right, inner_sum,
      inner_cpLp_wLin_zBarLin kW inp.covZ t j, add_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [cpLp_smul, inner_smul_right]
    rcases lt_or_ge r.val j.val with hrj | hjr
    · rw [inner_cpWLin_cpVCenLin_of_lt kW inp.covZ a c (lt_trans hrj hjt), mul_zero]
    · rw [inp.strictLower j r hjr, zero_mul]
  rw [h1, inner_cpWLin_cpVCenLin_of_lt kW inp.covZ a c hjt, add_zero]

private noncomputable def cpPastSub {n : ℕ} (a c kW : ℝ) (inp : CPInput n) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (cpProb n kW inp.covZ)) :=
  Submodule.span ℝ ((Finset.range k : Set ℕ).image
    (fun j ↦ if hj : j < n then cpLp kW inp.covZ (cpYCenLin a c inp ⟨j, hj⟩) else 0))

private lemma finiteDimensional_cpPastSub {n : ℕ} (a c kW : ℝ) (inp : CPInput n) (k : ℕ) :
    FiniteDimensional ℝ (cpPastSub a c kW inp k) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)

private instance instHasOrthogonalProjectionCpPastSub {n : ℕ} (a c kW : ℝ) (inp : CPInput n)
    (k : ℕ) : (cpPastSub a c kW inp k).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (cpPastSub a c kW inp k) := finiteDimensional_cpPastSub a c kW inp k
  have hc : IsComplete (cpPastSub a c kW inp k : Set (Lp ℝ 2 (cpProb n kW inp.covZ))) :=
    (cpPastSub a c kW inp k).isClosed_of_finiteDimensional.isComplete
  have : CompleteSpace (cpPastSub a c kW inp k) := completeSpace_coe_iff_isComplete.mpr hc
  infer_instance

private lemma cpPastSub_zero {n : ℕ} (a c kW : ℝ) (inp : CPInput n) :
    cpPastSub a c kW inp 0 = ⊥ := by
  simp [cpPastSub]

private lemma cpPastSub_mono {n : ℕ} (a c kW : ℝ) (inp : CPInput n) {m k : ℕ} (hmk : m ≤ k) :
    cpPastSub a c kW inp m ≤ cpPastSub a c kW inp k :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hmk)))

private lemma mem_cpPastSub_of_lt {n : ℕ} (a c kW : ℝ) (inp : CPInput n) {k : ℕ}
    {j : Fin n} (hjk : j.val < k) :
    cpLp kW inp.covZ (cpYCenLin a c inp j) ∈ cpPastSub a c kW inp k := by
  refine Submodule.subset_span ?_
  rw [Set.mem_image]
  refine ⟨j.val, Finset.mem_coe.mpr (Finset.mem_range.mpr hjk), ?_⟩
  rw [dite_eq_left j.isLt]

private lemma inner_cpWLin_mem_cpPastSub {n : ℕ} (kW a c : ℝ) (inp : CPInput n) (t : Fin n)
    {w : Lp ℝ 2 (cpProb n kW inp.covZ)} (hw : w ∈ cpPastSub a c kW inp t.val) :
    ⟪cpLp kW inp.covZ (cpWLin t), w⟫_ℝ = 0 := by
  have hle : cpPastSub a c kW inp t.val ≤
      LinearMap.ker (innerSL ℝ (cpLp kW inp.covZ (cpWLin t))).toLinearMap := by
    rw [cpPastSub, Submodule.span_le]
    rintro _ hx
    rw [Set.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjt : j < t.val := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    split_ifs with hjn
    · exact inner_cpWLin_cpYCenLin_of_lt kW a c inp (j := ⟨j, hjn⟩) hjt
    · exact inner_zero_right _
  have hmem := hle hw
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using hmem

private lemma cp_noise_diffEntropy_eq {n : ℕ} (a c s : ℝ) {kW : ℝ} (hkW : 0 < kW)
    (covZ : Matrix (Fin n) (Fin n) ℝ) :
    InformationTheory.multivariateDiffEntropy
        ((cpProb n kW covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω)) =
      (((Fintype.card (Fin n) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * ∑ _ : Fin n, Real.log kW : ℝ) : EReal) := by
  let P := cpProb n kW covZ
  let L_V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun t j ↦
    if t = j then 1 else if j.val < t.val then (c - a) * c ^ (t.val - 1 - j.val) else 0
  let cShift : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun t : Fin n ↦ (c - a) * c ^ t.val * s
  let U_W : OmegaCP n → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ∘ fun ω t ↦ cpW t ω
  have hU_W_law : P.map U_W = multivariateGaussian 0 (Matrix.diagonal fun _ : Fin n ↦ kW) :=
    cp_map_toLp_zeroMean_diag kW covZ cpWLin (fun _ ↦ kW) (fun _ ↦ hkW.le)
      (fun t ↦ norm_sq_cpLp_wLin hkW.le covZ t) (fun hij ↦ inner_cpLp_wLin_ne kW covZ hij)
  have hL_tri : L_V.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hne : i ≠ j := hij'.ne
    have hnl : ¬ j.val < i.val := not_lt.mpr hij'.le
    dsimp only [L_V, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnl]
  have hT_V_eq : (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω) =ᵐ[P]
      fun ω ↦ L_V.toEuclideanLin (U_W ω) + cShift := Filter.Eventually.of_forall fun ω ↦ by
    ext t
    simp only [Function.comp_apply, PiLp.add_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, L_V, Matrix.of_apply, cShift,
      U_W, cpNoise_apply, cpNoiseState_def, cpArmaStateSeq_linear_rep]
    have hpt : ∀ j : Fin n,
        (if t = j then (1 : ℝ) else if j.val < t.val then (c - a) * c ^ (t.val - 1 - j.val)
          else 0) * cpW j ω =
        (if j = t then cpW t ω else 0) +
          (if j.val < t.val then (c - a) * (c ^ (t.val - 1 - j.val) * cpW j ω) else 0) := by
      intro j
      rcases lt_trichotomy j.val t.val with hlt | heq | hgt
      · have hne : j ≠ t := Fin.ne_of_val_ne hlt.ne
        simp [hne, hne.symm, hlt, mul_assoc]
      · have hjt : j = t := Fin.ext heq; subst hjt; simp
      · have hne : j ≠ t := Fin.ne_of_val_ne hgt.ne'
        simp [hne, hne.symm, not_lt.mpr hgt.le]
    have h1 : ∑ j : Fin n,
        (if t = j then (1 : ℝ) else if j.val < t.val then (c - a) * c ^ (t.val - 1 - j.val)
          else 0) * cpW j ω =
        cpW t ω + ∑ j : Fin n,
          (if j.val < t.val then (c - a) * (c ^ (t.val - 1 - j.val) * cpW j ω) else 0) := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ j : Fin n,
        (if j.val < t.val then (c - a) * (c ^ (t.val - 1 - j.val) * cpW j ω) else 0) =
        (c - a) * ∑ j ∈ Finset.range t.val,
          c ^ (t.val - 1 - j) * (if h : j < n then cpW ⟨j, h⟩ ω else 0) := by
      have hcongr : ∑ j : Fin n,
          (if j.val < t.val then (c - a) * (c ^ (t.val - 1 - j.val) * cpW j ω) else 0) =
          ∑ j : Fin n, if j.val < t.val then
            (c - a) * (c ^ (t.val - 1 - j.val) * (if h : j.val < n then cpW ⟨j.val, h⟩ ω else 0))
          else 0 := Finset.sum_congr rfl fun j _ ↦ by
            split_ifs with h1 h2
            · rfl
            · exact absurd j.isLt h2
            · rfl
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ if j < t.val then
          (c - a) * (c ^ (t.val - 1 - j) * (if h : j < n then cpW ⟨j, h⟩ ω else 0)) else 0) n,
        ← Finset.sum_filter, show (Finset.range n).filter (· < t.val) = Finset.range t.val by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega,
        Finset.mul_sum]
    rw [h1, h2]; ring
  have hUm : Measurable U_W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun t ↦ measurable_linear (cpWLin t))
  exact diffEntropy_lowerUnitriangular_ae (fun _ ↦ hkW) hL_tri (fun t ↦ by simp [L_V]) cShift
    hUm hU_W_law hT_V_eq

private lemma cp_span_extract {n : ℕ} {P : Measure (OmegaCP n)} (f : Fin n → Lp ℝ 2 P) (k : ℕ)
    {v : Lp ℝ 2 P}
    (hv : v ∈ Submodule.span ℝ ((Finset.range k : Set ℕ).image
      (fun j ↦ if hj : j < n then f ⟨j, hj⟩ else 0))) :
    ∃ α : Fin n → ℝ, (∀ j : Fin n, k ≤ j.val → α j = 0) ∧
      v = ∑ j : Fin n, α j • f j := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at hv
  rcases hv with ⟨l, hl, rfl⟩
  refine ⟨fun j ↦ if j.val < k then l j.val else 0,
    fun j hj ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hj), ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp only [Finsupp.mem_supported, Finset.coe_range, Set.subset_def, Set.mem_Iio] at hl
  have hsum1 : l.sum (fun i coeff ↦ coeff • if hi : i < n then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.range k, l i • if hi : i < n then f ⟨i, hi⟩ else 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (hl i hi)) fun i _ hi ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hi]
  have hsum2 : (∑ i ∈ Finset.range k, l i • if hi : i < n then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.range n,
        (if i < k then l i else 0) • if hi : i < n then f ⟨i, hi⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (· < k),
      show (Finset.range n).filter (· < k) = Finset.range (min n k) by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]]
    have hrest : ∑ i ∈ (Finset.range n).filter (fun x ↦ ¬x < k),
        (if i < k then l i else 0) • (if hi : i < n then f ⟨i, hi⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]
    rw [hrest, add_zero]
    have hcong : ∑ i ∈ Finset.range (min n k),
        (if i < k then l i else 0) • (if hi : i < n then f ⟨i, hi⟩ else 0) =
        ∑ i ∈ Finset.range (min n k), l i • (if hi : i < n then f ⟨i, hi⟩ else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right n k)
        simp [hik]
    rw [hcong]
    refine (Finset.sum_subset (Finset.range_mono (min_le_right n k)) fun i hik hni ↦ ?_).symm
    have hge : n ≤ i := by
      have hi1 := Finset.mem_range.mp hik
      simp only [Finset.mem_range, not_lt] at hni
      omega
    have hnot : ¬ i < n := not_lt.mpr hge
    simp [hnot]
  rw [hsum1, hsum2, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left j.isLt]

private lemma cpPastSub_eq_sup_single {n : ℕ} (a c kW : ℝ) (inp : CPInput n)
    {yLp iTildeLp rem : Fin n → Lp ℝ 2 (cpProb n kW inp.covZ)}
    (hy_def : ∀ t : Fin n, yLp t = cpLp kW inp.covZ (cpYCenLin a c inp t))
    (hy_eq : ∀ t : Fin n, yLp t = iTildeLp t + rem t)
    (hrem_mem : ∀ t : Fin n, rem t ∈ cpPastSub a c kW inp t.val)
    (hi_succ : ∀ t : Fin n, iTildeLp t ∈ cpPastSub a c kW inp (t.val + 1))
    {k : ℕ} (hk : k < n) :
    cpPastSub a c kW inp (k + 1) =
      cpPastSub a c kW inp k ⊔ Submodule.span ℝ {iTildeLp ⟨k, hk⟩} := by
  let t : Fin n := ⟨k, hk⟩
  apply le_antisymm
  · rw [cpPastSub, Submodule.span_le]
    rintro _ hx
    rw [Set.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjlt : j < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hjlt' | rfl
    · have hjn : j < n := lt_trans hjlt' hk
      rw [dite_eq_left hjn]
      exact Submodule.mem_sup_left (mem_cpPastSub_of_lt a c kW inp (j := ⟨j, hjn⟩) hjlt')
    · rw [dite_eq_left hk, ← hy_def t, hy_eq t]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_left (hrem_mem t))
  · exact sup_le (cpPastSub_mono a c kW inp (Nat.le_succ k))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hi_succ t)))

private lemma cpPastSub_eq_span_innov {n : ℕ} (a c kW : ℝ) (inp : CPInput n)
    {yLp iTildeLp rem : Fin n → Lp ℝ 2 (cpProb n kW inp.covZ)}
    (hy_def : ∀ t : Fin n, yLp t = cpLp kW inp.covZ (cpYCenLin a c inp t))
    (hy_eq : ∀ t : Fin n, yLp t = iTildeLp t + rem t)
    (hrem_mem : ∀ t : Fin n, rem t ∈ cpPastSub a c kW inp t.val)
    (hi_succ : ∀ t : Fin n, iTildeLp t ∈ cpPastSub a c kW inp (t.val + 1))
    {k : ℕ} (hk : k ≤ n) :
    cpPastSub a c kW inp k =
      Submodule.span ℝ ((Finset.range k : Set ℕ).image
        (fun j ↦ if hj : j < n then iTildeLp ⟨j, hj⟩ else 0)) := by
  let iPast : ℕ → Submodule ℝ (Lp ℝ 2 (cpProb n kW inp.covZ)) := fun m ↦
    Submodule.span ℝ ((Finset.range m : Set ℕ).image
      (fun j ↦ if hj : j < n then iTildeLp ⟨j, hj⟩ else 0))
  have hiPast_mono : ∀ {m r : ℕ}, m ≤ r → iPast m ≤ iPast r := fun hmr ↦
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hmr)))
  have hiPast_mem : ∀ {m : ℕ} {j : Fin n}, j.val < m → iTildeLp j ∈ iPast m :=
    fun {m j} hjm ↦ Submodule.subset_span (by
      rw [Set.mem_image]
      exact ⟨j.val, Finset.mem_coe.mpr (Finset.mem_range.mpr hjm), by
        rw [dite_eq_left j.isLt]⟩)
  change cpPastSub a c kW inp k = iPast k
  induction k with
  | zero => simp [cpPastSub_zero, iPast]
  | succ k ih =>
      have hk' : k < n := hk
      have hih := ih hk'.le
      let t : Fin n := ⟨k, hk'⟩
      apply le_antisymm
      · rw [cpPastSub_eq_sup_single a c kW inp hy_def hy_eq hrem_mem hi_succ hk', hih]
        refine sup_le (hiPast_mono (Nat.le_succ k)) (Submodule.span_le.mpr ?_)
        rw [Set.singleton_subset_iff]
        exact hiPast_mem (j := t) (Nat.lt_succ_self k)
      · rw [Submodule.span_le]
        rintro _ hx
        rw [Set.mem_image] at hx
        rcases hx with ⟨j, hj, rfl⟩
        have hjlt : j < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hjlt' | rfl
        · have hjn : j < n := lt_trans hjlt' hk'
          rw [dite_eq_left hjn]
          exact cpPastSub_mono a c kW inp (Nat.le_succ k)
            (hih.symm ▸ hiPast_mem (j := ⟨j, hjn⟩) hjlt')
        · rw [dite_eq_left hk']
          exact hi_succ t

/-- Exact finiteness of Cover–Pombra mutual information and equivalence with a sequential
Kalman-filter policy (`cp_le_seq`): every Cover–Pombra policy `inp : CPInput n` induces a
deterministic sequential policy `(lamSeq, kZSeq)` achieving the exact same mutual information
at equal or lower average power (`seqPower ≤ cpPower`), with no `EReal` truncation loss. -/
theorem cp_le_seq {n : ℕ} {a c : ℝ} (s : ℝ) {kW : ℝ} (hkW : 0 < kW) (inp : CPInput n) :
    ∃ lamSeq kZSeq : ℕ → ℝ,
      (∀ k, 0 ≤ kZSeq k) ∧
      seqPower n a c kW lamSeq kZSeq ≤ cpPower n a c s kW inp ∧
      InformationTheory.multivariateDiffEntropy
          ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω)) -
        InformationTheory.multivariateDiffEntropy
          ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω)) =
        ((seqInfo a c kW n lamSeq kZSeq : ℝ) : EReal) := by
  let P := cpProb n kW inp.covZ
  let yLp : Fin n → Lp ℝ 2 P := fun t ↦ cpLp kW inp.covZ (cpYCenLin a c inp t)
  let sHatLp : ℕ → Lp ℝ 2 P := fun k ↦
    (cpPastSub a c kW inp k).starProjection (cpLp kW inp.covZ (cpSCenNat c k))
  let eTildeLp : ℕ → Lp ℝ 2 P := fun k ↦ cpLp kW inp.covZ (cpSCenNat c k) - sHatLp k
  let xHatLp : Fin n → Lp ℝ 2 P := fun t ↦
    (cpPastSub a c kW inp t.val).starProjection (cpLp kW inp.covZ (cpXCenLin a c inp t))
  let lamSeq : ℕ → ℝ := fun k ↦
    if hk : k < n then ⟪cpLp kW inp.covZ (cpXCenLin a c inp ⟨k, hk⟩), eTildeLp k⟫_ℝ /
      ‖eTildeLp k‖ ^ 2 else 0
  let zTildeLp : Fin n → Lp ℝ 2 P := fun t ↦
    cpLp kW inp.covZ (cpXCenLin a c inp t) - lamSeq t.val • eTildeLp t.val - xHatLp t
  let kZSeq : ℕ → ℝ := fun k ↦ if hk : k < n then ‖zTildeLp ⟨k, hk⟩‖ ^ 2 else 0
  let iTildeLp : Fin n → Lp ℝ 2 P := fun t ↦
    (lamSeq t.val + c - a) • eTildeLp t.val + zTildeLp t + cpLp kW inp.covZ (cpWLin t)
  have hkZ_nonneg : ∀ k, 0 ≤ kZSeq k := fun k ↦ by
    dsimp only [kZSeq]; split_ifs <;> positivity
  have hsHat_mem : ∀ k, sHatLp k ∈ cpPastSub a c kW inp k := fun k ↦ starProjection_apply_mem _ _
  have hxHat_mem : ∀ t : Fin n, xHatLp t ∈ cpPastSub a c kW inp t.val :=
    fun t ↦ starProjection_apply_mem _ _
  have heTilde_orth : ∀ k {w : Lp ℝ 2 P}, w ∈ cpPastSub a c kW inp k →
      ⟪eTildeLp k, w⟫_ℝ = 0 := fun k w hw ↦ starProjection_inner_eq_zero _ w hw
  have hzTilde_orth_past : ∀ t : Fin n, ∀ {w : Lp ℝ 2 P}, w ∈ cpPastSub a c kW inp t.val →
      ⟪zTildeLp t, w⟫_ℝ = 0 := fun t w hw ↦ by
    dsimp only [zTildeLp, xHatLp]
    rw [sub_sub, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
      heTilde_orth t.val hw, mul_zero, zero_add, ← inner_sub_left]
    exact starProjection_inner_eq_zero (cpLp kW inp.covZ (cpXCenLin a c inp t)) w hw
  have hzTilde_orth_e : ∀ t : Fin n, ⟪zTildeLp t, eTildeLp t.val⟫_ℝ = 0 := fun t ↦ by
    dsimp only [zTildeLp]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      inner_eq_zero_symm.mp (heTilde_orth t.val (hxHat_mem t)), sub_zero]
    by_cases h0 : ‖eTildeLp t.val‖ = 0
    · have he0 : eTildeLp t.val = 0 := norm_eq_zero.mp h0
      simp [he0]
    · have hne : ‖eTildeLp t.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 h0
      dsimp only [lamSeq]
      rw [dite_eq_left t.isLt, div_mul_cancel₀ _ hne, sub_self]
  have heTilde_orth_w : ∀ t : Fin n, ⟪eTildeLp t.val, cpLp kW inp.covZ (cpWLin t)⟫_ℝ = 0 :=
    fun t ↦ by
      dsimp only [eTildeLp]
      rw [inner_sub_left,
        inner_eq_zero_symm.mp (inner_cpWLin_cpSCenNat_of_le kW inp.covZ c t le_rfl),
        inner_eq_zero_symm.mp (inner_cpWLin_mem_cpPastSub kW a c inp t (hsHat_mem t.val)), sub_zero]
  have hzTilde_orth_w : ∀ t : Fin n, ⟪zTildeLp t, cpLp kW inp.covZ (cpWLin t)⟫_ℝ = 0 :=
    fun t ↦ by
      dsimp only [zTildeLp]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, conj_trivial,
        inner_eq_zero_symm.mp (inner_cpWLin_cpXCenLin kW a c inp t), heTilde_orth_w t,
        inner_eq_zero_symm.mp (inner_cpWLin_mem_cpPastSub kW a c inp t (hxHat_mem t))]
      ring
  have hy_eq_i_add : ∀ t : Fin n,
      yLp t = iTildeLp t + (xHatLp t + (c - a) • sHatLp t.val) := fun t ↦ by
    dsimp only [yLp, cpYCenLin, iTildeLp, zTildeLp, eTildeLp, cpVCenLin]
    rw [cpLp_add, cpLp_add, cpLp_smul]
    module
  have hrem_mem : ∀ t : Fin n, xHatLp t + (c - a) • sHatLp t.val ∈ cpPastSub a c kW inp t.val :=
    fun t ↦ Submodule.add_mem _ (hxHat_mem t) (Submodule.smul_mem _ _ (hsHat_mem t.val))
  have hiTilde_orth_past : ∀ t : Fin n, ∀ {w : Lp ℝ 2 P}, w ∈ cpPastSub a c kW inp t.val →
      ⟪iTildeLp t, w⟫_ℝ = 0 := fun t w hw ↦ by
    dsimp only [iTildeLp]
    rw [inner_add_left, inner_add_left, inner_smul_left, conj_trivial, heTilde_orth t.val hw,
      hzTilde_orth_past t hw, inner_cpWLin_mem_cpPastSub kW a c inp t hw]
    ring
  have hiTilde_mem_succ : ∀ t : Fin n, iTildeLp t ∈ cpPastSub a c kW inp (t.val + 1) := fun t ↦ by
    have heq : iTildeLp t = yLp t - (xHatLp t + (c - a) • sHatLp t.val) :=
      eq_sub_of_add_eq (hy_eq_i_add t).symm
    rw [heq]
    exact Submodule.sub_mem _ (mem_cpPastSub_of_lt a c kW inp (Nat.lt_succ_self t.val))
      (cpPastSub_mono a c kW inp (Nat.le_succ t.val) (hrem_mem t))
  have hiTilde_orth_ne : ∀ {i j : Fin n}, i ≠ j → ⟪iTildeLp i, iTildeLp j⟫_ℝ = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [inner_eq_zero_symm]
      exact hiTilde_orth_past j (cpPastSub_mono a c kW inp hlt (hiTilde_mem_succ i))
    · exact hiTilde_orth_past i (cpPastSub_mono a c kW inp hgt (hiTilde_mem_succ j))
  have heTilde_var : ∀ (k : ℕ) (hk : k < n),
      ‖eTildeLp k‖ ^ 2 = dreSeq a c kW 0 lamSeq kZSeq k := by
    intro k hk
    induction k with
    | zero =>
        have h0 : cpLp kW inp.covZ (cpSCenNat c 0) = 0 := by simp [cpSCenNat_zero, cpLp_zero]
        have hs0 : sHatLp 0 = 0 := by simp [sHatLp, h0]
        simp [eTildeLp, h0, hs0]
    | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_lt hk
        let t : Fin n := ⟨k, hk'⟩
        let K := ‖eTildeLp k‖ ^ 2
        have hK_eq : K = dreSeq a c kW 0 lamSeq kZSeq k := ih hk'
        let M := kalmanGain a c kW K (lamSeq k) (kZSeq k)
        let u := c • sHatLp k + M • iTildeLp t
        have hu_mem : u ∈ cpPastSub a c kW inp (k + 1) :=
          Submodule.add_mem _
            (Submodule.smul_mem _ _ (cpPastSub_mono a c kW inp (Nat.le_succ k) (hsHat_mem k)))
            (Submodule.smul_mem _ _ (hiTilde_mem_succ t))
        have hdiff_eq : cpLp kW inp.covZ (cpSCenNat c (k + 1)) - u =
            (c - M * (lamSeq k + c - a)) • eTildeLp k + (1 - M) • cpLp kW inp.covZ (cpWLin t) +
              (-M) • zTildeLp t := by
          dsimp only [u, iTildeLp, eTildeLp]
          rw [cpSCenNat_succ, dite_eq_left hk', cpLp_add, cpLp_smul]
          change c • cpLp kW inp.covZ (cpSCenNat c k) + cpLp kW inp.covZ (cpWLin t) -
              (c • sHatLp k + M • ((lamSeq k + c - a) • (cpLp kW inp.covZ (cpSCenNat c k) -
                sHatLp k) + zTildeLp t + cpLp kW inp.covZ (cpWLin t))) = _
          module
        have hdiff_orth : ∀ w ∈ cpPastSub a c kW inp (k + 1),
            ⟪cpLp kW inp.covZ (cpSCenNat c (k + 1)) - u, w⟫_ℝ = 0 := by
          have hsub_eq : cpPastSub a c kW inp (k + 1) =
              cpPastSub a c kW inp k ⊔ Submodule.span ℝ {iTildeLp t} :=
            cpPastSub_eq_sup_single a c kW inp (fun _ ↦ rfl) hy_eq_i_add hrem_mem
              hiTilde_mem_succ hk'
          rw [hsub_eq]
          intro w hw
          rw [Submodule.mem_sup] at hw
          rcases hw with ⟨w1, hw1, w2, hw2, rfl⟩
          rw [inner_add_right]
          have hw1_orth : ⟪cpLp kW inp.covZ (cpSCenNat c (k + 1)) - u, w1⟫_ℝ = 0 := by
            rw [hdiff_eq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
              inner_smul_left, conj_trivial, conj_trivial, conj_trivial, heTilde_orth k hw1,
              inner_cpWLin_mem_cpPastSub kW a c inp t hw1,
              hzTilde_orth_past t hw1]
            ring
          rw [Submodule.mem_span_singleton] at hw2
          rcases hw2 with ⟨r, rfl⟩
          have hi_orth : ⟪cpLp kW inp.covZ (cpSCenNat c (k + 1)) - u, iTildeLp t⟫_ℝ = 0 := by
            have hew := heTilde_orth_w t
            have hzw := hzTilde_orth_w t
            have hze := hzTilde_orth_e t
            have hw2 : ‖cpLp kW inp.covZ (cpWLin t)‖ ^ 2 = kW :=
              norm_sq_cpLp_wLin hkW.le inp.covZ t
            have hz2 : ‖zTildeLp t‖ ^ 2 = kZSeq k := by
              dsimp only [kZSeq]; rw [dite_eq_left hk']
            have hIpos : innovVar a c kW K (lamSeq k) (kZSeq k) ≠ 0 :=
              (innovVar_pos hkW (sq_nonneg _) (hkZ_nonneg k)).ne'
            rw [hdiff_eq]
            dsimp only [iTildeLp]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              conj_trivial, real_inner_self_eq_norm_sq, hzw, hze,
              inner_eq_zero_symm.mp hew, inner_eq_zero_symm.mp hzw, hw2, hz2]
            have hM : M = (kW + c * K * (lamSeq k + c - a)) /
                innovVar a c kW K (lamSeq k) (kZSeq k) := rfl
            have hIV : innovVar a c kW K (lamSeq k) (kZSeq k) =
                (lamSeq k + c - a) ^ 2 * K + kZSeq k + kW := rfl
            have hKdef : ⟪eTildeLp k, eTildeLp k⟫_ℝ = K := real_inner_self_eq_norm_sq _
            have hew0 : ⟪eTildeLp k, cpLp kW inp.covZ (cpWLin t)⟫_ℝ = 0 := hew
            have hze0 : ⟪eTildeLp k, zTildeLp t⟫_ℝ = 0 := inner_eq_zero_symm.mp hze
            rw [hKdef, hew0, hze0, hM]; field_simp [hIpos]; rw [hIV]; ring
          rw [hw1_orth, zero_add, inner_smul_right, hi_orth, mul_zero]
        have hs_eq : sHatLp (k + 1) = u :=
          Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu_mem hdiff_orth
        have he_eq : eTildeLp (k + 1) =
            (c - M * (lamSeq k + c - a)) • eTildeLp k + (1 - M) • cpLp kW inp.covZ (cpWLin t) +
              (-M) • zTildeLp t := by
          dsimp only [eTildeLp]; rw [hs_eq, ← hdiff_eq]
        have hnorm_orth : ∀ {x y z : Lp ℝ 2 P}, ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 →
            ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
          intro x y z hxy hxz hyz
          have hxy_orth : ⟪x + y, z⟫_ℝ = 0 := by rw [inner_add_left, hxz, hyz, add_zero]
          have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x + y) z hxy_orth
          have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hxy
          rw [sq, sq, sq, sq, h1, h2]
        have horth_ew :
            ⟪(c - M * (lamSeq k + c - a)) • eTildeLp k,
              (1 - M) • cpLp kW inp.covZ (cpWLin t)⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, heTilde_orth_w t, mul_zero, mul_zero]
        have horth_ez :
            ⟪(c - M * (lamSeq k + c - a)) • eTildeLp k, (-M) • zTildeLp t⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right,
            inner_eq_zero_symm.mp (hzTilde_orth_e t), mul_zero, mul_zero]
        have horth_wz :
            ⟪(1 - M) • cpLp kW inp.covZ (cpWLin t), (-M) • zTildeLp t⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right,
            inner_eq_zero_symm.mp (hzTilde_orth_w t), mul_zero, mul_zero]
        have he_norm := hnorm_orth horth_ew horth_ez horth_wz
        rw [he_eq, he_norm]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_cpLp_wLin hkW.le]
        have hz2 : ‖zTildeLp t‖ ^ 2 = kZSeq k := by dsimp only [kZSeq]; rw [dite_eq_left hk']
        rw [hz2, dreSeq_succ, ← hK_eq,
          dreStep_eq_joseph (innovVar_pos hkW (sq_nonneg _) (hkZ_nonneg k)).ne']
        dsimp only [M, errCoeff_apply]
        ring
  have hpow : seqPower n a c kW lamSeq kZSeq ≤ cpPower n a c s kW inp := by
    rw [seqPower_apply, cpPower_apply]
    gcongr with t
    have hx_split : cpLp kW inp.covZ (cpXCenLin a c inp t) =
        lamSeq t.val • eTildeLp t.val + xHatLp t + zTildeLp t := by
      dsimp only [zTildeLp]; abel
    have hx_norm : ‖cpLp kW inp.covZ (cpXCenLin a c inp t)‖ ^ 2 =
        lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val + ‖xHatLp t‖ ^ 2 := by
      have horth1 : ⟪lamSeq t.val • eTildeLp t.val, xHatLp t⟫_ℝ = 0 := by
        rw [inner_smul_left, conj_trivial, heTilde_orth t.val (hxHat_mem t), mul_zero]
      have horth2 : ⟪lamSeq t.val • eTildeLp t.val, zTildeLp t⟫_ℝ = 0 := by
        rw [inner_smul_left, conj_trivial, inner_eq_zero_symm.mp (hzTilde_orth_e t), mul_zero]
      have horth3 : ⟪xHatLp t, zTildeLp t⟫_ℝ = 0 := by
        rw [inner_eq_zero_symm]; exact hzTilde_orth_past t (hxHat_mem t)
      have hxy : ⟪lamSeq t.val • eTildeLp t.val + xHatLp t, zTildeLp t⟫_ℝ = 0 := by
        rw [inner_add_left, horth2, horth3, add_zero]
      rw [hx_split]
      have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (lamSeq t.val • eTildeLp t.val + xHatLp t) (zTildeLp t) hxy
      have hsq2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (lamSeq t.val • eTildeLp t.val) (xHatLp t) horth1
      have hsq3 : ‖lamSeq t.val • eTildeLp t.val + xHatLp t + zTildeLp t‖ ^ 2 =
          ‖lamSeq t.val • eTildeLp t.val‖ ^ 2 + ‖xHatLp t‖ ^ 2 + ‖zTildeLp t‖ ^ 2 := by
        rw [sq, sq, sq, sq, hsq1, hsq2]
      rw [hsq3]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, heTilde_var t.val t.isLt]
      have hz2 : ‖zTildeLp t‖ ^ 2 = kZSeq t.val := by dsimp only [kZSeq]; rw [dite_eq_left t.isLt]
      rw [hz2]; ring
    have hmeanX_sq : ∫ ω, (cpInput a c s inp t ω) ^ 2 ∂P =
        ‖cpLp kW inp.covZ (cpXCenLin a c inp t)‖ ^ 2 +
          (inp.mean t + ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)) ^ 2 := by
      let mX := inp.mean t + ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)
      have h1 : Integrable (fun ω ↦ (cpXCenLin a c inp t ω) ^ 2) P :=
        (memLp_two_iff_integrable_sq (measurable_linear _).aestronglyMeasurable).mp
          (memLp_two_linear kW inp.covZ (cpXCenLin a c inp t))
      have h2 : Integrable (fun ω ↦ 2 * mX * cpXCenLin a c inp t ω) P :=
        ((memLp_two_linear kW inp.covZ (cpXCenLin a c inp t)).integrable one_le_two).const_mul _
      have hexp : (fun ω ↦ (cpInput a c s inp t ω) ^ 2) =
          fun ω ↦ (cpXCenLin a c inp t ω) ^ 2 + 2 * mX * cpXCenLin a c inp t ω + mX ^ 2 := by
        ext ω; rw [cpInput_eq_cpXCenLin]; ring
      have hInt1 : ∫ ω, (cpXCenLin a c inp t ω ^ 2 + 2 * mX * cpXCenLin a c inp t ω + mX ^ 2)
          ∂P = ∫ ω, (cpXCenLin a c inp t ω ^ 2 + 2 * mX * cpXCenLin a c inp t ω) ∂P +
            ∫ _, mX ^ 2 ∂P :=
        integral_add (h1.add h2) (integrable_const _)
      have hInt2 : ∫ ω, (cpXCenLin a c inp t ω ^ 2 + 2 * mX * cpXCenLin a c inp t ω) ∂P =
          ∫ ω, cpXCenLin a c inp t ω ^ 2 ∂P + ∫ ω, 2 * mX * cpXCenLin a c inp t ω ∂P :=
        integral_add h1 h2
      have hInt0 : ∫ ω : OmegaCP n, (cpXCenLin a c inp t) ω ∂P = 0 :=
        cp_integral_linear_eq_zero kW inp.covZ (cpXCenLin a c inp t)
      rw [hexp, hInt1, hInt2, integral_const_mul, hInt0, mul_zero, add_zero, integral_const,
        probReal_univ, smul_eq_mul, one_mul, norm_sq_cpLp]
    linarith [sq_nonneg ‖xHatLp t‖,
      sq_nonneg (inp.mean t + ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s))]
  -- Innovation linear map construction & entropy evaluation
  choose α hα_zero hα_eq using fun t : Fin n ↦ cp_span_extract yLp t.val (hsHat_mem t.val)
  choose β hβ_zero hβ_eq using fun t : Fin n ↦ cp_span_extract yLp t.val (hxHat_mem t)
  let sHatLin : Fin n → OmegaCP n →ₗ[ℝ] ℝ :=
    fun t ↦ ∑ j : Fin n, α t j • cpYCenLin a c inp j
  let xHatLin : Fin n → OmegaCP n →ₗ[ℝ] ℝ :=
    fun t ↦ ∑ j : Fin n, β t j • cpYCenLin a c inp j
  let eTildeLin : Fin n → OmegaCP n →ₗ[ℝ] ℝ := fun t ↦ cpSCenNat c t.val - sHatLin t
  let zTildeLin : Fin n → OmegaCP n →ₗ[ℝ] ℝ :=
    fun t ↦ cpXCenLin a c inp t - lamSeq t.val • eTildeLin t - xHatLin t
  let iTildeLin : Fin n → OmegaCP n →ₗ[ℝ] ℝ :=
    fun t ↦ (lamSeq t.val + c - a) • eTildeLin t + zTildeLin t + cpWLin t
  have hsHatLin_lp : ∀ t, cpLp kW inp.covZ (sHatLin t) = sHatLp t.val := fun t ↦ by
    simp only [sHatLin, cpLp_sum, cpLp_smul]; exact (hα_eq t).symm
  have hxHatLin_lp : ∀ t, cpLp kW inp.covZ (xHatLin t) = xHatLp t := fun t ↦ by
    simp only [xHatLin, cpLp_sum, cpLp_smul]; exact (hβ_eq t).symm
  have heTildeLin_lp : ∀ t, cpLp kW inp.covZ (eTildeLin t) = eTildeLp t.val := fun t ↦ by
    simp only [eTildeLin, cpLp_sub, hsHatLin_lp]; rfl
  have hzTildeLin_lp : ∀ t, cpLp kW inp.covZ (zTildeLin t) = zTildeLp t := fun t ↦ by
    simp only [zTildeLin, cpLp_sub, cpLp_smul, heTildeLin_lp, hxHatLin_lp]; rfl
  have hiTildeLin_lp : ∀ t, cpLp kW inp.covZ (iTildeLin t) = iTildeLp t := fun t ↦ by
    simp only [iTildeLin, cpLp_add, cpLp_smul, heTildeLin_lp, hzTildeLin_lp]; rfl
  let iPastSub : ℕ → Submodule ℝ (Lp ℝ 2 P) := fun k ↦
    Submodule.span ℝ ((Finset.range k : Set ℕ).image
      (fun j ↦ if hj : j < n then iTildeLp ⟨j, hj⟩ else 0))
  have hpast_eq_ipast : ∀ k ≤ n, cpPastSub a c kW inp k = iPastSub k := fun k hk ↦
    cpPastSub_eq_span_innov a c kW inp (fun _ ↦ rfl) hy_eq_i_add hrem_mem hiTilde_mem_succ hk
  have hL0_exists : ∀ t : Fin n, ∃ L0_row : Fin n → ℝ, (∀ j : Fin n, t.val ≤ j.val →
      L0_row j = 0) ∧ xHatLp t + (c - a) • sHatLp t.val = ∑ j : Fin n, L0_row j • iTildeLp j := by
    intro t
    have hmem : xHatLp t + (c - a) • sHatLp t.val ∈ iPastSub t.val :=
      hpast_eq_ipast t.val t.isLt.le ▸ hrem_mem t
    exact cp_span_extract iTildeLp t.val hmem
  choose L0 hL0_zero hL0_eq using hL0_exists
  let L_Y : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.of L0
  let D_I : Fin n → ℝ := fun t ↦
    innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val) (kZSeq t.val)
  have hD_I_pos : ∀ t, 0 < D_I t := fun t ↦
    innovVar_pos hkW (dreSeq_nonneg hkW le_rfl hkZ_nonneg t.val) (hkZ_nonneg t.val)
  have hiTilde_var : ∀ t, ‖cpLp kW inp.covZ (iTildeLin t)‖ ^ 2 = D_I t := fun t ↦ by
    rw [hiTildeLin_lp]
    dsimp only [iTildeLp]
    have hew := heTilde_orth_w t
    have hzw := hzTilde_orth_w t
    have hze := hzTilde_orth_e t
    have hxy : ⟪(lamSeq t.val + c - a) • eTildeLp t.val + zTildeLp t,
        cpLp kW inp.covZ (cpWLin t)⟫_ℝ = 0 := by
      rw [inner_add_left, inner_smul_left, conj_trivial, hew, hzw, mul_zero, add_zero]
    have hxy0 : ⟪(lamSeq t.val + c - a) • eTildeLp t.val, zTildeLp t⟫_ℝ = 0 := by
      rw [inner_smul_left, conj_trivial, inner_eq_zero_symm.mp hze, mul_zero]
    have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((lamSeq t.val + c - a) • eTildeLp t.val + zTildeLp t) (cpLp kW inp.covZ (cpWLin t)) hxy
    have hsq2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((lamSeq t.val + c - a) • eTildeLp t.val) (zTildeLp t) hxy0
    have hsq3 : ‖(lamSeq t.val + c - a) • eTildeLp t.val + zTildeLp t +
        cpLp kW inp.covZ (cpWLin t)‖ ^ 2 =
        ‖(lamSeq t.val + c - a) • eTildeLp t.val‖ ^ 2 + ‖zTildeLp t‖ ^ 2 +
          ‖cpLp kW inp.covZ (cpWLin t)‖ ^ 2 := by
      rw [sq, sq, sq, sq, hsq1, hsq2]
    rw [hsq3]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, heTilde_var t.val t.isLt,
      norm_sq_cpLp_wLin hkW.le]
    have hz2 : ‖zTildeLp t‖ ^ 2 = kZSeq t.val := by dsimp only [kZSeq]; rw [dite_eq_left t.isLt]
    rw [hz2]; rfl
  let U_I : OmegaCP n → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ∘ fun ω t ↦ iTildeLin t ω
  have hU_I_law : P.map U_I = multivariateGaussian 0 (Matrix.diagonal D_I) :=
    cp_map_toLp_zeroMean_diag kW inp.covZ iTildeLin D_I (fun t ↦ (hD_I_pos t).le)
      hiTilde_var (fun hij ↦ by simpa only [hiTildeLin_lp] using hiTilde_orth_ne hij)
  let mY : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun t : Fin n ↦
    inp.mean t + (c - a) * c ^ t.val * s +
      ∑ j : Fin n, inp.Γ t j * ((c - a) * c ^ j.val * s)
  have hy_ae_coord : ∀ t : Fin n,
      (fun ω ↦ cpYCenLin a c inp t ω) =ᵐ[P] fun ω ↦ ∑ j : Fin n, L_Y t j * iTildeLin j ω := by
    intro t
    have hyLp_eq : yLp t = cpLp kW inp.covZ (∑ j : Fin n, L_Y t j • iTildeLin j) := by
      rw [cpLp_sum]
      simp_rw [cpLp_smul, hiTildeLin_lp, L_Y, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq Finset.univ t fun j ↦ iTildeLp j,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ t) h),
        ← hL0_eq t, hy_eq_i_add t]
    have h1 := (memLp_two_linear kW inp.covZ (cpYCenLin a c inp t)).coeFn_toLp
    have h2 := (memLp_two_linear kW inp.covZ (∑ j : Fin n, L_Y t j • iTildeLin j)).coeFn_toLp
    have h3 : (yLp t : OmegaCP n → ℝ) =ᵐ[P]
        (cpLp kW inp.covZ (∑ j : Fin n, L_Y t j • iTildeLin j) : OmegaCP n → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun x : Lp ℝ 2 P ↦ (x : OmegaCP n → ℝ)) hyLp_eq)
    filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
    simpa [LinearMap.sum_apply] using h1ω.symm.trans (h3ω.trans h2ω)
  have hT_Y_ae : (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω) =ᵐ[P]
      fun ω ↦ L_Y.toEuclideanLin (U_I ω) + mY := by
    have hall := ae_all_iff.mpr hy_ae_coord
    filter_upwards [hall] with ω hω
    ext t
    simp only [Function.comp_apply, cpOutput_eq_cpYCenLin, PiLp.add_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mY, U_I]
    rw [hω t]
  have hL_Y_tri : L_Y.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [L_Y, hij'.ne, hL0_zero i j hij'.le]
  have hL_Y_diag : ∀ t, L_Y t t = 1 := fun t ↦ by simp [L_Y, hL0_zero t t le_rfl]
  have hUm_I : Measurable U_I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun t ↦ measurable_linear (iTildeLin t))
  have hY_ent := diffEntropy_lowerUnitriangular_ae hD_I_pos hL_Y_tri hL_Y_diag mY hUm_I hU_I_law
    hT_Y_ae
  have hV_ent := cp_noise_diffEntropy_eq a c s hkW inp.covZ
  refine ⟨lamSeq, kZSeq, hkZ_nonneg, hpow, ?_⟩
  rw [hY_ent, hV_ent, ← EReal.coe_sub, EReal.coe_eq_coe_iff, seqInfo_apply]
  have hlog_sub : (2⁻¹ * ∑ t : Fin n, Real.log (D_I t)) - (2⁻¹ * ∑ _ : Fin n, Real.log kW) =
      (1 / 2 : ℝ) * ∑ t : Fin n, Real.log (D_I t / kW) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, one_div]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦
      (Real.log_div (hD_I_pos t).ne' hkW.ne').symm)
  linarith

/-- Untruncated `EReal` identity for `cpMutualInfo` when $K_W > 0$: the difference of
differential entropies $h(Y^n) - h(V^n)$ is always a finite real number matching
`cpMutualInfo n a c s kW inp`. -/
theorem cpMutualInfo_ereal_eq {n : ℕ} {a c : ℝ} (s : ℝ) {kW : ℝ} (hkW : 0 < kW)
    (inp : CPInput n) :
    InformationTheory.multivariateDiffEntropy
        ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω)) -
      InformationTheory.multivariateDiffEntropy
        ((cpProb n kW inp.covZ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω)) =
      ((cpMutualInfo n a c s kW inp : ℝ) : EReal) := by
  obtain ⟨lamSeq, kZSeq, _, _, heq⟩ := cp_le_seq s hkW inp
  rw [cpMutualInfo_def, heq, EReal.toReal_coe]

end ConverseKalmanReduction

end Papers.arxiv_2106_04969
