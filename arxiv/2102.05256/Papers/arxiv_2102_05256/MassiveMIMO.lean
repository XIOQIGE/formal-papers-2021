module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe, "Proximal
   Decoding for LDPC-coded Massive MIMO Channels", arXiv:2102.05256 (v1),
   https://arxiv.org/abs/2102.05256. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2102_05256.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Massive MIMO Channel Model, Hamming Instance, Spatial Correlation, and Baselines

Formalization of the massive MIMO Gaussian channel model, proximal decoding specializations,
`(7, 4, 3)` binary Hamming code instance, complex-to-real channel equivalence, Kronecker spatial
correlation positive definiteness, and MMSE / Tanh detector baselines from Wadayama and Takabe
(`arXiv:2102.05256v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.05256».mimoObjective`, `mimoLikelihoodGrad`,
  `hasGradientAt_mimoObjective`, `gradient_mimoObjective`, `mimoProximalDecodeSeq`,
  `mimoBoxProximalDecodeSeq`: Gaussian MIMO squared-residual objective, gradient, and proximal
  decoding trajectories.
- `Papers.«arxiv-2102.05256».hamming74_parameters`, `ones_mem_bipolarCode_hamming74`,
  `rowSupport_card_hamming74`: `(7, 4, 3)` binary Hamming code parameters and row-support weights.
- `Papers.«arxiv-2102.05256».realifyMatrix`, `realifyVec`, `realifyVec_mulVec`,
  `mimoObjective_realify`: isometric complex-to-real MIMO equivalence.
- `Papers.«arxiv-2102.05256».spatialCorrMatrix`, `spatialCorrCholesky`,
  `spatialCorrCholesky_mul_transpose`, `posDef_spatialCorrMatrix`: Kronecker spatial correlation
  matrix, explicit lower-triangular Cholesky factor, and positive definiteness for `|ρ| < 1`.
- `Papers.«arxiv-2102.05256».posDef_mul_transpose_add_smul_one`, `mmseDetector`,
  `isMinOn_mmseDetector`, `eq_mmseDetector_of_isMinOn`, `tanhDetectorSeq`: MMSE ridge-regression
  optimality and uniqueness, and the iterative Tanh detector baseline.

## Source correspondence

- `arXiv.tex` (`arXiv:2102.05256v1`), Sections 3.4 and 4.1–4.2.

## Formalization notes

None in this module (see `README.md#formalization-notes` for stationary-point errata in
Sections 2.3 and 2.4).
-/

public section

namespace Papers.arxiv_2102_05256

noncomputable section

open Finset Matrix

section MimoChannel

/-- Massive MIMO Gaussian negative log-likelihood data-fidelity term `‖y - A x‖²`. -/
def mimoObjective {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2

/-- Unfolding lemma for `mimoObjective`. -/
theorem mimoObjective_def {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) :
    mimoObjective A y x = ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by rfl

/-- Massive MIMO likelihood gradient direction `Aᵀ (A x - y)` in `EuclideanSpace ℝ ι`. -/
def mimoLikelihoodGrad {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp))

/-- Unfolding lemma for `mimoLikelihoodGrad`. -/
theorem mimoLikelihoodGrad_def {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) :
    mimoLikelihoodGrad A y x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)) := by rfl

@[simp]
theorem mimoLikelihoodGrad_apply {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) (j : ι) :
    mimoLikelihoodGrad A y x j = (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)) j := by rfl

private def mimoCLM {ρ ι : Type*} [Fintype ρ] [Fintype ι] (A : Matrix ρ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ρ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x₁ x₂ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma mimoCLM_apply {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mimoCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

/-- The Fréchet gradient of `x ↦ ‖y - A x‖²` at `x` is `2 • Aᵀ (A x - y)`. -/
theorem hasGradientAt_mimoObjective {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (mimoObjective A y) ((2 : ℝ) • mimoLikelihoodGrad A y x) x := by
  have hfun : mimoObjective A y = fun z ↦ ‖y - mimoCLM A z‖ ^ 2 := by
    ext z; rw [mimoObjective_def, mimoCLM_apply]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun z ↦ y - mimoCLM A z) (0 - mimoCLM A) x :=
    (hasFDerivAt_const y x).sub (mimoCLM A).hasFDerivAt
  rw [zero_sub] at hf
  have hder :
      (2 : ℕ) • (innerSL ℝ (y - mimoCLM A x)).comp (-mimoCLM A) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          ((2 : ℝ) • mimoLikelihoodGrad A y x) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      coe_innerSL_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [inner_neg_right, ← inner_neg_left, neg_sub]
    simp only [mimoCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_sub, mimoLikelihoodGrad_def]
    rw [dotProduct_comm (A *ᵥ v.ofLp), dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm v.ofLp]
  exact hder ▸ hf.norm_sq

/-- Explicit `gradient` identity `∇ (‖y - A x‖²) = 2 • Aᵀ (A x - y)`. -/
theorem gradient_mimoObjective {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (x : EuclideanSpace ℝ ι) :
    gradient (mimoObjective A y) x = (2 : ℝ) • mimoLikelihoodGrad A y x :=
  (hasGradientAt_mimoObjective A y x).gradient

/-- Massive MIMO proximal decoding trajectory (Eqs. 12–13) with step sizes `ω, γ`. -/
def mimoProximalDecodeSeq {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ : ℝ) (s₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι :=
  proximalDecodeSeq H (mimoLikelihoodGrad A y) ω γ s₀

/-- Unfolding lemma for `mimoProximalDecodeSeq`. -/
theorem mimoProximalDecodeSeq_def {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ : ℝ) (s₀ : EuclideanSpace ℝ ι) :
    mimoProximalDecodeSeq H A y ω γ s₀ =
      proximalDecodeSeq H (mimoLikelihoodGrad A y) ω γ s₀ := by rfl

@[simp]
theorem mimoProximalDecodeSeq_zero {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ : ℝ) (s₀ : EuclideanSpace ℝ ι) :
    mimoProximalDecodeSeq H A y ω γ s₀ 0 = s₀ := by
  rw [mimoProximalDecodeSeq_def, proximalDecodeSeq_zero]

@[simp]
theorem mimoProximalDecodeSeq_succ {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ : ℝ) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mimoProximalDecodeSeq H A y ω γ s₀ (k + 1) =
      codeProxOp H γ
        (mimoProximalDecodeSeq H A y ω γ s₀ k -
          ω • mimoLikelihoodGrad A y (mimoProximalDecodeSeq H A y ω γ s₀ k)) := by
  conv_lhs => rw [mimoProximalDecodeSeq_def, proximalDecodeSeq_succ]
  rfl

/-- Box-projected massive MIMO proximal decoding trajectory onto `[-η, η]^ι`. -/
def mimoBoxProximalDecodeSeq {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι :=
  boxProximalDecodeSeq H (mimoLikelihoodGrad A y) ω γ η hη s₀

/-- Unfolding lemma for `mimoBoxProximalDecodeSeq`. -/
theorem mimoBoxProximalDecodeSeq_def {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) :
    mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ =
      boxProximalDecodeSeq H (mimoLikelihoodGrad A y) ω γ η hη s₀ := by rfl

@[simp]
theorem mimoBoxProximalDecodeSeq_zero {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) :
    mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ 0 = s₀ := by
  rw [mimoBoxProximalDecodeSeq_def, boxProximalDecodeSeq_zero]

@[simp]
theorem mimoBoxProximalDecodeSeq_succ {σ ρ ι : Type*} [Fintype σ] [Fintype ρ] [Fintype ι]
    (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ)
    (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ (k + 1) =
      boxProj η hη (codeProxOp H γ
        (mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ k -
          ω • mimoLikelihoodGrad A y (mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ k))) := by
  conv_lhs => rw [mimoBoxProximalDecodeSeq_def, boxProximalDecodeSeq_succ]
  rfl

/-- Every post-initial iterate of `mimoBoxProximalDecodeSeq` lies in `hypercubeBox ι η`. -/
theorem mimoBoxProximalDecodeSeq_succ_mem_hypercubeBox {σ ρ ι : Type*}
    [Fintype σ] [Fintype ρ] [Fintype ι] (H : Matrix σ ι (ZMod 2)) (A : Matrix ρ ι ℝ)
    (y : EuclideanSpace ℝ ρ) (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mimoBoxProximalDecodeSeq H A y ω γ η hη s₀ (k + 1) ∈ hypercubeBox ι η := by
  rw [mimoBoxProximalDecodeSeq_succ, mem_hypercubeBox_iff]
  intro j
  rw [boxProj_apply]
  exact (Set.projIcc (-η) η (neg_le_self hη) _).2

end MimoChannel

section Hamming74

/-- The `(7, 4, 3)` binary Hamming code has length `7`, dimension `4`, minimum distance `3`, and
parity-check matrix `TauCeti.hammingParityCheckMatrix 3`. -/
theorem hamming74_parameters :
    Fintype.card (TauCeti.NonzeroBitVec 3) = 7 ∧
      Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) = 4 ∧
      (TauCeti.binaryHammingCode 3 : Set (TauCeti.NonzeroBitVec 3 → ZMod 2)).hammingMinDist =
        3 ∧
      (TauCeti.binaryHammingCode 3).IsParityCheckMatrix (TauCeti.hammingParityCheckMatrix 3) :=
  ⟨TauCeti.parameters_binaryHammingCode_three.1,
    TauCeti.parameters_binaryHammingCode_three.2.1,
    TauCeti.parameters_binaryHammingCode_three.2.2.1,
    TauCeti.isParityCheckMatrix_binaryHammingCode 3⟩

/-- The all-ones vector lies in the bipolar `(7, 4, 3)` Hamming code. -/
theorem ones_mem_bipolarCode_hamming74 :
    WithLp.toLp 2 (fun _ : TauCeti.NonzeroBitVec 3 ↦ (1 : ℝ)) ∈
      bipolarCode (TauCeti.hammingParityCheckMatrix 3) :=
  ones_mem_bipolarCode (TauCeti.hammingParityCheckMatrix 3)

/-- Every parity-check row of the `(7, 4, 3)` Hamming code has `rowSupport` cardinality `4`. -/
theorem rowSupport_card_hamming74 (i : Fin 3) :
    (rowSupport (TauCeti.hammingParityCheckMatrix 3) i).card = 4 := by
  have hbij : (rowSupport (TauCeti.hammingParityCheckMatrix 3) i).card =
      (Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ v i = 1).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro v hv
      rw [mem_rowSupport_iff, TauCeti.hammingParityCheckMatrix_apply] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · intro v hv
      have hvi : v i = 1 := (Finset.mem_filter.mp hv).2
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hne : v ≠ 0 := fun h0 ↦ h01 (by simp [h0] at hvi)
      let vb : TauCeti.NonzeroBitVec 3 := ⟨v, hne⟩
      refine ⟨vb, ?_, rfl⟩
      rw [mem_rowSupport_iff, TauCeti.hammingParityCheckMatrix_apply]
      exact hvi
  have hcount : ∀ i : Fin 3, (Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ v i = 1).card = 4 := by
    decide
  exact hbij.trans (hcount i)

/-- Every parity-check row of the `(7, 4, 3)` Hamming code has weight different from `1`. -/
theorem rowSupport_card_ne_one_hamming74 (i : Fin 3) :
    (rowSupport (TauCeti.hammingParityCheckMatrix 3) i).card ≠ 1 := by
  rw [rowSupport_card_hamming74 i]
  norm_num

end Hamming74

section ComplexToRealMIMO

/-- Real block matrix `[[Re A', -Im A'], [Im A', Re A']]` associated to a complex MIMO channel
matrix `A' : Matrix (Fin M) (Fin N) ℂ` (Eq. 14). -/
def realifyMatrix {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin (M + M)) (Fin (N + N)) ℝ :=
  Matrix.of <| Fin.addCases
    (fun i ↦ Fin.addCases (fun j ↦ (A' i j).re) (fun j ↦ -(A' i j).im))
    (fun i ↦ Fin.addCases (fun j ↦ (A' i j).im) (fun j ↦ (A' i j).re))

/-- Unfolding lemma for `realifyMatrix`. -/
theorem realifyMatrix_def {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ) :
    realifyMatrix A' =
      Matrix.of (Fin.addCases
        (fun i ↦ Fin.addCases (fun j ↦ (A' i j).re) (fun j ↦ -(A' i j).im))
        (fun i ↦ Fin.addCases (fun j ↦ (A' i j).im) (fun j ↦ (A' i j).re))) := by rfl

@[simp]
theorem realifyMatrix_castAdd_castAdd {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (Fin.castAdd M i) (Fin.castAdd N j) = (A' i j).re := by
  simp only [realifyMatrix_def, Matrix.of_apply, Fin.addCases_left]

theorem realifyMatrix_castAdd_natAdd {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (Fin.castAdd M i) (Fin.natAdd N j) = -(A' i j).im := by
  simp only [realifyMatrix_def, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem realifyMatrix_castAdd_addNat {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (Fin.castAdd M i) (j.addNat N) = -(A' i j).im := by
  rw [← Fin.natAdd_eq_addNat, realifyMatrix_castAdd_natAdd]

theorem realifyMatrix_natAdd_castAdd {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (Fin.natAdd M i) (Fin.castAdd N j) = (A' i j).im := by
  simp only [realifyMatrix_def, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]

@[simp]
theorem realifyMatrix_addNat_castAdd {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (i.addNat M) (Fin.castAdd N j) = (A' i j).im := by
  rw [← Fin.natAdd_eq_addNat, realifyMatrix_natAdd_castAdd]

theorem realifyMatrix_natAdd_natAdd {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (Fin.natAdd M i) (Fin.natAdd N j) = (A' i j).re := by
  simp only [realifyMatrix_def, Matrix.of_apply, Fin.addCases_right]

@[simp]
theorem realifyMatrix_addNat_addNat {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realifyMatrix A' (i.addNat M) (j.addNat N) = (A' i j).re := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat, realifyMatrix_natAdd_natAdd]

private lemma realifyVec_norm_sq {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    ‖(WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
      (fun j ↦ (x j).re) (fun j ↦ (x j).im)) : EuclideanSpace ℝ (Fin (N + N)))‖ ^ 2 =
      ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Real.norm_eq_abs, sq_abs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Isometric `ℝ`-linear equivalence sending `x : EuclideanSpace ℂ (Fin N)` to the stacked
real vector `(Re x, Im x) : EuclideanSpace ℝ (Fin (N + N))`. -/
def realifyVec {N : ℕ} :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + N)) where
  toFun x := WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
    (fun j ↦ (x j).re) (fun j ↦ (x j).im))
  invFun v := WithLp.toLp 2 (fun j ↦ ⟨v (Fin.castAdd N j), v (Fin.natAdd N j)⟩)
  map_add' x y := by
    ext k
    refine Fin.addCases (motive := fun k ↦
      (WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
        (fun j ↦ ((x + y) j).re) (fun j ↦ ((x + y) j).im))).ofLp k =
      (WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j ↦ (x j).re) (fun j ↦ (x j).im)) +
        WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j ↦ (y j).re) (fun j ↦ (y j).im))).ofLp k)
      (fun j ↦ ?_) (fun j ↦ ?_) k <;>
      simp only [WithLp.ofLp_add, Pi.add_apply, Complex.add_re, Complex.add_im,
        Fin.addCases_left, Fin.addCases_right]
  map_smul' r x := by
    ext k
    refine Fin.addCases (motive := fun k ↦
      (WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
        (fun j ↦ ((r • x) j).re) (fun j ↦ ((r • x) j).im))).ofLp k =
      (r • WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
        (fun j ↦ (x j).re) (fun j ↦ (x j).im))).ofLp k)
      (fun j ↦ ?_) (fun j ↦ ?_) k <;>
      simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, smul_eq_mul, Fin.addCases_left, Fin.addCases_right]
  left_inv x := by
    ext j; simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv v := by
    ext k
    refine Fin.addCases (motive := fun k ↦
      (WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
        (fun j ↦ v (Fin.castAdd N j)) (fun j ↦ v (Fin.natAdd N j)))).ofLp k = v.ofLp k)
      (fun j ↦ ?_) (fun j ↦ ?_) k <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (realifyVec_norm_sq x)

/-- Unfolding lemma for `realifyVec`. -/
theorem realifyVec_apply {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    realifyVec x = WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
      (fun j ↦ (x j).re) (fun j ↦ (x j).im)) := by rfl

@[simp]
theorem realifyVec_apply_castAdd {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    realifyVec x (Fin.castAdd N j) = (x j).re := by
  simp only [realifyVec_apply, WithLp.ofLp_toLp, Fin.addCases_left]

@[simp]
theorem realifyVec_apply_natAdd {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    realifyVec x (Fin.natAdd N j) = (x j).im := by
  simp only [realifyVec_apply, WithLp.ofLp_toLp, Fin.addCases_right]

@[simp]
theorem realifyVec_symm_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + N))) (j : Fin N) :
    (realifyVec.symm v) j = ⟨v (Fin.castAdd N j), v (Fin.natAdd N j)⟩ := by rfl

/-- Complex matrix-vector multiplication intertwines `realifyVec` and `realifyMatrix`. -/
theorem realifyVec_mulVec {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    realifyVec (WithLp.toLp 2 (A' *ᵥ x.ofLp)) =
      WithLp.toLp 2 (realifyMatrix A' *ᵥ (realifyVec x).ofLp) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [realifyVec_apply_castAdd, Matrix.mulVec, dotProduct, Complex.re_sum,
      Complex.mul_re, Fin.sum_univ_add, realifyMatrix_castAdd_castAdd,
      realifyMatrix_castAdd_natAdd, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      realifyVec_apply_natAdd]
    ring
  · simp only [realifyVec_apply_natAdd, Matrix.mulVec, dotProduct, Complex.im_sum,
      Complex.mul_im, Fin.sum_univ_add, realifyMatrix_natAdd_castAdd,
      realifyMatrix_natAdd_natAdd, Finset.sum_add_distrib, realifyVec_apply_castAdd]
    ring

/-- Equivalence of squared residual norms between the complex MIMO model and its realification. -/
theorem mimoObjective_realify {M N : ℕ} (A' : Matrix (Fin M) (Fin N) ℂ)
    (y' : EuclideanSpace ℂ (Fin M)) (x' : EuclideanSpace ℂ (Fin N)) :
    ‖y' - WithLp.toLp 2 (A' *ᵥ x'.ofLp)‖ ^ 2 =
      mimoObjective (realifyMatrix A') (realifyVec y') (realifyVec x') := by
  rw [mimoObjective_def, ← realifyVec.norm_map (y' - WithLp.toLp 2 (A' *ᵥ x'.ofLp)),
    map_sub, realifyVec_mulVec]

end ComplexToRealMIMO

section SpatialCorrelation

/-- Exponential Kronecker spatial correlation matrix `R(i, j) = ρ^|i - j|` (Sec. 4.2.1). -/
def spatialCorrMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Unfolding lemma for `spatialCorrMatrix`. -/
theorem spatialCorrMatrix_def (N : ℕ) (ρ : ℝ) :
    spatialCorrMatrix N ρ = Matrix.of fun (i j : Fin N) ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rfl

@[simp]
theorem spatialCorrMatrix_apply (N : ℕ) (ρ : ℝ) (i j : Fin N) :
    spatialCorrMatrix N ρ i j = ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

/-- At `ρ = 0` (no spatial correlation), `spatialCorrMatrix N 0` is the identity matrix. -/
@[simp]
theorem spatialCorrMatrix_zero (N : ℕ) : spatialCorrMatrix N 0 = 1 := by
  ext i j
  rw [spatialCorrMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    simp [hij, zero_pow hne]

/-- Every `spatialCorrMatrix N ρ` is real symmetric (Hermitian). -/
theorem isHermitian_spatialCorrMatrix (N : ℕ) (ρ : ℝ) : (spatialCorrMatrix N ρ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, spatialCorrMatrix_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- Explicit lower-triangular Cholesky factor `L` of `spatialCorrMatrix N ρ` for `|ρ| ≤ 1`. -/
def spatialCorrCholesky (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if j ≤ i then
      if (j : ℕ) = 0 then ρ ^ (i : ℕ)
      else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ))
    else 0

/-- Unfolding lemma for `spatialCorrCholesky`. -/
theorem spatialCorrCholesky_def (N : ℕ) (ρ : ℝ) :
    spatialCorrCholesky N ρ = Matrix.of fun (i j : Fin N) ↦
      if j ≤ i then
        if (j : ℕ) = 0 then ρ ^ (i : ℕ)
        else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ))
      else 0 := by rfl

/-- Coordinate unfolding lemma for `spatialCorrCholesky`. -/
theorem spatialCorrCholesky_apply (N : ℕ) (ρ : ℝ) (i j : Fin N) :
    spatialCorrCholesky N ρ i j =
      if j ≤ i then
        if (j : ℕ) = 0 then ρ ^ (i : ℕ)
        else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ))
      else 0 := by rfl

private lemma spatialCorrCholesky_partial_sum {ρ : ℝ} (hρ : 0 ≤ 1 - ρ ^ 2) :
    ∀ m i k : ℕ, m ≤ i → i ≤ k →
      (∑ j ∈ Finset.range (m + 1),
        (if j = 0 then ρ ^ i else Real.sqrt (1 - ρ ^ 2) * ρ ^ (i - j)) *
          (if j = 0 then ρ ^ k else Real.sqrt (1 - ρ ^ 2) * ρ ^ (k - j))) =
        ρ ^ ((i - m) + (k - m)) := by
  intro m
  induction m with
  | zero => intro i k _ _; simp [pow_add]
  | succ m ih =>
    intro i k hmi hik
    rw [Finset.sum_range_succ, ih i k (Nat.le_of_succ_le hmi) hik]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hρ
    have hmul : (Real.sqrt (1 - ρ ^ 2) * ρ ^ (i - (m + 1))) *
        (Real.sqrt (1 - ρ ^ 2) * ρ ^ (k - (m + 1))) =
        Real.sqrt (1 - ρ ^ 2) ^ 2 * (ρ ^ (i - (m + 1)) * ρ ^ (k - (m + 1))) := by ring
    have hi : i - m = i - (m + 1) + 1 := by omega
    have hk : k - m = k - (m + 1) + 1 := by omega
    rw [hmul, hsq, hi, hk, pow_add, pow_add, pow_succ, pow_succ]
    ring

/-- For `|ρ| ≤ 1`, `spatialCorrCholesky N ρ * (spatialCorrCholesky N ρ)ᵀ = spatialCorrMatrix N ρ`.
-/
theorem spatialCorrCholesky_mul_transpose {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    spatialCorrCholesky N ρ * (spatialCorrCholesky N ρ)ᵀ = spatialCorrMatrix N ρ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  have hle : ∀ i k : Fin N, i ≤ k →
      (spatialCorrCholesky N ρ * (spatialCorrCholesky N ρ)ᵀ) i k = spatialCorrMatrix N ρ i k := by
    intro i k hik
    rw [Matrix.mul_apply, spatialCorrMatrix_apply,
      show Int.natAbs ((i : ℤ) - (k : ℤ)) = (k : ℕ) - (i : ℕ) by omega]
    have hfilter : (∑ j : Fin N, spatialCorrCholesky N ρ i j * (spatialCorrCholesky N ρ)ᵀ j k) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i),
          spatialCorrCholesky N ρ i j * spatialCorrCholesky N ρ k j := by
      simp only [Matrix.transpose_apply]; symm
      refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
      by_contra hnot; exact hne (by simp [spatialCorrCholesky_apply, hnot])
    have hrange : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i),
          spatialCorrCholesky N ρ i j * spatialCorrCholesky N ρ k j) =
        ∑ j ∈ Finset.range ((i : ℕ) + 1),
          (if j = 0 then ρ ^ (i : ℕ) else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - j)) *
            (if j = 0 then ρ ^ (k : ℕ) else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((k : ℕ) - j)) := by
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      · intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        exact ⟨⟨j, lt_of_le_of_lt hj i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · intro j hj
        have hji : j ≤ i := (Finset.mem_filter.mp hj).2
        simp [spatialCorrCholesky_apply, hji, le_trans hji hik]
    rw [hfilter, hrange,
      spatialCorrCholesky_partial_sum h1ρ (i : ℕ) (i : ℕ) (k : ℕ) le_rfl hik,
      Nat.sub_self, zero_add]
  ext i k
  rcases le_total i k with hik | hki
  · exact hle i k hik
  · have hsymL : (spatialCorrCholesky N ρ * (spatialCorrCholesky N ρ)ᵀ) i k =
        (spatialCorrCholesky N ρ * (spatialCorrCholesky N ρ)ᵀ) k i := by
      simpa [Matrix.transpose_mul] using congrFun (congrFun
        (Matrix.transpose_mul (spatialCorrCholesky N ρ) (spatialCorrCholesky N ρ)ᵀ) k) i
    have hsymR : spatialCorrMatrix N ρ i k = spatialCorrMatrix N ρ k i := by
      rw [spatialCorrMatrix_apply, spatialCorrMatrix_apply, ← Int.natAbs_neg, neg_sub]
    rw [hsymL, hsymR]; exact hle k i hki

private lemma transpose_spatialCorrCholesky_mulVec_injective {N : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    Function.Injective (spatialCorrCholesky N ρ)ᵀ.mulVec := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hdiag : ∀ j : Fin N, spatialCorrCholesky N ρ j j ≠ 0 := by
    intro j; rw [spatialCorrCholesky_apply]; simp only [le_rfl, ↓reduceIte]
    split_ifs with hj0
    · rw [hj0, pow_zero]; exact one_ne_zero
    · rw [Nat.sub_self, pow_zero, mul_one]; exact (Real.sqrt_pos.mpr h1ρ).ne'
  have hker : ∀ x : Fin N → ℝ, (spatialCorrCholesky N ρ)ᵀ *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hdown : ∀ d : ℕ, ∀ j : Fin N, N - (j : ℕ) = d → x j = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro j hjd
        have hrow : ((spatialCorrCholesky N ρ)ᵀ *ᵥ x) j = 0 := congrFun hx j
        rw [Matrix.mulVec, dotProduct] at hrow
        have hsingle : (∑ i : Fin N, (spatialCorrCholesky N ρ)ᵀ j i * x i) =
            spatialCorrCholesky N ρ j j * x j := by
          refine Finset.sum_eq_single j ?_ (fun hj ↦ absurd (Finset.mem_univ j) hj)
          intro i _ hij; rw [Matrix.transpose_apply, spatialCorrCholesky_apply]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · simp [not_le.mpr hlt]
          · have hxi : x i = 0 := ih (N - (i : ℕ))
              (by have := i.isLt; change (j : ℕ) < (i : ℕ) at hgt; omega) i rfl
            simp [hxi]
        rw [hsingle] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hdiag j)
    ext j; exact hdown (N - (j : ℕ)) j rfl
  intro x y hxy
  exact sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- For `|ρ| < 1`, the Kronecker spatial correlation matrix `spatialCorrMatrix N ρ` is positive
definite. -/
theorem posDef_spatialCorrMatrix {N : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    (spatialCorrMatrix N ρ).PosDef := by
  have hmul : (spatialCorrCholesky N ρ)ᵀᴴ * (spatialCorrCholesky N ρ)ᵀ =
      spatialCorrMatrix N ρ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact spatialCorrCholesky_mul_transpose hρ.le
  rw [← hmul]
  exact Matrix.PosDef.conjTranspose_mul_self (spatialCorrCholesky N ρ)ᵀ
    (transpose_spatialCorrCholesky_mulVec_injective hρ)

/-- Specialization of `posDef_spatialCorrMatrix` to the paper's parameter range `0 ≤ ρ < 1`. -/
theorem posDef_spatialCorrMatrix_of_nonneg {N : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (spatialCorrMatrix N ρ).PosDef :=
  posDef_spatialCorrMatrix (abs_lt.mpr ⟨by linarith, hρ₁⟩)

end SpatialCorrelation

section Baselines

/-- For any real matrix `A` and scalar `c > 0`, `A * Aᵀ + c • 1` is positive definite. -/
theorem posDef_mul_transpose_add_smul_one {ρ ι : Type*} [Finite ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {c : ℝ} (hc : 0 < c) :
    (A * Aᵀ + c • (1 : Matrix ρ ρ ℝ)).PosDef := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hc)

/-- For any real matrix `A` and scalar `c > 0`, `A * Aᵀ + c • 1` is invertible (`IsUnit`). -/
theorem isUnit_mul_transpose_add_smul_one {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {c : ℝ} (hc : 0 < c) : IsUnit (A * Aᵀ + c • (1 : Matrix ρ ρ ℝ)) :=
  (posDef_mul_transpose_add_smul_one A hc).isUnit

/-- Linear MMSE detector `x̂ = Aᵀ (A Aᵀ + (σ² / 2) I)⁻¹ y` (Eq. 17). -/
def mmseDetector {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) (σSq : ℝ) (y : EuclideanSpace ℝ ρ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Aᵀ *ᵥ ((A * Aᵀ + (σSq / 2) • 1)⁻¹ *ᵥ y.ofLp))

/-- Unfolding lemma for `mmseDetector`. -/
theorem mmseDetector_def {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) (σSq : ℝ) (y : EuclideanSpace ℝ ρ) :
    mmseDetector A σSq y =
      WithLp.toLp 2 (Aᵀ *ᵥ ((A * Aᵀ + (σSq / 2) • 1)⁻¹ *ᵥ y.ofLp)) := by rfl

@[simp]
theorem mmseDetector_apply {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) (σSq : ℝ) (y : EuclideanSpace ℝ ρ) (j : ι) :
    mmseDetector A σSq y j = (Aᵀ *ᵥ ((A * Aᵀ + (σSq / 2) • 1)⁻¹ *ᵥ y.ofLp)) j := by rfl

/-- Matrix push-through identity `Aᵀ (A Aᵀ + c I)⁻¹ = (Aᵀ A + c I)⁻¹ Aᵀ` for `c > 0`. -/
theorem transpose_mul_inv_mul_transpose_add_smul_one {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ) {c : ℝ} (hc : 0 < c) :
    Aᵀ * (A * Aᵀ + c • 1)⁻¹ = (Aᵀ * A + c • 1)⁻¹ * Aᵀ := by
  have h1 : IsUnit (A * Aᵀ + c • (1 : Matrix ρ ρ ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_add_smul_one A hc)
  have h2 : IsUnit (Aᵀ * A + c • (1 : Matrix ι ι ℝ)).det := by
    have hu := isUnit_mul_transpose_add_smul_one Aᵀ hc
    rw [Matrix.transpose_transpose] at hu
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hinter : (Aᵀ * A + c • 1) * Aᵀ = Aᵀ * (A * Aᵀ + c • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    Aᵀ * (A * Aᵀ + c • 1)⁻¹
        = ((Aᵀ * A + c • 1)⁻¹ * (Aᵀ * A + c • 1)) * (Aᵀ * (A * Aᵀ + c • 1)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
    _ = (Aᵀ * A + c • 1)⁻¹ * ((Aᵀ * A + c • 1) * Aᵀ) * (A * Aᵀ + c • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A + c • 1)⁻¹ * (Aᵀ * (A * Aᵀ + c • 1)) * (A * Aᵀ + c • 1)⁻¹ := by rw [hinter]
    _ = (Aᵀ * A + c • 1)⁻¹ * Aᵀ * ((A * Aᵀ + c • 1) * (A * Aᵀ + c • 1)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A + c • 1)⁻¹ * Aᵀ := by rw [Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]

/-- Normal equation `(Aᵀ A + (σ² / 2) I) x̂ = Aᵀ y` for the MMSE detector. -/
theorem mul_normal_mmseDetector {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ ρ) :
    (Aᵀ * A + (σSq / 2) • 1) *ᵥ (mmseDetector A σSq y).ofLp = Aᵀ *ᵥ y.ofLp := by
  have h1 : IsUnit (A * Aᵀ + (σSq / 2) • (1 : Matrix ρ ρ ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_add_smul_one A (half_pos hσ))
  have hinter : (Aᵀ * A + (σSq / 2) • 1) * Aᵀ = Aᵀ * (A * Aᵀ + (σSq / 2) • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [mmseDetector_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hinter, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ (A * Aᵀ + (σSq / 2) • 1), Matrix.mul_nonsing_inv _ h1,
    Matrix.one_mulVec]

private lemma mmseDetector_gradient_zero {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {σSq : ℝ} (hσ : 0 < σSq) (y : EuclideanSpace ℝ ρ) :
    Aᵀ *ᵥ (A *ᵥ (mmseDetector A σSq y).ofLp - y.ofLp) +
        (σSq / 2) • (mmseDetector A σSq y).ofLp = 0 := by
  have h1 : IsUnit (A * Aᵀ + (σSq / 2) • (1 : Matrix ρ ρ ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_add_smul_one A (half_pos hσ))
  let v := (A * Aᵀ + (σSq / 2) • 1)⁻¹ *ᵥ y.ofLp
  have hv : (A * Aᵀ + (σSq / 2) • 1) *ᵥ v = y.ofLp := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1, Matrix.one_mulVec]
  have hsub : A *ᵥ (Aᵀ *ᵥ v) - y.ofLp = -((σSq / 2) • v) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv
    calc A *ᵥ (Aᵀ *ᵥ v) - y.ofLp
        = A *ᵥ (Aᵀ *ᵥ v) - (A *ᵥ (Aᵀ *ᵥ v) + (σSq / 2) • v) := by rw [hv]
      _ = -((σSq / 2) • v) := by ext i; simp
  rw [mmseDetector_def, WithLp.ofLp_toLp]
  change Aᵀ *ᵥ (A *ᵥ (Aᵀ *ᵥ v) - y.ofLp) + (σSq / 2) • (Aᵀ *ᵥ v) = 0
  rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_add_cancel]

private lemma mmse_complete_square {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {σSq : ℝ} (hσ : 0 < σSq) (y : EuclideanSpace ℝ ρ)
    (x : EuclideanSpace ℝ ι) :
    mimoObjective A y x + (σSq / 2) * ‖x‖ ^ 2 =
      mimoObjective A y (mmseDetector A σSq y) + (σSq / 2) * ‖mmseDetector A σSq y‖ ^ 2 +
        ‖WithLp.toLp 2 (A *ᵥ (x - mmseDetector A σSq y).ofLp)‖ ^ 2 +
        (σSq / 2) * ‖x - mmseDetector A σSq y‖ ^ 2 := by
  let xhat := mmseDetector A σSq y
  let d := x - xhat
  have hx : x = xhat + d := (add_sub_cancel xhat x).symm
  let Axhat : EuclideanSpace ℝ ρ := WithLp.toLp 2 (A *ᵥ xhat.ofLp)
  let Ad : EuclideanSpace ℝ ρ := WithLp.toLp 2 (A *ᵥ d.ofLp)
  have hAx : WithLp.toLp 2 (A *ᵥ x.ofLp) = Axhat + Ad := by
    ext i; simp [hx, Matrix.mulVec_add, Axhat, Ad]
  have hobj : mimoObjective A y x =
      mimoObjective A y xhat - 2 * inner ℝ (y - Axhat) Ad + ‖Ad‖ ^ 2 := by
    rw [mimoObjective_def, mimoObjective_def, hAx, ← sub_sub, norm_sub_sq_real]
  have hnorm : ‖x‖ ^ 2 = ‖xhat‖ ^ 2 + 2 * inner ℝ xhat d + ‖d‖ ^ 2 := by
    rw [hx, norm_add_sq_real]
  have hcross : -2 * inner ℝ (y - Axhat) Ad + (σSq / 2) * (2 * inner ℝ xhat d) = 0 := by
    have hinner : -inner ℝ (y - Axhat) Ad + (σSq / 2) * inner ℝ xhat d =
        (Aᵀ *ᵥ (A *ᵥ xhat.ofLp - y.ofLp) + (σSq / 2) • xhat.ofLp) ⬝ᵥ d.ofLp := by
      rw [← inner_neg_left, neg_sub]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Axhat, Ad, WithLp.ofLp_sub]
      rw [dotProduct_comm (A *ᵥ d.ofLp), dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_comm d.ofLp, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hlin : -2 * inner ℝ (y - Axhat) Ad + (σSq / 2) * (2 * inner ℝ xhat d) =
        2 * (-inner ℝ (y - Axhat) Ad + (σSq / 2) * inner ℝ xhat d) := by ring
    rw [hlin, hinner, mmseDetector_gradient_zero A hσ y, zero_dotProduct, mul_zero]
  rw [hobj, hnorm]
  change _ = _ + _ + ‖Ad‖ ^ 2 + (σSq / 2) * ‖d‖ ^ 2
  linarith [hcross]

/-- The MMSE detector `mmseDetector A σSq y` globally minimizes the Tikhonov-regularized
objective `x ↦ ‖y - A x‖² + (σ² / 2) ‖x‖²` when `σ² > 0`. -/
theorem isMinOn_mmseDetector {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {σSq : ℝ} (hσ : 0 < σSq) (y : EuclideanSpace ℝ ρ) :
    IsMinOn (fun x ↦ mimoObjective A y x + (σSq / 2) * ‖x‖ ^ 2) Set.univ
      (mmseDetector A σSq y) := by
  intro x _
  change mimoObjective A y (mmseDetector A σSq y) + (σSq / 2) * ‖mmseDetector A σSq y‖ ^ 2 ≤
    mimoObjective A y x + (σSq / 2) * ‖x‖ ^ 2
  rw [mmse_complete_square A hσ y x]
  have h1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (x - mmseDetector A σSq y).ofLp)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (σSq / 2) * ‖x - mmseDetector A σSq y‖ ^ 2 :=
    mul_nonneg (half_pos hσ).le (sq_nonneg _)
  linarith

/-- The MMSE detector is the unique global minimizer of `x ↦ ‖y - A x‖² + (σ² / 2) ‖x‖²`
when `σ² > 0`. -/
theorem eq_mmseDetector_of_isMinOn {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) {σSq : ℝ} (hσ : 0 < σSq) (y : EuclideanSpace ℝ ρ)
    {x : EuclideanSpace ℝ ι}
    (hx : IsMinOn (fun z ↦ mimoObjective A y z + (σSq / 2) * ‖z‖ ^ 2) Set.univ x) :
    x = mmseDetector A σSq y := by
  have hle : mimoObjective A y x + (σSq / 2) * ‖x‖ ^ 2 ≤
      mimoObjective A y (mmseDetector A σSq y) + (σSq / 2) * ‖mmseDetector A σSq y‖ ^ 2 :=
    hx (Set.mem_univ (mmseDetector A σSq y))
  rw [mmse_complete_square A hσ y x] at hle
  have h1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (x - mmseDetector A σSq y).ofLp)‖ ^ 2 := sq_nonneg _
  have h2 : (σSq / 2) * ‖x - mmseDetector A σSq y‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖x - mmseDetector A σSq y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 (half_pos hσ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Iterative Tanh detector baseline trajectory (Eqs. 15–16) with step size `ω` and scaling `α`.
-/
def tanhDetectorSeq {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (ω α : ℝ)
    (s₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => s₀
  | k + 1 =>
    let r := tanhDetectorSeq A y ω α s₀ k -
      ω • mimoLikelihoodGrad A y (tanhDetectorSeq A y ω α s₀ k)
    WithLp.toLp 2 (fun j ↦ Real.tanh (α * r j))

@[simp]
theorem tanhDetectorSeq_zero {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (ω α : ℝ) (s₀ : EuclideanSpace ℝ ι) :
    tanhDetectorSeq A y ω α s₀ 0 = s₀ := by rfl

@[simp]
theorem tanhDetectorSeq_succ {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (ω α : ℝ) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    tanhDetectorSeq A y ω α s₀ (k + 1) =
      WithLp.toLp 2 (fun j ↦ Real.tanh (α *
        (tanhDetectorSeq A y ω α s₀ k -
          ω • mimoLikelihoodGrad A y (tanhDetectorSeq A y ω α s₀ k)) j)) := by rfl

/-- Every post-initial iterate of `tanhDetectorSeq` has coordinates strictly in `(-1, 1)` and
hence lies inside the unit hypercube `hypercubeBox ι 1`. -/
theorem tanhDetectorSeq_succ_mem_hypercubeBox {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (y : EuclideanSpace ℝ ρ) (ω α : ℝ) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    tanhDetectorSeq A y ω α s₀ (k + 1) ∈ hypercubeBox ι 1 := by
  rw [tanhDetectorSeq_succ, mem_hypercubeBox_iff]
  intro j
  exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩

end Baselines

end

end Papers.arxiv_2102_05256
