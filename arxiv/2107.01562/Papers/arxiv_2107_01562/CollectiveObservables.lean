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

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2107_01562.ConditionalGaussian

import PaperLib.Probability.Distributions.GaussianConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Collective Observables and Kernel-Inclusion Invariant

This module builds on `Papers.«arxiv-2107.01562».ConditionalGaussian` and
`PaperLib.Probability.Distributions.GaussianConvergence` to establish:

1. **Kernel-inclusion invariant (`ker K_A^{(d+2)} ⊆ ker Σ_A^{(d+2)}` a.s.)**:
   `Papers.«arxiv-2107.01562».ae_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix_mulVec_eq_zero`,
   `Papers.«arxiv-2107.01562».ae_forall_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix`.
2. **Collective observables limit and self-averaging**:
   `Papers.«arxiv-2107.01562».collectiveLimit`,
   `Papers.«arxiv-2107.01562».collectiveLimit_kernelEntry`,
   `Papers.«arxiv-2107.01562».collectiveObs_tendsto_collectiveLimit`,
   `Papers.«arxiv-2107.01562».collectiveObs_tendsto_mean_and_variance_zero`.

## Source correspondence

Formalizes Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`), Section 2.1.2 (Lemma 2.4) and the kernel-inclusion step of Section 2.1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2107_01562

/-! ### 4. Gaussian support and kernel-inclusion invariant -/

section KernelInclusion

/-- The standard normal distribution `gaussianReal 0 1` gives positive measure to every nonempty
open subset of `ℝ`. -/
theorem isOpenPosMeasure_gaussianReal_one : Measure.IsOpenPosMeasure (gaussianReal 0 1) := by
  constructor; intro U hUo hUne; rw [gaussianReal_apply 0 one_ne_zero U]
  refine ne_of_gt ((setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).mpr ?_)
  rw [support_gaussianPDF one_ne_zero, Set.univ_inter]; exact hUo.measure_pos volume hUne

/-- The standard Gaussian measure on `EuclideanSpace ℝ ι` gives positive measure to every
nonempty open set. -/
theorem isOpenPosMeasure_stdGaussian {ι : Type*} [Fintype ι] :
    Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  have := isOpenPosMeasure_gaussianReal_one
  have : Measure.IsOpenPosMeasure (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := inferInstance
  constructor; intro U hUo ⟨z, hz⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hUo.measurableSet]
  exact ((hUo.preimage (by fun_prop)).measure_pos (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    ⟨z.ofLp, by simpa using hz⟩).ne'

/-- Any continuous function vanishing a.e. under `multivariateGaussian 0 S` (`S.PosSemidef`)
vanishes everywhere on `LinearMap.range S.toEuclideanLin`. -/
theorem ae_eq_zero_imp_forall_range_eq_zero_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_cont : Continuous g)
    (hg_ae : g =ᵐ[multivariateGaussian 0 S] 0) :
    ∀ z ∈ LinearMap.range S.toEuclideanLin, g z = 0 := by
  have := isOpenPosMeasure_stdGaussian (ι := ι)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S] at hg_ae
  have hae := ae_of_ae_map (f := T) (by fun_prop) hg_ae
  have hopen : IsOpen {w : EuclideanSpace ℝ ι | g (T w) ≠ 0} :=
    isOpen_ne_fun (hg_cont.comp T.continuous) continuous_const
  have hempty : {w : EuclideanSpace ℝ ι | g (T w) ≠ 0} = ∅ := by
    by_contra hne; exact (hopen.measure_pos _ (Set.nonempty_iff_ne_empty.mpr hne)).ne'
      (ae_iff.mp hae)
  have hall : ∀ w, g (T w) = 0 := fun w ↦ by
    by_contra hw; have h : w ∈ {w : EuclideanSpace ℝ ι | g (T w) ≠ 0} := hw
    rw [hempty] at h; exact h
  rintro z ⟨y, rfl⟩; have hTy : S.toEuclideanLin y = T (T y) := by
    ext α; change (S.mulVec y.ofLp) α = ((CFC.sqrt S).mulVec ((CFC.sqrt S).mulVec y.ofLp)) α
    rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [hTy]; exact hall (T y)

/-- For a positive semidefinite matrix `K`, `(range K.toEuclideanLin)ᗮ = ker K.toEuclideanLin`. -/
theorem orthogonal_range_toEuclideanLin_eq_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    (LinearMap.range K.toEuclideanLin)ᗮ = LinearMap.ker K.toEuclideanLin := by
  have hhermK : K.toEuclideanLin.adjoint = K.toEuclideanLin := by
    have h := K.toEuclideanLin_conjTranspose_eq_adjoint; rw [hK.isHermitian.eq] at h; exact h.symm
  ext w; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
    forall_exists_index, forall_apply_eq_imp_iff]; refine ⟨fun hw ↦ ?_, fun hw y ↦ ?_⟩
  · have h := LinearMap.adjoint_inner_right K.toEuclideanLin (K.toEuclideanLin w) w
    rw [hhermK] at h; exact inner_self_eq_zero.mp (by rw [h]; exact hw (K.toEuclideanLin w))
  · have h := LinearMap.adjoint_inner_right K.toEuclideanLin y w
    rw [hhermK] at h; rw [← h, hw, inner_zero_right]

/-- If `S` and `K` are positive semidefinite and `ker K ⊆ ker S`, then `range S ⊆ range K`. -/
theorem range_le_range_of_ker_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S K : Matrix ι ι ℝ} (hS : S.PosSemidef) (hK : K.PosSemidef)
    (hker : ∀ u : ι → ℝ, K.mulVec u = 0 → S.mulVec u = 0) :
    LinearMap.range S.toEuclideanLin ≤ LinearMap.range K.toEuclideanLin := by
  have hhermS : S.toEuclideanLin.adjoint = S.toEuclideanLin := by
    have h := S.toEuclideanLin_conjTranspose_eq_adjoint; rw [hS.isHermitian.eq] at h; exact h.symm
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range K.toEuclideanLin),
    orthogonal_range_toEuclideanLin_eq_ker hK]; rintro w ⟨y, rfl⟩ u hu
  have hu_mul : K.mulVec u.ofLp = 0 := by
    ext α; simpa [Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp α) hu
  have hSu_lin : S.toEuclideanLin u = 0 := by
    ext α; simp only [Matrix.toLpLin_apply, PiLp.zero_apply]; exact congrFun (hker u.ofLp hu_mul) α
  have hadjS := LinearMap.adjoint_inner_right S.toEuclideanLin y u
  rw [hhermS] at hadjS; rw [real_inner_comm, ← hadjS, hSu_lin, inner_zero_right]

private theorem kernel_quad_eq_zero_of_mulVec_eq_zero {σ : ℝ → ℝ}
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι))
    (hmem : ∀ α : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ σ (z α)) 2 ν) (u : ι → ℝ)
    (hu : (Matrix.of fun α β : ι ↦
      (C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν).mulVec u = 0) :
    (C_b : ℝ) * ∑ α : ι, u α = 0 ∧ (0 < C_W → ∀ᵐ z ∂ν, ∑ α : ι, u α * σ (z α) = 0) := by
  have hint_prod : ∀ α β : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦ σ (z α) * σ (z β)) ν :=
    fun α β ↦ (hmem α).integrable_mul (hmem β)
  have hexp_sq : (fun z : EuclideanSpace ℝ ι ↦ (∑ α : ι, u α * σ (z α)) ^ 2) =
      fun z ↦ ∑ α : ι, ∑ β : ι, (u α * u β) * (σ (z α) * σ (z β)) := funext fun z ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ ι ↦ (∑ α : ι, u α * σ (z α)) ^ 2) ν := by
    rw [hexp_sq]; exact integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun β _ ↦ (hint_prod α β).const_mul _
  have hsum_int : ∫ z, (∑ α : ι, u α * σ (z α)) ^ 2 ∂ν =
      ∑ α : ι, ∑ β : ι, u α * u β * ∫ z, σ (z α) * σ (z β) ∂ν := by
    rw [hexp_sq, integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
      (hint_prod α β).const_mul _]; exact Finset.sum_congr rfl fun α _ ↦ by
      rw [integral_finsetSum _ fun β _ ↦ (hint_prod α β).const_mul _]
      exact Finset.sum_congr rfl fun β _ ↦ integral_const_mul _ _
  have hquad_eq :
      (C_b : ℝ) * (∑ α : ι, u α) ^ 2 + C_W * ∫ z, (∑ α : ι, u α * σ (z α)) ^ 2 ∂ν = 0 := by
    have h0 : u ⬝ᵥ (Matrix.of fun α β : ι ↦
        (C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν).mulVec u = 0 := by rw [hu, dotProduct_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at h0
    have hquad := (Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ (by ring :
      u α * u β * ((C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν) =
        u α * (((C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν) * u β))).trans h0
    rw [hsum_int]; simp_rw [mul_add, Finset.sum_add_distrib] at hquad
    have hCb_sq : ∑ α : ι, ∑ β : ι, u α * u β * (C_b : ℝ) = (C_b : ℝ) * (∑ α : ι, u α) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    have hCW_sum : ∑ α : ι, ∑ β : ι, u α * u β * (C_W * ∫ z, σ (z α) * σ (z β) ∂ν) =
        C_W * ∑ α : ι, ∑ β : ι, u α * u β * ∫ z, σ (z α) * σ (z β) ∂ν := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    linarith
  have h1 : 0 ≤ (C_b : ℝ) * (∑ α : ι, u α) ^ 2 := mul_nonneg C_b.coe_nonneg (sq_nonneg _)
  have h2 : 0 ≤ C_W * ∫ z, (∑ α : ι, u α * σ (z α)) ^ 2 ∂ν :=
    mul_nonneg hCW (integral_nonneg fun _ ↦ sq_nonneg _); refine ⟨?_, fun hCW_pos ↦ ?_⟩
  · rcases eq_or_ne (C_b : ℝ) 0 with hCb0 | hCbne
    · simp [hCb0]
    · rw [sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
        (C_b : ℝ) * (∑ α : ι, u α) ^ 2 = 0)).resolve_left hCbne), mul_zero]
  have hint0 : ∫ z, (∑ α : ι, u α * σ (z α)) ^ 2 ∂ν = 0 := (mul_eq_zero.mp
    (by linarith : C_W * ∫ z, (∑ α : ι, u α * σ (z α)) ^ 2 ∂ν = 0)).resolve_left hCW_pos.ne'
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint0]
    with z hz; exact sq_eq_zero_iff.mp hz

private theorem condCovMatrix_mulVec_eq_zero_of_row_sum (σ : ℝ → ℝ) (C_W : ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (u : ι → ℝ) (hCb : (C_b : ℝ) * ∑ β : ι, u β = 0)
    (hCW_or : C_W = 0 ∨ ∀ i : Fin (n (Fin.last (d + 1))),
      ∑ β : ι, u β * σ (preAct σ C_W n θ (x β) i) = 0) :
    (condCovMatrix σ C_W C_b n θ x).mulVec u = 0 := by
  ext α; simp only [Matrix.mulVec, dotProduct, condCovMatrix_apply, Pi.zero_apply]
  have hsplit : ∑ β : ι, ((C_b : ℝ) + C_W / (n (Fin.last (d + 1)) : ℝ) *
      ∑ i, σ (preAct σ C_W n θ (x α) i) * σ (preAct σ C_W n θ (x β) i)) * u β =
      (C_b : ℝ) * ∑ β : ι, u β + C_W / (n (Fin.last (d + 1)) : ℝ) *
        ∑ i, σ (preAct σ C_W n θ (x α) i) * (∑ β : ι, u β * σ (preAct σ C_W n θ (x β) i)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.mul_sum]
    · simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsplit, hCb, zero_add]; rcases hCW_or with rfl | hrows <;> simp [*, mul_zero]

private theorem ae_forall_ker_of_ae_ker {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (M : Ω → Matrix ι ι ℝ)
    (hsingle : ∀ u : ι → ℝ, K.mulVec u = 0 → ∀ᵐ ω ∂ν, (M ω).mulVec u = 0) :
    ∀ᵐ ω ∂ν, ∀ u : ι → ℝ, K.mulVec u = 0 → (M ω).mulVec u = 0 := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker K.toEuclideanLin
  let b := Module.finBasis ℝ W
  have hb_ae : ∀ k : Fin (Module.finrank ℝ W),
      ∀ᵐ ω ∂ν, (M ω).mulVec (b k : EuclideanSpace ℝ ι).ofLp = 0 := fun k ↦ by
    refine hsingle (b k : EuclideanSpace ℝ ι).ofLp ?_; ext α
    have hker : K.toEuclideanLin (b k : EuclideanSpace ℝ ι) = 0 := LinearMap.mem_ker.mp (b k).2
    have hα := congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp α) hker
    change K.mulVec (b k : EuclideanSpace ℝ ι).ofLp α = 0 at hα; simp only [Pi.zero_apply]; exact hα
  filter_upwards [ae_all_iff.mpr hb_ae] with ω hω u hu
  have huW : WithLp.toLp 2 u ∈ W := by
    change K.toEuclideanLin (WithLp.toLp 2 u) = 0; ext α
    simpa [Matrix.toLpLin_apply] using congrFun hu α
  have hvec := congrArg Subtype.val (b.sum_repr ⟨WithLp.toLp 2 u, huW⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul] at hvec
  have hMlin : (M ω).toEuclideanLin (WithLp.toLp 2 u) = 0 := by
    rw [hvec, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [map_smul]
    have hMk : (M ω).toEuclideanLin (b k : EuclideanSpace ℝ ι) = 0 := by
      ext α; simpa [Matrix.toLpLin_apply] using congrFun (hω k) α
    rw [hMk, smul_zero]
  ext α; simpa [Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp α) hMlin

private theorem ae_condCovMatrix_init_n1 {σ : ℝ → ℝ} (μ₁ μDeep : Measure ℝ) (C_W : ℝ)
    (C_b : ℝ≥0) {d n₀ nOut : ℕ} (w : Fin (d + 1) → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (P : Matrix ι ι ℝ → Prop)
    (h : ∀ᵐ θ₁ ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))),
      P (condCovMatrix σ C_W C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x)) :
    ∀ᵐ θ₁ ∂(netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))),
      P (condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x) := by
  let Q : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → Prop := fun n hn0 ↦ ∀ᵐ θ₁ ∂(netMeasure μ₁ μDeep
    C_b n), P (condCovMatrix σ C_W C_b n θ₁ (fun α ↦ WithLp.toLp 2 fun l ↦ x α (l.cast hn0)))
  have hnm := init_fullWidths_succ n₀ nOut w
  change Q (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero])
  rw [show Q (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero]) =
      Q (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _) from by congr 1]
  exact h

private theorem ae_condCovMatrix_mulVec_zero_base {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (n₀ nOut : ℕ) (w : Fin 0 → ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (u : ι → ℝ)
    (hu : (nngpKernelMatrix σ μ₁ C_W C_b n₀ 0 x).mulVec u = 0) :
    ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
      (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec u = 0 := by
  classical
  have := hμ₁.isProbabilityMeasure; let n01 : Fin 2 → ℕ := fun i ↦ if i = 0 then n₀ else 1
  have hidx0 : (0 : ℕ) < n01 (Fin.last 1) := by
    have hne : (Fin.last 1 : Fin 2) ≠ 0 := by decide
    simp only [n01, ite_eq_right hne]; exact Nat.one_pos
  let z₁ : LayerParams n₀ 1 → EuclideanSpace ℝ ι := fun θ ↦
    WithLp.toLp 2 fun α ↦ preAct σ C_W n01 θ (x α) ⟨0, hidx0⟩
  have hz₁_meas : Measurable z₁ := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦
    measurable_preAct_apply hσ.measurable C_W n01 (x α) ⟨0, hidx0⟩)
  let ν := (layerMeasure μ₁ C_b n₀ 1).map z₁
  have hmem_ν : ∀ α : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ σ (z α)) 2 ν := fun α ↦ by
    obtain ⟨_, _, _, hσ_bound⟩ := hσ.exists_nat_poly_bound
    have hnet : layerMeasure μ₁ C_b n₀ 1 = netMeasure μ₁ (gaussianReal 0 1) C_b n01 := by
      rw [netMeasure_zero]; rfl
    refine (memLp_map_measure_iff (hσ.continuous.comp
      (PiLp.continuous_apply 2 _ α)).aestronglyMeasurable hz₁_meas.aemeasurable).mpr ?_
    rw [hnet]; exact memLp_poly_of_memLp_all hσ.measurable hσ_bound (memLp_preAct_apply hσ hμ₁
      isCenteredUnitVarAllMoments_gaussianReal C_W C_b n01 (x α) ⟨0, hidx0⟩) 2
  have hK_eq : nngpKernelMatrix σ μ₁ C_W C_b n₀ 0 x =
      Matrix.of fun α β : ι ↦ (C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν := by
    ext α β; simp only [nngpKernelMatrix_apply, nngpKernel_zero_eq, Matrix.of_apply]; congr 2
    have hint_eq : ∫ z : EuclideanSpace ℝ ι, σ (z α) * σ (z β) ∂ν =
        ∫ θ : LayerParams n₀ 1, σ (z₁ θ α) * σ (z₁ θ β) ∂(layerMeasure μ₁ C_b n₀ 1) :=
      integral_map hz₁_meas.aemeasurable ((hσ.continuous.comp (PiLp.continuous_apply 2 _ α)).mul
        (hσ.continuous.comp (PiLp.continuous_apply 2 _ β))).aestronglyMeasurable
    rw [hint_eq]; rfl
  rw [hK_eq] at hu
  obtain ⟨hCb_zero, hae_ν⟩ := kernel_quad_eq_zero_of_mulVec_eq_zero hCW C_b ν hmem_ν u hu
  rcases eq_or_lt_of_le hCW with rfl | hCW_pos
  · exact .of_forall fun θ ↦ condCovMatrix_mulVec_eq_zero_of_row_sum σ 0 C_b
      (fullWidths n₀ nOut w) θ x u hCb_zero (Or.inl rfl)
  · have hsingle_map : ν = ((Measure.pi fun _ : Fin n₀ ↦ μ₁).prod (gaussianReal 0 C_b)).map
        (fun p : (Fin n₀ → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦ p.2 + Real.sqrt (C_W / (n₀ : ℝ)) *
          ∑ j : Fin n₀, p.1 j * x α j : EuclideanSpace ℝ ι)) := by
      have hfn : z₁ = fun θ : LayerParams n₀ 1 ↦ (WithLp.toLp 2 fun α ↦ θ.2 ⟨0, hidx0⟩ +
          Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 ⟨0, hidx0⟩ j * x α j) := by
        ext θ α; exact preAct_zero_apply σ C_W n01 θ (x α) ⟨0, hidx0⟩
      dsimp only [ν]; rw [hfn]; exact map_layerMeasure_single_row C_W μ₁ C_b ⟨0, hidx0⟩ x
    have hae_row : ∀ i : Fin (fullWidths n₀ nOut w (Fin.last 1)),
        ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
          ∑ α : ι, u α * σ (preAct σ C_W (fullWidths n₀ nOut w) θ (x α) i) = 0 := fun i ↦ by
      let row_i : NetParams (fullWidths n₀ nOut w) → EuclideanSpace ℝ ι :=
        fun θ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W (fullWidths n₀ nOut w) θ (x α) i
      have hrow_meas : Measurable row_i := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval
        fun α ↦ measurable_preAct_apply hσ.measurable C_W (fullWidths n₀ nOut w) (x α) i)
      have hrow_map : (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map row_i =
          ν := by
        rw [hsingle_map, netMeasure_zero, show row_i = (fun θ : LayerParams
            (fullWidths n₀ nOut w 0) (fullWidths n₀ nOut w 1) ↦ (WithLp.toLp 2 fun α ↦ θ.2 i +
            Real.sqrt (C_W / (fullWidths n₀ nOut w 0 : ℝ)) * ∑ j, θ.1 i j * x α j :
              EuclideanSpace ℝ ι)) from funext fun θ ↦ by
          ext α; exact preAct_zero_apply σ C_W _ θ (x α) i]
        exact map_layerMeasure_single_row C_W μ₁ C_b i x
      exact ae_of_ae_map hrow_meas.aemeasurable (hrow_map ▸ hae_ν hCW_pos)
    filter_upwards [ae_all_iff.mpr hae_row] with θ hθ
    exact condCovMatrix_mulVec_eq_zero_of_row_sum σ C_W C_b (fullWidths n₀ nOut w) θ x u
      hCb_zero (Or.inr hθ)

private theorem ae_condCovMatrix_mulVec_zero_step_core (σ : ℝ → ℝ) (C_W : ℝ) (hCW_pos : 0 < C_W)
    (C_b : ℝ≥0) {d n₀ nOut : ℕ} (w : Fin (d + 1) → ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (u : ι → ℝ) (hCb_zero : (C_b : ℝ) * ∑ α : ι, u α = 0)
    (K_prev : Matrix ι ι ℝ) (hK_prev_psd : K_prev.PosSemidef)
    (hrange_zero : ∀ z ∈ LinearMap.range K_prev.toEuclideanLin, ∑ α : ι, u α * σ (z α) = 0)
    (θ₁ : NetParams (Fin.init (fullWidths n₀ nOut w))) (hθ₁ : ∀ v : ι → ℝ, K_prev.mulVec v = 0 →
      (condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x).mulVec v = 0) :
    ∀ᵐ θ₂ ∂(layerMeasure (gaussianReal 0 1) C_b (fullWidths n₀ nOut w (Fin.last (d + 1)).castSucc)
        (fullWidths n₀ nOut w (Fin.last (d + 2)))),
      (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) (θ₁, θ₂) x).mulVec u = 0 := by
  let n := fullWidths n₀ nOut w; let S₁ := condCovMatrix σ C_W C_b (Fin.init n) θ₁ x
  have hS₁_psd : S₁.PosSemidef := condCovMatrix_posSemidef σ hCW_pos.le C_b (Fin.init n) θ₁ x
  have hae_S₁ : ∀ᵐ z ∂(multivariateGaussian 0 S₁), ∑ α : ι, u α * σ (z α) = 0 := by
    filter_upwards [ProbabilityTheory.ae_mem_range_multivariateGaussian hS₁_psd] with z hz
    exact hrange_zero z (range_le_range_of_ker_le hS₁_psd hK_prev_psd hθ₁ hz)
  have hae_row_θ₁ : ∀ i : Fin (n (Fin.last (d + 2))),
      ∀ᵐ θ₂ ∂(layerMeasure (gaussianReal 0 1) C_b
        (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))),
        ∑ α : ι, u α * σ (preAct σ C_W n (θ₁, θ₂) (x α) i) = 0 := fun i ↦ by
    let rowFn : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) →
        EuclideanSpace ℝ ι := fun θ₂ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i
    have hrow_meas : Measurable rowFn := (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun α ↦ by
        let f : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) → ℝ :=
          fun θ₂ ↦ θ₂.2 i + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
            ∑ l, θ₂.1 i l * σ (preAct σ C_W (Fin.init n) θ₁ (x α) l)
        rw [show (fun θ₂ ↦ preAct σ C_W n (θ₁, θ₂) (x α) i) = f from
          funext fun θ₂ ↦ preAct_succ_apply σ C_W n (θ₁, θ₂) (x α) i]
        exact (by fun_prop : Measurable f))
    exact ae_of_ae_map hrow_meas.aemeasurable ((map_layerMeasure_preAct_row_eq_multivariateGaussian
      (σ := σ) C_W hCW_pos.le C_b n x θ₁ i) ▸ hae_S₁)
  filter_upwards [ae_all_iff.mpr hae_row_θ₁] with θ₂ hθ₂
  exact condCovMatrix_mulVec_eq_zero_of_row_sum σ C_W C_b n (θ₁, θ₂) x u hCb_zero (Or.inr hθ₂)

private theorem ae_condCovMatrix_mulVec_zero_step {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (n₀ d nOut : ℕ) (w : Fin (d + 1) → ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (u : ι → ℝ)
    (ih : ∀ (nOut : ℕ) (w : Fin d → ℕ) (v : ι → ℝ),
      (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x).mulVec v = 0 →
      ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
        (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec v = 0)
    (hu : (nngpKernelMatrix σ μ₁ C_W C_b n₀ (d + 1) x).mulVec u = 0) :
    ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
      (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec u = 0 := by
  classical
  have := hμ₁.isProbabilityMeasure; let K_prev := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
  have hK_prev_psd : K_prev.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ d x
  let ν := multivariateGaussian 0 K_prev
  have hmem_ν : ∀ α : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ σ (z α)) 2 ν := fun α ↦
    (memLp_two_iff_integrable_sq
      (hσ.continuous.comp (PiLp.continuous_apply 2 _ α)).aestronglyMeasurable).mpr
      ((integrable_sigma_mul_sigma_multivariateGaussian hσ K_prev α α).congr
        (.of_forall fun z ↦ (sq _).symm))
  have hK_eq : nngpKernelMatrix σ μ₁ C_W C_b n₀ (d + 1) x =
      Matrix.of fun α β : ι ↦ (C_b : ℝ) + C_W * ∫ z, σ (z α) * σ (z β) ∂ν := by
    ext α β; exact nngpKernel_succ_eq_integral_multivariateGaussian hσ hμ₁ hCW C_b n₀ d x α β
  rw [hK_eq] at hu
  obtain ⟨hCb_zero, hae_ν⟩ := kernel_quad_eq_zero_of_mulVec_eq_zero hCW C_b ν hmem_ν u hu
  rcases eq_or_lt_of_le hCW with rfl | hCW_pos
  · exact .of_forall fun θ ↦ condCovMatrix_mulVec_eq_zero_of_row_sum σ 0 C_b
      (fullWidths n₀ nOut w) θ x u hCb_zero (Or.inl rfl)
  · have := hσ.continuous
    have hrange_zero := ae_eq_zero_imp_forall_range_eq_zero_multivariateGaussian hK_prev_psd
      (by fun_prop : Continuous (fun z : EuclideanSpace ℝ ι ↦ ∑ α : ι, u α * σ (z α)))
      (hae_ν hCW_pos)
    let nInit := fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    have hker_init := ae_condCovMatrix_init_n1 (σ := σ) (nOut := nOut) μ₁ (gaussianReal 0 1) C_W
      C_b w x (fun S ↦ ∀ v : ι → ℝ, K_prev.mulVec v = 0 → S.mulVec v = 0)
      (ae_forall_ker_of_ae_ker K_prev (fun θ₁ ↦ condCovMatrix σ C_W C_b nInit θ₁ x)
        fun v hv ↦ ih (w (Fin.last d)) (Fin.init w) v hv)
    let n := fullWidths n₀ nOut w
    have hp_meas : MeasurableSet {p : NetParams (Fin.init n) ×
        LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) |
        (condCovMatrix σ C_W C_b n p x).mulVec u = 0} :=
      measurableSet_eq_fun (measurable_pi_iff.mpr fun α ↦ Finset.measurable_sum _ fun β _ ↦
        ((measurable_pi_apply β).comp ((measurable_pi_apply α).comp
          (measurable_condCovMatrix hσ.measurable C_W C_b n x))).mul measurable_const)
        measurable_const
    rw [netMeasure_succ]; refine (Measure.ae_prod_iff_ae_ae hp_meas).mpr ?_
    filter_upwards [hker_init] with θ₁ hθ₁
    exact ae_condCovMatrix_mulVec_zero_step_core σ C_W hCW_pos C_b w x u hCb_zero K_prev
      hK_prev_psd hrange_zero θ₁ hθ₁

/-- Kernel-inclusion invariant (`ker K_A^{(d+2)} ⊆ ker Σ_A^{(d+2)}` a.s.):
if `(nngpKernelMatrix σ μ₁ C_W C_b n₀ d x).mulVec u = 0`, then for all `w : Fin d → ℕ` and `nOut`,
`(condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec u = 0` almost surely under
`netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)`. -/
theorem ae_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix_mulVec_eq_zero
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ : ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    ∀ (d nOut : ℕ) (w : Fin d → ℕ) (u : ι → ℝ),
      (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x).mulVec u = 0 →
      ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
        (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec u = 0
  | 0, nOut, w, u, hu => ae_condCovMatrix_mulVec_zero_base hσ hμ₁ hCW C_b n₀ nOut w x u hu
  | d + 1, nOut, w, u, hu => ae_condCovMatrix_mulVec_zero_step hσ hμ₁ hCW C_b n₀ d nOut w x u
      (fun nOut' w' v hv ↦ ae_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix_mulVec_eq_zero hσ hμ₁
        hCW C_b n₀ x d nOut' w' v hv) hu

/-- Simultaneous kernel-inclusion invariant (`∀ᵐ θ, ∀ u, ker K ⊆ ker Σ(θ)`). -/
theorem ae_forall_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ : ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (d nOut : ℕ) (w : Fin d → ℕ) :
    ∀ᵐ θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)),
      ∀ u : ι → ℝ, (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x).mulVec u = 0 →
        (condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x).mulVec u = 0 :=
  ae_forall_ker_of_ae_ker (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)
    (fun θ ↦ condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ x)
    (fun u hu ↦ ae_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix_mulVec_eq_zero hσ hμ₁ hCW C_b
      n₀ x d nOut w u hu)

end KernelInclusion

/-! ### 5. Collective observables: infinite-width limit and self-averaging -/

section CollectiveProperties

/-- Deterministic infinite-width limit `\overline{O}_{f;A}^{(d+1)}` of a collective observable
at layer `d + 1` with Gaussian weights in layers `≥ 2`. -/
noncomputable def collectiveLimit (σ : ℝ → ℝ) (μ₁ : Measure ℝ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ : ℕ) :
    ℕ → {ι : Type*} → [Fintype ι] → [DecidableEq ι] → (EuclideanSpace ℝ ι → ℝ) →
      (ι → EuclideanSpace ℝ (Fin n₀)) → ℝ
  | 0, _, _, _, f, x => ∫ θ : LayerParams n₀ 1, f (WithLp.toLp 2 fun α ↦ θ.2 0 +
      Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * x α j) ∂(layerMeasure μ₁ C_b n₀ 1)
  | d + 1, _, _, _, f, x =>
    ∫ z : EuclideanSpace ℝ _, f z ∂multivariateGaussian 0 (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)

theorem collectiveLimit_zero (σ : ℝ → ℝ) (μ₁ : Measure ℝ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    collectiveLimit σ μ₁ C_W C_b n₀ 0 f x =
      ∫ θ : LayerParams n₀ 1, f (WithLp.toLp 2 fun α ↦ θ.2 0 + Real.sqrt (C_W / (n₀ : ℝ)) *
        ∑ j : Fin n₀, θ.1 0 j * x α j) ∂(layerMeasure μ₁ C_b n₀ 1) := rfl

@[simp, grind =]
theorem collectiveLimit_succ (σ : ℝ → ℝ) (μ₁ : Measure ℝ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    collectiveLimit σ μ₁ C_W C_b n₀ (d + 1) f x =
      ∫ z : EuclideanSpace ℝ ι, f z
        ∂multivariateGaussian 0 (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x) := rfl

/-- The collective limit of `z ↦ C_b + C_W * σ(z α) * σ(z β)` at depth `d` equals the NNGP
kernel entry `nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β)`. -/
theorem collectiveLimit_kernelEntry {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    ∀ d : ℕ, collectiveLimit σ μ₁ C_W C_b n₀ d
        (fun z : EuclideanSpace ℝ ι ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)) x =
        nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β)
  | 0 => by
    have := hμ₁.isProbabilityMeasure; let n01 : Fin 2 → ℕ := fun i ↦ if i = 0 then n₀ else 1
    have hidx0 : (0 : ℕ) < n01 (Fin.last 1) := by
      simp only [n01, ite_eq_right (by decide : (Fin.last 1 : Fin 2) ≠ 0)]; exact Nat.one_pos
    have hpre : ∀ (θ : LayerParams n₀ 1) (z : EuclideanSpace ℝ (Fin n₀)),
        preAct σ C_W n01 θ z ⟨0, hidx0⟩ =
          θ.2 0 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * z j :=
      fun θ z ↦ preAct_zero_apply σ C_W n01 θ z ⟨0, hidx0⟩
    have hint : Integrable (fun θ : LayerParams n₀ 1 ↦
        σ (preAct σ C_W n01 θ (x α) ⟨0, hidx0⟩) * σ (preAct σ C_W n01 θ (x β) ⟨0, hidx0⟩))
        (layerMeasure μ₁ C_b n₀ 1) := by
      obtain ⟨_, _, _, hσ_bound⟩ := hσ.exists_nat_poly_bound
      have hmem2 : ∀ γ : ι, MemLp (fun θ : NetParams n01 ↦
          σ (preAct σ C_W n01 θ (x γ) ⟨0, hidx0⟩)) 2 (netMeasure μ₁ (gaussianReal 0 1) C_b n01) :=
        fun γ ↦ memLp_poly_of_memLp_all hσ.measurable hσ_bound (memLp_preAct_apply hσ hμ₁
          isCenteredUnitVarAllMoments_gaussianReal C_W C_b n01 (x γ) ⟨0, hidx0⟩) 2
      rw [show layerMeasure μ₁ C_b n₀ 1 = netMeasure μ₁ (gaussianReal 0 1) C_b n01 from by
        rw [netMeasure_zero]; rfl]
      exact (hmem2 α).integrable_mul (hmem2 β)
    rw [collectiveLimit_zero, nngpKernel_zero_eq, show (fun θ : LayerParams n₀ 1 ↦ (C_b : ℝ) + C_W *
        σ (θ.2 0 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * x α j) *
        σ (θ.2 0 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * x β j)) =
      fun θ : LayerParams n₀ 1 ↦ (C_b : ℝ) + C_W * (σ (preAct σ C_W n01 θ (x α) ⟨0, hidx0⟩) *
        σ (preAct σ C_W n01 θ (x β) ⟨0, hidx0⟩)) from
      funext fun θ ↦ by rw [hpre θ (x α), hpre θ (x β)]; ring,
      integral_add (integrable_const _) (hint.const_mul C_W), integral_const]
    simp only [probReal_univ, one_mul, smul_eq_mul, integral_const_mul]; dsimp only [n01]
    refine congr_arg (fun t ↦ (C_b : ℝ) + C_W * t) (integral_congr_ae (.of_forall fun θ ↦ ?_))
    refine congr_arg₂ (· * ·) (congr_arg σ ?_) (congr_arg σ ?_) <;>
      · have h1 : (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) (Fin.last 1) = 1 :=
          ite_eq_right (by decide : (Fin.last 1 : Fin 2) ≠ 0)
        have hlt : ∀ k : Fin ((fun i : Fin 2 ↦ if i = 0 then n₀ else 1) (Fin.last 1)), k.1 = 0 :=
          fun k ↦ Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt h1)
        apply congr_arg; apply Fin.ext; rw [hlt _, hlt _]
  | d + 1 => by
    rw [collectiveLimit_succ,
      nngpKernel_succ_eq_integral_multivariateGaussian hσ hμ₁ hCW C_b n₀ d x]
    have hint := integrable_sigma_mul_sigma_multivariateGaussian hσ
      (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x) α β
    rw [show (fun z : EuclideanSpace ℝ ι ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)) =
        fun z ↦ (C_b : ℝ) + C_W * (σ (z α) * σ (z β)) from funext fun z ↦ by ring,
      integral_add (integrable_const _) (hint.const_mul C_W), integral_const]
    simp only [probReal_univ, one_mul, smul_eq_mul, integral_const_mul]

private lemma tendsto_sum {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset α) {f : α → β → M} {g : α → M} {b : Filter β}
    (h : ∀ i ∈ s, Tendsto (f i) b (𝓝 (g i))) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) b (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (r : ℕ) : (1 + x) ^ r ≤ 2 ^ r * (1 + x ^ r) := by
  rcases le_total x 1 with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx r]))
  · calc (1 + x) ^ r ≤ (2 * x) ^ r := by gcongr; linarith
      _ = 2 ^ r * x ^ r := mul_pow 2 x r
      _ ≤ 2 ^ r * (1 + x ^ r) := by gcongr; linarith

private theorem abs_cb_add_cw_sigma_mul_le {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {ι : Type*} [Fintype ι] :
    ∃ (C₀ : ℝ) (k₀ : ℕ), 0 ≤ C₀ ∧ ∀ (α β : ι) (z : EuclideanSpace ℝ ι),
      |(C_b : ℝ) + C_W * σ (z α) * σ (z β)| ≤ C₀ * (1 + ‖z‖ ^ k₀) := by
  obtain ⟨Cσ, kσ, hCσ_nn, hσ_bound⟩ := hσ.exists_nat_poly_bound
  refine ⟨(C_b : ℝ) + C_W * Cσ ^ 2 * 4, 2 * kσ, by positivity, fun α β z ↦ ?_⟩
  have hα : |σ (z α)| ≤ Cσ * (1 + ‖z‖ ^ kσ) := (hσ_bound (z α)).trans
    (mul_le_mul_of_nonneg_left (by gcongr; exact PiLp.norm_apply_le z α) hCσ_nn)
  have hβ : |σ (z β)| ≤ Cσ * (1 + ‖z‖ ^ kσ) := (hσ_bound (z β)).trans
    (mul_le_mul_of_nonneg_left (by gcongr; exact PiLp.norm_apply_le z β) hCσ_nn)
  have hsq : (1 + ‖z‖ ^ kσ) ^ 2 ≤ 4 * (1 + ‖z‖ ^ (2 * kσ)) := by
    calc (1 + ‖z‖ ^ kσ) ^ 2 ≤ 2 ^ 2 * (1 + (‖z‖ ^ kσ) ^ 2) :=
          one_add_pow_le (pow_nonneg (norm_nonneg z) kσ) 2
      _ = 4 * (1 + ‖z‖ ^ (2 * kσ)) := by rw [← pow_mul, mul_comm kσ 2]; norm_num
  calc |(C_b : ℝ) + C_W * σ (z α) * σ (z β)| ≤ (C_b : ℝ) + C_W * |σ (z α)| * |σ (z β)| :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg C_b.coe_nonneg, abs_mul, abs_mul,
          abs_of_nonneg hCW])
    _ ≤ (C_b : ℝ) + C_W * (Cσ * (1 + ‖z‖ ^ kσ)) * (Cσ * (1 + ‖z‖ ^ kσ)) := by gcongr
    _ ≤ (C_b : ℝ) + C_W * Cσ ^ 2 * (4 * (1 + ‖z‖ ^ (2 * kσ))) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hCW (sq_nonneg Cσ))]
    _ ≤ ((C_b : ℝ) + C_W * Cσ ^ 2 * 4) * (1 + ‖z‖ ^ (2 * kσ)) := by
        nlinarith [pow_nonneg (norm_nonneg z) (2 * kσ), C_b.coe_nonneg]

/-- Measurability and polynomial growth bound for `z ↦ C_b + C_W * σ (z α) * σ (z β)`. -/
theorem kernelEntry_poly_spec {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {ι : Type*} [Fintype ι] (α β : ι) :
    ∃ (Cg : ℝ) (kg : ℕ),
      Measurable (fun z : EuclideanSpace ℝ ι ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)) ∧
      ∀ z : EuclideanSpace ℝ ι, |(C_b : ℝ) + C_W * σ (z α) * σ (z β)| ≤ Cg * (1 + ‖z‖ ^ kg) := by
  obtain ⟨C₀, k₀, _, hbd⟩ := abs_cb_add_cw_sigma_mul_le hσ hCW C_b (ι := ι)
  exact ⟨C₀, k₀, measurable_const.add ((measurable_const.mul
    (hσ.measurable.comp (PiLp.continuous_apply 2 _ α).measurable)).mul
    (hσ.measurable.comp (PiLp.continuous_apply 2 _ β).measurable)), hbd α β⟩

private theorem tracePow_poly_spec {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {ι : Type*} [Fintype ι] (m : ℕ) :
    let g_tr : EuclideanSpace ℝ ι → ℝ := fun z ↦ (∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2)) ^ m
    ∃ (C_tr : ℝ) (k_tr : ℕ), Measurable g_tr ∧
      ∀ z : EuclideanSpace ℝ ι, |g_tr z| ≤ C_tr * (1 + ‖z‖ ^ k_tr) := by
  obtain ⟨C₀, k₀, _, hbd⟩ := abs_cb_add_cw_sigma_mul_le hσ hCW C_b (ι := ι)
  refine ⟨((Fintype.card ι : ℝ) * C₀) ^ m * 2 ^ m, k₀ * m,
    (Finset.measurable_sum _ fun α _ ↦ measurable_const.add (measurable_const.mul
      ((hσ.measurable.comp (PiLp.continuous_apply 2 _ α).measurable).pow_const 2))).pow_const m,
    fun z ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2) :=
    Finset.sum_nonneg fun α _ ↦ add_nonneg C_b.coe_nonneg (mul_nonneg hCW (sq_nonneg _))
  have hsum_le : ∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2) ≤
      (Fintype.card ι : ℝ) * C₀ * (1 + ‖z‖ ^ k₀) := (Finset.sum_le_sum fun α _ ↦
    (le_abs_self _).trans (by simpa only [sq, mul_assoc] using hbd α α z)).trans_eq
    (by simp [mul_assoc])
  have hpow := one_add_pow_le (pow_nonneg (norm_nonneg z) k₀) m
  rw [← pow_mul] at hpow; rw [abs_of_nonneg (pow_nonneg hsum_nn m)]
  calc (∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2)) ^ m
      ≤ ((Fintype.card ι : ℝ) * C₀ * (1 + ‖z‖ ^ k₀)) ^ m := pow_le_pow_left₀ hsum_nn hsum_le m
    _ ≤ ((Fintype.card ι : ℝ) * C₀) ^ m * (2 ^ m * (1 + ‖z‖ ^ (k₀ * m))) :=
        (mul_pow _ _ m).le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = _ := by ring

private lemma memLp_gRow {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) {μ₁ : Measure ℝ}
    (hμ₁ : IsCenteredUnitVarAllMoments μ₁) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ} (n₀ nOut : ℕ)
    (w : Fin d → ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (i : Fin nOut) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    {C : ℝ} {k : ℕ} (hbd : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    MemLp (fun θ ↦ f (preActOut σ C_W n₀ nOut w x θ i)) 2
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) :=
  memLp_poly_preAct_row hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W C_b
    (fullWidths n₀ nOut w) x _ hf hbd 2

private theorem integrable_one_add_tracePow_netMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 2) → ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0))) (m : ℕ) :
    Integrable (fun θ ↦ 1 + (∑ α : ι, condCovMatrix σ C_W C_b n θ x α α) ^ m)
      (netMeasure μ₁ (gaussianReal 0 1) C_b n) := by
  have := hμ₁.isProbabilityMeasure; by_cases h0 : n (Fin.last (d + 1)) = 0
  · refine (integrable_const (1 + (∑ _α : ι, (C_b : ℝ)) ^ m)).congr (.of_forall fun θ ↦ ?_)
    have heq : ∀ α, (C_b : ℝ) = condCovMatrix σ C_W C_b n θ x α α := fun α ↦ by
      rw [condCovMatrix_apply]; simp [h0]
    simp_rw [← heq]
  · obtain ⟨_, _, hg_meas, hg_bd⟩ := tracePow_poly_spec hσ hCW C_b (ι := ι) m
    have hint_obs := (integrable_const 1).add ((memLp_collectiveObs hσ hμ₁
      isCenteredUnitVarAllMoments_gaussianReal C_W C_b n x hg_meas hg_bd 2).integrable one_le_two)
    refine hint_obs.mono' ((integrable_const 1).aestronglyMeasurable.add ((Finset.measurable_sum _
      fun α _ ↦ (measurable_pi_apply α).comp ((measurable_pi_apply α).comp
        (measurable_condCovMatrix hσ.measurable C_W C_b n x))).pow_const _).aestronglyMeasurable)
      (.of_forall fun θ ↦ ?_)
    have hnn : 0 ≤ 1 + (∑ α : ι, condCovMatrix σ C_W C_b n θ x α α) ^ m := add_nonneg zero_le_one
      (pow_nonneg (Finset.sum_nonneg fun α _ ↦
        (condCovMatrix_posSemidef σ hCW C_b n θ x).diag_nonneg) m)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact add_le_add_right
      (tr_condCovMatrix_pow_le_collectiveObs σ hCW C_b n (Nat.pos_of_ne_zero h0) θ x m) 1

/-- Re-indexing lemma identifying `Fin.init (fullWidths n₀ nOut w)` with
`fullWidths n₀ (w (Fin.last d)) (Fin.init w)` inside measurability, integral, and variance
expressions of `condCovMatrix`. -/
theorem condCovMatrix_netMeasure_init_eq_n1 {σ : ℝ → ℝ} (μ₁ μDeep : Measure ℝ)
    (C_W : ℝ) (C_b : ℝ≥0) {d n₀ nOut : ℕ} (w : Fin (d + 1) → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (G : Matrix ι ι ℝ → ℝ) :
    (AEStronglyMeasurable (fun θ ↦ G (condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w))
        θ x)) (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))) →
      AEStronglyMeasurable (fun θ ↦ G (condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ x))
        (netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))) ∧
    (∫ θ, G (condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ x)
        ∂(netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))) =
      ∫ θ, G (condCovMatrix σ C_W C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ x)
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))) ∧
    (variance (fun θ ↦ G (condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ x))
        (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w))) =
      variance (fun θ ↦ G (condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ x))
        (netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))) := by
  let A : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → Prop := fun n hn0 ↦ AEStronglyMeasurable
    (fun θ ↦ G (condCovMatrix σ C_W C_b n θ (fun α ↦ WithLp.toLp 2 fun l ↦ x α (l.cast hn0))))
    (netMeasure μ₁ μDeep C_b n)
  let I : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → ℝ := fun n hn0 ↦ ∫ θ, G (condCovMatrix σ C_W C_b
    n θ (fun α ↦ WithLp.toLp 2 fun l ↦ x α (l.cast hn0))) ∂(netMeasure μ₁ μDeep C_b n)
  let V : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → ℝ := fun n hn0 ↦ variance (fun θ ↦ G
    (condCovMatrix σ C_W C_b n θ (fun α ↦ WithLp.toLp 2 fun l ↦ x α (l.cast hn0))))
    (netMeasure μ₁ μDeep C_b n)
  have hnm := init_fullWidths_succ n₀ nOut w; refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · change A (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _)
    rw [show A (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _) =
      A (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero]) from by
        congr 1; exact hnm.symm]; exact h
  · change I (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero]) =
      I (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _); congr 1
  · change V (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero]) =
      V (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _); congr 1

/-- Convergence in probability to a constant from convergence of means and vanishing variance. -/
theorem tendsto_inProb_of_tendsto_mean_variance
    {γ : Type*} {F : Filter γ} {Ω : γ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (X : ∀ j, Ω j → ℝ) (hX : ∀ j, MemLp (X j) 2 (P j)) (c : ℝ)
    (hmean : Tendsto (fun j ↦ ∫ ω, X j ω ∂(P j)) F (𝓝 c))
    (hvar : Tendsto (fun j ↦ variance (X j) (P j)) F (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun j ↦ (P j) {ω | ε < |X j ω - c|}) F (𝓝 0) := by
  intro ε hε
  have hsq_lim : Tendsto (fun j ↦ (∫ ω, (X j ω - c) ^ 2 ∂(P j) : ℝ)) F (𝓝 0) := by
    have heq : ∀ j, ∫ ω, (X j ω - c) ^ 2 ∂(P j) =
        variance (X j) (P j) + (∫ ω, X j ω ∂(P j) - c) ^ 2 := fun j ↦ by
      have hX1 := (hX j).integrable one_le_two
      have hX2 : Integrable (fun ω ↦ X j ω ^ 2) (P j) := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hX j).integrable_norm_pow two_ne_zero
      have hsub : Integrable (fun ω ↦ X j ω ^ 2 - 2 * c * X j ω) (P j) :=
        hX2.sub (hX1.const_mul (2 * c))
      rw [variance_eq_sub (hX j), show (fun ω ↦ (X j ω - c) ^ 2) =
          fun ω ↦ (X j ω ^ 2 - 2 * c * X j ω) + c ^ 2 from funext fun ω ↦ by ring,
        integral_add hsub (integrable_const (c ^ 2)), integral_sub hX2 (hX1.const_mul (2 * c)),
        integral_const_mul, integral_const]; simp only [probReal_univ, one_mul, smul_eq_mul]
      have hp : (∫ ω, (X j ^ 2) ω ∂(P j)) = ∫ ω, X j ω ^ 2 ∂(P j) := rfl; rw [hp]; ring
    simp_rw [heq]; simpa using hvar.add ((hmean.sub_const c).pow 2)
  have hreal_lim : Tendsto (fun j ↦ (P j).real {ω | ε < |X j ω - c|}) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hsq_lim.div_const (ε ^ 2))
      (fun _ ↦ ENNReal.toReal_nonneg) fun j ↦ ?_
    have hint_sq : Integrable (fun ω ↦ (X j ω - c) ^ 2) (P j) := by
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
        ((hX j).sub (memLp_const c)).integrable_norm_pow two_ne_zero
    have hcheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (X j ω - c))
      hint_sq (ε ^ 2); rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ hε.le hω.le 2) (sq_pos_of_pos hε).le).trans hcheb
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_lim
  rw [ENNReal.ofReal_zero] at hofReal; refine hofReal.congr' (.of_forall fun j ↦ ?_)
  change ENNReal.ofReal ((P j).real _) = _
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Entrywise convergence in probability implies matrix-level convergence in probability in
`Matrix ι ι ℝ` (finite `ι`). -/
theorem matrix_inProb_of_entries {γ : Type*} {F : Filter γ} {Ω : γ → Type*}
    [∀ w, MeasurableSpace (Ω w)] (P : ∀ w, Measure (Ω w)) {ι : Type*} [Fintype ι]
    (S : ∀ w, Ω w → Matrix ι ι ℝ) (K : Matrix ι ι ℝ)
    (hentry : ∀ (α β : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun w ↦ P w {ω | ε < |S w ω α β - K α β|}) F (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun w ↦ P w {ω | ε < dist (fun α β ↦ S w ω α β) (fun α β ↦ K α β)})
      F (𝓝 0) := by
  intro ε hε; rcases isEmpty_or_nonempty ι with hι | hι
  · have heq0 : ∀ w ω, (fun α β ↦ S w ω α β) = (fun α β ↦ K α β) :=
      fun _ _ ↦ by ext α β; exact isEmptyElim α
    simp_rw [heq0, dist_self, not_lt.mpr hε.le, Set.ofPred_false, measure_empty, tendsto_const_nhds]
  · have hsub : ∀ w ω, ε < dist (fun α β ↦ S w ω α β) (fun α β ↦ K α β) →
        ω ∈ ⋃ p : ι × ι, {ω | ε / 2 < |S w ω p.1 p.2 - K p.1 p.2|} := fun w ω hω ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; by_contra hnot; push Not at hnot
      have hlt : dist (fun α β ↦ S w ω α β) (fun α β ↦ K α β) < ε := by
        rw [dist_pi_lt_iff hε]; intro α; rw [dist_pi_lt_iff hε]; intro β; rw [Real.dist_eq]
        exact (hnot (α, β)).trans_lt (half_lt_self hε)
      exact not_lt_of_ge hlt.le hω
    have hsum := tendsto_sum (Finset.univ : Finset (ι × ι)) fun p _ ↦
      hentry p.1 p.2 (ε / 2) (half_pos hε); simp only [Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun w ↦ (measure_mono fun ω h ↦ hsub w ω h).trans (measure_iUnion_fintype_le _ _)

private theorem variance_avg_le_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nOut : ℕ} (hnOut : 0 < nOut) (Y : Fin nOut → Ω → ℝ)
    (hY : ∀ i, MemLp (Y i) 2 P) {m D C : ℝ} (hD : ∀ i, ∫ ω, (Y i ω - m) ^ 2 ∂P ≤ D)
    (hC : ∀ {i j : Fin nOut}, i ≠ j → ∫ ω, (Y i ω - m) * (Y j ω - m) ∂P = C)
    (hC_nn : 0 ≤ C) (hm : ∫ ω, (nOut : ℝ)⁻¹ * ∑ i, Y i ω ∂P = m) :
    variance (fun ω ↦ (nOut : ℝ)⁻¹ * ∑ i, Y i ω) P ≤ (nOut : ℝ)⁻¹ * D + C := by
  have hL2 : MemLp (fun ω ↦ (nOut : ℝ)⁻¹ * ∑ i, Y i ω) 2 P :=
    (memLp_finsetSum _ fun i _ ↦ hY i).const_mul _
  have hexp : ∀ ω, ((nOut : ℝ)⁻¹ * ∑ i : Fin nOut, Y i ω - m) ^ 2 =
      (nOut : ℝ)⁻¹ ^ 2 * ∑ i : Fin nOut, ∑ j : Fin nOut, (Y i ω - m) * (Y j ω - m) := fun ω ↦ by
    have hs : (nOut : ℝ)⁻¹ * ∑ i : Fin nOut, (Y i ω - m) =
        (nOut : ℝ)⁻¹ * ∑ i : Fin nOut, Y i ω - m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnOut.ne'),
        one_mul]
    rw [← hs, mul_pow, pow_two (∑ i : Fin nOut, (Y i ω - m)), Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hpair : ∀ i j : Fin nOut, Integrable (fun ω ↦ (Y i ω - m) * (Y j ω - m)) P :=
    fun i j ↦ ((hY i).sub (memLp_const m)).integrable_mul ((hY j).sub (memLp_const m))
  rw [variance_eq_integral hL2.aemeasurable, hm]; simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair i j]
  have hrow : ∀ i : Fin nOut,
      ∫ ω, ∑ j : Fin nOut, (Y i ω - m) * (Y j ω - m) ∂P ≤ D + (nOut : ℝ) * C := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hpair i j]
    calc ∑ j : Fin nOut, ∫ ω, (Y i ω - m) * (Y j ω - m) ∂P
        ≤ ∑ j : Fin nOut, ((if i = j then D else 0) + C) := Finset.sum_le_sum fun j _ ↦ by
            split_ifs with hij
            · subst hij; simpa only [sq] using (hD i).trans (le_add_of_nonneg_right hC_nn)
            · simpa using (hC hij).le
      _ = D + (nOut : ℝ) * C := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
  have hsum := (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring :
    ∑ _i : Fin nOut, (D + (nOut : ℝ) * C) = (nOut : ℝ) * D + (nOut : ℝ) ^ 2 * C)
  calc (nOut : ℝ)⁻¹ ^ 2 * ∑ i : Fin nOut, ∫ ω, ∑ j : Fin nOut, (Y i ω - m) * (Y j ω - m) ∂P
      ≤ (nOut : ℝ)⁻¹ ^ 2 * ((nOut : ℝ) * D + (nOut : ℝ) ^ 2 * C) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (nOut : ℝ)⁻¹ * D + C := by field_simp [Nat.cast_ne_zero.mpr hnOut.ne']

private theorem indepFun_layerMeasure_rows {m₀ k₀ : ℕ} (μW : Measure ℝ) (C_b : ℝ≥0)
    [IsProbabilityMeasure μW] {nOut : ℕ} (hk : nOut = k₀)
    (g : ((Fin m₀ → ℝ) × ℝ) → ℝ) (hg : Measurable g) :
    Pairwise fun i j : Fin nOut ↦
      IndepFun (fun θ : LayerParams m₀ k₀ ↦ g (θ.1 (i.cast hk), θ.2 (i.cast hk)))
        (fun θ ↦ g (θ.1 (j.cast hk), θ.2 (j.cast hk))) (layerMeasure μW C_b m₀ k₀) := by
  intro i j hij; let e := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m₀ → ℝ) ℝ (Fin k₀)).symm
  have hmp : MeasurePreserving e (layerMeasure μW C_b m₀ k₀)
      (Measure.pi fun _ : Fin k₀ ↦ (Measure.pi fun _ : Fin m₀ ↦ μW).prod (gaussianReal 0 C_b)) := by
    rw [layerMeasure_def]; exact (measurePreserving_arrowProdEquivProdArrow _ ℝ (Fin k₀) _ _).symm
  let castK : Fin nOut ↪ Fin k₀ := (finCongr hk).toEmbedding
  have hpi := ((iIndepFun_pi (X := fun _ (p : (Fin m₀ → ℝ) × ℝ) ↦ p)
    (μ := fun _ ↦ (Measure.pi fun _ : Fin m₀ ↦ μW).prod (gaussianReal 0 C_b))
    fun _ ↦ aemeasurable_id).indepFun (castK.injective.ne hij)).comp hg hg
  refine indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop) |>.mpr ?_
  have hm1 : Measurable (fun p : Fin k₀ → (Fin m₀ → ℝ) × ℝ ↦ g (p (i.cast hk))) :=
    hg.comp (measurable_pi_apply _)
  have hm2 : Measurable (fun p : Fin k₀ → (Fin m₀ → ℝ) × ℝ ↦ g (p (j.cast hk))) :=
    hg.comp (measurable_pi_apply _)
  rw [show (fun θ : LayerParams m₀ k₀ ↦ (g (θ.1 (i.cast hk), θ.2 (i.cast hk)),
        g (θ.1 (j.cast hk), θ.2 (j.cast hk)))) =
      (fun p : Fin k₀ → (Fin m₀ → ℝ) × ℝ ↦ (g (p (i.cast hk)), g (p (j.cast hk)))) ∘ e from rfl,
    show (fun θ : LayerParams m₀ k₀ ↦ g (θ.1 (i.cast hk), θ.2 (i.cast hk))) =
      (fun p : Fin k₀ → (Fin m₀ → ℝ) × ℝ ↦ g (p (i.cast hk))) ∘ e from rfl,
    show (fun θ : LayerParams m₀ k₀ ↦ g (θ.1 (j.cast hk), θ.2 (j.cast hk))) =
      (fun p : Fin k₀ → (Fin m₀ → ℝ) × ℝ ↦ g (p (j.cast hk))) ∘ e from rfl,
    ← Measure.map_map (hm1.prodMk hm2) hmp.measurable, ← Measure.map_map hm1 hmp.measurable,
    ← Measure.map_map hm2 hmp.measurable, hmp.map_eq]
  exact hpi.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable

private theorem measurePreserving_layerMeasure_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (μ : Measure ℝ) (C_b : ℝ≥0) :
    MeasurePreserving (fun θ : LayerParams a b ↦
        (fun i j ↦ θ.1 (i.cast hb.symm) (j.cast ha.symm), fun i ↦ θ.2 (i.cast hb.symm)))
      (layerMeasure μ C_b a b) (layerMeasure μ C_b a' b') := by
  subst ha; subst hb; exact MeasurePreserving.id _

private theorem integral_collectiveObs_zero_eq {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) (C_W : ℝ) (C_b : ℝ≥0)
    (n₀ nOut : ℕ) (hnOut : 0 < nOut) (w : Fin 0 → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    ∫ θ, collectiveObs σ C_W (fullWidths n₀ nOut w) f x θ
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) =
      collectiveLimit σ μ₁ C_W C_b n₀ 0 f x := by
  have := hμ₁.isProbabilityMeasure
  rw [integral_collectiveObs_eq_row hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W C_b
    (fullWidths n₀ nOut w) (by rw [fullWidths_last]; exact hnOut) x hf_meas hf_bound]
  have hid_row := map_preActOut_row_eq_width_one hσ.measurable C_W μ₁
    (gaussianReal 0 1) C_b n₀ nOut hnOut w x
  have hmeas_l : Measurable (fun θ : NetParams (fullWidths n₀ nOut w) ↦
      preActOut σ C_W n₀ nOut w x θ ⟨0, hnOut⟩) :=
    (measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ nOut w x)) ⟨0, hnOut⟩
  change ∫ θ, f (preActOut σ C_W n₀ nOut w x θ ⟨0, hnOut⟩) ∂_ = _
  rw [← integral_map hmeas_l.aemeasurable hf_meas.aestronglyMeasurable, hid_row]
  let π_cast : LayerParams (fullWidths n₀ 1 w 0) (fullWidths n₀ 1 w (Fin.last 1)) →
      LayerParams n₀ 1 := fun θ ↦ (fun i j ↦ θ.1 (i.cast (fullWidths_last n₀ 1 w).symm)
    (j.cast (fullWidths_zero n₀ 1 w).symm), fun i ↦ θ.2 (i.cast (fullWidths_last n₀ 1 w).symm))
  have hmp_lay := measurePreserving_layerMeasure_cast (fullWidths_zero n₀ 1 w)
    (fullWidths_last n₀ 1 w) μ₁ C_b
  let F : LayerParams n₀ 1 → EuclideanSpace ℝ ι := fun θ ↦ WithLp.toLp 2 fun α ↦ θ.2 0 +
    Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, θ.1 0 j * x α j
  have hF_meas : Measurable F := by dsimp only [F]; fun_prop
  have hmap_eq : (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ 1 w)).map
      (fun θ ↦ preActOut σ C_W n₀ 1 w x θ (0 : Fin 1)) = (layerMeasure μ₁ C_b n₀ 1).map F := by
    rw [netMeasure_zero]; change (layerMeasure μ₁ C_b (fullWidths n₀ 1 w 0)
      (fullWidths n₀ 1 w (Fin.last 1))).map (F ∘ π_cast) = (layerMeasure μ₁ C_b n₀ 1).map F
    rw [← Measure.map_map hF_meas hmp_lay.measurable, hmp_lay.map_eq]
  rw [hmap_eq, integral_map hF_meas.aemeasurable hf_meas.aestronglyMeasurable, collectiveLimit_zero]

private theorem preActOut_succ_cond_props {σ : ℝ → ℝ} (hσ : Measurable σ)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (C_W : ℝ) (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {d : ℕ} (n₀ nOut : ℕ) (hnOut : 0 < nOut) (w : Fin (d + 1) → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k))
    (hf_L2 : ∀ i : Fin nOut, MemLp (fun θ ↦ f (preActOut σ C_W n₀ nOut w x θ i)) 2
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w))) :
    let n := fullWidths n₀ nOut w
    let P := netMeasure μ₁ (gaussianReal 0 1) C_b n
    let P_init := netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init n)
    let Φ : NetParams (Fin.init n) → ℝ :=
      fun θ₁ ↦ ∫ z, f z ∂multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x)
    (∫ θ, ((nOut : ℝ)⁻¹ * ∑ i : Fin nOut, f (preActOut σ C_W n₀ nOut w x θ i)) ∂P =
      ∫ θ₁, Φ θ₁ ∂P_init) ∧
    (∫ θ, f (preActOut σ C_W n₀ nOut w x θ ⟨0, hnOut⟩) ∂P = ∫ θ₁, Φ θ₁ ∂P_init) ∧
    (AEStronglyMeasurable Φ P_init) ∧
    (variance (fun θ ↦ (nOut : ℝ)⁻¹ * ∑ i : Fin nOut, f (preActOut σ C_W n₀ nOut w x θ i)) P ≤
      (nOut : ℝ)⁻¹ * (∫ θ, f (preActOut σ C_W n₀ nOut w x θ ⟨0, hnOut⟩) ^ 2 ∂P) +
        variance Φ P_init) := by
  classical
  intro n P P_init Φ
  let P_last := layerMeasure (gaussianReal 0 1) C_b (n (Fin.last (d + 1)).castSucc)
    (n (Fin.last (d + 2)))
  have hP_eq : P = P_init.prod P_last := by dsimp only [P, P_init, P_last]; rw [netMeasure_succ]
  let Y : Fin nOut → NetParams n → ℝ := fun i θ ↦ f (preActOut σ C_W n₀ nOut w x θ i)
  have hrow_int : Integrable (Y ⟨0, hnOut⟩) (P_init.prod P_last) := by
    rw [← hP_eq]; exact (hf_L2 ⟨0, hnOut⟩).integrable one_le_two
  have hrow_slice : ∀ (i : Fin nOut) (θ₁ : NetParams (Fin.init n)),
      let rowi : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) →
          EuclideanSpace ℝ ι := fun θ₂ ↦ WithLp.toLp 2 fun α ↦
        preAct σ C_W n (θ₁, θ₂) (x α) (i.cast (fullWidths_last n₀ nOut w).symm)
      Measurable rowi ∧ (P_last.map rowi =
        multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x)) ∧
      (Φ θ₁ = ∫ θ₂, Y i (θ₁, θ₂) ∂P_last) := fun i θ₁ ↦ by
    let idx := i.cast (fullWidths_last n₀ nOut w).symm
    let rowi : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) →
        EuclideanSpace ℝ ι := fun θ₂ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) idx
    have hrowi_meas : Measurable rowi := (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun α ↦ by
        let g : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) → ℝ :=
          fun θ₂ ↦ θ₂.2 idx + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
            ∑ l, θ₂.1 idx l * σ (preAct σ C_W (Fin.init n) θ₁ (x α) l)
        rw [show (fun θ₂ ↦ preAct σ C_W n (θ₁, θ₂) (x α) idx) = g from
          funext fun θ₂ ↦ preAct_succ_apply σ C_W n (θ₁, θ₂) (x α) idx]
        exact (by fun_prop : Measurable g))
    have hlaw := map_layerMeasure_preAct_row_eq_multivariateGaussian (σ := σ) C_W hCW C_b n x θ₁ idx
    refine ⟨hrowi_meas, hlaw, ?_⟩; dsimp only [Φ, Y]
    rw [← hlaw, integral_map hrowi_meas.aemeasurable hf_meas.aestronglyMeasurable]; rfl
  have hm_eq : ∫ θ, Y ⟨0, hnOut⟩ θ ∂P = ∫ θ₁, Φ θ₁ ∂P_init := by
    simp_rw [fun θ₁ ↦ (hrow_slice ⟨0, hnOut⟩ θ₁).2.2]; rw [hP_eq]; exact integral_prod _ hrow_int
  have hY_mean : ∀ i : Fin nOut, ∫ θ, Y i θ ∂P = ∫ θ₁, Φ θ₁ ∂P_init := fun i ↦
    (((identDistrib_preAct_row hσ C_W μ₁ (gaussianReal 0 1) C_b n x
      (i.cast (fullWidths_last n₀ nOut w).symm) ((⟨0, hnOut⟩ : Fin nOut).cast
        (fullWidths_last n₀ nOut w).symm)).comp hf_meas).integral_eq).trans hm_eq
  have hO_mean : ∫ θ, (nOut : ℝ)⁻¹ * ∑ i : Fin nOut, Y i θ ∂P = ∫ θ₁, Φ θ₁ ∂P_init := by
    have hsum_eq : ∑ i : Fin nOut, ∫ θ, Y i θ ∂P = (nOut : ℝ) * ∫ θ₁, Φ θ₁ ∂P_init := by
      calc ∑ i : Fin nOut, ∫ θ, Y i θ ∂P =
            ∑ _i : Fin nOut, ∫ θ₁, Φ θ₁ ∂P_init := Finset.sum_congr rfl fun i _ ↦ hY_mean i
        _ = (nOut : ℝ) * ∫ θ₁, Φ θ₁ ∂P_init := by simp [nsmul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf_L2 i).integrable one_le_two, hsum_eq]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hnOut.ne') _
  have hΦ_aem : AEStronglyMeasurable Φ P_init := by
    rw [show Φ = fun θ₁ ↦ ∫ θ₂, Y ⟨0, hnOut⟩ (θ₁, θ₂) ∂P_last from
      funext fun θ₁ ↦ (hrow_slice ⟨0, hnOut⟩ θ₁).2.2]
    exact hrow_int.aestronglyMeasurable.integral_prod_right'
  refine ⟨hO_mean, hm_eq, hΦ_aem, ?_⟩; let m : ℝ := ∫ θ₁, Φ θ₁ ∂P_init
  have hD : ∀ i : Fin nOut, ∫ θ, (Y i θ - m) ^ 2 ∂P ≤ ∫ θ, Y ⟨0, hnOut⟩ θ ^ 2 ∂P := fun i ↦ by
    have hvar_0 : variance (Y i) P = variance (Y ⟨0, hnOut⟩) P :=
      ((identDistrib_preAct_row hσ C_W μ₁ (gaussianReal 0 1) C_b n x
        (i.cast (fullWidths_last n₀ nOut w).symm)
        ((⟨0, hnOut⟩ : Fin nOut).cast (fullWidths_last n₀ nOut w).symm)).comp hf_meas).variance_eq
    rw [show m = ∫ θ, Y i θ ∂P from (hY_mean i).symm,
      ← variance_eq_integral (hf_L2 i).aemeasurable, hvar_0, variance_eq_sub (hf_L2 ⟨0, hnOut⟩)]
    exact sub_le_self _ (sq_nonneg _)
  have hC_off : ∀ {i j : Fin nOut}, i ≠ j →
      ∫ θ, (Y i θ - m) * (Y j θ - m) ∂P = variance Φ P_init := fun {i j} hij ↦ by
    have hpair_int : Integrable (fun p : NetParams (Fin.init n) × LayerParams
        (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) ↦ (Y i p - m) * (Y j p - m))
        (P_init.prod P_last) := by
      rw [← hP_eq]; exact ((hf_L2 i).sub (memLp_const m)).integrable_mul
        ((hf_L2 j).sub (memLp_const m))
    rw [variance_eq_integral hΦ_aem.aemeasurable]
    have hlhs : ∫ θ, (Y i θ - m) * (Y j θ - m) ∂P =
        ∫ p : NetParams (Fin.init n) × LayerParams (n (Fin.last (d + 1)).castSucc)
          (n (Fin.last (d + 2))), (Y i p - m) * (Y j p - m) ∂(P_init.prod P_last) := by
      rw [hP_eq]; rfl
    rw [hlhs, integral_prod _ hpair_int]; refine integral_congr_ae (.of_forall fun θ₁ ↦ ?_); dsimp
    let m₀ := n (Fin.last (d + 1)).castSucc
    let rowG : ((Fin m₀ → ℝ) × ℝ) → ℝ := fun p ↦ f (WithLp.toLp 2 fun α ↦ p.2 +
      Real.sqrt (C_W / (m₀ : ℝ)) *
        ∑ l : Fin m₀, p.1 l * σ (preAct σ C_W (Fin.init n) θ₁ (x α) l)) - m
    have hind_last : IndepFun (fun θ₂ ↦ Y i (θ₁, θ₂) - m) (fun θ₂ ↦ Y j (θ₁, θ₂) - m) P_last := by
      have h := indepFun_layerMeasure_rows (gaussianReal 0 1) C_b (fullWidths_last n₀ nOut w).symm
        rowG (by dsimp only [rowG]; fun_prop) hij
      have hrew : ∀ r : Fin nOut, (fun θ₂ ↦ Y r (θ₁, θ₂) - m) = fun θ₂ ↦
          rowG (θ₂.1 (r.cast (fullWidths_last n₀ nOut w).symm),
            θ₂.2 (r.cast (fullWidths_last n₀ nOut w).symm)) := fun r ↦ funext fun θ₂ ↦ by
        dsimp only [Y, rowG]; congr 2
      rw [hrew i, hrew j]; exact h
    have hslice_sub : ∀ r : Fin nOut, Integrable (fun θ₂ ↦ Y r (θ₁, θ₂) - m) P_last ∧
        (∫ θ₂, (Y r (θ₁, θ₂) - m) ∂P_last = Φ θ₁ - m) := fun r ↦ by
      obtain ⟨hrm, hlaw, hΦr⟩ := hrow_slice r θ₁
      have hint_r : Integrable (fun θ₂ ↦ Y r (θ₁, θ₂)) P_last := by
        have hint_g := integrable_of_polyBound_multivariateGaussian
          (m := (0 : EuclideanSpace ℝ ι)) (S := condCovMatrix σ C_W C_b (Fin.init n) θ₁ x)
          hf_meas.aestronglyMeasurable hf_bound; rw [← hlaw] at hint_g
        exact (integrable_map_measure hf_meas.aestronglyMeasurable hrm.aemeasurable).mp hint_g
      refine ⟨hint_r.sub (integrable_const m), ?_⟩
      rw [integral_sub hint_r (integrable_const m), integral_const, probReal_univ, one_smul, ← hΦr]
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_last (hslice_sub i).1.aestronglyMeasurable
      (hslice_sub j).1.aestronglyMeasurable, (hslice_sub i).2, (hslice_sub j).2, sq]
  exact variance_avg_le_of_pair hnOut Y hf_L2 hD hC_off (variance_nonneg Φ P_init) hO_mean

private theorem collectiveObs_tendsto_zero {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) {C_W : ℝ} (C_b : ℝ≥0) (n₀ : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    (∀ nOut : ℕ, 0 < nOut → Tendsto (fun w : Fin 0 → ℕ ↦
      ∫ θ, collectiveObs σ C_W (fullWidths n₀ nOut w) f x θ
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)))
        (widthsFilter 0) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ 0 f x))) ∧
    Tendsto (fun p : (Fin 0 → ℕ) × ℕ ↦ ∫ θ, collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x θ
      ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
      ((widthsFilter 0) ×ˢ atTop) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ 0 f x)) ∧
    Tendsto (fun p : (Fin 0 → ℕ) × ℕ ↦ variance (collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x)
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
      ((widthsFilter 0) ×ˢ atTop) (𝓝 0) := by
  classical
  have := hμ₁.isProbabilityMeasure
  have hmean_eq : ∀ (nOut : ℕ) (hnOut : 0 < nOut) (w : Fin 0 → ℕ),
      ∫ θ, collectiveObs σ C_W (fullWidths n₀ nOut w) f x θ
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) =
        collectiveLimit σ μ₁ C_W C_b n₀ 0 f x := fun nOut hnOut w ↦
    integral_collectiveObs_zero_eq hσ hμ₁ C_W C_b n₀ nOut hnOut w x hf_meas hf_bound
  refine ⟨fun nOut hnOut ↦ tendsto_const_nhds.congr (fun w ↦ (hmean_eq nOut hnOut w).symm),
    tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [tendsto_snd.eventually (eventually_gt_atTop 0)] with p hp
    exact (hmean_eq p.2 hp p.1).symm
  let w0 : Fin 0 → ℕ := Fin.elim0
  let V0 := variance (fun θ ↦ f (preActOut σ C_W n₀ 1 w0 x θ 0))
    (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ 1 w0))
  have hvar_lim : Tendsto (fun p : (Fin 0 → ℕ) × ℕ ↦ (p.2 : ℝ)⁻¹ * V0)
      ((widthsFilter 0) ×ˢ atTop) (𝓝 0) := by
    simpa using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp tendsto_snd).mul_const V0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_lim
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
  filter_upwards [tendsto_snd.eventually (eventually_gt_atTop 0)] with p hp
  rw [Subsingleton.elim p.1 w0]
  let P := netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 w0)
  let Y : Fin p.2 → NetParams (fullWidths n₀ p.2 w0) → ℝ :=
    fun i θ ↦ f (preActOut σ C_W n₀ p.2 w0 x θ i)
  have hf_L2 : ∀ i, MemLp (Y i) 2 P :=
    fun i ↦ memLp_gRow hσ hμ₁ C_W C_b n₀ p.2 w0 x i hf_meas hf_bound
  let m := ∫ θ, Y ⟨0, hp⟩ θ ∂P
  have hY_mean : ∀ i, ∫ θ, Y i θ ∂P = m := fun i ↦
    ((identDistrib_preAct_row hσ.measurable C_W μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 w0) x
      (i.cast (fullWidths_last n₀ p.2 w0).symm)
      ((⟨0, hp⟩ : Fin p.2).cast (fullWidths_last n₀ p.2 w0).symm)).comp hf_meas).integral_eq
  have hY_var0 : variance (Y ⟨0, hp⟩) P = V0 := (IdentDistrib.comp
    ⟨((measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ p.2 w0 x))
        ⟨0, hp⟩).aemeasurable,
      ((measurable_pi_iff.mp (measurable_preActOut hσ.measurable C_W n₀ 1 w0 x))
        (0 : Fin 1)).aemeasurable,
      map_preActOut_row_eq_width_one hσ.measurable C_W μ₁ (gaussianReal 0 1) C_b n₀ p.2 hp w0 x⟩
    hf_meas).variance_eq
  have hD : ∀ i, ∫ θ, (Y i θ - m) ^ 2 ∂P ≤ V0 := fun i ↦ by
    have hvar_i : variance (Y i) P = variance (Y ⟨0, hp⟩) P :=
      ((identDistrib_preAct_row hσ.measurable C_W μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 w0) x
        (i.cast (fullWidths_last n₀ p.2 w0).symm)
        ((⟨0, hp⟩ : Fin p.2).cast (fullWidths_last n₀ p.2 w0).symm)).comp hf_meas).variance_eq
    rw [show m = ∫ θ, Y i θ ∂P from (hY_mean i).symm, ← variance_eq_integral (hf_L2 i).aemeasurable,
      hvar_i, hY_var0]
  have hC_off : ∀ {i j : Fin p.2}, i ≠ j → ∫ θ, (Y i θ - m) * (Y j θ - m) ∂P = 0 :=
    fun {i j} hij ↦ by
    let m₀ := fullWidths n₀ p.2 w0 0
    let rowG : ((Fin m₀ → ℝ) × ℝ) → ℝ := fun q ↦ f (WithLp.toLp 2 fun α ↦ q.2 +
      Real.sqrt (C_W / (m₀ : ℝ)) * ∑ l : Fin m₀, q.1 l * x α l) - m
    have hind : IndepFun (fun θ ↦ Y i θ - m) (fun θ ↦ Y j θ - m) P := by
      dsimp only [P]; rw [netMeasure_zero]
      have h := indepFun_layerMeasure_rows μ₁ C_b (fullWidths_last n₀ p.2 w0).symm rowG
        (by dsimp only [rowG]; fun_prop) hij
      have hrew : ∀ r : Fin p.2, (fun θ ↦ Y r θ - m) = fun θ ↦
          rowG (θ.1 (r.cast (fullWidths_last n₀ p.2 w0).symm),
            θ.2 (r.cast (fullWidths_last n₀ p.2 w0).symm)) := fun r ↦ funext fun θ ↦ by
        simp only [Y]; congr 2
      rw [hrew i, hrew j]; exact h
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      ((hf_L2 i).sub (memLp_const m)).aestronglyMeasurable
      ((hf_L2 j).sub (memLp_const m)).aestronglyMeasurable, show ∫ θ, (Y i θ - m) ∂P = 0 from by
        rw [integral_sub ((hf_L2 i).integrable one_le_two) (integrable_const m), hY_mean,
          integral_const]; simp, zero_mul]
  have hm_avg : ∫ θ, (p.2 : ℝ)⁻¹ * ∑ i, Y i θ ∂P = m := by
    have hsum_eq : ∑ i : Fin p.2, ∫ θ, Y i θ ∂P = (p.2 : ℝ) * m := by
      calc ∑ i : Fin p.2, ∫ θ, Y i θ ∂P =
            ∑ _i : Fin p.2, m := Finset.sum_congr rfl fun i _ ↦ hY_mean i
        _ = (p.2 : ℝ) * m := by simp [nsmul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf_L2 i).integrable one_le_two, hsum_eq]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne') m
  simpa only [show collectiveObs σ C_W (fullWidths n₀ p.2 w0) f x =
      fun θ ↦ (p.2 : ℝ)⁻¹ * ∑ i, Y i θ from funext fun θ ↦ by
    simp [collectiveObs_fullWidths_eq_preActOut, Y], add_zero] using
    variance_avg_le_of_pair hp Y hf_L2 hD hC_off le_rfl hm_avg

private theorem phi_conv_of_inProb_trace {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (hS_inProb : ∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))
        {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b
          (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ d x α β)}) (widthsFilter (d + 1)) (𝓝 0))
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g)
    {Cg : ℝ} {kg : ℕ} (hg_bd : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ kg))
    (htr_kg : ∃ M : ℝ, ∀ᶠ w in widthsFilter (d + 1),
      ∫ θ₁, (1 + (∑ α : ι, condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α α) ^ (4 * kg))
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) ≤ M) :
    let nInit := fun w : Fin (d + 1) → ℕ ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    let P_init := fun w : Fin (d + 1) → ℕ ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)
    let Φg := fun (w : Fin (d + 1) → ℕ) (θ₁ : NetParams (nInit w)) ↦
      ∫ z, g z ∂multivariateGaussian 0 (condCovMatrix σ C_W C_b (nInit w) θ₁ x)
    let cg : ℝ := ∫ z, g z ∂multivariateGaussian 0 (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)
    Tendsto (fun w ↦ ∫ θ₁, Φg w θ₁ ∂(P_init w)) (widthsFilter (d + 1)) (𝓝 cg) ∧
    Tendsto (fun w ↦ variance (Φg w) (P_init w)) (widthsFilter (d + 1)) (𝓝 0) := by
  classical
  have := hμ₁.isProbabilityMeasure; intro nInit P_init Φg cg; obtain ⟨Mg, hMg⟩ := htr_kg
  let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
  have hK_psd : K.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ d x
  have hCg : 0 ≤ Cg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg_bd 0)) (by positivity)
  let Φ_fn : (ι → ι → ℝ) → ℝ := fun M ↦ ∫ z, g z ∂multivariateGaussian 0 (Matrix.of M)
  have hΦ_cont : ContinuousWithinAt Φ_fn {M | (Matrix.of M).PosSemidef ∧
      ∀ u, K.mulVec u = 0 → (Matrix.of M).mulVec u = 0} (fun α β ↦ K α β) :=
    (continuousWithinAt_integral_multivariateGaussian_ker_le hK_psd hg_meas hg_bd).comp
      continuous_id.continuousWithinAt (fun _ h ↦ h)
  have hΦ_prob : ∀ ε > 0, Tendsto (fun w ↦ (P_init w) {θ₁ | ε < |Φg w θ₁ - cg|})
      (widthsFilter (d + 1)) (𝓝 0) := by
    refine tendsto_prob_comp_of_continuousWithinAt (y₀ := fun α β ↦ K α β) (g := Φ_fn)
      (.of_forall fun w ↦ ?_) hS_inProb hΦ_cont
    filter_upwards [ae_forall_condCovMatrix_mulVec_eq_zero_of_nngpKernelMatrix hσ hμ₁ hCW C_b
      n₀ x d (w (Fin.last d)) (Fin.init w)] with θ₁ hθ₁
    exact ⟨condCovMatrix_posSemidef σ hCW C_b (nInit w) θ₁ x, hθ₁⟩
  let A := Cg * (1 + ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ kg ∂stdGaussian (EuclideanSpace ℝ ι))
  have hpt4 : ∀ w θ₁, |Φg w θ₁| ^ 4 ≤ (16 * A ^ 4) *
      (1 + (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^ (4 * kg)) := fun w θ₁ ↦ by
    have hS := condCovMatrix_posSemidef σ hCW C_b (nInit w) θ₁ x
    let tr := ∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α
    have hp4 : (1 + tr ^ kg) ^ 4 ≤ 16 * (1 + tr ^ (4 * kg)) := by
      calc (1 + tr ^ kg) ^ 4 ≤ 2 ^ 4 * (1 + (tr ^ kg) ^ 4) :=
            one_add_pow_le (pow_nonneg (Finset.sum_nonneg fun α _ ↦ hS.diag_nonneg) kg) 4
        _ = 16 * (1 + tr ^ (4 * kg)) := by rw [← pow_mul, mul_comm kg 4]; norm_num
    calc |Φg w θ₁| ^ 4 ≤ (A * (1 + tr ^ kg)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _)
          (abs_integral_multivariateGaussian_le_poly_trace hS hCg hg_bd) 4
      _ ≤ A ^ 4 * (16 * (1 + tr ^ (4 * kg))) :=
          (mul_pow A _ 4).le.trans (mul_le_mul_of_nonneg_left hp4 (by positivity))
      _ = _ := by ring
  have hΦ_L4 : ∀ w : Fin (d + 1) → ℕ, MemLp (Φg w) 4 (P_init w) := fun w ↦ by
    have hsucc := preActOut_succ_cond_props hσ.measurable C_W hCW C_b n₀ 1 Nat.one_pos w x
      hg_meas hg_bd (fun i ↦ memLp_gRow hσ hμ₁ C_W C_b n₀ 1 w x i hg_meas hg_bd)
    have haesm := (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ (gaussianReal 0 1) C_W C_b w x
      (fun M ↦ ∫ z, g z ∂multivariateGaussian 0 M)).1 hsucc.2.2.1
    rw [← integrable_norm_rpow_iff haesm (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    refine ((integrable_one_add_tracePow_netMeasure hσ hμ₁ hCW C_b (nInit w) x
      (4 * kg)).const_mul (16 * A ^ 4)).mono' (haesm.norm.pow 4) (.of_forall fun θ₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), Real.norm_eq_abs]
    exact hpt4 w θ₁
  have h4_int : ∀ w, Integrable (fun θ₁ ↦ (Φg w θ₁) ^ 4) (P_init w) := fun w ↦ by
    simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
      (hΦ_L4 w).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hΦ_bdd4 : ∃ M : ℝ, ∀ᶠ w in widthsFilter (d + 1), ∫ θ₁, (Φg w θ₁) ^ 4 ∂(P_init w) ≤ M := by
    refine ⟨(16 * A ^ 4) * Mg, hMg.mono fun w hwM ↦ ?_⟩
    have hdom := (integrable_one_add_tracePow_netMeasure hσ hμ₁ hCW C_b (nInit w) x
      (4 * kg)).const_mul (16 * A ^ 4)
    calc ∫ θ₁, (Φg w θ₁) ^ 4 ∂(P_init w) ≤ ∫ θ₁, (16 * A ^ 4) *
          (1 + (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^ (4 * kg)) ∂(P_init w) :=
          integral_mono (h4_int w) hdom fun θ₁ ↦ by
            rw [show (Φg w θ₁) ^ 4 = |Φg w θ₁| ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← sq_abs (Φg w θ₁), ← pow_mul]]
            exact hpt4 w θ₁
      _ = (16 * A ^ 4) * ∫ θ₁, (1 + (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^
            (4 * kg)) ∂(P_init w) := integral_const_mul _ _
      _ ≤ (16 * A ^ 4) * Mg := mul_le_mul_of_nonneg_left hwM (by positivity)
  have hΦ_bdd2 : ∃ M' : ℝ, ∀ᶠ w in widthsFilter (d + 1), ∫ θ₁, (Φg w θ₁) ^ 2 ∂(P_init w) ≤ M' := by
    obtain ⟨M4, hM4⟩ := hΦ_bdd4; refine ⟨1 + M4, hM4.mono fun w hw ↦ ?_⟩
    have h2_int : Integrable (fun θ₁ ↦ (Φg w θ₁) ^ 2) (P_init w) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((hΦ_L4 w).mono_exponent (by norm_num)).integrable_norm_pow two_ne_zero
    calc ∫ θ₁, (Φg w θ₁) ^ 2 ∂(P_init w) ≤ ∫ θ₁, (1 + (Φg w θ₁) ^ 4) ∂(P_init w) :=
          integral_mono h2_int ((integrable_const 1).add (h4_int w)) fun θ₁ ↦ by
            nlinarith [sq_nonneg ((Φg w θ₁) ^ 2 - 1)]
      _ = 1 + ∫ θ₁, (Φg w θ₁) ^ 4 ∂(P_init w) := by
          rw [integral_add (integrable_const 1) (h4_int w), integral_const]; simp [probReal_univ]
      _ ≤ 1 + M4 := by linarith
  exact ⟨tendsto_integral_of_tendsto_prob_const_of_bdd_sq
      (fun w ↦ (hΦ_L4 w).mono_exponent (by norm_num)) hΦ_bdd2 hΦ_prob,
    tendsto_variance_zero_of_tendsto_prob_const_of_bdd_pow_four hΦ_L4 hΦ_bdd4 hΦ_prob⟩

private theorem collectiveObs_succ_hS_and_htr {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (ih : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Measurable f → ∀ {C : ℝ} {k : ℕ},
      (∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) →
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        ∫ θ, collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x θ
          ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x)) ∧
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        variance (collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x)
          (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 0)) (k : ℕ) :
    let nInit := fun w : Fin (d + 1) → ℕ ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    (∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w))
        {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b (nInit w) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ d x α β)})
      (widthsFilter (d + 1)) (𝓝 0)) ∧
    (∀ R : ℕ, ∃ M : ℝ, ∀ᶠ w in widthsFilter (d + 1),
      ∫ θ₁, (1 + (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^ (R * k))
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)) ≤ M) := by
  have := hμ₁.isProbabilityMeasure; intro nInit
  refine ⟨matrix_inProb_of_entries (fun w ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w))
      (fun w θ₁ ↦ condCovMatrix σ C_W C_b (nInit w) θ₁ x) (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)
      fun α β ε hε ↦ ?_, fun R ↦ ?_⟩
  · let g_ab : EuclideanSpace ℝ ι → ℝ := fun z ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)
    obtain ⟨Cg, kg, hg_meas, hg_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
    obtain ⟨hmean_prod, hvar_prod⟩ := ih hg_meas hg_bd
    have hcomp := (tendsto_inProb_of_tendsto_mean_variance
      (fun p : (Fin d → ℕ) × ℕ ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1))
      (fun p ↦ collectiveObs σ C_W (fullWidths n₀ p.2 p.1) g_ab x)
      (fun p ↦ memLp_collectiveObs hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W C_b
        (fullWidths n₀ p.2 p.1) x hg_meas hg_bd 2)
      (collectiveLimit σ μ₁ C_W C_b n₀ d g_ab x) hmean_prod hvar_prod ε hε).comp
      ((tendsto_widthsFilter_init d).prodMk (tendsto_widthsFilter_last d))
    rw [collectiveLimit_kernelEntry hσ hμ₁ hCW C_b n₀ x α β d] at hcomp
    refine hcomp.congr' (((tendsto_widthsFilter_last d).eventually
      (eventually_gt_atTop 0)).mono fun w hw ↦ ?_)
    have hw_last : 0 < nInit w (Fin.last (d + 1)) := by
      dsimp only [nInit]; rw [fullWidths_last]; exact hw
    dsimp only [Function.comp_apply]
    change (netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w))
      {θ₁ | ε < |collectiveObs σ C_W (nInit w) g_ab x θ₁ -
        nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β)|} = _
    rw [nngpKernelMatrix_apply]
    simp_rw [fun θ₁ ↦ condCovMatrix_eq_collectiveObs σ C_W C_b (nInit w) hw_last θ₁ x α β]; rfl
  · let g_tr : EuclideanSpace ℝ ι → ℝ :=
      fun z ↦ (∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2)) ^ (R * k)
    obtain ⟨C_tr, k_tr, hg_tr_meas, hg_tr_bd⟩ := tracePow_poly_spec hσ hCW C_b (ι := ι) (R * k)
    have hcomp_tr := (ih hg_tr_meas hg_tr_bd).1.comp
      ((tendsto_widthsFilter_init d).prodMk (tendsto_widthsFilter_last d))
    let L_tr := collectiveLimit σ μ₁ C_W C_b n₀ d g_tr x; refine ⟨1 + (L_tr + 1), ?_⟩
    filter_upwards [(tendsto_widthsFilter_last d).eventually (eventually_gt_atTop 0),
      hcomp_tr.eventually (Iio_mem_nhds (lt_add_one L_tr))] with w hw hlt
    have hw_last : 0 < nInit w (Fin.last (d + 1)) := by
      dsimp only [nInit]; rw [fullWidths_last]; exact hw
    have hint_obs := (memLp_collectiveObs hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W
      C_b (nInit w) x hg_tr_meas hg_tr_bd 2).integrable one_le_two
    have hint_tr' : Integrable (fun θ₁ ↦ (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^
        (R * k)) (netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)) :=
      ((integrable_one_add_tracePow_netMeasure hσ hμ₁ hCW C_b (nInit w) x (R * k)).sub
        (integrable_const 1)).congr (.of_forall fun θ₁ ↦ by dsimp; ring)
    dsimp only [Function.comp_apply, g_tr, L_tr] at hlt ⊢
    calc ∫ θ₁, (1 + (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^ (R * k))
          ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w))
        = 1 + ∫ θ₁, (∑ α : ι, condCovMatrix σ C_W C_b (nInit w) θ₁ x α α) ^ (R * k)
            ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)) := by
          rw [integral_add (integrable_const 1) hint_tr', integral_const]; simp [probReal_univ]
      _ ≤ 1 + ∫ θ₁, collectiveObs σ C_W (nInit w) g_tr x θ₁
            ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)) :=
          add_le_add_right (integral_mono hint_tr' hint_obs fun θ₁ ↦
            tr_condCovMatrix_pow_le_collectiveObs σ hCW C_b (nInit w) hw_last θ₁ x (R * k)) 1
      _ ≤ 1 + (L_tr + 1) := by dsimp only [g_tr, L_tr]; linarith

private theorem collectiveObs_tendsto_succ {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (ih : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Measurable f → ∀ {C : ℝ} {k : ℕ},
      (∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) →
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        ∫ θ, collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x θ
          ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x)) ∧
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        variance (collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x)
          (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 0))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    (∀ nOut : ℕ, 0 < nOut →
      Tendsto (fun w : Fin (d + 1) → ℕ ↦
        ∫ θ, ((nOut : ℝ)⁻¹ * ∑ i : Fin nOut, f (preActOut σ C_W n₀ nOut w x θ i))
          ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)))
        (widthsFilter (d + 1)) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ (d + 1) f x))) ∧
    Tendsto (fun p : (Fin (d + 1) → ℕ) × ℕ ↦
      ∫ θ, ((p.2 : ℝ)⁻¹ * ∑ i : Fin p.2, f (preActOut σ C_W n₀ p.2 p.1 x θ i))
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
      ((widthsFilter (d + 1)) ×ˢ atTop) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ (d + 1) f x)) ∧
    Tendsto (fun p : (Fin (d + 1) → ℕ) × ℕ ↦
      variance (fun θ ↦ (p.2 : ℝ)⁻¹ * ∑ i : Fin p.2, f (preActOut σ C_W n₀ p.2 p.1 x θ i))
        (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
      ((widthsFilter (d + 1)) ×ˢ atTop) (𝓝 0) := by
  classical
  have := hμ₁.isProbabilityMeasure
  let nInit : (Fin (d + 1) → ℕ) → Fin (d + 2) → ℕ :=
    fun w ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
  let P_init := fun w : Fin (d + 1) → ℕ ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (nInit w)
  let S := fun (w : Fin (d + 1) → ℕ) (θ₁ : NetParams (nInit w)) ↦
    condCovMatrix σ C_W C_b (nInit w) θ₁ x
  obtain ⟨hS_inProb, htr_bdd⟩ := collectiveObs_succ_hS_and_htr hσ hμ₁ hCW C_b n₀ d x ih k
  obtain ⟨hΦ_mean, hΦ_var⟩ := phi_conv_of_inProb_trace hσ hμ₁ hCW C_b n₀ d x hS_inProb hf_meas
    hf_bound (htr_bdd 4)
  have hmean_nOut : ∀ (nOut : ℕ) (hnOut : 0 < nOut) (w : Fin (d + 1) → ℕ),
      ∫ θ, ((nOut : ℝ)⁻¹ * ∑ i : Fin nOut, f (preActOut σ C_W n₀ nOut w x θ i))
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) =
        ∫ θ₁, (∫ z, f z ∂multivariateGaussian 0 (S w θ₁)) ∂(P_init w) := fun nOut hnOut w ↦
    (preActOut_succ_cond_props hσ.measurable C_W hCW C_b n₀ nOut hnOut w x hf_meas hf_bound
      (fun i ↦ memLp_gRow hσ hμ₁ C_W C_b n₀ nOut w x i hf_meas hf_bound)).1.trans
      (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ (gaussianReal 0 1) C_W C_b w x
        (fun M ↦ ∫ z, f z ∂multivariateGaussian 0 M)).2.1
  refine ⟨fun nOut hnOut ↦ hΦ_mean.congr (fun w ↦ (hmean_nOut nOut hnOut w).symm),
    (hΦ_mean.comp tendsto_fst).congr' ?_, ?_⟩
  · filter_upwards [tendsto_snd.eventually (eventually_gt_atTop 0)] with p hp
    exact (hmean_nOut p.2 hp p.1).symm
  have hf2_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ f z ^ 2) := hf_meas.pow_const 2
  have hf2_bd : ∀ z : EuclideanSpace ℝ ι, |f z ^ 2| ≤ (C ^ 2 * 4) * (1 + ‖z‖ ^ (2 * k)) := by
    intro z; have hsq : (1 + ‖z‖ ^ k) ^ 2 ≤ 4 * (1 + ‖z‖ ^ (2 * k)) := by
      calc (1 + ‖z‖ ^ k) ^ 2 ≤ 2 ^ 2 * (1 + (‖z‖ ^ k) ^ 2) :=
            one_add_pow_le (pow_nonneg (norm_nonneg z) k) 2
        _ = 4 * (1 + ‖z‖ ^ (2 * k)) := by rw [← pow_mul, mul_comm k 2]; norm_num
    rw [abs_pow]; calc |f z| ^ 2 ≤ (C * (1 + ‖z‖ ^ k)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hf_bound z) 2
      _ ≤ C ^ 2 * (4 * (1 + ‖z‖ ^ (2 * k))) :=
          (mul_pow C _ 2).le.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = (C ^ 2 * 4) * (1 + ‖z‖ ^ (2 * k)) := by ring
  have htr8 := htr_bdd 8; rw [show 8 * k = 4 * (2 * k) by ring] at htr8
  obtain ⟨hΦ2_mean, _⟩ :=
    phi_conv_of_inProb_trace hσ hμ₁ hCW C_b n₀ d x hS_inProb hf2_meas hf2_bd htr8
  let L2 := ∫ z, f z ^ 2 ∂multivariateGaussian 0 (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)
  have hrow2_bdd : ∀ᶠ w in widthsFilter (d + 1),
      ∫ θ₁, (∫ z, f z ^ 2 ∂multivariateGaussian 0 (S w θ₁)) ∂(P_init w) ≤ L2 + 1 :=
    (hΦ2_mean.eventually (Iio_mem_nhds (lt_add_one L2))).mono fun _ h ↦ h.le
  have hvar_zero : Tendsto (fun p : (Fin (d + 1) → ℕ) × ℕ ↦ (p.2 : ℝ)⁻¹ * (L2 + 1) +
      variance (fun θ₁ ↦ ∫ z, f z ∂multivariateGaussian 0 (S p.1 θ₁)) (P_init p.1))
      ((widthsFilter (d + 1)) ×ˢ atTop) (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      tendsto_snd).mul_const (L2 + 1)).add (hΦ_var.comp tendsto_fst)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_zero
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
  filter_upwards [tendsto_fst.eventually hrow2_bdd,
    tendsto_snd.eventually (eventually_gt_atTop 0)] with p hp1 hp2
  have hsucc := preActOut_succ_cond_props hσ.measurable C_W hCW C_b n₀ p.2 hp2 p.1 x
    hf_meas hf_bound (fun i ↦ memLp_gRow hσ hμ₁ C_W C_b n₀ p.2 p.1 x i hf_meas hf_bound)
  have hsucc2 := preActOut_succ_cond_props hσ.measurable C_W hCW C_b n₀ p.2 hp2 p.1 x
    hf2_meas hf2_bd (fun i ↦ memLp_gRow hσ hμ₁ C_W C_b n₀ p.2 p.1 x i hf2_meas hf2_bd)
  have hrow2_eq := hsucc2.2.1.trans (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁
    (gaussianReal 0 1) C_W C_b (nOut := p.2) p.1 x
    (fun M ↦ ∫ z, f z ^ 2 ∂multivariateGaussian 0 M)).2.1
  have hvar_eq := (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ (gaussianReal 0 1) C_W C_b
    (nOut := p.2) p.1 x (fun M ↦ ∫ z, f z ∂multivariateGaussian 0 M)).2.2
  have hle : (p.2 : ℝ)⁻¹ * (∫ θ, f (preActOut σ C_W n₀ p.2 p.1 x θ ⟨0, hp2⟩) ^ 2
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1))) +
      variance (fun θ₁ ↦ ∫ z, f z ∂multivariateGaussian 0 (condCovMatrix σ C_W C_b
        (Fin.init (fullWidths n₀ p.2 p.1)) θ₁ x))
        (netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init (fullWidths n₀ p.2 p.1))) ≤
      (p.2 : ℝ)⁻¹ * (L2 + 1) +
        variance (fun θ₁ ↦ ∫ z, f z ∂multivariateGaussian 0 (S p.1 θ₁)) (P_init p.1) := by
    rw [hrow2_eq, hvar_eq]; dsimp only [S, P_init, nInit]
    exact add_le_add (mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr (Nat.cast_nonneg p.2))) le_rfl
  exact hsucc.2.2.2.trans hle

/-- **Key Properties of Collective Observables**: for every depth `d : ℕ`, every finite input
family `x`, and every measurable polynomially bounded `f : EuclideanSpace ℝ ι → ℝ`, when weights in
layers `ℓ ≥ 2` are i.i.d. centered Gaussians `gaussianReal 0 1`, the collective observable
`collectiveObs σ C_W (fullWidths n₀ nOut w) f x` satisfies:
1. For every fixed `nOut > 0`, `𝔼[O]` converges along `widthsFilter d` to `collectiveLimit`.
2. Along `(widthsFilter d) ×ˢ atTop`, `𝔼[O]` converges to `collectiveLimit` and `Var[O]`
   converges to `0`. -/
theorem collectiveObs_tendsto_collectiveLimit
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ : ℕ) :
    ∀ (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
      {f : EuclideanSpace ℝ ι → ℝ}, Measurable f →
      ∀ {C : ℝ} {k : ℕ}, (∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) →
      (∀ nOut : ℕ, 0 < nOut →
        Tendsto (fun w : Fin d → ℕ ↦
          ∫ θ, collectiveObs σ C_W (fullWidths n₀ nOut w) f x θ
            ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)))
          (widthsFilter d) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x))) ∧
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        ∫ θ, collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x θ
          ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x)) ∧
      Tendsto (fun p : (Fin d → ℕ) × ℕ ↦
        variance (collectiveObs σ C_W (fullWidths n₀ p.2 p.1) f x)
          (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ p.2 p.1)))
        ((widthsFilter d) ×ˢ atTop) (𝓝 0) := by
  intro d; induction d with
  | zero => exact fun x _ hf_meas _ _ hf_bound ↦
      collectiveObs_tendsto_zero hσ hμ₁ C_b n₀ x hf_meas hf_bound
  | succ d ih =>
    intro ι _ _ x f hf_meas C k hf_bound
    have hsucc := collectiveObs_tendsto_succ hσ hμ₁ hCW C_b n₀ d x
      (fun {f'} hf' {C' k'} hb' ↦ (ih x hf' hb').2) hf_meas hf_bound
    refine ⟨fun nOut hnOut ↦ (hsucc.1 nOut hnOut).congr (fun w ↦ integral_congr_ae (.of_forall
        fun θ ↦ ?_)),
      hsucc.2.1.congr (fun p ↦ integral_congr_ae (.of_forall fun θ ↦ ?_)),
      hsucc.2.2.congr (fun p ↦ variance_congr (.of_forall fun θ ↦ ?_))⟩
    · have h := collectiveObs_fullWidths_eq_preActOut σ C_W n₀ nOut w f x θ; rw [one_div] at h
      exact h.symm
    · have h := collectiveObs_fullWidths_eq_preActOut σ C_W n₀ p.2 p.1 f x θ; rw [one_div] at h
      exact h.symm
    · have h := collectiveObs_fullWidths_eq_preActOut σ C_W n₀ p.2 p.1 f x θ; rw [one_div] at h
      exact h.symm

/-- `widthsFilter (d + 1)` formulation of `collectiveObs_tendsto_collectiveLimit`: for any
measurable polynomially bounded `f`, the collective observable at layer `d + 1` satisfies
`𝔼[O] → collectiveLimit`, `Var[O] → 0`, and `O → collectiveLimit` in probability along
`widthsFilter (d + 1)`. -/
theorem collectiveObs_tendsto_mean_and_variance_zero
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      ∫ θ, collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) f x θ
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))))
      (widthsFilter (d + 1)) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x)) ∧
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      variance (collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) f x)
        (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))))
      (widthsFilter (d + 1)) (𝓝 0) ∧
    ∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))
        {θ | ε < |collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) f x θ -
          collectiveLimit σ μ₁ C_W C_b n₀ d f x|})
      (widthsFilter (d + 1)) (𝓝 0) := by
  have := hμ₁.isProbabilityMeasure
  obtain ⟨_, hmean, hvar⟩ :=
    collectiveObs_tendsto_collectiveLimit hσ hμ₁ hCW C_b n₀ d x hf_meas hf_bound
  have hcomp := (tendsto_widthsFilter_init d).prodMk (tendsto_widthsFilter_last d)
  let n1 : (Fin (d + 1) → ℕ) → Fin (d + 2) → ℕ :=
    fun w ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
  have hmean' : Tendsto (fun w : Fin (d + 1) → ℕ ↦
      ∫ θ, collectiveObs σ C_W (n1 w) f x θ ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w)))
      (widthsFilter (d + 1)) (𝓝 (collectiveLimit σ μ₁ C_W C_b n₀ d f x)) := by
    have h := hmean.comp hcomp; dsimp only [Function.comp_def] at h; exact h
  have hvar' : Tendsto (fun w : Fin (d + 1) → ℕ ↦
      variance (collectiveObs σ C_W (n1 w) f x) (netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w)))
      (widthsFilter (d + 1)) (𝓝 0) := by
    have h := hvar.comp hcomp; dsimp only [Function.comp_def] at h; exact h
  have hmem : ∀ w : Fin (d + 1) → ℕ, MemLp (collectiveObs σ C_W (n1 w) f x) 2
      (netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w)) := fun w ↦
    memLp_collectiveObs hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W C_b
      (n1 w) x hf_meas hf_bound 2
  exact ⟨hmean', hvar', tendsto_inProb_of_tendsto_mean_variance
    (fun w ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w))
    (fun w ↦ collectiveObs σ C_W (n1 w) f x) hmem
    (collectiveLimit σ μ₁ C_W C_b n₀ d f x) hmean' hvar'⟩

end CollectiveProperties

end Papers.arxiv_2107_01562
