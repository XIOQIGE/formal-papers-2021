module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08895.Adjoint
public import Papers.arxiv_2107_08895.Voids

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete Intended-Domain Witnesses and Joint Instantiations

Constructs non-degenerate 2D witnesses on the unit ball `B(0, 1) ⊆ ℝ²` with separated boundary
segments (`Γ_D = S¹ ∩ {x₀ ≤ 0}`, `Γ_f = S¹ ∩ {x₀ > 0}`), non-degenerate isotropic Hooke tensors,
a smooth compactly supported cutoff filter kernel bounded uniformly away from zero on `B(0, 1)`,
and nonzero mixed-Dirichlet displacement and traction data `sampleTraction` satisfying
`f|_{U₀} ≠ 0`, jointly instantiating the paper's main existence, blocking-load, spring-force,
adjoint-sensitivity, and void optimization theorems under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.08895».sampleElasticDomain`,
  `Papers.«arxiv-2107.08895».sampleElasticDomain_tractionBdry_pos`.
* `Papers.«arxiv-2107.08895».isotropicHookeModulus`,
  `Papers.«arxiv-2107.08895».sampleHookeS`, `Papers.«arxiv-2107.08895».sampleHookeR`.
* `Papers.«arxiv-2107.08895».mkBallCutoffFilterKernel`,
  `Papers.«arxiv-2107.08895».sampleFilterKernel`,
  `Papers.«arxiv-2107.08895».sampleFilterKernel_conv_one_ge`.
* `Papers.«arxiv-2107.08895».sampleTestDisp`, `Papers.«arxiv-2107.08895».sampleTestDisp_ne_zero`,
  `Papers.«arxiv-2107.08895».sampleTraction`,
  `Papers.«arxiv-2107.08895».sampleTraction_ne_zero_on_testSpace`.
* `Papers.«arxiv-2107.08895».sample_regWorkpiece_min`,
  `Papers.«arxiv-2107.08895».sample_regBlockingRatio_min`,
  `Papers.«arxiv-2107.08895».sample_regSpringForce_max`,
  `Papers.«arxiv-2107.08895».sample_adjointSensitivity`,
  `Papers.«arxiv-2107.08895».sample_voidBlockingRatio_relaxed_min`,
  `Papers.«arxiv-2107.08895».sample_voidBlockingRatio_filtered_min`,
  `Papers.«arxiv-2107.08895».sample_voidBlockingRatio_linear_min`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Concrete 2D Mixed-Boundary Lipschitz Domain (`sampleElasticDomain`) -/

section SampleDomain

private def swapTwoEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else x 0)
  invFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else x 0)
  left_inv x := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  right_inv x := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_add' x y := by
    apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' c x := by
    apply PiLp.ext; intro i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) 0 = x 1 := rfl
    have h1 : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) 1 = x 0 := rfl
    change ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) 0‖ ^ 2 +
        ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) 1‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    rw [h0, h1]
    ring

private lemma swapTwoEquiv_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    swapTwoEquiv x 0 = x 1 := by rfl

private lemma swapTwoEquiv_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    swapTwoEquiv (swapTwoEquiv x) = x :=
  swapTwoEquiv.apply_symm_apply x

private lemma frontier_ball_two_isBoundedLipschitz :
    MeasureTheory.IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl
    zero_le_one zero_lt_one (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain

private lemma frontier_ball_two_surface_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    frontier_ball_two_isBoundedLipschitz ⟨0, mem_ball_self zero_lt_one⟩
  simpa [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    using hpos

private lemma sampleDirichletPos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ {x | x 0 ≤ 0}) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ {x | x 0 ≤ 0}
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have hcov : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆ S ∪ T '' S := by
    intro x hx
    rcases le_or_gt (x 0) 0 with hx0 | hx0
    · exact Or.inl ⟨hx, hx0⟩
    · refine Or.inr ⟨-x, ⟨?_, ?_⟩, neg_neg x⟩
      · rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm,
          norm_neg, ← mem_sphere_zero_iff_norm,
          ← frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
      · simp only [mem_ofPred_eq, PiLp.neg_apply]
        linarith
  have hm_eq : μHE[2 - 1] (T '' S) = μHE[2 - 1] S := T.isometry.euclideanHausdorffMeasure_image S
  have hpos_S : 0 < μHE[2 - 1] S := by
    by_contra hle
    have h0 : μHE[2 - 1] S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hfr0 : μHE[2 - 1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 := by
      refine le_antisymm ?_ (by positivity)
      calc μHE[2 - 1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          ≤ μHE[2 - 1] (S ∪ T '' S) := measure_mono hcov
        _ ≤ μHE[2 - 1] S + μHE[2 - 1] (T '' S) := measure_union_le S (T '' S)
        _ = 0 := by rw [hm_eq, h0, add_zero]
    have hfr := frontier_ball_two_surface_pos
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
      at hfr
    exact hfr.ne' hfr0
  have hS_meas : MeasurableSet S :=
    isClosed_frontier.measurableSet.inter
      (measurableSet_le (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const)
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hS_meas, inter_eq_left.mpr inter_subset_left]
  exact hpos_S

/-- Concrete 2D mixed-boundary Lipschitz domain `B(0, 1) ⊆ ℝ²` with Dirichlet clamping on the
left semicircle `{x₀ ≤ 0}` and traction boundary on the open right semicircle `{x₀ > 0}`. -/
def sampleElasticDomain : ElasticDomain 2 where
  hd := by omega
  dom := ⟨ball 0 1, isOpen_ball⟩
  hLip := frontier_ball_two_isBoundedLipschitz
  hconn := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  dirichletBdry := frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ {x | x 0 ≤ 0}
  hDirMeas := isClosed_frontier.measurableSet.inter
    (measurableSet_le (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const)
  hDirSub := inter_subset_left
  hDirPos := sampleDirichletPos
  tractionBdry := frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ {x | 0 < x 0}
  hTracMeas := isClosed_frontier.measurableSet.inter
    (measurableSet_lt measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)
  hTracSub := inter_subset_left

/-- Reference open domain `sampleElasticDomain.dom` as the open unit ball `B(0, 1) ⊆ ℝ²`. -/
theorem sampleElasticDomain_dom :
    (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by rfl

/-- The open right semicircle traction boundary `Γ_f` has strictly positive surface measure. -/
theorem sampleElasticDomain_tractionBdry_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))
      sampleElasticDomain.tractionBdry := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := sampleElasticDomain.tractionBdry
  let Tneg : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  let Tswap := swapTwoEquiv
  let TnegSwap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Tswap.trans Tneg
  have hfr_eq : ∀ (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      E x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun E x hx ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hx ⊢
    simpa [E.norm_map] using hx
  have hcov : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      S ∪ (Tneg '' S ∪ (Tswap '' S ∪ TnegSwap '' S)) := by
    intro x hx
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm, h0,
        norm_zero] at hx
      norm_num at hx
    by_cases h0p : 0 < x 0
    · exact Or.inl ⟨hx, h0p⟩
    · by_cases h0n : x 0 < 0
      · refine Or.inr (Or.inl ⟨-x, ⟨hfr_eq Tneg x hx, ?_⟩, neg_neg x⟩)
        simp only [mem_ofPred_eq, PiLp.neg_apply]; linarith
      · have hx0 : x 0 = 0 := le_antisymm (not_lt.mp h0p) (not_lt.mp h0n)
        have hx1_ne : x 1 ≠ 0 := by
          intro hx1
          apply hx_ne
          apply PiLp.ext; intro i; fin_cases i <;> simp [hx0, hx1]
        rcases lt_or_gt_of_ne hx1_ne with h1n | h1p
        · refine Or.inr (Or.inr (Or.inr ⟨Tswap (-x), ⟨hfr_eq Tswap (-x) (hfr_eq Tneg x hx), ?_⟩,
            ?_⟩))
          · dsimp only [Tswap, mem_ofPred_eq]
            rw [swapTwoEquiv_apply_zero, PiLp.neg_apply]
            linarith
          · change -(swapTwoEquiv (swapTwoEquiv (-x))) = x
            rw [swapTwoEquiv_involutive, neg_neg]
        · refine Or.inr (Or.inr (Or.inl ⟨Tswap x, ⟨hfr_eq Tswap x hx, ?_⟩, ?_⟩))
          · dsimp only [Tswap, mem_ofPred_eq]
            rw [swapTwoEquiv_apply_zero]
            exact h1p
          · exact swapTwoEquiv_involutive x
  have hm1 : μHE[2 - 1] (Tneg '' S) = μHE[2 - 1] S :=
    Tneg.isometry.euclideanHausdorffMeasure_image S
  have hm2 : μHE[2 - 1] (Tswap '' S) = μHE[2 - 1] S :=
    Tswap.isometry.euclideanHausdorffMeasure_image S
  have hm3 : μHE[2 - 1] (TnegSwap '' S) = μHE[2 - 1] S :=
    TnegSwap.isometry.euclideanHausdorffMeasure_image S
  have hpos_S : 0 < μHE[2 - 1] S := by
    by_contra hle
    have h0 : μHE[2 - 1] S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hfr0 : μHE[2 - 1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 := by
      refine le_antisymm ?_ (by positivity)
      have hu1 : μHE[2 - 1] (Tswap '' S ∪ TnegSwap '' S) ≤
          μHE[2 - 1] (Tswap '' S) + μHE[2 - 1] (TnegSwap '' S) := measure_union_le _ _
      have hu2 : μHE[2 - 1] (Tneg '' S ∪ (Tswap '' S ∪ TnegSwap '' S)) ≤
          μHE[2 - 1] (Tneg '' S) + (μHE[2 - 1] (Tswap '' S) + μHE[2 - 1] (TnegSwap '' S)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl hu1)
      have hu3 : μHE[2 - 1] (S ∪ (Tneg '' S ∪ (Tswap '' S ∪ TnegSwap '' S))) ≤
          μHE[2 - 1] S + (μHE[2 - 1] (Tneg '' S) +
            (μHE[2 - 1] (Tswap '' S) + μHE[2 - 1] (TnegSwap '' S))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl hu2)
      calc μHE[2 - 1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          ≤ μHE[2 - 1] (S ∪ (Tneg '' S ∪ (Tswap '' S ∪ TnegSwap '' S))) := measure_mono hcov
        _ ≤ μHE[2 - 1] S + (μHE[2 - 1] (Tneg '' S) +
              (μHE[2 - 1] (Tswap '' S) + μHE[2 - 1] (TnegSwap '' S))) := hu3
        _ = 0 := by rw [hm1, hm2, hm3, h0]; simp
    have hfr := frontier_ball_two_surface_pos
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
      at hfr
    exact hfr.ne' hfr0
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ sampleElasticDomain.hTracMeas]
  have hinter : sampleElasticDomain.tractionBdry ∩
      frontier (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))) = S :=
    inter_eq_left.mpr sampleElasticDomain.hTracSub
  rwa [hinter]

end SampleDomain

/-! ### 2. Non-Degenerate Isotropic Hooke Moduli (`sampleHookeS`, `sampleHookeR`) -/

section SampleHooke

private lemma frobenius_inner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Non-degenerate isotropic Hooke tensor `a • J + b • K` in dimension `d > 0` for `a, b > 0`,
with coercivity constant `min a b` and upper bound `max a b`. -/
def isotropicHookeModulus {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HookeModulus d :=
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  HookeModulus.ofUnitNorm (Elasticity.isotropicTensor (ι := Fin d) a b)
    (Elasticity.isHookeTensor_iff.mpr
      ⟨Elasticity.hasMinorSymm_isotropicTensor a b, Elasticity.hasMajorSymm_isotropicTensor a b⟩)
    (lt_min ha hb) min_le_max fun η hη hnorm ↦ by
      have hid : ⟪Elasticity.applyMatrix (Elasticity.isotropicTensor (ι := Fin d) a b) η, η⟫_ℝ =
          a * ((d : ℝ)⁻¹ * η.trace ^ 2) + b * ‖Elasticity.deviatoric η‖ ^ 2 := by
        rw [Elasticity.applyMatrix_isotropicTensor_of_isSymm a b hη, inner_add_left,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          frobenius_inner_one_left, Elasticity.frobenius_inner_deviatoric_left,
          real_inner_self_eq_norm_sq, Fintype.card_fin]
        ring
      have hpy : (d : ℝ)⁻¹ * η.trace ^ 2 + ‖Elasticity.deviatoric η‖ ^ 2 = 1 := by
        have h := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric η
        rw [Fintype.card_fin, hnorm, one_pow] at h
        exact h.symm
      have hsph_nn : 0 ≤ (d : ℝ)⁻¹ * η.trace ^ 2 := by positivity
      have hdev_nn : 0 ≤ ‖Elasticity.deviatoric η‖ ^ 2 := sq_nonneg _
      rw [hid]
      constructor
      · calc min a b = min a b * ((d : ℝ)⁻¹ * η.trace ^ 2 + ‖Elasticity.deviatoric η‖ ^ 2) := by
                rw [hpy, mul_one]
          _ = min a b * ((d : ℝ)⁻¹ * η.trace ^ 2) + min a b * ‖Elasticity.deviatoric η‖ ^ 2 := by
                ring
          _ ≤ a * ((d : ℝ)⁻¹ * η.trace ^ 2) + b * ‖Elasticity.deviatoric η‖ ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) hsph_nn)
                  (mul_le_mul_of_nonneg_right (min_le_right a b) hdev_nn)
      · calc a * ((d : ℝ)⁻¹ * η.trace ^ 2) + b * ‖Elasticity.deviatoric η‖ ^ 2
            ≤ max a b * ((d : ℝ)⁻¹ * η.trace ^ 2) + max a b * ‖Elasticity.deviatoric η‖ ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) hsph_nn)
                  (mul_le_mul_of_nonneg_right (le_max_right a b) hdev_nn)
          _ = max a b * ((d : ℝ)⁻¹ * η.trace ^ 2 + ‖Elasticity.deviatoric η‖ ^ 2) := by ring
          _ = max a b := by rw [hpy, mul_one]

/-- Sample structural Hooke modulus on `ℝ²` (`2 • J + 2 • K`). -/
def sampleHookeS : HookeModulus 2 :=
  isotropicHookeModulus (by omega : 0 < 2) (a := 2) (b := 2) (by norm_num) (by norm_num)

/-- Sample responsive Hooke modulus on `ℝ²` (`4 • J + 6 • K`, distinct from `sampleHookeS`). -/
def sampleHookeR : HookeModulus 2 :=
  isotropicHookeModulus (by omega : 0 < 2) (a := 4) (b := 6) (by norm_num) (by norm_num)

end SampleHooke

/-! ### 3. Smooth Cutoff Filter Kernels (`mkBallCutoffFilterKernel`, `sampleFilterKernel`) -/

section SampleFilter

/-- Construct a `FilterKernel d` from a smooth normalized radial cutoff supported in
`B(x₀, R) ⊆ B(0, R_big)` and equal to `1` on `closedBall x₀ r` (`0 < r < R`).
Also returns the unnormalized cutoff `ψ` and positive mass `I = ∫_{B(0, R_big)} ψ` such that
`W1p.value F.kernel =ᵐ[volume] fun y ↦ I⁻¹ * ψ y`. -/
def mkBallCutoffFilterKernel {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {r R R_big : ℝ} (hr : 0 < r) (hrR : r < R) (hsub : ball x₀ R ⊆ ball 0 R_big) :
    { F : FilterKernel d // F.radius = R_big ∧
      ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ), 0 < I ∧
        (range ψ ⊆ Icc 0 1) ∧ EqOn ψ 1 (closedBall x₀ r) ∧ (support ψ ⊆ ball x₀ R) ∧
        TauCeti.W1p.value F.kernel =ᵐ[volume] fun y ↦ I⁻¹ * ψ y } := by
  let K : ℝ≥0 := ((R - r)⁻¹ + 1).toNNReal
  have hK : (R - r)⁻¹ < K := by
    have hnn : 0 ≤ (R - r)⁻¹ + 1 := by
      have : 0 < R - r := sub_pos.mpr hrR
      positivity
    rw [Real.coe_toNNReal _ hnn]
    linarith
  let hcut := TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith x₀ hrR hK
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := Classical.choose hcut
  have hψ := Classical.choose_spec hcut
  have hψ_smooth : ContDiff ℝ ∞ ψ := hψ.1
  have hψ_range : range ψ ⊆ Icc 0 1 := hψ.2.1
  have hψ_one : EqOn ψ 1 (closedBall x₀ r) := hψ.2.2.1
  have hψ_supp : support ψ ⊆ ball x₀ R := hψ.2.2.2.1
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
      (hψ_supp.trans ball_subset_closedBall)
  have hψ_int : Integrable ψ volume := hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_cs
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ (hψ_range (mem_range_self y)).1
  let I : ℝ := ∫ y in ball 0 R_big, ψ y
  have hI_pos : 0 < I := by
    have hinner : ∫ y in ball x₀ r, ψ y = (volume (ball x₀ r)).toReal := by
      have hcongr : ∫ y in ball x₀ r, ψ y = ∫ _ in ball x₀ r, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_ball fun y hy ↦ hψ_one (ball_subset_closedBall hy)
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hle : ∫ y in ball x₀ r, ψ y ≤ ∫ y in ball 0 R_big, ψ y :=
      setIntegral_mono_set hψ_int.integrableOn (Eventually.of_forall hψ_nn)
        (Eventually.of_forall fun y hy ↦ hsub (ball_subset_ball hrR.le hy))
    have hv_pos : 0 < (volume (ball x₀ r)).toReal :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne'
        measure_ball_lt_top.ne
    exact hv_pos.trans_le (hinner.symm.trans_le hle)
  let κ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ I⁻¹ * ψ y
  have hκ_cd1 : ContDiff ℝ 1 κ :=
    (contDiff_const.mul (hψ_smooth.of_le (by simp)))
  have hκ_cs : HasCompactSupport κ := hψ_cs.comp_left (mul_zero I⁻¹)
  let hk_ex := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := (2 : ℝ≥0∞)) hκ_cd1 hκ_cs
  let k : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 := Classical.choose hk_ex
  have hk_spec := Classical.choose_spec hk_ex
  have hk_val : TauCeti.W1p.value k =ᵐ[volume] κ := hk_spec.1
  have hRbig_pos : 0 < R_big := by
    by_contra hle
    have hR0 : R_big ≤ 0 := not_lt.mp hle
    have hnot : x₀ ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R_big := by
      simp [mem_ball, dist_zero_right, hR0.trans (norm_nonneg x₀)]
    exact hnot (hsub (mem_ball_self (hr.trans hrR)))
  have hsupp_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R_big → TauCeti.W1p.value k y = 0 := by
    filter_upwards [hk_val] with y hy hnot
    have hnotR : y ∉ ball x₀ R := fun hyR ↦ hnot (hsub hyR)
    have hψ0 : ψ y = 0 := by
      by_contra hne
      exact hnotR (hψ_supp (Function.mem_support.mpr hne))
    rw [hy]
    simp [κ, hψ0]
  have hnn_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R_big → 0 ≤ TauCeti.W1p.value k y := by
    filter_upwards [hk_val] with y hy _
    rw [hy]
    exact mul_nonneg (inv_nonneg.mpr hI_pos.le) (hψ_nn y)
  have hint_eq : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R_big, TauCeti.W1p.value k y = 1 := by
    have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R_big, TauCeti.W1p.value k y =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R_big, I⁻¹ * ψ y :=
      integral_congr_ae (ae_restrict_of_ae hk_val)
    rw [h1, integral_const_mul]
    exact inv_mul_cancel₀ hI_pos.ne'
  let F : FilterKernel d :=
    { radius := R_big
      radius_pos := hRbig_pos
      kernel := k
      support_ae := hsupp_ae
      nonneg_ae := hnn_ae
      integral_eq_one := hint_eq }
  have _ := hd
  exact ⟨F, rfl, ψ, I, hI_pos, hψ_range, hψ_one, hψ_supp, hk_val⟩

/-- Smooth radial cutoff filter kernel centered at `0` with outer radius `3`, equal to a positive
constant `I⁻¹` on `closedBall 0 2`. -/
def sampleFilterKernel : FilterKernel 2 :=
  (mkBallCutoffFilterKernel (d := 2) (by omega) 0 (r := 2) (R := 3) (R_big := 3)
    (by norm_num) (by norm_num) Subset.rfl).1

private lemma sampleFilterKernel_spec :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (I : ℝ), 0 < I ∧
      (range ψ ⊆ Icc 0 1) ∧ EqOn ψ 1 (closedBall 0 2) ∧ (support ψ ⊆ ball 0 3) ∧
      TauCeti.W1p.value sampleFilterKernel.kernel =ᵐ[volume] fun y ↦ I⁻¹ * ψ y :=
  (mkBallCutoffFilterKernel (d := 2) (by omega) 0 (r := 2) (R := 3) (R_big := 3)
    (by norm_num) (by norm_num) Subset.rfl).2.2

/-- Uniform strictly positive lower bound on `(sampleFilterKernel * 1) x` over
`sampleElasticDomain`. -/
theorem sampleFilterKernel_lowerBound_pos :
    ∃ cF > 0, ∀ x ∈ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
      cF ≤ filterConv sampleElasticDomain sampleFilterKernel
        (DensityField.const sampleElasticDomain 1) x := by
  obtain ⟨ψ, I, hI_pos, _, hψ_one, _, hk_val⟩ := sampleFilterKernel_spec
  refine ⟨I⁻¹ * sampleElasticDomain.vol,
    mul_pos (inv_pos.mpr hI_pos) sampleElasticDomain.vol_pos, fun x hx ↦ ?_⟩
  rw [filterConv_eq_integral]
  have hae_k : (fun y ↦ TauCeti.W1p.value sampleFilterKernel.kernel (x - y)) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ I⁻¹ * ψ (x - y) :=
    ae_restrict_of_ae ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hk_val)
  have hae_int : (fun y ↦ TauCeti.W1p.value sampleFilterKernel.kernel (x - y) *
        (DensityField.const sampleElasticDomain 1) y) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ I⁻¹ := by
    filter_upwards [hae_k, DensityField.coeFn_const sampleElasticDomain 1,
      ae_restrict_mem sampleElasticDomain.dom.isOpen.measurableSet] with y hyk hy1 hyΩ
    have hxy : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_closedBall_zero_iff]
      have hx1 : ‖x‖ < 1 := by simpa [sampleElasticDomain, mem_ball_zero_iff] using hx
      have hy1' : ‖y‖ < 1 := by simpa [sampleElasticDomain, mem_ball_zero_iff] using hyΩ
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 + 1 := add_le_add hx1.le hy1'.le
        _ = 2 := by norm_num
    rw [hyk, hy1, Function.const_apply, mul_one, hψ_one hxy, Pi.one_apply, mul_one]
  rw [integral_congr_ae hae_int, setIntegral_const, smul_eq_mul, Measure.real_def,
    ← sampleElasticDomain.vol_def, mul_comm]

/-- Canonical positive lower bound `c_sampleF > 0` for `sampleFilterKernel` on `B(0, 1)`. -/
def sampleFilterLowerBound : ℝ := Classical.choose sampleFilterKernel_lowerBound_pos

theorem sampleFilterLowerBound_pos : 0 < sampleFilterLowerBound :=
  (Classical.choose_spec sampleFilterKernel_lowerBound_pos).1

theorem sampleFilterKernel_conv_one_ge (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))) :
    sampleFilterLowerBound ≤ filterConv sampleElasticDomain sampleFilterKernel
      (DensityField.const sampleElasticDomain 1) x :=
  (Classical.choose_spec sampleFilterKernel_lowerBound_pos).2 x hx

end SampleFilter

/-! ### 4. Concrete Mixed-Dirichlet Test Displacement and Nonzero Traction (`f|_{U₀} ≠ 0`) -/

section SampleTestAndTraction

private def smoothRampFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (x 0)

private lemma contDiff_smoothRampFun : ContDiff ℝ 1 smoothRampFun := by
  have hproj : ContDiff ℝ 1
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hsm : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := (1 : ℕ∞))
  exact hsm.comp hproj

private def smoothRampW1p : TauCeti.W1p volume sampleElasticDomain.dom 2 :=
  Classical.choose <|
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (Omega := sampleElasticDomain.dom) (p := (2 : ℝ≥0∞))
      isOpen_univ contDiff_smoothRampFun.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ball_subset_closedBall (subset_univ _)

private lemma smoothRampW1p_value_ae :
    TauCeti.W1p.value smoothRampW1p =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      smoothRampFun :=
  (Classical.choose_spec <|
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (Omega := sampleElasticDomain.dom) (p := (2 : ℝ≥0∞))
      isOpen_univ contDiff_smoothRampFun.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ball_subset_closedBall (subset_univ _)).1

private def sampleTestDispRaw : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then smoothRampW1p else 0)

private lemma sampleTestDispRaw_mem : sampleTestDispRaw ∈ sampleElasticDomain.testSubmodule := by
  rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff]
  apply PiLp.ext; intro i
  rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply]
  fin_cases i
  · change TauCeti.PDE.partialBoundaryTraceL sampleElasticDomain.hd sampleElasticDomain.hLip
        sampleElasticDomain.dirichletBdry smoothRampW1p = 0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have htr := TauCeti.PDE.partialBoundaryTraceL_ae_eq sampleElasticDomain.hd
      sampleElasticDomain.hLip sampleElasticDomain.dirichletBdry smoothRampW1p
    have hfr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn sampleElasticDomain.hd
      sampleElasticDomain.hLip contDiff_smoothRampFun.continuous.continuousOn
      smoothRampW1p_value_ae
    filter_upwards [htr, ae_restrict_of_ae hfr,
      ae_restrict_mem sampleElasticDomain.hDirMeas] with x hx1 hx2 hxD
    rw [hx1, hx2, Pi.zero_apply]
    exact Real.smoothTransition.zero_of_nonpos hxD.2
  · change TauCeti.PDE.partialBoundaryTraceL sampleElasticDomain.hd sampleElasticDomain.hLip
        sampleElasticDomain.dirichletBdry 0 = 0
    exact map_zero _

/-- Concrete nonzero displacement field `v₀ ∈ U₀` on `sampleElasticDomain`, given by
`(Real.smoothTransition (x 0), 0)`. -/
def sampleTestDisp : sampleElasticDomain.TestSpace :=
  ⟨sampleTestDispRaw, sampleTestDispRaw_mem⟩

/-- Concrete boundary traction `f_sample ∈ L²(∂_f Ω; ℝ²)` equal to the trace of `sampleTestDisp`.
-/
def sampleTraction : sampleElasticDomain.TractionSpace :=
  TauCeti.PDE.vecPartialBoundaryTraceL sampleElasticDomain.hd sampleElasticDomain.hLip
    sampleElasticDomain.tractionBdry
    (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)

/-- `sampleTraction` has strictly positive pairing with `sampleTestDisp`, proving `f|_{U₀} ≠ 0`
and `sampleTestDisp ≠ 0`. -/
theorem sampleTraction_pairing_pos :
    0 < sampleElasticDomain.tractionFunctional sampleTraction
      (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) := by
  have heq : sampleElasticDomain.tractionFunctional sampleTraction
      (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) =
      ‖sampleTraction‖ ^ 2 := by
    rw [ElasticDomain.tractionFunctional_apply]
    exact real_inner_self_eq_norm_sq sampleTraction
  rw [heq]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
  have hcomp0 : sampleTraction 0 = 0 := by rw [h0]; rfl
  have hzero_ae : TauCeti.PDE.partialBoundaryTraceL sampleElasticDomain.hd sampleElasticDomain.hLip
      sampleElasticDomain.tractionBdry smoothRampW1p =ᵐ[
        (TauCeti.PDE.euclideanSurfaceMeasure
          (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))).restrict
          sampleElasticDomain.tractionBdry] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp (by simpa [sampleTraction, sampleTestDisp, sampleTestDispRaw]
      using hcomp0)
  have htr := TauCeti.PDE.partialBoundaryTraceL_ae_eq sampleElasticDomain.hd
    sampleElasticDomain.hLip sampleElasticDomain.tractionBdry smoothRampW1p
  have hfr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn sampleElasticDomain.hd
    sampleElasticDomain.hLip contDiff_smoothRampFun.continuous.continuousOn smoothRampW1p_value_ae
  have hfalse_ae : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      sampleElasticDomain.tractionBdry), False := by
    filter_upwards [hzero_ae, htr, ae_restrict_of_ae hfr,
      ae_restrict_mem sampleElasticDomain.hTracMeas] with x hx0 hx1 hx2 hxT
    have hpos : 0 < smoothRampFun x := Real.smoothTransition.pos_of_pos hxT.2
    have hzero : smoothRampFun x = 0 := by rw [← hx2, ← hx1]; exact hx0
    exact hpos.ne' hzero
  have hmeas0 : TauCeti.PDE.euclideanSurfaceMeasure
      (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))
      sampleElasticDomain.tractionBdry = 0 := by
    have h1 := ae_iff.mp hfalse_ae
    simpa [Measure.restrict_apply_univ] using h1
  exact sampleElasticDomain_tractionBdry_pos.ne' hmeas0

/-- Nonzeroness of `sampleTestDisp` in `H¹(B(0, 1); ℝ²)`. -/
theorem sampleTestDisp_ne_zero :
    (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) ≠ 0 := by
  intro h0
  have hpos := sampleTraction_pairing_pos
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Nontriviality witness `f_sample|_{U₀} ≠ 0` required for blocking-load existence theorems. -/
theorem sampleTraction_ne_zero_on_testSpace :
    ∃ w : sampleElasticDomain.TestSpace,
      sampleElasticDomain.tractionFunctional sampleTraction
        (w : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) ≠ 0 :=
  ⟨sampleTestDisp, sampleTraction_pairing_pos.ne'⟩

end SampleTestAndTraction

/-! ### 5. Joint Intended-Domain Instantiations of Main Paper Theorems -/

section JointInstantiations

/-- Nonzero constant spontaneous strain `-0.1 e₁ ⊗ e₁ + 0.1 e₂ ⊗ e₂` modeled after Section 5
(`responsive.tex:647`). -/
def sampleEpsStar : L2TensorField sampleElasticDomain.dom :=
  WithLp.toLp 2 fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦
    if i = 0 ∧ j = 0 then DensityField.const sampleElasticDomain (-(1 / 10 : ℝ))
    else if i = 1 ∧ j = 1 then DensityField.const sampleElasticDomain (1 / 10 : ℝ)
    else 0

/-- Joint intended-domain instantiation of `exists_isMinOn_regWorkpieceObjective` (`thm:ext` for
the workpiece objective, `p = 2, κ = 1, V̄_r = 1`). -/
theorem sample_regWorkpiece_min :
    ∃ φBar : DensityField sampleElasticDomain,
      ∃ hφBar : φBar ∈ admissibleDesignSet sampleElasticDomain 1,
      IsMinOn (regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction 0 0
          (workpieceObar 1))
        (admissibleDesignSet sampleElasticDomain 1) φBar ∧
      workpieceObjective 1
          (regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeS 0 sampleTraction 0 ((mem_admissibleDesignSet_iff _).mp hφBar).1)
          (regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeR sampleEpsStar sampleTraction 0
            ((mem_admissibleDesignSet_iff _).mp hφBar).1) =
        sInf ((regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
            sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction
            0 0 (workpieceObar 1)) ''
          admissibleDesignSet sampleElasticDomain 1) :=
  exists_isMinOn_regWorkpieceObjective sampleElasticDomain sampleFilterKernel (p := 2)
    (by norm_num) (by norm_num) (by norm_num) sampleHookeS sampleHookeS sampleHookeR sampleEpsStar
    sampleTraction

/-- Joint intended-domain instantiation of `exists_isMinOn_regWorkOfActuation`. -/
theorem sample_regWorkOfActuation_min :
    ∃ φBar : DensityField sampleElasticDomain,
      ∃ hφBar : φBar ∈ admissibleDesignSet sampleElasticDomain 1,
      IsMinOn (regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction 0 0
          fun c ↦ workOfActuation c.1 c.2)
        (admissibleDesignSet sampleElasticDomain 1) φBar ∧
      workOfActuation
          (regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeS 0 sampleTraction 0 ((mem_admissibleDesignSet_iff _).mp hφBar).1)
          (regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeR sampleEpsStar sampleTraction 0
            ((mem_admissibleDesignSet_iff _).mp hφBar).1) =
        sInf ((regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
            sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction
            0 0 fun c ↦ workOfActuation c.1 c.2) ''
          admissibleDesignSet sampleElasticDomain 1) :=
  exists_isMinOn_regWorkOfActuation sampleElasticDomain sampleFilterKernel (p := 2)
    (by norm_num) (by norm_num) sampleHookeS sampleHookeS sampleHookeR sampleEpsStar
    sampleTraction 0

/-- Joint intended-domain instantiation of `exists_isMinOn_regBlockingRatio`. -/
theorem sample_regBlockingRatio_min :
    ∃ φBar : DensityField sampleElasticDomain,
      ∃ hφBar : φBar ∈ admissibleDesignSet sampleElasticDomain 1,
      IsMinOn (regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction 0 0
          blockingObar)
        (admissibleDesignSet sampleElasticDomain 1) φBar ∧
      blockingObar
          (regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeS 0 sampleTraction 0 ((mem_admissibleDesignSet_iff _).mp hφBar).1,
           regCompliance sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) sampleHookeS
            sampleHookeR sampleEpsStar sampleTraction 0
            ((mem_admissibleDesignSet_iff _).mp hφBar).1) =
        sInf ((regObjective sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
            sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction sampleTraction
            0 0 blockingObar) ''
          admissibleDesignSet sampleElasticDomain 1) :=
  exists_isMinOn_regBlockingRatio sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
    (by norm_num) sampleHookeS sampleHookeS sampleHookeR sampleEpsStar sampleTraction
    sampleTraction_ne_zero_on_testSpace

/-- Joint intended-domain instantiation of `exists_isMaxOn_regSpringForce`. -/
theorem sample_regSpringForce_max :
    ∃ φBar : DensityField sampleElasticDomain,
      φBar ∈ admissibleDesignSet sampleElasticDomain 1 ∧
      IsMaxOn (regSpringForce sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeR sampleEpsStar sampleTraction 1)
        (admissibleDesignSet sampleElasticDomain 1) φBar :=
  exists_isMaxOn_regSpringForce sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
    (by norm_num) (by norm_num) sampleHookeS sampleHookeR sampleEpsStar sampleTraction

/-- Joint intended-domain instantiation of `hasDerivAt_adjointSensitivity_of_interior` for a
constant interior design `φ = 1/4`, perturbation `dφ = 1/8`, and SIMP exponent `p = 2`. -/
theorem sample_adjointSensitivity :
    let φ := DensityField.const sampleElasticDomain (1 / 4)
    let dφ := DensityField.const sampleElasticDomain (1 / 8)
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
        φ y ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [DensityField.coeFn_const sampleElasticDomain (1 / 4)] with y hy
      rw [hy, Function.const_apply]
      norm_num
    let u₁ : ℝ → TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom := fun t ↦
      @dite _ (∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
          (φ + t • dφ) y ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun ht ↦ regEquilibrium sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeS 0 sampleTraction 0 ht)
        (fun _ ↦ 0)
    let u₂ : ℝ → TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom := fun t ↦
      @dite _ (∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
          (φ + t • dφ) y ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun ht ↦ regEquilibrium sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
          sampleHookeS sampleHookeR sampleEpsStar sampleTraction 0 ht)
        (fun _ ↦ 0)
    let Dobj : StrongDual ℝ (DensityField sampleElasticDomain ×
        TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom ×
        TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) :=
      (sampleElasticDomain.tractionFunctional sampleTraction).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) -
      (sampleElasticDomain.tractionFunctional sampleTraction).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    HasDerivAt (fun t ↦ Dobj (φ + t • dφ, u₁ t, u₂ t))
      (adjointSensitivityDeriv sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num)
        sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction 0 0 hφ₀ Dobj dφ)
      0 := by
  classical
  intro φ dφ hφ₀ u₁ u₂ Dobj
  have hφ_int : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
      φ y ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    filter_upwards [DensityField.coeFn_const sampleElasticDomain (1 / 4)] with y hy
    rw [hy, Function.const_apply]
    norm_num
  have hdφ_bdd : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
      |dφ y| ≤ (1 / 8 : ℝ) := by
    filter_upwards [DensityField.coeFn_const sampleElasticDomain (1 / 8)] with y hy
    rw [hy, Function.const_apply]
    norm_num
  exact hasDerivAt_adjointSensitivity_of_interior sampleElasticDomain sampleFilterKernel
    (p := 2) (by norm_num) sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar sampleTraction 0 0
    (by norm_num) (by norm_num) hφ_int hdφ_bdd
    (fun t ht ↦ by dsimp only [u₁]; rw [dite_eq_left])
    (fun t ht ↦ by dsimp only [u₂]; rw [dite_eq_left])
    (fun q₁ q₂ q₃ ↦ Dobj (q₁, q₂, q₃)) Dobj Dobj.hasFDerivAt

private lemma sampleVoid_vr_nonneg : 0 ≤ sampleElasticDomain.vol / 4 :=
  div_nonneg sampleElasticDomain.vol_nonneg (by norm_num)

private lemma sampleVoid_vr_le :
    (1 / 4 : ℝ) * sampleElasticDomain.vol ≤ sampleElasticDomain.vol / 2 := by
  linarith [sampleElasticDomain.vol_nonneg]

/-- Joint intended-domain instantiation of `exists_isMinOn_voidBlockingRatio_relaxed`. -/
theorem sample_voidBlockingRatio_relaxed_min :
    ∃ qBar ∈ admissibleVoidRelaxedSet sampleElasticDomain (1 / 4) (sampleElasticDomain.vol / 4)
        (sampleElasticDomain.vol / 2),
      IsMinOn (voidObjective sampleElasticDomain sampleFilterKernel (p := 2) (ρMin := 1 / 4)
          (cF := sampleFilterLowerBound) (by norm_num) (by norm_num) sampleFilterLowerBound_pos
          sampleFilterKernel_conv_one_ge sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar
          sampleTraction sampleTraction 0 0 blockingObar)
        (admissibleVoidRelaxedSet sampleElasticDomain (1 / 4) (sampleElasticDomain.vol / 4)
          (sampleElasticDomain.vol / 2)) qBar :=
  exists_isMinOn_voidBlockingRatio_relaxed sampleElasticDomain sampleFilterKernel (by norm_num)
    (by norm_num) (by norm_num) sampleFilterLowerBound_pos sampleFilterKernel_conv_one_ge
    sampleVoid_vr_nonneg sampleVoid_vr_le sampleHookeS sampleHookeS sampleHookeR sampleEpsStar
    sampleTraction sampleTraction_ne_zero_on_testSpace

/-- Joint intended-domain instantiation of `exists_isMinOn_voidBlockingRatio_filtered`. -/
theorem sample_voidBlockingRatio_filtered_min :
    ∃ qBar ∈ admissibleVoidFilteredSet sampleElasticDomain sampleFilterKernel (1 / 4)
        (sampleElasticDomain.vol / 4) (sampleElasticDomain.vol / 2),
      IsMinOn (voidObjective sampleElasticDomain sampleFilterKernel (p := 2) (ρMin := 1 / 4)
          (cF := sampleFilterLowerBound) (by norm_num) (by norm_num) sampleFilterLowerBound_pos
          sampleFilterKernel_conv_one_ge sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar
          sampleTraction sampleTraction 0 0 blockingObar)
        (admissibleVoidFilteredSet sampleElasticDomain sampleFilterKernel (1 / 4)
          (sampleElasticDomain.vol / 4) (sampleElasticDomain.vol / 2)) qBar :=
  exists_isMinOn_voidBlockingRatio_filtered sampleElasticDomain sampleFilterKernel (by norm_num)
    (by norm_num) (by norm_num) sampleFilterLowerBound_pos sampleFilterKernel_conv_one_ge
    sampleVoid_vr_nonneg sampleVoid_vr_le sampleHookeS sampleHookeS sampleHookeR sampleEpsStar
    sampleTraction sampleTraction_ne_zero_on_testSpace

/-- Joint intended-domain instantiation of `exists_isMinOn_voidBlockingRatio_linear`. -/
theorem sample_voidBlockingRatio_linear_min :
    ∃ qBar ∈ admissibleVoidLinearSet sampleElasticDomain (1 / 4) (sampleElasticDomain.vol / 4)
        (sampleElasticDomain.vol / 2),
      IsMinOn (voidObjective sampleElasticDomain sampleFilterKernel (p := 2) (ρMin := 1 / 4)
          (cF := sampleFilterLowerBound) (by norm_num) (by norm_num) sampleFilterLowerBound_pos
          sampleFilterKernel_conv_one_ge sampleHookeS sampleHookeS sampleHookeR 0 sampleEpsStar
          sampleTraction sampleTraction 0 0 blockingObar)
        (admissibleVoidLinearSet sampleElasticDomain (1 / 4) (sampleElasticDomain.vol / 4)
          (sampleElasticDomain.vol / 2)) qBar :=
  exists_isMinOn_voidBlockingRatio_linear sampleElasticDomain sampleFilterKernel (by norm_num)
    (by norm_num) (by norm_num) sampleFilterLowerBound_pos sampleFilterKernel_conv_one_ge
    sampleVoid_vr_nonneg sampleVoid_vr_le sampleHookeS sampleHookeS sampleHookeR sampleEpsStar
    sampleTraction sampleTraction_ne_zero_on_testSpace

end JointInstantiations

end Papers.arxiv_2107_08895
