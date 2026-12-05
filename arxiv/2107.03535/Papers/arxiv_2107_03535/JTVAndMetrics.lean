module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Joint Total Variation Regularization and Evaluation Metrics for Dual-Energy Tomography

Formalization of Sections 4 and 5 of Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö,
Samuli Siltanen, and Filippo Zanetti, *Material-separating regularizer for multi-energy X-ray
tomography* (`main.tex`, `arXiv:2107.03535`), built solely over
`Mathlib`.

## Main declarations

- **Column-major pixel bijection** (Section 4, lines 834–838): `Papers.arxiv_2107_03535.pixelEquiv`,
  `pixelEquiv_def`, `pixelEquiv_apply_val`, `pixelEquiv_symm_apply_fst_val`,
  `pixelEquiv_symm_apply_snd_val`.
- **Finite difference matrices and invertibility** (Section 4, lines 830–844):
  `Papers.arxiv_2107_03535.horizDiffMatrix`, `horizDiffMatrix_def`,
  `Papers.arxiv_2107_03535.vertDiffMatrix`, `vertDiffMatrix_def`, `horizDiffMatrix_mulVec_pixel`,
  `vertDiffMatrix_mulVec_pixel`, `horizDiffMatrix_mulVec_injective`,
  `vertDiffMatrix_mulVec_injective`, `isUnit_horizDiffMatrix`, `isUnit_vertDiffMatrix`.
- **Discrete JTV, rounded TV smoothing, and minimizer existence** (Section 4, lines 873–893):
  `Papers.arxiv_2107_03535.discreteJTV`, `discreteJTV_def`, `discreteJTV_nonneg`,
  `convexOn_discreteJTV`, `continuous_discreteJTV`, `exists_pos_mul_norm_le_discreteJTV`,
  `roundedAbs`, `roundedAbs_def`, `smoothDiscreteJTV`,
  `smoothDiscreteJTV_def`, `contDiff_roundedAbs`, `contDiff_smoothDiscreteJTV`,
  `abs_roundedAbs_sub_abs_le`, `abs_smoothDiscreteJTV_sub_discreteJTV_le`,
  `tendsto_smoothDiscreteJTV`, `Papers.arxiv_2107_03535.jtvVariationalFunctional`,
  `jtvVariationalFunctional_def`, `convexOn_jtvVariationalFunctional`,
  `continuous_jtvVariationalFunctional`, `exists_isMinOn_jtvVariationalFunctional`.
- **Reconstruction quality and segmentation metrics** (Section 5, lines 942–968):
  `Papers.arxiv_2107_03535.relL2Error`, `relL2Error_def`, `relL2Error_nonneg`,
  `relL2Error_eq_zero_iff`, `relL2Error_smul`, `Papers.arxiv_2107_03535.geomMeanError`,
  `geomMeanError_def`, `geomMeanError_nonneg`, `geomMeanError_sq`, `geomMeanError_comm`,
  `geomMeanError_mono`, `Papers.arxiv_2107_03535.nnzCount`, `nnzCount_def`, `nnzCount_le_card`,
  `Papers.arxiv_2107_03535.whitePixelRatio`, `whitePixelRatio_def`, `whitePixelRatio_nonneg`,
  `whitePixelRatio_le_one`, `Papers.arxiv_2107_03535.thresholdSegment`, `thresholdSegment_def`,
  `thresholdSegment_apply`, `thresholdSegment_eq_one_of_gt`, `thresholdSegment_eq_zero_of_lt`,
  `thresholdSegment_zero_or_one`, `nnzCount_thresholdSegment`.

## Source correspondence

- `main.tex`, Section 4 (lines 830–893):
  column-major pixel indexing (`ℓ - 1 = (m - 1) N + (k - 1)`), difference matrices `L_H` and
  `L_V`, variational problem `g̃_γ` (Equation (30)), discrete JTV (Equation (31)),
  and rounded absolute value `|x|_κ = √(x² + κ)`.
- `main.tex`, Section 5 (lines 942–968):
  relative `L_2`-error, geometric mean error `E_mean = √(E₁ E₂)`, white-pixel
  ratio via `nnz`, and thresholding segmentation.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2107_03535

/-! ### Column-major pixel bijection -/

/-- Column-major bijection between `N × N` pixel coordinates `(k, m)` (row `k`, column `m`)
and flattened vector indices in `Fin (N * N)` via `m * N + k`. -/
def pixelEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) where
  toFun p := ⟨p.2.val * N + p.1.val, by
    calc p.2.val * N + p.1.val
      _ < p.2.val * N + N := Nat.add_lt_add_left p.1.isLt _
      _ = (p.2.val + 1) * N := (Nat.succ_mul p.2.val N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N p.2.isLt⟩
  invFun l :=
    have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by have hlt := l.isLt; simp [h] at hlt
    (⟨l.val % N, Nat.mod_lt l.val hN⟩, ⟨l.val / N, Nat.div_lt_of_lt_mul l.isLt⟩)
  left_inv p := by
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
    ext
    · dsimp; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv l := by ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod]

/-- Definitional formula for `pixelEquiv`. -/
theorem pixelEquiv_def (N : ℕ) (p : Fin N × Fin N) :
    (pixelEquiv N p).val = p.2.val * N + p.1.val := rfl

@[simp, grind =]
theorem pixelEquiv_apply_val (N : ℕ) (p : Fin N × Fin N) :
    (pixelEquiv N p).val = p.2.val * N + p.1.val := rfl

@[simp, grind =]
theorem pixelEquiv_symm_apply_fst_val (N : ℕ) (l : Fin (N * N)) :
    ((pixelEquiv N).symm l).1.val = l.val % N := rfl

@[simp, grind =]
theorem pixelEquiv_symm_apply_snd_val (N : ℕ) (l : Fin (N * N)) :
    ((pixelEquiv N).symm l).2.val = l.val / N := rfl

/-! ### Finite difference matrices `L_H`, `L_V` and invertibility -/

/-- Horizontal forward-difference matrix `L_H` on `N × N` images vectorized in column-major order,
with zero Dirichlet boundary condition past column `N - 1`. -/
noncomputable def horizDiffMatrix (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun i j ↦
    let p := (pixelEquiv N).symm i
    let q := (pixelEquiv N).symm j
    (if h : p.2.val + 1 < N then
      if q = (p.1, ⟨p.2.val + 1, h⟩) then (1 : ℝ) else 0
    else 0) - (if q = p then (1 : ℝ) else 0)

/-- Definitional entry formula for `horizDiffMatrix`. -/
theorem horizDiffMatrix_def (N : ℕ) (i j : Fin (N * N)) :
    horizDiffMatrix N i j =
      let p := (pixelEquiv N).symm i
      let q := (pixelEquiv N).symm j
      (if h : p.2.val + 1 < N then
        if q = (p.1, ⟨p.2.val + 1, h⟩) then (1 : ℝ) else 0
      else 0) - (if q = p then (1 : ℝ) else 0) := rfl

/-- Vertical forward-difference matrix `L_V` on `N × N` images vectorized in column-major order,
with zero Dirichlet boundary condition past row `N - 1`. -/
noncomputable def vertDiffMatrix (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun i j ↦
    let p := (pixelEquiv N).symm i
    let q := (pixelEquiv N).symm j
    (if h : p.1.val + 1 < N then
      if q = (⟨p.1.val + 1, h⟩, p.2) then (1 : ℝ) else 0
    else 0) - (if q = p then (1 : ℝ) else 0)

/-- Definitional entry formula for `vertDiffMatrix`. -/
theorem vertDiffMatrix_def (N : ℕ) (i j : Fin (N * N)) :
    vertDiffMatrix N i j =
      let p := (pixelEquiv N).symm i
      let q := (pixelEquiv N).symm j
      (if h : p.1.val + 1 < N then
        if q = (⟨p.1.val + 1, h⟩, p.2) then (1 : ℝ) else 0
      else 0) - (if q = p then (1 : ℝ) else 0) := rfl

/-- Exact pixel-coordinate action of `horizDiffMatrix N` with zero boundary past column `N - 1`. -/
theorem horizDiffMatrix_mulVec_pixel (N : ℕ) (f : Fin (N * N) → ℝ) (k m : Fin N) :
    (horizDiffMatrix N *ᵥ f) (pixelEquiv N (k, m)) =
      (if h : m.val + 1 < N then f (pixelEquiv N (k, ⟨m.val + 1, h⟩)) else 0) -
        f (pixelEquiv N (k, m)) := by
  change (∑ j : Fin (N * N), horizDiffMatrix N (pixelEquiv N (k, m)) j * f j) = _
  rw [← (pixelEquiv N).sum_comp]
  simp only [horizDiffMatrix_def, Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hm : m.val + 1 < N
  · simp only [hm, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  · simp only [hm, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- Exact pixel-coordinate action of `vertDiffMatrix N` with zero boundary past row `N - 1`. -/
theorem vertDiffMatrix_mulVec_pixel (N : ℕ) (f : Fin (N * N) → ℝ) (k m : Fin N) :
    (vertDiffMatrix N *ᵥ f) (pixelEquiv N (k, m)) =
      (if h : k.val + 1 < N then f (pixelEquiv N (⟨k.val + 1, h⟩, m)) else 0) -
        f (pixelEquiv N (k, m)) := by
  change (∑ j : Fin (N * N), vertDiffMatrix N (pixelEquiv N (k, m)) j * f j) = _
  rw [← (pixelEquiv N).sum_comp]
  simp only [vertDiffMatrix_def, Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hk : k.val + 1 < N
  · simp only [hk, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  · simp only [hk, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- Multiplication by `horizDiffMatrix N` is injective for every grid size `N : ℕ`. -/
theorem horizDiffMatrix_mulVec_injective (N : ℕ) :
    Function.Injective (horizDiffMatrix N).mulVec := by
  intro f g hfg
  have hv : horizDiffMatrix N *ᵥ (f - g) = 0 := by rw [Matrix.mulVec_sub, hfg, sub_self]
  have hzero : ∀ d : ℕ, ∀ k m : Fin N, N - 1 - m.val = d →
      (f - g) (pixelEquiv N (k, m)) = 0 := by
    intro d; induction d with
    | zero =>
      intro k m hd; have := m.isLt
      have hrow := congrFun hv (pixelEquiv N (k, m))
      rw [horizDiffMatrix_mulVec_pixel, Pi.zero_apply] at hrow
      have hnot : ¬ m.val + 1 < N := by omega
      simpa only [hnot, ↓reduceDIte, zero_sub, neg_eq_zero] using hrow
    | succ d ih =>
      intro k m hd; have := m.isLt
      have hrow := congrFun hv (pixelEquiv N (k, m))
      rw [horizDiffMatrix_mulVec_pixel, Pi.zero_apply] at hrow
      have hm : m.val + 1 < N := by omega
      simpa only [hm, ↓reduceDIte, ih k ⟨m.val + 1, hm⟩ (by dsimp; omega), zero_sub,
        neg_eq_zero] using hrow
  ext l
  have hsub := hzero (N - 1 - ((pixelEquiv N).symm l).2.val)
    ((pixelEquiv N).symm l).1 ((pixelEquiv N).symm l).2 rfl
  rwa [(pixelEquiv N).apply_symm_apply l, Pi.sub_apply, sub_eq_zero] at hsub

/-- Multiplication by `vertDiffMatrix N` is injective for every grid size `N : ℕ`. -/
theorem vertDiffMatrix_mulVec_injective (N : ℕ) :
    Function.Injective (vertDiffMatrix N).mulVec := by
  intro f g hfg
  have hv : vertDiffMatrix N *ᵥ (f - g) = 0 := by rw [Matrix.mulVec_sub, hfg, sub_self]
  have hzero : ∀ d : ℕ, ∀ k m : Fin N, N - 1 - k.val = d →
      (f - g) (pixelEquiv N (k, m)) = 0 := by
    intro d; induction d with
    | zero =>
      intro k m hd; have := k.isLt
      have hrow := congrFun hv (pixelEquiv N (k, m))
      rw [vertDiffMatrix_mulVec_pixel, Pi.zero_apply] at hrow
      have hnot : ¬ k.val + 1 < N := by omega
      simpa only [hnot, ↓reduceDIte, zero_sub, neg_eq_zero] using hrow
    | succ d ih =>
      intro k m hd; have := k.isLt
      have hrow := congrFun hv (pixelEquiv N (k, m))
      rw [vertDiffMatrix_mulVec_pixel, Pi.zero_apply] at hrow
      have hk : k.val + 1 < N := by omega
      simpa only [hk, ↓reduceDIte, ih ⟨k.val + 1, hk⟩ m (by dsimp; omega), zero_sub,
        neg_eq_zero] using hrow
  ext l
  have hsub := hzero (N - 1 - ((pixelEquiv N).symm l).1.val)
    ((pixelEquiv N).symm l).1 ((pixelEquiv N).symm l).2 rfl
  rwa [(pixelEquiv N).apply_symm_apply l, Pi.sub_apply, sub_eq_zero] at hsub

/-- The horizontal difference matrix `horizDiffMatrix N` is invertible for every `N : ℕ`. -/
theorem isUnit_horizDiffMatrix (N : ℕ) : IsUnit (horizDiffMatrix N) :=
  Matrix.mulVec_injective_iff_isUnit.mp (horizDiffMatrix_mulVec_injective N)

/-- The vertical difference matrix `vertDiffMatrix N` is invertible for every `N : ℕ`. -/
theorem isUnit_vertDiffMatrix (N : ℕ) : IsUnit (vertDiffMatrix N) :=
  Matrix.mulVec_injective_iff_isUnit.mp (vertDiffMatrix_mulVec_injective N)

/-! ### Discrete JTV, rounded TV smoothing, and minimizer existence -/

/-- Discrete anisotropic Joint Total Variation (JTV) regularizer summing horizontal and vertical
forward-difference magnitudes across both material channels. -/
noncomputable def discreteJTV (N : ℕ) (g : Fin 2 × Fin (N * N) → ℝ) : ℝ :=
  ∑ l : Fin (N * N),
    (|(horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| +
     |(vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| +
     |(horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l| +
     |(vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l|)

/-- Definitional formula for `discreteJTV`. -/
theorem discreteJTV_def (N : ℕ) (g : Fin 2 × Fin (N * N) → ℝ) :
    discreteJTV N g =
      ∑ l : Fin (N * N),
        (|(horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| +
         |(vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| +
         |(horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l| +
         |(vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l|) := rfl

/-- The discrete JTV regularizer is everywhere non-negative. -/
theorem discreteJTV_nonneg (N : ℕ) (g : Fin 2 × Fin (N * N) → ℝ) : 0 ≤ discreteJTV N g :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private def blockMulVecCoord (N : ℕ) (M : Matrix (Fin (N * N)) (Fin (N * N)) ℝ)
    (b : Fin 2) (l : Fin (N * N)) : (Fin 2 × Fin (N * N) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (M *ᵥ fun j ↦ g (b, j)) l
  map_add' g₁ g₂ := by
    have hfun : (fun j ↦ (g₁ + g₂) (b, j)) = (fun j ↦ g₁ (b, j)) + (fun j ↦ g₂ (b, j)) := rfl
    rw [hfun, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c g := by
    have hfun : (fun j ↦ (c • g) (b, j)) = c • (fun j ↦ g (b, j)) := rfl
    rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]

private lemma convexOn_abs_blockMulVecCoord (N : ℕ)
    (M : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) (b : Fin 2) (l : Fin (N * N)) :
    ConvexOn ℝ Set.univ (fun g ↦ |blockMulVecCoord N M b l g|) := by
  simpa [Function.comp_def, Real.norm_eq_abs] using
    (convexOn_norm (E := ℝ) convex_univ).comp_linearMap (blockMulVecCoord N M b l)

private lemma continuous_blockMulVecCoord (N : ℕ)
    (M : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) (b : Fin 2) (l : Fin (N * N)) :
    Continuous (blockMulVecCoord N M b l) := by
  have hfun : (⇑(blockMulVecCoord N M b l)) =
      fun g : Fin 2 × Fin (N * N) → ℝ ↦ ∑ j, M l j * g (b, j) := rfl
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply (b, j))

private lemma convexOn_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {t : Set E} (ht : Convex ℝ t) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ t (f i)) : ConvexOn ℝ t fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 ht
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The discrete JTV regularizer is convex on the whole space. -/
theorem convexOn_discreteJTV (N : ℕ) : ConvexOn ℝ Set.univ (discreteJTV N) :=
  convexOn_sum Finset.univ convex_univ fun l _ ↦
    (((convexOn_abs_blockMulVecCoord N (horizDiffMatrix N) 0 l).add
      (convexOn_abs_blockMulVecCoord N (vertDiffMatrix N) 0 l)).add
      (convexOn_abs_blockMulVecCoord N (horizDiffMatrix N) 1 l)).add
      (convexOn_abs_blockMulVecCoord N (vertDiffMatrix N) 1 l)

/-- The discrete JTV regularizer is continuous. -/
theorem continuous_discreteJTV (N : ℕ) : Continuous (discreteJTV N) := by
  unfold discreteJTV
  refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
  exact (((continuous_blockMulVecCoord N (horizDiffMatrix N) 0 l).abs.add
    (continuous_blockMulVecCoord N (vertDiffMatrix N) 0 l).abs).add
    (continuous_blockMulVecCoord N (horizDiffMatrix N) 1 l).abs).add
    (continuous_blockMulVecCoord N (vertDiffMatrix N) 1 l).abs

/-- Coercivity of `discreteJTV N` in the Euclidean `ℓ²` norm via injectivity of
`horizDiffMatrix N`. -/
theorem exists_pos_mul_norm_le_discreteJTV (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, c * ‖WithLp.toLp 2 g‖ ≤ discreteJTV N g := by
  let T : EuclideanSpace ℝ (Fin 2 × Fin (N * N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin (N * N)) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ (horizDiffMatrix N *ᵥ fun j ↦ x (p.1, j)) p.2
      map_add' := fun x y ↦ by
        ext p
        change (horizDiffMatrix N *ᵥ ((fun j ↦ x (p.1, j)) + fun j ↦ y (p.1, j))) p.2 =
          (horizDiffMatrix N *ᵥ fun j ↦ x (p.1, j)) p.2 +
            (horizDiffMatrix N *ᵥ fun j ↦ y (p.1, j)) p.2
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext p
        change (horizDiffMatrix N *ᵥ (c • fun j ↦ x (p.1, j))) p.2 =
          c * (horizDiffMatrix N *ᵥ fun j ↦ x (p.1, j)) p.2
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro x y hxy
    have hzero : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hcomp : ∀ b : Fin 2, (fun j ↦ (x - y) (b, j)) = 0 := fun b ↦ by
      apply horizDiffMatrix_mulVec_injective N; ext l
      simpa [T] using congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin (N * N)) ↦ z (b, l)) hzero
    ext p; simpa [sub_eq_zero] using congrFun (hcomp p.1) p.2
  obtain ⟨K, hKpos, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKpos, fun g ↦ ?_⟩
  let x := WithLp.toLp 2 g
  have hc : (K : ℝ)⁻¹ * ‖x‖ ≤ ‖T x‖ :=
    (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)).mpr (ZeroHomClass.bound_of_antilipschitz T hK x)
  have hnorm_le_l1 : ‖T x‖ ≤ ∑ p : Fin 2 × Fin (N * N), |T x p| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun p ↦ |T x p|)
        (fun _ _ ↦ abs_nonneg _)
  have hl1_le_jtv : (∑ p : Fin 2 × Fin (N * N), |T x p|) ≤ discreteJTV N g := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have ha0 : 0 ≤ |(vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| := abs_nonneg _
    have ha1 : 0 ≤ |(vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l| := abs_nonneg _
    change |(horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l| +
      |(horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l| ≤ _
    linarith
  exact hc.trans (hnorm_le_l1.trans hl1_le_jtv)

/-- Rounded approximate absolute value `|x|_κ = √(x^2 + κ)`. -/
noncomputable def roundedAbs (κ x : ℝ) : ℝ := Real.sqrt (x ^ 2 + κ)

/-- Definitional formula for `roundedAbs`. -/
theorem roundedAbs_def (κ x : ℝ) : roundedAbs κ x = Real.sqrt (x ^ 2 + κ) := rfl

/-- Smooth discrete JTV functional obtained by replacing `|·|` in `discreteJTV` with
`roundedAbs κ`. -/
noncomputable def smoothDiscreteJTV (N : ℕ) (κ : ℝ) (g : Fin 2 × Fin (N * N) → ℝ) : ℝ :=
  ∑ l : Fin (N * N),
    (roundedAbs κ ((horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l) +
     roundedAbs κ ((vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l) +
     roundedAbs κ ((horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l) +
     roundedAbs κ ((vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l))

/-- Definitional formula for `smoothDiscreteJTV`. -/
theorem smoothDiscreteJTV_def (N : ℕ) (κ : ℝ) (g : Fin 2 × Fin (N * N) → ℝ) :
    smoothDiscreteJTV N κ g =
      ∑ l : Fin (N * N),
        (roundedAbs κ ((horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l) +
         roundedAbs κ ((vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l) +
         roundedAbs κ ((horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l) +
         roundedAbs κ ((vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l)) := rfl

/-- For `κ > 0`, `roundedAbs κ` is smooth of order `⊤`. -/
theorem contDiff_roundedAbs {κ : ℝ} (hκ : 0 < κ) : ContDiff ℝ ⊤ (roundedAbs κ) := by
  unfold roundedAbs
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) hκ)

private lemma contDiff_blockMulVecCoord (N : ℕ)
    (M : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) (b : Fin 2) (l : Fin (N * N)) :
    ContDiff ℝ ⊤ (blockMulVecCoord N M b l) := by
  have hfun : (⇑(blockMulVecCoord N M b l)) =
      fun g : Fin 2 × Fin (N * N) → ℝ ↦ ∑ j, M l j * g (b, j) := rfl
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) (b, j))

/-- For `κ > 0`, `smoothDiscreteJTV N κ` is smooth of order `⊤`. -/
theorem contDiff_smoothDiscreteJTV (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ⊤ (smoothDiscreteJTV N κ) := by
  unfold smoothDiscreteJTV
  refine ContDiff.sum fun l _ ↦ ?_
  exact ((((contDiff_roundedAbs hκ).comp
      (contDiff_blockMulVecCoord N (horizDiffMatrix N) 0 l)).add
    ((contDiff_roundedAbs hκ).comp
      (contDiff_blockMulVecCoord N (vertDiffMatrix N) 0 l))).add
    ((contDiff_roundedAbs hκ).comp
      (contDiff_blockMulVecCoord N (horizDiffMatrix N) 1 l))).add
    ((contDiff_roundedAbs hκ).comp
      (contDiff_blockMulVecCoord N (vertDiffMatrix N) 1 l))

/-- Uniform pointwise error bound `|roundedAbs κ x - |x|| ≤ √κ` for `κ ≥ 0`. -/
theorem abs_roundedAbs_sub_abs_le {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    |roundedAbs κ x - abs x| ≤ Real.sqrt κ := by
  have hge : |x| ≤ roundedAbs κ x := by
    rw [roundedAbs, ← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hκ)
  have hle : roundedAbs κ x ≤ |x| + Real.sqrt κ := by
    rw [roundedAbs, Real.sqrt_le_iff]
    refine ⟨add_nonneg (abs_nonneg x) (Real.sqrt_nonneg κ), ?_⟩
    have hmul : 0 ≤ 2 * |x| * Real.sqrt κ := by positivity
    calc x ^ 2 + κ
      _ = |x| ^ 2 + (Real.sqrt κ) ^ 2 := by rw [sq_abs, Real.sq_sqrt hκ]
      _ ≤ |x| ^ 2 + 2 * |x| * Real.sqrt κ + (Real.sqrt κ) ^ 2 := by linarith
      _ = (|x| + Real.sqrt κ) ^ 2 := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Uniform approximation bound between `smoothDiscreteJTV N κ` and `discreteJTV N` for `κ ≥ 0`. -/
theorem abs_smoothDiscreteJTV_sub_discreteJTV_le (N : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (g : Fin 2 × Fin (N * N) → ℝ) :
    |smoothDiscreteJTV N κ g - discreteJTV N g| ≤ 4 * (N * N : ℝ) * Real.sqrt κ := by
  rw [smoothDiscreteJTV_def, discreteJTV_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ l : Fin (N * N), _)
    _ ≤ ∑ _ : Fin (N * N), (4 * Real.sqrt κ) := Finset.sum_le_sum fun l _ ↦ by
      set a₁ := (horizDiffMatrix N *ᵥ fun j ↦ g (0, j)) l
      set a₂ := (vertDiffMatrix N *ᵥ fun j ↦ g (0, j)) l
      set a₃ := (horizDiffMatrix N *ᵥ fun j ↦ g (1, j)) l
      set a₄ := (vertDiffMatrix N *ᵥ fun j ↦ g (1, j)) l
      have hrew : (roundedAbs κ a₁ + roundedAbs κ a₂ + roundedAbs κ a₃ + roundedAbs κ a₄) -
          (|a₁| + |a₂| + |a₃| + |a₄|) = (roundedAbs κ a₁ - |a₁|) + (roundedAbs κ a₂ - |a₂|) +
            (roundedAbs κ a₃ - |a₃|) + (roundedAbs κ a₄ - |a₄|) := by ring
      rw [hrew]
      have htri : |(roundedAbs κ a₁ - |a₁|) + (roundedAbs κ a₂ - |a₂|) +
          (roundedAbs κ a₃ - |a₃|) + (roundedAbs κ a₄ - |a₄|)| ≤
          |roundedAbs κ a₁ - abs a₁| + |roundedAbs κ a₂ - abs a₂| +
          |roundedAbs κ a₃ - abs a₃| + |roundedAbs κ a₄ - abs a₄| := by
        grw [abs_add_le, abs_add_le, abs_add_le]
      linarith [abs_roundedAbs_sub_abs_le hκ a₁, abs_roundedAbs_sub_abs_le hκ a₂,
        abs_roundedAbs_sub_abs_le hκ a₃, abs_roundedAbs_sub_abs_le hκ a₄]
    _ = 4 * (N * N : ℝ) * Real.sqrt κ := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- As `κ → 0⁺`, `smoothDiscreteJTV N κ g` converges to `discreteJTV N g`. -/
theorem tendsto_smoothDiscreteJTV (N : ℕ) (g : Fin 2 × Fin (N * N) → ℝ) :
    Filter.Tendsto (fun κ ↦ smoothDiscreteJTV N κ g) (𝓝[>] 0) (𝓝 (discreteJTV N g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Filter.Tendsto (fun κ : ℝ ↦ 4 * (N * N : ℝ) * Real.sqrt κ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul (4 * (N * N : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [Real.norm_eq_abs]
  exact abs_smoothDiscreteJTV_sub_discreteJTV_le N (le_of_lt hκ) g

/-- The JTV-regularized tomography variational objective
`‖m - 𝒜 g‖₂² + γ · discreteJTV N g`. -/
noncomputable def jtvVariationalFunctional {ιM : Type*} [Fintype ιM] (N : ℕ)
    (𝒜 : Matrix ιM (Fin 2 × Fin (N * N)) ℝ) (m : ιM → ℝ) (γ : ℝ)
    (g : Fin 2 × Fin (N * N) → ℝ) : ℝ :=
  (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) + γ * discreteJTV N g

/-- Definitional formula for `jtvVariationalFunctional`. -/
theorem jtvVariationalFunctional_def {ιM : Type*} [Fintype ιM] (N : ℕ)
    (𝒜 : Matrix ιM (Fin 2 × Fin (N * N)) ℝ) (m : ιM → ℝ) (γ : ℝ)
    (g : Fin 2 × Fin (N * N) → ℝ) :
    jtvVariationalFunctional N 𝒜 m γ g =
      (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) + γ * discreteJTV N g := rfl

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

/-- For `γ ≥ 0`, `jtvVariationalFunctional N 𝒜 m γ` is convex on the whole space. -/
theorem convexOn_jtvVariationalFunctional {ιM : Type*} [Fintype ιM] (N : ℕ)
    (𝒜 : Matrix ιM (Fin 2 × Fin (N * N)) ℝ) (m : ιM → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (jtvVariationalFunctional N 𝒜 m γ) := by
  let F : (Fin 2 × Fin (N * N) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ ιM :=
    { toFun := fun g ↦ WithLp.toLp 2 (m - 𝒜 *ᵥ g)
      linear := -(WithLp.linearEquiv 2 ℝ (ιM → ℝ)).symm.toLinearMap ∘ₗ 𝒜.mulVecLin
      map_vadd' := fun g v ↦ by
        ext i; change m i - (𝒜 *ᵥ (v + g)) i = (-(𝒜 *ᵥ v) i) + (m i - (𝒜 *ᵥ g) i)
        rw [Matrix.mulVec_add, Pi.add_apply]; ring }
  have hdata : ConvexOn ℝ Set.univ fun g ↦ (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) := by
    have hsq := ConvexOn.pow (convexOn_norm (E := EuclideanSpace ℝ ιM) convex_univ)
      (fun _ _ ↦ norm_nonneg _) 2
    simpa only [Set.preimage_univ, Function.comp_def, Pi.pow_apply, F, AffineMap.coe_mk,
      ← dotProduct_self_eq_norm_sq] using hsq.comp_affineMap F
  have hreg := (convexOn_discreteJTV N).smul hγ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hd := hdata.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hr := hreg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hd hr ⊢
  simpa only [jtvVariationalFunctional_def] using (add_le_add hd hr).trans_eq (by ring)

/-- `jtvVariationalFunctional N 𝒜 m γ` is continuous. -/
theorem continuous_jtvVariationalFunctional {ιM : Type*} [Fintype ιM] (N : ℕ)
    (𝒜 : Matrix ιM (Fin 2 × Fin (N * N)) ℝ) (m : ιM → ℝ) (γ : ℝ) :
    Continuous (jtvVariationalFunctional N 𝒜 m γ) := by
  unfold jtvVariationalFunctional
  have hdata : Continuous fun g : Fin 2 × Fin (N * N) → ℝ ↦
      (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) := by
    simp only [dotProduct, Pi.sub_apply, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hcomp : Continuous fun g : Fin 2 × Fin (N * N) → ℝ ↦ m i - ∑ j, 𝒜 i j * g j :=
      continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j))
    exact hcomp.mul hcomp
  exact hdata.add ((continuous_discreteJTV N).const_smul γ)

/-- For `γ > 0`, `jtvVariationalFunctional N 𝒜 m γ` attains a minimum on the non-negative cone
`{g | ∀ i, 0 ≤ g i}`. -/
theorem exists_isMinOn_jtvVariationalFunctional {ιM : Type*} [Fintype ιM] (N : ℕ)
    (𝒜 : Matrix ιM (Fin 2 × Fin (N * N)) ℝ) (m : ιM → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ g ∈ {g | ∀ i, 0 ≤ g i},
      IsMinOn (jtvVariationalFunctional N 𝒜 m γ) {g | ∀ i, 0 ≤ g i} g := by
  obtain ⟨c, hcpos, hcoer⟩ := exists_pos_mul_norm_le_discreteJTV N
  set J := jtvVariationalFunctional N 𝒜 m γ
  set S : Set (Fin 2 × Fin (N * N) → ℝ) := {g | ∀ i, 0 ≤ g i}
  have hJ0_nonneg : 0 ≤ J 0 := by
    change 0 ≤ jtvVariationalFunctional N 𝒜 m γ 0
    rw [jtvVariationalFunctional_def, dotProduct_self_eq_norm_sq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hγ.le (discreteJTV_nonneg N 0))
  have hJ_coer : ∀ g, (γ * c) * ‖g‖ ≤ J g := fun g ↦ by
    have hsup_le_l2 : ‖g‖ ≤ ‖WithLp.toLp 2 g‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
      rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]; refine Real.le_sqrt_of_sq_le ?_
      simpa only [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun j ↦ ‖WithLp.toLp 2 g j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hgc : γ * c * ‖g‖ ≤ γ * discreteJTV N g := by
      calc γ * c * ‖g‖
        _ ≤ γ * (c * ‖WithLp.toLp 2 g‖) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup_le_l2 hcpos.le) hγ.le
        _ ≤ γ * discreteJTV N g := mul_le_mul_of_nonneg_left (hcoer g) hγ.le
    have hdata_nonneg : 0 ≤ (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) := by
      rw [dotProduct_self_eq_norm_sq]; exact sq_nonneg _
    exact hgc.trans (le_add_of_nonneg_left hdata_nonneg)
  have hgc_pos : 0 < γ * c := mul_pos hγ hcpos
  set R : ℝ := J 0 / (γ * c)
  have hS_closed : IsClosed S := by
    have hSeq : S = ⋂ i, (fun g : Fin 2 × Fin (N * N) → ℝ ↦ g i) ⁻¹' Set.Ici 0 := by
      ext g; simp [S]
    rw [hSeq]; exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
  let K : Set (Fin 2 × Fin (N * N) → ℝ) := S ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R).inter_left hS_closed
  have h0_mem_K : (0 : Fin 2 × Fin (N * N) → ℝ) ∈ K :=
    ⟨fun _ ↦ le_rfl, Metric.mem_closedBall_self (div_nonneg hJ0_nonneg hgc_pos.le)⟩
  obtain ⟨gstar, hgstar_K, hgstar_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem_K⟩
    (continuous_jtvVariationalFunctional N 𝒜 m γ).continuousOn
  refine ⟨gstar, hgstar_K.1, fun g hgS ↦ ?_⟩
  by_cases hgB : g ∈ Metric.closedBall 0 R
  · exact hgstar_min ⟨hgS, hgB⟩
  · have hlt : R < ‖g‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hgB
    have hJ0_lt : J 0 < J g := by
      calc J 0
        _ = (γ * c) * R := (mul_div_cancel₀ _ hgc_pos.ne').symm
        _ < (γ * c) * ‖g‖ := mul_lt_mul_of_pos_left hlt hgc_pos
        _ ≤ J g := hJ_coer g
    exact (hgstar_min h0_mem_K).trans hJ0_lt.le

/-! ### Section 5 quality and segmentation metrics -/

/-- Relative `L²` reconstruction error `‖phantom - recon‖₂ / ‖phantom‖₂`. -/
noncomputable def relL2Error {ι : Type*} [Fintype ι] (phantom recon : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (phantom - recon)‖ / ‖WithLp.toLp 2 phantom‖

/-- Definitional formula for `relL2Error`. -/
theorem relL2Error_def {ι : Type*} [Fintype ι] (phantom recon : ι → ℝ) :
    relL2Error phantom recon = ‖WithLp.toLp 2 (phantom - recon)‖ / ‖WithLp.toLp 2 phantom‖ := rfl

/-- `relL2Error` is always non-negative. -/
theorem relL2Error_nonneg {ι : Type*} [Fintype ι] (phantom recon : ι → ℝ) :
    0 ≤ relL2Error phantom recon := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero phantom, `relL2Error phantom recon = 0` if and only if `recon = phantom`. -/
theorem relL2Error_eq_zero_iff {ι : Type*} [Fintype ι] {phantom recon : ι → ℝ}
    (hφ : phantom ≠ 0) : relL2Error phantom recon = 0 ↔ recon = phantom := by
  have hnorm_pos : ‖WithLp.toLp 2 phantom‖ ≠ 0 := fun h0 ↦
    hφ (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  rw [relL2Error, div_eq_zero_iff, or_iff_left hnorm_pos, norm_eq_zero]
  exact ⟨fun h ↦ (sub_eq_zero.mp (congrArg WithLp.ofLp h)).symm, fun h ↦ by subst h; simp⟩

/-- Scale invariance of `relL2Error` under nonzero scalar multiplication when `phantom ≠ 0`. -/
theorem relL2Error_smul {ι : Type*} [Fintype ι] {phantom recon : ι → ℝ}
    (hφ : phantom ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    relL2Error (c • phantom) (c • recon) = relL2Error phantom recon := by
  have hnorm1 : ‖WithLp.toLp 2 phantom‖ ≠ 0 := fun h0 ↦
    hφ (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  have hnorm2 : ‖WithLp.toLp 2 (c • phantom)‖ ≠ 0 := fun h0 ↦
    smul_ne_zero hc hφ (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  rw [relL2Error_def, relL2Error_def, div_eq_div_iff hnorm2 hnorm1]
  have hsub : c • phantom - c • recon = c • (phantom - recon) := (smul_sub c phantom recon).symm
  rw [hsub, WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul]; ring

/-- Geometric mean of two error quantities `√(E₁ * E₂)`. -/
noncomputable def geomMeanError (E₁ E₂ : ℝ) : ℝ := Real.sqrt (E₁ * E₂)

/-- Definitional formula for `geomMeanError`. -/
theorem geomMeanError_def (E₁ E₂ : ℝ) : geomMeanError E₁ E₂ = Real.sqrt (E₁ * E₂) := rfl

/-- `geomMeanError` is always non-negative. -/
theorem geomMeanError_nonneg (E₁ E₂ : ℝ) : 0 ≤ geomMeanError E₁ E₂ := Real.sqrt_nonneg _

/-- Squaring `geomMeanError E₁ E₂` recovers `E₁ * E₂` when both arguments are non-negative. -/
theorem geomMeanError_sq {E₁ E₂ : ℝ} (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    geomMeanError E₁ E₂ ^ 2 = E₁ * E₂ := Real.sq_sqrt (mul_nonneg h₁ h₂)

/-- `geomMeanError` is symmetric in its two arguments. -/
theorem geomMeanError_comm (E₁ E₂ : ℝ) : geomMeanError E₁ E₂ = geomMeanError E₂ E₁ := by
  rw [geomMeanError_def, geomMeanError_def, mul_comm]

/-- `geomMeanError` is monotone in non-negative arguments. -/
theorem geomMeanError_mono {E₁ E₂ F₁ F₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (h₁ : E₁ ≤ F₁) (h₂ : E₂ ≤ F₂) : geomMeanError E₁ E₂ ≤ geomMeanError F₁ F₂ :=
  Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ hE₂ (hE₁.trans h₁))

/-- Number of nonzero entries (`nnz`) of a finite real-valued array. -/
noncomputable def nnzCount {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ v i ≠ 0).card

/-- Definitional formula for `nnzCount`. -/
theorem nnzCount_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    nnzCount v = (by
      classical
      exact (Finset.univ.filter fun i ↦ v i ≠ 0).card) := rfl

/-- `nnzCount v` is bounded above by the total number of indices. -/
theorem nnzCount_le_card {ι : Type*} [Fintype ι] (v : ι → ℝ) : nnzCount v ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Ratio of nonzero (white) pixels to the total `N * N` pixels. -/
noncomputable def whitePixelRatio (N : ℕ) (v : Fin (N * N) → ℝ) : ℝ :=
  (nnzCount v : ℝ) / ((N * N : ℕ) : ℝ)

/-- Definitional formula for `whitePixelRatio`. -/
theorem whitePixelRatio_def (N : ℕ) (v : Fin (N * N) → ℝ) :
    whitePixelRatio N v = (nnzCount v : ℝ) / ((N * N : ℕ) : ℝ) := rfl

/-- `whitePixelRatio` is always non-negative. -/
theorem whitePixelRatio_nonneg (N : ℕ) (v : Fin (N * N) → ℝ) : 0 ≤ whitePixelRatio N v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `whitePixelRatio` is at most `1`. -/
theorem whitePixelRatio_le_one (N : ℕ) (v : Fin (N * N) → ℝ) : whitePixelRatio N v ≤ 1 := by
  have hle : (nnzCount v : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
    exact_mod_cast (nnzCount_le_card v).trans_eq (Fintype.card_fin (N * N))
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- Binary thresholding segmentation assigning `1` where `tr < v i` and `0` otherwise. -/
noncomputable def thresholdSegment {ι : Type*} (tr : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ if tr < v i then 1 else 0

/-- Definitional formula for `thresholdSegment`. -/
theorem thresholdSegment_def {ι : Type*} (tr : ℝ) (v : ι → ℝ) :
    thresholdSegment tr v = fun i ↦ if tr < v i then 1 else 0 := rfl

@[simp, grind =]
theorem thresholdSegment_apply {ι : Type*} (tr : ℝ) (v : ι → ℝ) (i : ι) :
    thresholdSegment tr v i = if tr < v i then 1 else 0 := rfl

/-- Above the threshold (`tr < v i`), `thresholdSegment` outputs `1`. -/
theorem thresholdSegment_eq_one_of_gt {ι : Type*} {tr : ℝ} {v : ι → ℝ} {i : ι}
    (h : tr < v i) : thresholdSegment tr v i = 1 := by simp [h]

/-- Below the threshold (`v i < tr`), `thresholdSegment` outputs `0`. -/
theorem thresholdSegment_eq_zero_of_lt {ι : Type*} {tr : ℝ} {v : ι → ℝ} {i : ι}
    (h : v i < tr) : thresholdSegment tr v i = 0 := by simp [h.not_gt]

/-- Every entry of `thresholdSegment tr v` is either `0` or `1`. -/
theorem thresholdSegment_zero_or_one {ι : Type*} (tr : ℝ) (v : ι → ℝ) (i : ι) :
    thresholdSegment tr v i = 0 ∨ thresholdSegment tr v i = 1 := by
  by_cases h : tr < v i <;> simp [h]

/-- The nonzero pixel count of `thresholdSegment tr v` equals the number of entries strictly
exceeding the threshold `tr`. -/
theorem nnzCount_thresholdSegment {ι : Type*} [Fintype ι] (tr : ℝ) (v : ι → ℝ) :
    nnzCount (thresholdSegment tr v) = (by
      classical
      exact (Finset.univ.filter fun i ↦ tr < v i).card) := by
  classical
  rw [nnzCount_def]; congr 1; ext i; simp [thresholdSegment]

end Papers.arxiv_2107_03535
