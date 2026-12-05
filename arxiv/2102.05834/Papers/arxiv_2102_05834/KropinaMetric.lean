module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Basic
public import PaperLib.Geometry.Finsler.AlphaBeta
public import PaperLib.Geometry.Finsler.VolumeDensity
public import PaperLib.Geometry.Finsler.Volume
public import PaperLib.Geometry.Finsler.ShenMeanCurvature

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kropina Minkowski Metric, Pullback, Volume Density, and Shen Mean Curvature Bridge

Formalizes the conic Kropina norm and metric, strong convexity on the positive half-space cone,
the Cheng--Shen Busemann--Hausdorff volume formula, pullback stability of the 3D Kropina Minkowski
metric along surface immersions, the exact Busemann--Hausdorff volume density `4 C³ / E`, an
analysis of the literal full-circle integral factor `2 / b'²`, and the Shen mean curvature bridge
for immersed surfaces in 3D Kropina Minkowski space.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix MeasureTheory FinslerGeometry PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2102_05834

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Private Linear-Algebra and Calculus Helpers -/

section Helpers

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_mulVec_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma inner_toLp_mulVec {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪b, WithLp.toLp 2 (z *ᵥ y.ofLp)⟫ = ⟪WithLp.toLp 2 (zᵀ *ᵥ b.ofLp), y⟫ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_mulVec_transpose]

private noncomputable def mulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma mulVecCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM M y = WithLp.toLp 2 (M *ᵥ y.ofLp) := rfl

private lemma mulVecCLM_inj_of_unit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    Function.Injective (mulVecCLM M) := by
  obtain ⟨Minv, hMinv⟩ := isUnit_iff_exists_inv'.mp hM
  intro x y huv
  have h : M *ᵥ x.ofLp = M *ᵥ y.ofLp := congrArg WithLp.ofLp huv
  exact WithLp.ofLp_injective 2 (by
    simpa only [mulVec_mulVec, hMinv, one_mulVec] using congrArg (Minv *ᵥ ·) h)

private lemma mulVec_inj_of_unit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    Function.Injective M.mulVec := by
  obtain ⟨Minv, hMinv⟩ := isUnit_iff_exists_inv'.mp hM
  intro x y huv
  simpa only [mulVec_mulVec, hMinv, one_mulVec] using congrArg (Minv *ᵥ ·) huv

private lemma fundamentalTensor_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → ℝ} {y : E} (heq : F =ᶠ[𝓝 y] G) :
    fundamentalTensor F y = fundamentalTensor G y := by
  have hsq : halfSq F =ᶠ[𝓝 y] halfSq G := by
    filter_upwards [heq] with w hw
    simp only [halfSq_apply, hw]
  have hdf : fderiv ℝ (halfSq F) =ᶠ[𝓝 y] fderiv ℝ (halfSq G) := hsq.fderiv
  ext u v
  rw [fundamentalTensor_apply, fundamentalTensor_apply, hdf.fderiv_eq]

end Helpers

/-! ### 2. Conic Kropina Norm, Metric, and Strong Convexity -/

section KropinaDefs

/-- The open positive half-space cone `{y | 0 < ⟪b, y⟫}` associated to a covector `b`. -/
def kropinaCone {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | 0 < ⟪b, y⟫}

/-- Definitional formula for `kropinaCone`. -/
theorem kropinaCone_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    kropinaCone b = {y | 0 < ⟪b, y⟫} := by rfl

/-- Membership characterization for `kropinaCone`. -/
@[simp, grind =]
theorem mem_kropinaCone_iff {n : ℕ} {b y : EuclideanSpace ℝ (Fin n)} :
    y ∈ kropinaCone b ↔ 0 < ⟪b, y⟫ := by rfl

/-- The positive half-space cone `kropinaCone b` is open. -/
theorem isOpen_kropinaCone {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) : IsOpen (kropinaCone b) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- If `b ≠ 0`, then `kropinaCone b` is nonempty. -/
theorem kropinaCone_nonempty_of_ne_zero {n : ℕ} {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    (kropinaCone b).Nonempty := by
  refine ⟨b, ?_⟩
  rw [mem_kropinaCone_iff, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  positivity

/-- The origin does not belong to `kropinaCone b`. -/
theorem zero_notMem_kropinaCone {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ kropinaCone b := by
  simp [mem_kropinaCone_iff]

/-- The Kropina $(\alpha, \beta)$-metric profile `φ(s) = s⁻¹`. -/
noncomputable def kropinaProfile (s : ℝ) : ℝ := s⁻¹

/-- Definitional formula for `kropinaProfile`. -/
theorem kropinaProfile_def : kropinaProfile = fun s ↦ s⁻¹ := by rfl

/-- Pointwise evaluation of `kropinaProfile`. -/
@[simp, grind =]
theorem kropinaProfile_apply (s : ℝ) : kropinaProfile s = s⁻¹ := by rfl

/-- The Kropina profile `s ↦ s⁻¹` is smooth at every nonzero `s`. -/
theorem contDiffAt_kropinaProfile {s : ℝ} (hs : s ≠ 0) : ContDiffAt ℝ ∞ kropinaProfile s :=
  contDiffAt_id.inv hs

private lemma hasDerivAt_kropinaProfile {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt kropinaProfile (-(s ^ 2)⁻¹) s := by
  simpa only [kropinaProfile_def, neg_div, one_div] using hasDerivAt_inv hs

private lemma deriv_kropinaProfile {s : ℝ} (hs : s ≠ 0) :
    deriv kropinaProfile s = -(s ^ 2)⁻¹ :=
  (hasDerivAt_kropinaProfile hs).deriv

private lemma deriv_deriv_kropinaProfile {s : ℝ} (hs : s ≠ 0) :
    deriv (deriv kropinaProfile) s = 2 / s ^ 3 := by
  have heq : deriv kropinaProfile =ᶠ[𝓝 s] fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact deriv_kropinaProfile ht
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s :=
    hsq.inv (pow_ne_zero 2 hs)
  have hneg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (-(-(2 * s) / (s ^ 2) ^ 2)) s := hinv.neg
  rw [heq.deriv_eq, hneg.deriv]
  field_simp [hs]

/-- The conic Kropina norm associated to a symmetric positive-definite matrix `A` and covector `b`,
taking `α² / β` on `{y | 0 < ⟪b, y⟫}`, `0` at `0`, and `1` outside `{0} ∪ {y | 0 < ⟪b, y⟫}`. -/
noncomputable def kropinaNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < ⟪b, y⟫ then riemannianNorm A y ^ 2 / ⟪b, y⟫ else if y = 0 then 0 else 1

/-- Definitional formula for `kropinaNorm`. -/
theorem kropinaNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    kropinaNorm A b = fun y ↦
      if 0 < ⟪b, y⟫ then riemannianNorm A y ^ 2 / ⟪b, y⟫ else if y = 0 then 0 else 1 := by rfl

/-- Pointwise evaluation of `kropinaNorm`. -/
@[simp, grind =]
theorem kropinaNorm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) :
    kropinaNorm A b y =
      if 0 < ⟪b, y⟫ then riemannianNorm A y ^ 2 / ⟪b, y⟫ else if y = 0 then 0 else 1 := by rfl

/-- `kropinaNorm` vanishes at `0`. -/
theorem kropinaNorm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    kropinaNorm A b 0 = 0 := by
  simp [kropinaNorm_apply]

/-- Formula for `kropinaNorm` on the positive half-space cone `{y | 0 < ⟪b, y⟫}`. -/
theorem kropinaNorm_of_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {b y : EuclideanSpace ℝ (Fin n)} (hby : 0 < ⟪b, y⟫) :
    kropinaNorm A b y = riemannianNorm A y ^ 2 / ⟪b, y⟫ := by
  simp [kropinaNorm_apply, hby]

/-- On the positive half-space cone, `kropinaNorm A b` agrees with the $(\alpha, \beta)$-norm
`alphaBetaNorm A b kropinaProfile` whenever `A` is positive definite. -/
theorem kropinaNorm_eq_alphaBetaNorm_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b y : EuclideanSpace ℝ (Fin n)} (hby : 0 < ⟪b, y⟫) :
    kropinaNorm A b y = alphaBetaNorm A b kropinaProfile y := by
  have hy : y ≠ 0 := by
    intro h0; subst h0; simp at hby
  have hα : riemannianNorm A y ≠ 0 := (riemannianNorm_pos hA hy).ne'
  rw [kropinaNorm_of_pos A hby, alphaBetaNorm_apply]
  simp only [hy, ↓reduceIte, kropinaProfile_apply, inv_div]
  field_simp [hα, hby.ne']

/-- On the positive half-space cone, `kropinaNorm A b` is strictly positive for positive-definite
`A`. -/
theorem kropinaNorm_pos_of_mem_cone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ kropinaCone b) :
    0 < kropinaNorm A b y := by
  have hby : 0 < ⟪b, y⟫ := mem_kropinaCone_iff.mp hy
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; simp at hby
  rw [kropinaNorm_of_pos A hby]
  exact div_pos (pow_pos (riemannianNorm_pos hA hy0) 2) hby

/-- Positive `1`-homogeneity of `kropinaNorm` on the positive half-space cone. -/
theorem kropinaNorm_pos_smul_of_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {b y : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t) (hby : 0 < ⟪b, y⟫) :
    kropinaNorm A b (t • y) = t * kropinaNorm A b y := by
  have hty : 0 < ⟪b, t • y⟫ := by
    rw [real_inner_smul_right]; exact mul_pos ht hby
  rw [kropinaNorm_of_pos A hty, kropinaNorm_of_pos A hby, riemannianNorm_smul_pos A y ht,
    real_inner_smul_right]
  field_simp [ht.ne', hby.ne']

/-- Pullback identity for `kropinaNorm` under an injective matrix multiplication `z *ᵥ ·`. -/
theorem kropinaNorm_comp_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {z : Matrix (Fin m) (Fin n) ℝ}
    (hz : Function.Injective z.mulVec) (y : EuclideanSpace ℝ (Fin n)) :
    kropinaNorm A b (WithLp.toLp 2 (z *ᵥ y.ofLp)) =
      kropinaNorm (zᵀ * A * z) (WithLp.toLp 2 (zᵀ *ᵥ b.ofLp)) y := by
  have hzero : WithLp.toLp 2 (z *ᵥ y.ofLp) = 0 ↔ y = 0 := by
    constructor
    · intro h
      have h1 : z *ᵥ y.ofLp = z *ᵥ (0 : Fin n → ℝ) := by
        have h2 : z *ᵥ y.ofLp = (0 : Fin m → ℝ) := by
          simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp h
        rwa [mulVec_zero]
      exact WithLp.ofLp_injective 2 (hz h1)
    · intro h; subst h; simp
  simp only [kropinaNorm_apply, inner_toLp_mulVec, riemannianNorm_comp_jacobian, hzero]

/-- A spatially varying Kropina metric determined by matrix and covector fields `A` and `b`. -/
noncomputable def kropinaMetric {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  kropinaNorm (A x) (b x) y

/-- Definitional formula for `kropinaMetric`. -/
theorem kropinaMetric_def {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    kropinaMetric A b = fun x y ↦ kropinaNorm (A x) (b x) y := by rfl

/-- Pointwise evaluation of `kropinaMetric`. -/
@[simp, grind =]
theorem kropinaMetric_apply {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    kropinaMetric A b x y = kropinaNorm (A x) (b x) y := by rfl

/-- The `(n + 1)`-dimensional Kropina Minkowski norm with Euclidean metric and `β = b dx^{n+1}`. -/
noncomputable def minkowskiKropinaNorm (n : ℕ) (b : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  kropinaNorm 1 (EuclideanSpace.single (Fin.last n) b)

/-- Definitional formula for `minkowskiKropinaNorm`. -/
theorem minkowskiKropinaNorm_def (n : ℕ) (b : ℝ) :
    minkowskiKropinaNorm n b = kropinaNorm 1 (EuclideanSpace.single (Fin.last n) b) := by rfl

/-- Pointwise evaluation of `minkowskiKropinaNorm`. -/
@[simp, grind =]
theorem minkowskiKropinaNorm_apply (n : ℕ) (b : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiKropinaNorm n b y = kropinaNorm 1 (EuclideanSpace.single (Fin.last n) b) y := by rfl

/-- The `(n + 1)`-dimensional Kropina Minkowski space metric with `β = b dx^{n+1}`. -/
noncomputable def minkowskiKropinaSpace (n : ℕ) (b : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  fun _ y ↦ minkowskiKropinaNorm n b y

/-- Definitional formula for `minkowskiKropinaSpace`. -/
theorem minkowskiKropinaSpace_def (n : ℕ) (b : ℝ) :
    minkowskiKropinaSpace n b = fun _ y ↦ minkowskiKropinaNorm n b y := by rfl

/-- Pointwise evaluation of `minkowskiKropinaSpace`. -/
@[simp, grind =]
theorem minkowskiKropinaSpace_apply (n : ℕ) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiKropinaSpace n b x y = minkowskiKropinaNorm n b y := by rfl

/-- The three-dimensional Kropina Minkowski space metric `(ℝ³, α² / (b dx³))`. -/
noncomputable def minkowskiKropina3 (b : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  minkowskiKropinaSpace 2 b

/-- Definitional formula for `minkowskiKropina3`. -/
theorem minkowskiKropina3_def (b : ℝ) : minkowskiKropina3 b = minkowskiKropinaSpace 2 b := by rfl

/-- Pointwise evaluation of `minkowskiKropina3`. -/
@[simp, grind =]
theorem minkowskiKropina3_apply (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    minkowskiKropina3 b x y = minkowskiKropinaSpace 2 b x y := by rfl

/-- A functional `F : E → ℝ` is a *conic Minkowski norm on `K`* if `K` is an open subset not
containing `0` on which `F` is smooth, positively `1`-homogeneous, strictly positive, and has
strictly positive-definite fundamental tensor. -/
def IsConicMinkowskiNormOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (F : E → ℝ) : Prop :=
  IsOpen K ∧ (∀ y ∈ K, y ≠ 0) ∧ ContDiffOn ℝ ∞ F K ∧
    LorentzFinsler.IsPosHomogeneousOn 1 K F ∧ (∀ y ∈ K, 0 < F y) ∧
    (∀ y ∈ K, ∀ w : E, w ≠ 0 → 0 < fundamentalTensor F y w w)

/-- Definitional formula for `IsConicMinkowskiNormOn`. -/
theorem isConicMinkowskiNormOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (F : E → ℝ) :
    IsConicMinkowskiNormOn K F =
      (IsOpen K ∧ (∀ y ∈ K, y ≠ 0) ∧ ContDiffOn ℝ ∞ F K ∧
        LorentzFinsler.IsPosHomogeneousOn 1 K F ∧ (∀ y ∈ K, 0 < F y) ∧
        (∀ y ∈ K, ∀ w : E, w ≠ 0 → 0 < fundamentalTensor F y w w)) := by rfl

/-- Characterization of `IsConicMinkowskiNormOn`. -/
@[simp, grind =]
theorem isConicMinkowskiNormOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {F : E → ℝ} :
    IsConicMinkowskiNormOn K F ↔
      IsOpen K ∧ (∀ y ∈ K, y ≠ 0) ∧ ContDiffOn ℝ ∞ F K ∧
        LorentzFinsler.IsPosHomogeneousOn 1 K F ∧ (∀ y ∈ K, 0 < F y) ∧
        (∀ y ∈ K, ∀ w : E, w ≠ 0 → 0 < fundamentalTensor F y w w) := by rfl

/-- Precomposing a conic Minkowski norm with an injective continuous linear map yields a conic
Minkowski norm on the preimage cone. -/
theorem IsConicMinkowskiNormOn.comp_continuousLinearMap {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set E} {F : E → ℝ} (hF : IsConicMinkowskiNormOn K F)
    {L : V →L[ℝ] E} (hL : Function.Injective L) :
    IsConicMinkowskiNormOn (L ⁻¹' K) (F ∘ L) := by
  obtain ⟨hopen, hne0, hcd, hhom, hpos, hhess⟩ := hF
  have hmaps : MapsTo L (L ⁻¹' K) K := mapsTo_preimage L K
  have hLne : ∀ {v : V}, v ≠ 0 → L v ≠ 0 := fun hv h0 ↦ hv (hL (by simpa using h0))
  refine ⟨hopen.preimage L.continuous, fun y hy h0 ↦ hne0 (L y) hy (by simp [h0]),
    hcd.comp L.contDiff.contDiffOn hmaps, hhom.comp_linearMap_of_mapsTo L.toLinearMap hmaps,
    fun y hy ↦ hpos (L y) hy, fun y hy w hw ↦ ?_⟩
  have hcd_at : ContDiffAt ℝ ∞ F (L y) := hcd.contDiffAt (hopen.mem_nhds hy)
  rw [fundamentalTensor_comp_continuousLinearMap L ((contDiffAt_halfSq hcd_at).of_le (by simp))]
  exact hhess (L y) hy (L w) (hLne hw)

/-- The Euclidean-background Kropina norm `kropinaNorm 1 b` is a conic Minkowski norm on the
positive half-space cone `kropinaCone b`. -/
theorem isConicMinkowskiNormOn_kropinaNorm_one {n : ℕ} {b : EuclideanSpace ℝ (Fin n)} :
    IsConicMinkowskiNormOn (kropinaCone b) (kropinaNorm 1 b) := by
  have heq_on : ∀ y ∈ kropinaCone b,
      kropinaNorm 1 b =ᶠ[𝓝 y] alphaBetaNorm 1 b kropinaProfile := fun y hy ↦ by
    filter_upwards [(isOpen_kropinaCone b).mem_nhds hy] with u hu
    exact kropinaNorm_eq_alphaBetaNorm_of_pos Matrix.PosDef.one hu
  have hne0 : ∀ y ∈ kropinaCone b, y ≠ 0 := fun y hy h0 ↦ by
    subst h0; exact zero_notMem_kropinaCone b hy
  have hs_pos : ∀ y ∈ kropinaCone b, 0 < ⟪b, y⟫ / ‖y‖ := fun y hy ↦
    div_pos (mem_kropinaCone_iff.mp hy) (norm_pos_iff.mpr (hne0 y hy))
  refine ⟨isOpen_kropinaCone b, hne0, fun y hy ↦ ?_, ?_,
    fun y hy ↦ kropinaNorm_pos_of_mem_cone Matrix.PosDef.one hy, fun y hy w hw ↦ ?_⟩
  · have hcd_ab : ContDiffAt ℝ ∞ (alphaBetaNorm 1 b kropinaProfile) y :=
      contDiffAt_alphaBetaNorm_one le_rfl (hne0 y hy) (contDiffAt_kropinaProfile (hs_pos y hy).ne')
    exact (hcd_ab.congr_of_eventuallyEq (heq_on y hy)).contDiffWithinAt
  · intro y hy t ht
    simpa only [Real.rpow_one, smul_eq_mul] using
      kropinaNorm_pos_smul_of_pos (1 : Matrix (Fin n) (Fin n) ℝ) ht (mem_kropinaCone_iff.mp hy)
  · rw [fundamentalTensor_congr_of_eventuallyEq (heq_on y hy)]
    have hy0 : y ≠ 0 := hne0 y hy
    have hs : 0 < ⟪b, y⟫ / ‖y‖ := hs_pos y hy
    have hφ2 : ContDiffAt ℝ 2 kropinaProfile (⟪b, y⟫ / ‖y‖) :=
      (contDiffAt_kropinaProfile hs.ne').of_le (by simp)
    rw [fundamentalTensor_alphaBetaNorm_one_apply_self hy0 hφ2 w]
    set s := ⟪b, y⟫ / ‖y‖
    set v : EuclideanSpace ℝ (Fin n) := w - (⟪y, w⟫ / ‖y‖ ^ 2) • y
    have hφs : kropinaProfile s = s⁻¹ := kropinaProfile_apply s
    have hd1 : deriv kropinaProfile s = -(s ^ 2)⁻¹ := deriv_kropinaProfile hs.ne'
    have hd2 : deriv (deriv kropinaProfile) s = 2 / s ^ 3 := deriv_deriv_kropinaProfile hs.ne'
    rw [hφs, hd1, hd2]
    have hcoef1 : 0 < s⁻¹ * (s⁻¹ - s * -(s ^ 2)⁻¹) := by
      have : s⁻¹ * (s⁻¹ - s * -(s ^ 2)⁻¹) = 2 / s ^ 2 := by field_simp [hs.ne']; ring
      rw [this]; positivity
    have hcoef2 : 0 < s⁻¹ * (2 / s ^ 3) := by positivity
    have ht1 : 0 ≤ (⟪y, w⟫ / ‖y‖ * s⁻¹ + ⟪b, v⟫ * -(s ^ 2)⁻¹) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ s⁻¹ * (s⁻¹ - s * -(s ^ 2)⁻¹) * ‖v‖ ^ 2 :=
      mul_nonneg hcoef1.le (sq_nonneg _)
    have ht3 : 0 ≤ s⁻¹ * (2 / s ^ 3) * ⟪b, v⟫ ^ 2 := mul_nonneg hcoef2.le (sq_nonneg _)
    by_contra hle
    push Not at hle
    have ht2_zero : s⁻¹ * (s⁻¹ - s * -(s ^ 2)⁻¹) * ‖v‖ ^ 2 = 0 := by linarith
    have hv_zero : v = 0 := by
      have hnv : ‖v‖ ^ 2 = 0 := (mul_eq_zero.mp ht2_zero).resolve_left hcoef1.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnv)
    have ht1_zero : (⟪y, w⟫ / ‖y‖ * s⁻¹ + ⟪b, v⟫ * -(s ^ 2)⁻¹) ^ 2 = 0 := by linarith
    have hyw_zero : ⟪y, w⟫ = 0 := by
      rw [hv_zero, inner_zero_right, zero_mul, add_zero] at ht1_zero
      have hdiv := sq_eq_zero_iff.mp ht1_zero
      have h1 : ⟪y, w⟫ / ‖y‖ = 0 := (mul_eq_zero.mp hdiv).resolve_right (inv_ne_zero hs.ne')
      exact (div_eq_zero_iff.mp h1).resolve_right (norm_ne_zero_iff.mpr hy0)
    have hw0 : w = 0 := by
      have hv_eq : w - (⟪y, w⟫ / ‖y‖ ^ 2) • y = 0 := hv_zero
      rw [hyw_zero, zero_div, zero_smul, sub_zero] at hv_eq
      exact hv_eq
    exact hw hw0

/-- For every positive-definite `A`, `kropinaNorm A b` is a conic Minkowski norm on
`kropinaCone b`. -/
theorem isConicMinkowskiNormOn_kropinaNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    IsConicMinkowskiNormOn (kropinaCone b) (kropinaNorm A b) := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  have hMTdet : IsUnit Mᵀ.det := by
    rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det M).mp hMu
  let b' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Mᵀ)⁻¹ *ᵥ b.ofLp)
  have hMTb' : Mᵀ *ᵥ b'.ofLp = b.ofLp := by
    simp only [b', mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hMTdet, one_mulVec]
  have hfun : kropinaNorm (Mᵀ * M) b = kropinaNorm 1 b' ∘ mulVecCLM M := by
    ext y
    change _ = kropinaNorm 1 b' (WithLp.toLp 2 (M *ᵥ y.ofLp))
    rw [kropinaNorm_comp_mulVec 1 b' (mulVec_inj_of_unit hMu), Matrix.mul_one, hMTb',
      WithLp.toLp_ofLp]
  have hcone : kropinaCone b = mulVecCLM M ⁻¹' kropinaCone b' := by
    ext y
    simp only [mem_preimage, mem_kropinaCone_iff, mulVecCLM_apply, inner_toLp_mulVec, hMTb',
      WithLp.toLp_ofLp]
  rw [hfun, hcone]
  exact isConicMinkowskiNormOn_kropinaNorm_one.comp_continuousLinearMap
    (mulVecCLM_inj_of_unit hMu)

/-- The `(n + 1)`-dimensional Kropina Minkowski norm is a conic Minkowski norm on its positive
half-space cone. -/
theorem isConicMinkowskiNormOn_minkowskiKropinaNorm (n : ℕ) (b : ℝ) :
    IsConicMinkowskiNormOn (kropinaCone (EuclideanSpace.single (Fin.last n) b))
      (minkowskiKropinaNorm n b) :=
  isConicMinkowskiNormOn_kropinaNorm Matrix.PosDef.one (EuclideanSpace.single (Fin.last n) b)

end KropinaDefs

/-! ### 3. Cheng--Shen Busemann--Hausdorff Volume Formula and Pullback Stability -/

section VolumeAndPullback

/-- **Cheng--Shen Busemann--Hausdorff Volume Formula.** For `n ≥ 2` and a continuous positive
profile `φ` on `[-b, b]` where `b = √(covectorNormSq A b)`, the Busemann--Hausdorff volume density
of `alphaBetaNorm A b φ` equals `alphaBetaBHVolumeFactor n b φ * √(det A)`. -/
theorem proposition_2_1_alphaBeta_bh_volume {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (-Real.sqrt (covectorNormSq A b))
      (Real.sqrt (covectorNormSq A b))))
    (hφ_pos : ∀ s ∈ Set.Icc (-Real.sqrt (covectorNormSq A b))
      (Real.sqrt (covectorNormSq A b)), 0 < φ s) :
    busemannHausdorffSigma (alphaBetaNorm A b φ) =
      alphaBetaBHVolumeFactor n (Real.sqrt (covectorNormSq A b)) φ * Real.sqrt A.det :=
  busemannHausdorffSigma_alphaBetaNorm hn hA b hφ_cont hφ_pos

/-- **Pullback of the 3D Kropina Minkowski Metric.** At an immersion point `x`, pulling back
`minkowskiKropina3 b` along `φ : ℝ² → ℝ³` yields the 2D Kropina norm with Gram matrix
`jetGramMatrix (jacobianMatrix φ x)` and pulled-back covector
`(jacobianMatrix φ x)ᵀ *ᵥ (EuclideanSpace.single 2 b)`. -/
theorem proposition_2_2_pullback_kropina {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsImmersionAt φ x) :
    pullback φ (minkowskiKropina3 b) x =
      kropinaNorm (jetGramMatrix (jacobianMatrix φ x))
        (WithLp.toLp 2 ((jacobianMatrix φ x)ᵀ *ᵥ
          (EuclideanSpace.single (Fin.last 2) b).ofLp)) := by
  have hz : Function.Injective (jacobianMatrix φ x).mulVec :=
    (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ.2
  ext y
  rw [pullback_apply_eq_jacobian, minkowskiKropina3_apply, minkowskiKropinaSpace_apply,
    minkowskiKropinaNorm_apply, kropinaNorm_comp_mulVec 1 _ hz, Matrix.mul_one, jetGramMatrix_def]

/-- At an immersion point `x`, the pullback of `minkowskiKropina3 b` is a conic Minkowski norm on
its positive half-space cone. -/
theorem isConicMinkowskiNormOn_pullback_minkowskiKropina3 {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsImmersionAt φ x) :
    IsConicMinkowskiNormOn
      (kropinaCone (WithLp.toLp 2 ((jacobianMatrix φ x)ᵀ *ᵥ
        (EuclideanSpace.single (Fin.last 2) b).ofLp)))
      (pullback φ (minkowskiKropina3 b) x) := by
  have hz : Function.Injective (jacobianMatrix φ x).mulVec :=
    (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ.2
  rw [proposition_2_2_pullback_kropina hφ]
  exact isConicMinkowskiNormOn_kropinaNorm ((jetGramMatrix_posDef_iff _).mpr hz) _

end VolumeAndPullback

/-! ### 4. Exact Kropina Indicatrix Ball, Busemann--Hausdorff Volume, and Jet Density -/

section KropinaVolume

/-- For nonzero `b`, the punctured indicatrix ball of `kropinaNorm 1 b` is the Euclidean open ball
centered at `(1 / 2) • b` of radius `‖b‖ / 2`. -/
theorem indicatrixBall_kropinaNorm_one_diff_zero {n : ℕ} {b : EuclideanSpace ℝ (Fin n)}
    (hb : b ≠ 0) :
    indicatrixBall (kropinaNorm 1 b) \ {0} = Metric.ball ((1 / 2 : ℝ) • b) (‖b‖ / 2) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  ext y
  simp only [Set.mem_sdiff, mem_indicatrixBall, mem_singleton_iff, Metric.mem_ball, dist_eq_norm]
  have hball : ‖y - (1 / 2 : ℝ) • b‖ < ‖b‖ / 2 ↔ ‖y‖ ^ 2 < ⟪b, y⟫ := by
    have hsq_iff : ‖y - (1 / 2 : ℝ) • b‖ < ‖b‖ / 2 ↔
        ‖y - (1 / 2 : ℝ) • b‖ ^ 2 < (‖b‖ / 2) ^ 2 := by
      constructor
      · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      · intro h
        have habs : |‖y - (1 / 2 : ℝ) • b‖| < |‖b‖ / 2| := sq_lt_sq.mp h
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hb_pos)] at habs
    rw [hsq_iff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), real_inner_smul_right, real_inner_comm]
    constructor <;> intro h <;> nlinarith
  rw [hball]
  constructor
  · rintro ⟨hlt, hy0⟩
    rw [kropinaNorm_apply] at hlt
    by_cases hby : 0 < ⟪b, y⟫
    · simp only [hby, ↓reduceIte, riemannianNorm_one] at hlt
      exact (div_lt_one hby).mp hlt
    · simp [hby, hy0] at hlt
  · intro hlt
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp at hlt
    have hby : 0 < ⟪b, y⟫ := lt_of_le_of_lt (sq_nonneg _) hlt
    refine ⟨?_, hy0⟩
    rw [kropinaNorm_of_pos 1 hby, riemannianNorm_one]
    exact (div_lt_one hby).mpr hlt

/-- Exact Lebesgue volume of the indicatrix ball of `kropinaNorm 1 b` for `n ≥ 1` and `b ≠ 0`. -/
theorem volume_real_indicatrixBall_kropinaNorm_one {n : ℕ} (hn : 1 ≤ n)
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall (kropinaNorm 1 b)) =
      (‖b‖ / 2) ^ n * unitBallVolume n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hdiff : (volume : Measure (EuclideanSpace ℝ (Fin n))) (indicatrixBall (kropinaNorm 1 b)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (indicatrixBall (kropinaNorm 1 b) \ {0}) :=
    (measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))).symm
  have hr : 0 < ‖b‖ / 2 := half_pos (norm_pos_iff.mpr hb)
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (Metric.ball ((1 / 2 : ℝ) • b) (‖b‖ / 2)) =
      ENNReal.ofReal ((‖b‖ / 2) ^ n) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1) := by
    simpa only [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin n))) ((1 / 2 : ℝ) • b) hr.le
  rw [Measure.real, hdiff, indicatrixBall_kropinaNorm_one_diff_zero hb, hball,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n), ← Measure.real,
    ← unitBallVolume_def]

/-- Exact Busemann--Hausdorff volume density of `kropinaNorm 1 b` for `n ≥ 1` and `b ≠ 0`. -/
theorem busemannHausdorffSigma_kropinaNorm_one {n : ℕ} (hn : 1 ≤ n)
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    busemannHausdorffSigma (kropinaNorm 1 b) = (2 / ‖b‖) ^ n := by
  rw [busemannHausdorffSigma_def, volume_real_indicatrixBall_kropinaNorm_one hn hb]
  have hω : unitBallVolume n ≠ 0 := unitBallVolume_ne_zero n
  have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  rw [div_pow, div_pow]
  field_simp [hω, hb_ne]

/-- Exact Busemann--Hausdorff volume density of a 2D Kropina norm `kropinaNorm A b` for
positive-definite `A` and nonzero `b`. -/
theorem busemannHausdorffSigma_kropinaNorm_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    busemannHausdorffSigma (kropinaNorm A b) =
      (4 / covectorNormSq A b) * Real.sqrt A.det := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMu
  have hMdet_ne : M.det ≠ 0 := hMdet.ne_zero
  have hMTdet : IsUnit Mᵀ.det := by rwa [det_transpose]
  let b' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((Mᵀ)⁻¹ *ᵥ b.ofLp)
  have hMTb' : Mᵀ *ᵥ b'.ofLp = b.ofLp := by
    simp only [b', mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hMTdet, one_mulVec]
  have hnorm_sq : ‖b'‖ ^ 2 = covectorNormSq (Mᵀ * M) b := by
    have hcongr := covectorNormSq_congr_isUnit (1 : Matrix (Fin 2) (Fin 2) ℝ) hMu b'
    rw [Matrix.mul_one, hMTb', WithLp.toLp_ofLp, covectorNormSq_one] at hcongr
    exact hcongr.symm
  have hb'_ne : b' ≠ 0 := by
    intro h0
    have hpos : 0 < covectorNormSq (Mᵀ * M) b := covectorNormSq_pos hA hb
    rw [← hnorm_sq, h0, norm_zero, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos
  have hfun : kropinaNorm (Mᵀ * M) b =
      fun y ↦ kropinaNorm 1 b' (WithLp.toLp 2 (M *ᵥ y.ofLp)) := by
    ext y
    rw [kropinaNorm_comp_mulVec 1 b' (mulVec_inj_of_unit hMu), Matrix.mul_one, hMTb',
      WithLp.toLp_ofLp]
  have hdet : |M.det| = Real.sqrt (Mᵀ * M).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  rw [hfun, busemannHausdorffSigma_comp_mulVec (kropinaNorm 1 b') hMdet_ne,
    busemannHausdorffSigma_kropinaNorm_one (by omega : 1 ≤ 2) hb'_ne, hdet, div_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num, hnorm_sq, mul_comm]

/-- Closed-form induced Busemann--Hausdorff 1-jet density `4 C³ / E` for an immersed surface in
three-dimensional Kropina Minkowski space. -/
noncomputable def kropinaJetDensity (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  4 * jetAreaElement z ^ 3 / matsumotoJetE b z

/-- Definitional formula for `kropinaJetDensity`. -/
theorem kropinaJetDensity_def (b : ℝ) :
    kropinaJetDensity b = fun z ↦ 4 * jetAreaElement z ^ 3 / matsumotoJetE b z := by rfl

/-- Pointwise evaluation of `kropinaJetDensity`. -/
@[simp, grind =]
theorem kropinaJetDensity_apply (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ) :
    kropinaJetDensity b z = 4 * jetAreaElement z ^ 3 / matsumotoJetE b z := by rfl

/-- For a full-rank 1-jet `z`, strict positivity of `matsumotoJetE b z` is equivalent to
nonvanishing of the pulled-back covector `zᵀ *ᵥ (EuclideanSpace.single 2 b)`. -/
theorem matsumotoJetE_pos_iff_pullback_covector_ne_zero {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) :
    0 < matsumotoJetE b z ↔
      WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp) ≠ 0 := by
  have hG : (jetGramMatrix z).PosDef := (jetGramMatrix_posDef_iff z).mpr hz
  have hC2 : 0 < jetAreaElement z ^ 2 := pow_pos (jetAreaElement_pos hz) 2
  have hB : matsumotoJetE b z / jetAreaElement z ^ 2 =
      covectorNormSq (jetGramMatrix z)
        (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp)) := by
    rw [← matsumotoJetB_eq_E_div_C_sq b hz, matsumotoJetB_eq_covectorNormSq]
  constructor
  · intro hE h0
    have hpos : 0 < matsumotoJetE b z / jetAreaElement z ^ 2 := div_pos hE hC2
    rw [hB, h0, covectorNormSq_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hpos : 0 < matsumotoJetE b z / jetAreaElement z ^ 2 := by
      rw [hB]; exact covectorNormSq_pos hG hne
    exact (div_pos_iff_of_pos_right hC2).mp hpos

/-- For a full-rank 1-jet `z` with `0 < matsumotoJetE b z`, the pulled-back Kropina half-space
cone is nonempty. -/
theorem kropinaCone_pullback_nonempty {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z) :
    (kropinaCone (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp))).Nonempty :=
  kropinaCone_nonempty_of_ne_zero ((matsumotoJetE_pos_iff_pullback_covector_ne_zero hz).mp hE)

/-- At every full-rank jet `z` with `0 < matsumotoJetE b z`, the induced Busemann--Hausdorff
1-jet density of `minkowskiKropinaNorm 2 b` equals `kropinaJetDensity b z = 4 C³ / E`. -/
theorem minkowskiBHJetDensity_minkowskiKropina3 {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z) :
    minkowskiBHJetDensity (minkowskiKropinaNorm 2 b) z = kropinaJetDensity b z := by
  have hG : (jetGramMatrix z).PosDef := (jetGramMatrix_posDef_iff z).mpr hz
  have hb_ne : WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp) ≠ 0 :=
    (matsumotoJetE_pos_iff_pullback_covector_ne_zero hz).mp hE
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      minkowskiKropinaNorm 2 b (WithLp.toLp 2 (z.mulVec y.ofLp))) =
      kropinaNorm (jetGramMatrix z)
        (WithLp.toLp 2 (zᵀ *ᵥ (EuclideanSpace.single (Fin.last 2) b).ofLp)) :=
    funext fun y ↦ by
      rw [minkowskiKropinaNorm_apply, kropinaNorm_comp_mulVec 1 _ hz, Matrix.mul_one,
        jetGramMatrix_def]
  rw [minkowskiBHJetDensity_eq_busemannHausdorffSigma, hfun,
    busemannHausdorffSigma_kropinaNorm_two hG hb_ne, ← matsumotoJetB_eq_covectorNormSq b z,
    matsumotoJetB_eq_E_div_C_sq b hz, ← jetAreaElement_def, kropinaJetDensity_apply]
  have hC : jetAreaElement z ≠ 0 := (jetAreaElement_pos hz).ne'
  field_simp [hC, hE.ne']

/-- Local agreement between `minkowskiBHJetDensity (minkowskiKropinaNorm 2 b)` and
`kropinaJetDensity b` in a neighborhood of any full-rank jet `z` with `0 < matsumotoJetE b z`. -/
theorem minkowskiBHJetDensity_minkowskiKropina3_eventuallyEq {b : ℝ}
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec)
    (hE : 0 < matsumotoJetE b z) :
    (minkowskiBHJetDensity (minkowskiKropinaNorm 2 b) : Matrix (Fin 3) (Fin 2) ℝ → ℝ) =ᶠ[𝓝 z]
      kropinaJetDensity b := by
  have hC := contDiffAt_jetAreaElement hz
  have hev_det : ∀ᶠ w in 𝓝 z, 0 < (jetGramMatrix w).det := by
    have hcont : ContinuousAt (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ (jetGramMatrix w).det) z := by
      rw [show (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ (jetGramMatrix w).det) =
          fun w ↦ jetAreaElement w ^ 2 from funext fun w ↦ (sq_jetAreaElement w).symm]
      exact (hC.pow 2).continuousAt
    exact hcont.eventually (Ioi_mem_nhds (det_jetGramMatrix_pos hz))
  have hev_E : ∀ᶠ w in 𝓝 z, 0 < matsumotoJetE b w :=
    (contDiff_matsumotoJetE b).continuous.continuousAt.eventually (Ioi_mem_nhds hE)
  filter_upwards [hev_det, hev_E] with w hw_det hw_E
  exact minkowskiBHJetDensity_minkowskiKropina3 ((det_jetGramMatrix_pos_iff w).mp hw_det) hw_E

/-- Strict positivity of `kropinaJetDensity b z` at a full-rank jet with
`0 < matsumotoJetE b z`. -/
theorem kropinaJetDensity_pos {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z) :
    0 < kropinaJetDensity b z := by
  rw [kropinaJetDensity_apply]
  have hC : 0 < jetAreaElement z := jetAreaElement_pos hz
  positivity

/-- Smoothness (`C^∞`) of `kropinaJetDensity b` at every full-rank jet `z` with
`0 < matsumotoJetE b z`. -/
theorem contDiffAt_kropinaJetDensity {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z) :
    ContDiffAt ℝ ∞ (kropinaJetDensity b) z := by
  rw [kropinaJetDensity_def]
  exact ((contDiffAt_const (c := (4 : ℝ))).mul ((contDiffAt_jetAreaElement hz).pow 3)).div
    (contDiff_matsumotoJetE b).contDiffAt hE.ne'

/-- Smoothness (`C^∞`) of `minkowskiBHJetDensity (minkowskiKropinaNorm 2 b)` at every full-rank
jet `z` with `0 < matsumotoJetE b z`. -/
theorem contDiffAt_minkowskiBHJetDensity_minkowskiKropina3 {b : ℝ}
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec)
    (hE : 0 < matsumotoJetE b z) :
    ContDiffAt ℝ ∞ (minkowskiBHJetDensity (minkowskiKropinaNorm 2 b) :
      Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
  (contDiffAt_kropinaJetDensity hz hE).congr_of_eventuallyEq
    (minkowskiBHJetDensity_minkowskiKropina3_eventuallyEq hz hE)

/-- Evaluating the full-circle `[0, π]` Cheng--Shen factor `alphaBetaBHVolumeFactor 2 b' φ`
literally for `φ(s) = s⁻¹` produces `2 / b'²`, which is half the true conic Kropina factor
`4 / b'²` because the Kropina domain occupies only the half-space `cos t > 0` (`t ∈ [0, π/2)`). -/
theorem alphaBetaBHVolumeFactor_kropina_two {b' : ℝ} (hb' : b' ≠ 0) :
    alphaBetaBHVolumeFactor 2 b' kropinaProfile = 2 / b' ^ 2 := by
  rw [alphaBetaBHVolumeFactor_def]
  have hnum : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 - 2) = Real.pi := by simp
  have hden : ∫ t in (0 : ℝ)..Real.pi,
      Real.sin t ^ (2 - 2) / (kropinaProfile (b' * Real.cos t)) ^ 2 =
      b' ^ 2 * (Real.pi / 2) := by
    have hfun : (fun t ↦ Real.sin t ^ (2 - 2) / (kropinaProfile (b' * Real.cos t)) ^ 2) =
        fun t ↦ b' ^ 2 * Real.cos t ^ 2 := by
      ext t
      simp only [Nat.sub_self, pow_zero, kropinaProfile_apply, inv_pow, one_div, inv_inv, mul_pow]
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_sq]
    simp
  rw [hnum, hden]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hb']

end KropinaVolume

/-! ### 5. Shen Mean Curvature Bridge -/

section ShenBridge

/-- At any full-rank immersion point `x` with `0 < matsumotoJetE b (jacobianMatrix φ x)`, the Shen
mean curvature in `minkowskiKropina3 b` agrees with the Minkowski mean curvature of the explicit
density `kropinaJetDensity b`. -/
theorem minkowskiShenMeanCurvature_minkowskiKropina3_eq {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) (v : EuclideanSpace ℝ (Fin 3)) :
    shenMeanCurvature (minkowskiKropina3 b) φ x v =
      minkowskiShenMeanCurvatureOfDensity (kropinaJetDensity b) φ x v := by
  rw [minkowskiKropina3_def, minkowskiKropinaSpace_def]
  exact shenMeanCurvature_eq_minkowski_of_eventuallyEq
    (minkowskiBHJetDensity_minkowskiKropina3_eventuallyEq hz hE).symm v

/-- **Normal-Direction Reduction in 3D Kropina Space.** At a `C^2` immersion point `x` with
`0 < matsumotoJetE b (jacobianMatrix φ x)`, Shen minimality is equivalent to vanishing of the
explicit density mean curvature along any single vector `v` transverse to the tangent plane
(i.e. `⟪v, surfaceNormalCross (jacobianMatrix φ x)⟫ ≠ 0`). -/
theorem isShenMinimalImmersionAt_minkowskiKropina3_iff_normal {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ x) (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪v, surfaceNormalCross (jacobianMatrix φ x)⟫ ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔
      minkowskiShenMeanCurvatureOfDensity (kropinaJetDensity b) φ x v = 0 := by
  have hφ_imm : IsImmersionAt φ x :=
    ⟨hφ.differentiableAt (by simp),
      (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mpr hz⟩
  have hℱ2 : ContDiffAt ℝ 2
      (minkowskiBHJetDensity (minkowskiKropinaNorm 2 b) : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
      (jacobianMatrix φ x) :=
    (contDiffAt_minkowskiBHJetDensity_minkowskiKropina3 hz hE).of_le (by simp)
  have hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x),
      IsRightGLEquivariantAt
        (minkowskiBHJetDensity (minkowskiKropinaNorm 2 b) : Matrix (Fin 3) (Fin 2) ℝ → ℝ) w :=
    Eventually.of_forall (isRightGLEquivariant_minkowskiBHJetDensity (minkowskiKropinaNorm 2 b))
  have hnorm : IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔
      shenMeanCurvature (minkowskiKropina3 b) φ x
        (surfaceNormalCross (jacobianMatrix φ x)) = 0 := by
    rw [minkowskiKropina3_def, minkowskiKropinaSpace_def]
    exact isShenMinimalImmersionAt_const_base_iff_normal hℱ2 hφ hφ_imm
  obtain ⟨c₀, c₁, c₂, hv_eq⟩ := exists_surfaceNormalCross_decomp hz v
  have hc₂ : c₂ ≠ 0 := by
    intro hc0
    apply hv
    rw [hv_eq, hc0, zero_smul, add_zero, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have h0 : ⟪(WithLp.toLp 2 fun i ↦ jacobianMatrix φ x i 0),
        surfaceNormalCross (jacobianMatrix φ x)⟫ = 0 := by
      rw [inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct]
      exact inner_surfaceNormalCross_col_zero (jacobianMatrix φ x)
    have h1 : ⟪(WithLp.toLp 2 fun i ↦ jacobianMatrix φ x i 1),
        surfaceNormalCross (jacobianMatrix φ x)⟫ = 0 := by
      rw [inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct]
      exact inner_surfaceNormalCross_col_one (jacobianMatrix φ x)
    rw [h0, h1]; ring
  have hH_v : shenMeanCurvature (minkowskiKropina3 b) φ x v =
      c₂ * shenMeanCurvature (minkowskiKropina3 b) φ x
        (surfaceNormalCross (jacobianMatrix φ x)) := by
    rw [minkowskiKropina3_def, minkowskiKropinaSpace_def]
    simp_rw [shenMeanCurvature_const_base]
    rw [hv_eq, minkowskiShenMeanCurvatureOfDensity_add, minkowskiShenMeanCurvatureOfDensity_add,
      minkowskiShenMeanCurvatureOfDensity_smul, minkowskiShenMeanCurvatureOfDensity_smul,
      minkowskiShenMeanCurvatureOfDensity_smul,
      minkowskiShenMeanCurvatureOfDensity_col_eq_zero hgl hℱ2 hφ 0,
      minkowskiShenMeanCurvatureOfDensity_col_eq_zero hgl hℱ2 hφ 1]
    ring
  rw [hnorm, ← minkowskiShenMeanCurvature_minkowskiKropina3_eq hz hE v, hH_v, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hc₂⟩

/-- **Sum-Form Characterization of Shen Minimality in 3D Kropina Space.** At an immersion point `x`
with `0 < matsumotoJetE b (jacobianMatrix φ x)`, Shen minimality holds iff the second-order PDE
contraction of `kropinaJetDensity b` vanishes against every ambient direction `v`. -/
theorem isShenMinimalImmersionAt_minkowskiKropina3_iff_sum {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsImmersionAt φ x) (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔
      ∀ v : EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin 3, (∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
          jetPartialDeriv2 (kropinaJetDensity b) (jacobianMatrix φ x) i ε j η *
            partialDeriv2 φ x j ε η) * v i = 0 := by
  have hz : Function.Injective (jacobianMatrix φ x).mulVec :=
    (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ.2
  rw [isShenMinimalImmersionAt_iff, and_iff_right (isImmersionAt_iff.mp hφ)]
  refine forall_congr' fun v ↦ ?_
  rw [minkowskiShenMeanCurvature_minkowskiKropina3_eq hz hE v,
    minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_sum (kropinaJetDensity_pos hz hE).ne' v]

/-- **Normal Sum-Form Characterization in 3D Kropina Space.** At a `C^2` immersion point `x` with
`0 < matsumotoJetE b (jacobianMatrix φ x)` and any vector `v` transverse to the tangent plane,
Shen minimality holds iff the second-order PDE contraction of `kropinaJetDensity b` vanishes
against `v`. -/
theorem isShenMinimalImmersionAt_minkowskiKropina3_iff_normal_sum {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ x) (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪v, surfaceNormalCross (jacobianMatrix φ x)⟫ ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔
      ∑ i : Fin 3, (∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        jetPartialDeriv2 (kropinaJetDensity b) (jacobianMatrix φ x) i ε j η *
          partialDeriv2 φ x j ε η) * v i = 0 := by
  rw [isShenMinimalImmersionAt_minkowskiKropina3_iff_normal hφ hz hE hv,
    minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_sum (kropinaJetDensity_pos hz hE).ne' v]

end ShenBridge

end Papers.arxiv_2102_05834
