module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricStructures.SpencerDelta
public import PaperLib.Geometry.GeometricStructures.ProlongedSymbol
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2105_15126.PlanarNonTensorial
public import Papers.arxiv_2105_15126.RiemannianCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Riemannian Prolongation, Christoffel Pullback, and Planar Curvature Splitting

This module formalizes the Christoffel prolongation identities and planar ($n = 2$) Spencer
curvature splitting from Section 3 of J.-F. Pommaret, *How Many Structure Constants Do Exist in
Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Metric, Christoffel, and Killing prolongation links**: bridges `partial2_eq_riemPartial` and
   `jacDet2_eq_det_jacobianMat`, functorial metric pullback `pullbackMetric_comp`, metric
   contraction `two_mul_sum_metric_coordChristoffel`, flat Christoffel transformation
   `pullbackMetric_euclidMetric2_coordChristoffel`, conformal scaling invariance of Christoffel
   symbols `coordChristoffel_const_smul`, and the Killing-to-connection prolongation identity
   `killingMedolaghi_prolong_identity`.
2. **Planar $n = 2$ Ricci simplification and `SpencerDelta` splitting**: explicit 2D Ricci entry
   identities `coordRicci_dim2_entries`, canonical embedding `coordRiemannToSkewTwoCovOne`, match
   with `MultilinearMap.ricciTraceSwap` and `MultilinearMap.skewTwoCovOneSpencerDecompEquiv`, exact
   dimension count $1 \times 2 \times 2 = 4 = 1 + 3$
   (`dim2_spencer_curvature_decomp_exact_and_dims`), and planar Killing symbol compatibility
   (`dim g₁ = 1`, `9 - 8 = 1`, `LinearMap.prolongSymbol3CokerEquiv` in
   `planarKillingSymbol_exact_and_dims`).

## Main declarations

- `partial2_eq_riemPartial`, `jacDet2_eq_det_jacobianMat`, `pullbackMetric_comp`
- `two_mul_sum_metric_coordChristoffel`, `pullbackMetric_euclidMetric2_coordChristoffel`,
  `coordChristoffel_const_smul`
- `killingMedolaghi_prolong_identity`, `killingMedolaghi_eq_zero_imp_connMedolaghi_eq_zero`
- `coordRicci_dim2_entries`, `coordRiemannToSkewTwoCovOne`, `coordRiemannToSkewTwoCovOne_def`,
  `coordRiemannToSkewTwoCovOne_apply`, `ricciTraceSwap_coordRiemannToSkewTwoCovOne`,
  `skewTwoCovOneSpencerDecompEquiv_coordRiemann`
- `dim2_spencer_curvature_decomp_exact_and_dims`, `planarKillingSymbol_exact_and_dims`

## Source correspondence

Read against `main.tex` (`arXiv:2105.15126v1`):
- Section 3 (`main.tex:183`, `188-192`, `219`): Christoffel contraction, prolongation of the
  Killing system `Ω = 0` to `Γ = 0`, and pullback formula `y^k_r Φ^r_{ij} = y^k_{ij}`.
- Section 3 (`main.tex:230-235`, `242`): planar $n = 2$ Ricci entry simplification, exact Spencer
  splitting `0 → S₂ T* → T* ⊗ T* → Λ² T* → 0`, curvature decomposition `4 = 1 + 3`, and planar
  Killing symbol cokernel `dim F₂ = 9 - 8 = 1`.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open Filter Set Topology
open scoped Matrix

private lemma contDiffAt_coord {n : ℕ} {k : WithTop ℕ∞} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ k f x) (j : Fin n) :
    ContDiffAt ℝ k (fun y ↦ f y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hf

/-! ### 1. Metric, Christoffel, and Killing prolongation links -/

/-- Exact identification between 2D scalar partial derivative `partial2` and general-dimension
`riemPartial`. -/
theorem partial2_eq_riemPartial (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    partial2 i f x = riemPartial i f x := by rw [partial2_apply, riemPartial_apply]

/-- Exact identification between 2D Jacobian determinant `jacDet2` and `(jacobianMat y x).det`.
-/
theorem jacDet2_eq_det_jacobianMat (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jacDet2 y x = (jacobianMat y x).det := by
  rw [jacDet2_apply, Matrix.det_fin_two]; simp only [jacobianMat_apply, partial2_eq_riemPartial]

private lemma jacobianMat_comp' {n : ℕ} {g f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMat (g ∘ f) x = jacobianMat g (f x) * jacobianMat f x := by
  ext k i
  rw [jacobianMat_apply_eq_fderiv (hg.comp x hf), fderiv_comp x hg hf,
    ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hvec : fderiv ℝ f x (Pi.single i 1) =
      ∑ r : Fin n, (fderiv ℝ f x (Pi.single i 1) r) • Pi.single r (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvec, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, jacobianMat_apply_eq_fderiv hg,
    jacobianMat_apply_eq_fderiv hf, mul_comm]

/-- Contravariant functoriality of metric pullback: `(g ∘ f)^* ω = f^* (g^* ω)`. -/
theorem pullbackMetric_comp {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {g f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    pullbackMetric ω (g ∘ f) x = pullbackMetric (pullbackMetric ω g) f x := by
  simp only [pullbackMetric_def, jacobianMat_comp' hg hf, Matrix.transpose_mul, Matrix.mul_assoc,
    Function.comp_apply]

/-- Metric contraction identity: when `(ω x).det ≠ 0`,
`2 ∑ r, ω_{kr} γ^r_{ij} = ∂_i ω_{kj} + ∂_j ω_{ik} - ∂_k ω_{ij}`. -/
theorem two_mul_sum_metric_coordChristoffel {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hdet : (ω x).det ≠ 0)
    (k i j : Fin n) :
    2 * ∑ r, ω x k r * coordChristoffel ω x r i j =
      riemPartial i (fun y ↦ ω y k j) x + riemPartial j (fun y ↦ ω y i k) x -
        riemPartial k (fun y ↦ ω y i j) x := by
  let T : Fin n → ℝ := fun s ↦ riemPartial i (fun y ↦ ω y s j) x +
    riemPartial j (fun y ↦ ω y i s) x - riemPartial s (fun y ↦ ω y i j) x
  have hinv (s) : ∑ r, ω x k r * (ω x)⁻¹ r s = if k = s then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
      (Matrix.mul_nonsing_inv (ω x) (isUnit_iff_ne_zero.mpr hdet)) k) s
  calc 2 * ∑ r, ω x k r * coordChristoffel ω x r i j
      = ∑ r, ∑ s, ω x k r * (ω x)⁻¹ r s * T s := by
        simp_rw [coordChristoffel_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s, (∑ r, ω x k r * (ω x)⁻¹ r s) * T s := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul ..).symm
    _ = T k := by simp [hinv]

private lemma pullbackMetric_one_coordChristoffel {n : ℕ}
    {y : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hy : ContDiffAt ℝ 2 y x) (hdet : (jacobianMat y x).det ≠ 0) (k i j : Fin n) :
    let Φ := pullbackMetric (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) y
    ∑ r, riemPartial r (fun z ↦ y z k) x * coordChristoffel Φ x r i j =
      riemPartial i (riemPartial j (fun z ↦ y z k)) x := by
  intro Φ
  have hyc (m) := contDiffAt_coord hy m
  have hyd (a m) : DifferentiableAt ℝ (riemPartial a (fun z ↦ y z m)) x :=
    (contDiffAt_riemPartial (m := 1) a (hyc m) (by norm_num)).differentiableAt one_ne_zero
  have hΦ_eq (a b) : (fun z ↦ Φ z a b) =
      fun z ↦ ∑ m, riemPartial a (fun w ↦ y w m) z * riemPartial b (fun w ↦ y w m) z :=
    funext fun z ↦ by simp [Φ, pullbackMetric_apply, Matrix.one_apply]
  have hΦ_det : (Φ x).det ≠ 0 := by
    rw [det_pullbackMetric, Matrix.det_one, one_mul]; exact pow_ne_zero 2 hdet
  have hdΦ (c a b) : riemPartial c (fun z ↦ Φ z a b) x = ∑ m,
      (riemPartial c (riemPartial a (fun w ↦ y w m)) x * riemPartial b (fun w ↦ y w m) x +
       riemPartial a (fun w ↦ y w m) x * riemPartial c (riemPartial b (fun w ↦ y w m)) x) := by
    rw [hΦ_eq a b, riemPartial_sum Finset.univ c fun m _ ↦ (hyd a m).fun_mul (hyd b m)]
    exact Finset.sum_congr rfl fun m _ ↦ riemPartial_mul c (hyd a m) (hyd b m)
  have hmv : (jacobianMat y x)ᵀ.mulVec
      (fun m ↦ ∑ r, riemPartial r (fun w ↦ y w m) x * coordChristoffel Φ x r i j) =
      (jacobianMat y x)ᵀ.mulVec (fun m ↦ riemPartial i (riemPartial j (fun w ↦ y w m)) x) := by
    ext s
    have hs := two_mul_sum_metric_coordChristoffel hΦ_det s i j
    have hcon : riemPartial i (fun z ↦ Φ z s j) x + riemPartial j (fun z ↦ Φ z i s) x -
        riemPartial s (fun z ↦ Φ z i j) x = 2 * ∑ m, riemPartial s (fun w ↦ y w m) x *
          riemPartial i (riemPartial j (fun w ↦ y w m)) x := by
      rw [hdΦ i s j, hdΦ j i s, hdΦ s i j, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [riemPartial_comm i s (hyc m), riemPartial_comm j s (hyc m),
        riemPartial_comm j i (hyc m)]; ring
    have hs0 : ∑ r, Φ x s r * coordChristoffel Φ x r i j = ∑ m, riemPartial s (fun w ↦ y w m) x *
        ∑ r, riemPartial r (fun w ↦ y w m) x * coordChristoffel Φ x r i j := by
      simp_rw [congrFun (hΦ_eq s _) x, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobianMat_apply]
    rw [← hs0]; linarith
  have hinv := congrArg ((jacobianMat y x)ᵀ)⁻¹.mulVec hmv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv; exact congrFun hinv k

/-- Flat pullback Christoffel identity (`main.tex:219`): for $C^2$ `y` with invertible Jacobian
at `x`, `Φ = pullbackMetric (fun _ ↦ euclidMetric2) y` satisfies
`∑ r, ∂_r y^k * coordChristoffel Φ x r i j = ∂_i ∂_j y^k`. -/
theorem pullbackMetric_euclidMetric2_coordChristoffel
    {y : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hy : ContDiffAt ℝ 2 y x) (hdet : (jacobianMat y x).det ≠ 0) (k i j : Fin 2) :
    let Φ := pullbackMetric (fun _ ↦ euclidMetric2) y
    ∑ r, riemPartial r (fun z ↦ y z k) x * coordChristoffel Φ x r i j =
      riemPartial i (riemPartial j (fun z ↦ y z k)) x := by
  simpa [euclidMetric2_def] using pullbackMetric_one_coordChristoffel hy hdet k i j

private lemma matrix_inv_const_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (ha : a ≠ 0) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  by_cases hdet : A.det = 0
  · simp [Matrix.inv_def, hdet]
  · have : Invertible a := invertibleOfNonzero ha
    rw [Matrix.inv_smul A a (isUnit_iff_ne_zero.mpr hdet), invOf_eq_inv]

/-- Constant nonzero conformal rescaling leaves all Christoffel symbols invariant:
`coordChristoffel (fun y ↦ a • ω y) x = coordChristoffel ω x` for `a ≠ 0`. -/
theorem coordChristoffel_const_smul {n : ℕ} {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hdiff : ∀ r s, DifferentiableAt ℝ (fun y ↦ ω y r s) x) :
    coordChristoffel (fun y ↦ a • ω y) x = coordChristoffel ω x := by
  ext k i j
  simp only [coordChristoffel_apply, matrix_inv_const_smul (ω x) ha, Matrix.smul_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [riemPartial_const_mul i a (hdiff r j), riemPartial_const_mul j a (hdiff i r),
    riemPartial_const_mul r a (hdiff i j)]
  field_simp [ha]

private lemma differentiableAt_matrix_det {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  rw [show (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M y (σ i) i from
    funext fun y ↦ Matrix.det_apply (M y)]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
  rw [show (fun y ↦ ∏ i, M y (σ i) i) = ∏ i : Fin n, fun y ↦ M y (σ i) i from
    funext fun y ↦ (Finset.prod_apply y Finset.univ fun i y ↦ M y (σ i) i).symm]
  exact Finset.prod_induction (fun i y ↦ M y (σ i) i) (fun f ↦ DifferentiableAt ℝ f x)
    (fun _ _ ha hb ↦ ha.fun_mul hb) (differentiableAt_const 1) fun i _ ↦ hM (σ i) i

private lemma differentiableAt_matrix_inv {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) (hdet : (M x).det ≠ 0) :
    ∀ a b, DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ a b) x := fun a b ↦ by
  have hadj : DifferentiableAt ℝ (fun y ↦ (M y).adjugate a b) x := by
    rw [show (fun y ↦ (M y).adjugate a b) =
        fun y ↦ ((M y).updateRow b (Pi.single a (1 : ℝ))).det from
      funext fun y ↦ Matrix.adjugate_apply (M y) a b]
    refine differentiableAt_matrix_det fun r s ↦ ?_
    by_cases hr : r = b
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hM r s
  have hdet_d := differentiableAt_matrix_det hM
  refine ((hdet_d.inv hdet).fun_mul hadj).congr_of_eventuallyEq
    ((hdet_d.continuousAt.eventually_ne hdet).mono fun y _ ↦ ?_)
  dsimp only; simp only [Pi.inv_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']

private lemma differentiableAt_coordChristoffel {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : (ω x).det ≠ 0) :
    ∀ k i j, DifferentiableAt ℝ (fun y ↦ coordChristoffel ω y k i j) x := fun k i j ↦ by
  have hinv_d := differentiableAt_matrix_inv
    (fun a b ↦ (hω_c2 a b).differentiableAt (by norm_num)) hdet
  have hd_d (c a b) : DifferentiableAt ℝ (riemPartial c (fun y ↦ ω y a b)) x :=
    (contDiffAt_riemPartial (m := 1) c (hω_c2 a b) (by norm_num)).differentiableAt one_ne_zero
  rw [show (fun y ↦ coordChristoffel ω y k i j) = fun y ↦ (1 / 2 : ℝ) * ∑ r, (ω y)⁻¹ k r *
      (riemPartial i (fun z ↦ ω z r j) y + riemPartial j (fun z ↦ ω z i r) y -
        riemPartial r (fun z ↦ ω z i j) y) from funext fun y ↦ coordChristoffel_apply ω y k i j]
  exact (DifferentiableAt.fun_sum fun r _ ↦ (hinv_d k r).mul
    (((hd_d i r j).add (hd_d j i r)).sub (hd_d r i j))).const_mul (1 / 2 : ℝ)

/-- Killing-to-connection prolongation identity (`main.tex:189–192`): for a symmetric invertible
$C^2$ metric `ω`, `γ = coordChristoffel ω`, and $C^2$ vector field `ξ`,
`2 ∑ s, ω_{ks} Γ^s_{ij} = ∂_i Ω_{kj} + ∂_j Ω_{ik} - ∂_k Ω_{ij} - 2 ∑ s, γ^s_{ij} Ω_{ks}`. -/
theorem killingMedolaghi_prolong_identity {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : (ω x).det ≠ 0)
    (hξ_c2 : ContDiffAt ℝ 2 ξ x) (k i j : Fin n) :
    2 * ∑ s, ω x k s * connMedolaghi (coordChristoffel ω) ξ x s i j =
      riemPartial i (fun y ↦ killingMedolaghi ω ξ y k j) x +
        riemPartial j (fun y ↦ killingMedolaghi ω ξ y i k) x -
        riemPartial k (fun y ↦ killingMedolaghi ω ξ y i j) x -
        2 * ∑ s, coordChristoffel ω x s i j * killingMedolaghi ω ξ x k s := by
  let γ := coordChristoffel ω
  let dω (c a b) := riemPartial c (fun y ↦ ω y a b) x
  let d2ω (c d a b) := riemPartial c (riemPartial d (fun y ↦ ω y a b)) x
  let dξ (a r) := riemPartial a (fun y ↦ ξ y r) x
  let d2ξ (a b r) := riemPartial a (riemPartial b (fun y ↦ ξ y r)) x
  have hω_d (a b) := (hω_c2 a b).differentiableAt (by norm_num)
  have hω_d1 (c a b) : DifferentiableAt ℝ (riemPartial c (fun y ↦ ω y a b)) x :=
    (contDiffAt_riemPartial (m := 1) c (hω_c2 a b) (by norm_num)).differentiableAt one_ne_zero
  have hξc (r) := contDiffAt_coord hξ_c2 r
  have hξ_d (r) := (hξc r).differentiableAt (by norm_num)
  have hξ_d1 (a r) : DifferentiableAt ℝ (riemPartial a (fun y ↦ ξ y r)) x :=
    (contDiffAt_riemPartial (m := 1) a (hξc r) (by norm_num)).differentiableAt one_ne_zero
  have hγ_d := differentiableAt_coordChristoffel hω_c2 hdet
  have hdet_ev : ∀ᶠ y in 𝓝 x, (ω y).det ≠ 0 :=
    (differentiableAt_matrix_det hω_d).continuousAt.eventually_ne hdet
  have hdΩ (c a b) : riemPartial c (fun y ↦ killingMedolaghi ω ξ y a b) x = ∑ r,
      (dω c r b * dξ a r + ω x r b * d2ξ c a r + (dω c a r * dξ b r + ω x a r * d2ξ c b r) +
        (dξ c r * dω r a b + ξ x r * d2ω c r a b)) := by
    have ht1 (r) := (hω_d r b).fun_mul (hξ_d1 a r)
    have ht2 (r) := (hω_d a r).fun_mul (hξ_d1 b r)
    have ht3 (r) := (hξ_d r).fun_mul (hω_d1 r a b)
    rw [show (fun y ↦ killingMedolaghi ω ξ y a b) = fun y ↦ ∑ r,
        (ω y r b * riemPartial a (fun z ↦ ξ z r) y + ω y a r * riemPartial b (fun z ↦ ξ z r) y +
          ξ y r * riemPartial r (fun z ↦ ω z a b) y) from
        funext fun y ↦ killingMedolaghi_apply ω ξ y a b,
      riemPartial_sum Finset.univ c fun r _ ↦ ((ht1 r).fun_add (ht2 r)).fun_add (ht3 r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [riemPartial_add c ((ht1 r).fun_add (ht2 r)) (ht3 r), riemPartial_add c (ht1 r) (ht2 r),
      riemPartial_mul c (hω_d r b) (hξ_d1 a r), riemPartial_mul c (hω_d a r) (hξ_d1 b r),
      riemPartial_mul c (hξ_d r) (hω_d1 r a b)]
  have hdγ (r) : 2 * ∑ s, (dω r k s * γ x s i j +
      ω x k s * riemPartial r (fun y ↦ γ y s i j) x) =
      d2ω r i k j + d2ω r j i k - d2ω r k i j := by
    have h0 := riemPartial_congr_nhds r <|
      hdet_ev.mono fun y hy ↦ two_mul_sum_metric_coordChristoffel hy k i j
    rw [riemPartial_const_mul r 2 (DifferentiableAt.fun_sum fun s _ ↦ (hω_d k s).fun_mul
        (hγ_d s i j)), riemPartial_sum Finset.univ r fun s _ ↦ (hω_d k s).fun_mul (hγ_d s i j),
      riemPartial_sub r ((hω_d1 i k j).fun_add (hω_d1 j i k)) (hω_d1 k i j),
      riemPartial_add r (hω_d1 i k j) (hω_d1 j i k)] at h0
    simp_rw [riemPartial_mul r (hω_d k _) (hγ_d _ i j)] at h0; exact h0
  let S0 := ∑ r, 2 * (ω x k r * d2ξ i j r)
  let S1 := ∑ r, (dω r k j + dω j r k - dω k r j) * dξ i r
  let S2 := ∑ r, (dω i k r + dω r i k - dω k i r) * dξ j r
  let S3 := ∑ r, (dω i r j + dω j i r - dω r i j) * dξ k r
  let S4 := ∑ r, ξ x r * (d2ω i r k j + d2ω j r i k - d2ω k r i j)
  have h2γ := two_mul_sum_metric_coordChristoffel hdet
  have hsw (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
      ∑ s, 2 * (a s * ∑ r, b s r * f r) = ∑ r, (2 * ∑ s, a s * b s r) * f r := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hB : ∑ s, 2 * (ω x k s * ∑ r, γ x s r j * dξ i r) = S1 := by
    rw [hsw (fun s ↦ ω x k s) (fun s r ↦ γ x s r j) (dξ i)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [h2γ k r j]
  have hC : ∑ s, 2 * (ω x k s * ∑ r, γ x s i r * dξ j r) = S2 := by
    rw [hsw (fun s ↦ ω x k s) (fun s r ↦ γ x s i r) (dξ j)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [h2γ k i r]
  have hE : ∑ s, 2 * (γ x s i j * ∑ r, ω x r s * dξ k r) = S3 := by
    rw [hsw (fun s ↦ γ x s i j) (fun s r ↦ ω x r s) (dξ k)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show 2 * ∑ s, γ x s i j * ω x r s = 2 * ∑ s, ω x r s * γ x s i j from
      congrArg (2 * ·) (Finset.sum_congr rfl fun s _ ↦ mul_comm _ _), h2γ r i j]
  have hD : ∑ s, 2 * (ω x k s * ∑ r, γ x r i j * dξ r s) =
      ∑ s, 2 * (γ x s i j * ∑ r, ω x k r * dξ s r) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hF : ∑ s, 2 * (ω x k s * ∑ r, ξ x r * riemPartial r (fun y ↦ γ y s i j) x) +
      ∑ s, 2 * (γ x s i j * ∑ r, ξ x r * dω r k s) = S4 := by
    have hF0 : ∑ s, 2 * (ω x k s * ∑ r, ξ x r * riemPartial r (fun y ↦ γ y s i j) x) +
        ∑ s, 2 * (γ x s i j * ∑ r, ξ x r * dω r k s) =
        ∑ r, ξ x r * (2 * ∑ s, (dω r k s * γ x s i j +
          ω x k s * riemPartial r (fun y ↦ γ y s i j) x)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hF0]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hdγ r, show d2ω r i k j = d2ω i r k j from riemPartial_comm r i (hω_c2 k j),
      show d2ω r j i k = d2ω j r i k from riemPartial_comm r j (hω_c2 i k),
      show d2ω r k i j = d2ω k r i j from riemPartial_comm r k (hω_c2 i j)]
  have hL1 : 2 * ∑ s, ω x k s * connMedolaghi γ ξ x s i j = S0 + S1 + S2 -
      (∑ s, 2 * (ω x k s * ∑ r, γ x r i j * dξ r s)) +
      ∑ s, 2 * (ω x k s * ∑ r, ξ x r * riemPartial r (fun y ↦ γ y s i j) x) := by
    have h (s) : 2 * (ω x k s * connMedolaghi γ ξ x s i j) = 2 * (ω x k s * d2ξ i j s) +
        2 * (ω x k s * ∑ r, γ x s r j * dξ i r) + 2 * (ω x k s * ∑ r, γ x s i r * dξ j r) -
        2 * (ω x k s * ∑ r, γ x r i j * dξ r s) +
        2 * (ω x k s * ∑ r, ξ x r * riemPartial r (fun y ↦ γ y s i j) x) := by
      rw [connMedolaghi_apply]; dsimp only [dξ, d2ξ]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [← hB, ← hC]; dsimp only [S0]
    rw [Finset.mul_sum]; simp_rw [h]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hL2 : 2 * ∑ s, γ x s i j * killingMedolaghi ω ξ x k s = S3 +
      (∑ s, 2 * (γ x s i j * ∑ r, ω x k r * dξ s r)) +
      ∑ s, 2 * (γ x s i j * ∑ r, ξ x r * dω r k s) := by
    have h (s) : 2 * (γ x s i j * killingMedolaghi ω ξ x k s) =
        2 * (γ x s i j * ∑ r, ω x r s * dξ k r) + 2 * (γ x s i j * ∑ r, ω x k r * dξ s r) +
        2 * (γ x s i j * ∑ r, ξ x r * dω r k s) := by
      rw [killingMedolaghi_apply]; dsimp only [dξ, dω]; simp only [Finset.sum_add_distrib]; ring
    rw [← hE, Finset.mul_sum]; simp_rw [h]; simp only [Finset.sum_add_distrib]
  have hRHS : riemPartial i (fun y ↦ killingMedolaghi ω ξ y k j) x +
      riemPartial j (fun y ↦ killingMedolaghi ω ξ y i k) x -
      riemPartial k (fun y ↦ killingMedolaghi ω ξ y i j) x = S0 + S1 + S2 + S3 + S4 := by
    rw [hdΩ i k j, hdΩ j i k, hdΩ k i j, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show d2ξ j i r = d2ξ i j r from riemPartial_comm j i (hξc r),
      show d2ξ k i r = d2ξ i k r from riemPartial_comm k i (hξc r),
      show d2ξ k j r = d2ξ j k r from riemPartial_comm k j (hξc r),
      hsymm.self_of_nhds.apply k r]; ring
  change 2 * ∑ s, ω x k s * connMedolaghi γ ξ x s i j =
    _ - 2 * ∑ s, γ x s i j * killingMedolaghi ω ξ x k s
  linarith [hL1, hL2, hD, hF, hRHS]

/-- If the Killing Medolaghi equations `Ω = 0` hold in a neighborhood of `x` for a symmetric
invertible $C^2$ metric `ω` and $C^2$ vector field `ξ`, then the prolonged connection Medolaghi
operator `connMedolaghi (coordChristoffel ω) ξ x` vanishes at `x`. -/
theorem killingMedolaghi_eq_zero_imp_connMedolaghi_eq_zero {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : (ω x).det ≠ 0)
    (hξ_c2 : ContDiffAt ℝ 2 ξ x)
    (hΩ : ∀ᶠ y in 𝓝 x, ∀ a b, killingMedolaghi ω ξ y a b = 0) (k i j : Fin n) :
    connMedolaghi (coordChristoffel ω) ξ x k i j = 0 := by
  have hmv : (ω x).mulVec (fun s ↦ connMedolaghi (coordChristoffel ω) ξ x s i j) = 0 := by
    ext m
    have hid := killingMedolaghi_prolong_identity hsymm hω_c2 hdet hξ_c2 m i j
    have hd (c a b) : riemPartial c (fun y ↦ killingMedolaghi ω ξ y a b) x = 0 := by
      rw [riemPartial_congr_nhds c (hΩ.mono fun y hy ↦ hy a b), riemPartial_const]
    have h0 : ∑ s, coordChristoffel ω x s i j * killingMedolaghi ω ξ x m s = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hΩ.self_of_nhds m s, mul_zero]
    rw [hd i m j, hd j i m, hd m i j, h0] at hid
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; linarith
  have hinv := congrArg (ω x)⁻¹.mulVec hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv; exact congrFun hinv k

/-! ### 2. Planar $n = 2$ Ricci simplification and `SpencerDelta` splitting -/

/-- Planar $n = 2$ Ricci tensor entry formulas (`main.tex:230–231`):
$\rho_{00} = \rho^1_{0,10}$, $\rho_{01} = \rho^0_{0,01}$, $\rho_{10} = \rho^1_{1,10}$, and
$\rho_{11} = \rho^0_{1,01}$. -/
theorem coordRicci_dim2_entries (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    coordRicci γ x 0 0 = coordRiemann γ x 1 0 1 0 ∧
      coordRicci γ x 0 1 = coordRiemann γ x 0 0 0 1 ∧
      coordRicci γ x 1 0 = coordRiemann γ x 1 1 1 0 ∧
      coordRicci γ x 1 1 = coordRiemann γ x 0 1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coordRicci_apply, Fin.sum_univ_two]

/-- Canonical embedding of the 2D coordinate Riemann tensor `coordRiemann γ x` into
`MultilinearMap.skewTwoCovOneSubmodule ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)` ($\Lambda^2 T^* \otimes T^*
\otimes T$). -/
noncomputable def coordRiemannToSkewTwoCovOne
    (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    MultilinearMap.skewTwoCovOneSubmodule ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  ⟨{ toFun := fun m k ↦ ∑ a, ∑ b, ∑ l, m 0 a * m 1 b * m 2 l * coordRiemann γ x k l a b
     map_update_add' := fun {inst} m i u v ↦ by
      cases Subsingleton.elim inst (instDecidableEqFin 3)
      ext k; fin_cases i <;> { simp [Fin.sum_univ_two]; ring }
     map_update_smul' := fun {inst} m i c u ↦ by
      cases Subsingleton.elim inst (instDecidableEqFin 3)
      ext k; fin_cases i <;> { simp [Fin.sum_univ_two]; ring } },
   fun u w ↦ by
    ext k; change (∑ a, ∑ b, ∑ l, u a * u b * w l * coordRiemann γ x k l a b) = 0
    have hneg : ∑ a, ∑ b, ∑ l, u a * u b * w l * coordRiemann γ x k l a b =
        -(∑ a, ∑ b, ∑ l, u a * u b * w l * coordRiemann γ x k l a b) := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun l _ ↦ by rw [coordRiemann_skew γ x k l a b]; ring
    linarith⟩

/-- Definitional evaluation of `coordRiemannToSkewTwoCovOne`. -/
theorem coordRiemannToSkewTwoCovOne_def
    (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ)
    (m : Fin 3 → Fin 2 → ℝ) (k : Fin 2) :
    (coordRiemannToSkewTwoCovOne γ x).1 m k =
      ∑ a, ∑ b, ∑ l, m 0 a * m 1 b * m 2 l * coordRiemann γ x k l a b := by rfl

/-- Pointwise evaluation of `coordRiemannToSkewTwoCovOne`. -/
@[simp] theorem coordRiemannToSkewTwoCovOne_apply
    (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ)
    (m : Fin 3 → Fin 2 → ℝ) (k : Fin 2) :
    (coordRiemannToSkewTwoCovOne γ x).1 m k =
      ∑ a, ∑ b, ∑ l, m 0 a * m 1 b * m 2 l * coordRiemann γ x k l a b := by rfl

/-- Evaluating `MultilinearMap.ricciTraceSwap` on `coordRiemannToSkewTwoCovOne γ x` in the
standard basis recovers `coordRicci γ x`. -/
theorem ricciTraceSwap_coordRiemannToSkewTwoCovOne
    (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    MultilinearMap.ricciTraceSwap (coordRiemannToSkewTwoCovOne γ x)
        (Pi.basisFun ℝ (Fin 2) i) (Pi.basisFun ℝ (Fin 2) j) = coordRicci γ x i j := by
  have h := coordRicci_dim2_entries γ x
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [MultilinearMap.ricciTraceSwap_basis_zero_zero, h.1]
    simp [Pi.basisFun_apply, Fin.sum_univ_two]
  · rw [MultilinearMap.ricciTraceSwap_basis_zero_one, h.2.1]
    simp [Pi.basisFun_apply, Fin.sum_univ_two]
  · rw [MultilinearMap.ricciTraceSwap_basis_one_zero, h.2.2.1]
    simp [Pi.basisFun_apply, Fin.sum_univ_two]
  · rw [MultilinearMap.ricciTraceSwap_basis_one_one, h.2.2.2]
    simp [Pi.basisFun_apply, Fin.sum_univ_two]

/-- The planar Spencer decomposition `MultilinearMap.skewTwoCovOneSpencerDecompEquiv` sends
`coordRiemannToSkewTwoCovOne γ x` to `((1/2)(ρ_{ij} - ρ_{ji}), (1/2)(ρ_{ij} + ρ_{ji}))`
(`main.tex:232–233`). -/
theorem skewTwoCovOneSpencerDecompEquiv_coordRiemann
    (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    let e := Pi.basisFun ℝ (Fin 2)
    let dec := MultilinearMap.skewTwoCovOneSpencerDecompEquiv
      (Module.finrank_fin_fun (R := ℝ) (n := 2)) (coordRiemannToSkewTwoCovOne γ x)
    dec.1 ![e i, e j] = (1 / 2 : ℝ) * (coordRicci γ x i j - coordRicci γ x j i) ∧
      dec.2.1 (e i) (e j) = (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) := by
  intro e dec
  simp only [dec, MultilinearMap.skewTwoCovOneSpencerDecompEquiv_fst,
    MultilinearMap.coe_skewTwoCovOneSpencerDecompEquiv_snd,
    smul_apply, LinearMap.smul_apply, LinearMap.spencerDelta2_apply,
    LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  dsimp only [e]
  rw [ricciTraceSwap_coordRiemannToSkewTwoCovOne, ricciTraceSwap_coordRiemannToSkewTwoCovOne]
  exact ⟨rfl, rfl⟩

/-- Exactness of `0 → S₂ T* → T* ⊗ T* → Λ² T* → 0`, the planar curvature splitting isomorphisms,
and the dimension count `1 * 2 * 2 = 4 = 1 + 3` (`main.tex:232–235`). -/
theorem dim2_spencer_curvature_decomp_exact_and_dims :
    Function.Injective (LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ).subtype ∧
    Function.Exact (LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ).subtype
      (LinearMap.spencerDelta2 (K := ℝ) (V := Fin 2 → ℝ)) ∧
    Function.Surjective (LinearMap.spencerDelta2 (K := ℝ) (V := Fin 2 → ℝ)) ∧
    Nonempty (LinearMap.BilinForm ℝ (Fin 2 → ℝ) ≃ₗ[ℝ]
      AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2) ×
        LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ) ∧
    Nonempty (MultilinearMap.skewTwoCovOneSubmodule ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ≃ₗ[ℝ]
      AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2) ×
        LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ) ∧
    Module.finrank ℝ (MultilinearMap.skewTwoCovOneSubmodule ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) = 4 ∧
    Module.finrank ℝ (LinearMap.BilinForm ℝ (Fin 2 → ℝ)) = 4 ∧
    Module.finrank ℝ (AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2)) = 1 ∧
    Module.finrank ℝ (LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ) = 3 := by
  have hdims := LinearMap.BilinMap.finrank_bilinForm_spencer_of_finrank_eq_two
    (K := ℝ) (V := Fin 2 → ℝ) (Module.finrank_fin_fun ℝ)
  have heq : LinearMap.BilinForm ℝ (Fin 2 → ℝ) ≃ₗ[ℝ]
      AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2) ×
        LinearMap.BilinMap.symmSubmodule ℝ (Fin 2 → ℝ) ℝ :=
    (LinearMap.BilinMap.symmProdAltEquivOfIsUnit (Fin 2 → ℝ) ℝ
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0))).symm.trans
      ((LinearEquiv.prodComm ℝ _ _).trans
        (LinearEquiv.prodCongr (AlternatingMap.altBilinSubmoduleEquiv ℝ (Fin 2 → ℝ) ℝ).symm
          (LinearEquiv.refl ℝ _)))
  exact ⟨Submodule.injective_subtype _, by rw [LinearMap.exact_iff,
      LinearMap.ker_spencerDelta2_eq_symmSubmodule, Submodule.range_subtype],
    LinearMap.spencerDelta2_surjective ℝ (Fin 2 → ℝ), ⟨heq⟩,
    ⟨MultilinearMap.skewTwoCovOneSpencerDecompEquiv (Module.finrank_fin_fun ℝ)⟩,
    by rw [MultilinearMap.finrank_skewTwoCovOneSubmodule, Module.finrank_fin_fun]; decide,
    hdims.1, hdims.2.1, hdims.2.2⟩

/-- Planar Killing symbol exactness and dimensions (`main.tex:242`):
`dim g₁ = 1`, `dim (S₂ T* ⊗ F₁) = 9`, `dim (S₃ T* ⊗ T) = 8`, `dim F₂ = 1 = 9 - 8`, and the
cokernel isomorphism `LinearMap.prolongSymbol3CokerEquiv` to `Λ² T* ⊗ g₁`. -/
theorem planarKillingSymbol_exact_and_dims :
    Module.finrank ℝ (LinearMap.ker LinearMap.planarKillingSymbol) = 1 ∧
    Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ)) = 9 ∧
    Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 3) (Fin 2 → ℝ) (Fin 2 → ℝ)) = 8 ∧
    LinearMap.ker (LinearMap.prolongSymbol3 LinearMap.planarKillingSymbol) = ⊥ ∧
    Module.finrank ℝ
      (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
        LinearMap.range (LinearMap.prolongSymbol3 LinearMap.planarKillingSymbol)) = 1 ∧
    Nonempty
      ((MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
        LinearMap.range (LinearMap.prolongSymbol3 LinearMap.planarKillingSymbol)) ≃ₗ[ℝ]
        AlternatingMap ℝ (Fin 2 → ℝ) (LinearMap.ker LinearMap.planarKillingSymbol) (Fin 2)) := by
  have hdim : Module.finrank ℝ
      (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 2 → ℝ)) =
      Module.finrank ℝ (Fin 2 → ℝ) * Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, Module.finrank_fin_fun,
      Module.finrank_fin_fun]; decide
  exact ⟨LinearMap.finrank_ker_planarKillingSymbol,
    by rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, Module.finrank_fin_fun,
      Module.finrank_fin_fun]; decide,
    by rw [MultilinearMap.finrank_symmetricSubmodule_finThree, Module.finrank_fin_fun]; decide,
    LinearMap.ker_prolongSymbol3_eq_bot_of_ker_prolongSymbol2_eq_bot
      LinearMap.ker_prolongSymbol2_planarKillingSymbol,
    LinearMap.finrank_quotient_prolongSymbol3_planarKillingSymbol,
    ⟨LinearMap.prolongSymbol3CokerEquiv (Module.finrank_fin_fun ℝ)
      LinearMap.ker_prolongSymbol2_planarKillingSymbol hdim⟩⟩

end Papers.arxiv_2105_15126
