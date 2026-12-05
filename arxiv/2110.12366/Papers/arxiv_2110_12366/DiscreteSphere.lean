module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2110_12366.DiscreteModels

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Discrete Lohe Flow on the Unit Sphere

Formalizes the unit-sphere invariance of the Euler-projection Lohe sphere schemes, the exact
reduction on `\mathbb{S}^1` to an arctangent discrete Kuramoto recurrence, the pairwise inner
product identities for the homogeneous sphere model, monotonicity of pairwise and centroid inner
products and the order parameter, and complete state aggregation on `\mathbb{S}^{d-1}` from
Section 3 of `arXiv:2110.12366v3`, proved under standard Lean axioms.

## Main declarations

- Sphere invariance: `discreteSpherePred_eq_sum`, `inner_toEuclideanLin_self_of_skewSymm`,
  `inner_sphereTangentProj_self`, `one_le_norm_discreteSpherePred_sq`,
  `norm_discreteSpherePred_pos`, `norm_discreteSphereStep_eq_one`,
  `norm_discreteSphereFlow_eq_one`, `one_le_norm_homogDiscreteSpherePred_sq`,
  `norm_homogDiscreteSpherePred_pos`, `norm_homogDiscreteSphereStep_eq_one`,
  `norm_homogDiscreteSphereFlow_eq_one`.
- Planar `\mathbb{S}^1` Kuramoto reduction: `circlePoint`, `planarSkew`,
  `discreteKuramotoArctanStep`, `discreteSpherePred_circlePoint`,
  `norm_discreteSpherePred_circlePoint`, `discreteSphereStep_circlePoint`.
- Homogeneous identities: `sphereUnitMean`, `inner_homogDiscreteSpherePred`,
  `norm_homogDiscreteSpherePred_sq`, `inner_homogDiscreteSphereStep`,
  `inner_homogDiscreteSphereStep_unitMean`.
- Monotonicity and aggregation: `sphereMinInner_homogDiscreteSphereFlow_pos`,
  `homogDiscreteSphereFlow_inner_mono`, `homogDiscreteSphereFlow_mean_inner_mono`,
  `homogDiscreteSphereFlow_orderParam_mono`, `tendsto_inner_homogDiscreteSphereFlow_one`,
  `tendsto_sphereDiam_homogDiscreteSphereFlow`, `tendsto_sphereDiam_discreteSphereFlow_zero`,
  `exists_discreteSphere_aggregation_witness`.

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2110.12366v3`):
- Euler-projection sphere invariance `(C-2)`, `(C-3)`, `(C-6)` (Sections 3.1–3.3).
- Discrete `\mathbb{S}^1` Kuramoto reduction `(C-4)`, `(C-4-2)`, `(C-5)` (Section 3.2).
- Pairwise inner product and norm identities `(C-6-2)`, `(C-6-3)`, `(C-7)` (Section 3.3).
- Monotonicity (Lemma 3.1) and complete state aggregation (Theorem 3.2, Section 3.3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix

variable {N d : ℕ}

/-! ### Sphere Invariance of Euler-Projection Schemes -/

/-- Pairwise summation form `(C-3)_1` of the intermediate Euler step `discreteSpherePred`. -/
theorem discreteSpherePred_eq_sum (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteSpherePred Ω κ h x i = x i + h • Matrix.toEuclideanLin (Ω i) (x i) +
      (κ * h / (N : ℝ)) • ∑ j : Fin N, (x j - inner ℝ (x j) (x i) • x i) := by
  have hsum : ((N : ℝ)⁻¹) • ∑ j : Fin N, (x j - inner ℝ (x j) (x i) • x i) =
      sphereTangentProj (x i) (sphereMean x) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, smul_smul, sphereTangentProj_def,
      sphereMean_def, inner_smul_right, inner_sum]
    simp_rw [real_inner_comm (x i)]
  rw [discreteSpherePred_def, div_eq_mul_inv, mul_smul (κ * h), hsum]

/-- A real skew-symmetric matrix maps every Euclidean vector to an orthogonal vector. -/
theorem inner_toEuclideanLin_self_of_skewSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (u : EuclideanSpace ℝ (Fin d)) : inner ℝ (Matrix.toEuclideanLin A u) u = 0 := by
  have hconj : Aᴴ = -A := by simpa using hA
  have hadj : inner ℝ (Matrix.toEuclideanLin A u) u = inner ℝ u (Matrix.toEuclideanLin Aᴴ u) := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_right _ u u).symm
  rw [hconj, map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm u] at hadj
  rw [real_inner_comm]; linarith

/-- For a unit vector `u`, `sphereTangentProj u y` is orthogonal to `u`. -/
theorem inner_sphereTangentProj_self {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : inner ℝ (sphereTangentProj u y) u = 0 := by
  rw [sphereTangentProj_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
  simp [real_inner_comm]

private lemma norm_add_sq_eq_one_add_of_ortho {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (huv : inner ℝ v u = 0) : ‖u + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, hu, real_inner_comm v u, huv]; ring

private lemma norm_inv_smul_eq_one {w : EuclideanSpace ℝ (Fin d)} (hw : 0 < ‖w‖) :
    ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw.ne']

/-- The intermediate state of `(C-3)` has squared norm at least `1` for skew-symmetric `Ω i` and
unit `x i`. -/
theorem one_le_norm_discreteSpherePred_sq {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {κ h : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hΩ : (Ω i)ᵀ = -Ω i) (hx : ‖x i‖ = 1) :
    1 ≤ ‖discreteSpherePred Ω κ h x i‖ ^ 2 := by
  let v := h • Matrix.toEuclideanLin (Ω i) (x i) +
    (κ * h) • sphereTangentProj (x i) (sphereMean x)
  have hortho : inner ℝ v (x i) = 0 := by
    simp [v, inner_add_left, inner_smul_left, inner_toEuclideanLin_self_of_skewSymm hΩ,
      inner_sphereTangentProj_self hx]
  rw [discreteSpherePred_def, add_assoc, norm_add_sq_eq_one_add_of_ortho hx hortho]
  linarith [sq_nonneg ‖v‖]

/-- The intermediate state of `(C-3)` has positive norm for skew-symmetric `Ω i` and unit `x i`. -/
theorem norm_discreteSpherePred_pos {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {κ h : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hΩ : (Ω i)ᵀ = -Ω i) (hx : ‖x i‖ = 1) :
    0 < ‖discreteSpherePred Ω κ h x i‖ := by
  nlinarith [one_le_norm_discreteSpherePred_sq (κ := κ) (h := h) hΩ hx,
    norm_nonneg (discreteSpherePred Ω κ h x i)]

/-- `discreteSphereStep` preserves `\mathbb{S}^{d-1}` under skew-symmetric `Ω i`. -/
theorem norm_discreteSphereStep_eq_one {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {κ h : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hΩ : (Ω i)ᵀ = -Ω i) (hx : ‖x i‖ = 1) :
    ‖discreteSphereStep Ω κ h x i‖ = 1 := by
  rw [discreteSphereStep_def]; exact norm_inv_smul_eq_one (norm_discreteSpherePred_pos hΩ hx)

/-- Every iterate of `discreteSphereFlow` lies on `\mathbb{S}^{d-1}` for skew-symmetric `Ω` and
unit initial data. -/
theorem norm_discreteSphereFlow_eq_one {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {κ h : ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ‖x₀ i‖ = 1) (n : ℕ) (i : Fin N) :
    ‖discreteSphereFlow Ω κ h x₀ n i‖ = 1 := by
  induction n generalizing i with
  | zero => rw [discreteSphereFlow_zero]; exact hx₀ i
  | succ k ih => rw [discreteSphereFlow_succ]; exact norm_discreteSphereStep_eq_one (hΩ i) (ih i)

/-- The homogeneous intermediate state of `(C-6)` has squared norm at least `1` when
`‖x i‖ = 1`. -/
theorem one_le_norm_homogDiscreteSpherePred_sq {β : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hx : ‖x i‖ = 1) :
    1 ≤ ‖homogDiscreteSpherePred β x i‖ ^ 2 := by
  let v := β • sphereTangentProj (x i) (sphereMean x)
  have hortho : inner ℝ v (x i) = 0 := by
    simp [v, inner_smul_left, inner_sphereTangentProj_self hx]
  rw [homogDiscreteSpherePred_def, norm_add_sq_eq_one_add_of_ortho hx hortho]
  linarith [sq_nonneg ‖v‖]

/-- The homogeneous intermediate state of `(C-6)` has strictly positive norm when `‖x i‖ = 1`. -/
theorem norm_homogDiscreteSpherePred_pos {β : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hx : ‖x i‖ = 1) : 0 < ‖homogDiscreteSpherePred β x i‖ := by
  nlinarith [one_le_norm_homogDiscreteSpherePred_sq (β := β) hx,
    norm_nonneg (homogDiscreteSpherePred β x i)]

/-- One-step update `homogDiscreteSphereStep` maps unit vectors to unit vectors. -/
theorem norm_homogDiscreteSphereStep_eq_one {β : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hx : ‖x i‖ = 1) : ‖homogDiscreteSphereStep β x i‖ = 1 := by
  rw [homogDiscreteSphereStep_def]
  exact norm_inv_smul_eq_one (norm_homogDiscreteSpherePred_pos hx)

/-- Every iterate of `homogDiscreteSphereFlow` has unit norm for unit initial data. -/
theorem norm_homogDiscreteSphereFlow_eq_one {β : ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ‖x₀ i‖ = 1) (n : ℕ) (i : Fin N) : ‖homogDiscreteSphereFlow β x₀ n i‖ = 1 := by
  induction n generalizing i with
  | zero => rw [homogDiscreteSphereFlow_zero]; exact hx₀ i
  | succ k ih =>
    rw [homogDiscreteSphereFlow_succ]; exact norm_homogDiscreteSphereStep_eq_one (ih i)

/-! ### Discrete `\mathbb{S}^1` Reduction to the Arctangent Kuramoto Model -/

private lemma euclidean_fin2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext k; fin_cases k
  · exact h0
  · exact h1

/-- Point `(\cos \theta, \sin \theta)` on `\mathbb{S}^1 \subset \mathbb{R}^2` in `(C-4)`. -/
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem circlePoint_def (θ : ℝ) :
    circlePoint θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- Every `circlePoint θ` has unit Euclidean norm. -/
@[simp]
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  have hsq : ‖circlePoint θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, circlePoint_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (circlePoint θ)]

/-- Inner product of two unit-circle points in terms of the angle difference. -/
theorem inner_circlePoint (θ₁ θ₂ : ℝ) :
    inner ℝ (circlePoint θ₁) (circlePoint θ₂) = Real.cos (θ₂ - θ₁) := by
  rw [circlePoint_def, circlePoint_def, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]

/-- Planar `2 × 2` skew-symmetric natural-frequency matrix in `(C-4)`. -/
def planarSkew (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -ν], ![ν, 0]]

theorem planarSkew_def (ν : ℝ) : planarSkew ν = Matrix.of ![![0, -ν], ![ν, 0]] := by rfl

/-- `planarSkew ν` is skew-symmetric. -/
@[simp]
theorem transpose_planarSkew (ν : ℝ) : (planarSkew ν)ᵀ = -planarSkew ν := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarSkew_def]

/-- Exact one-step discrete Kuramoto angle map `(C-5)_2` induced on `\mathbb{S}^1`. -/
noncomputable def discreteKuramotoArctanStep (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  θ i + Real.arctan (ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i))

theorem discreteKuramotoArctanStep_def (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    discreteKuramotoArctanStep ν κ h θ i = θ i + Real.arctan
      (ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)) := by rfl

private lemma circlePoint_sub_proj (θ₁ θ₂ : ℝ) :
    circlePoint θ₂ - inner ℝ (circlePoint θ₂) (circlePoint θ₁) • circlePoint θ₁ =
      Real.sin (θ₂ - θ₁) • WithLp.toLp 2 ![-Real.sin θ₁, Real.cos θ₁] := by
  rw [real_inner_comm, inner_circlePoint]
  have hsc := Real.sin_sq_add_cos_sq θ₁
  refine euclidean_fin2_ext ?_ ?_ <;>
    (rw [circlePoint_def, circlePoint_def]; dsimp; rw [Real.sin_sub, Real.cos_sub])
  · linear_combination -Real.cos θ₂ * hsc
  · linear_combination -Real.sin θ₂ * hsc

/-- Tangent decomposition `(C-4-2)` of `discreteSpherePred` on `\mathbb{S}^1`. -/
theorem discreteSpherePred_circlePoint (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    discreteSpherePred (fun k ↦ planarSkew (ν k)) κ h (fun k ↦ circlePoint (θ k)) i =
      circlePoint (θ i) +
        (ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)) •
          WithLp.toLp 2 ![-Real.sin (θ i), Real.cos (θ i)] := by
  rw [discreteSpherePred_eq_sum]
  have hskew : h • Matrix.toEuclideanLin (planarSkew (ν i)) (circlePoint (θ i)) =
      (ν i * h) • WithLp.toLp 2 ![-Real.sin (θ i), Real.cos (θ i)] := by
    refine euclidean_fin2_ext ?_ ?_ <;>
      (simp only [planarSkew_def, circlePoint_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply];
       dsimp [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp; ring)
  have hsum : ∑ j : Fin N,
      (circlePoint (θ j) - inner ℝ (circlePoint (θ j)) (circlePoint (θ i)) • circlePoint (θ i)) =
      (∑ j : Fin N, Real.sin (θ j - θ i)) • WithLp.toLp 2 ![-Real.sin (θ i), Real.cos (θ i)] := by
    simp_rw [circlePoint_sub_proj, Finset.sum_smul]
  rw [hskew, hsum, smul_smul, add_assoc, ← add_smul]

/-- Predictor norm formula `(C-5)_1` on `\mathbb{S}^1`. -/
theorem norm_discreteSpherePred_circlePoint (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ)
    (i : Fin N) :
    ‖discreteSpherePred (fun k ↦ planarSkew (ν k)) κ h (fun k ↦ circlePoint (θ k)) i‖ =
      (Real.cos (Real.arctan
        (ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i))))⁻¹ := by
  set s : ℝ := ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)
  have hsq : ‖discreteSpherePred (fun k ↦ planarSkew (ν k)) κ h
      (fun k ↦ circlePoint (θ k)) i‖ ^ 2 = 1 + s ^ 2 := by
    rw [discreteSpherePred_circlePoint, ← real_inner_self_eq_norm_sq, circlePoint_def,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    linear_combination (1 + s ^ 2) * Real.sin_sq_add_cos_sq (θ i)
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.cos_arctan, one_div, inv_inv]

/-- Exact one-step reduction `(C-5)_2` of `discreteSphereStep` on `\mathbb{S}^1` to
`discreteKuramotoArctanStep`. -/
theorem discreteSphereStep_circlePoint (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    discreteSphereStep (fun k ↦ planarSkew (ν k)) κ h (fun k ↦ circlePoint (θ k)) i =
      circlePoint (discreteKuramotoArctanStep ν κ h θ i) := by
  rw [discreteSphereStep_def, norm_discreteSpherePred_circlePoint, inv_inv,
    discreteSpherePred_circlePoint, discreteKuramotoArctanStep_def]
  set s : ℝ := ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)
  have htan : Real.cos (Real.arctan s) * s = Real.sin (Real.arctan s) := by
    rw [Real.cos_arctan, Real.sin_arctan]; ring
  refine euclidean_fin2_ext ?_ ?_ <;> (rw [circlePoint_def, circlePoint_def]; dsimp)
  · rw [Real.cos_add]; linear_combination -Real.sin (θ i) * htan
  · rw [Real.sin_add]; linear_combination Real.cos (θ i) * htan

/-! ### Algebraic Identities for the Homogeneous Sphere Model -/

/-- Normalized ensemble centroid `\hat{\mathbf{x}}_c := \rho^{-1} \mathbf{x}_c` in `(C-6-1-1)`. -/
noncomputable def sphereUnitMean (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (sphereOrderParam x)⁻¹ • sphereMean x

theorem sphereUnitMean_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereUnitMean x = (sphereOrderParam x)⁻¹ • sphereMean x := by rfl

/-- When `0 < sphereOrderParam x`, `sphereUnitMean x` has unit norm. -/
theorem norm_sphereUnitMean {x : Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < sphereOrderParam x) :
    ‖sphereUnitMean x‖ = 1 := by
  rw [sphereUnitMean_def, sphereOrderParam_def] at *; exact norm_inv_smul_eq_one hρ

/-- Decomposition `\mathbf{x}_c = \rho \hat{\mathbf{x}}_c` when `0 < \rho`. -/
theorem sphereOrderParam_smul_sphereUnitMean {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < sphereOrderParam x) : sphereOrderParam x • sphereUnitMean x = sphereMean x := by
  rw [sphereUnitMean_def, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

/-- Pairwise inner product expansion `(C-6-2)` for `homogDiscreteSpherePred`. -/
theorem inner_homogDiscreteSpherePred (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    inner ℝ (homogDiscreteSpherePred β x i) (homogDiscreteSpherePred β x j) =
      inner ℝ (x i) (x j) + β * inner ℝ (x i + x j) (sphereMean x) * (1 - inner ℝ (x i) (x j)) +
        β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x i) (sphereMean x) ^ 2 -
          inner ℝ (x j) (sphereMean x) ^ 2 +
          inner ℝ (x i) (sphereMean x) * inner ℝ (x j) (sphereMean x) * inner ℝ (x i) (x j)) := by
  have hrewrite (k : Fin N) : homogDiscreteSpherePred β x k =
      (1 - β * inner ℝ (x k) (sphereMean x)) • x k + β • sphereMean x := by
    rw [homogDiscreteSpherePred_def, sphereTangentProj_def, smul_sub, smul_smul, sub_smul,
      one_smul]; abel
  rw [hrewrite i, hrewrite j, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    ← sphereOrderParam_def, real_inner_comm (sphereMean x) (x j)]
  simp only [conj_trivial]; ring

/-- Squared intermediate-state norm identity `(C-6-3)` for unit vectors in terms of
`sphereMean`. -/
theorem norm_homogDiscreteSpherePred_sq (β : ℝ) {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hx : ‖x i‖ = 1) : ‖homogDiscreteSpherePred β x i‖ ^ 2 =
      1 + β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x i) (sphereMean x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_homogDiscreteSpherePred, real_inner_self_eq_norm_sq, hx]
  ring

/-- One-step pairwise inner product formula `(C-7)` for `homogDiscreteSphereStep`. -/
theorem inner_homogDiscreteSphereStep (β : ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hxi : ‖x i‖ = 1) (hxj : ‖x j‖ = 1) :
    inner ℝ (homogDiscreteSphereStep β x i) (homogDiscreteSphereStep β x j) =
      (inner ℝ (x i) (x j) + β * inner ℝ (x i + x j) (sphereMean x) * (1 - inner ℝ (x i) (x j)) +
        β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x i) (sphereMean x) ^ 2 -
          inner ℝ (x j) (sphereMean x) ^ 2 +
          inner ℝ (x i) (sphereMean x) * inner ℝ (x j) (sphereMean x) * inner ℝ (x i) (x j))) /
      (Real.sqrt (1 + β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x i) (sphereMean x) ^ 2)) *
        Real.sqrt (1 + β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x j) (sphereMean x) ^ 2))) := by
  rw [homogDiscreteSphereStep_def, homogDiscreteSphereStep_def, inner_smul_left, inner_smul_right,
    conj_trivial, inner_homogDiscreteSpherePred,
    ← Real.sqrt_sq (norm_nonneg (homogDiscreteSpherePred β x i)),
    ← Real.sqrt_sq (norm_nonneg (homogDiscreteSpherePred β x j)),
    norm_homogDiscreteSpherePred_sq β hxi, norm_homogDiscreteSpherePred_sq β hxj]
  ring

/-- Normalized centroid form of `(C-7)` in terms of `\rho` and `\hat{\mathbf{x}}_c` when
`‖x i‖ = 1`, `‖x j‖ = 1`, and `0 < sphereOrderParam x`. -/
theorem inner_homogDiscreteSphereStep_unitMean (β : ℝ) {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i j : Fin N} (hxi : ‖x i‖ = 1) (hxj : ‖x j‖ = 1) (hρ : 0 < sphereOrderParam x) :
    inner ℝ (homogDiscreteSphereStep β x i) (homogDiscreteSphereStep β x j) =
      (inner ℝ (x i) (x j) + (β * sphereOrderParam x) * inner ℝ (sphereUnitMean x) (x i + x j) *
        (1 - inner ℝ (x i) (x j)) + (β * sphereOrderParam x) ^ 2 *
          (1 - inner ℝ (sphereUnitMean x) (x i) ^ 2 - inner ℝ (sphereUnitMean x) (x j) ^ 2 +
            inner ℝ (sphereUnitMean x) (x i) * inner ℝ (sphereUnitMean x) (x j) *
              inner ℝ (x i) (x j))) /
      (Real.sqrt (1 + (β * sphereOrderParam x) ^ 2 * (1 - inner ℝ (sphereUnitMean x) (x i) ^ 2)) *
        Real.sqrt (1 + (β * sphereOrderParam x) ^ 2 *
          (1 - inner ℝ (sphereUnitMean x) (x j) ^ 2))) := by
  rw [inner_homogDiscreteSphereStep β hxi hxj, ← sphereOrderParam_smul_sphereUnitMean hρ]
  simp only [inner_smul_right, real_inner_comm _ (sphereUnitMean x)]
  have hsq (a : ℝ) : 1 + β ^ 2 * (sphereOrderParam x ^ 2 - (sphereOrderParam x * a) ^ 2) =
      1 + (β * sphereOrderParam x) ^ 2 * (1 - a ^ 2) := by ring
  rw [hsq, hsq]; ring

/-! ### Monotonicity Along Homogeneous Discrete Sphere Trajectories (Lemma 3.1) -/

private lemma sqrt_one_add_mul_sqrt_one_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.sqrt (1 + s) * Real.sqrt (1 + t) ≤ 1 + (s + t) / 2 := by
  rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq (by linarith : 0 ≤ 1 + (s + t) / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s - t)])

private lemma sq_inner_sub_le {u v y : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (inner ℝ (u - v) y) ^ 2 ≤ 2 * (1 - inner ℝ u v) * ‖y‖ ^ 2 := by
  have hmul : |inner ℝ (u - v) y| ^ 2 ≤ (‖u - v‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u - v) y) 2
  have hnorm : ‖u - v‖ ^ 2 = 2 * (1 - inner ℝ u v) := by rw [norm_sub_sq_real, hu, hv]; ring
  simpa [sq_abs, mul_pow, hnorm] using hmul

private lemma inner_mean_eq_avg (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    inner ℝ (x i) (sphereMean x) = (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (x i) (x j) := by
  rw [sphereMean_def, inner_smul_right, inner_sum]

private lemma sphereOrderParam_sq_eq_sum_inner (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereOrderParam x ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, inner ℝ (x i) (x j) := by
  rw [sphereOrderParam_def, ← real_inner_self_eq_norm_sq, sphereMean_def, inner_smul_left,
    inner_smul_right, conj_trivial, sum_inner]
  simp_rw [inner_sum]; ring

private lemma sphereOrderParam_le_one [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) : sphereOrderParam x ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [sphereOrderParam_def, sphereMean_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hN)]
  have hsum : ‖∑ j : Fin N, x j‖ ≤ N := (norm_sum_le _ _).trans <| by
    rw [Finset.sum_congr rfl fun j _ ↦ hx j]; simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')

private lemma sphereMinInner_le_inner_mean [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : sphereMinInner x ≤ inner ℝ (x i) (sphereMean x) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : (N : ℝ) * sphereMinInner x ≤ ∑ j : Fin N, inner ℝ (x i) (x j) := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ sphereMinInner_le x i j
  rw [inner_mean_eq_avg, ← inv_mul_cancel_left₀ hN.ne' (sphereMinInner x)]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)

private lemma inner_mean_le_sphereOrderParam {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hxi : ‖x i‖ = 1) : inner ℝ (x i) (sphereMean x) ≤ sphereOrderParam x := by
  simpa [hxi, sphereOrderParam_def] using real_inner_le_norm (x i) (sphereMean x)

private lemma step_num_sub_den_bound {β ρ ai aj b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ1 : ρ ≤ 1)
    (hai0 : 0 ≤ ai) (haj0 : 0 ≤ aj) (haiρ : ai ≤ ρ) (hajρ : aj ≤ ρ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hcs : (ai - aj) ^ 2 ≤ 2 * (1 - b) * ρ ^ 2) :
    0 ≤ β * (ai + aj) * (1 - b) * (1 - β * (ai + aj) / 2) ∧
      β * (ai + aj) * (1 - b) * (1 - β * (ai + aj) / 2) ≤
        (b + β * (ai + aj) * (1 - b) + β ^ 2 * (ρ ^ 2 - ai ^ 2 - aj ^ 2 + ai * aj * b)) -
          b * (Real.sqrt (1 + β ^ 2 * (ρ ^ 2 - ai ^ 2)) *
            Real.sqrt (1 + β ^ 2 * (ρ ^ 2 - aj ^ 2))) := by
  have hsi := mul_nonneg (sq_nonneg β) (by nlinarith only [hai0, haiρ] : 0 ≤ ρ ^ 2 - ai ^ 2)
  have hsj := mul_nonneg (sq_nonneg β) (by nlinarith only [haj0, hajρ] : 0 ≤ ρ ^ 2 - aj ^ 2)
  have hden := (sqrt_one_add_mul_sqrt_one_add_le hsi hsj).trans_eq
    (by ring : 1 + (β ^ 2 * (ρ ^ 2 - ai ^ 2) + β ^ 2 * (ρ ^ 2 - aj ^ 2)) / 2 =
      1 + β ^ 2 * (ρ ^ 2 - (ai ^ 2 + aj ^ 2) / 2))
  have hbd := mul_le_mul_of_nonneg_left hden hb0
  have hid : (b + β * (ai + aj) * (1 - b) + β ^ 2 * (ρ ^ 2 - ai ^ 2 - aj ^ 2 + ai * aj * b)) -
      b * (1 + β ^ 2 * (ρ ^ 2 - (ai ^ 2 + aj ^ 2) / 2)) =
      β * (ai + aj) * (1 - b) * (1 - β * (ai + aj) / 2) +
        β ^ 2 * (ρ ^ 2 * (1 - b) - (ai - aj) ^ 2 / 2) := by ring
  have hsum : ai + aj ≤ 2 := by linarith
  have hfac : 0 ≤ 1 - β * (ai + aj) / 2 := by nlinarith only [hβ0, hβ1, hai0, haj0, hsum]
  have ht1 : 0 ≤ β * (ai + aj) * (1 - b) * (1 - β * (ai + aj) / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ0 (by linarith)) (by linarith)) hfac
  have ht2 := mul_nonneg (sq_nonneg β) (by linarith : 0 ≤ ρ ^ 2 * (1 - b) - (ai - aj) ^ 2 / 2)
  exact ⟨ht1, by linarith⟩

private lemma homogDiscreteSphereStep_inner_ge [NeZero N] {β : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ k, ‖x k‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB : 0 < sphereMinInner x) (i j : Fin N) :
    inner ℝ (x i) (x j) ≤
      inner ℝ (homogDiscreteSphereStep β x i) (homogDiscreteSphereStep β x j) := by
  have hb0 : 0 ≤ inner ℝ (x i) (x j) := (hB.trans_le (sphereMinInner_le x i j)).le
  have hb1 : inner ℝ (x i) (x j) ≤ 1 := by simpa [hx i, hx j] using real_inner_le_norm (x i) (x j)
  have ha0 (k : Fin N) := (hB.trans_le (sphereMinInner_le_inner_mean x k)).le
  have haρ (k : Fin N) := inner_mean_le_sphereOrderParam (hx k)
  have hcs : (inner ℝ (x i) (sphereMean x) - inner ℝ (x j) (sphereMean x)) ^ 2 ≤
      2 * (1 - inner ℝ (x i) (x j)) * sphereOrderParam x ^ 2 := by
    simpa [inner_sub_left, sphereOrderParam_def] using
      sq_inner_sub_le (hx i) (hx j) (y := sphereMean x)
  obtain ⟨ht1, hdiff⟩ := step_num_sub_den_bound
    hβ_pos.le hβ_le (sphereOrderParam_le_one hx) (ha0 i) (ha0 j) (haρ i) (haρ j) hb0 hb1 hcs
  have hpos (k : Fin N) :
      0 < Real.sqrt (1 + β ^ 2 * (sphereOrderParam x ^ 2 - inner ℝ (x k) (sphereMean x) ^ 2)) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg β) (by nlinarith only [ha0 k, haρ k])))
  rw [inner_homogDiscreteSphereStep β (hx i) (hx j), inner_add_left,
    le_div_iff₀ (mul_pos (hpos i) (hpos j))]
  linarith

/-- Along `homogDiscreteSphereFlow` with `0 < β ≤ 1` and `0 < sphereMinInner x₀`, `sphereMinInner`
remains strictly positive at every step. -/
theorem sphereMinInner_homogDiscreteSphereFlow_pos [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) (n : ℕ) :
    0 < sphereMinInner (homogDiscreteSphereFlow β x₀ n) := by
  induction n with
  | zero => rw [homogDiscreteSphereFlow_zero]; exact hB₀
  | succ k ih =>
    rw [homogDiscreteSphereFlow_succ]
    refine ih.trans_le (le_sphereMinInner_iff.mpr fun i j ↦ (sphereMinInner_le _ i j).trans ?_)
    exact homogDiscreteSphereStep_inner_ge
      (norm_homogDiscreteSphereFlow_eq_one hx₀ k) hβ_pos hβ_le ih i j

/-- **Lemma 3.1(i)**: pairwise inner products
`\langle \mathbf{x}_i(n), \mathbf{x}_j(n) \rangle` are nondecreasing along
`homogDiscreteSphereFlow` when `0 < β ≤ 1` and `0 < sphereMinInner x₀`. -/
theorem homogDiscreteSphereFlow_inner_mono [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) (n : ℕ) (i j : Fin N) :
    inner ℝ (homogDiscreteSphereFlow β x₀ n i) (homogDiscreteSphereFlow β x₀ n j) ≤
      inner ℝ (homogDiscreteSphereFlow β x₀ (n + 1) i)
        (homogDiscreteSphereFlow β x₀ (n + 1) j) := by
  rw [homogDiscreteSphereFlow_succ]
  exact homogDiscreteSphereStep_inner_ge (norm_homogDiscreteSphereFlow_eq_one hx₀ n) hβ_pos hβ_le
    (sphereMinInner_homogDiscreteSphereFlow_pos hx₀ hβ_pos hβ_le hB₀ n) i j

/-- **Lemma 3.1(ii)**: centroid inner products
`\langle \mathbf{x}_i(n), \mathbf{x}_c(n) \rangle` are nondecreasing along
`homogDiscreteSphereFlow` when `0 < β ≤ 1` and `0 < sphereMinInner x₀`. -/
theorem homogDiscreteSphereFlow_mean_inner_mono [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) (n : ℕ) (i : Fin N) :
    inner ℝ (homogDiscreteSphereFlow β x₀ n i) (sphereMean (homogDiscreteSphereFlow β x₀ n)) ≤
      inner ℝ (homogDiscreteSphereFlow β x₀ (n + 1) i)
        (sphereMean (homogDiscreteSphereFlow β x₀ (n + 1))) := by
  rw [inner_mean_eq_avg, inner_mean_eq_avg]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ homogDiscreteSphereFlow_inner_mono hx₀ hβ_pos hβ_le hB₀ n i j)
    (by positivity)

/-- **Lemma 3.1(ii)**: the order parameter `sphereOrderParam` is nondecreasing
along `homogDiscreteSphereFlow` when `0 < β ≤ 1` and `0 < sphereMinInner x₀`. -/
theorem homogDiscreteSphereFlow_orderParam_mono [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) (n : ℕ) :
    sphereOrderParam (homogDiscreteSphereFlow β x₀ n) ≤
      sphereOrderParam (homogDiscreteSphereFlow β x₀ (n + 1)) := by
  have hsq : sphereOrderParam (homogDiscreteSphereFlow β x₀ n) ^ 2 ≤
      sphereOrderParam (homogDiscreteSphereFlow β x₀ (n + 1)) ^ 2 := by
    rw [sphereOrderParam_sq_eq_sum_inner, sphereOrderParam_sq_eq_sum_inner]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      homogDiscreteSphereFlow_inner_mono hx₀ hβ_pos hβ_le hB₀ n i j) (by positivity)
  nlinarith [sphereOrderParam_nonneg (homogDiscreteSphereFlow β x₀ n),
    sphereOrderParam_nonneg (homogDiscreteSphereFlow β x₀ (n + 1))]

/-! ### Complete State Aggregation on the Unit Sphere (Theorem 3.2) -/

private lemma bLim_eq_one_of_fixed_point {β ρ ai aj b : ℝ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hρ_le : ρ ≤ 1)
    (hai_pos : 0 < ai) (haj_pos : 0 < aj) (hai_ρ : ai ≤ ρ) (haj_ρ : aj ≤ ρ)
    (hb_pos : 0 < b) (hb_le : b ≤ 1) (hcs : (ai - aj) ^ 2 ≤ 2 * (1 - b) * ρ ^ 2)
    (hfp : b + β * (ai + aj) * (1 - b) + β ^ 2 * (ρ ^ 2 - ai ^ 2 - aj ^ 2 + ai * aj * b) =
      b * (Real.sqrt (1 + β ^ 2 * (ρ ^ 2 - ai ^ 2)) *
        Real.sqrt (1 + β ^ 2 * (ρ ^ 2 - aj ^ 2)))) : b = 1 := by
  obtain ⟨ht1, hdiff⟩ := step_num_sub_den_bound
    hβ_pos.le hβ_le hρ_le hai_pos.le haj_pos.le hai_ρ haj_ρ hb_pos.le hb_le hcs
  have ht1_zero : β * (ai + aj) * (1 - b) * (1 - β * (ai + aj) / 2) = 0 := by linarith
  rcases mul_eq_zero.mp ht1_zero with hleft | hright
  · rcases mul_eq_zero.mp hleft with hba | h1b
    · exfalso; nlinarith only [hba, hβ_pos, hai_pos, haj_pos]
    · linarith
  · have hsum_ge : 2 ≤ ai + aj := by nlinarith only [hright, hβ_le, hai_pos, haj_pos]
    have hai1 : ai = 1 := by linarith
    have haj1 : aj = 1 := by linarith
    have hρ1 : ρ = 1 := by linarith
    subst hai1 haj1 hρ1
    have hβ1 : β = 1 := by linarith
    subst hβ1
    simp only [one_pow, sub_self, mul_zero, add_zero, Real.sqrt_one, mul_one] at hfp; linarith

private lemma tendsto_ciSup_of_step_le_one {f : ℕ → ℝ}
    (hm : ∀ n, f n ≤ f (n + 1)) (hb : ∀ n, f n ≤ 1) :
    BddAbove (Set.range f) ∧ Tendsto f atTop (𝓝 (⨆ n, f n)) := by
  have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  exact ⟨hbdd, tendsto_atTop_ciSup (monotone_nat_of_le_succ hm) hbdd⟩

/-- Every pairwise inner product `\langle \mathbf{x}_i(n), \mathbf{x}_j(n) \rangle` along
`homogDiscreteSphereFlow` converges to `1` as `n \to \infty` when `0 < β ≤ 1` and
`0 < sphereMinInner x₀`. -/
theorem tendsto_inner_homogDiscreteSphereFlow_one [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) (i j : Fin N) :
    Tendsto (fun n ↦ inner ℝ (homogDiscreteSphereFlow β x₀ n i)
      (homogDiscreteSphereFlow β x₀ n j)) atTop (𝓝 1) := by
  let x := homogDiscreteSphereFlow β x₀
  have hx : ∀ n k, ‖x n k‖ = 1 := norm_homogDiscreteSphereFlow_eq_one hx₀
  let ρSeq (n : ℕ) := sphereOrderParam (x n)
  let aSeq (k : Fin N) (n : ℕ) := inner ℝ (x n k) (sphereMean (x n))
  let bSeq (n : ℕ) := inner ℝ (x n i) (x n j)
  obtain ⟨hρ_bdd, hρ_tend⟩ := tendsto_ciSup_of_step_le_one
    (homogDiscreteSphereFlow_orderParam_mono hx₀ hβ_pos hβ_le hB₀)
    (fun n ↦ sphereOrderParam_le_one (hx n))
  have ha_conv (k : Fin N) := tendsto_ciSup_of_step_le_one (f := aSeq k)
    (fun n ↦ homogDiscreteSphereFlow_mean_inner_mono hx₀ hβ_pos hβ_le hB₀ n k)
    (fun n ↦ (inner_mean_le_sphereOrderParam (hx n k)).trans (sphereOrderParam_le_one (hx n)))
  obtain ⟨hb_bdd, hb_tend⟩ := tendsto_ciSup_of_step_le_one (f := bSeq)
    (fun n ↦ homogDiscreteSphereFlow_inner_mono hx₀ hβ_pos hβ_le hB₀ n i j)
    (fun n ↦ by simpa [bSeq, hx n i, hx n j] using real_inner_le_norm (x n i) (x n j))
  set ρLim := ⨆ n, ρSeq n; set bLim := ⨆ n, bSeq n
  set aiLim := ⨆ n, aSeq i n; set ajLim := ⨆ n, aSeq j n
  have hρ_le : ρLim ≤ 1 := ciSup_le fun n ↦ sphereOrderParam_le_one (hx n)
  have hx0_eq : x 0 = x₀ := homogDiscreteSphereFlow_zero β x₀
  have ha_pos (k : Fin N) : 0 < ⨆ n, aSeq k n :=
    (by simpa [aSeq, hx0_eq] using hB₀.trans_le (sphereMinInner_le_inner_mean x₀ k) :
      0 < aSeq k 0).trans_le (le_ciSup (ha_conv k).1 0)
  have ha_ρ (k : Fin N) : ⨆ n, aSeq k n ≤ ρLim :=
    ciSup_le fun n ↦ (inner_mean_le_sphereOrderParam (hx n k)).trans (le_ciSup hρ_bdd n)
  have hb_pos : 0 < bLim :=
    (by simpa [bSeq, hx0_eq] using hB₀.trans_le (sphereMinInner_le x₀ i j) :
      0 < bSeq 0).trans_le (le_ciSup hb_bdd 0)
  have hb_le : bLim ≤ 1 := ciSup_le fun n ↦ by
    simpa [bSeq, hx n i, hx n j] using real_inner_le_norm (x n i) (x n j)
  have hcs : (aiLim - ajLim) ^ 2 ≤ 2 * (1 - bLim) * ρLim ^ 2 := by
    refine le_of_tendsto_of_tendsto (((ha_conv i).2.sub (ha_conv j).2).pow 2)
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hb_tend).const_mul 2).mul (hρ_tend.pow 2))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hsub : aSeq i n - aSeq j n = inner ℝ (x n i - x n j) (sphereMean (x n)) := by
      simp [aSeq, inner_sub_left]
    simpa [hsub, ρSeq, sphereOrderParam_def, bSeq] using
      sq_inner_sub_le (hx n i) (hx n j) (y := sphereMean (x n))
  let num (n : ℕ) := bSeq n + β * (aSeq i n + aSeq j n) * (1 - bSeq n) +
    β ^ 2 * (ρSeq n ^ 2 - aSeq i n ^ 2 - aSeq j n ^ 2 + aSeq i n * aSeq j n * bSeq n)
  let den (n : ℕ) := Real.sqrt (1 + β ^ 2 * (ρSeq n ^ 2 - aSeq i n ^ 2)) *
    Real.sqrt (1 + β ^ 2 * (ρSeq n ^ 2 - aSeq j n ^ 2))
  set numLim := bLim + β * (aiLim + ajLim) * (1 - bLim) +
    β ^ 2 * (ρLim ^ 2 - aiLim ^ 2 - ajLim ^ 2 + aiLim * ajLim * bLim)
  set denLim := Real.sqrt (1 + β ^ 2 * (ρLim ^ 2 - aiLim ^ 2)) *
    Real.sqrt (1 + β ^ 2 * (ρLim ^ 2 - ajLim ^ 2))
  have hdpos (k : Fin N) : 0 < Real.sqrt (1 + β ^ 2 * (ρLim ^ 2 - (⨆ n, aSeq k n) ^ 2)) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg β) (by nlinarith only [ha_pos k, ha_ρ k])))
  have hden_pos : 0 < denLim := mul_pos (hdpos i) (hdpos j)
  have hnum_tend : Tendsto num atTop (𝓝 numLim) :=
    (hb_tend.add (((tendsto_const_nhds (x := β)).mul ((ha_conv i).2.add (ha_conv j).2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hb_tend))).add
      ((tendsto_const_nhds (x := β ^ 2)).mul
        ((((hρ_tend.pow 2).sub ((ha_conv i).2.pow 2)).sub ((ha_conv j).2.pow 2)).add
          (((ha_conv i).2.mul (ha_conv j).2).mul hb_tend)))
  have hsqrt_tend (k : Fin N) := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := β ^ 2)).mul
      ((hρ_tend.pow 2).sub ((ha_conv k).2.pow 2))))
  have hstep_eq : (fun n ↦ bSeq (n + 1)) = fun n ↦ num n / den n := funext fun n ↦ by
    simp only [bSeq, x, homogDiscreteSphereFlow_succ,
      inner_homogDiscreteSphereStep β (hx n i) (hx n j), inner_add_left, num, den, aSeq, ρSeq]
  have hdiv_tend : Tendsto (fun n ↦ bSeq (n + 1)) atTop (𝓝 (numLim / denLim)) := by
    rw [hstep_eq]; exact hnum_tend.div ((hsqrt_tend i).mul (hsqrt_tend j)) hden_pos.ne'
  have hlim_eq := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hb_tend) hdiv_tend
  have hfp : numLim = bLim * denLim := by rw [hlim_eq, div_mul_cancel₀ _ hden_pos.ne']
  rwa [bLim_eq_one_of_fixed_point hβ_pos hβ_le hρ_le
    (ha_pos i) (ha_pos j) (ha_ρ i) (ha_ρ j) hb_pos hb_le hcs hfp] at hb_tend

/-- **Theorem 3.2**: complete state aggregation for `homogDiscreteSphereFlow`: if
`0 < sphereMinInner x₀` and `0 < β ≤ 1`, the ensemble diameter tends to `0` as `n \to \infty`. -/
theorem tendsto_sphereDiam_homogDiscreteSphereFlow [NeZero N] {β : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hB₀ : 0 < sphereMinInner x₀) :
    Tendsto (fun n ↦ sphereDiam (homogDiscreteSphereFlow β x₀ n)) atTop (𝓝 0) := by
  let x := homogDiscreteSphereFlow β x₀
  have hx : ∀ n k, ‖x n k‖ = 1 := norm_homogDiscreteSphereFlow_eq_one hx₀
  have hpair : ∀ p : Fin N × Fin N, Tendsto (fun n ↦ ‖x n p.1 - x n p.2‖) atTop (𝓝 0) := by
    rintro ⟨i, j⟩
    have hnorm : (fun n ↦ ‖x n i - x n j‖) =
        fun n ↦ Real.sqrt (2 * (1 - inner ℝ (x n i) (x n j))) := funext fun n ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hx n i, hx n j]; congr 1; ring
    have hsub : Tendsto (fun n ↦ 2 * (1 - inner ℝ (x n i) (x n j))) atTop (𝓝 (2 * (1 - 1))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inner_homogDiscreteSphereFlow_one hx₀ hβ_pos hβ_le hB₀ i j))
    rw [hnorm]; simpa only [Function.comp_def, sub_self, mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsub)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hall : ∀ᶠ n in atTop, ∀ p : Fin N × Fin N, ‖x n p.1 - x n p.2‖ ≤ ε / 2 := by
    rw [Filter.eventually_all]; intro p
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hpair p)) (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hdist := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist; exact hdist.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hdiam_le : sphereDiam (x n) ≤ ε / 2 := sphereDiam_le_iff.mpr fun i j ↦ hN₀ n hn (i, j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphereDiam_nonneg _)]; linarith

/-- Complete state aggregation (Theorem 3.2) for `discreteSphereFlow` with zero
natural-frequency matrices when `0 < κ * h ≤ 1` and `0 < sphereMinInner x₀`. -/
theorem tendsto_sphereDiam_discreteSphereFlow_zero [NeZero N] {κ h : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    (hκh_pos : 0 < κ * h) (hκh_le : κ * h ≤ 1) (hB₀ : 0 < sphereMinInner x₀) :
    Tendsto (fun n ↦ sphereDiam (discreteSphereFlow (fun _ ↦ 0) κ h x₀ n)) atTop (𝓝 0) := by
  simp_rw [discreteSphereFlow_zero_eq_homog]
  exact tendsto_sphereDiam_homogDiscreteSphereFlow hx₀ hκh_pos hκh_le hB₀

/-- Concrete non-degenerate `d = 2, N = 2` witness exhibiting two distinct unit vectors on
`\mathbb{S}^1` with strictly positive diameter and minimum inner product whose homogeneous
discrete sphere trajectory at `\beta = 1 / 2` aggregates asymptotically. -/
theorem exists_discreteSphere_aggregation_witness :
    ∃ x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖x₀ i‖ = 1) ∧ 0 < sphereDiam x₀ ∧ 0 < sphereMinInner x₀ ∧
        Tendsto (fun n ↦ sphereDiam (homogDiscreteSphereFlow (1 / 2) x₀ n)) atTop (𝓝 0) := by
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![3 / 5, 4 / 5]]
  have hx₀ : ∀ i, ‖x₀ i‖ = 1 := fun i ↦ by
    have hsq : ‖x₀ i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      (fin_cases i <;> simp [x₀]); norm_num
    nlinarith [norm_nonneg (x₀ i)]
  have hdiam : 0 < sphereDiam x₀ := by
    have hsub_sq : ‖x₀ 0 - x₀ 1‖ ^ 2 = 4 / 5 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [x₀]; norm_num
    exact (by nlinarith [norm_nonneg (x₀ 0 - x₀ 1)] : 0 < ‖x₀ 0 - x₀ 1‖).trans_le
      (norm_sub_le_sphereDiam x₀ 0 1)
  have hB₀ : 0 < sphereMinInner x₀ := lt_sphereMinInner_iff.mpr fun i j ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; (fin_cases i <;> fin_cases j <;> simp [x₀]); norm_num
  exact ⟨x₀, hx₀, hdiam, hB₀,
    tendsto_sphereDiam_homogDiscreteSphereFlow hx₀ (by norm_num) (by norm_num) hB₀⟩

end Papers.arxiv_2110_12366
