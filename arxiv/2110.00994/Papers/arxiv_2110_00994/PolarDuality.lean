module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "A convex dual
   formulation for a large class of non-convex models in variational optimization",
   arXiv:2110.00994 (v2), https://arxiv.org/abs/2110.00994. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00994.Defs

/-!
# Sobolev Embeddings and Primal Gateaux Calculus (`v2`)

This module establishes the Sobolev embeddings and directional Gateaux calculus needed for
Section 1 and Section 2 of Fabio Silva Botelho, *"A convex dual formulation for a large class of
non-convex models in variational optimization"* (`arXiv:2110.00994v2`):

1. Sobolev embeddings $W_0^{1,2}(\Omega) \hookrightarrow L^6(\Omega) \subseteq L^4(\Omega)$
   and $u^2 \in L^2(\Omega)$ (`memLp_primalValue_six`, `memLp_primalValue_four`,
   `memLp_primalValue_sq_two`).
2. Bilinearity of `quadFBilin` and quadratic expansion of `quadF`.
3. Directional polynomial expansions and Gateaux differentiability of $J$, $\delta J$, $G$, and
   $F$ on $W_0^{1,2}(\Omega)$ (`hasDerivAt_primalJ`, `hasDerivAt_firstVarJ`,
   `hasDerivAt_primalG`, `hasDerivAt_quadF`).

## Source correspondence

- `main.tex`, lines 52--88 (Section 1).
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Sobolev $L^6(\Omega)$ and $L^4(\Omega)$ Embedding on $\Omega \subset \mathbb{R}^3$ -/

/-- Every $u \in W_0^{1,2}(\Omega)$ on an open set $\Omega \subset \mathbb{R}^3$ belongs to
$L^6(\Omega)$ by the three-dimensional Sobolev inequality ($1/6 + 1/3 = 1/2$). -/
theorem memLp_primalValue_six {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    MemLp (primalValue u) 6 (domainMeasure Omega) := by
  have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclidean3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have h6 : (6 : ℝ≥0∞) = ↑(6 : ℝ≥0) := rfl
    have h3 : (3 : ℝ≥0∞) = ↑(3 : ℝ≥0) := rfl
    have h2 : (2 : ℝ≥0∞) = ↑(2 : ℝ≥0) := rfl
    rw [h6, h3, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    exact congrArg ENNReal.ofNNReal (by norm_num)
  have hp6 : (6 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [primalValue_def]
  exact W1p0.memLp_value hp6 hexp u

/-- On a bounded open domain $\Omega \subset \mathbb{R}^3$, every $u \in W_0^{1,2}(\Omega)$
belongs to $L^4(\Omega)$. -/
theorem memLp_primalValue_four {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    MemLp (primalValue u) 4 (domainMeasure Omega) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  exact (memLp_primalValue_six u).mono_exponent (by norm_num)

/-- On a bounded open domain $\Omega \subset \mathbb{R}^3$, the square $u^2$ of any
$u \in W_0^{1,2}(\Omega)$ belongs to $L^2(\Omega)$. -/
theorem memLp_primalValue_sq_two {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    MemLp (fun x ↦ (primalValue u x) ^ 2) 2 (domainMeasure Omega) := by
  have h := (memLp_primalValue_four hOmega u).norm_rpow_div 2
  have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
    have h4 : (4 : ℝ≥0∞) = ↑(4 : ℝ≥0) := rfl
    have h2 : (2 : ℝ≥0∞) = ↑(2 : ℝ≥0) := rfl
    rw [h4, h2, ← ENNReal.coe_div (by norm_num)]
    exact congrArg ENNReal.ofNNReal (by norm_num)
  rw [hdiv] at h
  refine h.congr_norm ((Lp.aestronglyMeasurable (primalValue u)).pow 2) ?_
  filter_upwards with x
  have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp only [htoReal, Real.rpow_natCast, Real.norm_eq_abs, sq_abs,
    abs_of_nonneg (sq_nonneg (primalValue u x))]

theorem memLp_primalValue_mul {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u φ : PrimalSpace Omega) :
    MemLp (fun x ↦ primalValue u x * primalValue φ x) 2 (domainMeasure Omega) := by
  have hu2 : MemLp (fun x ↦ (primalValue u x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega u
  have hφ2 : MemLp (fun x ↦ (primalValue φ x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega φ
  refine (hu2.add hφ2).mono'
    ((Lp.aestronglyMeasurable (primalValue u)).mul (Lp.aestronglyMeasurable (primalValue φ))) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  simp only [Real.norm_eq_abs, abs_mul]
  have h0 : 0 ≤ |primalValue u x| * |primalValue φ x| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2 := two_mul_le_add_sq |primalValue u x| |primalValue φ x|
  rw [sq_abs, sq_abs, mul_assoc] at h2
  linarith [le_abs_self ((primalValue u x) ^ 2 + (primalValue φ x) ^ 2)]

/-! ### Bilinearity of `quadFBilin` and First Variations of $G$ and $F$ -/

@[simp]
theorem quadFBilin_zero_left {Omega : Opens Euclidean3} (γ K : ℝ) (φ : PrimalSpace Omega) :
    quadFBilin γ K 0 φ = 0 := by
  rw [quadFBilin_def, primalValue_zero, primalGradient_zero, inner_zero_left, inner_zero_left]
  ring

@[simp]
theorem quadFBilin_zero_right {Omega : Opens Euclidean3} (γ K : ℝ) (u : PrimalSpace Omega) :
    quadFBilin γ K u 0 = 0 := by
  rw [quadFBilin_symm, quadFBilin_zero_left]

theorem quadFBilin_add_left {Omega : Opens Euclidean3} (γ K : ℝ)
    (u₁ u₂ φ : PrimalSpace Omega) :
    quadFBilin γ K (u₁ + u₂) φ = quadFBilin γ K u₁ φ + quadFBilin γ K u₂ φ := by
  rw [quadFBilin_def, quadFBilin_def, quadFBilin_def, primalValue_add, primalGradient_add,
    inner_add_left, inner_add_left]
  ring

theorem quadFBilin_add_right {Omega : Opens Euclidean3} (γ K : ℝ)
    (u φ₁ φ₂ : PrimalSpace Omega) :
    quadFBilin γ K u (φ₁ + φ₂) = quadFBilin γ K u φ₁ + quadFBilin γ K u φ₂ := by
  rw [quadFBilin_symm, quadFBilin_add_left, quadFBilin_symm γ K φ₁ u,
    quadFBilin_symm γ K φ₂ u]

theorem quadFBilin_sub_left {Omega : Opens Euclidean3} (γ K : ℝ)
    (u₁ u₂ φ : PrimalSpace Omega) :
    quadFBilin γ K (u₁ - u₂) φ = quadFBilin γ K u₁ φ - quadFBilin γ K u₂ φ := by
  rw [quadFBilin_def, quadFBilin_def, quadFBilin_def, primalValue_sub, primalGradient_sub,
    inner_sub_left, inner_sub_left]
  ring

theorem quadFBilin_sub_right {Omega : Opens Euclidean3} (γ K : ℝ)
    (u φ₁ φ₂ : PrimalSpace Omega) :
    quadFBilin γ K u (φ₁ - φ₂) = quadFBilin γ K u φ₁ - quadFBilin γ K u φ₂ := by
  rw [quadFBilin_symm, quadFBilin_sub_left, quadFBilin_symm γ K φ₁ u,
    quadFBilin_symm γ K φ₂ u]

theorem quadFBilin_smul_left {Omega : Opens Euclidean3} (γ K c : ℝ)
    (u φ : PrimalSpace Omega) :
    quadFBilin γ K (c • u) φ = c * quadFBilin γ K u φ := by
  rw [quadFBilin_def, quadFBilin_def, primalValue_smul, primalGradient_smul,
    inner_smul_left, inner_smul_left, conj_trivial]
  ring

theorem quadFBilin_smul_right {Omega : Opens Euclidean3} (γ K c : ℝ)
    (u φ : PrimalSpace Omega) :
    quadFBilin γ K u (c • φ) = c * quadFBilin γ K u φ := by
  rw [quadFBilin_symm, quadFBilin_smul_left, quadFBilin_symm]

theorem quadF_eq_half_quadFBilin_add_inner {Omega : Opens Euclidean3} (γ K : ℝ)
    (f : DualSpace Omega) (u : PrimalSpace Omega) :
    quadF γ K f u = (1 / 2) * quadFBilin γ K u u + inner ℝ (primalValue u) f := by
  rw [quadF_def, quadFBilin_def, integral_norm_primalGradient_sq, integral_primalValue_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem quadF_add_smul_eq_poly {Omega : Opens Euclidean3} (γ K : ℝ)
    (f : DualSpace Omega) (u φ : PrimalSpace Omega) (t : ℝ) :
    quadF γ K f (u + t • φ) =
      quadF γ K f u + (quadFBilin γ K u φ + inner ℝ (primalValue φ) f) * t +
        ((1 / 2) * quadFBilin γ K φ φ) * t ^ 2 := by
  rw [quadF_eq_half_quadFBilin_add_inner, quadF_eq_half_quadFBilin_add_inner,
    quadFBilin_add_left, quadFBilin_add_right, quadFBilin_add_right,
    quadFBilin_smul_left, quadFBilin_smul_right, quadFBilin_smul_right,
    quadFBilin_smul_left, quadFBilin_symm γ K φ u, primalValue_add, primalValue_smul,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Gateaux directional differentiability of the quadratic functional $F$ on $W_0^{1,2}(\Omega)$:
$$\left.\frac{d}{dt}\right|_{t=0} F(u + t\phi) =
  \langle (\gamma\nabla^2 + K)u + f, \phi\rangle_{L^2}.$$ -/
theorem hasDerivAt_quadF {Omega : Opens Euclidean3} (γ K : ℝ) (f : DualSpace Omega)
    (u φ : PrimalSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ quadF γ K f (u + t • φ))
      (quadFBilin γ K u φ + inner ℝ (primalValue φ) f) 0 := by
  have heq : (fun t : ℝ ↦ quadF γ K f (u + t • φ)) =
      fun t : ℝ ↦ quadF γ K f u + (quadFBilin γ K u φ + inner ℝ (primalValue φ) f) * t +
        ((1 / 2) * quadFBilin γ K φ φ) * t ^ 2 :=
    funext (quadF_add_smul_eq_poly γ K f u φ)
  rw [heq]
  have h0 := hasDerivAt_const (0 : ℝ) (quadF γ K f u)
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (quadFBilin γ K u φ + inner ℝ (primalValue φ) f)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * quadFBilin γ K φ φ)
  convert (h0.add h1).add h2 using 1
  · ext t; simp only [Pi.add_apply, id_eq]
  · simp

/-- First variation $\langle \delta G(u), \phi\rangle$ of $G$ on $W_0^{1,2}(\Omega)$:
$$\langle \delta G(u), \phi\rangle = 2\alpha\int_\Omega (u^2 - \beta)u\,\phi\,dx
  + K\langle u, \phi\rangle_{L^2}.$$ -/
noncomputable def firstVarG {Omega : Opens Euclidean3} (α β K : ℝ)
    (u φ : PrimalSpace Omega) : ℝ :=
  2 * α * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x
      ∂(domainMeasure Omega) +
    K * inner ℝ (primalValue u) (primalValue φ)

theorem firstVarG_def {Omega : Opens Euclidean3} (α β K : ℝ) (u φ : PrimalSpace Omega) :
    firstVarG α β K u φ =
      2 * α * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x
          ∂(domainMeasure Omega) +
        K * inner ℝ (primalValue u) (primalValue φ) := by
  rfl

theorem firstVarJ_eq_neg_quadFDeriv_add_firstVarG {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (f : DualSpace Omega) (u φ : PrimalSpace Omega) :
    firstVarJ γ α β f u φ =
      -(quadFBilin γ K u φ + inner ℝ (primalValue φ) f) + firstVarG α β K u φ := by
  rw [firstVarJ_def, quadFBilin_def, firstVarG_def]
  ring

/-! ### Gateaux Directional Derivatives of $J$, $\delta J$, and $G$ -/

/-- Directional polynomial expansion of the primal functional $t \mapsto J(u + t \phi)$ on a
bounded domain $\Omega \subset \mathbb{R}^3$. -/
theorem primalJ_add_smul_eq_poly {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (γ α β : ℝ) (f : DualSpace Omega) (u φ : PrimalSpace Omega) (t : ℝ) :
    primalJ γ α β f (u + t • φ) =
      primalJ γ α β f u + firstVarJ γ α β f u φ * t +
        ((1 / 2) * secondVarJ γ α β u φ) * t ^ 2 +
        (2 * α * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega)) * t ^ 3 +
        ((α / 2) * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega)) * t ^ 4 := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hu2 : MemLp (fun x ↦ (primalValue u x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega u
  have hφ2 : MemLp (fun x ↦ (primalValue φ x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega φ
  have huφ : MemLp (fun x ↦ primalValue u x * primalValue φ x) 2 (domainMeasure Omega) :=
    memLp_primalValue_mul hOmega u φ
  have hint_c0 : Integrable (fun x ↦ ((primalValue u x) ^ 2 - β) ^ 2) (domainMeasure Omega) :=
    (hu2.sub (memLp_const β)).integrable_sq
  have hint_c1 : Integrable (fun x ↦ 4 * (((primalValue u x) ^ 2 - β) * primalValue u x *
      primalValue φ x)) (domainMeasure Omega) :=
    (((hu2.sub (memLp_const β)).integrable_mul huφ).const_mul 4).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hint_c2 : Integrable (fun x ↦ (6 * (primalValue u x) ^ 2 - 2 * β) *
      (primalValue φ x) ^ 2) (domainMeasure Omega) :=
    (((hu2.const_mul 6).sub (memLp_const (2 * β))).integrable_mul hφ2).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply])
  have hint_c3 : Integrable (fun x ↦ 4 * (primalValue u x * (primalValue φ x) ^ 3))
      (domainMeasure Omega) :=
    ((huφ.integrable_mul hφ2).const_mul 4).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hint_c4 : Integrable (fun x ↦ (primalValue φ x) ^ 4) (domainMeasure Omega) :=
    (hφ2.integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hgrad : ∫ x, ‖primalGradient (u + t • φ) x‖ ^ 2 ∂(domainMeasure Omega) =
      ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) +
        2 * t * inner ℝ (primalGradient u) (primalGradient φ) +
        t ^ 2 * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by
    rw [integral_norm_primalGradient_sq, integral_norm_primalGradient_sq,
      integral_norm_primalGradient_sq, primalGradient_add, primalGradient_smul,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hquart :
      ∫ x, ((primalValue (u + t • φ) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) +
          t * (4 * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x
            ∂(domainMeasure Omega)) +
          t ^ 2 * ∫ x, (6 * (primalValue u x) ^ 2 - 2 * β) * (primalValue φ x) ^ 2
            ∂(domainMeasure Omega) +
          t ^ 3 * (4 * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega)) +
          t ^ 4 * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega) := by
    have h01 := integral_add hint_c0 (hint_c1.const_mul t)
    have h012 := integral_add (hint_c0.add (hint_c1.const_mul t)) (hint_c2.const_mul (t ^ 2))
    have h0123 := integral_add
      ((hint_c0.add (hint_c1.const_mul t)).add (hint_c2.const_mul (t ^ 2)))
      (hint_c3.const_mul (t ^ 3))
    have h01234 := integral_add
      (((hint_c0.add (hint_c1.const_mul t)).add (hint_c2.const_mul (t ^ 2))).add
        (hint_c3.const_mul (t ^ 3)))
      (hint_c4.const_mul (t ^ 4))
    have hcongr :
        ∫ x, ((primalValue (u + t • φ) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
          ∫ x, (((primalValue u x) ^ 2 - β) ^ 2 +
            t * (4 * (((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x)) +
            t ^ 2 * ((6 * (primalValue u x) ^ 2 - 2 * β) * (primalValue φ x) ^ 2) +
            t ^ 3 * (4 * (primalValue u x * (primalValue φ x) ^ 3)) +
            t ^ 4 * (primalValue φ x) ^ 4) ∂(domainMeasure Omega) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (primalValue u) (t • primalValue φ),
        Lp.coeFn_smul t (primalValue φ)] with x hadd hsm
      rw [primalValue_add, primalValue_smul, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcongr]
    simp only [Pi.add_apply, integral_const_mul] at h01 h012 h0123 h01234
    rw [h01234, h0123, h012, h01]
  have hpot :
      ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) =
      α * ∫ x, (6 * (primalValue u x) ^ 2 - 2 * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hlin : inner ℝ (primalValue (u + t • φ)) f =
      inner ℝ (primalValue u) f + t * inner ℝ (primalValue φ) f := by
    rw [primalValue_add, primalValue_smul, inner_add_left, inner_smul_left, conj_trivial]
  rw [primalJ_def, primalJ_def, firstVarJ_def, secondVarJ_def, hgrad, hquart, hpot, hlin]
  ring

/-- Gateaux directional differentiability of the primal functional $J$ at $u \in W_0^{1,2}(\Omega)$
along any test direction $\phi \in W_0^{1,2}(\Omega)$:
$$\left.\frac{d}{dt}\right|_{t=0} J(u + t \phi) = \langle \delta J(u), \phi\rangle.$$ -/
theorem hasDerivAt_primalJ {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (γ α β : ℝ) (f : DualSpace Omega) (u φ : PrimalSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ primalJ γ α β f (u + t • φ)) (firstVarJ γ α β f u φ) 0 := by
  have heq : (fun t : ℝ ↦ primalJ γ α β f (u + t • φ)) =
      fun t : ℝ ↦ primalJ γ α β f u + firstVarJ γ α β f u φ * t +
        ((1 / 2) * secondVarJ γ α β u φ) * t ^ 2 +
        (2 * α * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega)) * t ^ 3 +
        ((α / 2) * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega)) * t ^ 4 :=
    funext (primalJ_add_smul_eq_poly hOmega γ α β f u φ)
  rw [heq]
  have h0 := hasDerivAt_const (0 : ℝ) (primalJ γ α β f u)
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (firstVarJ γ α β f u φ)
  have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * secondVarJ γ α β u φ))
  have h3 := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul
    (2 * α * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega)))
  have h4 := ((hasDerivAt_pow 4 (0 : ℝ)).const_mul
    ((α / 2) * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega)))
  convert (((h0.add h1).add h2).add h3).add h4 using 1
  · ext t; simp only [Pi.add_apply, id_eq]
  · simp

/-- Gateaux directional differentiability of the auxiliary functional $G$ at
$u \in W_0^{1,2}(\Omega)$ along any test direction $\phi \in W_0^{1,2}(\Omega)$. -/
theorem hasDerivAt_primalG {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (α β K : ℝ) (u φ : PrimalSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ primalG α β K (u + t • φ)) (firstVarG α β K u φ) 0 := by
  have heq : (fun t : ℝ ↦ primalG α β K (u + t • φ)) =
      fun t : ℝ ↦ primalJ 0 α β 0 (u + t • φ) + quadF 0 K 0 (u + t • φ) := by
    ext t
    rw [primalJ_eq_neg_quadF_add_primalG 0 α β K 0 (u + t • φ)]
    ring
  rw [heq]
  have hJ := hasDerivAt_primalJ hOmega 0 α β (0 : DualSpace Omega) u φ
  have hF := hasDerivAt_quadF 0 K (0 : DualSpace Omega) u φ
  convert hJ.add hF using 1
  rw [firstVarJ_eq_neg_quadFDeriv_add_firstVarG 0 α β K 0 u φ]
  ring

/-- Gateaux directional differentiability of the first variation
$t \mapsto \langle \delta J(u + t\phi), \phi\rangle$ at $t = 0$, recovering the second variation
quadratic form `secondVarJ`. -/
theorem hasDerivAt_firstVarJ {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (γ α β : ℝ) (f : DualSpace Omega) (u φ : PrimalSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ firstVarJ γ α β f (u + t • φ) φ) (secondVarJ γ α β u φ) 0 := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hu2 : MemLp (fun x ↦ (primalValue u x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega u
  have hφ2 : MemLp (fun x ↦ (primalValue φ x) ^ 2) 2 (domainMeasure Omega) :=
    memLp_primalValue_sq_two hOmega φ
  have huφ : MemLp (fun x ↦ primalValue u x * primalValue φ x) 2 (domainMeasure Omega) :=
    memLp_primalValue_mul hOmega u φ
  have hint_0 : Integrable (fun x ↦ ((primalValue u x) ^ 2 - β) * primalValue u x *
      primalValue φ x) (domainMeasure Omega) :=
    ((hu2.sub (memLp_const β)).integrable_mul huφ).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hint_1 : Integrable (fun x ↦ (3 * (primalValue u x) ^ 2 - β) * (primalValue φ x) ^ 2)
      (domainMeasure Omega) :=
    (((hu2.const_mul 3).sub (memLp_const β)).integrable_mul hφ2).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply])
  have hint_2 : Integrable (fun x ↦ 3 * (primalValue u x * (primalValue φ x) ^ 3))
      (domainMeasure Omega) :=
    ((huφ.integrable_mul hφ2).const_mul 3).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hint_3 : Integrable (fun x ↦ (primalValue φ x) ^ 4) (domainMeasure Omega) :=
    (hφ2.integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hpoly : (fun t : ℝ ↦ firstVarJ γ α β f (u + t • φ) φ) =
      fun t : ℝ ↦ firstVarJ γ α β f u φ + secondVarJ γ α β u φ * t +
        (6 * α * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega)) * t ^ 2 +
        (2 * α * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega)) * t ^ 3 := by
    ext t
    have h01 := integral_add hint_0 (hint_1.const_mul t)
    have h012 := integral_add (hint_0.add (hint_1.const_mul t)) (hint_2.const_mul (t ^ 2))
    have h0123 := integral_add
      ((hint_0.add (hint_1.const_mul t)).add (hint_2.const_mul (t ^ 2)))
      (hint_3.const_mul (t ^ 3))
    have hcongr :
        ∫ x, ((primalValue (u + t • φ) x) ^ 2 - β) * primalValue (u + t • φ) x *
            primalValue φ x ∂(domainMeasure Omega) =
          ∫ x, (((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x +
            t * ((3 * (primalValue u x) ^ 2 - β) * (primalValue φ x) ^ 2) +
            t ^ 2 * (3 * (primalValue u x * (primalValue φ x) ^ 3)) +
            t ^ 3 * (primalValue φ x) ^ 4) ∂(domainMeasure Omega) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (primalValue u) (t • primalValue φ),
        Lp.coeFn_smul t (primalValue φ)] with x hadd hsm
      rw [primalValue_add, primalValue_smul, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Pi.add_apply, integral_const_mul] at h01 h012 h0123
    have hpot :
        ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
          ∂(domainMeasure Omega) =
        2 * α * ∫ x, (3 * (primalValue u x) ^ 2 - β) * (primalValue φ x) ^ 2
          ∂(domainMeasure Omega) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [firstVarJ_def, firstVarJ_def, secondVarJ_def, primalGradient_add, primalGradient_smul,
      inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      integral_norm_primalGradient_sq, hcongr, h0123, h012, h01, hpot]
    ring
  rw [hpoly]
  have h0 := hasDerivAt_const (0 : ℝ) (firstVarJ γ α β f u φ)
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (secondVarJ γ α β u φ)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul
    (6 * α * ∫ x, primalValue u x * (primalValue φ x) ^ 3 ∂(domainMeasure Omega))
  have h3 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul
    (2 * α * ∫ x, (primalValue φ x) ^ 4 ∂(domainMeasure Omega))
  convert ((h0.add h1).add h2).add h3 using 1
  · ext t; simp only [Pi.add_apply, id_eq]
  · simp

end Papers.arxiv_2110_00994
